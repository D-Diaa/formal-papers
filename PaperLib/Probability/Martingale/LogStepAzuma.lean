module

public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Maximal Azuma–Hoeffding Inequalities and Log-Step Kushner–Clark Noise

This module develops finite-horizon maximal Azuma–Hoeffding tail bounds for real-valued
discrete-time martingales via Doob's maximal inequality (`MeasureTheory.maximal_ineq`),
event-restricted martingale preservation and conditional maximal bounds on `A ∈ ℱ n`, deterministic
step-size block partitions for slowly vanishing schedules `γ_n * log n → 0`, uniform tail-block
survival bounds on `ℱ M`-measurable events, and almost-sure Kushner–Clark noise convergence under
the logarithmic step-size condition `a n * Real.log n → 0`.

1. **Maximal Azuma–Hoeffding inequalities**: shifting a real-valued martingale `M` to
   `k ↦ M (n + k) - M n`, composing with the nonnegative convex exponential `x ↦ exp (lam * x)`
   (`lam ≥ 0`), and combining Doob's maximal inequality (`MeasureTheory.maximal_ineq`) with the
   multi-step exponential moment bound (`MeasureTheory.Supermartingale.integral_exp_mul_sub_le`)
   yields one-sided (`PaperLib.MeasureTheory.maximal_azuma_upper`) and two-sided
   (`PaperLib.MeasureTheory.maximal_azuma_abs`) maximal Azuma–Hoeffding inequalities.
2. **Event-restricted martingales and conditional maximal bounds**: conditioning a probability
   measure on an `ℱ n`-measurable event `A` via `(μ A)⁻¹ • μ.restrict A` preserves shifted
   martingales (`PaperLib.MeasureTheory.Martingale.restrict_event`) and shifted
   martingale-difference sequences
   (`PaperLib.MeasureTheory.IsMartingaleDifference.restrict_filter`),
   yielding the event-restricted maximal Azuma–Hoeffding inequality
   `PaperLib.MeasureTheory.maximal_azuma_abs_on_event`.
3. **Deterministic step-size block partition and log-step Kushner–Clark noise**: for positive
   eventually antitone non-summable step sizes satisfying `a n * Real.log n → 0`, the deterministic
   block partition `PaperLib.ProbabilityTheory.stepBlockIndex` cuts the algorithmic clock into
   consecutive windows of length `≈ T`; combining coordinatewise event-restricted maximal Azuma
   bounds with a union bound over tail blocks yields the uniform tail-block survival inequality
   `PaperLib.ProbabilityTheory.measureReal_window_noise_le_on_event` and the almost-sure
   Kushner–Clark noise theorem `PaperLib.ProbabilityTheory.ae_isKushnerClarkNoise_of_bdd_log`.
4. **Slow step-size schedule**: the concrete shifted harmonic schedule `n ↦ 1 / ((n : ℝ) + 2)`
   satisfies `a n * Real.log n → 0`
   (`PaperLib.ProbabilityTheory.tendsto_one_div_add_two_mul_log_zero`).

## Main declarations

* `PaperLib.MeasureTheory.maximal_azuma_upper`, `PaperLib.MeasureTheory.maximal_azuma_abs`:
  one-sided and two-sided finite-horizon maximal Azuma–Hoeffding tail bounds via Doob's maximal
  inequality.
* `PaperLib.MeasureTheory.Martingale.restrict_event`,
  `PaperLib.MeasureTheory.IsMartingaleDifference.restrict_filter`,
  `PaperLib.MeasureTheory.maximal_azuma_abs_on_event`: preservation of martingales and
  martingale-difference sequences under conditioning on an `ℱ n`-measurable event `A` and the
  event-restricted maximal Azuma–Hoeffding bound.
* `PaperLib.ProbabilityTheory.stepBlockIndex`, `PaperLib.ProbabilityTheory.stepBlockIndex_def`,
  `PaperLib.ProbabilityTheory.stepBlockIndex_zero`,
  `PaperLib.ProbabilityTheory.stepBlockIndex_succ_gt`,
  `PaperLib.ProbabilityTheory.stepBlockIndex_strictMono`,
  `PaperLib.ProbabilityTheory.add_le_stepBlockIndex`,
  `PaperLib.ProbabilityTheory.stepClock_stepBlockIndex_succ_ge`,
  `PaperLib.ProbabilityTheory.stepClock_stepBlockIndex_ge`,
  `PaperLib.ProbabilityTheory.stepClock_stepBlockIndex_succ_le`: deterministic block partition
  along `ProbabilityTheory.stepClock`.
* `PaperLib.ProbabilityTheory.measureReal_window_noise_le_on_event`,
  `PaperLib.ProbabilityTheory.ae_isKushnerClarkNoise_of_bdd_log`: uniform tail-block survival
  inequality on `A ∈ ℱ M` and almost-sure Kushner–Clark noise for bounded finite-dimensional
  martingale differences under `a n * Real.log n → 0`.
* `PaperLib.ProbabilityTheory.tendsto_one_div_add_two_mul_log_zero`: logarithmic-step decay for
  `n ↦ 1 / ((n : ℝ) + 2)`.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Math. J. **19** (1967),
  no. 3, 357–367, doi:10.2748/tmj/1178243286.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. **58** (1963), no. 301, 13–30, doi:10.1080/01621459.1963.10500830.
* M. B. Nevel'son and R. Z. Has'minskiĭ, *Stochastic Approximation and Recursive Estimation*,
  Amer. Math. Soc., 1976, doi:10.1090/mmono/047.
* C. Andrieu, É. Moulines, and P. Priouret, *Stability of stochastic approximation under verifiable
  conditions*, SIAM J. Control Optim. **44** (2005), no. 1, 283–312, doi:10.1137/s0363012902417267.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford Univ. Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Shifted filtrations and maximal Azuma–Hoeffding inequalities -/

section MaximalAzuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def shiftFiltration (ℱ : Filtration ℕ mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (n + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij n)
  le' k := ℱ.le (n + k)

private lemma martingale_shift_sub [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (n : ℕ) :
    Martingale (fun k ω ↦ M (n + k) ω - M n ω) (shiftFiltration ℱ n) μ := by
  have hadp : StronglyAdapted (shiftFiltration ℱ n) (fun k ω ↦ M (n + k) ω - M n ω) := fun k ↦
    (hM.stronglyMeasurable (n + k)).sub
      ((hM.stronglyMeasurable n).mono (ℱ.mono (Nat.le_add_right n k)))
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  change μ[M (n + t) - M n | ℱ (n + s)] =ᵐ[μ] M (n + s) - M n
  have hMn_ce : μ[M n | ℱ (n + s)] = M n :=
    condExp_of_stronglyMeasurable (ℱ.le (n + s))
      ((hM.stronglyMeasurable n).mono (ℱ.mono (Nat.le_add_right n s))) (hM.integrable n)
  filter_upwards [condExp_sub (hM.integrable (n + t)) (hM.integrable n) (ℱ (n + s)),
    hM.condExp_ae_eq (Nat.add_le_add_left hst n)] with ω hsub hmg
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hmg, hMn_ce]

private lemma integrable_exp_mul_sub_shift [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {b : ℕ → ℝ≥0} {n N : ℕ}
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |M (n + k + 1) ω - M (n + k) ω| ≤ (b (n + k) : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (lam * (M (n + min k N) ω - M n ω))) μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (lam * (M (n + min k N) ω - M n ω))) μ := by
    have hsm : StronglyMeasurable[ℱ (n + min k N)] (fun ω ↦ M (n + min k N) ω - M n ω) :=
      (hM.stronglyMeasurable (n + min k N)).sub
        ((hM.stronglyMeasurable n).mono (ℱ.mono (Nat.le_add_right n _)))
    exact ((Real.continuous_exp.comp_stronglyMeasurable (hsm.const_mul lam)).mono
      (ℱ.le (n + min k N))).aestronglyMeasurable
  have htel : ∀ (m : ℕ) (ω : Ω),
      M (n + m) ω - M n ω = ∑ j ∈ Finset.range m, (M (n + j + 1) ω - M (n + j) ω) := by
    intro m ω
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, show n + (m + 1) = n + m + 1 by omega]
      ring
  refine Integrable.of_bound hmeas
    (Real.exp (lam * ∑ j ∈ Finset.range (min k N), (b (n + j) : ℝ))) ?_
  have hae : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (min k N),
      |M (n + j + 1) ω - M (n + j) ω| ≤ (b (n + j) : ℝ) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      hbound j ((Finset.mem_range.mp hj).trans_le (min_le_right k N))
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hle : M (n + min k N) ω - M n ω ≤ ∑ j ∈ Finset.range (min k N), (b (n + j) : ℝ) := by
    rw [htel (min k N) ω]
    exact Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans (hω j hj)
  exact mul_le_mul_of_nonneg_left hle hlam

private lemma martingale_stopped_const [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (N : ℕ) :
    Martingale (fun k ω ↦ X (min k N) ω) ℱ μ := by
  refine ⟨fun k ↦ (hX.stronglyMeasurable (min k N)).mono (ℱ.mono (min_le_left k N)),
    fun s t hst ↦ ?_⟩
  change μ[X (min t N) | ℱ s] =ᵐ[μ] X (min s N)
  rcases le_total s N with hsN | hNs
  · have hmin : min s N = s := min_eq_left hsN
    have hle : min s N ≤ min t N := min_le_min hst le_rfl
    have hce := hX.condExp_ae_eq hle
    simpa only [hmin] using hce
  · have hmin_s : min s N = N := min_eq_right hNs
    have hmin_t : min t N = N := min_eq_right (hNs.trans hst)
    rw [hmin_s, hmin_t]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hX.stronglyMeasurable N).mono (ℱ.mono hNs)) (hX.integrable N)).eventuallyEq

private lemma convexOn_exp_mul (lam : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (lam * x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hlin : lam * (a * x + b * y) = a * (lam * x) + b * (lam * y) := by ring
    simpa only [smul_eq_mul, hlin] using convexOn_exp.2 (Set.mem_univ (lam * x))
      (Set.mem_univ (lam * y)) ha hb hab⟩

/-- **One-sided maximal Azuma–Hoeffding inequality**: if `M : ℕ → Ω → ℝ` is a martingale with
respect to `(ℱ, μ)` on a probability space with a.e. increment bounds
`|M (n + k + 1) - M (n + k)| ≤ b (n + k)` for all `k < N`, then for every `ε > 0`,
`μ.real {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω}` is at most
`Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2))`. When the variance sum
vanishes, the event has measure `0`, so the inequality holds identically in that degenerate case
as well. -/
theorem maximal_azuma_upper [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {b : ℕ → ℝ≥0} (n N : ℕ)
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |M (n + k + 1) ω - M (n + k) ω| ≤ (b (n + k) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2)) := by
  set V : ℝ := ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hV : V = 0
  · rw [hV, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV)
    set lam : ℝ := ε / V
    have hlam : 0 < lam := div_pos hε hV_pos
    let 𝒢 := shiftFiltration ℱ n
    let X : ℕ → Ω → ℝ := fun k ω ↦ M (n + min k N) ω - M n ω
    have hX_mg : Martingale X 𝒢 μ :=
      martingale_stopped_const (martingale_shift_sub hM n) N
    let φ : ℝ → ℝ := fun x ↦ Real.exp (lam * x)
    have hφ_cont : Continuous φ := by fun_prop
    have hZ_sub : Submartingale (fun k ↦ φ ∘ X k) 𝒢 μ :=
      hX_mg.submartingale_convex_comp (convexOn_exp_mul lam) hφ_cont
        (fun k ↦ integrable_exp_mul_sub_shift hM hbound hlam.le k)
    have hZ_nn : 0 ≤ fun k ↦ φ ∘ X k := fun _ _ ↦ (Real.exp_pos _).le
    let c : ℝ≥0 := ⟨Real.exp (lam * ε), (Real.exp_pos _).le⟩
    have hdoob := maximal_ineq (f := fun k ↦ φ ∘ X k) hZ_sub hZ_nn (ε := c) N
    let E : Set Ω := {ω | (c : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ (φ ∘ X k) ω}
    have hsub_set : {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ⊆ E := by
      intro ω hω
      rcases hω with ⟨k, hkN, hkε⟩
      simp only [E, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨k, hkN, ?_⟩
      simp only [c, Function.comp_apply, φ, X, min_eq_left hkN]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkε hlam.le)
    have hset_le : ∫ ω in E, (φ ∘ X N) ω ∂μ ≤ ∫ ω, (φ ∘ X N) ω ∂μ :=
      setIntegral_le_integral (hZ_sub.integrable N) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hmgf : ∫ ω, (φ ∘ X N) ω ∂μ ≤ Real.exp (lam ^ 2 * V / 2) := by
      have hshift_sup : Supermartingale (fun k ω ↦ M (n + k) ω - M n ω) 𝒢 μ :=
        (martingale_shift_sub hM n).supermartingale
      have hbound' : ∀ k < N, ∀ᵐ ω ∂μ,
          |(M (n + (k + 1)) ω - M n ω) - (M (n + k) ω - M n ω)| ≤ (b (n + k) : ℝ) := by
        intro k hk
        filter_upwards [hbound k hk] with ω hω
        have hstep : (M (n + (k + 1)) ω - M n ω) - (M (n + k) ω - M n ω) =
            M (n + k + 1) ω - M (n + k) ω := by
          rw [show n + (k + 1) = n + k + 1 by omega]
          ring
        rwa [hstep]
      have hI := hshift_sup.integral_exp_mul_sub_le (b := fun k ↦ b (n + k)) N hbound' hlam.le
      simpa only [Function.comp_apply, φ, X, min_self, add_zero, sub_self, sub_zero] using hI
    have hreal_doob : (c : ℝ) * μ.real E ≤ ∫ ω, (φ ∘ X N) ω ∂μ := by
      have hdoob' := hdoob.trans (ENNReal.ofReal_le_ofReal hset_le)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob'
      have hint_nn : 0 ≤ ∫ ω, (φ ∘ X N) ω ∂μ :=
        integral_nonneg fun ω ↦ (Real.exp_pos (lam * X N ω)).le
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
        ENNReal.toReal_ofReal hint_nn] at hto
      exact hto
    have hmeas_le : Real.exp (lam * ε) * μ.real {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ≤
        Real.exp (lam ^ 2 * V / 2) := by
      refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub_set) (Real.exp_pos _).le).trans ?_
      exact hreal_doob.trans hmgf
    have hdiv : μ.real {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ≤
        Real.exp (lam ^ 2 * V / 2 - lam * ε) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmeas_le
    refine hdiv.trans_eq ?_
    congr 1
    dsimp only [lam]
    field_simp [hV_pos.ne']
    ring

/-- **Two-sided maximal Azuma–Hoeffding inequality**: if `M : ℕ → Ω → ℝ` is a martingale with
respect to `(ℱ, μ)` on a probability space with a.e. increment bounds
`|M (n + k + 1) - M (n + k)| ≤ b (n + k)` for all `k < N`, then for every `ε > 0`,
`μ.real {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|}` is at most
`2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2))`. -/
theorem maximal_azuma_abs [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {b : ℕ → ℝ≥0} (n N : ℕ)
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |M (n + k + 1) ω - M (n + k) ω| ≤ (b (n + k) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2)) := by
  have hsub : {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|} ⊆
      {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ∪
        {ω | ∃ k ≤ N, ε ≤ (-M) (n + k) ω - (-M) n ω} := by
    intro ω ⟨k, hkN, hk⟩
    rcases le_or_gt 0 (M (n + k) ω - M n ω) with hnn | hneg
    · exact Or.inl ⟨k, hkN, by rwa [abs_of_nonneg hnn] at hk⟩
    · exact Or.inr ⟨k, hkN, by
        rw [abs_of_neg hneg] at hk
        simp only [Pi.neg_apply]
        linarith⟩
  have hbound_neg : ∀ k < N, ∀ᵐ ω ∂μ,
      |(-M) (n + k + 1) ω - (-M) (n + k) ω| ≤ (b (n + k) : ℝ) := fun k hk ↦
    (hbound k hk).mono fun _ hω ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have h1 := maximal_azuma_upper hM n N hbound hε
  have h2 := maximal_azuma_upper hM.neg n N hbound_neg hε
  calc μ.real {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|}
      ≤ μ.real ({ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} ∪
          {ω | ∃ k ≤ N, ε ≤ (-M) (n + k) ω - (-M) n ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ k ≤ N, ε ≤ M (n + k) ω - M n ω} +
          μ.real {ω | ∃ k ≤ N, ε ≤ (-M) (n + k) ω - (-M) n ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2)) := by linarith

end MaximalAzuma

/-! ### Event-restricted martingales, martingale differences, and conditional maximal Azuma -/

section EventRestriction

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma condExp_smul_measure_ae_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c : ℝ≥0∞} (hc_top : c ≠ ⊤) {f : Ω → E} (hf : Integrable f μ) :
    (c • μ)[f | m] =ᵐ[c • μ] μ[f | m] := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top hc_top.lt_top (measure_lt_top _ _)]⟩
  have hfc : Integrable f (c • μ) := hf.smul_measure hc_top
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfc
    (fun _ _ _ ↦ (integrable_condExp (m := m) (μ := μ) (f := f)).smul_measure
      hc_top |>.integrableOn)
    (fun s hs _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    setIntegral_condExp hm hf hs]

private lemma ae_smul_measure_of_ae {c : ℝ≥0∞} {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω ∂(c • μ), p ω := by
  rw [_root_.MeasureTheory.ae_iff] at hp ⊢
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp, mul_zero]

private lemma condExp_cond_ae_eq [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set Ω} (hA : MeasurableSet[m] A) (hA_pos : μ A ≠ 0) {f : Ω → E} (hf : Integrable f μ) :
    ((μ A)⁻¹ • μ.restrict A)[f | m] =ᵐ[(μ A)⁻¹ • μ.restrict A] μ[f | m] := by
  have hc_top : (μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hA_pos
  have h1 := condExp_smul_measure_ae_eq (μ := μ.restrict A) hm hc_top hf.integrableOn
  have h2 := condExp_restrict_ae_eq_restrict hm hA hf
  exact h1.trans (ae_smul_measure_of_ae h2)

/-- **Event restriction of a shifted martingale**: if `M` is a Banach-valued martingale with respect
to `(ℱ, μ)` on a finite measure space and `A ∈ ℱ n` has `μ A ≠ 0`, then the shifted process
`k ↦ M (n + k)` is a martingale with respect to the shifted filtration `k ↦ ℱ (n + k)` under the
conditional probability measure `(μ A)⁻¹ • μ.restrict A`. -/
theorem Martingale.restrict_event [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) (hA_pos : μ A ≠ 0) :
    Martingale (fun k ↦ M (n + k))
      ⟨fun k ↦ ℱ (n + k), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij n),
        fun k ↦ ℱ.le (n + k)⟩ ((μ A)⁻¹ • μ.restrict A) := by
  refine ⟨fun k ↦ hM.stronglyMeasurable (n + k), fun s t hst ↦ ?_⟩
  have hA_s : MeasurableSet[ℱ (n + s)] A := ℱ.mono (Nat.le_add_right n s) A hA
  have hce := condExp_cond_ae_eq (ℱ.le (n + s)) hA_s hA_pos (hM.integrable (n + t))
  have hmg : μ[M (n + t) | ℱ (n + s)] =ᵐ[(μ A)⁻¹ • μ.restrict A] M (n + s) :=
    ae_smul_measure_of_ae (ae_restrict_of_ae (hM.condExp_ae_eq (Nat.add_le_add_left hst n)))
  exact hce.trans hmg

/-- **Event restriction of a shifted martingale-difference sequence**: if `d` is a Banach-valued
martingale-difference sequence with respect to `(ℱ, μ)` on a finite measure space and `A ∈ ℱ n` has
`μ A ≠ 0`, then the shifted sequence `k ↦ d (n + k)` is a martingale-difference sequence with
respect to `k ↦ ℱ (n + k)` under `(μ A)⁻¹ • μ.restrict A`. -/
theorem IsMartingaleDifference.restrict_filter [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) (hA_pos : μ A ≠ 0) :
    IsMartingaleDifference (fun k ↦ d (n + k))
      ⟨fun k ↦ ℱ (n + k), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij n),
        fun k ↦ ℱ.le (n + k)⟩ ((μ A)⁻¹ • μ.restrict A) := by
  have hc_top : (μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hA_pos
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ by simpa only [Nat.add_assoc] using hd.stronglyMeasurable_succ (n + k),
    fun k ↦ (hd.integrable (n + k)).integrableOn.smul_measure hc_top, fun k ↦ ?_⟩
  have hA_k : MeasurableSet[ℱ (n + k)] A := ℱ.mono (Nat.le_add_right n k) A hA
  have hce := condExp_cond_ae_eq (ℱ.le (n + k)) hA_k hA_pos (hd.integrable (n + k))
  have hz : μ[d (n + k) | ℱ (n + k)] =ᵐ[(μ A)⁻¹ • μ.restrict A] 0 :=
    ae_smul_measure_of_ae (ae_restrict_of_ae (hd.condExp_ae_eq_zero (n + k)))
  exact hce.trans hz

/-- **Event-restricted two-sided maximal Azuma–Hoeffding inequality**: if `M : ℕ → Ω → ℝ` is a
martingale with respect to `(ℱ, μ)` on a finite measure space, `A ∈ ℱ n`, and
`|M (n + k + 1) - M (n + k)| ≤ b (n + k)` `μ`-a.e. for all `k < N`, then for every `ε > 0`,
`μ.real (A ∩ {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|})` is at most
`μ.real A * (2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2)))`. -/
theorem maximal_azuma_abs_on_event [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {b : ℕ → ℝ≥0} (n N : ℕ)
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |M (n + k + 1) ω - M (n + k) ω| ≤ (b (n + k) : ℝ))
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) {ε : ℝ} (hε : 0 < ε) :
    μ.real (A ∩ {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|}) ≤
      μ.real A * (2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, (b (n + k) : ℝ) ^ 2))) := by
  by_cases hA0 : μ A = 0
  · have hzero : μ (A ∩ {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|}) = 0 :=
      measure_mono_null Set.inter_subset_left hA0
    simp only [Measure.real, hzero, hA0, ENNReal.toReal_zero, zero_mul, le_rfl]
  · let ν : Measure Ω := (μ A)⁻¹ • μ.restrict A
    have hν_prob : IsProbabilityMeasure ν :=
      ProbabilityTheory.cond_isProbabilityMeasure hA0
    have hM_ν := Martingale.restrict_event hM hA hA0
    have hbound_ν : ∀ k < N, ∀ᵐ ω ∂ν,
        |M (n + (0 + k + 1)) ω - M (n + (0 + k)) ω| ≤ (b (n + (0 + k)) : ℝ) := by
      intro k hk
      refine ae_smul_measure_of_ae (ae_restrict_of_ae ((hbound k hk).mono fun ω hω ↦ ?_))
      simpa only [zero_add, Nat.add_assoc] using hω
    have haz := maximal_azuma_abs (μ := ν) hM_ν (b := fun k ↦ b (n + k)) 0 N hbound_ν hε
    simp only [zero_add, add_zero] at haz
    have hν_eq : ν.real {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|} =
        (μ.real A)⁻¹ * μ.real (A ∩ {ω | ∃ k ≤ N, ε ≤ |M (n + k) ω - M n ω|}) := by
      rw [Measure.real, Measure.real, Measure.real]
      dsimp only [ν]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply' (ℱ.le n A hA),
        Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hA_real_pos : 0 < μ.real A :=
      ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    rw [hν_eq, inv_mul_le_iff₀ hA_real_pos] at haz
    exact haz

end EventRestriction

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### Deterministic block partition along `stepClock` -/

section StepBlockPartition

/-- Deterministic block index `stepBlockIndex a T n₀ k`: starting at `n₀`, each successive index
`stepBlockIndex a T n₀ (k + 1)` is the least `m > stepBlockIndex a T n₀ k` whose cumulative step
clock satisfies `stepClock a (stepBlockIndex a T n₀ k) + T ≤ stepClock a m` (defaulting to
`stepBlockIndex a T n₀ k + 1` if no such `m` exists). -/
noncomputable def stepBlockIndex (a : ℕ → ℝ) (T : ℝ) (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | k + 1 => by
    classical
    let prev := stepBlockIndex a T n₀ k
    exact if h : ∃ m : ℕ, prev < m ∧ stepClock a prev + T ≤ stepClock a m
      then Nat.find h else prev + 1

/-- Definitional expansion of `PaperLib.ProbabilityTheory.stepBlockIndex`. -/
lemma stepBlockIndex_def (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    stepBlockIndex a T n₀ k = match k with
      | 0 => n₀
      | j + 1 => by
        classical
        let prev := stepBlockIndex a T n₀ j
        exact if h : ∃ m : ℕ, prev < m ∧ stepClock a prev + T ≤ stepClock a m
          then Nat.find h else prev + 1 := by
  cases k <;> rfl

/-- At block `0`, `PaperLib.ProbabilityTheory.stepBlockIndex a T n₀ 0` equals `n₀`. -/
@[simp, grind =]
lemma stepBlockIndex_zero (a : ℕ → ℝ) (T : ℝ) (n₀ : ℕ) :
    stepBlockIndex a T n₀ 0 = n₀ := by
  rfl

private lemma stepBlockIndex_succ_def (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    stepBlockIndex a T n₀ (k + 1) =
      (by classical
        let prev := stepBlockIndex a T n₀ k
        exact if h : ∃ m : ℕ, prev < m ∧ stepClock a prev + T ≤ stepClock a m
          then Nat.find h else prev + 1) := by
  rfl

/-- Each block boundary strictly advances:
`stepBlockIndex a T n₀ k < stepBlockIndex a T n₀ (k + 1)`. -/
theorem stepBlockIndex_succ_gt (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    stepBlockIndex a T n₀ k < stepBlockIndex a T n₀ (k + 1) := by
  classical
  rw [stepBlockIndex_succ_def]
  dsimp only
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.lt_succ_self _

/-- `PaperLib.ProbabilityTheory.stepBlockIndex a T n₀` is strictly increasing in the block
index `k`. -/
theorem stepBlockIndex_strictMono (a : ℕ → ℝ) (T : ℝ) (n₀ : ℕ) :
    StrictMono (stepBlockIndex a T n₀) :=
  strictMono_nat_of_lt_succ fun k ↦ stepBlockIndex_succ_gt a T n₀ k

/-- For every `k : ℕ`, `n₀ + k ≤ stepBlockIndex a T n₀ k`. -/
theorem add_le_stepBlockIndex (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    n₀ + k ≤ stepBlockIndex a T n₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt := stepBlockIndex_succ_gt a T n₀ k
    omega

/-- For nonnegative non-summable step sizes `a`, every block spans at least `T` units of
algorithmic time:
`stepClock a (stepBlockIndex a T n₀ k) + T ≤ stepClock a (stepBlockIndex a T n₀ (k + 1))`. -/
theorem stepClock_stepBlockIndex_succ_ge {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    (T : ℝ) (n₀ k : ℕ) :
    stepClock a (stepBlockIndex a T n₀ k) + T ≤ stepClock a (stepBlockIndex a T n₀ (k + 1)) := by
  classical
  have htend : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div
  obtain ⟨m, hm⟩ := (htend.eventually_ge_atTop (stepClock a (stepBlockIndex a T n₀ k) + T) |>.and
    (eventually_gt_atTop (stepBlockIndex a T n₀ k))).exists
  have hex : ∃ m' : ℕ, stepBlockIndex a T n₀ k < m' ∧
      stepClock a (stepBlockIndex a T n₀ k) + T ≤ stepClock a m' := ⟨m, hm.2, hm.1⟩
  rw [stepBlockIndex_succ_def]
  dsimp only
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).2

/-- Cumulative lower bound along block boundaries: for nonnegative non-summable `a`,
`stepClock a n₀ + (k : ℝ) * T ≤ stepClock a (stepBlockIndex a T n₀ k)`. -/
theorem stepClock_stepBlockIndex_ge {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    (T : ℝ) (n₀ k : ℕ) :
    stepClock a n₀ + (k : ℝ) * T ≤ stepClock a (stepBlockIndex a T n₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := stepClock_stepBlockIndex_succ_ge ha_nn ha_div T n₀ k
    push_cast
    linarith

/-- Upper bound on the clock length of each block: for nonnegative non-summable `a` and `0 ≤ T`,
`stepClock a (stepBlockIndex a T n₀ (k + 1)) - stepClock a (stepBlockIndex a T n₀ k)` is at most
`T + a (stepBlockIndex a T n₀ (k + 1) - 1)`. -/
theorem stepClock_stepBlockIndex_succ_le {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 ≤ T) (n₀ k : ℕ) :
    stepClock a (stepBlockIndex a T n₀ (k + 1)) ≤
      stepClock a (stepBlockIndex a T n₀ k) + T + a (stepBlockIndex a T n₀ (k + 1) - 1) := by
  classical
  let prev := stepBlockIndex a T n₀ k
  have htend : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div
  obtain ⟨m, hm⟩ := (htend.eventually_ge_atTop (stepClock a prev + T) |>.and
    (eventually_gt_atTop prev)).exists
  have hex : ∃ m' : ℕ, prev < m' ∧ stepClock a prev + T ≤ stepClock a m' := ⟨m, hm.2, hm.1⟩
  have hnext : stepBlockIndex a T n₀ (k + 1) = Nat.find hex := by
    rw [stepBlockIndex_succ_def]; dsimp only; exact dite_eq_left hex
  have hgt : prev < Nat.find hex := (Nat.find_spec hex).1
  have hprev_succ : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel (by omega)
  have hclock_step : stepClock a (Nat.find hex) =
      stepClock a (Nat.find hex - 1) + a (Nat.find hex - 1) := by
    conv_lhs => rw [← hprev_succ]
    exact stepClock_succ a (Nat.find hex - 1)
  rw [hnext, hclock_step]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hgt) with hprev_eq | hprev_lt
  · rw [← hprev_eq]; linarith
  · have hmin := Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
    have hlt : stepClock a (Nat.find hex - 1) < stepClock a prev + T := by
      by_contra hge
      exact hmin ⟨hprev_lt, not_lt.mp hge⟩
    linarith

end StepBlockPartition

/-! ### Uniform tail-block survival inequality and log-step Kushner–Clark noise -/

section LogStepKushnerClark

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : _root_.MeasureTheory.Measure Ω}

private lemma sum_sq_le_mul_sum_of_antitone {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    {n₁ n₂ : ℕ} (hanti : ∀ i j, n₁ ≤ i → i ≤ j → a j ≤ a i) :
    ∑ j ∈ Finset.Ico n₁ n₂, a j ^ 2 ≤ a n₁ * ∑ j ∈ Finset.Ico n₁ n₂, a j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hanti n₁ j le_rfl hj.1) (ha_nn j)

private lemma tendsto_zero_of_mul_log_zero {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_log : Tendsto (fun n : ℕ ↦ a n * Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ a n * Real.log (n : ℝ)) ?_ ha_log
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_of_nonneg (ha_pos n).le]
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have hle : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (ha_pos n).le

private lemma exists_block_bound_index {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_anti : ∀ᶠ n in atTop, ∀ m ≥ n, a m ≤ a n)
    (ha_log : Tendsto (fun n : ℕ ↦ a n * Real.log (n : ℝ)) atTop (𝓝 0))
    {T : ℝ} (hT : 1 ≤ T) {c : ℝ} (hc : 0 < c) :
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧
      (∀ i j, N₁ ≤ i → i ≤ j → a j ≤ a i) ∧
      (∀ n ≥ N₁, a n ≤ 1) ∧
      (∀ n ≥ N₁, a n * Real.log (n : ℝ) ≤ c / (2 * (4 * T))) := by
  have ha_zero := tendsto_zero_of_mul_log_zero ha_pos ha_log
  have h_pos_rhs : 0 < c / (2 * (4 * T)) := div_pos hc (by positivity)
  have h1 : ∀ᶠ n in atTop, a n ≤ 1 :=
    (ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have h2 : ∀ᶠ n in atTop, a n * Real.log (n : ℝ) ≤ c / (2 * (4 * T)) :=
    (ha_log.eventually (gt_mem_nhds h_pos_rhs)).mono fun _ hn ↦ hn.le
  obtain ⟨N₁, hN₁⟩ := ((eventually_ge_atTop 3).and (ha_anti.and (h1.and h2))).exists_forall_of_atTop
  refine ⟨N₁, (hN₁ N₁ le_rfl).1, fun i j hi hij ↦ (hN₁ i hi).2.1 j hij,
    fun n hn ↦ (hN₁ n hn).2.2.1, fun n hn ↦ (hN₁ n hn).2.2.2⟩

private lemma exp_neg_div_le_inv_sq {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    {T c : ℝ} (hT : 1 ≤ T) {n₀ N₁ : ℕ} (hN₁ : 3 ≤ N₁) (hn₀ : N₁ ≤ n₀)
    (hanti : ∀ i j, N₁ ≤ i → i ≤ j → a j ≤ a i)
    (ha1 : ∀ n ≥ N₁, a n ≤ 1)
    (halog : ∀ n ≥ N₁, a n * Real.log (n : ℝ) ≤ c / (2 * (4 * T)))
    (ha_div : ¬ Summable a) (k : ℕ) :
    let m₁ := stepBlockIndex a T n₀ k
    let m₂ := stepBlockIndex a T n₀ (k + 2)
    Real.exp (-c / ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2) ≤ ((m₁ : ℝ) ^ 2)⁻¹ := by
  intro m₁ m₂
  have hm₁_ge_n₀ : n₀ ≤ m₁ := by
    simpa only [stepBlockIndex_zero] using
      (stepBlockIndex_strictMono a T n₀).monotone (Nat.zero_le k)
  have hm₁_ge : N₁ ≤ m₁ := hn₀.trans hm₁_ge_n₀
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by
    have : 3 ≤ m₁ := hN₁.trans hm₁_ge
    positivity
  have hm₁_le_m₂ : m₁ ≤ m₂ := (stepBlockIndex_strictMono a T n₀).monotone (Nat.le_add_right k 2)
  have hsum_le : ∑ j ∈ Finset.Ico m₁ m₂, a j ≤ 4 * T := by
    rw [← stepClock_sub_of_le hm₁_le_m₂]
    have hstep1 := stepClock_stepBlockIndex_succ_le (fun n ↦ (ha_pos n).le) ha_div
      (by linarith : 0 ≤ T) n₀ k
    have hstep2 := stepClock_stepBlockIndex_succ_le (fun n ↦ (ha_pos n).le) ha_div
      (by linarith : 0 ≤ T) n₀ (k + 1)
    have ha_k1 : a (stepBlockIndex a T n₀ (k + 1) - 1) ≤ 1 := by
      refine ha1 _ ?_
      have hgt := stepBlockIndex_succ_gt a T n₀ k
      omega
    have ha_k2 : a (stepBlockIndex a T n₀ (k + 1 + 1) - 1) ≤ 1 := by
      refine ha1 _ ?_
      have hgt1 := stepBlockIndex_succ_gt a T n₀ k
      have hgt2 := stepBlockIndex_succ_gt a T n₀ (k + 1)
      omega
    dsimp only [m₁, m₂]
    have hidx : k + 2 = k + 1 + 1 := rfl
    rw [hidx]
    linarith
  have hvar_pos : 0 < ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 := by
    have hmem : m₁ ∈ Finset.Ico m₁ m₂ :=
      Finset.mem_Ico.mpr ⟨le_rfl, (stepBlockIndex_strictMono a T n₀) (by omega)⟩
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (a j)) ⟨m₁, hmem, sq_pos_of_pos (ha_pos m₁)⟩
  have hvar_le : ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 ≤ a m₁ * (4 * T) := by
    have h1 := sum_sq_le_mul_sum_of_antitone (n₂ := m₂) (fun n ↦ (ha_pos n).le)
      (fun i j hi hij ↦ hanti i j (hm₁_ge.trans hi) hij)
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (ha_pos m₁).le)
  have hexp_le : -c / ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 ≤ -2 * Real.log (m₁ : ℝ) := by
    have hlog_bd := halog m₁ hm₁_ge
    have h2 : 2 * Real.log (m₁ : ℝ) * (a m₁ * (4 * T)) ≤ c := by
      have h4T : 0 < 2 * (4 * T) := by positivity
      have hmul := (le_div_iff₀ h4T).mp hlog_bd
      linarith
    have h3 : 2 * Real.log (m₁ : ℝ) * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 ≤ c := by
      have hlog_nn : 0 ≤ Real.log (m₁ : ℝ) := Real.log_nonneg (by
        have : 3 ≤ m₁ := hN₁.trans hm₁_ge
        exact_mod_cast (by omega : 1 ≤ m₁))
      exact (mul_le_mul_of_nonneg_left hvar_le (mul_nonneg zero_le_two hlog_nn)).trans h2
    rw [div_le_iff₀ hvar_pos]
    linarith
  calc Real.exp (-c / ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2)
      ≤ Real.exp (-2 * Real.log (m₁ : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = ((m₁ : ℝ) ^ 2)⁻¹ := by
        rw [neg_mul, Real.exp_neg, show (2 : ℝ) * Real.log (m₁ : ℝ) =
          Real.log ((m₁ : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (sq_pos_of_pos hm₁_pos)]

private lemma window_subset_block_union {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) {T ε : ℝ} {M : ℕ}
    {d : ℕ → Ω → E} :
    {ω | ∃ n ≥ M, ∃ m ≥ n, stepClock a m ≤ stepClock a n + T ∧
      ε ≤ ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖} ⊆
      ⋃ k : ℕ, {ω | ∃ r ≤ stepBlockIndex a T M (k + 2) - stepBlockIndex a T M k,
        ε / 2 ≤ ‖∑ j ∈ Finset.Ico (stepBlockIndex a T M k) (stepBlockIndex a T M k + r),
          a j • d j ω‖} := by
  intro ω ⟨n, hnM, m, hnm, hclock, hnorm⟩
  have hgt_ex : ∃ k : ℕ, n < stepBlockIndex a T M (k + 1) := by
    refine ⟨n, ?_⟩
    have h := add_le_stepBlockIndex a T M (n + 1)
    omega
  classical
  let k := Nat.find hgt_ex
  have hk_lt : n < stepBlockIndex a T M (k + 1) := Nat.find_spec hgt_ex
  have hk_le : stepBlockIndex a T M k ≤ n := by
    cases hk : k with
    | zero => simpa only [stepBlockIndex_zero] using hnM
    | succ j =>
      have hj_lt : j < Nat.find hgt_ex := by omega
      exact not_lt.mp (Nat.find_min hgt_ex hj_lt)
  have hm_le : m ≤ stepBlockIndex a T M (k + 2) := by
    by_contra hm_gt
    have hlt_m : stepBlockIndex a T M (k + 2) < m := not_le.mp hm_gt
    have hclock_lt_n : stepClock a n < stepClock a (stepBlockIndex a T M (k + 1)) :=
      stepClock_strictMono ha_pos hk_lt
    have hstep := stepClock_stepBlockIndex_succ_ge (fun j ↦ (ha_pos j).le) ha_div T M (k + 1)
    have hclock_m : stepClock a (stepBlockIndex a T M (k + 2)) < stepClock a m :=
      stepClock_strictMono ha_pos hlt_m
    linarith
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  let m₁ := stepBlockIndex a T M k
  have hsplit : ∑ j ∈ Finset.Ico n m, a j • d j ω =
      (∑ j ∈ Finset.Ico m₁ m, a j • d j ω) - ∑ j ∈ Finset.Ico m₁ n, a j • d j ω := by
    have h := Finset.sum_Ico_consecutive (f := fun j ↦ a j • d j ω) hk_le hnm
    exact eq_sub_of_add_eq' h
  have htri : ε ≤ ‖∑ j ∈ Finset.Ico m₁ m, a j • d j ω‖ + ‖∑ j ∈ Finset.Ico m₁ n, a j • d j ω‖ := by
    rw [hsplit] at hnorm
    exact hnorm.trans (norm_sub_le _ _)
  rcases le_or_gt (ε / 2) ‖∑ j ∈ Finset.Ico m₁ m, a j • d j ω‖ with h1 | h1
  · refine ⟨m - m₁, Nat.sub_le_sub_right hm_le m₁, ?_⟩
    rwa [Nat.add_sub_of_le (hk_le.trans hnm)]
  · refine ⟨n - m₁, Nat.sub_le_sub_right (hk_lt.le.trans
        ((stepBlockIndex_strictMono a T M).monotone (Nat.le_succ (k + 1)))) m₁, ?_⟩
    rw [Nat.add_sub_of_le hk_le]
    linarith

private lemma isMartingaleDifference_coord [Fintype ι] {ℱ : _root_.MeasureTheory.Filtration ℕ mΩ}
    {d : ℕ → Ω → (ι → ℝ)} (hd : _root_.MeasureTheory.IsMartingaleDifference d ℱ μ) (i : ι) :
    _root_.MeasureTheory.IsMartingaleDifference (fun k ω ↦ d k ω i) ℱ μ := by
  let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  rw [_root_.MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun k ↦ proj.continuous.comp_stronglyMeasurable (hd.stronglyMeasurable_succ k),
    fun k ↦ proj.integrable_comp (hd.integrable k), fun k ↦ ?_⟩
  have hcomm := proj.comp_condExp_comm (m := ℱ k) (hd.integrable k)
  filter_upwards [hcomm, hd.condExp_ae_eq_zero k] with ω hc hz
  change μ[proj ∘ d k | ℱ k] ω = 0
  rw [← hc, Function.comp_apply, hz, Pi.zero_apply, map_zero]

private lemma measureReal_block_sup_pi_le [_root_.MeasureTheory.IsFiniteMeasure μ] [Fintype ι]
    {ℱ : _root_.MeasureTheory.Filtration ℕ mΩ} {d : ℕ → Ω → (ι → ℝ)}
    (hd : _root_.MeasureTheory.IsMartingaleDifference d ℱ μ)
    {C : ℝ} (hC : 0 < C) (hd_bdd : ∀ k ω i, |d k ω i| ≤ C)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    {M m₁ m₂ : ℕ} (hMm₁ : M ≤ m₁)
    {A : Set Ω} (hA : MeasurableSet[ℱ M] A) {δ : ℝ} (hδ : 0 < δ) :
    μ.real (A ∩ {ω | ∃ r ≤ m₂ - m₁,
      δ ≤ ‖∑ j ∈ Finset.Ico m₁ (m₁ + r), a j • d j ω‖}) ≤
      μ.real A * (2 * (Fintype.card ι : ℝ) *
        Real.exp (-δ ^ 2 / (2 * C ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2))) := by
  let E : Set Ω := {ω | ∃ r ≤ m₂ - m₁, δ ≤ ‖∑ j ∈ Finset.Ico m₁ (m₁ + r), a j • d j ω‖}
  let Ei : ι → Set Ω := fun i ↦
    {ω | ∃ r ≤ m₂ - m₁, δ ≤ |∑ j ∈ Finset.Ico m₁ (m₁ + r), a j * d j ω i|}
  have hsub : A ∩ E ⊆ ⋃ i : ι, (A ∩ Ei i) := by
    intro ω ⟨hωA, r, hr, hnorm⟩
    have hex : ∃ i : ι, δ ≤ |∑ j ∈ Finset.Ico m₁ (m₁ + r), a j * d j ω i| := by
      by_contra hall
      push Not at hall
      have hlt : ‖∑ j ∈ Finset.Ico m₁ (m₁ + r), a j • d j ω‖ < δ := by
        rw [pi_norm_lt_iff hδ]
        intro i
        simpa only [Real.norm_eq_abs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall i
      linarith
    obtain ⟨i, hi⟩ := hex
    exact Set.mem_iUnion.mpr ⟨i, hωA, r, hr, hi⟩
  have hunion : μ.real (A ∩ E) ≤ ∑ i : ι, μ.real (A ∩ Ei i) := by
    have h1 : μ.real (A ∩ E) ≤ μ.real (⋃ i : ι, (A ∩ Ei i)) :=
      _root_.MeasureTheory.measureReal_mono hsub
    have h2 : μ.real (⋃ i : ι, (A ∩ Ei i)) ≤ ∑ i : ι, μ.real (A ∩ Ei i) := by
      rw [show (⋃ i : ι, (A ∩ Ei i)) = ⋃ i ∈ (Finset.univ : Finset ι), (A ∩ Ei i) by simp]
      exact _root_.MeasureTheory.measureReal_biUnion_finset_le _ _
    exact h1.trans h2
  have hcoord : ∀ i : ι, μ.real (A ∩ Ei i) ≤
      μ.real A * (2 * Real.exp (-δ ^ 2 / (2 * C ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2))) := by
    intro i
    let d_i : ℕ → Ω → ℝ := fun k ω ↦ a k * d k ω i
    have hd_i : _root_.MeasureTheory.IsMartingaleDifference d_i ℱ μ := by
      simpa only [d_i, smul_eq_mul] using (isMartingaleDifference_coord hd i).smul_deterministic a
    let S_i : ℕ → Ω → ℝ := _root_.MeasureTheory.martingaleSum d_i
    have hS_mg : _root_.MeasureTheory.Martingale S_i ℱ μ := hd_i.martingale_martingaleSum
    let b : ℕ → ℝ≥0 := fun k ↦ ⟨a k * C, mul_nonneg (ha_pos k).le hC.le⟩
    have hbound : ∀ k < m₂ - m₁, ∀ᵐ ω ∂μ,
        |S_i (m₁ + k + 1) ω - S_i (m₁ + k) ω| ≤ (b (m₁ + k) : ℝ) := fun k _ ↦
      _root_.MeasureTheory.ae_of_all _ fun ω ↦ by
        simp only [S_i, _root_.MeasureTheory.martingaleSum_succ, add_sub_cancel_left, d_i, b,
          abs_mul, abs_of_pos (ha_pos _)]
        exact mul_le_mul_of_nonneg_left (hd_bdd (m₁ + k) ω i) (ha_pos _).le
    have hA_m₁ : MeasurableSet[ℱ m₁] A := ℱ.mono hMm₁ A hA
    have haz := PaperLib.MeasureTheory.maximal_azuma_abs_on_event
      hS_mg m₁ (m₂ - m₁) hbound hA_m₁ hδ
    have hset_eq : Ei i = {ω | ∃ k ≤ m₂ - m₁, δ ≤ |S_i (m₁ + k) ω - S_i m₁ ω|} := by
      ext ω
      simp only [Ei, Set.mem_ofPred_eq]
      refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
      rw [_root_.MeasureTheory.martingaleSum_sub_of_le d_i (Nat.le_add_right m₁ r)]
    have hsum_eq : ∑ k ∈ Finset.range (m₂ - m₁), (b (m₁ + k) : ℝ) ^ 2 =
        C ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (a (m₁ + k) * C) ^ 2 = C ^ 2 * a (m₁ + k) ^ 2
      ring
    rw [hset_eq]
    refine haz.trans_eq ?_
    rw [hsum_eq]
    ring_nf
  calc μ.real (A ∩ E)
      ≤ ∑ i : ι, μ.real (A ∩ Ei i) := hunion
    _ ≤ ∑ _i : ι, μ.real A *
          (2 * Real.exp (-δ ^ 2 / (2 * C ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = μ.real A * (2 * (Fintype.card ι : ℝ) *
          Real.exp (-δ ^ 2 / (2 * C ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Uniform tail-block survival inequality on `ℱ M`-measurable events**: let `ι` be finite,
let `d : ℕ → Ω → (ι → ℝ)` be a uniformly bounded martingale-difference sequence (`|d k ω i| ≤ C`),
and let `a : ℕ → ℝ` be a positive, eventually antitone, non-summable step-size schedule satisfying
`a n * Real.log n → 0`. Then for any `T ≥ 1`, `ε > 0`, and `η > 0`, there exists `N₀ : ℕ` such
that for every `M ≥ N₀` and every `A ∈ ℱ M`,
`μ.real (A ∩ {ω | ∃ n ≥ M, ∃ m ≥ n, stepClock a m ≤ stepClock a n + T ∧`
`ε ≤ ‖∑ j ∈ Ico n m, a j • d j ω‖}) ≤ η * μ.real A`. -/
theorem measureReal_window_noise_le_on_event [_root_.MeasureTheory.IsFiniteMeasure μ] [Fintype ι]
    {ℱ : _root_.MeasureTheory.Filtration ℕ mΩ} {d : ℕ → Ω → (ι → ℝ)}
    (hd : _root_.MeasureTheory.IsMartingaleDifference d ℱ μ)
    {C : ℝ} (hd_bdd : ∀ k ω i, |d k ω i| ≤ C)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_anti : ∀ᶠ n in atTop, ∀ m ≥ n, a m ≤ a n)
    (ha_div : ¬ Summable a)
    (ha_log : Tendsto (fun n : ℕ ↦ a n * Real.log (n : ℝ)) atTop (𝓝 0))
    {T ε η : ℝ} (hT : 1 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ M ≥ N₀, ∀ A : Set Ω, MeasurableSet[ℱ M] A →
      μ.real (A ∩ {ω | ∃ n ≥ M, ∃ m ≥ n, stepClock a m ≤ stepClock a n + T ∧
        ε ≤ ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖}) ≤ η * μ.real A := by
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  have hd_bdd' : ∀ k ω i, |d k ω i| ≤ C' := fun k ω i ↦ (hd_bdd k ω i).trans (le_max_left C 1)
  let c : ℝ := (ε / 2) ^ 2 / (2 * C' ^ 2)
  have hc_pos : 0 < c := by positivity
  obtain ⟨N₁, hN₁, hanti, ha1, halog⟩ :=
    exists_block_bound_index ha_pos ha_anti ha_log hT hc_pos
  have hsum_inv_sq : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ((k + N : ℕ) : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_sum_nat_add (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)
  have hK_pos : 0 < 2 * (Fintype.card ι : ℝ) + 1 := by positivity
  have htarget : 0 < η / (2 * (Fintype.card ι : ℝ) + 1) := div_pos hη hK_pos
  obtain ⟨N₂, hN₂⟩ := (htail_zero.eventually (gt_mem_nhds htarget)).exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun M hM A hA ↦ ?_⟩
  have hMN₁ : N₁ ≤ M := (le_max_left N₁ N₂).trans hM
  have hMN₂ : N₂ ≤ M := (le_max_right N₁ N₂).trans hM
  let W : Set Ω := {ω | ∃ n ≥ M, ∃ m ≥ n, stepClock a m ≤ stepClock a n + T ∧
    ε ≤ ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖}
  let B : ℕ → Set Ω := fun k ↦
    {ω | ∃ r ≤ stepBlockIndex a T M (k + 2) - stepBlockIndex a T M k,
      ε / 2 ≤ ‖∑ j ∈ Finset.Ico (stepBlockIndex a T M k) (stepBlockIndex a T M k + r),
        a j • d j ω‖}
  have hsub : A ∩ W ⊆ ⋃ k : ℕ, (A ∩ B k) := by
    intro ω ⟨hωA, hωW⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (window_subset_block_union ha_pos ha_div hωW)
    exact Set.mem_iUnion.mpr ⟨k, hωA, hk⟩
  have hblock : ∀ k : ℕ, μ.real (A ∩ B k) ≤
      μ.real A * (2 * (Fintype.card ι : ℝ)) * (((k + M : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    let m₁ := stepBlockIndex a T M k
    let m₂ := stepBlockIndex a T M (k + 2)
    have hMm₁ : M ≤ m₁ := by
      simpa only [stepBlockIndex_zero] using
        (stepBlockIndex_strictMono a T M).monotone (Nat.zero_le k)
    have h1 :=
      measureReal_block_sup_pi_le hd hC'_pos hd_bdd' ha_pos hMm₁ (m₂ := m₂) hA (half_pos hε)
    have hexp_eq : -((ε / 2) ^ 2) / (2 * C' ^ 2 * ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2) =
        -c / ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2 := by
      dsimp only [c]
      rw [neg_div, neg_div, div_div]
    have h2 := exp_neg_div_le_inv_sq ha_pos hT hN₁ hMN₁ hanti ha1 halog ha_div k
    have hm₁_ge : k + M ≤ m₁ := by
      have := add_le_stepBlockIndex a T M k
      omega
    have hm₁_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by
      have : 3 ≤ k + M := by omega
      positivity
    have h3 : ((m₁ : ℝ) ^ 2)⁻¹ ≤ (((k + M : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine inv_anti₀ (sq_pos_of_pos hm₁_pos) ?_
      have hcast : ((k + M : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_ge
      nlinarith
    calc μ.real (A ∩ B k)
        ≤ μ.real A * (2 * (Fintype.card ι : ℝ) *
            Real.exp (-c / ∑ j ∈ Finset.Ico m₁ m₂, a j ^ 2)) := by
          simpa only [B, hexp_eq] using h1
      _ ≤ μ.real A * (2 * (Fintype.card ι : ℝ) * ((m₁ : ℝ) ^ 2)⁻¹) := by
          gcongr
      _ ≤ μ.real A * (2 * (Fintype.card ι : ℝ)) * (((k + M : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsum_tail : Summable (fun k : ℕ ↦
      μ.real A * (2 * (Fintype.card ι : ℝ)) * (((k + M : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff M).mpr hsum_inv_sq).mul_left _
  have hsum_AB : Summable (fun k : ℕ ↦ μ.real (A ∩ B k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ _root_.MeasureTheory.measureReal_nonneg) hblock hsum_tail
  have hle_tsum : μ.real (A ∩ W) ≤ ∑' k : ℕ, μ.real (A ∩ B k) := by
    have hle_enn : μ (A ∩ W) ≤ ∑' k : ℕ, μ (A ∩ B k) :=
      (_root_.MeasureTheory.measure_mono hsub).trans (_root_.MeasureTheory.measure_iUnion_le _)
    have hne_top : (∑' k : ℕ, μ (A ∩ B k)) ≠ ⊤ := by
      have heq : (∑' k : ℕ, μ (A ∩ B k)) =
          ENNReal.ofReal (∑' k : ℕ, μ.real (A ∩ B k)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ _root_.MeasureTheory.measureReal_nonneg) hsum_AB]
        refine tsum_congr fun k ↦ ?_
        rw [_root_.MeasureTheory.Measure.real,
          ENNReal.ofReal_toReal (_root_.MeasureTheory.measure_ne_top μ _)]
      rw [heq]
      exact ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hne_top hle_enn
    rw [ENNReal.tsum_toReal_eq (fun k ↦ _root_.MeasureTheory.measure_ne_top μ _)] at hto
    exact hto
  have htsum_le : ∑' k : ℕ, μ.real (A ∩ B k) ≤
      μ.real A * (2 * (Fintype.card ι : ℝ)) * ∑' k : ℕ, (((k + M : ℕ) : ℝ) ^ 2)⁻¹ := by
    calc ∑' k : ℕ, μ.real (A ∩ B k)
        ≤ ∑' k : ℕ, μ.real A * (2 * (Fintype.card ι : ℝ)) * (((k + M : ℕ) : ℝ) ^ 2)⁻¹ :=
          hsum_AB.tsum_le_tsum hblock hsum_tail
      _ = μ.real A * (2 * (Fintype.card ι : ℝ)) * ∑' k : ℕ, (((k + M : ℕ) : ℝ) ^ 2)⁻¹ :=
          tsum_mul_left
  have htail_lt : ∑' k : ℕ, (((k + M : ℕ) : ℝ) ^ 2)⁻¹ ≤ η / (2 * (Fintype.card ι : ℝ) + 1) := by
    have hlt := hN₂ M hMN₂
    simpa only [inv_pow] using hlt.le
  have hcard_le : (2 * (Fintype.card ι : ℝ)) * (η / (2 * (Fintype.card ι : ℝ) + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hK_pos]
    nlinarith
  calc μ.real (A ∩ W)
      ≤ μ.real A * (2 * (Fintype.card ι : ℝ)) * ∑' k : ℕ, (((k + M : ℕ) : ℝ) ^ 2)⁻¹ :=
        hle_tsum.trans htsum_le
    _ ≤ μ.real A * (2 * (Fintype.card ι : ℝ)) * (η / (2 * (Fintype.card ι : ℝ) + 1)) := by
        gcongr
    _ = μ.real A * ((2 * (Fintype.card ι : ℝ)) * (η / (2 * (Fintype.card ι : ℝ) + 1))) := by
        ring
    _ ≤ μ.real A * η := by gcongr
    _ = η * μ.real A := mul_comm _ _

/-- **Almost-sure Kushner–Clark noise theorem under logarithmic step-size decay**: let `ι` be
finite, let `d : ℕ → Ω → (ι → ℝ)` be a uniformly bounded martingale-difference sequence
(`|d k ω i| ≤ C`), and let `a : ℕ → ℝ` be a positive, eventually antitone, non-summable step-size
schedule satisfying `a n * Real.log n → 0`. Then `IsKushnerClarkNoise a (fun k ↦ d k ω)` holds
for `μ`-almost every `ω`. -/
theorem ae_isKushnerClarkNoise_of_bdd_log [_root_.MeasureTheory.IsFiniteMeasure μ] [Fintype ι]
    {ℱ : _root_.MeasureTheory.Filtration ℕ mΩ} {d : ℕ → Ω → (ι → ℝ)}
    (hd : _root_.MeasureTheory.IsMartingaleDifference d ℱ μ)
    {C : ℝ} (hd_bdd : ∀ k ω i, |d k ω i| ≤ C)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_anti : ∀ᶠ n in atTop, ∀ m ≥ n, a m ≤ a n)
    (ha_div : ¬ Summable a)
    (ha_log : Tendsto (fun n : ℕ ↦ a n * Real.log (n : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, IsKushnerClarkNoise a (fun k ↦ d k ω) := by
  have hsingle : ∀ (T ε : ℝ), 1 ≤ T → 0 < ε →
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
        stepClock a m ≤ stepClock a n + T → ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖ < ε := by
    intro T ε hT hε
    let bad : ℕ → Set Ω := fun N ↦
      {ω | ∃ n ≥ N, ∃ m ≥ n, stepClock a m ≤ stepClock a n + T ∧
        ε ≤ ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖}
    have hzero : μ (⋂ N : ℕ, bad N) = 0 := by
      have hreal_le : ∀ η > 0, μ.real (⋂ N : ℕ, bad N) ≤ η * μ.real Set.univ := by
        intro η hη
        obtain ⟨N₀, hN₀⟩ := measureReal_window_noise_le_on_event hd hd_bdd ha_pos ha_anti ha_div
          ha_log hT hε hη
        have hsub : (⋂ N : ℕ, bad N) ⊆ Set.univ ∩ bad N₀ := by
          intro ω hω
          exact ⟨Set.mem_univ ω, Set.mem_iInter.mp hω N₀⟩
        exact (_root_.MeasureTheory.measureReal_mono hsub).trans
          (hN₀ N₀ le_rfl Set.univ MeasurableSet.univ)
      have hreal_zero : μ.real (⋂ N : ℕ, bad N) = 0 := by
        refine le_antisymm ?_ _root_.MeasureTheory.measureReal_nonneg
        by_contra hpos
        push Not at hpos
        have hpos_univ : 0 < μ.real Set.univ + 1 := by
          have : 0 ≤ μ.real Set.univ := _root_.MeasureTheory.measureReal_nonneg
          linarith
        have hle := hreal_le (μ.real (⋂ N : ℕ, bad N) / (2 * (μ.real Set.univ + 1))) (by positivity)
        have hlt : μ.real (⋂ N : ℕ, bad N) / (2 * (μ.real Set.univ + 1)) * μ.real Set.univ <
            μ.real (⋂ N : ℕ, bad N) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [_root_.MeasureTheory.measureReal_nonneg (μ := μ) (s := Set.univ)]
        linarith
      rw [_root_.MeasureTheory.Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
      exact hreal_zero.resolve_right (_root_.MeasureTheory.measure_ne_top μ _)
    have hae : ∀ᵐ ω ∂μ, ω ∉ ⋂ N : ℕ, bad N := by
      rw [_root_.MeasureTheory.ae_iff]
      convert hzero using 2
      ext ω
      simp
    filter_upwards [hae] with ω hω
    simp only [Set.mem_iInter, not_forall] at hω
    obtain ⟨N, hN⟩ := hω
    refine ⟨N, fun n hn m hnm hclock ↦ ?_⟩
    by_contra hge
    exact hN ⟨n, hn, m, hnm, hclock, not_lt.mp hge⟩
  have hcount : ∀ᵐ ω ∂μ, ∀ (p q : ℕ), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
      stepClock a m ≤ stepClock a n + ((p : ℝ) + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • d j ω‖ < 1 / ((q : ℝ) + 1) := by
    rw [_root_.MeasureTheory.ae_all_iff]
    intro p
    rw [_root_.MeasureTheory.ae_all_iff]
    intro q
    exact hsingle ((p : ℝ) + 1) (1 / ((q : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) p])
      (by positivity)
  filter_upwards [hcount] with ω hω
  rw [isKushnerClarkNoise_iff]
  intro T _hT ε hε
  obtain ⟨p, hp⟩ := exists_nat_gt T
  obtain ⟨q, hq⟩ := exists_nat_gt ε⁻¹
  obtain ⟨N, hN⟩ := hω p q
  refine ⟨N, fun n hn m hnm hclock ↦ ?_⟩
  have hclock' : stepClock a m ≤ stepClock a n + ((p : ℝ) + 1) := by linarith
  have hq_inv : 1 / ((q : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (q : ℝ) * ε := by
      have := mul_lt_mul_of_pos_right hq hε
      rwa [inv_mul_cancel₀ hε.ne'] at this
    linarith
  exact (hN n hn m hnm hclock').trans hq_inv

end LogStepKushnerClark

end PaperLib.ProbabilityTheory

/-! ### Non-vacuity and concrete schedule witnesses -/

namespace PaperLib.MeasureTheory

section MaximalAzumaWitness

private noncomputable def qsCoinMeasure : Measure Bool :=
  _root_.ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private def qsCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0 <;> simp [hn]

/-- Concrete fair-coin `[Nontrivial]` witness on `Bool` for
`PaperLib.MeasureTheory.maximal_azuma_abs`: a non-constant Rademacher martingale `M 0 = 0`,
`M (k + 1) b = if b then 1 else -1` with unit increment bound satisfies the two-sided maximal
Azuma–Hoeffding tail inequality with strictly positive exceedance probability
`1 = μ.real {ω | ∃ k ≤ 1, 1 ≤ |M k ω - M 0 ω|}`. -/
private theorem exists_nontrivial_maximal_azuma_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 1 true ≠ M 1 false ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |M (0 + k + 1) ω - M (0 + k) ω| ≤ (1 : ℝ)) ∧
      0 < μ.real {ω | ∃ k ≤ 1, (1 : ℝ) ≤ |M (0 + k) ω - M 0 ω|} ∧
      μ.real {ω | ∃ k ≤ 1, (1 : ℝ) ≤ |M (0 + k) ω - M 0 ω|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * ∑ _k ∈ Finset.range 1, ((1 : ℝ≥0) : ℝ) ^ 2)) := by
  have _ : IsProbabilityMeasure qsCoinMeasure := by
    dsimp only [qsCoinMeasure]
    infer_instance
  let M : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 1 else -1
  have hadp : StronglyAdapted qsCoinFiltration M := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (M 0)
      have h0 : M 0 = fun _ ↦ (0 : ℝ) := rfl
      rw [h0]; exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable (M (k + 1))
      exact (measurable_of_finite _).stronglyMeasurable
  have hint : ∀ n, Integrable (M n) qsCoinMeasure := fun _ ↦
    _root_.ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hsub : Submartingale M qsCoinFiltration qsCoinMeasure := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[qsCoinMeasure] qsCoinMeasure[fun ω ↦ M 1 ω - M 0 ω | ⊥]
      have hconst : qsCoinMeasure[fun ω ↦ M 1 ω - M 0 ω | ⊥] =
          fun _ ↦ ∫ ω, (M 1 ω - M 0 ω) ∂qsCoinMeasure := by simp [condExp_bot]
      rw [hconst]
      have hval : ∫ ω, (M 1 ω - M 0 ω) ∂qsCoinMeasure = 0 := by
        simp only [M, ↓reduceIte, one_ne_zero, sub_zero]
        dsimp only [qsCoinMeasure]
        rw [_root_.ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]; exact EventuallyLE.rfl
    | succ k =>
      have h0 : M (k + 1 + 1) - M (k + 1) = 0 := by ext b; simp [M]
      change (0 : Bool → ℝ) ≤ᵐ[qsCoinMeasure]
        qsCoinMeasure[M (k + 1 + 1) - M (k + 1) | qsCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hsup : Supermartingale M qsCoinFiltration qsCoinMeasure := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[qsCoinMeasure] qsCoinMeasure[fun ω ↦ M 0 ω - M 1 ω | ⊥]
      have hconst : qsCoinMeasure[fun ω ↦ M 0 ω - M 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (M 0 ω - M 1 ω) ∂qsCoinMeasure := by simp [condExp_bot]
      rw [hconst]
      have hval : ∫ ω, (M 0 ω - M 1 ω) ∂qsCoinMeasure = 0 := by
        simp only [M, ↓reduceIte, one_ne_zero, zero_sub]
        dsimp only [qsCoinMeasure]
        rw [_root_.ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]; exact EventuallyLE.rfl
    | succ k =>
      have h0 : M (k + 1) - M (k + 1 + 1) = 0 := by ext b; simp [M]
      change (0 : Bool → ℝ) ≤ᵐ[qsCoinMeasure]
        qsCoinMeasure[M (k + 1) - M (k + 1 + 1) | qsCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hM : Martingale M qsCoinFiltration qsCoinMeasure := martingale_iff.mpr ⟨hsup, hsub⟩
  have hbound : ∀ k < 1, ∀ᵐ ω ∂qsCoinMeasure, |M (0 + k + 1) ω - M (0 + k) ω| ≤ (1 : ℝ) := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ae_of_all _ fun b ↦ by cases b <;> norm_num [M]
  have huniv : {ω : Bool | ∃ k ≤ 1, (1 : ℝ) ≤ |M (0 + k) ω - M 0 ω|} = Set.univ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨1, le_rfl, ?_⟩
    cases b <;> norm_num [M]
  refine ⟨qsCoinMeasure, qsCoinFiltration, M, inferInstance, hM, by norm_num [M], hbound, ?_, ?_⟩
  · rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
  · exact maximal_azuma_abs hM (b := fun _ ↦ (1 : ℝ≥0)) 0 1 hbound zero_lt_one

end MaximalAzumaWitness

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

section ScheduleWitness

/-- The shifted harmonic step-size schedule `n ↦ 1 / ((n : ℝ) + 2)` satisfies
`(1 / ((n : ℝ) + 2)) * Real.log (n : ℝ) → 0` as `n → ∞`. -/
theorem tendsto_one_div_add_two_mul_log_zero :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine (hlog.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.rpow_one]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) ?_ hnat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hlog_nn), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left hlog_nn hn_pos (by linarith)

/-- Concrete slow step-size witness for
`PaperLib.ProbabilityTheory.measureReal_window_noise_le_on_event` and
`PaperLib.ProbabilityTheory.ae_isKushnerClarkNoise_of_bdd_log`: the schedule
`a n = 1 / ((n : ℝ) + 2)` is strictly positive, antitone, non-summable, and satisfies
`a n * Real.log n → 0`. -/
private theorem exists_nontrivial_log_step_schedule_witness :
    ∃ a : ℕ → ℝ,
      (∀ n, 0 < a n) ∧
      (∀ᶠ n in atTop, ∀ m ≥ n, a m ≤ a n) ∧
      ¬ Summable a ∧
      Tendsto (fun n : ℕ ↦ a n * Real.log (n : ℝ)) atTop (𝓝 0) ∧
      a 0 ≠ a 1 := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ha_poly : a = polyStepSize 1 2 1 := by
    ext n; simp only [a, polyStepSize_apply, Real.rpow_one]
  refine ⟨a, fun n ↦ by dsimp only [a]; positivity,
    Eventually.of_forall fun n m hnm ↦ by
      dsimp only [a]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr),
    by rw [ha_poly]; exact (isRobbinsMonroStepSize_polyStepSize_one one_pos two_pos).not_summable,
    tendsto_one_div_add_two_mul_log_zero,
    by dsimp only [a]; norm_num⟩

end ScheduleWitness

end PaperLib.ProbabilityTheory
