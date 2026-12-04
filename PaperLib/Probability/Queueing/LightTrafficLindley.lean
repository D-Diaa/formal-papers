module

public import PaperLib.Probability.Queueing.StationaryLindley
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Light-Traffic Exponential Tail and Mean Waiting-Time Bounds for Lindley Queues

This module establishes Cramér–Lundberg-type exponential moment bounds on the stationary waiting
time of a single-server Lindley recursion $X_{j+1} = (X_j + Z_j)^+$ and derives the $O(\lambda)$
light-traffic vanishing of the mean stationary waiting time in an $M/G/1$ queue with bounded service
times as the Poisson arrival rate $\lambda \to 0^+$:

1. **Exponential-moment tail bound**: if $\alpha > 0$ satisfies $\mathbb{E}[e^{\alpha Z}] = r < 1$,
   then $\mathbb{E}[e^{\alpha S_n}] = r^n$ for all $n \in \mathbb{N}$ under `walkStepLaw μZ`, and
   Markov's inequality summed over $n \ge 1$ yields the exponential tail bound
   $\pi_L((x, \infty)) \le \frac{r}{1 - r} e^{-\alpha x}$ for all $x \ge 0$.
2. **Layer-cake integrability and mean bound**: integrating the exponential tail bound on
   $(0, \infty)$ gives `Integrable id (lindleyStationaryMeasure μZ)`,
   `0 ≤ ∫ w, w ∂(lindleyStationaryMeasure μZ)`, and
   `∫ w, w ∂(lindleyStationaryMeasure μZ) ≤ r / (α * (1 - r))`.
3. **$M/G/1$ increment law and light-traffic asymptotic**: for
   `mg1IncrementMeasure μS lam := (μS.prod (expMeasure lam)).map (fun p ↦ p.1 - p.2)` with bounded
   service law $\mu_S([0, C]) = 1$, $\mathbb{E}[e^{\alpha Z}] \le e^{\alpha C}\frac{\lambda}
   {\lambda + \alpha}$, giving an explicit small-$\lambda$ stationary waiting-time bound,
   `Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) ... id`, and convergence to $0$ as $\lambda \to
   0^+$.
4. **Concrete witnesses**: deterministic $M/D/1$ service `Measure.dirac C` and uniform $M/U/1$
   service `TauCeti.Probability.uniformMeasure 0 C`.

## Main declarations

* `ProbabilityTheory.integrable_exp_mul_walkPartialSum`,
  `ProbabilityTheory.integral_exp_mul_walkPartialSum`,
  `ProbabilityTheory.walkStepLaw_lt_walkPartialSum_le`,
  `ProbabilityTheory.walkStepLaw_real_lt_walkPartialSum_le`,
  `ProbabilityTheory.lindleyStationaryMeasure_Ioi_le`,
  `ProbabilityTheory.lindleyStationaryMeasure_real_Ioi_le`.
* `ProbabilityTheory.integrable_id_lindleyStationaryMeasure_of_exp_moment_lt_one`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_nonneg`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_le`.
* `ProbabilityTheory.mg1IncrementMeasure`, `ProbabilityTheory.mg1IncrementMeasure_def`,
  `ProbabilityTheory.mg1IncrementMeasure_of_nonpos`,
  `ProbabilityTheory.mg1IncrementMeasure_zero_left`, `ProbabilityTheory.mg1IncrementMeasure_apply`,
  `ProbabilityTheory.instIsFiniteMeasureMg1IncrementMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_mg1IncrementMeasure`,
  `ProbabilityTheory.integrable_id_mg1IncrementMeasure`,
  `ProbabilityTheory.integral_id_mg1IncrementMeasure`,
  `ProbabilityTheory.invariant_lindleyStationaryMeasure_mg1`.
* `ProbabilityTheory.integrable_exp_mul_mg1IncrementMeasure`,
  `ProbabilityTheory.integral_exp_mul_mg1IncrementMeasure_le`,
  `ProbabilityTheory.integrable_id_lindleyStationaryMeasure_mg1`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_mg1_le`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_mg1_le_mul`,
  `ProbabilityTheory.isBigO_integral_id_lindleyStationaryMeasure_mg1`,
  `ProbabilityTheory.tendsto_integral_id_lindleyStationaryMeasure_mg1`.
* `ProbabilityTheory.isBigO_integral_id_lindleyStationaryMeasure_md1`,
  `ProbabilityTheory.tendsto_integral_id_lindleyStationaryMeasure_md1`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_md1_one_eighth_le`,
  `ProbabilityTheory.isBigO_integral_id_lindleyStationaryMeasure_mu1`,
  `ProbabilityTheory.tendsto_integral_id_lindleyStationaryMeasure_mu1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponential-Moment Tail Bound for Stationary Lindley Laws -/

section ExponentialTailBound

private lemma iIndepFun_eval_walkStepLaw (μZ : Measure ℝ) [IsProbabilityMeasure μZ] :
    iIndepFun (fun i (ω : WalkStepSpace) ↦ ω i) (walkStepLaw μZ) := by
  rw [walkStepLaw_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- If `exp (α * z)` is `μZ`-integrable, then `exp (α * S_n)` is integrable under
`walkStepLaw μZ` for every `n : ℕ`. -/
theorem integrable_exp_mul_walkPartialSum {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (α : ℝ) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ) (n : ℕ) :
    Integrable (fun ω : WalkStepSpace ↦ Real.exp (α * walkPartialSum n ω))
      (walkStepLaw μZ) := by
  have hint_coord (i : ℕ) :
      Integrable (fun ω : WalkStepSpace ↦ Real.exp (α * ω i)) (walkStepLaw μZ) := by
    have hlaw := hasLaw_eval_walkStepLaw μZ i
    have hmap : Integrable (fun z : ℝ ↦ Real.exp (α * z))
        ((walkStepLaw μZ).map (fun ω : WalkStepSpace ↦ ω i)) := by
      rwa [hlaw.map_eq]
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hmap
  have hsum := (iIndepFun_eval_walkStepLaw μZ).integrable_exp_mul_sum
    (fun i ↦ measurable_pi_apply i) (s := Finset.range n) (fun i _ ↦ hint_coord i)
  simpa only [Finset.sum_apply, walkPartialSum_def] using hsum

/-- Exact exponential moment of `S_n` under `walkStepLaw μZ`:
`∫ ω, exp (α * S_n(ω)) ∂(walkStepLaw μZ) = (∫ z, exp (α * z) ∂μZ) ^ n`. -/
theorem integral_exp_mul_walkPartialSum {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (α : ℝ) (n : ℕ) :
    ∫ ω : WalkStepSpace, Real.exp (α * walkPartialSum n ω) ∂(walkStepLaw μZ) =
      (∫ z, Real.exp (α * z) ∂μZ) ^ n := by
  have hmgf := (iIndepFun_eval_walkStepLaw μZ).mgf_sum
    (fun i ↦ measurable_pi_apply i) (Finset.range n) (t := α)
  have hcoord (i : ℕ) :
      mgf (fun ω : WalkStepSpace ↦ ω i) (walkStepLaw μZ) α = ∫ z, Real.exp (α * z) ∂μZ := by
    have hlaw := hasLaw_eval_walkStepLaw μZ i
    calc mgf (fun ω : WalkStepSpace ↦ ω i) (walkStepLaw μZ) α
        = ∫ z, Real.exp (α * z) ∂((walkStepLaw μZ).map (fun ω ↦ ω i)) := by
            rw [mgf, integral_map hlaw.aemeasurable (by fun_prop)]
      _ = ∫ z, Real.exp (α * z) ∂μZ := by rw [hlaw.map_eq]
  calc ∫ ω : WalkStepSpace, Real.exp (α * walkPartialSum n ω) ∂(walkStepLaw μZ)
      = mgf (∑ i ∈ Finset.range n, fun ω : WalkStepSpace ↦ ω i) (walkStepLaw μZ) α := by
          simp only [mgf, Finset.sum_apply, walkPartialSum_def]
    _ = ∏ i ∈ Finset.range n, mgf (fun ω : WalkStepSpace ↦ ω i) (walkStepLaw μZ) α := hmgf
    _ = ∏ _i ∈ Finset.range n, ∫ z, Real.exp (α * z) ∂μZ :=
          Finset.prod_congr rfl fun i _ ↦ hcoord i
    _ = (∫ z, Real.exp (α * z) ∂μZ) ^ n := by simp

/-- Real-valued Chernoff tail bound for the `n`-th partial sum under `walkStepLaw μZ`. -/
theorem walkStepLaw_real_lt_walkPartialSum_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (n : ℕ) (x : ℝ) :
    (walkStepLaw μZ).real {ω | x < walkPartialSum n ω} ≤
      (∫ z, Real.exp (α * z) ∂μZ) ^ n * Real.exp (-(α * x)) := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (walkStepLaw μZ) fun ω ↦ (Real.exp_pos (α * walkPartialSum n ω)).le)
    (integrable_exp_mul_walkPartialSum α hint n) (Real.exp (α * x))
  rw [integral_exp_mul_walkPartialSum α n] at hmarkov
  have hsub : {ω : WalkStepSpace | x < walkPartialSum n ω} ⊆
      {ω : WalkStepSpace | Real.exp (α * x) ≤ Real.exp (α * walkPartialSum n ω)} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hα.le)
  have hmeas_le : (walkStepLaw μZ).real {ω | x < walkPartialSum n ω} ≤
      (walkStepLaw μZ).real {ω | Real.exp (α * x) ≤ Real.exp (α * walkPartialSum n ω)} :=
    measureReal_mono hsub
  have hexp_pos : 0 < Real.exp (α * x) := Real.exp_pos _
  calc (walkStepLaw μZ).real {ω | x < walkPartialSum n ω}
      ≤ (walkStepLaw μZ).real {ω | Real.exp (α * x) ≤ Real.exp (α * walkPartialSum n ω)} :=
          hmeas_le
    _ ≤ (∫ z, Real.exp (α * z) ∂μZ) ^ n / Real.exp (α * x) :=
          (le_div_iff₀' hexp_pos).mpr hmarkov
    _ = (∫ z, Real.exp (α * z) ∂μZ) ^ n * Real.exp (-(α * x)) := by
          rw [Real.exp_neg, div_eq_mul_inv]

/-- Extended-real Chernoff tail bound for the `n`-th partial sum under `walkStepLaw μZ`. -/
theorem walkStepLaw_lt_walkPartialSum_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (n : ℕ) (x : ℝ) :
    walkStepLaw μZ {ω | x < walkPartialSum n ω} ≤
      ENNReal.ofReal ((∫ z, Real.exp (α * z) ∂μZ) ^ n * Real.exp (-(α * x))) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (walkStepLaw μZ) _)]
  exact ENNReal.ofReal_le_ofReal (walkStepLaw_real_lt_walkPartialSum_le hα hint n x)

/-- **Exponential-moment tail bound** (extended real): if `α > 0` and
`r := ∫ z, exp (α * z) ∂μZ < 1`, then for all `x ≥ 0`,
`lindleyStationaryMeasure μZ (Set.Ioi x) ≤ ENNReal.ofReal ((r / (1 - r)) * exp (-(α * x)))`. -/
theorem lindleyStationaryMeasure_Ioi_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (hlt : ∫ z, Real.exp (α * z) ∂μZ < 1) {x : ℝ} (hx : 0 ≤ x) :
    lindleyStationaryMeasure μZ (Set.Ioi x) ≤
      ENNReal.ofReal
        (((∫ z, Real.exp (α * z) ∂μZ) / (1 - ∫ z, Real.exp (α * z) ∂μZ)) *
          Real.exp (-(α * x))) := by
  set r : ℝ := ∫ z, Real.exp (α * z) ∂μZ
  have hr_nonneg : 0 ≤ r := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hsub : {ω : WalkStepSpace | x < lindleyAllTimeSup ω} ⊆
      ⋃ m : ℕ, {ω : WalkStepSpace | x < walkPartialSum (m + 1) ω} := by
    intro ω hω
    have hsup : x < ⨆ n : ℕ, walkPartialSum n ω := by
      simpa only [Set.mem_ofPred_eq, lindleyAllTimeSup_def] using hω
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hsup
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [walkPartialSum_zero] at hn; linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      exact Set.mem_iUnion.mpr ⟨m, hn⟩
  have hfact : (fun m : ℕ ↦ r ^ (m + 1) * Real.exp (-(α * x))) =
      fun m : ℕ ↦ (r * Real.exp (-(α * x))) * r ^ m := by
    ext m; rw [pow_succ']; ring
  have hsum_real : Summable (fun m : ℕ ↦ r ^ (m + 1) * Real.exp (-(α * x))) := by
    rw [hfact]
    exact (summable_geometric_of_lt_one hr_nonneg hlt).mul_left (r * Real.exp (-(α * x)))
  have htsum_eq : ∑' m : ℕ, r ^ (m + 1) * Real.exp (-(α * x)) =
      (r / (1 - r)) * Real.exp (-(α * x)) := by
    rw [hfact, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hlt]
    ring
  calc lindleyStationaryMeasure μZ (Set.Ioi x)
      = walkStepLaw μZ {ω | x < lindleyAllTimeSup ω} := by
          rw [lindleyStationaryMeasure_def,
            Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Ioi]; rfl
    _ ≤ walkStepLaw μZ (⋃ m : ℕ, {ω | x < walkPartialSum (m + 1) ω}) := measure_mono hsub
    _ ≤ ∑' m : ℕ, walkStepLaw μZ {ω | x < walkPartialSum (m + 1) ω} := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (r ^ (m + 1) * Real.exp (-(α * x))) :=
          tsum_le_tsum fun m ↦ walkStepLaw_lt_walkPartialSum_le hα hint (m + 1) x
    _ = ENNReal.ofReal (∑' m : ℕ, r ^ (m + 1) * Real.exp (-(α * x))) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ mul_nonneg (pow_nonneg hr_nonneg _) (Real.exp_pos _).le) hsum_real).symm
    _ = ENNReal.ofReal ((r / (1 - r)) * Real.exp (-(α * x))) := by rw [htsum_eq]

/-- **Exponential-moment tail bound** (real-valued): if `α > 0` and
`r := ∫ z, exp (α * z) ∂μZ < 1`, then for all `x ≥ 0`,
`(lindleyStationaryMeasure μZ).real (Set.Ioi x) ≤ (r / (1 - r)) * exp (-(α * x))`. -/
theorem lindleyStationaryMeasure_real_Ioi_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (hlt : ∫ z, Real.exp (α * z) ∂μZ < 1) {x : ℝ} (hx : 0 ≤ x) :
    (lindleyStationaryMeasure μZ).real (Set.Ioi x) ≤
      ((∫ z, Real.exp (α * z) ∂μZ) / (1 - ∫ z, Real.exp (α * z) ∂μZ)) *
        Real.exp (-(α * x)) := by
  have hr_nonneg : 0 ≤ ∫ z, Real.exp (α * z) ∂μZ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hbound_nonneg : 0 ≤
      ((∫ z, Real.exp (α * z) ∂μZ) / (1 - ∫ z, Real.exp (α * z) ∂μZ)) * Real.exp (-(α * x)) :=
    mul_nonneg (div_nonneg hr_nonneg (sub_nonneg.mpr hlt.le)) (Real.exp_pos _).le
  exact ENNReal.toReal_le_of_le_ofReal hbound_nonneg
    (lindleyStationaryMeasure_Ioi_le hα hint hlt hx)

end ExponentialTailBound

/-! ### 2. Layer-Cake Integrability and Mean Waiting-Time Bound -/

section MeanWaitingTimeBound

private lemma lintegral_ofReal_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x))) = ENNReal.ofReal α⁻¹ := by
  have _ := isProbabilityMeasure_expMeasure hα
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal α *
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x))) := by
    calc (1 : ℝ≥0∞)
        = expMeasure α Set.univ := measure_univ.symm
      _ = ∫⁻ x in Set.Ioi (0 : ℝ), exponentialPDF α x := by
          rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
            withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal α * ENNReal.ofReal (Real.exp (-(α * x))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          rw [exponentialPDF_of_nonneg hx.le, ENNReal.ofReal_mul hα.le]
      _ = ENNReal.ofReal α * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x))) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x)))
      = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α *
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x)))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal α)⁻¹ * 1 := by rw [← h1]
    _ = ENNReal.ofReal α⁻¹ := by rw [mul_one, ENNReal.ofReal_inv_of_pos hα]

private lemma ae_nonneg_id_lindleyStationaryMeasure (μZ : Measure ℝ) :
    0 ≤ᵐ[lindleyStationaryMeasure μZ] id := by
  change ∀ᵐ a ∂(lindleyStationaryMeasure μZ), (0 : ℝ) ≤ a
  rw [ae_iff, show {a : ℝ | ¬ (0 : ℝ) ≤ a} = Set.Iio 0 by ext a; simp,
    lindleyStationaryMeasure_Iio_zero]

private lemma lintegral_ofReal_id_lindleyStationaryMeasure_le
    {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (hlt : ∫ z, Real.exp (α * z) ∂μZ < 1) :
    ∫⁻ w, ENNReal.ofReal (id w) ∂(lindleyStationaryMeasure μZ) ≤
      ENNReal.ofReal ((∫ z, Real.exp (α * z) ∂μZ) / (α * (1 - ∫ z, Real.exp (α * z) ∂μZ))) := by
  set r : ℝ := ∫ z, Real.exp (α * z) ∂μZ
  have hr_nonneg : 0 ≤ r := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hratio_nonneg : 0 ≤ r / (1 - r) := div_nonneg hr_nonneg (sub_nonneg.mpr hlt.le)
  calc ∫⁻ w, ENNReal.ofReal (id w) ∂(lindleyStationaryMeasure μZ)
      = ∫⁻ x in Set.Ioi (0 : ℝ), lindleyStationaryMeasure μZ {w : ℝ | x < id w} :=
          lintegral_eq_lintegral_meas_lt _ (ae_nonneg_id_lindleyStationaryMeasure μZ)
            aemeasurable_id
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((r / (1 - r)) * Real.exp (-(α * x))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
          exact lindleyStationaryMeasure_Ioi_le hα hint hlt hx.le
    _ = ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r / (1 - r)) * ENNReal.ofReal (Real.exp (-(α * x))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [ENNReal.ofReal_mul hratio_nonneg]
    _ = ENNReal.ofReal (r / (1 - r)) *
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * x))) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
    _ = ENNReal.ofReal (r / (1 - r)) * ENNReal.ofReal α⁻¹ := by
          rw [lintegral_ofReal_exp_neg_mul_Ioi hα]
    _ = ENNReal.ofReal (r / (α * (1 - r))) := by
          rw [← ENNReal.ofReal_mul hratio_nonneg]
          congr 1
          field_simp [hα.ne', (sub_pos.mpr hlt).ne']

/-- **Finite stationary mean**: if `α > 0` and `∫ z, exp (α * z) ∂μZ < 1`, then the identity
observable is integrable under `lindleyStationaryMeasure μZ`. -/
theorem integrable_id_lindleyStationaryMeasure_of_exp_moment_lt_one
    {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (hlt : ∫ z, Real.exp (α * z) ∂μZ < 1) :
    Integrable id (lindleyStationaryMeasure μZ) := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  have hnonneg : ∀ᵐ w ∂(lindleyStationaryMeasure μZ), ‖id w‖ₑ = ENNReal.ofReal (id w) :=
    (ae_nonneg_id_lindleyStationaryMeasure μZ).mono fun w hw ↦
      Real.eNorm_eq_ofReal_abs w ▸ congrArg ENNReal.ofReal (abs_of_nonneg hw)
  change ∫⁻ w, ‖id w‖ₑ ∂(lindleyStationaryMeasure μZ) < ∞
  rw [lintegral_congr_ae hnonneg]
  exact (lintegral_ofReal_id_lindleyStationaryMeasure_le hα hint hlt).trans_lt ENNReal.ofReal_lt_top

/-- Unconditional nonnegativity of the mean stationary Lindley waiting time. -/
theorem integral_id_lindleyStationaryMeasure_nonneg (μZ : Measure ℝ) :
    0 ≤ ∫ w, w ∂(lindleyStationaryMeasure μZ) :=
  integral_nonneg_of_ae (ae_nonneg_id_lindleyStationaryMeasure μZ)

/-- **Exponential-moment mean waiting-time bound**: if `α > 0` and
`r := ∫ z, exp (α * z) ∂μZ < 1`, then
`∫ w, w ∂(lindleyStationaryMeasure μZ) ≤ r / (α * (1 - r))`. -/
theorem integral_id_lindleyStationaryMeasure_le
    {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {α : ℝ} (hα : 0 < α) (hint : Integrable (fun z ↦ Real.exp (α * z)) μZ)
    (hlt : ∫ z, Real.exp (α * z) ∂μZ < 1) :
    ∫ w, w ∂(lindleyStationaryMeasure μZ) ≤
      (∫ z, Real.exp (α * z) ∂μZ) / (α * (1 - ∫ z, Real.exp (α * z) ∂μZ)) := by
  have hint_eq : ∫ w, w ∂(lindleyStationaryMeasure μZ) =
      (∫⁻ w, ENNReal.ofReal (id w) ∂(lindleyStationaryMeasure μZ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_nonneg_id_lindleyStationaryMeasure μZ)
      aestronglyMeasurable_id
  rw [hint_eq]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (mul_nonneg hα.le (sub_nonneg.mpr hlt.le)))
    (lintegral_ofReal_id_lindleyStationaryMeasure_le hα hint hlt)

end MeanWaitingTimeBound

/-! ### 3. $M/G/1$ Increment Law and Light-Traffic Asymptotic -/

section MG1LightTraffic

/-- The single-customer Lindley increment law $Z = S - A$ for an $M/G/1$ queue with service-time
distribution `μS` and Poisson arrival rate `lam` (exponential inter-arrival distribution
`expMeasure lam`). -/
def mg1IncrementMeasure (μS : Measure ℝ) (lam : ℝ) : Measure ℝ :=
  (μS.prod (expMeasure lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)

/-- Definitional unfolding of `ProbabilityTheory.mg1IncrementMeasure`. -/
lemma mg1IncrementMeasure_def (μS : Measure ℝ) (lam : ℝ) :
    mg1IncrementMeasure μS lam =
      (μS.prod (expMeasure lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  rfl

/-- For nonpositive arrival rate `lam ≤ 0`, `mg1IncrementMeasure μS lam` vanishes. -/
@[simp]
theorem mg1IncrementMeasure_of_nonpos (μS : Measure ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    mg1IncrementMeasure μS lam = 0 := by
  rw [mg1IncrementMeasure_def, expMeasure_of_nonpos hlam, Measure.prod_zero, Measure.map_zero]

/-- For a zero service measure, `mg1IncrementMeasure 0 lam` vanishes. -/
@[simp]
theorem mg1IncrementMeasure_zero_left (lam : ℝ) :
    mg1IncrementMeasure 0 lam = 0 := by
  rw [mg1IncrementMeasure_def, Measure.zero_prod, Measure.map_zero]

/-- Set evaluation of `ProbabilityTheory.mg1IncrementMeasure`. -/
theorem mg1IncrementMeasure_apply (μS : Measure ℝ) (lam : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    mg1IncrementMeasure μS lam s =
      (μS.prod (expMeasure lam)) ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) := by
  rw [mg1IncrementMeasure_def, Measure.map_apply (by fun_prop) hs]

/-- For any finite service measure `μS` and rate `lam`, `mg1IncrementMeasure μS lam` is finite. -/
instance instIsFiniteMeasureMg1IncrementMeasure (μS : Measure ℝ) [IsFiniteMeasure μS]
    (lam : ℝ) : IsFiniteMeasure (mg1IncrementMeasure μS lam) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [mg1IncrementMeasure_of_nonpos μS hlam]; infer_instance
  · have _ := isProbabilityMeasure_expMeasure hlam
    rw [mg1IncrementMeasure_def]; infer_instance

/-- For any service probability measure `μS` and positive arrival rate `lam > 0`,
`mg1IncrementMeasure μS lam` is a probability measure. -/
theorem isProbabilityMeasure_mg1IncrementMeasure (μS : Measure ℝ) [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (mg1IncrementMeasure μS lam) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  rw [mg1IncrementMeasure_def]
  infer_instance

/-- If `μS` has integrable identity (for instance, bounded support) and `lam > 0`, then `id` is
integrable under `mg1IncrementMeasure μS lam`. -/
theorem integrable_id_mg1IncrementMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS_int : Integrable id μS) :
    Integrable id (mg1IncrementMeasure μS lam) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  rw [mg1IncrementMeasure_def, integrable_map_measure (g := id)
    (f := fun p : ℝ × ℝ ↦ p.1 - p.2) aestronglyMeasurable_id (by fun_prop)]
  have hE_int : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using integrable_pow_expMeasure hlam 1
  have hS_int' : Integrable (fun x : ℝ ↦ x) μS := hS_int
  exact (hS_int'.comp_fst (expMeasure lam)).sub (hE_int.comp_snd μS)

/-- Mean $M/G/1$ increment: $\int z\,\mathrm{d}\mu_{Z,\lambda}(z) = \mathbb{E}[S] - \lambda^{-1}$
whenever `id` is `μS`-integrable and `lam > 0`. -/
theorem integral_id_mg1IncrementMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS_int : Integrable id μS) :
    ∫ z, z ∂(mg1IncrementMeasure μS lam) = (∫ s, s ∂μS) - lam⁻¹ := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have hE_int : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using integrable_pow_expMeasure hlam 1
  have hS_int' : Integrable (fun x : ℝ ↦ x) μS := hS_int
  rw [mg1IncrementMeasure_def, integral_map (f := fun z : ℝ ↦ z)
    (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (by fun_prop) (by fun_prop)]
  rw [integral_sub (hS_int'.comp_fst (expMeasure lam)) (hE_int.comp_snd μS),
    integral_fun_fst (fun s : ℝ ↦ s), integral_fun_snd (fun a : ℝ ↦ a)]
  simp [integral_id_expMeasure hlam]

/-- **Loynes invariance for subcritical $M/G/1$ queues**: whenever `id` is `μS`-integrable,
`0 < lam`, and `(∫ s, s ∂μS) < lam⁻¹`, `lindleyStationaryMeasure (mg1IncrementMeasure μS lam)` is
the unique invariant probability measure of `lindleyKernel (mg1IncrementMeasure μS lam)`. -/
theorem invariant_lindleyStationaryMeasure_mg1 {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS_int : Integrable id μS)
    (hsubcrit : ∫ s, s ∂μS < lam⁻¹) :
    (lindleyKernel (mg1IncrementMeasure μS lam)).Invariant
      (lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) := by
  have _ := isProbabilityMeasure_mg1IncrementMeasure μS hlam
  refine invariant_lindleyStationaryMeasure (integrable_id_mg1IncrementMeasure hlam hS_int) ?_
  rw [integral_id_mg1IncrementMeasure hlam hS_int]
  linarith

/-- Exponential integrability of `z ↦ exp (α * z)` under `mg1IncrementMeasure μS lam` for
bounded-above service times `s ≤ C` a.e. and `α > 0`, `lam > 0`. -/
theorem integrable_exp_mul_mg1IncrementMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {C α lam : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) (hα : 0 < α) (hlam : 0 < lam) :
    Integrable (fun z ↦ Real.exp (α * z)) (mg1IncrementMeasure μS lam) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have h_int_S : Integrable (fun s : ℝ ↦ Real.exp (α * s)) μS :=
    integrable_exp_mul_of_le α C hα.le aemeasurable_id (hS.mono fun _ h ↦ h.2)
  have h_int_E : Integrable (fun a : ℝ ↦ Real.exp ((-α) * a)) (expMeasure lam) :=
    (integrable_exp_mul_expMeasure_iff hlam).mpr (by linarith)
  rw [mg1IncrementMeasure_def, integrable_map_measure (g := fun z ↦ Real.exp (α * z))
    (f := fun p : ℝ × ℝ ↦ p.1 - p.2) (by fun_prop) (by fun_prop)]
  have h_eq : (fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2))) =
      fun p : ℝ × ℝ ↦ Real.exp (α * p.1) * Real.exp ((-α) * p.2) := by
    ext p; rw [← Real.exp_add]; congr 1; ring
  change Integrable (fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2))) (μS.prod (expMeasure lam))
  rw [h_eq]
  exact h_int_S.mul_prod h_int_E

/-- Exponential-moment bound for bounded-service $M/G/1$ increments:
`∫ z, exp (α * z) ∂(mg1IncrementMeasure μS lam) ≤ exp (α * C) * (lam / (lam + α))`. -/
theorem integral_exp_mul_mg1IncrementMeasure_le {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {C α lam : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) (hα : 0 < α) (hlam : 0 < lam) :
    ∫ z, Real.exp (α * z) ∂(mg1IncrementMeasure μS lam) ≤
      Real.exp (α * C) * (lam / (lam + α)) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have h_int_S : Integrable (fun s : ℝ ↦ Real.exp (α * s)) μS :=
    integrable_exp_mul_of_le α C hα.le aemeasurable_id (hS.mono fun _ h ↦ h.2)
  have h_S_le : ∫ s : ℝ, Real.exp (α * s) ∂μS ≤ Real.exp (α * C) := by
    calc ∫ s : ℝ, Real.exp (α * s) ∂μS
        ≤ ∫ _s : ℝ, Real.exp (α * C) ∂μS :=
            integral_mono_ae h_int_S (integrable_const _)
              (hS.mono fun s hs ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hα.le))
      _ = Real.exp (α * C) := by simp
  have h_E_eq : ∫ a : ℝ, Real.exp ((-α) * a) ∂(expMeasure lam) = lam / (lam + α) := by
    simpa only [mgf, id_eq, sub_neg_eq_add] using
      mgf_id_expMeasure hlam (t := -α) (by linarith)
  rw [mg1IncrementMeasure_def, integral_map (f := fun z ↦ Real.exp (α * z))
    (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (measurable_fst.sub measurable_snd).aemeasurable (by fun_prop)]
  have h_eq : (fun p : ℝ × ℝ ↦ Real.exp (α * (p.1 - p.2))) =
      fun p : ℝ × ℝ ↦ Real.exp (α * p.1) * Real.exp ((-α) * p.2) := by
    ext p; rw [← Real.exp_add]; congr 1; ring
  change ∫ p : ℝ × ℝ, Real.exp (α * (p.1 - p.2)) ∂(μS.prod (expMeasure lam)) ≤ _
  rw [h_eq, integral_prod_mul (fun s : ℝ ↦ Real.exp (α * s)) (fun a : ℝ ↦ Real.exp ((-α) * a)),
    h_E_eq]
  exact mul_le_mul_of_nonneg_right h_S_le (div_nonneg hlam.le (add_pos hlam hα).le)

/-- Stationary waiting-time integrability for bounded-service $M/G/1$ queues in the small-rate
regime `exp (α * C) * (lam / (lam + α)) < 1`. -/
theorem integrable_id_lindleyStationaryMeasure_mg1 {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {C α lam : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) (hα : 0 < α) (hlam : 0 < lam)
    (hlt : Real.exp (α * C) * (lam / (lam + α)) < 1) :
    Integrable id (lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) := by
  have _ := isProbabilityMeasure_mg1IncrementMeasure μS hlam
  exact integrable_id_lindleyStationaryMeasure_of_exp_moment_lt_one hα
    (integrable_exp_mul_mg1IncrementMeasure hS hα hlam)
    ((integral_exp_mul_mg1IncrementMeasure_le hS hα hlam).trans_lt hlt)

/-- Explicit small-rate upper bound on the mean stationary $M/G/1$ waiting time:
`∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) ≤ r₀ / (α * (1 - r₀))` where
`r₀ = exp (α * C) * (lam / (lam + α))`. -/
theorem integral_id_lindleyStationaryMeasure_mg1_le {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {C α lam : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) (hα : 0 < α) (hlam : 0 < lam)
    (hlt : Real.exp (α * C) * (lam / (lam + α)) < 1) :
    ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) ≤
      (Real.exp (α * C) * (lam / (lam + α))) /
        (α * (1 - Real.exp (α * C) * (lam / (lam + α)))) := by
  have _ := isProbabilityMeasure_mg1IncrementMeasure μS hlam
  set r : ℝ := ∫ z, Real.exp (α * z) ∂(mg1IncrementMeasure μS lam)
  set r₀ : ℝ := Real.exp (α * C) * (lam / (lam + α))
  have hr_nonneg : 0 ≤ r := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hr_le : r ≤ r₀ := integral_exp_mul_mg1IncrementMeasure_le hS hα hlam
  have hr_lt : r < 1 := hr_le.trans_lt hlt
  have hmean_le : ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) ≤
      r / (α * (1 - r)) :=
    integral_id_lindleyStationaryMeasure_le hα
      (integrable_exp_mul_mg1IncrementMeasure hS hα hlam) hr_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1r₀_pos : 0 < 1 - r₀ := sub_pos.mpr hlt
  have hmono : r / (α * (1 - r)) ≤ r₀ / (α * (1 - r₀)) := by
    rw [div_le_div_iff₀ (mul_pos hα h1r_pos) (mul_pos hα h1r₀_pos)]
    nlinarith
  exact hmean_le.trans hmono

/-- Linear light-traffic bound: for `0 < lam ≤ α / (2 * exp (α * C))`, the mean stationary
$M/G/1$ waiting time is bounded by `(2 * exp (α * C) / α ^ 2) * lam`. -/
theorem integral_id_lindleyStationaryMeasure_mg1_le_mul {μS : Measure ℝ}
    [IsProbabilityMeasure μS] {C α lam : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C)
    (hα : 0 < α) (hlam : 0 < lam) (hlam_le : lam ≤ α / (2 * Real.exp (α * C))) :
    ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) ≤
      (2 * Real.exp (α * C) / α ^ 2) * lam := by
  have heC_pos : 0 < Real.exp (α * C) := Real.exp_pos _
  have hprod_le : Real.exp (α * C) * lam ≤ α / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlam_le heC_pos.le
    calc Real.exp (α * C) * lam
        ≤ Real.exp (α * C) * (α / (2 * Real.exp (α * C))) := h1
      _ = α / 2 := by field_simp [heC_pos.ne']
  have hlam_add_pos : 0 < lam + α := add_pos hlam hα
  have hlt : Real.exp (α * C) * (lam / (lam + α)) < 1 := by
    rw [mul_div_assoc', div_lt_one hlam_add_pos]
    linarith
  have hden_ge : α / 2 ≤ lam + α - Real.exp (α * C) * lam := by linarith
  have hrew :
      (Real.exp (α * C) * (lam / (lam + α))) /
          (α * (1 - Real.exp (α * C) * (lam / (lam + α)))) =
        (Real.exp (α * C) * lam) / (α * (lam + α - Real.exp (α * C) * lam)) := by
    field_simp [hlam_add_pos.ne']
  calc ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam))
      ≤ (Real.exp (α * C) * (lam / (lam + α))) /
          (α * (1 - Real.exp (α * C) * (lam / (lam + α)))) :=
          integral_id_lindleyStationaryMeasure_mg1_le hS hα hlam hlt
    _ = (Real.exp (α * C) * lam) / (α * (lam + α - Real.exp (α * C) * lam)) := hrew
    _ ≤ (Real.exp (α * C) * lam) / (α * (α / 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg heC_pos.le hlam.le) (by positivity)
            (mul_le_mul_of_nonneg_left hden_ge hα.le)
    _ = (2 * Real.exp (α * C) / α ^ 2) * lam := by
          field_simp [hα.ne']

/-- **Light-traffic $O(\lambda)$ asymptotic**: for an $M/G/1$ queue with a.e. bounded service
times `0 ≤ s ≤ C`, the mean stationary waiting time is `O(λ)` as `λ → 0⁺`. -/
theorem isBigO_integral_id_lindleyStationaryMeasure_mg1 {μS : Measure ℝ}
    [IsProbabilityMeasure μS] {C : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam))) id := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.exp C) ?_
  have hδ_pos : (0 : ℝ) < (2 * Real.exp C)⁻¹ := by positivity
  have hmem : Set.Ioo (0 : ℝ) (2 * Real.exp C)⁻¹ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hδ_pos)
  filter_upwards [hmem] with lam ⟨hlam_pos, hlam_lt⟩
  have hnonneg :=
    integral_id_lindleyStationaryMeasure_nonneg (mg1IncrementMeasure μS lam)
  have hle : ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)) ≤
      (2 * Real.exp C) * lam := by
    simpa only [one_mul, one_pow, div_one] using
      integral_id_lindleyStationaryMeasure_mg1_le_mul hS zero_lt_one hlam_pos
        (by simpa only [one_mul, one_div] using hlam_lt.le)
  rw [Real.norm_of_nonneg hnonneg, id_eq, Real.norm_of_nonneg hlam_pos.le]
  exact hle

/-- **Light-traffic limit**: for an $M/G/1$ queue with a.e. bounded service times `0 ≤ s ≤ C`,
the mean stationary waiting time converges to `0` as `λ → 0⁺`. -/
theorem tendsto_integral_id_lindleyStationaryMeasure_mg1 {μS : Measure ℝ}
    [IsProbabilityMeasure μS] {C : ℝ} (hS : ∀ᵐ s ∂μS, 0 ≤ s ∧ s ≤ C) :
    Filter.Tendsto
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure μS lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨c, hc⟩ := (isBigO_integral_id_lindleyStationaryMeasure_mg1 hS).bound
  have htend_rhs : Filter.Tendsto (fun lam : ℝ ↦ c * ‖lam‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hnorm : Filter.Tendsto (fun lam : ℝ ↦ c * ‖lam‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c * ‖(0 : ℝ)‖)) :=
      ((continuous_const.mul continuous_norm).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    simpa only [norm_zero, mul_zero] using hnorm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hc

end MG1LightTraffic

/-! ### 4. Concrete Bounded-Service Witnesses ($M/D/1$ and $M/U/1$) -/

section Witnesses

private lemma ae_mem_Icc_dirac_of_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∀ᵐ s ∂(Measure.dirac C), 0 ≤ s ∧ s ≤ C := by
  rw [Filter.Eventually, ae_dirac_eq]
  exact ⟨hC, le_rfl⟩

/-- Concrete $M/D/1$ light-traffic $O(\lambda)$ witness for deterministic service `Measure.dirac C`
(`0 ≤ C`). -/
theorem isBigO_integral_id_lindleyStationaryMeasure_md1 {C : ℝ} (hC : 0 ≤ C) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure (Measure.dirac C) lam)))
      id :=
  isBigO_integral_id_lindleyStationaryMeasure_mg1 (ae_mem_Icc_dirac_of_nonneg hC)

/-- Concrete $M/D/1$ light-traffic limit `→ 0` for deterministic service `Measure.dirac C`
(`0 ≤ C`). -/
theorem tendsto_integral_id_lindleyStationaryMeasure_md1 {C : ℝ} (hC : 0 ≤ C) :
    Filter.Tendsto
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure (Measure.dirac C) lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_integral_id_lindleyStationaryMeasure_mg1 (ae_mem_Icc_dirac_of_nonneg hC)

/-- Explicit quantitative $M/D/1$ witness: for unit deterministic service `Measure.dirac 1` and
arrival rate `λ = 1 / 8`, the stationary measure is invariant under the Lindley kernel and has mean
waiting time at most `1`. -/
theorem integral_id_lindleyStationaryMeasure_md1_one_eighth_le :
    (lindleyKernel (mg1IncrementMeasure (Measure.dirac (1 : ℝ)) (1 / 8))).Invariant
        (lindleyStationaryMeasure (mg1IncrementMeasure (Measure.dirac (1 : ℝ)) (1 / 8))) ∧
      ∫ w, w ∂(lindleyStationaryMeasure
        (mg1IncrementMeasure (Measure.dirac (1 : ℝ)) (1 / 8))) ≤ 1 := by
  have hlam : (0 : ℝ) < 1 / 8 := by norm_num
  have hS : ∀ᵐ s ∂(Measure.dirac (1 : ℝ)), 0 ≤ s ∧ s ≤ 1 :=
    ae_mem_Icc_dirac_of_nonneg zero_le_one
  have hinv : (lindleyKernel (mg1IncrementMeasure (Measure.dirac (1 : ℝ)) (1 / 8))).Invariant
      (lindleyStationaryMeasure (mg1IncrementMeasure (Measure.dirac (1 : ℝ)) (1 / 8))) :=
    invariant_lindleyStationaryMeasure_mg1 hlam (integrable_dirac (by simp)) (by norm_num)
  have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
    have hneg : (1 : ℝ) / 2 ≤ (Real.exp (1 / 2))⁻¹ := by
      simpa only [← Real.exp_neg] using
        (by linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))] : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)))
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hneg
  have hexp_one_le : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlam_le : (1 : ℝ) / 8 ≤ 1 / (2 * Real.exp (1 * 1)) := by
    rw [one_mul, one_div, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hmean := integral_id_lindleyStationaryMeasure_mg1_le_mul hS zero_lt_one hlam hlam_le
  refine ⟨hinv, hmean.trans ?_⟩
  rw [one_mul, one_pow, div_one]
  linarith

private lemma ae_mem_Icc_uniformMeasure {C : ℝ} (hC : 0 < C) :
    ∀ᵐ s ∂(uniformMeasure 0 C), 0 ≤ s ∧ s ≤ C := by
  have _ := isProbabilityMeasure_uniformMeasure hC
  exact ae_mem_Ioc_uniformMeasure.mono fun _ hs ↦ ⟨hs.1.le, hs.2⟩

/-- Concrete $M/U/1$ light-traffic $O(\lambda)$ witness for uniform service `uniformMeasure 0 C`
(`0 < C`). -/
theorem isBigO_integral_id_lindleyStationaryMeasure_mu1 {C : ℝ} (hC : 0 < C) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure (uniformMeasure 0 C) lam)))
      id :=
  have _ := isProbabilityMeasure_uniformMeasure hC
  isBigO_integral_id_lindleyStationaryMeasure_mg1 (ae_mem_Icc_uniformMeasure hC)

/-- Concrete $M/U/1$ light-traffic limit `→ 0` for uniform service `uniformMeasure 0 C`
(`0 < C`). -/
theorem tendsto_integral_id_lindleyStationaryMeasure_mu1 {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto
      (fun lam ↦ ∫ w, w ∂(lindleyStationaryMeasure (mg1IncrementMeasure (uniformMeasure 0 C) lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  have _ := isProbabilityMeasure_uniformMeasure hC
  tendsto_integral_id_lindleyStationaryMeasure_mg1 (ae_mem_Icc_uniformMeasure hC)

end Witnesses

end ProbabilityTheory

end
