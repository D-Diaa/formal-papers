module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.StrongLaw
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Bounded-Lipschitz Metrization, Varadarajan's Theorem, and Csiszár's Convex Sanov Upper Bound

This module develops three foundational tools for empirical probability measures on Polish Borel
spaces:

1. **Bounded-Lipschitz metrization of the weak topology**: on `ProbabilityMeasure X` for a
   pseudometric space `X`, the bounded-Lipschitz extended distance `boundedLipschitzEDist` and
   real distance `boundedLipschitzDist` are defined as the supremum of `|∫ f dμ - ∫ f dν|` over
   all `1`-Lipschitz real functions `f : X → ℝ` with `‖f x‖ ≤ 1`. On Polish Borel spaces, this
   metric metrizes the weak topology (`tendsto_iff_tendsto_boundedLipschitzDist`), and closed
   bounded-Lipschitz balls are weakly closed and convex under probability mixtures
   (`convex_closedBoundedLipschitzBall`).
2. **Varadarajan's theorem**: for every probability measure `Q` on a Polish Borel space `X`, the
   empirical measures `empiricalMeasure (fun i ↦ ω i) n` of an i.i.d. sequence with law `Q`
   converge weakly to `Q` almost surely under `Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure X))`
   (`tendsto_empiricalMeasure_ae_infinitePi`).
3. **Csiszár's nonasymptotic Sanov upper bound for convex weakly closed sets**: for every
   probability measure `P` on a Polish Borel space `X`, every weakly closed convex set
   `C ⊆ ProbabilityMeasure X`, and every sample size `n + 1`,
   `P^ℕ {ω | empiricalMeasure ω n ∈ C} ≤ exp(-(n + 1) inf_{R ∈ C} D(R ‖ P))`
   (`csiszar_sanov_convex_closed_le` and `csiszar_sanov_convex_closed_le_ofReal_exp`).

## Main declarations

- `MeasureTheory.ProbabilityMeasure.boundedLipschitzEDist`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzEDist_le_two`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist_nonneg`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist_self`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist_comm`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist_triangle`,
  `MeasureTheory.ProbabilityMeasure.boundedLipschitzDist_eq_zero_iff`
- `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_boundedLipschitzEDist`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_boundedLipschitzDist`,
  `MeasureTheory.ProbabilityMeasure.isOpen_boundedLipschitzBall`,
  `MeasureTheory.ProbabilityMeasure.isClosed_closedBoundedLipschitzBall`,
  `MeasureTheory.ProbabilityMeasure.convex_closedBoundedLipschitzBall`
- `ProbabilityTheory.tendsto_empiricalMeasure_ae_infinitePi`
- `ProbabilityTheory.csiszar_sanov_convex_closed_le`,
  `ProbabilityTheory.csiszar_sanov_convex_closed_le_ofReal_exp`
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### 1. Bounded-Lipschitz metric on `ProbabilityMeasure X` -/

namespace MeasureTheory.ProbabilityMeasure

section BoundedLipschitzMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The bounded-Lipschitz extended distance `d_BL(μ, ν)` between probability measures on a
pseudometric space `X`, defined as the supremum of `|∫ f dμ - ∫ f dν|` over all `1`-Lipschitz
real functions `f : X → ℝ` bounded in norm by `1`. -/
@[expose] def boundedLipschitzEDist (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ 1),
    ENNReal.ofReal |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|

/-- The real-valued bounded-Lipschitz distance `d_BL(μ, ν)` between probability measures. -/
@[expose] def boundedLipschitzDist (μ ν : ProbabilityMeasure X) : ℝ :=
  (boundedLipschitzEDist μ ν).toReal

/-- Definitional expansion of `boundedLipschitzEDist`. -/
theorem boundedLipschitzEDist_def (μ ν : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ 1),
        ENNReal.ofReal |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| := rfl

/-- Definitional expansion of `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_def (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = (boundedLipschitzEDist μ ν).toReal := rfl

private lemma norm_integral_le_one_of_norm_le_one [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : LipschitzWith 1 f) (hfb : ∀ x, ‖f x‖ ≤ 1) :
    ‖∫ x, f x ∂(μ : Measure X)‖ ≤ 1 := by
  have hint : Integrable f (μ : Measure X) :=
    .of_bound hf.continuous.aestronglyMeasurable 1 (ae_of_all _ hfb)
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hint.norm (integrable_const 1) hfb).trans_eq (by simp)

/-- The bounded-Lipschitz extended distance between any two probability measures is at most `2`. -/
theorem boundedLipschitzEDist_le_two [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ν ≤ 2 := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ?_
  have h1 := norm_integral_le_one_of_norm_le_one μ hf hfb
  have h2 := norm_integral_le_one_of_norm_le_one ν hf hfb
  rw [Real.norm_eq_abs] at h1 h2
  have habs : |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  exact (ENNReal.ofReal_le_ofReal habs).trans_eq (by norm_num)

/-- The bounded-Lipschitz extended distance is always finite. -/
theorem boundedLipschitzEDist_ne_top [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ν ≠ ∞ :=
  ((boundedLipschitzEDist_le_two μ ν).trans_lt (by norm_num)).ne

/-- Converting `boundedLipschitzDist` back to `ℝ≥0∞` recovers `boundedLipschitzEDist`. -/
theorem ofReal_boundedLipschitzDist [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    ENNReal.ofReal (boundedLipschitzDist μ ν) = boundedLipschitzEDist μ ν :=
  ENNReal.ofReal_toReal (boundedLipschitzEDist_ne_top μ ν)

/-- The bounded-Lipschitz distance is nonnegative. -/
theorem boundedLipschitzDist_nonneg (μ ν : ProbabilityMeasure X) :
    0 ≤ boundedLipschitzDist μ ν :=
  ENNReal.toReal_nonneg

/-- The bounded-Lipschitz distance between any two probability measures is at most `2`. -/
theorem boundedLipschitzDist_le_two [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν ≤ 2 :=
  (ENNReal.toReal_mono (by norm_num) (boundedLipschitzEDist_le_two μ ν)).trans_eq (by norm_num)

/-- The bounded-Lipschitz extended distance from a probability measure to itself is zero. -/
@[simp]
theorem boundedLipschitzEDist_self (μ : ProbabilityMeasure X) :
    boundedLipschitzEDist μ μ = 0 := by
  simp [boundedLipschitzEDist_def]

/-- The bounded-Lipschitz distance from a probability measure to itself is zero. -/
@[simp]
theorem boundedLipschitzDist_self (μ : ProbabilityMeasure X) :
    boundedLipschitzDist μ μ = 0 := by
  simp [boundedLipschitzDist_def]

/-- The bounded-Lipschitz extended distance is symmetric. -/
theorem boundedLipschitzEDist_comm (μ ν : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ν = boundedLipschitzEDist ν μ := by
  simp only [boundedLipschitzEDist_def, abs_sub_comm]

/-- The bounded-Lipschitz distance is symmetric. -/
theorem boundedLipschitzDist_comm (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = boundedLipschitzDist ν μ := by
  simp only [boundedLipschitzDist_def, boundedLipschitzEDist_comm]

/-- The bounded-Lipschitz extended distance satisfies the triangle inequality. -/
theorem boundedLipschitzEDist_triangle (μ ν ρ : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ρ ≤ boundedLipschitzEDist μ ν + boundedLipschitzEDist ν ρ := by
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ?_
  have htri : |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ρ : Measure X)| ≤
      |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| +
        |∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(ρ : Measure X)| :=
    abs_sub_le _ _ _
  refine (ENNReal.ofReal_le_ofReal htri).trans ((ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_))
  · exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hfb le_rfl))
  · exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hfb le_rfl))

/-- The bounded-Lipschitz distance satisfies the triangle inequality. -/
theorem boundedLipschitzDist_triangle [OpensMeasurableSpace X] (μ ν ρ : ProbabilityMeasure X) :
    boundedLipschitzDist μ ρ ≤ boundedLipschitzDist μ ν + boundedLipschitzDist ν ρ := by
  rw [boundedLipschitzDist_def, boundedLipschitzDist_def, boundedLipschitzDist_def,
    ← ENNReal.toReal_add (boundedLipschitzEDist_ne_top μ ν) (boundedLipschitzEDist_ne_top ν ρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨boundedLipschitzEDist_ne_top μ ν, boundedLipschitzEDist_ne_top ν ρ⟩)
    (boundedLipschitzEDist_triangle μ ν ρ)

/-- Closed bounded-Lipschitz balls are convex under probability mixtures. -/
theorem convex_closedBoundedLipschitzBall [OpensMeasurableSpace X]
    (μ₀ : ProbabilityMeasure X) (r : ℝ)
    {μ ν : ProbabilityMeasure X}
    (hμ : μ ∈ {τ : ProbabilityMeasure X | boundedLipschitzDist μ₀ τ ≤ r})
    (hν : ν ∈ {τ : ProbabilityMeasure X | boundedLipschitzDist μ₀ τ ≤ r})
    {a b : ℝ≥0} (hab : a + b = 1) :
    have : IsProbabilityMeasure
        ((a • μ.toFiniteMeasure + b • ν.toFiniteMeasure : FiniteMeasure X) : Measure X) :=
      ⟨by
        simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
          add_apply, smul_apply, smul_eq_mul, toMeasure_comp_toFiniteMeasure_eq_toMeasure,
          measure_univ, mul_one]
        rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
    ((a • μ.toFiniteMeasure + b • ν.toFiniteMeasure : FiniteMeasure X) :
        Measure X).toProbabilityMeasure ∈
      {τ : ProbabilityMeasure X | boundedLipschitzDist μ₀ τ ≤ r} := by
  have hprob : IsProbabilityMeasure
      ((a • μ.toFiniteMeasure + b • ν.toFiniteMeasure : FiniteMeasure X) : Measure X) :=
    ⟨by
      simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
        add_apply, smul_apply, smul_eq_mul, toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        measure_univ, mul_one]
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  let η : ProbabilityMeasure X :=
    ((a • μ.toFiniteMeasure + b • ν.toFiniteMeasure : FiniteMeasure X) :
      Measure X).toProbabilityMeasure
  change boundedLipschitzDist μ₀ η ≤ r
  have h_edist : boundedLipschitzEDist μ₀ η ≤
      (a : ℝ≥0∞) * boundedLipschitzEDist μ₀ μ + (b : ℝ≥0∞) * boundedLipschitzEDist μ₀ ν := by
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ?_
    have hintμ : Integrable f (μ : Measure X) :=
      .of_bound hf.continuous.aestronglyMeasurable 1 (ae_of_all _ hfb)
    have hintν : Integrable f (ν : Measure X) :=
      .of_bound hf.continuous.aestronglyMeasurable 1 (ae_of_all _ hfb)
    have hη_eq : (η : Measure X) = (a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X) :=
      rfl
    have hint_mix : ∫ x, f x ∂(η : Measure X) =
        (a : ℝ) * ∫ x, f x ∂(μ : Measure X) + (b : ℝ) * ∫ x, f x ∂(ν : Measure X) := by
      rw [hη_eq, integral_add_measure (hintμ.smul_measure ENNReal.coe_ne_top)
        (hintν.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
      simp [smul_eq_mul]
    have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hdiff : ∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(η : Measure X) =
        (a : ℝ) * (∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(μ : Measure X)) +
          (b : ℝ) * (∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(ν : Measure X)) := by
      rw [hint_mix]
      calc ∫ x, f x ∂(μ₀ : Measure X) -
            ((a : ℝ) * ∫ x, f x ∂(μ : Measure X) + (b : ℝ) * ∫ x, f x ∂(ν : Measure X))
          = ((a : ℝ) + (b : ℝ)) * ∫ x, f x ∂(μ₀ : Measure X) -
              ((a : ℝ) * ∫ x, f x ∂(μ : Measure X) + (b : ℝ) * ∫ x, f x ∂(ν : Measure X)) := by
            rw [hab', one_mul]
        _ = (a : ℝ) * (∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(μ : Measure X)) +
              (b : ℝ) * (∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(ν : Measure X)) := by ring
    have habs : |∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(η : Measure X)| ≤
        (a : ℝ) * |∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(μ : Measure X)| +
          (b : ℝ) * |∫ x, f x ∂(μ₀ : Measure X) - ∫ x, f x ∂(ν : Measure X)| := by
      rw [hdiff]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg a.coe_nonneg]
      · rw [abs_mul, abs_of_nonneg b.coe_nonneg]
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (abs_nonneg _))
        (mul_nonneg b.coe_nonneg (abs_nonneg _)),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ bot_le) (mul_le_mul_of_nonneg_left ?_ bot_le)
    · exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hfb le_rfl))
    · exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hfb le_rfl))
  have hreal : boundedLipschitzDist μ₀ η ≤
      (a : ℝ) * boundedLipschitzDist μ₀ μ + (b : ℝ) * boundedLipschitzDist μ₀ ν := by
    rw [boundedLipschitzDist_def, boundedLipschitzDist_def, boundedLipschitzDist_def]
    have hfin : (a : ℝ≥0∞) * boundedLipschitzEDist μ₀ μ +
        (b : ℝ≥0∞) * boundedLipschitzEDist μ₀ ν ≠ ∞ :=
      ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (boundedLipschitzEDist_ne_top _ _),
          ENNReal.mul_ne_top ENNReal.coe_ne_top (boundedLipschitzEDist_ne_top _ _)⟩
    refine (ENNReal.toReal_mono hfin h_edist).trans_eq ?_
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (boundedLipschitzEDist_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (boundedLipschitzEDist_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc boundedLipschitzDist μ₀ η
      ≤ (a : ℝ) * boundedLipschitzDist μ₀ μ + (b : ℝ) * boundedLipschitzDist μ₀ ν := hreal
    _ ≤ (a : ℝ) * r + (b : ℝ) * r :=
        add_le_add (mul_le_mul_of_nonneg_left hμ a.coe_nonneg)
          (mul_le_mul_of_nonneg_left hν b.coe_nonneg)
    _ = ((a : ℝ) + (b : ℝ)) * r := by ring
    _ = r := by rw [hab', one_mul]

section Polish

variable [PolishSpace X] [BorelSpace X]

/-- On a Polish Borel space, weak convergence of probability measures is equivalent to convergence
to zero of the bounded-Lipschitz extended distance. -/
theorem tendsto_iff_tendsto_boundedLipschitzEDist {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ boundedLipschitzEDist (μs i) μ) l (𝓝 0) :=
  TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz zero_lt_one

/-- On a Polish Borel space, weak convergence of probability measures is equivalent to convergence
to zero of the bounded-Lipschitz distance. -/
theorem tendsto_iff_tendsto_boundedLipschitzDist {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ boundedLipschitzDist (μs i) μ) l (𝓝 0) := by
  rw [tendsto_iff_tendsto_boundedLipschitzEDist]
  refine ⟨fun h ↦ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h, fun h ↦ ?_⟩
  have h' := ENNReal.tendsto_ofReal h
  simp only [ENNReal.ofReal_zero] at h'
  exact h'.congr fun i ↦ ofReal_boundedLipschitzDist (μs i) μ

/-- On a Polish Borel space, `boundedLipschitzEDist μ ν = 0` if and only if `μ = ν`. -/
theorem boundedLipschitzEDist_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    boundedLipschitzEDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ boundedLipschitzEDist_self μ⟩
  have ht : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    tendsto_iff_tendsto_boundedLipschitzEDist.2 (by simp [h])
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- On a Polish Borel space, `boundedLipschitzDist μ ν = 0` if and only if `μ = ν`. -/
theorem boundedLipschitzDist_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    boundedLipschitzDist μ ν = 0 ↔ μ = ν := by
  rw [boundedLipschitzDist_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (boundedLipschitzEDist_ne_top μ ν)]
  exact boundedLipschitzEDist_eq_zero_iff μ ν

private lemma continuous_boundedLipschitzDist_right (μ : ProbabilityMeasure X) :
    Continuous (fun ν : ProbabilityMeasure X ↦ boundedLipschitzDist μ ν) := by
  rw [continuous_iff_continuousAt]
  intro ν
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun τ : ProbabilityMeasure X ↦ boundedLipschitzDist τ ν) (𝓝 ν) (𝓝 0) :=
    tendsto_iff_tendsto_boundedLipschitzDist.1 (continuous_id.tendsto ν)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · linarith [boundedLipschitzDist_triangle μ ν τ, boundedLipschitzDist_comm ν τ]
  · linarith [boundedLipschitzDist_triangle μ τ ν]

/-- Open bounded-Lipschitz balls `{ν | boundedLipschitzDist μ ν < r}` are open in the weak
topology on a Polish Borel space. -/
theorem isOpen_boundedLipschitzBall (μ : ProbabilityMeasure X) (r : ℝ) :
    IsOpen {ν : ProbabilityMeasure X | boundedLipschitzDist μ ν < r} :=
  isOpen_lt (continuous_boundedLipschitzDist_right μ) continuous_const

/-- Closed bounded-Lipschitz balls `{ν | boundedLipschitzDist μ ν ≤ r}` are closed in the weak
topology on a Polish Borel space. -/
theorem isClosed_closedBoundedLipschitzBall (μ : ProbabilityMeasure X) (r : ℝ) :
    IsClosed {ν : ProbabilityMeasure X | boundedLipschitzDist μ ν ≤ r} :=
  isClosed_le (continuous_boundedLipschitzDist_right μ) continuous_const

end Polish

end BoundedLipschitzMetric

end MeasureTheory.ProbabilityMeasure

/-! ### 2. Varadarajan's theorem on Polish Borel spaces -/

namespace ProbabilityTheory

section Varadarajan

private lemma coe_toWeakDualBCNN_eq_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (τ : ProbabilityMeasure X) (g : X →ᵇ ℝ≥0) :
    ((τ.toWeakDualBCNN g : ℝ≥0) : ℝ) = ∫ y, (g y : ℝ) ∂(τ : Measure X) := by
  have hmeas : Measurable fun y : X ↦ (g y : ℝ) :=
    NNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [ProbabilityMeasure.toWeakDualBCNN_apply, ← ENNReal.coe_toReal,
    ENNReal.coe_toNNReal (g.lintegral_lt_top_of_nnreal (τ : Measure X)).ne,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hmeas.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm)

private lemma strong_law_ae_infinitePi {X : Type*} [MeasurableSpace X] {Q : ProbabilityMeasure X}
    {f : X → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (Q : Measure X)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)),
      Tendsto (fun n : ℕ ↦ (∑ i : Fin (n + 1), f (ω i)) / (n + 1 : ℝ)) atTop
        (𝓝 (∫ y, f y ∂(Q : Measure X))) := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)
  let Y : ℕ → (ℕ → X) → ℝ := fun k ω ↦ f (ω k)
  have heval : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → X ↦ ω k) P (Q : Measure X) := fun k ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (Q : Measure X)) k
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun _ _ hij ↦
    ((iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun hij).comp
      hf_meas hf_meas
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦
    { aemeasurable_fst := (hf_meas.comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := (hf_meas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change Measure.map (f ∘ fun ω : ℕ → X ↦ ω k) P = Measure.map (f ∘ fun ω : ℕ → X ↦ ω 0) P
        rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
            (measurable_pi_apply k).aemeasurable, ← AEMeasurable.map_map_of_aemeasurable
            hf_meas.aemeasurable (measurable_pi_apply 0).aemeasurable,
          (heval k).map_eq, (heval 0).map_eq] }
  filter_upwards [strong_law_ae_real Y ((heval 0).integrable_comp_of_integrable hf_int) hpair
    hident] with ω hω
  have hmean : ∫ x : ℕ → X, f (x 0) ∂P = ∫ y, f y ∂(Q : Measure X) := by
    rw [← (heval 0).map_eq,
      integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable]
  dsimp only [Y] at hω
  change Tendsto (fun n ↦ (∑ i ∈ Finset.range n, f (ω i)) / ↑n) atTop
      (𝓝 (∫ x : ℕ → X, f (x 0) ∂P)) at hω
  rw [hmean] at hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) (n + 1)).symm

private lemma ae_eventually_mem_open_empiricalMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Q : ProbabilityMeasure X)
    {G : Set (ProbabilityMeasure X)} (hG : IsOpen G) (hQG : Q ∈ G) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)),
      ∀ᶠ n : ℕ in atTop, TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ G := by
  let Φ : ProbabilityMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0 := fun τ ↦ τ.toWeakDualBCNN
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦
        (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := X)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isInducing
  obtain ⟨W, hW, hGW⟩ := hΦ.isOpen_iff.1 hG
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hW (Φ Q) (by rwa [← Set.mem_preimage, hGW])
  have hg_ae : ∀ g ∈ I, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)),
      ∀ᶠ n : ℕ in atTop,
        Φ (TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) g ∈ u g := fun g hgI ↦ by
    have hgm : Measurable fun y : X ↦ (g y : ℝ) :=
      NNReal.continuous_coe.measurable.comp g.continuous.measurable
    have hgi : Integrable (fun y : X ↦ (g y : ℝ)) (Q : Measure X) :=
      ⟨hgm.aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal] using g.lintegral_lt_top_of_nnreal (Q : Measure X)⟩
    filter_upwards [strong_law_ae_infinitePi hgm hgi] with ω hω
    have htend : Tendsto (fun n : ℕ ↦
        Φ (TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) g) atTop (𝓝 (Φ Q g)) := by
      rw [← NNReal.tendsto_coe, coe_toWeakDualBCNN_eq_integral Q g]
      refine hω.congr fun n ↦ ?_
      rw [coe_toWeakDualBCNN_eq_integral,
        TauCeti.Probability.integral_empiricalMeasure (f := fun y : X ↦ (g y : ℝ))
          (NNReal.continuous_coe.comp g.continuous).stronglyMeasurable,
        smul_eq_mul, div_eq_inv_mul]
      push_cast
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun i ↦ (g (ω i) : ℝ)) (n + 1)
    exact htend.eventually ((hu g hgI).1.mem_nhds (hu g hgI).2)
  filter_upwards [(ae_ball_iff I.countable_toSet).2 hg_ae] with ω hω
  exact (I.eventually_all.2 hω).mono fun n hn ↦ by rw [← hGW]; exact hIu hn

/-- **Varadarajan's theorem on Polish Borel spaces.** For any probability measure `Q` on a Polish
Borel space `X`, the empirical measures of an i.i.d. sequence with common law `Q` converge weakly
to `Q` almost surely under the infinite product measure. -/
theorem tendsto_empiricalMeasure_ae_infinitePi {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (Q : ProbabilityMeasure X) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)),
      Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n)
        atTop (𝓝 Q) := by
  let B := TopologicalSpace.countableBasis (ProbabilityMeasure X)
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis _
  let B_Q : Set (Set (ProbabilityMeasure X)) := {U ∈ B | Q ∈ U}
  have hBQ_count : B_Q.Countable := hB_count.mono fun _ hU ↦ hU.1
  have hBQ_ae : ∀ U ∈ B_Q, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X)),
      ∀ᶠ n : ℕ in atTop, TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ U :=
    fun U hU ↦ ae_eventually_mem_open_empiricalMeasure Q (hB_basis.isOpen hU.1) hU.2
  filter_upwards [(ae_ball_iff hBQ_count).2 hBQ_ae] with ω hω
  rw [hB_basis.nhds_hasBasis.tendsto_right_iff]
  intro U hU
  exact hω U ⟨hU.1, hU.2⟩

end Varadarajan

/-! ### 3. Csiszár's nonasymptotic Sanov upper bound for convex weakly closed sets -/

section CsiszarSanov

private lemma map_empiricalMeasure_eq_map_pi {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X)).map
        (fun ω : ℕ → X ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure X)).map
        TauCeti.Probability.empiricalMeasureOfFintype := by
  let μ : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (P : Measure X)
  have h_eq : (fun ω : ℕ → X ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) =
      TauCeti.Probability.empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ ω i :=
    funext fun ω ↦ ProbabilityMeasure.toMeasure_injective <| by
      rw [TauCeti.Probability.empiricalMeasure_toMeasure, Function.comp_apply,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (ω i)) (n + 1)).symm
  have hpi : HasLaw (fun (ω : ℕ → X) (i : Fin (n + 1)) ↦ ω i)
      (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure X)) μ :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ (P : Measure X)) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (P : Measure X)) i).hasLaw
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable,
    hpi.map_eq]

private lemma map_empirical_boundedContinuous_open_le {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (P : ProbabilityMeasure X) (f : X →ᵇ ℝ)
    (α : ℝ) (n : ℕ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure X)).map
        TauCeti.Probability.empiricalMeasureOfFintype)
        {τ : ProbabilityMeasure X |
          α < ∫ y, f y ∂(τ : Measure X) - Real.log (∫ y, Real.exp (f y) ∂(P : Measure X))} ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * α))) := by
  let Z : ℝ := ∫ y, Real.exp (f y) ∂(P : Measure X)
  have hf_int : Integrable (fun y ↦ Real.exp (f y)) (P : Measure X) :=
    .of_bound (Real.continuous_exp.comp f.continuous).aestronglyMeasurable (Real.exp ‖f‖)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y))))
  have hZ_pos : 0 < Z := integral_exp_pos hf_int
  let U : Set (ProbabilityMeasure X) := {τ | α < ∫ y, f y ∂(τ : Measure X) - Real.log Z}
  have hpre_eq : TauCeti.Probability.empiricalMeasureOfFintype ⁻¹' U =
      {x : Fin (n + 1) → X |
        α < (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i) - Real.log Z} := by
    ext x
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).sub
        continuous_const)).measurableSet
  rw [Measure.map_apply TauCeti.Probability.measurable_empiricalMeasureOfFintype hU_meas]
  let mP : Measure (Fin (n + 1) → X) := Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure X)
  let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (f y))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp f.continuous.measurable.exp
  have hG_int : ∫⁻ x, (∏ i : Fin (n + 1), g (x i)) ∂mP = ENNReal.ofReal (Z ^ (n + 1)) := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (P : Measure X)) fun _ ↦ hgm]
    have hg_int : ∫⁻ y, g y ∂(P : Measure X) = ENNReal.ofReal Z :=
      (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    simp [hg_int, ENNReal.ofReal_pow hZ_pos.le]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * (α + Real.log Z)))
  have hsub : TauCeti.Probability.empiricalMeasureOfFintype ⁻¹' U ⊆
      {x : Fin (n + 1) → X | c ≤ ∏ i : Fin (n + 1), g (x i)} := fun x hx ↦ by
    rw [hpre_eq] at hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) * (α + Real.log Z) < ∑ i : Fin (n + 1), f (x i) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne'] using mul_lt_mul_of_pos_left
        (by linarith : α + Real.log Z < (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) hn_pos
    rw [show (∏ i : Fin (n + 1), g (x i)) = ENNReal.ofReal (Real.exp (∑ i, f (x i))) from by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2.le)
  have hmarkov : c * mP (TauCeti.Probability.empiricalMeasureOfFintype ⁻¹' U) ≤
      ENNReal.ofReal (Z ^ (n + 1)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans <|
      (mul_meas_ge_le_lintegral₀ (Finset.measurable_prod _ fun i _ ↦
        hgm.comp (measurable_pi_apply i)).aemeasurable c).trans hG_int.le
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (α + Real.log Z))))
  have hwc : w * c = 1 := by
    dsimp only [w, c]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc mP (TauCeti.Probability.empiricalMeasureOfFintype ⁻¹' U)
      = w * (c * mP (TauCeti.Probability.empiricalMeasureOfFintype ⁻¹' U)) := by
        rw [← mul_assoc, hwc, one_mul]
    _ ≤ w * ENNReal.ofReal (Z ^ (n + 1)) := mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * α))) := by
        have hZpow : Real.exp ((n + 1 : ℝ) * (α + Real.log Z)) =
            Real.exp ((n + 1 : ℝ) * α) * Z ^ (n + 1) := by
          rw [mul_add, Real.exp_add, show (n + 1 : ℝ) * Real.log Z =
              ((n + 1 : ℕ) : ℝ) * Real.log Z by push_cast; rfl,
            Real.exp_nat_mul, Real.exp_log hZ_pos]
        dsimp only [w]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_neg, hZpow, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_pos hZ_pos _).ne', mul_one, ← Real.exp_neg]

private def liftNNRealBCF {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) : X →ᵇ ℝ where
  toContinuousMap := ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  map_bounded' := by
    obtain ⟨C, hC⟩ := f.map_bounded'
    refine ⟨C, fun x y ↦ ?_⟩
    have hxy : dist (f x) (f y) ≤ C := hC x y
    rw [NNReal.dist_eq] at hxy
    simpa only [Real.dist_eq] using hxy

private lemma liftNNRealBCF_apply {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) (x : X) :
    liftNNRealBCF f x = (f x : ℝ) := rfl

private lemma integral_sum_finset {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hmain : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
      (∫ x, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ) ∧
        Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
        intro ht
        have ha_int : Integrable (f a) μ := ht a (Finset.mem_insert_self a t)
        obtain ⟨ih_eq, ih_int⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        simp only [Finset.sum_insert ha]
        exact ⟨by rw [integral_add ha_int ih_int, ih_eq], ha_int.add ih_int⟩
  exact (hmain s hf).1

private lemma exists_boundedContinuous_separating_compact_closed {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {K C : Set (ProbabilityMeasure X)} (hK_comp : IsCompact K) (hC_closed : IsClosed C)
    (hdisj : Disjoint K C)
    (hK_conv : ∀ μ ∈ K, ∀ ν ∈ K, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ K)
    (hC_conv : ∀ μ ∈ C, ∀ ν ∈ C, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ C) :
    ∃ (g : X →ᵇ ℝ) (β : ℝ),
      (∀ R ∈ K, ∫ x, g x ∂(R : Measure X) < β) ∧
      (∀ R ∈ C, β ≤ ∫ x, g x ∂(R : Measure X)) := by
  classical
  let Φ : ProbabilityMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0 := fun τ ↦ τ.toWeakDualBCNN
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦
        (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := X)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isInducing
  have hex_nbhd : ∀ R ∈ K, ∃ (I : Finset (X →ᵇ ℝ≥0)) (ε : ℝ), 0 < ε ∧
      {τ : ProbabilityMeasure X | ∀ f ∈ I, dist (Φ τ f) (Φ R f) < ε} ⊆ Cᶜ := fun R hRK ↦ by
    obtain ⟨W, hW, hCW⟩ := hΦ.isOpen_iff.1 hC_closed.isOpen_compl
    have hΦR : Φ R ∈ W := by
      rw [← Set.mem_preimage, hCW]
      exact Set.disjoint_left.1 hdisj hRK
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hW (Φ R) hΦR
    by_cases hI : I.Nonempty
    · choose δ hδ_pos hδ_sub using fun f (hf : f ∈ I) ↦
        Metric.isOpen_iff.1 (hu f hf).1 (Φ R f) (hu f hf).2
      let ε : ℝ := I.inf' hI fun g ↦ if hg : g ∈ I then δ g hg else 1
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hI).2 fun g hg ↦ by
        simp only [hg, ↓reduceDIte]; exact hδ_pos g hg
      refine ⟨I, ε, hε_pos, fun τ hτ ↦ ?_⟩
      rw [← hCW]
      refine hIu fun f hf ↦ hδ_sub f hf ?_
      rw [Metric.mem_ball]
      have hle : ε ≤ δ f hf := by
        have h1 : ε ≤ if hg : f ∈ I then δ f hg else 1 :=
          Finset.inf'_le (fun g ↦ if hg : g ∈ I then δ g hg else 1) hf
        rwa [dite_eq_left (Finset.mem_coe.mp hf)] at h1
      exact (hτ f hf).trans_le hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      refine ⟨∅, 1, zero_lt_one, fun τ _ ↦ ?_⟩
      rw [← hCW]
      exact hIu fun f hf ↦ by simp [hI] at hf
  choose I_R ε_R hε_pos hsub_R using fun R : K ↦ hex_nbhd R.1 R.2
  let U_R : K → Set (ProbabilityMeasure X) := fun R ↦
    {τ : ProbabilityMeasure X | ∀ f ∈ I_R R, dist (Φ τ f) (Φ R.1 f) < ε_R R / 2}
  have hU_open : ∀ R : K, IsOpen (U_R R) := fun R ↦ by
    have heq : U_R R =
        ⋂ f ∈ I_R R, {τ : ProbabilityMeasure X | dist (Φ τ f) (Φ R.1 f) < ε_R R / 2} := by
      ext τ; simp [U_R]
    rw [heq]
    refine isOpen_biInter_finset fun f _ ↦ ?_
    have hcont_f : Continuous fun τ : ProbabilityMeasure X ↦ Φ τ f :=
      ProbabilityMeasure.continuous_testAgainstNN_eval f
    exact isOpen_lt (hcont_f.dist continuous_const) continuous_const
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover U_R hU_open fun R hR ↦
    Set.mem_iUnion.2 ⟨⟨R, hR⟩, fun f _ ↦ by simp [half_pos (hε_pos ⟨R, hR⟩)]⟩
  let F₀ : Finset (X →ᵇ ℝ≥0) := t.biUnion I_R
  let N : ℕ := F₀.card
  let e : Fin N ≃ F₀ := F₀.equivFin.symm
  let φ : Fin N → (X →ᵇ ℝ) := fun i ↦ liftNNRealBCF (e i).1
  let π : ProbabilityMeasure X → EuclideanSpace ℝ (Fin N) := fun τ ↦
    WithLp.toLp 2 fun i : Fin N ↦ ∫ x, φ i x ∂(τ : Measure X)
  have hπ_cont : Continuous π :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp <|
      continuous_pi fun i ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction (φ i)
  have hπ_mix : ∀ (μ ν : ProbabilityMeasure X) (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      π (((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure) =
        (a : ℝ) • π μ + (b : ℝ) • π ν := fun μ ν a b hab ↦ by
    have hprob : IsProbabilityMeasure
        ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
      ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
    ext i
    simp only [π, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change ∫ x, φ i x ∂((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) =
      (a : ℝ) * ∫ x, φ i x ∂(μ : Measure X) + (b : ℝ) * ∫ x, φ i x ∂(ν : Measure X)
    rw [integral_add_measure ((φ i).integrable _ |>.smul_measure ENNReal.coe_ne_top)
      ((φ i).integrable _ |>.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp [smul_eq_mul]
  have hπK_conv : Convex ℝ (π '' K) := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Subtype.ext hab
    have hprob : IsProbabilityMeasure
        ((a' : ℝ≥0∞) • (μ : Measure X) + (b' : ℝ≥0∞) • (ν : Measure X)) :=
      ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.coe_add, hab', ENNReal.coe_one]⟩
    refine ⟨((a' : ℝ≥0∞) • (μ : Measure X) + (b' : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure,
      hK_conv μ hμ ν hν a' b' hab', ?_⟩
    exact hπ_mix μ ν a' b' hab'
  have hπC_conv : Convex ℝ (π '' C) := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Subtype.ext hab
    have hprob : IsProbabilityMeasure
        ((a' : ℝ≥0∞) • (μ : Measure X) + (b' : ℝ≥0∞) • (ν : Measure X)) :=
      ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.coe_add, hab', ENNReal.coe_one]⟩
    refine ⟨((a' : ℝ≥0∞) • (μ : Measure X) + (b' : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure,
      hC_conv μ hμ ν hν a' b' hab', ?_⟩
    exact hπ_mix μ ν a' b' hab'
  have hsep_dist : ∃ δ : ℝ, 0 < δ ∧ ∀ R ∈ K, ∀ τ ∈ C, δ ≤ dist (π R) (π τ) := by
    by_cases ht_ne : t.Nonempty
    · let δ : ℝ := (t.inf' ht_ne ε_R) / 2
      have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff ht_ne).2 fun R _ ↦ hε_pos R)
      refine ⟨δ, hδ_pos, fun R hRK τ hτC ↦ ?_⟩
      obtain ⟨R₀, hR₀t, hRR₀⟩ := Set.mem_iUnion₂.1 (ht hRK)
      have hnot : τ ∉ {σ : ProbabilityMeasure X |
          ∀ f ∈ I_R R₀, dist (Φ σ f) (Φ R₀.1 f) < ε_R R₀} := fun hmem ↦ hsub_R R₀ hmem hτC
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨f, hfI, hdist⟩ := hnot
      have hfF₀ : f ∈ F₀ := Finset.mem_biUnion.2 ⟨R₀, hR₀t, hfI⟩
      let i : Fin N := e.symm ⟨f, hfF₀⟩
      have hφi : φ i = liftNNRealBCF f := by simp [φ, i]
      have hcoord : ε_R R₀ / 2 ≤ dist (π R) (π τ) := by
        have h1 := coe_toWeakDualBCNN_eq_integral τ f
        have hcoord_i : |∫ x, φ i x ∂(R : Measure X) - ∫ x, φ i x ∂(τ : Measure X)| ≤
            dist (π R) (π τ) := by
          have hnorm := PiLp.norm_apply_le (p := 2) (π R - π τ) i
          simpa [π, dist_eq_norm, Real.norm_eq_abs] using hnorm
        have h1' : ∫ x, φ i x ∂(τ : Measure X) = ((Φ τ f : ℝ≥0) : ℝ) := by
          rw [hφi, h1]; rfl
        have hR_close : dist (Φ R f) (Φ R₀.1 f) < ε_R R₀ / 2 := hRR₀ f hfI
        rw [NNReal.dist_eq] at hdist hR_close
        have hR_int : |∫ x, φ i x ∂(R : Measure X) - ((Φ R₀.1 f : ℝ≥0) : ℝ)| < ε_R R₀ / 2 := by
          have h3 : ∫ x, φ i x ∂(R : Measure X) = ((Φ R f : ℝ≥0) : ℝ) := by
            rw [hφi, coe_toWeakDualBCNN_eq_integral]; rfl
          rwa [h3]
        have htri : |((Φ τ f : ℝ≥0) : ℝ) - ((Φ R₀.1 f : ℝ≥0) : ℝ)| ≤
            |((Φ τ f : ℝ≥0) : ℝ) - ∫ x, φ i x ∂(R : Measure X)| +
              |∫ x, φ i x ∂(R : Measure X) - ((Φ R₀.1 f : ℝ≥0) : ℝ)| := abs_sub_le _ _ _
        rw [h1', abs_sub_comm] at hcoord_i
        linarith
      exact (div_le_div_of_nonneg_right (Finset.inf'_le ε_R hR₀t) zero_le_two).trans hcoord
    · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
      refine ⟨1, zero_lt_one, fun R hRK _ _ ↦ ?_⟩
      have hempty := ht hRK
      simp [ht_ne] at hempty
  obtain ⟨δ, hδ_pos, hsep_dist⟩ := hsep_dist
  have hdisj_cl : Disjoint (π '' K) (closure (π '' C)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨R, hRK, rfl⟩ hy
    obtain ⟨z, hzC, hzy⟩ := Metric.mem_closure_iff.1 hy (δ / 2) (half_pos hδ_pos)
    obtain ⟨τ, hτC, rfl⟩ := hzC
    have h1 := hsep_dist R hRK τ hτC
    linarith
  obtain ⟨L, u, v, hLK, huv, hLC⟩ :=
    geometric_hahn_banach_compact_closed hπK_conv (hK_comp.image hπ_cont)
      hπC_conv.closure isClosed_closure hdisj_cl
  let w : Fin N → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
  let g : X →ᵇ ℝ := ∑ i : Fin N, w i • φ i
  have hg_int : ∀ R : ProbabilityMeasure X, ∫ x, g x ∂(R : Measure X) = L (π R) := fun R ↦ by
    have hdecomp :
        π R = ∑ i : Fin N, (∫ x, φ i x ∂(R : Measure X)) • EuclideanSpace.single i 1 := by
      apply (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).injective
      ext j
      simp [π, map_sum, map_smul, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
    calc ∫ x, g x ∂(R : Measure X)
        = ∑ i : Fin N, w i * ∫ x, φ i x ∂(R : Measure X) := by
            simp only [g, FunLike.coe_sum, Finset.sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [integral_sum_finset _ _ _ fun i _ ↦ ((φ i).integrable _).const_mul _]
            simp [integral_const_mul]
      _ = L (π R) := by
            conv_rhs => rw [hdecomp, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨g, u, fun R hRK ↦ ?_, fun R hRC ↦ ?_⟩
  · rw [hg_int]
    exact hLK (π R) (Set.mem_image_of_mem π hRK)
  · rw [hg_int]
    exact (huv.trans (hLC (π R) (subset_closure (Set.mem_image_of_mem π hRC)))).le

private lemma exists_tilt_mgf_lt_exp_neg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (P : ProbabilityMeasure X) (g : X →ᵇ ℝ) (β c : ℝ) (hc : 0 < c)
    (hsep : ∀ R : ProbabilityMeasure X,
      klDiv (R : Measure X) (P : Measure X) ≤ ENNReal.ofReal c →
        ∫ x, g x ∂(R : Measure X) < β) :
    ∃ t : ℝ, 0 < t ∧ ∫ x, Real.exp (t * (g x - β)) ∂(P : Measure X) < Real.exp (-c) := by
  let h : X →ᵇ ℝ := g - BoundedContinuousFunction.const X β
  have hh_apply : ∀ x, h x = g x - β := fun _ ↦ rfl
  have hP_mem : klDiv (P : Measure X) (P : Measure X) ≤ ENNReal.ofReal c := by simp
  have hPh_neg : ∫ x, h x ∂(P : Measure X) < 0 := by
    have hgP := hsep P hP_mem
    have hsub : ∫ x, h x ∂(P : Measure X) = ∫ x, g x ∂(P : Measure X) - β := by
      simp_rw [hh_apply]
      rw [integral_sub (g.integrable _) (integrable_const β)]
      simp
    linarith
  have hint_exp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * h x)) (P : Measure X) := fun t ↦
    .of_bound (Real.continuous_exp.comp (continuous_const.mul h.continuous)).aestronglyMeasurable
      (Real.exp (|t| * ‖h‖)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm x)) (abs_nonneg t))
  have hinterior : interior (integrableExpSet h (P : Measure X)) = Set.univ := by
    rw [interior_eq_univ]
    ext t
    simpa [integrableExpSet] using hint_exp t
  let φ : ℝ → ℝ := mgf h (P : Measure X)
  have hφ_eq : ∀ t : ℝ, φ t = ∫ x, Real.exp (t * (g x - β)) ∂(P : Measure X) := fun _ ↦ rfl
  have hφ_cont : Continuous φ := continuous_mgf hint_exp
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (∫ x, h x * Real.exp (t * h x) ∂(P : Measure X)) t := fun t ↦ by
    simpa [φ] using hasDerivAt_mgf (hinterior.symm ▸ Set.mem_univ t)
  have hφ_zero : φ 0 = 1 := by simp [φ]
  have hφ_not_min_zero : ∃ t₁ : ℝ, 0 < t₁ ∧ φ t₁ < 1 := by
    have hd0 := hφ_deriv 0
    simp only [zero_mul, Real.exp_zero, mul_one] at hd0
    have hlim : Tendsto (fun t ↦ (φ t - φ 0) / (t - 0)) (𝓝[>] 0)
        (𝓝 (∫ x, h x ∂(P : Measure X))) :=
      hd0.tendsto_slope_zero_right.congr fun t ↦ by simp [div_eq_inv_mul]
    obtain ⟨t₁, ht₁_lt, ht₁_pos⟩ :=
      ((hlim.eventually (gt_mem_nhds hPh_neg)).and self_mem_nhdsWithin).exists
    rw [sub_zero, div_lt_iff₀ ht₁_pos, zero_mul, sub_lt_iff_lt_add, zero_add, hφ_zero] at ht₁_lt
    exact ⟨t₁, ht₁_pos, ht₁_lt⟩
  obtain ⟨t₁, ht₁_pos, ht₁_lt⟩ := hφ_not_min_zero
  suffices hnonneg : ∃ t : ℝ, 0 ≤ t ∧ φ t < Real.exp (-c) by
    obtain ⟨t, ht0, hlt⟩ := hnonneg
    rcases ht0.eq_or_lt with rfl | ht_pos
    · rw [hφ_zero] at hlt
      exact absurd hlt (not_lt.2 (Real.exp_le_one_iff.2 (by linarith)))
    · exact ⟨t, ht_pos, hφ_eq t ▸ hlt⟩
  by_cases hpos_mass : (P : Measure X) {x | 0 < h x} = 0
  · have hae_le : ∀ᵐ x ∂(P : Measure X), h x ≤ 0 := by
      rw [ae_iff]
      simpa [not_le] using hpos_mass
    let S₀ : Set X := {x | h x = 0}
    have hS₀_meas : MeasurableSet S₀ := isClosed_eq h.continuous continuous_const |>.measurableSet
    let p₀ : ℝ := (P : Measure X).real S₀
    have hp₀_lt : p₀ < Real.exp (-c) := by
      by_cases hPS₀ : (P : Measure X) S₀ = 0
      · dsimp only [p₀]
        rw [measureReal_def, hPS₀, ENNReal.toReal_zero]
        exact Real.exp_pos _
      · let Qm : Measure X := ((P : Measure X) S₀)⁻¹ • (P : Measure X).restrict S₀
        have hQ_prob : IsProbabilityMeasure Qm := ⟨by
          rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
            ENNReal.inv_mul_cancel hPS₀ (measure_ne_top _ _)]⟩
        let Q : ProbabilityMeasure X := Qm.toProbabilityMeasure
        have hQ_supp : ∀ᵐ x ∂(Q : Measure X), x ∈ S₀ := by
          rw [ae_iff]
          change Qm S₀ᶜ = 0
          simp [Qm, Measure.restrict_apply hS₀_meas.compl]
        have hQg : ∫ x, g x ∂(Q : Measure X) = β := by
          have hQh : ∫ x, h x ∂(Q : Measure X) = 0 :=
            integral_eq_zero_of_ae (hQ_supp.mono fun _ hx ↦ hx)
          have hsub : ∫ x, h x ∂(Q : Measure X) = ∫ x, g x ∂(Q : Measure X) - β := by
            simp_rw [hh_apply]
            rw [integral_sub (g.integrable _) (integrable_const β)]
            simp
          linarith
        have hQ_not_K : ¬ klDiv (Q : Measure X) (P : Measure X) ≤ ENNReal.ofReal c := fun hle ↦
          (hsep Q hle).ne hQg
        have hQ_ac : (Q : Measure X) ≪ (P : Measure X) :=
          (Measure.restrict_le_self.absolutelyContinuous).smul_left _
        have hQ_dens : (Q : Measure X) =
            (P : Measure X).withDensity (S₀.indicator fun _ ↦ ((P : Measure X) S₀)⁻¹) := by
          ext s hs
          rw [withDensity_apply _ hs, lintegral_indicator hS₀_meas, setLIntegral_const]
          change ((P : Measure X) S₀)⁻¹ * ((P : Measure X).restrict S₀) s =
            ((P : Measure X) S₀)⁻¹ * ((P : Measure X).restrict s) S₀
          rw [Measure.restrict_apply hs, Measure.restrict_apply hS₀_meas, Set.inter_comm]
        have hrn : (Q : Measure X).rnDeriv (P : Measure X) =ᵐ[(P : Measure X)]
            S₀.indicator fun _ ↦ ((P : Measure X) S₀)⁻¹ := by
          conv_lhs => rw [hQ_dens]
          exact Measure.rnDeriv_withDensity _ (measurable_const.indicator hS₀_meas)
        have hllr_ae : llr (Q : Measure X) (P : Measure X) =ᵐ[(Q : Measure X)]
            fun _ ↦ -Real.log p₀ := by
          filter_upwards [hQ_ac hrn, hQ_supp] with x hx hxs
          rw [llr_def]
          dsimp only
          rw [hx, Set.indicator_of_mem hxs, ENNReal.toReal_inv, Real.log_inv]
          rfl
        have hkl_eq : klDiv (Q : Measure X) (P : Measure X) = ENNReal.ofReal (-Real.log p₀) := by
          rw [klDiv_of_ac_of_integrable hQ_ac ((integrable_const _).congr hllr_ae.symm),
            integral_congr_ae hllr_ae]
          simp [probReal_univ]
        rw [hkl_eq, ENNReal.ofReal_le_ofReal_iff hc.le, not_le] at hQ_not_K
        calc p₀ = Real.exp (Real.log p₀) := (Real.exp_log
              (ENNReal.toReal_pos hPS₀ (measure_ne_top _ _))).symm
          _ < Real.exp (-c) := Real.exp_lt_exp.2 (by linarith)
    have htend_p₀ : Tendsto (fun k : ℕ ↦ φ k) atTop (𝓝 p₀) := by
      have hdom : Tendsto (fun k : ℕ ↦ ∫ x, Real.exp ((k : ℝ) * h x) ∂(P : Measure X)) atTop
          (𝓝 (∫ x, S₀.indicator (fun _ ↦ (1 : ℝ)) x ∂(P : Measure X))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (hint_exp k).aestronglyMeasurable) (integrable_const 1)
          (fun k ↦ hae_le.mono fun x hx ↦ ?_) (hae_le.mono fun x hx ↦ ?_)
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hx)
        · by_cases hxs : x ∈ S₀
          · have hx0 : h x = 0 := hxs
            simp [S₀, hx0]
          · have hx_neg : h x < 0 := lt_of_le_of_ne hx hxs
            rw [Set.indicator_of_notMem hxs]
            exact Real.tendsto_exp_atBot.comp
              (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hx_neg)
      have hint_ind : ∫ x, S₀.indicator (fun _ ↦ (1 : ℝ)) x ∂(P : Measure X) = p₀ := by
        rw [integral_indicator_const 1 hS₀_meas, smul_eq_mul, mul_one]
      rwa [hint_ind] at hdom
    obtain ⟨k, hk⟩ := (htend_p₀.eventually (gt_mem_nhds hp₀_lt)).exists
    exact ⟨k, Nat.cast_nonneg k, hk⟩
  · have hunion : {x | 0 < h x} = ⋃ k : ℕ, {x | ((k + 1 : ℝ))⁻¹ ≤ h x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (h x)⁻¹
      refine ⟨k, ?_⟩
      have hk_pos : (0 : ℝ) < k + 1 := by positivity
      rw [inv_le_comm₀ hk_pos hx]
      linarith
    rw [hunion] at hpos_mass
    obtain ⟨k, hk_ne⟩ : ∃ k : ℕ, (P : Measure X) {x | ((k + 1 : ℝ))⁻¹ ≤ h x} ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpos_mass (measure_iUnion_null hall)
    let δ : ℝ := ((k + 1 : ℝ))⁻¹
    let Eδ : Set X := {x | δ ≤ h x}
    have hEδ_meas : MeasurableSet Eδ := isClosed_le continuous_const h.continuous |>.measurableSet
    have hEδ_pos : 0 < (P : Measure X).real Eδ :=
      ENNReal.toReal_pos hk_ne (measure_ne_top _ _)
    have hφ_ge : ∀ t : ℝ, 0 ≤ t → Real.exp (t * δ) * (P : Measure X).real Eδ ≤ φ t := fun t ht ↦ by
      calc Real.exp (t * δ) * (P : Measure X).real Eδ
          = ∫ _ in Eδ, Real.exp (t * δ) ∂(P : Measure X) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Eδ, Real.exp (t * h x) ∂(P : Measure X) :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                (hint_exp t).integrableOn hEδ_meas fun x hx ↦
                  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx ht)
        _ ≤ φ t :=
              setIntegral_le_integral (hint_exp t) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hlower_atTop : Tendsto (fun t : ℝ ↦ Real.exp (t * δ) * (P : Measure X).real Eδ)
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_id.atTop_mul_const (by positivity : 0 < δ))).atTop_mul_const hEδ_pos
    obtain ⟨T, hT_val, hT_ge⟩ :=
      ((hlower_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop t₁)).exists
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (ht₁_pos.le.trans hT_ge)) hφ_cont.continuousOn
    have htstar_ne0 : tstar ≠ 0 := fun h0 ↦ by
      have hle : φ tstar ≤ φ t₁ := htstar_min ⟨ht₁_pos.le, hT_ge⟩
      rw [h0, hφ_zero] at hle
      linarith
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 (Ne.symm htstar_ne0)
    have htstar_global : IsMinOn φ (Set.Ici 0) tstar := fun t ht ↦ by
      rcases le_total t T with htT | htT
      · exact htstar_min ⟨ht, htT⟩
      · have ht_pos : 0 ≤ t := ht
        calc φ tstar ≤ φ t₁ := htstar_min ⟨ht₁_pos.le, hT_ge⟩
          _ ≤ 1 := ht₁_lt.le
          _ ≤ Real.exp (T * δ) * (P : Measure X).real Eδ := hT_val
          _ ≤ Real.exp (t * δ) * (P : Measure X).real Eδ :=
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htT (by positivity))) hEδ_pos.le
          _ ≤ φ t := hφ_ge t ht_pos
    have hderiv0 : ∫ x, h x * Real.exp (tstar * h x) ∂(P : Measure X) = 0 :=
      (htstar_global.isLocalMin (Ici_mem_nhds htstar_pos)).hasDerivAt_eq_zero (hφ_deriv tstar)
    let Rm : Measure X := (P : Measure X).tilted (fun x ↦ tstar * h x)
    have hR_prob : IsProbabilityMeasure Rm := isProbabilityMeasure_tilted (hint_exp tstar)
    let R : ProbabilityMeasure X := Rm.toProbabilityMeasure
    have hRh : ∫ x, h x ∂(R : Measure X) = 0 := by
      change ∫ x, h x ∂Rm = 0
      rw [integral_tilted]
      simp_rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm _ _ (h _), integral_mul_const,
        mul_comm (Real.exp _)]
      rw [hderiv0, zero_mul]
    have hRg : ∫ x, g x ∂(R : Measure X) = β := by
      have hsub : ∫ x, h x ∂(R : Measure X) = ∫ x, g x ∂(R : Measure X) - β := by
        simp_rw [hh_apply]
        rw [integral_sub (g.integrable _) (integrable_const β)]
        simp
      linarith
    have hR_not_K : ¬ klDiv (R : Measure X) (P : Measure X) ≤ ENNReal.ofReal c := fun hle ↦
      (hsep R hle).ne hRg
    have hkl_eq : klDiv (R : Measure X) (P : Measure X) = ENNReal.ofReal (-Real.log (φ tstar)) := by
      have htilt := TauCeti.Probability.klDiv_tilted_eq_ofReal (μ := (P : Measure X))
        (f := fun x ↦ tstar * h x) (hint_exp tstar) (h.integrable Rm |>.const_mul tstar)
      change klDiv Rm (P : Measure X) = _
      rw [htilt]
      congr 1
      have h0 : ∫ x, tstar * h x ∂Rm = 0 := by
        rw [integral_const_mul, show ∫ x, h x ∂Rm = ∫ x, h x ∂(R : Measure X) from rfl, hRh,
          mul_zero]
      rw [h0, zero_sub]
      rfl
    rw [hkl_eq, ENNReal.ofReal_le_ofReal_iff hc.le, not_le] at hR_not_K
    refine ⟨tstar, htstar_pos.le, ?_⟩
    calc φ tstar = Real.exp (Real.log (φ tstar)) :=
          (Real.exp_log (integral_exp_pos (hint_exp tstar))).symm
      _ < Real.exp (-c) := Real.exp_lt_exp.2 (by linarith)

private lemma csiszar_sanov_convex_closed_of_lt_iInf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (P : ProbabilityMeasure X)
    {C : Set (ProbabilityMeasure X)} (hC_closed : IsClosed C)
    (hC_conv : ∀ μ ∈ C, ∀ ν ∈ C, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ C)
    {c : ℝ} (hc_pos : 0 < c)
    (hc_lt : ENNReal.ofReal c < ⨅ R ∈ C, InformationTheory.klDiv (R : Measure X) (P : Measure X))
    (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X))
        {ω : ℕ → X | TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ C} ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))) := by
  let K : Set (ProbabilityMeasure X) :=
    {R : ProbabilityMeasure X | InformationTheory.klDiv (R : Measure X) (P : Measure X) ≤
      ENNReal.ofReal c}
  have hK_comp : IsCompact K := by
    have hsub := (TauCeti.Probability.isGoodRateFunction_sanovRate_polish P).isCompact_sublevel
      (ENNReal.ofReal c) ENNReal.ofReal_ne_top
    simpa only [K, TauCeti.Probability.sanovRate_def] using hsub
  have hK_conv : ∀ μ ∈ K, ∀ ν ∈ K, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ K :=
    fun μ hμ ν hν a b hab ↦ by
      dsimp only [K, Set.mem_ofPred_eq] at hμ hν ⊢
      refine (TauCeti.klDiv_smul_add_smul_le (μ := (μ : Measure X)) (ν := (ν : Measure X))
        (ρ := (P : Measure X)) hab).trans ?_
      calc (a : ℝ≥0∞) * klDiv (μ : Measure X) (P : Measure X) +
              (b : ℝ≥0∞) * klDiv (ν : Measure X) (P : Measure X)
          ≤ (a : ℝ≥0∞) * ENNReal.ofReal c + (b : ℝ≥0∞) * ENNReal.ofReal c :=
            add_le_add (mul_le_mul_of_nonneg_left hμ bot_le) (mul_le_mul_of_nonneg_left hν bot_le)
        _ = ((a + b : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c := by rw [ENNReal.coe_add, add_mul]
        _ = ENNReal.ofReal c := by rw [hab, ENNReal.coe_one, one_mul]
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    intro R hRK hRC
    exact hc_lt.not_ge ((biInf_le (fun R' : ProbabilityMeasure X ↦
      klDiv (R' : Measure X) (P : Measure X)) hRC).trans hRK)
  obtain ⟨g, β, hKg, hCg⟩ := exists_boundedContinuous_separating_compact_closed
    hK_comp hC_closed hdisj hK_conv hC_conv
  obtain ⟨t, ht_pos, ht_mgf⟩ := exists_tilt_mgf_lt_exp_neg P g β c hc_pos hKg
  let ft : X →ᵇ ℝ := t • g
  let Zt : ℝ := ∫ x, Real.exp (ft x) ∂(P : Measure X)
  have hshift_int : Integrable (fun x ↦ Real.exp (t * (g x - β))) (P : Measure X) :=
    .of_bound (Real.continuous_exp.comp
      (continuous_const.mul (g.continuous.sub continuous_const))).aestronglyMeasurable
      (Real.exp (t * (‖g‖ + |β|))) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht_pos.le)
        exact ((le_abs_self _).trans (abs_sub _ _)).trans
          (add_le_add ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm y)) le_rfl))
  have hZt_eq : Zt = Real.exp (t * β) * ∫ x, Real.exp (t * (g x - β)) ∂(P : Measure X) := by
    have hsplit : ∀ x, Real.exp (ft x) = Real.exp (t * β) * Real.exp (t * (g x - β)) := fun x ↦ by
      simp only [ft, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [Zt, hsplit, integral_const_mul]
  have hlogZt : Real.log Zt =
      t * β + Real.log (∫ x, Real.exp (t * (g x - β)) ∂(P : Measure X)) := by
    rw [hZt_eq, Real.log_mul (Real.exp_pos (t * β)).ne' (integral_exp_pos hshift_int).ne',
      Real.log_exp]
  have hC_sub : C ⊆ {R : ProbabilityMeasure X |
      c < ∫ x, ft x ∂(R : Measure X) - Real.log Zt} := fun R hRC ↦ by
    simp only [Set.mem_ofPred_eq]
    have hRg : β ≤ ∫ x, g x ∂(R : Measure X) := hCg R hRC
    have hRft : ∫ x, ft x ∂(R : Measure X) = t * ∫ x, g x ∂(R : Measure X) := by
      simp only [ft, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [hRft, hlogZt]
    have hlog_lt : Real.log (∫ x, Real.exp (t * (g x - β)) ∂(P : Measure X)) < -c :=
      (Real.log_lt_iff_lt_exp (integral_exp_pos hshift_int)).2 ht_mgf
    have htβ : t * β ≤ t * ∫ x, g x ∂(R : Measure X) :=
      mul_le_mul_of_nonneg_left hRg ht_pos.le
    linarith
  have hmeas_emp : Measurable
      (fun ω : ℕ → X ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) :=
    TauCeti.Probability.measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i
  have hpi_eq : (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X))
      {ω : ℕ → X | TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ C} =
      ((Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure X)).map
        TauCeti.Probability.empiricalMeasureOfFintype) C := by
    rw [← map_empiricalMeasure_eq_map_pi P n, Measure.map_apply hmeas_emp hC_closed.measurableSet]
    rfl
  rw [hpi_eq]
  exact (measure_mono hC_sub).trans (map_empirical_boundedContinuous_open_le P ft c n)

/-- **Csiszár's nonasymptotic Sanov upper bound for convex weakly closed sets.** On a Polish Borel
space `X`, for any probability measure `P`, any weakly closed convex subset `C` of
`ProbabilityMeasure X`, and every `n : ℕ`, the `(n + 1)`-sample empirical measure falls in `C` with
probability at most `exp(-(n + 1) inf_{R ∈ C} klDiv R P)`. -/
theorem csiszar_sanov_convex_closed_le {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ProbabilityMeasure X)
    {C : Set (ProbabilityMeasure X)} (hC_closed : IsClosed C)
    (hC_conv : ∀ μ ∈ C, ∀ ν ∈ C, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ C)
    (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X))
        {ω : ℕ → X | TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ C} ≤
      EReal.exp (-((n + 1 : ℝ) : EReal) *
        ((⨅ R ∈ C, InformationTheory.klDiv (R : Measure X) (P : Measure X) : ℝ≥0∞) : EReal)) := by
  set I_C : ℝ≥0∞ := ⨅ R ∈ C, InformationTheory.klDiv (R : Measure X) (P : Measure X)
  rcases eq_or_ne I_C 0 with h0 | hne0
  · rw [h0]
    simp [prob_le_one]
  rcases eq_or_ne I_C ∞ with htop | hnetop
  · have hzero : (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X))
        {ω : ℕ → X | TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ C} = 0 := by
      refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [zero_add]
      have hexp_lim : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))))
          atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          (Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
            (by linarith : -((n + 1 : ℝ)) < 0)).congr fun c ↦ by dsimp; ring))
      obtain ⟨c, hc_lt, hc_pos⟩ := ((hexp_lim.eventually (gt_mem_nhds
        (ENNReal.coe_pos.2 hε))).and (eventually_gt_atTop (0 : ℝ))).exists
      have hlt_top : ENNReal.ofReal c < I_C := by
        rw [htop]
        exact ENNReal.ofReal_lt_top
      exact (csiszar_sanov_convex_closed_of_lt_iInf P hC_closed hC_conv hc_pos hlt_top n).trans
        hc_lt.le
    rw [hzero]
    exact bot_le
  · set D : ℝ := I_C.toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos hne0 hnetop
    have hI_eq : I_C = ENNReal.ofReal D := (ENNReal.ofReal_toReal hnetop).symm
    have hrhs : EReal.exp (-((n + 1 : ℝ) : EReal) * (I_C : EReal)) =
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * D))) := by
      rw [hI_eq, EReal.coe_ennreal_ofReal, max_eq_left hD_pos.le, ← EReal.coe_neg,
        ← EReal.coe_mul, EReal.exp_coe]
      congr 2
      ring
    rw [hrhs]
    have hlim : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))))
        (𝓝[<] D) (𝓝 (ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * D))))) :=
      ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_id)))).tendsto D).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun c (hc : c < D) ↦ ?_)
    rcases le_or_gt c 0 with hc0 | hc_pos
    · have hexp_ge : 1 ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))) :=
        ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith))
      exact prob_le_one.trans hexp_ge
    · have hlt_D : ENNReal.ofReal c < I_C := by
        rw [hI_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).2 hc
      exact csiszar_sanov_convex_closed_of_lt_iInf P hC_closed hC_conv hc_pos hlt_D n

/-- Finite real-threshold corollary of `csiszar_sanov_convex_closed_le`: whenever
`ENNReal.ofReal c ≤ ⨅ R ∈ C, klDiv R P`, the `(n + 1)`-sample empirical measure falls in `C` with
probability at most `ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c)))`. -/
theorem csiszar_sanov_convex_closed_le_ofReal_exp {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ProbabilityMeasure X)
    {C : Set (ProbabilityMeasure X)} (hC_closed : IsClosed C)
    (hC_conv : ∀ μ ∈ C, ∀ ν ∈ C, ∀ (a b : ℝ≥0) (hab : a + b = 1),
      have : IsProbabilityMeasure ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)) :=
        ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
            rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
      ((a : ℝ≥0∞) • (μ : Measure X) + (b : ℝ≥0∞) • (ν : Measure X)).toProbabilityMeasure ∈ C)
    {c : ℝ}
    (hc : ENNReal.ofReal c ≤ ⨅ R ∈ C, InformationTheory.klDiv (R : Measure X) (P : Measure X))
    (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X))
        {ω : ℕ → X | TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n ∈ C} ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))) := by
  rcases le_or_gt c 0 with hc0 | hc_pos
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith)))
  · set I_C : ℝ≥0∞ := ⨅ R ∈ C, InformationTheory.klDiv (R : Measure X) (P : Measure X)
    have hbase := csiszar_sanov_convex_closed_le P hC_closed hC_conv n
    change _ ≤ EReal.exp (-((n + 1 : ℝ) : EReal) * (I_C : EReal)) at hbase
    by_cases htop : I_C = ∞
    · rw [htop] at hbase
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul_top : -((n + 1 : ℝ) : EReal) * (⊤ : EReal) = ⊥ := by
        rw [EReal.neg_mul, EReal.coe_mul_top_of_pos hn_pos, EReal.neg_top]
      rw [EReal.coe_ennreal_top, hmul_top, EReal.exp_bot] at hbase
      exact hbase.trans bot_le
    · set D : ℝ := I_C.toReal
      have hcD : c ≤ D := (ENNReal.ofReal_le_iff_le_toReal htop).1 hc
      have hD_pos : 0 < D := lt_of_lt_of_le hc_pos hcD
      have hI_eq : I_C = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
      have hrhs : EReal.exp (-((n + 1 : ℝ) : EReal) * (I_C : EReal)) =
          ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * D))) := by
        rw [hI_eq, EReal.coe_ennreal_ofReal, max_eq_left hD_pos.le, ← EReal.coe_neg,
          ← EReal.coe_mul, EReal.exp_coe]
        congr 2
        ring
      rw [hrhs] at hbase
      refine hbase.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      exact neg_le_neg (mul_le_mul_of_nonneg_left hcD (by positivity))

end CsiszarSanov

end ProbabilityTheory
