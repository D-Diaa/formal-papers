module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Continuous Parisi PDE Variational Formulation for the Sherrington–Kirkpatrick Ground State

Reusable continuous Parisi PDE framework (under standard Lean axioms) for the zero-temperature
Sherrington–Kirkpatrick (SK) free-energy limit:

1. **Continuous Parisi order parameters, PDE solutions, and functional**:
   `ProbabilityTheory.parisiPdeFunctional`, `ProbabilityTheory.IsMonotoneParisiOrderParam`, and
   `ProbabilityTheory.IsContinuousParisiPdeSolution`, together with zero/constant order parameter
   witnesses and interval integrability of `t ↦ t * γ t`.
2. **SK covariance weights and continuous Parisi variational set**:
   `ProbabilityTheory.skCovWeights` with `IsAdmissiblePSpinWeights skCovWeights` and
   `pSpinCovSeries skCovWeights q = q ^ 2 / 2`, and `ProbabilityTheory.parisiPdeValueSet`.
3. **Zero-order heat-equation witness**: `ProbabilityTheory.parisiHeatSolution`, proved
   unconditionally under standard Lean axioms to solve the continuous Parisi PDE at order
   parameter `γ = 0` with `parisiPdeFunctional 0 parisiHeatSolution = Real.sqrt (2 / Real.pi)`.

## Main declarations

* `ProbabilityTheory.parisiPdeFunctional`, `ProbabilityTheory.parisiPdeFunctional_def`,
  `ProbabilityTheory.parisiPdeFunctional_zero_left`.
* `ProbabilityTheory.IsMonotoneParisiOrderParam`,
  `ProbabilityTheory.isMonotoneParisiOrderParam_def`,
  `ProbabilityTheory.isMonotoneParisiOrderParam_iff`,
  `ProbabilityTheory.isMonotoneParisiOrderParam_zero`,
  `ProbabilityTheory.isMonotoneParisiOrderParam_const`,
  `ProbabilityTheory.IsMonotoneParisiOrderParam.intervalIntegrable_mul`.
* `ProbabilityTheory.IsContinuousParisiPdeSolution`,
  `ProbabilityTheory.isContinuousParisiPdeSolution_def`,
  `ProbabilityTheory.isContinuousParisiPdeSolution_iff`.
* `ProbabilityTheory.skCovWeights`, `ProbabilityTheory.skCovWeights_def`,
  `ProbabilityTheory.isAdmissiblePSpinWeights_skCovWeights`,
  `ProbabilityTheory.pSpinCovSeries_skCovWeights`.
* `ProbabilityTheory.parisiPdeValueSet`, `ProbabilityTheory.parisiPdeValueSet_def`,
  `ProbabilityTheory.mem_parisiPdeValueSet_iff`.
* `ProbabilityTheory.parisiHeatSolution`, `ProbabilityTheory.parisiHeatSolution_def`,
  `ProbabilityTheory.parisiHeatSolution_one`, `ProbabilityTheory.parisiHeatSolution_zero_zero`,
  `ProbabilityTheory.isContinuousParisiPdeSolution_zero_parisiHeatSolution`,
  `ProbabilityTheory.parisiPdeFunctional_zero_parisiHeatSolution`,
  `ProbabilityTheory.parisiHeatSolution_mem_parisiPdeValueSet`,
  `ProbabilityTheory.nonempty_parisiPdeValueSet`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### Continuous Parisi Functional, Order Parameters, and PDE Solutions -/

section Definitions

/-- Continuous zero-temperature SK Parisi functional
`Ψ 0 0 - (1 / 2) * ∫ t in (0 : ℝ)..1, t * γ t` evaluated on an order parameter `γ : ℝ → ℝ` and
solution `Ψ : ℝ → ℝ → ℝ`. -/
def parisiPdeFunctional (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : ℝ :=
  Ψ 0 0 - (1 / 2) * ∫ t in (0 : ℝ)..1, t * γ t

/-- Definitional unfolding of `ProbabilityTheory.parisiPdeFunctional`. -/
lemma parisiPdeFunctional_def (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) :
    parisiPdeFunctional γ Ψ = Ψ 0 0 - (1 / 2) * ∫ t in (0 : ℝ)..1, t * γ t := by
  rfl

/-- Evaluation of `parisiPdeFunctional` at zero order parameter `γ = 0`. -/
@[simp, grind =]
lemma parisiPdeFunctional_zero_left (Ψ : ℝ → ℝ → ℝ) :
    parisiPdeFunctional 0 Ψ = Ψ 0 0 := by
  simp [parisiPdeFunctional_def]

/-- Admissibility of a zero-temperature continuous Parisi order parameter `γ : ℝ → ℝ`:
nondecreasing, nonnegative, right-continuous on `[0, 1)`, and Lebesgue integrable on `[0, 1)`. -/
def IsMonotoneParisiOrderParam (γ : ℝ → ℝ) : Prop :=
  MonotoneOn γ (Set.Ico (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ γ t) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt γ (Set.Ici t) t) ∧
    IntegrableOn γ (Set.Ico (0 : ℝ) 1)

/-- Definitional unfolding of `ProbabilityTheory.IsMonotoneParisiOrderParam`. -/
lemma isMonotoneParisiOrderParam_def (γ : ℝ → ℝ) :
    IsMonotoneParisiOrderParam γ =
      (MonotoneOn γ (Set.Ico (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ γ t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt γ (Set.Ici t) t) ∧
        IntegrableOn γ (Set.Ico (0 : ℝ) 1)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsMonotoneParisiOrderParam`. -/
@[simp, grind =]
lemma isMonotoneParisiOrderParam_iff {γ : ℝ → ℝ} :
    IsMonotoneParisiOrderParam γ ↔
      MonotoneOn γ (Set.Ico (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ γ t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt γ (Set.Ici t) t) ∧
        IntegrableOn γ (Set.Ico (0 : ℝ) 1) := Iff.rfl

/-- Classical solution predicate for the continuous zero-temperature Parisi PDE
`∂_t Ψ(t, x) = -(1 / 2) * (∂_{xx} Ψ(t, x) + γ(t) * (∂_x Ψ(t, x))^2)` on `[0, 1) × ℝ`
with terminal condition `Ψ(1, x) = |x|`, bounded gradient `|∂_x Ψ(t, x)| ≤ 1`, and uniform
linear-growth bound `∃ C, |Ψ(t, x) - |x|| ≤ C` (ruling out Tikhonov non-uniqueness). -/
def IsContinuousParisiPdeSolution (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Ψ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (Ψ t)) ∧
    (∀ x : ℝ, Ψ 1 x = |x|) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ Ψ s x)
        (-(1 / 2) * (deriv (deriv (Ψ t)) x + γ t * (deriv (Ψ t) x) ^ 2)) (Set.Ici t) t) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ, |deriv (Ψ t) x| ≤ 1) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, |Ψ t x - abs x| ≤ C)

/-- Definitional unfolding of `ProbabilityTheory.IsContinuousParisiPdeSolution`. -/
lemma isContinuousParisiPdeSolution_def (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) :
    IsContinuousParisiPdeSolution γ Ψ =
      (ContinuousOn (Function.uncurry Ψ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (Ψ t)) ∧
        (∀ x : ℝ, Ψ 1 x = |x|) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
          HasDerivWithinAt (fun s ↦ Ψ s x)
            (-(1 / 2) * (deriv (deriv (Ψ t)) x + γ t * (deriv (Ψ t) x) ^ 2)) (Set.Ici t) t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ, |deriv (Ψ t) x| ≤ 1) ∧
        (∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, |Ψ t x - abs x| ≤ C)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsContinuousParisiPdeSolution`. -/
@[simp, grind =]
lemma isContinuousParisiPdeSolution_iff {γ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} :
    IsContinuousParisiPdeSolution γ Ψ ↔
      ContinuousOn (Function.uncurry Ψ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (Ψ t)) ∧
        (∀ x : ℝ, Ψ 1 x = |x|) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
          HasDerivWithinAt (fun s ↦ Ψ s x)
            (-(1 / 2) * (deriv (deriv (Ψ t)) x + γ t * (deriv (Ψ t) x) ^ 2))
            (Set.Ici t) t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ, |deriv (Ψ t) x| ≤ 1) ∧
        (∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, |Ψ t x - abs x| ≤ C) := Iff.rfl

/-- Any constant `c ≥ 0` defines an admissible monotone Parisi order parameter. -/
theorem isMonotoneParisiOrderParam_const {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneParisiOrderParam (fun _ ↦ c) := by
  refine isMonotoneParisiOrderParam_iff.mpr
    ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ hc, fun _ _ ↦ continuousWithinAt_const, ?_⟩
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

/-- The zero order parameter `0 : ℝ → ℝ` satisfies `IsMonotoneParisiOrderParam`. -/
theorem isMonotoneParisiOrderParam_zero : IsMonotoneParisiOrderParam 0 :=
  isMonotoneParisiOrderParam_const le_rfl

/-- For every admissible order parameter `γ`, `t ↦ t * γ t` is interval-integrable on `[0, 1]`. -/
theorem IsMonotoneParisiOrderParam.intervalIntegrable_mul {γ : ℝ → ℝ}
    (hγ : IsMonotoneParisiOrderParam γ) :
    IntervalIntegrable (fun t ↦ t * γ t) volume 0 1 := by
  have hint : IntegrableOn (fun t ↦ t * γ t) (Set.Ico (0 : ℝ) 1) := by
    refine hγ.2.2.2.bdd_mul (c := (1 : ℝ)) continuous_id.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hint.congr_set_ae Ico_ae_eq_Ioc.symm

end Definitions

/-! ### Sherrington–Kirkpatrick Covariance Weights and Variational Hypothesis -/

section SKWeightsAndHypothesis

/-- Canonical Sherrington–Kirkpatrick interaction weight sequence: `1 / Real.sqrt 2` at `p = 2`
and `0` for `p ≠ 2`, yielding `pSpinCovSeries skCovWeights q = q ^ 2 / 2`. -/
def skCovWeights : ℕ → ℝ :=
  fun p ↦ if p = 2 then 1 / Real.sqrt 2 else 0

/-- Definitional unfolding of `ProbabilityTheory.skCovWeights`. -/
lemma skCovWeights_def :
    skCovWeights = fun p ↦ if p = 2 then 1 / Real.sqrt 2 else 0 := by
  rfl

/-- Value of `skCovWeights` at `p = 2`. -/
@[simp, grind =]
lemma skCovWeights_two : skCovWeights 2 = 1 / Real.sqrt 2 := by
  simp [skCovWeights_def]

/-- Vanishing of `skCovWeights p` for `p ≠ 2`. -/
@[simp, grind =]
lemma skCovWeights_of_ne {p : ℕ} (hp : p ≠ 2) : skCovWeights p = 0 := by
  simp [skCovWeights_def, hp]

/-- `skCovWeights` satisfies `IsAdmissiblePSpinWeights`. -/
theorem isAdmissiblePSpinWeights_skCovWeights : IsAdmissiblePSpinWeights skCovWeights := by
  rw [isAdmissiblePSpinWeights_iff]
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simpa using hk
  rw [skCovWeights_of_ne (by omega)]
  ring

/-- The covariance power series of `skCovWeights` is `q ^ 2 / 2`. -/
theorem pSpinCovSeries_skCovWeights (q : ℝ) : pSpinCovSeries skCovWeights q = q ^ 2 / 2 := by
  rw [pSpinCovSeries_def, tsum_eq_single 0]
  · simp only [zero_add, skCovWeights_two, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · intro k hk
    rw [skCovWeights_of_ne (by omega)]
    ring

/-- Set of values `parisiPdeFunctional γ Ψ` attained by admissible continuous order parameters `γ`
and continuous Parisi PDE solutions `Ψ`. -/
def parisiPdeValueSet : Set ℝ :=
  {v : ℝ | ∃ (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ),
    IsMonotoneParisiOrderParam γ ∧ IsContinuousParisiPdeSolution γ Ψ ∧
      v = parisiPdeFunctional γ Ψ}

/-- Definitional unfolding of `ProbabilityTheory.parisiPdeValueSet`. -/
lemma parisiPdeValueSet_def :
    parisiPdeValueSet =
      {v : ℝ | ∃ (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ),
        IsMonotoneParisiOrderParam γ ∧ IsContinuousParisiPdeSolution γ Ψ ∧
          v = parisiPdeFunctional γ Ψ} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.parisiPdeValueSet`. -/
@[simp, grind =]
lemma mem_parisiPdeValueSet_iff {v : ℝ} :
    v ∈ parisiPdeValueSet ↔
      ∃ (γ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ),
        IsMonotoneParisiOrderParam γ ∧ IsContinuousParisiPdeSolution γ Ψ ∧
          v = parisiPdeFunctional γ Ψ := Iff.rfl

end SKWeightsAndHypothesis

/-! ### Zero-Order Heat-Equation Solution Witness -/

section HeatSolutionWitness

/-- Zero-order heat-equation solution `Ψ₀(t, x) = ∫ g, |x + √(1 - t) * g| ∂N(0, 1)` solving the
continuous Parisi PDE with order parameter `γ = 0` and terminal data `|x|`. -/
def parisiHeatSolution (t x : ℝ) : ℝ :=
  ∫ g : ℝ, |x + Real.sqrt (1 - t) * g| ∂gaussianReal 0 1

/-- Definitional unfolding of `ProbabilityTheory.parisiHeatSolution`. -/
lemma parisiHeatSolution_def (t x : ℝ) :
    parisiHeatSolution t x =
      ∫ g : ℝ, |x + Real.sqrt (1 - t) * g| ∂gaussianReal 0 1 := by
  rfl

/-- At terminal time `t = 1`, `parisiHeatSolution 1 x = |x|`. -/
@[simp, grind =]
theorem parisiHeatSolution_one (x : ℝ) : parisiHeatSolution 1 x = |x| := by
  simp [parisiHeatSolution_def]

/-- At `(t, x) = (0, 0)`, `parisiHeatSolution 0 0 = Real.sqrt (2 / Real.pi)`. -/
@[simp, grind =]
theorem parisiHeatSolution_zero_zero :
    parisiHeatSolution 0 0 = Real.sqrt (2 / Real.pi) := by
  simp [parisiHeatSolution_def, TauCeti.Probability.integral_abs_gaussianReal 1]

private lemma integrable_abs_add_mul_gaussianReal (x σ : ℝ) :
    Integrable (fun g : ℝ ↦ |x + σ * g|) (gaussianReal 0 1) := by
  have hdom : Integrable (fun g : ℝ ↦ |x| + |σ| * |g|) (gaussianReal 0 1) :=
    (integrable_const |x|).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |σ|)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  calc |x + σ * g|
      ≤ |x| + |σ * g| := abs_add_le x (σ * g)
    _ = |x| + |σ| * |g| := by rw [abs_mul]

/-- The uncurried zero-order heat solution `(t, x) ↦ parisiHeatSolution t x` is jointly
continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_parisiHeatSolution :
    Continuous (Function.uncurry parisiHeatSolution) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  set C : ℝ := ∫ g : ℝ, |g| ∂gaussianReal 0 1
  have hC_nn : 0 ≤ C := integral_nonneg fun g ↦ abs_nonneg g
  have hcont_sq : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuous_iff.mp hcont_sq p₀.1 (ε / (2 * (C + 1))) (by positivity)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁_pos, fun p hp ↦ ?_⟩
  have hp1 : dist p.1 p₀.1 < δ₁ :=
    lt_of_le_of_lt ((le_max_left _ _).trans_eq (Prod.dist_eq.symm))
      (lt_of_lt_of_le hp (min_le_right _ _))
  have hp2 : |p.2 - p₀.2| < ε / 2 := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt ((le_max_right _ _).trans_eq (Prod.dist_eq.symm))
      (lt_of_lt_of_le hp (min_le_left _ _))
  have hsq_lt : |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| < ε / (2 * (C + 1)) := by
    rw [← Real.dist_eq]
    exact hδ₁ p.1 hp1
  have hint_p := integrable_abs_add_mul_gaussianReal p.2 (Real.sqrt (1 - p.1))
  have hint_p0 := integrable_abs_add_mul_gaussianReal p₀.2 (Real.sqrt (1 - p₀.1))
  have hint_rhs : Integrable (fun g : ℝ ↦ |p.2 - p₀.2| +
      |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * |g|) (gaussianReal 0 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
  have hsub : Function.uncurry parisiHeatSolution p - Function.uncurry parisiHeatSolution p₀ =
      ∫ g : ℝ, (|p.2 + Real.sqrt (1 - p.1) * g| - |p₀.2 + Real.sqrt (1 - p₀.1) * g|)
        ∂gaussianReal 0 1 := by
    change parisiHeatSolution p.1 p.2 - parisiHeatSolution p₀.1 p₀.2 = _
    rw [parisiHeatSolution_def, parisiHeatSolution_def]
    exact (integral_sub hint_p hint_p0).symm
  have hmono : ∫ g : ℝ, |(|p.2 + Real.sqrt (1 - p.1) * g| -
        |p₀.2 + Real.sqrt (1 - p₀.1) * g|)| ∂gaussianReal 0 1 ≤
      ∫ g : ℝ, (|p.2 - p₀.2| + |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * |g|)
        ∂gaussianReal 0 1 := by
    refine integral_mono (hint_p.sub hint_p0).abs hint_rhs fun g ↦ ?_
    calc |(|p.2 + Real.sqrt (1 - p.1) * g| - |p₀.2 + Real.sqrt (1 - p₀.1) * g|)|
        ≤ |(p.2 + Real.sqrt (1 - p.1) * g) - (p₀.2 + Real.sqrt (1 - p₀.1) * g)| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |(p.2 - p₀.2) + (Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)) * g| := by
          congr 1; ring
      _ ≤ |p.2 - p₀.2| + |(Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)) * g| :=
          abs_add_le _ _
      _ = |p.2 - p₀.2| + |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * |g| := by
          rw [abs_mul]
  have hrhs_eq : ∫ g : ℝ, (|p.2 - p₀.2| + |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * |g|)
      ∂gaussianReal 0 1 = |p.2 - p₀.2| + |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * C := by
    rw [integral_add (integrable_const _)
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
  have hmul_lt : |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * C < ε / 2 := by
    calc |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * C
        ≤ |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (2 * (C + 1))) * (C + 1) :=
          mul_lt_mul_of_pos_right hsq_lt (by positivity)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
  rw [Real.dist_eq, hsub]
  calc |∫ g : ℝ, (|p.2 + Real.sqrt (1 - p.1) * g| - |p₀.2 + Real.sqrt (1 - p₀.1) * g|)
          ∂gaussianReal 0 1|
      ≤ ∫ g : ℝ, |(|p.2 + Real.sqrt (1 - p.1) * g| - |p₀.2 + Real.sqrt (1 - p₀.1) * g|)|
          ∂gaussianReal 0 1 := abs_integral_le_integral_abs
    _ ≤ |p.2 - p₀.2| + |Real.sqrt (1 - p.1) - Real.sqrt (1 - p₀.1)| * C :=
        hmono.trans_eq hrhs_eq
    _ < ε / 2 + ε / 2 := add_lt_add hp2 hmul_lt
    _ = ε := add_halves ε

private noncomputable def parisiHeatClosedForm (σ x : ℝ) : ℝ :=
  2 * σ * gaussianPDFReal 0 1 (x / σ) + x * (2 * cdf (gaussianReal 0 1) (x / σ) - 1)

private lemma integral_abs_add_mul_gaussianReal_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ g : ℝ, |x + σ * g| ∂gaussianReal 0 1 = parisiHeatClosedForm σ x := by
  have hsplit : (fun g : ℝ ↦ |x + σ * g|) =
      fun g : ℝ ↦ max (x + σ * g) 0 + max (-x + (-σ) * g) 0 := by
    ext g
    rcases le_total (x + σ * g) 0 with h | h
    · have h1 : max (x + σ * g) 0 = 0 := max_eq_right h
      have h2 : max (-x + (-σ) * g) 0 = -(x + σ * g) := by
        rw [show -x + (-σ) * g = -(x + σ * g) by ring]
        exact max_eq_left (neg_nonneg.mpr h)
      rw [abs_of_nonpos h, h1, h2, zero_add]
    · have h1 : max (x + σ * g) 0 = x + σ * g := max_eq_left h
      have h2 : max (-x + (-σ) * g) 0 = 0 := by
        rw [show -x + (-σ) * g = -(x + σ * g) by ring]
        exact max_eq_right (neg_nonpos.mpr h)
      rw [abs_of_nonneg h, h1, h2, add_zero]
  have hmap1 : (gaussianReal 0 1).map (fun g : ℝ ↦ x + σ * g) =
      gaussianReal x ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    rfl
  have hmap2 : (gaussianReal 0 1).map (fun g : ℝ ↦ -x + (-σ) * g) =
      gaussianReal (-x) ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    exact Subtype.ext (neg_sq σ)
  have hint1 : Integrable (fun g : ℝ ↦ max (x + σ * g) 0) (gaussianReal 0 1) := by
    refine (integrable_map_measure
      (by fun_prop : Continuous fun y : ℝ ↦ max y 0).aestronglyMeasurable
      (by fun_prop : Measurable fun g : ℝ ↦ x + σ * g).aemeasurable).mp ?_
    rw [hmap1]
    exact integrable_max_zero_gaussianReal x ⟨σ ^ 2, sq_nonneg σ⟩
  have hint2 : Integrable (fun g : ℝ ↦ max (-x + (-σ) * g) 0) (gaussianReal 0 1) := by
    refine (integrable_map_measure
      (by fun_prop : Continuous fun y : ℝ ↦ max y 0).aestronglyMeasurable
      (by fun_prop : Measurable fun g : ℝ ↦ -x + (-σ) * g).aemeasurable).mp ?_
    rw [hmap2]
    exact integrable_max_zero_gaussianReal (-x) ⟨σ ^ 2, sq_nonneg σ⟩
  have hI1 : ∫ g : ℝ, max (x + σ * g) 0 ∂gaussianReal 0 1 =
      σ * gaussianPDFReal 0 1 (x / σ) + x * cdf (gaussianReal 0 1) (x / σ) := by
    rw [← integral_map (by fun_prop : Measurable fun g : ℝ ↦ x + σ * g).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ max y 0).aestronglyMeasurable,
      hmap1, integral_max_zero_gaussianReal x hσ]
  have hI2 : ∫ g : ℝ, max (-x + (-σ) * g) 0 ∂gaussianReal 0 1 =
      σ * gaussianPDFReal 0 1 (-x / σ) + (-x) * cdf (gaussianReal 0 1) (-x / σ) := by
    rw [← integral_map (by fun_prop : Measurable fun g : ℝ ↦ -x + (-σ) * g).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ max y 0).aestronglyMeasurable,
      hmap2, integral_max_zero_gaussianReal (-x) hσ]
  rw [hsplit, integral_add hint1 hint2, hI1, hI2, neg_div,
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 (x / σ),
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x / σ), parisiHeatClosedForm]
  ring

private lemma parisiHeatSolution_eq_closedForm {t : ℝ} (ht : t < 1) (x : ℝ) :
    parisiHeatSolution t x = parisiHeatClosedForm (Real.sqrt (1 - t)) x :=
  integral_abs_add_mul_gaussianReal_pos x (Real.sqrt_pos.mpr (sub_pos.mpr ht))

private lemma contDiff_parisiHeatClosedForm (σ : ℝ) :
    ContDiff ℝ 2 (parisiHeatClosedForm σ) := by
  have hlin : ContDiff ℝ 2 (fun x : ℝ ↦ x / σ) := contDiff_id.div_const σ
  have hpdf : ContDiff ℝ 2 (fun x : ℝ ↦ gaussianPDFReal 0 1 (x / σ)) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1).comp hlin
  have hcdf : ContDiff ℝ 2 (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x / σ)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).comp hlin
  exact (contDiff_const.mul hpdf).add
    (contDiff_id.mul ((contDiff_const.mul hcdf).sub contDiff_const))

private lemma hasDerivAt_parisiHeatClosedForm_space {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (parisiHeatClosedForm σ) (2 * cdf (gaussianReal 0 1) (x / σ) - 1) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / σ) (1 / σ) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const σ
  have hpdf : HasDerivAt (fun y : ℝ ↦ gaussianPDFReal 0 1 (y / σ))
      (-(x / σ) * gaussianPDFReal 0 1 (x / σ) * (1 / σ)) x := by
    have h0 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x / σ)
    simp only [sub_zero, NNReal.coe_one, div_one] at h0
    change HasDerivAt ((gaussianPDFReal 0 1) ∘ fun y : ℝ ↦ y / σ) _ x
    exact h0.comp x hdiv
  have hcdf : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (y / σ))
      (gaussianPDFReal 0 1 (x / σ) * (1 / σ)) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x / σ)).comp x hdiv
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * σ * gaussianPDFReal 0 1 (y / σ))
      (2 * σ * (-(x / σ) * gaussianPDFReal 0 1 (x / σ) * (1 / σ))) x :=
    hpdf.const_mul (2 * σ)
  have h2 : HasDerivAt (fun y : ℝ ↦ y * (2 * cdf (gaussianReal 0 1) (y / σ) - 1))
      (1 * (2 * cdf (gaussianReal 0 1) (x / σ) - 1) +
        x * (2 * (gaussianPDFReal 0 1 (x / σ) * (1 / σ)))) x :=
    (hasDerivAt_id x).mul ((hcdf.const_mul 2).sub_const 1)
  refine (h1.add h2).congr_deriv ?_
  field_simp [hσ.ne']
  ring

private lemma deriv_parisiHeatSolution {t : ℝ} (ht : t < 1) (x : ℝ) :
    deriv (parisiHeatSolution t) x =
      2 * cdf (gaussianReal 0 1) (x / Real.sqrt (1 - t)) - 1 := by
  have heq : parisiHeatSolution t = parisiHeatClosedForm (Real.sqrt (1 - t)) :=
    funext (parisiHeatSolution_eq_closedForm ht)
  rw [heq]
  exact (hasDerivAt_parisiHeatClosedForm_space (Real.sqrt_pos.mpr (sub_pos.mpr ht)) x).deriv

private lemma deriv_deriv_parisiHeatSolution {t : ℝ} (ht : t < 1) (x : ℝ) :
    deriv (deriv (parisiHeatSolution t)) x =
      (2 / Real.sqrt (1 - t)) * gaussianPDFReal 0 1 (x / Real.sqrt (1 - t)) := by
  set σ : ℝ := Real.sqrt (1 - t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have heq : deriv (parisiHeatSolution t) =
      fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (y / σ) - 1 :=
    funext (deriv_parisiHeatSolution ht)
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / σ) (1 / σ) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const σ
  have hcdf : HasDerivAt (fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (y / σ) - 1)
      (2 * (gaussianPDFReal 0 1 (x / σ) * (1 / σ))) x :=
    ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x / σ)).comp x hdiv
      |>.const_mul 2).sub_const 1
  rw [heq]
  refine hcdf.deriv.trans ?_
  ring

private lemma hasDerivAt_parisiHeatClosedForm_scale (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s : ℝ ↦ parisiHeatClosedForm s x)
      (2 * gaussianPDFReal 0 1 (x / σ)) σ := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ x / s) (-x / σ ^ 2) σ := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(σ ^ 2)⁻¹) σ := hasDerivAt_inv hσ.ne'
    simpa only [div_eq_mul_inv] using
      ((hinv.const_mul x).congr_deriv (by ring : x * -(σ ^ 2)⁻¹ = -x / σ ^ 2))
  have hpdf : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (x / s))
      (-(x / σ) * gaussianPDFReal 0 1 (x / σ) * (-x / σ ^ 2)) σ := by
    have h0 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x / σ)
    simp only [sub_zero, NNReal.coe_one, div_one] at h0
    change HasDerivAt ((gaussianPDFReal 0 1) ∘ fun s : ℝ ↦ x / s) _ σ
    exact h0.comp σ hdiv
  have hcdf : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (x / s))
      (gaussianPDFReal 0 1 (x / σ) * (-x / σ ^ 2)) σ :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x / σ)).comp σ hdiv
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * gaussianPDFReal 0 1 (x / s))
      (2 * gaussianPDFReal 0 1 (x / σ) +
        2 * σ * (-(x / σ) * gaussianPDFReal 0 1 (x / σ) * (-x / σ ^ 2))) σ := by
    have h2id : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 σ := by
      simpa using (hasDerivAt_id σ).const_mul (2 : ℝ)
    exact (h2id.mul hpdf).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ x * (2 * cdf (gaussianReal 0 1) (x / s) - 1))
      (x * (2 * (gaussianPDFReal 0 1 (x / σ) * (-x / σ ^ 2)))) σ :=
    ((hcdf.const_mul 2).sub_const 1).const_mul x
  refine (h1.add h2).congr_deriv ?_
  field_simp [hσ.ne']
  ring

private lemma hasDerivAt_parisiHeatSolution_time {t : ℝ} (ht : t < 1) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ parisiHeatSolution s x)
      (-(1 / Real.sqrt (1 - t)) * gaussianPDFReal 0 1 (x / Real.sqrt (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s)) (-1 / (2 * Real.sqrt (1 - t))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hcomp := (Real.hasDerivAt_sqrt h1t.ne').comp t hsub
    refine hcomp.congr_deriv ?_
    ring
  have hchain : HasDerivAt (fun s : ℝ ↦ parisiHeatClosedForm (Real.sqrt (1 - s)) x)
      (2 * gaussianPDFReal 0 1 (x / Real.sqrt (1 - t)) * (-1 / (2 * Real.sqrt (1 - t)))) t := by
    change HasDerivAt ((fun s : ℝ ↦ parisiHeatClosedForm s x) ∘ fun s : ℝ ↦ Real.sqrt (1 - s)) _ t
    exact (hasDerivAt_parisiHeatClosedForm_scale x (Real.sqrt_pos.mpr h1t)).comp t hsqrt
  have hev : (fun s : ℝ ↦ parisiHeatSolution s x) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ parisiHeatClosedForm (Real.sqrt (1 - s)) x) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact parisiHeatSolution_eq_closedForm hs x
  refine (hchain.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- The zero-order heat solution `parisiHeatSolution` solves the continuous Parisi PDE
`IsContinuousParisiPdeSolution 0 parisiHeatSolution` unconditionally under standard Lean axioms. -/
theorem isContinuousParisiPdeSolution_zero_parisiHeatSolution :
    IsContinuousParisiPdeSolution 0 parisiHeatSolution := by
  refine isContinuousParisiPdeSolution_iff.mpr
    ⟨continuous_uncurry_parisiHeatSolution.continuousOn, ?_, parisiHeatSolution_one, ?_, ?_, ?_⟩
  · intro t ht
    have heq : parisiHeatSolution t = parisiHeatClosedForm (Real.sqrt (1 - t)) :=
      funext (parisiHeatSolution_eq_closedForm ht.2)
    rw [heq]
    exact contDiff_parisiHeatClosedForm (Real.sqrt (1 - t))
  · intro t ht x
    have hd := (hasDerivAt_parisiHeatSolution_time ht.2 x).hasDerivWithinAt (s := Set.Ici t)
    refine hd.congr_deriv ?_
    rw [deriv_deriv_parisiHeatSolution ht.2 x, Pi.zero_apply, zero_mul, add_zero]
    ring
  · intro t ht x
    rw [deriv_parisiHeatSolution ht.2 x]
    have h0 : 0 ≤ cdf (gaussianReal 0 1) (x / Real.sqrt (1 - t)) :=
      cdf_nonneg (gaussianReal 0 1) _
    have h1 : cdf (gaussianReal 0 1) (x / Real.sqrt (1 - t)) ≤ 1 :=
      cdf_le_one (gaussianReal 0 1) _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨Real.sqrt (2 / Real.pi), fun t ht x ↦ ?_⟩
    have hint1 : Integrable (fun g : ℝ ↦ |x + Real.sqrt (1 - t) * g|) (gaussianReal 0 1) :=
      integrable_abs_add_mul_gaussianReal x (Real.sqrt (1 - t))
    have hint2 : Integrable (fun _ : ℝ ↦ |x|) (gaussianReal 0 1) := integrable_const |x|
    have hdiff_eq : parisiHeatSolution t x - |x| =
        ∫ g : ℝ, (|x + Real.sqrt (1 - t) * g| - |x|) ∂gaussianReal 0 1 := by
      rw [parisiHeatSolution_def, integral_sub hint1 hint2, integral_const, probReal_univ, one_smul]
    rw [hdiff_eq]
    have hsqrt_le : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
    have hint_abs : Integrable (fun g : ℝ ↦ |g|) (gaussianReal 0 1) :=
      TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have hmono : ∫ g : ℝ, ‖|x + Real.sqrt (1 - t) * g| - |x|‖ ∂gaussianReal 0 1 ≤
        ∫ g : ℝ, |g| ∂gaussianReal 0 1 := by
      refine integral_mono (hint1.sub hint2).norm hint_abs fun g ↦ ?_
      rw [Real.norm_eq_abs]
      calc |(|x + Real.sqrt (1 - t) * g| - |x|)|
          ≤ |(x + Real.sqrt (1 - t) * g) - x| := abs_abs_sub_abs_le _ _
        _ = |Real.sqrt (1 - t) * g| := by ring_nf
        _ = Real.sqrt (1 - t) * |g| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * |g| := mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg g)
        _ = |g| := one_mul _
    calc |∫ g : ℝ, (|x + Real.sqrt (1 - t) * g| - |x|) ∂gaussianReal 0 1|
        ≤ ∫ g : ℝ, ‖|x + Real.sqrt (1 - t) * g| - |x|‖ ∂gaussianReal 0 1 :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ g : ℝ, |g| ∂gaussianReal 0 1 := hmono
      _ = Real.sqrt (2 / Real.pi) := by
          simpa [parisiHeatSolution_def] using parisiHeatSolution_zero_zero

/-- The continuous Parisi PDE functional evaluated on `(0, parisiHeatSolution)` equals
`Real.sqrt (2 / Real.pi)`. -/
theorem parisiPdeFunctional_zero_parisiHeatSolution :
    parisiPdeFunctional 0 parisiHeatSolution = Real.sqrt (2 / Real.pi) := by
  rw [parisiPdeFunctional_zero_left, parisiHeatSolution_zero_zero]

/-- `Real.sqrt (2 / Real.pi)` belongs to `parisiPdeValueSet`, witnessed by
`(0, parisiHeatSolution)`. -/
theorem parisiHeatSolution_mem_parisiPdeValueSet :
    Real.sqrt (2 / Real.pi) ∈ parisiPdeValueSet :=
  mem_parisiPdeValueSet_iff.mpr
    ⟨0, parisiHeatSolution, isMonotoneParisiOrderParam_zero,
      isContinuousParisiPdeSolution_zero_parisiHeatSolution,
      parisiPdeFunctional_zero_parisiHeatSolution.symm⟩

/-- `parisiPdeValueSet` is unconditionally nonempty. -/
theorem nonempty_parisiPdeValueSet : parisiPdeValueSet.Nonempty :=
  ⟨Real.sqrt (2 / Real.pi), parisiHeatSolution_mem_parisiPdeValueSet⟩

end HeatSolutionWitness

end ProbabilityTheory
