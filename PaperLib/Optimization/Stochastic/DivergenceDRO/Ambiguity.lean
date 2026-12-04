/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Moments.MeanStdRisk
import PaperLib.Probability.Moments.ZeroVariance

/-!
# Divergence Ambiguity Balls, Sublinearity, Uniform Lipschitz Convergence, and Deviations

Reusable measure-theoretic and functional-analytic foundations for divergence-based
distributionally robust optimization (DRO). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Divergence ambiguity balls, worst-case expectations, and ambiguity costs**:
   `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`,
   `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`, and
   `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` for extended-nonnegative
   discrepancy functionals `d : Measure Ω → Measure Ω → ℝ≥0∞` on arbitrary measurable spaces, with
   negative-budget emptiness, self-membership for `0 ≤ ε`, zero-budget singleton collapse, and
   boundedness-above guarantees.
2. **Monotonicity, sublinear calculus, and $L^\infty$ perturbation stability**:
   nonnegativity of `ambiguityCost`, budget monotonicity, discrepancy anti-monotonicity,
   constant evaluation, shift invariance, nonnegative homogeneity, subadditivity, and uniform
   perturbation bounds (both under explicit integrability/boundedness and for bounded measurable
   objectives).
3. **Finite-state uniform Lipschitz and joint convergence**:
   from pointwise small-budget convergence `Φ ε X / g ε → S X` of eventually nonnegative
   sublinear functionals on a finite space `[Fintype Ω]` to uniform `ℓ¹` Lipschitz estimates and
   joint `(ε, δ) → (0⁺, 0⁺)` convergence, specialized directly to
   `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`.
4. **Generalized measures of deviation and point-mass collapse**:
   `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation` (domain closure under
   addition, nonnegative scaling, and constant shifts, plus nonnegativity, a.e.-constancy
   characterization, positive homogeneity, constant-shift invariance, and subadditivity),
   verification for scaled $L^2$ standard deviations
   `X ↦ α * √(ProbabilityTheory.variance X P)` (`0 < α`) on probability spaces, and collapse on
   Dirac point masses `Measure.dirac ω₀`.
5. **Non-vacuity and sharpness examples on `Bool`**:
   negative-budget emptiness, positive ambiguity cost separation, nontrivial standard-deviation
   generalized deviation, and sharpness refutations for non-shift-invariant and degenerate
   functionals.

## Main declarations

- `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_def`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.mem_divergenceAmbiguityBall_iff`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_eq_empty_of_neg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.mem_divergenceAmbiguityBall_self`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_nonempty`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_zero_eq_singleton`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_def`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_zero`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_def`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_zero`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.bddAbove_image_divergenceAmbiguityBall_of_bdd`.
- `PaperLib.Optimization.Stochastic.DivergenceDRO.integral_le_worstCaseExpectation`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.integral_le_worstCaseExpectation_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_nonneg_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_mono_budget`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_mono_budget`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_mono_budget`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_nonneg_of_le_budget`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_mono_budget_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_mono_budget_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall_antitone_div`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_le_of_div_le`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_le_of_div_le`.
- `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_add_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_const_mul_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_smul_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_const_mul_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_smul_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_add_le`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_le`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.abs_worstCaseExpectation_sub_le`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.abs_ambiguityCost_sub_le`,
  and their `_of_measurable_of_bdd` specializations
  (`worstCaseExpectation_add_const_of_measurable_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_const_of_measurable_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_add_le_of_measurable_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_le_of_measurable_of_bdd`,
  `abs_worstCaseExpectation_sub_le_of_measurable_of_bdd`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.abs_ambiguityCost_sub_le_of_measurable_of_bdd`).
- `PaperLib.Optimization.Stochastic.DivergenceDRO.exists_lipschitz_of_pointwise_tendsto_fintype`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.tendsto_joint_of_pointwise_tendsto_fintype`,
  and their `ambiguityCost` specializations
  (`exists_lipschitz_ambiguityCost_of_pointwise_tendsto_fintype`,
  `tendsto_joint_ambiguityCost_of_pointwise_tendsto_fintype`).
- `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.isGeneralizedDeviation_def`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.isGeneralizedDeviation_iff`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.add_mem`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.smul_mem_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.add_const_mem`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.eq_zero_iff`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.map_smul_of_nonneg`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.map_add_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.add_le`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.eq_zero_of_ae_const`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation.pos_of_not_ae_const`.
- `PaperLib.Optimization.Stochastic.DivergenceDRO.isGeneralizedDeviation_mul_sqrt_variance`,
  `PaperLib.Optimization.Stochastic.DivergenceDRO.eq_zero_of_isGeneralizedDeviation_dirac` (and
  `eq_zero_of_isGeneralizedDeviation_dirac_of_aemeasurable`).

## References

- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*,
  SIAM, 2009. DOI: 10.1137/1.9780898718751.
- A. Ben-Tal, D. den Hertog, A. M. B. De Waegenaere, B. Melenberg, and G. Rennen,
  *Robust Solutions of Optimization Problems Affected by Uncertain Probabilities*,
  Management Science, 2012. DOI: 10.1287/mnsc.1120.1641.
- J. C. Duchi and H. Namkoong, *Learning models with uniform performance via distributionally
  robust optimization*, The Annals of Statistics, 2021. DOI: 10.1214/20-aos2004.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.Optimization.Stochastic.DivergenceDRO

/-! ### 1. Divergence ambiguity balls, worst-case expectations, and ambiguity costs -/

section AmbiguityBallDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The divergence ambiguity ball of budget `ε` around `P` with respect to discrepancy
`d : Measure Ω → Measure Ω → ℝ≥0∞`: probability measures `Q` satisfying `0 ≤ ε` and
`d Q P ≤ ENNReal.ofReal ε` (in particular, empty when `ε < 0`). -/
def divergenceAmbiguityBall (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (ε : ℝ) :
    Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ 0 ≤ ε ∧ d Q P ≤ ENNReal.ofReal ε}

/-- Definitional unfolding of
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`. -/
theorem divergenceAmbiguityBall_def (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (ε : ℝ) :
    divergenceAmbiguityBall d P ε =
      {Q | IsProbabilityMeasure Q ∧ 0 ≤ ε ∧ d Q P ≤ ENNReal.ofReal ε} := by
  rw [divergenceAmbiguityBall]

/-- Membership characterization for
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`. -/
@[grind =]
theorem mem_divergenceAmbiguityBall_iff {d : Measure Ω → Measure Ω → ℝ≥0∞} {P Q : Measure Ω}
    {ε : ℝ} :
    Q ∈ divergenceAmbiguityBall d P ε ↔
      IsProbabilityMeasure Q ∧ 0 ≤ ε ∧ d Q P ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- For any negative budget `ε < 0`,
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall` is empty. -/
theorem divergenceAmbiguityBall_eq_empty_of_neg (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω)
    {ε : ℝ} (hε : ε < 0) :
    divergenceAmbiguityBall d P ε = ∅ := by
  ext Q
  simp [mem_divergenceAmbiguityBall_iff, hε.not_ge]

/-- Any probability measure `P` belongs to its own divergence ambiguity ball for every nonnegative
budget `0 ≤ ε` whenever `d P P = 0`. -/
theorem mem_divergenceAmbiguityBall_self {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P ∈ divergenceAmbiguityBall d P ε :=
  ⟨inferInstance, hε, hd.symm ▸ zero_le⟩

/-- The divergence ambiguity ball centered at a probability measure `P` is nonempty for any
nonnegative budget `0 ≤ ε` whenever `d P P = 0`. -/
theorem divergenceAmbiguityBall_nonempty {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (divergenceAmbiguityBall d P ε).Nonempty :=
  ⟨P, mem_divergenceAmbiguityBall_self hd hε⟩

/-- At budget `0`, if `d Q P = 0 ↔ Q = P` for all probability measures `Q`, then
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall d P 0` collapses to the
singleton `{P}`. -/
theorem divergenceAmbiguityBall_zero_eq_singleton {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hdiv : ∀ Q, IsProbabilityMeasure Q → (d Q P = 0 ↔ Q = P)) :
    divergenceAmbiguityBall d P 0 = {P} := by
  ext Q
  simp only [mem_divergenceAmbiguityBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hQp, -, hd0⟩
    exact (hdiv Q hQp).1 hd0
  · intro hQ
    rw [hQ]
    exact ⟨inferInstance, le_rfl, (hdiv P inferInstance).2 rfl⟩

/-- The worst-case expectation of `X : Ω → ℝ` over the divergence ambiguity ball around `P` of
budget `ε`. -/
def worstCaseExpectation (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (X : Ω → ℝ)
    (ε : ℝ) : ℝ :=
  sSup ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε)

/-- Definitional unfolding of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`. -/
theorem worstCaseExpectation_def (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (X : Ω → ℝ)
    (ε : ℝ) :
    worstCaseExpectation d P X ε =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε) := by
  rw [worstCaseExpectation]

/-- Under `d Q P = 0 ↔ Q = P` on probability measures,
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` at budget `0` reduces to
the nominal expectation `∫ ω, X ω ∂P`. -/
theorem worstCaseExpectation_zero {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hdiv : ∀ Q, IsProbabilityMeasure Q → (d Q P = 0 ↔ Q = P))
    (X : Ω → ℝ) :
    worstCaseExpectation d P X 0 = ∫ ω, X ω ∂P := by
  rw [worstCaseExpectation_def, divergenceAmbiguityBall_zero_eq_singleton hdiv,
    Set.image_singleton, csSup_singleton]

/-- The ambiguity cost of `X : Ω → ℝ` over the divergence ambiguity ball around `P` of budget `ε`,
defined as `worstCaseExpectation d P X ε - ∫ ω, X ω ∂P`. -/
def ambiguityCost (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (X : Ω → ℝ) (ε : ℝ) : ℝ :=
  worstCaseExpectation d P X ε - ∫ ω, X ω ∂P

/-- Definitional unfolding of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`. -/
theorem ambiguityCost_def (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω) (X : Ω → ℝ)
    (ε : ℝ) :
    ambiguityCost d P X ε = worstCaseExpectation d P X ε - ∫ ω, X ω ∂P := by
  rw [ambiguityCost]

/-- Under `d Q P = 0 ↔ Q = P` on probability measures,
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` vanishes at budget `0`. -/
theorem ambiguityCost_zero {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hdiv : ∀ Q, IsProbabilityMeasure Q → (d Q P = 0 ↔ Q = P))
    (X : Ω → ℝ) :
    ambiguityCost d P X 0 = 0 := by
  rw [ambiguityCost_def, worstCaseExpectation_zero hdiv X, sub_self]

private lemma integrable_of_measurable_of_bdd {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    Integrable X Q := by
  obtain ⟨M, hM⟩ := hX_bdd
  exact Integrable.of_bound hX_meas.aestronglyMeasurable M (Eventually.of_forall hM)

private lemma abs_integral_le_max_of_forall_abs_le {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {M : ℝ} (hM : ∀ ω, |X ω| ≤ M) :
    |∫ ω, X ω ∂Q| ≤ max M 0 := by
  by_cases hXm : AEStronglyMeasurable X Q
  · have hint : Integrable X Q := Integrable.of_bound hXm M (Eventually.of_forall hM)
    have hle : |∫ ω, X ω ∂Q| ≤ ∫ _, M ∂Q :=
      (abs_integral_le_integral_abs).trans
        (integral_mono hint.abs (integrable_const M) hM)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact hle.trans (le_max_left M 0)
  · rw [integral_non_aestronglyMeasurable hXm, abs_zero]
    exact le_max_right M 0

/-- If `X : Ω → ℝ` is globally bounded (`∃ M, ∀ ω, |X ω| ≤ M`), then the set of expectations
`∫ ω, X ω ∂Q` over `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall d P ε`
is bounded above. -/
theorem bddAbove_image_divergenceAmbiguityBall_of_bdd (d : Measure Ω → Measure Ω → ℝ≥0∞)
    (P : Measure Ω) {X : Ω → ℝ} (hX : ∃ M, ∀ ω, |X ω| ≤ M) (ε : ℝ) :
    BddAbove ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε) := by
  obtain ⟨M, hM⟩ := hX
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hQp : IsProbabilityMeasure Q := hQ.1
  exact (le_abs_self _).trans (abs_integral_le_max_of_forall_abs_le hM)

end AmbiguityBallDefs

/-! ### 2. Monotonicity, sublinearity, and perturbation stability -/

section SublinearCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Whenever `P` is a probability measure with `d P P = 0`, `0 ≤ ε`, and the expectation set over
`divergenceAmbiguityBall d P ε` is bounded above, the nominal expectation does not exceed
`worstCaseExpectation d P X ε`. -/
theorem integral_le_worstCaseExpectation {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε)) :
    ∫ ω, X ω ∂P ≤ worstCaseExpectation d P X ε :=
  le_csSup hbdd ⟨P, mem_divergenceAmbiguityBall_self hd hε, rfl⟩

/-- Whenever `P` is a probability measure with `d P P = 0`, `0 ≤ ε`, and the expectation set over
`divergenceAmbiguityBall d P ε` is bounded above, `ambiguityCost d P X ε` is nonnegative. -/
theorem ambiguityCost_nonneg {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε)) :
    0 ≤ ambiguityCost d P X ε :=
  sub_nonneg.mpr (integral_le_worstCaseExpectation hd hε hbdd)

/-- Bounded specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.integral_le_worstCaseExpectation`. -/
theorem integral_le_worstCaseExpectation_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ}
    (hX : ∃ M, ∀ ω, |X ω| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, X ω ∂P ≤ worstCaseExpectation d P X ε :=
  integral_le_worstCaseExpectation hd hε
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX ε)

/-- Bounded specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_nonneg`. -/
theorem ambiguityCost_nonneg_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} (hX : ∃ M, ∀ ω, |X ω| ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ambiguityCost d P X ε :=
  ambiguityCost_nonneg hd hε (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX ε)

/-- Enlarging the budget `ε` enlarges
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`. -/
theorem divergenceAmbiguityBall_mono_budget (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    divergenceAmbiguityBall d P ε₁ ⊆ divergenceAmbiguityBall d P ε₂ := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1.trans hε, hQ.2.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- Monotonicity of `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` in the
ambiguity budget `ε` when `0 ≤ ε₁ ≤ ε₂`, `d P P = 0`, and the expectation set at `ε₂` is bounded
above. -/
theorem worstCaseExpectation_mono_budget {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : ε₁ ≤ ε₂)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε₂)) :
    worstCaseExpectation d P X ε₁ ≤ worstCaseExpectation d P X ε₂ :=
  csSup_le_csSup hbdd ((divergenceAmbiguityBall_nonempty hd hε₁).image _)
    (Set.image_mono (divergenceAmbiguityBall_mono_budget d P hε))

/-- Monotonicity of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` in the
ambiguity budget `ε` when `0 ≤ ε₁ ≤ ε₂`, `d P P = 0`, and the expectation set at `ε₂` is bounded
above. -/
theorem ambiguityCost_mono_budget {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : ε₁ ≤ ε₂)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε₂)) :
    ambiguityCost d P X ε₁ ≤ ambiguityCost d P X ε₂ :=
  sub_le_sub_right (worstCaseExpectation_mono_budget hd hε₁ hε hbdd) _

/-- Nonnegativity of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` at
`0 ≤ ε₁ ≤ ε₂` when the expectation set at `ε₂` is bounded above and `d P P = 0`. -/
theorem ambiguityCost_nonneg_of_le_budget {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : ε₁ ≤ ε₂)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε₂)) :
    0 ≤ ambiguityCost d P X ε₁ :=
  ambiguityCost_nonneg hd hε₁
    (hbdd.mono (Set.image_mono (divergenceAmbiguityBall_mono_budget d P hε)))

/-- Bounded specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_mono_budget`. -/
theorem worstCaseExpectation_mono_budget_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ}
    (hX : ∃ M, ∀ ω, |X ω| ≤ M) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    worstCaseExpectation d P X ε₁ ≤ worstCaseExpectation d P X ε₂ :=
  worstCaseExpectation_mono_budget hd hε₁ hε
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX ε₂)

/-- Bounded specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_mono_budget`. -/
theorem ambiguityCost_mono_budget_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} (hX : ∃ M, ∀ ω, |X ω| ≤ M)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ambiguityCost d P X ε₁ ≤ ambiguityCost d P X ε₂ :=
  ambiguityCost_mono_budget hd hε₁ hε
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX ε₂)

/-- Decreasing the discrepancy `d` on probability measures enlarges
`PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`. -/
theorem divergenceAmbiguityBall_antitone_div {d₁ d₂ : Measure Ω → Measure Ω → ℝ≥0∞}
    (P : Measure Ω) (ε : ℝ) (hle : ∀ Q, IsProbabilityMeasure Q → d₂ Q P ≤ d₁ Q P) :
    divergenceAmbiguityBall d₁ P ε ⊆ divergenceAmbiguityBall d₂ P ε := fun Q hQ ↦
  ⟨hQ.1, hQ.2.1, (hle Q hQ.1).trans hQ.2.2⟩

/-- Pointwise dominance `d₂ ≤ d₁` on probability measures implies
`worstCaseExpectation d₁ P X ε ≤ worstCaseExpectation d₂ P X ε` when `d₁ P P = 0`, `0 ≤ ε`, and
the expectation set over the `d₂`-ball is bounded above. -/
theorem worstCaseExpectation_le_of_div_le {d₁ d₂ : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd₁ : d₁ P P = 0)
    (hle : ∀ Q, IsProbabilityMeasure Q → d₂ Q P ≤ d₁ Q P) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d₂ P ε)) :
    worstCaseExpectation d₁ P X ε ≤ worstCaseExpectation d₂ P X ε :=
  csSup_le_csSup hbdd ((divergenceAmbiguityBall_nonempty hd₁ hε).image _)
    (Set.image_mono (divergenceAmbiguityBall_antitone_div P ε hle))

/-- Pointwise dominance `d₂ ≤ d₁` on probability measures implies
`ambiguityCost d₁ P X ε ≤ ambiguityCost d₂ P X ε` when `d₁ P P = 0`, `0 ≤ ε`, and the expectation
set over the `d₂`-ball is bounded above. -/
theorem ambiguityCost_le_of_div_le {d₁ d₂ : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd₁ : d₁ P P = 0)
    (hle : ∀ Q, IsProbabilityMeasure Q → d₂ Q P ≤ d₁ Q P) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d₂ P ε)) :
    ambiguityCost d₁ P X ε ≤ ambiguityCost d₂ P X ε :=
  sub_le_sub_right (worstCaseExpectation_le_of_div_le hd₁ hle hε hbdd) _

/-- `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` evaluates any constant
function `c` to `c` when `P` is a probability measure, `d P P = 0`, and `0 ≤ ε`. -/
theorem worstCaseExpectation_const {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    worstCaseExpectation d P (fun _ ↦ c) ε = c := by
  have himg :
      ((fun Q : Measure Ω ↦ ∫ _ : Ω, c ∂Q) '' divergenceAmbiguityBall d P ε) = {c} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQp : IsProbabilityMeasure Q := hQ.1
      simp
    · rintro rfl
      refine ⟨P, mem_divergenceAmbiguityBall_self hd hε, ?_⟩
      simp
  rw [worstCaseExpectation_def, himg, csSup_singleton]

/-- `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` vanishes on any constant
function when `P` is a probability measure, `d P P = 0`, and `0 ≤ ε`. -/
theorem ambiguityCost_const {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ambiguityCost d P (fun _ ↦ c) ε = 0 := by
  rw [ambiguityCost_def, worstCaseExpectation_const hd c hε, integral_const, probReal_univ,
    one_smul, sub_self]

private lemma sSup_image_add_const {s : Set ℝ} (hs : s.Nonempty) (hb : BddAbove s) (c : ℝ) :
    sSup ((fun x ↦ x + c) '' s) = sSup s + c := by
  have ⟨u, hu⟩ := hb
  have hb' : BddAbove ((fun x ↦ x + c) '' s) := by
    refine ⟨u + c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add (hu hx) le_rfl
  refine le_antisymm ?_ ?_
  · refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add (le_csSup hb hx) le_rfl
  · rw [← le_sub_iff_add_le]
    refine csSup_le hs fun x hx ↦ ?_
    rw [le_sub_iff_add_le]
    exact le_csSup hb' ⟨x, hx, rfl⟩

private lemma sSup_image_mul_of_nonneg {s : Set ℝ} {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * x) '' s) = c * sSup s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    · obtain ⟨x₀, hx₀⟩ := hs
      have himg : ((fun x : ℝ ↦ (0 : ℝ) * x) '' s) = {0} := by
        ext y
        simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩
      rw [himg, csSup_singleton, zero_mul]
  · obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    · by_cases hb : BddAbove s
      · have ⟨u, hu⟩ := hb
        have hb' : BddAbove ((fun x ↦ c * x) '' s) := by
          refine ⟨c * u, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (hu hx) hc_pos.le
        refine le_antisymm ?_ ?_
        · refine csSup_le (hs.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hb hx) hc_pos.le
        · rw [← le_div_iff₀' hc_pos]
          refine csSup_le hs fun x hx ↦ ?_
          rw [le_div_iff₀' hc_pos]
          exact le_csSup hb' ⟨x, hx, rfl⟩
      · have hb' : ¬ BddAbove ((fun x ↦ c * x) '' s) := by
          rintro ⟨v, hv⟩
          refine hb ⟨v / c, fun x hx ↦ ?_⟩
          exact (le_div_iff₀' hc_pos).2 (hv ⟨x, hx, rfl⟩)
        rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb', mul_zero]

/-- Constant-shift equivariance of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`. -/
theorem worstCaseExpectation_add_const {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε)) (c : ℝ) :
    worstCaseExpectation d P (fun ω ↦ X ω + c) ε = worstCaseExpectation d P X ε + c := by
  have himg :
      ((fun Q : Measure Ω ↦ ∫ ω, (X ω + c) ∂Q) '' divergenceAmbiguityBall d P ε) =
        (fun x ↦ x + c) ''
          ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨∫ ω, X ω ∂Q, ⟨Q, hQ, rfl⟩, ?_⟩
      have hQp : IsProbabilityMeasure Q := hQ.1
      rw [integral_add (hX_int Q hQ) (integrable_const c), integral_const, probReal_univ,
        one_smul]
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      refine ⟨Q, hQ, ?_⟩
      have hQp : IsProbabilityMeasure Q := hQ.1
      rw [integral_add (hX_int Q hQ) (integrable_const c), integral_const, probReal_univ,
        one_smul]
  rw [worstCaseExpectation_def, himg, sSup_image_add_const
    ((divergenceAmbiguityBall_nonempty hd hε).image _) hbdd c, worstCaseExpectation_def]

/-- Constant-shift invariance of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`. -/
theorem ambiguityCost_add_const {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hbdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε)) (c : ℝ) :
    ambiguityCost d P (fun ω ↦ X ω + c) ε = ambiguityCost d P X ε := by
  have hPint : Integrable X P := hX_int P (mem_divergenceAmbiguityBall_self hd hε)
  rw [ambiguityCost_def, worstCaseExpectation_add_const hd hε hX_int hbdd c,
    integral_add hPint (integrable_const c), integral_const, probReal_univ, one_smul,
    ambiguityCost_def]
  ring

/-- Positive homogeneity of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` for `0 ≤ c` in `c * X ω`
form. -/
theorem worstCaseExpectation_const_mul_of_nonneg (d : Measure Ω → Measure Ω → ℝ≥0∞)
    (P : Measure Ω) {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (ε : ℝ) :
    worstCaseExpectation d P (fun ω ↦ c * X ω) ε = c * worstCaseExpectation d P X ε := by
  have himg :
      ((fun Q : Measure Ω ↦ ∫ ω, c * X ω ∂Q) '' divergenceAmbiguityBall d P ε) =
        (fun x ↦ c * x) ''
          ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨∫ ω, X ω ∂Q, ⟨Q, hQ, rfl⟩, (integral_const_mul c X).symm⟩
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      exact ⟨Q, hQ, integral_const_mul c X⟩
  rw [worstCaseExpectation_def, himg, sSup_image_mul_of_nonneg hc, worstCaseExpectation_def]

/-- Positive homogeneity of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` for `0 ≤ c` in `c • X`
form. -/
theorem worstCaseExpectation_smul_of_nonneg (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω)
    {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (ε : ℝ) :
    worstCaseExpectation d P (c • X) ε = c * worstCaseExpectation d P X ε :=
  worstCaseExpectation_const_mul_of_nonneg d P hc X ε

/-- Positive homogeneity of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` for
`0 ≤ c` in `c * X ω` form. -/
theorem ambiguityCost_const_mul_of_nonneg (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω)
    {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (ε : ℝ) :
    ambiguityCost d P (fun ω ↦ c * X ω) ε = c * ambiguityCost d P X ε := by
  rw [ambiguityCost_def, worstCaseExpectation_const_mul_of_nonneg d P hc X ε,
    integral_const_mul, ambiguityCost_def]
  ring

/-- Positive homogeneity of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` for
`0 ≤ c` in `c • X` form. -/
theorem ambiguityCost_smul_of_nonneg (d : Measure Ω → Measure Ω → ℝ≥0∞) (P : Measure Ω)
    {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) (ε : ℝ) :
    ambiguityCost d P (c • X) ε = c * ambiguityCost d P X ε :=
  ambiguityCost_const_mul_of_nonneg d P hc X ε

/-- Subadditivity of `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`. -/
theorem worstCaseExpectation_add_le {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hY_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable Y Q)
    (hX_bdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hY_bdd : BddAbove ((fun Q ↦ ∫ ω, Y ω ∂Q) '' divergenceAmbiguityBall d P ε)) :
    worstCaseExpectation d P (X + Y) ε ≤
      worstCaseExpectation d P X ε + worstCaseExpectation d P Y ε := by
  rw [worstCaseExpectation_def]
  refine csSup_le ((divergenceAmbiguityBall_nonempty hd hε).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [Pi.add_apply]
  rw [integral_add (hX_int Q hQ) (hY_int Q hQ)]
  exact add_le_add (le_csSup hX_bdd ⟨Q, hQ, rfl⟩) (le_csSup hY_bdd ⟨Q, hQ, rfl⟩)

/-- Subadditivity of `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`. -/
theorem ambiguityCost_add_le {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hY_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable Y Q)
    (hX_bdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hY_bdd : BddAbove ((fun Q ↦ ∫ ω, Y ω ∂Q) '' divergenceAmbiguityBall d P ε)) :
    ambiguityCost d P (X + Y) ε ≤ ambiguityCost d P X ε + ambiguityCost d P Y ε := by
  have hP := mem_divergenceAmbiguityBall_self hd hε
  have hsub := worstCaseExpectation_add_le hd hε hX_int hY_int hX_bdd hY_bdd
  rw [ambiguityCost_def, ambiguityCost_def, ambiguityCost_def]
  have hint : ∫ ω, (X + Y) ω ∂P = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P :=
    integral_add (hX_int P hP) (hY_int P hP)
  linarith

private lemma worstCaseExpectation_sub_le_of_forall_sub_le {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ} {ε C : ℝ}
    (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hY_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable Y Q)
    (hY_bdd : BddAbove ((fun Q ↦ ∫ ω, Y ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hXY : ∀ ω, X ω - Y ω ≤ C) :
    worstCaseExpectation d P X ε - worstCaseExpectation d P Y ε ≤ C := by
  rw [sub_le_iff_le_add, worstCaseExpectation_def]
  refine csSup_le ((divergenceAmbiguityBall_nonempty hd hε).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hQp : IsProbabilityMeasure Q := hQ.1
  have hdiff : ∫ ω, X ω ∂Q - ∫ ω, Y ω ∂Q ≤ C := by
    rw [← integral_sub (hX_int Q hQ) (hY_int Q hQ)]
    have hsub : Integrable (fun ω ↦ X ω - Y ω) Q := (hX_int Q hQ).sub (hY_int Q hQ)
    have hle := integral_mono hsub (integrable_const C) hXY
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have hYle : ∫ ω, Y ω ∂Q ≤ worstCaseExpectation d P Y ε := le_csSup hY_bdd ⟨Q, hQ, rfl⟩
  linarith

/-- Uniform $L^\infty$ perturbation stability of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`. -/
theorem abs_worstCaseExpectation_sub_le {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hY_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable Y Q)
    (hX_bdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hY_bdd : BddAbove ((fun Q ↦ ∫ ω, Y ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hXY : ∀ ω, |X ω - Y ω| ≤ C) :
    |worstCaseExpectation d P X ε - worstCaseExpectation d P Y ε| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hYX : ∀ ω, Y ω - X ω ≤ C := fun ω ↦ by
      have hcomm : |Y ω - X ω| ≤ C := by simpa only [abs_sub_comm] using hXY ω
      exact (le_abs_self _).trans hcomm
    have h := worstCaseExpectation_sub_le_of_forall_sub_le hd hε hY_int hX_int hX_bdd hYX
    linarith
  · exact worstCaseExpectation_sub_le_of_forall_sub_le hd hε hX_int hY_int hY_bdd
      fun ω ↦ (le_abs_self _).trans (hXY ω)

/-- Uniform $L^\infty$ perturbation stability of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`. -/
theorem abs_ambiguityCost_sub_le {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hX_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable X Q)
    (hY_int : ∀ Q ∈ divergenceAmbiguityBall d P ε, Integrable Y Q)
    (hX_bdd : BddAbove ((fun Q ↦ ∫ ω, X ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hY_bdd : BddAbove ((fun Q ↦ ∫ ω, Y ω ∂Q) '' divergenceAmbiguityBall d P ε))
    (hXY : ∀ ω, |X ω - Y ω| ≤ C) :
    |ambiguityCost d P X ε - ambiguityCost d P Y ε| ≤ 2 * C := by
  have hP := mem_divergenceAmbiguityBall_self hd hε
  have hV := abs_worstCaseExpectation_sub_le hd hε hX_int hY_int hX_bdd hY_bdd hXY
  have hI : |∫ ω, X ω ∂P - ∫ ω, Y ω ∂P| ≤ C := by
    rw [← integral_sub (hX_int P hP) (hY_int P hP)]
    have hsub : Integrable (fun ω ↦ |X ω - Y ω|) P :=
      ((hX_int P hP).sub (hY_int P hP)).abs
    have hle := (abs_integral_le_integral_abs).trans
      (integral_mono hsub (integrable_const C) hXY)
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have hrew : ambiguityCost d P X ε - ambiguityCost d P Y ε =
      (worstCaseExpectation d P X ε - worstCaseExpectation d P Y ε) -
        (∫ ω, X ω ∂P - ∫ ω, Y ω ∂P) := by
    rw [ambiguityCost_def, ambiguityCost_def]
    ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_add_const`. -/
theorem worstCaseExpectation_add_const_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) (c : ℝ) :
    worstCaseExpectation d P (fun ω ↦ X ω + c) ε = worstCaseExpectation d P X ε + c :=
  worstCaseExpectation_add_const hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε) c

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_const`. -/
theorem ambiguityCost_add_const_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) (c : ℝ) :
    ambiguityCost d P (fun ω ↦ X ω + c) ε = ambiguityCost d P X ε :=
  ambiguityCost_add_const hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε) c

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation_add_le`. -/
theorem worstCaseExpectation_add_le_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hY_meas : Measurable Y)
    (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    worstCaseExpectation d P (X + Y) ε ≤
      worstCaseExpectation d P X ε + worstCaseExpectation d P Y ε :=
  worstCaseExpectation_add_le hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 Y hY_meas hY_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hY_bdd ε)

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost_add_le`. -/
theorem ambiguityCost_add_le_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hY_meas : Measurable Y)
    (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    ambiguityCost d P (X + Y) ε ≤ ambiguityCost d P X ε + ambiguityCost d P Y ε :=
  ambiguityCost_add_le hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 Y hY_meas hY_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hY_bdd ε)

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.abs_worstCaseExpectation_sub_le`. -/
theorem abs_worstCaseExpectation_sub_le_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hY_meas : Measurable Y)
    (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) {ε C : ℝ} (hε : 0 ≤ ε) (hXY : ∀ ω, |X ω - Y ω| ≤ C) :
    |worstCaseExpectation d P X ε - worstCaseExpectation d P Y ε| ≤ C :=
  abs_worstCaseExpectation_sub_le hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 Y hY_meas hY_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hY_bdd ε) hXY

/-- Bounded-measurable specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.abs_ambiguityCost_sub_le`. -/
theorem abs_ambiguityCost_sub_le_of_measurable_of_bdd {d : Measure Ω → Measure Ω → ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hY_meas : Measurable Y)
    (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) {ε C : ℝ} (hε : 0 ≤ ε) (hXY : ∀ ω, |X ω - Y ω| ≤ C) :
    |ambiguityCost d P X ε - ambiguityCost d P Y ε| ≤ 2 * C :=
  abs_ambiguityCost_sub_le hd hε
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 X hX_meas hX_bdd)
    (fun Q hQ ↦ @integrable_of_measurable_of_bdd _ _ Q hQ.1 Y hY_meas hY_bdd)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hX_bdd ε)
    (bddAbove_image_divergenceAmbiguityBall_of_bdd d P hY_bdd ε) hXY

end SublinearCalculus

/-! ### 3. Finite-state uniform Lipschitz and joint convergence -/

section FiniteUniformLipschitz

private lemma sublinear_sum_le {Ω ι : Type*} {ψ : (Ω → ℝ) → ℝ}
    (h0 : ψ 0 = 0) (hadd : ∀ X Y : Ω → ℝ, ψ (X + Y) ≤ ψ X + ψ Y)
    (s : Finset ι) (F : ι → Ω → ℝ) :
    ψ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, ψ (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add le_rfl ih)

/-- **Finite-state uniform Lipschitz convergence from pointwise convergence**: if `g ε > 0`
eventually as `ε → 0⁺`, `Φ ε : (Ω → ℝ) → ℝ` is eventually nonnegative, positively homogeneous, and
subadditive as `ε → 0⁺`, and `Φ ε X / g ε → S X` pointwise for every `X : Ω → ℝ` on a finite
space `Ω`, then `Φ ε / g ε` and `S` satisfy a uniform `ℓ¹` Lipschitz bound on `(0, ε₀)`. -/
theorem exists_lipschitz_of_pointwise_tendsto_fintype {Ω : Type*} [Fintype Ω]
    {g : ℝ → ℝ} (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε)
    {Φ : ℝ → (Ω → ℝ) → ℝ}
    (hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Ω → ℝ, 0 ≤ Φ ε X)
    (hhom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 ≤ c → ∀ X : Ω → ℝ, Φ ε (c • X) = c * Φ ε X)
    (hsub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X Y : Ω → ℝ, Φ ε (X + Y) ≤ Φ ε X + Φ ε Y)
    {S : (Ω → ℝ) → ℝ}
    (hconv : ∀ X : Ω → ℝ, Tendsto (fun ε ↦ Φ ε X / g ε) (𝓝[>] 0) (𝓝 (S X))) :
    ∃ M > 0, ∃ ε₀ > 0,
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ X Y : Ω → ℝ,
        |Φ ε X / g ε - Φ ε Y / g ε| ≤ M * ∑ ω : Ω, |X ω - Y ω|) ∧
      (∀ X Y : Ω → ℝ, |S X - S Y| ≤ M * ∑ ω : Ω, |X ω - Y ω|) := by
  classical
  let e : Ω → Ω → ℝ := fun ω ↦ Pi.single ω (1 : ℝ)
  have hS_nonneg : ∀ X : Ω → ℝ, 0 ≤ S X := by
    intro X
    refine ge_of_tendsto (hconv X) ?_
    filter_upwards [hg, hnonneg] with ε hg_pos hΦ_nonneg
    exact div_nonneg (hΦ_nonneg X) hg_pos.le
  let M : ℝ := 1 + ∑ ω : Ω, (S (e ω) + S (-e ω) + 2)
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ ω : Ω, (S (e ω) + S (-e ω) + 2) :=
      Finset.sum_nonneg fun ω _ ↦ by linarith [hS_nonneg (e ω), hS_nonneg (-e ω)]
    linarith
  have hbound_pos : ∀ ω : Ω, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ε (e ω) / g ε ≤ M := by
    intro ω
    have hlt := (hconv (e ω)).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    refine hlt.mono fun ε hε ↦ ?_
    rw [Real.dist_eq] at hε
    have h1 : Φ ε (e ω) / g ε ≤ S (e ω) + 1 := by
      linarith [(abs_lt.mp hε).2]
    have hterm : S (e ω) + 1 ≤ ∑ ω' : Ω, (S (e ω') + S (-e ω') + 2) := by
      refine Finset.single_le_sum (f := fun ω' ↦ S (e ω') + S (-e ω') + 2)
        (fun ω' _ ↦ by linarith [hS_nonneg (e ω'), hS_nonneg (-e ω')])
        (Finset.mem_univ ω) |>.trans' ?_
      linarith [hS_nonneg (-e ω)]
    linarith
  have hbound_neg : ∀ ω : Ω, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ε (-e ω) / g ε ≤ M := by
    intro ω
    have hlt := (hconv (-e ω)).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    refine hlt.mono fun ε hε ↦ ?_
    rw [Real.dist_eq] at hε
    have h1 : Φ ε (-e ω) / g ε ≤ S (-e ω) + 1 := by
      linarith [(abs_lt.mp hε).2]
    have hterm : S (-e ω) + 1 ≤ ∑ ω' : Ω, (S (e ω') + S (-e ω') + 2) := by
      refine Finset.single_le_sum (f := fun ω' ↦ S (e ω') + S (-e ω') + 2)
        (fun ω' _ ↦ by linarith [hS_nonneg (e ω'), hS_nonneg (-e ω')])
        (Finset.mem_univ ω) |>.trans' ?_
      linarith [hS_nonneg (e ω)]
    linarith
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < g ε ∧ (∀ c ≥ 0, ∀ X, Φ ε (c • X) = c * Φ ε X) ∧
        (∀ X Y, Φ ε (X + Y) ≤ Φ ε X + Φ ε Y) ∧
        (∀ ω, Φ ε (e ω) / g ε ≤ M) ∧ (∀ ω, Φ ε (-e ω) / g ε ≤ M) :=
    hg.and (hhom.and (hsub.and
      ((eventually_all.mpr hbound_pos).and (eventually_all.mpr hbound_neg))))
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hall
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hall
  have hunif : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ X Y : Ω → ℝ,
      |Φ ε X / g ε - Φ ε Y / g ε| ≤ M * ∑ ω : Ω, |X ω - Y ω| := by
    intro ε hε X Y
    rcases hε₀ hε with ⟨hg_pos, hhomε, hsubε, hposε, hnegε⟩
    let ψ : (Ω → ℝ) → ℝ := fun Z ↦ Φ ε Z / g ε
    have hψ0 : ψ 0 = 0 := by
      simp only [ψ]
      have h0 : Φ ε ((0 : ℝ) • 0) = 0 * Φ ε 0 := hhomε 0 le_rfl 0
      simp only [zero_smul, zero_mul] at h0
      simp [h0]
    have hψadd : ∀ U V : Ω → ℝ, ψ (U + V) ≤ ψ U + ψ V := fun U V ↦ by
      simp only [ψ, ← add_div]
      exact div_le_div_of_nonneg_right (hsubε U V) hg_pos.le
    have hψsmul : ∀ c ≥ 0, ∀ U : Ω → ℝ, ψ (c • U) = c * ψ U := fun c hc U ↦ by
      simp only [ψ, hhomε c hc U, mul_div_assoc]
    have hψ_bound : ∀ Z : Ω → ℝ, ψ Z ≤ M * ∑ ω : Ω, |Z ω| := by
      intro Z
      have hZ_decomp : Z =
          ∑ ω : Ω, |Z ω| • (if 0 ≤ Z ω then e ω else -e ω) := by
        ext ω'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
        rw [Finset.sum_eq_single ω']
        · by_cases hZ : 0 ≤ Z ω'
          · simp [hZ, abs_of_nonneg hZ]
          · have hZlt : Z ω' < 0 := lt_of_not_ge hZ
            simp [hZ, abs_of_neg hZlt]
        · intro ω _ hne
          split_ifs <;> simp [Pi.single_eq_of_ne hne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ ω') hmem
      have hsum_le := sublinear_sum_le hψ0 hψadd Finset.univ
        (fun ω ↦ |Z ω| • (if 0 ≤ Z ω then e ω else -e ω))
      rw [← hZ_decomp] at hsum_le
      refine hsum_le.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      rw [hψsmul (|Z ω|) (abs_nonneg _), mul_comm M]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs
      · exact hposε ω
      · exact hnegε ω
    have h1 : ψ X - ψ Y ≤ M * ∑ ω : Ω, |X ω - Y ω| := by
      have hXY : X = Y + (X - Y) := by ext ω; simp
      have hle := hψadd Y (X - Y)
      rw [← hXY] at hle
      have hbd := hψ_bound (X - Y)
      simp only [Pi.sub_apply] at hbd
      linarith
    have h2 : ψ Y - ψ X ≤ M * ∑ ω : Ω, |X ω - Y ω| := by
      have hYX : Y = X + (Y - X) := by ext ω; simp
      have hle := hψadd X (Y - X)
      rw [← hYX] at hle
      have hbd := hψ_bound (Y - X)
      simp only [Pi.sub_apply] at hbd
      have habs : (∑ ω : Ω, |Y ω - X ω|) = ∑ ω : Ω, |X ω - Y ω| :=
        Finset.sum_congr rfl fun ω _ ↦ abs_sub_comm _ _
      rw [habs] at hbd
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  refine ⟨M, hM_pos, ε₀, hε₀_pos, hunif, fun X Y ↦ ?_⟩
  have ht : Tendsto (fun ε ↦ |Φ ε X / g ε - Φ ε Y / g ε|) (𝓝[>] 0) (𝓝 |S X - S Y|) :=
    ((hconv X).sub (hconv Y)).abs
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  exact hunif ε hε X Y

/-- **Joint convergence from pointwise convergence on finite spaces**: under the hypotheses of
`PaperLib.Optimization.Stochastic.DivergenceDRO.exists_lipschitz_of_pointwise_tendsto_fintype`,
if `X_fam δ ω → X₀ ω` for every `ω : Ω` as `δ → 0⁺`, then `Φ ε (X_fam δ) / g ε → S X₀` jointly
on `𝓝[>] 0 ×ˢ 𝓝[>] 0`. -/
theorem tendsto_joint_of_pointwise_tendsto_fintype {Ω : Type*} [Finite Ω]
    {g : ℝ → ℝ} (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε)
    {Φ : ℝ → (Ω → ℝ) → ℝ}
    (hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Ω → ℝ, 0 ≤ Φ ε X)
    (hhom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 ≤ c → ∀ X : Ω → ℝ, Φ ε (c • X) = c * Φ ε X)
    (hsub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X Y : Ω → ℝ, Φ ε (X + Y) ≤ Φ ε X + Φ ε Y)
    {S : (Ω → ℝ) → ℝ}
    (hconv : ∀ X : Ω → ℝ, Tendsto (fun ε ↦ Φ ε X / g ε) (𝓝[>] 0) (𝓝 (S X)))
    {X_fam : ℝ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ ω : Ω, Tendsto (fun δ ↦ X_fam δ ω) (𝓝[>] 0) (𝓝 (X₀ ω))) :
    Tendsto (fun p : ℝ × ℝ ↦ Φ p.1 (X_fam p.2) / g p.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (S X₀)) := by
  have hF : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨M, hM_pos, ε₀, hε₀_pos, hunif, _⟩ :=
    exists_lipschitz_of_pointwise_tendsto_fintype hg hnonneg hhom hsub hconv
  rw [Metric.tendsto_nhds]
  intro η hη
  have hIoo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀_pos
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Set.Ioo 0 ε₀ ∧ |Φ ε X₀ / g ε - S X₀| < η / 2 :=
    hIoo.and ((Metric.tendsto_nhds.mp (hconv X₀)) (η / 2) (half_pos hη))
  have hsum : Tendsto (fun δ ↦ M * ∑ ω : Ω, |X_fam δ ω - X₀ ω|) (𝓝[>] 0) (𝓝 0) := by
    have hsum0 : Tendsto (fun δ ↦ ∑ ω : Ω, |X_fam δ ω - X₀ ω|) (𝓝[>] 0)
        (𝓝 (∑ ω : Ω, |X₀ ω - X₀ ω|)) :=
      tendsto_finsetSum _ fun ω _ ↦ ((hX ω).sub tendsto_const_nhds).abs
    simpa using tendsto_const_nhds.mul hsum0
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), M * ∑ ω : Ω, |X_fam δ ω - X₀ ω| < η / 2 :=
    (Metric.tendsto_nhds.mp hsum) (η / 2) (half_pos hη) |>.mono fun δ hδ ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] using hδ
  refine (h1.prod_mk h2).mono fun p hp ↦ ?_
  rcases hp with ⟨⟨hp1_mem, hp1_lt⟩, hp2_lt⟩
  rw [Real.dist_eq]
  have htri : |Φ p.1 (X_fam p.2) / g p.1 - S X₀| ≤
      |Φ p.1 (X_fam p.2) / g p.1 - Φ p.1 X₀ / g p.1| + |Φ p.1 X₀ / g p.1 - S X₀| :=
    abs_sub_le _ _ _
  have hlip := hunif p.1 hp1_mem (X_fam p.2) X₀
  linarith

private lemma exists_bdd_finite {Ω : Type*} [Finite Ω] (X : Ω → ℝ) :
    ∃ M, ∀ ω, |X ω| ≤ M := by
  have hF : Fintype Ω := Fintype.ofFinite Ω
  exact ⟨∑ ω : Ω, |X ω|, fun ω ↦
    Finset.single_le_sum (f := fun ω' ↦ |X ω'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)⟩

/-- Uniform `ℓ¹` Lipschitz convergence specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.exists_lipschitz_of_pointwise_tendsto_fintype` to
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` on a finite discrete measurable
space. -/
theorem exists_lipschitz_ambiguityCost_of_pointwise_tendsto_fintype {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0)
    {g : ℝ → ℝ} (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε) {S : (Ω → ℝ) → ℝ}
    (hconv : ∀ X : Ω → ℝ, Tendsto (fun ε ↦ ambiguityCost d P X ε / g ε) (𝓝[>] 0) (𝓝 (S X))) :
    ∃ M > 0, ∃ ε₀ > 0,
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ X Y : Ω → ℝ,
        |ambiguityCost d P X ε / g ε - ambiguityCost d P Y ε / g ε| ≤
          M * ∑ ω : Ω, |X ω - Y ω|) ∧
      (∀ X Y : Ω → ℝ, |S X - S Y| ≤ M * ∑ ω : Ω, |X ω - Y ω|) :=
  exists_lipschitz_of_pointwise_tendsto_fintype hg
    (eventually_mem_nhdsWithin.mono fun _ hε X ↦
      ambiguityCost_nonneg_of_bdd hd (exists_bdd_finite X) hε.le)
    (Eventually.of_forall fun ε _ hc X ↦ ambiguityCost_smul_of_nonneg d P hc X ε)
    (eventually_mem_nhdsWithin.mono fun _ hε X Y ↦
      ambiguityCost_add_le_of_measurable_of_bdd hd
        (measurable_of_countable X) (exists_bdd_finite X)
        (measurable_of_countable Y) (exists_bdd_finite Y) hε.le)
    hconv

/-- Joint `(ε, δ) → (0⁺, 0⁺)` convergence specialization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.tendsto_joint_of_pointwise_tendsto_fintype` to
`PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` on a finite discrete measurable
space. -/
theorem tendsto_joint_ambiguityCost_of_pointwise_tendsto_fintype {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {d : Measure Ω → Measure Ω → ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] (hd : d P P = 0)
    {g : ℝ → ℝ} (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε) {S : (Ω → ℝ) → ℝ}
    (hconv : ∀ X : Ω → ℝ, Tendsto (fun ε ↦ ambiguityCost d P X ε / g ε) (𝓝[>] 0) (𝓝 (S X)))
    {X_fam : ℝ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ ω : Ω, Tendsto (fun δ ↦ X_fam δ ω) (𝓝[>] 0) (𝓝 (X₀ ω))) :
    Tendsto (fun p : ℝ × ℝ ↦ ambiguityCost d P (X_fam p.2) p.1 / g p.1)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (S X₀)) :=
  tendsto_joint_of_pointwise_tendsto_fintype hg
    (eventually_mem_nhdsWithin.mono fun _ hε X ↦
      ambiguityCost_nonneg_of_bdd hd (exists_bdd_finite X) hε.le)
    (Eventually.of_forall fun ε _ hc X ↦ ambiguityCost_smul_of_nonneg d P hc X ε)
    (eventually_mem_nhdsWithin.mono fun _ hε X Y ↦
      ambiguityCost_add_le_of_measurable_of_bdd hd
        (measurable_of_countable X) (exists_bdd_finite X)
        (measurable_of_countable Y) (exists_bdd_finite Y) hε.le)
    hconv hX

end FiniteUniformLipschitz

/-! ### 4. Generalized measures of deviation and point-mass collapse -/

section GeneralizedDeviation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A functional `D : (Ω → ℝ) → ℝ` is a *generalized measure of deviation* on `V` with respect to
`P` if `V` is closed under addition, nonnegative scaling, and constant shifts, and on `V` the
functional `D` is nonnegative, vanishes iff the random variable is `P`-a.e. constant, is
positively homogeneous, is invariant under constant shifts, and is subadditive. -/
def IsGeneralizedDeviation (P : Measure Ω) (V : Set (Ω → ℝ)) (D : (Ω → ℝ) → ℝ) : Prop :=
  (∀ X ∈ V, ∀ Y ∈ V, X + Y ∈ V) ∧
    (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → β • X ∈ V) ∧
    (∀ X ∈ V, ∀ c : ℝ, (fun ω ↦ X ω + c) ∈ V) ∧
    (∀ X ∈ V, 0 ≤ D X) ∧
    (∀ X ∈ V, D X = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) ∧
    (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → D (β • X) = β * D X) ∧
    (∀ X ∈ V, ∀ c : ℝ, D (fun ω ↦ X ω + c) = D X) ∧
    (∀ X ∈ V, ∀ Y ∈ V, D (X + Y) ≤ D X + D Y)

/-- Definitional unfolding of
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem isGeneralizedDeviation_def (P : Measure Ω) (V : Set (Ω → ℝ)) (D : (Ω → ℝ) → ℝ) :
    IsGeneralizedDeviation P V D =
      ((∀ X ∈ V, ∀ Y ∈ V, X + Y ∈ V) ∧
        (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → β • X ∈ V) ∧
        (∀ X ∈ V, ∀ c : ℝ, (fun ω ↦ X ω + c) ∈ V) ∧
        (∀ X ∈ V, 0 ≤ D X) ∧
        (∀ X ∈ V, D X = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) ∧
        (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → D (β • X) = β * D X) ∧
        (∀ X ∈ V, ∀ c : ℝ, D (fun ω ↦ X ω + c) = D X) ∧
        (∀ X ∈ V, ∀ Y ∈ V, D (X + Y) ≤ D X + D Y)) := by
  rw [IsGeneralizedDeviation]

/-- Characterization of
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
@[grind =]
theorem isGeneralizedDeviation_iff {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ} :
    IsGeneralizedDeviation P V D ↔
      (∀ X ∈ V, ∀ Y ∈ V, X + Y ∈ V) ∧
        (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → β • X ∈ V) ∧
        (∀ X ∈ V, ∀ c : ℝ, (fun ω ↦ X ω + c) ∈ V) ∧
        (∀ X ∈ V, 0 ≤ D X) ∧
        (∀ X ∈ V, D X = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) ∧
        (∀ X ∈ V, ∀ β : ℝ, 0 ≤ β → D (β • X) = β * D X) ∧
        (∀ X ∈ V, ∀ c : ℝ, D (fun ω ↦ X ω + c) = D X) ∧
        (∀ X ∈ V, ∀ Y ∈ V, D (X + Y) ≤ D X + D Y) :=
  Iff.rfl

/-- Addition closure projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.add_mem {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ}
    (hD : IsGeneralizedDeviation P V D) {X Y : Ω → ℝ} (hX : X ∈ V) (hY : Y ∈ V) :
    X + Y ∈ V :=
  let ⟨h, _, _, _, _, _, _, _⟩ := hD
  h X hX Y hY

/-- Nonnegative-scaling closure projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.smul_mem_of_nonneg {P : Measure Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V)
    {β : ℝ} (hβ : 0 ≤ β) : β • X ∈ V :=
  let ⟨_, h, _, _, _, _, _, _⟩ := hD
  h X hX β hβ

/-- Constant-shift closure projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.add_const_mem {P : Measure Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V) (c : ℝ) :
    (fun ω ↦ X ω + c) ∈ V :=
  let ⟨_, _, h, _, _, _, _, _⟩ := hD
  h X hX c

/-- Nonnegativity projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.nonneg {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ}
    (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V) : 0 ≤ D X :=
  let ⟨_, _, _, h, _, _, _, _⟩ := hD
  h X hX

/-- Constancy-vanishing characterization for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.eq_zero_iff {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ}
    (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V) :
    D X = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c :=
  let ⟨_, _, _, _, h, _, _, _⟩ := hD
  h X hX

/-- Positive homogeneity projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.map_smul_of_nonneg {P : Measure Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V)
    {β : ℝ} (hβ : 0 ≤ β) : D (β • X) = β * D X :=
  let ⟨_, _, _, _, _, h, _, _⟩ := hD
  h X hX β hβ

/-- Constant-shift invariance projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.map_add_const {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ}
    (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V) (c : ℝ) :
    D (fun ω ↦ X ω + c) = D X :=
  let ⟨_, _, _, _, _, _, h, _⟩ := hD
  h X hX c

/-- Subadditivity projection for
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`. -/
theorem IsGeneralizedDeviation.add_le {P : Measure Ω} {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ}
    (hD : IsGeneralizedDeviation P V D) {X Y : Ω → ℝ} (hX : X ∈ V) (hY : Y ∈ V) :
    D (X + Y) ≤ D X + D Y :=
  let ⟨_, _, _, _, _, _, _, h⟩ := hD
  h X hX Y hY

/-- Any `P`-a.e. constant member of `V` has vanishing generalized deviation. -/
theorem IsGeneralizedDeviation.eq_zero_of_ae_const {P : Measure Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V)
    {c : ℝ} (hc : X =ᵐ[P] fun _ ↦ c) : D X = 0 :=
  (hD.eq_zero_iff hX).2 ⟨c, hc⟩

/-- Any member of `V` not `P`-a.e. constant has strictly positive generalized deviation. -/
theorem IsGeneralizedDeviation.pos_of_not_ae_const {P : Measure Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation P V D) {X : Ω → ℝ} (hX : X ∈ V)
    (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) : 0 < D X :=
  lt_of_le_of_ne (hD.nonneg hX) fun h0 ↦ hnc ((hD.eq_zero_iff hX).1 h0.symm)

private lemma mul_sqrt_variance_smul_of_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (X : Ω → ℝ)
    (P : Measure Ω) :
    α * √(variance (β • X) P) = β * (α * √(variance X P)) := by
  rw [variance_smul, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  ring

private lemma mul_sqrt_variance_add_const {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) (c : ℝ) :
    α * √(variance (fun ω ↦ X ω + c) P) = α * √(variance X P) := by
  rw [variance_add_const hX c]

private lemma mul_sqrt_variance_add_le {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} (hα : 0 ≤ α)
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    α * √(variance (X + Y) P) ≤ α * √(variance X P) + α * √(variance Y P) := by
  have h := mul_le_mul_of_nonneg_left (_root_.ProbabilityTheory.sqrt_variance_add_le hX hY) hα
  linarith

/-- For every positive scale `0 < α` and probability measure `P`, the scaled standard deviation
`X ↦ α * √(variance X P)` is a generalized measure of deviation on `{X | MemLp X 2 P}`. -/
theorem isGeneralizedDeviation_mul_sqrt_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) :
    IsGeneralizedDeviation P {X | MemLp X 2 P} (fun X ↦ α * √(variance X P)) := by
  refine ⟨fun X hX Y hY ↦ hX.add hY, fun X hX β _ ↦ hX.const_smul β,
    fun X hX c ↦ hX.add (memLp_const c),
    fun X _ ↦ mul_nonneg hα.le (Real.sqrt_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [mul_eq_zero, or_iff_right hα.ne', Real.sqrt_eq_zero (variance_nonneg X P)]
    exact PaperLib.ProbabilityTheory.variance_eq_zero_iff_ae_eq_const hX
  · intro X _ β hβ
    exact mul_sqrt_variance_smul_of_nonneg α hβ X P
  · intro X hX c
    exact mul_sqrt_variance_add_const α hX.aestronglyMeasurable c
  · intro X hX Y hY
    exact mul_sqrt_variance_add_le hα.le hX hY

/-- Point-mass collapse: on a space with measurable singletons, every generalized measure of
deviation with respect to `Measure.dirac ω₀` vanishes identically on its domain `V`. -/
theorem eq_zero_of_isGeneralizedDeviation_dirac [MeasurableSingletonClass Ω] {ω₀ : Ω}
    {V : Set (Ω → ℝ)} {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation (Measure.dirac ω₀) V D)
    {X : Ω → ℝ} (hX : X ∈ V) :
    D X = 0 :=
  hD.eq_zero_of_ae_const hX (ae_eq_dirac X)

/-- Point-mass collapse without `[MeasurableSingletonClass Ω]`: every generalized measure of
deviation with respect to `Measure.dirac ω₀` vanishes on every `AEMeasurable` function in `V`. -/
theorem eq_zero_of_isGeneralizedDeviation_dirac_of_aemeasurable {ω₀ : Ω} {V : Set (Ω → ℝ)}
    {D : (Ω → ℝ) → ℝ} (hD : IsGeneralizedDeviation (Measure.dirac ω₀) V D) {X : Ω → ℝ}
    (hX : X ∈ V) (hXm : AEMeasurable X (Measure.dirac ω₀)) :
    D X = 0 :=
  hD.eq_zero_of_ae_const hX (PaperLib.ProbabilityTheory.ae_eq_dirac_of_aemeasurable hXm)

end GeneralizedDeviation

/-! ### 5. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma uniformBoolMeasure_def :
    uniformBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  rw [uniformBoolMeasure]

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_def, add_apply, smul_apply, smul_apply]
    simp [ENNReal.inv_two_add_inv_two]

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [uniformBoolMeasure_def, integral_add_measure hf1 hf2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

example :
    ∃ (d : Measure Bool → Measure Bool → ℝ≥0∞) (X : Bool → ℝ),
      d uniformBoolMeasure uniformBoolMeasure = 0 ∧
      (∀ Q, IsProbabilityMeasure Q → (d Q uniformBoolMeasure = 0 ↔ Q = uniformBoolMeasure)) ∧
      ambiguityCost d uniformBoolMeasure X 0 = 0 ∧
      ambiguityCost d uniformBoolMeasure X 1 = 1 / 2 ∧
      0 < ambiguityCost d uniformBoolMeasure X 1 := by
  classical
  have := isProbabilityMeasure_uniformBoolMeasure
  let d : Measure Bool → Measure Bool → ℝ≥0∞ :=
    fun Q P ↦ if Q = P then 0 else 1
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hd_iff :
      ∀ Q, IsProbabilityMeasure Q → (d Q uniformBoolMeasure = 0 ↔ Q = uniformBoolMeasure) := by
    intro Q _
    simp [d]
  have hd0 : d uniformBoolMeasure uniformBoolMeasure = 0 := by simp [d]
  have hcost0 : ambiguityCost d uniformBoolMeasure X 0 = 0 :=
    ambiguityCost_zero hd_iff X
  have hX_int : ∫ b, X b ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_uniformBoolMeasure]
    simp [X]
  have hV1 : worstCaseExpectation d uniformBoolMeasure X 1 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [worstCaseExpectation_def]
      refine csSup_le ((divergenceAmbiguityBall_nonempty hd0 zero_le_one).image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hQp : IsProbabilityMeasure Q := hQ.1
      have hXle : ∀ b : Bool, X b ≤ 1 := fun b ↦ by cases b <;> simp [X]
      have hQint : Integrable X Q :=
        integrable_of_measurable_of_bdd (measurable_of_countable X)
          ⟨1, fun b ↦ by cases b <;> simp [X]⟩
      have hle := integral_mono hQint (integrable_const (1 : ℝ)) hXle
      simpa only [integral_const, probReal_univ, one_smul] using hle
    · rw [worstCaseExpectation_def]
      have hdir_mem : Measure.dirac true ∈ divergenceAmbiguityBall d uniformBoolMeasure 1 := by
        refine ⟨inferInstance, zero_le_one, ?_⟩
        by_cases heq : Measure.dirac true = uniformBoolMeasure
        · simp [d, heq]
        · simp [d, heq]
      have hbdd : BddAbove ((fun Q : Measure Bool ↦ ∫ b, X b ∂Q) ''
          divergenceAmbiguityBall d uniformBoolMeasure 1) :=
        bddAbove_image_divergenceAmbiguityBall_of_bdd d uniformBoolMeasure
          ⟨1, fun b ↦ by cases b <;> simp [X]⟩ 1
      have hle := le_csSup hbdd ⟨Measure.dirac true, hdir_mem, rfl⟩
      simpa only [integral_dirac, X, ite_true] using hle
  have hcost1 : ambiguityCost d uniformBoolMeasure X 1 = 1 / 2 := by
    rw [ambiguityCost_def, hV1, hX_int]
    norm_num
  exact ⟨d, X, hd0, hd_iff, hcost0, hcost1, by linarith⟩

example (d : Measure Bool → Measure Bool → ℝ≥0∞) :
    divergenceAmbiguityBall d uniformBoolMeasure (-1) = ∅ :=
  divergenceAmbiguityBall_eq_empty_of_neg d uniformBoolMeasure (by norm_num)

example :
    IsGeneralizedDeviation uniformBoolMeasure {X | MemLp X 2 uniformBoolMeasure}
      (fun X ↦ √(variance X uniformBoolMeasure)) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  simpa using isGeneralizedDeviation_mul_sqrt_variance (P := uniformBoolMeasure) zero_lt_one

private lemma sqrt_variance_uniformBoolMeasure_indicator :
    √(variance (fun b : Bool ↦ if b then (1 : ℝ) else 0) uniformBoolMeasure) = 1 / 2 := by
  have := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmean : ∫ b, X b ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_uniformBoolMeasure]
    simp [X]
  have hvar : variance X uniformBoolMeasure = (1 / 2 : ℝ) ^ 2 := by
    rw [variance_eq_integral (measurable_of_countable X).aemeasurable, hmean,
      integral_uniformBoolMeasure]
    simp [X]
    norm_num
  rw [hvar, Real.sqrt_sq (by norm_num)]

example :
    ¬ IsGeneralizedDeviation uniformBoolMeasure {X | MemLp X 2 uniformBoolMeasure}
        (fun X ↦ (∫ b, X b ∂uniformBoolMeasure) + √(variance X uniformBoolMeasure)) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  intro hD
  have hshift := hD.map_add_const (X := fun _ : Bool ↦ (0 : ℝ)) (memLp_const (0 : ℝ)) 1
  have hvar0 : variance (fun _ : Bool ↦ (0 : ℝ)) uniformBoolMeasure = 0 := variance_zero _
  have hvar1 : variance (fun _ : Bool ↦ (1 : ℝ)) uniformBoolMeasure = 0 :=
    (PaperLib.ProbabilityTheory.variance_eq_zero_iff_ae_eq_const (memLp_const 1)).2
      ⟨1, EventuallyEq.rfl⟩
  have hint0 : ∫ _ : Bool, (0 : ℝ) ∂uniformBoolMeasure = 0 := integral_zero _ _
  have hint1 : ∫ _ : Bool, (1 : ℝ) ∂uniformBoolMeasure = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  simp only [zero_add] at hshift
  rw [hint1, hvar1, hint0, hvar0, Real.sqrt_zero, add_zero, add_zero] at hshift
  exact one_ne_zero hshift

example :
    ¬ IsGeneralizedDeviation uniformBoolMeasure {X | MemLp X 2 uniformBoolMeasure}
        (fun _ : Bool → ℝ ↦ (0 : ℝ)) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  intro hD
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_mem : MemLp X 2 uniformBoolMeasure :=
    memLp_of_bounded (a := 0) (b := 1)
      (Eventually.of_forall fun b ↦ by cases b <;> simp [X])
      (measurable_of_countable X).aestronglyMeasurable 2
  obtain ⟨c, hc⟩ := (hD.eq_zero_iff hX_mem).1 rfl
  have hvar_eq : variance X uniformBoolMeasure =
      variance (fun _ : Bool ↦ c) uniformBoolMeasure := variance_congr hc
  have hvar_pos : 0 < variance X uniformBoolMeasure := by
    have h1 : √(variance X uniformBoolMeasure) = 1 / 2 :=
      sqrt_variance_uniformBoolMeasure_indicator
    have h2 : variance X uniformBoolMeasure = (1 / 2) ^ 2 := by
      rw [← h1, Real.sq_sqrt (variance_nonneg X uniformBoolMeasure)]
    linarith
  have hvar_zero : variance (fun _ : Bool ↦ c) uniformBoolMeasure = 0 :=
    (PaperLib.ProbabilityTheory.variance_eq_zero_iff_ae_eq_const (memLp_const c)).2
      ⟨c, EventuallyEq.rfl⟩
  rw [hvar_eq, hvar_zero] at hvar_pos
  exact lt_irrefl 0 hvar_pos

end Witnesses

end PaperLib.Optimization.Stochastic.DivergenceDRO
