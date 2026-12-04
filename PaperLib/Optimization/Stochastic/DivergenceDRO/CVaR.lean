/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Stochastic.DivergenceDRO.Ambiguity
public import PaperLib.Probability.Decision.RiskMeasure

/-!
# Bounded Likelihood-Ratio CVaR Ambiguity Balls, Mixture Duality, and Generalized Deviations

Measure-theoretic primal–dual equivalence between bounded likelihood-ratio interval ambiguity
balls and mean–$\mathrm{CVaR}$ mixtures on arbitrary probability spaces, together with the
generalized-deviation characterization of $\mathrm{CVaR}_{P, \alpha} - \mathbb{E}_P$:

1. **Likelihood-ratio interval ambiguity balls**:
   `PaperLib.Optimization.cvarAmbiguityBall`, the extended-nonnegative indicator discrepancy
   `PaperLib.Optimization.cvarIntervalDiv` bridging directly to
   `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall`,
   `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation`, and
   `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost`, with self-membership,
   singleton collapse at $\varepsilon = 0$ and $\alpha = 0$, and monotonicity in the ambiguity
   budget $\varepsilon$.
2. **Exact mean–$\mathrm{CVaR}$ mixture duality and explicit tail-tilted attainment**:
   transfer of $L^1(P)$ integrability to every measure in the ball, the primal upper bound
   $\mathbb{E}_Q[X] \le (1 - \varepsilon)\mathbb{E}_P[X] +
   \varepsilon\,\mathrm{CVaR}_{P, \alpha}(X)$,
   an explicit tail-tilted attaining probability measure constructed from the quantile level
   $t = \mathrm{VaR}_{P, \alpha}(X)$, exact formulas for
   `PaperLib.Optimization.cvarWorstCaseExpectation` and `PaperLib.Optimization.cvarAmbiguityCost`,
   and exact linear small-budget sensitivity as $\varepsilon \to 0^+$.
3. **Generalized-deviation characterization of $\mathrm{CVaR}_{P, \alpha} - \mathbb{E}_P$**:
   `PaperLib.Optimization.cvarDeviation` satisfies nonnegativity, subadditivity, positive
   homogeneity, constant-shift invariance, and the Rockafellar–Uryasev tail-excess decomposition
   showing that `cvarDeviation P α X = 0` iff $X$ is $P$-almost surely constant for
   $\alpha \in (0, 1)$, yielding
   `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation` on $L^1(P)$.
4. **Non-vacuity and sharpness witnesses on `Bool`**:
   exact computation for the symmetric Bernoulli distribution on `Bool`, strict positivity of the
   ambiguity cost and deviation at $\alpha = 1/2$, and failure of
   `PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation` at $\alpha = 0$.

## Main declarations

- `PaperLib.Optimization.cvarAmbiguityBall`, `PaperLib.Optimization.cvarAmbiguityBall_def`,
  `PaperLib.Optimization.mem_cvarAmbiguityBall_iff`, `PaperLib.Optimization.cvarIntervalDiv`,
  `PaperLib.Optimization.cvarIntervalDiv_def`, `PaperLib.Optimization.cvarIntervalDiv_eq_zero_iff`,
  `PaperLib.Optimization.cvarIntervalDiv_eq_top_iff`, `PaperLib.Optimization.cvarIntervalDiv_self`,
  `PaperLib.Optimization.divergenceAmbiguityBall_cvarIntervalDiv`,
  `PaperLib.Optimization.cvarWorstCaseExpectation`,
  `PaperLib.Optimization.cvarWorstCaseExpectation_def`,
  `PaperLib.Optimization.worstCaseExpectation_cvarIntervalDiv`,
  `PaperLib.Optimization.cvarAmbiguityCost`, `PaperLib.Optimization.cvarAmbiguityCost_def`,
  `PaperLib.Optimization.ambiguityCost_cvarIntervalDiv`.
- `PaperLib.Optimization.mem_cvarAmbiguityBall_self`,
  `PaperLib.Optimization.cvarAmbiguityBall_nonempty`,
  `PaperLib.Optimization.cvarAmbiguityBall_zero_right`,
  `PaperLib.Optimization.cvarAmbiguityBall_zero_left`,
  `PaperLib.Optimization.cvarAmbiguityBall_mono_budget`.
- `PaperLib.Optimization.integrable_of_mem_cvarAmbiguityBall`,
  `PaperLib.Optimization.rvExpectedShortfall_zero_eq_integral`,
  `PaperLib.Optimization.integral_le_mean_cvar_of_mem_cvarAmbiguityBall`,
  `PaperLib.Optimization.exists_max_cvarAmbiguityBall`,
  `PaperLib.Optimization.isGreatest_image_cvarAmbiguityBall`,
  `PaperLib.Optimization.bddAbove_image_cvarAmbiguityBall`,
  `PaperLib.Optimization.cvarWorstCaseExpectation_eq`,
  `PaperLib.Optimization.cvarAmbiguityCost_eq`,
  `PaperLib.Optimization.tendsto_cvarAmbiguityCost_div_nhdsGT_zero`.
- `PaperLib.Optimization.cvarDeviation`, `PaperLib.Optimization.cvarDeviation_def`,
  `PaperLib.Optimization.cvarDeviation_apply`, `PaperLib.Optimization.cvarDeviation_congr_ae`,
  `PaperLib.Optimization.cvarDeviation_zero_left`, `PaperLib.Optimization.cvarDeviation_nonneg`,
  `PaperLib.Optimization.cvarDeviation_add_le`,
  `PaperLib.Optimization.cvarDeviation_smul_of_nonneg`,
  `PaperLib.Optimization.cvarDeviation_add_const`,
  `PaperLib.Optimization.cvarDeviation_eq_tail_excess_sum`,
  `PaperLib.Optimization.cvarDeviation_eq_zero_iff_ae_eq_const`,
  `PaperLib.Optimization.isGeneralizedDeviation_cvarDeviation`.
- `PaperLib.Optimization.isGeneralizedDeviation_cvarDeviation_half_bool`,
  `PaperLib.Optimization.cvarDeviation_uniformBoolMeasure_indicator`,
  `PaperLib.Optimization.cvarWorstCaseExpectation_uniformBoolMeasure_indicator`,
  `PaperLib.Optimization.cvarAmbiguityCost_uniformBoolMeasure_indicator`,
  `PaperLib.Optimization.not_isGeneralizedDeviation_cvarDeviation_zero_bool`.

## References

- A. Ben-Tal, D. den Hertog, A. M. B. De Waegenaere, B. Melenberg, and G. Rennen,
  *Robust Solutions of Optimization Problems Affected by Uncertain Probabilities*,
  Management Science (2012), doi:10.1287/mnsc.1120.1641.
- J. C. Duchi and H. Namkoong, *Learning models with uniform performance via distributionally
  robust optimization*, The Annals of Statistics (2021), doi:10.1214/20-aos2004.
- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*,
  SIAM (2009), doi:10.1137/1.9780898718751.
- S. Zhu and M. Fukushima, *Worst-Case Conditional Value-at-Risk with Application to Robust
  Portfolio Management*, Operations Research (2009), doi:10.1287/opre.1080.0684.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.Optimization

open PaperLib.Optimization.Stochastic.DivergenceDRO

/-! ### 1. Likelihood-ratio interval CVaR ambiguity balls -/

section CVaRBallDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bounded likelihood-ratio $\mathrm{CVaR}$ ambiguity ball around `P` at confidence level
`α` and mixture budget `ε`: probability measures `Q ≪ P` whose Radon–Nikodym derivative
`dQ/dP` lies `P`-almost everywhere in `[1 - ε, (1 - (1 - ε) * α) / (1 - α)]`. -/
def cvarAmbiguityBall (P : Measure Ω) (α ε : ℝ) : Set (Measure Ω) :=
  {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
    ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
      (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α)}

/-- Definitional unfolding of `PaperLib.Optimization.cvarAmbiguityBall`. -/
theorem cvarAmbiguityBall_def (P : Measure Ω) (α ε : ℝ) :
    cvarAmbiguityBall P α ε =
      {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
        ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
          (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α)} := by
  rw [cvarAmbiguityBall]

/-- Membership characterization for `PaperLib.Optimization.cvarAmbiguityBall`. -/
@[grind =]
theorem mem_cvarAmbiguityBall_iff {P Q : Measure Ω} {α ε : ℝ} :
    Q ∈ cvarAmbiguityBall P α ε ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧
        ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
          (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α) := by
  rw [cvarAmbiguityBall_def]
  exact Iff.rfl

/-- Extended-nonnegative indicator discrepancy for the $\mathrm{CVaR}$ likelihood-ratio interval
`[1 - ε, (1 - (1 - ε) * α) / (1 - α)]`: equal to `0` if `Q ≪ P` and `dQ/dP` lies `P`-almost
everywhere in that interval, and `⊤` otherwise. -/
def cvarIntervalDiv (α ε : ℝ) (Q P : Measure Ω) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (Q ≪ P ∧ ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
      (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α))
    (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `PaperLib.Optimization.cvarIntervalDiv`. -/
theorem cvarIntervalDiv_def (α ε : ℝ) (Q P : Measure Ω) :
    cvarIntervalDiv α ε Q P =
      @ite ℝ≥0∞
        (Q ≪ P ∧ ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
          (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α))
        (Classical.propDecidable _) 0 ⊤ := by
  rw [cvarIntervalDiv]

/-- Zero-value characterization of `PaperLib.Optimization.cvarIntervalDiv`. -/
@[grind =]
theorem cvarIntervalDiv_eq_zero_iff {α ε : ℝ} {Q P : Measure Ω} :
    cvarIntervalDiv α ε Q P = 0 ↔
      Q ≪ P ∧ ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
        (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α) := by
  rw [cvarIntervalDiv_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false ENNReal.top_ne_zero h

/-- Top-value characterization of `PaperLib.Optimization.cvarIntervalDiv`. -/
theorem cvarIntervalDiv_eq_top_iff {α ε : ℝ} {Q P : Measure Ω} :
    cvarIntervalDiv α ε Q P = ⊤ ↔
      ¬ (Q ≪ P ∧ ∀ᵐ ω ∂P, 1 - ε ≤ (Q.rnDeriv P ω).toReal ∧
        (Q.rnDeriv P ω).toReal ≤ (1 - (1 - ε) * α) / (1 - α)) := by
  rw [cvarIntervalDiv_def]
  split_ifs with h
  · exact iff_of_false ENNReal.zero_ne_top (not_not.mpr h)
  · exact iff_of_true rfl h

/-- On a `σ`-finite measure `P`, `PaperLib.Optimization.cvarIntervalDiv α ε P P` vanishes for
`α ∈ [0, 1)` and `ε ∈ [0, 1]`. -/
theorem cvarIntervalDiv_self {P : Measure Ω} [SigmaFinite P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) :
    cvarIntervalDiv α ε P P = 0 := by
  rw [cvarIntervalDiv_eq_zero_iff]
  refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hupper : 1 ≤ (1 - (1 - ε) * α) / (1 - α) := by
    rw [le_div_iff₀ h1α]
    have hmul : 0 ≤ ε * α := mul_nonneg hε.1 hα.1
    linarith
  filter_upwards [P.rnDeriv_self] with ω hω
  rw [hω, ENNReal.toReal_one]
  exact ⟨by linarith [hε.1], hupper⟩

/-- `PaperLib.Optimization.Stochastic.DivergenceDRO.divergenceAmbiguityBall` with discrepancy
`PaperLib.Optimization.cvarIntervalDiv α ε` and any nonnegative budget `0 ≤ δ` equals
`PaperLib.Optimization.cvarAmbiguityBall P α ε`. -/
theorem divergenceAmbiguityBall_cvarIntervalDiv (P : Measure Ω) (α ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    divergenceAmbiguityBall (cvarIntervalDiv α ε) P δ = cvarAmbiguityBall P α ε := by
  ext Q
  rw [mem_divergenceAmbiguityBall_iff, mem_cvarAmbiguityBall_iff, ← cvarIntervalDiv_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h0 ↦ ⟨hδ, h0.symm ▸ zero_le⟩⟩
  rintro ⟨_, hle⟩
  by_contra hne
  have htop : cvarIntervalDiv α ε Q P = ⊤ := by
    rw [cvarIntervalDiv_eq_top_iff]
    rwa [← cvarIntervalDiv_eq_zero_iff]
  rw [htop] at hle
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hle

/-- Worst-case expectation of `X : Ω → ℝ` over `PaperLib.Optimization.cvarAmbiguityBall P α ε`. -/
def cvarWorstCaseExpectation (P : Measure Ω) (α ε : ℝ) (X : Ω → ℝ) : ℝ :=
  sSup ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' cvarAmbiguityBall P α ε)

/-- Definitional unfolding of `PaperLib.Optimization.cvarWorstCaseExpectation`. -/
theorem cvarWorstCaseExpectation_def (P : Measure Ω) (α ε : ℝ) (X : Ω → ℝ) :
    cvarWorstCaseExpectation P α ε X =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' cvarAmbiguityBall P α ε) := by
  rw [cvarWorstCaseExpectation]

/-- `PaperLib.Optimization.Stochastic.DivergenceDRO.worstCaseExpectation` for
`PaperLib.Optimization.cvarIntervalDiv α ε` and any nonnegative budget `0 ≤ δ` coincides with
`PaperLib.Optimization.cvarWorstCaseExpectation`. -/
theorem worstCaseExpectation_cvarIntervalDiv (P : Measure Ω) (α ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Ω → ℝ) :
    worstCaseExpectation (cvarIntervalDiv α ε) P X δ = cvarWorstCaseExpectation P α ε X := by
  rw [worstCaseExpectation_def, cvarWorstCaseExpectation_def,
    divergenceAmbiguityBall_cvarIntervalDiv P α ε hδ]

/-- Ambiguity cost of `X : Ω → ℝ` over `PaperLib.Optimization.cvarAmbiguityBall P α ε`, defined as
`cvarWorstCaseExpectation P α ε X - ∫ ω, X ω ∂P`. -/
def cvarAmbiguityCost (P : Measure Ω) (α ε : ℝ) (X : Ω → ℝ) : ℝ :=
  cvarWorstCaseExpectation P α ε X - ∫ ω, X ω ∂P

/-- Definitional unfolding of `PaperLib.Optimization.cvarAmbiguityCost`. -/
theorem cvarAmbiguityCost_def (P : Measure Ω) (α ε : ℝ) (X : Ω → ℝ) :
    cvarAmbiguityCost P α ε X = cvarWorstCaseExpectation P α ε X - ∫ ω, X ω ∂P := by
  rw [cvarAmbiguityCost]

/-- `PaperLib.Optimization.Stochastic.DivergenceDRO.ambiguityCost` for
`PaperLib.Optimization.cvarIntervalDiv α ε` and any nonnegative budget `0 ≤ δ` coincides with
`PaperLib.Optimization.cvarAmbiguityCost`. -/
theorem ambiguityCost_cvarIntervalDiv (P : Measure Ω) (α ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Ω → ℝ) :
    ambiguityCost (cvarIntervalDiv α ε) P X δ = cvarAmbiguityCost P α ε X := by
  rw [ambiguityCost_def, cvarAmbiguityCost_def, worstCaseExpectation_cvarIntervalDiv P α ε hδ]

/-- Any probability measure `P` belongs to `PaperLib.Optimization.cvarAmbiguityBall P α ε` for
`α ∈ [0, 1)` and `ε ∈ [0, 1]`. -/
theorem mem_cvarAmbiguityBall_self {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) :
    P ∈ cvarAmbiguityBall P α ε := by
  rw [mem_cvarAmbiguityBall_iff, ← cvarIntervalDiv_eq_zero_iff]
  exact ⟨inferInstance, cvarIntervalDiv_self hα hε⟩

/-- `PaperLib.Optimization.cvarAmbiguityBall P α ε` is nonempty when `P` is a probability measure,
`α ∈ [0, 1)`, and `ε ∈ [0, 1]`. -/
theorem cvarAmbiguityBall_nonempty {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) :
    (cvarAmbiguityBall P α ε).Nonempty :=
  ⟨P, mem_cvarAmbiguityBall_self hα hε⟩

private lemma eq_of_rnDeriv_toReal_ae_eq_one {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (h1 : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = 1) :
    Q = P := by
  refine (Measure.rnDeriv_eq_one_iff_eq hQP).mp ?_
  filter_upwards [h1, Q.rnDeriv_lt_top P] with ω hω htop
  rw [Pi.one_apply, ← ENNReal.ofReal_one, ← hω, ENNReal.ofReal_toReal htop.ne]

/-- At zero budget `ε = 0`, `PaperLib.Optimization.cvarAmbiguityBall P α 0` collapses to `{P}` for
every `α ∈ [0, 1)`. -/
theorem cvarAmbiguityBall_zero_right (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ico 0 1) :
    cvarAmbiguityBall P α 0 = {P} := by
  ext Q
  rw [mem_cvarAmbiguityBall_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hQp, hQP, hbd⟩
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
    have hupper : (1 - 1 * α) / (1 - α) = 1 := by
      field_simp [h1α]
    have h1 : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = 1 := by
      filter_upwards [hbd] with ω hω
      rw [sub_zero, hupper] at hω
      exact le_antisymm hω.2 hω.1
    exact eq_of_rnDeriv_toReal_ae_eq_one hQP h1
  · rintro rfl
    exact (mem_cvarAmbiguityBall_iff).mp (mem_cvarAmbiguityBall_self hα ⟨le_rfl, zero_le_one⟩)

/-- At confidence level `α = 0`, `PaperLib.Optimization.cvarAmbiguityBall P 0 ε`
collapses to `{P}` for every `ε ∈ [0, 1]`. -/
theorem cvarAmbiguityBall_zero_left (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 1) :
    cvarAmbiguityBall P 0 ε = {P} := by
  ext Q
  rw [mem_cvarAmbiguityBall_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hQp, hQP, hbd⟩
    have hle1 : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ 1 := by
      filter_upwards [hbd] with ω hω
      simpa using hω.2
    have hf_nn : 0 ≤ᵐ[P] fun ω ↦ 1 - (Q.rnDeriv P ω).toReal :=
      hle1.mono fun _ hω ↦ sub_nonneg.mpr hω
    have hf_int : Integrable (fun ω ↦ 1 - (Q.rnDeriv P ω).toReal) P :=
      (integrable_const 1).sub Measure.integrable_toReal_rnDeriv
    have hf_eq0 : ∫ ω, (1 - (Q.rnDeriv P ω).toReal) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) Measure.integrable_toReal_rnDeriv,
        integral_const, probReal_univ, one_smul, Measure.integral_toReal_rnDeriv hQP,
        probReal_univ, sub_self]
    have h1 : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = 1 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hf_eq0] with ω hω
      exact (sub_eq_zero.mp hω).symm
    exact eq_of_rnDeriv_toReal_ae_eq_one hQP h1
  · rintro rfl
    exact (mem_cvarAmbiguityBall_iff).mp
      (mem_cvarAmbiguityBall_self ⟨le_rfl, zero_lt_one⟩ hε)

/-- Enlarging the budget `ε₁ ≤ ε₂` enlarges `PaperLib.Optimization.cvarAmbiguityBall P α` for any
`α ∈ [0, 1)`. -/
theorem cvarAmbiguityBall_mono_budget (P : Measure Ω) {α ε₁ ε₂ : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hε : ε₁ ≤ ε₂) :
    cvarAmbiguityBall P α ε₁ ⊆ cvarAmbiguityBall P α ε₂ := by
  intro Q hQ
  rw [mem_cvarAmbiguityBall_iff] at hQ ⊢
  refine ⟨hQ.1, hQ.2.1, ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hup : (1 - (1 - ε₁) * α) / (1 - α) ≤ (1 - (1 - ε₂) * α) / (1 - α) := by
    refine div_le_div_of_nonneg_right ?_ h1α.le
    have hmul : (1 - ε₂) * α ≤ (1 - ε₁) * α := mul_le_mul_of_nonneg_right (by linarith) hα.1
    linarith
  filter_upwards [hQ.2.2] with ω hω
  exact ⟨(by linarith : 1 - ε₂ ≤ 1 - ε₁).trans hω.1, hω.2.trans hup⟩

end CVaRBallDefs

/-! ### 2. Exact mean–CVaR mixture duality and explicit tail-tilted attainment -/

section CVaRDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every `P`-integrable function is `Q`-integrable for every `Q ∈ cvarAmbiguityBall P α ε`
when `P` is `σ`-finite. -/
theorem integrable_of_mem_cvarAmbiguityBall {P Q : Measure Ω} [SigmaFinite P] {α ε : ℝ}
    {X : Ω → ℝ} (hQ : Q ∈ cvarAmbiguityBall P α ε) (hX : Integrable X P) :
    Integrable X Q := by
  obtain ⟨hQp, hQP, hbd⟩ := mem_cvarAmbiguityBall_iff.mp hQ
  rw [← integrable_toReal_rnDeriv_mul_iff hQP]
  refine hX.bdd_mul (c := (1 - (1 - ε) * α) / (1 - α))
    (Measure.measurable_rnDeriv Q P).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hω.2

/-- At confidence level `α = 0`, `ProbabilityTheory.rvExpectedShortfall P 0 X` equals the
expectation `∫ ω, X ω ∂P` for any `P`-almost-everywhere measurable `X`. -/
theorem rvExpectedShortfall_zero_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    ProbabilityTheory.rvExpectedShortfall P 0 X = ∫ ω, X ω ∂P := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [rvExpectedShortfall_apply, expectedShortfall_zero]
  exact integral_map hX aestronglyMeasurable_id

private lemma rvExpectedShortfall_eq_excess_loss_at_vaR {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    ProbabilityTheory.rvExpectedShortfall P α X =
      ProbabilityTheory.rvValueAtRisk P α X +
        (1 - α)⁻¹ * ∫ ω, max (X ω - ProbabilityTheory.rvValueAtRisk P α X) 0 ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hru := rockafellarUryasevObj_valueAtRisk hmap_int hα
  rw [rockafellarUryasevObj_apply, ← rvValueAtRisk_apply, ← rvExpectedShortfall_apply] at hru
  rw [← hru, integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Upper bound of the mean–$\mathrm{CVaR}$ mixture duality: for every probability measure
`Q ∈ cvarAmbiguityBall P α ε` (`α ∈ [0, 1)`, `ε ∈ [0, 1]`) and `X ∈ L¹(P)`,
`∫ ω, X ω ∂Q ≤ (1 - ε) * ∫ ω, X ω ∂P + ε * rvExpectedShortfall P α X`. -/
theorem integral_le_mean_cvar_of_mem_cvarAmbiguityBall {P Q : Measure Ω}
    [IsProbabilityMeasure P] {α ε : ℝ} (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1)
    (hQ : Q ∈ cvarAmbiguityBall P α ε) {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, X ω ∂Q ≤
      (1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X := by
  rcases hε.1.eq_or_lt with rfl | hε_pos
  · rw [cvarAmbiguityBall_zero_right P hα, Set.mem_singleton_iff] at hQ
    rw [hQ]
    ring_nf
    exact le_rfl
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · rw [cvarAmbiguityBall_zero_left P hε, Set.mem_singleton_iff] at hQ
    rw [hQ, rvExpectedShortfall_zero_eq_integral hX.aemeasurable]
    ring_nf
    exact le_rfl
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα.2⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  obtain ⟨hQp, hQP, hbd⟩ := mem_cvarAmbiguityBall_iff.mp hQ
  let Z : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal
  let W : Ω → ℝ := fun ω ↦ ε⁻¹ * (Z ω - (1 - ε))
  let t : ℝ := ProbabilityTheory.rvValueAtRisk P α X
  have hZ_int : Integrable Z P := Measure.integrable_toReal_rnDeriv
  have hZ_meas : AEStronglyMeasurable Z P :=
    (Measure.measurable_rnDeriv Q P).ennreal_toReal.aestronglyMeasurable
  have hZ_int_eq : ∫ ω, Z ω ∂P = 1 := by
    rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hW_bd : ∀ᵐ ω ∂P, 0 ≤ W ω ∧ W ω ≤ (1 - α)⁻¹ := by
    filter_upwards [hbd] with ω hω
    refine ⟨mul_nonneg (inv_nonneg.mpr hε_pos.le) (sub_nonneg.mpr hω.1), ?_⟩
    have hdiff : (1 - (1 - ε) * α) / (1 - α) - (1 - ε) = ε / (1 - α) := by
      field_simp [h1α.ne']
      ring
    have hsub : Z ω - (1 - ε) ≤ ε / (1 - α) := hdiff ▸ sub_le_sub_right hω.2 (1 - ε)
    calc
      W ω = ε⁻¹ * (Z ω - (1 - ε)) := rfl
      _ ≤ ε⁻¹ * (ε / (1 - α)) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hε_pos.le)
      _ = (1 - α)⁻¹ := by field_simp [hε_pos.ne', h1α.ne']
  have hW_meas : AEStronglyMeasurable W P :=
    (hZ_meas.sub aestronglyMeasurable_const).const_mul ε⁻¹
  have hW_int : Integrable W P := (hZ_int.sub (integrable_const (1 - ε))).const_mul ε⁻¹
  have hW_int_eq : ∫ ω, W ω ∂P = 1 := by
    rw [integral_const_mul, integral_sub hZ_int (integrable_const _), hZ_int_eq,
      integral_const, probReal_univ, one_smul]
    field_simp [hε_pos.ne']
    ring
  have hW_norm_bd : ∀ᵐ ω ∂P, ‖W ω‖ ≤ (1 - α)⁻¹ :=
    hW_bd.mono fun _ hω ↦ (Real.norm_of_nonneg hω.1).symm ▸ hω.2
  have hWX_int : Integrable (fun ω ↦ W ω * X ω) P := hX.bdd_mul hW_meas hW_norm_bd
  have hWt_int : Integrable (fun ω ↦ W ω * (X ω - t)) P :=
    (hX.sub (integrable_const t)).bdd_mul hW_meas hW_norm_bd
  have hpos_int : Integrable (fun ω ↦ (1 - α)⁻¹ * max (X ω - t) 0) P :=
    (hX.sub (integrable_const t)).pos_part.const_mul (1 - α)⁻¹
  have hpt : ∀ᵐ ω ∂P, W ω * (X ω - t) ≤ (1 - α)⁻¹ * max (X ω - t) 0 := by
    filter_upwards [hW_bd] with ω hω
    rcases le_or_gt (X ω - t) 0 with hle | hlt
    · exact (mul_nonpos_of_nonneg_of_nonpos hω.1 hle).trans
        (mul_nonneg (inv_nonneg.mpr h1α.le) (le_max_right _ _))
    · rw [max_eq_left hlt.le]
      exact mul_le_mul_of_nonneg_right hω.2 hlt.le
  have hWX_le : ∫ ω, W ω * X ω ∂P ≤ ProbabilityTheory.rvExpectedShortfall P α X := by
    have hsplit : (fun ω ↦ W ω * X ω) = fun ω ↦ W ω * t + W ω * (X ω - t) := by
      ext ω; ring
    have hWt_const_int : Integrable (fun ω ↦ W ω * t) P := hW_int.mul_const t
    rw [hsplit, integral_add hWt_const_int hWt_int, integral_mul_const, hW_int_eq, one_mul]
    calc
      t + ∫ ω, W ω * (X ω - t) ∂P ≤ t + ∫ ω, (1 - α)⁻¹ * max (X ω - t) 0 ∂P :=
        add_le_add_right (integral_mono_ae hWt_int hpos_int hpt) t
      _ = ProbabilityTheory.rvExpectedShortfall P α X := by
        rw [integral_const_mul, ← rvExpectedShortfall_eq_excess_loss_at_vaR hα_Ioo hX]
  have hQ_eq : ∫ ω, X ω ∂Q = (1 - ε) * (∫ ω, X ω ∂P) + ε * ∫ ω, W ω * X ω ∂P := by
    have hZX : (fun ω ↦ Z ω * X ω) = fun ω ↦ (1 - ε) * X ω + ε * (W ω * X ω) := by
      ext ω
      simp only [W]
      field_simp [hε_pos.ne']
      ring
    rw [← integral_toReal_rnDeriv_mul hQP]
    change ∫ ω, Z ω * X ω ∂P = _
    rw [hZX, integral_add (hX.const_mul (1 - ε)) (hWX_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  rw [hQ_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hWX_le hε_pos.le) _

private lemma exists_max_cvarAmbiguityBall_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hα : α ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    ∃ Q ∈ cvarAmbiguityBall P α ε,
      ∫ ω, X ω ∂Q =
        (1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let Xm : Ω → ℝ := hX.1.mk X
  have hXm_meas : Measurable Xm := hX.1.measurable_mk
  have hX_ae : X =ᵐ[P] Xm := hX.1.ae_eq_mk
  have hXm_int : Integrable Xm P := hX.congr hX_ae
  let μ : Measure ℝ := P.map Xm
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXm_meas.aemeasurable).mpr ‹_›
  let t : ℝ := ProbabilityTheory.valueAtRisk μ α
  let S_gt : Set Ω := {ω | t < Xm ω}
  let S_eq : Set Ω := {ω | Xm ω = t}
  have hS_gt_meas : MeasurableSet S_gt := measurableSet_lt measurable_const hXm_meas
  have hS_eq_meas : MeasurableSet S_eq := hXm_meas (measurableSet_singleton t)
  let p_gt : ℝ := P.real S_gt
  let p_eq : ℝ := P.real S_eq
  have hp_gt_eq : p_gt = 1 - ProbabilityTheory.cdf μ t := by
    have hpre : S_gt = Xm ⁻¹' Set.Ioi t := rfl
    rw [show p_gt = P.real (Xm ⁻¹' Set.Ioi t) from congrArg P.real hpre,
      ← map_measureReal_apply hXm_meas measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf μ t]
  have hp_gt_le : p_gt ≤ 1 - α := by
    rw [hp_gt_eq]
    have hcdf : α ≤ ProbabilityTheory.cdf μ t := by
      rw [show t = μ.quantile α from valueAtRisk_apply μ α]
      exact Measure.le_cdf_quantile μ hα.2
    linarith
  have hp_sum_ge : 1 - α ≤ p_gt + p_eq := by
    have hdisj : Disjoint S_gt S_eq :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ (Set.mem_ofPred_eq.mp h1).ne' (Set.mem_ofPred_eq.mp h2)
    have hunion : S_gt ∪ S_eq = Xm ⁻¹' Set.Ici t := by
      ext ω
      simp only [S_gt, S_eq, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici,
        le_iff_lt_or_eq]
      exact or_congr_right eq_comm
    have hsum : p_gt + p_eq = 1 - μ.real (Set.Iio t) := by
      change P.real S_gt + P.real S_eq = _
      rw [← measureReal_union hdisj hS_eq_meas, hunion,
        ← map_measureReal_apply hXm_meas measurableSet_Ici,
        ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have hIio : μ.real (Set.Iio t) ≤ α := by
      rw [show t = μ.quantile α from valueAtRisk_apply μ α]
      exact Measure.measureReal_Iio_quantile_le μ hα.1
    linarith
  let c_eq : ℝ := if p_eq = 0 then 0 else (1 - α - p_gt) / ((1 - α) * p_eq)
  let W : Ω → ℝ := fun ω ↦ if t < Xm ω then (1 - α)⁻¹ else if Xm ω = t then c_eq else 0
  let Z : Ω → ℝ := fun ω ↦ (1 - ε) + ε * W ω
  have hc_bd : 0 ≤ c_eq ∧ c_eq ≤ (1 - α)⁻¹ := by
    by_cases hp0 : p_eq = 0
    · simp [c_eq, hp0, h1α.le]
    · have hp_pos : 0 < p_eq := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      have hden_pos : 0 < (1 - α) * p_eq := mul_pos h1α hp_pos
      simp only [c_eq, hp0, ↓reduceIte]
      refine ⟨div_nonneg (by linarith) hden_pos.le, ?_⟩
      calc
        (1 - α - p_gt) / ((1 - α) * p_eq) ≤ p_eq / ((1 - α) * p_eq) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
        _ = (1 - α)⁻¹ := by field_simp [h1α.ne', hp_pos.ne']
  have hW_bd : ∀ ω, 0 ≤ W ω ∧ W ω ≤ (1 - α)⁻¹ := by
    intro ω
    simp only [W]
    split_ifs
    · exact ⟨inv_nonneg.mpr h1α.le, le_rfl⟩
    · exact hc_bd
    · exact ⟨le_rfl, inv_nonneg.mpr h1α.le⟩
  have hW_meas : Measurable W :=
    Measurable.ite hS_gt_meas measurable_const
      (Measurable.ite hS_eq_meas measurable_const measurable_const)
  have hW_ind : W = S_gt.indicator (fun _ ↦ (1 - α)⁻¹) + S_eq.indicator (fun _ ↦ c_eq) := by
    ext ω
    simp only [W, Pi.add_apply, Set.indicator_apply, S_gt, S_eq, Set.mem_ofPred_eq]
    split_ifs with hgt heq
    · exfalso; exact hgt.ne' heq
    · ring
    · ring
    · ring
  have hW_int : Integrable W P :=
    hW_ind ▸ ((integrable_const _).indicator hS_gt_meas).add
      ((integrable_const _).indicator hS_eq_meas)
  have hW_int_eq : ∫ ω, W ω ∂P = 1 := by
    rw [hW_ind]
    simp only [Pi.add_apply]
    rw [integral_add ((integrable_const _).indicator hS_gt_meas)
        ((integrable_const _).indicator hS_eq_meas),
      integral_indicator_const _ hS_gt_meas, integral_indicator_const _ hS_eq_meas,
      smul_eq_mul, smul_eq_mul]
    change p_gt * (1 - α)⁻¹ + p_eq * c_eq = 1
    by_cases hp0 : p_eq = 0
    · have hp_gt_eq' : p_gt = 1 - α := le_antisymm hp_gt_le (by linarith)
      simp [c_eq, hp0, hp_gt_eq', h1α.ne']
    · simp only [c_eq, hp0, ↓reduceIte]
      field_simp [h1α.ne', hp0]
      ring
  have hW_excess : ∀ ω, W ω * (Xm ω - t) = (1 - α)⁻¹ * max (Xm ω - t) 0 := by
    intro ω
    rcases lt_trichotomy (Xm ω) t with hlt | heq | hgt
    · have hn1 : ¬ t < Xm ω := not_lt.mpr hlt.le
      have hn2 : Xm ω ≠ t := hlt.ne
      simp [W, hn1, hn2, max_eq_right (sub_nonpos.mpr hlt.le)]
    · simp [W, heq]
    · simp [W, hgt, max_eq_left (sub_nonneg.mpr hgt.le)]
  have hZ_bd : ∀ ω, 1 - ε ≤ Z ω ∧ Z ω ≤ (1 - (1 - ε) * α) / (1 - α) := by
    intro ω
    have hWω := hW_bd ω
    refine ⟨by linarith [mul_nonneg hε.1 hWω.1], ?_⟩
    have hle : (1 - ε) + ε * W ω ≤ (1 - ε) + ε * (1 - α)⁻¹ :=
      add_le_add_right (mul_le_mul_of_nonneg_left hWω.2 hε.1) _
    have hid : (1 - ε) + ε * (1 - α)⁻¹ = (1 - (1 - ε) * α) / (1 - α) := by
      field_simp [h1α.ne']
      ring
    exact hle.trans_eq hid
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ (sub_nonneg.mpr hε.2).trans (hZ_bd ω).1
  have hZ_meas : Measurable Z := measurable_const.add (hW_meas.const_mul ε)
  have hZ_int : Integrable Z P := (integrable_const (1 - ε)).add (hW_int.const_mul ε)
  have hZ_int_eq : ∫ ω, Z ω ∂P = 1 := by
    rw [show Z = fun ω ↦ (1 - ε) + ε * W ω from rfl,
      integral_add (integrable_const _) (hW_int.const_mul ε),
      integral_const, probReal_univ, one_smul, integral_const_mul, hW_int_eq]
    ring
  let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
  have hQp : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall hZ_nn),
      hZ_int_eq, ENNReal.ofReal_one]⟩
  have hQP : Q ≪ P := withDensity_absolutelyContinuous P _
  have hQ_rn : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = Z ω := by
    filter_upwards [Measure.rnDeriv_withDensity P hZ_meas.ennreal_ofReal] with ω hω
    rw [hω, ENNReal.toReal_ofReal (hZ_nn ω)]
  have hQ_mem : Q ∈ cvarAmbiguityBall P α ε := by
    rw [mem_cvarAmbiguityBall_iff]
    refine ⟨hQp, hQP, ?_⟩
    filter_upwards [hQ_rn] with ω hω
    rw [hω]
    exact hZ_bd ω
  have hW_norm_bd : ∀ ω, ‖W ω‖ ≤ (1 - α)⁻¹ := fun ω ↦
    (Real.norm_of_nonneg (hW_bd ω).1).symm ▸ (hW_bd ω).2
  have hWXm_int : Integrable (fun ω ↦ W ω * Xm ω) P :=
    hXm_int.bdd_mul hW_meas.aestronglyMeasurable (Eventually.of_forall hW_norm_bd)
  have hWXm_eq : ∫ ω, W ω * Xm ω ∂P = ProbabilityTheory.rvExpectedShortfall P α X := by
    have hsplit : (fun ω ↦ W ω * Xm ω) = fun ω ↦ W ω * t + (1 - α)⁻¹ * max (Xm ω - t) 0 := by
      ext ω
      rw [← hW_excess ω]
      ring
    have hmax_int : Integrable (fun ω ↦ (1 - α)⁻¹ * max (Xm ω - t) 0) P :=
      (hXm_int.sub (integrable_const t)).pos_part.const_mul (1 - α)⁻¹
    rw [hsplit, integral_add (hW_int.mul_const t) hmax_int, integral_mul_const, hW_int_eq,
      one_mul, integral_const_mul,
      show t = ProbabilityTheory.rvValueAtRisk P α Xm from (rvValueAtRisk_apply P α Xm).symm,
      ← rvExpectedShortfall_eq_excess_loss_at_vaR hα hXm_int,
      rvExpectedShortfall_congr_ae hX_ae.symm]
  have hQ_int_eq : ∫ ω, X ω ∂Q =
      (1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X := by
    have hae : (fun ω ↦ (Q.rnDeriv P ω).toReal * X ω) =ᵐ[P]
        fun ω ↦ (1 - ε) * Xm ω + ε * (W ω * Xm ω) := by
      filter_upwards [hQ_rn, hX_ae] with ω hω1 hω2
      rw [hω1, hω2]
      simp only [Z]
      ring
    rw [← integral_toReal_rnDeriv_mul hQP, integral_congr_ae hae,
      integral_add (hXm_int.const_mul (1 - ε)) (hWXm_int.const_mul ε),
      integral_const_mul, integral_const_mul, integral_congr_ae hX_ae.symm, hWXm_eq]
  exact ⟨Q, hQ_mem, hQ_int_eq⟩

/-- **Explicit tail-tilted attainment** for the $\mathrm{CVaR}$ ambiguity ball: for every
probability measure `P`, `α ∈ [0, 1)`, `ε ∈ [0, 1]`, and `X ∈ L¹(P)`, there exists
`Q ∈ cvarAmbiguityBall P α ε` attaining
`(1 - ε) * ∫ ω, X ω ∂P + ε * rvExpectedShortfall P α X`. -/
theorem exists_max_cvarAmbiguityBall {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    ∃ Q ∈ cvarAmbiguityBall P α ε,
      ∫ ω, X ω ∂Q =
        (1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · refine ⟨P, mem_cvarAmbiguityBall_self ⟨le_rfl, zero_lt_one⟩ hε, ?_⟩
    rw [rvExpectedShortfall_zero_eq_integral hX.aemeasurable]
    ring
  · exact exists_max_cvarAmbiguityBall_Ioo ⟨hα_pos, hα.2⟩ hε hX

/-- Exact greatest-element characterization of the expectations over
`PaperLib.Optimization.cvarAmbiguityBall P α ε`. -/
theorem isGreatest_image_cvarAmbiguityBall {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' cvarAmbiguityBall P α ε)
      ((1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQeq⟩ := exists_max_cvarAmbiguityBall hα hε hX
    exact ⟨Q, hQ, hQeq⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_mean_cvar_of_mem_cvarAmbiguityBall hα hε hQ hX

/-- Boundedness-above of expectations over `PaperLib.Optimization.cvarAmbiguityBall P α ε` for
`X ∈ L¹(P)`. -/
theorem bddAbove_image_cvarAmbiguityBall {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    BddAbove ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' cvarAmbiguityBall P α ε) :=
  (isGreatest_image_cvarAmbiguityBall hα hε hX).bddAbove

/-- **Exact mean–$\mathrm{CVaR}$ mixture duality**: for any probability measure `P`, `α ∈ [0, 1)`,
`ε ∈ [0, 1]`, and `X ∈ L¹(P)`,
`cvarWorstCaseExpectation P α ε X = (1 - ε) * ∫ ω, X ω ∂P + ε * rvExpectedShortfall P α X`. -/
theorem cvarWorstCaseExpectation_eq {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    cvarWorstCaseExpectation P α ε X =
      (1 - ε) * (∫ ω, X ω ∂P) + ε * ProbabilityTheory.rvExpectedShortfall P α X := by
  rw [cvarWorstCaseExpectation_def]
  exact (isGreatest_image_cvarAmbiguityBall hα hε hX).csSup_eq

/-- Exact linear formula for `PaperLib.Optimization.cvarAmbiguityCost`:
`cvarAmbiguityCost P α ε X = ε * (rvExpectedShortfall P α X - ∫ ω, X ω ∂P)` for `α ∈ [0, 1)`,
`ε ∈ [0, 1]`, and `X ∈ L¹(P)`. -/
theorem cvarAmbiguityCost_eq {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ}
    (hα : α ∈ Set.Ico 0 1) (hε : ε ∈ Set.Icc 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    cvarAmbiguityCost P α ε X =
      ε * (ProbabilityTheory.rvExpectedShortfall P α X - ∫ ω, X ω ∂P) := by
  rw [cvarAmbiguityCost_def, cvarWorstCaseExpectation_eq hα hε hX]
  ring

/-- Small-budget sensitivity limit: for every probability measure `P`, `α ∈ [0, 1)`, and
`X ∈ L¹(P)`, `cvarAmbiguityCost P α ε X / ε → rvExpectedShortfall P α X - ∫ ω, X ω ∂P` as
`ε → 0⁺`. -/
theorem tendsto_cvarAmbiguityCost_div_nhdsGT_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    Tendsto (fun ε : ℝ ↦ cvarAmbiguityCost P α ε X / ε) (𝓝[>] 0)
      (𝓝 (ProbabilityTheory.rvExpectedShortfall P α X - ∫ ω, X ω ∂P)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [cvarAmbiguityCost_eq hα ⟨hε.1.le, hε.2.le⟩ hX, mul_div_cancel_left₀ _ hε.1.ne']

end CVaRDuality

/-! ### 3. Generalized-deviation characterization of CVaR - E -/

section CVaRDeviation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $\mathrm{CVaR}$ generalized deviation functional
`cvarDeviation P α X = rvExpectedShortfall P α X - ∫ ω, X ω ∂P`. -/
def cvarDeviation (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P α X - ∫ ω, X ω ∂P

/-- Definitional unfolding of `PaperLib.Optimization.cvarDeviation`. -/
theorem cvarDeviation_def (P : Measure Ω) (α : ℝ) :
    cvarDeviation P α = fun X ↦ ProbabilityTheory.rvExpectedShortfall P α X - ∫ ω, X ω ∂P := by
  ext X
  rw [cvarDeviation]

/-- Pointwise evaluation of `PaperLib.Optimization.cvarDeviation`. -/
@[simp, grind =]
theorem cvarDeviation_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarDeviation P α X = ProbabilityTheory.rvExpectedShortfall P α X - ∫ ω, X ω ∂P := by
  rw [cvarDeviation]

/-- `PaperLib.Optimization.cvarDeviation` is invariant under `P`-almost-everywhere equality. -/
theorem cvarDeviation_congr_ae {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    cvarDeviation P α X = cvarDeviation P α Y := by
  rw [cvarDeviation_apply, cvarDeviation_apply, rvExpectedShortfall_congr_ae hXY,
    integral_congr_ae hXY]

/-- At confidence level `α = 0`, `PaperLib.Optimization.cvarDeviation P 0 X` vanishes for every
`P`-almost-everywhere measurable `X`. -/
theorem cvarDeviation_zero_left {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) :
    cvarDeviation P 0 X = 0 := by
  rw [cvarDeviation_apply, rvExpectedShortfall_zero_eq_integral hX, sub_self]

/-- Nonnegativity of `PaperLib.Optimization.cvarDeviation` for `α ∈ [0, 1)` and `X ∈ L¹(P)`. -/
theorem cvarDeviation_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ico 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    0 ≤ cvarDeviation P α X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hint : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  rw [cvarDeviation_apply, rvExpectedShortfall_apply, ← hint, sub_nonneg]
  exact integral_le_expectedShortfall hmap_int hα

/-- Subadditivity of `PaperLib.Optimization.cvarDeviation` on `L¹(P)` for `α ∈ (0, 1)`. -/
theorem cvarDeviation_add_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    cvarDeviation P α (X + Y) ≤ cvarDeviation P α X + cvarDeviation P α Y := by
  have hadd : ∫ ω, (X + Y) ω ∂P = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P := by
    simp only [Pi.add_apply]
    exact integral_add hX hY
  rw [cvarDeviation_apply, cvarDeviation_apply, cvarDeviation_apply, hadd]
  linarith [rvExpectedShortfall_add_le hα hX hY]

/-- Positive homogeneity of `PaperLib.Optimization.cvarDeviation` on `L¹(P)`
for `α ∈ (0, 1)`. -/
theorem cvarDeviation_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    cvarDeviation P α (c • X) = c * cvarDeviation P α X := by
  have hsmul : ∫ ω, (c • X) ω ∂P = c * ∫ ω, X ω ∂P := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul c X
  rw [cvarDeviation_apply, cvarDeviation_apply,
    rvExpectedShortfall_const_smul_of_nonneg hα hX hc, hsmul]
  ring

/-- Constant-shift invariance of `PaperLib.Optimization.cvarDeviation` on `L¹(P)`
for `α ∈ (0, 1)`. -/
theorem cvarDeviation_add_const {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    cvarDeviation P α (fun ω ↦ X ω + c) = cvarDeviation P α X := by
  rw [cvarDeviation_apply, cvarDeviation_apply, rvExpectedShortfall_add_const hα hX c,
    integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
  ring

/-- Rockafellar–Uryasev two-sided excess decomposition: for `α ∈ (0, 1)` and `X ∈ L¹(P)`,
writing `t = rvValueAtRisk P α X`,
`cvarDeviation P α X = (α / (1 - α)) * ∫ max (X - t) 0 dP + ∫ max (t - X) 0 dP`. -/
theorem cvarDeviation_eq_tail_excess_sum {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    let t := ProbabilityTheory.rvValueAtRisk P α X
    cvarDeviation P α X =
      (α / (1 - α)) * (∫ ω, max (X ω - t) 0 ∂P) + ∫ ω, max (t - X ω) 0 ∂P := by
  intro t
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hpos_int : Integrable (fun ω ↦ max (X ω - t) 0) P := (hX.sub (integrable_const t)).pos_part
  have hneg_int : Integrable (fun ω ↦ max (t - X ω) 0) P := by
    have hfun : (fun ω ↦ max (t - X ω) 0) = fun ω ↦ max (-(X ω - t)) 0 := by
      ext ω; rw [neg_sub]
    rw [hfun]
    exact (hX.sub (integrable_const t)).neg_part
  have hdecomp : (fun ω ↦ X ω - t) = fun ω ↦ max (X ω - t) 0 - max (t - X ω) 0 := by
    ext ω
    rcases le_total (X ω) t with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hmean : ∫ ω, X ω ∂P - t =
      (∫ ω, max (X ω - t) 0 ∂P) - ∫ ω, max (t - X ω) 0 ∂P := by
    rw [← integral_sub hpos_int hneg_int, ← hdecomp,
      integral_sub hX (integrable_const t), integral_const, probReal_univ, one_smul]
  rw [cvarDeviation_apply, rvExpectedShortfall_eq_excess_loss_at_vaR hα hX]
  change t + (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P - ∫ ω, X ω ∂P = _
  have hscale : (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P =
      (∫ ω, max (X ω - t) 0 ∂P) + (α / (1 - α)) * ∫ ω, max (X ω - t) 0 ∂P := by
    have hcoef : (1 - α)⁻¹ = 1 + α / (1 - α) := by
      field_simp [h1α.ne']
      ring
    rw [hcoef, add_mul, one_mul]
  linarith [hmean, hscale]

/-- Constancy characterization of `PaperLib.Optimization.cvarDeviation` for `α ∈ (0, 1)`:
`cvarDeviation P α X = 0` iff `X` is `P`-almost surely constant. -/
theorem cvarDeviation_eq_zero_iff_ae_eq_const {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    cvarDeviation P α X = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · set t := ProbabilityTheory.rvValueAtRisk P α X
    have hsum := cvarDeviation_eq_tail_excess_sum hα hX
    rw [h0] at hsum
    have hpos_int : Integrable (fun ω ↦ max (X ω - t) 0) P :=
      (hX.sub (integrable_const t)).pos_part
    have hneg_int : Integrable (fun ω ↦ max (t - X ω) 0) P := by
      have hfun : (fun ω ↦ max (t - X ω) 0) = fun ω ↦ max (-(X ω - t)) 0 := by
        ext ω; rw [neg_sub]
      rw [hfun]
      exact (hX.sub (integrable_const t)).neg_part
    have hpos_nn : 0 ≤ ∫ ω, max (X ω - t) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
    have hneg_nn : 0 ≤ ∫ ω, max (t - X ω) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
    have hcoef_pos : 0 < α / (1 - α) := div_pos hα.1 (sub_pos.mpr hα.2)
    have hterm1_nn : 0 ≤ (α / (1 - α)) * ∫ ω, max (X ω - t) 0 ∂P :=
      mul_nonneg hcoef_pos.le hpos_nn
    have hIpos : ∫ ω, max (X ω - t) 0 ∂P = 0 := by
      have hmul : (α / (1 - α)) * ∫ ω, max (X ω - t) 0 ∂P = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hcoef_pos.ne'
    have hIneg : ∫ ω, max (t - X ω) 0 ∂P = 0 := by linarith
    have hae_pos : (fun ω ↦ max (X ω - t) 0) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hpos_int).mp hIpos
    have hae_neg : (fun ω ↦ max (t - X ω) 0) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hneg_int).mp hIneg
    refine ⟨t, ?_⟩
    filter_upwards [hae_pos, hae_neg] with ω h1 h2
    have hle : X ω ≤ t := sub_nonpos.mp (max_eq_right_iff.mp h1)
    have hge : t ≤ X ω := sub_nonpos.mp (max_eq_right_iff.mp h2)
    exact le_antisymm hle hge
  · rintro ⟨c, hc⟩
    rw [cvarDeviation_congr_ae hc, cvarDeviation_apply, rvExpectedShortfall_const hα c,
      integral_const, probReal_univ, one_smul, sub_self]

/-- For every `α ∈ (0, 1)` and probability measure `P`, `PaperLib.Optimization.cvarDeviation P α`
is a generalized measure of deviation
(`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation`) on
`{X | Integrable X P}`. -/
theorem isGeneralizedDeviation_cvarDeviation {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsGeneralizedDeviation P {X : Ω → ℝ | Integrable X P} (cvarDeviation P α) :=
  isGeneralizedDeviation_iff.mpr
    ⟨fun _ hX _ hY ↦ hX.add hY,
     fun _ hX β _ ↦ hX.smul β,
     fun _ hX c ↦ hX.add (integrable_const c),
     fun _ hX ↦ cvarDeviation_nonneg ⟨hα.1.le, hα.2⟩ hX,
     fun _ hX ↦ cvarDeviation_eq_zero_iff_ae_eq_const hα hX,
     fun _ hX _ hβ ↦ cvarDeviation_smul_of_nonneg hα hX hβ,
     fun _ hX c ↦ cvarDeviation_add_const hα hX c,
     fun _ hX _ hY ↦ cvarDeviation_add_le hα hX hY⟩

end CVaRDeviation

/-! ### 4. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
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
  have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
    let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    exact Integrable.of_finite
  have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
    let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    exact Integrable.of_finite
  rw [uniformBoolMeasure_def, integral_add_measure hf1 hf2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma rvExpectedShortfall_uniformBoolMeasure_indicator_half :
    ProbabilityTheory.rvExpectedShortfall uniformBoolMeasure (1 / 2)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) = 1 := by
  have := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_meas : Measurable X := measurable_of_countable X
  have hX_int : Integrable X uniformBoolMeasure := Integrable.of_finite
  let μ : Measure ℝ := uniformBoolMeasure.map X
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hcdf0 : ProbabilityTheory.cdf μ 0 = 1 / 2 := by
    rw [Measure.cdf_map _ _ hX_meas.aemeasurable]
    have hpre : X ⁻¹' Set.Iic 0 = {false} := by
      ext b; cases b <;> simp [X]
    rw [hpre, Measure.real, uniformBoolMeasure_def]
    simp [ENNReal.toReal_inv]
  have hvar0 : ProbabilityTheory.rvValueAtRisk uniformBoolMeasure (1 / 2) X = 0 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply]
    refine le_antisymm
      ((Measure.quantile_le_iff μ (by norm_num) (by norm_num)).2 (by linarith)) ?_
    by_contra hlt
    push Not at hlt
    have hpre : X ⁻¹' Set.Iic (μ.quantile (1 / 2)) = ∅ := by
      ext b
      cases b <;> simp [X] <;> linarith
    have hcdf_q : ProbabilityTheory.cdf μ (μ.quantile (1 / 2)) = 0 := by
      rw [Measure.cdf_map _ _ hX_meas.aemeasurable, hpre, measureReal_empty]
    have hle := Measure.le_cdf_quantile μ (by norm_num : (1 / 2 : ℝ) < 1)
    linarith
  rw [rvExpectedShortfall_eq_excess_loss_at_vaR ⟨by norm_num, by norm_num⟩ hX_int, hvar0]
  have hint_pos : ∫ b, max (X b - 0) 0 ∂uniformBoolMeasure = 1 / 2 := by
    rw [integral_uniformBoolMeasure]
    simp [X]
  rw [hint_pos]
  norm_num

/-- Non-vacuity witness on `Bool`:
`PaperLib.Optimization.cvarDeviation P (1 / 2)` for the symmetric Bernoulli measure
`P = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false` is a generalized
measure of deviation on `{X : Bool → ℝ | Integrable X P}`. -/
theorem isGeneralizedDeviation_cvarDeviation_half_bool :
    IsGeneralizedDeviation
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      {X : Bool → ℝ | Integrable X
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)}
      (cvarDeviation
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        (1 / 2)) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def]
  exact isGeneralizedDeviation_cvarDeviation ⟨by norm_num, by norm_num⟩

/-- Exact nondegeneracy computation on `Bool`: for the symmetric Bernoulli measure
`P = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false`, the indicator
`fun b : Bool ↦ if b then 1 else 0` has `cvarDeviation P (1 / 2) X = 1 / 2`. -/
theorem cvarDeviation_uniformBoolMeasure_indicator :
    cvarDeviation ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (1 / 2) (fun b : Bool ↦ if b then (1 : ℝ) else 0) = 1 / 2 := by
  rw [← uniformBoolMeasure_def, cvarDeviation_apply,
    rvExpectedShortfall_uniformBoolMeasure_indicator_half, integral_uniformBoolMeasure]
  norm_num

/-- Exact worst-case expectation on `Bool` at `α = 1 / 2` and `ε = 1 / 2`: for the symmetric
Bernoulli measure `P = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false`,
`cvarWorstCaseExpectation P (1 / 2) (1 / 2) (fun b ↦ if b then 1 else 0) = 3 / 4`. -/
theorem cvarWorstCaseExpectation_uniformBoolMeasure_indicator :
    cvarWorstCaseExpectation
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (1 / 2) (1 / 2) (fun b : Bool ↦ if b then (1 : ℝ) else 0) = 3 / 4 := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def,
    cvarWorstCaseExpectation_eq ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      Integrable.of_finite,
    rvExpectedShortfall_uniformBoolMeasure_indicator_half, integral_uniformBoolMeasure]
  norm_num

/-- Exact ambiguity cost on `Bool` at `α = 1 / 2` and `ε = 1 / 2`: for the symmetric Bernoulli
measure `P = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false`,
`cvarAmbiguityCost P (1 / 2) (1 / 2) (fun b ↦ if b then 1 else 0) = 1 / 4`. -/
theorem cvarAmbiguityCost_uniformBoolMeasure_indicator :
    cvarAmbiguityCost
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (1 / 2) (1 / 2) (fun b : Bool ↦ if b then (1 : ℝ) else 0) = 1 / 4 := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def,
    cvarAmbiguityCost_eq ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      Integrable.of_finite,
    rvExpectedShortfall_uniformBoolMeasure_indicator_half, integral_uniformBoolMeasure]
  norm_num

/-- Sharpness witness for `0 < α`: at `α = 0`, `PaperLib.Optimization.cvarDeviation P 0` for the
symmetric Bernoulli measure
`P = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false` vanishes
identically and therefore fails
`PaperLib.Optimization.Stochastic.DivergenceDRO.IsGeneralizedDeviation` on `Bool`. -/
theorem not_isGeneralizedDeviation_cvarDeviation_zero_bool :
    ¬ IsGeneralizedDeviation
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
        {X : Bool → ℝ | Integrable X
          ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)}
        (cvarDeviation
          ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
          0) := by
  have := isProbabilityMeasure_uniformBoolMeasure
  rw [← uniformBoolMeasure_def]
  intro hD
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX : Integrable X uniformBoolMeasure := Integrable.of_finite
  have h0 : cvarDeviation uniformBoolMeasure 0 X = 0 :=
    cvarDeviation_zero_left hX.aemeasurable
  obtain ⟨c, hc⟩ := (hD.eq_zero_iff hX).1 h0
  have hnull : uniformBoolMeasure {b : Bool | X b ≠ c} = 0 := ae_iff.mp hc
  have htrue : X true = c := by
    by_contra hne
    have hpos : (1 / 2 : ℝ≥0∞) ≤ uniformBoolMeasure {b : Bool | X b ≠ c} := by
      calc
        (1 / 2 : ℝ≥0∞) = uniformBoolMeasure {true} := by
          rw [uniformBoolMeasure_def]
          simp
        _ ≤ uniformBoolMeasure {b : Bool | X b ≠ c} :=
          measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [hnull] at hpos
    norm_num at hpos
  have hfalse : X false = c := by
    by_contra hne
    have hpos : (1 / 2 : ℝ≥0∞) ≤ uniformBoolMeasure {b : Bool | X b ≠ c} := by
      calc
        (1 / 2 : ℝ≥0∞) = uniformBoolMeasure {false} := by
          rw [uniformBoolMeasure_def]
          simp
        _ ≤ uniformBoolMeasure {b : Bool | X b ≠ c} :=
          measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [hnull] at hpos
    norm_num at hpos
  simp [X] at htrue hfalse
  linarith

end Witnesses

end PaperLib.Optimization
