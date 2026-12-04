/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.MultipleTesting.ConditionalSignFlip
public import PaperLib.Statistics.MultipleTesting.KnockoffThreshold
public import PaperLib.Statistics.MultipleTesting.Knockoffs
public import PaperLib.Statistics.Sequential.ConfidenceSequence

import PaperLib.Statistics.MultipleTesting.KnockoffControl

/-!
# Ville's Inequality, Anytime-Valid e-Processes, and Knockoff+ Supermartingale FDR

Finite-sample sequential testing and multiple-testing control via supermartingales, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ville's inequality and anytime-valid e-processes**: the anytime-valid Type-I rejection event
   `PaperLib.Statistics.DecisionTheory.anytimeTypeIEvent`, the canonical e-to-p calibrator
   `PaperLib.Statistics.DecisionTheory.canonicalEToP`, composite-null e-processes
   `PaperLib.Statistics.DecisionTheory.IsCompositeEProcess`, Ville maximal and optional-stopping
   bounds, anytime-valid Type-I error and confidence-sequence coverage, and closure under
   subconvex mixtures and independent products.
2. **Barber–Candès Knockoff+ backward urn supermartingale and exact FDR control**: discrete-time
   backward filtration `PaperLib.Statistics.DecisionTheory.knockoffUrnFiltration` and ratio
   supermartingale `PaperLib.Statistics.DecisionTheory.knockoffUrnRatio` on `Fin m → Bool` under
   the uniform hypercube measure `PaperLib.Statistics.DecisionTheory.knockoffUrnMeasure`, exact
   initial expectation `1 - 2^{-m}`, optional-stopping bounds, and exact finite-sample FDR control
   for Knockoff+ under null sign-flip invariance and Model-X knockoffs.

## Main definitions

* `PaperLib.Statistics.DecisionTheory.anytimeTypeIEvent`: anytime-valid Type-I rejection event
  `{ω | ∃ n : ℕ, 1 / α ≤ E n ω}`.
* `PaperLib.Statistics.DecisionTheory.canonicalEToP`: canonical admissible e-to-p calibrator
  `e ↦ if e ≤ 1 then 1 else 1 / e`.
* `PaperLib.Statistics.DecisionTheory.IsCompositeEProcess`: predicate asserting that `E` is an
  e-process under every measure `P ∈ ℋ`.
* `PaperLib.Statistics.DecisionTheory.knockoffUrnMeasure`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrnPosCount`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrnNegCount`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrnObs`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrnFiltration`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrnRatio`: uniform measure, remaining sign counts,
  observable, backward filtration, and urn ratio supermartingale for Barber–Candès Knockoff+.

## Main results

* `PaperLib.Statistics.DecisionTheory.ville_supermartingale_anytimeValid_bounds`: Ville's
  anytime-valid maximal bound and unbounded optional-stopping bound for nonnegative
  supermartingales.
* `PaperLib.Statistics.DecisionTheory.eProcess_ville_anytimeValid_typeI`: anytime-valid Type-I
  error, optional stopping, canonical e-to-p calibration, and test-supermartingale specialization
  for composite-null e-processes.
* `PaperLib.Statistics.DecisionTheory.eProcessConfidenceSeq_anytimeValid_coverage`: simultaneous
  anytime-valid coverage `≥ 1 - α` for `eProcessConfidenceSeq` and its running intersection.
* `PaperLib.Statistics.DecisionTheory.eProcess_convexMixture_and_indepProduct`: subconvex mixture
  closure for composite e-processes and independent-product closure for composite e-variables.
* `PaperLib.Statistics.DecisionTheory.supermartingale_knockoffUrnRatio`,
  `PaperLib.Statistics.DecisionTheory.integral_knockoffUrnRatio_zero`,
  `PaperLib.Statistics.DecisionTheory.knockoffUrn_stoppedRatio_integral_le_one`: backward urn
  supermartingale property, exact initial expectation `1 - 2^{-m}`, and optional stopping bound.
* `PaperLib.Statistics.DecisionTheory.knockoffPlusSet_eq_knockoffSelection`,
  `PaperLib.Statistics.DecisionTheory.isNullSignFlipInvariant_iff_hasCondNullSignFlips`,
  `PaperLib.Statistics.DecisionTheory.knockoffPlus_supermartingale_fdr_le_q`,
  `PaperLib.Statistics.DecisionTheory.knockoffPlus_modelX_fdr_le_q`: Knockoff+ equivalences and
  exact finite-sample and Model-X FDR control.

## References

* J. Ville, *Étude critique de la notion de collectif*, Monographies des probabilités, Fascicule 3,
  Gauthier-Villars, Paris, 1939.
* R. F. Barber and E. J. Candès, *Controlling the false discovery rate via knockoffs*, The Annals of
  Statistics 43(5) (2015), 2055–2085.
* E. J. Candès, Y. Fan, L. Janson, and J. Lv, *Panning for gold: 'model-X' knockoffs for high
  dimensional controlled variable selection*, Journal of the Royal Statistical Society: Series B
  80(3) (2018), 551–577.
* V. Vovk and R. Wang, *E-values: Calibration, combination and applications*, The Annals of
  Statistics 49(3) (2021), 1736–1754.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Ch. 9, ISBN 978-3-030-61871-1, doi:10.1007/978-3-030-61871-1.

## Tags

Ville's inequality, e-process, anytime-valid inference, e-to-p calibration, confidence sequence,
knockoffs, false discovery rate, supermartingale
-/

public section

open MeasureTheory ProbabilityTheory _root_.Statistics PaperLib.Statistics
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory

namespace PaperLib.Statistics.DecisionTheory

/-! ### Ville's Nonnegative Supermartingale Inequality & Anytime-Valid e-Processes -/

section VilleAnytimeValid

/-- The anytime-valid Type-I rejection event `{ω | ∃ n, 1 / α ≤ E n ω}` for a sequential
evidence process `E : ℕ → Ω → ℝ` at significance level `α`. -/
def anytimeTypeIEvent {Ω : Type*} (E : ℕ → Ω → ℝ) (α : ℝ) : Set Ω :=
  {ω | ∃ n : ℕ, 1 / α ≤ E n ω}

/-- Membership characterization for `anytimeTypeIEvent`. -/
theorem mem_anytimeTypeIEvent_iff {Ω : Type*} {E : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω} :
    ω ∈ anytimeTypeIEvent E α ↔ ∃ n : ℕ, 1 / α ≤ E n ω := by
  rfl

/-- Countable-union representation of `anytimeTypeIEvent`. -/
theorem anytimeTypeIEvent_eq_iUnion {Ω : Type*} (E : ℕ → Ω → ℝ) (α : ℝ) :
    anytimeTypeIEvent E α = ⋃ n : ℕ, {ω | 1 / α ≤ E n ω} :=
  Set.ext fun _ ↦ by simp only [mem_anytimeTypeIEvent_iff, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- Monotonicity of `anytimeTypeIEvent` in the positive significance level `α`. -/
@[gcongr]
theorem anytimeTypeIEvent_mono_level {Ω : Type*} (E : ℕ → Ω → ℝ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    anytimeTypeIEvent E α₁ ⊆ anytimeTypeIEvent E α₂ := by
  intro _ h
  rcases mem_anytimeTypeIEvent_iff.mp h with ⟨n, hn⟩
  exact mem_anytimeTypeIEvent_iff.mpr ⟨n, (one_div_le_one_div_of_le hα₁ hle).trans hn⟩

/-- Measurability of `anytimeTypeIEvent` for a strongly filtration-adapted process `E`. -/
@[measurability]
theorem measurableSet_anytimeTypeIEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ} (hE : StronglyAdapted ℱ E) (α : ℝ) :
    MeasurableSet (anytimeTypeIEvent E α) := by
  rw [anytimeTypeIEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun n ↦ ℱ.le n _ (measurableSet_le measurable_const (hE n).measurable)

/-- Canonical admissible e-to-p calibrator `e ↦ min(1, 1 / e)` (truncated to `1` for `e ≤ 1`). -/
noncomputable def canonicalEToP (e : ℝ) : ℝ :=
  if e ≤ 1 then 1 else 1 / e

/-- Pointwise evaluation of `canonicalEToP`. -/
theorem canonicalEToP_apply (e : ℝ) : canonicalEToP e = if e ≤ 1 then 1 else 1 / e := by
  rfl

/-- Evaluation of `canonicalEToP` when `e ≤ 1`. -/
@[simp]
theorem canonicalEToP_of_le_one {e : ℝ} (he : e ≤ 1) : canonicalEToP e = 1 := by
  simp only [canonicalEToP_apply, he, ↓reduceIte]

/-- Evaluation of `canonicalEToP` when `1 < e`. -/
theorem canonicalEToP_of_one_lt {e : ℝ} (he : 1 < e) : canonicalEToP e = 1 / e := by
  simp only [canonicalEToP_apply, not_le.mpr he, ↓reduceIte]

/-- Value of `canonicalEToP` at `0`. -/
theorem canonicalEToP_zero : canonicalEToP 0 = 1 :=
  canonicalEToP_of_le_one zero_le_one

/-- Value of `canonicalEToP` at `1`. -/
theorem canonicalEToP_one : canonicalEToP 1 = 1 :=
  canonicalEToP_of_le_one le_rfl

/-- Strict positivity of `canonicalEToP` on all of `ℝ`. -/
theorem canonicalEToP_pos (e : ℝ) : 0 < canonicalEToP e := by
  by_cases h : e ≤ 1
  · rw [canonicalEToP_of_le_one h]
    exact zero_lt_one
  · have he : 1 < e := lt_of_not_ge h
    rw [canonicalEToP_of_one_lt he]
    positivity

/-- Nonnegativity of `canonicalEToP` on all of `ℝ`. -/
theorem canonicalEToP_nonneg (e : ℝ) : 0 ≤ canonicalEToP e :=
  (canonicalEToP_pos e).le

/-- Upper bound `canonicalEToP e ≤ 1` for all `e : ℝ`. -/
theorem canonicalEToP_le_one (e : ℝ) : canonicalEToP e ≤ 1 := by
  by_cases h : e ≤ 1
  · rw [canonicalEToP_of_le_one h]
  · have he : 1 < e := lt_of_not_ge h
    rw [canonicalEToP_of_one_lt he, div_le_one (zero_lt_one.trans he)]
    exact he.le

/-- Antitonicity of `canonicalEToP` on `ℝ`. -/
theorem canonicalEToP_antitone : Antitone canonicalEToP := by
  intro e₁ e₂ hle
  by_cases h₂ : e₂ ≤ 1
  · have he₁ : e₁ ≤ 1 := hle.trans h₂
    rw [canonicalEToP_of_le_one h₂, canonicalEToP_of_le_one he₁]
  · have he₂ : 1 < e₂ := lt_of_not_ge h₂
    rw [canonicalEToP_of_one_lt he₂]
    by_cases h₁ : e₁ ≤ 1
    · rw [canonicalEToP_of_le_one h₁]
      exact (div_le_one (zero_lt_one.trans he₂)).mpr he₂.le
    · have he₁ : 1 < e₁ := lt_of_not_ge h₁
      rw [canonicalEToP_of_one_lt he₁]
      exact one_div_le_one_div_of_le (zero_lt_one.trans he₁) hle

/-- Monotonicity inequality for `canonicalEToP`. -/
@[gcongr]
theorem canonicalEToP_le_canonicalEToP {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) :
    canonicalEToP e₂ ≤ canonicalEToP e₁ :=
  canonicalEToP_antitone h

/-- Minimum representation `canonicalEToP e = min 1 (1 / e)` for `0 < e`. -/
theorem canonicalEToP_eq_min_of_pos {e : ℝ} (he : 0 < e) :
    canonicalEToP e = min 1 (1 / e) := by
  by_cases h : e ≤ 1
  · rw [canonicalEToP_of_le_one h, min_eq_left ((one_le_div he).mpr h)]
  · have he1 : 1 < e := lt_of_not_ge h
    rw [canonicalEToP_of_one_lt he1, min_eq_right ((div_le_one he).mpr he1.le)]

/-- Sub-level equivalence `canonicalEToP e ≤ α ↔ 1 / α ≤ e` for `α ∈ (0, 1)`. -/
theorem canonicalEToP_le_iff {e α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    canonicalEToP e ≤ α ↔ 1 / α ≤ e := by
  by_cases h : e ≤ 1
  · rw [canonicalEToP_of_le_one h]
    constructor
    · intro h1
      linarith
    · intro h2
      have : 1 < 1 / α := (one_lt_div hα₀).mpr hα₁
      linarith
  · have he : 1 < e := lt_of_not_ge h
    rw [canonicalEToP_of_one_lt he, div_le_iff₀ (zero_lt_one.trans he), one_div,
      inv_le_iff_one_le_mul₀ hα₀, mul_comm]

/-- Borel measurability of `canonicalEToP`. -/
@[fun_prop]
theorem measurable_canonicalEToP : Measurable canonicalEToP := by
  rw [show canonicalEToP = fun e ↦ if e ≤ 1 then (1 : ℝ) else 1 / e from
    funext canonicalEToP_apply]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (measurable_const.div measurable_id)

/-- Composite-null e-process predicate: `E` is an e-process under every `P ∈ ℋ`. -/
def IsCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (ℋ : Set (Measure Ω)) : Prop :=
  ∀ P ∈ ℋ, ProbabilityTheory.IsEProcess E ℱ P

/-- Characterization of `IsCompositeEProcess` via membership in the null family `ℋ`. -/
theorem isCompositeEProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)} :
    IsCompositeEProcess E ℱ ℋ ↔ ∀ P ∈ ℋ, ProbabilityTheory.IsEProcess E ℱ P := by
  rfl

/-- Extracting the single-measure e-process property from `IsCompositeEProcess`. -/
theorem IsCompositeEProcess.isEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)}
    (hE : IsCompositeEProcess E ℱ ℋ) {P : Measure Ω} (hP : P ∈ ℋ) :
    ProbabilityTheory.IsEProcess E ℱ P :=
  hE P hP

/-- Anti-monotonicity of `IsCompositeEProcess` in the composite null family `ℋ`. -/
theorem IsCompositeEProcess.mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ₁ ℋ₂ : Set (Measure Ω)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hE : IsCompositeEProcess E ℱ ℋ₂) :
    IsCompositeEProcess E ℱ ℋ₁ :=
  fun _ hP ↦ hE _ (hsub hP)

/-- On a singleton family `{P}`, `IsCompositeEProcess` reduces to `ProbabilityTheory.IsEProcess`. -/
@[simp]
theorem isCompositeEProcess_singleton_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsCompositeEProcess E ℱ {P} ↔ ProbabilityTheory.IsEProcess E ℱ P := by
  simp only [isCompositeEProcess_iff, Set.mem_singleton_iff, forall_eq]

/-- Every process is vacuously a composite e-process for the empty null family. -/
@[simp]
theorem isCompositeEProcess_empty {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) :
    IsCompositeEProcess E ℱ ∅ :=
  fun _ hP ↦ False.elim (Set.notMem_empty _ hP)

/-- **Ville's Maximal & Optional Stopping Bounds for Nonnegative Supermartingales** (1939). -/
theorem ville_supermartingale_anytimeValid_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {α : ℝ} (hα : 0 < α) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    P.real (anytimeTypeIEvent M α) ≤ α * ∫ ω, M 0 ω ∂P ∧
    ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue M τ ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
  refine ⟨?_, hM.setIntegral_stoppedValue_ne_top_le hnn hτ⟩
  have hdiv := hM.measureReal_exists_ge_le_div hnn (c := 1 / α) (by positivity)
  have hev : anytimeTypeIEvent M α = {ω | ∃ n, 1 / α ≤ M n ω} := by rfl
  rw [hev]
  refine hdiv.trans_eq ?_
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- **Anytime-Valid e-Process Type-I Error, Optional Stopping, and e-to-p Calibration Theorem**:
For any composite null family `ℋ` of probability measures and any `ℋ`-valid e-process `E` adapted
to `ℱ`:
1. (Ville anytime-valid Type-I bound) `P.real (anytimeTypeIEvent E α) ≤ α` for all `P ∈ ℋ`;
2. (Arbitrary stopping-time optional stopping) `∫ ω in {τ ≠ ⊤}, stoppedValue E τ ω ∂P ≤ 1` and
   `P.real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue E τ ω} ≤ α` for every `ℱ`-stopping time `τ`;
3. (Canonical e-to-p calibration) `P.real {ω | canonicalEToP (E n ω) ≤ α} ≤ α` for all `P ∈ ℋ`;
4. (Test supermartingale specialization) every test supermartingale `M` for `P ∈ ℋ` is an
   e-process under `{P}` satisfying `P.real (anytimeTypeIEvent M α) ≤ α`. -/
theorem eProcess_ville_anytimeValid_typeI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)} (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    {E : ℕ → Ω → ℝ} (hE : IsCompositeEProcess E ℱ ℋ)
    {α : ℝ} (hα : 0 < α) :
    (∀ P ∈ ℋ, P.real (anytimeTypeIEvent E α) ≤ α) ∧
    (∀ P ∈ ℋ, ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
      (∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue E τ ω ∂P ≤ 1) ∧
      P.real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue E τ ω} ≤ α) ∧
    (∀ P ∈ ℋ, ∀ n : ℕ, P.real {ω | canonicalEToP (E n ω) ≤ α} ≤ α) ∧
    (∀ P ∈ ℋ, ∀ M : ℕ → Ω → ℝ, ProbabilityTheory.IsTestSupermartingale M ℱ P →
      IsCompositeEProcess M ℱ {P} ∧ P.real (anytimeTypeIEvent M α) ≤ α) := by
  refine ⟨fun P hP ↦ (hE.isEProcess hP).measureReal_exists_one_div_le hα, ?_, ?_, ?_⟩
  · intro P hP τ hτ
    have : IsProbabilityMeasure P := hProb P hP
    have hEv := (hE.isEProcess hP).isEVariable_stoppedValue_indicator hτ
    refine ⟨?_, ?_⟩
    · rw [show {ω | τ ω ≠ ⊤} = {ω | τ ω = ⊤}ᶜ from rfl,
        ← integral_indicator hτ.measurableSet_eq_top.compl]
      exact hEv.integral_le_one
    · have hsub : {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue E τ ω} ⊆
          {ω | 1 / α ≤ {ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) ω} := by
        intro ω ⟨hfin, hge⟩
        change 1 / α ≤ {ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) ω
        rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hfin)]
        exact hge
      exact (measureReal_mono hsub).trans (hEv.measureReal_one_div_le hα)
  · intro P hP n
    have : IsProbabilityMeasure P := hProb P hP
    by_cases hα1 : α < 1
    · have hEq : {ω | canonicalEToP (E n ω) ≤ α} = {ω | 1 / α ≤ E n ω} :=
        Set.ext fun ω ↦ canonicalEToP_le_iff hα hα1
      rw [hEq]
      exact ((hE.isEProcess hP).isEVariable_apply n).measureReal_one_div_le hα
    · exact measureReal_le_one.trans (le_of_not_gt hα1)
  · intro P hP M hM
    have : IsProbabilityMeasure P := hProb P hP
    have hEp : ProbabilityTheory.IsEProcess M ℱ P := hM.isEProcess
    exact ⟨isCompositeEProcess_singleton_iff.mpr hEp, hEp.measureReal_exists_one_div_le hα⟩

/-- **Running Confidence-Sequence Coverage Theorem**:
For any family of e-processes `E : Θ → ℕ → Ω → ℝ`, both `eProcessConfidenceSeq E α` and its
running intersection achieve simultaneous anytime-valid coverage `≥ 1 - α`. -/
theorem eProcessConfidenceSeq_anytimeValid_coverage {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} (hProb : ∀ θ, IsProbabilityMeasure (P θ))
    {E : Θ → ℕ → Ω → ℝ} (hE : ∀ θ, ProbabilityTheory.IsEProcess (E θ) ℱ (P θ))
    {α : ℝ} (hα : 0 < α) (θ : Θ) :
    (1 - α ≤ (P θ).real {ω | ∀ n : ℕ, θ ∈ eProcessConfidenceSeq E α n ω}) ∧
    (1 - α ≤ (P θ).real {ω | ∀ n : ℕ,
      θ ∈ runningIntersection (eProcessConfidenceSeq E α) n ω}) := by
  have : IsProbabilityMeasure (P θ) := hProb θ
  have hCS := isConfidenceSequence_eProcessConfidenceSeq hα hE
  have hcov : ∀ C : ℕ → Ω → Set Θ, IsConfidenceSequence ℱ P C α →
      1 - α ≤ (P θ).real {ω | ∀ n : ℕ, θ ∈ C n ω} := fun C hC ↦ by
    have hmeas : MeasurableSet {ω | ∀ n : ℕ, θ ∈ C n ω} := by
      rw [show {ω | ∀ n : ℕ, θ ∈ C n ω} = ⋂ n : ℕ, {ω | θ ∈ C n ω} from
        Set.ext fun _ ↦ by simp only [Set.mem_iInter, Set.mem_ofPred_eq]]
      exact MeasurableSet.iInter fun n ↦ ℱ.le n _ (hC.measurableSet_mem θ n)
    have hle := hC.measureReal_exists_notMem_le θ
    rw [show {ω | ∃ n : ℕ, θ ∉ C n ω} = {ω | ∀ n : ℕ, θ ∈ C n ω}ᶜ from
      Set.ext fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall],
      probReal_compl_eq_one_sub hmeas] at hle
    linarith
  exact ⟨hcov _ hCS, hcov _ hCS.runningIntersection⟩

/-- **Convex Mixture and Independent Product Closure for Composite-Null e-Processes**. -/
theorem eProcess_convexMixture_and_indepProduct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)} :
    (∀ {ι : Type*} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ},
      (∀ j ∈ s, 0 ≤ w j) → ∑ j ∈ s, w j ≤ 1 →
      (∀ j ∈ s, IsCompositeEProcess (E j) ℱ ℋ) →
      IsCompositeEProcess (fun n ω ↦ ∑ j ∈ s, w j * E j n ω) ℱ ℋ) ∧
    (∀ {E₁ E₂ : Ω → ℝ},
      (∀ P ∈ ℋ, E₁ ⟂ᵢ[P] E₂) →
      (∀ P ∈ ℋ, ProbabilityTheory.IsEVariable E₁ P) →
      (∀ P ∈ ℋ, ProbabilityTheory.IsEVariable E₂ P) →
      ∀ P ∈ ℋ, ProbabilityTheory.IsEVariable (E₁ * E₂) P) := by
  refine ⟨fun {ι s w E} hw_nn hw_sum hE P hP ↦ ?_, fun hind h₁ h₂ P hP ↦
    (h₁ P hP).mul_of_indepFun (hind P hP) (h₂ P hP)⟩
  rw [ProbabilityTheory.isEProcess_iff]
  refine ⟨fun n ↦ Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((hE j hj |>.isEProcess hP).stronglyAdapted n).const_mul (w j),
    fun n ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hae : ∀ᵐ ω ∂P, ∀ j ∈ s, 0 ≤ E j n ω :=
      (ae_ball_iff s.countable_toSet).mpr fun j hj ↦ (hE j hj |>.isEProcess hP).ae_nonneg n
    filter_upwards [hae] with ω hω
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw_nn j hj) (hω j hj)
  · have hEq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ ∑ j ∈ s, w j * E j n ω) τ) =
        fun ω ↦ ∑ j ∈ s, w j * {ω | τ ω ≠ ⊤}.indicator (stoppedValue (E j) τ) ω :=
      funext fun ω ↦ by
        by_cases h : τ ω ≠ ⊤
        · have hmem : ω ∈ {ω | τ ω ≠ ⊤} := h
          simp only [Set.indicator_of_mem hmem, stoppedValue]
        · have hnot : ω ∉ {ω | τ ω ≠ ⊤} := h
          simp only [Set.indicator_of_notMem hnot, mul_zero, Finset.sum_const_zero]
    rw [hEq]
    exact ProbabilityTheory.IsEVariable.sum_mul hw_nn hw_sum fun j hj ↦
      (hE j hj |>.isEProcess hP).isEVariable_stoppedValue_indicator hτ

-- Non-vacuity witness: a non-constant test supermartingale on `Bool` satisfies the anytime-valid
-- Type-I bound at `α = 1 / 2`.
example :
    Nontrivial Bool ∧
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ M 1 true ≠ M 1 false ∧
      ProbabilityTheory.IsTestSupermartingale M ℱ P ∧
      IsCompositeEProcess M ℱ {P} ∧
      P.real (anytimeTypeIEvent M (1 / 2 : ℝ)) ≤ 1 / 2 := by
  obtain ⟨hnt, P, ℱ, M, _, _, _, hP, hne, hTM, _, _, _, _, _, _⟩ :=
    ProbabilityTheory.exists_nontrivial_eProcess_hierarchy
  have hTS := hTM.isTestSupermartingale
  have hEp : ProbabilityTheory.IsEProcess M ℱ P := hTS.isEProcess
  exact ⟨hnt, P, ℱ, M, hP, hne, hTS, isCompositeEProcess_singleton_iff.mpr hEp,
    hEp.measureReal_exists_one_div_le (by norm_num)⟩

end VilleAnytimeValid

/-! ### Barber–Candès Knockoff+ Urn Supermartingale & Exact Finite-Sample FDR Control -/

section KnockoffUrnSupermartingale

/-- Exact equivalence between `Statistics.knockoffPlusSet` and `Statistics.knockoffSelection`. -/
theorem knockoffPlusSet_eq_knockoffSelection {ι : Type*} [Fintype ι] (q : ℝ) (w : ι → ℝ) :
    knockoffPlusSet q w = knockoffSelection q w := by
  classical
  ext i
  rw [mem_knockoffPlusSet_iff, mem_knockoffSelection_iff_exists]
  have hadm_eq : ∀ t : ℝ, t ∈ knockoffAdmissibleSet q w ↔
      t ∈ knockoffPositiveMags w ∧ knockoffRatio w t ≤ q := fun t ↦ by
    rw [mem_knockoffAdmissibleSet_iff, mem_knockoffCandidateSet_iff, mem_knockoffPositiveMags_iff,
      knockoffRatio_def, knockoffNegCount_eq_card_filter, knockoffPosCount_eq_card_filter]
  constructor
  · intro hi
    by_cases hne : (knockoffAdmissibleSet q w).Nonempty
    · rw [knockoffPlusThreshold_eq_coe_min' hne, EReal.coe_le_coe_iff] at hi
      have ht₀ := (hadm_eq _).mp (Finset.min'_mem _ hne)
      rw [mem_knockoffPositiveMags_iff] at ht₀
      rcases ht₀ with ⟨⟨ht₀_pos, k, hk⟩, hrat⟩
      exact ⟨k, hk.symm ▸ ht₀_pos, hk.symm ▸ hrat, hk.symm ▸ hi⟩
    · have htop := (knockoffPlusThreshold_eq_top_iff q w).mpr
        (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [htop] at hi
      exact absurd hi (not_le_of_gt (EReal.coe_lt_top (w i)))
  · rintro ⟨k, hk_pos, hk_rat, hle⟩
    have hmem : |w k| ∈ knockoffAdmissibleSet q w :=
      (hadm_eq _).mpr ⟨(mem_knockoffPositiveMags_iff w _).mpr ⟨hk_pos, k, rfl⟩, hk_rat⟩
    exact (knockoffPlusThreshold_le_of_mem_admissible hmem).trans (EReal.coe_le_coe_iff.mpr hle)

/-- Bidirectional equivalence between `Statistics.IsNullSignFlipInvariant` and
`Statistics.HasCondNullSignFlips` for measurable knockoff statistics. -/
theorem isNullSignFlipInvariant_iff_hasCondNullSignFlips {Ω ι : Type*} [MeasurableSpace Ω]
    (H₀ : Finset ι) {W : Ω → ι → ℝ} (hW : Measurable W) (μ : Measure Ω) :
    IsNullSignFlipInvariant H₀ W μ ↔ HasCondNullSignFlips H₀ W μ := by
  classical
  rw [isNullSignFlipInvariant_iff, hasCondNullSignFlips_iff_map_flipSigns H₀ hW]
  have hflip_eq : ∀ (T : Finset ι) (w : ι → ℝ), flipSignSubset T w = flipSigns T w :=
    fun T w ↦ funext fun j ↦ by rw [flipSignSubset_apply, flipSigns_apply]
  simp only [hflip_eq]

/-- Uniform probability measure on `Fin m → Bool` representing `m` independent fair coin flips
for the Barber–Candès backward urn supermartingale. -/
noncomputable def knockoffUrnMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  uniformOn Set.univ

/-- Characterization of `knockoffUrnMeasure` as `ProbabilityTheory.uniformOn Set.univ`. -/
theorem knockoffUrnMeasure_eq_uniformOn (m : ℕ) :
    knockoffUrnMeasure m = uniformOn (Set.univ : Set (Fin m → Bool)) := by
  rfl

/-- Explicit scaled counting-measure formula `((2 : ℝ≥0∞) ^ m)⁻¹ • Measure.count` for
`knockoffUrnMeasure m`. -/
theorem knockoffUrnMeasure_eq_smul_count (m : ℕ) :
    knockoffUrnMeasure m = ((2 : ℝ≥0∞) ^ m)⁻¹ • Measure.count := by
  ext s _
  rw [knockoffUrnMeasure_eq_uniformOn, uniformOn_univ, smul_apply, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, mul_comm]

/-- The uniform sign measure `knockoffUrnMeasure m` is a probability measure on `Fin m → Bool`. -/
theorem isProbabilityMeasure_knockoffUrnMeasure (m : ℕ) :
    IsProbabilityMeasure (knockoffUrnMeasure m) := by
  rw [knockoffUrnMeasure_eq_uniformOn]
  infer_instance

instance instIsProbabilityMeasureKnockoffUrnMeasure (m : ℕ) :
    IsProbabilityMeasure (knockoffUrnMeasure m) :=
  isProbabilityMeasure_knockoffUrnMeasure m

private lemma setIntegral_knockoffUrnMeasure (m : ℕ) (s : Set (Fin m → Bool))
    (f : (Fin m → Bool) → ℝ) :
    ∫ b in s, f b ∂(knockoffUrnMeasure m) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, s.indicator f b := by
  classical
  rw [knockoffUrnMeasure_eq_smul_count, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
  congr 1
  set S : Finset (Fin m → Bool) := Finset.univ.filter fun b ↦ b ∈ s
  have hS : (S : Set (Fin m → Bool)) = s := Set.ext fun b ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
  rw [← hS, MeasureTheory.setIntegral_finset S (Integrable.of_finite.integrableOn)]
  have hsum : ∑ b ∈ S, (Measure.count : Measure (Fin m → Bool)).real {b} • f b =
      ∑ b ∈ S, f b :=
    Finset.sum_congr rfl fun b _ ↦ by simp [Measure.real]
  rw [hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Set.indicator_apply, ← hS, Finset.mem_coe]

/-- Number of remaining positive signs (`true`) among indices `j ≥ k` in the Barber–Candès urn. -/
def knockoffUrnPosCount (m k : ℕ) (b : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = true).card

/-- Number of remaining negative signs (`false`) among indices `j ≥ k` in the Barber–Candès urn. -/
def knockoffUrnNegCount (m k : ℕ) (b : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = false).card

/-- Filter-cardinality expression for `knockoffUrnPosCount`. -/
theorem knockoffUrnPosCount_eq_card_filter (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnPosCount m k b =
      (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = true).card := by
  rfl

/-- Filter-cardinality expression for `knockoffUrnNegCount`. -/
theorem knockoffUrnNegCount_eq_card_filter (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnNegCount m k b =
      (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = false).card := by
  rfl

/-- Vanishing of `knockoffUrnPosCount` once `m ≤ k`. -/
@[simp]
theorem knockoffUrnPosCount_of_le {m k : ℕ} (hk : m ≤ k) (b : Fin m → Bool) :
    knockoffUrnPosCount m k b = 0 := by
  rw [knockoffUrnPosCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  exact absurd (lt_of_le_of_lt h.1 j.2) (not_lt_of_ge hk)

/-- Vanishing of `knockoffUrnNegCount` once `m ≤ k`. -/
@[simp]
theorem knockoffUrnNegCount_of_le {m k : ℕ} (hk : m ≤ k) (b : Fin m → Bool) :
    knockoffUrnNegCount m k b = 0 := by
  rw [knockoffUrnNegCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  exact absurd (lt_of_le_of_lt h.1 j.2) (not_lt_of_ge hk)

/-- One-step backward recurrence for `knockoffUrnPosCount`. -/
theorem knockoffUrnPosCount_succ (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnPosCount m (k + 1) b +
        (if hk : k < m then (if b ⟨k, hk⟩ = true then 1 else 0) else 0) =
      knockoffUrnPosCount m k b := by
  by_cases hk : k < m
  · simp only [hk, dite_true]
    have hsplit : (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = true) =
        (Finset.univ.filter fun j : Fin m ↦ k + 1 ≤ j.1 ∧ b j = true) ∪
        (if b ⟨k, hk⟩ = true then {⟨k, hk⟩} else ∅) := by
      ext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        cases hb : b ⟨k, hk⟩ <;> simp [hb]
      · have hge : k ≤ j.1 ↔ k + 1 ≤ j.1 := by
          have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
          omega
        split_ifs <;> simp [hjk, hge]
    rw [knockoffUrnPosCount_eq_card_filter, knockoffUrnPosCount_eq_card_filter, hsplit,
      Finset.card_union_of_disjoint]
    · cases b ⟨k, hk⟩ <;> simp
    · rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁
      split_ifs at hj₂
      · simp only [Finset.mem_singleton] at hj₂
        subst hj₂
        dsimp only at hj₁
        omega
      · exact absurd hj₂ (Finset.notMem_empty _)
  · have hle : m ≤ k := le_of_not_gt hk
    simp only [hk, dite_false, add_zero, knockoffUrnPosCount_of_le hle,
      knockoffUrnPosCount_of_le (Nat.le_succ_of_le hle)]

/-- Total remaining sign count `V⁺_k + V⁻_k = m - min k m`. -/
theorem knockoffUrnPosCount_add_negCount (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnPosCount m k b + knockoffUrnNegCount m k b = m - min k m := by
  rw [knockoffUrnPosCount_eq_card_filter, knockoffUrnNegCount_eq_card_filter,
    ← Finset.card_union_of_disjoint]
  · have hunion : (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = true) ∪
        (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 ∧ b j = false) =
        Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 :=
      Finset.ext fun j ↦ by cases h : b j <;> simp [h]
    rw [hunion]
    have hcard : (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1).card =
        (Finset.Ico (min k m) m).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨le_trans (min_le_left k m) (Finset.mem_filter.mp hj).2,
          j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ by
          have hr1 := (Finset.mem_Ico.mp hr).1
          have hr2 := (Finset.mem_Ico.mp hr).2
          have hkr : k ≤ r := by omega
          exact ⟨⟨r, hr2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩)
    rw [hcard, Nat.card_Ico]
  · rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rw [hj₁.2] at hj₂
    exact Bool.noConfusion hj₂.2

/-- Upper bound `knockoffUrnPosCount m k b ≤ m - min k m`. -/
theorem knockoffUrnPosCount_le (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnPosCount m k b ≤ m - min k m := by
  linarith [knockoffUrnPosCount_add_negCount m k b]

/-- Upper bound `knockoffUrnNegCount m k b ≤ m - min k m`. -/
theorem knockoffUrnNegCount_le (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnNegCount m k b ≤ m - min k m := by
  linarith [knockoffUrnPosCount_add_negCount m k b]

/-- Observable state at step `k` of the Barber–Candès backward urn: the first `k` signs
`b 0, ..., b (k - 1)` together with the remaining positive count `V⁺_k`. -/
def knockoffUrnObs (m k : ℕ) (b : Fin m → Bool) : (Fin m → Option Bool) × ℕ :=
  (fun j : Fin m ↦ if j.1 < k then some (b j) else none, knockoffUrnPosCount m k b)

/-- First coordinate of `knockoffUrnObs m k b` reveals signs at indices `j < k`. -/
@[simp]
theorem knockoffUrnObs_fst (m k : ℕ) (b : Fin m → Bool) (j : Fin m) :
    (knockoffUrnObs m k b).1 j = if j.1 < k then some (b j) else none := by
  rfl

/-- Second coordinate of `knockoffUrnObs m k b` is `knockoffUrnPosCount m k b`. -/
@[simp]
theorem knockoffUrnObs_snd (m k : ℕ) (b : Fin m → Bool) :
    (knockoffUrnObs m k b).2 = knockoffUrnPosCount m k b := by
  rfl

private def knockoffUrnStepProj (m k : ℕ) (y : (Fin m → Option Bool) × ℕ) :
    (Fin m → Option Bool) × ℕ :=
  (fun j : Fin m ↦ if j.1 < k then y.1 j else none,
   y.2 + if h : k < m then (if y.1 ⟨k, h⟩ = some true then 1 else 0) else 0)

private lemma knockoffUrnStepProj_comp (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnStepProj m k (knockoffUrnObs m (k + 1) b) = knockoffUrnObs m k b := by
  ext j
  · dsimp only [knockoffUrnStepProj]
    simp only [knockoffUrnObs_fst]
    split_ifs <;> first | rfl | omega
  · dsimp only [knockoffUrnStepProj]
    simp only [knockoffUrnObs_fst, knockoffUrnObs_snd]
    by_cases hk : k < m
    · simp only [hk, dite_true, Nat.lt_succ_self, ↓reduceIte, Option.some.injEq]
      have hrec := knockoffUrnPosCount_succ m k b
      simp only [hk, dite_true] at hrec
      exact hrec
    · simp only [hk, dite_false, add_zero]
      have hle : m ≤ k := le_of_not_gt hk
      rw [knockoffUrnPosCount_of_le hle, knockoffUrnPosCount_of_le (Nat.le_succ_of_le hle)]

/-- The Barber–Candès backward urn filtration `ℱ_k = σ(b_0, ..., b_{k-1}, V⁺_k)` on
`Fin m → Bool`. -/
def knockoffUrnFiltration (m : ℕ) : Filtration (Ω := Fin m → Bool) ℕ inferInstance where
  seq k := MeasurableSpace.comap (knockoffUrnObs m k) ⊤
  mono' := monotone_nat_of_le_succ fun k ↦ by
    have hcomp : knockoffUrnObs m k = knockoffUrnStepProj m k ∘ knockoffUrnObs m (k + 1) :=
      funext fun b ↦ (knockoffUrnStepProj_comp m k b).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ _ _ := MeasurableSet.of_discrete

/-- Level-`k` σ-algebra of `knockoffUrnFiltration m`. -/
theorem knockoffUrnFiltration_apply (m k : ℕ) :
    knockoffUrnFiltration m k = MeasurableSpace.comap (knockoffUrnObs m k) ⊤ := by
  rfl

/-- The Barber–Candès urn supermartingale ratio process `M_k = V⁺_k / (1 + V⁻_k)`. -/
noncomputable def knockoffUrnRatio (m k : ℕ) (b : Fin m → Bool) : ℝ :=
  (knockoffUrnPosCount m k b : ℝ) / (1 + (knockoffUrnNegCount m k b : ℝ))

/-- Pointwise evaluation of `knockoffUrnRatio`. -/
theorem knockoffUrnRatio_apply (m k : ℕ) (b : Fin m → Bool) :
    knockoffUrnRatio m k b =
      (knockoffUrnPosCount m k b : ℝ) / (1 + (knockoffUrnNegCount m k b : ℝ)) := by
  rfl

/-- Nonnegativity of the Barber–Candès urn ratio process `knockoffUrnRatio`. -/
theorem knockoffUrnRatio_nonneg (m k : ℕ) (b : Fin m → Bool) :
    0 ≤ knockoffUrnRatio m k b := by
  rw [knockoffUrnRatio_apply]
  positivity

/-- Vanishing of `knockoffUrnRatio m k` once all `m` coordinates are exhausted (`m ≤ k`). -/
@[simp]
theorem knockoffUrnRatio_eq_zero_of_ge (m : ℕ) {k : ℕ} (hk : m ≤ k) (b : Fin m → Bool) :
    knockoffUrnRatio m k b = 0 := by
  rw [knockoffUrnRatio_apply, knockoffUrnPosCount_of_le hk]
  simp only [Nat.cast_zero, zero_div]

/-- Adaptedness of `knockoffUrnRatio m` to the backward urn filtration `knockoffUrnFiltration m`. -/
theorem stronglyAdapted_knockoffUrnRatio (m : ℕ) :
    StronglyAdapted (knockoffUrnFiltration m) (knockoffUrnRatio m) := fun k ↦ by
  let g : ((Fin m → Option Bool) × ℕ) → ℝ := fun y ↦
    (y.2 : ℝ) / (1 + ((m - min k m - y.2 : ℕ) : ℝ))
  have hEq : knockoffUrnRatio m k = g ∘ knockoffUrnObs m k := funext fun b ↦ by
    dsimp only [g, Function.comp_apply]
    rw [knockoffUrnRatio_apply, knockoffUrnObs_snd]
    have hadd := knockoffUrnPosCount_add_negCount m k b
    rw [show knockoffUrnNegCount m k b = m - min k m - knockoffUrnPosCount m k b by omega]
  rw [hEq, knockoffUrnFiltration_apply]
  exact (Measurable.comp (mβ := ⊤) (fun _ _ ↦ trivial)
    (comap_measurable (knockoffUrnObs m k))).stronglyMeasurable

private lemma knockoffUrnObs_swap_tail {m k : ℕ} {j₁ j₂ : Fin m}
    (h₁ : k ≤ j₁.1) (h₂ : k ≤ j₂.1) (b : Fin m → Bool) :
    knockoffUrnObs m k (b ∘ Equiv.swap j₁ j₂) = knockoffUrnObs m k b := by
  ext j
  · simp only [knockoffUrnObs_fst, Function.comp_apply]
    split_ifs with hj
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)]
    · rfl
  · simp only [knockoffUrnObs_snd, knockoffUrnPosCount_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ Equiv.swap j₁ j₂ j) ?_
      (fun _ _ _ _ h ↦ (Equiv.swap j₁ j₂).injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_cases e₁ : j = j₁
      · subst e₁; simpa only [Equiv.swap_apply_left] using h₂
      · by_cases e₂ : j = j₂
        · subst e₂; simpa only [Equiv.swap_apply_right] using h₁
        · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]; exact hj.1
    · intro j hj
      refine ⟨Equiv.swap j₁ j₂ j, ?_, Equiv.swap_apply_self j₁ j₂ j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.swap_apply_self] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_cases e₁ : j = j₁
      · subst e₁; simpa only [Equiv.swap_apply_left] using h₂
      · by_cases e₂ : j = j₂
        · subst e₂; simpa only [Equiv.swap_apply_right] using h₁
        · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]; exact hj.1

private lemma knockoffUrn_fiber_pos_card_eq {m k : ℕ} (hk : k < m)
    (y : (Fin m → Option Bool) × ℕ) (j : Fin m) (hj : k ≤ j.1) :
    ((Finset.univ.filter fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y).filter
      fun b ↦ b j = true).card =
    ((Finset.univ.filter fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y).filter
      fun b ↦ b ⟨k, hk⟩ = true).card := by
  classical
  let j₀ : Fin m := ⟨k, hk⟩
  refine Finset.card_bij (fun b _ ↦ b ∘ Equiv.swap j₀ j)
    (fun b hb ↦ by
      have hb1 := (Finset.mem_filter.mp hb).1
      have hb2 : b j = true := (Finset.mem_filter.mp hb).2
      have hobs : knockoffUrnObs m k (b ∘ Equiv.swap j₀ j) = y := by
        rw [knockoffUrnObs_swap_tail (le_rfl : k ≤ j₀.1) hj b]
        exact (Finset.mem_filter.mp hb1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hobs⟩, ?_⟩
      change b (Equiv.swap j₀ j j₀) = true
      rw [Equiv.swap_apply_left, hb2])
    (fun _ _ _ _ h ↦ funext fun i ↦ by
      have hi := congrFun h (Equiv.swap j₀ j i)
      simpa only [Function.comp_apply, Equiv.swap_apply_self] using hi)
    (fun b hb ↦ by
      have hb1 := (Finset.mem_filter.mp hb).1
      have hb2 : b j₀ = true := (Finset.mem_filter.mp hb).2
      have hobs : knockoffUrnObs m k (b ∘ Equiv.swap j₀ j) = y := by
        rw [knockoffUrnObs_swap_tail (le_rfl : k ≤ j₀.1) hj b]
        exact (Finset.mem_filter.mp hb1).2
      exact ⟨b ∘ Equiv.swap j₀ j,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hobs⟩,
          by simp only [Function.comp_apply, Equiv.swap_apply_right, hb2]⟩,
        funext fun i ↦ by simp only [Function.comp_apply, Equiv.swap_apply_self]⟩)

private lemma knockoffUrn_fiber_doubleCount {m k : ℕ} (hk : k < m)
    (y : (Fin m → Option Bool) × ℕ) :
    let F := Finset.univ.filter fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y
    let Fpos := F.filter fun b ↦ b ⟨k, hk⟩ = true
    let Fneg := F.filter fun b ↦ b ⟨k, hk⟩ = false
    (m - k) * Fpos.card = y.2 * F.card ∧
    (m - k) * Fneg.card = (m - k - y.2) * F.card := by
  classical
  intro F Fpos Fneg
  have hmin : min k m = k := min_eq_left hk.le
  have hpos_c : ∀ b ∈ F, knockoffUrnPosCount m k b = y.2 := fun b hb ↦ by
    rw [← knockoffUrnObs_snd m k b, (Finset.mem_filter.mp hb).2]
  have htail : (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1).card = m - k := by
    have h1 := knockoffUrnPosCount_add_negCount m k (fun _ ↦ true)
    have h0 : knockoffUrnNegCount m k (fun _ ↦ true) = 0 := by
      rw [knockoffUrnNegCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      exact Bool.noConfusion h.2
    rw [h0, add_zero, hmin, knockoffUrnPosCount_eq_card_filter] at h1
    simpa only [and_true] using h1
  have hdouble : (m - k) * Fpos.card = y.2 * F.card := by
    calc (m - k) * Fpos.card
        = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            (F.filter fun b ↦ b j = true).card := by
          rw [Finset.sum_congr rfl fun j hj ↦
              knockoffUrn_fiber_pos_card_eq hk y j (Finset.mem_filter.mp hj).2,
            Finset.sum_const, smul_eq_mul, htail]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            ∑ b ∈ F, if b j = true then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.card_filter _ _
      _ = ∑ b ∈ F, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            if b j = true then 1 else 0 := Finset.sum_comm
      _ = ∑ _ ∈ F, y.2 := Finset.sum_congr rfl fun b hb ↦ by
          rw [← hpos_c b hb, knockoffUrnPosCount_eq_card_filter, Finset.card_filter,
            Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases h1 : k ≤ j.1 <;> by_cases h2 : b j = true <;> simp [h1, h2]
      _ = y.2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF_split : F = Fpos ∪ Fneg :=
    Finset.ext fun b ↦ by cases hb : b ⟨k, hk⟩ <;> simp [Fpos, Fneg, hb]
  have hF_disj : Disjoint Fpos Fneg := Finset.disjoint_left.mpr fun b h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'
    exact Bool.noConfusion h2'
  have hcard_split : F.card = Fpos.card + Fneg.card := by
    rw [hF_split, Finset.card_union_of_disjoint hF_disj]
  refine ⟨hdouble, ?_⟩
  by_cases hF : F.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hF
    have hy_le : y.2 ≤ m - k := by
      have hle := knockoffUrnPosCount_le m k b₀
      rwa [hpos_c b₀ hb₀, hmin] at hle
    have h1 : (m - k) * Fpos.card + (m - k) * Fneg.card = (m - k) * F.card := by
      rw [← mul_add, ← hcard_split]
    have h2 : y.2 * F.card + (m - k - y.2) * F.card = (m - k) * F.card := by
      rw [← add_mul, Nat.add_sub_of_le hy_le]
    omega
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    have hFne : Fneg = ∅ := Finset.filter_eq_empty_iff.mpr fun b hb ↦ by
      rw [hFe] at hb
      exact absurd hb (Finset.notMem_empty b)
    simp [hFe, hFne]

private lemma knockoffUrn_step_algebra {mk p q cF cPos cNeg : ℕ}
    (hmk : 0 < mk) (hpq : p + q = mk) (hq1 : 1 ≤ q)
    (hdPos : mk * cPos = p * cF) (hdNeg : mk * cNeg = q * cF) :
    (cPos : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ))) + (cNeg : ℝ) * ((p : ℝ) / (q : ℝ)) =
      (cF : ℝ) * ((p : ℝ) / (1 + (q : ℝ))) := by
  have hmk_r : (0 : ℝ) < (mk : ℝ) := by exact_mod_cast hmk
  have hd_pos : (mk : ℝ) * (cPos : ℝ) = (p : ℝ) * (cF : ℝ) := by exact_mod_cast hdPos
  have hd_neg : (mk : ℝ) * (cNeg : ℝ) = (q : ℝ) * (cF : ℝ) := by exact_mod_cast hdNeg
  have hpq_r : (p : ℝ) + (q : ℝ) = (mk : ℝ) := by exact_mod_cast hpq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have h1q_pos : (0 : ℝ) < 1 + (q : ℝ) := by positivity
  have hdiv : ((p : ℝ) - 1) / (1 + (q : ℝ)) + 1 = ((p : ℝ) + (q : ℝ)) / (1 + (q : ℝ)) := by
    rw [div_add_one h1q_pos.ne']
    ring
  apply mul_left_cancel₀ hmk_r.ne'
  calc (mk : ℝ) * ((cPos : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ))) +
        (cNeg : ℝ) * ((p : ℝ) / (q : ℝ)))
      = (p : ℝ) * (cF : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ))) +
        (q : ℝ) * (cF : ℝ) * ((p : ℝ) / (q : ℝ)) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hd_pos, hd_neg]
    _ = (p : ℝ) * (cF : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ))) + (cF : ℝ) * (p : ℝ) := by
        rw [mul_right_comm (q : ℝ) (cF : ℝ), mul_div_cancel₀ _ hq_pos.ne']
        ring
    _ = (cF : ℝ) * (p : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ)) + 1) := by ring
    _ = (cF : ℝ) * (p : ℝ) * (((p : ℝ) + (q : ℝ)) / (1 + (q : ℝ))) := by rw [hdiv]
    _ = ((p : ℝ) + (q : ℝ)) * ((cF : ℝ) * ((p : ℝ) / (1 + (q : ℝ)))) := by ring
    _ = (mk : ℝ) * ((cF : ℝ) * ((p : ℝ) / (1 + (q : ℝ)))) := by rw [hpq_r]

private lemma knockoffUrn_fiber_sum_succ_le (m k : ℕ) (y : (Fin m → Option Bool) × ℕ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y),
      knockoffUrnRatio m (k + 1) b ≤
    ∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y),
      knockoffUrnRatio m k b := by
  classical
  set F := Finset.univ.filter (fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y)
  by_cases hF : F = ∅
  · simp [hF]
  by_cases hk : k < m
  · -- Step 1: Partition the fiber `F` along coordinate `j₀ = ⟨k, hk⟩` and extract `p, q`.
    let j₀ : Fin m := ⟨k, hk⟩
    have hmin : min k m = k := min_eq_left hk.le
    have hpos_c : ∀ b ∈ F, knockoffUrnPosCount m k b = y.2 := fun b hb ↦ by
      rw [← knockoffUrnObs_snd m k b, (Finset.mem_filter.mp hb).2]
    set p : ℕ := y.2
    have hp_le : p ≤ m - k := by
      obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have hle := knockoffUrnPosCount_le m k b₀
      rwa [hpos_c b₀ hb₀, hmin] at hle
    set q : ℕ := m - k - p
    have hneg_c : ∀ b ∈ F, knockoffUrnNegCount m k b = q := fun b hb ↦ by
      have hadd := knockoffUrnPosCount_add_negCount m k b
      rw [hpos_c b hb, hmin] at hadd
      omega
    have hmk_pos : 0 < m - k := by omega
    set Fpos := F.filter fun b ↦ b j₀ = true
    set Fneg := F.filter fun b ↦ b j₀ = false
    have hF_split : F = Fpos ∪ Fneg :=
      Finset.ext fun b ↦ by cases hb : b j₀ <;> simp [Fpos, Fneg, hb]
    have hF_disj : Disjoint Fpos Fneg := Finset.disjoint_left.mpr fun b h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'
      exact Bool.noConfusion h2'
    -- Step 2: Relate `(k + 1)`-counts on `Fpos`/`Fneg` and fiber cardinalities via double counting.
    have hstep : ∀ b ∈ F,
        knockoffUrnPosCount m (k + 1) b + (if b j₀ = true then 1 else 0) = p ∧
        knockoffUrnPosCount m (k + 1) b + knockoffUrnNegCount m (k + 1) b = m - (k + 1) := by
      intro b hb
      have hrec := knockoffUrnPosCount_succ m k b
      simp only [hk, dite_true] at hrec
      have hadd' := knockoffUrnPosCount_add_negCount m (k + 1) b
      rw [min_eq_left (Nat.succ_le_of_lt hk)] at hadd'
      refine ⟨?_, hadd'⟩
      rw [← hpos_c b hb]
      exact hrec
    obtain ⟨hdouble, hdouble_neg⟩ := knockoffUrn_fiber_doubleCount hk y
    change (m - k) * Fpos.card = p * F.card at hdouble
    change (m - k) * Fneg.card = q * F.card at hdouble_neg
    have hrhs : ∑ b ∈ F, knockoffUrnRatio m k b = (F.card : ℝ) * ((p : ℝ) / (1 + (q : ℝ))) := by
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [knockoffUrnRatio_apply, hpos_c b hb, hneg_c b hb],
        Finset.sum_const, nsmul_eq_mul]
    rw [hrhs]
    conv_lhs => rw [hF_split, Finset.sum_union hF_disj]
    -- Step 3: Check the boundary cases `p = 0`, `q = 0`, and the interior identity `1 ≤ p, q`.
    by_cases hp0 : p = 0
    · have hFpos0 : Fpos = ∅ := Finset.card_eq_zero.mp <|
        (Nat.mul_eq_zero.mp (by rw [hp0, zero_mul] at hdouble; exact hdouble)).resolve_left
          hmk_pos.ne'
      have hsn : ∑ b ∈ Fneg, knockoffUrnRatio m (k + 1) b = 0 := Finset.sum_eq_zero fun b hb ↦ by
        have hs := (hstep b (Finset.mem_filter.mp hb).1).1
        have hbf := (Finset.mem_filter.mp hb).2
        rw [knockoffUrnRatio_apply, show knockoffUrnPosCount m (k + 1) b = 0 by
            simpa [hbf, hp0] using hs,
          Nat.cast_zero, zero_div]
      rw [hFpos0, Finset.sum_empty, zero_add, hsn, hp0]
      norm_num
    · by_cases hq0 : q = 0
      · have hFneg0 : Fneg.card = 0 :=
          (Nat.mul_eq_zero.mp
            (by rw [hq0, zero_mul] at hdouble_neg; exact hdouble_neg)).resolve_left hmk_pos.ne'
        have hFneg_e : Fneg = ∅ := Finset.card_eq_zero.mp hFneg0
        have hcard_split : F.card = Fpos.card + Fneg.card := by
          rw [hF_split, Finset.card_union_of_disjoint hF_disj]
        have hFpos_card : Fpos.card = F.card := by omega
        have hsp : ∑ b ∈ Fpos, knockoffUrnRatio m (k + 1) b =
            (Fpos.card : ℝ) * ((p - 1 : ℕ) : ℝ) := by
          have hterm : ∑ b ∈ Fpos, knockoffUrnRatio m (k + 1) b =
              ∑ _b ∈ Fpos, ((p - 1 : ℕ) : ℝ) := Finset.sum_congr rfl fun b hb ↦ by
            have hs := hstep b (Finset.mem_filter.mp hb).1
            have hbt : b j₀ = true := (Finset.mem_filter.mp hb).2
            simp only [hbt, ↓reduceIte] at hs
            rw [knockoffUrnRatio_apply, show knockoffUrnPosCount m (k + 1) b = p - 1 by omega,
              show knockoffUrnNegCount m (k + 1) b = 0 by omega, Nat.cast_zero, add_zero, div_one]
          rw [hterm, Finset.sum_const, nsmul_eq_mul]
        rw [hFneg_e, Finset.sum_empty, add_zero, hsp, hq0, hFpos_card]
        simp only [Nat.cast_zero, add_zero, div_one]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le p 1) (Nat.cast_nonneg _)
      · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
        have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hsp : ∑ b ∈ Fpos, knockoffUrnRatio m (k + 1) b =
            (Fpos.card : ℝ) * (((p : ℝ) - 1) / (1 + (q : ℝ))) := by
          have hterm : ∑ b ∈ Fpos, knockoffUrnRatio m (k + 1) b =
              ∑ _b ∈ Fpos, (((p : ℝ) - 1) / (1 + (q : ℝ))) := Finset.sum_congr rfl fun b hb ↦ by
            have hs := hstep b (Finset.mem_filter.mp hb).1
            have hbt : b j₀ = true := (Finset.mem_filter.mp hb).2
            simp only [hbt, ↓reduceIte] at hs
            rw [knockoffUrnRatio_apply, show knockoffUrnPosCount m (k + 1) b = p - 1 by omega,
              show knockoffUrnNegCount m (k + 1) b = q by omega, Nat.cast_sub hp1, Nat.cast_one]
          rw [hterm, Finset.sum_const, nsmul_eq_mul]
        have hsn : ∑ b ∈ Fneg, knockoffUrnRatio m (k + 1) b =
            (Fneg.card : ℝ) * ((p : ℝ) / (q : ℝ)) := by
          have hterm : ∑ b ∈ Fneg, knockoffUrnRatio m (k + 1) b =
              ∑ _b ∈ Fneg, ((p : ℝ) / (q : ℝ)) := Finset.sum_congr rfl fun b hb ↦ by
            have hs := hstep b (Finset.mem_filter.mp hb).1
            have hbf : b j₀ = false := (Finset.mem_filter.mp hb).2
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
            rw [knockoffUrnRatio_apply, show knockoffUrnPosCount m (k + 1) b = p by omega,
              show knockoffUrnNegCount m (k + 1) b = q - 1 by omega, Nat.cast_sub hq1, Nat.cast_one]
            ring_nf
          rw [hterm, Finset.sum_const, nsmul_eq_mul]
        rw [hsp, hsn]
        exact le_of_eq (knockoffUrn_step_algebra hmk_pos (by omega) hq1 hdouble hdouble_neg)
  · have hmk : m ≤ k := le_of_not_gt hk
    rw [Finset.sum_eq_zero fun b _ ↦ knockoffUrnRatio_eq_zero_of_ge m (Nat.le_succ_of_le hmk) b,
      Finset.sum_eq_zero fun b _ ↦ knockoffUrnRatio_eq_zero_of_ge m hmk b]

/-- **Barber–Candès Urn Supermartingale Theorem** (2015, Lemma 1):
The backward urn ratio process `M_k = V⁺_k / (1 + V⁻_k)` is a `MeasureTheory.Supermartingale`
with respect to `knockoffUrnFiltration m` under the uniform sign measure `knockoffUrnMeasure m`. -/
theorem supermartingale_knockoffUrnRatio (m : ℕ) :
    Supermartingale (knockoffUrnRatio m) (knockoffUrnFiltration m) (knockoffUrnMeasure m) := by
  refine supermartingale_of_setIntegral_succ_le (stronglyAdapted_knockoffUrnRatio m)
    (fun _ ↦ Integrable.of_finite) fun k s hs ↦ ?_
  classical
  -- Step 1: Unpack the `knockoffUrnFiltration m k`-measurable event as a preimage under
  -- `knockoffUrnObs m k`.
  rw [knockoffUrnFiltration_apply] at hs
  rcases hs with ⟨T, -, rfl⟩
  rw [setIntegral_knockoffUrnMeasure, setIntegral_knockoffUrnMeasure]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Step 2: Partition the preimage `A` into level fibers of `knockoffUrnObs m k` and compare
  -- fiberwise.
  set A : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun b : Fin m → Bool ↦ b ∈ knockoffUrnObs m k ⁻¹' T)
  have hind_eq : ∀ f : (Fin m → Bool) → ℝ,
      ∑ b : Fin m → Bool, (knockoffUrnObs m k ⁻¹' T).indicator f b = ∑ b ∈ A, f b := fun f ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Set.indicator_apply]
  rw [hind_eq, hind_eq]
  set Y : Finset ((Fin m → Option Bool) × ℕ) := A.image (knockoffUrnObs m k)
  have hpart : ∀ f : (Fin m → Bool) → ℝ,
      ∑ b ∈ A, f b =
        ∑ y ∈ Y, ∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ knockoffUrnObs m k b = y),
          f b := fun f ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := knockoffUrnObs m k)
      (fun b hb ↦ Finset.mem_image_of_mem _ hb)]
    refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_preimage]
    refine ⟨fun h ↦ h.2, fun hby ↦ ?_⟩
    rcases Finset.mem_image.mp hy with ⟨b', hb', hb'y⟩
    have hb'T : knockoffUrnObs m k b' ∈ T := (Finset.mem_filter.mp hb').2
    rw [hb'y] at hb'T
    exact ⟨by rw [hby]; exact hb'T, hby⟩
  rw [hpart (knockoffUrnRatio m (k + 1)), hpart (knockoffUrnRatio m k)]
  exact Finset.sum_le_sum fun y _ ↦ knockoffUrn_fiber_sum_succ_le m k y

private lemma card_filter_knockoffUrnPosCount_zero (m p : ℕ) :
    (Finset.univ.filter fun b : Fin m → Bool ↦ knockoffUrnPosCount m 0 b = p).card =
      m.choose p := by
  have hbij : (Finset.univ.filter fun b : Fin m → Bool ↦ knockoffUrnPosCount m 0 b = p).card =
      ((Finset.univ : Finset (Fin m)).powersetCard p).card :=
    Finset.card_bij (fun b _ ↦ Finset.univ.filter fun j : Fin m ↦ b j = true)
      (fun b hb ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa [knockoffUrnPosCount_eq_card_filter] using (Finset.mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ h ↦ funext fun j ↦ by
        have hmem := Finset.ext_iff.mp h j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all)
      (fun s hs ↦ ⟨fun j ↦ decide (j ∈ s), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, knockoffUrnPosCount_eq_card_filter]
        rw [show (Finset.univ.filter fun j : Fin m ↦ 0 ≤ j.1 ∧ decide (j ∈ s) = true) = s from
          Finset.ext fun j ↦ by simp, (Finset.mem_powersetCard.mp hs).2],
        Finset.ext fun j ↦ by simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Exact initial expectation of the Barber–Candès urn supermartingale:
`𝔼[V⁺_0 / (1 + V⁻_0)] = 1 - 2^{-m}` (hence strictly `< 1` and `≤ 1`). -/
theorem integral_knockoffUrnRatio_zero (m : ℕ) :
    ∫ b, knockoffUrnRatio m 0 b ∂(knockoffUrnMeasure m) = 1 - (2⁻¹ : ℝ) ^ m := by
  classical
  -- Step 1: Express the uniform expectation as `2^{-m}` times the fiber sum over `p = V⁺_0`.
  rw [← MeasureTheory.setIntegral_univ, setIntegral_knockoffUrnMeasure]
  simp only [Set.indicator_univ]
  have hsum_eq : ∑ b : Fin m → Bool, knockoffUrnRatio m 0 b =
      ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) * ((p : ℝ) / (1 + ((m - p : ℕ) : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := knockoffUrnPosCount m 0)
      (t := Finset.range (m + 1)) fun b _ ↦ Finset.mem_range.mpr <| by
        have hle := knockoffUrnPosCount_le m 0 b
        rw [Nat.zero_min, Nat.sub_zero] at hle
        omega]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hfiber_sum : ∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦
          knockoffUrnPosCount m 0 b = p), knockoffUrnRatio m 0 b =
        ∑ _b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ knockoffUrnPosCount m 0 b = p),
          ((p : ℝ) / (1 + ((m - p : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun b hb ↦ by
        have hp_eq := (Finset.mem_filter.mp hb).2
        have hadd := knockoffUrnPosCount_add_negCount m 0 b
        rw [Nat.zero_min, Nat.sub_zero] at hadd
        rw [knockoffUrnRatio_apply, hp_eq, show knockoffUrnNegCount m 0 b = m - p by omega]
    rw [hfiber_sum, Finset.sum_const, nsmul_eq_mul, card_filter_knockoffUrnPosCount_zero m p]
  -- Step 2: Evaluate the binomial sum using the absorption identity
  -- `binom(m, p + 1) * (p + 1) = binom(m, p) * (m - p)`.
  have htot_sum : ∑ b : Fin m → Bool, knockoffUrnRatio m 0 b = (2 : ℝ) ^ m - 1 := by
    rw [hsum_eq, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    have hterm : ∑ p ∈ Finset.range m,
        (m.choose (p + 1) : ℝ) * (((p + 1 : ℕ) : ℝ) / (1 + ((m - (p + 1) : ℕ) : ℝ))) =
        ∑ p ∈ Finset.range m, (m.choose p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p < m := Finset.mem_range.mp hp
      rw [show (1 : ℝ) + ((m - (p + 1) : ℕ) : ℝ) = ((m - p : ℕ) : ℝ) by
        exact_mod_cast (show 1 + (m - (p + 1)) = m - p by omega),
        mul_div_assoc', div_eq_iff (show ((m - p : ℕ) : ℝ) ≠ 0 by
          exact_mod_cast (show m - p ≠ 0 by omega))]
      exact_mod_cast (show m.choose (p + 1) * (p + 1) = m.choose p * (m - p) by
        linarith [Nat.choose_succ_right_eq m p])
    rw [hterm]
    have hsum_all : ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hsum_all
    linarith
  -- Step 3: Multiply by `2^{-m}` to conclude `1 - 2^{-m}`.
  rw [htot_sum, inv_pow]
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2m]

/-- **Barber–Candès Urn Optional-Stopping Bound**:
For any `knockoffUrnFiltration m`-stopping time `τ`, the stopped urn ratio has expectation at
most `1 - 2^{-m} ≤ 1`. -/
theorem knockoffUrn_stoppedRatio_integral_le_one (m : ℕ)
    {τ : (Fin m → Bool) → WithTop ℕ} (hτ : IsStoppingTime (knockoffUrnFiltration m) τ) :
    (∫ b in {b | τ b ≠ ⊤}, stoppedValue (knockoffUrnRatio m) τ b ∂(knockoffUrnMeasure m) ≤
      1 - (2⁻¹ : ℝ) ^ m) ∧
    (∀ N : ℕ, (∀ b, τ b ≤ N) →
      ∫ b, stoppedValue (knockoffUrnRatio m) τ b ∂(knockoffUrnMeasure m) ≤ 1 - (2⁻¹ : ℝ) ^ m ∧
      ∫ b, stoppedValue (knockoffUrnRatio m) τ b ∂(knockoffUrnMeasure m) ≤ 1) := by
  have hSM := supermartingale_knockoffUrnRatio m
  have hnn : ∀ k, 0 ≤ᵐ[knockoffUrnMeasure m] knockoffUrnRatio m k :=
    fun k ↦ ae_of_all _ (knockoffUrnRatio_nonneg m k)
  have hinit := integral_knockoffUrnRatio_zero m
  refine ⟨(hSM.setIntegral_stoppedValue_ne_top_le hnn hτ).trans_eq hinit, fun N hN ↦ ?_⟩
  have hle := (hSM.expected_stoppedValue_le hτ hN).trans_eq hinit
  exact ⟨hle, hle.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m])⟩

/-- **Barber–Candès Knockoff+ Supermartingale Exact Finite-Sample FDR Control** (2015, Theorem 1):
For any measurable knockoff statistic vector `W : Ω → ι → ℝ` satisfying null sign-flip invariance
(`IsNullSignFlipInvariant (trueNulls H μ) W μ`), the Knockoff+ filter controls:
1. the expected null supermartingale ratio at the data-dependent threshold `≤ 1`,
2. exact finite-sample false discovery rate `fdr H μ (knockoffSelection q ∘ W) ≤ q`,
3. equivalently `fdr H μ (knockoffPlusSet q ∘ W) ≤ q`, and
4. the sharp finite-sample bound `≤ q * (1 - 𝔼[2^{-#|H₀⁺|}])`. -/
theorem knockoffPlus_supermartingale_fdr_le_q {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (H : ι → Set (Measure Ω)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) (W : Ω → ι → ℝ) (hW : Measurable W)
    (h_inv : IsNullSignFlipInvariant (trueNulls H μ) W μ) :
    (∫ ω, nullRatioAtThreshold (trueNulls H μ) q (W ω) ∂μ ≤ 1) ∧
    fdr H μ (fun ω ↦ knockoffSelection q (W ω)) ≤ q ∧
    fdr H μ (fun ω ↦ knockoffPlusSet q (W ω)) ≤ q ∧
    fdr H μ (fun ω ↦ knockoffSelection q (W ω)) ≤
      q * (1 - ∫ ω, (2⁻¹ : ℝ) ^ #(nonzeroNulls (trueNulls H μ) (W ω)) ∂μ) := by
  have hFlips := (isNullSignFlipInvariant_iff_hasCondNullSignFlips (trueNulls H μ) hW μ).mp h_inv
  have hrat := integral_nullRatioAtThreshold_le_one (trueNulls H μ) q W hW μ h_inv
  have hfdr := fdr_knockoffSelection_le_of_isNullSignFlipInvariant H μ hq W hW h_inv
  have hbridge : (fun ω ↦ knockoffPlusSet q (W ω)) = fun ω ↦ knockoffSelection q (W ω) :=
    funext fun ω ↦ knockoffPlusSet_eq_knockoffSelection q (W ω)
  have hsharp : fdr H μ (fun ω ↦ knockoffSelection q (W ω)) ≤
      q * (1 - ∫ ω, (2⁻¹ : ℝ) ^ #(nonzeroNulls (trueNulls H μ) (W ω)) ∂μ) := by
    rw [← hbridge, fdr_eq_fdrSet]
    exact fdrSet_knockoffPlusSet_le_sharp (trueNulls H μ) hW hFlips hq
  exact ⟨hrat, hfdr, by rwa [hbridge], hsharp⟩

/-- Model-X Knockoff+ exact finite-sample FDR control corollary (Candès–Fan–Janson–Lv 2018). -/
theorem knockoffPlus_modelX_fdr_le_q {Ω ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (H : ι → Set (Measure Ω)) {X XTilde : Ω → ι → α} {Y : Ω → β}
    (hX : Measurable X) (hXTilde : Measurable XTilde) (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_mk : IsModelXKnockoff X XTilde Y hX μ)
    (h_null : ∀ j ∈ trueNulls H μ,
      (fun ω ↦ X ω j) ⟂ᵢ[(fun ω (k : {k : ι // k ≠ j}) ↦ X ω k.1),
        Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX; μ] Y)
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_stat : IsKnockoffStat w) {q : ℝ} (hq : 0 ≤ q) :
    fdr H μ (fun ω ↦ knockoffSelection q (w (X ω, XTilde ω) (Y ω))) ≤ q ∧
    fdr H μ (fun ω ↦ knockoffPlusSet q (w (X ω, XTilde ω) (Y ω))) ≤ q := by
  have hfdr := fdr_knockoffSelection_le_of_isModelXKnockoff H hX hXTilde hY μ h_mk h_null
    hw_stat hw_meas hq
  have hbridge : (fun ω ↦ knockoffPlusSet q (w (X ω, XTilde ω) (Y ω))) =
      fun ω ↦ knockoffSelection q (w (X ω, XTilde ω) (Y ω)) :=
    funext fun ω ↦ knockoffPlusSet_eq_knockoffSelection q _
  exact ⟨hfdr, by rwa [hbridge]⟩

-- Non-vacuity witness instantiating the `m = 2` Barber–Candès urn supermartingale
-- (`𝔼[M_0] = 3 / 4 = 1 - 2^{-2}`) and a sharp-signal Knockoff+ selection problem at `q = 1 / 2`.
example :
    (IsProbabilityMeasure (knockoffUrnMeasure 2) ∧
      Supermartingale (knockoffUrnRatio 2) (knockoffUrnFiltration 2) (knockoffUrnMeasure 2) ∧
      ∫ b, knockoffUrnRatio 2 0 b ∂(knockoffUrnMeasure 2) = 3 / 4) ∧
    (∃ (μ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ),
      HasCondNullSignFlips ({0} : Finset (Fin 2)) id μ ∧
      fdrSet ({0} : Finset (Fin 2)) μ (knockoffSelection (1 / 2 : ℝ)) = 1 / 4) := by
  refine ⟨⟨isProbabilityMeasure_knockoffUrnMeasure 2, supermartingale_knockoffUrnRatio 2,
    by rw [integral_knockoffUrnRatio_zero]; norm_num⟩,
    ⟨knockoffSharpSignalMeasure, inferInstance, knockoffWitness_sharpSignal.1, ?_⟩⟩
  have hbridge : knockoffSelection (1 / 2 : ℝ) =
      (knockoffPlusSet (1 / 2 : ℝ) : (Fin 2 → ℝ) → Finset (Fin 2)) :=
    funext fun w ↦ (knockoffPlusSet_eq_knockoffSelection (1 / 2 : ℝ) w).symm
  rw [hbridge]
  have hsharp := knockoffWitness_sharpSignal.2
  norm_num at hsharp ⊢
  exact hsharp

end KnockoffUrnSupermartingale

end PaperLib.Statistics.DecisionTheory
