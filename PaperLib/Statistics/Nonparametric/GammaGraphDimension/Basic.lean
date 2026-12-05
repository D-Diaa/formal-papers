/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.MeasureTheory.Geometric.EilenbergCoarea
public import PaperLib.Probability.EmpiricalProcess.MulticlassDimension

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale-Sensitive Graph Dimension, Pseudo-Cubes, and Realizable Regression

This module develops realizable Probably Approximately Correct (PAC) regression over `[0, 1]`
under absolute and squared losses together with the scale-sensitive $\gamma$-graph dimension and
$\gamma$-DS dimension, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Statistics.RegressionLoss`, `PaperLib.Statistics.regressionDisagreement`,
  `PaperLib.Statistics.absRisk`, `PaperLib.Statistics.sqRisk`,
  `PaperLib.Statistics.regressionRisk`, `PaperLib.Statistics.realizableDistributions`:
  regression risk functionals (`0`–`1` disagreement outer measure, absolute-loss risk, and
  squared-loss risk) and realizable probability measures on `𝒳 × unitInterval`.
* `PaperLib.Statistics.clipUnitInterval`: projection/clipping of `ℝ` onto `unitInterval`.
* `PaperLib.Statistics.IsRealizablePACLearner`, `PaperLib.Statistics.IsRealizablePACLearnable`,
  `PaperLib.Statistics.IsJointlyMeasurableRandRealizablePACLearner`,
  `PaperLib.Statistics.IsJointlyMeasurableRandRealizablePACLearnable`,
  `PaperLib.Statistics.IsUpperRandRealizablePACLearner`,
  `PaperLib.Statistics.IsUpperRandRealizablePACLearnable`: deterministic, jointly measurable
  randomized, and upper-integral randomized realizable PAC regression learnability.
* `PaperLib.Statistics.GammaGraphShatters`, `PaperLib.Statistics.gammaGraphDim`,
  `PaperLib.Statistics.MulticlassGraphShatters`, `PaperLib.Statistics.multiclassGraphDim`:
  scale-sensitive $\gamma$-graph shattering/dimension and multiclass graph shattering/dimension.
* `PaperLib.Statistics.IsGammaPseudoCube`, `PaperLib.Statistics.GammaDSShatters`,
  `PaperLib.Statistics.gammaDSDim`: scale-sensitive $\gamma$-pseudo-cubes and $\gamma$-DS
  dimension.

## Main results

* `PaperLib.Statistics.ae_eq_of_regressionDisagreement_eq_zero`,
  `PaperLib.Statistics.absRisk_eq_zero_iff_regressionDisagreement_eq_zero`,
  `PaperLib.Statistics.sqRisk_eq_zero_iff_regressionDisagreement_eq_zero`: zero-loss
  characterization under realizability.
* `PaperLib.Statistics.abs_clipUnitInterval_sub_le`,
  `PaperLib.Statistics.sq_clipUnitInterval_sub_le`: clipping contraction onto `unitInterval`.
* `PaperLib.Statistics.sqRisk_le_absRisk`, `PaperLib.Statistics.absRisk_le_sqrt_sqRisk`,
  `PaperLib.Statistics.isRealizablePACLearnable_sq_iff_abs`,
  `PaperLib.Statistics.isJointlyMeasurableRandRealizablePACLearnable_sq_iff_abs`,
  `PaperLib.Statistics.isUpperRandRealizablePACLearnable_sq_iff_abs`: risk comparison and
  equivalence of realizable regression PAC learnability under squared and absolute losses.
* `PaperLib.Statistics.exists_gammaGraphShatters_card_iff_tuple`: indexed tuple characterization
  of $\gamma$-graph shattering and distinctness of coordinates for $\gamma \ge 0$.
* `PaperLib.Statistics.gammaDSDim_le_gammaGraphDim`: universal inequality
  $\mathrm{DSdim}_\gamma(\mathcal{H}) \le \mathrm{Gdim}_\gamma(\mathcal{H})$.

## References

* B. K. Natarajan, *On learning sets and functions*, Machine Learning **4** (1989), no. 1, 67–97,
  `doi:10.1007/BF00114804`.
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 1999, `doi:10.1017/CBO9780511624216`.
* A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proc. 27th
  Conference on Learning Theory (COLT 2014), PMLR **35**, 287–316.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`,
  `ISBN 978-1-107-05713-5`.

## Tags

graph dimension, DS dimension, pseudo-cube, realizable PAC learning, regression
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.Statistics

/-! ### 1. Realizable Regression PAC Learnability and Loss Equivalence -/

section RegressionPAC

universe u v

/-- Regression loss selector (`abs` for absolute loss $|h(x) - y|$, `sq` for squared loss
$(h(x) - y)^2$). -/
inductive RegressionLoss : Type
  | abs : RegressionLoss
  | sq : RegressionLoss
  deriving DecidableEq

/-- The $0$–$1$ disagreement outer measure $D^*(\{(x, y) \in \mathcal{X} \times [0, 1] :
h(x) \neq y\})$ of a predictor $h : \mathcal{X} \to [0, 1]$ under a measure $D$. -/
@[expose] def regressionDisagreement {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) : ℝ :=
  D.real {p : 𝒳 × I | h p.fst ≠ p.snd}

/-- Unfolding lemma for `PaperLib.Statistics.regressionDisagreement`. -/
theorem regressionDisagreement_def {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) :
    regressionDisagreement D h = D.real {p : 𝒳 × I | h p.fst ≠ p.snd} :=
  rfl

/-- Absolute-loss risk $L_D^{\mathrm{abs}}(h) = \int |h(x) - y|\,\mathrm{d}D(x, y)$. -/
@[expose] def absRisk {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) : ℝ :=
  ∫ p : 𝒳 × I, |(h p.fst : ℝ) - p.snd| ∂D

/-- Unfolding lemma for `PaperLib.Statistics.absRisk`. -/
theorem absRisk_def {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) :
    absRisk D h = ∫ p : 𝒳 × I, |(h p.fst : ℝ) - p.snd| ∂D :=
  rfl

/-- Squared-loss risk $L_D^{\mathrm{sq}}(h) = \int (h(x) - y)^2\,\mathrm{d}D(x, y)$. -/
@[expose] def sqRisk {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) : ℝ :=
  ∫ p : 𝒳 × I, ((h p.fst : ℝ) - p.snd) ^ 2 ∂D

/-- Unfolding lemma for `PaperLib.Statistics.sqRisk`. -/
theorem sqRisk_def {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) :
    sqRisk D h = ∫ p : 𝒳 × I, ((h p.fst : ℝ) - p.snd) ^ 2 ∂D :=
  rfl

/-- Risk functional $L_D^\ell(h)$ parameterized by `RegressionLoss`. -/
@[expose] def regressionRisk {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (ℓ : RegressionLoss) (h : 𝒳 → I) : ℝ :=
  match ℓ with
  | .abs => absRisk D h
  | .sq => sqRisk D h

/-- Evaluation of `PaperLib.Statistics.regressionRisk` for absolute loss. -/
@[simp] theorem regressionRisk_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) :
    regressionRisk D .abs h = absRisk D h :=
  rfl

/-- Evaluation of `PaperLib.Statistics.regressionRisk` for squared loss. -/
@[simp] theorem regressionRisk_sq {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) (h : 𝒳 → I) :
    regressionRisk D .sq h = sqRisk D h :=
  rfl

/-- Family $\mathcal{D}_{\mathrm{real}}(\mathcal{H})$ of probability measures on
$\mathcal{X} \times [0, 1]$ realizable by $\mathcal{H}$. -/
@[expose] def realizableDistributions {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) : Set (Measure (𝒳 × I)) :=
  {D : Measure (𝒳 × I) | IsProbabilityMeasure D ∧ ∃ h ∈ ℋ, regressionDisagreement D h = 0}

/-- Membership characterization for `PaperLib.Statistics.realizableDistributions`. -/
theorem mem_realizableDistributions_iff {𝒳 : Type u} [MeasurableSpace 𝒳]
    {ℋ : Set (𝒳 → I)} {D : Measure (𝒳 × I)} :
    D ∈ realizableDistributions ℋ ↔
      IsProbabilityMeasure D ∧ ∃ h ∈ ℋ, regressionDisagreement D h = 0 :=
  Iff.rfl

private lemma measurable_abs_sub_unitInterval {𝒳 : Type u} [MeasurableSpace 𝒳]
    {h : 𝒳 → I} (hh : Measurable h) :
    Measurable fun p : 𝒳 × I ↦ |(h p.fst : ℝ) - p.snd| := by
  have h1 : Measurable fun p : 𝒳 × I ↦ (h p.fst : ℝ) :=
    continuous_subtype_val.measurable.comp (hh.comp measurable_fst)
  have h2 : Measurable fun p : 𝒳 × I ↦ (p.snd : ℝ) :=
    continuous_subtype_val.measurable.comp measurable_snd
  exact continuous_abs.measurable.comp (h1.sub h2)

private lemma measurable_sq_sub_unitInterval {𝒳 : Type u} [MeasurableSpace 𝒳]
    {h : 𝒳 → I} (hh : Measurable h) :
    Measurable fun p : 𝒳 × I ↦ ((h p.fst : ℝ) - p.snd) ^ 2 := by
  have h1 : Measurable fun p : 𝒳 × I ↦ (h p.fst : ℝ) :=
    continuous_subtype_val.measurable.comp (hh.comp measurable_fst)
  have h2 : Measurable fun p : 𝒳 × I ↦ (p.snd : ℝ) :=
    continuous_subtype_val.measurable.comp measurable_snd
  exact (h1.sub h2).pow_const 2

/-- Distance between two points of `unitInterval` is at most `1`. -/
theorem abs_sub_le_one_unitInterval (u v : I) : |(u : ℝ) - v| ≤ 1 := by
  have hu := u.property
  have hv := v.property
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private lemma sq_sub_le_one_unitInterval (u v : I) : ((u : ℝ) - v) ^ 2 ≤ 1 := by
  have h := abs_sub_le_one_unitInterval u v
  nlinarith [sq_abs ((u : ℝ) - v), abs_nonneg ((u : ℝ) - v)]

/-- Integrability of `|(h x : ℝ) - y|` under any probability measure on `𝒳 × unitInterval`
for measurable `h`. -/
theorem integrable_abs_sub_unitInterval {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    Integrable (fun p : 𝒳 × I ↦ |(h p.fst : ℝ) - p.snd|) D := by
  refine Integrable.of_bound (measurable_abs_sub_unitInterval hh).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun p ↦ by simpa using abs_sub_le_one_unitInterval (h p.fst) p.snd

private lemma integrable_sq_sub_unitInterval {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    Integrable (fun p : 𝒳 × I ↦ ((h p.fst : ℝ) - p.snd) ^ 2) D := by
  refine Integrable.of_bound (measurable_sq_sub_unitInterval hh).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_sub_le_one_unitInterval (h p.fst) p.snd

/-- Measurability of the disagreement set `{(x, y) : h x ≠ y}` for measurable
`h : 𝒳 → unitInterval`. -/
theorem measurableSet_disagreement_unitInterval {𝒳 : Type u} [MeasurableSpace 𝒳]
    {h : 𝒳 → I} (hh : Measurable h) :
    MeasurableSet {p : 𝒳 × I | h p.fst ≠ p.snd} := by
  have heq : {p : 𝒳 × I | h p.fst ≠ p.snd} =
      (fun p : 𝒳 × I ↦ (h p.fst : ℝ) - p.snd) ⁻¹' ({0}ᶜ) := by
    ext p
    simp [sub_eq_zero, Subtype.coe_inj]
  rw [heq]
  have hsub : Measurable fun p : 𝒳 × I ↦ (h p.fst : ℝ) - p.snd :=
    (continuous_subtype_val.measurable.comp (hh.comp measurable_fst)).sub
      (continuous_subtype_val.measurable.comp measurable_snd)
  exact (MeasurableSet.singleton (0 : ℝ)).compl.preimage hsub

/-- Zero $0$–$1$ disagreement outer measure implies $D$-a.e. agreement $h(x) = y$,
$D$-a.e. measurability of $(x, y) \mapsto h(x)$, and vanishing absolute and squared risks. -/
theorem ae_eq_of_regressionDisagreement_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I}
    (herr : regressionDisagreement D h = 0) :
    (∀ᵐ p ∂D, h p.fst = p.snd) ∧
      AEStronglyMeasurable (fun p : 𝒳 × I ↦ (h p.fst : ℝ)) D ∧
      absRisk D h = 0 ∧ sqRisk D h = 0 := by
  have hmeas0 : D {p : 𝒳 × I | h p.fst ≠ p.snd} = 0 := by
    rwa [regressionDisagreement_def, Measure.real,
      ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top D _)] at herr
  have hae : ∀ᵐ p ∂D, h p.fst = p.snd := by
    rw [ae_iff]
    simpa [not_not] using hmeas0
  have hae_meas : AEStronglyMeasurable (fun p : 𝒳 × I ↦ (h p.fst : ℝ)) D := by
    have hsnd : StronglyMeasurable (fun p : 𝒳 × I ↦ (p.snd : ℝ)) :=
      (continuous_subtype_val.measurable.comp measurable_snd).stronglyMeasurable
    refine hsnd.aestronglyMeasurable.congr ?_
    exact hae.mono fun p hp ↦ by simp [hp]
  have habs : absRisk D h = 0 := by
    rw [absRisk_def]
    refine integral_eq_zero_of_ae ?_
    exact hae.mono fun p hp ↦ by simp [hp]
  have hsq : sqRisk D h = 0 := by
    rw [sqRisk_def]
    refine integral_eq_zero_of_ae ?_
    exact hae.mono fun p hp ↦ by simp [hp]
  exact ⟨hae, hae_meas, habs, hsq⟩

/-- Vanishing disagreement outer measure implies vanishing absolute-loss risk. -/
theorem absRisk_eq_zero_of_regressionDisagreement_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I}
    (herr : regressionDisagreement D h = 0) : absRisk D h = 0 :=
  (ae_eq_of_regressionDisagreement_eq_zero D herr).2.2.1

/-- Vanishing disagreement outer measure implies vanishing squared-loss risk. -/
theorem sqRisk_eq_zero_of_regressionDisagreement_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I}
    (herr : regressionDisagreement D h = 0) : sqRisk D h = 0 :=
  (ae_eq_of_regressionDisagreement_eq_zero D herr).2.2.2

/-- For a measurable predictor $h : \mathcal{X} \to [0, 1]$, vanishing absolute-loss risk is
equivalent to vanishing $0$–$1$ disagreement outer measure. -/
theorem absRisk_eq_zero_iff_regressionDisagreement_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    absRisk D h = 0 ↔ regressionDisagreement D h = 0 := by
  constructor
  · intro habs
    have hint := integrable_abs_sub_unitInterval D hh
    have hae : (fun p : 𝒳 × I ↦ |(h p.fst : ℝ) - p.snd|) =ᵐ[D] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).mp habs
    have hae_eq : ∀ᵐ p ∂D, h p.fst = p.snd := by
      refine hae.mono fun p hp ↦ ?_
      simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero, Subtype.coe_inj] at hp
      exact hp
    rw [regressionDisagreement_def, Measure.real,
      ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top D _)]
    rw [ae_iff] at hae_eq
    simpa using hae_eq
  · exact absRisk_eq_zero_of_regressionDisagreement_eq_zero D

/-- For a measurable predictor $h : \mathcal{X} \to [0, 1]$, vanishing squared-loss risk is
equivalent to vanishing $0$–$1$ disagreement outer measure. -/
theorem sqRisk_eq_zero_iff_regressionDisagreement_eq_zero {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    sqRisk D h = 0 ↔ regressionDisagreement D h = 0 := by
  constructor
  · intro hsq
    have hint := integrable_sq_sub_unitInterval D hh
    have hae : (fun p : 𝒳 × I ↦ ((h p.fst : ℝ) - p.snd) ^ 2) =ᵐ[D] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hsq
    have hae_eq : ∀ᵐ p ∂D, h p.fst = p.snd := by
      refine hae.mono fun p hp ↦ ?_
      simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero, Subtype.coe_inj] at hp
      exact hp
    rw [regressionDisagreement_def, Measure.real,
      ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top D _)]
    rw [ae_iff] at hae_eq
    simpa using hae_eq
  · exact sqRisk_eq_zero_of_regressionDisagreement_eq_zero D

/-- Canonical clipping projection $\mathrm{clip}(z) = \min(1, \max(0, z))$ onto `unitInterval`. -/
@[expose] def clipUnitInterval (z : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one z

/-- Pointwise real value of `PaperLib.Statistics.clipUnitInterval`. -/
theorem clipUnitInterval_coe (z : ℝ) : (clipUnitInterval z : ℝ) = min 1 (max 0 z) := by
  rw [clipUnitInterval, Set.coe_projIcc]
  rcases le_total z 0 with hz0 | hz0
  · rw [max_eq_left hz0, min_eq_right zero_le_one,
      min_eq_right (hz0.trans zero_le_one), max_eq_left hz0]
  · rcases le_total z 1 with hz1 | hz1
    · rw [max_eq_right hz0, min_eq_right hz1, max_eq_right hz0]
    · rw [max_eq_right hz0, min_eq_left hz1, max_eq_right zero_le_one]

/-- Continuity of `PaperLib.Statistics.clipUnitInterval`. -/
@[continuity, fun_prop] theorem continuous_clipUnitInterval : Continuous clipUnitInterval :=
  continuous_projIcc (h := zero_le_one)

/-- Measurability of `PaperLib.Statistics.clipUnitInterval`. -/
@[fun_prop] theorem measurable_clipUnitInterval : Measurable clipUnitInterval :=
  continuous_clipUnitInterval.measurable

/-- Clipping contraction for absolute loss on `[0, 1]`. -/
theorem abs_clipUnitInterval_sub_le (z : ℝ) (y : I) :
    |(clipUnitInterval z : ℝ) - y| ≤ |z - y| := by
  rw [clipUnitInterval_coe]
  have hy0 : (0 : ℝ) ≤ y := y.property.1
  have hy1 : (y : ℝ) ≤ 1 := y.property.2
  rcases le_total z 0 with hz0 | hz0
  · rw [max_eq_left hz0, min_eq_right zero_le_one,
      abs_of_nonpos (sub_nonpos.mpr hy0), abs_of_nonpos (sub_nonpos.mpr (hz0.trans hy0))]
    linarith
  · rcases le_total z 1 with hz1 | hz1
    · rw [max_eq_right hz0, min_eq_right hz1]
    · rw [max_eq_right hz0, min_eq_left hz1,
        abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg (sub_nonneg.mpr (hy1.trans hz1))]
      linarith

/-- Clipping contraction for squared loss on `[0, 1]`. -/
theorem sq_clipUnitInterval_sub_le (z : ℝ) (y : I) :
    ((clipUnitInterval z : ℝ) - y) ^ 2 ≤ (z - y) ^ 2 := by
  have h := abs_clipUnitInterval_sub_le z y
  nlinarith [sq_abs ((clipUnitInterval z : ℝ) - y), sq_abs (z - (y : ℝ)),
    abs_nonneg ((clipUnitInterval z : ℝ) - y)]

/-- Deterministic realizable $(\varepsilon, \delta)$-PAC regression learner predicate. -/
@[expose] def IsRealizablePACLearner {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) (m : ℕ) (ε δ : ℝ)
    (A : (Fin m → 𝒳 × I) → (𝒳 → I)) : Prop :=
  (∀ S, Measurable (A S)) ∧
    ∀ D ∈ realizableDistributions ℋ,
      (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A S)} ≤ δ

/-- Unfolding lemma for `PaperLib.Statistics.IsRealizablePACLearner`. -/
theorem isRealizablePACLearner_def {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) (m : ℕ) (ε δ : ℝ)
    (A : (Fin m → 𝒳 × I) → (𝒳 → I)) :
    IsRealizablePACLearner ℋ ℓ m ε δ A =
      ((∀ S, Measurable (A S)) ∧
        ∀ D ∈ realizableDistributions ℋ,
          (Measure.pi fun _ : Fin m ↦ D).real
            {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A S)} ≤ δ) :=
  rfl

/-- Deterministic realizable regression PAC learnability of $\mathcal{H}$ under loss $\ell$. -/
@[expose] def IsRealizablePACLearnable {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (m : ℕ) (A : (Fin m → 𝒳 × I) → (𝒳 → I)), IsRealizablePACLearner ℋ ℓ m ε δ A

/-- Jointly measurable randomized realizable $(\varepsilon, \delta)$-PAC learner predicate. -/
@[expose] def IsJointlyMeasurableRandRealizablePACLearner {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (Q : Measure Ω)
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) (m : ℕ) (ε δ : ℝ)
    (A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)) : Prop :=
  Measurable (fun p : (Ω × (Fin m → 𝒳 × I)) × 𝒳 ↦ A p.fst.fst p.fst.snd p.snd) ∧
    ∀ D ∈ realizableDistributions ℋ,
      ∫ ω, (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A ω S)} ∂Q ≤ δ

/-- Jointly measurable randomized realizable PAC regression learnability of $\mathcal{H}$. -/
@[expose] def IsJointlyMeasurableRandRealizablePACLearnable {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (m : ℕ) (A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)),
      IsJointlyMeasurableRandRealizablePACLearner Q ℋ ℓ m ε δ A

/-- Upper-integral randomized realizable $(\varepsilon, \delta)$-PAC learner predicate without
joint measurability. -/
@[expose] def IsUpperRandRealizablePACLearner {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] (Q : Measure Ω)
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) (m : ℕ) (ε δ : ℝ)
    (A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)) : Prop :=
  (∀ ω S, Measurable (A ω S)) ∧
    ∀ D ∈ realizableDistributions ℋ,
      (upperLIntegral Q fun ω ↦
        (Measure.pi fun _ : Fin m ↦ D)
          {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A ω S)}).toReal ≤ δ

/-- Upper-integral randomized realizable PAC regression learnability of $\mathcal{H}$. -/
@[expose] def IsUpperRandRealizablePACLearnable {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) (ℓ : RegressionLoss) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (m : ℕ) (A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)),
      IsUpperRandRealizablePACLearner Q ℋ ℓ m ε δ A

/-- Pointwise inequality $L_D^{\mathrm{sq}}(h) \le L_D^{\mathrm{abs}}(h)$ on $[0, 1]$-valued
predictors. -/
theorem sqRisk_le_absRisk {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    sqRisk D h ≤ absRisk D h := by
  rw [sqRisk_def, absRisk_def]
  refine integral_mono (integrable_sq_sub_unitInterval D hh)
    (integrable_abs_sub_unitInterval D hh) fun p ↦ ?_
  have hle := abs_sub_le_one_unitInterval (h p.fst) p.snd
  calc
    ((h p.fst : ℝ) - p.snd) ^ 2 = |(h p.fst : ℝ) - p.snd| * |(h p.fst : ℝ) - p.snd| := by
      rw [← sq, sq_abs]
    _ ≤ 1 * |(h p.fst : ℝ) - p.snd| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = |(h p.fst : ℝ) - p.snd| := one_mul _

/-- Cauchy–Schwarz bound $L_D^{\mathrm{abs}}(h) \le \sqrt{L_D^{\mathrm{sq}}(h)}$ for probability
measures $D$. -/
theorem absRisk_le_sqrt_sqRisk {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {h : 𝒳 → I} (hh : Measurable h) :
    absRisk D h ≤ √(sqRisk D h) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [absRisk_def, sqRisk_def]
  let g : 𝒳 × I → ℝ := fun p ↦ |(h p.fst : ℝ) - p.snd|
  let μ : ℝ := ∫ p : 𝒳 × I, g p ∂D
  have hg_int : Integrable g D := integrable_abs_sub_unitInterval D hh
  have hg_sq_int : Integrable (fun p ↦ g p ^ 2) D := by
    simpa [g, sq_abs] using integrable_sq_sub_unitInterval D hh
  have hc_int : Integrable (fun _ : 𝒳 × I ↦ μ ^ 2) D := integrable_const _
  have hlin_int : Integrable (fun p : 𝒳 × I ↦ 2 * μ * g p) D := hg_int.const_mul (2 * μ)
  have hvar : 0 ≤ ∫ p : 𝒳 × I, (g p - μ) ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ p : 𝒳 × I, (g p - μ) ^ 2 ∂D =
      (∫ p : 𝒳 × I, g p ^ 2 ∂D) - 2 * μ * μ + μ ^ 2 := by
    calc
      ∫ p : 𝒳 × I, (g p - μ) ^ 2 ∂D
          = ∫ p : 𝒳 × I, ((g p ^ 2 - 2 * μ * g p) + μ ^ 2) ∂D := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        ring
      _ = (∫ p : 𝒳 × I, g p ^ 2 - 2 * μ * g p ∂D) + ∫ _ : 𝒳 × I, μ ^ 2 ∂D :=
        integral_add (hg_sq_int.sub hlin_int) hc_int
      _ = ((∫ p : 𝒳 × I, g p ^ 2 ∂D) - ∫ p : 𝒳 × I, 2 * μ * g p ∂D) + μ ^ 2 := by
        rw [integral_sub hg_sq_int hlin_int, integral_const]
        simp
      _ = (∫ p : 𝒳 × I, g p ^ 2 ∂D) - 2 * μ * μ + μ ^ 2 := by
        rw [integral_const_mul]
  rw [hexp] at hvar
  have hsq : μ ^ 2 ≤ ∫ p : 𝒳 × I, g p ^ 2 ∂D := by linarith
  simpa [μ, g, sq_abs] using hsq

private lemma failureSet_sq_subset_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ} {ε : ℝ}
    {A : (Fin m → 𝒳 × I) → (𝒳 → I)} (hA : ∀ S, Measurable (A S)) :
    {S : Fin m → 𝒳 × I | ε < sqRisk D (A S)} ⊆
      {S : Fin m → 𝒳 × I | ε < absRisk D (A S)} :=
  fun S hS ↦ lt_of_lt_of_le hS (sqRisk_le_absRisk D (hA S))

private lemma failureSet_abs_subset_sq {𝒳 : Type u} [MeasurableSpace 𝒳]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {A : (Fin m → 𝒳 × I) → (𝒳 → I)} (hA : ∀ S, Measurable (A S)) :
    {S : Fin m → 𝒳 × I | ε < absRisk D (A S)} ⊆
      {S : Fin m → 𝒳 × I | ε ^ 2 < sqRisk D (A S)} := by
  intro S hS
  have hS' : ε < absRisk D (A S) := hS
  have habs_pos : 0 ≤ absRisk D (A S) := hε.trans hS'.le
  have hcs := absRisk_le_sqrt_sqRisk D (hA S)
  have hsq : absRisk D (A S) ^ 2 ≤ sqRisk D (A S) := by
    calc
      absRisk D (A S) ^ 2 ≤ (√(sqRisk D (A S))) ^ 2 := pow_le_pow_left₀ habs_pos hcs 2
      _ = sqRisk D (A S) := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hε_sq : ε ^ 2 < absRisk D (A S) ^ 2 := by nlinarith
  exact lt_of_lt_of_le hε_sq hsq

private lemma measurable_absRisk_joint {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ}
    {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (hA : Measurable (fun p : (Ω × (Fin m → 𝒳 × I)) × 𝒳 ↦ A p.fst.fst p.fst.snd p.snd)) :
    Measurable (fun p : Ω × (Fin m → 𝒳 × I) ↦ absRisk D (A p.fst p.snd)) := by
  have hf : StronglyMeasurable
      (fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦
        |(A q.fst.fst q.fst.snd q.snd.fst : ℝ) - q.snd.snd|) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦
        (A q.fst.fst q.fst.snd q.snd.fst : ℝ) :=
      continuous_subtype_val.measurable.comp
        (hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have h2 : Measurable fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦ (q.snd.snd : ℝ) :=
      continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
    exact continuous_abs.measurable.comp (h1.sub h2)
  exact hf.integral_prod_right'.measurable

private lemma measurable_sqRisk_joint {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ}
    {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (hA : Measurable (fun p : (Ω × (Fin m → 𝒳 × I)) × 𝒳 ↦ A p.fst.fst p.fst.snd p.snd)) :
    Measurable (fun p : Ω × (Fin m → 𝒳 × I) ↦ sqRisk D (A p.fst p.snd)) := by
  have hf : StronglyMeasurable
      (fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦
        ((A q.fst.fst q.fst.snd q.snd.fst : ℝ) - q.snd.snd) ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦
        (A q.fst.fst q.fst.snd q.snd.fst : ℝ) :=
      continuous_subtype_val.measurable.comp
        (hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have h2 : Measurable fun q : (Ω × (Fin m → 𝒳 × I)) × (𝒳 × I) ↦ (q.snd.snd : ℝ) :=
      continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
    exact (h1.sub h2).pow_const 2
  exact hf.integral_prod_right'.measurable

private lemma measurable_failureProb_joint {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ} (ℓ : RegressionLoss) (η : ℝ)
    {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (hA : Measurable (fun p : (Ω × (Fin m → 𝒳 × I)) × 𝒳 ↦ A p.fst.fst p.fst.snd p.snd)) :
    Measurable (fun ω : Ω ↦
      (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → 𝒳 × I | η < regressionRisk D ℓ (A ω S)}) := by
  have hrisk : Measurable (fun p : Ω × (Fin m → 𝒳 × I) ↦ regressionRisk D ℓ (A p.fst p.snd)) := by
    cases ℓ with
    | abs => simpa using measurable_absRisk_joint D hA
    | sq => simpa using measurable_sqRisk_joint D hA
  have hset : MeasurableSet {p : Ω × (Fin m → 𝒳 × I) | η < regressionRisk D ℓ (A p.fst p.snd)} :=
    measurableSet_Ioi.preimage hrisk
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

private lemma integrable_failureProb_joint {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Measure (𝒳 × I)) [IsProbabilityMeasure D] {m : ℕ} (ℓ : RegressionLoss) (η : ℝ)
    {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (hA : Measurable (fun p : (Ω × (Fin m → 𝒳 × I)) × 𝒳 ↦ A p.fst.fst p.fst.snd p.snd)) :
    Integrable (fun ω : Ω ↦
      (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → 𝒳 × I | η < regressionRisk D ℓ (A ω S)}) Q := by
  refine Integrable.of_mem_Icc 0 1 (measurable_failureProb_joint D ℓ η hA).aemeasurable ?_
  refine Eventually.of_forall fun ω ↦ ⟨measureReal_nonneg, ?_⟩
  exact measureReal_mono (subset_univ _) |>.trans_eq (by simp)

/-- Every deterministic realizable $(\varepsilon, \delta)$-PAC learner under absolute loss is
also a realizable $(\varepsilon, \delta)$-PAC learner under squared loss with the same sample
size $m$. -/
theorem IsRealizablePACLearner.abs_to_sq {𝒳 : Type u} [MeasurableSpace 𝒳]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} {A : (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsRealizablePACLearner ℋ .abs m ε δ A) :
    IsRealizablePACLearner ℋ .sq m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  exact measureReal_mono (failureSet_sq_subset_abs D h.1)

/-- Every deterministic realizable $(\varepsilon^2, \delta)$-PAC learner under squared loss is a
realizable $(\varepsilon, \delta)$-PAC learner under absolute loss with the same sample size
$m$. -/
theorem IsRealizablePACLearner.sq_to_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) {A : (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsRealizablePACLearner ℋ .sq m (ε ^ 2) δ A) :
    IsRealizablePACLearner ℋ .abs m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  exact measureReal_mono (failureSet_abs_subset_sq D hε h.1)

/-- Every jointly measurable randomized realizable $(\varepsilon, \delta)$-PAC learner under
absolute loss is also one under squared loss with the same sample size $m$. -/
theorem IsJointlyMeasurableRandRealizablePACLearner.abs_to_sq {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsJointlyMeasurableRandRealizablePACLearner Q ℋ .abs m ε δ A) :
    IsJointlyMeasurableRandRealizablePACLearner Q ℋ .sq m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  have hAω : ∀ ω S, Measurable (A ω S) := fun ω S ↦
    h.1.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  refine integral_mono (integrable_failureProb_joint Q D .sq ε h.1)
    (integrable_failureProb_joint Q D .abs ε h.1) fun ω ↦ ?_
  exact measureReal_mono (failureSet_sq_subset_abs D (hAω ω))

/-- Every jointly measurable randomized realizable $(\varepsilon^2, \delta)$-PAC learner under
squared loss is a realizable $(\varepsilon, \delta)$-PAC learner under absolute loss with the same
sample size $m$. -/
theorem IsJointlyMeasurableRandRealizablePACLearner.sq_to_abs {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsJointlyMeasurableRandRealizablePACLearner Q ℋ .sq m (ε ^ 2) δ A) :
    IsJointlyMeasurableRandRealizablePACLearner Q ℋ .abs m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  have hAω : ∀ ω S, Measurable (A ω S) := fun ω S ↦
    h.1.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  refine integral_mono (integrable_failureProb_joint Q D .abs ε h.1)
    (integrable_failureProb_joint Q D .sq (ε ^ 2) h.1) fun ω ↦ ?_
  exact measureReal_mono (failureSet_abs_subset_sq D hε (hAω ω))

/-- Every upper-integral randomized realizable $(\varepsilon, \delta)$-PAC learner under absolute
loss is also one under squared loss with the same sample size $m$. -/
theorem IsUpperRandRealizablePACLearner.abs_to_sq {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsUpperRandRealizablePACLearner Q ℋ .abs m ε δ A) :
    IsUpperRandRealizablePACLearner Q ℋ .sq m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  have htop : upperLIntegral Q (fun ω ↦
      (Measure.pi fun _ : Fin m ↦ D) {S | ε < regressionRisk D .abs (A ω S)}) ≠ ⊤ := by
    have hle1 : upperLIntegral Q (fun ω ↦
        (Measure.pi fun _ : Fin m ↦ D) {S | ε < regressionRisk D .abs (A ω S)}) ≤
        upperLIntegral Q (fun _ ↦ 1) :=
      upperLIntegral_mono fun ω ↦ measure_mono (subset_univ _) |>.trans_eq (by simp)
    rw [upperLIntegral_const, measure_univ, mul_one] at hle1
    exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
  refine ENNReal.toReal_mono htop ?_
  exact upperLIntegral_mono fun ω ↦ measure_mono (failureSet_sq_subset_abs D (h.1 ω))

/-- Every upper-integral randomized realizable $(\varepsilon^2, \delta)$-PAC learner under squared
loss is a realizable $(\varepsilon, \delta)$-PAC learner under absolute loss with the same sample
size $m$. -/
theorem IsUpperRandRealizablePACLearner.sq_to_abs {𝒳 : Type u} {Ω : Type v}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℋ : Set (𝒳 → I)} {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) {A : Ω → (Fin m → 𝒳 × I) → (𝒳 → I)}
    (h : IsUpperRandRealizablePACLearner Q ℋ .sq m (ε ^ 2) δ A) :
    IsUpperRandRealizablePACLearner Q ℋ .abs m ε δ A := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  rcases hD with ⟨hP, hD_real⟩
  refine le_trans ?_ (h.2 D ⟨hP, hD_real⟩)
  have htop : upperLIntegral Q (fun ω ↦
      (Measure.pi fun _ : Fin m ↦ D) {S | ε ^ 2 < regressionRisk D .sq (A ω S)}) ≠ ⊤ := by
    have hle1 : upperLIntegral Q (fun ω ↦
        (Measure.pi fun _ : Fin m ↦ D) {S | ε ^ 2 < regressionRisk D .sq (A ω S)}) ≤
        upperLIntegral Q (fun _ ↦ 1) :=
      upperLIntegral_mono fun ω ↦ measure_mono (subset_univ _) |>.trans_eq (by simp)
    rw [upperLIntegral_const, measure_univ, mul_one] at hle1
    exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
  refine ENNReal.toReal_mono htop ?_
  exact upperLIntegral_mono fun ω ↦ measure_mono (failureSet_abs_subset_sq D hε (h.1 ω))

/-- Equivalence of deterministic realizable PAC learnability under squared and absolute losses. -/
theorem isRealizablePACLearnable_sq_iff_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) :
    IsRealizablePACLearnable ℋ .sq ↔ IsRealizablePACLearnable ℋ .abs := by
  constructor
  · intro hsq ε hε δ hδ
    have hε2 : ε ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hε.1, by nlinarith [hε.1, hε.2]⟩
    obtain ⟨m, A, hA⟩ := hsq (ε ^ 2) hε2 δ hδ
    exact ⟨m, A, hA.sq_to_abs hε.1.le⟩
  · intro habs ε hε δ hδ
    obtain ⟨m, A, hA⟩ := habs ε hε δ hδ
    exact ⟨m, A, hA.abs_to_sq⟩

/-- Equivalence of jointly measurable randomized realizable PAC learnability under squared and
absolute losses. -/
theorem isJointlyMeasurableRandRealizablePACLearnable_sq_iff_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) :
    IsJointlyMeasurableRandRealizablePACLearnable.{u, v} ℋ .sq ↔
      IsJointlyMeasurableRandRealizablePACLearnable.{u, v} ℋ .abs := by
  constructor
  · intro hsq ε hε δ hδ
    have hε2 : ε ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hε.1, by nlinarith [hε.1, hε.2]⟩
    obtain ⟨Ω, instΩ, Q, hQ, m, A, hA⟩ := hsq (ε ^ 2) hε2 δ hδ
    exact ⟨Ω, instΩ, Q, hQ, m, A, hA.sq_to_abs hε.1.le⟩
  · intro habs ε hε δ hδ
    obtain ⟨Ω, instΩ, Q, hQ, m, A, hA⟩ := habs ε hε δ hδ
    exact ⟨Ω, instΩ, Q, hQ, m, A, hA.abs_to_sq⟩

/-- Equivalence of upper-integral randomized realizable PAC learnability under squared and
absolute losses. -/
theorem isUpperRandRealizablePACLearnable_sq_iff_abs {𝒳 : Type u} [MeasurableSpace 𝒳]
    (ℋ : Set (𝒳 → I)) :
    IsUpperRandRealizablePACLearnable.{u, v} ℋ .sq ↔
      IsUpperRandRealizablePACLearnable.{u, v} ℋ .abs := by
  constructor
  · intro hsq ε hε δ hδ
    have hε2 : ε ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hε.1, by nlinarith [hε.1, hε.2]⟩
    obtain ⟨Ω, instΩ, Q, hQ, m, A, hA⟩ := hsq (ε ^ 2) hε2 δ hδ
    exact ⟨Ω, instΩ, Q, hQ, m, A, hA.sq_to_abs hε.1.le⟩
  · intro habs ε hε δ hδ
    obtain ⟨Ω, instΩ, Q, hQ, m, A, hA⟩ := habs ε hε δ hδ
    exact ⟨Ω, instΩ, Q, hQ, m, A, hA.abs_to_sq⟩

end RegressionPAC

/-! ### 2. Scale-Sensitive Graph Dimension and Scale-Sensitive DS Dimension -/

section Dimensions

universe u v

/-- A subset $W \subseteq \mathcal{X}$ is $\gamma$-graph shattered by $\mathcal{H} \subseteq
[0, 1]^{\mathcal{X}}$ if there exists a witness $f : \mathcal{X} \to [0, 1]$ such that every
$B \subseteq W$ is realized by some $h_B \in \mathcal{H}$ with $h_B = f$ on $W \setminus B$
and $|h_B(x) - f(x)| > \gamma$ on $B$. -/
@[expose] def GammaGraphShatters {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) (W : Set 𝒳) : Prop :=
  ∃ f : 𝒳 → I, ∀ B : Set 𝒳, B ⊆ W →
    ∃ h ∈ ℋ, (∀ x ∈ W \ B, h x = f x) ∧ (∀ x ∈ B, γ < |(h x : ℝ) - f x|)

/-- Unfolding lemma for `PaperLib.Statistics.GammaGraphShatters`. -/
theorem gammaGraphShatters_def {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) (W : Set 𝒳) :
    GammaGraphShatters ℋ γ W =
      (∃ f : 𝒳 → I, ∀ B : Set 𝒳, B ⊆ W →
        ∃ h ∈ ℋ, (∀ x ∈ W \ B, h x = f x) ∧ (∀ x ∈ B, γ < |(h x : ℝ) - f x|)) :=
  rfl

/-- Scale-sensitive $\gamma$-graph dimension $\mathrm{Gdim}_\gamma(\mathcal{H}) \in
\mathbb{N}_\infty$. -/
@[expose] def gammaGraphDim {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) : ℕ∞ :=
  sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) ''
    {W : Finset 𝒳 | GammaGraphShatters ℋ γ (W : Set 𝒳)})

/-- Unfolding lemma for `PaperLib.Statistics.gammaGraphDim`. -/
theorem gammaGraphDim_def {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) :
    gammaGraphDim ℋ γ =
      sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) ''
        {W : Finset 𝒳 | GammaGraphShatters ℋ γ (W : Set 𝒳)}) :=
  rfl

/-- Every $\gamma$-graph shattered finite set has cardinality at most `gammaGraphDim ℋ γ`. -/
theorem le_gammaGraphDim_of_shatters {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ} {W : Finset 𝒳}
    (hW : GammaGraphShatters ℋ γ (W : Set 𝒳)) :
    (W.card : ℕ∞) ≤ gammaGraphDim ℋ γ :=
  le_sSup ⟨W, hW, rfl⟩

/-- Characterization of `gammaGraphDim ℋ γ ≤ d` via finite shattered sets. -/
theorem gammaGraphDim_le_iff {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ} {d : ℕ} :
    gammaGraphDim ℋ γ ≤ (d : ℕ∞) ↔
      ∀ W : Finset 𝒳, GammaGraphShatters ℋ γ (W : Set 𝒳) → W.card ≤ d := by
  rw [gammaGraphDim_def, sSup_le_iff]
  constructor
  · intro h W hW
    exact Nat.cast_le.mp (h (W.card : ℕ∞) ⟨W, hW, rfl⟩)
  · rintro h _ ⟨W, hW, rfl⟩
    exact Nat.cast_le.mpr (h W hW)

/-- Any tuple $(x_1, \dots, x_n)$ witnessing indexed $\gamma$-graph shattering for $\gamma \ge 0$
has pairwise distinct coordinates. -/
theorem injective_of_gammaGraphTuple {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ} (hγ : 0 ≤ γ)
    {n : ℕ} {x : Fin n → 𝒳} {f : Fin n → I}
    (hshat : ∀ b : Fin n → Bool, ∃ h ∈ ℋ,
      ∀ i : Fin n, if b i = false then h (x i) = f i else γ < |(h (x i) : ℝ) - f i|) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨h0, _, hh0⟩ := hshat (fun _ ↦ false)
  have hf_eq : f i = f j := by
    have hi := hh0 i
    have hj := hh0 j
    simp only [↓reduceIte] at hi hj
    rw [← hi, ← hj, hij]
  let b' : Fin n → Bool := fun k ↦ decide (k = j)
  obtain ⟨h1, _, hh1⟩ := hshat b'
  have hi := hh1 i
  have hj := hh1 j
  have hbi : b' i = false := by simp [b', hne]
  have hbj : b' j = true := by simp [b']
  rw [hbi] at hi
  rw [hbj] at hj
  simp only [↓reduceIte, Bool.true_eq_false] at hi hj
  rw [hij, hf_eq] at hi
  rw [hi, sub_self, abs_zero] at hj
  linarith

/-- Indexed tuple characterization of $\gamma$-graph shattering of a finite set of cardinality $n$
when $\gamma \ge 0$. -/
theorem exists_gammaGraphShatters_card_iff_tuple {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ}
    (hγ : 0 ≤ γ) (n : ℕ) :
    (∃ W : Finset 𝒳, W.card = n ∧ GammaGraphShatters ℋ γ (W : Set 𝒳)) ↔
      ∃ (x : Fin n → 𝒳) (f : Fin n → I), ∀ b : Fin n → Bool, ∃ h ∈ ℋ,
        ∀ i : Fin n, if b i = false then h (x i) = f i else γ < |(h (x i) : ℝ) - f i| := by
  classical
  constructor
  · rintro ⟨W, hcard, f, hf⟩
    let e : Fin n ≃ W := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    let x : Fin n → 𝒳 := fun i ↦ (e i).1
    let fv : Fin n → I := fun i ↦ f (x i)
    refine ⟨x, fv, fun b ↦ ?_⟩
    let B : Set 𝒳 := {z | ∃ i : Fin n, b i = true ∧ x i = z}
    have hBW : B ⊆ (W : Set 𝒳) := by
      rintro z ⟨i, _, rfl⟩
      exact (e i).2
    obtain ⟨h, hh, hh_eq, hh_gt⟩ := hf B hBW
    refine ⟨h, hh, fun i ↦ ?_⟩
    cases hbi : b i with
    | false =>
      simp only [↓reduceIte]
      have hnot : x i ∉ B := by
        rintro ⟨j, hbj, hj⟩
        have heq : j = i := e.injective (Subtype.ext hj)
        subst heq
        simp [hbi] at hbj
      exact hh_eq (x i) ⟨(e i).2, hnot⟩
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hh_gt (x i) ⟨i, hbi, rfl⟩
  · rintro ⟨x, f, hshat⟩
    have hinj : Function.Injective x := injective_of_gammaGraphTuple hγ hshat
    let W : Finset 𝒳 := Finset.univ.image x
    have hcard : W.card = n := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
    let fw : 𝒳 → I := fun z ↦ if hz : ∃ i : Fin n, x i = z then f hz.choose else 0
    have hfw : ∀ i : Fin n, fw (x i) = f i := fun i ↦ by
      dsimp only [fw]
      split_ifs with hz
      · rw [hinj hz.choose_spec]
      · exact False.elim (hz ⟨i, rfl⟩)
    refine ⟨W, hcard, fw, fun B hBW ↦ ?_⟩
    let b : Fin n → Bool := fun i ↦ decide (x i ∈ B)
    obtain ⟨h, hh, hhi⟩ := hshat b
    refine ⟨h, hh, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases Finset.mem_image.mp hz.1 with ⟨i, _, rfl⟩
      have hbi : b i = false := by simp [b, hz.2]
      have := hhi i
      rw [hbi] at this
      simpa [hfw i] using this
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hBW hz)
      have hbi : b i = true := by simp [b, hz]
      have := hhi i
      rw [hbi] at this
      simpa [hfw i] using this

/-- Multiclass graph shattering of $W \subseteq \mathcal{X}$ by $\mathcal{H} \subseteq
\mathcal{Y}^{\mathcal{X}}$. -/
@[expose] def MulticlassGraphShatters {𝒳 : Type u} {𝒴 : Type v}
    (ℋ : Set (𝒳 → 𝒴)) (W : Set 𝒳) : Prop :=
  ∃ f : 𝒳 → 𝒴, ∀ B : Set 𝒳, B ⊆ W →
    ∃ h ∈ ℋ, (∀ x ∈ W \ B, h x = f x) ∧ (∀ x ∈ B, h x ≠ f x)

/-- Unfolding lemma for `PaperLib.Statistics.MulticlassGraphShatters`. -/
theorem multiclassGraphShatters_def {𝒳 : Type u} {𝒴 : Type v}
    (ℋ : Set (𝒳 → 𝒴)) (W : Set 𝒳) :
    MulticlassGraphShatters ℋ W =
      (∃ f : 𝒳 → 𝒴, ∀ B : Set 𝒳, B ⊆ W →
        ∃ h ∈ ℋ, (∀ x ∈ W \ B, h x = f x) ∧ (∀ x ∈ B, h x ≠ f x)) :=
  rfl

/-- Passing to a subset $V \subseteq W$ preserves `MulticlassGraphShatters`. -/
theorem MulticlassGraphShatters.mono_set {𝒳 : Type u} {𝒴 : Type v} {ℋ : Set (𝒳 → 𝒴)}
    {V W : Set 𝒳} (hVW : V ⊆ W) (hW : MulticlassGraphShatters ℋ W) :
    MulticlassGraphShatters ℋ V := by
  obtain ⟨f, hf⟩ := hW
  refine ⟨f, fun B hBV ↦ ?_⟩
  obtain ⟨h, hh, heq, hne⟩ := hf B (hBV.trans hVW)
  exact ⟨h, hh, fun x hx ↦ heq x ⟨hVW hx.1, hx.2⟩, hne⟩

/-- Multiclass graph dimension $\mathrm{Gdim}(\mathcal{H}) \in \mathbb{N}_\infty$. -/
@[expose] def multiclassGraphDim {𝒳 : Type u} {𝒴 : Type v} (ℋ : Set (𝒳 → 𝒴)) : ℕ∞ :=
  sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) ''
    {W : Finset 𝒳 | MulticlassGraphShatters ℋ (W : Set 𝒳)})

/-- Unfolding lemma for `PaperLib.Statistics.multiclassGraphDim`. -/
theorem multiclassGraphDim_def {𝒳 : Type u} {𝒴 : Type v} (ℋ : Set (𝒳 → 𝒴)) :
    multiclassGraphDim ℋ =
      sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) ''
        {W : Finset 𝒳 | MulticlassGraphShatters ℋ (W : Set 𝒳)}) :=
  rfl

/-- Characterization of `multiclassGraphDim ℋ ≤ d` via finite shattered sets. -/
theorem multiclassGraphDim_le_iff {𝒳 : Type u} {𝒴 : Type v} {ℋ : Set (𝒳 → 𝒴)} {d : ℕ} :
    multiclassGraphDim ℋ ≤ (d : ℕ∞) ↔
      ∀ W : Finset 𝒳, MulticlassGraphShatters ℋ (W : Set 𝒳) → W.card ≤ d := by
  rw [multiclassGraphDim_def, sSup_le_iff]
  constructor
  · intro h W hW
    exact Nat.cast_le.mp (h (W.card : ℕ∞) ⟨W, hW, rfl⟩)
  · rintro h _ ⟨W, hW, rfl⟩
    exact Nat.cast_le.mpr (h W hW)

/-- Passing to a subset $V \subseteq W$ preserves `GammaGraphShatters`. -/
theorem GammaGraphShatters.mono_set {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ}
    {V W : Set 𝒳} (hVW : V ⊆ W) (hW : GammaGraphShatters ℋ γ W) :
    GammaGraphShatters ℋ γ V := by
  obtain ⟨f, hf⟩ := hW
  refine ⟨f, fun B hBV ↦ ?_⟩
  obtain ⟨h, hh, heq, hgt⟩ := hf B (hBV.trans hVW)
  exact ⟨h, hh, fun x hx ↦ heq x ⟨hVW hx.1, hx.2⟩, hgt⟩

/-- Monotonicity of `gammaGraphDim` under class inclusion $\mathcal{H} \subseteq \mathcal{H}'$. -/
theorem gammaGraphDim_mono_class {𝒳 : Type u} {ℋ ℋ' : Set (𝒳 → I)} {γ : ℝ}
    (hsub : ℋ ⊆ ℋ') : gammaGraphDim ℋ γ ≤ gammaGraphDim ℋ' γ := by
  refine sSup_le_sSup fun _ ⟨W, hW, hcard⟩ ↦ ⟨W, ?_, hcard⟩
  obtain ⟨f, hf⟩ := hW
  exact ⟨f, fun B hBW ↦ let ⟨h, hh, h1, h2⟩ := hf B hBW; ⟨h, hsub hh, h1, h2⟩⟩

/-- Scale antitonicity of `GammaGraphShatters`. -/
theorem GammaGraphShatters.antitone_scale {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) {W : Set 𝒳} (hW : GammaGraphShatters ℋ γ₂ W) :
    GammaGraphShatters ℋ γ₁ W := by
  obtain ⟨f, hf⟩ := hW
  refine ⟨f, fun B hBW ↦ ?_⟩
  obtain ⟨h, hh, h1, h2⟩ := hf B hBW
  exact ⟨h, hh, h1, fun x hx ↦ hγ.trans_lt (h2 x hx)⟩

/-- Scale antitonicity of `gammaGraphDim`. -/
theorem gammaGraphDim_antitone_scale {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) : gammaGraphDim ℋ γ₂ ≤ gammaGraphDim ℋ γ₁ :=
  sSup_le_sSup fun _ ⟨W, hW, hcard⟩ ↦ ⟨W, hW.antitone_scale hγ, hcard⟩

/-- The empty class has $\gamma$-graph dimension $0$ at every scale $\gamma \in \mathbb{R}$. -/
@[simp] theorem gammaGraphDim_empty {𝒳 : Type u} (γ : ℝ) :
    gammaGraphDim (∅ : Set (𝒳 → I)) γ = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← Nat.cast_zero, gammaGraphDim_le_iff]
  rintro W ⟨f, hf⟩
  obtain ⟨h, hh, _⟩ := hf ∅ (empty_subset _)
  exact False.elim (notMem_empty _ hh)

/-- For $\gamma \ge 1$, no nonempty set is $\gamma$-graph shattered. -/
theorem not_gammaGraphShatters_of_one_le {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ}
    (hγ : 1 ≤ γ) {W : Set 𝒳} (hW : W.Nonempty) : ¬ GammaGraphShatters ℋ γ W := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hxW⟩ := hW
  obtain ⟨h, _, _, hgt⟩ := hf {x} (singleton_subset_iff.mpr hxW)
  have h1 := hgt x rfl
  have hle := abs_sub_le_one_unitInterval (h x) (f x)
  linarith

/-- For $\gamma \ge 1$, `gammaGraphDim ℋ γ = 0`. -/
theorem gammaGraphDim_eq_zero_of_one_le {𝒳 : Type u} (ℋ : Set (𝒳 → I)) {γ : ℝ}
    (hγ : 1 ≤ γ) : gammaGraphDim ℋ γ = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← Nat.cast_zero, gammaGraphDim_le_iff]
  intro W hW
  by_cases hne : W.Nonempty
  · exact False.elim (not_gammaGraphShatters_of_one_le hγ hne hW)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- At scale $\gamma = 0$, $\gamma$-graph shattering coincides with multiclass graph shattering
for $\mathcal{Y} = [0, 1]$. -/
theorem gammaGraphShatters_zero_iff {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {W : Set 𝒳} :
    GammaGraphShatters ℋ 0 W ↔ MulticlassGraphShatters ℋ W := by
  constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, fun B hBW ↦ ?_⟩
  · obtain ⟨h, hh, h1, h2⟩ := hf B hBW
    refine ⟨h, hh, h1, fun x hx hEq ↦ ?_⟩
    have := h2 x hx
    simp [hEq] at this
  · obtain ⟨h, hh, h1, h2⟩ := hf B hBW
    refine ⟨h, hh, h1, fun x hx ↦ ?_⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne (h2 x hx)))

/-- At scale $\gamma = 0$, `gammaGraphDim ℋ 0` equals `multiclassGraphDim ℋ`. -/
theorem gammaGraphDim_zero {𝒳 : Type u} (ℋ : Set (𝒳 → I)) :
    gammaGraphDim ℋ 0 = multiclassGraphDim ℋ := by
  simp only [gammaGraphDim_def, multiclassGraphDim_def, gammaGraphShatters_zero_iff]

/-- A nonempty finite set $P \subseteq [0, 1]^W$ is a $\gamma$-pseudo-cube on $W$ if every
$g \in P$ admits an $x$-neighbor $g' \in P$ for every $x \in W$ with $|g'(x) - g(x)| > \gamma$
and $g'(y) = g(y)$ for all $y \in W \setminus \{x\}$. -/
@[expose] def IsGammaPseudoCube {𝒳 : Type u} (γ : ℝ) (W : Finset 𝒳)
    (P : Finset (W → I)) : Prop :=
  P.Nonempty ∧ ∀ g ∈ P, ∀ x : W, ∃ g' ∈ P,
    (∀ y : W, y ≠ x → g' y = g y) ∧ γ < |(g' x : ℝ) - g x|

/-- Unfolding lemma for `PaperLib.Statistics.IsGammaPseudoCube`. -/
theorem isGammaPseudoCube_def {𝒳 : Type u} (γ : ℝ) (W : Finset 𝒳)
    (P : Finset (W → I)) :
    IsGammaPseudoCube γ W P =
      (P.Nonempty ∧ ∀ g ∈ P, ∀ x : W, ∃ g' ∈ P,
        (∀ y : W, y ≠ x → g' y = g y) ∧ γ < |(g' x : ℝ) - g x|) :=
  rfl

/-- Scale-sensitive $\gamma$-DS shattering of a finite set $W \subseteq \mathcal{X}$ by
$\mathcal{H} \subseteq [0, 1]^{\mathcal{X}}$. -/
@[expose] def GammaDSShatters {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) (W : Finset 𝒳) : Prop :=
  ∃ P : Finset (W → I), IsGammaPseudoCube γ W P ∧
    (↑P : Set (W → I)) ⊆ (fun (h : 𝒳 → I) (x : W) ↦ h x.1) '' ℋ

/-- Unfolding lemma for `PaperLib.Statistics.GammaDSShatters`. -/
theorem gammaDSShatters_def {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) (W : Finset 𝒳) :
    GammaDSShatters ℋ γ W =
      (∃ P : Finset (W → I), IsGammaPseudoCube γ W P ∧
        (↑P : Set (W → I)) ⊆ (fun (h : 𝒳 → I) (x : W) ↦ h x.1) '' ℋ) :=
  rfl

/-- Scale-sensitive $\gamma$-DS dimension $\mathrm{DSdim}_\gamma(\mathcal{H}) \in
\mathbb{N}_\infty$. -/
@[expose] def gammaDSDim {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) : ℕ∞ :=
  sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) '' {W : Finset 𝒳 | GammaDSShatters ℋ γ W})

/-- Unfolding lemma for `PaperLib.Statistics.gammaDSDim`. -/
theorem gammaDSDim_def {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) :
    gammaDSDim ℋ γ =
      sSup ((fun W : Finset 𝒳 ↦ (W.card : ℕ∞)) '' {W : Finset 𝒳 | GammaDSShatters ℋ γ W}) :=
  rfl

/-- Every $\gamma$-DS shattered finite set has cardinality at most `gammaDSDim ℋ γ`. -/
theorem le_gammaDSDim_of_shatters {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ} {W : Finset 𝒳}
    (hW : GammaDSShatters ℋ γ W) : (W.card : ℕ∞) ≤ gammaDSDim ℋ γ :=
  le_sSup ⟨W, hW, rfl⟩

/-- Characterization of `gammaDSDim ℋ γ ≤ d` via finite shattered sets. -/
theorem gammaDSDim_le_iff {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ} {d : ℕ} :
    gammaDSDim ℋ γ ≤ (d : ℕ∞) ↔
      ∀ W : Finset 𝒳, GammaDSShatters ℋ γ W → W.card ≤ d := by
  rw [gammaDSDim_def, sSup_le_iff]
  constructor
  · intro h W hW
    exact Nat.cast_le.mp (h (W.card : ℕ∞) ⟨W, hW, rfl⟩)
  · rintro h _ ⟨W, hW, rfl⟩
    exact Nat.cast_le.mpr (h W hW)

/-- At scale $\gamma = 0$, $0$-pseudo-cubes coincide with `ProbabilityTheory.IsPseudoCube`. -/
theorem isGammaPseudoCube_zero_iff {𝒳 : Type u} {W : Finset 𝒳}
    {P : Finset (W → I)} :
    IsGammaPseudoCube 0 W P ↔ IsPseudoCube P := by
  rw [isGammaPseudoCube_def, isPseudoCube_def]
  constructor <;> rintro ⟨hP, hstep⟩ <;> refine ⟨hP, fun g hg x ↦ ?_⟩
  · obtain ⟨g', hg', hagree, hgt⟩ := hstep g hg x
    refine ⟨g', hg', fun hEq ↦ ?_, hagree⟩
    simp [hEq] at hgt
  · obtain ⟨g', hg', hne, hagree⟩ := hstep g hg x
    exact ⟨g', hg', hagree, abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne hne))⟩

/-- At scale $\gamma = 0$, $0$-DS shattering coincides with `ProbabilityTheory.DSShatters`. -/
theorem gammaDSShatters_zero_iff {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {W : Finset 𝒳} :
    GammaDSShatters ℋ 0 W ↔ DSShatters ℋ W := by
  simp only [gammaDSShatters_def, dsShatters_def, isGammaPseudoCube_zero_iff]

/-- At scale $\gamma = 0$, `gammaDSDim ℋ 0` coincides with `ProbabilityTheory.dsDim ℋ`. -/
theorem gammaDSDim_zero {𝒳 : Type u} (ℋ : Set (𝒳 → I)) :
    gammaDSDim ℋ 0 = dsDim ℋ := by
  simp only [gammaDSDim_def, dsDim_def, gammaDSShatters_zero_iff]

/-- Every $\gamma$-DS shattered finite subset $W$ is $\gamma$-graph shattered by $\mathcal{H}$. -/
theorem GammaDSShatters.to_gammaGraphShatters {𝒳 : Type u} {ℋ : Set (𝒳 → I)} {γ : ℝ}
    {W : Finset 𝒳} (hW : GammaDSShatters ℋ γ W) :
    GammaGraphShatters ℋ γ (W : Set 𝒳) := by
  classical
  obtain ⟨P, ⟨⟨g0, hg0⟩, hstep⟩, hP_sub⟩ := hW
  let f : 𝒳 → I := fun x ↦ if hx : x ∈ W then g0 ⟨x, hx⟩ else 0
  refine ⟨f, fun B hBW ↦ ?_⟩
  let Bf : Finset 𝒳 := W.filter (· ∈ B)
  have hBf_eq : (Bf : Set 𝒳) = B := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Bf]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hBW hx, hx⟩⟩
  have hBf_sub : ∀ x ∈ Bf, x ∈ W := fun x hx ↦ (Finset.mem_filter.mp hx).1
  have hex : ∀ (S : Finset 𝒳), (∀ x ∈ S, x ∈ W) →
      ∃ g ∈ P, (∀ y : W, y.1 ∉ S → g y = g0 y) ∧
        (∀ y : W, y.1 ∈ S → γ < |(g y : ℝ) - g0 y|) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨g0, hg0, fun _ _ ↦ rfl, fun y hy ↦ by simp at hy⟩
    | @insert x S hxS ih =>
      intro hSW
      obtain ⟨gprev, hgprev, hagree, hgt⟩ := ih fun z hz ↦ hSW z (Finset.mem_insert_of_mem hz)
      have hxW : x ∈ W := hSW x (Finset.mem_insert_self x S)
      obtain ⟨gnext, hgnext, hnext_eq, hnext_gt⟩ := hstep gprev hgprev ⟨x, hxW⟩
      refine ⟨gnext, hgnext, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hyx : y.1 ≠ x := fun h ↦ hy (h ▸ Finset.mem_insert_self x S)
        have hyS : y.1 ∉ S := fun h ↦ hy (Finset.mem_insert_of_mem h)
        have hysub : y ≠ ⟨x, hxW⟩ := fun h ↦ hyx (congrArg Subtype.val h)
        rw [hnext_eq y hysub, hagree y hyS]
      · rcases Finset.mem_insert.mp hy with hyx | hyS
        · have hysub : y = ⟨x, hxW⟩ := Subtype.ext hyx
          subst hysub
          have hprev0 : gprev ⟨x, hxW⟩ = g0 ⟨x, hxW⟩ := hagree ⟨x, hxW⟩ hxS
          simpa [hprev0] using hnext_gt
        · have hyx : y.1 ≠ x := fun h ↦ hxS (h ▸ hyS)
          have hysub : y ≠ ⟨x, hxW⟩ := fun h ↦ hyx (congrArg Subtype.val h)
          rw [hnext_eq y hysub]
          exact hgt y hyS
  obtain ⟨gk, hgk, hagree, hgt⟩ := hex Bf hBf_sub
  obtain ⟨h, hh, hh_eq⟩ := hP_sub hgk
  refine ⟨h, hh, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxBf : x ∉ Bf := by
      rw [← Finset.mem_coe, hBf_eq]
      exact hx.2
    have hval : h x = gk ⟨x, hx.1⟩ := congrFun hh_eq ⟨x, hx.1⟩
    rw [hval, hagree ⟨x, hx.1⟩ hxBf]
    dsimp only [f]
    split_ifs with hxW'
    · rfl
    · exact False.elim (hxW' hx.1)
  · have hxW : x ∈ W := hBW hx
    have hxBf : x ∈ Bf := by
      rw [← Finset.mem_coe, hBf_eq]
      exact hx
    have hval : h x = gk ⟨x, hxW⟩ := congrFun hh_eq ⟨x, hxW⟩
    rw [hval]
    have hgt' := hgt ⟨x, hxW⟩ hxBf
    dsimp only [f]
    split_ifs
    exact hgt'

/-- For every $\mathcal{H} \subseteq [0, 1]^{\mathcal{X}}$ and every $\gamma \in \mathbb{R}$,
$\mathrm{DSdim}_\gamma(\mathcal{H}) \le \mathrm{Gdim}_\gamma(\mathcal{H})$. -/
theorem gammaDSDim_le_gammaGraphDim {𝒳 : Type u} (ℋ : Set (𝒳 → I)) (γ : ℝ) :
    gammaDSDim ℋ γ ≤ gammaGraphDim ℋ γ :=
  sSup_le_sSup fun _ ⟨W, hW, hcard⟩ ↦ ⟨W, hW.to_gammaGraphShatters, hcard⟩

end Dimensions

end PaperLib.Statistics
