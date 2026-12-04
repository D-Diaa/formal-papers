/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.MutualInformation.UsableInformation.Basic
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Predictive V-Entropy, Predictive V-Information, and Shannon Recovery

This module develops extended and real-valued predictive $\mathcal{V}$-entropy, predictive
$\mathcal{V}$-information (both unconditional and conditional), the log-utility reduction from
generalized $\mathcal{V}$-information (for probability-mass-function and density-valued decoders),
and finite-alphabet recovery of Shannon entropy, conditional Shannon entropy, and Shannon mutual
information. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.negLogMass`: extended nonnegative negative log-likelihood
  $\ell(q, y) = (-\log q(y))_+ \in [0, \infty]$.
* `PaperLib.InformationTheory.ePredVEntropyBase`, `PaperLib.InformationTheory.ePredVEntropy`,
  `PaperLib.InformationTheory.predVEntropyBase`, `PaperLib.InformationTheory.predVEntropy`,
  `PaperLib.InformationTheory.predVInfo`: extended and real-valued unconditional predictive
  $\mathcal{V}$-entropies and predictive $\mathcal{V}$-information.
* `PaperLib.InformationTheory.eCondPredVEntropyBase`,
  `PaperLib.InformationTheory.eCondPredVEntropy`,
  `PaperLib.InformationTheory.condPredVEntropyBase`,
  `PaperLib.InformationTheory.condPredVEntropy`,
  `PaperLib.InformationTheory.condPredVInfo`: extended and real-valued conditional predictive
  $\mathcal{V}$-entropies and conditional predictive $\mathcal{V}$-information.

## Main results

* `PaperLib.InformationTheory.negLogMass_apply_of_ne_zero`,
  `PaperLib.InformationTheory.negLogMass_apply_zero`,
  `PaperLib.InformationTheory.negLogMass_ne_top_iff`,
  `PaperLib.InformationTheory.toReal_negLogMass`: evaluation, finiteness, and real projection of
  `negLogMass`.
* `PaperLib.InformationTheory.ePredVEntropyBase_anti`,
  `PaperLib.InformationTheory.ePredVEntropy_anti`,
  `PaperLib.InformationTheory.predVEntropyBase_anti`,
  `PaperLib.InformationTheory.predVEntropy_anti`,
  `PaperLib.InformationTheory.eCondPredVEntropyBase_anti`,
  `PaperLib.InformationTheory.eCondPredVEntropy_anti`,
  `PaperLib.InformationTheory.condPredVEntropyBase_anti`,
  `PaperLib.InformationTheory.condPredVEntropy_anti`: antitonicity in the predictive family.
* `PaperLib.InformationTheory.ePredVEntropy_le_ePredVEntropyBase`,
  `PaperLib.InformationTheory.predVInfo_nonneg`,
  `PaperLib.InformationTheory.eCondPredVEntropy_le_eCondPredVEntropyBase`,
  `PaperLib.InformationTheory.condPredVInfo_nonneg`,
  `PaperLib.InformationTheory.ePredVEntropy_eq_ePredVEntropyBase_of_prod`,
  `PaperLib.InformationTheory.predVInfo_eq_zero_of_prod`,
  `PaperLib.InformationTheory.ePredVEntropy_eq_ePredVEntropyBase_of_prod_countable`,
  `PaperLib.InformationTheory.predVInfo_eq_zero_of_prod_countable`,
  `PaperLib.InformationTheory.eCondPredVEntropy_eq_eCondPredVEntropyBase_of_prod`,
  `PaperLib.InformationTheory.condPredVInfo_eq_zero_of_prod`: optional-ignorance bounds and
  vanishing under product probability measures.
* `PaperLib.InformationTheory.genVUtilityBase_log_eq_neg_predVEntropyBase`,
  `PaperLib.InformationTheory.genVUtility_log_eq_neg_predVEntropy`,
  `PaperLib.InformationTheory.genVInfo_log_eq_predVInfo`,
  `PaperLib.InformationTheory.condGenVUtilityBase_log_eq_neg_condPredVEntropyBase`,
  `PaperLib.InformationTheory.condGenVUtility_log_eq_neg_condPredVEntropy`,
  `PaperLib.InformationTheory.condGenVInfo_log_eq_condPredVInfo`,
  `PaperLib.InformationTheory.condGenVUtilityBase_log_density_eq`,
  `PaperLib.InformationTheory.condGenVUtility_log_density_eq`,
  `PaperLib.InformationTheory.condGenVInfo_log_density_eq`,
  `PaperLib.InformationTheory.exists_condGenVInfo_log_density_pos`: log-utility reductions from
  generalized $\mathcal{V}$-information and positive log-density separation on `Bool`.
* `PaperLib.InformationTheory.ePredVEntropyBase_univ_eq_shannonEntropy`,
  `PaperLib.InformationTheory.predVEntropyBase_univ_eq_shannonEntropyReal`,
  `PaperLib.InformationTheory.ePredVEntropy_univ_eq_ofReal_condEntropyReal`,
  `PaperLib.InformationTheory.predVEntropy_univ_eq_condEntropyReal`,
  `PaperLib.InformationTheory.predVInfo_univ_eq_toReal_mutualInfo`,
  `PaperLib.InformationTheory.exists_predVInfo_bool_pos_and_zero`,
  `PaperLib.InformationTheory.exists_predVInfo_bool_restricted_zero`: finite-alphabet Shannon
  recovery and Boolean separation results.

## References

* Y. Xu, S. Zhao, J. Song, R. Stewart, and S. Ermon, *A Theory of Usable Information Under
  Computational Constraints*, International Conference on Learning Representations (ICLR) (2020),
  Sections 2–3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, Ch. 2, doi:10.1002/047174882X, ISBN 978-0-471-24195-9.
* C. E. Shannon, *A Mathematical Theory of Communication* (1948), *The Bell System Technical
  Journal* 27, no. 3, 379–423, Part I, Section 6, doi:10.1002/j.1538-7305.1948.tb01338.x.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 4,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

predictive V-entropy, predictive V-information, usable information, optional ignorance,
log-loss, cross-entropy, Shannon entropy, mutual information
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal BigOperators

namespace PaperLib.InformationTheory

/-! ### Extended negative log-likelihood -/

section NegLogMass

/-- Extended-real negative log-likelihood $\ell(q(y)) = -\log q(y) \in [0, \infty]$ of an
outcome $y \in Y$ under a PMF $q \in \mathcal{P}(Y)$, with $\ell(0) = \infty$. -/
noncomputable def negLogMass {Y : Type*} (q : PMF Y) (y : Y) : ℝ≥0∞ :=
  (-ENNReal.log (q y)).toENNReal

/-- Definitional unfolding of `negLogMass`. -/
theorem negLogMass_def {Y : Type*} (q : PMF Y) (y : Y) :
    negLogMass q y = (-ENNReal.log (q y)).toENNReal := by rfl

/-- Evaluation of `negLogMass q y` at a positive-mass outcome `q y ≠ 0`. -/
@[simp]
theorem negLogMass_apply_of_ne_zero {Y : Type*} (q : PMF Y) {y : Y} (hq : q y ≠ 0) :
    negLogMass q y = ENNReal.ofReal (-Real.log (q y).toReal) := by
  rw [negLogMass_def, ENNReal.log_pos_real hq (q.apply_ne_top y), ← EReal.coe_neg,
    EReal.real_coe_toENNReal]

/-- Evaluation of `negLogMass q y` at a zero-mass outcome `q y = 0`. -/
@[simp]
theorem negLogMass_apply_zero {Y : Type*} (q : PMF Y) {y : Y} (hq : q y = 0) :
    negLogMass q y = ∞ := by
  rw [negLogMass_def, hq, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

/-- `negLogMass q y` is finite if and only if `q y ≠ 0`. -/
theorem negLogMass_ne_top_iff {Y : Type*} (q : PMF Y) (y : Y) :
    negLogMass q y ≠ ∞ ↔ q y ≠ 0 := by
  by_cases hq : q y = 0 <;> simp [hq]

/-- Real coercion `(negLogMass q y).toReal` agrees with `-Real.log (q y).toReal` everywhere. -/
theorem toReal_negLogMass {Y : Type*} (q : PMF Y) (y : Y) :
    (negLogMass q y).toReal = -Real.log (q y).toReal := by
  by_cases hq : q y = 0
  · simp [hq]
  · have hnn : 0 ≤ -Real.log (q y).toReal := neg_nonneg.2 <|
      Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y))
    rw [negLogMass_apply_of_ne_zero q hq, ENNReal.toReal_ofReal hnn]

private lemma measurable_neg_toENNReal_ereal :
    Measurable (fun x : EReal ↦ (-x).toENNReal) := by
  refine EReal.measurable_of_measurable_real ?_
  have h : (fun p : ℝ ↦ (-(p : EReal)).toENNReal) = fun p : ℝ ↦ ENNReal.ofReal (-p) :=
    funext fun p ↦ by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [h]
  exact ENNReal.measurable_ofReal.comp measurable_neg

private lemma measurable_negLogMass_comp {α Y : Type*} [MeasurableSpace α]
    {g : α → PMF Y} {h : α → Y} (hgh : Measurable fun a ↦ g a (h a)) :
    Measurable fun a ↦ negLogMass (g a) (h a) :=
  measurable_neg_toENNReal_ereal.comp (ENNReal.measurable_log.comp hgh)

end NegLogMass

/-! ### Predictive V-entropy and predictive V-information -/

section Definitions

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Extended baseline predictive $\mathcal{V}$-entropy
$H^{\infty}_{\mathcal{V}}(Y \mid \varnothing)$. -/
noncomputable def ePredVEntropyBase (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) : ℝ≥0∞ :=
  ⨅ f ∈ V, ∫⁻ p : Y × Z, negLogMass (f none) p.1 ∂μ

/-- Definitional unfolding of `ePredVEntropyBase`. -/
theorem ePredVEntropyBase_def (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) :
    ePredVEntropyBase μ V = ⨅ f ∈ V, ∫⁻ p : Y × Z, negLogMass (f none) p.1 ∂μ := by rfl

/-- Extended informed predictive $\mathcal{V}$-entropy $H^{\infty}_{\mathcal{V}}(Y \mid Z)$. -/
noncomputable def ePredVEntropy (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) : ℝ≥0∞ :=
  ⨅ f ∈ V, ∫⁻ p : Y × Z, negLogMass (f (some p.2)) p.1 ∂μ

/-- Definitional unfolding of `ePredVEntropy`. -/
theorem ePredVEntropy_def (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) :
    ePredVEntropy μ V = ⨅ f ∈ V, ∫⁻ p : Y × Z, negLogMass (f (some p.2)) p.1 ∂μ := by rfl

/-- Real-valued baseline predictive $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid \varnothing)$. -/
noncomputable def predVEntropyBase (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) : ℝ :=
  (ePredVEntropyBase μ V).toReal

/-- Definitional unfolding of `predVEntropyBase`. -/
theorem predVEntropyBase_def (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) :
    predVEntropyBase μ V = (ePredVEntropyBase μ V).toReal := by rfl

/-- Real-valued informed predictive $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid Z)$. -/
noncomputable def predVEntropy (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) : ℝ :=
  (ePredVEntropy μ V).toReal

/-- Definitional unfolding of `predVEntropy`. -/
theorem predVEntropy_def (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) :
    predVEntropy μ V = (ePredVEntropy μ V).toReal := by rfl

/-- Predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Z \to Y) =
H_{\mathcal{V}}(Y \mid \varnothing) - H_{\mathcal{V}}(Y \mid Z)$. -/
noncomputable def predVInfo (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) : ℝ :=
  predVEntropyBase μ V - predVEntropy μ V

/-- Definitional unfolding of `predVInfo`. -/
theorem predVInfo_def (μ : Measure (Y × Z)) (V : Set (Option Z → PMF Y)) :
    predVInfo μ V = predVEntropyBase μ V - predVEntropy μ V := by rfl

/-- Extended conditional baseline predictive $\mathcal{V}$-entropy
$H^{\infty}_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def eCondPredVEntropyBase (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) : ℝ≥0∞ :=
  ⨅ f ∈ V, ∫⁻ p : X × (Y × Z), negLogMass (f (p.1, none)) p.2.1 ∂μ

/-- Definitional unfolding of `eCondPredVEntropyBase`. -/
theorem eCondPredVEntropyBase_def (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) :
    eCondPredVEntropyBase μ V =
      ⨅ f ∈ V, ∫⁻ p : X × (Y × Z), negLogMass (f (p.1, none)) p.2.1 ∂μ := by rfl

/-- Extended conditional informed predictive $\mathcal{V}$-entropy
$H^{\infty}_{\mathcal{V}}(Y \mid X, Z)$. -/
noncomputable def eCondPredVEntropy (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) : ℝ≥0∞ :=
  ⨅ f ∈ V, ∫⁻ p : X × (Y × Z), negLogMass (f (p.1, some p.2.2)) p.2.1 ∂μ

/-- Definitional unfolding of `eCondPredVEntropy`. -/
theorem eCondPredVEntropy_def (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) :
    eCondPredVEntropy μ V =
      ⨅ f ∈ V, ∫⁻ p : X × (Y × Z), negLogMass (f (p.1, some p.2.2)) p.2.1 ∂μ := by rfl

/-- Real-valued conditional baseline predictive $\mathcal{V}$-entropy
$H_{\mathcal{V}}(Y \mid X)$. -/
noncomputable def condPredVEntropyBase (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) : ℝ :=
  (eCondPredVEntropyBase μ V).toReal

/-- Definitional unfolding of `condPredVEntropyBase`. -/
theorem condPredVEntropyBase_def (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) :
    condPredVEntropyBase μ V = (eCondPredVEntropyBase μ V).toReal := by rfl

/-- Real-valued conditional informed predictive $\mathcal{V}$-entropy
$H_{\mathcal{V}}(Y \mid X, Z)$. -/
noncomputable def condPredVEntropy (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) : ℝ :=
  (eCondPredVEntropy μ V).toReal

/-- Definitional unfolding of `condPredVEntropy`. -/
theorem condPredVEntropy_def (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) :
    condPredVEntropy μ V = (eCondPredVEntropy μ V).toReal := by rfl

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Z \to Y \mid X) =
H_{\mathcal{V}}(Y \mid X) - H_{\mathcal{V}}(Y \mid X, Z)$. -/
noncomputable def condPredVInfo (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) : ℝ :=
  condPredVEntropyBase μ V - condPredVEntropy μ V

/-- Definitional unfolding of `condPredVInfo`. -/
theorem condPredVInfo_def (μ : Measure (X × (Y × Z)))
    (V : Set (X × Option Z → PMF Y)) :
    condPredVInfo μ V = condPredVEntropyBase μ V - condPredVEntropy μ V := by rfl

end Definitions

/-! ### Antitonicity, nonnegativity, and vanishing under product measures -/

section StructuralProperties

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Antitonicity of `ePredVEntropyBase` in the predictive family. -/
@[gcongr]
theorem ePredVEntropyBase_anti {μ : Measure (Y × Z)} {V W : Set (Option Z → PMF Y)}
    (hVW : V ⊆ W) : ePredVEntropyBase μ W ≤ ePredVEntropyBase μ V :=
  le_iInf₂ fun f hf ↦ iInf₂_le f (hVW hf)

/-- Antitonicity of `ePredVEntropy` in the predictive family. -/
@[gcongr]
theorem ePredVEntropy_anti {μ : Measure (Y × Z)} {V W : Set (Option Z → PMF Y)}
    (hVW : V ⊆ W) : ePredVEntropy μ W ≤ ePredVEntropy μ V :=
  le_iInf₂ fun f hf ↦ iInf₂_le f (hVW hf)

/-- Antitonicity of `predVEntropyBase` in the predictive family when finite on `V`. -/
@[gcongr]
theorem predVEntropyBase_anti {μ : Measure (Y × Z)} {V W : Set (Option Z → PMF Y)}
    (hVW : V ⊆ W) (hfin : ePredVEntropyBase μ V ≠ ∞) :
    predVEntropyBase μ W ≤ predVEntropyBase μ V :=
  ENNReal.toReal_mono hfin (ePredVEntropyBase_anti hVW)

/-- Antitonicity of `predVEntropy` in the predictive family when finite on `V`. -/
@[gcongr]
theorem predVEntropy_anti {μ : Measure (Y × Z)} {V W : Set (Option Z → PMF Y)}
    (hVW : V ⊆ W) (hfin : ePredVEntropy μ V ≠ ∞) :
    predVEntropy μ W ≤ predVEntropy μ V :=
  ENNReal.toReal_mono hfin (ePredVEntropy_anti hVW)

/-- Antitonicity of `eCondPredVEntropyBase` in the conditional predictive family. -/
@[gcongr]
theorem eCondPredVEntropyBase_anti {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → PMF Y)} (hVW : V ⊆ W) :
    eCondPredVEntropyBase μ W ≤ eCondPredVEntropyBase μ V :=
  le_iInf₂ fun f hf ↦ iInf₂_le f (hVW hf)

/-- Antitonicity of `eCondPredVEntropy` in the conditional predictive family. -/
@[gcongr]
theorem eCondPredVEntropy_anti {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → PMF Y)} (hVW : V ⊆ W) :
    eCondPredVEntropy μ W ≤ eCondPredVEntropy μ V :=
  le_iInf₂ fun f hf ↦ iInf₂_le f (hVW hf)

/-- Antitonicity of `condPredVEntropyBase` in the conditional predictive family when finite. -/
@[gcongr]
theorem condPredVEntropyBase_anti {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → PMF Y)} (hVW : V ⊆ W)
    (hfin : eCondPredVEntropyBase μ V ≠ ∞) :
    condPredVEntropyBase μ W ≤ condPredVEntropyBase μ V :=
  ENNReal.toReal_mono hfin (eCondPredVEntropyBase_anti hVW)

/-- Antitonicity of `condPredVEntropy` in the conditional predictive family when finite. -/
@[gcongr]
theorem condPredVEntropy_anti {μ : Measure (X × (Y × Z))}
    {V W : Set (X × Option Z → PMF Y)} (hVW : V ⊆ W)
    (hfin : eCondPredVEntropy μ V ≠ ∞) :
    condPredVEntropy μ W ≤ condPredVEntropy μ V :=
  ENNReal.toReal_mono hfin (eCondPredVEntropy_anti hVW)

/-- Finiteness of `ePredVEntropyBase` from a single finite-loss baseline decoder in `V`. -/
theorem ePredVEntropyBase_ne_top_of_exists {μ : Measure (Y × Z)} {V : Set (Option Z → PMF Y)}
    (h : ∃ f ∈ V, (∫⁻ p : Y × Z, negLogMass (f none) p.1 ∂μ) ≠ ∞) :
    ePredVEntropyBase μ V ≠ ∞ :=
  let ⟨f, hf, hfin⟩ := h; ne_top_of_le_ne_top hfin (iInf₂_le f hf)

/-- Finiteness of `eCondPredVEntropyBase` from a single finite-loss baseline decoder in `V`. -/
theorem eCondPredVEntropyBase_ne_top_of_exists {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → PMF Y)}
    (h : ∃ f ∈ V, (∫⁻ p : X × (Y × Z), negLogMass (f (p.1, none)) p.2.1 ∂μ) ≠ ∞) :
    eCondPredVEntropyBase μ V ≠ ∞ :=
  let ⟨f, hf, hfin⟩ := h; ne_top_of_le_ne_top hfin (iInf₂_le f hf)

/-- Conditioning on `Z` does not increase extended predictive $\mathcal{V}$-entropy when `V`
satisfies optional ignorance. -/
theorem ePredVEntropy_le_ePredVEntropyBase {μ : Measure (Y × Z)} {V : Set (Option Z → PMF Y)}
    (hopt : HasOptionalIgnorance V) :
    ePredVEntropy μ V ≤ ePredVEntropyBase μ V := by
  refine le_iInf₂ fun f hf ↦ ?_
  obtain ⟨f', hf', hprop⟩ := hopt f hf (f none) ⟨none, rfl⟩
  exact (iInf₂_le f' hf').trans_eq (lintegral_congr fun p ↦ by rw [(hprop p.2).1])

/-- Nonnegativity of predictive $\mathcal{V}$-information under optional ignorance when the
baseline predictive $\mathcal{V}$-entropy is finite. -/
theorem predVInfo_nonneg {μ : Measure (Y × Z)} {V : Set (Option Z → PMF Y)}
    (hopt : HasOptionalIgnorance V) (hfin : ePredVEntropyBase μ V ≠ ∞) :
    0 ≤ predVInfo μ V :=
  sub_nonneg.2 (ENNReal.toReal_mono hfin (ePredVEntropy_le_ePredVEntropyBase hopt))

/-- Conditioning on `Z` does not increase extended conditional predictive $\mathcal{V}$-entropy
when `V` satisfies conditional optional ignorance. -/
theorem eCondPredVEntropy_le_eCondPredVEntropyBase {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → PMF Y)} (hopt : HasCondOptionalIgnorance V) :
    eCondPredVEntropy μ V ≤ eCondPredVEntropyBase μ V := by
  refine le_iInf₂ fun f hf ↦ ?_
  obtain ⟨f', hf', hprop⟩ := hopt f hf none
  exact (iInf₂_le f' hf').trans_eq (lintegral_congr fun p ↦ by rw [(hprop p.1 p.2.2).1])

/-- Nonnegativity of conditional predictive $\mathcal{V}$-information under conditional optional
ignorance when the baseline conditional predictive $\mathcal{V}$-entropy is finite. -/
theorem condPredVInfo_nonneg {μ : Measure (X × (Y × Z))} {V : Set (X × Option Z → PMF Y)}
    (hopt : HasCondOptionalIgnorance V) (hfin : eCondPredVEntropyBase μ V ≠ ∞) :
    0 ≤ condPredVInfo μ V :=
  sub_nonneg.2 (ENNReal.toReal_mono hfin (eCondPredVEntropy_le_eCondPredVEntropyBase hopt))

private lemma measurable_prod_of_countable_left {α : Type*} [Countable Y]
    [MeasurableSingletonClass Y] [MeasurableSpace α] {g : Y × Z → α}
    (hg : ∀ y : Y, Measurable fun z : Z ↦ g (y, z)) : Measurable g := by
  intro s hs
  have hpre : g ⁻¹' s = ⋃ y : Y, ({y} : Set Y) ×ˢ {z : Z | g (y, z) ∈ s} := by
    ext ⟨y', z'⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨y', rfl, h⟩, fun ⟨_, hy, h⟩ ↦ hy ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod (hg y hs)

/-- Equality of extended informed and baseline predictive $\mathcal{V}$-entropies under a
product probability measure `μY.prod μZ` when `V` satisfies optional ignorance. -/
theorem ePredVEntropy_eq_ePredVEntropyBase_of_prod {μY : Measure Y} {μZ : Measure Z}
    [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ] {V : Set (Option Z → PMF Y)}
    (hopt : HasOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, Measurable fun p : Y × Z ↦ f (some p.2) p.1) :
    ePredVEntropy (μY.prod μZ) V = ePredVEntropyBase (μY.prod μZ) V := by
  refine le_antisymm (ePredVEntropy_le_ePredVEntropyBase hopt) ?_
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μZ
  refine le_iInf₂ fun f hf ↦ ?_
  -- Step 1: Rewrite the informed integral via Tonelli's theorem.
  rw [lintegral_prod_symm _ (measurable_negLogMass_comp (hmeas f hf)).aemeasurable]
  -- Step 2: Bound each `z`-fiber below by `ePredVEntropyBase` via optional ignorance.
  have hpt : ∀ z : Z,
      ePredVEntropyBase (μY.prod μZ) V ≤ ∫⁻ y : Y, negLogMass (f (some z)) y ∂μY := by
    intro z
    obtain ⟨f', hf', hprop⟩ := hopt f hf (f (some z)) ⟨some z, rfl⟩
    have hf'_meas : Measurable (negLogMass (f' none)) := by
      have heq : negLogMass (f' none) = fun y : Y ↦ negLogMass (f' (some z₀)) y :=
        funext fun y ↦ by rw [(hprop z₀).1, (hprop z₀).2]
      rw [heq]
      exact measurable_negLogMass_comp
        ((hmeas f' hf').comp (measurable_id.prodMk measurable_const))
    have hbase : (∫⁻ p : Y × Z, negLogMass (f' none) p.1 ∂(μY.prod μZ)) =
        ∫⁻ y : Y, negLogMass (f (some z)) y ∂μY := by
      rw [lintegral_prod_symm (fun p : Y × Z ↦ negLogMass (f' none) p.1)
        (hf'_meas.comp measurable_fst).aemeasurable]
      simp only [(hprop z₀).2, lintegral_const, measure_univ, mul_one]
    exact hbase ▸ iInf₂_le f' hf'
  -- Step 3: Integrate the fiberwise lower bound over `μZ`.
  calc
    ePredVEntropyBase (μY.prod μZ) V
      = ∫⁻ _ : Z, ePredVEntropyBase (μY.prod μZ) V ∂μZ := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ z : Z, ∫⁻ y : Y, negLogMass (f (some z)) y ∂μY ∂μZ := lintegral_mono hpt

/-- Vanishing of predictive $\mathcal{V}$-information under a product probability measure
`μY.prod μZ` when `V` satisfies optional ignorance. -/
theorem predVInfo_eq_zero_of_prod {μY : Measure Y} {μZ : Measure Z}
    [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ] {V : Set (Option Z → PMF Y)}
    (hopt : HasOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, Measurable fun p : Y × Z ↦ f (some p.2) p.1) :
    predVInfo (μY.prod μZ) V = 0 := by
  rw [predVInfo_def, predVEntropyBase_def, predVEntropy_def,
    ePredVEntropy_eq_ePredVEntropyBase_of_prod hopt hmeas, sub_self]

/-- Equality of extended informed and baseline predictive $\mathcal{V}$-entropies under a
product probability measure when `Y` is countable and each `f ∈ V` is measurable in `Z`. -/
theorem ePredVEntropy_eq_ePredVEntropyBase_of_prod_countable [Countable Y]
    [MeasurableSingletonClass Y] {μY : Measure Y} {μZ : Measure Z}
    [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ] {V : Set (Option Z → PMF Y)}
    (hopt : HasOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, ∀ y : Y, Measurable fun z : Z ↦ f (some z) y) :
    ePredVEntropy (μY.prod μZ) V = ePredVEntropyBase (μY.prod μZ) V :=
  ePredVEntropy_eq_ePredVEntropyBase_of_prod hopt fun f hf ↦
    measurable_prod_of_countable_left (hmeas f hf)

/-- Vanishing of predictive $\mathcal{V}$-information under a product probability measure when `Y`
is countable and each `f ∈ V` is measurable in `Z`. -/
theorem predVInfo_eq_zero_of_prod_countable [Countable Y] [MeasurableSingletonClass Y]
    {μY : Measure Y} {μZ : Measure Z} [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ]
    {V : Set (Option Z → PMF Y)} (hopt : HasOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, ∀ y : Y, Measurable fun z : Z ↦ f (some z) y) :
    predVInfo (μY.prod μZ) V = 0 :=
  predVInfo_eq_zero_of_prod hopt fun f hf ↦ measurable_prod_of_countable_left (hmeas f hf)

/-- Equality of extended conditional informed and baseline predictive $\mathcal{V}$-entropies when
`(X, Y)` is independent of `Z` and `V` satisfies conditional optional ignorance. -/
theorem eCondPredVEntropy_eq_eCondPredVEntropyBase_of_prod {μXY : Measure (X × Y)}
    {μZ : Measure Z} [IsProbabilityMeasure μXY] [IsProbabilityMeasure μZ]
    {V : Set (X × Option Z → PMF Y)} (hopt : HasCondOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, Measurable fun p : X × (Y × Z) ↦ f (p.1, some p.2.2) p.2.1) :
    eCondPredVEntropy ((μXY.prod μZ).map MeasurableEquiv.prodAssoc) V =
      eCondPredVEntropyBase ((μXY.prod μZ).map MeasurableEquiv.prodAssoc) V := by
  let assoc : (X × Y) × Z ≃ᵐ X × (Y × Z) := MeasurableEquiv.prodAssoc
  set μ : Measure (X × (Y × Z)) := (μXY.prod μZ).map assoc
  refine le_antisymm (eCondPredVEntropy_le_eCondPredVEntropyBase hopt) ?_
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μZ
  refine le_iInf₂ fun f hf ↦ ?_
  -- Step 1: Transport the conditional integral across `prodAssoc` and apply Tonelli.
  have hf_meas : Measurable fun q : (X × Y) × Z ↦ negLogMass (f (q.1.1, some q.2)) q.1.2 :=
    (measurable_negLogMass_comp (hmeas f hf)).comp assoc.measurable
  rw [assoc.measurableEmbedding.lintegral_map]
  change ∫⁻ q : (X × Y) × Z, negLogMass (f (q.1.1, some q.2)) q.1.2 ∂(μXY.prod μZ) ≥ _
  rw [lintegral_prod_symm _ hf_meas.aemeasurable]
  -- Step 2: Bound each `z`-fiber below via conditional optional ignorance.
  have hpt : ∀ z : Z,
      eCondPredVEntropyBase μ V ≤ ∫⁻ xy : X × Y, negLogMass (f (xy.1, some z)) xy.2 ∂μXY := by
    intro z
    obtain ⟨f', hf', hprop⟩ := hopt f hf (some z)
    have hf'_meas : Measurable fun xy : X × Y ↦ negLogMass (f' (xy.1, none)) xy.2 := by
      have heq : (fun xy : X × Y ↦ negLogMass (f' (xy.1, none)) xy.2) =
          fun xy : X × Y ↦ negLogMass (f' (xy.1, some z₀)) xy.2 :=
        funext fun xy ↦ by rw [(hprop xy.1 z₀).1, (hprop xy.1 z₀).2]
      rw [heq]
      exact (measurable_negLogMass_comp (hmeas f' hf')).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hbase : (∫⁻ p : X × (Y × Z), negLogMass (f' (p.1, none)) p.2.1 ∂μ) =
        ∫⁻ xy : X × Y, negLogMass (f (xy.1, some z)) xy.2 ∂μXY := by
      rw [assoc.measurableEmbedding.lintegral_map]
      change ∫⁻ q : (X × Y) × Z, negLogMass (f' (q.1.1, none)) q.1.2 ∂(μXY.prod μZ) = _
      rw [lintegral_prod_symm (fun q : (X × Y) × Z ↦ negLogMass (f' (q.1.1, none)) q.1.2)
        (hf'_meas.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      exact lintegral_congr fun xy ↦ by rw [(hprop xy.1 z₀).2]
    exact hbase ▸ iInf₂_le f' hf'
  -- Step 3: Integrate the fiberwise lower bound over `μZ`.
  calc
    eCondPredVEntropyBase μ V
      = ∫⁻ _ : Z, eCondPredVEntropyBase μ V ∂μZ := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ z : Z, ∫⁻ xy : X × Y, negLogMass (f (xy.1, some z)) xy.2 ∂μXY ∂μZ := lintegral_mono hpt

/-- Vanishing of conditional predictive $\mathcal{V}$-information when `(X, Y)` is independent of
`Z` and `V` satisfies conditional optional ignorance. -/
theorem condPredVInfo_eq_zero_of_prod {μXY : Measure (X × Y)} {μZ : Measure Z}
    [IsProbabilityMeasure μXY] [IsProbabilityMeasure μZ] {V : Set (X × Option Z → PMF Y)}
    (hopt : HasCondOptionalIgnorance V)
    (hmeas : ∀ f ∈ V, Measurable fun p : X × (Y × Z) ↦ f (p.1, some p.2.2) p.2.1) :
    condPredVInfo ((μXY.prod μZ).map MeasurableEquiv.prodAssoc) V = 0 := by
  rw [condPredVInfo_def, condPredVEntropyBase_def, condPredVEntropy_def,
    eCondPredVEntropy_eq_eCondPredVEntropyBase_of_prod hopt hmeas, sub_self]

end StructuralProperties

/-! ### Log-utility reduction from generalized V-information -/

section LogUtilityReduction

private lemma lintegral_negLogMass_eq_ofReal_neg_integral {α Y : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → PMF Y) (y : α → Y)
    (hpos : ∀ a : α, q a (y a) ≠ 0)
    (hint : Integrable (fun a : α ↦ Real.log (q a (y a)).toReal) μ) :
    (∫⁻ a : α, negLogMass (q a) (y a) ∂μ) =
      ENNReal.ofReal (-∫ a : α, Real.log (q a (y a)).toReal ∂μ) := by
  have hnn : 0 ≤ᵐ[μ] fun a : α ↦ -Real.log (q a (y a)).toReal :=
    ae_of_all μ fun a ↦ neg_nonneg.2 <|
      Real.log_nonpos ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top ((q a).coe_le_one (y a)))
  have hneg_fn : (fun a : α ↦ -Real.log (q a (y a)).toReal) =
      -(fun a : α ↦ Real.log (q a (y a)).toReal) := rfl
  rw [← integral_neg, hneg_fn, ofReal_integral_eq_lintegral_ofReal hint.neg hnn]
  exact lintegral_congr fun a ↦ negLogMass_apply_of_ne_zero (q a) (hpos a)

private lemma sSup_eq_neg_toReal_iInf {α : Type*} {V : Set α} (hV : V.Nonempty)
    (F : α → ℝ) (L : α → ℝ≥0∞)
    (hL_fin : ∀ f ∈ V, L f ≠ ∞) (hF : ∀ f ∈ V, F f = -(L f).toReal) :
    sSup (F '' V) = -(⨅ f ∈ V, L f).toReal := by
  obtain ⟨f₀, hf₀⟩ := hV
  set m : ℝ≥0∞ := ⨅ f ∈ V, L f
  have hm_fin : m ≠ ∞ := ne_top_of_le_ne_top (hL_fin f₀ hf₀) (iInf₂_le f₀ hf₀)
  have hub : -m.toReal ∈ upperBounds (F '' V) := by
    rintro _ ⟨f, hf, rfl⟩
    rw [hF f hf, neg_le_neg_iff]
    exact ENNReal.toReal_mono (hL_fin f hf) (iInf₂_le f hf)
  have hle : sSup (F '' V) ≤ -m.toReal := csSup_le (Set.Nonempty.image F ⟨f₀, hf₀⟩) hub
  have hsup_nonpos : sSup (F '' V) ≤ 0 := hle.trans (neg_nonpos.2 ENNReal.toReal_nonneg)
  have hge : -m.toReal ≤ sSup (F '' V) := by
    rw [neg_le]
    have hof : ENNReal.ofReal (-sSup (F '' V)) ≤ m := by
      refine le_iInf₂ fun f hf ↦ ?_
      have h1 : -(L f).toReal ≤ sSup (F '' V) := hF f hf ▸ le_csSup ⟨-m.toReal, hub⟩ ⟨f, hf, rfl⟩
      exact (ENNReal.ofReal_le_ofReal (neg_le.1 h1)).trans_eq (ENNReal.ofReal_toReal (hL_fin f hf))
    simpa [ENNReal.toReal_ofReal (neg_nonneg.2 hsup_nonpos)] using ENNReal.toReal_mono hm_fin hof
  exact le_antisymm hle hge

private lemma sSup_log_pmf_eq_neg_toReal_iInf_negLogMass {α β Y : Type*} [MeasurableSpace α]
    {μ : Measure α} {V : Set β} (hV : V.Nonempty) (F : β → ℝ) (q : β → α → PMF Y) (y : α → Y)
    (hF : ∀ f, F f = ∫ a : α, Real.log (q f a (y a)).toReal ∂μ)
    (hpos : ∀ f ∈ V, ∀ a : α, q f a (y a) ≠ 0)
    (hint : ∀ f ∈ V, Integrable (fun a : α ↦ Real.log (q f a (y a)).toReal) μ) :
    sSup (F '' V) = -(⨅ f ∈ V, ∫⁻ a : α, negLogMass (q f a) (y a) ∂μ).toReal := by
  have heq : ∀ f ∈ V, (∫⁻ a : α, negLogMass (q f a) (y a) ∂μ) = ENNReal.ofReal (-F f) :=
    fun f hf ↦ (hF f).symm ▸
      lintegral_negLogMass_eq_ofReal_neg_integral μ (q f) y (hpos f hf) (hint f hf)
  refine sSup_eq_neg_toReal_iInf hV _ _ (fun f hf ↦ ?_) (fun f hf ↦ ?_)
  · rw [heq f hf]; exact ENNReal.ofReal_ne_top
  · have hnn : 0 ≤ -F f := by
      rw [hF f, ← integral_neg]
      exact integral_nonneg fun a ↦ neg_nonneg.2 <|
        Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top ((q f a).coe_le_one (y a)))
    rw [heq f hf, ENNReal.toReal_ofReal hnn, neg_neg]

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Baseline generalized $\mathcal{V}$-utility under log-loss $u(y, q) = \log q(y)$ equals
$-H_{\mathcal{V}}(Y \mid \varnothing)$. -/
theorem genVUtilityBase_log_eq_neg_predVEntropyBase {μ : Measure (Y × Z)}
    {V : Set (Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ y : Y, f none y ≠ 0)
    (hint : ∀ f ∈ V, Integrable (fun p : Y × Z ↦ Real.log (f none p.1).toReal) μ) :
    genVUtilityBase (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V =
      -predVEntropyBase μ V := by
  rw [genVUtilityBase_def, predVEntropyBase_def, ePredVEntropyBase_def]
  exact sSup_log_pmf_eq_neg_toReal_iInf_negLogMass hV
    (decoderUtilityBase (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ)
    (fun f _ ↦ f none) Prod.fst
    (fun f ↦ decoderUtilityBase_def (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ f)
    (fun f hf p ↦ hpos f hf p.1) hint

/-- Informed generalized $\mathcal{V}$-utility under log-loss $u(y, q) = \log q(y)$ equals
$-H_{\mathcal{V}}(Y \mid Z)$. -/
theorem genVUtility_log_eq_neg_predVEntropy {μ : Measure (Y × Z)}
    {V : Set (Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ z : Z, ∀ y : Y, f (some z) y ≠ 0)
    (hint : ∀ f ∈ V, Integrable (fun p : Y × Z ↦ Real.log (f (some p.2) p.1).toReal) μ) :
    genVUtility (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V =
      -predVEntropy μ V := by
  rw [genVUtility_def, predVEntropy_def, ePredVEntropy_def]
  exact sSup_log_pmf_eq_neg_toReal_iInf_negLogMass hV
    (decoderUtility (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ)
    (fun f (p : Y × Z) ↦ f (some p.2)) Prod.fst
    (fun f ↦ decoderUtility_def (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ f)
    (fun f hf p ↦ hpos f hf p.2 p.1) hint

/-- Generalized $\mathcal{V}$-information under log-loss $u(y, q) = \log q(y)$ coincides with
predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Z \to Y)$. -/
theorem genVInfo_log_eq_predVInfo {μ : Measure (Y × Z)}
    {V : Set (Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ w : Option Z, ∀ y : Y, f w y ≠ 0)
    (hint_base : ∀ f ∈ V, Integrable (fun p : Y × Z ↦ Real.log (f none p.1).toReal) μ)
    (hint : ∀ f ∈ V, Integrable (fun p : Y × Z ↦ Real.log (f (some p.2) p.1).toReal) μ) :
    genVInfo (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V = predVInfo μ V := by
  rw [genVInfo_def, predVInfo_def,
    genVUtility_log_eq_neg_predVEntropy hV (fun f hf z y ↦ hpos f hf (some z) y) hint,
    genVUtilityBase_log_eq_neg_predVEntropyBase hV (fun f hf y ↦ hpos f hf none y) hint_base]
  ring

/-- Conditional baseline generalized $\mathcal{V}$-utility under log-loss equals
$-H_{\mathcal{V}}(Y \mid X)$. -/
theorem condGenVUtilityBase_log_eq_neg_condPredVEntropyBase {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ y : Y, f (x, none) y ≠ 0)
    (hint : ∀ f ∈ V, Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, none) p.2.1).toReal) μ) :
    condGenVUtilityBase (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V =
      -condPredVEntropyBase μ V := by
  rw [condGenVUtilityBase_def, condPredVEntropyBase_def, eCondPredVEntropyBase_def]
  exact sSup_log_pmf_eq_neg_toReal_iInf_negLogMass hV
    (condDecoderUtilityBase (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ)
    (fun f (p : X × (Y × Z)) ↦ f (p.1, none)) (fun p : X × (Y × Z) ↦ p.2.1)
    (fun f ↦ condDecoderUtilityBase_def (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ f)
    (fun f hf p ↦ hpos f hf p.1 p.2.1) hint

/-- Conditional informed generalized $\mathcal{V}$-utility under log-loss equals
$-H_{\mathcal{V}}(Y \mid X, Z)$. -/
theorem condGenVUtility_log_eq_neg_condPredVEntropy {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ z : Z, ∀ y : Y, f (x, some z) y ≠ 0)
    (hint : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, some p.2.2) p.2.1).toReal) μ) :
    condGenVUtility (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V =
      -condPredVEntropy μ V := by
  rw [condGenVUtility_def, condPredVEntropy_def, eCondPredVEntropy_def]
  exact sSup_log_pmf_eq_neg_toReal_iInf_negLogMass hV
    (condDecoderUtility (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ)
    (fun f (p : X × (Y × Z)) ↦ f (p.1, some p.2.2)) (fun p : X × (Y × Z) ↦ p.2.1)
    (fun f ↦ condDecoderUtility_def (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ f)
    (fun f hf p ↦ hpos f hf p.1 p.2.2 p.2.1) hint

/-- Conditional generalized $\mathcal{V}$-information under log-loss $u(y, q) = \log q(y)$ equals
conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Z \to Y \mid X)$. -/
theorem condGenVInfo_log_eq_condPredVInfo {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → PMF Y)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ w : Option Z, ∀ y : Y, f (x, w) y ≠ 0)
    (hint_base : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, none) p.2.1).toReal) μ)
    (hint : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, some p.2.2) p.2.1).toReal) μ) :
    condGenVInfo (fun p : Y × PMF Y ↦ Real.log (p.2 p.1).toReal) μ V = condPredVInfo μ V := by
  rw [condGenVInfo_def, condPredVInfo_def,
    condGenVUtility_log_eq_neg_condPredVEntropy hV (fun f hf x z y ↦ hpos f hf x (some z) y) hint,
    condGenVUtilityBase_log_eq_neg_condPredVEntropyBase hV
      (fun f hf x y ↦ hpos f hf x none y) hint_base]
  ring

private lemma sSup_image_neg_of_nonempty {α : Type*} (g : α → ℝ) {V : Set α}
    (hV : V.Nonempty) (hbdd : BddAbove ((fun f ↦ -g f) '' V)) :
    sSup ((fun f ↦ -g f) '' V) = -sInf (g '' V) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_below : BddBelow (g '' V) :=
    ⟨-M, fun _ ⟨f, hf, hx⟩ ↦ hx ▸ neg_le.1 (hM ⟨f, hf, rfl⟩)⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le (hV.image _) fun _ ⟨f, hf, hx⟩ ↦
      hx ▸ neg_le_neg (csInf_le hbdd_below ⟨f, hf, rfl⟩)
  · rw [neg_le]
    exact le_csInf (hV.image g) fun _ ⟨f, hf, hx⟩ ↦
      hx ▸ neg_le.1 (le_csSup ⟨M, hM⟩ ⟨f, hf, rfl⟩)

private lemma integral_log_eq_neg_integral_neg_log_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg_pos : ∀ ω, 0 < g ω)
    (hg_int : Integrable (fun ω ↦ Real.log (g ω)) μ) :
    (∫ ω, Real.log (g ω) ∂μ) = -∫ ω, -Real.log (g ω) ∂μ := by
  have hpos_eq : ∀ ω, Real.log (g ω) = (ENNReal.log (ENNReal.ofReal (g ω))).toReal := fun ω ↦ by
    rw [ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr (hg_pos ω)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hg_pos ω).le, EReal.toReal_coe]
  have hneg_eq : ∀ ω, -Real.log (g ω) = -(ENNReal.log (ENNReal.ofReal (g ω))).toReal :=
    fun ω ↦ by rw [hpos_eq ω]
  have hint' : Integrable (fun ω ↦ (ENNReal.log (ENNReal.ofReal (g ω))).toReal) μ :=
    hg_int.congr (ae_of_all _ hpos_eq)
  rw [integral_congr_ae (ae_of_all _ hpos_eq), integral_congr_ae (ae_of_all _ hneg_eq)]
  refine eq_neg_of_add_eq_zero_left ?_
  change (∫ a, (ENNReal.log (ENNReal.ofReal (g a))).toReal ∂μ) +
    ∫ a, (-fun ω ↦ (ENNReal.log (ENNReal.ofReal (g ω))).toReal) a ∂μ = 0
  rw [← integral_add hint' hint'.neg]
  simp

private lemma sSup_condDecoderUtility_log_density_eq {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {V : Set β} (hV : V.Nonempty)
    (F : β → ℝ) (g : β → α → ℝ)
    (hF : ∀ f, F f = ∫ a : α, Real.log (g f a) ∂μ)
    (hpos : ∀ f ∈ V, ∀ a : α, 0 < g f a)
    (hint : ∀ f ∈ V, Integrable (fun a : α ↦ Real.log (g f a)) μ)
    (hbdd : BddAbove (F '' V)) :
    sSup (F '' V) = -sInf ((fun f ↦ ∫ a : α, -Real.log (g f a) ∂μ) '' V) := by
  have heq : F '' V = (fun f ↦ -∫ a : α, -Real.log (g f a) ∂μ) '' V := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (hF f).symm ▸
        (integral_log_eq_neg_integral_neg_log_of_pos (hpos f hf) (hint f hf)).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (hF f).symm ▸
        integral_log_eq_neg_integral_neg_log_of_pos (hpos f hf) (hint f hf)⟩
  rw [heq]
  exact sSup_image_neg_of_nonempty _ hV (heq ▸ hbdd)

/-- Conditional baseline generalized $\mathcal{V}$-utility for strictly positive density-valued
decoders $f : \mathcal{X} \times (\mathcal{Z} \cup \{\varnothing\}) \to
(\mathcal{Y} \to \mathbb{R})$ under log-density utility $u(y, g) = \log g(y)$ equals the
negated infimum of expected negative log-densities without $Z$. -/
theorem condGenVUtilityBase_log_density_eq {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → Y → ℝ)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ y : Y, 0 < f (x, none) y)
    (hint : ∀ f ∈ V, Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, none) p.2.1)) μ)
    (hbdd :
      BddAbove (condDecoderUtilityBase (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ '' V)) :
    condGenVUtilityBase (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ V =
      -sInf ((fun f : X × Option Z → Y → ℝ ↦
        ∫ p : X × (Y × Z), -Real.log (f (p.1, none) p.2.1) ∂μ) '' V) := by
  rw [condGenVUtilityBase_def]
  exact sSup_condDecoderUtility_log_density_eq hV
    (condDecoderUtilityBase (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ)
    (fun f (p : X × (Y × Z)) ↦ f (p.1, none) p.2.1)
    (fun f ↦ condDecoderUtilityBase_def (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ f)
    (fun f hf p ↦ hpos f hf p.1 p.2.1) hint hbdd

/-- Conditional informed generalized $\mathcal{V}$-utility for strictly positive density-valued
decoders $f : \mathcal{X} \times (\mathcal{Z} \cup \{\varnothing\}) \to
(\mathcal{Y} \to \mathbb{R})$ under log-density utility $u(y, g) = \log g(y)$ equals the
negated infimum of expected negative log-densities with $Z$. -/
theorem condGenVUtility_log_density_eq {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → Y → ℝ)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ z : Z, ∀ y : Y, 0 < f (x, some z) y)
    (hint : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, some p.2.2) p.2.1)) μ)
    (hbdd : BddAbove (condDecoderUtility (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ '' V)) :
    condGenVUtility (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ V =
      -sInf ((fun f : X × Option Z → Y → ℝ ↦
        ∫ p : X × (Y × Z), -Real.log (f (p.1, some p.2.2) p.2.1) ∂μ) '' V) := by
  rw [condGenVUtility_def]
  exact sSup_condDecoderUtility_log_density_eq hV
    (condDecoderUtility (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ)
    (fun f (p : X × (Y × Z)) ↦ f (p.1, some p.2.2) p.2.1)
    (fun f ↦ condDecoderUtility_def (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ f)
    (fun f hf p ↦ hpos f hf p.1 p.2.2 p.2.1) hint hbdd

/-- Conditional generalized $\mathcal{V}$-information for strictly positive density-valued decoders
$f : \mathcal{X} \times (\mathcal{Z} \cup \{\varnothing\}) \to (\mathcal{Y} \to \mathbb{R})$ under
log-density utility $u(y, g) = \log g(y)$ equals the difference of infima of expected negative
log-densities. -/
theorem condGenVInfo_log_density_eq {μ : Measure (X × (Y × Z))}
    {V : Set (X × Option Z → Y → ℝ)} (hV : V.Nonempty)
    (hpos : ∀ f ∈ V, ∀ x : X, ∀ w : Option Z, ∀ y : Y, 0 < f (x, w) y)
    (hint_base : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, none) p.2.1)) μ)
    (hint : ∀ f ∈ V,
      Integrable (fun p : X × (Y × Z) ↦ Real.log (f (p.1, some p.2.2) p.2.1)) μ)
    (hbdd_base :
      BddAbove (condDecoderUtilityBase (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ '' V))
    (hbdd : BddAbove (condDecoderUtility (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ '' V)) :
    condGenVInfo (fun p : Y × (Y → ℝ) ↦ Real.log (p.2 p.1)) μ V =
      sInf ((fun f : X × Option Z → Y → ℝ ↦
        ∫ p : X × (Y × Z), -Real.log (f (p.1, none) p.2.1) ∂μ) '' V) -
      sInf ((fun f : X × Option Z → Y → ℝ ↦
        ∫ p : X × (Y × Z), -Real.log (f (p.1, some p.2.2) p.2.1) ∂μ) '' V) := by
  rw [condGenVInfo_def,
    condGenVUtility_log_density_eq hV (fun f hf x z y ↦ hpos f hf x (some z) y) hint hbdd,
    condGenVUtilityBase_log_density_eq hV (fun f hf x y ↦ hpos f hf x none y) hint_base hbdd_base]
  ring

/-- Existence of a probability measure and a nonempty strictly positive decoder family on
`Bool × (Bool × Bool)` satisfying all integrability and upper-boundedness hypotheses of
`condGenVInfo_log_density_eq` with strictly positive conditional generalized
$\mathcal{V}$-information. -/
theorem exists_condGenVInfo_log_density_pos :
    ∃ (μ : Measure (Bool × (Bool × Bool))) (V : Set (Bool × Option Bool → Bool → ℝ)),
      IsProbabilityMeasure μ ∧ V.Nonempty ∧
      (∀ f ∈ V, ∀ x : Bool, ∀ w : Option Bool, ∀ y : Bool, 0 < f (x, w) y) ∧
      (∀ f ∈ V,
        Integrable (fun p : Bool × (Bool × Bool) ↦ Real.log (f (p.1, none) p.2.1)) μ) ∧
      (∀ f ∈ V,
        Integrable (fun p : Bool × (Bool × Bool) ↦ Real.log (f (p.1, some p.2.2) p.2.1)) μ) ∧
      BddAbove
        (condDecoderUtilityBase (fun p : Bool × (Bool → ℝ) ↦ Real.log (p.2 p.1)) μ '' V) ∧
      BddAbove
        (condDecoderUtility (fun p : Bool × (Bool → ℝ) ↦ Real.log (p.2 p.1)) μ '' V) ∧
      0 < condGenVInfo (fun p : Bool × (Bool → ℝ) ↦ Real.log (p.2 p.1)) μ V := by
  -- Step 1: Construct the XOR joint measure `μ` and the two-decoder family `V = {f₀, f₁}`.
  let enc : Bool × Bool → Bool × (Bool × Bool) := fun q ↦ (q.1, (Bool.xor q.1 q.2, q.2))
  let base : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let μ : Measure (Bool × (Bool × Bool)) := base.map enc
  have henc : Measurable enc := Measurable.of_discrete
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).mpr inferInstance
  let f₀ : Bool × Option Bool → Bool → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let f₁ : Bool × Option Bool → Bool → ℝ := fun (x, w) y ↦
    match w with
    | none => (1 / 2 : ℝ)
    | some z => if y = Bool.xor x z then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  let V : Set (Bool × Option Bool → Bool → ℝ) := {f₀, f₁}
  have hV : V.Nonempty := ⟨f₀, Or.inl rfl⟩
  have hpos : ∀ f ∈ V, ∀ (x : Bool) (w : Option Bool) (y : Bool), 0 < f (x, w) y := by
    rintro f (rfl | rfl) x w y
    · norm_num [f₀]
    · cases w with
      | none => norm_num [f₁]
      | some z => by_cases h : y = Bool.xor x z <;> simp [f₁, h]
  have hint_base : ∀ f ∈ V,
      Integrable (fun p : Bool × (Bool × Bool) ↦ Real.log (f (p.1, none) p.2.1)) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hint : ∀ f ∈ V,
      Integrable (fun p : Bool × (Bool × Bool) ↦ Real.log (f (p.1, some p.2.2) p.2.1)) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hbdd_base : BddAbove
      (condDecoderUtilityBase (fun p : Bool × (Bool → ℝ) ↦ Real.log (p.2 p.1)) μ '' V) :=
    Set.Finite.bddAbove (Set.toFinite _)
  have hbdd : BddAbove
      (condDecoderUtility (fun p : Bool × (Bool → ℝ) ↦ Real.log (p.2 p.1)) μ '' V) :=
    Set.Finite.bddAbove (Set.toFinite _)
  -- Step 2: Evaluate baseline and informed expected negative log-densities for `f₀` and `f₁`.
  have hint_const : ∀ (c : ℝ),
      (∫ _ : Bool × (Bool × Bool), c ∂μ) = c := fun c ↦ by
    rw [integral_const, probReal_univ, one_smul]
  have hf₀_base : (∫ p : Bool × (Bool × Bool), -Real.log (f₀ (p.1, none) p.2.1) ∂μ) =
      -Real.log (1 / 2 : ℝ) := by
    simp only [f₀]; exact hint_const (-Real.log (1 / 2 : ℝ))
  have hf₁_base : (∫ p : Bool × (Bool × Bool), -Real.log (f₁ (p.1, none) p.2.1) ∂μ) =
      -Real.log (1 / 2 : ℝ) := by
    simp only [f₁]; exact hint_const (-Real.log (1 / 2 : ℝ))
  have hf₀_inf : (∫ p : Bool × (Bool × Bool), -Real.log (f₀ (p.1, some p.2.2) p.2.1) ∂μ) =
      -Real.log (1 / 2 : ℝ) := by
    simp only [f₀]; exact hint_const (-Real.log (1 / 2 : ℝ))
  have hf₁_inf : (∫ p : Bool × (Bool × Bool), -Real.log (f₁ (p.1, some p.2.2) p.2.1) ∂μ) =
      -Real.log (3 / 4 : ℝ) := by
    have hm : Measurable
        (fun p : Bool × (Bool × Bool) ↦ -Real.log (f₁ (p.1, some p.2.2) p.2.1)) :=
      Measurable.of_discrete
    rw [show μ = base.map enc from rfl, integral_map henc.aemeasurable hm.aestronglyMeasurable]
    simp only [enc, f₁, ↓reduceIte]
    rw [integral_const, probReal_univ, one_smul]
  -- Step 3: Apply the log-density reduction and deduce strict positivity.
  refine ⟨μ, V, hprob, hV, hpos, hint_base, hint, hbdd_base, hbdd, ?_⟩
  rw [condGenVInfo_log_density_eq hV hpos hint_base hint hbdd_base hbdd]
  have himg_base : ((fun f : Bool × Option Bool → Bool → ℝ ↦
        ∫ p : Bool × (Bool × Bool), -Real.log (f (p.1, none) p.2.1) ∂μ) '' V) =
      {-Real.log (1 / 2 : ℝ)} := by
    ext r; simp only [V, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, rfl | rfl, rfl⟩ <;> [exact hf₀_base; exact hf₁_base]
    · rintro rfl; exact ⟨f₀, Or.inl rfl, hf₀_base⟩
  have himg_inf : ((fun f : Bool × Option Bool → Bool → ℝ ↦
        ∫ p : Bool × (Bool × Bool), -Real.log (f (p.1, some p.2.2) p.2.1) ∂μ) '' V) =
      {-Real.log (1 / 2 : ℝ), -Real.log (3 / 4 : ℝ)} := by
    ext r; simp only [V, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, rfl | rfl, rfl⟩
      · exact Or.inl hf₀_inf
      · exact Or.inr hf₁_inf
    · rintro (rfl | rfl)
      · exact ⟨f₀, Or.inl rfl, hf₀_inf⟩
      · exact ⟨f₁, Or.inr rfl, hf₁_inf⟩
  rw [himg_base, himg_inf, csInf_singleton,
    csInf_pair (a := -Real.log (1 / 2 : ℝ)) (b := -Real.log (3 / 4 : ℝ))]
  have hlt : -Real.log (3 / 4 : ℝ) < -Real.log (1 / 2 : ℝ) :=
    neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
  rw [min_eq_right hlt.le, sub_pos]
  exact hlt

end LogUtilityReduction

/-! ### Finite-alphabet Shannon recovery and Boolean separation -/

section ShannonRecovery

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private lemma lintegral_negLogMass_fst [Finite Y] [MeasurableSingletonClass Y]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] (q : PMF Y) :
    (∫⁻ p : Y × Z, negLogMass q p.1 ∂μ) = pmfCrossEntropy μ.fst.toPMF q := by
  cases nonempty_fintype Y
  have hm : Measurable (negLogMass q) := Measurable.of_discrete
  rw [← lintegral_map hm measurable_fst]
  change (∫⁻ y : Y, negLogMass q y ∂μ.fst) = _
  rw [lintegral_fintype, pmfCrossEntropy_def, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm, ← Measure.toPMF_apply μ.fst y, negLogMass_def]

/-- On a finite alphabet `Y`, the unrestricted baseline extended predictive $\mathcal{V}$-entropy
recovers the extended Shannon entropy `shannonEntropy μ.fst`. -/
theorem ePredVEntropyBase_univ_eq_shannonEntropy [Finite Y] [MeasurableSingletonClass Y]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] :
    ePredVEntropyBase μ Set.univ = shannonEntropy μ.fst := by
  have hsh : shannonEntropy μ.fst = pmfShannonEntropy μ.fst.toPMF := by
    conv_lhs => rw [← μ.fst.toPMF_toMeasure]
    exact shannonEntropy_toMeasure _
  rw [ePredVEntropyBase_def, hsh]
  refine le_antisymm ?_ ?_
  · exact (iInf₂_le (fun _ ↦ μ.fst.toPMF) (Set.mem_univ _)).trans_eq <| by
      rw [lintegral_negLogMass_fst μ μ.fst.toPMF, pmfCrossEntropy_self]
  · refine le_iInf₂ fun f _ ↦ ?_
    rw [lintegral_negLogMass_fst μ (f none)]
    exact pmfShannonEntropy_le_pmfCrossEntropy μ.fst.toPMF (f none)

/-- On a finite alphabet `Y`, the unrestricted baseline real predictive $\mathcal{V}$-entropy
recovers the real-valued Shannon entropy `shannonEntropyReal μ.fst`. -/
theorem predVEntropyBase_univ_eq_shannonEntropyReal [Fintype Y] [MeasurableSingletonClass Y]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] :
    predVEntropyBase μ Set.univ = shannonEntropyReal μ.fst := by
  rw [predVEntropyBase_def, ePredVEntropyBase_univ_eq_shannonEntropy,
    shannonEntropy_eq_ofReal_shannonEntropyReal,
    ENNReal.toReal_ofReal (shannonEntropyReal_nonneg μ.fst)]

private lemma snd_apply_singleton_eq_sum_left [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] (μ : Measure (Y × Z)) (z : Z) :
    μ.snd {z} = ∑ y : Y, μ {(y, z)} := by
  rw [Measure.snd_apply (measurableSet_singleton z), show Prod.snd ⁻¹' ({z} : Set Z) =
      ((Finset.univ ×ˢ ({z} : Finset Z) : Finset (Y × Z)) : Set (Y × Z)) by
    ext ⟨y', z'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
    Finset.sum_singleton]

private noncomputable def condFiberPMF [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] (μ : Measure (Y × Z)) [IsProbabilityMeasure μ]
    (z : Z) (hz : μ.snd {z} ≠ 0) : PMF Y :=
  PMF.ofFintype (fun y ↦ μ {(y, z)} * (μ.snd {z})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum_left μ z,
      ENNReal.mul_inv_cancel hz (measure_ne_top _ _)])

private lemma sum_mul_negLogMass_eq_mul_pmfCrossEntropy [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] (μ : Measure (Y × Z)) [IsProbabilityMeasure μ]
    (z : Z) (hz : μ.snd {z} ≠ 0) (q : PMF Y) :
    (∑ y : Y, μ {(y, z)} * negLogMass q y) =
      μ.snd {z} * pmfCrossEntropy (condFiberPMF μ z hz) q := by
  rw [pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [condFiberPMF, PMF.ofFintype_apply, negLogMass_def, ← mul_assoc (μ.snd {z}),
    ← mul_assoc (μ.snd {z}), mul_comm (μ.snd {z}), mul_assoc (μ {(y, z)}),
    ENNReal.mul_inv_cancel hz (measure_ne_top _ _), mul_one]

private lemma condEntropy_fiber_eq_mul_pmfShannonEntropyReal [Fintype Y]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] (μ : Measure (Y × Z))
    [IsProbabilityMeasure μ] (z : Z) (hz : μ.snd {z} ≠ 0) :
    (∑ y : Y, μ.real {(y, z)} * Real.log (μ.snd.real {z} / μ.real {(y, z)})) =
      μ.snd.real {z} * pmfShannonEntropyReal (condFiberPMF μ z hz) := by
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hq : (condFiberPMF μ z hz y).toReal = μ.real {(y, z)} / μ.snd.real {z} := by
    rw [condFiberPMF, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real, Measure.real, div_eq_mul_inv]
  rw [hq]
  by_cases hxy : μ.real {(y, z)} = 0
  · simp [hxy]
  · have hzn : μ.snd.real {z} ≠ 0 := (ENNReal.toReal_pos hz (measure_ne_top _ _)).ne'
    rw [Real.negMulLog, ← inv_div, Real.log_inv]
    field_simp

private lemma mul_pmfShannonEntropy_condFiberPMF_eq_ofReal [Fintype Y]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] (μ : Measure (Y × Z))
    [IsProbabilityMeasure μ] (z : Z) (hz : μ.snd {z} ≠ 0) :
    μ.snd {z} * pmfShannonEntropy (condFiberPMF μ z hz) =
      ENNReal.ofReal
        (∑ y : Y, μ.real {(y, z)} * Real.log (μ.snd.real {z} / μ.real {(y, z)})) := by
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ENNReal.ofReal_toReal (measure_ne_top μ.snd {z}),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← Measure.real,
    condEntropy_fiber_eq_mul_pmfShannonEntropyReal μ z hz]

/-- On finite alphabets `Y` and `Z`, the unrestricted informed extended predictive
$\mathcal{V}$-entropy recovers `ENNReal.ofReal (condEntropyReal μ)`. -/
theorem ePredVEntropy_univ_eq_ofReal_condEntropyReal [Fintype Y] [Fintype Z]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] :
    ePredVEntropy μ Set.univ = ENNReal.ofReal (condEntropyReal μ) := by
  classical
  -- Step 1: Express `ENNReal.ofReal (condEntropyReal μ)` and losses fiberwise over `z : Z`.
  let c : Z → ℝ := fun z ↦
    ∑ y : Y, μ.real {(y, z)} * Real.log (μ.snd.real {z} / μ.real {(y, z)})
  have hzero_fiber : ∀ z : Z, μ.snd {z} = 0 → ∀ y : Y, μ {(y, z)} = 0 := by
    intro z hz y
    have hle : μ {(y, z)} ≤ μ.snd {z} := by
      rw [Measure.snd_apply (measurableSet_singleton z)]
      exact measure_mono (Set.singleton_subset_iff.2 rfl)
    rw [hz] at hle
    exact le_bot_iff.1 hle
  have hc_nn : ∀ z : Z, 0 ≤ c z := by
    intro z
    by_cases hz : μ.snd {z} = 0
    · exact (Finset.sum_eq_zero fun y _ ↦ by simp [Measure.real, hzero_fiber z hz y]).ge
    · dsimp only [c]
      rw [condEntropy_fiber_eq_mul_pmfShannonEntropyReal μ z hz]
      exact mul_nonneg measureReal_nonneg (pmfShannonEntropyReal_nonneg _)
  have hcond_eq : ENNReal.ofReal (condEntropyReal μ) = ∑ z : Z, ENNReal.ofReal (c z) := by
    rw [condEntropyReal_def, ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hc_nn z]
  have hint_eval : ∀ f : Option Z → PMF Y,
      (∫⁻ p : Y × Z, negLogMass (f (some p.2)) p.1 ∂μ) =
        ∑ z : Z, ∑ y : Y, μ {(y, z)} * negLogMass (f (some z)) y := by
    intro f
    rw [lintegral_fintype, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  rw [ePredVEntropy_def, hcond_eq]
  refine le_antisymm ?_ ?_
  -- Step 2: Upper bound by the conditional fiber predictor `f₀`.
  · let f₀ : Option Z → PMF Y := fun w ↦ match w with
      | none => μ.fst.toPMF
      | some z => if hz : μ.snd {z} ≠ 0 then condFiberPMF μ z hz else μ.fst.toPMF
    refine (iInf₂_le f₀ (Set.mem_univ f₀)).trans_eq ?_
    rw [hint_eval f₀]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : μ.snd {z} = 0
    · have hc0 : c z = 0 := Finset.sum_eq_zero fun y _ ↦ by
        simp [Measure.real, hzero_fiber z hz y]
      simp [hc0, hzero_fiber z hz]
    · rw [sum_mul_negLogMass_eq_mul_pmfCrossEntropy μ z hz,
        ← mul_pmfShannonEntropy_condFiberPMF_eq_ofReal μ z hz]
      dsimp only [f₀]
      rw [dite_eq_left hz, pmfCrossEntropy_self]
  -- Step 3: Lower bound for every `f` via Gibbs' cross-entropy inequality on each positive fiber.
  · refine le_iInf₂ fun f _ ↦ ?_
    rw [hint_eval f]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : μ.snd {z} = 0
    · have hc0 : c z = 0 := Finset.sum_eq_zero fun y _ ↦ by
        simp [Measure.real, hzero_fiber z hz y]
      simp [hc0]
    · rw [sum_mul_negLogMass_eq_mul_pmfCrossEntropy μ z hz,
        ← mul_pmfShannonEntropy_condFiberPMF_eq_ofReal μ z hz]
      exact mul_le_mul_right (pmfShannonEntropy_le_pmfCrossEntropy _ _) _

/-- On finite alphabets `Y` and `Z`, the unrestricted informed real predictive
$\mathcal{V}$-entropy recovers `condEntropyReal μ`. -/
theorem predVEntropy_univ_eq_condEntropyReal [Fintype Y] [Fintype Z]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] :
    predVEntropy μ Set.univ = condEntropyReal μ := by
  rw [predVEntropy_def, ePredVEntropy_univ_eq_ofReal_condEntropyReal,
    ENNReal.toReal_ofReal (condEntropyReal_nonneg μ)]

/-- On finite alphabets `Y` and `Z`, the unrestricted predictive $\mathcal{V}$-information
recovers the real-valued Shannon mutual information `(mutualInfo μ).toReal`. -/
theorem predVInfo_univ_eq_toReal_mutualInfo [Finite Y] [Finite Z]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (μ : Measure (Y × Z)) [IsProbabilityMeasure μ] :
    predVInfo μ Set.univ = (mutualInfo μ).toReal := by
  cases nonempty_fintype Y
  cases nonempty_fintype Z
  rw [predVInfo_def, predVEntropyBase_univ_eq_shannonEntropyReal,
    predVEntropy_univ_eq_condEntropyReal, toReal_mutualInfo_eq,
    shannonEntropyReal_eq_snd_add_condEntropyReal μ]
  ring

/-- Attainment of strictly positive and zero predictive $\mathcal{V}$-information on `Bool × Bool`
for families satisfying optional ignorance. -/
theorem exists_predVInfo_bool_pos_and_zero :
    (∃ (μ : Measure (Bool × Bool)) (V : Set (Option Bool → PMF Bool)),
      IsProbabilityMeasure μ ∧ HasOptionalIgnorance V ∧ 0 < predVInfo μ V) ∧
    (∃ (ν : Measure (Bool × Bool)) (V : Set (Option Bool → PMF Bool)),
      IsProbabilityMeasure ν ∧ HasOptionalIgnorance V ∧ predVInfo ν V = 0) := by
  refine ⟨⟨diagonalBoolMeasure, Set.univ, inferInstance,
      hasOptionalIgnorance_univ Bool (PMF Bool), ?_⟩,
    ⟨uniformBoolMeasure.prod uniformBoolMeasure, Set.univ, inferInstance,
      hasOptionalIgnorance_univ Bool (PMF Bool), ?_⟩⟩
  · rw [predVInfo_univ_eq_toReal_mutualInfo, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact Real.log_pos one_lt_two
  · rw [predVInfo_univ_eq_toReal_mutualInfo,
      mutualInfo_prod uniformBoolMeasure uniformBoolMeasure, ENNReal.toReal_zero]

/-- Strict separation on `Bool × Bool`: under `diagonalBoolMeasure`, the unrestricted family
`Set.univ` achieves `predVInfo = Real.log 2 > 0`, whereas the signal-ignoring family of constant
predictors satisfies `HasOptionalIgnorance` and has `predVInfo = 0`. -/
theorem exists_predVInfo_bool_restricted_zero :
    ∃ V : Set (Option Bool → PMF Bool),
      HasOptionalIgnorance V ∧
      predVInfo diagonalBoolMeasure V = 0 ∧
      0 < predVInfo diagonalBoolMeasure Set.univ := by
  let V : Set (Option Bool → PMF Bool) :=
    {f : Option Bool → PMF Bool | ∀ z : Bool, f (some z) = f none}
  have hopt : HasOptionalIgnorance V := by
    intro f _ c hc
    obtain ⟨w, rfl⟩ := hc
    refine ⟨fun _ ↦ f w, fun _ ↦ rfl, fun z ↦ ⟨rfl, rfl⟩⟩
  refine ⟨V, hopt, ?_, ?_⟩
  · rw [predVInfo_def, predVEntropyBase_def, predVEntropy_def, ePredVEntropy_def,
      ePredVEntropyBase_def]
    have heq : (⨅ f ∈ V, ∫⁻ p : Bool × Bool, negLogMass (f (some p.2)) p.1 ∂diagonalBoolMeasure) =
        ⨅ f ∈ V, ∫⁻ p : Bool × Bool, negLogMass (f none) p.1 ∂diagonalBoolMeasure := by
      refine iInf_congr fun f ↦ iInf_congr fun hf ↦ lintegral_congr fun p ↦ ?_
      rw [hf p.2]
    rw [heq, sub_self]
  · rw [predVInfo_univ_eq_toReal_mutualInfo, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact Real.log_pos one_lt_two

end ShannonRecovery

end PaperLib.InformationTheory
