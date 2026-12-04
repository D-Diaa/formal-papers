/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Distributionally Robust Ambiguity Sets, Loss Regularity, and Stackelberg Equilibria

This module provides paper-independent foundational definitions and properties for distributionally
robust optimization (DRO) ambiguity sets, worst-case and pointwise adversarial loss functionals,
loss regularity and sub-$p$ growth assumptions, and two-player Stackelberg and zero-sum Nash
equilibria, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.GameTheory.wassersteinBall`, `PaperLib.GameTheory.klBall`,
  `PaperLib.GameTheory.wassersteinKLAmbiguitySet`: $p$-Wasserstein balls, Kullback--Leibler
  divergence balls, and composite Wasserstein--KL ambiguity sets of probability measures.
- `PaperLib.GameTheory.worstCaseLoss`, `PaperLib.GameTheory.worstCaseELoss`: real-valued and
  extended-nonnegative worst-case expected loss functionals over an ambiguity set.
- `PaperLib.GameTheory.advLoss`, `PaperLib.GameTheory.advELoss`: real-valued and
  extended-nonnegative pointwise adversarial losses over closed metric balls.
- `PaperLib.GameTheory.LossAssumption`: nonnegativity, data upper semicontinuity, parameter
  lower semicontinuity, and sub-$p$ polynomial growth conditions for a loss function.
- `PaperLib.GameTheory.bestResponse`, `PaperLib.GameTheory.IsStackelbergEquilibriumOn`,
  `PaperLib.GameTheory.IsZeroSumNashEquilibriumOn`: follower best-response sets, zero-sum
  Stackelberg equilibria, and two-player zero-sum Nash equilibria.

## Main results

- `PaperLib.GameTheory.mem_wassersteinBall_iff`, `PaperLib.GameTheory.self_mem_wassersteinBall`,
  `PaperLib.GameTheory.wassersteinBall_mono`, `PaperLib.GameTheory.mem_klBall_iff`,
  `PaperLib.GameTheory.self_mem_klBall`, `PaperLib.GameTheory.klBall_mono`,
  `PaperLib.GameTheory.mem_wassersteinKLAmbiguitySet_iff`,
  `PaperLib.GameTheory.self_mem_wassersteinKLAmbiguitySet`,
  `PaperLib.GameTheory.wassersteinKLAmbiguitySet_nonempty`,
  `PaperLib.GameTheory.wassersteinKLAmbiguitySet_mono`,
  `PaperLib.GameTheory.mem_wassersteinKLAmbiguitySet_of_mem_wassersteinBall`,
  `PaperLib.GameTheory.mem_wassersteinKLAmbiguitySet_of_mem_klBall`: membership, nonemptiness,
  inclusion, and budget monotonicity for DRO ambiguity sets.
- `PaperLib.GameTheory.integral_le_worstCaseLoss`, `PaperLib.GameTheory.worstCaseLoss_le`,
  `PaperLib.GameTheory.worstCaseLoss_mono`, `PaperLib.GameTheory.lintegral_le_worstCaseELoss`,
  `PaperLib.GameTheory.worstCaseELoss_le`, `PaperLib.GameTheory.worstCaseELoss_mono`,
  `PaperLib.GameTheory.worstCaseELoss_ofReal_eq_ofReal_worstCaseLoss`: bounds, monotonicity, and
  `ENNReal.ofReal` bridge for worst-case expected losses.
- `PaperLib.GameTheory.le_advLoss`, `PaperLib.GameTheory.advLoss_le`,
  `PaperLib.GameTheory.advLoss_eq_of_isMaxOn`, `PaperLib.GameTheory.advLoss_mono`,
  `PaperLib.GameTheory.le_advELoss`, `PaperLib.GameTheory.advELoss_le`,
  `PaperLib.GameTheory.advELoss_mono`, `PaperLib.GameTheory.advELoss_ofReal_eq_ofReal_advLoss`:
  attainment, monotonicity, and `ENNReal.ofReal` bridge for pointwise adversarial losses.
- `PaperLib.GameTheory.lossAssumption_iff`, `PaperLib.GameTheory.LossAssumption.bddAbove_range`,
  `PaperLib.GameTheory.LossAssumption.integrable`,
  `PaperLib.GameTheory.LossAssumption.mono_exponent`,
  `PaperLib.GameTheory.LossAssumption.mono_set`, `PaperLib.GameTheory.exists_lossAssumption_abs`:
  unfolding characterization, compact boundedness and integrability, monotonicity, and absolute-loss
  witness for `PaperLib.GameTheory.LossAssumption`.
- `PaperLib.GameTheory.isZeroSumNashEquilibriumOn_iff_isSaddlePointOn`,
  `PaperLib.GameTheory.IsZeroSumNashEquilibriumOn.isStackelbergEquilibriumOn`,
  `PaperLib.GameTheory.isZeroSumNashEquilibriumOn_mul_zero`,
  `PaperLib.GameTheory.isStackelbergEquilibriumOn_mul_zero`: saddle-point equivalence, inclusion
  of zero-sum Nash equilibria into Stackelberg equilibria, and bilinear saddle witnesses.

## References

* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann-1928] (1928), Mathematische
  Annalen 100(1), 295--320, Section 1, doi:10.1007/bf01448847.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, Ch. 1, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 5 & Ch. 6, ISBN 978-0-521-83378-3.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 2 & Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

distributionally robust optimization, Wasserstein ball, Kullback-Leibler divergence,
adversarial loss, loss regularity, Stackelberg equilibrium, saddle point
-/

public section

namespace PaperLib.GameTheory

open MeasureTheory InformationTheory Metric Set
open scoped ENNReal NNReal

section AmbiguitySets

variable {Z : Type*} [MeasurableSpace Z]

/-- The $p$-Wasserstein ball of radius $\varepsilon \ge 0$ centered at a probability measure
$\mathcal{D}_0$ on $\mathcal{Z}$. -/
@[expose] noncomputable def wassersteinBall [PseudoEMetricSpace Z] (p ε : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) : Set (ProbabilityMeasure Z) :=
  {D'' | TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε}

/-- Definitional equality for `wassersteinBall`. -/
theorem wassersteinBall_def [PseudoEMetricSpace Z] (p ε : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    wassersteinBall p ε D₀ =
      {D'' | TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε} :=
  rfl

/-- Membership characterization in `wassersteinBall`. -/
@[simp, grind =]
theorem mem_wassersteinBall_iff [PseudoEMetricSpace Z] {p ε : ℝ≥0}
    {D₀ D'' : ProbabilityMeasure Z} :
    D'' ∈ wassersteinBall p ε D₀ ↔
      TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε :=
  Iff.rfl

/-- The center measure lies in its own $p$-Wasserstein ball whenever the ground extended
distance is jointly measurable. -/
theorem self_mem_wassersteinBall [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    D₀ ∈ wassersteinBall p ε D₀ := by
  simp only [mem_wassersteinBall_iff, TauCeti.wassersteinEDist_self_of_measurable_edist hd,
    zero_le]

/-- Monotonicity of `wassersteinBall` in the radius $\varepsilon$. -/
@[gcongr]
theorem wassersteinBall_mono [PseudoEMetricSpace Z] {p ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂)
    (D₀ : ProbabilityMeasure Z) :
    wassersteinBall p ε₁ D₀ ⊆ wassersteinBall p ε₂ D₀ :=
  fun _ hW ↦ hW.trans (ENNReal.coe_le_coe.2 hε)

/-- The KL divergence ball of radius $\gamma \ge 0$ centered at $\mathcal{D}_0$. -/
@[expose] noncomputable def klBall (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    Set (ProbabilityMeasure Z) :=
  {D' | klDiv D₀.toMeasure D'.toMeasure ≤ γ}

/-- Definitional equality for `klBall`. -/
theorem klBall_def (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    klBall γ D₀ = {D' | klDiv D₀.toMeasure D'.toMeasure ≤ γ} :=
  rfl

/-- Membership characterization in `klBall`. -/
@[simp, grind =]
theorem mem_klBall_iff {γ : ℝ≥0} {D₀ D' : ProbabilityMeasure Z} :
    D' ∈ klBall γ D₀ ↔ klDiv D₀.toMeasure D'.toMeasure ≤ γ :=
  Iff.rfl

/-- The center measure always belongs to `klBall`. -/
theorem self_mem_klBall (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) : D₀ ∈ klBall γ D₀ := by
  simp only [mem_klBall_iff, klDiv_self, zero_le]

/-- Monotonicity of `klBall` in the radius $\gamma$. -/
@[gcongr]
theorem klBall_mono {γ₁ γ₂ : ℝ≥0} (hγ : γ₁ ≤ γ₂) (D₀ : ProbabilityMeasure Z) :
    klBall γ₁ D₀ ⊆ klBall γ₂ D₀ :=
  fun _ hK ↦ hK.trans (ENNReal.coe_le_coe.2 hγ)

/-- Composite Wasserstein--KL ambiguity set of probability distributions $\mathcal{D}'$ within KL
divergence $\gamma$ of some distribution $\mathcal{D}''$ in the $p$-Wasserstein ball of radius
$\varepsilon$ around $\mathcal{D}_0$. -/
@[expose] noncomputable def wassersteinKLAmbiguitySet [PseudoEMetricSpace Z] (p ε γ : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) : Set (ProbabilityMeasure Z) :=
  {D' | ∃ D'' : ProbabilityMeasure Z,
    TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
      klDiv D''.toMeasure D'.toMeasure ≤ γ}

/-- Definitional equality for `wassersteinKLAmbiguitySet`. -/
theorem wassersteinKLAmbiguitySet_def [PseudoEMetricSpace Z] (p ε γ : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) :
    wassersteinKLAmbiguitySet p ε γ D₀ =
      {D' | ∃ D'' : ProbabilityMeasure Z,
        TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
          klDiv D''.toMeasure D'.toMeasure ≤ γ} :=
  rfl

/-- Membership characterization in `wassersteinKLAmbiguitySet`. -/
@[grind =]
theorem mem_wassersteinKLAmbiguitySet_iff [PseudoEMetricSpace Z] {p ε γ : ℝ≥0}
    {D₀ D' : ProbabilityMeasure Z} :
    D' ∈ wassersteinKLAmbiguitySet p ε γ D₀ ↔
      ∃ D'' : ProbabilityMeasure Z,
        TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
          klDiv D''.toMeasure D'.toMeasure ≤ γ :=
  Iff.rfl

/-- The center measure belongs to `wassersteinKLAmbiguitySet` when the ground extended distance is
jointly measurable. -/
theorem self_mem_wassersteinKLAmbiguitySet [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    D₀ ∈ wassersteinKLAmbiguitySet p ε γ D₀ :=
  mem_wassersteinKLAmbiguitySet_iff.2
    ⟨D₀, self_mem_wassersteinBall hd p ε D₀, by simp only [klDiv_self, zero_le]⟩

/-- When the ground extended distance is jointly measurable, `wassersteinKLAmbiguitySet` is
nonempty. -/
theorem wassersteinKLAmbiguitySet_nonempty [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    (wassersteinKLAmbiguitySet p ε γ D₀).Nonempty :=
  ⟨D₀, self_mem_wassersteinKLAmbiguitySet hd p ε γ D₀⟩

/-- Monotonicity of `wassersteinKLAmbiguitySet` in both the Wasserstein budget $\varepsilon$ and
the KL budget $\gamma$. -/
@[gcongr]
theorem wassersteinKLAmbiguitySet_mono [PseudoEMetricSpace Z] {p ε₁ ε₂ γ₁ γ₂ : ℝ≥0}
    (hε : ε₁ ≤ ε₂) (hγ : γ₁ ≤ γ₂) (D₀ : ProbabilityMeasure Z) :
    wassersteinKLAmbiguitySet p ε₁ γ₁ D₀ ⊆ wassersteinKLAmbiguitySet p ε₂ γ₂ D₀ := by
  rintro D' ⟨D'', hW, hK⟩
  exact ⟨D'', hW.trans (ENNReal.coe_le_coe.2 hε), hK.trans (ENNReal.coe_le_coe.2 hγ)⟩

/-- Every distribution in the Wasserstein ball belongs to `wassersteinKLAmbiguitySet`. -/
theorem mem_wassersteinKLAmbiguitySet_of_mem_wassersteinBall [PseudoEMetricSpace Z]
    {p ε γ : ℝ≥0} {D₀ D'' : ProbabilityMeasure Z} (h : D'' ∈ wassersteinBall p ε D₀) :
    D'' ∈ wassersteinKLAmbiguitySet p ε γ D₀ :=
  mem_wassersteinKLAmbiguitySet_iff.2 ⟨D'', h, by simp only [klDiv_self, zero_le]⟩

/-- Every distribution in the KL ball belongs to `wassersteinKLAmbiguitySet` when the ground
extended distance is jointly measurable. -/
theorem mem_wassersteinKLAmbiguitySet_of_mem_klBall [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) {p ε γ : ℝ≥0}
    {D₀ D' : ProbabilityMeasure Z} (h : D' ∈ klBall γ D₀) :
    D' ∈ wassersteinKLAmbiguitySet p ε γ D₀ :=
  mem_wassersteinKLAmbiguitySet_iff.2 ⟨D₀, self_mem_wassersteinBall hd p ε D₀, h⟩

end AmbiguitySets

section WorstCaseLosses

variable {Z : Type*} [MeasurableSpace Z]

/-- Real-valued worst-case expected loss $\sup_{\mathcal{D}' \in \mathcal{U}}
\mathbb{E}_{\mathcal{D}'}[f(z)]$ over an ambiguity set $\mathcal{U}$ of probability measures. -/
@[expose] noncomputable def worstCaseLoss (U : Set (ProbabilityMeasure Z)) (f : Z → ℝ) : ℝ :=
  sSup ((fun D' : ProbabilityMeasure Z ↦ ∫ z, f z ∂(D' : Measure Z)) '' U)

/-- Definitional equality for `worstCaseLoss`. -/
theorem worstCaseLoss_def (U : Set (ProbabilityMeasure Z)) (f : Z → ℝ) :
    worstCaseLoss U f =
      sSup ((fun D' : ProbabilityMeasure Z ↦ ∫ z, f z ∂(D' : Measure Z)) '' U) :=
  rfl

/-- Lower bound on `worstCaseLoss` from any distribution in the ambiguity set when the image is
bounded above. -/
theorem integral_le_worstCaseLoss {U : Set (ProbabilityMeasure Z)} {f : Z → ℝ}
    {D' : ProbabilityMeasure Z}
    (hbdd : BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) '' U))
    (hmem : D' ∈ U) :
    ∫ z, f z ∂(D' : Measure Z) ≤ worstCaseLoss U f := by
  rw [worstCaseLoss_def]
  exact le_csSup hbdd ⟨D', hmem, rfl⟩

/-- Upper bound on `worstCaseLoss` from a uniform upper bound over a nonempty ambiguity set. -/
theorem worstCaseLoss_le {U : Set (ProbabilityMeasure Z)} {f : Z → ℝ} {c : ℝ}
    (hne : U.Nonempty) (h : ∀ D' ∈ U, ∫ z, f z ∂(D' : Measure Z) ≤ c) :
    worstCaseLoss U f ≤ c := by
  rw [worstCaseLoss_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨D', hD', rfl⟩
  exact h D' hD'

/-- Monotonicity of `worstCaseLoss` with respect to ambiguity-set inclusion. -/
theorem worstCaseLoss_mono {U₁ U₂ : Set (ProbabilityMeasure Z)} (hU : U₁ ⊆ U₂)
    (hne : U₁.Nonempty) {f : Z → ℝ}
    (hbdd : BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) '' U₂)) :
    worstCaseLoss U₁ f ≤ worstCaseLoss U₂ f :=
  worstCaseLoss_le hne fun _ hD' ↦ integral_le_worstCaseLoss hbdd (hU hD')

/-- Extended-nonnegative worst-case expected loss $\sup_{\mathcal{D}' \in \mathcal{U}}
\int^- f(z)\, \mathrm{d}\mathcal{D}'(z)$ over an ambiguity set $\mathcal{U}$, free of
integrability or boundedness junk values. -/
@[expose] noncomputable def worstCaseELoss (U : Set (ProbabilityMeasure Z)) (f : Z → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ D' ∈ U, ∫⁻ z, f z ∂(D' : Measure Z)

/-- Definitional equality for `worstCaseELoss`. -/
theorem worstCaseELoss_def (U : Set (ProbabilityMeasure Z)) (f : Z → ℝ≥0∞) :
    worstCaseELoss U f = ⨆ D' ∈ U, ∫⁻ z, f z ∂(D' : Measure Z) :=
  rfl

/-- Any distribution in the ambiguity set lower-bounds `worstCaseELoss`. -/
theorem lintegral_le_worstCaseELoss {U : Set (ProbabilityMeasure Z)} {f : Z → ℝ≥0∞}
    {D' : ProbabilityMeasure Z} (hmem : D' ∈ U) :
    ∫⁻ z, f z ∂(D' : Measure Z) ≤ worstCaseELoss U f := by
  rw [worstCaseELoss_def]
  exact le_iSup₂_of_le D' hmem le_rfl

/-- An upper bound on all Lebesgue integrals over `U` yields an upper bound on `worstCaseELoss`. -/
theorem worstCaseELoss_le {U : Set (ProbabilityMeasure Z)} {f : Z → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ D' ∈ U, ∫⁻ z, f z ∂(D' : Measure Z) ≤ c) :
    worstCaseELoss U f ≤ c := by
  rw [worstCaseELoss_def]
  exact iSup₂_le h

/-- Monotonicity of `worstCaseELoss` in both the ambiguity set and the nonnegative integrand. -/
@[gcongr]
theorem worstCaseELoss_mono {U₁ U₂ : Set (ProbabilityMeasure Z)} (hU : U₁ ⊆ U₂)
    {f₁ f₂ : Z → ℝ≥0∞} (hf : f₁ ≤ f₂) :
    worstCaseELoss U₁ f₁ ≤ worstCaseELoss U₂ f₂ :=
  worstCaseELoss_le fun _ hD' ↦
    (lintegral_mono hf).trans (lintegral_le_worstCaseELoss (hU hD'))

/-- Exact bridge between `worstCaseELoss` and `worstCaseLoss` for nonnegative integrable losses
whose ambiguity-set expectations are bounded above. -/
theorem worstCaseELoss_ofReal_eq_ofReal_worstCaseLoss {U : Set (ProbabilityMeasure Z)}
    {f : Z → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hne : U.Nonempty)
    (hint : ∀ D' ∈ U, Integrable f (D' : Measure Z))
    (hbdd : BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) '' U)) :
    worstCaseELoss U (fun z ↦ ENNReal.ofReal (f z)) = ENNReal.ofReal (worstCaseLoss U f) := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : worstCaseELoss U (fun z ↦ ENNReal.ofReal (f z)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (worstCaseELoss_le fun μ hμ ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint μ hμ) (.of_forall hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hM ⟨μ, hμ, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine worstCaseELoss_le fun D' hD' ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint D' hD') (.of_forall hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal (integral_le_worstCaseLoss ⟨M, hM⟩ hD')
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine worstCaseLoss_le hne fun D' hD' ↦ ?_
    have hl := lintegral_le_worstCaseELoss (f := fun z ↦ ENNReal.ofReal (f z)) hD'
    rw [← ofReal_integral_eq_lintegral_ofReal (hint D' hD') (.of_forall hf_nonneg)] at hl
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 hl

end WorstCaseLosses

section PointwiseAdversarial

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Pointwise worst-case adversarial loss $\sup_{z' \in B(z; \varepsilon)} f(z')$ on closed
metric balls. -/
@[expose] noncomputable def advLoss (ε : ℝ≥0) (f : Z → ℝ) (z : Z) : ℝ :=
  sSup (f '' Metric.closedBall z ε)

/-- Definitional equality for `advLoss`. -/
theorem advLoss_def (ε : ℝ≥0) (f : Z → ℝ) (z : Z) :
    advLoss ε f z = sSup (f '' Metric.closedBall z ε) :=
  rfl

/-- Every point in the closed $\varepsilon$-ball around $z$ lower-bounds `advLoss` when `f` is
bounded above on that ball. -/
theorem le_advLoss {ε : ℝ≥0} {f : Z → ℝ} {z z' : Z}
    (hbdd : BddAbove (f '' Metric.closedBall z ε)) (hz' : z' ∈ Metric.closedBall z ε) :
    f z' ≤ advLoss ε f z := by
  rw [advLoss_def]
  exact le_csSup hbdd ⟨z', hz', rfl⟩

/-- Upper bound on `advLoss` from a uniform upper bound on the closed $\varepsilon$-ball. -/
theorem advLoss_le {ε : ℝ≥0} {f : Z → ℝ} {z : Z} {c : ℝ}
    (h : ∀ z' ∈ Metric.closedBall z ε, f z' ≤ c) :
    advLoss ε f z ≤ c := by
  rw [advLoss_def]
  refine csSup_le ⟨f z, z, mem_closedBall_self ε.coe_nonneg, rfl⟩ ?_
  rintro _ ⟨z', hz', rfl⟩
  exact h z' hz'

/-- When a maximizer exists on the closed $\varepsilon$-ball, `advLoss` equals its value. -/
theorem advLoss_eq_of_isMaxOn {ε : ℝ≥0} {f : Z → ℝ} {z z' : Z}
    (hz' : z' ∈ Metric.closedBall z ε) (hmax : IsMaxOn f (Metric.closedBall z ε) z') :
    advLoss ε f z = f z' :=
  le_antisymm (advLoss_le fun _ hw ↦ hmax hw)
    (le_advLoss ⟨f z', by rintro _ ⟨_, hw, rfl⟩; exact hmax hw⟩ hz')

/-- Monotonicity of `advLoss` in both the perturbation radius and the loss function. -/
theorem advLoss_mono {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂) {f₁ f₂ : Z → ℝ} (hf : f₁ ≤ f₂) {z : Z}
    (hbdd : BddAbove (f₂ '' Metric.closedBall z ε₂)) :
    advLoss ε₁ f₁ z ≤ advLoss ε₂ f₂ z :=
  advLoss_le fun w hw ↦
    (hf w).trans (le_advLoss hbdd (Metric.closedBall_subset_closedBall (NNReal.coe_le_coe.2 hε) hw))

/-- Extended-nonnegative pointwise worst-case adversarial loss over closed balls. -/
@[expose] noncomputable def advELoss (ε : ℝ≥0) (f : Z → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  ⨆ z' ∈ Metric.closedBall z ε, f z'

/-- Definitional equality for `advELoss`. -/
theorem advELoss_def (ε : ℝ≥0) (f : Z → ℝ≥0∞) (z : Z) :
    advELoss ε f z = ⨆ z' ∈ Metric.closedBall z ε, f z' :=
  rfl

/-- Every point in the closed $\varepsilon$-ball around $z$ lower-bounds `advELoss`. -/
theorem le_advELoss {ε : ℝ≥0} {f : Z → ℝ≥0∞} {z z' : Z}
    (hz' : z' ∈ Metric.closedBall z ε) :
    f z' ≤ advELoss ε f z := by
  rw [advELoss_def]
  exact le_iSup₂_of_le z' hz' le_rfl

/-- Upper bound on `advELoss` from a pointwise bound on the closed ball. -/
theorem advELoss_le {ε : ℝ≥0} {f : Z → ℝ≥0∞} {z : Z} {c : ℝ≥0∞}
    (h : ∀ z' ∈ Metric.closedBall z ε, f z' ≤ c) :
    advELoss ε f z ≤ c := by
  rw [advELoss_def]
  exact iSup₂_le h

/-- Monotonicity of `advELoss` in both the perturbation radius and the extended-nonnegative
loss. -/
@[gcongr]
theorem advELoss_mono {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂) {f₁ f₂ : Z → ℝ≥0∞} (hf : f₁ ≤ f₂) (z : Z) :
    advELoss ε₁ f₁ z ≤ advELoss ε₂ f₂ z :=
  advELoss_le fun w hw ↦
    (hf w).trans (le_advELoss (Metric.closedBall_subset_closedBall (NNReal.coe_le_coe.2 hε) hw))

/-- Bridge between `advELoss` and `advLoss` for functions bounded above on closed balls. -/
theorem advELoss_ofReal_eq_ofReal_advLoss {ε : ℝ≥0} {f : Z → ℝ} {z : Z}
    (hbdd : BddAbove (f '' Metric.closedBall z ε)) :
    advELoss ε (fun w ↦ ENNReal.ofReal (f w)) z = ENNReal.ofReal (advLoss ε f z) := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : advELoss ε (fun w ↦ ENNReal.ofReal (f w)) z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      (advELoss_le fun w hw ↦ ENNReal.ofReal_le_ofReal (hM ⟨w, hw, rfl⟩))
  refine le_antisymm ?_ ?_
  · refine advELoss_le fun z' hz' ↦ ENNReal.ofReal_le_ofReal (le_advLoss ⟨M, hM⟩ hz')
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine advLoss_le fun w hw ↦ ?_
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1
      (le_advELoss (f := fun u ↦ ENNReal.ofReal (f u)) hw)

end PointwiseAdversarial

section LossRegularity

/-- Regularity and sub-$p$ polynomial growth conditions on a loss function $L(\theta, z)$ over a
parameter set $\Theta_0 \subseteq \Theta$ and data space $\mathcal{Z}$. -/
structure LossAssumption {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    (Θ₀ : Set Θ) (p : ℝ≥0) (L : Θ → Z → ℝ) : Prop where
  /-- Nonnegativity of the loss function for all feasible parameters and data points. -/
  nonneg : ∀ θ ∈ Θ₀, ∀ z : Z, 0 ≤ L θ z
  /-- Upper semicontinuity in the data argument $z$. -/
  usc_snd : ∀ θ ∈ Θ₀, UpperSemicontinuous (L θ)
  /-- Lower semicontinuity on $\Theta_0$ in the parameter argument $\theta$. -/
  lsc_fst : ∀ z : Z, LowerSemicontinuousOn (fun θ ↦ L θ z) Θ₀
  /-- Sub-$p$ polynomial growth in the distance to a reference point $z_0 \in \mathcal{Z}$. -/
  growth : ∀ θ ∈ Θ₀, ∃ c > 0, ∃ z₀ : Z, ∃ k : ℝ,
    0 < k ∧ k < p ∧ ∀ z : Z, L θ z ≤ c * (1 + dist z z₀ ^ k)

/-- Unfolding equivalence for `LossAssumption`. -/
theorem lossAssumption_iff {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ} :
    LossAssumption Θ₀ p L ↔
      (∀ θ ∈ Θ₀, ∀ z : Z, 0 ≤ L θ z) ∧
      (∀ θ ∈ Θ₀, UpperSemicontinuous (L θ)) ∧
      (∀ z : Z, LowerSemicontinuousOn (fun θ ↦ L θ z) Θ₀) ∧
      (∀ θ ∈ Θ₀, ∃ c > 0, ∃ z₀ : Z, ∃ k : ℝ,
        0 < k ∧ k < p ∧ ∀ z : Z, L θ z ≤ c * (1 + dist z z₀ ^ k)) :=
  ⟨fun h ↦ ⟨h.nonneg, h.usc_snd, h.lsc_fst, h.growth⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Under `LossAssumption` on a compact space $\mathcal{Z}$, `L θ` is bounded above. -/
theorem LossAssumption.bddAbove_range {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    [CompactSpace Z] {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀) :
    BddAbove (Set.range (L θ)) := by
  simpa only [image_univ] using
    UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
      ((hL.usc_snd θ hθ).upperSemicontinuousOn Set.univ)

/-- Under `LossAssumption` on a compact Borel space $\mathcal{Z}$, `L θ` is integrable against
every finite measure. -/
theorem LossAssumption.integrable {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀) (μ : Measure Z) [IsFiniteMeasure μ] :
    Integrable (L θ) μ := by
  obtain ⟨M, hM⟩ := hL.bddAbove_range hθ
  refine Integrable.of_mem_Icc (0 : ℝ) M
    (hL.usc_snd θ hθ).measurable.aemeasurable (.of_forall fun z ↦ ?_)
  exact ⟨hL.nonneg θ hθ z, hM ⟨z, rfl⟩⟩

/-- Monotonicity of `LossAssumption` with respect to the growth exponent $p$. -/
theorem LossAssumption.mono_exponent {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    {Θ₀ : Set Θ} {p₁ p₂ : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p₁ L) (hp : p₁ ≤ p₂) :
    LossAssumption Θ₀ p₂ L where
  nonneg := hL.nonneg
  usc_snd := hL.usc_snd
  lsc_fst := hL.lsc_fst
  growth θ hθ := by
    obtain ⟨c, hc, z₀, k, hk0, hkp, hbound⟩ := hL.growth θ hθ
    exact ⟨c, hc, z₀, k, hk0, lt_of_lt_of_le hkp (NNReal.coe_le_coe.2 hp), hbound⟩

/-- Restriction of `LossAssumption` to a subset of feasible parameters. -/
theorem LossAssumption.mono_set {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    {Θ₁ Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) (hsub : Θ₁ ⊆ Θ₀) :
    LossAssumption Θ₁ p L where
  nonneg θ hθ := hL.nonneg θ (hsub hθ)
  usc_snd θ hθ := hL.usc_snd θ (hsub hθ)
  lsc_fst z := (hL.lsc_fst z).mono hsub
  growth θ hθ := hL.growth θ (hsub hθ)

/-- Non-degenerate witness: the absolute-error loss $L(\theta, z) = |\theta - z|$ satisfies
`LossAssumption` on $\Theta_0 = [-1, 1]$ and $\mathcal{Z} = \mathbb{R}$ for $p = 2$. -/
theorem exists_lossAssumption_abs :
    LossAssumption (Set.Icc (-1 : ℝ) 1) (2 : ℝ≥0) (fun θ z : ℝ ↦ |θ - z|) := by
  refine ⟨fun _ _ _ ↦ abs_nonneg _, ?_, ?_, ?_⟩
  · intro θ _
    exact (continuous_const.sub continuous_id).abs.upperSemicontinuous
  · intro z
    exact (continuous_id.sub continuous_const).abs.lowerSemicontinuous.lowerSemicontinuousOn _
  · intro θ _
    refine ⟨|θ| + 1, by positivity, 0, 1, by norm_num, by norm_num, fun z ↦ ?_⟩
    rw [Real.rpow_one, Real.dist_eq, sub_zero]
    have htri : |θ - z| ≤ |θ| + |z| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le θ (-z)
    nlinarith [abs_nonneg θ, abs_nonneg z]

end LossRegularity

section StackelbergEquilibria

universe u

/-- Follower's best-response set $\mathrm{BR}(Y, f, x) = \arg\max_{y \in Y} f(x, y)$ for a
zero-sum objective where the leader minimizes $f$ and the follower maximizes $f$. -/
@[expose] def bestResponse {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) : Set E₂ :=
  {y ∈ Y | IsMaxOn (f x) Y y}

/-- Definitional equality for `bestResponse`. -/
theorem bestResponse_def {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) :
    bestResponse Y f x = {y ∈ Y | IsMaxOn (f x) Y y} :=
  rfl

/-- Membership characterization in `bestResponse`. -/
@[grind =]
theorem mem_bestResponse_iff {E₁ E₂ : Type*} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁}
    {y : E₂} :
    y ∈ bestResponse Y f x ↔ y ∈ Y ∧ IsMaxOn (f x) Y y :=
  Iff.rfl

/-- Stackelberg equilibrium $(x^*, y^*) \in X \times Y$ for a zero-sum game in which the leader
moves first in $X$ to minimize the follower's best-response payoff and the follower maximizes $f$
in $Y$. -/
@[expose] def IsStackelbergEquilibriumOn {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : Prop :=
  x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y'

/-- Definitional equality for `IsStackelbergEquilibriumOn`. -/
theorem isStackelbergEquilibriumOn_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    IsStackelbergEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y' :=
  Iff.rfl

/-- Unfolding characterization of `IsStackelbergEquilibriumOn`. -/
@[grind =]
theorem isStackelbergEquilibriumOn_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    IsStackelbergEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y' :=
  Iff.rfl

/-- Two-player zero-sum Nash equilibrium `(x, y)` on `X × Y` for minimizing player $0$ and
maximizing player $1$, defined via `_root_.GameTheory.IsNashEquilibriumOn`. -/
@[expose] def IsZeroSumNashEquilibriumOn {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : Prop :=
  _root_.GameTheory.IsNashEquilibriumOn (_root_.GameTheory.twoPlayerSet X Y)
    (_root_.GameTheory.zeroSumPayoff f) (_root_.GameTheory.twoPlayerProfile x y)

/-- Definitional equality for `IsZeroSumNashEquilibriumOn`. -/
theorem isZeroSumNashEquilibriumOn_def {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    IsZeroSumNashEquilibriumOn X Y f x y =
      _root_.GameTheory.IsNashEquilibriumOn (_root_.GameTheory.twoPlayerSet X Y)
        (_root_.GameTheory.zeroSumPayoff f) (_root_.GameTheory.twoPlayerProfile x y) :=
  rfl

/-- Equivalence between `IsZeroSumNashEquilibriumOn` and Mathlib's `IsSaddlePointOn`. -/
@[grind =]
theorem isZeroSumNashEquilibriumOn_iff_isSaddlePointOn {E₁ E₂ : Type u} {X : Set E₁}
    {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    IsZeroSumNashEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ Y ∧ IsSaddlePointOn X Y f x y := by
  rw [isZeroSumNashEquilibriumOn_def]
  exact _root_.GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn

/-- Every two-player zero-sum Nash equilibrium is a Stackelberg equilibrium for the minimizing
leader and maximizing follower. -/
theorem IsZeroSumNashEquilibriumOn.isStackelbergEquilibriumOn {E₁ E₂ : Type u}
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (h : IsZeroSumNashEquilibriumOn X Y f x y) :
    IsStackelbergEquilibriumOn X Y f x y := by
  rcases isZeroSumNashEquilibriumOn_iff_isSaddlePointOn.1 h with ⟨hx, hy, hsaddle⟩
  refine isStackelbergEquilibriumOn_iff.2
    ⟨hx, mem_bestResponse_iff.2 ⟨hy, fun y' hy' ↦ ?_⟩, ?_⟩
  · exact hsaddle x hx y' hy'
  · intro x' hx' y' hy'
    rcases mem_bestResponse_iff.1 hy' with ⟨-, hmax'⟩
    exact (hsaddle x' hx' y hy).trans (hmax' hy)

/-- Non-degenerate witness: $(0, 0)$ is a two-player zero-sum Nash equilibrium for the bilinear
payoff $f(x, y) = x y$ on $[-1, 1] \times [-1, 1]$. -/
theorem isZeroSumNashEquilibriumOn_mul_zero :
    IsZeroSumNashEquilibriumOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      (fun x y : ℝ ↦ x * y) 0 0 :=
  isZeroSumNashEquilibriumOn_iff_isSaddlePointOn.2
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun _ _ _ _ ↦ by simp only [zero_mul, mul_zero, le_refl]⟩

/-- Non-degenerate witness: $(0, 0)$ is a Stackelberg equilibrium for the bilinear payoff
$f(x, y) = x y$ on $[-1, 1] \times [-1, 1]$. -/
theorem isStackelbergEquilibriumOn_mul_zero :
    IsStackelbergEquilibriumOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      (fun x y : ℝ ↦ x * y) 0 0 :=
  isZeroSumNashEquilibriumOn_mul_zero.isStackelbergEquilibriumOn

end StackelbergEquilibria

end PaperLib.GameTheory
