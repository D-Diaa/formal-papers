/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.CompletelyMonotone.HankelKernel
import PaperLib.InformationTheory.Entropy.Differential
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# Fisher Information Along Heat Flow and the Gaussian Completely Monotone Conjecture

This module defines the location Fisher information trajectory along the one-dimensional
Gaussian heat flow $t \mapsto J(P_0 * \mathcal{N}(0, t))$ for $t > 0$, states the canonical open
predicate `PaperLib.InformationTheory.GaussianCompletelyMonotoneConjecture` (McKean 1966;
Cheng 2013; Cheng–Geng 2015; Ledoux–Nair–Wang 2021; Cheng 2022), establishes its equivalences
with the smoothed-density Fisher information and random-variable formulations, proves
unconditional complete monotonicity for Gaussian and Dirac initial laws, and records the
conditional logarithmic convexity and Turán–Fink derivative inequalities implied by the
conjecture. All definitions and results are established under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.fisherInfoAlongHeatFlow`: location Fisher information trajectory
  $t \mapsto J(P_0 * \mathcal{N}(0, t))$ along 1D Gaussian heat flow.
* `PaperLib.InformationTheory.GaussianCompletelyMonotoneConjecture`: open predicate asserting
  that `fisherInfoAlongHeatFlow P₀` is completely monotone on `(0, ∞)` for every Borel
  probability measure `P₀` on `ℝ`.

## Main results

* `PaperLib.InformationTheory.fisherInfoAlongHeatFlow_eq_gaussianSmoothedFisherInfo`,
  `PaperLib.InformationTheory.fisherInfoAlongHeatFlow_nonneg`,
  `PaperLib.InformationTheory.fisherInfoAlongHeatFlow_pos`,
  `PaperLib.InformationTheory.fisherInfoAlongHeatFlow_gaussianReal`,
  `PaperLib.InformationTheory.fisherInfoAlongHeatFlow_dirac`: smoothed-density identification,
  positivity, and exact Gaussian and Dirac trajectories.
* `PaperLib.InformationTheory.gaussianCompletelyMonotoneConjecture_iff_smoothedFisherInfo`,
  `PaperLib.InformationTheory.gaussianCompletelyMonotoneConjecture_iff_rv`: equivalent
  smoothed-density and random-variable formulations of GCMC.
* `PaperLib.InformationTheory.isCompletelyMonotoneOnIoi_fisherInfoAlongHeatFlow_gaussianReal`,
  `PaperLib.InformationTheory.isCompletelyMonotoneOnIoi_fisherInfoAlongHeatFlow_dirac`:
  unconditional complete monotonicity for Gaussian and Dirac initial laws.
* `PaperLib.InformationTheory.convexOn_log_fisherInfoAlongHeatFlow_of_gcmc`,
  `PaperLib.InformationTheory.sq_iteratedDeriv_succ_fisherInfoAlongHeatFlow_le_of_gcmc`:
  conditional logarithmic convexity and Turán–Fink derivative inequalities under GCMC.

## References

* H. P. McKean, *Speed of approach to equilibrium for Kac's caricature of a Maxwellian gas*,
  Arch. Ration. Mech. Anal. (1966), doi:10.1007/bf00264463.
* F. Cheng and Y. Geng, *Higher Order Derivatives in Costa's Entropy Power Inequality*, IEEE
  Trans. Inform. Theory (2015), doi:10.1109/tit.2015.2480401.
* O. Johnson, *Information Theory and the Central Limit Theorem*, Imperial College Press (2004),
  doi:10.1142/p341.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften **348**, Springer (2014), ISBN 978-3-319-00226-2,
  doi:10.1007/978-3-319-00227-9.

## Tags

Fisher information, Gaussian heat flow, complete monotonicity, log-convexity
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Location Fisher information along Gaussian heat flow -/

section HeatFlowFisherTrajectory

/-- Location Fisher information $t \mapsto J(P_0 * \mathcal{N}(0, t))$ of a probability measure
`P₀` on `ℝ` evolved along the one-dimensional Gaussian heat flow (`t > 0`, extended by totalized
real projection on `t ≤ 0` via `t.toNNReal = 0` and `ENNReal.toReal ⊤ = 0`). -/
@[expose]
def fisherInfoAlongHeatFlow (P₀ : Measure ℝ) (t : ℝ) : ℝ :=
  (locationFisherInfo (P₀ ∗ gaussianReal 0 t.toNNReal)).toReal

/-- Definitional unfolding of `PaperLib.InformationTheory.fisherInfoAlongHeatFlow`. -/
lemma fisherInfoAlongHeatFlow_def (P₀ : Measure ℝ) (t : ℝ) :
    fisherInfoAlongHeatFlow P₀ t =
      (locationFisherInfo (P₀ ∗ gaussianReal 0 t.toNNReal)).toReal :=
  rfl

/-- For `t > 0` and any probability measure `P₀` on `ℝ`, `fisherInfoAlongHeatFlow P₀ t` coincides
with `ProbabilityTheory.gaussianSmoothedFisherInfo P₀ t`. -/
theorem fisherInfoAlongHeatFlow_eq_gaussianSmoothedFisherInfo (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {t : ℝ} (ht : 0 < t) :
    fisherInfoAlongHeatFlow P₀ t = gaussianSmoothedFisherInfo P₀ t := by
  rw [fisherInfoAlongHeatFlow_def, locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht,
    ENNReal.toReal_ofReal]
  rw [gaussianSmoothedFisherInfo_def]
  exact integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos P₀ ht y).le

/-- Nonnegativity of `fisherInfoAlongHeatFlow`. -/
theorem fisherInfoAlongHeatFlow_nonneg (P₀ : Measure ℝ) (t : ℝ) :
    0 ≤ fisherInfoAlongHeatFlow P₀ t :=
  ENNReal.toReal_nonneg

/-- Strict positivity of `fisherInfoAlongHeatFlow P₀ t` for every probability measure `P₀` on `ℝ`
and every `t > 0`. -/
theorem fisherInfoAlongHeatFlow_pos (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {t : ℝ}
    (ht : 0 < t) : 0 < fisherInfoAlongHeatFlow P₀ t := by
  have hfin : locationFisherInfo (P₀ ∗ gaussianReal 0 t.toNNReal) ≠ ⊤ := by
    rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_pos (locationFisherInfo_pos _).ne' hfin

/-- Exact evaluation on a Gaussian initial distribution `P₀ = gaussianReal m v`: for `t > 0`,
`fisherInfoAlongHeatFlow (gaussianReal m v) t = ((v : ℝ) + t)⁻¹`. -/
theorem fisherInfoAlongHeatFlow_gaussianReal (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    fisherInfoAlongHeatFlow (gaussianReal m v) t = ((v : ℝ) + t)⁻¹ := by
  rw [fisherInfoAlongHeatFlow_def, gaussianReal_conv_gaussianReal, add_zero,
    locationFisherInfo_gaussianReal m (v + t.toNNReal), ENNReal.toReal_inv,
    ENNReal.coe_toReal, NNReal.coe_add, Real.coe_toNNReal t ht.le]

/-- Exact evaluation on a Dirac initial distribution `P₀ = Measure.dirac c`: for `t > 0`,
`fisherInfoAlongHeatFlow (Measure.dirac c) t = t⁻¹`. -/
theorem fisherInfoAlongHeatFlow_dirac (c : ℝ) {t : ℝ} (ht : 0 < t) :
    fisherInfoAlongHeatFlow (Measure.dirac c) t = t⁻¹ := by
  rw [← gaussianReal_zero_var, fisherInfoAlongHeatFlow_gaussianReal c 0 ht, NNReal.coe_zero,
    zero_add]

end HeatFlowFisherTrajectory

/-! ### Canonical Gaussian Completely Monotone Conjecture Predicate -/

section ConjecturePredicate

/-- **Gaussian Completely Monotone Conjecture (GCMC)** (McKean 1966; Cheng 2013; Cheng–Geng 2015;
Ledoux–Nair–Wang 2021; Cheng 2022): for every Borel probability measure `P₀` on `ℝ`, the location
Fisher information $t \mapsto J(P_0 * \mathcal{N}(0, t))$ along Gaussian heat flow is completely
monotone on $(0, \infty)$, i.e., smooth on $(0, \infty)$ with
$(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}t^n} J(P_0 * \mathcal{N}(0, t)) \ge 0$ for all $n \ge 0$
and $t > 0$. -/
@[expose]
def GaussianCompletelyMonotoneConjecture : Prop :=
  ∀ (P₀ : Measure ℝ) [IsProbabilityMeasure P₀],
    TauCeti.IsCompletelyMonotoneOnIoi (fisherInfoAlongHeatFlow P₀)

/-- Definitional unfolding of
`PaperLib.InformationTheory.GaussianCompletelyMonotoneConjecture`. -/
lemma gaussianCompletelyMonotoneConjecture_def :
    GaussianCompletelyMonotoneConjecture =
      (∀ (P₀ : Measure ℝ) [IsProbabilityMeasure P₀],
        TauCeti.IsCompletelyMonotoneOnIoi (fisherInfoAlongHeatFlow P₀)) :=
  rfl

/-- Logical unfolding of `PaperLib.InformationTheory.GaussianCompletelyMonotoneConjecture`. -/
theorem gaussianCompletelyMonotoneConjecture_iff :
    GaussianCompletelyMonotoneConjecture ↔
      ∀ (P₀ : Measure ℝ) [IsProbabilityMeasure P₀],
        TauCeti.IsCompletelyMonotoneOnIoi (fisherInfoAlongHeatFlow P₀) :=
  Iff.rfl

/-- Equivalence of `GaussianCompletelyMonotoneConjecture` with complete monotonicity of
`ProbabilityTheory.gaussianSmoothedFisherInfo P₀` on `(0, ∞)`. -/
theorem gaussianCompletelyMonotoneConjecture_iff_smoothedFisherInfo :
    GaussianCompletelyMonotoneConjecture ↔
      ∀ (P₀ : Measure ℝ) [IsProbabilityMeasure P₀],
        TauCeti.IsCompletelyMonotoneOnIoi (gaussianSmoothedFisherInfo P₀) := by
  refine ⟨fun h P₀ _ ↦ (h P₀).congr fun t ht ↦ ?_,
    fun h P₀ _ ↦ (h P₀).congr fun t ht ↦ ?_⟩
  · exact (fisherInfoAlongHeatFlow_eq_gaussianSmoothedFisherInfo P₀ ht).symm
  · exact fisherInfoAlongHeatFlow_eq_gaussianSmoothedFisherInfo P₀ ht

/-- Equivalence of `GaussianCompletelyMonotoneConjecture` with the random-variable formulation
for arbitrary real-valued measurable random variables on probability spaces. -/
theorem gaussianCompletelyMonotoneConjecture_iff_rv :
    GaussianCompletelyMonotoneConjecture ↔
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
        Measurable X →
          TauCeti.IsCompletelyMonotoneOnIoi
            (fun t ↦ (locationFisherInfo ((P.map X) ∗ gaussianReal 0 t.toNNReal)).toReal) := by
  refine ⟨fun h Ω _ P _ X hX ↦ ?_, fun h P₀ _ ↦ ?_⟩
  · have hprob : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact h (P.map X)
  · let e : ULift ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
    have hprob : IsProbabilityMeasure (P₀.map e.symm) :=
      ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    refine (h (ULift ℝ) (P₀.map e.symm) e e.measurable).congr fun t _ ↦ ?_
    rw [fisherInfoAlongHeatFlow_def, Measure.map_map e.measurable e.symm.measurable,
      e.self_comp_symm, Measure.map_id]

end ConjecturePredicate

/-! ### Unconditional Gaussian and Dirac Complete Monotonicity -/

section UnconditionalCases

/-- **Unconditional Gaussian case of GCMC**: for every Gaussian initial distribution
`gaussianReal m v` (`m : ℝ`, `v : ℝ≥0`), `t ↦ fisherInfoAlongHeatFlow (gaussianReal m v) t` is
completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_fisherInfoAlongHeatFlow_gaussianReal (m : ℝ) (v : ℝ≥0) :
    TauCeti.IsCompletelyMonotoneOnIoi (fisherInfoAlongHeatFlow (gaussianReal m v)) := by
  by_cases hv : v = 0
  · subst hv
    refine TauCeti.isCompletelyMonotoneOnIoi_one_div.congr fun t ht ↦ ?_
    dsimp only
    rw [fisherInfoAlongHeatFlow_gaussianReal m 0 ht, NNReal.coe_zero, zero_add, one_div]
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hshift : TauCeti.IsCompletelyMonotoneOnIoi (fun t : ℝ ↦ 1 / (t + (v : ℝ))) :=
      (TauCeti.isCompletelyMonotoneOnIoi_one_div.isCompletelyMonotone_comp_add_const
        hv_pos).isCompletelyMonotoneOnIoi
    refine hshift.congr fun t ht ↦ ?_
    dsimp only
    rw [fisherInfoAlongHeatFlow_gaussianReal m v ht, one_div, add_comm]

/-- **Unconditional Dirac case of GCMC**: for every point mass `Measure.dirac c` (`c : ℝ`),
`t ↦ fisherInfoAlongHeatFlow (Measure.dirac c) t` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_fisherInfoAlongHeatFlow_dirac (c : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (fisherInfoAlongHeatFlow (Measure.dirac c)) := by
  rw [← gaussianReal_zero_var]
  exact isCompletelyMonotoneOnIoi_fisherInfoAlongHeatFlow_gaussianReal c 0

end UnconditionalCases

/-! ### Conditional Logarithmic Convexity and Turán–Fink Inequalities -/

section ConditionalConsequences

/-- Under `GaussianCompletelyMonotoneConjecture`, `t ↦ Real.log (fisherInfoAlongHeatFlow P₀ t)`
is convex on `(0, ∞)` for every probability measure `P₀` on `ℝ`. -/
theorem convexOn_log_fisherInfoAlongHeatFlow_of_gcmc
    (hgcmc : GaussianCompletelyMonotoneConjecture) (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    ConvexOn ℝ (Ioi 0) (fun t ↦ Real.log (fisherInfoAlongHeatFlow P₀ t)) :=
  (hgcmc P₀).convexOn_log ⟨1, zero_lt_one, (fisherInfoAlongHeatFlow_pos P₀ zero_lt_one).ne'⟩

/-- Under `GaussianCompletelyMonotoneConjecture`, the iterated derivatives of
`fisherInfoAlongHeatFlow P₀` satisfy the Turán–Fink log-convexity inequality
`(f^{(n+1)}(t))^2 ≤ f^{(n)}(t) f^{(n+2)}(t)` for all `n : ℕ` and `t > 0`. -/
theorem sq_iteratedDeriv_succ_fisherInfoAlongHeatFlow_le_of_gcmc
    (hgcmc : GaussianCompletelyMonotoneConjecture) (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (iteratedDeriv (n + 1) (fisherInfoAlongHeatFlow P₀) t) ^ 2 ≤
      iteratedDeriv n (fisherInfoAlongHeatFlow P₀) t *
        iteratedDeriv (n + 2) (fisherInfoAlongHeatFlow P₀) t :=
  (hgcmc P₀).sq_iteratedDeriv_succ_le n ht

end ConditionalConsequences

end PaperLib.InformationTheory
