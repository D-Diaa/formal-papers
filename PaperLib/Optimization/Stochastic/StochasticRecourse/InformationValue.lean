module

public import PaperLib.Optimization.Stochastic.StochasticRecourse.Basic

import Mathlib.Analysis.Convex.Integral
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Expected Value of Perfect Information, Value of the Stochastic Solution, and Madansky Bounds

Core stochastic programming inequalities and characterizations over `ℝ` (Madansky 1960; Birge and
Louveaux, Ch. 4) built on `PaperLib.Optimization.Stochastic.StochasticRecourse.Basic`:
1. **EVPI and VSS functionals**: measure-theoretic (`evpiMax`, `vssMax`, `evpiMin`, `vssMin`) and
   finite-scenario (`weightedEvpiMax`, `weightedVssMax`, `weightedEvpiMin`, `weightedVssMin`),
   negation invariance under `f = -v`, and attained-optimizer representations.
2. **Birge–Louveaux nonnegativity**: `0 ≤ evpi` and `0 ≤ vss` in both measure-theoretic and
   finite-scenario settings and in both supremum/infimum and attained forms.
3. **Exact zero-gap characterizations**: `EVPI = 0` iff an attained `RP` optimizer is scenario-wise
   optimal `μ`-a.e. (or for all `0 < p s`); `VSS = 0` iff `xEV ∈ X` optimizes the expected
   objective over `X`.
4. **Madansky's inequality and four-term chains**: slicewise bounds (`RP ≤ EV`, `EV ≤ RP`),
   envelope and joint-concavity/convexity Madansky bounds (`WS ≤ EV`, `EV ≤ WS`), and the full
   chains `EMS ≤ RP ≤ WS ≤ EV` and `EV ≤ WS ≤ RP ≤ EEV`.
5. **Two-scenario (`Fin 2`) sharpness witnesses**: strict positivity, simultaneous zero,
   separation (`VSS = 0 < EVPI`), non-concave counterexample, and bilinear slicewise-concave
   counterexample showing necessity of joint concavity.

## Main definitions

- `PaperLib.Optimization.evpiMax`, `PaperLib.Optimization.vssMax`,
  `PaperLib.Optimization.evpiMin`, `PaperLib.Optimization.vssMin`.
- `PaperLib.Optimization.weightedEvpiMax`, `PaperLib.Optimization.weightedVssMax`,
  `PaperLib.Optimization.weightedEvpiMin`, `PaperLib.Optimization.weightedVssMin`.

## Main results

- `PaperLib.Optimization.evpiMax_nonneg`, `PaperLib.Optimization.vssMax_nonneg`,
  `PaperLib.Optimization.evpiMin_nonneg`, `PaperLib.Optimization.vssMin_nonneg`,
  `PaperLib.Optimization.weightedEvpiMax_nonneg`, `PaperLib.Optimization.weightedVssMax_nonneg`,
  `PaperLib.Optimization.weightedEvpiMin_nonneg`, `PaperLib.Optimization.weightedVssMin_nonneg`.
- `PaperLib.Optimization.evpiMax_eq_zero_iff_ae_sSup_eq_of_isMaxOn`,
  `PaperLib.Optimization.evpiMax_eq_zero_iff_of_isMaxOn`,
  `PaperLib.Optimization.evpiMin_eq_zero_iff_of_isMinOn`,
  `PaperLib.Optimization.weightedEvpiMax_eq_zero_iff_of_isMaxOn`,
  `PaperLib.Optimization.weightedEvpiMin_eq_zero_iff_of_isMinOn`,
  `PaperLib.Optimization.vssMax_eq_zero_iff`, `PaperLib.Optimization.vssMax_eq_zero_iff_of_isMaxOn`,
  `PaperLib.Optimization.vssMin_eq_zero_iff_of_isMinOn`,
  `PaperLib.Optimization.weightedVssMax_eq_zero_iff_of_isMaxOn`,
  `PaperLib.Optimization.weightedVssMin_eq_zero_iff_of_isMinOn`.
- `PaperLib.Optimization.weightedWaitAndSeeSupVal_le_sSup_weightedScenarioPoint`,
  `PaperLib.Optimization.sInf_weightedScenarioPoint_le_weightedWaitAndSeeInfVal`,
  `PaperLib.Optimization.birge_louveaux_max_chain`,
  `PaperLib.Optimization.birge_louveaux_min_chain`.
- `PaperLib.Optimization.exists_fin_two_evpiMax_pos_and_vssMax_pos`,
  `PaperLib.Optimization.exists_fin_two_evpiMax_eq_zero_and_vssMax_eq_zero`,
  `PaperLib.Optimization.exists_fin_two_vssMax_eq_zero_and_evpiMax_pos`,
  `PaperLib.Optimization.exists_fin_two_nonconcave_madansky_counterexample`,
  `PaperLib.Optimization.exists_fin_two_slicewise_concave_ws_gt_ev`.

## References

- A. Madansky, *Inequalities for Stochastic Linear Programming Problems*, Manage. Sci. 6 (1960),
  197–204, `doi:10.1287/mnsc.6.2.197`.
- J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, 2nd ed., Springer (2011),
  `doi:10.1007/978-1-4614-0237-4`.
- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM (2009),
  `doi:10.1137/1.9780898718751`.
- J. R. Birge, *The value of the stochastic solution in stochastic linear programs with fixed
  recourse*, Math. Program. 24 (1982), 314–325, `doi:10.1007/bf01585113`.
- C. C. Huang, W. T. Ziemba, and A. Ben-Tal, *Bounds on the Expectation of a Convex Function of a
  Random Variable: With Applications to Stochastic Programming*, Oper. Res. 25 (1977), 315–325,
  `doi:10.1287/opre.25.2.315`.
- D. W. Walkup and R. J.-B. Wets, *Stochastic Programs with Recourse*, SIAM J. Appl. Math. 15
  (1967), 1299–1314, `doi:10.1137/0115113`.
-/

public section

open MeasureTheory

namespace PaperLib.Optimization

/-! ### 1. EVPI and VSS definitions, negation invariance, and attained representations -/

section Definitions

section MeasureDefs
variable {Ω α Ξ : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic Expected Value of Perfect Information (maximization). -/
noncomputable def evpiMax (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  waitAndSeeSupVal μ X v ξ - recourseSupVal μ X v ξ

lemma evpiMax_def (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMax μ X v ξ = waitAndSeeSupVal μ X v ξ - recourseSupVal μ X v ξ := by rfl

@[simp, grind =] lemma evpiMax_apply (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMax μ X v ξ = waitAndSeeSupVal μ X v ξ - recourseSupVal μ X v ξ := by rfl

/-- Measure-theoretic Value of the Stochastic Solution (maximization) relative to `xEV`. -/
noncomputable def vssMax (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) : ℝ :=
  recourseSupVal μ X v ξ - expectedObjective μ v ξ xEV

lemma vssMax_def (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) :
    vssMax μ X v ξ xEV = recourseSupVal μ X v ξ - expectedObjective μ v ξ xEV := by rfl

@[simp, grind =] lemma vssMax_apply (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ)
    (xEV : α) : vssMax μ X v ξ xEV = recourseSupVal μ X v ξ - expectedObjective μ v ξ xEV := by rfl

/-- Measure-theoretic Expected Value of Perfect Information (minimization). -/
noncomputable def evpiMin (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  recourseInfVal μ X f ξ - waitAndSeeInfVal μ X f ξ

lemma evpiMin_def (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMin μ X f ξ = recourseInfVal μ X f ξ - waitAndSeeInfVal μ X f ξ := by rfl

@[simp, grind =] lemma evpiMin_apply (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMin μ X f ξ = recourseInfVal μ X f ξ - waitAndSeeInfVal μ X f ξ := by rfl

/-- Measure-theoretic Value of the Stochastic Solution (minimization) relative to `xEV`. -/
noncomputable def vssMin (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) : ℝ :=
  expectedObjective μ f ξ xEV - recourseInfVal μ X f ξ

lemma vssMin_def (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) :
    vssMin μ X f ξ xEV = expectedObjective μ f ξ xEV - recourseInfVal μ X f ξ := by rfl

@[simp, grind =] lemma vssMin_apply (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ)
    (xEV : α) : vssMin μ X f ξ xEV = expectedObjective μ f ξ xEV - recourseInfVal μ X f ξ := by rfl

/-- Cost-payoff negation invariance `evpiMin μ X (-v) ξ = evpiMax μ X v ξ`. -/
theorem evpiMin_neg (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMin μ X (fun x ξ₀ ↦ -v x ξ₀) ξ = evpiMax μ X v ξ := by
  rw [evpiMin_apply, evpiMax_apply, recourseInfVal_neg, waitAndSeeInfVal_neg]; ring

/-- Cost-payoff negation invariance `evpiMax μ X (-f) ξ = evpiMin μ X f ξ`. -/
theorem evpiMax_neg (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    evpiMax μ X (fun x ξ₀ ↦ -f x ξ₀) ξ = evpiMin μ X f ξ := by
  rw [evpiMax_apply, evpiMin_apply, recourseSupVal_neg, waitAndSeeSupVal_neg]; ring

/-- Cost-payoff negation invariance `vssMin μ X (-v) ξ xEV = vssMax μ X v ξ xEV`. -/
theorem vssMin_neg (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) :
    vssMin μ X (fun x ξ₀ ↦ -v x ξ₀) ξ xEV = vssMax μ X v ξ xEV := by
  rw [vssMin_apply, vssMax_apply, recourseInfVal_neg, expectedObjective_neg]; ring

/-- Cost-payoff negation invariance `vssMax μ X (-f) ξ xEV = vssMin μ X f ξ xEV`. -/
theorem vssMax_neg (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) (xEV : α) :
    vssMax μ X (fun x ξ₀ ↦ -f x ξ₀) ξ xEV = vssMin μ X f ξ xEV := by
  rw [vssMax_apply, vssMin_apply, recourseSupVal_neg, expectedObjective_neg]; ring

/-- Attained-optimizer representation of `evpiMax` at an `RP` maximizer `xRP ∈ X`. -/
theorem evpiMax_eq_of_isMaxOn {μ : Measure Ω} {X : Set α} {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α}
    (hxRP : xRP ∈ X) (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP) :
    evpiMax μ X v ξ = waitAndSeeSupVal μ X v ξ - expectedObjective μ v ξ xRP := by
  rw [evpiMax_apply, recourseSupVal_eq_of_isMaxOn hxRP hRP]

/-- Attained-optimizer representation of `vssMax` at an `RP` maximizer `xRP ∈ X`. -/
theorem vssMax_eq_of_isMaxOn {μ : Measure Ω} {X : Set α} {v : α → Ξ → ℝ} {ξ : Ω → Ξ}
    {xRP xEV : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP) :
    vssMax μ X v ξ xEV = expectedObjective μ v ξ xRP - expectedObjective μ v ξ xEV := by
  rw [vssMax_apply, recourseSupVal_eq_of_isMaxOn hxRP hRP]

/-- Attained-optimizer representation of `evpiMin` at an `RP` minimizer `xRP ∈ X`. -/
theorem evpiMin_eq_of_isMinOn {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α}
    (hxRP : xRP ∈ X) (hRP : IsMinOn (expectedObjective μ f ξ) X xRP) :
    evpiMin μ X f ξ = expectedObjective μ f ξ xRP - waitAndSeeInfVal μ X f ξ := by
  rw [evpiMin_apply, recourseInfVal_eq_of_isMinOn hxRP hRP]

/-- Attained-optimizer representation of `vssMin` at an `RP` minimizer `xRP ∈ X`. -/
theorem vssMin_eq_of_isMinOn {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ}
    {xRP xEV : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (expectedObjective μ f ξ) X xRP) :
    vssMin μ X f ξ xEV = expectedObjective μ f ξ xEV - expectedObjective μ f ξ xRP := by
  rw [vssMin_apply, recourseInfVal_eq_of_isMinOn hxRP hRP]

end MeasureDefs

section WeightedDefs
variable {S α Ξ : Type*} [Fintype S]

/-- Finite-scenario Expected Value of Perfect Information (maximization). -/
noncomputable def weightedEvpiMax (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) : ℝ :=
  weightedWaitAndSeeSupVal p X v ξ - weightedRecourseSupVal p X v ξ

lemma weightedEvpiMax_def (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMax p X v ξ =
      weightedWaitAndSeeSupVal p X v ξ - weightedRecourseSupVal p X v ξ := by rfl

@[simp, grind =] lemma weightedEvpiMax_apply (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMax p X v ξ =
      weightedWaitAndSeeSupVal p X v ξ - weightedRecourseSupVal p X v ξ := by rfl

/-- Finite-scenario Value of the Stochastic Solution (maximization) relative to `xEV`. -/
noncomputable def weightedVssMax (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ)
    (xEV : α) : ℝ := weightedRecourseSupVal p X v ξ - weightedObjective p v ξ xEV

lemma weightedVssMax_def (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) (xEV : α) :
    weightedVssMax p X v ξ xEV =
      weightedRecourseSupVal p X v ξ - weightedObjective p v ξ xEV := by rfl

@[simp, grind =] lemma weightedVssMax_apply (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ)
    (xEV : α) :
    weightedVssMax p X v ξ xEV =
      weightedRecourseSupVal p X v ξ - weightedObjective p v ξ xEV := by rfl

/-- Finite-scenario Expected Value of Perfect Information (minimization). -/
noncomputable def weightedEvpiMin (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) : ℝ :=
  weightedRecourseInfVal p X f ξ - weightedWaitAndSeeInfVal p X f ξ

lemma weightedEvpiMin_def (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMin p X f ξ =
      weightedRecourseInfVal p X f ξ - weightedWaitAndSeeInfVal p X f ξ := by rfl

@[simp, grind =] lemma weightedEvpiMin_apply (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMin p X f ξ =
      weightedRecourseInfVal p X f ξ - weightedWaitAndSeeInfVal p X f ξ := by rfl

/-- Finite-scenario Value of the Stochastic Solution (minimization) relative to `xEV`. -/
noncomputable def weightedVssMin (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ)
    (xEV : α) : ℝ := weightedObjective p f ξ xEV - weightedRecourseInfVal p X f ξ

lemma weightedVssMin_def (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) (xEV : α) :
    weightedVssMin p X f ξ xEV =
      weightedObjective p f ξ xEV - weightedRecourseInfVal p X f ξ := by rfl

@[simp, grind =] lemma weightedVssMin_apply (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ)
    (xEV : α) :
    weightedVssMin p X f ξ xEV =
      weightedObjective p f ξ xEV - weightedRecourseInfVal p X f ξ := by rfl

/-- Cost-payoff negation invariance `weightedEvpiMin p X (-v) ξ = weightedEvpiMax p X v ξ`. -/
theorem weightedEvpiMin_neg (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMin p X (fun x ξ₀ ↦ -v x ξ₀) ξ = weightedEvpiMax p X v ξ := by
  rw [weightedEvpiMin_apply, weightedEvpiMax_apply, weightedRecourseInfVal_neg,
    weightedWaitAndSeeInfVal_neg]; ring

/-- Cost-payoff negation invariance `weightedEvpiMax p X (-f) ξ = weightedEvpiMin p X f ξ`. -/
theorem weightedEvpiMax_neg (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedEvpiMax p X (fun x ξ₀ ↦ -f x ξ₀) ξ = weightedEvpiMin p X f ξ := by
  rw [weightedEvpiMax_apply, weightedEvpiMin_apply, weightedRecourseSupVal_neg,
    weightedWaitAndSeeSupVal_neg]; ring

/-- Cost-payoff negation invariance `weightedVssMin p X (-v) ξ xEV = weightedVssMax p X v ξ xEV`. -/
theorem weightedVssMin_neg (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) (xEV : α) :
    weightedVssMin p X (fun x ξ₀ ↦ -v x ξ₀) ξ xEV = weightedVssMax p X v ξ xEV := by
  rw [weightedVssMin_apply, weightedVssMax_apply, weightedRecourseInfVal_neg,
    weightedObjective_neg]; ring

/-- Cost-payoff negation invariance `weightedVssMax p X (-f) ξ xEV = weightedVssMin p X f ξ xEV`. -/
theorem weightedVssMax_neg (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) (xEV : α) :
    weightedVssMax p X (fun x ξ₀ ↦ -f x ξ₀) ξ xEV = weightedVssMin p X f ξ xEV := by
  rw [weightedVssMax_apply, weightedVssMin_apply, weightedRecourseSupVal_neg,
    weightedObjective_neg]; ring

/-- Attained-optimizer representation of `weightedEvpiMax` at an `RP` maximizer `xRP ∈ X`. -/
theorem weightedEvpiMax_eq_of_isMaxOn {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) :
    weightedEvpiMax p X v ξ = weightedWaitAndSeeSupVal p X v ξ - weightedObjective p v ξ xRP := by
  rw [weightedEvpiMax_apply, weightedRecourseSupVal_eq_of_isMaxOn hxRP hRP]

/-- Scenario-gap sum representation of `weightedEvpiMax` at an `RP` maximizer `xRP ∈ X`. -/
theorem weightedEvpiMax_eq_sum_sub_of_isMaxOn {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) :
    weightedEvpiMax p X v ξ = ∑ s, p s * (sSup ((fun x ↦ v x (ξ s)) '' X) - v xRP (ξ s)) := by
  rw [weightedEvpiMax_eq_of_isMaxOn hxRP hRP, weightedWaitAndSeeSupVal_apply,
    weightedObjective_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Attained-optimizer representation of `weightedVssMax` at an `RP` maximizer `xRP ∈ X`. -/
theorem weightedVssMax_eq_of_isMaxOn {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP xEV : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) :
    weightedVssMax p X v ξ xEV = weightedObjective p v ξ xRP - weightedObjective p v ξ xEV := by
  rw [weightedVssMax_apply, weightedRecourseSupVal_eq_of_isMaxOn hxRP hRP]

/-- Attained-optimizer representation of `weightedEvpiMin` at an `RP` minimizer `xRP ∈ X`. -/
theorem weightedEvpiMin_eq_of_isMinOn {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP) :
    weightedEvpiMin p X f ξ = weightedObjective p f ξ xRP - weightedWaitAndSeeInfVal p X f ξ := by
  rw [weightedEvpiMin_apply, weightedRecourseInfVal_eq_of_isMinOn hxRP hRP]

/-- Scenario-gap sum representation of `weightedEvpiMin` at an `RP` minimizer `xRP ∈ X`. -/
theorem weightedEvpiMin_eq_sum_sub_of_isMinOn {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP) :
    weightedEvpiMin p X f ξ = ∑ s, p s * (f xRP (ξ s) - sInf ((fun x ↦ f x (ξ s)) '' X)) := by
  rw [weightedEvpiMin_eq_of_isMinOn hxRP hRP, weightedWaitAndSeeInfVal_apply,
    weightedObjective_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Attained-optimizer representation of `weightedVssMin` at an `RP` minimizer `xRP ∈ X`. -/
theorem weightedVssMin_eq_of_isMinOn {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP xEV : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP) :
    weightedVssMin p X f ξ xEV = weightedObjective p f ξ xEV - weightedObjective p f ξ xRP := by
  rw [weightedVssMin_apply, weightedRecourseInfVal_eq_of_isMinOn hxRP hRP]

end WeightedDefs
end Definitions

private lemma bddAbove_image_neg_of_bddBelow {Y : Type*} {C : Set Y} {f : Y → ℝ}
    (h : BddBelow (f '' C)) : BddAbove ((fun y ↦ -f y) '' C) := by
  rcases h with ⟨m, hm⟩; exact ⟨-m, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hm ⟨y, hy, rfl⟩)⟩

private lemma integrable_sSup_neg_of_sInf {Ω α Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ}
    (h : Integrable (fun ω ↦ sInf ((fun y ↦ f y (ξ ω)) '' X)) μ) :
    Integrable (fun ω ↦ sSup ((fun y ↦ -f y (ξ ω)) '' X)) μ := by
  have hEq : (fun ω ↦ sSup ((fun y ↦ -f y (ξ ω)) '' X)) =
      fun ω ↦ -sInf ((fun y ↦ f y (ξ ω)) '' X) := funext fun _ ↦ sSup_image_neg _ _
  exact hEq ▸ h.neg

private lemma isMaxOn_neg_iff_isMinOn {Y : Type*} {C : Set Y} {f : Y → ℝ} {u : Y} :
    IsMaxOn (fun y ↦ -f y) C u ↔ IsMinOn f C u := by
  simp only [isMaxOn_iff, isMinOn_iff, neg_le_neg_iff]

private lemma isMaxOn_expectedObjective_neg_iff {Ω α Ξ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {u : α} :
    IsMaxOn (expectedObjective μ (fun x ξ₀ ↦ -f x ξ₀) ξ) X u ↔
      IsMinOn (expectedObjective μ f ξ) X u := by
  simp only [isMaxOn_iff, isMinOn_iff, expectedObjective_neg, neg_le_neg_iff]

private lemma isMaxOn_weightedObjective_neg_iff {S α Ξ : Type*} [Fintype S]
    {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ} {u : α} :
    IsMaxOn (weightedObjective p (fun x ξ₀ ↦ -f x ξ₀) ξ) X u ↔
      IsMinOn (weightedObjective p f ξ) X u := by
  simp only [isMaxOn_iff, isMinOn_iff, weightedObjective_neg, neg_le_neg_iff]

/-! ### 2. Fundamental Birge–Louveaux nonnegativity of EVPI and VSS -/

section Nonnegativity

section MeasureNonnegativity
variable {Ω α Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Set α}

/-- Pointwise-in-`x` bound `expectedObjective μ v ξ x ≤ waitAndSeeSupVal μ X v ξ` for `x ∈ X`. -/
theorem expectedObjective_le_waitAndSeeSupVal {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α} (hx : x ∈ X)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun y ↦ v y (ξ ω)) '' X))
    (hInt : Integrable (fun ω ↦ v x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun y ↦ v y (ξ ω)) '' X)) μ) :
    expectedObjective μ v ξ x ≤ waitAndSeeSupVal μ X v ξ := by
  rw [expectedObjective_apply, waitAndSeeSupVal_apply]
  exact integral_mono_ae hInt hIntWS (hBdd.mono fun _ hω ↦ le_csSup hω ⟨x, hx, rfl⟩)

/-- Bound `recourseSupVal μ X v ξ ≤ waitAndSeeSupVal μ X v ξ` on nonempty `X`. -/
theorem recourseSupVal_le_waitAndSeeSupVal {v : α → Ξ → ℝ} {ξ : Ω → Ξ} (hX : X.Nonempty)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun y ↦ v y (ξ ω)) '' X))
    (hInt : ∀ x ∈ X, Integrable (fun ω ↦ v x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun y ↦ v y (ξ ω)) '' X)) μ) :
    recourseSupVal μ X v ξ ≤ waitAndSeeSupVal μ X v ξ := by
  rw [recourseSupVal_apply]
  exact csSup_le (hX.image _) (by
    rintro _ ⟨x, hx, rfl⟩; exact expectedObjective_le_waitAndSeeSupVal hx hBdd (hInt x hx) hIntWS)

/-- Nonnegativity of `evpiMax` in supremum form (`0 ≤ evpiMax μ X v ξ`). -/
theorem evpiMax_nonneg {v : α → Ξ → ℝ} {ξ : Ω → Ξ} (hX : X.Nonempty)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun y ↦ v y (ξ ω)) '' X))
    (hInt : ∀ x ∈ X, Integrable (fun ω ↦ v x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun y ↦ v y (ξ ω)) '' X)) μ) :
    0 ≤ evpiMax μ X v ξ :=
  sub_nonneg.mpr (recourseSupVal_le_waitAndSeeSupVal hX hBdd hInt hIntWS)

/-- Nonnegativity of `evpiMax` at an attained `RP` maximizer `xRP ∈ X`. -/
theorem evpiMax_nonneg_of_isMaxOn {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α} (hxRP : xRP ∈ X)
    (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun y ↦ v y (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ v xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun y ↦ v y (ξ ω)) '' X)) μ) :
    0 ≤ evpiMax μ X v ξ := by
  rw [evpiMax_eq_of_isMaxOn hxRP hRP, sub_nonneg]
  exact expectedObjective_le_waitAndSeeSupVal hxRP hBdd hIntRP hIntWS

/-- Nonnegativity of `vssMax` for `xEV ∈ X` when `expectedObjective μ v ξ '' X` is bounded above. -/
theorem vssMax_nonneg {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddAbove ((expectedObjective μ v ξ) '' X)) : 0 ≤ vssMax μ X v ξ xEV :=
  sub_nonneg.mpr (le_recourseSupVal hxEV hBdd)

/-- Nonnegativity of `vssMax` for `xEV ∈ X` when an `RP` maximizer `xRP` exists on `X`. -/
theorem vssMax_nonneg_of_isMaxOn {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP) : 0 ≤ vssMax μ X v ξ xEV :=
  vssMax_nonneg hxEV (bddAbove_image_of_isMaxOn hRP)

/-- Pointwise-in-`x` bound `waitAndSeeInfVal μ X f ξ ≤ expectedObjective μ f ξ x` for `x ∈ X`. -/
theorem waitAndSeeInfVal_le_expectedObjective {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α} (hx : x ∈ X)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun y ↦ f y (ξ ω)) '' X))
    (hInt : Integrable (fun ω ↦ f x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun y ↦ f y (ξ ω)) '' X)) μ) :
    waitAndSeeInfVal μ X f ξ ≤ expectedObjective μ f ξ x := by
  have h := expectedObjective_le_waitAndSeeSupVal (v := fun y ξ₀ ↦ -f y ξ₀) hx
    (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω) hInt.neg
    (integrable_sSup_neg_of_sInf hIntWS)
  rw [expectedObjective_neg, waitAndSeeSupVal_neg] at h; linarith

/-- Bound `waitAndSeeInfVal μ X f ξ ≤ recourseInfVal μ X f ξ` on nonempty `X`. -/
theorem waitAndSeeInfVal_le_recourseInfVal {f : α → Ξ → ℝ} {ξ : Ω → Ξ} (hX : X.Nonempty)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun y ↦ f y (ξ ω)) '' X))
    (hInt : ∀ x ∈ X, Integrable (fun ω ↦ f x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun y ↦ f y (ξ ω)) '' X)) μ) :
    waitAndSeeInfVal μ X f ξ ≤ recourseInfVal μ X f ξ := by
  have h := recourseSupVal_le_waitAndSeeSupVal (v := fun y ξ₀ ↦ -f y ξ₀) hX
    (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω)
    (fun x hx ↦ (hInt x hx).neg) (integrable_sSup_neg_of_sInf hIntWS)
  rw [recourseSupVal_neg, waitAndSeeSupVal_neg] at h; linarith

/-- Nonnegativity of `evpiMin` in infimum form (`0 ≤ evpiMin μ X f ξ`). -/
theorem evpiMin_nonneg {f : α → Ξ → ℝ} {ξ : Ω → Ξ} (hX : X.Nonempty)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun y ↦ f y (ξ ω)) '' X))
    (hInt : ∀ x ∈ X, Integrable (fun ω ↦ f x (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun y ↦ f y (ξ ω)) '' X)) μ) :
    0 ≤ evpiMin μ X f ξ := by
  rw [← evpiMax_neg]
  exact evpiMax_nonneg hX (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω)
    (fun x hx ↦ (hInt x hx).neg) (integrable_sSup_neg_of_sInf hIntWS)

/-- Nonnegativity of `evpiMin` at an attained `RP` minimizer `xRP ∈ X`. -/
theorem evpiMin_nonneg_of_isMinOn {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α} (hxRP : xRP ∈ X)
    (hRP : IsMinOn (expectedObjective μ f ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun y ↦ f y (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ f xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun y ↦ f y (ξ ω)) '' X)) μ) :
    0 ≤ evpiMin μ X f ξ := by
  rw [← evpiMax_neg]
  exact evpiMax_nonneg_of_isMaxOn hxRP (isMaxOn_expectedObjective_neg_iff.mpr hRP)
    (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω) hIntRP.neg
    (integrable_sSup_neg_of_sInf hIntWS)

/-- Nonnegativity of `vssMin` for `xEV ∈ X` when `expectedObjective μ f ξ '' X` is bounded below. -/
theorem vssMin_nonneg {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddBelow ((expectedObjective μ f ξ) '' X)) : 0 ≤ vssMin μ X f ξ xEV :=
  sub_nonneg.mpr (recourseInfVal_le hxEV hBdd)

/-- Nonnegativity of `vssMin` for `xEV ∈ X` when an `RP` minimizer `xRP` exists on `X`. -/
theorem vssMin_nonneg_of_isMinOn {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMinOn (expectedObjective μ f ξ) X xRP) : 0 ≤ vssMin μ X f ξ xEV :=
  vssMin_nonneg hxEV (bddBelow_image_of_isMinOn hRP)

end MeasureNonnegativity

section WeightedNonnegativity
variable {S α Ξ : Type*} [Fintype S] {p : S → ℝ} {X : Set α}

/-- Pointwise-in-`x` bound `weightedObjective p v ξ x ≤ weightedWaitAndSeeSupVal p X v ξ`. -/
theorem weightedObjective_le_weightedWaitAndSeeSupVal {v : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hp : ∀ s, 0 ≤ p s) (hx : x ∈ X)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    weightedObjective p v ξ x ≤ weightedWaitAndSeeSupVal p X v ξ := by
  rw [weightedObjective_apply, weightedWaitAndSeeSupVal_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rcases eq_or_lt_of_le (hp s) with hZero | hPos
  · simp [← hZero]
  · exact mul_le_mul_of_nonneg_left (le_csSup (hBdd s hPos) ⟨x, hx, rfl⟩) hPos.le

/-- Scenario-wise upper bounds on positive-weight scenarios yield `BddAbove` for
`weightedObjective p v ξ '' X`. -/
theorem bddAbove_weightedObjective_image {v : α → Ξ → ℝ} {ξ : S → Ξ} (hp : ∀ s, 0 ≤ p s)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    BddAbove ((weightedObjective p v ξ) '' X) :=
  ⟨weightedWaitAndSeeSupVal p X v ξ, by
    rintro _ ⟨x, hx, rfl⟩; exact weightedObjective_le_weightedWaitAndSeeSupVal hp hx hBdd⟩

/-- Finite-scenario bound `weightedRecourseSupVal p X v ξ ≤ weightedWaitAndSeeSupVal p X v ξ`. -/
theorem weightedRecourseSupVal_le_weightedWaitAndSeeSupVal {v : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : ∀ s, 0 ≤ p s) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    weightedRecourseSupVal p X v ξ ≤ weightedWaitAndSeeSupVal p X v ξ := by
  rw [weightedRecourseSupVal_apply]
  exact csSup_le (hX.image _) (by
    rintro _ ⟨x, hx, rfl⟩; exact weightedObjective_le_weightedWaitAndSeeSupVal hp hx hBdd)

/-- Nonnegativity of `weightedEvpiMax` under nonnegative weights. -/
theorem weightedEvpiMax_nonneg {v : α → Ξ → ℝ} {ξ : S → Ξ} (hp : ∀ s, 0 ≤ p s) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMax p X v ξ :=
  sub_nonneg.mpr (weightedRecourseSupVal_le_weightedWaitAndSeeSupVal hp hX hBdd)

/-- Nonnegativity of `weightedEvpiMax` on the scenario probability simplex. -/
theorem IsScenarioSimplex.weightedEvpiMax_nonneg {v : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMax p X v ξ :=
  PaperLib.Optimization.weightedEvpiMax_nonneg hp.nonneg hX hBdd

/-- Nonnegativity of `weightedEvpiMax` at an attained `RP` maximizer `xRP ∈ X`. -/
theorem weightedEvpiMax_nonneg_of_isMaxOn {v : α → Ξ → ℝ} {ξ : S → Ξ} {xRP : α}
    (hp : ∀ s, 0 ≤ p s) (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMax p X v ξ := by
  rw [weightedEvpiMax_eq_of_isMaxOn hxRP hRP, sub_nonneg]
  exact weightedObjective_le_weightedWaitAndSeeSupVal hp hxRP hBdd

/-- Nonnegativity of `weightedVssMax` for `xEV ∈ X` when `weightedObjective p v ξ '' X` is bounded
above. -/
theorem weightedVssMax_nonneg {v : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddAbove ((weightedObjective p v ξ) '' X)) : 0 ≤ weightedVssMax p X v ξ xEV :=
  sub_nonneg.mpr (le_weightedRecourseSupVal hxEV hBdd)

/-- Nonnegativity of `weightedVssMax` for `xEV ∈ X` when an `RP` maximizer `xRP` exists on `X`. -/
theorem weightedVssMax_nonneg_of_isMaxOn {v : α → Ξ → ℝ} {ξ : S → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) : 0 ≤ weightedVssMax p X v ξ xEV :=
  weightedVssMax_nonneg hxEV (bddAbove_image_of_isMaxOn hRP)

/-- Nonnegativity of `weightedVssMax` on the scenario simplex from scenario-wise upper bounds. -/
theorem IsScenarioSimplex.weightedVssMax_nonneg {v : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α}
    (hp : IsScenarioSimplex p) (hxEV : xEV ∈ X)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X)) :
    0 ≤ weightedVssMax p X v ξ xEV :=
  PaperLib.Optimization.weightedVssMax_nonneg hxEV (bddAbove_weightedObjective_image hp.nonneg hBdd)

/-- Pointwise-in-`x` bound `weightedWaitAndSeeInfVal p X f ξ ≤ weightedObjective p f ξ x`. -/
theorem weightedWaitAndSeeInfVal_le_weightedObjective {f : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hp : ∀ s, 0 ≤ p s) (hx : x ∈ X)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    weightedWaitAndSeeInfVal p X f ξ ≤ weightedObjective p f ξ x := by
  have h := weightedObjective_le_weightedWaitAndSeeSupVal (v := fun y ξ₀ ↦ -f y ξ₀) hp hx
    fun s hs ↦ bddAbove_image_neg_of_bddBelow (hBdd s hs)
  rw [weightedObjective_neg, weightedWaitAndSeeSupVal_neg] at h; linarith

/-- Scenario-wise lower bounds on positive-weight scenarios yield `BddBelow` for
`weightedObjective p f ξ '' X`. -/
theorem bddBelow_weightedObjective_image {f : α → Ξ → ℝ} {ξ : S → Ξ} (hp : ∀ s, 0 ≤ p s)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    BddBelow ((weightedObjective p f ξ) '' X) :=
  ⟨weightedWaitAndSeeInfVal p X f ξ, by
    rintro _ ⟨x, hx, rfl⟩; exact weightedWaitAndSeeInfVal_le_weightedObjective hp hx hBdd⟩

/-- Finite-scenario bound `weightedWaitAndSeeInfVal p X f ξ ≤ weightedRecourseInfVal p X f ξ`. -/
theorem weightedWaitAndSeeInfVal_le_weightedRecourseInfVal {f : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : ∀ s, 0 ≤ p s) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    weightedWaitAndSeeInfVal p X f ξ ≤ weightedRecourseInfVal p X f ξ := by
  have h := weightedRecourseSupVal_le_weightedWaitAndSeeSupVal (v := fun y ξ₀ ↦ -f y ξ₀) hp hX
    fun s hs ↦ bddAbove_image_neg_of_bddBelow (hBdd s hs)
  rw [weightedRecourseSupVal_neg, weightedWaitAndSeeSupVal_neg] at h; linarith

/-- Nonnegativity of `weightedEvpiMin` under nonnegative weights. -/
theorem weightedEvpiMin_nonneg {f : α → Ξ → ℝ} {ξ : S → Ξ} (hp : ∀ s, 0 ≤ p s) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMin p X f ξ := by
  rw [← weightedEvpiMax_neg]
  exact weightedEvpiMax_nonneg hp hX fun s hs ↦ bddAbove_image_neg_of_bddBelow (hBdd s hs)

/-- Nonnegativity of `weightedEvpiMin` on the scenario probability simplex. -/
theorem IsScenarioSimplex.weightedEvpiMin_nonneg {f : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hX : X.Nonempty)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMin p X f ξ :=
  PaperLib.Optimization.weightedEvpiMin_nonneg hp.nonneg hX hBdd

/-- Nonnegativity of `weightedEvpiMin` at an attained `RP` minimizer `xRP ∈ X`. -/
theorem weightedEvpiMin_nonneg_of_isMinOn {f : α → Ξ → ℝ} {ξ : S → Ξ} {xRP : α}
    (hp : ∀ s, 0 ≤ p s) (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    0 ≤ weightedEvpiMin p X f ξ := by
  rw [← weightedEvpiMax_neg]
  exact weightedEvpiMax_nonneg_of_isMaxOn hp hxRP (isMaxOn_weightedObjective_neg_iff.mpr hRP)
    fun s hs ↦ bddAbove_image_neg_of_bddBelow (hBdd s hs)

/-- Nonnegativity of `weightedVssMin` for `xEV ∈ X` when `weightedObjective p f ξ '' X` is bounded
below. -/
theorem weightedVssMin_nonneg {f : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddBelow ((weightedObjective p f ξ) '' X)) : 0 ≤ weightedVssMin p X f ξ xEV :=
  sub_nonneg.mpr (weightedRecourseInfVal_le hxEV hBdd)

/-- Nonnegativity of `weightedVssMin` for `xEV ∈ X` when an `RP` minimizer `xRP` exists on `X`. -/
theorem weightedVssMin_nonneg_of_isMinOn {f : α → Ξ → ℝ} {ξ : S → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMinOn (weightedObjective p f ξ) X xRP) : 0 ≤ weightedVssMin p X f ξ xEV :=
  weightedVssMin_nonneg hxEV (bddBelow_image_of_isMinOn hRP)

/-- Nonnegativity of `weightedVssMin` on the scenario simplex from scenario-wise lower bounds. -/
theorem IsScenarioSimplex.weightedVssMin_nonneg {f : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α}
    (hp : IsScenarioSimplex p) (hxEV : xEV ∈ X)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X)) :
    0 ≤ weightedVssMin p X f ξ xEV :=
  PaperLib.Optimization.weightedVssMin_nonneg hxEV (bddBelow_weightedObjective_image hp.nonneg hBdd)

end WeightedNonnegativity
end Nonnegativity

/-! ### 3. Exact zero-gap characterizations of EVPI and VSS -/

section ZeroCharacterizations

section MeasureZeroCharacterizations
variable {Ω α Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Set α}

/-- Measure-theoretic zero-EVPI characterization (supremal-value form). -/
theorem evpiMax_eq_zero_iff_ae_sSup_eq_of_isMaxOn {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α}
    (hxRP : xRP ∈ X) (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun x ↦ v x (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ v xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun x ↦ v x (ξ ω)) '' X)) μ) :
    evpiMax μ X v ξ = 0 ↔ ∀ᵐ ω ∂μ, sSup ((fun x ↦ v x (ξ ω)) '' X) = v xRP (ξ ω) := by
  rw [evpiMax_eq_of_isMaxOn hxRP hRP, waitAndSeeSupVal_apply, expectedObjective_apply,
    sub_eq_zero, eq_comm,
    integral_eq_iff_of_ae_le hIntRP hIntWS (hBdd.mono fun _ hω ↦ le_csSup hω ⟨xRP, hxRP, rfl⟩)]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ hω.symm, fun h ↦ h.mono fun _ hω ↦ hω.symm⟩

/-- Measure-theoretic zero-EVPI characterization (`IsMaxOn` form): `evpiMax μ X v ξ = 0` iff `xRP`
is scenario-wise optimal `μ`-almost everywhere. -/
theorem evpiMax_eq_zero_iff_of_isMaxOn {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α} (hxRP : xRP ∈ X)
    (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddAbove ((fun x ↦ v x (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ v xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun x ↦ v x (ξ ω)) '' X)) μ) :
    evpiMax μ X v ξ = 0 ↔ ∀ᵐ ω ∂μ, IsMaxOn (fun x ↦ v x (ξ ω)) X xRP := by
  rw [evpiMax_eq_zero_iff_ae_sSup_eq_of_isMaxOn hxRP hRP hBdd hIntRP hIntWS]
  exact ⟨fun h ↦ (h.and hBdd).mono fun _ ⟨hEq, hω⟩ ↦
      isMaxOn_iff.mpr fun x hx ↦ hEq ▸ le_csSup hω ⟨x, hx, rfl⟩,
    fun h ↦ h.mono fun _ hMax ↦ Optimization.sSup_image_eq_of_isMaxOn hxRP hMax⟩

/-- Measure-theoretic zero-EVPI characterization in minimization convention (infimal-value form). -/
theorem evpiMin_eq_zero_iff_ae_sInf_eq_of_isMinOn {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α}
    (hxRP : xRP ∈ X) (hRP : IsMinOn (expectedObjective μ f ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun x ↦ f x (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ f xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun x ↦ f x (ξ ω)) '' X)) μ) :
    evpiMin μ X f ξ = 0 ↔ ∀ᵐ ω ∂μ, sInf ((fun x ↦ f x (ξ ω)) '' X) = f xRP (ξ ω) := by
  rw [← evpiMax_neg,
    evpiMax_eq_zero_iff_ae_sSup_eq_of_isMaxOn hxRP (isMaxOn_expectedObjective_neg_iff.mpr hRP)
      (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω) hIntRP.neg
      (integrable_sSup_neg_of_sInf hIntWS)]
  simp only [sSup_image_neg, neg_inj]

/-- Measure-theoretic zero-EVPI characterization in minimization convention (`IsMinOn` form). -/
theorem evpiMin_eq_zero_iff_of_isMinOn {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP : α} (hxRP : xRP ∈ X)
    (hRP : IsMinOn (expectedObjective μ f ξ) X xRP)
    (hBdd : ∀ᵐ ω ∂μ, BddBelow ((fun x ↦ f x (ξ ω)) '' X))
    (hIntRP : Integrable (fun ω ↦ f xRP (ξ ω)) μ)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun x ↦ f x (ξ ω)) '' X)) μ) :
    evpiMin μ X f ξ = 0 ↔ ∀ᵐ ω ∂μ, IsMinOn (fun x ↦ f x (ξ ω)) X xRP := by
  rw [← evpiMax_neg,
    evpiMax_eq_zero_iff_of_isMaxOn hxRP (isMaxOn_expectedObjective_neg_iff.mpr hRP)
      (hBdd.mono fun _ hω ↦ bddAbove_image_neg_of_bddBelow hω) hIntRP.neg
      (integrable_sSup_neg_of_sInf hIntWS)]
  simp only [isMaxOn_neg_iff_isMinOn]

/-- Measure-theoretic zero-VSS characterization (maximization). -/
theorem vssMax_eq_zero_iff {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddAbove ((expectedObjective μ v ξ) '' X)) :
    vssMax μ X v ξ xEV = 0 ↔ IsMaxOn (expectedObjective μ v ξ) X xEV := by
  rw [vssMax_apply, sub_eq_zero]
  exact ⟨fun hEq ↦ isMaxOn_iff.mpr fun x hx ↦ hEq ▸ le_recourseSupVal hx hBdd,
    fun hMax ↦ recourseSupVal_eq_of_isMaxOn hxEV hMax⟩

/-- Measure-theoretic zero-VSS characterization when an `RP` maximizer `xRP` exists on `X`. -/
theorem vssMax_eq_zero_iff_of_isMaxOn {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP) :
    vssMax μ X v ξ xEV = 0 ↔ IsMaxOn (expectedObjective μ v ξ) X xEV :=
  vssMax_eq_zero_iff hxEV (bddAbove_image_of_isMaxOn hRP)

/-- Measure-theoretic zero-VSS characterization (minimization). -/
theorem vssMin_eq_zero_iff {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddBelow ((expectedObjective μ f ξ) '' X)) :
    vssMin μ X f ξ xEV = 0 ↔ IsMinOn (expectedObjective μ f ξ) X xEV := by
  have hFun : expectedObjective μ (fun x ξ₀ ↦ -f x ξ₀) ξ = fun x ↦ -expectedObjective μ f ξ x :=
    funext fun x ↦ expectedObjective_neg μ f ξ x
  rw [← vssMax_neg, vssMax_eq_zero_iff hxEV (hFun ▸ bddAbove_image_neg_of_bddBelow hBdd),
    isMaxOn_expectedObjective_neg_iff]

/-- Measure-theoretic zero-VSS characterization when an `RP` minimizer `xRP` exists on `X`. -/
theorem vssMin_eq_zero_iff_of_isMinOn {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {xRP xEV : α} (hxEV : xEV ∈ X)
    (hRP : IsMinOn (expectedObjective μ f ξ) X xRP) :
    vssMin μ X f ξ xEV = 0 ↔ IsMinOn (expectedObjective μ f ξ) X xEV :=
  vssMin_eq_zero_iff hxEV (bddBelow_image_of_isMinOn hRP)

end MeasureZeroCharacterizations

section WeightedZeroCharacterizations
variable {S α Ξ : Type*} [Fintype S] {p : S → ℝ} {X : Set α}

/-- Finite-scenario zero-EVPI characterization: at an attained `RP` maximizer `xRP ∈ X`,
`weightedEvpiMax p X v ξ = 0 ↔ ∀ s, 0 < p s → IsMaxOn (fun x ↦ v x (ξ s)) X xRP`. -/
theorem weightedEvpiMax_eq_zero_iff_of_isMaxOn {v : α → Ξ → ℝ} {ξ : S → Ξ} {xRP : α}
    (hp : ∀ s, 0 ≤ p s) (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun x ↦ v x (ξ s)) '' X)) :
    weightedEvpiMax p X v ξ = 0 ↔ ∀ s, 0 < p s → IsMaxOn (fun x ↦ v x (ξ s)) X xRP := by
  rw [weightedEvpiMax_eq_sum_sub_of_isMaxOn hxRP hRP]
  have hNonneg : ∀ s ∈ (Finset.univ : Finset S),
      0 ≤ p s * (sSup ((fun x ↦ v x (ξ s)) '' X) - v xRP (ξ s)) := fun s _ ↦ by
    rcases eq_or_lt_of_le (hp s) with hZero | hPos
    · simp [← hZero]
    · exact mul_nonneg hPos.le (sub_nonneg.mpr (le_csSup (hBdd s hPos) ⟨xRP, hxRP, rfl⟩))
  rw [Finset.sum_eq_zero_iff_of_nonneg hNonneg]
  refine ⟨fun hZero s hPos ↦ ?_, fun hMax s _ ↦ ?_⟩
  · have hSub : sSup ((fun x ↦ v x (ξ s)) '' X) = v xRP (ξ s) :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hZero s (Finset.mem_univ s))).resolve_left hPos.ne')
    exact isMaxOn_iff.mpr fun x hx ↦ hSub ▸ le_csSup (hBdd s hPos) ⟨x, hx, rfl⟩
  · rcases eq_or_lt_of_le (hp s) with hZero | hPos
    · simp [← hZero]
    · rw [Optimization.sSup_image_eq_of_isMaxOn hxRP (hMax s hPos), sub_self, mul_zero]

/-- Finite-scenario zero-EVPI characterization on the scenario probability simplex. -/
theorem IsScenarioSimplex.weightedEvpiMax_eq_zero_iff_of_isMaxOn {v : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hp : IsScenarioSimplex p) (hxRP : xRP ∈ X)
    (hRP : IsMaxOn (weightedObjective p v ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddAbove ((fun x ↦ v x (ξ s)) '' X)) :
    weightedEvpiMax p X v ξ = 0 ↔ ∀ s, 0 < p s → IsMaxOn (fun x ↦ v x (ξ s)) X xRP :=
  PaperLib.Optimization.weightedEvpiMax_eq_zero_iff_of_isMaxOn hp.nonneg hxRP hRP hBdd

/-- Finite-scenario zero-EVPI characterization in minimization convention. -/
theorem weightedEvpiMin_eq_zero_iff_of_isMinOn {f : α → Ξ → ℝ} {ξ : S → Ξ} {xRP : α}
    (hp : ∀ s, 0 ≤ p s) (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun x ↦ f x (ξ s)) '' X)) :
    weightedEvpiMin p X f ξ = 0 ↔ ∀ s, 0 < p s → IsMinOn (fun x ↦ f x (ξ s)) X xRP := by
  rw [← weightedEvpiMax_neg,
    weightedEvpiMax_eq_zero_iff_of_isMaxOn hp hxRP (isMaxOn_weightedObjective_neg_iff.mpr hRP)
      fun s hs ↦ bddAbove_image_neg_of_bddBelow (hBdd s hs)]
  simp only [isMaxOn_neg_iff_isMinOn]

/-- Finite-scenario zero-EVPI characterization in minimization convention on the simplex. -/
theorem IsScenarioSimplex.weightedEvpiMin_eq_zero_iff_of_isMinOn {f : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hp : IsScenarioSimplex p) (hxRP : xRP ∈ X)
    (hRP : IsMinOn (weightedObjective p f ξ) X xRP)
    (hBdd : ∀ s, 0 < p s → BddBelow ((fun x ↦ f x (ξ s)) '' X)) :
    weightedEvpiMin p X f ξ = 0 ↔ ∀ s, 0 < p s → IsMinOn (fun x ↦ f x (ξ s)) X xRP :=
  PaperLib.Optimization.weightedEvpiMin_eq_zero_iff_of_isMinOn hp.nonneg hxRP hRP hBdd

/-- Finite-scenario zero-VSS characterization (maximization). -/
theorem weightedVssMax_eq_zero_iff {v : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddAbove ((weightedObjective p v ξ) '' X)) :
    weightedVssMax p X v ξ xEV = 0 ↔ IsMaxOn (weightedObjective p v ξ) X xEV := by
  rw [weightedVssMax_apply, sub_eq_zero]
  exact ⟨fun hEq ↦ isMaxOn_iff.mpr fun x hx ↦ hEq ▸ le_weightedRecourseSupVal hx hBdd,
    fun hMax ↦ weightedRecourseSupVal_eq_of_isMaxOn hxEV hMax⟩

/-- Finite-scenario zero-VSS characterization when an `RP` maximizer `xRP` exists on `X`. -/
theorem weightedVssMax_eq_zero_iff_of_isMaxOn {v : α → Ξ → ℝ} {ξ : S → Ξ} {xRP xEV : α}
    (hxEV : xEV ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) :
    weightedVssMax p X v ξ xEV = 0 ↔ IsMaxOn (weightedObjective p v ξ) X xEV :=
  weightedVssMax_eq_zero_iff hxEV (bddAbove_image_of_isMaxOn hRP)

/-- Finite-scenario zero-VSS characterization (minimization). -/
theorem weightedVssMin_eq_zero_iff {f : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α} (hxEV : xEV ∈ X)
    (hBdd : BddBelow ((weightedObjective p f ξ) '' X)) :
    weightedVssMin p X f ξ xEV = 0 ↔ IsMinOn (weightedObjective p f ξ) X xEV := by
  have hFun : weightedObjective p (fun x ξ₀ ↦ -f x ξ₀) ξ = fun x ↦ -weightedObjective p f ξ x :=
    funext fun x ↦ weightedObjective_neg p f ξ x
  rw [← weightedVssMax_neg, weightedVssMax_eq_zero_iff hxEV (hFun ▸ bddAbove_image_neg_of_bddBelow
    hBdd), isMaxOn_weightedObjective_neg_iff]

/-- Finite-scenario zero-VSS characterization when an `RP` minimizer `xRP` exists on `X`. -/
theorem weightedVssMin_eq_zero_iff_of_isMinOn {f : α → Ξ → ℝ} {ξ : S → Ξ} {xRP xEV : α}
    (hxEV : xEV ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP) :
    weightedVssMin p X f ξ xEV = 0 ↔ IsMinOn (weightedObjective p f ξ) X xEV :=
  weightedVssMin_eq_zero_iff hxEV (bddBelow_image_of_isMinOn hRP)

end WeightedZeroCharacterizations
end ZeroCharacterizations

/-! ### 4. Madansky's inequality and the Birge–Louveaux four-term hierarchy -/

section Madansky

section SlicewiseFinite
variable {S α Ξ : Type*} [Fintype S] [AddCommGroup Ξ] [Module ℝ Ξ] {p : S → ℝ} {X : Set α}
  {C : Set Ξ}

/-- Slicewise concave Jensen bound `weightedRecourseSupVal p X v ξ ≤
sSup ((fun x ↦ v x (weightedScenarioPoint p ξ)) '' X)`. -/
theorem weightedRecourseSupVal_le_sSup_weightedScenarioPoint {v : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hX : X.Nonempty) (hξ : ∀ s, ξ s ∈ C)
    (hv : ∀ x ∈ X, ConcaveOn ℝ C (v x))
    (hBdd : BddAbove ((fun x ↦ v x (weightedScenarioPoint p ξ)) '' X)) :
    weightedRecourseSupVal p X v ξ ≤ sSup ((fun x ↦ v x (weightedScenarioPoint p ξ)) '' X) := by
  rw [weightedRecourseSupVal_apply]
  exact csSup_le (hX.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (weightedObjective_le_map_weightedScenarioPoint hp hξ (hv x hx))
      (le_csSup hBdd ⟨x, hx, rfl⟩))

/-- Slicewise convex Jensen bound `sInf ((fun x ↦ f x (weightedScenarioPoint p ξ)) '' X) ≤
weightedRecourseInfVal p X f ξ`. -/
theorem sInf_weightedScenarioPoint_le_weightedRecourseInfVal {f : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hX : X.Nonempty) (hξ : ∀ s, ξ s ∈ C)
    (hf : ∀ x ∈ X, ConvexOn ℝ C (f x))
    (hBdd : BddBelow ((fun x ↦ f x (weightedScenarioPoint p ξ)) '' X)) :
    sInf ((fun x ↦ f x (weightedScenarioPoint p ξ)) '' X) ≤ weightedRecourseInfVal p X f ξ := by
  have h := weightedRecourseSupVal_le_sSup_weightedScenarioPoint (v := fun x ξ₀ ↦ -f x ξ₀)
    hp hX hξ (fun x hx ↦ (hf x hx).neg) (bddAbove_image_neg_of_bddBelow hBdd)
  rw [weightedRecourseSupVal_neg, sSup_image_neg] at h; linarith

/-- Envelope-form Madansky inequality in finite scenarios (maximization). -/
theorem weightedWaitAndSeeSupVal_le_sSup_of_concaveOn_envelope {v : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hξ : ∀ s, ξ s ∈ C)
    (hEnv : ConcaveOn ℝ C (fun ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X))) :
    weightedWaitAndSeeSupVal p X v ξ ≤ sSup ((fun x ↦ v x (weightedScenarioPoint p ξ)) '' X) := by
  rw [weightedWaitAndSeeSupVal_apply, weightedScenarioPoint_apply]
  simpa only [smul_eq_mul] using
    hEnv.le_map_sum (fun s _ ↦ hp.nonneg s) hp.sum_eq_one fun s _ ↦ hξ s

/-- Envelope-form Madansky inequality in finite scenarios (minimization). -/
theorem sInf_le_weightedWaitAndSeeInfVal_of_convexOn_envelope {f : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hξ : ∀ s, ξ s ∈ C)
    (hEnv : ConvexOn ℝ C (fun ξ₀ ↦ sInf ((fun x ↦ f x ξ₀) '' X))) :
    sInf ((fun x ↦ f x (weightedScenarioPoint p ξ)) '' X) ≤ weightedWaitAndSeeInfVal p X f ξ := by
  rw [weightedWaitAndSeeInfVal_apply, weightedScenarioPoint_apply]
  simpa only [smul_eq_mul] using
    hEnv.map_sum_le (fun s _ ↦ hp.nonneg s) hp.sum_eq_one fun s _ ↦ hξ s

end SlicewiseFinite

section SlicewiseMeasure
variable {Ω α Ξ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [CompleteSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set α} {C : Set Ξ}

/-- Measure-theoretic slicewise concave Jensen bound `RP ≤ EV`. -/
theorem recourseSupVal_le_sSup_expectedScenarioPoint {v : α → Ξ → ℝ} {ξ : Ω → Ξ}
    (hX : X.Nonempty) (hClosed : IsClosed C) (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ)
    (hv : ∀ x ∈ X, ConcaveOn ℝ C (v x)) (hCont : ∀ x ∈ X, ContinuousOn (v x) C)
    (hIntV : ∀ x ∈ X, Integrable (fun ω ↦ v x (ξ ω)) μ)
    (hBdd : BddAbove ((fun x ↦ v x (expectedScenarioPoint μ ξ)) '' X)) :
    recourseSupVal μ X v ξ ≤ sSup ((fun x ↦ v x (expectedScenarioPoint μ ξ)) '' X) := by
  rw [recourseSupVal_apply]
  exact csSup_le (hX.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (expectedObjective_le_map_expectedScenarioPoint hClosed hξ hIntξ (hv x hx)
      (hCont x hx) (hIntV x hx)) (le_csSup hBdd ⟨x, hx, rfl⟩))

/-- Measure-theoretic slicewise convex Jensen bound `EV ≤ RP`. -/
theorem sInf_expectedScenarioPoint_le_recourseInfVal {f : α → Ξ → ℝ} {ξ : Ω → Ξ}
    (hX : X.Nonempty) (hClosed : IsClosed C) (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ)
    (hf : ∀ x ∈ X, ConvexOn ℝ C (f x)) (hCont : ∀ x ∈ X, ContinuousOn (f x) C)
    (hIntF : ∀ x ∈ X, Integrable (fun ω ↦ f x (ξ ω)) μ)
    (hBdd : BddBelow ((fun x ↦ f x (expectedScenarioPoint μ ξ)) '' X)) :
    sInf ((fun x ↦ f x (expectedScenarioPoint μ ξ)) '' X) ≤ recourseInfVal μ X f ξ := by
  have h := recourseSupVal_le_sSup_expectedScenarioPoint (v := fun x ξ₀ ↦ -f x ξ₀) hX hClosed hξ
    hIntξ (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ (hCont x hx).neg)
    (fun x hx ↦ (hIntF x hx).neg) (bddAbove_image_neg_of_bddBelow hBdd)
  rw [recourseSupVal_neg, sSup_image_neg] at h; linarith

/-- Measure-theoretic envelope-form Madansky inequality (maximization). -/
theorem waitAndSeeSupVal_le_sSup_of_concaveOn_envelope {v : α → Ξ → ℝ} {ξ : Ω → Ξ}
    (hClosed : IsClosed C) (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ)
    (hEnv : ConcaveOn ℝ C (fun ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X)))
    (hCont : ContinuousOn (fun ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X)) C)
    (hIntWS : Integrable (fun ω ↦ sSup ((fun x ↦ v x (ξ ω)) '' X)) μ) :
    waitAndSeeSupVal μ X v ξ ≤ sSup ((fun x ↦ v x (expectedScenarioPoint μ ξ)) '' X) := by
  rw [waitAndSeeSupVal_apply, expectedScenarioPoint_apply]
  exact hEnv.le_map_integral hCont hClosed hξ hIntξ hIntWS

/-- Measure-theoretic envelope-form Madansky inequality (minimization). -/
theorem sInf_le_waitAndSeeInfVal_of_convexOn_envelope {f : α → Ξ → ℝ} {ξ : Ω → Ξ}
    (hClosed : IsClosed C) (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ)
    (hEnv : ConvexOn ℝ C (fun ξ₀ ↦ sInf ((fun x ↦ f x ξ₀) '' X)))
    (hCont : ContinuousOn (fun ξ₀ ↦ sInf ((fun x ↦ f x ξ₀) '' X)) C)
    (hIntWS : Integrable (fun ω ↦ sInf ((fun x ↦ f x (ξ ω)) '' X)) μ) :
    sInf ((fun x ↦ f x (expectedScenarioPoint μ ξ)) '' X) ≤ waitAndSeeInfVal μ X f ξ := by
  rw [waitAndSeeInfVal_apply, expectedScenarioPoint_apply]
  exact hEnv.map_integral_le hCont hClosed hξ hIntξ hIntWS

end SlicewiseMeasure

section JointMadansky
variable {S α Ξ : Type*} [Fintype S] [AddCommGroup α] [Module ℝ α] [AddCommGroup Ξ] [Module ℝ Ξ]
  {p : S → ℝ} {X : Set α} {C : Set Ξ}

/-- **Madansky's inequality (maximization)**: `weightedWaitAndSeeSupVal p X v ξ ≤
sSup ((fun x ↦ v x (∑ s, p s • ξ s)) '' X)` under joint concavity on `X ×ˢ C`. -/
theorem weightedWaitAndSeeSupVal_le_sSup_weightedScenarioPoint {v : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hXne : X.Nonempty) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hξ : ∀ s, ξ s ∈ C) (hv : ConcaveOn ℝ (X ×ˢ C) (Function.uncurry v))
    (hBdd : ∀ ξ₀ ∈ C, BddAbove ((fun x ↦ v x ξ₀) '' X)) :
    weightedWaitAndSeeSupVal p X v ξ ≤ sSup ((fun x ↦ v x (∑ s, p s • ξ s)) '' X) := by
  rw [← weightedScenarioPoint_apply]
  exact weightedWaitAndSeeSupVal_le_sSup_of_concaveOn_envelope hp hξ
    (concaveOn_sSup_scenario hXne hX hC hv hBdd)

/-- **Madansky's inequality (minimization)**: `sInf ((fun x ↦ f x (∑ s, p s • ξ s)) '' X) ≤
weightedWaitAndSeeInfVal p X f ξ` under joint convexity on `X ×ˢ C`. -/
theorem sInf_weightedScenarioPoint_le_weightedWaitAndSeeInfVal {f : α → Ξ → ℝ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hXne : X.Nonempty) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hξ : ∀ s, ξ s ∈ C) (hf : ConvexOn ℝ (X ×ˢ C) (Function.uncurry f))
    (hBdd : ∀ ξ₀ ∈ C, BddBelow ((fun x ↦ f x ξ₀) '' X)) :
    sInf ((fun x ↦ f x (∑ s, p s • ξ s)) '' X) ≤ weightedWaitAndSeeInfVal p X f ξ := by
  rw [← weightedScenarioPoint_apply]
  exact sInf_le_weightedWaitAndSeeInfVal_of_convexOn_envelope hp hξ
    (convexOn_sInf_scenario hXne hX hC hf hBdd)

/-- **Birge–Louveaux four-term maximization chain (`EMS ≤ RP ≤ WS ≤ EV`)**. -/
theorem birge_louveaux_max_chain {v : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α}
    (hp : IsScenarioSimplex p) (hxEV : xEV ∈ X) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hξ : ∀ s, ξ s ∈ C) (hv : ConcaveOn ℝ (X ×ˢ C) (Function.uncurry v))
    (hBdd : ∀ ξ₀ ∈ C, BddAbove ((fun x ↦ v x ξ₀) '' X)) :
    weightedObjective p v ξ xEV ≤ weightedRecourseSupVal p X v ξ ∧
      weightedRecourseSupVal p X v ξ ≤ weightedWaitAndSeeSupVal p X v ξ ∧
      weightedWaitAndSeeSupVal p X v ξ ≤ sSup ((fun x ↦ v x (∑ s, p s • ξ s)) '' X) := by
  have hBddS : ∀ s, 0 < p s → BddAbove ((fun y ↦ v y (ξ s)) '' X) := fun s _ ↦ hBdd (ξ s) (hξ s)
  exact ⟨le_weightedRecourseSupVal hxEV (bddAbove_weightedObjective_image hp.nonneg hBddS),
    weightedRecourseSupVal_le_weightedWaitAndSeeSupVal hp.nonneg ⟨xEV, hxEV⟩ hBddS,
    weightedWaitAndSeeSupVal_le_sSup_weightedScenarioPoint hp ⟨xEV, hxEV⟩ hX hC hξ hv hBdd⟩

/-- **Birge–Louveaux four-term minimization chain (`EV ≤ WS ≤ RP ≤ EEV`)**. -/
theorem birge_louveaux_min_chain {f : α → Ξ → ℝ} {ξ : S → Ξ} {xEV : α}
    (hp : IsScenarioSimplex p) (hxEV : xEV ∈ X) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hξ : ∀ s, ξ s ∈ C) (hf : ConvexOn ℝ (X ×ˢ C) (Function.uncurry f))
    (hBdd : ∀ ξ₀ ∈ C, BddBelow ((fun x ↦ f x ξ₀) '' X)) :
    sInf ((fun x ↦ f x (∑ s, p s • ξ s)) '' X) ≤ weightedWaitAndSeeInfVal p X f ξ ∧
      weightedWaitAndSeeInfVal p X f ξ ≤ weightedRecourseInfVal p X f ξ ∧
      weightedRecourseInfVal p X f ξ ≤ weightedObjective p f ξ xEV := by
  have hBddS : ∀ s, 0 < p s → BddBelow ((fun y ↦ f y (ξ s)) '' X) := fun s _ ↦ hBdd (ξ s) (hξ s)
  exact ⟨sInf_weightedScenarioPoint_le_weightedWaitAndSeeInfVal hp ⟨xEV, hxEV⟩ hX hC hξ hf hBdd,
    weightedWaitAndSeeInfVal_le_weightedRecourseInfVal hp.nonneg ⟨xEV, hxEV⟩ hBddS,
    weightedRecourseInfVal_le hxEV (bddBelow_weightedObjective_image hp.nonneg hBddS)⟩

end JointMadansky
end Madansky

/-! ### 5. Concrete two-scenario (`Fin 2`) sharpness and separation witnesses -/

section Witnesses

private noncomputable def finTwoHalf : Fin 2 → ℝ := fun _ ↦ 1 / 2

private def finTwoZeroTwo : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 2

private def finTwoNegOneOne : Fin 2 → ℝ := fun s ↦ if s = 0 then -1 else 1

private lemma isScenarioSimplex_finTwoHalf : IsScenarioSimplex finTwoHalf := by
  rw [isScenarioSimplex_iff]; refine ⟨fun _ ↦ by norm_num [finTwoHalf], ?_⟩
  rw [Fin.sum_univ_two]; norm_num [finTwoHalf]

private lemma sum_finTwoHalf_zeroTwo : ∑ s, finTwoHalf s • finTwoZeroTwo s = 1 := by
  rw [Fin.sum_univ_two]; norm_num [finTwoHalf, finTwoZeroTwo]

private lemma sum_finTwoHalf_negOneOne : ∑ s, finTwoHalf s • finTwoNegOneOne s = 0 := by
  rw [Fin.sum_univ_two]; norm_num [finTwoHalf, finTwoNegOneOne]

/-- **Strict positivity witness on `Fin 2`** (`0 < weightedEvpiMax` and `0 < weightedVssMax`). -/
theorem exists_fin_two_evpiMax_pos_and_vssMax_pos :
    ∃ (p : Fin 2 → ℝ) (X : Set ℝ) (v : ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ) (xEV : ℝ),
      IsScenarioSimplex p ∧ xEV ∈ X ∧ IsMaxOn (fun x ↦ v x (∑ s, p s • ξ s)) X xEV ∧
        0 < weightedEvpiMax p X v ξ ∧ 0 < weightedVssMax p X v ξ xEV := by
  let X : Set ℝ := Set.Icc 0 2
  let v : ℝ → ℝ → ℝ := fun x ξ₀ ↦ -(1 + ξ₀ ^ 2) * (x - ξ₀) ^ 2
  have hxEV : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hMaxEV : IsMaxOn (fun x ↦ v x (∑ s, finTwoHalf s • finTwoZeroTwo s)) X 1 := by
    rw [sum_finTwoHalf_zeroTwo, isMaxOn_iff]; intro x _; dsimp [v]; nlinarith [sq_nonneg (x - 1)]
  have hxRP : (5 / 3 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hObj : ∀ x, weightedObjective finTwoHalf v finTwoZeroTwo x =
      -3 * (x - 5 / 3) ^ 2 - 5 / 3 := fun x ↦ by
    rw [weightedObjective_apply, Fin.sum_univ_two]; dsimp [finTwoHalf, v, finTwoZeroTwo]
    norm_num; ring
  have hMaxRP : IsMaxOn (weightedObjective finTwoHalf v finTwoZeroTwo) X (5 / 3) :=
    isMaxOn_iff.mpr fun x _ ↦ by rw [hObj x, hObj (5 / 3)]; nlinarith [sq_nonneg (x - 5 / 3)]
  have hWS : weightedWaitAndSeeSupVal finTwoHalf X v finTwoZeroTwo = 0 := by
    have hMaxS : ∀ s : Fin 2, finTwoHalf s ≠ 0 → finTwoZeroTwo s ∈ X ∧
        IsMaxOn (fun x ↦ v x (finTwoZeroTwo s)) X (finTwoZeroTwo s) := fun s _ ↦ by
      fin_cases s
      · exact ⟨⟨le_refl 0, by norm_num [finTwoZeroTwo]⟩,
          isMaxOn_iff.mpr fun x _ ↦ by dsimp [v, finTwoZeroTwo]; nlinarith [sq_nonneg x]⟩
      · exact ⟨⟨by norm_num [finTwoZeroTwo], le_refl 2⟩,
          isMaxOn_iff.mpr fun x _ ↦ by dsimp [v, finTwoZeroTwo]; nlinarith [sq_nonneg (x - 2)]⟩
    rw [weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn hMaxS, Fin.sum_univ_two]
    norm_num [finTwoHalf, v, finTwoZeroTwo]
  refine ⟨finTwoHalf, X, v, finTwoZeroTwo, 1, isScenarioSimplex_finTwoHalf, hxEV, hMaxEV, ?_, ?_⟩
  · rw [weightedEvpiMax_eq_of_isMaxOn hxRP hMaxRP, hWS, hObj (5 / 3)]; norm_num
  · rw [weightedVssMax_eq_of_isMaxOn hxRP hMaxRP, hObj (5 / 3), hObj 1]; norm_num

/-- **Simultaneous zero witness on `Fin 2`** (`weightedEvpiMax = 0` and `weightedVssMax = 0`). -/
theorem exists_fin_two_evpiMax_eq_zero_and_vssMax_eq_zero :
    ∃ (p : Fin 2 → ℝ) (X : Set ℝ) (v : ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ) (xEV : ℝ),
      IsScenarioSimplex p ∧ ξ 0 ≠ ξ 1 ∧ xEV ∈ X ∧
        IsMaxOn (fun x ↦ v x (∑ s, p s • ξ s)) X xEV ∧
        weightedEvpiMax p X v ξ = 0 ∧ weightedVssMax p X v ξ xEV = 0 := by
  let X : Set ℝ := Set.Icc 0 2
  let v : ℝ → ℝ → ℝ := fun x ξ₀ ↦ -(x - 1) ^ 2 + ξ₀
  have hx1 : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hSlice : ∀ ξ₀ : ℝ, IsMaxOn (fun x ↦ v x ξ₀) X 1 := fun ξ₀ ↦
    isMaxOn_iff.mpr fun x _ ↦ by dsimp [v]; nlinarith [sq_nonneg (x - 1)]
  have hObj : ∀ x, weightedObjective finTwoHalf v finTwoZeroTwo x = -(x - 1) ^ 2 + 1 := fun x ↦ by
    rw [weightedObjective_apply, Fin.sum_univ_two]; dsimp [finTwoHalf, v, finTwoZeroTwo]; ring
  have hMaxRP : IsMaxOn (weightedObjective finTwoHalf v finTwoZeroTwo) X 1 :=
    isMaxOn_iff.mpr fun x _ ↦ by rw [hObj x, hObj 1]; nlinarith [sq_nonneg (x - 1)]
  exact ⟨finTwoHalf, X, v, finTwoZeroTwo, 1, isScenarioSimplex_finTwoHalf,
    by norm_num [finTwoZeroTwo], hx1, hSlice _,
    (isScenarioSimplex_finTwoHalf.weightedEvpiMax_eq_zero_iff_of_isMaxOn hx1 hMaxRP
      fun s _ ↦ bddAbove_image_of_isMaxOn (hSlice (finTwoZeroTwo s))).mpr fun s _ ↦ hSlice _,
    (weightedVssMax_eq_zero_iff_of_isMaxOn hx1 hMaxRP).mpr hMaxRP⟩

/-- **Separation witness on `Fin 2`** (`weightedVssMax = 0` with `0 < weightedEvpiMax`). -/
theorem exists_fin_two_vssMax_eq_zero_and_evpiMax_pos :
    ∃ (p : Fin 2 → ℝ) (X : Set ℝ) (v : ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ) (xEV : ℝ),
      IsScenarioSimplex p ∧ xEV ∈ X ∧ IsMaxOn (fun x ↦ v x (∑ s, p s • ξ s)) X xEV ∧
        weightedVssMax p X v ξ xEV = 0 ∧ 0 < weightedEvpiMax p X v ξ := by
  let X : Set ℝ := Set.Icc 0 2
  let v : ℝ → ℝ → ℝ := fun x ξ₀ ↦ -(x - ξ₀) ^ 2
  have hx1 : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hMaxEV : IsMaxOn (fun x ↦ v x (∑ s, finTwoHalf s • finTwoZeroTwo s)) X 1 := by
    rw [sum_finTwoHalf_zeroTwo, isMaxOn_iff]; intro x _; dsimp [v]; nlinarith [sq_nonneg (x - 1)]
  have hObj : ∀ x, weightedObjective finTwoHalf v finTwoZeroTwo x = -(x - 1) ^ 2 - 1 := fun x ↦ by
    rw [weightedObjective_apply, Fin.sum_univ_two]; dsimp [finTwoHalf, v, finTwoZeroTwo]; ring
  have hMaxRP : IsMaxOn (weightedObjective finTwoHalf v finTwoZeroTwo) X 1 :=
    isMaxOn_iff.mpr fun x _ ↦ by rw [hObj x, hObj 1]; nlinarith [sq_nonneg (x - 1)]
  have hWS : weightedWaitAndSeeSupVal finTwoHalf X v finTwoZeroTwo = 0 := by
    have hMaxS : ∀ s : Fin 2, finTwoHalf s ≠ 0 → finTwoZeroTwo s ∈ X ∧
        IsMaxOn (fun x ↦ v x (finTwoZeroTwo s)) X (finTwoZeroTwo s) := fun s _ ↦ by
      fin_cases s
      · exact ⟨⟨le_refl 0, by norm_num [finTwoZeroTwo]⟩,
          isMaxOn_iff.mpr fun x _ ↦ by dsimp [v, finTwoZeroTwo]; nlinarith [sq_nonneg x]⟩
      · exact ⟨⟨by norm_num [finTwoZeroTwo], le_refl 2⟩,
          isMaxOn_iff.mpr fun x _ ↦ by dsimp [v, finTwoZeroTwo]; nlinarith [sq_nonneg (x - 2)]⟩
    rw [weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn hMaxS, Fin.sum_univ_two]
    norm_num [finTwoHalf, v, finTwoZeroTwo]
  refine ⟨finTwoHalf, X, v, finTwoZeroTwo, 1, isScenarioSimplex_finTwoHalf, hx1, hMaxEV,
    (weightedVssMax_eq_zero_iff_of_isMaxOn hx1 hMaxRP).mpr hMaxRP, ?_⟩
  rw [weightedEvpiMax_eq_of_isMaxOn hx1 hMaxRP, hWS, hObj 1]; norm_num

/-- **Non-concave counterexample violating Madansky's bound on `Fin 2`** (`EV < WS`). -/
theorem exists_fin_two_nonconcave_madansky_counterexample :
    ∃ (p : Fin 2 → ℝ) (X : Set ℝ) (v : ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ),
      IsScenarioSimplex p ∧ X.Nonempty ∧ Convex ℝ X ∧
        sSup ((fun x ↦ v x (∑ s, p s • ξ s)) '' X) < weightedWaitAndSeeSupVal p X v ξ := by
  let X : Set ℝ := Set.Icc (-1) 1
  let v : ℝ → ℝ → ℝ := fun x ξ₀ ↦ -x ^ 2 + ξ₀ ^ 2
  have hx0 : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hMaxSlice : ∀ ξ₀ : ℝ, IsMaxOn (fun x ↦ v x ξ₀) X 0 := fun ξ₀ ↦
    isMaxOn_iff.mpr fun x _ ↦ by dsimp [v]; nlinarith [sq_nonneg x]
  have hEV : sSup ((fun x ↦ v x (∑ s, finTwoHalf s • finTwoNegOneOne s)) '' X) = 0 := by
    rw [sum_finTwoHalf_negOneOne, Optimization.sSup_image_eq_of_isMaxOn hx0 (hMaxSlice 0)]
    norm_num [v]
  have hWS : weightedWaitAndSeeSupVal finTwoHalf X v finTwoNegOneOne = 1 := by
    rw [weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn (xStar := fun _ ↦ 0)
      (fun s _ ↦ ⟨hx0, hMaxSlice _⟩), Fin.sum_univ_two]
    norm_num [finTwoHalf, v, finTwoNegOneOne]
  exact ⟨finTwoHalf, X, v, finTwoNegOneOne, isScenarioSimplex_finTwoHalf, ⟨0, hx0⟩,
    convex_Icc (-1) 1, by linarith⟩

/-- **Sharpness of joint concavity on `Fin 2`**: slicewise concavity in `ξ` alone allows
`EV < WS`. -/
theorem exists_fin_two_slicewise_concave_ws_gt_ev :
    ∃ (p : Fin 2 → ℝ) (X : Set ℝ) (v : ℝ → ℝ → ℝ) (ξ : Fin 2 → ℝ),
      IsScenarioSimplex p ∧ X.Nonempty ∧ Convex ℝ X ∧ (∀ x ∈ X, ConcaveOn ℝ Set.univ (v x)) ∧
        sSup ((fun x ↦ v x (∑ s, p s • ξ s)) '' X) < weightedWaitAndSeeSupVal p X v ξ := by
  let X : Set ℝ := Set.Icc (-1) 1
  let v : ℝ → ℝ → ℝ := fun x ξ₀ ↦ x * ξ₀
  have hx0 : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hEV : sSup ((fun x ↦ v x (∑ s, finTwoHalf s • finTwoNegOneOne s)) '' X) = 0 := by
    rw [sum_finTwoHalf_negOneOne,
      Optimization.sSup_image_eq_of_isMaxOn hx0 (isMaxOn_iff.mpr fun x _ ↦ by norm_num [v])]
    norm_num [v]
  have hWS : weightedWaitAndSeeSupVal finTwoHalf X v finTwoNegOneOne = 1 := by
    have hMaxS : ∀ s : Fin 2, finTwoHalf s ≠ 0 → finTwoNegOneOne s ∈ X ∧
        IsMaxOn (fun x ↦ v x (finTwoNegOneOne s)) X (finTwoNegOneOne s) := fun s _ ↦ by
      fin_cases s
      · exact ⟨⟨le_refl (-1), by norm_num [finTwoNegOneOne]⟩,
          isMaxOn_iff.mpr fun x hx ↦ by dsimp [v, finTwoNegOneOne]; linarith [hx.1]⟩
      · exact ⟨⟨by norm_num [finTwoNegOneOne], le_refl 1⟩,
          isMaxOn_iff.mpr fun x hx ↦ by dsimp [v, finTwoNegOneOne]; linarith [hx.2]⟩
    rw [weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn hMaxS, Fin.sum_univ_two]
    norm_num [finTwoHalf, v, finTwoNegOneOne]
  exact ⟨finTwoHalf, X, v, finTwoNegOneOne, isScenarioSimplex_finTwoHalf, ⟨0, hx0⟩,
    convex_Icc (-1) 1, fun x _ ↦ (LinearMap.mul ℝ ℝ x).concaveOn convex_univ, by linarith⟩

end Witnesses

end PaperLib.Optimization
