module

public import PaperLib.MeasureTheory.Measure.BoundedLipschitz
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported
public import PaperLib.Probability.ProbabilityMassFunction.ProductChain
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Probability.InteractingParticle.PMFFinsuppProdChainInterop.ProductChainBridge
import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Kantorovich-Rubinstein Expectation Duality, Markov-Kernel Data Processing, and Pinsker Bridges

This module establishes bridges unifying discrete `PMF` total variation, `Finsupp`
`ℓ¹`-norms, bounded-Lipschitz expectations, Markov-kernel Dobrushin contractions, and
Pinsker-Bretagnolle-Huber Kullback-Leibler bounds under standard Lean axioms:

1. **Total-variation bounded expectation duality and `BoundedLipschitzMap` bridges**:
   oscillation duality `|distExpect p f - distExpect q f| ≤ (b - a) * TV(p, q)`,
   zero-net-mass `Finsupp` oscillation duality `finsupp_expect_sub_le_osc_mul_l1Norm`,
   nonnegative sup-norm total-variation bound `distExpect_boundedLip_tvDuality_bound` on
   `MeasureTheory.BoundedLipschitzMap X ℝ`, Lipschitz-diameter duality, signed `2 * ‖f‖_∞`
   bounds, exact variational `sSup` duality over `[0, 1]` test functions (and discrete-metric
   bounded Lipschitz functions), and measure-integral identification
   `distExpect_eq_integral_toMeasure`.
2. **Markov-kernel `Finsupp.l1Norm` data-processing contraction with Dobrushin sharpening**:
   zero-net-mass signed contraction `finsuppL1Norm_linearCombination_dobrushin_le`, stochastic
   pushforward contraction `finsuppL1Norm_stochasticPushforward_le`, compatibility between
   `Finsupp.linearCombination`, `PMF.bind`, `ProbabilityTheory.Kernel`, and `Matrix.vecMul`,
   exact Dobrushin ergodic coefficient sharpening via `ProbabilityTheory.dobrushinCoeff` and
   `ProbabilityTheory.IsDoeblinMinorized`, and deterministic `Finsupp.mapDomain` contraction.
3. **Pinsker and Bretagnolle-Huber data-processing inequalities**: transport of
   `InformationTheory.klDiv` via Pinsker's inequality (`TauCeti.etvDist_sq_le_two_mul_klDiv`)
   and Bretagnolle-Huber (`InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv`)
   to `Finsupp.l1Norm` and `PMF.bind` pushforwards via `InformationTheory.klDiv_comp_right_le`.
4. **Parametric `n`-coin Bernoulli product and non-vacuity contraction examples**: an explicit
   `n`-coin Bernoulli product example for all `n ≥ 2` separating product total variation from
   additive Dobrushin bounds via multiplicative coupling, together with a non-degenerate
   Dobrushin Markov-kernel contraction and Kantorovich-Rubinstein sharpness example.

## Main declarations

* `PaperLib.Probability.DataProcessing.distExpect_boundedLip_tvDuality_bound`: nonnegative
  sup-norm total-variation expectation bound
  `|distExpect p f - distExpect q f| ≤ ‖f.toBoundedContinuousFunction‖ * TV(p, q)` on
  `MeasureTheory.BoundedLipschitzMap`.
* `PaperLib.Probability.DataProcessing.finsuppL1Norm_stochasticPushforward_le`: Markov
  linear-combination data-processing contraction on `X →₀ ℝ`.
* `PaperLib.Probability.DataProcessing.finsuppL1Norm_kernelPushforward_le_dobrushin`: Dobrushin
  ergodic-coefficient sharpening for `Kernel` pushforwards on `X →₀ ℝ`.
* `PaperLib.Probability.DataProcessing.finsuppL1Norm_half_le_sqrt_min_pinskerBH_klDiv`:
  combined Pinsker-Bretagnolle-Huber bound on `(1 / 2) * (η₁ - η₂).l1Norm`.
-/

public section

open scoped BigOperators ENNReal NNReal Finset
open MeasureTheory ProbabilityTheory InformationTheory

namespace PaperLib.Probability.DataProcessing

open Probability.PMFFinsuppProdTVInterop

/-! ### 1. Kantorovich-Rubinstein Bounded Expectation Duality and Integral Bridges -/

section KantorovichDuality

variable {X : Type*}

/-- **Oscillation duality for finite expectations**: if `a ≤ f x ≤ b` for all `x : X`, then
`|distExpect p f - distExpect q f| ≤ (b - a) * hp.toPMF.tvDist hq.toPMF`. -/
theorem distExpect_sub_le_osc_mul_tvDist [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : X → ℝ) {a b : ℝ} (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      (b - a) * hp.toPMF.tvDist hq.toPMF := by
  let m : ℝ := (a + b) / 2
  have hshift :
      PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f =
        ∑ x : X, (p x - q x) * (f x - m) := by
    rw [PaperLib.ProbabilityTheory.distExpect_def, PaperLib.ProbabilityTheory.distExpect_def,
      ← Finset.sum_sub_distrib]
    have hzero : (∑ x : X, (p x - q x) * m) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
        zero_mul]
    have hsum :
        (∑ x : X, (p x * f x - q x * f x)) =
          (∑ x : X, (p x - q x) * (f x - m)) + ∑ x : X, (p x - q x) * m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hosc : ∀ x : X, |f x - m| ≤ (b - a) / 2 := fun x ↦ by
    rw [abs_le]
    have h1 := hfa x
    have h2 := hfb x
    dsimp [m]
    constructor <;> linarith
  have hbound :
      |∑ x : X, (p x - q x) * (f x - m)| ≤
        ∑ x : X, |p x - q x| * ((b - a) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hosc x) (abs_nonneg _)
  rw [hshift]
  have htv := isProbDist_tvDist_toPMF_eq_half_sum_abs hp hq
  rw [← Finset.sum_mul] at hbound
  have htv' : (∑ x : X, |p x - q x|) * ((b - a) / 2) = (b - a) * hp.toPMF.tvDist hq.toPMF := by
    rw [htv]
    ring
  exact hbound.trans_eq htv'

/-- **Nonnegative sup-bound duality**: if `0 ≤ f x ≤ M` for all `x : X`, then
`|distExpect p f - distExpect q f| ≤ M * hp.toPMF.tvDist hq.toPMF`. -/
theorem distExpect_sub_le_max_mul_tvDist_of_nonneg [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : X → ℝ) {M : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      M * hp.toPMF.tvDist hq.toPMF := by
  simpa only [sub_zero] using distExpect_sub_le_osc_mul_tvDist hp hq f hf0 hfM

/-- **`[0, 1]`-bounded expectation duality**: for every `f : X → ℝ` taking values in `[0, 1]`,
`|distExpect p f - distExpect q f| ≤ hp.toPMF.tvDist hq.toPMF`. -/
theorem distExpect_sub_le_tvDist_of_mem_Icc [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      hp.toPMF.tvDist hq.toPMF := by
  simpa only [one_mul] using
    distExpect_sub_le_max_mul_tvDist_of_nonneg hp hq f (fun x ↦ (hf x).1) (fun x ↦ (hf x).2)

/-- Zero-net-mass `Finsupp` oscillation duality on arbitrary types (without `[Fintype X]`):
if `Finsupp.massLinear δ = 0` and `a ≤ f x ≤ b` for all `x : X`, then
`|δ.sum (fun x w ↦ w * f x)| ≤ (1 / 2) * (b - a) * δ.l1Norm`. -/
theorem finsupp_expect_sub_le_osc_mul_l1Norm {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) (f : X → ℝ) {a b : ℝ}
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    |δ.sum (fun x w ↦ w * f x)| ≤ (1 / 2 : ℝ) * (b - a) * δ.l1Norm := by
  let m : ℝ := (a + b) / 2
  have hzero : δ.sum (fun _ w ↦ w * m) = 0 := by
    rw [Finsupp.sum, ← Finset.sum_mul]
    have hmass : (∑ x ∈ δ.support, δ x) = 0 := by
      change δ.mass = 0
      rw [← Finsupp.massLinear_apply, h0]
    rw [hmass, zero_mul]
  have hshift :
      δ.sum (fun x w ↦ w * f x) = δ.sum (fun x w ↦ w * (f x - m)) := by
    have hdiff :
        δ.sum (fun x w ↦ w * f x) - δ.sum (fun _ w ↦ w * m) =
          δ.sum (fun x w ↦ w * (f x - m)) := by
      simp only [Finsupp.sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  rw [hshift, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ x ∈ δ.support, |δ x * (f x - m)|
        ≤ ∑ x ∈ δ.support, |δ x| * ((b - a) / 2) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          have h1 := hfa x
          have h2 := hfb x
          dsimp [m]
          constructor <;> linarith
    _ = (1 / 2 : ℝ) * (b - a) * δ.l1Norm := by
          rw [← Finset.sum_mul, Finsupp.l1Norm_apply, Finsupp.sum]
          ring

/-- Zero-net-mass `Finsupp` duality on arbitrary types (without `[Fintype X]`):
if `Finsupp.massLinear δ = 0` and `0 ≤ f x ≤ M`, then
`|δ.sum (fun x w ↦ w * f x)| ≤ (1 / 2) * M * δ.l1Norm`. -/
theorem finsupp_expect_sub_le_max_mul_l1Norm_of_nonneg {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) (f : X → ℝ) {M : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    |δ.sum (fun x w ↦ w * f x)| ≤ (1 / 2 : ℝ) * M * δ.l1Norm := by
  simpa only [sub_zero] using finsupp_expect_sub_le_osc_mul_l1Norm h0 f hf0 hfM

/-- General signed expectation bound for `MeasureTheory.BoundedLipschitzMap X ℝ`:
`|distExpect p f - distExpect q f| ≤ 2 * ‖f.toBoundedContinuousFunction‖ * TV(p, q)`. -/
theorem distExpect_sub_le_two_mul_norm_mul_tvDist [Fintype X] [PseudoMetricSpace X]
    {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : MeasureTheory.BoundedLipschitzMap X ℝ) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      2 * ‖f.toBoundedContinuousFunction‖ * hp.toPMF.tvDist hq.toPMF := by
  have hle : ∀ x : X, |f x| ≤ ‖f.toBoundedContinuousFunction‖ := fun x ↦ by
    simpa only [Real.norm_eq_abs, BoundedLipschitzMap.toBoundedContinuousFunction_apply] using
      f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hosc := distExpect_sub_le_osc_mul_tvDist hp hq f
    (a := -‖f.toBoundedContinuousFunction‖) (b := ‖f.toBoundedContinuousFunction‖)
    (fun x ↦ (abs_le.mp (hle x)).1) (fun x ↦ (abs_le.mp (hle x)).2)
  linarith

/-- General signed expectation bound in the bounded-Lipschitz norm `‖f‖`:
`|distExpect p f - distExpect q f| ≤ 2 * ‖f‖ * TV(p, q)`. -/
theorem distExpect_sub_le_two_mul_blNorm_mul_tvDist [Fintype X] [PseudoMetricSpace X]
    {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : MeasureTheory.BoundedLipschitzMap X ℝ) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      2 * ‖f‖ * hp.toPMF.tvDist hq.toPMF := by
  refine (distExpect_sub_le_two_mul_norm_mul_tvDist hp hq f).trans ?_
  have hle := f.norm_toBoundedContinuousFunction_le
  have htv := PMF.tvDist_nonneg hp.toPMF hq.toPMF
  nlinarith

/-- **Sup-norm total-variation expectation bound for nonnegative bounded-Lipschitz maps**:
for any nonnegative `f : MeasureTheory.BoundedLipschitzMap X ℝ` on a finite pseudometric space
`X` and finite probability distributions `p, q : X → ℝ`,
`|distExpect p f - distExpect q f| ≤ ‖f.toBoundedContinuousFunction‖ * hp.toPMF.tvDist hq.toPMF`.
This is a sup-norm total-variation bound rather than general pseudometric Kantorovich-Rubinstein
duality; in particular, if `0 ≤ f x ≤ 1`, the prefactor is at most `1`. -/
theorem distExpect_boundedLip_tvDuality_bound [Fintype X] [PseudoMetricSpace X]
    {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : MeasureTheory.BoundedLipschitzMap X ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      ‖f.toBoundedContinuousFunction‖ * hp.toPMF.tvDist hq.toPMF := by
  have hfM : ∀ x : X, f x ≤ ‖f.toBoundedContinuousFunction‖ := fun x ↦ by
    have hle := f.toBoundedContinuousFunction.norm_coe_le_norm x
    rw [BoundedLipschitzMap.toBoundedContinuousFunction_apply, Real.norm_eq_abs,
      abs_of_nonneg (hf0 x)] at hle
    exact hle
  exact distExpect_sub_le_max_mul_tvDist_of_nonneg hp hq f hf0 hfM

/-- Bounded-Lipschitz norm corollary of `distExpect_boundedLip_tvDuality_bound`:
`|distExpect p f - distExpect q f| ≤ ‖f‖ * hp.toPMF.tvDist hq.toPMF` for `f ≥ 0`. -/
theorem distExpect_boundedLip_tvDuality_norm_bound [Fintype X] [PseudoMetricSpace X]
    {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : MeasureTheory.BoundedLipschitzMap X ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      ‖f‖ * hp.toPMF.tvDist hq.toPMF := by
  refine (distExpect_boundedLip_tvDuality_bound hp hq f hf0).trans ?_
  exact mul_le_mul_of_nonneg_right f.norm_toBoundedContinuousFunction_le (PMF.tvDist_nonneg _ _)

/-- Lipschitz-diameter Kantorovich-Rubinstein bound: if `dist x y ≤ D` for all `x, y : X`, then
`|distExpect p f - distExpect q f| ≤ f.lipConst * D * hp.toPMF.tvDist hq.toPMF`. -/
theorem distExpect_boundedLip_sub_le_lipConst_diam_mul_tvDist [Fintype X]
    [PseudoMetricSpace X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (f : MeasureTheory.BoundedLipschitzMap X ℝ) {D : ℝ} (hD : ∀ x y : X, dist x y ≤ D) :
    |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| ≤
      f.lipConst * D * hp.toPMF.tvDist hq.toPMF := by
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hp.nonempty
  obtain ⟨xMin, _, hxMin⟩ := Finset.exists_mem_eq_inf' hne (fun x : X ↦ f x)
  obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' hne (fun x : X ↦ f x)
  let a : ℝ := Finset.univ.inf' hne (fun x : X ↦ f x)
  let b : ℝ := Finset.univ.sup' hne (fun x : X ↦ f x)
  have hfa : ∀ x : X, a ≤ f x := fun x ↦ Finset.inf'_le (fun y : X ↦ f y) (Finset.mem_univ x)
  have hfb : ∀ x : X, f x ≤ b := fun x ↦ Finset.le_sup' (fun y : X ↦ f y) (Finset.mem_univ x)
  have hosc : b - a ≤ f.lipConst * D := by
    have hle : b - a ≤ |f xMax - f xMin| := by
      dsimp [a, b]
      rw [hxMax, hxMin]
      exact le_abs_self _
    have hdist : |f xMax - f xMin| ≤ f.lipConst * dist xMax xMin := by
      simpa only [Real.dist_eq] using f.dist_apply_le_lipConst_mul_dist xMax xMin
    have hdiam : f.lipConst * dist xMax xMin ≤ f.lipConst * D :=
      mul_le_mul_of_nonneg_left (hD xMax xMin) f.lipConst_nonneg
    exact hle.trans (hdist.trans hdiam)
  refine (distExpect_sub_le_osc_mul_tvDist hp hq f hfa hfb).trans ?_
  exact mul_le_mul_of_nonneg_right hosc (PMF.tvDist_nonneg _ _)

/-- **Variational Kantorovich-Rubinstein `[0, 1]` duality**: on any finite type `X`,
`hp.toPMF.tvDist hq.toPMF = sSup {r | ∃ f : X →
  ℝ, (∀ x, f x ∈ Set.Icc 0 1) ∧ r = |E_p f - E_q f|}`. -/
theorem tvDist_eq_sSup_distExpect_Icc [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    hp.toPMF.tvDist hq.toPMF =
      sSup {r : ℝ | ∃ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        r =
          |PaperLib.ProbabilityTheory.distExpect p f -
            PaperLib.ProbabilityTheory.distExpect q f|} := by
  classical
  let S : Set ℝ :=
    {r : ℝ | ∃ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f|}
  have hbdd : BddAbove S :=
    ⟨hp.toPMF.tvDist hq.toPMF, by
      rintro _ ⟨f, hf, rfl⟩
      exact distExpect_sub_le_tvDist_of_mem_Icc hp hq f hf⟩
  refine le_antisymm ?_ (Real.sSup_le (fun _ ⟨f, hf, hr⟩ ↦
    hr ▸ distExpect_sub_le_tvDist_of_mem_Icc hp hq f hf) (PMF.tvDist_nonneg _ _))
  obtain ⟨B, _, hB⟩ := PMF.exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist hp.toPMF hq.toPMF
  let ind : X → ℝ := fun x ↦ if x ∈ B then 1 else 0
  have hind : ∀ x : X, ind x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [ind]
    split_ifs <;> norm_num
  have hmem :
      |PaperLib.ProbabilityTheory.distExpect p ind -
        PaperLib.ProbabilityTheory.distExpect q ind| ∈ S :=
    ⟨ind, hind, rfl⟩
  have heq_p : PaperLib.ProbabilityTheory.distExpect p ind = hp.toPMF.eventProb B := by
    have h1 := distExpect_indicator_eq_pmfEventProb hp.toPMF B
    rwa [hp.toProbDist_toPMF] at h1
  have heq_q : PaperLib.ProbabilityTheory.distExpect q ind = hq.toPMF.eventProb B := by
    have h2 := distExpect_indicator_eq_pmfEventProb hq.toPMF B
    rwa [hq.toProbDist_toPMF] at h2
  rw [← hB, ← heq_p, ← heq_q]
  exact le_csSup hbdd hmem

/-- **Discrete-metric `BoundedLipschitzMap` `[0, 1]` duality**: whenever distinct points of `X`
are separated by distance at least `1`, `hp.toPMF.tvDist hq.toPMF` equals the supremum of
`|distExpect p f - distExpect q f|` over `[0, 1]`-valued `BoundedLipschitzMap X ℝ` test
functions. -/
theorem tvDist_eq_sSup_distExpect_boundedLip [Fintype X] [PseudoMetricSpace X]
    (hsep : ∀ x y : X, x ≠ y → 1 ≤ dist x y) {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    hp.toPMF.tvDist hq.toPMF =
      sSup {r : ℝ | ∃ f : MeasureTheory.BoundedLipschitzMap X ℝ,
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        r =
          |PaperLib.ProbabilityTheory.distExpect p f -
            PaperLib.ProbabilityTheory.distExpect q f|} := by
  classical
  let S : Set ℝ :=
    {r : ℝ | ∃ f : MeasureTheory.BoundedLipschitzMap X ℝ,
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f|}
  have hbdd : BddAbove S :=
    ⟨hp.toPMF.tvDist hq.toPMF, by
      rintro _ ⟨f, hf, rfl⟩
      exact distExpect_sub_le_tvDist_of_mem_Icc hp hq f hf⟩
  refine le_antisymm ?_ (Real.sSup_le (fun _ ⟨f, hf, hr⟩ ↦
    hr ▸ distExpect_sub_le_tvDist_of_mem_Icc hp hq f hf) (PMF.tvDist_nonneg _ _))
  obtain ⟨B, _, hB⟩ := PMF.exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist hp.toPMF hq.toPMF
  let indFun : X → ℝ := fun x ↦ if x ∈ B then 1 else 0
  have hind_lip : LipschitzWith (1 : ℝ≥0) indFun := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have h1 : dist (indFun x) (indFun y) ≤ 1 := by
        dsimp [indFun]
        rw [Real.dist_eq]
        split_ifs <;> norm_num
      have h2 := hsep x y hne
      simpa using h1.trans h2
  have hind_bd : ∀ x : X, ‖indFun x‖ ≤ 1 := fun x ↦ by
    dsimp [indFun]
    split_ifs <;> norm_num
  let ind : MeasureTheory.BoundedLipschitzMap X ℝ :=
    BoundedLipschitzMap.ofLipschitzBound indFun hind_lip 1 hind_bd
  have hind_icc : ∀ x : X, ind x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    change indFun x ∈ Set.Icc (0 : ℝ) 1
    dsimp [indFun]
    split_ifs <;> norm_num
  have hmem :
      |PaperLib.ProbabilityTheory.distExpect p ind -
        PaperLib.ProbabilityTheory.distExpect q ind| ∈ S :=
    ⟨ind, hind_icc, rfl⟩
  have heq_p : PaperLib.ProbabilityTheory.distExpect p ind = hp.toPMF.eventProb B := by
    have h1 := distExpect_indicator_eq_pmfEventProb hp.toPMF B
    rwa [hp.toProbDist_toPMF] at h1
  have heq_q : PaperLib.ProbabilityTheory.distExpect q ind = hq.toPMF.eventProb B := by
    have h2 := distExpect_indicator_eq_pmfEventProb hq.toPMF B
    rwa [hq.toProbDist_toPMF] at h2
  rw [← hB, ← heq_p, ← heq_q]
  exact le_csSup hbdd hmem

/-- Bridge identifying finite expectation `PaperLib.ProbabilityTheory.distExpect p f` with the
Bochner integral `∫ x, f x ∂hp.toPMF.toMeasure`. -/
theorem distExpect_eq_integral_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (f : X → ℝ) :
    PaperLib.ProbabilityTheory.distExpect p f = ∫ x : X, f x ∂hp.toPMF.toMeasure := by
  have hint : Integrable f hp.toPMF.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
      (∑ x : X, |f x|) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)
  rw [MeasureTheory.integral_fintype hint, PaperLib.ProbabilityTheory.distExpect_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real_def, hp.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
    hp.toReal_toPMF_apply, smul_eq_mul]

/-- Bochner integral identification for `MeasureTheory.BoundedLipschitzMap X ℝ`. -/
theorem distExpect_boundedLip_eq_integral [Fintype X] [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (f : MeasureTheory.BoundedLipschitzMap X ℝ) :
    PaperLib.ProbabilityTheory.distExpect p f = ∫ x : X, f x ∂hp.toPMF.toMeasure :=
  distExpect_eq_integral_toMeasure hp f

end KantorovichDuality

/-! ### 2. `Finsupp.l1Norm` Markov-Kernel Data Processing and Dobrushin Sharpening -/

section MarkovKernelDataProcessing

variable {X Y : Type*}

/-- **Dobrushin contraction for zero-net-mass signed `Finsupp`s** (arbitrary types `X, Y`):
if `Finsupp.massLinear δ = 0` and `(1 / 2) * (K x - K x').l1Norm ≤ c` for all `x, x' : X`, then
`(Finsupp.linearCombination ℝ K δ).l1Norm ≤ c * δ.l1Norm`. -/
theorem finsuppL1Norm_linearCombination_dobrushin_le {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) (K : X → (Y →₀ ℝ)) {c : ℝ}
    (hc : ∀ x x' : X, (1 / 2 : ℝ) * (K x - K x').l1Norm ≤ c) :
    (Finsupp.linearCombination ℝ K δ).l1Norm ≤ c * δ.l1Norm := by
  let dp : X →₀ ℝ := δ ⊔ 0
  let dn : X →₀ ℝ := (-δ) ⊔ 0
  have hbal := finsuppMassLinear_zero_posNegPart_balance h0
  let M : ℝ := dp.mass
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    rw [hbal.2.1]
    exact mul_nonneg (by positivity) (Finsupp.l1Norm_nonneg δ)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hl1_0 : δ.l1Norm = 0 := by linarith [hbal.2.1, hM0]
    have hδ0 : δ = 0 := (Finsupp.l1Norm_eq_zero_iff δ).mp hl1_0
    simp [hδ0]
  · have hdn_eq : dn.mass = M := hbal.1.symm
    have hdp_nn : ∀ x : X, 0 ≤ dp x := fun x ↦ by
      simp [dp, Finsupp.sup_apply]
    have hdn_nn : ∀ x : X, 0 ≤ dn x := fun x ↦ by
      simp [dn, Finsupp.sup_apply]
    have hdecomp : dp - dn = δ := finsupp_sup_zero_sub_neg_sup_zero δ
    have hdn_sum : (∑ x' ∈ dn.support, dn x') = M := by
      rw [Finsupp.mass_apply, Finsupp.sum] at hdn_eq
      exact hdn_eq
    have hdp_sum : (∑ x ∈ dp.support, dp x) = M := by
      dsimp [M]
      rw [Finsupp.mass_apply, Finsupp.sum]
    have hcomb :
        M • Finsupp.linearCombination ℝ K δ =
          ∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • (K x - K x') := by
      have hL1 :
          (∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • K x) =
            M • Finsupp.linearCombination ℝ K dp := by
        calc
          ∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • K x
              = ∑ x ∈ dp.support, (dp x * ∑ x' ∈ dn.support, dn x') • K x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [← Finset.sum_smul]
                congr 1
                rw [Finset.mul_sum]
          _ = ∑ x ∈ dp.support, M • (dp x • K x) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [hdn_sum, smul_smul, mul_comm M (dp x)]
          _ = M • Finsupp.linearCombination ℝ K dp := by
                rw [← Finset.smul_sum, Finsupp.linearCombination_apply, Finsupp.sum]
      have hL2 :
          (∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • K x') =
            M • Finsupp.linearCombination ℝ K dn := by
        rw [Finset.sum_comm]
        calc
          ∑ x' ∈ dn.support, ∑ x ∈ dp.support, (dp x * dn x') • K x'
              = ∑ x' ∈ dn.support, ((∑ x ∈ dp.support, dp x) * dn x') • K x' := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [← Finset.sum_smul]
                congr 1
                rw [Finset.sum_mul]
          _ = ∑ x' ∈ dn.support, M • (dn x' • K x') := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [hdp_sum, smul_smul]
          _ = M • Finsupp.linearCombination ℝ K dn := by
                rw [← Finset.smul_sum, Finsupp.linearCombination_apply, Finsupp.sum]
      have hsub_sum :
          (∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • (K x - K x')) =
            (∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • K x) -
              ∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') • K x' := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [hsub_sum, hL1, hL2, ← smul_sub, ← map_sub, hdecomp]
    have hl1_eq :
        M * (Finsupp.linearCombination ℝ K δ).l1Norm =
          (M • Finsupp.linearCombination ℝ K δ).l1Norm := by
      rw [Finsupp.l1Norm_smul, abs_of_pos hMpos]
    have hl1_le :
        (M • Finsupp.linearCombination ℝ K δ).l1Norm ≤ M * (c * δ.l1Norm) := by
      rw [hcomb]
      refine (Finsupp.l1Norm_sum_le dp.support
        (fun x ↦ ∑ x' ∈ dn.support, (dp x * dn x') • (K x - K x'))).trans ?_
      calc
        ∑ x ∈ dp.support, (∑ x' ∈ dn.support, (dp x * dn x') • (K x - K x')).l1Norm
            ≤ ∑ x ∈ dp.support, ∑ x' ∈ dn.support,
                ((dp x * dn x') • (K x - K x')).l1Norm :=
              Finset.sum_le_sum fun x _ ↦ Finsupp.l1Norm_sum_le dn.support _
        _ = ∑ x ∈ dp.support, ∑ x' ∈ dn.support,
              (dp x * dn x') * (K x - K x').l1Norm := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finsupp.l1Norm_smul, abs_of_nonneg (mul_nonneg (hdp_nn x) (hdn_nn x'))]
        _ ≤ ∑ x ∈ dp.support, ∑ x' ∈ dn.support, (dp x * dn x') * (2 * c) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hdp_nn x) (hdn_nn x'))
            linarith [hc x x']
        _ = (∑ x ∈ dp.support, dp x) * (∑ x' ∈ dn.support, dn x') * (2 * c) := by
            calc
              ∑ x ∈ dp.support, ∑ x' ∈ dn.support, dp x * dn x' * (2 * c)
                  = ∑ x ∈ dp.support, (∑ x' ∈ dn.support, dp x * dn x') * (2 * c) := by
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    rw [← Finset.sum_mul]
              _ = (∑ x ∈ dp.support, ∑ x' ∈ dn.support, dp x * dn x') * (2 * c) := by
                    rw [← Finset.sum_mul]
              _ = (∑ x ∈ dp.support, dp x * ∑ x' ∈ dn.support, dn x') * (2 * c) := by
                    congr 1
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    rw [← Finset.mul_sum]
              _ = (∑ x ∈ dp.support, dp x) * (∑ x' ∈ dn.support, dn x') * (2 * c) := by
                    rw [← Finset.sum_mul]
        _ = M * (2 * M * c) := by
            rw [hdp_sum, hdn_sum]
            ring
        _ = M * (c * δ.l1Norm) := by
            dsimp [M]
            rw [hbal.2.1]
            ring
    rw [← hl1_eq] at hl1_le
    exact le_of_mul_le_mul_left hl1_le hMpos

/-- **Markov-kernel `Finsupp.l1Norm` data-processing contraction**:
for any family of finitely supported probability measures `K : X → (Y →₀ ℝ)`, the linear
extension `Finsupp.linearCombination ℝ K` contracts `ℓ¹`-distance. -/
theorem finsuppL1Norm_stochasticPushforward_le {K : X → (Y →₀ ℝ)}
    (hK : ∀ x, (K x).IsProbMeasure) (η₁ η₂ : X →₀ ℝ) :
    (Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm ≤
      (η₁ - η₂).l1Norm :=
  Finsupp.l1Norm_linearCombination_sub_le (fun x ↦ (hK x).l1Norm_eq_one.le) η₁ η₂

/-- **Dobrushin-sharpened `Finsupp.l1Norm` data-processing contraction**:
if `η₁, η₂ : X →₀ ℝ` are finitely supported probability measures and every pair of transition
rows satisfies `(1 / 2) * (K x - K x').l1Norm ≤ c`, then
`(Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm ≤
  c * (η₁ - η₂).l1Norm`. -/
theorem finsuppL1Norm_stochasticPushforward_dobrushin_le {K : X → (Y →₀ ℝ)}
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) {c : ℝ}
    (hc : ∀ x x' : X, (1 / 2 : ℝ) * (K x - K x').l1Norm ≤ c) :
    (Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm ≤
      c * (η₁ - η₂).l1Norm := by
  rw [← map_sub]
  exact finsuppL1Norm_linearCombination_dobrushin_le
    (finsupp_sub_probMeasures_massLinear_zero h₁ h₂) K hc

/-- `Finsupp.IsProbMeasure.toPMF` intertwines `Finsupp.linearCombination` with `PMF.bind`. -/
theorem toPMF_linearCombination_eq_bind {K : X → (Y →₀ ℝ)} (hK : ∀ x, (K x).IsProbMeasure)
    {η : X →₀ ℝ} (hη : η.IsProbMeasure) :
    (hη.linearCombination hK).toPMF = hη.toPMF.bind (fun x ↦ (hK x).toPMF) := by
  ext y
  rw [Finsupp.IsProbMeasure.toPMF_apply, PMF.bind_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hη.nonneg x) ((hK x).nonneg y)]
  symm
  refine (tsum_eq_sum (s := η.support) fun x hx ↦ ?_).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  · simp [Finsupp.notMem_support_iff.mp hx]
  · rw [Finsupp.IsProbMeasure.toPMF_apply, (hK x).toPMF_apply,
      ENNReal.ofReal_mul (hη.nonneg x)]

private lemma pmf_bind_eq_toPMF_linearCombination {X Y : Type*} [Finite Y]
    (r : PMF X) (hr : r.support.Finite) (K : X → PMF Y) :
    r.bind K =
      ((r.isProbMeasure_toFinsupp hr).linearCombination
        (fun x ↦ (K x).isProbMeasure_toFinsupp (Set.toFinite _))).toPMF := by
  ext y
  rw [PMF.bind_apply, Finsupp.IsProbMeasure.toPMF_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg ((r.isProbMeasure_toFinsupp hr).nonneg x)
      (((K x).isProbMeasure_toFinsupp (Set.toFinite _)).nonneg y)]
  refine (tsum_eq_sum (s := (r.toFinsupp hr).support) fun x hx ↦ ?_).trans
    (Finset.sum_congr rfl fun x _ ↦ ?_)
  · have hx0 : (r.toFinsupp hr) x = 0 := Finsupp.notMem_support_iff.mp hx
    rw [PMF.toFinsupp_apply] at hx0
    have hr0 : r x = 0 :=
      ((ENNReal.toReal_eq_zero_iff (r x)).mp hx0).resolve_right (r.apply_ne_top x)
    simp [hr0]
  · rw [PMF.toFinsupp_apply, PMF.toFinsupp_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (r.apply_ne_top x), ENNReal.ofReal_toReal ((K x).apply_ne_top y)]

/-- `PMF.bind` data-processing contraction for `PMF.tvDist` on finite types. -/
theorem pmfTVDist_bind_le [Fintype X] [Fintype Y] (p q : PMF X) (K : X → PMF Y) :
    (p.bind K).tvDist (q.bind K) ≤ p.tvDist q := by
  let Kf : X → (Y →₀ ℝ) := fun x ↦ (K x).toFinsupp (Set.toFinite _)
  have hKf : ∀ x, (Kf x).IsProbMeasure := fun x ↦ (K x).isProbMeasure_toFinsupp (Set.toFinite _)
  rw [pmf_bind_eq_toPMF_linearCombination p (Set.toFinite _) K,
    pmf_bind_eq_toPMF_linearCombination q (Set.toFinite _) K,
    isProbMeasure_tvDist_toPMF_eq_half_l1Norm, pmfTVDist_eq_half_finsuppL1Norm]
  exact mul_le_mul_of_nonneg_left (finsuppL1Norm_stochasticPushforward_le hKf _ _) (by positivity)

/-- Dobrushin-sharpened `PMF.bind` contraction for `PMF.tvDist` under a uniform row-TV bound. -/
theorem pmfTVDist_bind_le_of_row_tv_le [Fintype X] [Fintype Y] (p q : PMF X) (K : X → PMF Y)
    {c : ℝ} (hc : ∀ x x' : X, (K x).tvDist (K x') ≤ c) :
    (p.bind K).tvDist (q.bind K) ≤ c * p.tvDist q := by
  have h1 := p.isProbMeasure_toFinsupp (Set.toFinite _)
  have h2 := q.isProbMeasure_toFinsupp (Set.toFinite _)
  let Kf : X → (Y →₀ ℝ) := fun x ↦ (K x).toFinsupp (Set.toFinite _)
  have hcKf : ∀ x x' : X, (1 / 2 : ℝ) * (Kf x - Kf x').l1Norm ≤ c := fun x x' ↦ by
    simpa only [Kf, ← pmfTVDist_eq_half_finsuppL1Norm] using hc x x'
  calc
    (p.bind K).tvDist (q.bind K)
        = (1 / 2 : ℝ) * (Finsupp.linearCombination ℝ Kf (p.toFinsupp (Set.toFinite _)) -
            Finsupp.linearCombination ℝ Kf (q.toFinsupp (Set.toFinite _))).l1Norm := by
          rw [pmf_bind_eq_toPMF_linearCombination p (Set.toFinite _) K,
            pmf_bind_eq_toPMF_linearCombination q (Set.toFinite _) K,
            isProbMeasure_tvDist_toPMF_eq_half_l1Norm]
    _ ≤ (1 / 2 : ℝ) *
          (c * (p.toFinsupp (Set.toFinite _) - q.toFinsupp (Set.toFinite _)).l1Norm) :=
          mul_le_mul_of_nonneg_left
            (finsuppL1Norm_stochasticPushforward_dobrushin_le h1 h2 hcKf) (by positivity)
    _ = c * p.tvDist q := by
          rw [pmfTVDist_eq_half_finsuppL1Norm p q]
          ring

/-- Bridge identifying `MeasureTheory.tvDist (κ x) (κ x')` for a Markov kernel `κ` to a finite
discrete measurable space `Y` with twice `PMF.tvDist ((κ x).toPMF) ((κ x').toPMF)`. -/
theorem tvDist_kernel_eq_two_mul_pmfTVDist [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    (x x' : X) :
    MeasureTheory.tvDist (κ x) (κ x') = 2 * (κ x).toPMF.tvDist (κ x').toPMF := by
  have h1 : (κ x).toPMF.toMeasure = κ x := Measure.toPMF_toMeasure _
  have h2 : (κ x').toPMF.toMeasure = κ x' := Measure.toPMF_toMeasure _
  rw [PMF.tvDist_eq_half_measure_tvDist, h1, h2]
  ring

/-- Exact characterization of `ProbabilityTheory.dobrushinCoeff κ ≤ c` via rowwise `PMF.tvDist`
on finite discrete target types. -/
theorem dobrushinCoeff_le_iff_pmfTVDist [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.dobrushinCoeff κ ≤ c ↔
      ∀ x x' : X, (κ x).toPMF.tvDist (κ x').toPMF ≤ c := by
  rw [ProbabilityTheory.dobrushinCoeff_le_iff hc]
  refine forall₂_congr fun x x' ↦ ?_
  rw [tvDist_kernel_eq_two_mul_pmfTVDist κ x x']
  constructor <;> intro h <;> linarith

/-- **Dobrushin contraction for `PMF.bind` along a Markov kernel `κ`**:
`(p.bind (fun x ↦ (κ x).toPMF)).tvDist (q.bind (fun x ↦ (κ x).toPMF)) ≤
  dobrushinCoeff κ * p.tvDist q`. -/
theorem pmfTVDist_bind_le_dobrushinCoeff [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (p.bind fun x ↦ (κ x).toPMF).tvDist (q.bind fun x ↦ (κ x).toPMF) ≤
      ProbabilityTheory.dobrushinCoeff κ * p.tvDist q := by
  refine pmfTVDist_bind_le_of_row_tv_le p q (fun x ↦ (κ x).toPMF) fun x x' ↦ ?_
  exact (dobrushinCoeff_le_iff_pmfTVDist κ
    (ProbabilityTheory.dobrushinCoeff_nonneg _)).mp le_rfl x x'

/-- **Markov-kernel `Finsupp.l1Norm` contraction with `ProbabilityTheory.dobrushinCoeff`**:
for any Markov kernel `κ : Kernel X Y` to a finite discrete measurable space `Y`, the
finitely-supported pushforward `Finsupp.linearCombination ℝ (fun x ↦ ((κ x).toPMF).toFinsupp _)`
contracts `ℓ¹`-distance by `ProbabilityTheory.dobrushinCoeff κ`. -/
theorem finsuppL1Norm_kernelPushforward_le_dobrushin [MeasurableSpace X] [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (Finsupp.linearCombination ℝ (fun x ↦ ((κ x).toPMF).toFinsupp (Set.toFinite _)) η₁ -
        Finsupp.linearCombination ℝ
          (fun x ↦ ((κ x).toPMF).toFinsupp (Set.toFinite _)) η₂).l1Norm ≤
      ProbabilityTheory.dobrushinCoeff κ * (η₁ - η₂).l1Norm := by
  let K : X → (Y →₀ ℝ) := fun x ↦ ((κ x).toPMF).toFinsupp (Set.toFinite _)
  have hc : ∀ x x' : X, (1 / 2 : ℝ) * (K x - K x').l1Norm ≤ ProbabilityTheory.dobrushinCoeff κ := by
    intro x x'
    have hK_prob : ∀ z : X, (K z).IsProbMeasure := fun z ↦
      ((κ z).toPMF).isProbMeasure_toFinsupp (Set.toFinite _)
    have htv_eq : (K x - K x').l1Norm = MeasureTheory.tvDist (κ x) (κ x') := by
      have h1 := (hK_prob x).tvDist_toMeasure_toPMF (hK_prob x')
      have hpmf : ∀ z : X, (hK_prob z).toPMF = (κ z).toPMF := fun z ↦ by
        ext y
        rw [Finsupp.IsProbMeasure.toPMF_apply]
        dsimp [K]
        rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ y)]
      rw [hpmf x, hpmf x', Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at h1
      exact h1.symm
    have hdob := ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff κ x x'
    linarith
  exact finsuppL1Norm_stochasticPushforward_dobrushin_le h₁ h₂ hc

/-- **Doeblin minorization sharpening on `X →₀ ℝ`**: if `κ : Kernel X Y` satisfies global
Doeblin minorization `ProbabilityTheory.IsDoeblinMinorized κ ε ν` on a nonempty measurable space
`X`, then its `Finsupp` pushforward contracts `ℓ¹`-distance by `1 - ε`. -/
theorem IsDoeblinMinorized.finsuppL1Norm_kernelPushforward_le [MeasurableSpace X] [Nonempty X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} [IsMarkovKernel κ] {ε : ℝ} {ν : Measure Y}
    (hDoeblin : ProbabilityTheory.IsDoeblinMinorized κ ε ν)
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (Finsupp.linearCombination ℝ (fun x ↦ ((κ x).toPMF).toFinsupp (Set.toFinite _)) η₁ -
        Finsupp.linearCombination ℝ
          (fun x ↦ ((κ x).toPMF).toFinsupp (Set.toFinite _)) η₂).l1Norm ≤
      (1 - ε) * (η₁ - η₂).l1Norm := by
  refine (finsuppL1Norm_kernelPushforward_le_dobrushin κ h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_right hDoeblin.dobrushinCoeff_le (Finsupp.l1Norm_nonneg _)

/-- **Multi-step kernel-power contraction on `X →₀ ℝ`**: pushing forward `η₁, η₂ : X →₀ ℝ`
along the `n`-th iterate `κ ^ n` contracts `ℓ¹`-distance by `dobrushinCoeff κ ^ n`. -/
theorem finsuppL1Norm_kernelPowPushforward_le_dobrushin [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (κ : Kernel X X) [IsMarkovKernel κ] (n : ℕ)
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (Finsupp.linearCombination ℝ
          (fun x ↦ (((κ ^ n : Kernel X X) x).toPMF).toFinsupp (Set.toFinite _)) η₁ -
        Finsupp.linearCombination ℝ
          (fun x ↦ (((κ ^ n : Kernel X X) x).toPMF).toFinsupp (Set.toFinite _)) η₂).l1Norm ≤
      ProbabilityTheory.dobrushinCoeff κ ^ n * (η₁ - η₂).l1Norm := by
  refine (finsuppL1Norm_kernelPushforward_le_dobrushin (κ ^ n) h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (ProbabilityTheory.dobrushinCoeff_pow_le κ n)
    (Finsupp.l1Norm_nonneg _)

/-- Compatibility between row-vector matrix multiplication and `Finsupp.linearCombination` on
finite state spaces. -/
theorem finsupp_equivFunOnFinite_vecMul [Fintype X] [Finite Y]
    (p : X → ℝ) (P : X → Y → ℝ) :
    Finsupp.equivFunOnFinite.symm (fun y ↦ ∑ x : X, p x * P x y) =
      Finsupp.linearCombination ℝ (fun x ↦ Finsupp.equivFunOnFinite.symm (P x))
        (Finsupp.equivFunOnFinite.symm p) := by
  ext y
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Deterministic pushforward `Finsupp.mapDomain` data-processing inequality for `PMF.tvDist` and
`Finsupp.l1Norm`. -/
theorem finsupp_mapDomain_tvDist_le [Fintype X] [Fintype Y] (f : X → Y)
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (h₁.mapDomain f).toPMF.tvDist (h₂.mapDomain f).toPMF ≤
      h₁.toPMF.tvDist h₂.toPMF := by
  rw [isProbMeasure_tvDist_toPMF_eq_half_l1Norm (h₁.mapDomain f) (h₂.mapDomain f),
    isProbMeasure_tvDist_toPMF_eq_half_l1Norm h₁ h₂, ← Finsupp.mapDomain_sub]
  exact mul_le_mul_of_nonneg_left (Finsupp.l1Norm_mapDomain_le f (η₁ - η₂)) (by positivity)

end MarkovKernelDataProcessing

/-! ### 3. Pinsker and Bretagnolle-Huber Data-Processing Bridges -/

section PinskerDataProcessing

variable {X Y : Type*}

/-- **Extended-real Pinsker inequality for `Finsupp.l1Norm`**:
`ENNReal.ofReal (2 * ((1 / 2) * (η₁ - η₂).l1Norm) ^ 2) ≤
  klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure`. -/
theorem finsuppL1Norm_half_sq_le_klDiv [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    ENNReal.ofReal (2 * ((1 / 2 : ℝ) * (η₁ - η₂).l1Norm) ^ 2) ≤
      InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure := by
  have hetv : MeasureTheory.etvDist h₁.toPMF.toMeasure h₂.toPMF.toMeasure =
      ENNReal.ofReal (η₁ - η₂).l1Norm := by
    rw [← MeasureTheory.ofReal_tvDist, h₁.tvDist_toMeasure_toPMF h₂]
  have hsq :
      ENNReal.ofReal (2 * ((1 / 2 : ℝ) * (η₁ - η₂).l1Norm) ^ 2) =
        MeasureTheory.etvDist h₁.toPMF.toMeasure h₂.toPMF.toMeasure ^ 2 / 2 := by
    rw [hetv, ← ENNReal.ofReal_pow (Finsupp.l1Norm_nonneg _),
      show (2 : ℝ) * ((1 / 2 : ℝ) * (η₁ - η₂).l1Norm) ^ 2 =
        (η₁ - η₂).l1Norm ^ 2 / 2 by ring,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hsq]
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv
    (μ := h₁.toPMF.toMeasure) (ν := h₂.toPMF.toMeasure)
  rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  rwa [mul_comm] at hpinsker

/-- **Real-valued Pinsker inequality for `Finsupp.l1Norm`**:
when `klDiv ≠ ∞`, `(η₁ - η₂).l1Norm ^ 2 ≤
  2 * (klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal`. -/
theorem finsuppL1Norm_sq_le_two_mul_toReal_klDiv [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure)
    (hfin : InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure ≠ ∞) :
    (η₁ - η₂).l1Norm ^ 2 ≤
      2 * (InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal := by
  have hle := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (finsuppL1Norm_half_sq_le_klDiv h₁ h₂)
  linarith

/-- **Combined Pinsker and Bretagnolle-Huber bound on `Finsupp.l1Norm`**:
for finite KL divergence,
`(1 / 2) * (η₁ - η₂).l1Norm ≤
  √(min ((klDiv μ₁ μ₂).toReal / 2) (1 - Real.exp (-(klDiv μ₁ μ₂).toReal)))`. -/
theorem finsuppL1Norm_half_le_sqrt_min_pinskerBH_klDiv [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure)
    (hfin : InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure ≠ ∞) :
    (1 / 2 : ℝ) * (η₁ - η₂).l1Norm ≤
      Real.sqrt
        (min ((InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal / 2)
          (1 - Real.exp (-(InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal)))
            := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * (η₁ - η₂).l1Norm :=
    mul_nonneg (by positivity) (Finsupp.l1Norm_nonneg _)
  have hpinsker : ((1 / 2 : ℝ) * (η₁ - η₂).l1Norm) ^ 2 ≤
      (InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal / 2 := by
    have hsq := finsuppL1Norm_sq_le_two_mul_toReal_klDiv h₁ h₂ hfin
    linarith
  have hbh : ((1 / 2 : ℝ) * (η₁ - η₂).l1Norm) ^ 2 ≤
      1 - Real.exp (-(InformationTheory.klDiv h₁.toPMF.toMeasure h₂.toPMF.toMeasure).toReal) := by
    have h4 := InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv
      (μ := h₁.toPMF.toMeasure) (ν := h₂.toPMF.toMeasure) hfin
    rw [h₁.tvDist_toMeasure_toPMF h₂] at h4
    linarith
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (le_min hpinsker hbh)

/-- **Data processing + Pinsker-Bretagnolle-Huber contraction chain for `PMF.bind`**:
under a Markov kernel `κ : Kernel X Y`, the pushed-forward total variation distance is bounded
both in extended-real Pinsker form (even when `klDiv` is infinite) and by `dobrushinCoeff κ`
times the combined Pinsker-Bretagnolle-Huber square-root profile when `klDiv ≠ ∞`. -/
theorem pmfTVDist_bind_le_pinsker_and_kl_dataProcessing [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ENNReal.ofReal
          (2 * ((p.bind fun x ↦ (κ x).toPMF).tvDist (q.bind fun x ↦ (κ x).toPMF)) ^ 2) ≤
        InformationTheory.klDiv (κ ∘ₘ p.toMeasure) (κ ∘ₘ q.toMeasure) ∧
      InformationTheory.klDiv (κ ∘ₘ p.toMeasure) (κ ∘ₘ q.toMeasure) ≤
        InformationTheory.klDiv p.toMeasure q.toMeasure := by
  have hofpmf : Kernel.ofPMF (fun x ↦ (κ x).toPMF) = κ := by
    ext x : 1
    rw [Kernel.ofPMF_apply, Measure.toPMF_toMeasure]
  have hbind_eq : ∀ r : PMF X, (r.bind fun x ↦ (κ x).toPMF).toMeasure = κ ∘ₘ r.toMeasure :=
    fun r ↦ by rw [PMF.toMeasure_bind, hofpmf]
  refine ⟨?_, InformationTheory.klDiv_comp_right_le p.toMeasure q.toMeasure κ⟩
  rw [← hbind_eq p, ← hbind_eq q]
  exact PMF.ofReal_two_mul_tvDist_sq_le_klDiv
    (p.bind fun x ↦ (κ x).toPMF) (q.bind fun x ↦ (κ x).toPMF)

/-- Finite-KL real contraction combining Dobrushin's coefficient and the Pinsker-Bretagnolle-Huber
upper bound on `PMF.bind`. -/
theorem pmfTVDist_bind_le_dobrushinCoeff_mul_pinskerBH [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF X) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hfin : InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ∞) :
    (p.bind fun x ↦ (κ x).toPMF).tvDist (q.bind fun x ↦ (κ x).toPMF) ≤
      ProbabilityTheory.dobrushinCoeff κ *
        Real.sqrt
          (min ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2)
            (1 - Real.exp (-(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal))) := by
  have hofpmf : Kernel.ofPMF (fun x ↦ (κ x).toPMF) = κ := by
    ext x : 1
    rw [Kernel.ofPMF_apply, Measure.toPMF_toMeasure]
  have hbind_eq : ∀ r : PMF X, (r.bind fun x ↦ (κ x).toPMF).toMeasure = κ ∘ₘ r.toMeasure :=
    fun r ↦ by rw [PMF.toMeasure_bind, hofpmf]
  have htv_bind :
      2 * (p.bind fun x ↦ (κ x).toPMF).tvDist (q.bind fun x ↦ (κ x).toPMF) =
        MeasureTheory.tvDist (κ ∘ₘ p.toMeasure) (κ ∘ₘ q.toMeasure) := by
    rw [PMF.tvDist_eq_half_measure_tvDist, ← hbind_eq p, ← hbind_eq q]
    ring
  have hdob_meas :
      MeasureTheory.tvDist (κ ∘ₘ p.toMeasure) (κ ∘ₘ q.toMeasure) ≤
        ProbabilityTheory.dobrushinCoeff κ * MeasureTheory.tvDist p.toMeasure q.toMeasure :=
    ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff κ (by simp)
  have hpinsker :
      (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2) ^ 2 ≤
        (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2 := by
    have h2 :
        ENNReal.ofReal (2 * (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2) ^ 2) ≤
          InformationTheory.klDiv p.toMeasure q.toMeasure := by
      have hetv :
          MeasureTheory.etvDist p.toMeasure q.toMeasure =
            ENNReal.ofReal (MeasureTheory.tvDist p.toMeasure q.toMeasure) := by
        rw [← MeasureTheory.ofReal_tvDist]
      have hdiv :
          ENNReal.ofReal (2 * (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2) ^ 2) =
            MeasureTheory.etvDist p.toMeasure q.toMeasure ^ 2 / 2 := by
        rw [hetv, ← ENNReal.ofReal_pow MeasureTheory.tvDist_nonneg,
          show (2 : ℝ) * (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2) ^ 2 =
            MeasureTheory.tvDist p.toMeasure q.toMeasure ^ 2 / 2 by ring,
          ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      have hpk := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := p.toMeasure) (ν := q.toMeasure)
      rw [hdiv, ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      rwa [mul_comm] at hpk
    have h2' := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2
    linarith
  have hbh :
      (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2) ^ 2 ≤
        1 - Real.exp (-(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal) := by
    have h4 := InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv
      (μ := p.toMeasure) (ν := q.toMeasure) hfin
    linarith
  have hsqrt :
      MeasureTheory.tvDist p.toMeasure q.toMeasure / 2 ≤
        Real.sqrt
          (min ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2)
            (1 - Real.exp (-(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal))) := by
    rw [← Real.sqrt_sq (div_nonneg MeasureTheory.tvDist_nonneg (by norm_num))]
    exact Real.sqrt_le_sqrt (le_min hpinsker hbh)
  calc
    (p.bind fun x ↦ (κ x).toPMF).tvDist (q.bind fun x ↦ (κ x).toPMF)
        = MeasureTheory.tvDist (κ ∘ₘ p.toMeasure) (κ ∘ₘ q.toMeasure) / 2 := by linarith [htv_bind]
    _ ≤ (ProbabilityTheory.dobrushinCoeff κ * MeasureTheory.tvDist p.toMeasure q.toMeasure) / 2 :=
          div_le_div_of_nonneg_right hdob_meas (by norm_num)
    _ = ProbabilityTheory.dobrushinCoeff κ * (MeasureTheory.tvDist p.toMeasure q.toMeasure / 2)
      := by
          ring
    _ ≤ ProbabilityTheory.dobrushinCoeff κ *
          Real.sqrt
            (min ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2)
              (1 - Real.exp (-(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal))) :=
          mul_le_mul_of_nonneg_left hsqrt (ProbabilityTheory.dobrushinCoeff_nonneg κ)

end PinskerDataProcessing

/-! ### 4. `n`-Coin Bernoulli Product and Data-Processing Contraction Witnesses -/

section Witnesses

private lemma one_sub_three_fourths_pow_lt_div_four :
    ∀ n : ℕ, 2 ≤ n → 1 - (3 / 4 : ℝ) ^ n < (n : ℝ) / 4
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | n + 3, _ => by
    have ih := one_sub_three_fourths_pow_lt_div_four (n + 2) (by omega)
    have hstep : 1 - (3 / 4 : ℝ) ^ (n + 3) =
        (1 - (3 / 4 : ℝ) ^ (n + 2)) + (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (n + 2) := by
      rw [pow_succ]
      ring
    have hlt_quarter : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (n + 2) < 1 / 4 := by
      have hlt1 : (3 / 4 : ℝ) ^ (n + 2) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    push_cast at ih ⊢
    linarith

/- **Concrete `n`-coin Bernoulli product total-variation witness**:
for every `n ≥ 2`, biased coin families `u_i = Bernoulli(3/4)` and `v_i = Bernoulli(1/2)` on
`Fin n → Fin 2` satisfy:
1. every coordinate has exact total variation `1 / 4`;
2. the product total variation is bounded below by the marginal (`1 / 4`) and above by the
   multiplicative coupling bound `1 - (3 / 4) ^ n`;
3. `1 - (3 / 4) ^ n` is strictly tighter than the additive Dobrushin sum `n / 4`;
4. `(1 / 2) * (η₁ - η₂).l1Norm` equals the product total variation `TV(π_u, π_v)`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    ∃ (u v : Fin n → Fin 2 → ℝ)
      (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
      (hv : ∀ i, ProbabilityTheory.IsProbDist (v i))
      (η₁ η₂ : (Fin n → Fin 2) →₀ ℝ),
      η₁ = Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u) ∧
      η₂ = Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v) ∧
      η₁.IsProbMeasure ∧
      η₂.IsProbMeasure ∧
      (∀ i : Fin n, (hu i).toPMF.tvDist (hv i).toPMF = 1 / 4) ∧
      (1 / 4 : ℝ) ≤
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ∧
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
        1 - (3 / 4 : ℝ) ^ n ∧
      1 - (3 / 4 : ℝ) ^ n < ∑ i : Fin n, (hu i).toPMF.tvDist (hv i).toPMF ∧
      (1 / 2 : ℝ) * (η₁ - η₂).l1Norm =
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF := by
  let u : Fin n → Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.binaryPrior (3 / 4)
  let v : Fin n → Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.binaryPrior (1 / 2)
  have hu : ∀ i, ProbabilityTheory.IsProbDist (u i) :=
    fun _ ↦ ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hv : ∀ i, ProbabilityTheory.IsProbDist (v i) :=
    fun _ ↦ ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  let η₁ := Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u)
  let η₂ := Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v)
  have h₁ : η₁.IsProbMeasure :=
    (isProbMeasure_equivFunOnFinite_symm_iff _).mpr
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu)
  have h₂ : η₂.IsProbMeasure :=
    (isProbMeasure_equivFunOnFinite_symm_iff _).mpr
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hv)
  have hcoord : ∀ i : Fin n, (hu i).toPMF.tvDist (hv i).toPMF = 1 / 4 := fun i ↦ by
    rw [isProbDist_tvDist_toPMF_eq_half_sum_abs, Fin.sum_univ_two]
    simp [u, v, ProbabilityTheory.binaryPrior_def]
    norm_num
  have hmarg :
      (1 / 4 : ℝ) ≤
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hle := piWeight_marginalTV_le_tensorTV hu hv i₀
    rwa [hcoord i₀] at hle
  have hmult :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
        1 - (3 / 4 : ℝ) ^ n := by
    have hle := piWeight_tensorTV_one_sub_prod_le hu hv
    have hprod : ∏ i : Fin n, (1 - (hu i).toPMF.tvDist (hv i).toPMF) = (3 / 4 : ℝ) ^ n := by
      have hterm : ∀ i : Fin n, 1 - (hu i).toPMF.tvDist (hv i).toPMF = 3 / 4 := fun i ↦ by
        rw [hcoord i]
        norm_num
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rwa [hprod] at hle
  have hstrict : 1 - (3 / 4 : ℝ) ^ n < ∑ i : Fin n, (hu i).toPMF.tvDist (hv i).toPMF := by
    have hsum : ∑ i : Fin n, (hu i).toPMF.tvDist (hv i).toPMF = (n : ℝ) / 4 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    exact one_sub_three_fourths_pow_lt_div_four n hn
  have hl1 :
      (1 / 2 : ℝ) * (η₁ - η₂).l1Norm =
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF := by
    rw [← isProbMeasure_tvDist_toPMF_eq_half_l1Norm h₁ h₂,
      toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hu),
      toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hv)]
  exact ⟨u, v, hu, hv, η₁, η₂, rfl, rfl, h₁, h₂, hcoord, hmarg, hmult, hstrict, hl1⟩

/- **Non-vacuity contraction and duality witness on `{0, 1} ⊂ ℝ`**:
the symmetric binary channel `K 0 = (3/4, 1/4)`, `K 1 = (1/4, 3/4)` has Dobrushin contraction
factor `1 / 2 < 1`, strictly halving the `ℓ¹`-distance between `δ₀` and `δ₁` (`1 < 2`), while
`f(x) = 1 - x` (with `0 ≤ f ≤ 1`, `f.lipConst ≤ 1`, `‖f‖_∞ = 1`) attains equality `1` in
`distExpect_boundedLip_tvDuality_bound`. -/
example :
    ∃ (p q : ↥({(0 : ℝ), 1} : Finset ℝ) → ℝ)
      (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
      (η₁ η₂ : ↥({(0 : ℝ), 1} : Finset ℝ) →₀ ℝ)
      (K : ↥({(0 : ℝ), 1} : Finset ℝ) → (↥({(0 : ℝ), 1} : Finset ℝ) →₀ ℝ))
      (f : MeasureTheory.BoundedLipschitzMap ↥({(0 : ℝ), 1} : Finset ℝ) ℝ),
      p = (η₁ : ↥({(0 : ℝ), 1} : Finset ℝ) → ℝ) ∧
      q = (η₂ : ↥({(0 : ℝ), 1} : Finset ℝ) → ℝ) ∧
      η₁.IsProbMeasure ∧
      η₂.IsProbMeasure ∧
      (∀ x, (K x).IsProbMeasure) ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      f.lipConst ≤ 1 ∧
      (∀ x x', (1 / 2 : ℝ) * (K x - K x').l1Norm ≤ 1 / 2) ∧
      (Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm = 1 ∧
      (η₁ - η₂).l1Norm = 2 ∧
      hp.toPMF.tvDist hq.toPMF = 1 ∧
      ‖f.toBoundedContinuousFunction‖ = 1 ∧
      |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| =
        ‖f.toBoundedContinuousFunction‖ * hp.toPMF.tvDist hq.toPMF ∧
      |PaperLib.ProbabilityTheory.distExpect p f -
        PaperLib.ProbabilityTheory.distExpect q f| = 1 := by
  let S2 : Finset ℝ := {(0 : ℝ), 1}
  let a₀ : ↥S2 := ⟨0, by simp [S2]⟩
  let a₁ : ↥S2 := ⟨1, by simp [S2]⟩
  have ha_ne : a₀ ≠ a₁ := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [a₀, a₁] at hv
  have hmem_cases : ∀ x : ↥S2, x = a₀ ∨ x = a₁ := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · left
      exact Subtype.ext hx
    · right
      exact Subtype.ext (Finset.mem_singleton.mp hx)
  let e : ↥S2 ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then a₀ else a₁
      left_inv := fun x ↦ by
        rcases hmem_cases x with rfl | rfl <;> simp [a₀, a₁]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [a₀, a₁] }
  have hsum_two : ∀ g : ↥S2 → ℝ, (∑ x : ↥S2, g x) = g a₀ + g a₁ := fun g ↦ by
    rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
    simp [e]
  let p : ↥S2 → ℝ := fun x ↦ 1 - x.1
  let q : ↥S2 → ℝ := fun x ↦ x.1
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff, hsum_two]
    refine ⟨fun x ↦ ?_, by norm_num [p, a₀, a₁]⟩
    rcases hmem_cases x with rfl | rfl <;> norm_num [p, a₀, a₁]
  have hq : ProbabilityTheory.IsProbDist q := by
    rw [ProbabilityTheory.isProbDist_iff, hsum_two]
    refine ⟨fun x ↦ ?_, by norm_num [q, a₀, a₁]⟩
    rcases hmem_cases x with rfl | rfl <;> norm_num [q, a₀, a₁]
  let η₁ : ↥S2 →₀ ℝ := Finsupp.single a₀ 1
  let η₂ : ↥S2 →₀ ℝ := Finsupp.single a₁ 1
  have hp_eq : p = (η₁ : ↥S2 → ℝ) := by
    funext x
    rcases hmem_cases x with rfl | rfl
    · simp [p, η₁, a₀]
    · simp [p, η₁, a₀, a₁, ha_ne.symm]
  have hq_eq : q = (η₂ : ↥S2 → ℝ) := by
    funext x
    rcases hmem_cases x with rfl | rfl
    · simp [q, η₂, a₀, ha_ne]
    · simp [q, η₂, a₁]
  have h₁ : η₁.IsProbMeasure := Finsupp.isProbMeasure_single a₀
  have h₂ : η₂.IsProbMeasure := Finsupp.isProbMeasure_single a₁
  let k0 : ↥S2 → ℝ := fun y ↦ if y = a₀ then (3 / 4 : ℝ) else 1 / 4
  let k1 : ↥S2 → ℝ := fun y ↦ if y = a₀ then (1 / 4 : ℝ) else 3 / 4
  have hk0 : ProbabilityTheory.IsProbDist k0 := by
    rw [ProbabilityTheory.isProbDist_iff, hsum_two]
    refine ⟨fun y ↦ ?_, by simp [k0, ha_ne.symm]; norm_num⟩
    by_cases hy : y = a₀ <;> simp [k0, hy]; norm_num
  have hk1 : ProbabilityTheory.IsProbDist k1 := by
    rw [ProbabilityTheory.isProbDist_iff, hsum_two]
    refine ⟨fun y ↦ ?_, by simp [k1, ha_ne.symm]; norm_num⟩
    by_cases hy : y = a₀ <;> simp [k1, hy]; norm_num
  let K : ↥S2 → (↥S2 →₀ ℝ) := fun x ↦
    if x = a₀ then Finsupp.equivFunOnFinite.symm k0 else Finsupp.equivFunOnFinite.symm k1
  have hK : ∀ x, (K x).IsProbMeasure := fun x ↦ by
    dsimp [K]
    split_ifs
    · exact (isProbMeasure_equivFunOnFinite_symm_iff _).mpr hk0
    · exact (isProbMeasure_equivFunOnFinite_symm_iff _).mpr hk1
  let fFun : ↥S2 → ℝ := fun x ↦ 1 - x.1
  have hf_lip : LipschitzWith (1 : ℝ≥0) fFun := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [fFun, Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul]
    have hring : (1 - x.1) - (1 - y.1) = -(x.1 - y.1) := by ring
    rw [hring, abs_neg]
  have hf_bd : ∀ x : ↥S2, ‖fFun x‖ ≤ 1 := fun x ↦ by
    rcases hmem_cases x with rfl | rfl <;> norm_num [fFun, a₀, a₁]
  let f : MeasureTheory.BoundedLipschitzMap ↥S2 ℝ :=
    BoundedLipschitzMap.ofLipschitzBound fFun hf_lip 1 hf_bd
  have hf_icc : ∀ x : ↥S2, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    change fFun x ∈ Set.Icc (0 : ℝ) 1
    rcases hmem_cases x with rfl | rfl <;> simp [fFun, a₀, a₁]
  have hf_lipConst : f.lipConst ≤ 1 := by
    rw [BoundedLipschitzMap.lipConst_le_iff (by norm_num)]
    intro x y
    simpa [f, Real.dist_eq] using hf_lip.dist_le_mul x y
  have hK01 : (K a₀ - K a₁).l1Norm = 1 := by
    rw [finsuppL1Norm_eq_sum_abs_fintype, hsum_two]
    simp [K, k0, k1, ha_ne.symm]
    norm_num
  have hK10 : (K a₁ - K a₀).l1Norm = 1 := by
    rw [← Finsupp.l1Norm_neg, neg_sub, hK01]
  have hK_dob : ∀ x x' : ↥S2, (1 / 2 : ℝ) * (K x - K x').l1Norm ≤ 1 / 2 := fun x x' ↦ by
    rcases hmem_cases x with rfl | rfl <;> rcases hmem_cases x' with rfl | rfl
    · simp
    · rw [hK01]; norm_num
    · rw [hK10]; norm_num
    · simp
  have hl1_push :
      (Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm = 1 := by
    rw [show Finsupp.linearCombination ℝ K η₁ = K a₀ from Finsupp.linearCombination_single_one K a₀,
      show Finsupp.linearCombination ℝ K η₂ = K a₁ from Finsupp.linearCombination_single_one K a₁]
    exact hK01
  have hl1_base : (η₁ - η₂).l1Norm = 2 := by
    rw [finsuppL1Norm_eq_sum_abs_fintype, hsum_two]
    simp [η₁, η₂, ha_ne, ha_ne.symm]
    norm_num
  have hnorm_eq : ‖f.toBoundedContinuousFunction‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (by norm_num)]
      intro x
      exact hf_bd x
    · have h0 := f.toBoundedContinuousFunction.norm_coe_le_norm a₀
      simpa [f, fFun, a₀] using h0
  have htv_pq : hp.toPMF.tvDist hq.toPMF = 1 := by
    rw [isProbDist_tvDist_toPMF_eq_half_sum_abs, hsum_two]
    norm_num [p, q, a₀, a₁]
  have hduality :
      |PaperLib.ProbabilityTheory.distExpect p f - PaperLib.ProbabilityTheory.distExpect q f| =
        ‖f.toBoundedContinuousFunction‖ * hp.toPMF.tvDist hq.toPMF := by
    rw [PaperLib.ProbabilityTheory.distExpect_def, PaperLib.ProbabilityTheory.distExpect_def,
      hsum_two, hsum_two, hnorm_eq, htv_pq]
    norm_num [p, q, f, fFun, a₀, a₁]
  have heq_one :
      |PaperLib.ProbabilityTheory.distExpect p f -
        PaperLib.ProbabilityTheory.distExpect q f| = 1 := by
    rw [hduality, hnorm_eq, htv_pq, mul_one]
  exact ⟨p, q, hp, hq, η₁, η₂, K, f, hp_eq, hq_eq, h₁, h₂, hK, hf_icc, hf_lipConst,
    hK_dob, hl1_push, hl1_base, htv_pq, hnorm_eq, hduality, heq_one⟩

end Witnesses

end PaperLib.Probability.DataProcessing
