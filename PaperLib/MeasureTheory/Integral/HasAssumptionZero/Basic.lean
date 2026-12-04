/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Regularity Conditions, Reverse Hazard Rate, and Stein Operators on Right-Tail Supports

This module develops foundational measure-theoretic and probabilistic definitions for
one-dimensional probability measures `μ` on `ℝ` supported on a right-tail interval
`[c, +∞)` (`c ∈ [-∞, +∞)`) with an optional point mass `f₀ ≥ 0` at `c` and a continuous
strictly positive density `f` on `(c, +∞)`, together with reverse hazard rates, unweighted and
weighted Stein discrepancies, normalized block maxima laws, and canonical and reparameterized
Stein operators and equation solutions.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.leftEndpointSet`, `PaperLib.MeasureTheory.leftEndpointIci`: open and
  closed right-tail intervals `(c, +∞)` and `[c, +∞)` for `c ∈ [-∞, +∞)`.
* `PaperLib.MeasureTheory.HasAssumptionZero`: regularity condition for a probability measure `μ`
  on `ℝ` with left endpoint `c ∈ [-∞, +∞)`, starting atom mass `f₀ ≥ 0`, and continuous strictly
  positive integrable density `f` on `(c, +∞)`.
* `PaperLib.MeasureTheory.reverseHazardRate`: the reverse hazard rate
  `r_F(x) = (f(x) / F(x)) 𝟙_{(c, +∞)}(x)`.
* `PaperLib.MeasureTheory.steinDiscrepancy`, `PaperLib.MeasureTheory.weightedSteinDiscrepancy`:
  unweighted and weighted Stein discrepancies `Δ(Q | P)` and `Δ_w(Q | P)`.
* `PaperLib.MeasureTheory.rescaledMaxMeasure`, `PaperLib.MeasureTheory.rescaledMaxPDF`: law and
  density of normalized i.i.d. block maxima `a⁻¹ max(Y₁, ..., Yₙ)` with CDF `F(a x)ⁿ`.
* `PaperLib.MeasureTheory.canonicalSteinOp`, `PaperLib.MeasureTheory.reparamSteinOp`,
  `PaperLib.MeasureTheory.steinSolution`: canonical Stein operator `T_p`, reparameterized Stein
  operator `A_p`, and Stein equation solution `f_h`.

## Main results

* `PaperLib.MeasureTheory.HasAssumptionZero.cdf_pos_of_mem`,
  `PaperLib.MeasureTheory.HasAssumptionZero.cdf_strictMonoOn`,
  `PaperLib.MeasureTheory.HasAssumptionZero.hasDerivAt_cdf`,
  `PaperLib.MeasureTheory.HasAssumptionZero.continuousOn_cdf`,
  `PaperLib.MeasureTheory.HasAssumptionZero.atomMass_add_setIntegral_eq_one`,
  `PaperLib.MeasureTheory.HasAssumptionZero.measure_eq`,
  `PaperLib.MeasureTheory.HasAssumptionZero.integral_eq`: CDF positivity, strict monotonicity,
  differentiability, normalization, measure decomposition, and expectation formulas.
* `PaperLib.MeasureTheory.HasAssumptionZero.reverseHazardRate_pos`,
  `PaperLib.MeasureTheory.HasAssumptionZero.continuousOn_reverseHazardRate`: positivity and
  continuity of the reverse hazard rate on `(c, +∞)`.
* `PaperLib.MeasureTheory.hasAssumptionZero_frechetMeasure`,
  `PaperLib.MeasureTheory.reverseHazardRate_frechetMeasure`: verification of `HasAssumptionZero`
  and reverse hazard rate formula for the canonical Fréchet distribution `frechetMeasure α`.
* `PaperLib.MeasureTheory.isProbabilityMeasure_rescaledMaxMeasure`,
  `PaperLib.MeasureTheory.cdf_rescaledMaxMeasure`: probability law and CDF formula for
  normalized i.i.d. block maxima.

## References

* L. H. Y. Chen, L. Goldstein, Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer-Verlag, Berlin, 2010, doi:10.1007/978-3-642-15007-4.
* C. Ley, G. Reinert, Y. Swan, "Stein's method for comparison of univariate distributions",
  *Probability Surveys* (2017), doi:10.1214/16-ps278.
* S. I. Resnick, *Extreme Values, Regular Variation and Point Processes*, Springer-Verlag,
  New York, 1987, doi:10.1007/978-0-387-75953-1.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter _root_.MeasureTheory ProbabilityTheory Real Set Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Left-Endpoint Intervals and Regularity Condition (`HasAssumptionZero`) -/

/-- Open right-tail support interval `(c, +∞)` for `c ∈ [-∞, +∞)`. -/
@[expose] def leftEndpointSet (c : WithBot ℝ) : Set ℝ :=
  WithBot.recBotCoe univ Ioi c

/-- Definitional unfolding of `leftEndpointSet`. -/
theorem leftEndpointSet_def (c : WithBot ℝ) :
    leftEndpointSet c = WithBot.recBotCoe univ Ioi c := rfl

@[simp]
theorem leftEndpointSet_bot : leftEndpointSet ⊥ = univ := rfl

@[simp]
theorem leftEndpointSet_coe (a : ℝ) : leftEndpointSet (a : WithBot ℝ) = Ioi a := rfl

/-- The open right-tail support interval `leftEndpointSet c` is Borel measurable. -/
@[measurability]
theorem measurableSet_leftEndpointSet (c : WithBot ℝ) : MeasurableSet (leftEndpointSet c) := by
  cases c <;> simp

/-- The open right-tail support interval `leftEndpointSet c` is open in `ℝ`. -/
theorem isOpen_leftEndpointSet (c : WithBot ℝ) : IsOpen (leftEndpointSet c) := by
  cases c
  · exact isOpen_univ
  · exact isOpen_Ioi

/-- Closed right-tail support interval `[c, +∞)` (with `[-∞, +∞) = ℝ`). -/
@[expose] def leftEndpointIci (c : WithBot ℝ) : Set ℝ :=
  WithBot.recBotCoe univ Ici c

/-- Definitional unfolding of `leftEndpointIci`. -/
theorem leftEndpointIci_def (c : WithBot ℝ) :
    leftEndpointIci c = WithBot.recBotCoe univ Ici c := rfl

@[simp]
theorem leftEndpointIci_bot : leftEndpointIci ⊥ = univ := rfl

@[simp]
theorem leftEndpointIci_coe (a : ℝ) : leftEndpointIci (a : WithBot ℝ) = Ici a := rfl

/-- The open right-tail interval `leftEndpointSet c` is contained in `leftEndpointIci c`. -/
theorem leftEndpointSet_subset_leftEndpointIci (c : WithBot ℝ) :
    leftEndpointSet c ⊆ leftEndpointIci c := by
  cases c
  · exact Subset.rfl
  · exact Ioi_subset_Ici_self

/-- `leftEndpointSet` is antitone in the extended left endpoint `c`. -/
theorem leftEndpointSet_mono {c₁ c₂ : WithBot ℝ} (h : c₁ ≤ c₂) :
    leftEndpointSet c₂ ⊆ leftEndpointSet c₁ := by
  cases c₁ with
  | bot => simp
  | coe a =>
    cases c₂ with
    | bot => exact absurd h (by simp)
    | coe b =>
      simp only [WithBot.coe_le_coe] at h
      exact Ioi_subset_Ioi h

/-- Regularity and support condition (Assumption 0) for a probability measure `μ` on `ℝ`:
`μ` has starting atom mass `f₀ ≥ 0` at left endpoint `c ∈ [-∞, +∞)` (with `f₀ = 0` when
`c = -∞`) and an integrable nonnegative density function `f : ℝ → ℝ` that is continuous and
strictly positive on `(c, +∞)` and represents the cumulative distribution function `cdf μ`. -/
structure HasAssumptionZero (μ : Measure ℝ) (c : WithBot ℝ) (f₀ : ℝ) (f : ℝ → ℝ) : Prop where
  /-- The measure `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The starting atom mass `f₀` is nonnegative. -/
  atomMass_nonneg : 0 ≤ f₀
  /-- When the left endpoint is `-∞`, there is no starting atom (`f₀ = 0`). -/
  atomMass_eq_zero_of_bot : c = ⊥ → f₀ = 0
  /-- The density `f` is everywhere nonnegative. -/
  density_nonneg : ∀ x : ℝ, 0 ≤ f x
  /-- The density `f` is Lebesgue integrable on `ℝ`. -/
  integrable_density : Integrable f volume
  /-- The density `f` is continuous on `(c, +∞)`. -/
  continuousOn_density : ContinuousOn f (leftEndpointSet c)
  /-- The density `f` is strictly positive on `(c, +∞)`. -/
  density_pos : ∀ x ∈ leftEndpointSet c, 0 < f x
  /-- When `c = -∞`, the CDF is given by `∫ u in Iic x, f u`. -/
  cdf_eq_of_bot : c = ⊥ → ∀ x : ℝ, cdf μ x = ∫ u in Iic x, f u
  /-- When `c = a ∈ ℝ`, the CDF vanishes strictly to the left of `a`. -/
  cdf_eq_of_lt : ∀ a : ℝ, c = (a : WithBot ℝ) → ∀ x < a, cdf μ x = 0
  /-- When `c = a ∈ ℝ`, the CDF on `[a, +∞)` equals `f₀ + ∫ u in a..x, f u`. -/
  cdf_eq_of_ge : ∀ a : ℝ, c = (a : WithBot ℝ) → ∀ x ≥ a, cdf μ x = f₀ + ∫ u in a..x, f u

section AssumptionZeroAPI

variable {μ : Measure ℝ} {c : WithBot ℝ} {f₀ : ℝ} {f : ℝ → ℝ}

private lemma setIntegral_Ioc_pos_of_continuousOn {f : ℝ → ℝ} {x y : ℝ}
    (hxy : x < y) (hf_nonneg : ∀ u : ℝ, 0 ≤ f u) (hf_int : Integrable f volume)
    (hf_cont : ContinuousOn f (Icc ((x + y) / 2) y))
    (hf_pos : ∀ u ∈ Icc ((x + y) / 2) y, 0 < f u) :
    0 < ∫ u in Ioc x y, f u := by
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  have hint_pos : 0 < ∫ u in m..y, f u :=
    intervalIntegral.integral_pos hmy hf_cont
      (fun u hu ↦ le_of_lt (hf_pos u (Ioc_subset_Icc_self hu)))
      ⟨(m + y) / 2, by constructor <;> linarith,
        hf_pos ((m + y) / 2) (by constructor <;> linarith)⟩
  rw [intervalIntegral.integral_of_le hmy.le] at hint_pos
  have hsub : Ioc m y ⊆ Ioc x y := Ioc_subset_Ioc_left hxm.le
  exact lt_of_lt_of_le hint_pos
    (setIntegral_mono_set hf_int.integrableOn
      (ae_of_all _ hf_nonneg) hsub.eventuallySubset)

/-- For a finite left endpoint `a`, `cdf μ x = f₀ + ∫ u in Ioc a x, f u` for all `x ≥ a`. -/
theorem HasAssumptionZero.cdf_eq_setIntegral_of_coe {a : ℝ}
    (h : HasAssumptionZero μ (a : WithBot ℝ) f₀ f) {x : ℝ} (hx : a ≤ x) :
    cdf μ x = f₀ + ∫ u in Ioc a x, f u := by
  rw [h.cdf_eq_of_ge a rfl x hx, intervalIntegral.integral_of_le hx]

/-- At a finite left endpoint `a`, the CDF equals the starting atom mass `f₀`. -/
theorem HasAssumptionZero.cdf_coe {a : ℝ}
    (h : HasAssumptionZero μ (a : WithBot ℝ) f₀ f) :
    cdf μ a = f₀ := by
  rw [h.cdf_eq_of_ge a rfl a le_rfl, intervalIntegral.integral_same, add_zero]

/-- At a finite left endpoint `a`, the singleton mass `μ.real {a}` equals `f₀`. -/
theorem HasAssumptionZero.measureReal_singleton_coe {a : ℝ}
    (h : HasAssumptionZero μ (a : WithBot ℝ) f₀ f) :
    μ.real {a} = f₀ := by
  have := h.isProbabilityMeasure
  have h1 : cdf μ a = μ.real (Iic a) := cdf_eq_real μ a
  -- Step 1: Exhaust `(-∞, a)` by closed rays `(-∞, a - 1 / (n + 1)]` of `μ`-measure zero.
  have hzero : ∀ n : ℕ, μ (Iic (a - 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hlt : a - 1 / ((n : ℝ) + 1) < a := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [one_div_pos.mpr this]
    have hcdf0 := h.cdf_eq_of_lt a rfl (a - 1 / ((n : ℝ) + 1)) hlt
    have hof := ofReal_cdf μ (a - 1 / ((n : ℝ) + 1))
    rw [hcdf0, ENNReal.ofReal_zero] at hof
    exact hof.symm
  have hiio : Iio a = ⋃ n : ℕ, Iic (a - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    refine ⟨fun hxa ↦ ?_, fun ⟨n, hxn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - x))
      refine ⟨n, ?_⟩
      have hax : 0 < a - x := sub_pos.mpr hxa
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : 1 / ((n : ℝ) + 1) < a - x := by
        rw [div_lt_iff₀ hn1]
        have : 1 < (a - x) * (n : ℝ) := (div_lt_iff₀' hax).mp hn
        nlinarith
      linarith
    · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [one_div_pos.mpr hn1]
  -- Step 2: Split `Iic a = Iio a ∪ {a}` and compare with `cdf μ a = f₀`.
  have hleft : μ.real (Iio a) = 0 := by
    rw [Measure.real, hiio, measure_iUnion_null hzero, ENNReal.toReal_zero]
  have hunion : Iic a = Iio a ∪ {a} := Iio_union_right.symm
  rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
    (measurableSet_singleton a), hleft, zero_add] at h1
  linarith [h.cdf_coe]

/-- Under `HasAssumptionZero`, `cdf μ x > 0` for every `x ∈ leftEndpointSet c`. -/
theorem HasAssumptionZero.cdf_pos_of_mem (h : HasAssumptionZero μ c f₀ f)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) : 0 < cdf μ x := by
  cases c with
  | bot =>
    rw [h.cdf_eq_of_bot rfl x]
    have hlt : x - 1 < x := by linarith
    have hint_pos := setIntegral_Ioc_pos_of_continuousOn hlt h.density_nonneg
      h.integrable_density (h.continuousOn_density.mono (subset_univ _))
      fun u _ ↦ h.density_pos u trivial
    exact lt_of_lt_of_le hint_pos
      (setIntegral_mono_set h.integrable_density.integrableOn
        (ae_of_all _ h.density_nonneg) Ioc_subset_Iic_self.eventuallySubset)
  | coe a =>
    simp only [leftEndpointSet_coe, mem_Ioi] at hx
    rw [h.cdf_eq_setIntegral_of_coe hx.le]
    have hsub : Icc ((a + x) / 2) x ⊆ Ioi a := fun u hu ↦ by
      have ham : a < (a + x) / 2 := by linarith
      exact lt_of_lt_of_le ham hu.1
    have hint_pos := setIntegral_Ioc_pos_of_continuousOn hx h.density_nonneg
      h.integrable_density (h.continuousOn_density.mono hsub)
      fun u hu ↦ h.density_pos u (hsub hu)
    linarith [h.atomMass_nonneg]

/-- Under `HasAssumptionZero`, `cdf μ` is strictly increasing on `leftEndpointIci c`. -/
theorem HasAssumptionZero.cdf_strictMonoOn (h : HasAssumptionZero μ c f₀ f) :
    StrictMonoOn (cdf μ) (leftEndpointIci c) := by
  intro x hx y hy hxy
  have hsub : Icc ((x + y) / 2) y ⊆ leftEndpointSet c := by
    cases c with
    | bot => exact subset_univ _
    | coe a =>
      simp only [leftEndpointIci_coe, mem_Ici] at hx
      simp only [leftEndpointSet_coe]
      intro u hu
      have hxm : x < (x + y) / 2 := by linarith
      exact lt_of_le_of_lt hx (lt_of_lt_of_le hxm hu.1)
  have hint_pos := setIntegral_Ioc_pos_of_continuousOn hxy h.density_nonneg
    h.integrable_density (h.continuousOn_density.mono hsub)
    fun u hu ↦ h.density_pos u (hsub hu)
  cases c with
  | bot =>
    rw [h.cdf_eq_of_bot rfl x, h.cdf_eq_of_bot rfl y]
    have hsplit : ∫ u in Iic y, f u = (∫ u in Iic x, f u) + ∫ u in Ioc x y, f u := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        h.integrable_density.integrableOn h.integrable_density.integrableOn,
        Iic_union_Ioc_eq_Iic hxy.le]
    linarith
  | coe a =>
    simp only [leftEndpointIci_coe, mem_Ici] at hx hy
    rw [h.cdf_eq_setIntegral_of_coe hx, h.cdf_eq_setIntegral_of_coe hy]
    have hsplit : ∫ u in Ioc a y, f u = (∫ u in Ioc a x, f u) + ∫ u in Ioc x y, f u := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        h.integrable_density.integrableOn h.integrable_density.integrableOn,
        Ioc_union_Ioc_eq_Ioc hx hxy.le]
    linarith

/-- Under `HasAssumptionZero`, `cdf μ x < 1` for every `x : ℝ`. -/
theorem HasAssumptionZero.cdf_lt_one (h : HasAssumptionZero μ c f₀ f) (x : ℝ) :
    cdf μ x < 1 := by
  have := h.isProbabilityMeasure
  cases c with
  | bot =>
    have hlt : cdf μ x < cdf μ (x + 1) :=
      h.cdf_strictMonoOn trivial trivial (by linarith)
    exact lt_of_lt_of_le hlt (cdf_le_one μ (x + 1))
  | coe a =>
    by_cases hxa : x < a
    · rw [h.cdf_eq_of_lt a rfl x hxa]; exact zero_lt_one
    · have hxa' : a ≤ x := not_lt.mp hxa
      have hx1 : a ≤ x + 1 := by linarith
      have hlt : cdf μ x < cdf μ (x + 1) :=
        h.cdf_strictMonoOn (leftEndpointIci_coe a ▸ hxa')
          (leftEndpointIci_coe a ▸ hx1) (by linarith)
      exact lt_of_lt_of_le hlt (cdf_le_one μ (x + 1))

/-- Under `HasAssumptionZero`, `cdf μ` has derivative `f x` at every `x ∈ leftEndpointSet c`. -/
theorem HasAssumptionZero.hasDerivAt_cdf (h : HasAssumptionZero μ c f₀ f)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) : HasDerivAt (cdf μ) (f x) x := by
  cases c with
  | bot =>
    have hcont : ContinuousAt f x :=
      (h.continuousOn_density x trivial).continuousAt Filter.univ_mem
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      (h.integrable_density.intervalIntegrable (a := 0) (b := x))
      (h.integrable_density.1.stronglyMeasurableAtFilter) hcont
    have heq : (fun t ↦ cdf μ t - cdf μ 0) =ᶠ[𝓝 x] (fun t ↦ ∫ u in (0 : ℝ)..t, f u) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [h.cdf_eq_of_bot rfl t, h.cdf_eq_of_bot rfl 0]
      rcases le_total 0 t with ht | ht
      · rw [intervalIntegral.integral_of_le ht,
          ← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            h.integrable_density.integrableOn h.integrable_density.integrableOn]
        ring
      · rw [intervalIntegral.integral_of_ge ht,
          ← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            h.integrable_density.integrableOn h.integrable_density.integrableOn]
        ring
    have hsum : (fun t ↦ cdf μ t - cdf μ 0 + cdf μ 0) = cdf μ :=
      funext fun t ↦ sub_add_cancel _ _
    have hderiv' := (hderiv.congr_of_eventuallyEq heq).add_const (cdf μ 0)
    rw [hsum] at hderiv'
    exact hderiv'
  | coe a =>
    simp only [leftEndpointSet_coe, mem_Ioi] at hx
    have hcont : ContinuousAt f x :=
      (h.continuousOn_density x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      (h.integrable_density.intervalIntegrable (a := a) (b := x))
      (h.integrable_density.1.stronglyMeasurableAtFilter) hcont
    have heq : (cdf μ : ℝ → ℝ) =ᶠ[𝓝 x] (fun t ↦ f₀ + ∫ u in a..t, f u) := by
      have hax : a < x := hx
      filter_upwards [eventually_gt_nhds hax] with t ht
      exact h.cdf_eq_of_ge a rfl t (le_of_lt ht)
    exact (hderiv.const_add f₀).congr_of_eventuallyEq heq

/-- Under `HasAssumptionZero`, `cdf μ` is differentiable at every `x ∈ leftEndpointSet c`. -/
theorem HasAssumptionZero.differentiableAt_cdf (h : HasAssumptionZero μ c f₀ f)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) : DifferentiableAt ℝ (cdf μ) x :=
  (h.hasDerivAt_cdf hx).differentiableAt

/-- Under `HasAssumptionZero`, `deriv (cdf μ) x = f x` at every `x ∈ leftEndpointSet c`. -/
theorem HasAssumptionZero.deriv_cdf_eq (h : HasAssumptionZero μ c f₀ f)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) : deriv (cdf μ) x = f x :=
  (h.hasDerivAt_cdf hx).deriv

/-- Under `HasAssumptionZero`, `cdf μ` is continuous on `leftEndpointIci c`. -/
theorem HasAssumptionZero.continuousOn_cdf (h : HasAssumptionZero μ c f₀ f) :
    ContinuousOn (cdf μ) (leftEndpointIci c) := by
  cases c with
  | bot =>
    rw [leftEndpointIci_bot, continuousOn_univ]
    exact continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_cdf trivial).continuousAt
  | coe a =>
    rw [leftEndpointIci_coe]
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · have hcont : ContinuousWithinAt (fun t ↦ f₀ + ∫ u in a..t, f u) (Ici a) a :=
        (continuous_const.add
          (intervalIntegral.continuous_primitive
            (fun _ _ ↦ h.integrable_density.intervalIntegrable) a)).continuousWithinAt
      exact hcont.congr (fun t ht ↦ h.cdf_eq_of_ge a rfl t ht) (h.cdf_eq_of_ge a rfl a le_rfl)
    · exact ((h.hasDerivAt_cdf hlt).continuousAt).continuousWithinAt

/-- Normalization identity under `HasAssumptionZero`: `f₀ + ∫ u in leftEndpointSet c, f u = 1`. -/
theorem HasAssumptionZero.atomMass_add_setIntegral_eq_one (h : HasAssumptionZero μ c f₀ f) :
    f₀ + ∫ u in leftEndpointSet c, f u = 1 := by
  have := h.isProbabilityMeasure
  cases c with
  | bot =>
    rw [h.atomMass_eq_zero_of_bot rfl, zero_add, leftEndpointSet_bot, setIntegral_univ]
    have hm : Tendsto (fun x : ℝ ↦ ∫ u in Iic x, f u) atTop
        (𝓝 (∫ u in ⋃ n : ℝ, Iic n, f u)) :=
      tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iic)
        (fun _ _ hab ↦ Iic_subset_Iic.mpr hab)
        (by rw [iUnion_Iic]; exact h.integrable_density.integrableOn)
    rw [iUnion_Iic, setIntegral_univ] at hm
    have hcdf : (fun x : ℝ ↦ ∫ u in Iic x, f u) = cdf μ :=
      funext fun x ↦ (h.cdf_eq_of_bot rfl x).symm
    rw [hcdf] at hm
    exact tendsto_nhds_unique hm (tendsto_cdf_atTop μ)
  | coe a =>
    rw [leftEndpointSet_coe]
    have hlim : Tendsto (fun x : ℝ ↦ f₀ + ∫ u in Ioc a x, f u) atTop
        (𝓝 (f₀ + ∫ u in Ioi a, f u)) := by
      refine tendsto_const_nhds.add ?_
      have h_eq : ∀ x ≥ a, ∫ u in Ioc a x, f u = ∫ u in Ioi a ∩ Iic x, f u := by
        intro x _; congr 1
      have hm : Tendsto (fun x : ℝ ↦ ∫ u in Ioi a ∩ Iic x, f u) atTop
          (𝓝 (∫ u in ⋃ n : ℝ, Ioi a ∩ Iic n, f u)) :=
        tendsto_setIntegral_of_monotone
          (fun _ ↦ measurableSet_Ioi.inter measurableSet_Iic)
          (fun _ _ hab ↦ inter_subset_inter_right _ (Iic_subset_Iic.mpr hab))
          (by rw [← inter_iUnion, iUnion_Iic, inter_univ]; exact h.integrable_density.integrableOn)
      rw [← inter_iUnion, iUnion_Iic, inter_univ] at hm
      exact hm.congr' ((eventually_ge_atTop a).mono fun x hx ↦ (h_eq x hx).symm)
    have hcdf : (fun x : ℝ ↦ f₀ + ∫ u in Ioc a x, f u) =ᶠ[atTop] cdf μ :=
      (eventually_ge_atTop a).mono fun x hx ↦ (h.cdf_eq_setIntegral_of_coe hx).symm
    exact tendsto_nhds_unique (hlim.congr' hcdf) (tendsto_cdf_atTop μ)

/-- Measure decomposition under `HasAssumptionZero`: `μ` equals
`f₀ δ_c + f(x) 𝟙_{(c, ∞)}(x) dx` (with `f₀ = 0` when `c = -∞`). -/
theorem HasAssumptionZero.measure_eq (h : HasAssumptionZero μ c f₀ f) :
    μ = WithBot.recBotCoe 0 (fun a ↦ ENNReal.ofReal f₀ • Measure.dirac a) c +
      volume.withDensity (fun x ↦ ENNReal.ofReal ((leftEndpointSet c).indicator f x)) := by
  have := h.isProbabilityMeasure
  have hind_le : ∀ x : ℝ, (leftEndpointSet c).indicator f x ≤ f x := fun x ↦ by
    by_cases hx : x ∈ leftEndpointSet c <;> simp [hx, h.density_nonneg x]
  have hfin_f : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_density (ae_of_all _ h.density_nonneg)]
    exact ENNReal.ofReal_lt_top
  let ν : Measure ℝ :=
    WithBot.recBotCoe 0 (fun a ↦ ENNReal.ofReal f₀ • Measure.dirac a) c +
      volume.withDensity (fun x ↦ ENNReal.ofReal ((leftEndpointSet c).indicator f x))
  -- Step 1: Show the candidate measure `ν` is finite and has total mass `1`.
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, Pi.add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hint_lt : ∫⁻ x, ENNReal.ofReal ((leftEndpointSet c).indicator f x) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hind_le x)) hfin_f
    cases c with
    | bot => simpa using hint_lt
    | coe a =>
      simp only [WithBot.recBotCoe_coe, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ a), smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp), hint_lt⟩
  have hν_univ : ν univ = 1 := by
    have h1 := h.atomMass_add_setIntegral_eq_one
    simp only [ν, FunLike.coe_add, Pi.add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hint_eq : ∫⁻ x, ENNReal.ofReal ((leftEndpointSet c).indicator f x) =
        ENNReal.ofReal (∫ x in leftEndpointSet c, f x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (h.integrable_density.indicator (measurableSet_leftEndpointSet c))
        (ae_of_all _ fun x ↦ indicator_nonneg (fun y _ ↦ h.density_nonneg y) x),
        integral_indicator (measurableSet_leftEndpointSet c)]
    rw [hint_eq]
    cases c with
    | bot =>
      rw [h.atomMass_eq_zero_of_bot rfl, zero_add] at h1
      simpa [leftEndpointSet_bot] using h1
    | coe a =>
      simp only [WithBot.recBotCoe_coe, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ a), smul_eq_mul,
        Pi.one_apply, mul_one]
      have hnonneg : 0 ≤ ∫ x in Ioi a, f x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ ↦ h.density_nonneg x
      rw [leftEndpointSet_coe, ← ENNReal.ofReal_add h.atomMass_nonneg hnonneg,
        ← leftEndpointSet_coe a, h1, ENNReal.ofReal_one]
  -- Step 2: Identify `μ = ν` by comparing cumulative distribution functions on `ℝ`.
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  refine Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real ν x]
  simp only [ν, Measure.real, FunLike.coe_add, Pi.add_apply,
    withDensity_apply _ measurableSet_Iic]
  have hint_iic : (∫⁻ u in Iic x, ENNReal.ofReal ((leftEndpointSet c).indicator f u)).toReal =
      ∫ u in Iic x ∩ leftEndpointSet c, f u := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((h.integrable_density.indicator (measurableSet_leftEndpointSet c)).integrableOn)
      (ae_of_all _ fun u ↦ indicator_nonneg (fun y _ ↦ h.density_nonneg y) u),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun u _ ↦
        indicator_nonneg (fun y _ ↦ h.density_nonneg y) u),
      setIntegral_indicator (measurableSet_leftEndpointSet c)]
  cases c with
  | bot =>
    rw [h.cdf_eq_of_bot rfl x]
    simpa [leftEndpointSet_bot] using hint_iic.symm
  | coe a =>
    by_cases hxa : x < a
    · rw [h.cdf_eq_of_lt a rfl x hxa]
      have hdisj : Iic x ∩ Ioi a = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro hux hau
        linarith
      have hnotmem : a ∉ Iic x := not_le.mpr hxa
      simp only [WithBot.recBotCoe_coe, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hnotmem, smul_eq_mul,
        mul_zero, zero_add]
      rw [hint_iic, leftEndpointSet_coe, hdisj, setIntegral_empty]
    · have hxa' : a ≤ x := not_lt.mp hxa
      rw [h.cdf_eq_setIntegral_of_coe hxa']
      have hinter : Iic x ∩ Ioi a = Ioc a x := by ext u; simp [and_comm]
      have hmem : a ∈ Iic x := hxa'
      simp only [WithBot.recBotCoe_coe, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem hmem, smul_eq_mul,
        Pi.one_apply, mul_one]
      have hfin_right :
          ∫⁻ u in Iic x, ENNReal.ofReal ((leftEndpointSet (a : WithBot ℝ)).indicator f u) < ⊤ :=
        lt_of_le_of_lt ((setLIntegral_mono' measurableSet_Iic fun u _ ↦
          ENNReal.ofReal_le_ofReal (hind_le u)).trans
            (setLIntegral_le_lintegral (Iic x) fun u ↦ ENNReal.ofReal (f u))) hfin_f
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_right.ne,
        ENNReal.toReal_ofReal h.atomMass_nonneg, hint_iic, leftEndpointSet_coe, hinter]

/-- Expectation identity under `HasAssumptionZero`: for every `μ`-integrable function `g`,
`∫ g dμ = f₀ g(c) + ∫_{(c, ∞)} g(x) f(x) dx`. -/
theorem HasAssumptionZero.integral_eq (h : HasAssumptionZero μ c f₀ f)
    {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ =
      WithBot.recBotCoe 0 (fun a ↦ f₀ * g a) c +
        ∫ x in leftEndpointSet c, g x * f x := by
  -- Step 1: Replace `1_{(c, ∞)} f` by a measurable a.e.-equal representative for `withDensity`.
  have hae_f : AEMeasurable ((leftEndpointSet c).indicator f) volume :=
    h.integrable_density.1.aemeasurable.indicator (measurableSet_leftEndpointSet c)
  let f_meas : ℝ → ℝ := hae_f.mk ((leftEndpointSet c).indicator f)
  have hf_meas : Measurable f_meas := hae_f.measurable_mk
  have hf_ae : (leftEndpointSet c).indicator f =ᵐ[volume] f_meas := hae_f.ae_eq_mk
  let ν₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f_meas x))
  have hν₂_eq :
      volume.withDensity (fun x ↦ ENNReal.ofReal ((leftEndpointSet c).indicator f x)) = ν₂ :=
    withDensity_congr_ae (hf_ae.mono fun x hx ↦ by simp [hx])
  have hmeas_comp : Measurable (fun x ↦ ENNReal.ofReal (f_meas x)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have h_dens : ∫ x, g x ∂ν₂ = ∫ x in leftEndpointSet c, g x * f x := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_comp
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun x ↦ (ENNReal.ofReal (f_meas x)).toReal • g x) =ᵐ[volume]
        (leftEndpointSet c).indicator (fun x ↦ g x * f x) := by
      refine hf_ae.symm.mono fun x hx ↦ ?_
      dsimp only
      rw [hx]
      by_cases hx' : x ∈ leftEndpointSet c
      · simp [hx', ENNReal.toReal_ofReal (h.density_nonneg x), smul_eq_mul, mul_comm]
      · simp [hx']
    rw [integral_congr_ae hae, integral_indicator (measurableSet_leftEndpointSet c)]
  -- Step 2: Integrate `g` against the measure decomposition `h.measure_eq`.
  have hmeas := h.measure_eq
  rw [hν₂_eq] at hmeas
  cases c with
  | bot =>
    rw [hmeas] at hg ⊢
    simp only [WithBot.recBotCoe_bot, zero_add] at hg ⊢
    exact h_dens
  | coe a =>
    rw [hmeas] at hg ⊢
    rw [integral_add_measure hg.left_of_add_measure hg.right_of_add_measure, h_dens]
    simp only [WithBot.recBotCoe_coe]
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h.atomMass_nonneg, smul_eq_mul]

/-- When `μ` has no starting atom (`f₀ = 0`), expectations simplify to
`∫ g dμ = ∫_{(c, ∞)} g(x) f(x) dx`. -/
theorem HasAssumptionZero.integral_eq_of_atomless (h : HasAssumptionZero μ c 0 f)
    {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∫ x in leftEndpointSet c, g x * f x := by
  rw [h.integral_eq hg]
  cases c <;> simp

end AssumptionZeroAPI

/-! ### 2. Reverse Hazard Rate and Stein Discrepancies -/

/-- Reverse hazard rate `r_F(x) = (f(x) / F(x)) 𝟙_{(c, +∞)}(x)`. -/
noncomputable def reverseHazardRate (μ : Measure ℝ) (c : WithBot ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (leftEndpointSet c).indicator (fun t ↦ f t / cdf μ t) x

/-- Definitional unfolding of `reverseHazardRate`. -/
theorem reverseHazardRate_def (μ : Measure ℝ) (c : WithBot ℝ) (f : ℝ → ℝ) :
    reverseHazardRate μ c f = (leftEndpointSet c).indicator (fun t ↦ f t / cdf μ t) := by
  rfl

@[simp]
theorem reverseHazardRate_apply_of_mem (μ : Measure ℝ) (c : WithBot ℝ) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) :
    reverseHazardRate μ c f x = f x / cdf μ x := by
  exact indicator_of_mem hx _

@[simp]
theorem reverseHazardRate_apply_of_notMem (μ : Measure ℝ) (c : WithBot ℝ) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ leftEndpointSet c) :
    reverseHazardRate μ c f x = 0 := by
  exact indicator_of_notMem hx _

/-- Under `HasAssumptionZero`, the reverse hazard rate is strictly positive on
`leftEndpointSet c`. -/
theorem HasAssumptionZero.reverseHazardRate_pos {μ : Measure ℝ} {c : WithBot ℝ}
    {f₀ : ℝ} {f : ℝ → ℝ} (h : HasAssumptionZero μ c f₀ f)
    {x : ℝ} (hx : x ∈ leftEndpointSet c) :
    0 < reverseHazardRate μ c f x := by
  rw [reverseHazardRate_apply_of_mem μ c f hx]
  exact div_pos (h.density_pos x hx) (h.cdf_pos_of_mem hx)

/-- Under `HasAssumptionZero`, the reverse hazard rate is continuous on `leftEndpointSet c`. -/
theorem HasAssumptionZero.continuousOn_reverseHazardRate {μ : Measure ℝ} {c : WithBot ℝ}
    {f₀ : ℝ} {f : ℝ → ℝ} (h : HasAssumptionZero μ c f₀ f) :
    ContinuousOn (reverseHazardRate μ c f) (leftEndpointSet c) := by
  refine (h.continuousOn_density.div ?_ fun x hx ↦ (h.cdf_pos_of_mem hx).ne').congr
    fun x hx ↦ reverseHazardRate_apply_of_mem μ c f hx
  exact h.continuousOn_cdf.mono (leftEndpointSet_subset_leftEndpointIci c)

/-- The unweighted Stein discrepancy
`Δ(Q | P) := ∫_{(c_Q, +∞)} |1 - r_P(x) / r_Q(x)| q(x) dx`. -/
noncomputable def steinDiscrepancy (μP μQ : Measure ℝ) (cP cQ : WithBot ℝ)
    (p q : ℝ → ℝ) : ℝ :=
  ∫ x in leftEndpointSet cQ,
    |1 - reverseHazardRate μP cP p x / reverseHazardRate μQ cQ q x| * q x

/-- Definitional unfolding of `steinDiscrepancy`. -/
theorem steinDiscrepancy_def (μP μQ : Measure ℝ) (cP cQ : WithBot ℝ) (p q : ℝ → ℝ) :
    steinDiscrepancy μP μQ cP cQ p q =
      ∫ x in leftEndpointSet cQ,
        |1 - reverseHazardRate μP cP p x / reverseHazardRate μQ cQ q x| * q x := by
  rfl

/-- Under `HasAssumptionZero` for `μQ`, `steinDiscrepancy μP μQ cP cQ p q` is nonnegative. -/
theorem steinDiscrepancy_nonneg {μP μQ : Measure ℝ} {cP cQ : WithBot ℝ}
    {q₀ : ℝ} {p q : ℝ → ℝ} (hQ : HasAssumptionZero μQ cQ q₀ q) :
    0 ≤ steinDiscrepancy μP μQ cP cQ p q := by
  exact setIntegral_nonneg (measurableSet_leftEndpointSet cQ) fun x _ ↦
    mul_nonneg (abs_nonneg _) (hQ.density_nonneg x)

/-- The Stein discrepancy of a distribution satisfying `HasAssumptionZero` with itself is `0`. -/
theorem steinDiscrepancy_self {μ : Measure ℝ} {c : WithBot ℝ} {f₀ : ℝ} {f : ℝ → ℝ}
    (h : HasAssumptionZero μ c f₀ f) :
    steinDiscrepancy μ μ c c f f = 0 := by
  rw [steinDiscrepancy_def]
  have hzero : EqOn
      (fun x ↦ |1 - reverseHazardRate μ c f x / reverseHazardRate μ c f x| * f x)
      (fun _ ↦ 0) (leftEndpointSet c) := by
    intro x hx
    simp [div_self (h.reverseHazardRate_pos hx).ne']
  rw [setIntegral_congr_fun (measurableSet_leftEndpointSet c) hzero, integral_zero]

/-- The weighted Stein discrepancy
`Δ_w(Q | P) := ∫_{(c_Q, +∞)} x |1 - r_P(x) / r_Q(x)| q(x) dx`. -/
noncomputable def weightedSteinDiscrepancy (μP μQ : Measure ℝ) (cP cQ : WithBot ℝ)
    (p q : ℝ → ℝ) : ℝ :=
  ∫ x in leftEndpointSet cQ,
    x * |1 - reverseHazardRate μP cP p x / reverseHazardRate μQ cQ q x| * q x

/-- Definitional unfolding of `weightedSteinDiscrepancy`. -/
theorem weightedSteinDiscrepancy_def (μP μQ : Measure ℝ) (cP cQ : WithBot ℝ) (p q : ℝ → ℝ) :
    weightedSteinDiscrepancy μP μQ cP cQ p q =
      ∫ x in leftEndpointSet cQ,
        x * |1 - reverseHazardRate μP cP p x / reverseHazardRate μQ cQ q x| * q x := by
  rfl

/-- Under `HasAssumptionZero` for `μQ` and `0 ≤ cQ`, `weightedSteinDiscrepancy` is nonnegative. -/
theorem weightedSteinDiscrepancy_nonneg {μP μQ : Measure ℝ} {cP cQ : WithBot ℝ}
    {q₀ : ℝ} {p q : ℝ → ℝ} (hQ : HasAssumptionZero μQ cQ q₀ q)
    (hcQ : (0 : WithBot ℝ) ≤ cQ) :
    0 ≤ weightedSteinDiscrepancy μP μQ cP cQ p q := by
  refine setIntegral_nonneg (measurableSet_leftEndpointSet cQ) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := by
    cases cQ with
    | bot => exact absurd hcQ (by simp)
    | coe a =>
      exact le_trans (WithBot.coe_le_coe.mp hcQ) (le_of_lt hx)
  exact mul_nonneg (mul_nonneg hx0 (abs_nonneg _)) (hQ.density_nonneg x)

/-! ### 3. Fréchet Regularity and Normalized Block Maxima -/

/-- For `α > 0`, the canonical Fréchet measure `frechetMeasure α` satisfies
`HasAssumptionZero` with left endpoint `c = 0`, atom mass `f₀ = 0`, and unit-scale density
`ProbabilityTheory.frechetPDFReal α 1`. -/
theorem hasAssumptionZero_frechetMeasure {α : ℝ} (hα : 0 < α) :
    HasAssumptionZero (frechetMeasure α) (0 : ℝ) 0 (ProbabilityTheory.frechetPDFReal α 1) where
  isProbabilityMeasure := isProbabilityMeasure_frechetMeasure hα
  atomMass_nonneg := le_rfl
  atomMass_eq_zero_of_bot h := absurd h (by simp)
  density_nonneg := ProbabilityTheory.frechetPDFReal_nonneg α 1
  integrable_density := ProbabilityTheory.integrable_frechetPDFReal α 1
  continuousOn_density := by
    refine ContinuousOn.congr ?_ fun x hx ↦ by
      rw [ProbabilityTheory.frechetPDFReal_of_pos hα zero_lt_one hx, div_one, div_one]
    have hpos_ne : ∀ x ∈ leftEndpointSet (0 : WithBot ℝ), (x : ℝ) ≠ 0 :=
      fun x hx ↦ ne_of_gt hx
    refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun x hx ↦ Or.inl (hpos_ne x hx))).mul ?_
    exact Real.continuous_exp.comp_continuousOn (f := fun x : ℝ ↦ -(x ^ (-α)))
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hpos_ne x hx)).neg
  density_pos _ hx := (ProbabilityTheory.frechetPDFReal_pos_iff hα zero_lt_one).mpr hx
  cdf_eq_of_bot h := absurd h (by simp)
  cdf_eq_of_lt a ha x hxa := by
    cases ha
    rw [cdf_frechetMeasure hα x, ite_eq_right (not_lt.mpr (le_of_lt hxa))]
  cdf_eq_of_ge a ha x hxa := by
    cases ha
    rw [zero_add, cdf_frechetMeasure hα x]
    rcases eq_or_lt_of_le hxa with rfl | hx
    · simp
    · rw [ite_eq_left hx, intervalIntegral.integral_of_le hx.le,
        ProbabilityTheory.integral_frechetPDFReal_Ioc_zero hα zero_lt_one hx, div_one]

/-- Reverse hazard rate of the canonical Fréchet distribution:
`r_{Φ_α}(x) = α / x ^ (α + 1)` on `(0, ∞)` and `0` otherwise. -/
theorem reverseHazardRate_frechetMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    reverseHazardRate (frechetMeasure α) (0 : ℝ) (ProbabilityTheory.frechetPDFReal α 1) x =
      if 0 < x then α / x ^ (α + 1) else 0 := by
  by_cases hx : 0 < x
  · rw [reverseHazardRate_apply_of_mem _ _ _ hx, ite_eq_left hx,
      ProbabilityTheory.frechetPDFReal_of_pos hα zero_lt_one hx, div_one, div_one,
      cdf_frechetMeasure hα x, ite_eq_left hx]
    have hexp_ne : Real.exp (-(x ^ (-α))) ≠ 0 := Real.exp_ne_zero _
    rw [mul_div_cancel_right₀ _ hexp_ne, show -α - 1 = -(α + 1) by ring,
      rpow_neg hx.le, div_eq_mul_inv]
  · rw [reverseHazardRate_apply_of_notMem _ _ _ hx, ite_eq_right hx]

/-- Law of normalized block maxima `a⁻¹ max(Y₁, ..., Yₙ)` for `n ≥ 1` i.i.d. draws
from `μ`. -/
noncomputable def rescaledMaxMeasure (μ : Measure ℝ) (a : ℝ) (n : ℕ) : Measure ℝ :=
  if hn : 0 < n then
    (Measure.pi fun _ : Fin n ↦ μ).map
      (fun x ↦ (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x) / a)
  else 0

/-- Definitional unfolding of `rescaledMaxMeasure`. -/
theorem rescaledMaxMeasure_def (μ : Measure ℝ) (a : ℝ) (n : ℕ) :
    rescaledMaxMeasure μ a n =
      if hn : 0 < n then
        (Measure.pi fun _ : Fin n ↦ μ).map
          (fun x ↦ (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x) / a)
      else 0 := by
  rfl

private theorem measurable_sup'_fin {n : ℕ} (hn : 0 < n) :
    Measurable (fun x : Fin n → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x) := by
  have h_eq : (fun x : Fin n → ℝ ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) := by
    ext x
    exact (Finset.sup'_apply (s := Finset.univ) (H := ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      (f := fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) (b := x)).symm
  rw [h_eq]
  exact Finset.measurable_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ measurable_pi_apply i

/-- For any probability measure `μ`, scale `a`, and block size `n ≥ 1`, `rescaledMaxMeasure μ a n`
is a probability measure. -/
theorem isProbabilityMeasure_rescaledMaxMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (a : ℝ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (rescaledMaxMeasure μ a n) := by
  rw [rescaledMaxMeasure_def, dite_eq_left hn]
  refine ⟨?_⟩
  rw [Measure.map_apply ((measurable_sup'_fin hn).div_const a) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- CDF of normalized block maxima: `F_n(x) = (F(a x))ⁿ` for `a > 0` and `n ≥ 1`. -/
theorem cdf_rescaledMaxMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    cdf (rescaledMaxMeasure μ a n) x = (cdf μ (a * x)) ^ n := by
  rw [rescaledMaxMeasure_def, dite_eq_left hn]
  let hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 := cdf_map_sub_div_of_pos
    ((Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' hs y)) ha 0 x
  simp only [zero_add] at h1
  have hmeas_div : Measurable (fun z : ℝ ↦ (z - 0) / a) :=
    Measurable.div_const (measurable_id.sub measurable_const) a
  have hmap : ((Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' hs y)).map
      (fun z ↦ (z - 0) / a) =
      (Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ (Finset.univ.sup' hs y) / a) := by
    rw [Measure.map_map hmeas_div (measurable_sup'_fin hn)]
    congr 1 with y
    simp
  rw [hmap] at h1
  have hindep : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) μ
      (Measure.pi fun _ : Fin n ↦ μ) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmax := TauCeti.Probability.cdf_max_iid hindep hlaw (a * x)
  rw [Fintype.card_fin] at hmax
  exact h1.trans hmax

/-- Density of normalized block maxima: `f_n(x) = n a F(a x)^(n - 1) f(a x)`. -/
@[expose] noncomputable def rescaledMaxPDF (μ : Measure ℝ) (f : ℝ → ℝ)
    (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * a * (cdf μ (a * x)) ^ (n - 1) * f (a * x)

/-- Definitional unfolding of `rescaledMaxPDF`. -/
theorem rescaledMaxPDF_def (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :
    rescaledMaxPDF μ f a n x = (n : ℝ) * a * (cdf μ (a * x)) ^ (n - 1) * f (a * x) := rfl

/-- Pointwise evaluation of `rescaledMaxPDF`. -/
theorem rescaledMaxPDF_apply (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :
    rescaledMaxPDF μ f a n x = (n : ℝ) * a * (cdf μ (a * x)) ^ (n - 1) * f (a * x) := rfl

/-! ### 4. Stein Operators and Stein Equation Solution -/

/-- Canonical Stein operator `T_p φ(x) = ((p φ)'(x) / p(x)) 𝟙_{(c_P, +∞)}(x)`. -/
noncomputable def canonicalSteinOp (cP : WithBot ℝ) (p φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (leftEndpointSet cP).indicator (fun t ↦ deriv (fun u ↦ p u * φ u) t / p t) x

/-- Definitional unfolding of `canonicalSteinOp`. -/
theorem canonicalSteinOp_def (cP : WithBot ℝ) (p φ : ℝ → ℝ) :
    canonicalSteinOp cP p φ =
      (leftEndpointSet cP).indicator (fun t ↦ deriv (fun u ↦ p u * φ u) t / p t) := by
  rfl

@[simp]
theorem canonicalSteinOp_apply_of_mem (cP : WithBot ℝ) (p φ : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ leftEndpointSet cP) :
    canonicalSteinOp cP p φ x = deriv (fun u ↦ p u * φ u) x / p x := by
  exact indicator_of_mem hx _

@[simp]
theorem canonicalSteinOp_apply_of_notMem (cP : WithBot ℝ) (p φ : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ leftEndpointSet cP) :
    canonicalSteinOp cP p φ x = 0 := by
  exact indicator_of_notMem hx _

/-- Reparameterized Stein operator
`A_p φ(x) = ((P(x) / p(x)) φ'(x) + φ(x)) 𝟙_{(c_P, +∞)}(x)`. -/
noncomputable def reparamSteinOp (μP : Measure ℝ) (cP : WithBot ℝ)
    (p φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (leftEndpointSet cP).indicator (fun t ↦ (cdf μP t / p t) * deriv φ t + φ t) x

/-- Definitional unfolding of `reparamSteinOp`. -/
theorem reparamSteinOp_def (μP : Measure ℝ) (cP : WithBot ℝ) (p φ : ℝ → ℝ) :
    reparamSteinOp μP cP p φ =
      (leftEndpointSet cP).indicator (fun t ↦ (cdf μP t / p t) * deriv φ t + φ t) := by
  rfl

@[simp]
theorem reparamSteinOp_apply_of_mem (μP : Measure ℝ) (cP : WithBot ℝ) (p φ : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ leftEndpointSet cP) :
    reparamSteinOp μP cP p φ x = (cdf μP x / p x) * deriv φ x + φ x := by
  exact indicator_of_mem hx _

@[simp]
theorem reparamSteinOp_apply_of_notMem (μP : Measure ℝ) (cP : WithBot ℝ) (p φ : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ leftEndpointSet cP) :
    reparamSteinOp μP cP p φ x = 0 := by
  exact indicator_of_notMem hx _

/-- Solution `f_h` to the reparameterized Stein equation `A_p φ = h - P(h)`,
defined as `P(x)⁻¹ ∫_{(c_P, x]} (h(t) - P(h)) p(t) dt` on `(c_P, +∞)` and `0` elsewhere. -/
noncomputable def steinSolution (μP : Measure ℝ) (cP : WithBot ℝ)
    (p h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (leftEndpointSet cP).indicator
    (fun t ↦ (cdf μP t)⁻¹ * ∫ u in leftEndpointSet cP ∩ Iic t, (h u - ∫ y, h y ∂μP) * p u) x

/-- Definitional unfolding of `steinSolution`. -/
theorem steinSolution_def (μP : Measure ℝ) (cP : WithBot ℝ) (p h : ℝ → ℝ) :
    steinSolution μP cP p h =
      (leftEndpointSet cP).indicator
        (fun t ↦ (cdf μP t)⁻¹ *
          ∫ u in leftEndpointSet cP ∩ Iic t, (h u - ∫ y, h y ∂μP) * p u) := by
  rfl

@[simp]
theorem steinSolution_apply_of_mem (μP : Measure ℝ) (cP : WithBot ℝ) (p h : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ leftEndpointSet cP) :
    steinSolution μP cP p h x =
      (cdf μP x)⁻¹ * ∫ u in leftEndpointSet cP ∩ Iic x, (h u - ∫ y, h y ∂μP) * p u := by
  exact indicator_of_mem hx _

@[simp]
theorem steinSolution_apply_of_notMem (μP : Measure ℝ) (cP : WithBot ℝ) (p h : ℝ → ℝ)
    {x : ℝ} (hx : x ∉ leftEndpointSet cP) :
    steinSolution μP cP p h x = 0 := by
  exact indicator_of_notMem hx _

end PaperLib.MeasureTheory
