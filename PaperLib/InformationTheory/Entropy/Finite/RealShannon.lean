/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Topology.Algebra.Monoid
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Real-Valued Shannon Entropy, Simplex & PMF Bridges, Gibbs, Log-Sum, and Pinsker

Ergonomic `ℝ`-valued finite Shannon entropy on finite weight functions `α → ℝ`, on the canonical
probability simplex `Convexity.StdSimplex ℝ α`, and on `PMF α`, in both natural logarithms (nats)
and base-2 logarithms (bits), together with exact bridges to `InformationTheory.shannonEntropy`,
`InformationTheory.pmfShannonEntropy`, `InformationTheory.discreteKLDiv`, and Mathlib's
`InformationTheory.klDiv`.

## Main declarations

- `InformationTheory.finShannonEntropy`, `InformationTheory.finShannonEntropyBits`,
  `InformationTheory.simplexShannonEntropy`, `InformationTheory.simplexShannonEntropyBits`,
  `InformationTheory.pmfShannonEntropyBits`.
- `InformationTheory.finProbToPMF` and exact bridges to `InformationTheory.shannonEntropy`,
  `InformationTheory.pmfShannonEntropy`, `InformationTheory.shannonEntropyReal`,
  `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.discreteKLDiv`, and
  `InformationTheory.klDiv`.
- Nonnegativity, strict concavity on the probability simplex `{p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}`
  and on `Convexity.StdSimplex ℝ α`, continuity, permutation invariance, sharp support-cardinality
  and ambient-cardinality upper bounds with uniform equality characterizations (in nats and bits).
- `InformationTheory.finLogSum_le` (log-sum inequality),
  `InformationTheory.discreteKLDiv_eq_zero_iff_of_prob` (Gibbs equality characterization), and
  `InformationTheory.sq_sum_abs_sub_le_two_mul_discreteKLDiv` (finite Pinsker inequality).
- `InformationTheory.finMarginalFst`, `InformationTheory.finMarginalSnd`,
  `InformationTheory.finJointEntropy`, `InformationTheory.finJointEntropyBits`,
  `InformationTheory.finCondEntropy`, `InformationTheory.finCondEntropyBits`,
  `InformationTheory.finMutualInfo`, `InformationTheory.finMutualInfoBits`, together with the
  chain rule, subadditivity, conditioning reduces entropy, nonnegativity of mutual information
  with independence characterization, and bridges to `condEntropyReal` and `mutualInfo`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Convexity Filter Finset MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section CoreDefs

variable {α β : Type*}

/-- Natural-base `ℝ`-valued finite Shannon entropy
$H(p) = \sum_{x \in \alpha} (-p(x) \log p(x))$ (in nats, with $0 \log 0 = 0$). -/
def finShannonEntropy [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

/-- Definitional unfolding of `InformationTheory.finShannonEntropy`. -/
lemma finShannonEntropy_def [Fintype α] (p : α → ℝ) :
    finShannonEntropy p = ∑ x, Real.negMulLog (p x) := by
  rfl

/-- Equivalent negated-sum formula `finShannonEntropy p = -∑ x, p x * log (p x)`. -/
lemma finShannonEntropy_eq_neg_sum_mul_log [Fintype α] (p : α → ℝ) :
    finShannonEntropy p = -∑ x, p x * Real.log (p x) := by
  rw [finShannonEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

/-- Exact identification with `InformationTheory.finiteShannonEntropy`. -/
theorem finShannonEntropy_eq_finiteShannonEntropy [Fintype α] (p : α → ℝ) :
    finShannonEntropy p = finiteShannonEntropy p := by
  rw [finShannonEntropy_def, finiteShannonEntropy_eq_sum_negMulLog]

/-- Zero distribution has zero finite Shannon entropy. -/
@[simp, grind =] lemma finShannonEntropy_zero [Fintype α] :
    finShannonEntropy (0 : α → ℝ) = 0 := by
  simp [finShannonEntropy_def]

/-- Point-mass vector `Pi.single a 1` has zero finite Shannon entropy. -/
@[simp, grind =] lemma finShannonEntropy_pi_single [Fintype α] [DecidableEq α] (a : α) :
    finShannonEntropy (Pi.single a (1 : ℝ)) = 0 := by
  rw [finShannonEntropy_eq_finiteShannonEntropy, finiteShannonEntropy_pi_single]

/-- Base-2 `ℝ`-valued finite Shannon entropy $H_2(p) = H(p) / \log 2$ (in bits). -/
def finShannonEntropyBits [Fintype α] (p : α → ℝ) : ℝ :=
  finShannonEntropy p / Real.log 2

/-- Definitional unfolding of `InformationTheory.finShannonEntropyBits`. -/
lemma finShannonEntropyBits_def [Fintype α] (p : α → ℝ) :
    finShannonEntropyBits p = finShannonEntropy p / Real.log 2 := by
  rfl

/-- Sum formula for `finShannonEntropyBits` in terms of `Real.logb 2`. -/
lemma finShannonEntropyBits_eq_neg_sum_mul_logb [Fintype α] (p : α → ℝ) :
    finShannonEntropyBits p = -∑ x, p x * Real.logb 2 (p x) := by
  rw [finShannonEntropyBits_def, finShannonEntropy_eq_neg_sum_mul_log, neg_div,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_div_assoc, Real.log_div_log]

/-- Zero distribution has zero base-2 finite Shannon entropy. -/
@[simp, grind =] lemma finShannonEntropyBits_zero [Fintype α] :
    finShannonEntropyBits (0 : α → ℝ) = 0 := by
  simp [finShannonEntropyBits_def]

/-- Point-mass vector `Pi.single a 1` has zero base-2 finite Shannon entropy. -/
@[simp, grind =] lemma finShannonEntropyBits_pi_single [Fintype α] [DecidableEq α] (a : α) :
    finShannonEntropyBits (Pi.single a (1 : ℝ)) = 0 := by
  simp [finShannonEntropyBits_def]

/-- Natural-base Shannon entropy on the canonical probability simplex
`Convexity.StdSimplex ℝ α`. -/
def simplexShannonEntropy [Fintype α] (p : Convexity.StdSimplex ℝ α) : ℝ :=
  finShannonEntropy (fun x ↦ p.weights x)

/-- Definitional unfolding of `InformationTheory.simplexShannonEntropy`. -/
lemma simplexShannonEntropy_def [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropy p = finShannonEntropy (fun x ↦ p.weights x) := by
  rfl

/-- Base-2 Shannon entropy on the canonical probability simplex `Convexity.StdSimplex ℝ α`. -/
def simplexShannonEntropyBits [Fintype α] (p : Convexity.StdSimplex ℝ α) : ℝ :=
  finShannonEntropyBits (fun x ↦ p.weights x)

/-- Definitional unfolding of `InformationTheory.simplexShannonEntropyBits`. -/
lemma simplexShannonEntropyBits_def [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropyBits p = finShannonEntropyBits (fun x ↦ p.weights x) := by
  rfl

/-- Relationship between `simplexShannonEntropyBits` and `simplexShannonEntropy`. -/
lemma simplexShannonEntropyBits_eq_div [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropyBits p = simplexShannonEntropy p / Real.log 2 := by
  rfl

/-- Base-2 `ℝ`-valued Shannon entropy of a `PMF α` on a finite type `α`. -/
def pmfShannonEntropyBits [Fintype α] (p : PMF α) : ℝ :=
  pmfShannonEntropyReal p / Real.log 2

/-- Definitional unfolding of `InformationTheory.pmfShannonEntropyBits`. -/
lemma pmfShannonEntropyBits_def [Fintype α] (p : PMF α) :
    pmfShannonEntropyBits p = pmfShannonEntropyReal p / Real.log 2 := by
  rfl

/-- Point-mass `PMF.pure a` has zero base-2 Shannon entropy. -/
@[simp, grind =] lemma pmfShannonEntropyBits_pure [Fintype α] (a : α) :
    pmfShannonEntropyBits (PMF.pure a) = 0 := by
  simp [pmfShannonEntropyBits_def]

/-- Canonical conversion from a finite real probability vector `p : α → ℝ`
(`∀ x, 0 ≤ p x` and `∑ x, p x = 1`) to a `PMF α`. -/
def finProbToPMF [Fintype α] {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp0 x), hp1, ENNReal.ofReal_one]

/-- Evaluation of `finProbToPMF` at an element `x`. -/
@[simp, grind =] lemma finProbToPMF_apply [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : α) :
    finProbToPMF hp0 hp1 x = ENNReal.ofReal (p x) := by
  simp [finProbToPMF]

/-- Real-part evaluation of `finProbToPMF` recovers `p x`. -/
@[grind =] lemma toReal_finProbToPMF_apply [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : α) :
    (finProbToPMF hp0 hp1 x).toReal = p x := by
  rw [finProbToPMF_apply, ENNReal.toReal_ofReal (hp0 x)]

/-- `Measure.real` of a singleton under `(finProbToPMF hp0 hp1).toMeasure` equals `p x`. -/
@[simp, grind =] lemma toMeasure_real_singleton_finProbToPMF [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : α) :
    (finProbToPMF hp0 hp1).toMeasure.real {x} = p x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    toReal_finProbToPMF_apply]

/-- Coordinatewise upper bound `p x ≤ 1` for a finite real probability vector. -/
lemma finProb_le_one [Fintype α] {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : α) :
    p x ≤ 1 := by
  rw [← hp1]
  exact Finset.single_le_sum (fun y _ ↦ hp0 y) (Finset.mem_univ x)

/-- Singleton masses of a probability measure on a finite measurable space with measurable
singletons sum to `1`. -/
lemma sum_measureReal_singleton [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  have hsum : (∑ x : α, μ {x}) = μ Set.univ := by
    rw [MeasureTheory.sum_measure_singleton (s := (Finset.univ : Finset α)) (μ := μ)]
    simp
  have hfin : ∀ x ∈ (Finset.univ : Finset α), μ {x} ≠ ∞ := fun x _ ↦ measure_ne_top μ {x}
  calc ∑ x : α, μ.real {x}
      = (∑ x : α, μ {x}).toReal := by
          simp only [Measure.real]
          exact (ENNReal.toReal_sum hfin).symm
    _ = (μ Set.univ).toReal := by rw [hsum]
    _ = 1 := by simp

end CoreDefs

section Bridges

variable {α : Type*}

/-- Bridge between `finShannonEntropy` and `pmfShannonEntropyReal`. -/
theorem finShannonEntropy_toReal_pmf [Fintype α] (p : PMF α) :
    finShannonEntropy (fun x ↦ (p x).toReal) = pmfShannonEntropyReal p := by
  rw [finShannonEntropy_def, pmfShannonEntropyReal_def]

/-- Bridge between `finShannonEntropyBits` and `pmfShannonEntropyBits`. -/
theorem finShannonEntropyBits_toReal_pmf [Fintype α] (p : PMF α) :
    finShannonEntropyBits (fun x ↦ (p x).toReal) = pmfShannonEntropyBits p := by
  rw [finShannonEntropyBits_def, pmfShannonEntropyBits_def, finShannonEntropy_toReal_pmf]

/-- Bridge between `finShannonEntropy` and `ENNReal`-valued `pmfShannonEntropy`. -/
theorem ofReal_finShannonEntropy_toReal_pmf [Fintype α] (p : PMF α) :
    ENNReal.ofReal (finShannonEntropy (fun x ↦ (p x).toReal)) = pmfShannonEntropy p := by
  rw [finShannonEntropy_toReal_pmf, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

/-- Real part of `pmfShannonEntropy` equals `finShannonEntropy` of `(p ·).toReal`. -/
theorem toReal_pmfShannonEntropy_eq_finShannonEntropy [Fintype α] (p : PMF α) :
    (pmfShannonEntropy p).toReal = finShannonEntropy (fun x ↦ (p x).toReal) := by
  rw [toReal_pmfShannonEntropy, finShannonEntropy_toReal_pmf]

/-- Bridge between `finShannonEntropy` on a probability vector and `pmfShannonEntropyReal`. -/
theorem pmfShannonEntropyReal_finProbToPMF [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    pmfShannonEntropyReal (finProbToPMF hp0 hp1) = finShannonEntropy p := by
  rw [pmfShannonEntropyReal_def, finShannonEntropy_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_finProbToPMF_apply]

/-- Bridge between `finShannonEntropy` on a probability vector and `pmfShannonEntropy`. -/
theorem pmfShannonEntropy_finProbToPMF [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    pmfShannonEntropy (finProbToPMF hp0 hp1) = ENNReal.ofReal (finShannonEntropy p) := by
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfShannonEntropyReal_finProbToPMF]

/-- Bridge between `finShannonEntropyBits` on a probability vector and `pmfShannonEntropyBits`. -/
theorem pmfShannonEntropyBits_finProbToPMF [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    pmfShannonEntropyBits (finProbToPMF hp0 hp1) = finShannonEntropyBits p := by
  rw [pmfShannonEntropyBits_def, finShannonEntropyBits_def,
    pmfShannonEntropyReal_finProbToPMF]

/-- Bridge between `finShannonEntropy` and `shannonEntropyReal` of any measure on a finite type. -/
theorem finShannonEntropy_measureReal_eq_shannonEntropyReal [Fintype α] [MeasurableSpace α]
    (μ : Measure α) :
    finShannonEntropy (fun x ↦ μ.real {x}) = shannonEntropyReal μ := by
  rw [finShannonEntropy_def, shannonEntropyReal_def]

/-- Bridge between `finShannonEntropy` and `ENNReal`-valued `shannonEntropy` of a probability
measure on a finite type. -/
theorem ofReal_finShannonEntropy_measureReal_eq_shannonEntropy [Fintype α] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (finShannonEntropy (fun x ↦ μ.real {x})) = shannonEntropy μ := by
  rw [finShannonEntropy_measureReal_eq_shannonEntropyReal,
    shannonEntropy_eq_ofReal_shannonEntropyReal]

/-- Bridge between `shannonEntropy` of `(finProbToPMF hp0 hp1).toMeasure` and
`finShannonEntropy`. -/
theorem shannonEntropy_toMeasure_finProbToPMF [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    shannonEntropy (finProbToPMF hp0 hp1).toMeasure = ENNReal.ofReal (finShannonEntropy p) := by
  rw [shannonEntropy_toMeasure, pmfShannonEntropy_finProbToPMF]

/-- Exact bridge between Mathlib's `InformationTheory.klDiv` and `discreteKLDiv` for finite
probability measures under absolute continuity `∀ x, ν {x} = 0 → μ {x} = 0`. -/
theorem klDiv_eq_ofReal_discreteKLDiv [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hsupp : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x})) := by
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
    have hzero : ∀ x ∈ s, μ {x} = 0 := fun x hx ↦
      hsupp x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hνs)
    have hsub : s = ⋃ x ∈ s.toFinite.toFinset, ({x} : Set α) := by ext x; simp
    rw [hsub]
    exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun x hx ↦
      hzero x (by simpa using hx)
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, lintegral_fintype]
  have hterm : ∀ x : α,
      ENNReal.ofReal (klFun ((μ.rnDeriv ν x).toReal)) * ν {x} =
        ENNReal.ofReal (μ.real {x} * Real.log (μ.real {x} / ν.real {x}) +
          ν.real {x} - μ.real {x}) := by
    intro x
    by_cases hνx : ν {x} = 0
    · have hμx : μ {x} = 0 := hsupp x hνx
      simp [Measure.real, hνx, hμx]
    · have hν_ne_top : ν {x} ≠ ∞ := measure_ne_top ν {x}
      have hν_real_pos : 0 < ν.real {x} :=
        ENNReal.toReal_pos hνx hν_ne_top
      have hrn : μ.rnDeriv ν x = μ {x} / ν {x} := by
        have hset := Measure.setLIntegral_rnDeriv hμν {x}
        rw [lintegral_singleton, mul_comm] at hset
        exact (ENNReal.eq_div_iff hνx hν_ne_top).mpr hset
      have hrn_toReal : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
        rw [hrn, ENNReal.toReal_div]; rfl
      rw [hrn_toReal, ← ENNReal.ofReal_toReal hν_ne_top, ← ENNReal.ofReal_mul (klFun_nonneg
        (div_nonneg measureReal_nonneg hν_real_pos.le))]
      congr 1
      rw [klFun_apply]
      change (μ.real {x} / ν.real {x} * Real.log (μ.real {x} / ν.real {x}) + 1 -
        μ.real {x} / ν.real {x}) * ν.real {x} = _
      have hne : ν.real {x} ≠ 0 := hν_real_pos.ne'
      field_simp [hne]
  simp_rw [hterm]
  have hnn : ∀ x ∈ (Finset.univ : Finset α),
      0 ≤ μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x} := by
    intro x _
    by_cases hμx : μ.real {x} = 0
    · simp [hμx, measureReal_nonneg]
    · have hμ_pos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμx)
      have hνx_ne : ν {x} ≠ 0 := fun h0 ↦ by
        have := hsupp x h0
        exact hμx (by simp [Measure.real, this])
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hνx_ne (measure_ne_top ν {x})
      have hkl := klFun_nonneg (div_nonneg hμ_pos.le hν_pos.le)
      have hmul := mul_nonneg hkl hν_pos.le
      rw [klFun_apply] at hmul
      have hne : ν.real {x} ≠ 0 := hν_pos.ne'
      have heq : (μ.real {x} / ν.real {x} * Real.log (μ.real {x} / ν.real {x}) + 1 -
          μ.real {x} / ν.real {x}) * ν.real {x} =
          μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x} := by
        field_simp [hne]
      linarith
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hsumμ : ∑ x : α, μ.real {x} = 1 := sum_measureReal_singleton μ
  have hsumν : ∑ x : α, ν.real {x} = 1 := sum_measureReal_singleton ν
  rw [discreteKLDiv_eq_sum]
  calc ∑ x : α, (μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x})
      = (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
          (∑ x : α, ν.real {x}) - (∑ x : α, μ.real {x}) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
          rw [hsumμ, hsumν]; ring

/-- Real-part bridge between `klDiv` and `discreteKLDiv` for finite probability measures. -/
theorem toReal_klDiv_eq_discreteKLDiv [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hsupp : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    (klDiv μ ν).toReal = discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [klDiv_eq_ofReal_discreteKLDiv μ ν hsupp, ENNReal.toReal_ofReal]
  refine discreteKLDiv_nonneg (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (sum_measureReal_singleton μ) (sum_measureReal_singleton ν) fun x hx ↦ ?_
  have hν0 : ν {x} = 0 := by
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top ν {x})).ne' hx
  simp [Measure.real, hsupp x hν0]

/-- Bridge between Mathlib `klDiv` on induced `PMF` measures and `discreteKLDiv`. -/
theorem klDiv_toMeasure_finProbToPMF [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (hsupp : ∀ x : α, q x = 0 → p x = 0) :
    klDiv (finProbToPMF hp0 hp1).toMeasure (finProbToPMF hq0 hq1).toMeasure =
      ENNReal.ofReal (discreteKLDiv p q) := by
  have hsupp' : ∀ x : α,
      (finProbToPMF hq0 hq1).toMeasure {x} = 0 →
        (finProbToPMF hp0 hp1).toMeasure {x} = 0 := by
    intro x hx
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      finProbToPMF_apply] at hx ⊢
    have hqx : q x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hq0 x)
    rw [hsupp x hqx, ENNReal.ofReal_zero]
  rw [klDiv_eq_ofReal_discreteKLDiv _ _ hsupp']
  congr 1
  simp only [toMeasure_real_singleton_finProbToPMF]

end Bridges

section Properties

variable {α β : Type*}

/-- Finite Shannon entropy is nonnegative whenever `0 ≤ p x ≤ 1` for all `x`. -/
theorem finShannonEntropy_nonneg_of_Icc [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    0 ≤ finShannonEntropy p := by
  rw [finShannonEntropy_def]
  exact Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg (hp0 x) (hp1 x)

/-- Finite Shannon entropy is nonnegative for any finite probability distribution. -/
theorem finShannonEntropy_nonneg [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    0 ≤ finShannonEntropy p :=
  finShannonEntropy_nonneg_of_Icc hp0 (finProb_le_one hp0 hp1)

/-- Base-2 finite Shannon entropy is nonnegative for any finite probability distribution. -/
theorem finShannonEntropyBits_nonneg [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    0 ≤ finShannonEntropyBits p :=
  div_nonneg (finShannonEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Simplex Shannon entropy is nonnegative (in nats). -/
theorem simplexShannonEntropy_nonneg [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    0 ≤ simplexShannonEntropy p :=
  finShannonEntropy_nonneg (fun x ↦ p.weights_nonneg x) p.total_of_fintype

/-- Simplex Shannon entropy is nonnegative (in bits). -/
theorem simplexShannonEntropyBits_nonneg [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    0 ≤ simplexShannonEntropyBits p :=
  finShannonEntropyBits_nonneg (fun x ↦ p.weights_nonneg x) p.total_of_fintype

/-- Base-2 `PMF` Shannon entropy is nonnegative. -/
theorem pmfShannonEntropyBits_nonneg [Fintype α] (p : PMF α) :
    0 ≤ pmfShannonEntropyBits p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) (Real.log_pos (by norm_num)).le

/-- For a finite probability vector, `finShannonEntropy p = 0` iff `p = Pi.single a 1`. -/
theorem finShannonEntropy_eq_zero_iff [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropy p = 0 ↔ ∃ a : α, p = Pi.single a (1 : ℝ) := by
  rw [← pmfShannonEntropyReal_finProbToPMF hp0 hp1, pmfShannonEntropyReal_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun x ↦ ?_⟩
    have hx := congrArg (fun q : PMF α ↦ (q x).toReal) ha
    simp only [toReal_finProbToPMF_apply] at hx
    rw [hx, PMF.pure_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]
  · rintro ⟨a, rfl⟩
    refine ⟨a, PMF.ext fun x ↦ ?_⟩
    rw [finProbToPMF_apply, PMF.pure_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]

/-- For a finite probability vector, `finShannonEntropyBits p = 0` iff `p = Pi.single a 1`. -/
theorem finShannonEntropyBits_eq_zero_iff [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropyBits p = 0 ↔ ∃ a : α, p = Pi.single a (1 : ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [finShannonEntropyBits_def, div_eq_zero_iff, or_iff_left hlog2,
    finShannonEntropy_eq_zero_iff hp0 hp1]

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      rw [Finset.sum_insert hi]
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite Shannon entropy is continuous on `α → ℝ`. -/
theorem continuous_finShannonEntropy [Fintype α] :
    Continuous (finShannonEntropy (α := α)) := by
  unfold finShannonEntropy
  exact continuous_finset_sum_real _ fun x _ ↦
    Real.continuous_negMulLog.comp (continuous_apply x)

/-- Base-2 finite Shannon entropy is continuous on `α → ℝ`. -/
theorem continuous_finShannonEntropyBits [Fintype α] :
    Continuous (finShannonEntropyBits (α := α)) := by
  unfold finShannonEntropyBits
  exact continuous_finShannonEntropy.div_const _

/-- Simplex Shannon entropy is continuous on `Convexity.StdSimplex ℝ α`. -/
theorem continuous_simplexShannonEntropy [Fintype α] :
    Continuous (simplexShannonEntropy (α := α)) := by
  unfold simplexShannonEntropy finShannonEntropy
  exact continuous_finset_sum_real _ fun x _ ↦
    Real.continuous_negMulLog.comp (Convexity.StdSimplex.continuous_weights_apply ℝ x)

/-- Base-2 simplex Shannon entropy is continuous on `Convexity.StdSimplex ℝ α`. -/
theorem continuous_simplexShannonEntropyBits [Fintype α] :
    Continuous (simplexShannonEntropyBits (α := α)) := by
  have hfun : simplexShannonEntropyBits (α := α) =
      fun p ↦ simplexShannonEntropy p / Real.log 2 :=
    funext simplexShannonEntropyBits_eq_div
  rw [hfun]
  exact continuous_simplexShannonEntropy.div_const _

/-- Permutation / bijection invariance of `finShannonEntropy`. -/
theorem finShannonEntropy_comp_equiv [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    finShannonEntropy (p ∘ e) = finShannonEntropy p := by
  rw [finShannonEntropy_def, finShannonEntropy_def]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Permutation / bijection invariance of `finShannonEntropyBits`. -/
theorem finShannonEntropyBits_comp_equiv [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    finShannonEntropyBits (p ∘ e) = finShannonEntropyBits p := by
  rw [finShannonEntropyBits_def, finShannonEntropyBits_def, finShannonEntropy_comp_equiv]

private lemma convex_probSimplex [Fintype α] :
    Convex ℝ {p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1} := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- Strict concavity of `finShannonEntropy` on the finite probability simplex
`{p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}`. -/
theorem strictConcaveOn_finShannonEntropy_simplex [Fintype α] :
    StrictConcaveOn ℝ {p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
      (finShannonEntropy (α := α)) := by
  have hsub : {p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1} ⊆
      {p : α → ℝ | ∀ x, 0 ≤ p x} := fun _ hp ↦ hp.1
  have hsc : StrictConcaveOn ℝ {p : α → ℝ | ∀ x, 0 ≤ p x} (finShannonEntropy (α := α)) := by
    convert strictConcaveOn_finiteShannonEntropy (X := α) using 1
    funext p
    exact finShannonEntropy_eq_finiteShannonEntropy p
  exact hsc.subset hsub convex_probSimplex

/-- Strict concavity of `finShannonEntropyBits` on the finite probability simplex. -/
theorem strictConcaveOn_finShannonEntropyBits_simplex [Fintype α] :
    StrictConcaveOn ℝ {p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
      (finShannonEntropyBits (α := α)) := by
  have hsc := strictConcaveOn_finShannonEntropy_simplex (α := α)
  refine ⟨convex_probSimplex, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have h := hsc.2 hp hq hpq ha hb hab
  simp only [finShannonEntropyBits_def, smul_eq_mul]
  calc a * (finShannonEntropy p / Real.log 2) + b * (finShannonEntropy q / Real.log 2)
      = (a * finShannonEntropy p + b * finShannonEntropy q) / Real.log 2 := by ring
    _ < finShannonEntropy (a • p + b • q) / Real.log 2 :=
        div_lt_div_of_pos_right h (Real.log_pos (by norm_num))

/-- Strict concavity of `simplexShannonEntropy` under `Convexity.convexCombPair` on
`Convexity.StdSimplex ℝ α`. -/
theorem simplexShannonEntropy_strictConcave [Fintype α]
    {p q : Convexity.StdSimplex ℝ α} (hpq : p ≠ q) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * simplexShannonEntropy p + b * simplexShannonEntropy q <
      simplexShannonEntropy (Convexity.convexCombPair a b ha.le hb.le hab p q) := by
  have hne : (fun x ↦ p.weights x) ≠ (fun x ↦ q.weights x) := fun h ↦
    hpq (Convexity.StdSimplex.weights_inj.mp (Finsupp.ext (congrFun h)))
  have hsc := strictConcaveOn_finShannonEntropy_simplex.2
    ⟨fun x ↦ p.weights_nonneg x, p.total_of_fintype⟩
    ⟨fun x ↦ q.weights_nonneg x, q.total_of_fintype⟩ hne ha hb hab
  have hcomb : (fun x ↦ (Convexity.convexCombPair a b ha.le hb.le hab p q).weights x) =
      a • (fun x ↦ p.weights x) + b • (fun x ↦ q.weights x) := by
    funext x
    rw [Convexity.StdSimplex.weights_convexCombPair]
    simp [smul_eq_mul]
  simpa only [simplexShannonEntropy_def, hcomb, smul_eq_mul] using hsc

/-- Support-set upper bound: if `p` is a finite probability vector vanishing outside
`S : Finset α`, then `finShannonEntropy p ≤ Real.log S.card`. -/
theorem finShannonEntropy_le_log_card_of_support [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {S : Finset α} (hS : ∀ x ∉ S, p x = 0) :
    finShannonEntropy p ≤ Real.log (S.card : ℝ) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ x : α, p x = 0 := Finset.sum_eq_zero fun x _ ↦ hS x (by simp [hempty])
    linarith
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  let u : α → ℝ := fun x ↦ if x ∈ S then (S.card : ℝ)⁻¹ else 0
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ by
    dsimp only [u]; split_ifs
    · exact inv_nonneg.mpr hcard_pos.le
    · exact le_rfl
  have hu1 : ∑ x : α, u x = 1 := by
    simp [u, Finset.sum_ite_mem, hcard_pos.ne']
  have hsupp : ∀ x, u x = 0 → p x = 0 := fun x hx ↦ by
    dsimp only [u] at hx
    by_cases hxS : x ∈ S
    · simp [hxS, hcard_pos.ne'] at hx
    · exact hS x hxS
  have hkl : 0 ≤ discreteKLDiv p u :=
    discreteKLDiv_nonneg hp0 hu0 hp1 hu1 hsupp
  have hkl_eq : discreteKLDiv p u = Real.log (S.card : ℝ) - finShannonEntropy p := by
    rw [discreteKLDiv_eq_sum, finShannonEntropy_eq_neg_sum_mul_log]
    have hsum_eq : ∑ x : α, p x * Real.log (p x / u x) =
        ∑ x ∈ S, p x * Real.log (p x / (S.card : ℝ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
      · intro x _ hxS; simp [hS x hxS]
    have hsum_ent : ∑ x : α, p x * Real.log (p x) = ∑ x ∈ S, p x * Real.log (p x) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · intro x _ hxS; simp [hS x hxS]
    have hsum_pS : ∑ x ∈ S, p x = 1 := by
      rw [← hp1]
      exact Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ hS x hxS
    rw [hsum_eq, hsum_ent]
    have hterm : ∀ x ∈ S, p x * Real.log (p x / (S.card : ℝ)⁻¹) =
        p x * Real.log (p x) + p x * Real.log (S.card : ℝ) := by
      intro x _
      by_cases hpx : p x = 0
      · simp [hpx]
      · rw [div_inv_eq_mul, Real.log_mul hpx hcard_pos.ne']
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pS, one_mul]
    ring
  linarith

/-- Sharp support-cardinality upper bound (in nats):
`finShannonEntropy p ≤ Real.log |{x | p x ≠ 0}|`. -/
theorem finShannonEntropy_le_log_card_support [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropy p ≤ Real.log ((Finset.univ.filter (fun x ↦ p x ≠ 0)).card : ℝ) :=
  finShannonEntropy_le_log_card_of_support hp0 hp1 fun x hx ↦ by
    simpa [Finset.mem_filter] using hx

/-- Sharp ambient-cardinality upper bound (in nats):
`finShannonEntropy p ≤ Real.log (Fintype.card α)`. -/
theorem finShannonEntropy_le_log_card [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  simpa using finShannonEntropy_le_log_card_of_support hp0 hp1 (S := Finset.univ) fun x hx ↦
    False.elim (hx (Finset.mem_univ x))

/-- Uniform-distribution equality characterization for `finShannonEntropy p = Real.log |α|`. -/
theorem finShannonEntropy_eq_log_card_iff [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropy p = Real.log (Fintype.card α : ℝ) ↔
      ∀ x : α, p x = (Fintype.card α : ℝ)⁻¹ := by
  have hnonempty : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : ∑ x : α, p x = 0 := by simp
    linarith
  rw [← pmfShannonEntropyReal_finProbToPMF hp0 hp1, pmfShannonEntropyReal_eq_log_card_iff]
  constructor
  · intro h x
    have hx := congrArg (fun q : PMF α ↦ (q x).toReal) h
    simp only [toReal_finProbToPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at hx
    exact hx
  · intro h
    ext x
    rw [finProbToPMF_apply, h x, PMF.uniformFintype_apply]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- Base-2 sharp support-cardinality upper bound. -/
theorem finShannonEntropyBits_le_logb_card_support [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropyBits p ≤
      Real.logb 2 ((Finset.univ.filter (fun x ↦ p x ≠ 0)).card : ℝ) := by
  rw [finShannonEntropyBits_def, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right (finShannonEntropy_le_log_card_support hp0 hp1)
    (Real.log_pos (by norm_num)).le

/-- Base-2 sharp ambient-cardinality upper bound:
`finShannonEntropyBits p ≤ Real.logb 2 (Fintype.card α)`. -/
theorem finShannonEntropyBits_le_logb_card [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropyBits p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  rw [finShannonEntropyBits_def, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right (finShannonEntropy_le_log_card hp0 hp1)
    (Real.log_pos (by norm_num)).le

/-- Uniform-distribution equality characterization in bits:
`finShannonEntropyBits p = Real.logb 2 |α| ↔ ∀ x, p x = |α|⁻¹`. -/
theorem finShannonEntropyBits_eq_logb_card_iff [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    finShannonEntropyBits p = Real.logb 2 (Fintype.card α : ℝ) ↔
      ∀ x : α, p x = (Fintype.card α : ℝ)⁻¹ := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [finShannonEntropyBits_def, ← Real.log_div_log, div_left_inj₀ hlog2,
    finShannonEntropy_eq_log_card_iff hp0 hp1]

/-- Sharp ambient-cardinality upper bound for `simplexShannonEntropy` (in nats). -/
theorem simplexShannonEntropy_le_log_card [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropy p ≤ Real.log (Fintype.card α : ℝ) :=
  finShannonEntropy_le_log_card (fun x ↦ p.weights_nonneg x) p.total_of_fintype

/-- Equality characterization for `simplexShannonEntropy p = Real.log |α|` via
`Convexity.StdSimplex.barycenter`. -/
theorem simplexShannonEntropy_eq_log_card_iff [Fintype α] [Nonempty α]
    (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropy p = Real.log (Fintype.card α : ℝ) ↔
      p = Convexity.StdSimplex.barycenter := by
  rw [simplexShannonEntropy_def,
    finShannonEntropy_eq_log_card_iff (fun x ↦ p.weights_nonneg x) p.total_of_fintype]
  constructor
  · intro h
    apply Convexity.StdSimplex.weights_inj.mp
    ext x
    exact (h x).trans (Convexity.StdSimplex.weights_barycenter_apply (K := ℝ) x).symm
  · rintro rfl x
    exact Convexity.StdSimplex.weights_barycenter_apply (K := ℝ) x

/-- Sharp ambient-cardinality upper bound for `simplexShannonEntropyBits` (in bits). -/
theorem simplexShannonEntropyBits_le_logb_card [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    simplexShannonEntropyBits p ≤ Real.logb 2 (Fintype.card α : ℝ) :=
  finShannonEntropyBits_le_logb_card (fun x ↦ p.weights_nonneg x) p.total_of_fintype

/-- Sharp ambient-cardinality upper bound for `pmfShannonEntropyBits` (in bits). -/
theorem pmfShannonEntropyBits_le_logb_card [Fintype α] (p : PMF α) :
    pmfShannonEntropyBits p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  rw [← finShannonEntropyBits_toReal_pmf]
  exact finShannonEntropyBits_le_logb_card (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one p)

/-- Entropy of the uniform distribution `fun _ ↦ |α|⁻¹` equals `Real.log |α|`. -/
theorem finShannonEntropy_uniform [Fintype α] [Nonempty α] :
    finShannonEntropy (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) = Real.log (Fintype.card α : ℝ) := by
  have hunif0 : ∀ _ : α, (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ :=
    fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hunif1 : ∑ _ : α, (Fintype.card α : ℝ)⁻¹ = 1 := by
    simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  exact (finShannonEntropy_eq_log_card_iff hunif0 hunif1).2 fun _ ↦ rfl

/-- Base-2 entropy of the uniform distribution `fun _ ↦ |α|⁻¹` equals `Real.logb 2 |α|`. -/
theorem finShannonEntropyBits_uniform [Fintype α] [Nonempty α] :
    finShannonEntropyBits (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) =
      Real.logb 2 (Fintype.card α : ℝ) := by
  rw [finShannonEntropyBits_def, finShannonEntropy_uniform, Real.log_div_log]

end Properties

section GibbsLogSumPinsker

variable {α : Type*}

/-- Gibbs' equality characterization for finite probability vectors:
`discreteKLDiv p q = 0 ↔ p = q`. -/
theorem discreteKLDiv_eq_zero_iff_of_prob [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hsupp : ∀ x : α, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  let _m : MeasurableSpace α := ⊤
  have _ms : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hbridge := klDiv_toMeasure_finProbToPMF hp0 hp1 hq0 hq1 hsupp
  constructor
  · intro h0
    have hkl0 :
        klDiv (finProbToPMF hp0 hp1).toMeasure (finProbToPMF hq0 hq1).toMeasure = 0 := by
      rw [hbridge, h0, ENNReal.ofReal_zero]
    have hmeq : (finProbToPMF hp0 hp1).toMeasure = (finProbToPMF hq0 hq1).toMeasure :=
      (klDiv_eq_zero_iff).1 hkl0
    funext x
    have hx := congrArg (fun μ : Measure α ↦ μ.real {x}) hmeq
    simpa only [toMeasure_real_singleton_finProbToPMF] using hx
  · rintro rfl
    exact discreteKLDiv_self p

/-- The log-sum inequality for nonnegative real weights on a finite index set `α`:
`(∑ x, a x) * log ((∑ x, a x) / (∑ x, b x)) ≤ ∑ x, a x * log (a x / b x)`. -/
theorem finLogSum_le [Fintype α] {a b : α → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hsupp : ∀ x, b x = 0 → a x = 0) :
    (∑ x, a x) * Real.log ((∑ x, a x) / (∑ x, b x)) ≤ ∑ x, a x * Real.log (a x / b x) := by
  set A : ℝ := ∑ x, a x
  set B : ℝ := ∑ x, b x
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ ha x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ hb x
  by_cases hA0 : A = 0
  · have ha0 : ∀ x, a x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ ha y)).1 hA0 x (Finset.mem_univ x)
    simp [hA0, ha0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hB_pos : 0 < B := by
      by_contra hB_le
      have hB0 : B = 0 := le_antisymm (not_lt.mp hB_le) hB_nn
      have hb0 : ∀ x, b x = 0 := fun x ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hb y)).1 hB0 x (Finset.mem_univ x)
      have ha0 : ∀ x, a x = 0 := fun x ↦ hsupp x (hb0 x)
      have hA_zero : A = 0 := Finset.sum_eq_zero fun x _ ↦ ha0 x
      exact hA0 hA_zero
    let p : α → ℝ := fun x ↦ a x / A
    let q : α → ℝ := fun x ↦ b x / B
    have hp0 : ∀ x, 0 ≤ p x := fun x ↦ div_nonneg (ha x) hA_pos.le
    have hq0 : ∀ x, 0 ≤ q x := fun x ↦ div_nonneg (hb x) hB_pos.le
    have hp1 : ∑ x, p x = 1 := by
      simp only [p, ← Finset.sum_div]; exact div_self hA_pos.ne'
    have hq1 : ∑ x, q x = 1 := by
      simp only [q, ← Finset.sum_div]; exact div_self hB_pos.ne'
    have hsupp' : ∀ x, q x = 0 → p x = 0 := fun x hqx ↦ by
      have hbx : b x = 0 := (div_eq_zero_iff.1 hqx).resolve_right hB_pos.ne'
      simp [p, hsupp x hbx]
    have hkl : 0 ≤ discreteKLDiv p q := discreteKLDiv_nonneg hp0 hq0 hp1 hq1 hsupp'
    rw [discreteKLDiv_eq_sum] at hkl
    have hmul : 0 ≤ A * ∑ x, p x * Real.log (p x / q x) := mul_nonneg hA_pos.le hkl
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ x : α,
        A * (p x * Real.log (p x / q x)) =
          a x * Real.log (a x / b x) - a x * Real.log (A / B) := by
      intro x
      by_cases hax : a x = 0
      · simp [p, hax]
      · have hbx : b x ≠ 0 := mt (hsupp x) hax
        have hratio : p x / q x = (a x / b x) / (A / B) := by
          dsimp only [p, q]
          field_simp [hA_pos.ne', hB_pos.ne', hbx]
        have hmul_a : A * p x = a x := mul_div_cancel₀ (a x) hA_pos.ne'
        rw [← mul_assoc, hmul_a, hratio,
          Real.log_div (div_ne_zero hax hbx) (div_ne_zero hA_pos.ne' hB_pos.ne')]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hmul
    linarith

/-- Finite Pinsker inequality for `discreteKLDiv` on finite probability vectors:
`(∑ x, |p x - q x|) ^ 2 ≤ 2 * discreteKLDiv p q`. -/
theorem sq_sum_abs_sub_le_two_mul_discreteKLDiv [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hsupp : ∀ x : α, q x = 0 → p x = 0) :
    (∑ x, |p x - q x|) ^ 2 ≤ 2 * discreteKLDiv p q := by
  classical
  let _m : MeasurableSpace α := ⊤
  have _ms : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let S : Finset α := Finset.univ.filter fun x ↦ q x ≤ p x
  have hS_l1 : ∑ x, |p x - q x| = 2 * ((∑ x ∈ S, p x) - (∑ x ∈ S, q x)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ q x ≤ p x) (fun x ↦ |p x - q x|)).symm
    have h1 : ∑ x ∈ S, |p x - q x| = (∑ x ∈ S, p x) - (∑ x ∈ S, q x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hle : q x ≤ p x := (Finset.mem_filter.1 hx).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ q x ≤ p x), |p x - q x| =
        (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ q x ≤ p x), q x) -
          (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ q x ≤ p x), p x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : p x < q x := not_le.1 (Finset.mem_filter.1 hx).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hp_compl : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ q x ≤ p x), p x) =
        1 - ∑ x ∈ S, p x := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ q x ≤ p x) p
      linarith
    have hq_compl : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ q x ≤ p x), q x) =
        1 - ∑ x ∈ S, q x := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ q x ≤ p x) q
      linarith
    rw [hsplit, h1, h2, hp_compl, hq_compl]
    ring
  set μ : Measure α := (finProbToPMF hp0 hp1).toMeasure
  set ν : Measure α := (finProbToPMF hq0 hq1).toMeasure
  have hμS : μ.real (S : Set α) = ∑ x ∈ S, p x := by
    rw [Measure.real, ← MeasureTheory.sum_measure_singleton (s := S) (μ := μ),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]
    refine Finset.sum_congr rfl fun x _ ↦ toMeasure_real_singleton_finProbToPMF hp0 hp1 x
  have hνS : ν.real (S : Set α) = ∑ x ∈ S, q x := by
    rw [Measure.real, ← MeasureTheory.sum_measure_singleton (s := S) (μ := ν),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν {x})]
    refine Finset.sum_congr rfl fun x _ ↦ toMeasure_real_singleton_finProbToPMF hq0 hq1 x
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) (s := (S : Set α))
    (MeasurableSpace.measurableSet_top)
  rw [klDiv_toMeasure_finProbToPMF hp0 hp1 hq0 hq1 hsupp, hμS, hνS] at hpinsker
  have hnn : 0 ≤ discreteKLDiv p q := discreteKLDiv_nonneg hp0 hq0 hp1 hq1 hsupp
  have hle : 2 * ((∑ x ∈ S, p x) - ∑ x ∈ S, q x) ^ 2 ≤ discreteKLDiv p q := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpinsker
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hnn] at h1
    exact h1
  rw [hS_l1]
  linarith

end GibbsLogSumPinsker

section JointCondMutual

variable {α β : Type*}

/-- First marginal $p_X(x) = \sum_y p(x, y)$ of a joint weight function `p : α × β → ℝ`. -/
def finMarginalFst [Fintype β] (p : α × β → ℝ) (x : α) : ℝ :=
  ∑ y, p (x, y)

/-- Evaluation of `finMarginalFst`. -/
@[simp, grind =] lemma finMarginalFst_apply [Fintype β] (p : α × β → ℝ) (x : α) :
    finMarginalFst p x = ∑ y, p (x, y) := by
  rfl

/-- Second marginal $p_Y(y) = \sum_x p(x, y)$ of a joint weight function `p : α × β → ℝ`. -/
def finMarginalSnd [Fintype α] (p : α × β → ℝ) (y : β) : ℝ :=
  ∑ x, p (x, y)

/-- Evaluation of `finMarginalSnd`. -/
@[simp, grind =] lemma finMarginalSnd_apply [Fintype α] (p : α × β → ℝ) (y : β) :
    finMarginalSnd p y = ∑ x, p (x, y) := by
  rfl

/-- First marginal of a nonnegative joint distribution is nonnegative. -/
lemma finMarginalFst_nonneg [Fintype β] {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (x : α) :
    0 ≤ finMarginalFst p x :=
  Finset.sum_nonneg fun y _ ↦ hp0 (x, y)

/-- First marginal of a normalized joint distribution sums to `1`. -/
lemma sum_finMarginalFst [Fintype α] [Fintype β] {p : α × β → ℝ} (hp1 : ∑ z, p z = 1) :
    ∑ x, finMarginalFst p x = 1 := by
  simpa [finMarginalFst_apply, Fintype.sum_prod_type] using hp1

/-- Second marginal of a nonnegative joint distribution is nonnegative. -/
lemma finMarginalSnd_nonneg [Fintype α] {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (y : β) :
    0 ≤ finMarginalSnd p y :=
  Finset.sum_nonneg fun x _ ↦ hp0 (x, y)

/-- Second marginal of a normalized joint distribution sums to `1`. -/
lemma sum_finMarginalSnd [Fintype α] [Fintype β] {p : α × β → ℝ} (hp1 : ∑ z, p z = 1) :
    ∑ y, finMarginalSnd p y = 1 := by
  simpa [finMarginalSnd_apply, Fintype.sum_prod_type_right] using hp1

/-- First marginal of a swapped joint distribution is the second marginal. -/
@[simp, grind =] lemma finMarginalFst_comp_swap [Fintype α] (p : α × β → ℝ) :
    finMarginalFst (p ∘ Prod.swap) = finMarginalSnd p := by
  rfl

/-- Second marginal of a swapped joint distribution is the first marginal. -/
@[simp, grind =] lemma finMarginalSnd_comp_swap [Fintype β] (p : α × β → ℝ) :
    finMarginalSnd (p ∘ Prod.swap) = finMarginalFst p := by
  rfl

/-- Natural-base finite joint Shannon entropy $H(X, Y)$ of `p : α × β → ℝ`. -/
def finJointEntropy [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  finShannonEntropy p

/-- Definitional unfolding of `InformationTheory.finJointEntropy`. -/
lemma finJointEntropy_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finJointEntropy p = finShannonEntropy p := by
  rfl

/-- Base-2 finite joint Shannon entropy $H_2(X, Y) = H(X, Y) / \log 2$. -/
def finJointEntropyBits [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  finJointEntropy p / Real.log 2

/-- Definitional unfolding of `InformationTheory.finJointEntropyBits`. -/
lemma finJointEntropyBits_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finJointEntropyBits p = finJointEntropy p / Real.log 2 := by
  rfl

/-- Symmetry of finite joint entropy under coordinate swap. -/
theorem finJointEntropy_comp_swap [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finJointEntropy (p ∘ Prod.swap) = finJointEntropy p :=
  finShannonEntropy_comp_equiv (Equiv.prodComm β α) p

/-- Natural-base finite conditional Shannon entropy
$H(X \mid Y) = \sum_{y} \sum_{x} p(x, y) \log(p_Y(y) / p(x, y))$. -/
def finCondEntropy [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  ∑ y : β, ∑ x : α, p (x, y) * Real.log (finMarginalSnd p y / p (x, y))

/-- Definitional unfolding of `InformationTheory.finCondEntropy`. -/
lemma finCondEntropy_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finCondEntropy p = ∑ y : β, ∑ x : α, p (x, y) * Real.log (finMarginalSnd p y / p (x, y)) := by
  rfl

/-- Base-2 finite conditional Shannon entropy $H_2(X \mid Y) = H(X \mid Y) / \log 2$. -/
def finCondEntropyBits [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  finCondEntropy p / Real.log 2

/-- Definitional unfolding of `InformationTheory.finCondEntropyBits`. -/
lemma finCondEntropyBits_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finCondEntropyBits p = finCondEntropy p / Real.log 2 := by
  rfl

/-- Natural-base finite mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$. -/
def finMutualInfo [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  finShannonEntropy (finMarginalFst p) + finShannonEntropy (finMarginalSnd p) - finJointEntropy p

/-- Definitional unfolding of `InformationTheory.finMutualInfo`. -/
lemma finMutualInfo_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finMutualInfo p =
      finShannonEntropy (finMarginalFst p) + finShannonEntropy (finMarginalSnd p) -
        finJointEntropy p := by
  rfl

/-- Base-2 finite mutual information $I_2(X; Y) = I(X; Y) / \log 2$. -/
def finMutualInfoBits [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  finMutualInfo p / Real.log 2

/-- Definitional unfolding of `InformationTheory.finMutualInfoBits`. -/
lemma finMutualInfoBits_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finMutualInfoBits p = finMutualInfo p / Real.log 2 := by
  rfl

/-- Symmetry of finite mutual information under coordinate swap. -/
theorem finMutualInfo_comp_swap [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finMutualInfo (p ∘ Prod.swap) = finMutualInfo p := by
  rw [finMutualInfo_def, finMutualInfo_def, finMarginalFst_comp_swap, finMarginalSnd_comp_swap,
    finJointEntropy_comp_swap]
  ring

/-- Symmetry of base-2 finite mutual information under coordinate swap. -/
theorem finMutualInfoBits_comp_swap [Fintype α] [Fintype β] (p : α × β → ℝ) :
    finMutualInfoBits (p ∘ Prod.swap) = finMutualInfoBits p := by
  rw [finMutualInfoBits_def, finMutualInfoBits_def, finMutualInfo_comp_swap]

/-- Chain rule for finite Shannon entropy: $H(X, Y) = H(Y) + H(X \mid Y)$ for any nonnegative
joint weight function `p : α × β → ℝ`. -/
theorem finJointEntropy_eq_add_finCondEntropy [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finJointEntropy p = finShannonEntropy (finMarginalSnd p) + finCondEntropy p := by
  rw [finJointEntropy_def, finShannonEntropy_eq_neg_sum_mul_log,
    finShannonEntropy_eq_neg_sum_mul_log, finCondEntropy_def, Fintype.sum_prod_type_right]
  have hinner : ∀ y : β,
      ∑ x : α, p (x, y) * Real.log (finMarginalSnd p y / p (x, y)) =
        finMarginalSnd p y * Real.log (finMarginalSnd p y) -
          ∑ x : α, p (x, y) * Real.log (p (x, y)) := by
    intro y
    have hterm : ∀ x : α,
        p (x, y) * Real.log (finMarginalSnd p y / p (x, y)) =
          p (x, y) * Real.log (finMarginalSnd p y) - p (x, y) * Real.log (p (x, y)) := by
      intro x
      by_cases hxy : p (x, y) = 0
      · simp [hxy]
      · have hpos : 0 < p (x, y) := lt_of_le_of_ne (hp0 (x, y)) (Ne.symm hxy)
        have hmpos : 0 < finMarginalSnd p y :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ ↦ hp0 (x', y)) (Finset.mem_univ x))
        rw [Real.log_div hmpos.ne' hxy]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  simp_rw [hinner, Finset.sum_sub_distrib]
  ring

/-- Base-2 chain rule: $H_2(X, Y) = H_2(Y) + H_2(X \mid Y)$. -/
theorem finJointEntropyBits_eq_add_finCondEntropyBits [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finJointEntropyBits p = finShannonEntropyBits (finMarginalSnd p) + finCondEntropyBits p := by
  rw [finJointEntropyBits_def, finShannonEntropyBits_def, finCondEntropyBits_def,
    finJointEntropy_eq_add_finCondEntropy hp0, add_div]

/-- Conditional-entropy expectation formula:
$H(X \mid Y) = \sum_{y} p_Y(y) H(p(\cdot, y) / p_Y(y))$. -/
theorem finCondEntropy_eq_sum_finShannonEntropy [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finCondEntropy p =
      ∑ y : β, finMarginalSnd p y * finShannonEntropy (fun x ↦ p (x, y) / finMarginalSnd p y) := by
  rw [finCondEntropy_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [finShannonEntropy_eq_neg_sum_mul_log, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : p (x, y) = 0
  · simp [hxy]
  · have hpos : 0 < p (x, y) := lt_of_le_of_ne (hp0 (x, y)) (Ne.symm hxy)
    have hmpos : 0 < finMarginalSnd p y :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ ↦ hp0 (x', y)) (Finset.mem_univ x))
    rw [← inv_div, Real.log_inv]
    field_simp [hmpos.ne']

/-- Conditional entropy is nonnegative for any nonnegative joint weight function. -/
theorem finCondEntropy_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    0 ≤ finCondEntropy p := by
  rw [finCondEntropy_def]
  refine Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hxy : p (x, y) = 0
  · simp [hxy]
  · have hpos : 0 < p (x, y) := lt_of_le_of_ne (hp0 (x, y)) (Ne.symm hxy)
    have hle : p (x, y) ≤ finMarginalSnd p y :=
      Finset.single_le_sum (fun x' _ ↦ hp0 (x', y)) (Finset.mem_univ x)
    exact mul_nonneg hpos.le (Real.log_nonneg ((one_le_div hpos).mpr hle))

/-- Base-2 conditional entropy is nonnegative. -/
theorem finCondEntropyBits_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    0 ≤ finCondEntropyBits p :=
  div_nonneg (finCondEntropy_nonneg hp0) (Real.log_pos (by norm_num)).le

/-- Mutual information as entropy drop: $I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem finMutualInfo_eq_sub_finCondEntropy [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finMutualInfo p = finShannonEntropy (finMarginalFst p) - finCondEntropy p := by
  rw [finMutualInfo_def, finJointEntropy_eq_add_finCondEntropy hp0]
  ring

/-- Base-2 mutual information as entropy drop: $I_2(X; Y) = H_2(X) - H_2(X \mid Y)$. -/
theorem finMutualInfoBits_eq_sub_finCondEntropyBits [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finMutualInfoBits p = finShannonEntropyBits (finMarginalFst p) - finCondEntropyBits p := by
  rw [finMutualInfoBits_def, finShannonEntropyBits_def, finCondEntropyBits_def,
    finMutualInfo_eq_sub_finCondEntropy hp0, sub_div]

/-- KL-divergence representation of finite mutual information:
$I(X; Y) = D(p \Vert p_X \otimes p_Y)$. -/
theorem finMutualInfo_eq_discreteKLDiv_prod [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) :
    finMutualInfo p = discreteKLDiv p (fun z ↦ finMarginalFst p z.1 * finMarginalSnd p z.2) := by
  rw [discreteKLDiv_eq_sum, finMutualInfo_def, finJointEntropy_def,
    finShannonEntropy_eq_neg_sum_mul_log, finShannonEntropy_eq_neg_sum_mul_log,
    finShannonEntropy_eq_neg_sum_mul_log]
  have hterm : ∀ z : α × β,
      p z * Real.log (p z / (finMarginalFst p z.1 * finMarginalSnd p z.2)) =
        p z * Real.log (p z) - p z * Real.log (finMarginalFst p z.1) -
          p z * Real.log (finMarginalSnd p z.2) := by
    rintro ⟨x, y⟩
    by_cases hxy : p (x, y) = 0
    · simp [hxy]
    · have hpos : 0 < p (x, y) := lt_of_le_of_ne (hp0 (x, y)) (Ne.symm hxy)
      have hxpos : 0 < finMarginalFst p x :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ ↦ hp0 (x, y')) (Finset.mem_univ y))
      have hypos : 0 < finMarginalSnd p y :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ ↦ hp0 (x', y)) (Finset.mem_univ x))
      rw [Real.log_div hxy (mul_pos hxpos hypos).ne', Real.log_mul hxpos.ne' hypos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfst : ∑ z : α × β, p z * Real.log (finMarginalFst p z.1) =
      ∑ x : α, finMarginalFst p x * Real.log (finMarginalFst p x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, finMarginalFst_apply]
  have hsnd : ∑ z : α × β, p z * Real.log (finMarginalSnd p z.2) =
      ∑ y : β, finMarginalSnd p y * Real.log (finMarginalSnd p y) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, finMarginalSnd_apply]
  rw [hfst, hsnd]
  ring

/-- Nonnegativity of finite mutual information for finite joint probability distributions. -/
theorem finMutualInfo_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    0 ≤ finMutualInfo p := by
  rw [finMutualInfo_eq_discreteKLDiv_prod hp0]
  have hfst0 := finMarginalFst_nonneg hp0
  have hfst1 := sum_finMarginalFst hp1
  have hsnd0 := finMarginalSnd_nonneg hp0
  have hsnd1 := sum_finMarginalSnd hp1
  refine discreteKLDiv_nonneg hp0 (fun z ↦ mul_nonneg (hfst0 z.1) (hsnd0 z.2)) hp1 ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsnd1, mul_one, hfst1]
  · rintro ⟨x, y⟩ h0
    rcases mul_eq_zero.1 h0 with hx | hy
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ hp0 (x, y'))).1 hx y (Finset.mem_univ y)
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ hp0 (x', y))).1 hy x (Finset.mem_univ x)

/-- Base-2 finite mutual information is nonnegative. -/
theorem finMutualInfoBits_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    0 ≤ finMutualInfoBits p :=
  div_nonneg (finMutualInfo_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Finite mutual information vanishes iff `p` is the product of its marginals. -/
theorem finMutualInfo_eq_zero_iff [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    finMutualInfo p = 0 ↔ ∀ x y, p (x, y) = finMarginalFst p x * finMarginalSnd p y := by
  rw [finMutualInfo_eq_discreteKLDiv_prod hp0]
  have hfst0 := finMarginalFst_nonneg hp0
  have hfst1 := sum_finMarginalFst hp1
  have hsnd0 := finMarginalSnd_nonneg hp0
  have hsnd1 := sum_finMarginalSnd hp1
  have hprod0 : ∀ z : α × β, 0 ≤ finMarginalFst p z.1 * finMarginalSnd p z.2 :=
    fun z ↦ mul_nonneg (hfst0 z.1) (hsnd0 z.2)
  have hprod1 : ∑ z : α × β, finMarginalFst p z.1 * finMarginalSnd p z.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsnd1, mul_one, hfst1]
  have hsupp : ∀ z : α × β, finMarginalFst p z.1 * finMarginalSnd p z.2 = 0 → p z = 0 := by
    rintro ⟨x, y⟩ h0
    rcases mul_eq_zero.1 h0 with hx | hy
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ hp0 (x, y'))).1 hx y (Finset.mem_univ y)
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ hp0 (x', y))).1 hy x (Finset.mem_univ x)
  rw [discreteKLDiv_eq_zero_iff_of_prob hp0 hp1 hprod0 hprod1 hsupp]
  exact ⟨fun h x y ↦ congrFun h (x, y), fun h ↦ funext fun ⟨x, y⟩ ↦ h x y⟩

/-- Subadditivity of finite Shannon entropy: $H(X, Y) \le H(X) + H(Y)$. -/
theorem finJointEntropy_le_add [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    finJointEntropy p ≤ finShannonEntropy (finMarginalFst p) +
      finShannonEntropy (finMarginalSnd p) := by
  have h := finMutualInfo_nonneg hp0 hp1
  rw [finMutualInfo_def] at h
  linarith

/-- Base-2 subadditivity: $H_2(X, Y) \le H_2(X) + H_2(Y)$. -/
theorem finJointEntropyBits_le_add [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    finJointEntropyBits p ≤ finShannonEntropyBits (finMarginalFst p) +
      finShannonEntropyBits (finMarginalSnd p) := by
  have h := finMutualInfoBits_nonneg hp0 hp1
  rw [finMutualInfoBits_def, finMutualInfo_def, sub_div, add_div] at h
  linarith [finJointEntropyBits_def p, finShannonEntropyBits_def (finMarginalFst p),
    finShannonEntropyBits_def (finMarginalSnd p)]

/-- Conditioning reduces entropy: $H(X \mid Y) \le H(X)$. -/
theorem finCondEntropy_le_finShannonEntropy [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    finCondEntropy p ≤ finShannonEntropy (finMarginalFst p) := by
  have h := finMutualInfo_nonneg hp0 hp1
  rw [finMutualInfo_eq_sub_finCondEntropy hp0] at h
  linarith

/-- Base-2 conditioning reduces entropy: $H_2(X \mid Y) \le H_2(X)$. -/
theorem finCondEntropyBits_le_finShannonEntropyBits [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    finCondEntropyBits p ≤ finShannonEntropyBits (finMarginalFst p) := by
  rw [finCondEntropyBits_def, finShannonEntropyBits_def]
  exact div_le_div_of_nonneg_right (finCondEntropy_le_finShannonEntropy hp0 hp1)
    (Real.log_pos (by norm_num)).le

/-- Bridge between `finCondEntropy` and `InformationTheory.condEntropyReal` for finite
probability measures. -/
theorem finCondEntropy_measureReal_eq_condEntropyReal [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    finCondEntropy (fun z ↦ ρ.real {z}) = condEntropyReal ρ := by
  classical
  rw [finCondEntropy_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hsnd : finMarginalSnd (fun z ↦ ρ.real {z}) y = ρ.snd.real {y} := by
    rw [finMarginalSnd_apply, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
    have hpre : Prod.snd ⁻¹' ({y} : Set β) =
        (Finset.univ.image (fun x : α ↦ (x, y)) : Set (α × β)) := by
      ext ⟨x, y'⟩; simp [eq_comm]
    rw [hpre,
      ← MeasureTheory.sum_measure_singleton (s := Finset.univ.image (fun x : α ↦ (x, y))) (μ := ρ),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ρ {(x, y)})]
    rfl
  rw [hsnd]

/-- Bridge between `finMutualInfo` and `(InformationTheory.mutualInfo ρ).toReal` for finite
probability measures. -/
theorem finMutualInfo_measureReal_eq_toReal_mutualInfo [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    finMutualInfo (fun z ↦ ρ.real {z}) = (mutualInfo ρ).toReal := by
  classical
  rw [toReal_mutualInfo_eq, finMutualInfo_def, finJointEntropy_def,
    finShannonEntropy_measureReal_eq_shannonEntropyReal]
  have hfst : finMarginalFst (fun z ↦ ρ.real {z}) = fun x ↦ ρ.fst.real {x} := by
    funext x
    rw [finMarginalFst_apply, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
    have hpre : Prod.fst ⁻¹' ({x} : Set α) =
        (Finset.univ.image (fun y : β ↦ (x, y)) : Set (α × β)) := by
      ext ⟨x', y⟩; simp [eq_comm]
    rw [hpre,
      ← MeasureTheory.sum_measure_singleton (s := Finset.univ.image (fun y : β ↦ (x, y))) (μ := ρ),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ρ {(x, y)})]
    rfl
  have hsnd : finMarginalSnd (fun z ↦ ρ.real {z}) = fun y ↦ ρ.snd.real {y} := by
    funext y
    rw [finMarginalSnd_apply, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
    have hpre : Prod.snd ⁻¹' ({y} : Set β) =
        (Finset.univ.image (fun x : α ↦ (x, y)) : Set (α × β)) := by
      ext ⟨x, y'⟩; simp [eq_comm]
    rw [hpre,
      ← MeasureTheory.sum_measure_singleton (s := Finset.univ.image (fun x : α ↦ (x, y))) (μ := ρ),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
      ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ρ {(x, y)})]
    rfl
  rw [hfst, hsnd, finShannonEntropy_measureReal_eq_shannonEntropyReal,
    finShannonEntropy_measureReal_eq_shannonEntropyReal]

end JointCondMutual

section Witnesses

/-- Non-vacuity and sharpness witness on `Bool × Bool`: a perfectly correlated joint
distribution with uniform marginals has `H₂(X) = H₂(Y) = H₂(X, Y) = 1`, `H₂(X | Y) = 0`, and
`I₂(X; Y) = 1`, strictly violating independence while attaining `H(X | Y) < H(X)`. -/
theorem exists_bool_finMutualInfoBits_pos_and_strict_cond :
    ∃ p : Bool × Bool → ℝ, (∀ z, 0 ≤ p z) ∧ (∑ z, p z = 1) ∧
      finShannonEntropyBits (finMarginalFst p) = 1 ∧
      finCondEntropyBits p = 0 ∧
      finMutualInfoBits p = 1 ∧
      finCondEntropy p < finShannonEntropy (finMarginalFst p) := by
  let p : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 1 / 2 else 0
  have hp0 : ∀ z, 0 ≤ p z := fun z ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∑ z, p z = 1 := by
    simp [p, Fintype.sum_prod_type]
  have hfst : finMarginalFst p = fun _ ↦ (1 / 2 : ℝ) := by
    funext x; cases x <;> simp [finMarginalFst_apply, p]
  have hH : finShannonEntropy (finMarginalFst p) = Real.log 2 := by
    rw [hfst]
    have h := finShannonEntropy_uniform (α := Bool)
    simpa [one_div] using h
  have hHbits : finShannonEntropyBits (finMarginalFst p) = 1 := by
    rw [finShannonEntropyBits_def, hH, div_self (Real.log_pos (by norm_num)).ne']
  have hcond : finCondEntropy p = 0 := by
    rw [finCondEntropy_def]
    simp [p, finMarginalSnd_apply]
  have hcondBits : finCondEntropyBits p = 0 := by
    rw [finCondEntropyBits_def, hcond, zero_div]
  have hIbits : finMutualInfoBits p = 1 := by
    rw [finMutualInfoBits_eq_sub_finCondEntropyBits hp0, hHbits, hcondBits, sub_zero]
  refine ⟨p, hp0, hp1, hHbits, hcondBits, hIbits, ?_⟩
  rw [hcond, hH]
  exact Real.log_pos (by norm_num)

end Witnesses

end InformationTheory

end
