module

public import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtExplicit

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds

/-!
# Explicit Remainder Bound for Second-Order von Mangoldt Logarithmic Sums

This module combines the unconditional explicit formula for
$L_2(y) = \sum_{1 \le n \le \lfloor y \rfloor_+} (\Lambda(n) / n) \log(y / n)$ from
`PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtExplicit` with the verified finite Riemann
Hypothesis up to height $9019$ and explicit zero-counting estimates to prove the numerical
remainder bound
$|E_2(c_1, y)| \le \frac{3}{10000} + \frac{22}{100 \sqrt{y}} + \frac{1}{8 y^3}$ for all $y \ge 10$.
All results hold unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le`: explicit unconditional upper bound for
  $|E_2(c_1, y)|$ ($y \ge 10$).

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ArithmeticFunction BigOperators Interval

namespace PaperLib.ArithmeticFunction

/-! ### 1. Zero-Multiplicity Bridge and Summation by Parts -/

private lemma riemannZeta_eq_zero_of_zetaZeroSupport
    (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) : riemannZeta (ρ : ℂ) = 0 := by
  have hξ : TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) = 0 :=
    Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2
  have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero hξ
  have hρ0 : (ρ : ℂ) ≠ 0 := by intro h; simp [h] at hre
  have hρ1 : (ρ : ℂ) ≠ 1 := by intro h; simp [h] at hre
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hρ0 hρ1] at hξ
  have hcomp : completedRiemannZeta (ρ : ℂ) = 0 := by
    rcases mul_eq_zero.mp hξ with h1 | h2
    · exfalso; rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact hρ0 h0
      · exact sub_ne_zero.mpr hρ1 h1'
    · exact h2
  rw [riemannZeta_def_of_ne_zero hρ0, hcomp, zero_div]

private lemma zetaZeroMult_val (ρ : ℂ) :
    Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat := rfl

private lemma zetaZeroCountPos_val (T : ℝ) :
    Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T =
      ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset T,
        Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ := rfl

private lemma zetaZeroMult_eq_analyticOrderNatAt (ρ : ℂ) :
    Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ =
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
  have hana_all : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hana : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ := hana_all ρ (mem_univ _)
  have hord_ne : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ ≠ ⊤ := by
    intro htop
    have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hana_all
      isPreconnected_univ (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ (0 : ℂ))
    simp at h0
  have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ =
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℤ) := by
    rw [hana_all.meromorphicOn.divisor_apply (mem_univ ρ), hana.meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt hord_ne]
    simp
  rw [zetaZeroMult_val, hdiv, Int.toNat_natCast]

private lemma zetaZeroCountPos_eq_zetaZeroCount (T : ℝ) :
    Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T = ExplicitPrimeAbundancy.zetaZeroCount T := by
  classical
  rw [zetaZeroCountPos_val, ExplicitPrimeAbundancy.zetaZeroCount_eq]
  have hsupp : Function.support
      (fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
        analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0) ⊆
      ((Nat.ExplicitPrimeAbundancy.zetaZeroFinset T).image Subtype.val : Set ℂ) := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    by_cases hcond : 0 < ρ.im ∧ ρ.im ≤ T
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)] at hρ
      have hpos : 0 < Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ := by
        rw [zetaZeroMult_eq_analyticOrderNatAt]; exact Nat.pos_of_ne_zero hρ
      have hmem : ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
        Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mpr
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff.mp hpos)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨ρ, hmem⟩, Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff.mpr hcond, rfl⟩
    · exfalso; exact hρ (by simp [hcond])
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl (fun ρ hρ ↦ ?_)
  have hcond := Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff.mp hρ
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), zetaZeroMult_eq_analyticOrderNatAt]

private lemma intervalIntegrable_indicator_div_cube {a b γ c : ℝ} (ha : 0 < a) (hγa : a < γ)
    (hγb : γ ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (if γ ≤ t then c else 0) / t ^ 3) volume a b := by
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (if γ ≤ t then c else 0) / t ^ 3) volume a γ := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      MeasureTheory.ae_iff]
    have hsub : {t : ℝ | ¬(t ∈ uIoc a γ → (0 : ℝ) = (if γ ≤ t then c else 0) / t ^ 3)} ⊆ {γ} := by
      intro t ht
      have ⟨hm, hne⟩ : t ∈ uIoc a γ ∧ (0 : ℝ) ≠ (if γ ≤ t then c else 0) / t ^ 3 := by
        simpa [not_imp] using ht
      rw [uIoc_of_le hγa.le] at hm
      by_contra htg
      exact hne (by simp [not_le.mpr (lt_of_le_of_ne hm.2 htg)])
    exact measure_mono_null hsub (measure_singleton γ)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (if γ ≤ t then c else 0) / t ^ 3) volume γ b := by
    have hcont : ContinuousOn (fun t : ℝ ↦ c / t ^ 3) (Icc γ b) :=
      continuousOn_const.div (by fun_prop) (fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1]))
    refine (hcont.intervalIntegrable_of_Icc hγb).congr (fun t ht ↦ ?_)
    rw [uIoc_of_le hγb] at ht; simp [ht.1.le]
  exact hi1.trans hi2

private lemma intervalIntegrable_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ S, f i t) volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert x s, f i t) =
        fun t : ℝ ↦ f x t + ∑ i ∈ s, f i t := by ext t; rw [Finset.sum_insert hxs]
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ S, f i t) = ∑ i ∈ S, ∫ t in a..b, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert x s, f i t) =
        fun t : ℝ ↦ f x t + ∑ i ∈ s, f i t := by ext t; rw [Finset.sum_insert hxs]
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hxs]

private lemma finset_sum_inv_sq_eq_integral {a b : ℝ} (ha : 0 < a)
    (S : Finset Nat.ExplicitPrimeAbundancy.zetaZeroSupport)
    (hS : ∀ ρ ∈ S, a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b) :
    ∑ ρ ∈ S, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 =
      (∑ ρ ∈ S, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ)) / b ^ 2 +
        2 * ∫ t in a..b,
          (∑ ρ ∈ S, if (ρ : ℂ).im ≤ t then
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 := by
  have hsingle : ∀ ρ ∈ S,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 =
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / b ^ 2 +
          2 * ∫ t in a..b,
            (if (ρ : ℂ).im ≤ t then
              (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 := by
    intro ρ hρ
    set γ : ℝ := (ρ : ℂ).im
    have hγa : a < γ := (hS ρ hρ).1
    have hγb : γ ≤ b := (hS ρ hρ).2
    have hγ_pos : 0 < γ := lt_trans ha hγa
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) /
          t ^ 3) volume a γ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        MeasureTheory.ae_iff]
      have hsub : {t : ℝ | ¬(t ∈ uIoc a γ → (0 : ℝ) =
          (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3)} ⊆
          {γ} := by
        intro t ht
        have ⟨hm, hne⟩ : t ∈ uIoc a γ ∧ (0 : ℝ) ≠
            (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 := by
          simpa [not_imp] using ht
        rw [uIoc_of_le hγa.le] at hm
        by_contra htg
        exact hne (by simp [not_le.mpr (lt_of_le_of_ne hm.2 htg)])
      exact measure_mono_null hsub (measure_singleton γ)
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) /
          t ^ 3) volume γ b := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / t ^ 3) (Icc γ b) :=
        continuousOn_const.div (by fun_prop) (fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1]))
      refine (hcont.intervalIntegrable_of_Icc hγb).congr (fun t ht ↦ ?_)
      rw [uIoc_of_le hγb] at ht; simp [ht.1.le]
    have hsplit : ∫ t in a..b,
        (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 =
        (∫ t in a..γ,
          (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) +
        (∫ t in γ..b,
          (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hzero : ∫ t in a..γ,
        (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 = 0 := by
      trans (∫ _ : ℝ in a..γ, (0 : ℝ))
      · refine intervalIntegral.integral_congr_ae ?_
        rw [MeasureTheory.ae_iff]
        have hsub : {t : ℝ | ¬(t ∈ uIoc a γ →
            (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 = 0)} ⊆
            {γ} := by
          intro t ht
          have ⟨hm, hne⟩ : t ∈ uIoc a γ ∧
              ¬((if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) /
                t ^ 3 = 0) := not_imp.mp ht
          rw [uIoc_of_le hγa.le] at hm
          by_contra htg
          exact hne (by simp [not_le.mpr (lt_of_le_of_ne hm.2 htg)])
        exact measure_mono_null hsub (measure_singleton γ)
      · exact intervalIntegral.integral_zero
    have hpos_int : ∫ t in γ..b,
        (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 =
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * (1 / (2 * γ ^ 2) - 1 / (2 * b ^ 2)) := by
      have hcongr : ∫ t in γ..b,
          (if γ ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 =
          ∫ t in γ..b, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / t ^ 3 :=
        intervalIntegral.integral_congr (fun t ht ↦ by rw [uIcc_of_le hγb] at ht; simp [ht.1])
      rw [hcongr]
      have hftc : ∫ t in γ..b, (1 : ℝ) / t ^ 3 = 1 / (2 * γ ^ 2) - 1 / (2 * b ^ 2) := by
        have hd : ∀ t ∈ uIcc γ b, HasDerivAt (fun x : ℝ ↦ -(1 / (2 * x ^ 2))) (1 / t ^ 3) t := by
          intro t ht
          rw [uIcc_of_le hγb] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hγ_pos ht.1).ne'
          have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
            convert ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ) using 1
            · ext x; simp
            · simp; ring
          convert (h1.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0))).neg using 1
          · ext x; simp [one_div]
          · field_simp [ht0]; ring
        have hi : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t ^ 3) volume γ b :=
          (continuousOn_const.div (by fun_prop) (fun t ht ↦
            pow_ne_zero 3 (by linarith [ht.1]))).intervalIntegrable_of_Icc hγb
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
      rw [show (fun t : ℝ ↦ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / t ^ 3) =
          fun t : ℝ ↦ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * (1 / t ^ 3) by
        ext t; ring, intervalIntegral.integral_const_mul, hftc]
    rw [hsplit, hzero, zero_add, hpos_int]; ring
  have hint_each : ∀ ρ ∈ S, IntervalIntegrable
      (fun t : ℝ ↦ (if (ρ : ℂ).im ≤ t then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) volume a b := fun ρ hρ ↦
    intervalIntegrable_indicator_div_cube ha (hS ρ hρ).1 (hS ρ hρ).2
  rw [Finset.sum_congr rfl hsingle, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← intervalIntegral_finset_sum S hint_each]
  congr 1; congr 1
  exact intervalIntegral.integral_congr (fun t _ ↦ by rw [Finset.sum_div])

private def conjZero (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) :
    Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
  ⟨starRingEnd ℂ (ρ : ℂ), by
    rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff,
      Nat.ExplicitPrimeAbundancy.zetaEntireCompletion_conj,
      Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2, map_zero]⟩

private lemma conjZero_val (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) :
    ((conjZero ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) : ℂ) = starRingEnd ℂ (ρ : ℂ) := rfl

private lemma conjZero_im (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) :
    ((conjZero ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) : ℂ).im = -(ρ : ℂ).im := by
  simp [conjZero_val]

private lemma conjZero_involutive (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) :
    conjZero (conjZero ρ) = ρ := by
  ext; simp [conjZero_val]

private lemma conjZero_injective : Function.Injective conjZero := by
  intro a b h
  have := congr_arg conjZero h
  rwa [conjZero_involutive, conjZero_involutive] at this

private lemma sum_conj_double {Spos Sabs : Finset Nat.ExplicitPrimeAbundancy.zetaZeroSupport}
    (hpos : ∀ ρ ∈ Spos, 0 < (ρ : ℂ).im)
    (hmem : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      ρ ∈ Sabs ↔ ρ ∈ Spos ∨ conjZero ρ ∈ Spos) :
    ∑ ρ ∈ Sabs, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 =
      2 * ∑ ρ ∈ Spos, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 := by
  classical
  have hdisj : Disjoint Spos (Spos.image conjZero) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    rcases Finset.mem_image.mp h2 with ⟨σ, hσ, rfl⟩
    have hp1 := hpos _ h1
    have hp2 := hpos _ hσ
    rw [conjZero_im] at hp1
    linarith
  have hunion : Sabs = Spos ∪ Spos.image conjZero := by
    ext ρ
    rw [hmem ρ, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨conjZero ρ, h, conjZero_involutive ρ⟩
    · rintro (h | ⟨σ, hσ, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by rwa [conjZero_involutive])
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ conjZero_injective h)]
  have hconj_eq : ∀ σ ∈ Spos,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult (conjZero σ) : ℝ) / ((conjZero σ : ℂ)).im ^ 2 =
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult σ : ℝ) / (σ : ℂ).im ^ 2 := by
    intro σ _
    rw [conjZero_im, neg_sq, conjZero_val, Nat.ExplicitPrimeAbundancy.zetaZeroMult_conj]
  rw [Finset.sum_congr rfl hconj_eq, two_mul]

private lemma log_bound_via_logFix_upper {a : ℕ} (ha_lo : 1000000000 ≤ a)
    (ha_hi : a ≤ 500000000000000) {x b : ℝ} (hx : 0 < x)
    (hxa : x ≤ (a : ℝ) / 1000000000)
    (hb : ((Nat.ExplicitPrimeAbundancy.logFix a : ℝ) + 2) / 1000000000 ≤ b) :
    Real.log x ≤ b := by
  have hs := Nat.ExplicitPrimeAbundancy.logFix_sound ha_lo ha_hi
  have h1 : Real.log ((a : ℝ) / 1000000000) ≤
      ((Nat.ExplicitPrimeAbundancy.logFix a : ℝ) + 2) / 1000000000 := by
    have hp := (abs_le.mp hs).1; linarith only [hp]
  exact (Real.log_le_log hx hxa).trans (h1.trans hb)

private lemma log_bound_via_logFix_lower {a : ℕ} (ha_lo : 1000000000 ≤ a)
    (ha_hi : a ≤ 500000000000000) {x b : ℝ} (hax : (a : ℝ) / 1000000000 ≤ x)
    (hb : b ≤ ((Nat.ExplicitPrimeAbundancy.logFix a : ℝ) - 2) / 1000000000) :
    b ≤ Real.log x := by
  have hs := Nat.ExplicitPrimeAbundancy.logFix_sound ha_lo ha_hi
  have ha_pos : (0 : ℝ) < (a : ℝ) / 1000000000 := by
    have : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h1 : ((Nat.ExplicitPrimeAbundancy.logFix a : ℝ) - 2) / 1000000000 ≤
      Real.log ((a : ℝ) / 1000000000) := by
    have hp := (abs_le.mp hs).2; linarith only [hp]
  exact hb.trans (h1.trans (Real.log_le_log ha_pos hax))

/-! ### 2. Low-Height and High-Height Zero Sums -/

private lemma low_zero_sum_le :
    ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs 9019,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤ 22 / 100 := by
  have hdouble :
      ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs 9019,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 =
      2 * ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 := by
    refine sum_conj_double
      (fun ρ hρ ↦ (Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff.mp hρ).1) (fun ρ ↦ ?_)
    simp only [Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff,
      Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff]
    rw [conjZero_im]
    have hne := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    constructor
    · intro habs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨by linarith, by linarith [(abs_le.mp habs).1]⟩
      · exact Or.inl ⟨hgt, (abs_le.mp habs).2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact abs_le.mpr ⟨by linarith, h2⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdouble]
  have hS : ∀ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
      (13 : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 9019 := by
    intro ρ hρ
    have ⟨hpos, hle⟩ := Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff.mp hρ
    have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    have hrh := ExplicitPrimeAbundancy.riemannHypothesis_9019
      (riemannZeta_eq_zero_of_zetaZeroSupport ρ) hre.1 (by rw [abs_of_pos hpos]; exact hle)
    rw [abs_of_pos hpos] at hrh
    exact ⟨hrh.2, hle⟩
  rw [finset_sum_inv_sq_eq_integral (by norm_num : (0 : ℝ) < 13) _ hS]
  have h9019 : (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ)) = 9000 := by
    have h := zetaZeroCountPos_eq_zetaZeroCount 9019
    rw [ExplicitPrimeAbundancy.zetaZeroCount_9019] at h
    exact_mod_cast h
  rw [h9019]
  set c : ℝ := 38.15
  let Nup : ℝ → ℝ := fun t ↦ ((t + c) * (Real.log ((t + c) / (2 * Real.pi)) - 1) + 23) / 6.15
  let F : ℝ → ℝ := fun t ↦
    (-(1 / t + c / (2 * t ^ 2)) * Real.log ((t + c) / (2 * Real.pi)) +
      (1 / (2 * c)) * Real.log (t / (t + c)) + 1 / (2 * t) - (23 - c) / (2 * t ^ 2)) / 6.15
  have hF_deriv : ∀ t ∈ uIcc (13 : ℝ) 9019, HasDerivAt F (Nup t / t ^ 3) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (13 : ℝ) ≤ 9019)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have htc_pos : 0 < t + c := by simp only [c]; linarith [ht.1]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / x + c / (2 * x ^ 2)))
        (1 / t ^ 2 + c / t ^ 3) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / t ^ 2)) t := by
        convert (hasDerivAt_id t).inv ht_pos.ne' using 1
        · ext x; simp [one_div]
        · simp; ring
      have hb : HasDerivAt (fun x : ℝ ↦ c / (2 * x ^ 2)) (-(c / t ^ 3)) t := by
        have hden : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
          convert ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ) using 1
          · ext x; simp
          · simp; ring
        convert (hden.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht_pos.ne'))).const_mul c using 1
        · ext x; simp [div_eq_mul_inv]
        · field_simp [ht_pos.ne']; ring
      convert (ha.add hb).neg using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log ((x + c) / (2 * Real.pi))) (1 / (t + c)) t := by
      have hi : HasDerivAt (fun x : ℝ ↦ (x + c) / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
        ((hasDerivAt_id t).add_const c).div_const (2 * Real.pi)
      convert hi.log (div_pos htc_pos hpi_pos).ne' using 1
      field_simp [htc_pos.ne', hpi_pos.ne']
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 / (2 * c)) * Real.log (x / (x + c)))
        (1 / (2 * t * (t + c))) t := by
      have hq : HasDerivAt (fun x : ℝ ↦ x / (x + c)) (c / (t + c) ^ 2) t := by
        convert (hasDerivAt_id t).div ((hasDerivAt_id t).add_const c) htc_pos.ne' using 1
        · ext x; simp
        · simp only [id_eq]; field_simp [htc_pos.ne']; ring
      convert (hq.log (div_pos ht_pos htc_pos).ne').const_mul (1 / (2 * c)) using 1
      have hc0 : c ≠ 0 := by norm_num [c]
      field_simp [hc0, ht_pos.ne', htc_pos.ne']
    have h4 : HasDerivAt (fun x : ℝ ↦ 1 / (2 * x)) (-(1 / (2 * t ^ 2))) t := by
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        convert (hasDerivAt_id t).const_mul (2 : ℝ) using 1
        · ext x; simp
        · simp
      convert hden.inv (mul_ne_zero two_ne_zero ht_pos.ne') using 1
      · ext x; simp [one_div]
      · field_simp [ht_pos.ne']
    have h5 : HasDerivAt (fun x : ℝ ↦ (23 - c) / (2 * x ^ 2)) (-((23 - c) / t ^ 3)) t := by
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
        convert ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ) using 1
        · ext x; simp
        · simp; ring
      convert (hden.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht_pos.ne'))).const_mul
          (23 - c) using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp [ht_pos.ne']; ring
    convert ((((h1.mul h2).add h3).add h4).sub h5).div_const 6.15 using 1
    simp only [Nup]; field_simp [ht_pos.ne', htc_pos.ne']; ring
  have hNup_int : IntervalIntegrable (fun t : ℝ ↦ Nup t / t ^ 3) volume 13 9019 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Nup t / t ^ 3) (Icc 13 9019) := by
      refine (ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ by norm_num)).div (by fun_prop)
        (fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1]))
      refine (ContinuousOn.mul (by fun_prop) ?_).add continuousOn_const
      refine (ContinuousOn.comp Real.continuousOn_log (ContinuousOn.div (by fun_prop)
        continuousOn_const (fun _ _ ↦ by positivity)) (fun t ht ↦ ?_)).sub continuousOn_const
      simp only [mem_compl_iff, mem_singleton_iff]
      exact (div_pos (by simp only [c]; linarith [ht.1]) (by positivity)).ne'
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hlhs_int : IntervalIntegrable (fun t : ℝ ↦
      (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
        if (ρ : ℂ).im ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3)
      volume 13 9019 := by
    have hfun : (fun t : ℝ ↦
        (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
          if (ρ : ℂ).im ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) =
        fun t : ℝ ↦ ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
          (if (ρ : ℂ).im ≤
            t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 := by
      ext t; rw [Finset.sum_div]
    rw [hfun]
    exact intervalIntegrable_finset_sum _ (fun ρ hρ ↦
      intervalIntegrable_indicator_div_cube (by norm_num) (hS ρ hρ).1 (hS ρ hρ).2)
  have hint_le : ∫ t in (13 : ℝ)..9019,
      (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
        if (ρ : ℂ).im ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 ≤
      F 9019 - F 13 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hNup_int]
    refine intervalIntegral.integral_mono_on (by norm_num) hlhs_int hNup_int (fun t ht ↦ ?_)
    have hcount_eq : (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019,
        if (ρ : ℂ).im ≤ t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) =
        (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos t : ℝ) := by
      classical
      rw [zetaZeroCountPos_val, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ρ
      simp only [Finset.mem_filter, Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
    rw [hcount_eq]
    have hle := Nat.ExplicitPrimeAbundancy.zetaZeroCountPos_le (by linarith [ht.1] : (1 : ℝ) ≤ t)
    have ht_pos : 0 < t ^ 3 := pow_pos (by linarith [ht.1]) 3
    exact div_le_div_of_nonneg_right hle ht_pos.le
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hl1_dec : Nat.ExplicitPrimeAbundancy.logFix 1441400000000 ≥ 7273300002 := by decide +kernel
  have hl2_dec : Nat.ExplicitPrimeAbundancy.logFix 8142000000 ≤ 2097099998 := by decide +kernel
  have hl3_dec : Nat.ExplicitPrimeAbundancy.logFix 3935000000 ≤ 1369999998 := by decide +kernel
  have hlog1 : (7.2733 : ℝ) ≤ Real.log ((9019 + c) / (2 * Real.pi)) := by
    refine log_bound_via_logFix_lower (a := 1441400000000) (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; simp only [c]; nlinarith only [hpi_hi]
    · have hcast : (7273300002 : ℝ) ≤ (Nat.ExplicitPrimeAbundancy.logFix 1441400000000 : ℝ) := by
        exact_mod_cast hl1_dec
      linarith only [hcast]
  have hlog2 : Real.log ((13 + c) / (2 * Real.pi)) ≤ (2.0971 : ℝ) := by
    refine log_bound_via_logFix_upper (a := 8142000000) (by norm_num) (by norm_num)
      (div_pos (by simp only [c]; norm_num) (by positivity)) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]; simp only [c]; nlinarith only [hpi_lo]
    · have hcast : (Nat.ExplicitPrimeAbundancy.logFix 8142000000 : ℝ) ≤ 2097099998 := by
        exact_mod_cast hl2_dec
      linarith only [hcast]
  have hlog3 : Real.log ((13 + c) / 13) ≤ (1.37 : ℝ) := by
    refine log_bound_via_logFix_upper (a := 3935000000) (by norm_num) (by norm_num)
      (by simp only [c]; norm_num) (by simp only [c]; norm_num) ?_
    have hcast : (Nat.ExplicitPrimeAbundancy.logFix 3935000000 : ℝ) ≤ 1369999998 := by
      exact_mod_cast hl3_dec
    linarith only [hcast]
  have hlog_neg : Real.log (9019 / (9019 + c)) ≤ 0 :=
    Real.log_nonpos (by simp only [c]; positivity) (by simp only [c]; norm_num)
  have hlog_inv : -Real.log (13 / (13 + c)) = Real.log ((13 + c) / 13) := by
    rw [← Real.log_inv, inv_div]
  have hF_le : F 9019 - F 13 ≤ (541 / 10000 : ℝ) := by
    have hF_exp : F 9019 - F 13 =
        (-(1 / 9019 + 38.15 / (2 * 9019 ^ 2)) * Real.log ((9019 + 38.15) / (2 * Real.pi)) +
          (1 / 13 + 38.15 / (2 * 13 ^ 2)) * Real.log ((13 + 38.15) / (2 * Real.pi)) +
          (1 / (2 * 38.15)) * Real.log (9019 / (9019 + 38.15)) +
          (1 / (2 * 38.15)) * (-Real.log (13 / (13 + 38.15))) +
          1 / (2 * 9019) - 1 / (2 * 13) -
          (23 - 38.15) / (2 * 9019 ^ 2) + (23 - 38.15) / (2 * 13 ^ 2)) / 6.15 := by
      simp only [F, c]; ring
    rw [hF_exp, hlog_inv]
    simp only [c] at hlog1 hlog2 hlog3 hlog_neg ⊢
    norm_num
    linarith only [hlog1, hlog2, hlog3, hlog_neg]
  linarith only [hint_le, hF_le]

private lemma high_zero_shell_le {T : ℝ} (hT : (9019 : ℝ) < T) :
    ∑ ρ ∈ (Nat.ExplicitPrimeAbundancy.zetaZeroFinset T \
        Nat.ExplicitPrimeAbundancy.zetaZeroFinset 9019),
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤
    (Real.log (9019 / (2 * Real.pi)) + 1) / (2 * Real.pi * 9019) +
      (8 * Real.log 9019 + 44) / 9019 ^ 2 +
      (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) / T ^ 2 := by
  classical
  set a : ℝ := 9019
  set S := Nat.ExplicitPrimeAbundancy.zetaZeroFinset T \
    Nat.ExplicitPrimeAbundancy.zetaZeroFinset a
  have hS : ∀ ρ ∈ S, a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T := by
    intro ρ hρ
    rw [Finset.mem_sdiff, Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff,
      Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff] at hρ
    exact ⟨by by_contra h; exact hρ.2 ⟨hρ.1.1, not_lt.mp h⟩, hρ.1.2⟩
  have hsub : Nat.ExplicitPrimeAbundancy.zetaZeroFinset a ⊆
      Nat.ExplicitPrimeAbundancy.zetaZeroFinset T := by
    intro ρ hρ
    rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans hT.le⟩
  rw [finset_sum_inv_sq_eq_integral (by norm_num [a]) S hS]
  have hS_card : ∑ ρ ∈ S, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) =
      (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) -
        (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) := by
    have hadd : ∑ ρ ∈ S, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) +
        ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset a,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) =
        ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset T,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) := Finset.sum_sdiff hsub
    simp only [zetaZeroCountPos_val, Nat.cast_sum]
    linarith only [hadd]
  rw [hS_card]
  let M : ℝ → ℝ := fun t ↦
    (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8
  let U : ℝ → ℝ := fun t ↦ M t + 4 * Real.log t + 21
  have hNa_ge : M a - (4 * Real.log a + 21) ≤
    (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) := by
    rw [zetaZeroCountPos_eq_zetaZeroCount]
    have h1 := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le
      (by norm_num [a] : (10 : ℝ) ≤ a))).1
    simp only [M]; linarith only [h1]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
      (∑ ρ ∈ S, if (ρ : ℂ).im ≤ t then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) volume a T := by
    have hfun : (fun t : ℝ ↦
        (∑ ρ ∈ S, if (ρ : ℂ).im ≤ t then
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3) =
        fun t : ℝ ↦ ∑ ρ ∈ S,
          (if (ρ : ℂ).im ≤
            t then (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 := by
      ext t; rw [Finset.sum_div]
    rw [hfun]
    exact intervalIntegrable_finset_sum S (fun ρ hρ ↦
      intervalIntegrable_indicator_div_cube (by norm_num [a]) (hS ρ hρ).1 (hS ρ hρ).2)
  let G : ℝ → ℝ := fun t ↦
    -(1 / Real.pi) * (Real.log (t / (2 * Real.pi)) / t) -
      (4 * Real.log t + 2) / t ^ 2 -
      (175 / 8 - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / t ^ 2
  have hG_deriv : ∀ t ∈ uIcc a T, HasDerivAt G
      (2 * (U t - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / t ^ 3) t := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num [a]) ht.1
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)) / x)
        ((1 - Real.log (t / (2 * Real.pi))) / t ^ 2) t := by
      have hl : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) (1 / t) t := by
        have hi : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
          (hasDerivAt_id t).div_const (2 * Real.pi)
        convert hi.log (div_pos ht_pos (by positivity)).ne' using 1
        field_simp [ht_pos.ne', hpi_pos.ne']
      convert hl.div (hasDerivAt_id t) ht_pos.ne' using 1
      · ext x; simp
      · simp only [id_eq]; field_simp [ht_pos.ne']
    have hd2 : HasDerivAt (fun x : ℝ ↦ (4 * Real.log x + 2) / x ^ 2)
        (-(8 * Real.log t) / t ^ 3) t := by
      have hnum : HasDerivAt (fun x : ℝ ↦ 4 * Real.log x + 2) (4 / t) t := by
        convert ((Real.hasDerivAt_log ht_pos.ne').const_mul 4).add_const 2 using 1; ring
      have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).pow 2 using 1
        · ext x; simp
        · simp
      convert hnum.div hden (pow_ne_zero 2 ht_pos.ne') using 1
      field_simp [ht_pos.ne']; ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ (175 / 8 -
        (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / x ^ 2)
        (-2 * (175 / 8 - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / t ^ 3) t := by
      have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).pow 2 using 1
        · ext x; simp
        · simp
      convert (hden.inv (pow_ne_zero 2 ht_pos.ne')).const_mul
          (175 / 8 - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp [ht_pos.ne']
    convert ((hd1.const_mul (-(1 / Real.pi))).sub hd2).sub hd3 using 1
    simp only [U, M]; field_simp [ht_pos.ne', hpi_pos.ne']; ring
  have hU_int : IntervalIntegrable (fun t : ℝ ↦
      2 * (U t - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / t ^ 3) volume a T := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        2 * (U t - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / t ^ 3) (Icc a T) := by
      refine (continuousOn_const.mul ((ContinuousOn.sub ?_ continuousOn_const))).div (by fun_prop)
        (fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1]))
      have hl1 : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Icc a T) :=
        ContinuousOn.comp Real.continuousOn_log (ContinuousOn.div (by fun_prop)
          continuousOn_const (fun _ _ ↦ by positivity))
          (fun t ht ↦ by simp only [mem_compl_iff, mem_singleton_iff]; exact
            (div_pos (lt_of_lt_of_le (by norm_num [a]) ht.1) (by positivity)).ne')
      have hl2 : ContinuousOn Real.log (Icc a T) :=
        Real.continuousOn_log.mono (fun t ht ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])
      exact ((((ContinuousOn.div (by fun_prop) continuousOn_const (fun _ _ ↦ by positivity)).mul
        hl1).sub (ContinuousOn.div (by fun_prop) continuousOn_const (fun _ _ ↦ by positivity))).add
        continuousOn_const).add (continuousOn_const.mul hl2) |>.add continuousOn_const
    exact hcont.intervalIntegrable_of_Icc hT.le
  have hint_le : 2 * ∫ t in a..T,
      (∑ ρ ∈ S, if (ρ : ℂ).im ≤ t then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) / t ^ 3 ≤
      G T - G a := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hU_int]
    refine intervalIntegral.integral_mono_on hT.le (hint_lhs.const_mul 2) hU_int (fun t ht ↦ ?_)
    have hcount_eq : (∑ ρ ∈ S, if (ρ : ℂ).im ≤ t then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) else 0) =
        (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos t : ℝ) -
          (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) := by
      have hsub_t : Nat.ExplicitPrimeAbundancy.zetaZeroFinset a ⊆
          Nat.ExplicitPrimeAbundancy.zetaZeroFinset t := by
        intro ρ hρ
        rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff] at hρ ⊢
        exact ⟨hρ.1, hρ.2.trans ht.1⟩
      have hfilt : S.filter (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦ (ρ : ℂ).im ≤ t) =
          Nat.ExplicitPrimeAbundancy.zetaZeroFinset t \
            Nat.ExplicitPrimeAbundancy.zetaZeroFinset a := by
        ext ρ
        simp only [S, Finset.mem_filter, Finset.mem_sdiff,
          Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff]
        constructor
        · rintro ⟨⟨⟨h1, _⟩, hna⟩, hle⟩; exact ⟨⟨h1, hle⟩, hna⟩
        · rintro ⟨⟨h1, hle⟩, hna⟩; exact ⟨⟨⟨h1, hle.trans ht.2⟩, hna⟩, hle⟩
      rw [← Finset.sum_filter, hfilt]
      have hadd : ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset t \
            Nat.ExplicitPrimeAbundancy.zetaZeroFinset a,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) +
          ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset a,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) =
          ∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinset t,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) := Finset.sum_sdiff hsub_t
      simp only [zetaZeroCountPos_val, Nat.cast_sum]
      linarith only [hadd]
    rw [hcount_eq, ← mul_div_assoc]
    have hNt_le : (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos t : ℝ) ≤ U t := by
      rw [zetaZeroCountPos_eq_zetaZeroCount]
      have h2 := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le
        (by linarith [ht.1] : (10 : ℝ) ≤ t))).2
      simp only [U, M]; linarith only [h2]
    have ht_pos : 0 < t ^ 3 := pow_pos (lt_of_lt_of_le (by norm_num [a]) ht.1) 3
    exact div_le_div_of_nonneg_right (by linarith only [hNt_le]) ht_pos.le
  have hGT_le : G T ≤ (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) / T ^ 2 := by
    simp only [G]
    have hlogT : 0 ≤ Real.log (T / (2 * Real.pi)) := Real.log_nonneg (by
      rw [one_le_div (by positivity)]; linarith [Real.pi_lt_d4])
    have hlogT2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have h1 : 0 ≤ (1 / Real.pi) * (Real.log (T / (2 * Real.pi)) / T) := by positivity
    have h2 : 0 ≤ (4 * Real.log T + 2) / T ^ 2 := by positivity
    have h3 : (175 / 8 - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / T ^ 2 =
        175 / (8 * T ^ 2) - (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) / T ^ 2 := by ring
    have h4 : 0 ≤ 175 / (8 * T ^ 2) := by positivity
    linarith only [h1, h2, h3, h4]
  have hGa_eq : -G a = (Real.log (a / (2 * Real.pi)) + 1) / (2 * Real.pi * a) +
      (8 * Real.log a + 44) / a ^ 2 -
      ((Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) - (M a - (4 * Real.log a + 21))) /
        a ^ 2 := by
    simp only [G, M]
    have ha0 : a ≠ 0 := by norm_num [a]
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [ha0, hpi0]; ring
  have hGa_le : -G a ≤ (Real.log (a / (2 * Real.pi)) + 1) / (2 * Real.pi * a) +
      (8 * Real.log a + 44) / a ^ 2 := by
    rw [hGa_eq]
    have : 0 ≤ ((Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) -
        (M a - (4 * Real.log a + 21))) / a ^ 2 :=
      div_nonneg (by linarith only [hNa_ge]) (by positivity)
    linarith only [this]
  have hT_split : ((Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) -
      (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ)) / T ^ 2 =
      (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) / T ^ 2 -
        (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos a : ℝ) / T ^ 2 := by ring
  linarith only [hint_le, hGT_le, hGa_le, hT_split]

private lemma high_zero_sum_le :
    ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (if 9019 < |(ρ : ℂ).im| then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
      3 / 10000 := by
  set a : ℝ := 9019
  have hB_bound : 2 * ((Real.log (a / (2 * Real.pi)) + 1) / (2 * Real.pi * a) +
      (8 * Real.log a + 44) / a ^ 2) ≤ 3 / 10000 := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hl1_dec : Nat.ExplicitPrimeAbundancy.logFix 1435500000000 ≤ 7269999998 := by decide +kernel
    have hl2_dec : Nat.ExplicitPrimeAbundancy.logFix 9019000000000 ≤ 9107999998 := by decide +kernel
    have hlog1 : Real.log (a / (2 * Real.pi)) ≤ 7.27 := by
      refine log_bound_via_logFix_upper (a := 1435500000000) (by norm_num) (by norm_num)
        (div_pos (by norm_num [a]) (by positivity)) ?_ ?_
      · rw [div_le_iff₀ (by positivity)]; simp only [a]; nlinarith only [hpi_lo]
      · have hcast : (Nat.ExplicitPrimeAbundancy.logFix 1435500000000 : ℝ) ≤ 7269999998 := by
          exact_mod_cast hl1_dec
        linarith only [hcast]
    have hlog2 : Real.log a ≤ 9.108 := by
      refine log_bound_via_logFix_upper (a := 9019000000000) (by norm_num) (by norm_num)
        (by norm_num [a]) (by norm_num [a]) ?_
      have hcast : (Nat.ExplicitPrimeAbundancy.logFix 9019000000000 : ℝ) ≤ 9107999998 := by
        exact_mod_cast hl2_dec
      linarith only [hcast]
    have hdiv1 : (Real.log (a / (2 * Real.pi)) + 1) / (2 * Real.pi * a) ≤
        (7.27 + 1) / (2 * 3.1415 * a) := by
      have hnum : Real.log (a / (2 * Real.pi)) + 1 ≤ 7.27 + 1 := by linarith only [hlog1]
      have hden : 2 * 3.1415 * a ≤ 2 * Real.pi * a := by simp only [a]; nlinarith only [hpi_lo]
      calc (Real.log (a / (2 * Real.pi)) + 1) / (2 * Real.pi * a)
          ≤ (7.27 + 1) / (2 * Real.pi * a) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (7.27 + 1) / (2 * 3.1415 * a) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [a]) hden
    simp only [a] at hdiv1 hlog2 ⊢
    linarith only [hdiv1, hlog2]
  have hN_tend : Tendsto (fun T : ℝ ↦ (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) / T ^ 2)
      atTop (𝓝 0) := by
    have htop : Tendsto (fun T : ℝ ↦ (T * Real.log T + 30 * T) / T ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ Real.log T / T) atTop (𝓝 0) := by
        simpa [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun T : ℝ ↦ (30 : ℝ) / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    refine squeeze_zero' (Filter.Eventually.of_forall fun T ↦ by positivity) ?_ htop
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hN := (abs_le.mp (ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hT)).2
    rw [← zetaZeroCountPos_eq_zetaZeroCount] at hN
    have hlog_le : Real.log (T / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (div_pos (by linarith) (by positivity))
        (div_le_self (by linarith) (by linarith [Real.pi_gt_d4]))
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hdiv_le : T / (2 * Real.pi) ≤ T / 6 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.pi_gt_d4])
    have hbound_N : (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) ≤
      T * Real.log T + 30 * T := by
      have h1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) ≤ (T / 6) * Real.log T := by
        by_cases hneg : Real.log (T / (2 * Real.pi)) ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
        · push Not at hneg
          exact mul_le_mul hdiv_le hlog_le hneg.le (by positivity)
      have h2 : 4 * Real.log T ≤ (4 / 6) * (T * Real.log T) := by nlinarith
      nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ T) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact div_le_div_of_nonneg_right hbound_N (by positivity)
  refine Real.tsum_le_of_sum_le (fun ρ ↦ by split_ifs <;> positivity) (fun F ↦ ?_)
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hN_tend (ε / 2) (half_pos hε)
  set T : ℝ := max (max (a + 1) T0) (1 + ∑ ρ ∈ F, |(ρ : ℂ).im|)
  have hTa : a < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTT0 : T0 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hF_le_T : ∀ ρ ∈ F, |(ρ : ℂ).im| ≤ T := fun ρ hρ ↦ by
    have hle : |(ρ : ℂ).im| ≤ ∑ σ ∈ F, |(σ : ℂ).im| :=
      Finset.single_le_sum (f := fun σ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦ |(σ : ℂ).im|)
        (fun _ _ ↦ abs_nonneg _) hρ
    exact le_trans (by linarith) (le_max_right _ _)
  have hNT : (Nat.ExplicitPrimeAbundancy.zetaZeroCountPos T : ℝ) / T ^ 2 ≤ ε / 2 := by
    have hd := hT0 T hTT0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  set Sabs := Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs T \
    Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs a
  set Spos := Nat.ExplicitPrimeAbundancy.zetaZeroFinset T \
    Nat.ExplicitPrimeAbundancy.zetaZeroFinset a
  have hF_sub :
      F.filter (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦ a < |(ρ : ℂ).im|) ⊆ Sabs := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rw [Finset.mem_sdiff, Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff,
      Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff]
    exact ⟨hF_le_T ρ hρ.1, not_le.mpr hρ.2⟩
  have hsum_F_le :
      ∑ ρ ∈ F, (if 9019 < |(ρ : ℂ).im| then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
      ∑ ρ ∈ Sabs, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ by positivity)
  have hSabs_eq :
      ∑ ρ ∈ Sabs, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 =
      2 * ∑ ρ ∈ Spos, (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 := by
    refine sum_conj_double
      (fun ρ hρ ↦
        (Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff.mp (Finset.mem_sdiff.mp hρ).1).1)
      (fun ρ ↦ ?_)
    simp only [Sabs, Spos, Finset.mem_sdiff, Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff,
      Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinset_iff]
    rw [conjZero_im]
    have hne := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    constructor
    · rintro ⟨hleT, hna⟩
      push Not at hna
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨by linarith, by linarith [(abs_le.mp hleT).1]⟩,
          fun ⟨_, hle⟩ ↦ by rw [abs_of_neg hlt] at hna; linarith⟩
      · exact Or.inl ⟨⟨hgt, (abs_le.mp hleT).2⟩,
          fun ⟨_, hle⟩ ↦ by rw [abs_of_pos hgt] at hna; linarith⟩
    · rintro (⟨⟨h1, h2⟩, hna⟩ | ⟨⟨h1, h2⟩, hna⟩)
      · exact ⟨abs_le.mpr ⟨by linarith, h2⟩, fun habs ↦ hna ⟨h1, (abs_le.mp habs).2⟩⟩
      · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
          fun habs ↦ hna ⟨h1, by linarith [(abs_le.mp habs).1]⟩⟩
  have hsh := high_zero_shell_le hTa
  linarith only [hsum_F_le, hSabs_eq, hsh, hB_bound, hNT]

/-! ### 3. Main Explicit Remainder Estimate -/

/-- Explicit unconditional upper bound for $|E_2(c_1, y)|$ for all $y \ge 10$:
$|E_2(c_1, y)| \le \frac{3}{10000} + \frac{22}{100 \sqrt{y}} + \frac{1}{8 y^3}$. -/
theorem abs_vonMangoldtErrorTwo_le {y : ℝ} (hy : 10 ≤ y) :
    |vonMangoldtErrorTwo vonMangoldtLogConst y| ≤
      3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3) := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  rw [vonMangoldtErrorTwo_eq, vonMangoldtLogSum_eq_explicit hy1]
  have hsimp :
      (Real.log y ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log y + vonMangoldtLogConst -
          (∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) -
          (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
                (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)) -
        (Real.log y ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log y + vonMangoldtLogConst) =
      -((∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)) := by ring
  rw [hsimp, abs_neg]
  have htriv_pt : ∀ k : ℕ,
      y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / (9 * y ^ 3)) * (y ^ (-2 : ℤ)) ^ k := by
    intro k
    have h9 : (9 : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 2 * (k + 1) + 1)
      nlinarith
    have hpow : y ^ (-(2 * (k + 1) + 1 : ℤ)) = (y ^ 3)⁻¹ * (y ^ (-2 : ℤ)) ^ k := by
      rw [← zpow_natCast (y ^ (-2 : ℤ)) k, ← zpow_mul,
        show (y ^ 3)⁻¹ = y ^ (-3 : ℤ) by rw [zpow_neg]; norm_cast, ← zpow_add₀ hy0.ne']
      congr 1; ring
    rw [hpow]
    calc (y ^ 3)⁻¹ * (y ^ (-2 : ℤ)) ^ k / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2
        ≤ (y ^ 3)⁻¹ * (y ^ (-2 : ℤ)) ^ k / 9 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h9
      _ = (1 / (9 * y ^ 3)) * (y ^ (-2 : ℤ)) ^ k := by ring
  have hgeo_lt : y ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, show (y ^ (2 : ℤ)) = y ^ 2 by norm_cast]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hgeo : Summable (fun k : ℕ ↦ (1 / (9 * y ^ 3)) * (y ^ (-2 : ℤ)) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hgeo_lt).mul_left _
  have htriv_sum : Summable (fun k : ℕ ↦
      y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) htriv_pt hgeo
  have htriv_le :
      (∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / (8 * y ^ 3) := by
    have hts := htriv_sum.tsum_le_tsum htriv_pt hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hgeo_lt] at hts
    refine hts.trans ?_
    have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
    have h1 : 1 - y ^ (-2 : ℤ) = (y ^ 2 - 1) / y ^ 2 := by
      rw [zpow_neg, show y ^ (2 : ℤ) = y ^ 2 by norm_cast]; field_simp [hy2_ne]
    rw [h1, inv_div]
    have hy2_sub_pos : 0 < y ^ 2 - 1 := by nlinarith
    have hden : 0 < 9 * y ^ 3 * (y ^ 2 - 1) := mul_pos (by positivity) hy2_sub_pos
    have h8 : 0 < 8 * y ^ 3 := by positivity
    rw [show 1 / (9 * y ^ 3) * (y ^ 2 / (y ^ 2 - 1)) = y ^ 2 / (9 * y ^ 3 * (y ^ 2 - 1)) by
        field_simp [hy0.ne', hy2_sub_pos.ne'],
      div_le_div_iff₀ hden h8]
    have hy2 : 9 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hzero_le :
      |(1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
            (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)| ≤
      3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y := by
    let g_lo : Nat.ExplicitPrimeAbundancy.zetaZeroSupport → ℝ := fun ρ ↦
      if |(ρ : ℂ).im| ≤ 9019 then
        ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2) / Real.sqrt y else 0
    let g_hi : Nat.ExplicitPrimeAbundancy.zetaZeroSupport → ℝ := fun ρ ↦
      if 9019 < |(ρ : ℂ).im| then
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0
    have hsum_lo : Summable g_lo := by
      refine summable_of_ne_finset_zero (s := Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs 9019)
        (fun ρ hρ ↦ ?_)
      rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff] at hρ
      simp [g_lo, hρ]
    have hsum_hi : Summable g_hi := by
      have hbase := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_norm_sq).mul_left 2
      refine Summable.of_nonneg_of_le (fun ρ ↦ by simp only [g_hi]; split_ifs <;> positivity)
        (fun ρ ↦ ?_) hbase
      simp only [g_hi]
      split_ifs with h
      · have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
          (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
        have hsq : ‖(ρ : ℂ)‖ ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have : (9019 : ℝ) ^ 2 ≤ (ρ : ℂ).im ^ 2 := by
            have := sq_le_sq' (by linarith) h.le; rwa [sq_abs] at this
          nlinarith [hre.1, hre.2]
        have hne : (ρ : ℂ) ≠ 0 := by intro hz; simp [hz] at hre
        calc (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2
            = 2 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (2 * (ρ : ℂ).im ^ 2)) := by
                ring
          _ ≤ 2 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
              gcongr
      · positivity
    have hpt : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        ‖(1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
            (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re))‖ ≤ g_lo ρ + g_hi ρ := by
      intro ρ
      have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
        (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
      have him_ne := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
        (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
      have hden1 : (ρ : ℂ).im ^ 2 ≤ ‖((ρ : ℂ) - 1) ^ 2‖ := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have hden2 : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ) ^ 2‖ := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; nlinarith
      have hre_le :
          |(((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)| ≤
            (y ^ ((ρ : ℂ).re - 1) + y ^ (-(ρ : ℂ).re)) / (ρ : ℂ).im ^ 2 := by
        calc |(((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
                (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)|
            ≤ ‖(y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
                (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2‖ +
                ‖(y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2‖ := norm_add_le _ _
          _ = y ^ ((ρ : ℂ).re - 1) / ‖((ρ : ℂ) - 1) ^ 2‖ +
                y ^ (-(ρ : ℂ).re) / ‖(ρ : ℂ) ^ 2‖ := by
              rw [norm_div, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
                Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
          _ ≤ y ^ ((ρ : ℂ).re - 1) / (ρ : ℂ).im ^ 2 + y ^ (-(ρ : ℂ).re) / (ρ : ℂ).im ^ 2 := by
              gcongr
          _ = (y ^ ((ρ : ℂ).re - 1) + y ^ (-(ρ : ℂ).re)) / (ρ : ℂ).im ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hlow : |(ρ : ℂ).im| ≤ 9019
      · have hrh := ExplicitPrimeAbundancy.riemannHypothesis_9019
          (riemannZeta_eq_zero_of_zetaZeroSupport ρ) hre.1 hlow
        have hsqrt : y ^ ((ρ : ℂ).re - 1) + y ^ (-(ρ : ℂ).re) = 2 / Real.sqrt y := by
          rw [hrh.1, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy0.le,
            ← Real.sqrt_eq_rpow]; ring
        simp only [g_lo, g_hi, hlow, ↓reduceIte, not_lt.mpr hlow, add_zero]
        calc (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              |(((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
                (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)|)
            ≤ (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
                ((2 / Real.sqrt y) / (ρ : ℂ).im ^ 2)) := by rw [← hsqrt]; gcongr
          _ = (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 / Real.sqrt y := by
              ring
      · have hhi : 9019 < |(ρ : ℂ).im| := lt_of_not_ge hlow
        have h1 : y ^ ((ρ : ℂ).re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith [hre.2])
        have h2 : y ^ (-(ρ : ℂ).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith [hre.1])
        have h12 : y ^ ((ρ : ℂ).re - 1) + y ^ (-(ρ : ℂ).re) ≤ 2 := by linarith
        simp only [g_lo, g_hi, hlow, ↓reduceIte, hhi, zero_add]
        calc (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              |(((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
                (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)|)
            ≤ (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
                ((y ^ ((ρ : ℂ).re - 1) + y ^ (-(ρ : ℂ).re)) / (ρ : ℂ).im ^ 2)) := by gcongr
          _ ≤ (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
                (2 / (ρ : ℂ).im ^ 2)) := by gcongr
          _ = (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2 := by ring
    have hsum_norm : Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
        ‖(1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
            (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re))‖) :=
      (Summable.of_norm_bounded (hsum_lo.add hsum_hi) hpt).norm
    have hnorm_le :
        ‖∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (1 / 2 : ℝ) * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re))‖ ≤
        ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport, (g_lo ρ + g_hi ρ) :=
      (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpt (hsum_lo.add hsum_hi))
    rw [← tsum_mul_left, ← Real.norm_eq_abs]
    refine hnorm_le.trans ?_
    rw [Summable.tsum_add hsum_lo hsum_hi]
    have hlo_eq : ∑' ρ, g_lo ρ =
        (∑ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs 9019,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / (ρ : ℂ).im ^ 2) / Real.sqrt y := by
      rw [tsum_eq_sum (s := Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs 9019) (fun ρ hρ ↦ by
        rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff] at hρ; simp [g_lo, hρ]),
        Finset.sum_div]
      refine Finset.sum_congr rfl (fun ρ hρ ↦ ?_)
      have hle := Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff.mp hρ
      simp [g_lo, hle]
    rw [hlo_eq]
    have h1 := div_le_div_of_nonneg_right low_zero_sum_le (Real.sqrt_nonneg y)
    have h2 := high_zero_sum_le
    linarith only [h1, h2]
  have htriv_nn : 0 ≤ ∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 :=
    tsum_nonneg (fun _ ↦ by positivity)
  calc |(∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)|
      ≤ |∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2| +
        |(1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re)| := abs_add_le _ _
    _ ≤ 1 / (8 * y ^ 3) + (3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y) := by
        rw [abs_of_nonneg htriv_nn]; linarith only [htriv_le, hzero_le]
    _ = 3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3) := by ring

end PaperLib.ArithmeticFunction
