module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Binomial-Power Tail Integrals, Laplace Transform Derivatives, and Alternating Laplace Comparison

This module establishes three analytic and measure-theoretic tools used in tail asymptotics and
Laplace-transform comparison arguments:

1. **Binomial-power tail integrals and Gauss hypergeometric evaluations (`Real`)**:
   - Sharp integrability threshold on `(A, ∞)` (`Real.integrableOn_one_div_one_add_rpow_Ioi` for
     `2 < α` and `0 < A`, paired with the critical divergence result
     `Real.not_integrableOn_one_div_one_add_Ioi` at `α = 2`).
   - Exact closed-form evaluation via Pfaff's Euler integral representation
     (`Real.integral_Ioi_one_div_one_add_rpow_eq_pfaff`) for `2 < α`, `0 < A`, and direct Euler
     evaluation (`Real.integral_Ioi_one_div_one_add_rpow_eq_ordinaryHypergeometric`) for `2 < α`,
     `1 < A`, together with explicit specializations at `α = 4`.
2. **Higher-order derivatives of Laplace transforms (`MeasureTheory`)**:
   - Moment-exponential integrability (`MeasureTheory.integrable_pow_mul_exp_neg_mul`),
     differentiation under the integral sign
     (`MeasureTheory.hasDerivAt_integral_pow_mul_exp_neg_mul`), and the `k`-th iterated derivative
     formula (`MeasureTheory.iteratedDeriv_integral_exp_neg_mul`) on `(0, ∞)` for nonnegative
     `P`-a.e. measurable functions on a finite measure space.
3. **Alternating-binomial Laplace comparison (`MeasureTheory`)**:
   - Monotonicity of the alternating binomial sum
     `∑ l ∈ Icc 1 m, C(m, l) (-1)^{l+1} E[e^{-l Y}]` under `P`-a.e. domination `0 ≤ Y₁ ≤ Y₂`
     (`MeasureTheory.sum_choose_alternating_integral_exp_le`).

## Main declarations

* `Real.integrableOn_one_div_one_add_rpow_Ioi`, `Real.not_integrableOn_one_div_one_add_Ioi`,
  `Real.integral_Ioi_one_div_one_add_rpow_eq_pfaff`,
  `Real.integral_Ioi_one_div_one_add_rpow_eq_ordinaryHypergeometric`.
* `MeasureTheory.integrable_pow_mul_exp_neg_mul`,
  `MeasureTheory.hasDerivAt_integral_pow_mul_exp_neg_mul`,
  `MeasureTheory.iteratedDeriv_integral_exp_neg_mul`.
* `MeasureTheory.sum_choose_alternating_integral_exp_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped Nat Topology

section Helpers

private lemma one_sub_one_div_one_add_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - 1 / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  rw [sub_nonneg, div_le_one h1t]
  linarith

private lemma one_sub_one_div_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    1 - 1 / (1 + t) ≤ t := by
  have h1t : 0 < 1 + t := by linarith
  have heq : 1 - 1 / (1 + t) = t / (1 + t) := by
    field_simp [h1t.ne']
    ring
  rw [heq]
  exact div_le_self ht (by linarith)

private lemma gamma_two_sub_div_gamma_one_sub {α : ℝ} (hα : 2 < α) :
    Real.Gamma (2 - 2 / α) / (Real.Gamma 1 * Real.Gamma (1 - 2 / α)) = 1 - 2 / α := by
  have h2a : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hpos : 0 < 1 - 2 / α := sub_pos.mpr h2a
  have hGpos : Real.Gamma (1 - 2 / α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [show (2 : ℝ) - 2 / α = (1 - 2 / α) + 1 by ring, Real.Gamma_add_one hpos.ne',
    Real.Gamma_one, one_mul]
  exact mul_div_cancel_right₀ (1 - 2 / α) hGpos

private lemma pow_mul_exp_neg_mul_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    x ^ k * Real.exp (-s * x) ≤ (2 / s) ^ k * (k ! : ℝ) := by
  let y : ℝ := (s / 2) * x
  have hy : 0 ≤ y := mul_nonneg (by positivity) hx
  have hpow : y ^ k ≤ (k ! : ℝ) * Real.exp y := by
    have hdiv := Real.pow_div_factorial_le_exp y hy k
    have hkpos : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
    rw [mul_comm]
    exact (div_le_iff₀ hkpos).mp hdiv
  have hyexp : y ^ k * Real.exp (-y) ≤ (k ! : ℝ) := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos y)).mpr hpow
  have hexp1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hsplit : x ^ k * Real.exp (-s * x) =
      (2 / s) ^ k * (y ^ k * Real.exp (-y)) * Real.exp (-y) := by
    have hmul : (2 / s) ^ k * y ^ k = x ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp [y]
      field_simp [hs.ne']
    have hexp_eq : Real.exp (-s * x) = Real.exp (-y) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]
      ring
    rw [hexp_eq, ← hmul]
    ring
  rw [hsplit]
  have h1 : (2 / s) ^ k * (y ^ k * Real.exp (-y)) ≤ (2 / s) ^ k * (k ! : ℝ) :=
    mul_le_mul_of_nonneg_left hyexp (by positivity)
  have h2 : (2 / s) ^ k * (y ^ k * Real.exp (-y)) * Real.exp (-y) ≤
      (2 / s) ^ k * (y ^ k * Real.exp (-y)) * 1 :=
    mul_le_mul_of_nonneg_left hexp1 (by positivity)
  linarith

private lemma sum_choose_alternating_pow_eq (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * x ^ l =
      1 - (1 - x) ^ m := by
  have hm0 : 0 < m + 1 := zero_lt_one.trans (Nat.lt_succ_of_le hm)
  have hbin : (1 - x) ^ m = ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * (-x) ^ l := by
    rw [sub_eq_add_neg, add_comm 1 (-x), add_pow (-x) 1 m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [Finset.sum_range_eq_add_Ico _ hm0, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, hIco] at hbin
  have hterm : ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-x) ^ l =
      -(∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) * x ^ l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) l]
    ring
  linarith

end Helpers

namespace Real

/-- For `2 < α` and `0 < A`, the binomial-power tail integrand `u ↦ 1 - 1 / (1 + u ^ (-(α / 2)))`
is integrable on `(A, ∞)`. -/
theorem integrableOn_one_div_one_add_rpow_Ioi {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    IntegrableOn (fun u : ℝ ↦ 1 - 1 / (1 + u ^ (-(α / 2)))) (Set.Ioi A) := by
  have hmajor : IntegrableOn (fun u : ℝ ↦ u ^ (-(α / 2))) (Set.Ioi A) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hA
  refine hmajor.mono' ?_ ?_
  · exact (measurable_const.sub (measurable_const.div
      (measurable_const.add (measurable_id.pow_const _)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hA.trans hu
    have hup : 0 ≤ u ^ (-(α / 2)) := rpow_nonneg hu0.le _
    rw [norm_of_nonneg (one_sub_one_div_one_add_nonneg hup)]
    exact one_sub_one_div_one_add_le hup

/-- At the critical exponent `α = 2`, the tail integrand `u ↦ 1 - 1 / (1 + u ^ (-1))` fails to be
integrable on `(A, ∞)` for every `0 ≤ A`. -/
theorem not_integrableOn_one_div_one_add_Ioi {A : ℝ} (hA : 0 ≤ A) :
    ¬ IntegrableOn (fun u : ℝ ↦ 1 - 1 / (1 + u ^ (-1 : ℝ))) (Set.Ioi A) := by
  intro hint
  let B : ℝ := A + 1
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hintB : IntegrableOn (fun u : ℝ ↦ 1 - 1 / (1 + u ^ (-1 : ℝ))) (Set.Ioi B) :=
    hint.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hminor : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 : ℝ)) (Set.Ioi B) := by
    refine hintB.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hB1.trans_lt hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [norm_of_nonneg (by positivity), rpow_neg_one]
    have h1u : 1 + u⁻¹ ≠ 0 := by positivity
    calc
      (1 / 2 : ℝ) * u⁻¹ = 1 / (2 * u) := by ring
      _ ≤ 1 / (u + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 - 1 / (1 + u⁻¹) := by
          field_simp [h1u, hu0.ne']
          ring
  have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioi B) := by
    have hmul : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * u ^ (-1 : ℝ))) (Set.Ioi B) :=
      hminor.const_mul (2 : ℝ)
    refine hmul.congr_fun (fun u _ ↦ by ring) measurableSet_Ioi
  have hlt : (-1 : ℝ) < -1 := (integrableOn_Ioi_rpow_iff hB0).mp hrpow
  exact (lt_irrefl (-1 : ℝ)) hlt

private lemma integral_Ioi_one_div_one_add_rpow_eq_euler {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∫ u in Set.Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))) =
      (2 / α) * A ^ (1 - α / 2) *
        ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + A ^ (-(α / 2)) * s)⁻¹ := by
  let f : ℝ → ℝ := fun s ↦ s ^ (-2 / α) * (1 + A ^ (-(α / 2)) * s)⁻¹
  let g : ℝ → ℝ := fun u ↦ (u / A) ^ (-(α / 2))
  let g' : ℝ → ℝ := fun u ↦ -(α / 2) * A⁻¹ * (u / A) ^ (-(α / 2) - 1)
  have hα0 : α ≠ 0 := by linarith
  have hsub : ∀ B : ℝ, A < B →
      (2 / α) * A ^ (1 - α / 2) * ∫ s in (g B)..1, f s =
        ∫ u in A..B, (1 - 1 / (1 + u ^ (-(α / 2)))) := by
    intro B hAB
    have hgA : g A = 1 := by simp [g, div_self hA.ne']
    have hf_cont : ContinuousOn f (g '' Set.uIcc A B) := by
      intro s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [Set.uIcc_of_le hAB.le] at hu
      have hu0 : 0 < u := hA.trans_le hu.1
      have hgu_pos : 0 < g u := rpow_pos_of_pos (div_pos hu0 hA) _
      have hden : 1 + A ^ (-(α / 2)) * g u ≠ 0 := by
        have hAz : 0 ≤ A ^ (-(α / 2)) := rpow_nonneg hA.le _
        positivity
      exact ((continuousAt_rpow_const (g u) (-2 / α) (Or.inl hgu_pos.ne')).mul
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀
          hden)).continuousWithinAt
    have hg_deriv : ∀ u ∈ Set.uIcc A B, HasDerivAt g (g' u) u := by
      intro u hu
      rw [Set.uIcc_of_le hAB.le] at hu
      have huA : 0 < u / A := div_pos (hA.trans_le hu.1) hA
      have hbase : HasDerivAt (fun x : ℝ ↦ x * A⁻¹) A⁻¹ u := by
        simpa using (hasDerivAt_id u).mul_const A⁻¹
      have hcomp := (hasDerivAt_rpow_const (p := -(α / 2)) (Or.inl huA.ne')).comp u hbase
      refine hcomp.congr_deriv ?_
      simp only [g', div_eq_mul_inv]
      ring
    have hg'_cont : ContinuousOn g' (Set.uIcc A B) := by
      intro u hu
      rw [Set.uIcc_of_le hAB.le] at hu
      have huA : 0 < u / A := div_pos (hA.trans_le hu.1) hA
      exact (continuousAt_const.mul
        ((continuousAt_id.div_const A).rpow_const (Or.inl huA.ne'))).continuousWithinAt
    have hcomp_int := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont
    simp only [Function.comp_apply] at hcomp_int
    rw [hgA, intervalIntegral.integral_symm (g B) 1] at hcomp_int
    have hint_eq : ∫ u in A..B, (1 - 1 / (1 + u ^ (-(α / 2)))) =
        ∫ u in A..B, -(2 / α) * A ^ (1 - α / 2) * (f (g u) * g' u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hAB.le] at hu
      have hu0 : 0 < u := hA.trans_le hu.1
      have huA : 0 < u / A := div_pos hu0 hA
      have hfg1 : g u ^ (-2 / α) = u / A := by
        dsimp [g]
        rw [← rpow_mul huA.le, show -(α / 2) * (-2 / α) = (1 : ℝ) by field_simp [hα0], rpow_one]
      have hfg2 : A ^ (-(α / 2)) * g u = u ^ (-(α / 2)) := by
        dsimp [g]
        rw [← mul_rpow hA.le huA.le, mul_div_cancel₀ u hA.ne']
      have hpow_uA : (u / A) * (u / A) ^ (-(α / 2) - 1) = (u / A) ^ (-(α / 2)) := by
        conv_lhs => arg 1; rw [← rpow_one (u / A)]
        rw [← rpow_add huA]
        congr 1
        ring
      have hA_cancel : A ^ (1 - α / 2) * A⁻¹ * (u / A) ^ (-(α / 2)) = u ^ (-(α / 2)) := by
        rw [div_rpow hu0.le hA.le, ← rpow_neg_one A]
        have hApow : A ^ (1 - α / 2) * A ^ (-1 : ℝ) / A ^ (-(α / 2)) = 1 := by
          rw [← rpow_add hA, div_eq_mul_inv, ← rpow_neg hA.le, ← rpow_add hA]
          have hexp : (1 - α / 2) + (-1 : ℝ) + -( -(α / 2) ) = 0 := by ring
          rw [hexp, rpow_zero]
        calc
          A ^ (1 - α / 2) * A ^ (-1 : ℝ) * (u ^ (-(α / 2)) / A ^ (-(α / 2)))
              = (A ^ (1 - α / 2) * A ^ (-1 : ℝ) / A ^ (-(α / 2))) * u ^ (-(α / 2)) := by ring
          _ = 1 * u ^ (-(α / 2)) := by rw [hApow]
          _ = u ^ (-(α / 2)) := one_mul _
      have hden : 1 + u ^ (-(α / 2)) ≠ 0 := by
        have hup : 0 ≤ u ^ (-(α / 2)) := rpow_nonneg hu0.le _
        positivity
      calc
        1 - 1 / (1 + u ^ (-(α / 2))) = u ^ (-(α / 2)) * (1 + u ^ (-(α / 2)))⁻¹ := by
            field_simp [hden]
            ring
        _ = -(2 / α) * (A ^ (1 - α / 2) * A⁻¹ * (u / A) ^ (-(α / 2))) *
              (-(α / 2)) * (1 + u ^ (-(α / 2)))⁻¹ := by
            rw [hA_cancel]
            field_simp [hα0]
        _ = -(2 / α) * A ^ (1 - α / 2) *
              (((u / A) * (1 + u ^ (-(α / 2)))⁻¹) *
                (-(α / 2) * A⁻¹ * (u / A) ^ (-(α / 2) - 1))) := by
            rw [← hpow_uA]
            ring
        _ = -(2 / α) * A ^ (1 - α / 2) * (f (g u) * g' u) := by
            dsimp [f, g']
            rw [hfg1, hfg2]
    rw [hint_eq, intervalIntegral.integral_const_mul, hcomp_int]
    ring
  have hf_int : IntervalIntegrable f volume 0 1 := by
    have h2a : -1 < -2 / α := by
      have hdiv : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
      rw [neg_div]
      linarith
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-2 / α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' h2a
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 + A ^ (-(α / 2)) * s)⁻¹) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      have hden : 1 + A ^ (-(α / 2)) * s ≠ 0 := by
        have hAz : 0 ≤ A ^ (-(α / 2)) := rpow_nonneg hA.le _
        have hs0 : 0 ≤ s := hs.1
        positivity
      exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀
        hden).continuousWithinAt
    exact hrpow.mul_continuousOn hcont
  have hf_ioc : IntegrableOn f (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf_int
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hdiv : Tendsto (fun B : ℝ ↦ B / A) atTop atTop :=
      Tendsto.atTop_div_const hA tendsto_id
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < α / 2)).comp hdiv
  have hint_lim : Tendsto (fun B : ℝ ↦ (2 / α) * A ^ (1 - α / 2) * ∫ s in (g B)..1, f s)
      atTop (𝓝 ((2 / α) * A ^ (1 - α / 2) * ∫ s in (0 : ℝ)..1, f s)) := by
    refine Tendsto.const_mul _ ?_
    have hdom : Tendsto (fun B : ℝ ↦ ∫ s in Set.Ioc 0 1, (Set.Ioc (g B) 1).indicator f s)
        atTop (𝓝 (∫ s in Set.Ioc 0 1, f s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
        (Filter.Eventually.of_forall fun B ↦
          hf_ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Filter.Eventually.of_forall fun B ↦
          ae_of_all _ fun s ↦ norm_indicator_le_norm_self f s)
        hf_ioc.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg_lim.eventually (gt_mem_nhds hs.1)] with B hB
      exact (Set.indicator_of_mem (s := Set.Ioc (g B) 1) ⟨hB, hs.2⟩ f).symm
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine hdom.congr' ?_
    filter_upwards [eventually_gt_atTop A] with B hAB
    have hBA1 : 1 < B / A := (one_lt_div hA).mpr hAB
    have hgB_pos : 0 < g B := rpow_pos_of_pos (zero_lt_one.trans hBA1) _
    have hgB_lt : g B < 1 := rpow_lt_one_of_one_lt_of_neg hBA1 (by linarith)
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
      (Set.Ioc_subset_Ioc_left hgB_pos.le), intervalIntegral.integral_of_le hgB_lt.le]
  have hioi_lim : Tendsto (fun B : ℝ ↦ ∫ u in A..B, (1 - 1 / (1 + u ^ (-(α / 2)))))
      atTop (𝓝 (∫ u in Set.Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))))) :=
    intervalIntegral_tendsto_integral_Ioi A (integrableOn_one_div_one_add_rpow_Ioi hα hA)
      tendsto_id
  have hev : (fun B : ℝ ↦ (2 / α) * A ^ (1 - α / 2) * ∫ s in (g B)..1, f s) =ᶠ[atTop]
      (fun B : ℝ ↦ ∫ u in A..B, (1 - 1 / (1 + u ^ (-(α / 2))))) := by
    filter_upwards [eventually_gt_atTop A] with B hAB
    exact hsub B hAB
  exact tendsto_nhds_unique hioi_lim (hint_lim.congr' hev)

/-- **Pfaff-type hypergeometric evaluation of the binomial-power tail integral**: for `2 < α` and
`0 < A`, setting `z = A ^ (-(α / 2))`,
`∫ u in Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))) =`
`(2 / (α - 2)) * A ^ (1 - α / 2) * (1 + z)⁻¹ * ₂F₁(1, 1; 2 - 2 / α; z / (1 + z))`. -/
theorem integral_Ioi_one_div_one_add_rpow_eq_pfaff {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∫ u in Set.Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))) =
      (2 / (α - 2)) * A ^ (1 - α / 2) * (1 + A ^ (-(α / 2)))⁻¹ *
        ordinaryHypergeometric (1 : ℝ) 1 (2 - 2 / α)
          (A ^ (-(α / 2)) / (1 + A ^ (-(α / 2)))) := by
  let z : ℝ := A ^ (-(α / 2))
  have hz_pos : 0 < z := rpow_pos_of_pos hA _
  have h1z_pos : 0 < 1 + z := by linarith
  have hzx_pos : 0 < z / (1 + z) := div_pos hz_pos h1z_pos
  have hzx_lt : z / (1 + z) < 1 := (div_lt_one h1z_pos).mpr (by linarith)
  have hzx_abs : |z / (1 + z)| < 1 := by
    rw [abs_of_pos hzx_pos]
    exact hzx_lt
  have hc1 : (1 : ℝ) < 2 - 2 / α := by
    have : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
    linarith
  have heuler := ordinaryHypergeometric_eq_euler_integral (1 : ℝ) zero_lt_one hc1 hzx_abs
  rw [show (2 - 2 / α) - (1 : ℝ) = 1 - 2 / α by ring, gamma_two_sub_div_gamma_one_sub hα] at heuler
  have hint_t : ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 - 2 / α) - 1) *
        (1 - (z / (1 + z)) * t) ^ (-1 : ℝ) =
      ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹ := by
    have hrew : ∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 - 2 / α) - 1) *
          (1 - (z / (1 + z)) * t) ^ (-1 : ℝ) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (-2 / α) * (1 - (z / (1 + z)) * t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_self, rpow_zero, one_mul, rpow_neg_one]
      congr 2
      ring
    rw [hrew]
    simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹) 1
  have hint_s : (1 + z)⁻¹ * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹ =
      ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have halg : (1 + z) * (1 - (z / (1 + z)) * (1 - s)) = 1 + z * s := by
      field_simp [h1z_pos.ne']
      ring
    have hinv : (1 - (z / (1 + z)) * (1 - s))⁻¹ * (1 + z)⁻¹ = (1 + z * s)⁻¹ := by
      rw [← mul_inv, mul_comm, halg]
    calc
      (1 + z)⁻¹ * (s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹)
          = s ^ (-2 / α) * ((1 - (z / (1 + z)) * (1 - s))⁻¹ * (1 + z)⁻¹) := by ring
      _ = s ^ (-2 / α) * (1 + z * s)⁻¹ := by rw [hinv]
  have hcoeff : (2 / (α - 2)) * (1 - 2 / α) = 2 / α := by
    have hα0 : α ≠ 0 := by linarith
    have hα2 : α - 2 ≠ 0 := by linarith
    field_simp [hα0, hα2]
  rw [integral_Ioi_one_div_one_add_rpow_eq_euler hα hA]
  change (2 / α) * A ^ (1 - α / 2) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹ =
    (2 / (α - 2)) * A ^ (1 - α / 2) * (1 + z)⁻¹ *
      ordinaryHypergeometric 1 1 (2 - 2 / α) (z / (1 + z))
  rw [heuler, hint_t]
  calc
    (2 / α) * A ^ (1 - α / 2) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹
        = (2 / (α - 2)) * (1 - 2 / α) * A ^ (1 - α / 2) *
            ((1 + z)⁻¹ * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹) := by
          rw [hcoeff, hint_s]
    _ = (2 / (α - 2)) * A ^ (1 - α / 2) * (1 + z)⁻¹ *
          ((1 - 2 / α) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 - (z / (1 + z)) * (1 - s))⁻¹) := by
          ring

/-- **Direct Euler-type hypergeometric evaluation of the binomial-power tail integral**: for
`2 < α` and `1 < A`,
`∫ u in Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))) =`
`(2 / (α - 2)) * A ^ (1 - α / 2) * ₂F₁(1, 1 - 2 / α; 2 - 2 / α; -(A ^ (-(α / 2))))`. -/
theorem integral_Ioi_one_div_one_add_rpow_eq_ordinaryHypergeometric
    {α A : ℝ} (hα : 2 < α) (hA : 1 < A) :
    ∫ u in Set.Ioi A, (1 - 1 / (1 + u ^ (-(α / 2)))) =
      (2 / (α - 2)) * A ^ (1 - α / 2) *
        ordinaryHypergeometric (1 : ℝ) (1 - 2 / α) (2 - 2 / α) (-(A ^ (-(α / 2)))) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  let z : ℝ := A ^ (-(α / 2))
  have hz_pos : 0 < z := rpow_pos_of_pos hA0 _
  have hz_lt : z < 1 := rpow_lt_one_of_one_lt_of_neg hA (by linarith)
  have hnz_abs : |-z| < 1 := by
    rw [abs_neg, abs_of_pos hz_pos]
    exact hz_lt
  have h12a : 0 < 1 - 2 / α := sub_pos.mpr ((div_lt_one (by linarith)).mpr hα)
  have hac : 1 - 2 / α < 2 - 2 / α := by linarith
  have heuler := ordinaryHypergeometric_eq_euler_integral (1 : ℝ) h12a hac hnz_abs
  have hgamma : Real.Gamma (2 - 2 / α) /
      (Real.Gamma (1 - 2 / α) * Real.Gamma ((2 - 2 / α) - (1 - 2 / α))) = 1 - 2 / α := by
    rw [show (2 - 2 / α) - (1 - 2 / α) = (1 : ℝ) by ring, mul_comm]
    exact gamma_two_sub_div_gamma_one_sub hα
  rw [hgamma] at heuler
  have hint_t : ∫ t in (0 : ℝ)..1, t ^ ((1 - 2 / α) - 1) *
        (1 - t) ^ ((2 - 2 / α) - (1 - 2 / α) - 1) * (1 - (-z) * t) ^ (-1 : ℝ) =
      ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (2 - 2 / α) - (1 - 2 / α) - 1 = (0 : ℝ) by ring, rpow_zero, mul_one,
      show (1 - 2 / α) - 1 = -2 / α by ring, rpow_neg_one]
    congr 2
    ring
  have hcoeff : (2 / (α - 2)) * (1 - 2 / α) = 2 / α := by
    have hα0 : α ≠ 0 := by linarith
    have hα2 : α - 2 ≠ 0 := by linarith
    field_simp [hα0, hα2]
  rw [integral_Ioi_one_div_one_add_rpow_eq_euler hα hA0, ordinaryHypergeometric_symm]
  change (2 / α) * A ^ (1 - α / 2) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹ =
    (2 / (α - 2)) * A ^ (1 - α / 2) *
      ordinaryHypergeometric (1 - 2 / α) 1 (2 - 2 / α) (-z)
  rw [heuler, hint_t]
  calc
    (2 / α) * A ^ (1 - α / 2) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹
        = (2 / (α - 2)) * (1 - 2 / α) * A ^ (1 - α / 2) *
            ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹ := by rw [hcoeff]
    _ = (2 / (α - 2)) * A ^ (1 - α / 2) *
          ((1 - 2 / α) * ∫ s in (0 : ℝ)..1, s ^ (-2 / α) * (1 + z * s)⁻¹) := by ring

/-- Concrete quartic specialization (`α = 4`, `A = 1`) evaluating both the tail integral
`∫ u in Ioi 1, (1 - 1 / (1 + u ^ (-2))) = π / 4` and `₂F₁(1, 1; 3/2; 1/2) = π / 2`. -/
theorem ordinaryHypergeometric_one_one_three_halves_one_half :
    ordinaryHypergeometric (1 : ℝ) 1 (3 / 2 : ℝ) (1 / 2 : ℝ) = Real.pi / 2 := by
  have hpfaff := integral_Ioi_one_div_one_add_rpow_eq_pfaff (α := 4) (A := 1)
    (by norm_num) zero_lt_one
  have hint_eq : ∫ u in Set.Ioi (1 : ℝ), (1 - 1 / (1 + u ^ (-(4 / 2 : ℝ)))) =
      ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu
    have hpow : u ^ (-(4 / 2 : ℝ)) = (u ^ 2)⁻¹ := by
      rw [show -(4 / 2 : ℝ) = (-2 : ℤ) by norm_num, rpow_intCast, zpow_neg, zpow_two, ← sq]
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have h1u' : 1 + (u ^ 2)⁻¹ ≠ 0 := by positivity
    rw [hpow]
    field_simp [h1u, h1u', hu0.ne']
    ring
  have harctan : ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2)⁻¹ = Real.pi / 4 := by
    have hlim : Tendsto (fun B : ℝ ↦ ∫ u in (1 : ℝ)..B, (1 + u ^ 2)⁻¹)
        atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2)⁻¹)) :=
      intervalIntegral_tendsto_integral_Ioi 1 integrable_inv_one_add_sq.integrableOn tendsto_id
    have harctan_lim : Tendsto (fun B : ℝ ↦ Real.arctan B - Real.arctan 1)
        atTop (𝓝 (Real.pi / 2 - Real.arctan 1)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub tendsto_const_nhds
    have heq : (fun B : ℝ ↦ ∫ u in (1 : ℝ)..B, (1 + u ^ 2)⁻¹) =
        (fun B : ℝ ↦ Real.arctan B - Real.arctan 1) := by
      ext B
      simp
    rw [heq] at hlim
    have hval := tendsto_nhds_unique hlim harctan_lim
    rw [Real.arctan_one] at hval
    linarith
  rw [hint_eq, harctan] at hpfaff
  norm_num at hpfaff
  linarith

end Real

namespace MeasureTheory

/-- For any nonnegative `P`-a.e. measurable function `X` on a finite measure space, every
moment-exponential product `X ^ k * exp (-s * X)` is `P`-integrable for `0 < s`. -/
theorem integrable_pow_mul_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω ↦ X ω ^ k * Real.exp (-s * X ω)) P := by
  refine (integrable_const ((2 / s) ^ k * (k ! : ℝ))).mono'
    ((hXm.pow_const k).mul (hXm.const_mul (-s)).exp).aestronglyMeasurable ?_
  filter_upwards [hX0] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hω k) (Real.exp_pos _).le)]
  exact pow_mul_exp_neg_mul_le hω hs k

/-- Differentiation under the integral sign for `t ↦ ∫ ω, X ω ^ k * exp (-t * X ω) ∂P` at any
`s > 0`. -/
theorem hasDerivAt_integral_pow_mul_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ ∫ ω, X ω ^ k * Real.exp (-t * X ω) ∂P)
      (-(∫ ω, X ω ^ (k + 1) * Real.exp (-s * X ω) ∂P)) s := by
  let F : ℝ → Ω → ℝ := fun t ω ↦ X ω ^ k * Real.exp (-t * X ω)
  let F' : ℝ → Ω → ℝ := fun t ω ↦ -(X ω ^ (k + 1) * Real.exp (-t * X ω))
  let bound : Ω → ℝ := fun _ ↦ (4 / s) ^ (k + 1) * ((k + 1)! : ℝ)
  have hs2 : 0 < s / 2 := half_pos hs
  have hF_meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) P := by
    filter_upwards [Metric.ball_mem_nhds s hs2] with t ht
    have ht0 : 0 < t := by
      have := abs_lt.mp (Metric.mem_ball.mp ht)
      linarith
    exact (integrable_pow_mul_exp_neg_mul hXm hX0 k ht0).aestronglyMeasurable
  have hF_int : Integrable (F s) P := integrable_pow_mul_exp_neg_mul hXm hX0 k hs
  have hF'_meas : AEStronglyMeasurable (F' s) P :=
    (integrable_pow_mul_exp_neg_mul hXm hX0 (k + 1) hs).neg.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball s (s / 2), ‖F' t ω‖ ≤ bound ω := by
    filter_upwards [hX0] with ω hω t ht
    have ht_gt : s / 2 < t := by
      have := abs_lt.mp (Metric.mem_ball.mp ht)
      linarith
    have hnonneg : 0 ≤ X ω ^ (k + 1) * Real.exp (-t * X ω) :=
      mul_nonneg (pow_nonneg hω (k + 1)) (Real.exp_pos _).le
    rw [Real.norm_of_nonpos (neg_nonpos.mpr hnonneg), neg_neg]
    have hexp_le : Real.exp (-t * X ω) ≤ Real.exp (-(s / 2) * X ω) := by
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hω
    calc
      X ω ^ (k + 1) * Real.exp (-t * X ω)
          ≤ X ω ^ (k + 1) * Real.exp (-(s / 2) * X ω) :=
            mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hω (k + 1))
      _ ≤ (2 / (s / 2)) ^ (k + 1) * ((k + 1)! : ℝ) :=
            pow_mul_exp_neg_mul_le hω hs2 (k + 1)
      _ = bound ω := by
          dsimp [bound]
          congr 2
          ring
  have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball s (s / 2), HasDerivAt (fun t ↦ F t ω) (F' t ω) t := by
    refine ae_of_all P fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ -u * X ω) (-X ω) t := by
      simpa using (hasDerivAt_id t).neg.mul_const (X ω)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * X ω))
        (Real.exp (-t * X ω) * (-X ω)) t := hlin.exp
    refine (hexp.const_mul (X ω ^ k)).congr_deriv ?_
    dsimp [F']
    rw [pow_succ]
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hs2)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  simpa [F, F', integral_neg] using hderiv

/-- For any nonnegative `P`-a.e. measurable function `X` on a finite measure space, the `k`-th
iterated derivative of its Laplace transform `t ↦ ∫ ω, exp (-t * X ω) ∂P` at `s > 0` equals
`(-1) ^ k * ∫ ω, X ω ^ k * exp (-s * X ω) ∂P`. -/
theorem iteratedDeriv_integral_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (fun t ↦ ∫ ω, Real.exp (-t * X ω) ∂P) s =
      (-1 : ℝ) ^ k * ∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂P := by
  induction k generalizing s with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * ∫ ω, X ω ^ k * Real.exp (-t * X ω) ∂P
    have hev : iteratedDeriv k (fun t ↦ ∫ ω, Real.exp (-t * X ω) ∂P) =ᶠ[𝓝 s] g := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hg : HasDerivAt g
        ((-1 : ℝ) ^ k * -(∫ ω, X ω ^ (k + 1) * Real.exp (-s * X ω) ∂P)) s :=
      (hasDerivAt_integral_pow_mul_exp_neg_mul hXm hX0 k hs).const_mul ((-1 : ℝ) ^ k)
    rw [hg.deriv, pow_succ]
    ring

/-- **Alternating-binomial Laplace comparison**: if `0 ≤ Y₁ ≤ Y₂` `P`-a.e. on a finite measure
space and `1 ≤ m`, then
`∑ l ∈ Icc 1 m, C(m, l) (-1)^{l + 1} ∫ exp (-l Y₂) ∂P ≤`
`∑ l ∈ Icc 1 m, C(m, l) (-1)^{l + 1} ∫ exp (-l Y₁) ∂P`. -/
theorem sum_choose_alternating_integral_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y₁ Y₂ : Ω → ℝ} (hY₁m : AEMeasurable Y₁ P)
    (hY₂m : AEMeasurable Y₂ P) (hY₁0 : 0 ≤ᵐ[P] Y₁) (hY₁₂ : Y₁ ≤ᵐ[P] Y₂)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
        ∫ ω, Real.exp (-(l : ℝ) * Y₂ ω) ∂P ≤
      ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
        ∫ ω, Real.exp (-(l : ℝ) * Y₁ ω) ∂P := by
  have hY₂0 : 0 ≤ᵐ[P] Y₂ := hY₁0.trans hY₁₂
  have hrewrite : ∀ (Y : Ω → ℝ), AEMeasurable Y P → (0 ≤ᵐ[P] Y) →
      ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
          ∫ ω, Real.exp (-(l : ℝ) * Y ω) ∂P =
        ∫ ω, (1 - (1 - Real.exp (-Y ω)) ^ m) ∂P := by
    intro Y hYm hY0
    have hint_l : ∀ l ∈ Finset.Icc 1 m,
        Integrable (fun ω ↦ (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
          Real.exp (-(l : ℝ) * Y ω)) P := by
      intro l hl
      have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Finset.mem_Icc.mp hl).1
      simpa using (integrable_pow_mul_exp_neg_mul hYm hY0 0 hlpos).const_mul
        ((m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1))
    have hsum_eq : ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
          ∫ ω, Real.exp (-(l : ℝ) * Y ω) ∂P =
        ∫ ω, ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * (-1 : ℝ) ^ (l + 1) *
          Real.exp (-(l : ℝ) * Y ω) ∂P := by
      rw [integral_finsetSum (Finset.Icc 1 m) hint_l]
      refine Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).symm
    rw [hsum_eq]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hexp : ∀ l : ℕ, Real.exp (-(l : ℝ) * Y ω) = Real.exp (-Y ω) ^ l := by
      intro l
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [hexp]
    exact sum_choose_alternating_pow_eq (Real.exp (-Y ω)) hm
  rw [hrewrite Y₂ hY₂m hY₂0, hrewrite Y₁ hY₁m hY₁0]
  have hint_comp : ∀ (Y : Ω → ℝ), AEMeasurable Y P → (0 ≤ᵐ[P] Y) →
      Integrable (fun ω ↦ 1 - (1 - Real.exp (-Y ω)) ^ m) P := by
    intro Y hYm hY0
    have hmeas : AEMeasurable (fun ω ↦ 1 - (1 - Real.exp (-Y ω)) ^ m) P :=
      aemeasurable_const.sub ((aemeasurable_const.sub hYm.neg.exp).pow_const m)
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hY0] with ω hω
    have hexp0 : 0 ≤ Real.exp (-Y ω) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-Y ω) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
    have hsub0 : 0 ≤ 1 - Real.exp (-Y ω) := sub_nonneg.mpr hexp1
    have hsub1 : 1 - Real.exp (-Y ω) ≤ 1 := by linarith
    have hpow0 : 0 ≤ (1 - Real.exp (-Y ω)) ^ m := pow_nonneg hsub0 m
    have hpow1 : (1 - Real.exp (-Y ω)) ^ m ≤ 1 := pow_le_one₀ hsub0 hsub1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hpow1)]
    linarith
  refine integral_mono_ae (hint_comp Y₂ hY₂m hY₂0) (hint_comp Y₁ hY₁m hY₁0) ?_
  filter_upwards [hY₁0, hY₁₂] with ω hω1 hω12
  have hexp_le : Real.exp (-Y₂ ω) ≤ Real.exp (-Y₁ ω) := Real.exp_le_exp.mpr (neg_le_neg hω12)
  have h1_nonneg : 0 ≤ 1 - Real.exp (-Y₁ ω) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω1))
  have h1_le_2 : 1 - Real.exp (-Y₁ ω) ≤ 1 - Real.exp (-Y₂ ω) := sub_le_sub_left hexp_le 1
  have hpow_le : (1 - Real.exp (-Y₁ ω)) ^ m ≤ (1 - Real.exp (-Y₂ ω)) ^ m :=
    pow_le_pow_left₀ h1_nonneg h1_le_2 m
  exact sub_le_sub_left hpow_le 1

/-- Evaluation of the higher-order Laplace derivatives on a Dirac point mass at `2`. -/
theorem iteratedDeriv_dirac_two_exp_neg_mul (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (fun t : ℝ ↦ ∫ _ : ℝ, Real.exp (-t * (2 : ℝ)) ∂Measure.dirac 0) s =
      (-2 : ℝ) ^ k * Real.exp (-2 * s) := by
  have hXm : AEMeasurable (fun _ : ℝ ↦ (2 : ℝ)) (Measure.dirac (0 : ℝ)) :=
    measurable_const.aemeasurable
  have hX0 : 0 ≤ᵐ[Measure.dirac (0 : ℝ)] (fun _ : ℝ ↦ (2 : ℝ)) :=
    ae_of_all _ fun _ ↦ by norm_num
  rw [iteratedDeriv_integral_exp_neg_mul hXm hX0 k hs]
  simp only [integral_dirac]
  rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow]
  ring_nf

/-- Specialization of the alternating-binomial Laplace comparison to Dirac point masses at
`1` and `2` (`m = 2`), yielding `2 * exp (-2) - exp (-4) ≤ 2 * exp (-1) - exp (-2)`. -/
theorem two_mul_exp_neg_two_sub_exp_neg_four_le :
    2 * Real.exp (-2) - Real.exp (-4) ≤ 2 * Real.exp (-1) - Real.exp (-2) := by
  let P : Measure ℝ := Measure.dirac 0
  have hle := sum_choose_alternating_integral_exp_le (P := P) (Y₁ := fun _ ↦ (1 : ℝ))
    (Y₂ := fun _ ↦ (2 : ℝ)) measurable_const.aemeasurable measurable_const.aemeasurable
    (ae_of_all P fun _ ↦ zero_le_one) (ae_of_all P fun _ ↦ one_le_two) (m := 2) (by norm_num)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc] at hle
  simp only [P, integral_dirac, Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, Finset.sum_singleton] at hle
  norm_num at hle
  linarith

end MeasureTheory

end
