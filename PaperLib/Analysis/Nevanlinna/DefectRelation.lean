module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Complex.TumuraClunie.Clunie
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Nevanlinna's Second Main Theorem and the Rationality Criterion

This module establishes Nevanlinna's Second Main Theorem on `ℂ` in its general, finite-order, and
transcendental forms, together with the Nevanlinna characteristic criterion for rational functions.

1. **Constancy and order-finiteness**: meromorphic functions with codiscretely vanishing derivative
   are codiscretely constant (`exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero`),
   and non-codiscretely-zero meromorphic functions have finite meromorphic order everywhere
   (`meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero`).
2. **Ramification counting inequalities**: exact pole-truncation identity for `deriv f`
   (`logCounting_deriv_top_sub_logCounting_top_le`) and the ramification-zero bound
   (`sum_logCounting_sub_truncatedLogCounting_le_deriv_zero`).
3. **Nevanlinna's Second Main Theorem**:
   - general meromorphic form outside a finite-measure exceptional set (`second_main_theorem`);
   - unconditional finite-order form (`second_main_theorem_of_isFiniteNevanlinnaOrder`);
   - transcendental small-error form (`second_main_theorem_of_isTranscendental`).
4. **Polynomial and rational characterizations**: entire functions with `T(r, f) = O(log r)` are
   polynomials (`exists_polynomial_of_isBigO_characteristic_log`), and meromorphic functions satisfy
   `T(r, f) = O(log r)` if and only if they are rational
   (`isRationalFunction_of_isBigO_characteristic_log`,
   `isRationalFunction_iff_isBigO_characteristic_log`).

## Main declarations

* `ValueDistribution.exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero`
* `ValueDistribution.meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero`
* `ValueDistribution.logCounting_deriv_top_sub_logCounting_top_le`
* `ValueDistribution.sum_logCounting_sub_truncatedLogCounting_le_deriv_zero`
* `ValueDistribution.second_main_theorem`
* `ValueDistribution.second_main_theorem_of_isFiniteNevanlinnaOrder`
* `ValueDistribution.second_main_theorem_of_isTranscendental`
* `ValueDistribution.exists_polynomial_of_isBigO_characteristic_log`
* `ValueDistribution.isRationalFunction_of_isBigO_characteristic_log`
* `ValueDistribution.isRationalFunction_iff_isBigO_characteristic_log`
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: Constancy, Order Finiteness, and Ramification Counting -/

/-- A meromorphic function on `ℂ` whose derivative vanishes codiscretely is codiscretely
constant. -/
theorem exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) (hd : deriv f =ᶠ[codiscrete ℂ] 0) :
    ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  have hord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hlt
    lift meromorphicOrderAt f z to ℤ using hlt.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hlt
    have hd_ord : meromorphicOrderAt (deriv f) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn.symm
    have hd_top : meromorphicOrderAt (deriv f) z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd z)
    rw [hd_top] at hd_ord
    exact WithTop.top_ne_coe hd_ord
  let g : ℂ → ℂ := toMeromorphicNFOn f univ
  have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hdiv_nn : 0 ≤ divisor g univ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      divisor_of_toMeromorphicNFOn hf.meromorphicOn,
      divisor_apply hf.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hord_nn z)
  have hg_an : AnalyticOnNhd ℂ g univ := hg_nf.divisor_nonneg_iff_analyticOnNhd.mp hdiv_nn
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
  have hdg_zero : ∀ z : ℂ, deriv g z = 0 := fun z ↦ by
    have hdg_nhds : deriv g =ᶠ[𝓝[≠] z] 0 :=
      (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).nhdsNE_deriv.trans
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd z)
    have hcont : ContinuousAt (deriv g) z := (hg_an z (mem_univ z)).deriv.continuousAt
    have : NeBot (𝓝[≠] z) := inferInstance
    exact tendsto_nhds_unique hcont.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hdg_nhds.symm)
  refine ⟨g 0, ?_⟩
  have hfg : f =ᶠ[codiscrete ℂ] g := by
    change f =ᶠ[codiscreteWithin univ] g
    exact toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  exact hfg.mono fun z hz ↦ hz.trans (is_const_of_deriv_eq_zero hg_diff hdg_zero z 0)

/-- A meromorphic function on `ℂ` that does not vanish codiscretely has finite meromorphic order
at every point of `ℂ`. -/
theorem meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

private lemma divisor_negPart_deriv_eq {f : ℂ → ℂ} (hf : Meromorphic f) :
    (divisor (deriv f) univ)⁻ = (divisor f univ)⁻ + (divisor f univ)⁻.truncate₁ := by
  ext z
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.negPart_apply,
    Function.locallyFinsuppWithin.truncate_apply,
    Function.locallyFinsuppWithin.negPart_apply]
  rcases le_or_gt 0 (meromorphicOrderAt f z) with h0 | hneg
  · obtain ⟨g, hga, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp h0
    have hdf_nn : 0 ≤ meromorphicOrderAt (deriv f) z :=
      (meromorphicOrderAt_congr hfg.nhdsNE_deriv).symm ▸ hga.deriv.meromorphicOrderAt_nonneg
    have hdf_div : 0 ≤ divisor (deriv f) univ z := by
      rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hdf_nn
    have hf_div : 0 ≤ divisor f univ z := by
      rw [hf.meromorphicOn.divisor_apply (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr h0
    simp only [negPart_def, max_eq_right (neg_nonpos.mpr hdf_div),
      max_eq_right (neg_nonpos.mpr hf_div)]
    norm_num
  · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have hn_lt : n < 0 := by simpa [← hn] using hneg
    have hdord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_lt.ne) hn.symm
    rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z), hdord,
      hf.meromorphicOn.divisor_apply (mem_univ z), ← hn]
    simp only [WithTop.untop₀_coe, negPart_def]
    omega

/-- Pole-counting inequality for the first derivative:
`logCounting (deriv f) ⊤ r - logCounting f ⊤ r ≤ truncatedLogCounting f ⊤ r` for any `r : ℝ`. -/
theorem logCounting_deriv_top_sub_logCounting_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    {r : ℝ} :
    logCounting (deriv f) ⊤ r - logCounting f ⊤ r ≤ truncatedLogCounting f ⊤ r := by
  have heq : logCounting (deriv f) ⊤ r = logCounting f ⊤ r + truncatedLogCounting f ⊤ r := by
    rw [logCounting_top, logCounting_top, truncatedLogCounting_top, divisor_negPart_deriv_eq hf,
      map_add, Pi.add_apply]
  linarith

private lemma eventuallyEq_codiscrete_sub_const_zero_of_ne {f : ℂ → ℂ}
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : ℂ) :
    ¬ ((fun w ↦ f w - a) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
  hne ⟨a, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩

/-- Ramification-zero bound: for a nonconstant meromorphic function `f : ℂ → ℂ`,
any finite set `s : Finset ℂ`, and `1 ≤ r`,
`∑ a ∈ s, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r`. -/
theorem sum_logCounting_sub_truncatedLogCounting_le_deriv_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ∑ a ∈ s, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r := by
  classical
  let D : ℂ → Function.locallyFinsupp ℂ ℤ := fun a ↦
    (divisor (f · - a) univ)⁺ - (divisor (f · - a) univ)⁺.truncate₁
  have hdiv_le : ∑ a ∈ s, D a ≤ (divisor (deriv f) univ)⁺ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    have hD_nonneg (a : ℂ) : 0 ≤ D a z := by
      simp only [D, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
        Function.locallyFinsuppWithin.truncate_apply, sub_nonneg]
      exact min_le_left _ _
    have hD_zero_of_le {a : ℂ} (h0 : (divisor (f · - a) univ)⁺ z ≤ 0) : D a z = 0 := by
      have hnn : 0 ≤ (divisor (f · - a) univ)⁺ z := by
        rw [Function.locallyFinsuppWithin.posPart_apply]
        exact posPart_nonneg _
      have heq0 : (divisor (f · - a) univ)⁺ z = 0 := le_antisymm h0 hnn
      simp [D, heq0]
    have htend {a : ℂ} (hpos : 0 < (divisor (f · - a) univ)⁺ z) :
        Tendsto f (𝓝[≠] z) (𝓝 a) ∧
          ∃ n : ℤ, 0 < n ∧ meromorphicOrderAt (f · - a) z = n := by
      have hf_sub : Meromorphic (fun w ↦ f w - a) := hf.sub (Meromorphic.const a)
      have hne_sub : ¬ ((fun w ↦ f w - a) =ᶠ[codiscrete ℂ] 0) :=
        eventuallyEq_codiscrete_sub_const_zero_of_ne hne a
      have hntop : meromorphicOrderAt (f · - a) z ≠ ⊤ :=
        meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf_sub hne_sub z
      lift meromorphicOrderAt (f · - a) z to ℤ using hntop with n hn
      have hdiv_pos : 0 < divisor (f · - a) univ z := by
        have h1 : (divisor (f · - a) univ)⁺ z = max (divisor (f · - a) univ z) 0 := rfl
        omega
      rw [divisor_apply hf_sub.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe] at hdiv_pos
      have hord_pos : 0 < meromorphicOrderAt (f · - a) z := by
        rw [← hn]; exact WithTop.coe_pos.mpr hdiv_pos
      have ht0 : Tendsto (fun w ↦ f w - a) (𝓝[≠] z) (𝓝 0) :=
        tendsto_zero_of_meromorphicOrderAt_pos hord_pos
      refine ⟨?_, n, hdiv_pos, rfl⟩
      simpa using ht0.add_const a
    by_cases hex : ∃ a ∈ s, 0 < (divisor (f · - a) univ)⁺ z
    · obtain ⟨a₀, ha₀s, ha₀_pos⟩ := hex
      obtain ⟨ht_a₀, n, hn_pos, hn_ord⟩ := htend ha₀_pos
      have : NeBot (𝓝[≠] z) := inferInstance
      have hother : ∀ b ∈ s, b ≠ a₀ → D b z = 0 := fun b _ hba ↦ by
        apply hD_zero_of_le
        by_contra! hpos
        obtain ⟨ht_b, _⟩ := htend hpos
        exact hba (tendsto_nhds_unique ht_b ht_a₀)
      rw [Finset.sum_eq_single_of_mem a₀ ha₀s hother]
      have hf_sub : Meromorphic (fun w ↦ f w - a₀) := hf.sub (Meromorphic.const a₀)
      have hDa₀ : D a₀ z = n - 1 := by
        have hpos_val : (divisor (f · - a₀) univ)⁺ z = n := by
          rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply hf_sub.meromorphicOn (mem_univ z), hn_ord, WithTop.untop₀_coe,
            max_eq_left hn_pos.le]
        simp only [D, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
          Function.locallyFinsuppWithin.truncate_apply, hpos_val]
        omega
      have hdf_ord : meromorphicOrderAt (deriv f) z = ((n - 1 : ℤ) : WithTop ℤ) := by
        rw [← deriv_sub_const_fun a₀]
        exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_pos.ne') hn_ord
      have hdf_val : (divisor (deriv f) univ)⁺ z = n - 1 := by
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_apply hf.deriv.meromorphicOn (mem_univ z), hdf_ord, WithTop.untop₀_coe,
          max_eq_left (by omega)]
      rw [hDa₀, hdf_val]
    · push Not at hex
      have hzero : ∑ a ∈ s, D a z = 0 :=
        Finset.sum_eq_zero fun a ha ↦ hD_zero_of_le (hex a ha)
      rw [hzero, Function.locallyFinsuppWithin.posPart_apply]
      exact posPart_nonneg _
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [map_sum, Finset.sum_apply] at hlog
  refine le_trans ?_ (by simpa only [logCounting_zero] using hlog)
  refine Finset.sum_le_sum fun a _ ↦ le_of_eq ?_
  simp only [D, map_sub, Pi.sub_apply, logCounting_coe, truncatedLogCounting_coe]

/-! ### Section 2: Nevanlinna's Second Main Theorem -/

private lemma second_main_theorem_raw {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
        ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r +
          proximity (logDeriv f) ⊤ r +
            ∑ a ∈ s, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r + C := by
  have hf_ne0 : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hne ⟨0, h0⟩
  have hdf_ne0 : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := fun hd0 ↦
    hne (exists_const_eventuallyEq_codiscrete_of_deriv_eventuallyEq_zero hf hd0)
  have hord_df : ∀ z : ℂ, meromorphicOrderAt (deriv f) z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf.deriv hdf_ne0
  obtain ⟨C₀, hsep⟩ := Real.exists_sum_posLog_inv_norm_sub_le s
  let C₁ : ℝ :=
    max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let K : ℂ → ℝ := fun a ↦
    max |Real.log ‖f 0 - a‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖| +
        (Real.posLog ‖a‖ + Real.log 2)
  have hK_nn (a : ℂ) : 0 ≤ K a :=
    add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
      (add_nonneg posLog_nonneg (Real.log_nonneg one_le_two))
  let Ctot : ℝ := (∑ a ∈ s, K a) + max C₀ 0 + Real.log (s.card : ℝ) + C₁
  have hlog_card_nn : 0 ≤ Real.log (s.card : ℝ) := by
    by_cases h0 : s.card = 0
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0))
  have hCtot_nn : 0 ≤ Ctot := by
    have hC₁_nn : 0 ≤ C₁ := le_trans (abs_nonneg _) (le_max_left _ _)
    exact add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ ↦ hK_nn a)
      (le_max_right C₀ 0)) hlog_card_nn) hC₁_nn
  refine ⟨Ctot, hCtot_nn, fun r hr1 ↦ ?_⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  let G : ℂ → ℂ := fun z ↦ ∑ a ∈ s, (f z - a)⁻¹
  have hG_mero : Meromorphic G :=
    Meromorphic.fun_sum fun a _ ↦ (hf.sub (Meromorphic.const a)).inv
  have hsum_prox_le : ∑ a ∈ s, proximity f a r ≤ proximity G ⊤ r + max C₀ 0 := by
    have hint_a (a : ℂ) (_ : a ∈ s) :
        CircleIntegrable (fun z ↦ Real.posLog ‖f z - a‖⁻¹) 0 r := by
      simpa only [Pi.inv_apply, Pi.sub_apply, norm_inv] using
        (hf.sub (Meromorphic.const a)).inv.meromorphicOn.circleIntegrable_posLog_norm
          (c := 0) (R := r)
    have hint_G : CircleIntegrable (fun z ↦ Real.posLog ‖G z‖) 0 r :=
      hG_mero.meromorphicOn.circleIntegrable_posLog_norm
    have havg := circleAverage_mono (CircleIntegrable.sum s hint_a)
      (hint_G.add (circleIntegrable_const (max C₀ 0) 0 r))
      fun z _ ↦ by
        simpa only [Finset.sum_apply, Pi.add_apply] using
          (hsep (f z)).trans (add_le_add_right (le_max_left C₀ 0) _)
    simp only [proximity_coe, proximity_top]
    rw [← circleAverage_sum hint_a]
    rw [circleAverage_add hint_G (circleIntegrable_const (max C₀ 0) 0 r),
      circleAverage_const] at havg
    simpa only [Finset.sum_apply] using havg
  let H : ℂ → ℂ := ∑ a ∈ s, logDeriv (fun w ↦ f w - a)
  have hH_mero : Meromorphic H :=
    Meromorphic.sum fun a _ ↦ (hf.sub (Meromorphic.const a)).logDeriv
  have hH_eq (z : ℂ) : H z = deriv f z * G z := by
    simp only [H, G, Finset.sum_apply, logDeriv_apply, deriv_sub_const, div_eq_mul_inv,
      Finset.mul_sum]
  have hG_fac : G =ᶠ[codiscrete ℂ] H * (deriv f)⁻¹ := by
    filter_upwards [hf.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hord_df z] with z hz
    rw [Pi.mul_apply, Pi.inv_apply, hH_eq z, mul_comm (deriv f z), mul_assoc,
      mul_inv_cancel₀ hz, mul_one]
  have hprox_G : proximity G ⊤ r ≤ proximity H ⊤ r + proximity (deriv f) 0 r := by
    rw [proximity_congr_codiscrete hG_fac hr0, ← proximity_inv]
    exact proximity_mul_top_le hH_mero hf.deriv.inv r
  have hprox_H : proximity H ⊤ r ≤
      ∑ a ∈ s, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r + Real.log (s.card : ℝ) := by
    simpa only [Finset.sum_apply, Pi.add_apply] using
      proximity_sum_top_le s (fun a ↦ logDeriv (fun w ↦ f w - a))
        (fun a _ ↦ (hf.sub (Meromorphic.const a)).logDeriv) r
  have hprox_df0 : proximity (deriv f) 0 r ≤
      proximity (logDeriv f) ⊤ r + proximity f ⊤ r +
        logCounting (deriv f) ⊤ r - logCounting (deriv f) 0 r + C₁ := by
    have hfmt : characteristic (deriv f)⁻¹ ⊤ r ≤ characteristic (deriv f) ⊤ r + C₁ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf.deriv (R := r))).1]
    have hprox_df : proximity (deriv f) ⊤ r ≤ proximity (logDeriv f) ⊤ r + proximity f ⊤ r :=
      proximity_deriv_top_le hf hr0
    have hTinv : characteristic (deriv f)⁻¹ ⊤ r =
        proximity (deriv f) 0 r + logCounting (deriv f) 0 r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv]
    have hTdf : characteristic (deriv f) ⊤ r =
        proximity (deriv f) ⊤ r + logCounting (deriv f) ⊤ r := rfl
    linarith
  have hfmt_a (a : ℂ) : characteristic f ⊤ r ≤ proximity f a r + logCounting f a r + K a := by
    have h1 : characteristic (fun w ↦ f w - a) ⊤ r - characteristic (fun w ↦ f w - a)⁻¹ ⊤ r ≤
        max |Real.log ‖f 0 - a‖|
          |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖| :=
      (abs_le.mp (characteristic_sub_characteristic_inv_le (hf.sub (Meromorphic.const a))
        (R := r))).2
    have h2 : characteristic f ⊤ r - characteristic (fun w ↦ f w - a) ⊤ r ≤
        Real.posLog ‖a‖ + Real.log 2 :=
      (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf)).2
    have hca : characteristic f a r = characteristic (fun w ↦ f w - a)⁻¹ ⊤ r := by
      simp only [characteristic, Pi.add_apply, proximity_coe_eq_proximity_sub_const_zero,
        proximity_inv, logCounting_coe_eq_logCounting_sub_const_zero, logCounting_inv]
      rfl
    have hca_eq : characteristic f a r = proximity f a r + logCounting f a r := rfl
    dsimp only [K]
    linarith
  have hsum_char : (s.card : ℝ) * characteristic f ⊤ r ≤
      ∑ a ∈ s, proximity f a r + ∑ a ∈ s, logCounting f a r + ∑ a ∈ s, K a := by
    calc (s.card : ℝ) * characteristic f ⊤ r
        = ∑ _ ∈ s, characteristic f ⊤ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, (proximity f a r + logCounting f a r + K a) :=
          Finset.sum_le_sum fun a _ ↦ hfmt_a a
      _ = ∑ a ∈ s, proximity f a r + ∑ a ∈ s, logCounting f a r + ∑ a ∈ s, K a := by
          simp only [Finset.sum_add_distrib]
  have htrunc_top := logCounting_deriv_top_sub_logCounting_top_le hf (r := r)
  have htrunc_a := sum_logCounting_sub_truncatedLogCounting_le_deriv_zero hf hne s hr1
  rw [Finset.sum_sub_distrib] at htrunc_a
  have hchar_f : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  dsimp only [Ctot]
  linarith

/-- **Nevanlinna's Second Main Theorem**: for any nonconstant meromorphic function `f : ℂ → ℂ`
and any finite set `s : Finset ℂ`, there exist a measurable exceptional set `E ⊆ ℝ` of Lebesgue
measure at most `2 * (1 + s.card)` and a constant `C ≥ 0` such that for all `r ≥ 1` outside `E`,
`((s.card : ℝ) - 1) * characteristic f ⊤ r ≤`
`  ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r +`
`    C * (Real.posLog (characteristic f ⊤ r) + Real.log r + 1)`. -/
theorem second_main_theorem {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (2 * (1 + s.card)) ∧
      volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
          ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r +
            C * (Real.posLog (characteristic f ⊤ r) + Real.log r + 1) := by
  classical
  obtain ⟨C₀, hC₀_nn, hraw⟩ := second_main_theorem_raw hf hne s
  obtain ⟨E_f, hEf_meas, hEf_vol, _, C_f, hCf_ge1, hEf_bd⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf
  choose E_a hEa_meas hEa_vol _ C_a hCa_ge1 hEa_bd using fun a : ℂ ↦
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le (hf.sub (Meromorphic.const a))
  let E : Set ℝ := E_f ∪ ⋃ a ∈ s, E_a a
  have hE_meas : MeasurableSet E :=
    hEf_meas.union (Finset.measurableSet_biUnion s fun a _ ↦ hEa_meas a)
  have hE_vol : volume E ≤ ENNReal.ofReal (2 * (1 + s.card)) := by
    have hsum_vol : volume (⋃ a ∈ s, E_a a) ≤ (s.card : ℝ≥0∞) * 2 :=
      (measure_biUnion_finset_le s E_a).trans <|
        (Finset.sum_le_sum fun a _ ↦ hEa_vol a).trans_eq (by simp [nsmul_eq_mul])
    have h2_eq : (2 : ℝ≥0∞) + (s.card : ℝ≥0∞) * 2 = ENNReal.ofReal (2 * (1 + s.card)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add zero_le_two (mul_nonneg (Nat.cast_nonneg _) zero_le_two)]
      congr 1; ring
    exact (measure_union_le E_f _).trans ((add_le_add hEf_vol hsum_vol).trans_eq h2_eq)
  let D : ℂ → ℝ := fun a ↦ Real.log 2 + Real.posLog (Real.posLog ‖a‖ + Real.log 2)
  have hD_nn (a : ℂ) : 0 ≤ D a := add_nonneg (Real.log_nonneg one_le_two) posLog_nonneg
  let C : ℝ := C_f + (∑ a ∈ s, C_a a * (1 + D a)) + C₀
  have hC_nn : 0 ≤ C := add_nonneg (add_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (by linarith [hCa_ge1 a]) (by linarith [hD_nn a])))
    hC₀_nn
  refine ⟨E, hE_meas, hE_vol, hE_vol.trans_lt ENNReal.ofReal_lt_top, C, hC_nn, fun r hr1 hrE ↦ ?_⟩
  have hrEf : r ∉ E_f := fun h ↦ hrE (Or.inl h)
  have hrEa : ∀ a ∈ s, r ∉ E_a a := fun a ha h ↦ hrE (Or.inr (Set.mem_biUnion ha h))
  let L : ℝ := Real.posLog (characteristic f ⊤ r) + Real.log r + 1
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1]
  have hf_prox : proximity (logDeriv f) ⊤ r ≤ C_f * L := (hEf_bd hr1 hrEf).1
  have ha_prox : ∀ a ∈ s, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r ≤
      C_a a * (1 + D a) * L := fun a ha ↦ by
    have hbd := (hEa_bd a hr1 (hrEa a ha)).1
    have hshift : characteristic (fun w ↦ f w - a) ⊤ r ≤
        characteristic f ⊤ r + (Real.posLog ‖a‖ + Real.log 2) := by
      have habs : |characteristic f ⊤ r - characteristic (fun w ↦ f w - a) ⊤ r| ≤
          Real.posLog ‖a‖ + Real.log 2 := abs_characteristic_sub_characteristic_shift_le hf
      linarith [(abs_le.mp habs).1]
    have hpl_le : Real.posLog (characteristic (fun w ↦ f w - a) ⊤ r) ≤
        Real.posLog (characteristic f ⊤ r) + D a := by
      have h0 : -1 ≤ characteristic (fun w ↦ f w - a) ⊤ r :=
        neg_one_lt_zero.le.trans (characteristic_nonneg hr1)
      have hpl := (posLog_le_posLog h0 hshift).trans posLog_add
      dsimp only [D]
      linarith
    have hL_rhs : Real.posLog (characteristic (fun w ↦ f w - a) ⊤ r) + Real.log r + 1 ≤
        (1 + D a) * L := by
      have hprod : 1 * D a ≤ L * D a := mul_le_mul_of_nonneg_right hL_ge1 (hD_nn a)
      dsimp only [L] at hprod ⊢
      linarith
    exact hbd.trans ((mul_le_mul_of_nonneg_left hL_rhs (by linarith [hCa_ge1 a])).trans_eq
      (by ring))
  have hC₀_le : C₀ ≤ C₀ * L := by nlinarith
  have hsum_prox := Finset.sum_le_sum ha_prox
  rw [← Finset.sum_mul] at hsum_prox
  have hraw_r := hraw hr1
  dsimp only [C]
  linarith

private lemma exists_proximity_logDeriv_bound_of_isFiniteNevanlinnaOrder {f : ℂ → ℂ}
    (hf : Meromorphic f) (hord : IsFiniteNevanlinnaOrder f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      proximity (logDeriv f) ⊤ r ≤ K * (Real.log r + 1) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := (isBigO_proximity_logDeriv_log hf hord).exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC_ev.bound
  let R₁ : ℝ := max 1 R₀
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left 1 R₀
  have hChar_nn : 0 ≤ characteristic (logDeriv f) ⊤ R₁ := characteristic_nonneg hR₁_ge1
  let K : ℝ := max C (characteristic (logDeriv f) ⊤ R₁)
  refine ⟨K, le_trans hC_pos.le (le_max_left _ _), fun r hr1 ↦ ?_⟩
  have hlog1_ge1 : 1 ≤ Real.log r + 1 := by linarith [Real.log_nonneg hr1]
  rcases le_or_gt R₁ r with hge | hlt
  · have hb := hR₀ r ((le_max_right 1 R₀).trans hge)
    rw [Real.norm_of_nonneg (proximity_nonneg r),
      Real.norm_of_nonneg (Real.log_nonneg hr1)] at hb
    exact hb.trans (by nlinarith [le_max_left C (characteristic (logDeriv f) ⊤ R₁)])
  · have hprox_le_char : proximity (logDeriv f) ⊤ r ≤ characteristic (logDeriv f) ⊤ r := by
      have hN : 0 ≤ logCounting (logDeriv f) ⊤ r := logCounting_nonneg hr1
      change proximity (logDeriv f) ⊤ r ≤ proximity (logDeriv f) ⊤ r + logCounting (logDeriv f) ⊤ r
      linarith
    have hmono := characteristic_monotoneOn hf.logDeriv
      (mem_Ioi.mpr (zero_lt_one.trans_le hr1)) (mem_Ioi.mpr (zero_lt_one.trans_le hR₁_ge1)) hlt.le
    have hK_ge : characteristic (logDeriv f) ⊤ R₁ ≤ K := le_max_right _ _
    exact (hprox_le_char.trans hmono).trans (by nlinarith)

/-- **Second Main Theorem for finite Nevanlinna order**: for any nonconstant meromorphic function
`f : ℂ → ℂ` of finite Nevanlinna order and any finite set `s : Finset ℂ`, there is `C ≥ 0` with
no exceptional set such that for all `r ≥ 1`,
`((s.card : ℝ) - 1) * characteristic f ⊤ r ≤`
`  ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r + C * (Real.log r + 1)`. -/
theorem second_main_theorem_of_isFiniteNevanlinnaOrder {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hord : IsFiniteNevanlinnaOrder f) (s : Finset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
        ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r +
          C * (Real.log r + 1) := by
  classical
  obtain ⟨C₀, hC₀_nn, hraw⟩ := second_main_theorem_raw hf hne s
  obtain ⟨K_f, hKf_nn, hKf⟩ := exists_proximity_logDeriv_bound_of_isFiniteNevanlinnaOrder hf hord
  have hord_sub : ∀ a : ℂ, IsFiniteNevanlinnaOrder (fun w ↦ f w - a) := fun a ↦ by
    rw [← nevanlinnaOrder_lt_top_iff]
    have hord_lt : nevanlinnaOrder f < ⊤ := nevanlinnaOrder_lt_top_iff.mpr hord
    have hconst : nevanlinnaOrder (fun _ : ℂ ↦ a) = 0 := by
      simpa only [Polynomial.eval_C] using nevanlinnaOrder_polynomial_eval (Polynomial.C a)
    exact (nevanlinnaOrder_sub_le hf (Meromorphic.const a)).trans_lt (by simp [hconst, hord_lt])
  choose K_a hKa_nn hKa using fun a : ℂ ↦
    exists_proximity_logDeriv_bound_of_isFiniteNevanlinnaOrder
      (hf.sub (Meromorphic.const a)) (hord_sub a)
  refine ⟨K_f + (∑ a ∈ s, K_a a) + C₀, add_nonneg (add_nonneg hKf_nn
    (Finset.sum_nonneg fun a _ ↦ hKa_nn a)) hC₀_nn, fun r hr1 ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log r + 1 := by linarith [Real.log_nonneg hr1]
  have hsum_a : ∑ a ∈ s, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r ≤
      (∑ a ∈ s, K_a a) * (Real.log r + 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ ↦ hKa a hr1
  have hraw_r := hraw hr1
  have hKf_r := hKf hr1
  have hC₀_le : C₀ ≤ C₀ * (Real.log r + 1) := by nlinarith
  linarith

private lemma isTranscendental_sub_const {f : ℂ → ℂ} (hf : IsTranscendental f) (a : ℂ) :
    IsTranscendental (fun w ↦ f w - a) := by
  let M : ℝ := Real.posLog ‖a‖ + Real.log 2
  have hM_nn : 0 ≤ M := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
  have hdiff (r : ℝ) : |characteristic f ⊤ r - characteristic (fun w ↦ f w - a) ⊤ r| ≤ M :=
    abs_characteristic_sub_characteristic_shift_le hf.meromorphic
  have hT_large : ∀ᶠ r in atTop, 2 * M + 2 ≤ characteristic f ⊤ r :=
    hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * M + 2)
  have hpos : ∀ᶠ r in atTop, 0 < characteristic (fun w ↦ f w - a) ⊤ r := by
    filter_upwards [hT_large] with r hr
    linarith [(abs_le.mp (hdiff r)).2]
  have htend : Tendsto (fun r : ℝ ↦ Real.log r / characteristic (fun w ↦ f w - a) ⊤ r)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hf.2.2.const_mul (2 : ℝ))
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hpos] with r hr1 hpr
      exact div_nonneg (Real.log_nonneg hr1) hpr.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hT_large] with r hr1 hrT
      have hhalf : characteristic f ⊤ r / 2 ≤ characteristic (fun w ↦ f w - a) ⊤ r := by
        linarith [(abs_le.mp (hdiff r)).2]
      have hT_pos : 0 < characteristic f ⊤ r := by linarith
      calc Real.log r / characteristic (fun w ↦ f w - a) ⊤ r
          ≤ Real.log r / (characteristic f ⊤ r / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg hr1) (half_pos hT_pos) hhalf
        _ = 2 * (Real.log r / characteristic f ⊤ r) := by ring
  exact ⟨hf.meromorphic.sub (Meromorphic.const a), hpos, htend⟩

private lemma isSmallError_of_sub_const {f : ℂ → ℂ} (hf : IsTranscendental f) (a : ℂ)
    {S : ℝ → ℝ} (hS : IsSmallError (fun w ↦ f w - a) S) : IsSmallError f S := by
  obtain ⟨E, hE_dens, hE_bd⟩ := hS
  let M : ℝ := Real.posLog ‖a‖ + Real.log 2
  have hM_nn : 0 ≤ M := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
  have hT_large : ∀ᶠ r in atTop, M ≤ characteristic f ⊤ r :=
    hf.tendsto_characteristic_top_atTop.eventually_ge_atTop M
  refine ⟨E, hE_dens, fun ε hε ↦ ?_⟩
  filter_upwards [hE_bd (ε / 2) (half_pos hε), hT_large] with r hr_bd hrT hrE
  have hdiff : characteristic (fun w ↦ f w - a) ⊤ r - characteristic f ⊤ r ≤ M := by
    have h2 :=
      (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r)
        hf.meromorphic)).1
    linarith
  have hle_2T : characteristic (fun w ↦ f w - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
  exact (hr_bd hrE).trans ((mul_le_mul_of_nonneg_left hle_2T (half_pos hε).le).trans_eq (by ring))

/-- **Second Main Theorem for transcendental meromorphic functions**: for any transcendental
meromorphic function `f : ℂ → ℂ` and any finite set `s : Finset ℂ`, there exists a small error
term `S : ℝ → ℝ` (`IsSmallError f S`) such that eventually as `r → +∞`,
`((s.card : ℝ) - 1) * characteristic f ⊤ r ≤`
`  ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r + S r`. -/
theorem second_main_theorem_of_isTranscendental {f : ℂ → ℂ} (hf : IsTranscendental f)
    (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in Filter.atTop,
      ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
        ∑ a ∈ s, truncatedLogCounting f a r + truncatedLogCounting f ⊤ r + S r := by
  obtain ⟨C₀, _, hraw⟩ :=
    second_main_theorem_raw hf.meromorphic hf.not_eventuallyEq_codiscrete_const s
  let S : ℝ → ℝ := fun r ↦
    proximity (logDeriv f) ⊤ r +
      ∑ a ∈ s, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r + C₀
  have hSf : IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
    have hlog : logDeriv f = fun z ↦ deriv f z / f z := funext fun z ↦ logDeriv_apply f z
    rw [hlog]
    exact proximity_deriv_div_isSmallError hf
  have hSa : ∀ a ∈ s, IsSmallError f (fun r ↦ proximity (logDeriv (fun w ↦ f w - a)) ⊤ r) :=
    fun a _ ↦ isSmallError_of_sub_const hf a <| by
      have hlog : logDeriv (fun w ↦ f w - a) =
          fun z ↦ deriv (fun w ↦ f w - a) z / (f z - a) :=
        funext fun z ↦ logDeriv_apply (fun w ↦ f w - a) z
      rw [hlog]
      exact proximity_deriv_div_isSmallError (isTranscendental_sub_const hf a)
  refine ⟨S, (hSf.add (IsSmallError.sum s hSa)).add (IsSmallError.of_const hf C₀), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  dsimp only [S]
  linarith [hraw hr1]

/-! ### Section 3: Polynomial and Rational Characterizations -/

/-- An entire function `f : ℂ → ℂ` whose Nevanlinna characteristic satisfies
`characteristic f ⊤ =O[Filter.atTop] Real.log` is a polynomial. -/
theorem exists_polynomial_of_isBigO_characteristic_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hO : characteristic f ⊤ =O[Filter.atTop] Real.log) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, f z = P.eval z := by
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hO.exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC₀_ev.bound
  let R₁ : ℝ := max 1 R₀
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left 1 R₀
  let C : ℝ := max 1 (max C₀ (characteristic f ⊤ R₁))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hsmall : Complex.IsLogSmallEntire f f := by
    rw [Complex.isLogSmallEntire_iff]
    refine ⟨hf, ∅, MeasurableSet.empty, by simp, C, hC_ge1, fun r hr1 _ ↦ ?_⟩
    have hL_ge1 : 1 ≤ Real.posLog (characteristic f ⊤ r) + Real.log r + 1 := by
      linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1]
    have hlog_le : Real.log r ≤ Real.posLog (characteristic f ⊤ r) + Real.log r + 1 := by
      linarith [posLog_nonneg (x := characteristic f ⊤ r)]
    rcases le_or_gt R₁ r with hge | hlt
    · have hb := hR₀ r ((le_max_right 1 R₀).trans hge)
      rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
        Real.norm_of_nonneg (Real.log_nonneg hr1)] at hb
      have hC₀_le : C₀ ≤ C := (le_max_left C₀ _).trans (le_max_right 1 _)
      exact hb.trans (mul_le_mul hC₀_le hlog_le (Real.log_nonneg hr1) (by linarith))
    · have hmer : Meromorphic f := fun z ↦
        ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
      have hmono := characteristic_monotoneOn hmer
        (mem_Ioi.mpr (zero_lt_one.trans_le hr1)) (mem_Ioi.mpr (zero_lt_one.trans_le hR₁_ge1))
        hlt.le
      have hTR₁_le : characteristic f ⊤ R₁ ≤ C :=
        (le_max_right C₀ _).trans (le_max_right 1 _)
      exact hmono.trans (by nlinarith)
  exact Complex.exists_polynomial_of_isLogSmallEntire_self hsmall

/-- A meromorphic function `f : ℂ → ℂ` with `characteristic f ⊤ =O[Filter.atTop] Real.log` is a
rational function (`IsRationalFunction f`). -/
theorem isRationalFunction_of_isBigO_characteristic_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (hO : characteristic f ⊤ =O[Filter.atTop] Real.log) : IsRationalFunction f := by
  classical
  rw [isRationalFunction_def]
  by_cases hf0 : f =ᶠ[codiscrete ℂ] 0
  · refine ⟨0, hf0.mono fun z hz ↦ ?_⟩
    simpa only [evalRatFunc_zero, Pi.zero_apply] using hz
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hO.exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC₀_ev.bound
  let R₁ : ℝ := max 2 R₀
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left 2 R₀
  have hunint_le : ∀ r : ℝ, R₁ ≤ r → unintegratedCounting f r ≤ 2 * C₀ := fun r hr ↦ by
    have hr2 : 2 ≤ r := hR₁_ge2.trans hr
    have hr1 : 1 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hr_sq : r ≤ r ^ 2 := by nlinarith
    have hR_geR₀ : R₀ ≤ r ^ 2 := ((le_max_right 2 R₀).trans hr).trans hr_sq
    have hR1 : 1 ≤ r ^ 2 := hr1.trans hr_sq
    have hlog_pos : 0 < Real.log r := Real.log_pos (by linarith)
    have hst := unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos hr_sq
    have hdiv_eq : r ^ 2 / r = r := by field_simp [hr_pos.ne']
    rw [hdiv_eq] at hst
    have hN_nonneg : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
    have hN_le_T : logCounting f ⊤ (r ^ 2) ≤ characteristic f ⊤ (r ^ 2) := by
      have hm : 0 ≤ proximity f ⊤ (r ^ 2) := proximity_nonneg (r ^ 2)
      change logCounting f ⊤ (r ^ 2) ≤ proximity f ⊤ (r ^ 2) + logCounting f ⊤ (r ^ 2)
      linarith
    have hT_le : characteristic f ⊤ (r ^ 2) ≤ C₀ * Real.log (r ^ 2) := by
      have hb := hR₀ (r ^ 2) hR_geR₀
      rwa [Real.norm_of_nonneg (characteristic_nonneg hR1),
        Real.norm_of_nonneg (Real.log_nonneg hR1)] at hb
    have hlog_sq : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; ring
    rw [hlog_sq] at hT_le
    have hmul_le : unintegratedCounting f r * Real.log r ≤ 2 * C₀ * Real.log r := by linarith
    exact (mul_le_mul_iff_left₀ hlog_pos).mp hmul_le
  have hfin_poles : {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C₀)
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
    let r : ℝ := max R₁ (∑ z ∈ F, ‖z‖)
    have hr_ge : R₁ ≤ r := le_max_left _ _
    have hF_ball : ∀ z ∈ F, z ∈ closedBall (0 : ℂ) r := fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      exact (Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hz).trans
        (le_max_right _ _)
    have hfin_ball : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
      refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
        (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
      have hzr : z ∈ closedBall (0 : ℂ) |r| := closedBall_subset_closedBall (le_abs_self r) hz.1
      rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
      intro h0
      have hpm : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
      have hz2 := hz.2
      omega
    have hcard_le : (F.card : ℝ) ≤ unintegratedCounting f r := by
      have hunint_eq : unintegratedCounting f r =
          ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) := by
        rw [unintegratedCounting_def]
        refine finsum_mem_eq_sum_of_subset _ ?_ fun z hz ↦ (hfin_ball.mem_toFinset.mp hz).1
        intro z ⟨hz_ball, hz_supp⟩
        rw [Finset.mem_coe, hfin_ball.mem_toFinset]
        exact ⟨hz_ball, Nat.pos_of_ne_zero fun h0 ↦ hz_supp (by simp [h0])⟩
      rw [hunint_eq]
      calc (F.card : ℝ)
          = ∑ _ ∈ F, (1 : ℝ) := by simp
        _ ≤ ∑ z ∈ F, (poleMultiplicity f z : ℝ) := Finset.sum_le_sum fun z hz ↦
            Nat.one_le_cast.mpr (Nat.succ_le_of_lt (hF_sub hz))
        _ ≤ ∑ z ∈ hfin_ball.toFinset, (poleMultiplicity f z : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz ↦ hfin_ball.mem_toFinset.mpr ⟨hF_ball z hz, hF_sub hz⟩)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have hle_N : (N : ℝ) ≤ 2 * C₀ := by
      have h1 := hcard_le.trans (hunint_le r hr_ge)
      rwa [hF_card] at h1
    linarith
  let P_poles : Finset ℂ := hfin_poles.toFinset
  let Q : Polynomial ℂ := ∏ p ∈ P_poles, (Polynomial.X - Polynomial.C p) ^ poleMultiplicity f p
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p)
  have hQ_an : ∀ z : ℂ, AnalyticAt ℂ (fun w ↦ Q.eval w) z := fun z ↦ Q.differentiable.analyticAt z
  have hQ_mero : Meromorphic (fun w ↦ Q.eval w) := fun z ↦ (hQ_an z).meromorphicAt
  let g₀ : ℂ → ℂ := fun w ↦ Q.eval w * f w
  have hg₀_mero : Meromorphic g₀ := hQ_mero.mul hf
  have hg₀_ord : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g₀ z := fun z ↦ by
    have hntop : meromorphicOrderAt f z ≠ ⊤ :=
      meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hf hf0 z
    lift meromorphicOrderAt f z to ℤ using hntop with n hn
    have hg₀_eq : meromorphicOrderAt g₀ z = meromorphicOrderAt Q.eval z + (n : WithTop ℤ) := by
      change meromorphicOrderAt ((fun w ↦ Q.eval w) * f) z = _
      rw [meromorphicOrderAt_mul (hQ_mero z) (hf z), hn]
    rw [hg₀_eq]
    rcases le_or_gt 0 n with hn_nn | hn_neg
    · exact add_nonneg (hQ_an z).meromorphicOrderAt_nonneg (WithTop.coe_nonneg.mpr hn_nn)
    · have hz_div : divisor f univ z = n := by
        rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe]
      have hz_pos : 0 < poleMultiplicity f z := by rw [poleMultiplicity_def, hz_div]; omega
      have hz_mem : z ∈ P_poles := hfin_poles.mem_toFinset.mpr hz_pos
      let Q_rest : Polynomial ℂ :=
        ∏ p ∈ P_poles.erase z, (Polynomial.X - Polynomial.C p) ^ poleMultiplicity f p
      have hQ_fac : Q = (Polynomial.X - Polynomial.C z) ^ poleMultiplicity f z * Q_rest := by
        simpa only [Q, Q_rest] using (Finset.mul_prod_erase P_poles _ hz_mem).symm
      have hQ_eval_fac : (fun w ↦ Q.eval w) =
          fun w ↦ (w - z) ^ poleMultiplicity f z * Q_rest.eval w := by
        ext w
        rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
      have hQ_rest_mero : MeromorphicAt (fun w ↦ Q_rest.eval w) z :=
        (Q_rest.differentiable.analyticAt z).meromorphicAt
      have hpow_mero : MeromorphicAt (fun w : ℂ ↦ (w - z) ^ poleMultiplicity f z) z :=
        ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
      have hQ_ord : (poleMultiplicity f z : WithTop ℤ) ≤ meromorphicOrderAt Q.eval z := by
        have hmul_eq : (fun w ↦ Q.eval w) =
            ((fun w : ℂ ↦ w - z) ^ poleMultiplicity f z) * (fun w ↦ Q_rest.eval w) :=
          hQ_eval_fac
        have hpow_mero' : MeromorphicAt ((fun w : ℂ ↦ w - z) ^ poleMultiplicity f z) z :=
          hpow_mero
        rw [hmul_eq, meromorphicOrderAt_mul hpow_mero' hQ_rest_mero,
          meromorphicOrderAt_pow_id_sub_const]
        exact le_add_of_nonneg_right (Q_rest.differentiable.analyticAt z).meromorphicOrderAt_nonneg
      have hpm_eq : (poleMultiplicity f z : ℤ) = -n := by
        rw [poleMultiplicity_def, hz_div]; omega
      have hsum_nn : (0 : WithTop ℤ) ≤ (poleMultiplicity f z : WithTop ℤ) + (n : WithTop ℤ) := by
        rw [show (poleMultiplicity f z : WithTop ℤ) = ((poleMultiplicity f z : ℤ) : WithTop ℤ)
          from rfl, hpm_eq, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
      exact hsum_nn.trans (add_le_add hQ_ord le_rfl)
  let g : ℂ → ℂ := toMeromorphicNFOn g₀ univ
  have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn g₀ univ
  have hdiv_nn : 0 ≤ divisor g univ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      divisor_of_toMeromorphicNFOn hg₀_mero.meromorphicOn,
      divisor_apply hg₀_mero.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hg₀_ord z)
  have hg_an : AnalyticOnNhd ℂ g univ := hg_nf.divisor_nonneg_iff_analyticOnNhd.mp hdiv_nn
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
  have hg_cod : g =ᶠ[codiscrete ℂ] g₀ := by
    change g =ᶠ[codiscreteWithin univ] g₀
    exact (toMeromorphicNFOn_eqOn_codiscrete hg₀_mero.meromorphicOn).symm
  have hQ_O : characteristic (fun w ↦ Q.eval w) ⊤ =O[atTop] Real.log := by
    have heq : (fun w ↦ Q.eval w) = evalRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) := by
      ext w; exact (evalRatFunc_algebraMap Q w).symm
    rw [heq]
    exact isBigO_characteristic_evalRatFunc_log _
  have hg_O : characteristic g ⊤ =O[atTop] Real.log := by
    have hsum : (fun r ↦ characteristic Q.eval ⊤ r + characteristic f ⊤ r) =O[atTop] Real.log :=
      hQ_O.add hO
    refine IsBigO.trans ?_ hsum
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hT_eq : characteristic g ⊤ r = characteristic g₀ ⊤ r :=
      characteristic_congr_codiscrete hg_cod hr0
    have hT_le : characteristic g₀ ⊤ r ≤ characteristic Q.eval ⊤ r + characteristic f ⊤ r :=
      characteristic_mul_top_le_add hQ_mero hf hr1
    have hnn_g : 0 ≤ characteristic g ⊤ r := characteristic_nonneg hr1
    have hnn_rhs : 0 ≤ characteristic Q.eval ⊤ r + characteristic f ⊤ r :=
      add_nonneg (characteristic_nonneg hr1) (characteristic_nonneg hr1)
    rw [one_mul, Real.norm_of_nonneg hnn_g, Real.norm_of_nonneg hnn_rhs, hT_eq]
    exact hT_le
  obtain ⟨P, hP⟩ := exists_polynomial_of_isBigO_characteristic_log hg_diff hg_O
  let rat : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
  refine ⟨rat, ?_⟩
  have hQ_cod : ∀ᶠ w : ℂ in codiscrete ℂ, Q.eval w ≠ 0 := by
    rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z₀
    have hfin : {w : ℂ | Q.eval w = 0}.Finite :=
      Q.roots.toFinset.finite_toSet.subset fun w hw ↦ by
        simpa [Polynomial.mem_roots hQ_ne] using hw
    have hopen : IsOpen ({w : ℂ | Q.eval w = 0} \ {z₀})ᶜ :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl
    exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
      fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩
  filter_upwards [hg_cod, evalRatFunc_eq_div_eventuallyEq hQ_ne rfl, hQ_cod] with w hw_g hw_rat hwQ
  have hmul : Q.eval w * f w = P.eval w := by
    change g₀ w = P.eval w
    rw [← hw_g, hP w]
  rw [hw_rat, eq_div_iff hwQ]
  simpa [mul_comm] using hmul

/-- **Nevanlinna's rationality criterion**: a meromorphic function `f : ℂ → ℂ` is a rational
function if and only if `characteristic f ⊤ =O[Filter.atTop] Real.log`. -/
theorem isRationalFunction_iff_isBigO_characteristic_log {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsRationalFunction f ↔ characteristic f ⊤ =O[Filter.atTop] Real.log :=
  ⟨IsRationalFunction.isBigO_characteristic_log,
    isRationalFunction_of_isBigO_characteristic_log hf⟩

end ValueDistribution
