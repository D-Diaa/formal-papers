/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Martingale.OptionalStopping.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Bounded-Increment Martingale Convergence and Oscillation Dichotomy

This module develops the almost-sure convergence and oscillation dichotomy for discrete-time
real-valued martingales (and one-sided bounded-increment supermartingales and submartingales) on
finite measure spaces:

1. **One-sided convergence from finite infimal/supremal bounds**: if a supermartingale `X` has
   a.e. lower-bounded increments `-c ≤ X (n + 1) ω - X n ω` (`0 ≤ c`), then on the event
   `{(⊥ : EReal) < Filter.liminf (fun n ↦ (X n ω : EReal)) Filter.atTop}` the path `X · ω`
   converges almost surely; dually, a submartingale with upper-bounded increments converges a.s. on
   `{Filter.limsup (fun n ↦ (X n ω : EReal)) Filter.atTop < (⊤ : EReal)}`. When the bound holds
   `μ`-almost everywhere, `X` converges almost surely to `ℱ.limitProcess X μ`, and bounded
   truncations `min τ N` of any `τ : Ω → WithTop ℕ` converge almost surely to `stoppedValueAtTop`.
2. **Martingale oscillation dichotomy**: every discrete-time martingale `M` on a finite measure
   space with a.e. bounded increments `|M (n + 1) ω - M n ω| ≤ c` satisfies almost surely either
   convergence to a finite real limit or full oscillation
   `Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
   Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤`.
3. **Concrete witnesses and sharpness**: genuine infinite-horizon witnesses on `ℕ → Bool` under
   infinite product Bernoulli measures exhibiting (a) a bounded-below non-stabilizing converging
   martingale, (b) the symmetric `±1` oscillating random walk, (c) an unbounded-increment
   martingale diverging to `+∞` a.s. (showing sharpness of the bounded-increment assumption), and
   (d) a bounded-increment martingale converging on an event of measure `1 / 2` and oscillating on
   its complement (showing why `ℱ.limitProcess` requires global almost-sure `liminf > ⊥`).

## Main results

* `MeasureTheory.Supermartingale.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub`,
  `MeasureTheory.Supermartingale.ae_tendsto_of_liminf_gt_bot_of_neg_le_sub`,
  `MeasureTheory.Submartingale.ae_exists_tendsto_of_limsup_lt_top_of_sub_le`,
  `MeasureTheory.Submartingale.ae_tendsto_of_limsup_lt_top_of_sub_le`: one-sided bounded-increment
  convergence for supermartingales and submartingales on finite measure spaces.
* `MeasureTheory.Martingale.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_liminf_of_liminf_gt_bot_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_exists_tendsto_of_limsup_lt_top_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_limsup_of_limsup_lt_top_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_of_limsup_lt_top_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_or_liminf_eq_bot_and_limsup_eq_top_of_abs_sub_le`,
  `MeasureTheory.Martingale.ae_tendsto_stoppedValue_min_of_liminf_gt_bot`,
  `MeasureTheory.Martingale.ae_tendsto_stoppedValueAtTop_min_of_liminf_gt_bot`: bounded-increment
  martingale convergence, oscillation dichotomy, and stopped-value truncation convergence.
* `MeasureTheory.exists_nontrivial_boundedBelow_martingale_ae_tendsto`,
  `MeasureTheory.exists_nontrivial_symmWalk_liminf_eq_bot_limsup_eq_top`,
  `MeasureTheory.exists_unbounded_increment_martingale_tendsto_atTop`,
  `MeasureTheory.exists_partial_convergent_martingale_not_hasLimitProcess`: positive, oscillating,
  unbounded-jump, and local-convergence sharpness witnesses on `ℕ → Bool`.

## References

* D. Williams, *Probability with Martingales*, Cambridge University Press, Cambridge, 1991,
  doi:10.1017/cbo9780511813658.
* P. Hall and C. C. Heyde, *Martingale Limit Theory and its Application*, Academic Press,
  New York, 1980, doi:10.1016/c2013-0-10818-5.
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, New York, 2002,
  doi:10.1007/978-1-4757-4015-8.
* H. Robbins and D. Siegmund, "A convergence theorem for non negative almost supermartingales
  and some applications," in *Optimizing Methods in Statistics* (1971) / *Herbert Robbins Selected
  Papers*, Springer, New York, 1985, pp. 111–135, doi:10.1007/978-1-4612-5110-1_10.

## Tags

martingale, supermartingale, submartingale, bounded increments, oscillation dichotomy,
almost-sure convergence, stopping time, limit process
-/

public section

open Filter
open scoped Topology ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Extended-real `liminf`/`limsup` and adapted limit helpers -/

section Helpers

private lemma bot_lt_liminf_sub_const_of_bot_lt_liminf {u : ℕ → ℝ} (c₀ : ℝ)
    (h : (⊥ : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop) :
    (⊥ : EReal) < Filter.liminf (fun n ↦ ((u n - c₀ : ℝ) : EReal)) Filter.atTop := by
  obtain ⟨b, hb⟩ := EReal.exists_between_coe_real h
  have hev : ∀ᶠ n in Filter.atTop, (b : EReal) < (u n : EReal) :=
    Filter.eventually_lt_of_lt_liminf hb.2
  have hev' : ∀ᶠ n in Filter.atTop, ((b - c₀ : ℝ) : EReal) ≤ ((u n - c₀ : ℝ) : EReal) :=
    hev.mono fun n hn ↦
      EReal.coe_le_coe_iff.mpr <| sub_le_sub_right (EReal.coe_lt_coe_iff.mp hn).le c₀
  exact (EReal.bot_lt_coe (b - c₀)).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev')

private lemma exists_nat_neg_lt_forall_of_bot_lt_liminf {u : ℕ → ℝ}
    (h : (⊥ : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop) :
    ∃ K : ℕ, ∀ n : ℕ, -(K : ℝ) < u n := by
  obtain ⟨b, hb⟩ := EReal.exists_between_coe_real h
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hb.2)
  let M₀ : ℝ := (Finset.range (n₀ + 1)).sup' Finset.nonempty_range_add_one fun n ↦ -u n
  obtain ⟨K, hK⟩ := exists_nat_gt (max (-b) M₀)
  refine ⟨K, fun n ↦ ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · have hbn : b < u n := EReal.coe_lt_coe_iff.mp (hn₀ n hn)
    have hKb : -b < (K : ℝ) := (le_max_left (-b) M₀).trans_lt hK
    linarith
  · have hle : -u n ≤ M₀ :=
      Finset.le_sup' (fun k ↦ -u k) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
    have hKM : M₀ < (K : ℝ) := (le_max_right (-b) M₀).trans_lt hK
    linarith

private lemma hasLimitProcess_of_stronglyAdapted_of_ae_exists_tendsto
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 L)) :
    ℱ.HasLimitProcess X μ := by
  classical
  have hle : ⨆ n, ℱ n ≤ m0 := iSup_le ℱ.le
  let g' : Ω → ℝ := fun ω ↦
    if h : ∃ c : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 c) then h.choose else 0
  have htrim : ∀ᵐ ω ∂μ.trim hle,
      ∃ c : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 c) := by
    have hmeas_set : MeasurableSet[⨆ n, ℱ n]
        {ω | ∃ c : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 c)}ᶜ := by
      let _ : MeasurableSpace Ω := ⨆ n, ℱ n
      exact MeasurableSet.compl <| measurableSet_exists_tendsto
        fun n ↦ (hX n).measurable.mono (le_iSup ℱ n) le_rfl
    have hset_eq : {a | ¬∃ c : ℝ, Filter.Tendsto (fun n ↦ X n a) Filter.atTop (𝓝 c)} =
        {ω | ∃ c : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 c)}ᶜ := rfl
    rw [ae_iff, hset_eq, trim_measurableSet_eq hle hmeas_set]
    exact hconv
  have hg' : ∀ᵐ ω ∂μ.trim hle, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (g' ω)) := by
    filter_upwards [htrim] with ω hω
    simp_rw [g', dite_eq_left hω]
    exact hω.choose_spec
  have hg'm : AEStronglyMeasurable[⨆ n, ℱ n] g' (μ.trim hle) :=
    (@aemeasurable_of_tendsto_metrizable_ae' _ _ (⨆ n, ℱ n) _ _ _ _ _ _ _
      (fun n ↦ ((hX n).measurable.mono (le_iSup ℱ n) le_rfl).aemeasurable)
      hg').aestronglyMeasurable
  obtain ⟨g, hgm, hae⟩ := hg'm
  have hg : ∀ᵐ ω ∂μ.trim hle, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (g ω)) := by
    filter_upwards [hae, hg'] with ω hω hg'ω
    exact hω ▸ hg'ω
  exact ⟨g, hgm, measure_eq_zero_of_trim_eq_zero hle hg⟩

private lemma liminf_coe_toReal_eq_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (h : Filter.Tendsto u Filter.atTop (𝓝 L)) :
    (Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop).toReal = L := by
  rw [(EReal.tendsto_coe.mpr h).liminf_eq, EReal.toReal_coe]

private lemma limsup_coe_toReal_eq_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (h : Filter.Tendsto u Filter.atTop (𝓝 L)) :
    (Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop).toReal = L := by
  rw [(EReal.tendsto_coe.mpr h).limsup_eq, EReal.toReal_coe]

end Helpers

/-! ### One-sided bounded-increment convergence for supermartingales and submartingales -/

section OneSided

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

private lemma stoppedProcess_hittingAfter_Iic_nonneg {N : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hN0 : ∀ ω, N 0 ω = 0) {K n : ℕ} {ω : Ω} (hω : ∀ k, -c ≤ N (k + 1) ω - N k ω) :
    0 ≤ stoppedProcess N (hittingAfter N (Set.Iic (-(K : ℝ))) 0) n ω + ((K : ℝ) + c) := by
  dsimp only [stoppedProcess]
  let τ := hittingAfter N (Set.Iic (-(K : ℝ))) 0
  set m : ℕ := (min (n : WithTop ℕ) (τ ω)).untopA
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · change 0 ≤ N m ω + ((K : ℝ) + c)
    rw [hm0, hN0, zero_add]
    positivity
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.mp hmpos)
    have hm_ne_top : min (n : WithTop ℕ) (τ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    have hm_le_τ : (m : WithTop ℕ) ≤ τ ω := by
      change ((min (n : WithTop ℕ) (τ ω)).untopA : WithTop ℕ) ≤ τ ω
      lift min (n : WithTop ℕ) (τ ω) to ℕ using hm_ne_top with q hq
      rw [WithTop.untopA, WithTop.untopD_coe]
      exact hq.le.trans (min_le_right _ _)
    have hk_lt_τ : (k : WithTop ℕ) < τ ω :=
      (WithTop.coe_lt_coe.mpr (hk ▸ Nat.lt_succ_self k)).trans_le hm_le_τ
    have hnot : N k ω ∉ Set.Iic (-(K : ℝ)) :=
      notMem_of_lt_hittingAfter hk_lt_τ (Nat.zero_le k)
    simp only [Set.mem_Iic, not_le] at hnot
    have hk_step := hω k
    change 0 ≤ N m ω + ((K : ℝ) + c)
    rw [hk]
    linarith

private lemma ae_tendsto_stoppedProcess_hittingAfter_Iic {N : ℕ → Ω → ℝ}
    (hN : Supermartingale N ℱ μ) {c : ℝ} (hc : 0 ≤ c) (hN0 : ∀ ω, N 0 ω = 0)
    (hinc : ∀ᵐ ω ∂μ, ∀ n, -c ≤ N (n + 1) ω - N n ω) (K : ℕ) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto
      (fun n ↦ stoppedProcess N (hittingAfter N (Set.Iic (-(K : ℝ))) 0) n ω)
      Filter.atTop (𝓝 L) := by
  let τ : Ω → WithTop ℕ := hittingAfter N (Set.Iic (-(K : ℝ))) 0
  have hτ : IsStoppingTime ℱ τ :=
    hN.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  let S : ℕ → Ω → ℝ := stoppedProcess N τ
  have hS : Supermartingale S ℱ μ := by
    have hneg_sub : Submartingale (stoppedProcess (-N) τ) ℱ μ := hN.neg.stoppedProcess hτ
    have hneg_eq : -stoppedProcess (-N) τ = S := by
      ext n ω
      simp only [S, Pi.neg_apply, stoppedProcess_neg, neg_neg]
    exact hneg_eq ▸ hneg_sub.neg
  let Y : ℕ → Ω → ℝ := fun n ω ↦ S n ω + ((K : ℝ) + c)
  have hY : Supermartingale Y ℱ μ := hS.add_martingale (martingale_const ℱ μ ((K : ℝ) + c))
  have hY_nn : ∀ n, 0 ≤ᵐ[μ] Y n := fun n ↦
    hinc.mono fun ω hω ↦ stoppedProcess_hittingAfter_Iic_nonneg hc hN0 hω
  have hY0 : Y 0 = fun _ ↦ (K : ℝ) + c := by
    ext ω
    simp [Y, S, stoppedProcess, hN0]
  let R : ℝ≥0 := (ENNReal.ofReal (((K : ℝ) + c) * μ.real Set.univ)).toNNReal
  have hbdd : ∀ n, eLpNorm (-Y n) 1 μ ≤ R := fun n ↦ by
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm
      ((hY.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable]
    have hlin : (∫⁻ ω, ‖Y n ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, Y n ω ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hY.integrable n) (hY_nn n)]
      exact lintegral_congr_ae ((hY_nn n).mono fun ω hω ↦ Real.eNorm_eq_ofReal hω)
    have hint_le : ∫ ω, Y n ω ∂μ ≤ ((K : ℝ) + c) * μ.real Set.univ := by
      have hset := hY.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
      simpa only [Measure.restrict_univ, hY0, integral_const, smul_eq_mul, mul_comm] using hset
    rw [hlin, show (R : ℝ≥0∞) = ENNReal.ofReal (((K : ℝ) + c) * μ.real Set.univ) from
      ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_le_ofReal hint_le
  filter_upwards [hY.neg.ae_tendsto_limitProcess ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)]
    with ω hω
  refine ⟨-(ℱ.limitProcess (-Y) μ ω) - ((K : ℝ) + c), ?_⟩
  have hS_eq : (fun n ↦ S n ω) = fun n ↦ -((-Y) n ω) - ((K : ℝ) + c) := by
    ext n; simp [Y]
  rw [hS_eq]
  exact hω.neg.sub_const _

/-- **One-sided bounded-increment supermartingale convergence (event-wise)**: if `X` is a
supermartingale on a finite measure space whose downward increments are uniformly bounded a.e.
(`-c ≤ X (n + 1) ω - X n ω` for `0 ≤ c`), then for almost every `ω` with
`(⊥ : EReal) < Filter.liminf (fun n ↦ (X n ω : EReal)) Filter.atTop`, the sequence `X n ω`
converges to a finite real limit. -/
theorem Supermartingale.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, -c ≤ X (n + 1) ω - X n ω) :
    ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (X n ω : EReal)) Filter.atTop →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 L) := by
  -- Step 1: Recenter `N n ω = X n ω - X 0 ω` so `N 0 = 0` with the same increments.
  let N : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  have hX0_mg : Martingale (fun _ ↦ X 0) ℱ μ :=
    martingale_const_fun ℱ μ (hX.stronglyMeasurable 0) (hX.integrable 0)
  have hN : Supermartingale N ℱ μ := hX.sub_martingale hX0_mg
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω ↦ sub_self _
  have hincN : ∀ᵐ ω ∂μ, ∀ n, -c ≤ N (n + 1) ω - N n ω := ae_all_iff.mpr fun n ↦ by
    filter_upwards [hinc n] with ω hω
    simpa only [N, sub_sub_sub_cancel_right] using hω
  -- Step 2: Stop `N` upon hitting `(-∞, -K]` and apply Doob convergence.
  have hstop_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ,
      ∃ L : ℝ, Filter.Tendsto
        (fun n ↦ stoppedProcess N (hittingAfter N (Set.Iic (-(K : ℝ))) 0) n ω)
        Filter.atTop (𝓝 L) :=
    ae_tendsto_stoppedProcess_hittingAfter_Iic hN hc hN0 hincN
  -- Step 3: On `{⊥ < liminf X}`, `N · ω` is bounded below by `-K`, so the stopping time is `⊤`.
  filter_upwards [ae_all_iff.mpr hstop_conv] with ω hω hlim
  have hlimN : (⊥ : EReal) < Filter.liminf (fun n ↦ (N n ω : EReal)) Filter.atTop :=
    bot_lt_liminf_sub_const_of_bot_lt_liminf (X 0 ω) hlim
  obtain ⟨K, hK⟩ := exists_nat_neg_lt_forall_of_bot_lt_liminf hlimN
  obtain ⟨L, hL⟩ := hω K
  have htop : hittingAfter N (Set.Iic (-(K : ℝ))) 0 ω = ⊤ :=
    hittingAfter_eq_top_iff.mpr fun j _ ↦ not_le.mpr (hK j)
  have hS_eq : (fun n ↦ stoppedProcess N (hittingAfter N (Set.Iic (-(K : ℝ))) 0) n ω) =
      fun n ↦ N n ω := by
    ext n; exact stoppedProcess_eq_of_le (htop ▸ le_top)
  rw [hS_eq] at hL
  refine ⟨L + X 0 ω, ?_⟩
  have hX_eq : (fun n ↦ X n ω) = fun n ↦ N n ω + X 0 ω := by ext n; simp [N]
  rw [hX_eq]
  exact hL.add_const (X 0 ω)

/-- **One-sided bounded-increment supermartingale convergence (`limitProcess`)**: if `X` is a
supermartingale on a finite measure space with `∀ n, ∀ᵐ ω ∂μ, -c ≤ X (n + 1) ω - X n ω`
(`0 ≤ c`) and `∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (X n ω : EReal)) Filter.atTop`,
then `X n ω → ℱ.limitProcess X μ ω` for almost every `ω`. -/
theorem Supermartingale.ae_tendsto_of_liminf_gt_bot_of_neg_le_sub
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, -c ≤ X (n + 1) ω - X n ω)
    (hlim : ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (X n ω : EReal)) Filter.atTop) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  have hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 L) := by
    filter_upwards [hX.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub hc hinc, hlim] with ω hω h
    exact hω h
  exact (hasLimitProcess_of_stronglyAdapted_of_ae_exists_tendsto hX.stronglyAdapted hconv)
    |>.ae_tendsto_limitProcess

/-- **One-sided bounded-increment submartingale convergence (event-wise)**: dual to
`Supermartingale.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub`, for a submartingale `X` with
uniformly upper-bounded increments `X (n + 1) ω - X n ω ≤ c` (`0 ≤ c`) on the event
`{Filter.limsup (fun n ↦ (X n ω : EReal)) Filter.atTop < (⊤ : EReal)}`. -/
theorem Submartingale.ae_exists_tendsto_of_limsup_lt_top_of_sub_le
    {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, X (n + 1) ω - X n ω ≤ c) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (X n ω : EReal)) Filter.atTop < (⊤ : EReal) →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 L) := by
  have hinc_neg : ∀ n, ∀ᵐ ω ∂μ, -c ≤ (-X) (n + 1) ω - (-X) n ω := fun n ↦ by
    filter_upwards [hinc n] with ω hω
    simp only [Pi.neg_apply]
    linarith
  filter_upwards
    [hX.neg.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub hc hinc_neg] with ω hω hsup
  have hlim_neg : (⊥ : EReal) < Filter.liminf (fun n ↦ ((-X) n ω : EReal)) Filter.atTop := by
    have heq : (fun n ↦ ((-X) n ω : EReal)) = -fun n ↦ (X n ω : EReal) := by
      ext n; simp
    rw [heq, EReal.liminf_neg]
    exact EReal.neg_lt_neg_iff.mpr hsup
  obtain ⟨L, hL⟩ := hω hlim_neg
  refine ⟨-L, ?_⟩
  simpa only [Pi.neg_apply, neg_neg] using hL.neg

/-- **One-sided bounded-increment submartingale convergence (`limitProcess`)**: if `X` is a
submartingale on a finite measure space with `∀ n, ∀ᵐ ω ∂μ, X (n + 1) ω - X n ω ≤ c` (`0 ≤ c`)
and `∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (X n ω : EReal)) Filter.atTop < (⊤ : EReal)`, then
`X n ω → ℱ.limitProcess X μ ω` for almost every `ω`. -/
theorem Submartingale.ae_tendsto_of_limsup_lt_top_of_sub_le
    {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, X (n + 1) ω - X n ω ≤ c)
    (hlim : ∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (X n ω : EReal)) Filter.atTop < (⊤ : EReal)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  have hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 L) := by
    filter_upwards [hX.ae_exists_tendsto_of_limsup_lt_top_of_sub_le hc hinc, hlim] with ω hω h
    exact hω h
  exact (hasLimitProcess_of_stronglyAdapted_of_ae_exists_tendsto hX.stronglyAdapted hconv)
    |>.ae_tendsto_limitProcess

end OneSided

/-! ### Bounded-increment martingale convergence and oscillation dichotomy -/

section BoundedIncrementMartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **Bounded-increment martingale convergence on `{⊥ < liminf M}` (existential limit)**: for a
real martingale `M` on a finite measure space with `0 ≤ c` and
`∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c`, almost every `ω` satisfying
`(⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop` has a finite limit
`L : ℝ`. -/
theorem Martingale.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 L) :=
  hM.supermartingale.ae_exists_tendsto_of_liminf_gt_bot_of_neg_le_sub hc
    fun n ↦ (hinc n).mono fun _ hω ↦ (abs_le.mp hω).1

/-- **Bounded-increment martingale convergence on `{⊥ < liminf M}` (`liminf.toReal` limit)**:
under the hypotheses of `Martingale.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le`, for almost
every `ω` with `(⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop`, `M n ω`
converges to `(Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop).toReal`. -/
theorem Martingale.ae_tendsto_liminf_of_liminf_gt_bot_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop →
      Filter.Tendsto (fun n ↦ M n ω) Filter.atTop
        (𝓝 (Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop).toReal) := by
  filter_upwards [hM.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le hc hinc] with ω hω hlim
  obtain ⟨L, hL⟩ := hω hlim
  rwa [liminf_coe_toReal_eq_of_tendsto hL]

/-- **Bounded-increment martingale convergence to `ℱ.limitProcess` from a.s. `⊥ < liminf`**: if
`M` is a real martingale on a finite measure space with `0 ≤ c`,
`∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c`, and
`∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop`, then `M n ω`
converges almost surely to `ℱ.limitProcess M μ ω`. -/
theorem Martingale.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c)
    (hlim : ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 (ℱ.limitProcess M μ ω)) :=
  hM.supermartingale.ae_tendsto_of_liminf_gt_bot_of_neg_le_sub hc
    (fun n ↦ (hinc n).mono fun _ hω ↦ (abs_le.mp hω).1) hlim

/-- **Bounded-increment martingale convergence on `{limsup M < ⊤}` (existential limit)**: dual to
`Martingale.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le`, applied to `-M`. -/
theorem Martingale.ae_exists_tendsto_of_limsup_lt_top_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop < (⊤ : EReal) →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 L) :=
  hM.submartingale.ae_exists_tendsto_of_limsup_lt_top_of_sub_le hc
    fun n ↦ (hinc n).mono fun _ hω ↦ (abs_le.mp hω).2

/-- **Bounded-increment martingale convergence on `{limsup M < ⊤}` (`limsup.toReal` limit)**:
for almost every `ω` with `Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop < (⊤ : EReal)`,
`M n ω` converges to `(Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop).toReal`. -/
theorem Martingale.ae_tendsto_limsup_of_limsup_lt_top_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop < (⊤ : EReal) →
      Filter.Tendsto (fun n ↦ M n ω) Filter.atTop
        (𝓝 (Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop).toReal) := by
  filter_upwards [hM.ae_exists_tendsto_of_limsup_lt_top_of_abs_sub_le hc hinc] with ω hω hsup
  obtain ⟨L, hL⟩ := hω hsup
  rwa [limsup_coe_toReal_eq_of_tendsto hL]

/-- **Bounded-increment martingale convergence to `ℱ.limitProcess` from a.s. `limsup < ⊤`**:
dual to `Martingale.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le`. -/
theorem Martingale.ae_tendsto_of_limsup_lt_top_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c)
    (hlim : ∀ᵐ ω ∂μ, Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop < (⊤ : EReal)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 (ℱ.limitProcess M μ ω)) :=
  hM.submartingale.ae_tendsto_of_limsup_lt_top_of_sub_le hc
    (fun n ↦ (hinc n).mono fun _ hω ↦ (abs_le.mp hω).2) hlim

/-- **Bounded-increment martingale oscillation dichotomy**: for any real martingale `M` on a
finite measure space with `0 ≤ c` and `∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c`, almost surely
either `M n ω` converges to a finite real limit or `M n ω` oscillates completely between `-∞`
and `+∞` (`liminf = ⊥` and `limsup = ⊤`). -/
theorem Martingale.ae_tendsto_or_liminf_eq_bot_and_limsup_eq_top_of_abs_sub_le
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ,
      (∃ L : ℝ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 L)) ∨
        (Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
          Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤) := by
  filter_upwards [hM.ae_exists_tendsto_of_liminf_gt_bot_of_abs_sub_le hc hinc,
    hM.ae_exists_tendsto_of_limsup_lt_top_of_abs_sub_le hc hinc] with ω hbot htop
  by_cases h1 : (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop
  · exact Or.inl (hbot h1)
  · by_cases h2 : Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop < (⊤ : EReal)
    · exact Or.inl (htop h2)
    · exact Or.inr ⟨le_antisymm (not_lt.mp h1) bot_le, le_antisymm le_top (not_lt.mp h2)⟩

/-- For a bounded-increment martingale satisfying `⊥ < liminf M` almost surely, the finite-horizon
stopped values `stoppedValue M (fun ω' ↦ min (τ ω') N)` converge almost surely to
`stoppedValueAtTop M ℱ μ τ` for every `τ : Ω → WithTop ℕ` (no `IsStoppingTime` needed). -/
theorem Martingale.ae_tendsto_stoppedValue_min_of_liminf_gt_bot
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c)
    (hlim : ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop)
    (τ : Ω → WithTop ℕ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun N : ℕ ↦ stoppedValue M (fun ω' ↦ min (τ ω') N) ω)
      Filter.atTop (𝓝 (stoppedValueAtTop M ℱ μ τ ω)) := by
  filter_upwards [hM.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le hc hinc hlim] with ω hω
  exact tendsto_stoppedValue_min_const_stoppedValueAtTop hω

/-- Truncated extended stopped values `stoppedValueAtTop M ℱ μ (min τ N)` converge almost surely to
`stoppedValueAtTop M ℱ μ τ` for any bounded-increment martingale with `⊥ < liminf M` a.s. -/
theorem Martingale.ae_tendsto_stoppedValueAtTop_min_of_liminf_gt_bot
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c)
    (hlim : ∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop)
    (τ : Ω → WithTop ℕ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun N : ℕ ↦ stoppedValueAtTop M ℱ μ (fun ω' ↦ min (τ ω') N) ω)
      Filter.atTop (𝓝 (stoppedValueAtTop M ℱ μ τ ω)) := by
  filter_upwards [hM.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le hc hinc hlim] with ω hω
  exact tendsto_stoppedValueAtTop_min_const hω

end BoundedIncrementMartingale

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

private noncomputable def coinBernoulli (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

private instance instIsProbabilityMeasureCoinBernoulli (p : unitInterval) :
    IsProbabilityMeasure (coinBernoulli p) := by
  dsimp [coinBernoulli]
  infer_instance

private noncomputable def coinProductMeasure (p : ℕ → unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n ↦ coinBernoulli (p n)

private instance instIsProbabilityMeasureCoinProduct (p : ℕ → unitInterval) :
    IsProbabilityMeasure (coinProductMeasure p) := by
  dsimp [coinProductMeasure]
  infer_instance

private def coinProj (k : ℕ) (ω : ℕ → Bool) : Bool := ω k

private lemma measurable_coinProj (k : ℕ) : Measurable (coinProj k) :=
  measurable_pi_apply k

private def coinNatFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ j ≤ n, MeasurableSpace.comap (coinProj j) inferInstance
  mono' _ _ hij := biSup_mono fun _ ↦ ge_trans hij
  le' _ := iSup₂_le fun j _ ↦ (measurable_coinProj j).comap_le

private def shiftedCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq
    | 0 => ⊥
    | n + 1 => coinNatFiltration n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ a =>
      cases j with
      | zero => omega
      | succ b => exact coinNatFiltration.mono (by omega)
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ a => exact coinNatFiltration.le a

private lemma iIndepFun_coinProj (p : ℕ → unitInterval) :
    ProbabilityTheory.iIndepFun coinProj (coinProductMeasure p) :=
  ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id

private lemma integral_coinStep_eq (p : ℕ → unitInterval) (k : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (ω k) ∂(coinProductMeasure p) = ∫ b, f b ∂(coinBernoulli (p k)) := by
  have hmap : (coinProductMeasure p).map (coinProj k) = coinBernoulli (p k) :=
    Measure.infinitePi_map_eval (fun n ↦ coinBernoulli (p n)) k
  rw [← hmap, integral_map (measurable_coinProj k).aemeasurable .of_discrete]
  rfl

private lemma coinProductMeasure_coord_eq_true (p : ℕ → unitInterval) (k : ℕ) :
    coinProductMeasure p {ω | ω k = true} = ENNReal.ofReal ((p k : ℝ)) := by
  have hpre : {ω : ℕ → Bool | ω k = true} = coinProj k ⁻¹' {true} := rfl
  have hmap : (coinProductMeasure p).map (coinProj k) = coinBernoulli (p k) :=
    Measure.infinitePi_map_eval (fun n ↦ coinBernoulli (p n)) k
  rw [hpre, ← Measure.map_apply (measurable_coinProj k) (measurableSet_singleton true), hmap,
    coinBernoulli, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private lemma coinProductMeasure_coord_eq_false (p : ℕ → unitInterval) (k : ℕ) :
    coinProductMeasure p {ω | ω k = false} = ENNReal.ofReal (1 - (p k : ℝ)) := by
  have hpre : {ω : ℕ → Bool | ω k = false} = coinProj k ⁻¹' {false} := rfl
  have hmap : (coinProductMeasure p).map (coinProj k) = coinBernoulli (p k) :=
    Measure.infinitePi_map_eval (fun n ↦ coinBernoulli (p n)) k
  rw [hpre, ← Measure.map_apply (measurable_coinProj k) (measurableSet_singleton false), hmap,
    coinBernoulli, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private lemma condExp_coinStep_ae_eq_zero (p : ℕ → unitInterval) (k : ℕ) (f : Bool → ℝ)
    (hf : ∫ b, f b ∂(coinBernoulli (p k)) = 0) :
    (coinProductMeasure p)[fun ω ↦ f (ω k) | shiftedCoinFiltration k] =ᵐ[coinProductMeasure p]
      0 := by
  have hind_int : ∫ ω, f (ω k) ∂(coinProductMeasure p) = 0 :=
    (integral_coinStep_eq p k f).trans hf
  cases k with
  | zero =>
    rw [show shiftedCoinFiltration 0 = ⊥ from rfl, condExp_bot]
    exact Eventually.of_forall fun _ ↦ hind_int
  | succ m =>
    have hind : ProbabilityTheory.Indep
        (MeasurableSpace.comap (coinProj (m + 1)) inferInstance)
        (shiftedCoinFiltration (m + 1)) (coinProductMeasure p) := by
      suffices ProbabilityTheory.Indep
          (⨆ j ∈ ({m + 1} : Set ℕ), MeasurableSpace.comap (coinProj j) inferInstance)
          (⨆ j ∈ ({j : ℕ | j ≤ m}), MeasurableSpace.comap (coinProj j) inferInstance)
          (coinProductMeasure p) by
        rwa [iSup_singleton] at this
      exact ProbabilityTheory.indep_iSup_of_disjoint
        (fun j ↦ (measurable_coinProj j).comap_le) (iIndepFun_coinProj p)
        (Set.disjoint_singleton_left.mpr fun h ↦ by simp at h)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (coinProj (m + 1)) inferInstance]
        (fun ω : ℕ → Bool ↦ f (ω (m + 1))) :=
      StronglyMeasurable.comp_measurable .of_discrete (comap_measurable (coinProj (m + 1)))
    have hce := condExp_indep_eq (measurable_coinProj (m + 1)).comap_le
      (shiftedCoinFiltration.le (m + 1)) hsm hind
    filter_upwards [hce] with ω hω
    simpa only [Pi.zero_apply, hind_int] using hω

private lemma stronglyMeasurable_coinProj_succ (n k : ℕ) (hk : k < n) :
    StronglyMeasurable[shiftedCoinFiltration n] (coinProj k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k ≤ m := Nat.lt_succ_iff.mp hk
  have hadp : StronglyAdapted coinNatFiltration coinProj := fun j ↦
    (comap_measurable (coinProj j)).stronglyMeasurable.mono
      (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
        MeasurableSpace.comap (coinProj i) inferInstance) j le_rfl)
  exact hadp.stronglyMeasurable_le hkm

private lemma stronglyMeasurable_coinStep_succ (n k : ℕ) (hk : k < n) (f : Bool → ℝ) :
    StronglyMeasurable[shiftedCoinFiltration n] (fun ω : ℕ → Bool ↦ f (ω k)) :=
  StronglyMeasurable.comp_measurable .of_discrete
    (stronglyMeasurable_coinProj_succ n k hk).measurable

private lemma martingale_sum_range_coin (p : ℕ → unitInterval) (f : ℕ → Bool → ℝ)
    (hf : ∀ k, ∫ b, f k b ∂(coinBernoulli (p k)) = 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k))
      shiftedCoinFiltration (coinProductMeasure p) := by
  let M : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  have hadp : StronglyAdapted shiftedCoinFiltration M := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      stronglyMeasurable_coinStep_succ n k (Finset.mem_range.mp hk) (f k)
  have hint : ∀ n, Integrable (M n) (coinProductMeasure p) := fun n ↦ by
    induction n with
    | zero => simp [M]
    | succ k ih =>
      have heq : M (k + 1) = M k + fun ω ↦ f k (ω k) := by
        ext ω; simp only [Pi.add_apply, M]; exact Finset.sum_range_succ _ k
      have hk_sm : AEStronglyMeasurable (fun ω : ℕ → Bool ↦ f k (ω k)) (coinProductMeasure p) :=
        ((stronglyMeasurable_coinStep_succ (k + 1) k (Nat.lt_succ_self k) (f k)).mono
          (shiftedCoinFiltration.le (k + 1))).aestronglyMeasurable
      have hk_int : Integrable (fun ω ↦ f k (ω k)) (coinProductMeasure p) := by
        refine Integrable.of_bound hk_sm (max |f k true| |f k false|) ?_
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs]; cases ω k <;> [exact le_max_right _ _; exact le_max_left _ _]
      exact heq ▸ ih.add hk_int
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun n ↦ ?_
  have hdiff : M (n + 1) - M n = fun ω ↦ f n (ω n) := by
    ext ω; simp only [Pi.sub_apply, M]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [hdiff]
  exact condExp_coinStep_ae_eq_zero p n (f n) (hf n)

private lemma not_exists_tendsto_of_abs_sub_eq_one {u : ℕ → ℝ} (n₀ : ℕ)
    (h : ∀ n ≥ n₀, |u (n + 1) - u n| = 1) :
    ¬ ∃ L : ℝ, Filter.Tendsto u Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff : Filter.Tendsto (fun n ↦ u (n + 1) - u n) Filter.atTop (𝓝 (L - L)) :=
    (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hdiff
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) (1 / 2) (by norm_num)
  have h1 := hN (max N n₀) (le_max_left N n₀)
  rw [Real.dist_eq, sub_zero, h (max N n₀) (le_max_right N n₀)] at h1
  norm_num at h1

private noncomputable def halfProb : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma integral_rademacher_halfProb (c : ℝ) :
    ∫ b, (if b then c else -c) ∂(coinBernoulli halfProb) = 0 := by
  simp only [coinBernoulli, ProbabilityTheory.integral_bernoulliMeasure, halfProb]
  norm_num

/-- **Positive witness (bounded-below converging martingale)**: on the infinite product fair-coin
space `ℕ → Bool`, there exist a filtration `ℱ`, a probability measure `μ`, and a bounded-increment
martingale `M` that is nonnegative (`0 ≤ M n ω ≤ 2` everywhere), non-stabilizing at every single
step (`M (n + 1) ω ≠ M n ω`), and converges almost surely to `ℱ.limitProcess M μ`. -/
theorem exists_nontrivial_boundedBelow_martingale_ae_tendsto :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (M : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      (∀ n ω, 0 ≤ M n ω) ∧
      (∀ n ω, M (n + 1) ω ≠ M n ω) ∧
      (∀ n ω, |M (n + 1) ω - M n ω| ≤ 1) ∧
      ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 (ℱ.limitProcess M μ ω)) := by
  let p : ℕ → unitInterval := fun _ ↦ halfProb
  let f : ℕ → Bool → ℝ := fun k b ↦ (1 / 2 : ℝ) ^ (k + 1) * (if b then 1 else -1)
  let M : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ 1 + ∑ k ∈ Finset.range n, f k (ω k)
  have hf_int : ∀ k, ∫ b, f k b ∂(coinBernoulli (p k)) = 0 := fun k ↦ by
    change ∫ b, (1 / 2 : ℝ) ^ (k + 1) * (if b then 1 else -1) ∂(coinBernoulli halfProb) = 0
    rw [integral_const_mul, integral_rademacher_halfProb, mul_zero]
  have hS_mg : Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k))
      shiftedCoinFiltration (coinProductMeasure p) :=
    martingale_sum_range_coin p f hf_int
  have hM_mg : Martingale M shiftedCoinFiltration (coinProductMeasure p) :=
    (martingale_const shiftedCoinFiltration (coinProductMeasure p) (1 : ℝ)).add hS_mg
  have hM_nn : ∀ n ω, 0 ≤ M n ω := fun n ω ↦ by
    have hsum_abs : |∑ k ∈ Finset.range n, f k (ω k)| ≤ 1 := by
      calc |∑ k ∈ Finset.range n, f k (ω k)|
          ≤ ∑ k ∈ Finset.range n, |f k (ω k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) := Finset.sum_congr rfl fun k _ ↦ by
            dsimp [f]; rw [abs_mul, abs_of_nonneg (by positivity)]; cases ω k <;> norm_num
        _ = 1 - (1 / 2 : ℝ) ^ n := by
            simp_rw [pow_succ']; rw [← Finset.mul_sum]
            have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
            have hhalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
            rw [hg, hhalf]; ring
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    have hlow := (abs_le.mp hsum_abs).1
    dsimp [M]; linarith
  have hM_ne : ∀ n ω, M (n + 1) ω ≠ M n ω := fun n ω ↦ by
    have hdiff : M (n + 1) ω - M n ω = f n (ω n) := by
      dsimp [M]; rw [add_sub_add_left_eq_sub, Finset.sum_range_succ_sub_sum]
    intro heq; rw [heq, sub_self] at hdiff; dsimp [f] at hdiff
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    cases hω : ω n
    · rw [hω] at hdiff; simp only [Bool.false_eq_true, ite_false] at hdiff; linarith
    · rw [hω] at hdiff; simp only [ite_true] at hdiff; linarith
  have hM_inc : ∀ n ω, |M (n + 1) ω - M n ω| ≤ 1 := fun n ω ↦ by
    have hdiff : M (n + 1) ω - M n ω = f n (ω n) := by
      dsimp [M]; rw [add_sub_add_left_eq_sub, Finset.sum_range_succ_sub_sum]
    rw [hdiff]; dsimp [f]; rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    cases hω : ω n
    · simpa [hω] using hpow_le
    · simpa [hω] using hpow_le
  have hlim : ∀ᵐ ω ∂(coinProductMeasure p),
      (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop := by
    refine Eventually.of_forall fun ω ↦ (EReal.bot_lt_coe 0).trans_le ?_
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hM_nn n ω))
  refine ⟨coinProductMeasure p, shiftedCoinFiltration, M,
    instIsProbabilityMeasureCoinProduct p, hM_mg, hM_nn, hM_ne, hM_inc, ?_⟩
  exact hM_mg.ae_tendsto_of_liminf_gt_bot_of_abs_sub_le zero_le_one
    (fun n ↦ Eventually.of_forall (hM_inc n)) hlim

/-- **Oscillation witness (symmetric `±1` random walk)**: on the infinite product fair-coin space
`ℕ → Bool`, the simple symmetric random walk `M n ω = ∑ k < n, ±1` is a martingale with unit
increments `|M (n + 1) ω - M n ω| = 1` that satisfies `liminf M = ⊥` and `limsup M = ⊤` almost
surely. -/
theorem exists_nontrivial_symmWalk_liminf_eq_bot_limsup_eq_top :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (M : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      (∀ n ω, |M (n + 1) ω - M n ω| = 1) ∧
      ∀ᵐ ω ∂μ,
        Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
          Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤ := by
  let p : ℕ → unitInterval := fun _ ↦ halfProb
  let f : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  let M : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  have hM_mg : Martingale M shiftedCoinFiltration (coinProductMeasure p) :=
    martingale_sum_range_coin p f fun _ ↦ integral_rademacher_halfProb 1
  have hM_inc_eq : ∀ n ω, |M (n + 1) ω - M n ω| = 1 := fun n ω ↦ by
    have hdiff : M (n + 1) ω - M n ω = f n (ω n) := by
      dsimp [M]; rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hdiff]
    cases ω n <;> simp [f]
  have hdich := hM_mg.ae_tendsto_or_liminf_eq_bot_and_limsup_eq_top_of_abs_sub_le zero_le_one
    fun n ↦ Eventually.of_forall fun ω ↦ (hM_inc_eq n ω).le
  refine ⟨coinProductMeasure p, shiftedCoinFiltration, M,
    instIsProbabilityMeasureCoinProduct p, hM_mg, hM_inc_eq, ?_⟩
  filter_upwards [hdich] with ω hω
  exact hω.resolve_left (not_exists_tendsto_of_abs_sub_eq_one 0 fun n _ ↦ hM_inc_eq n ω)

private noncomputable def tailProb (n : ℕ) : unitInterval :=
  ⟨(1 / 2 : ℝ) ^ (n + 1), ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

/-- **Sharpness witness (necessity of bounded increments)**: on `ℕ → Bool` equipped with the
independent geometric Bernoulli product measure `ℙ(ω n = true) = 2 ^ (-(n + 1))`, the martingale
`M n ω = ∑ k < n, (if ω k then 1 - 2 ^ (k + 1) else 1)` has unbounded increments, diverges to
`+∞` almost surely (so `(⊥ : EReal) < liminf M`), and violates both convergence to a finite limit
and the oscillation dichotomy. -/
theorem exists_unbounded_increment_martingale_tendsto_atTop :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (M : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      (∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop Filter.atTop) ∧
      (∀ᵐ ω ∂μ, (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop ∧
        (¬ ∃ L : ℝ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 L)) ∧
        ¬ (Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
          Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤)) := by
  let f : ℕ → Bool → ℝ := fun k b ↦ if b then 1 - (2 : ℝ) ^ (k + 1) else 1
  let M : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  -- Step 1: Centered geometric jumps form a martingale under `coinProductMeasure tailProb`.
  have hf_int : ∀ k, ∫ b, f k b ∂(coinBernoulli (tailProb k)) = 0 := fun k ↦ by
    simp only [coinBernoulli, ProbabilityTheory.integral_bernoulliMeasure, tailProb, f,
      ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    have hpow : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    linarith [show (1 / 2 : ℝ) ^ (k + 1) * (1 - (2 : ℝ) ^ (k + 1)) +
      (1 - (1 / 2 : ℝ) ^ (k + 1)) * 1 = 1 - (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) by ring]
  have hM_mg : Martingale M shiftedCoinFiltration (coinProductMeasure tailProb) :=
    martingale_sum_range_coin tailProb f hf_int
  -- Step 2: `P(ω k = true) = 2^{-(k+1)}` is summable, so `M n ω → +∞` a.s. via Borel-Cantelli.
  let E : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = true}
  have hE_meas : ∀ k, coinProductMeasure tailProb (E k) = (1 / 2 : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    rw [coinProductMeasure_coord_eq_true tailProb k]
    dsimp [tailProb]
    rw [ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  have hE_sum : (∑' k : ℕ, coinProductMeasure tailProb (E k)) ≠ ⊤ := by
    simp_rw [hE_meas, pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_half ENNReal.one_ne_top,
      ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]
    exact ENNReal.one_ne_top
  have hae_top : ∀ᵐ ω ∂(coinProductMeasure tailProb),
      Filter.Tendsto (fun n ↦ M n ω) Filter.atTop Filter.atTop := by
    filter_upwards [ae_eventually_notMem hE_sum] with ω hω
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hω
    have hstep_one : ∀ k ≥ n₀, f k (ω k) = 1 := fun k hk ↦ by
      simp [f, Bool.eq_false_iff.mpr (hn₀ k hk)]
    have hlin : ∀ n ≥ n₀, M n ω = M n₀ ω + ((n - n₀ : ℕ) : ℝ) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hM_succ : M (k + 1) ω = M k ω + f k (ω k) :=
          Finset.sum_range_succ (fun j ↦ f j (ω j)) k
        rw [hM_succ, ih, hstep_one k hk, show k + 1 - n₀ = k - n₀ + 1 by omega, Nat.cast_add,
          Nat.cast_one]
        ring
    refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B - M n₀ ω)
    refine ⟨n₀ + N, fun n hn ↦ ?_⟩
    rw [hlin n (by omega)]
    have hcast : (N : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  -- Step 3: Divergence to `+∞` yields `liminf = ⊤`, ruling out finite convergence and dichotomy.
  refine ⟨coinProductMeasure tailProb, shiftedCoinFiltration, M,
    instIsProbabilityMeasureCoinProduct tailProb, hM_mg, hae_top, ?_⟩
  filter_upwards [hae_top] with ω hω
  have hlim_top : Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.mpr hω).liminf_eq
  refine ⟨hlim_top ▸ bot_lt_top, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have heq := (EReal.tendsto_coe.mpr hL).liminf_eq
    rw [hlim_top] at heq
    exact EReal.coe_ne_top L heq.symm
  · intro ⟨hbot, _⟩; rw [hlim_top] at hbot; exact top_ne_bot hbot

private lemma partialWalk_sub_eq_indicator (m : ℕ) (ω : ℕ → Bool) :
    let A : Set (ℕ → Bool) := {ω | ω 0 = false}
    let s : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else -1
    (s 0 ω + A.indicator (fun ω' ↦ ∑ k ∈ Finset.range (m + 1), s (k + 1) ω') ω) -
      (s 0 ω + A.indicator (fun ω' ↦ ∑ k ∈ Finset.range m, s (k + 1) ω') ω) =
        A.indicator (s (m + 1)) ω := by
  dsimp only
  by_cases hω : ω 0 = false
  · have hm : ω ∈ {ω' : ℕ → Bool | ω' 0 = false} := hω
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm,
      add_sub_add_left_eq_sub, Finset.sum_range_succ, add_sub_cancel_left]
  · have hnm : ω ∉ {ω' : ℕ → Bool | ω' 0 = false} := hω
    simp [Set.indicator_of_notMem hnm]

/-- **Localization witness for `Filtration.limitProcess`**: on `ℕ → Bool` with the fair coin
measure, there exists a bounded-increment martingale `M` that converges to `1` on `{ω | ω 0 = true}`
(measure `1 / 2`) and oscillates completely with `±1` increments on `{ω | ω 0 = false}` (measure
`1 / 2`), so `¬ ℱ.HasLimitProcess M μ`. Because `ℱ.limitProcess M μ` defaults to `0` when
`¬ ℱ.HasLimitProcess M μ`, global almost-sure `⊥ < liminf M` is necessary to identify the limit
with `ℱ.limitProcess M μ`. -/
theorem exists_partial_convergent_martingale_not_hasLimitProcess :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (M : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      (∀ n ω, |M (n + 1) ω - M n ω| ≤ 1) ∧
      0 < μ {ω | (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop ∧
        Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 1)} ∧
      0 < μ {ω | Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
        Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤} ∧
      ¬ ℱ.HasLimitProcess M μ := by
  let p : ℕ → unitInterval := fun _ ↦ halfProb
  let μ := coinProductMeasure p
  let A : Set (ℕ → Bool) := {ω | ω 0 = false}
  let s : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else -1
  let M : ℕ → (ℕ → Bool) → ℝ
    | 0, _ => 0
    | n + 1, ω => s 0 ω + A.indicator (fun ω' ↦ ∑ k ∈ Finset.range n, s (k + 1) ω') ω
  -- Step 1: Adaptedness, integrability, bounded increments, and martingale property of `M`.
  have hA_meas : ∀ k, MeasurableSet[shiftedCoinFiltration (k + 1)] A := fun k ↦ by
    have hproj : StronglyMeasurable[shiftedCoinFiltration (k + 1)] (coinProj 0) :=
      stronglyMeasurable_coinProj_succ (k + 1) 0 (Nat.zero_lt_succ k)
    change MeasurableSet[shiftedCoinFiltration (k + 1)] (coinProj 0 ⁻¹' {false})
    exact hproj.measurable (measurableSet_singleton false)
  have hadp : StronglyAdapted shiftedCoinFiltration M := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_zero
    | succ m =>
      have hs0 : StronglyMeasurable[shiftedCoinFiltration (m + 1)] (s 0) :=
        stronglyMeasurable_coinStep_succ (m + 1) 0 (Nat.zero_lt_succ m) fun b ↦ if b then 1 else -1
      have hsum : StronglyMeasurable[shiftedCoinFiltration (m + 1)]
          (fun ω' ↦ ∑ k ∈ Finset.range m, s (k + 1) ω') :=
        Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
          stronglyMeasurable_coinStep_succ (m + 1) (k + 1)
            (Nat.succ_lt_succ (Finset.mem_range.mp hk)) fun b ↦ if b then 1 else -1
      exact hs0.add (hsum.indicator (hA_meas m))
  have hint : ∀ n, Integrable (M n) μ := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (shiftedCoinFiltration.le n)).aestronglyMeasurable
      ((n : ℝ) + 1) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    cases n with
    | zero => simp [M]
    | succ m =>
      have hs0 : |s 0 ω| ≤ 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsum : |∑ k ∈ Finset.range m, s (k + 1) ω| ≤ m := by
        calc |∑ k ∈ Finset.range m, s (k + 1) ω|
            ≤ ∑ k ∈ Finset.range m, |s (k + 1) ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _k ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
              dsimp [s]; split_ifs <;> norm_num
          _ = m := by simp
      have hind_le : |A.indicator (fun ω' ↦ ∑ k ∈ Finset.range m, s (k + 1) ω') ω| ≤ m := by
        by_cases hω : ω ∈ A
        · rwa [Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg m
      have htri := abs_add_le (s 0 ω)
        (A.indicator (fun ω' ↦ ∑ k ∈ Finset.range m, s (k + 1) ω') ω)
      push_cast; linarith
  have hM_mg : Martingale M shiftedCoinFiltration μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun n ↦ ?_
    cases n with
    | zero =>
      rw [show M (0 + 1) - M 0 = s 0 from by ext ω; simp [M]]
      exact condExp_coinStep_ae_eq_zero p 0 (fun b ↦ if b then 1 else -1)
        (integral_rademacher_halfProb 1)
    | succ m =>
      have hdiff : M (m + 1 + 1) - M (m + 1) = A.indicator (s (m + 1)) :=
        funext fun ω ↦ partialWalk_sub_eq_indicator m ω
      rw [hdiff]
      have hs_sm : StronglyMeasurable[shiftedCoinFiltration (m + 2)] (s (m + 1)) :=
        stronglyMeasurable_coinStep_succ (m + 2) (m + 1) (Nat.lt_succ_self _)
          fun b ↦ if b then 1 else -1
      have hs_int : Integrable (s (m + 1)) μ :=
        Integrable.of_bound (hs_sm.mono (shiftedCoinFiltration.le (m + 2))).aestronglyMeasurable
          1 (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp [s]; split_ifs <;> norm_num)
      have hce_ind := condExp_indicator hs_int (hA_meas m)
      have hce0 := condExp_coinStep_ae_eq_zero p (m + 1) (fun b ↦ if b then 1 else -1)
        (integral_rademacher_halfProb 1)
      filter_upwards [hce_ind, hce0] with ω h1 h2
      rw [h1]
      change A.indicator (μ[s (m + 1) | shiftedCoinFiltration (m + 1)]) ω = 0
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        change (coinProductMeasure p)[fun ω ↦ if ω (m + 1) then (1 : ℝ) else -1 |
          shiftedCoinFiltration (m + 1)] ω = 0
        simpa only [Pi.zero_apply] using h2
      · rw [Set.indicator_of_notMem hω]
  have hM_inc : ∀ n ω, |M (n + 1) ω - M n ω| ≤ 1 := fun n ω ↦ by
    cases n with
    | zero =>
      change |s 0 ω + A.indicator (fun _ ↦ 0) ω - 0| ≤ 1
      simp only [Set.indicator_zero, add_zero, sub_zero, s]; split_ifs <;> norm_num
    | succ m =>
      rw [partialWalk_sub_eq_indicator m ω]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; dsimp [s]; split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact zero_le_one
  -- Step 2: `A = {ω 0 = false}` has measure `1/2` and `±1` steps for `n ≥ 1`.
  have hμ_A : μ A = (1 / 2 : ℝ≥0∞) := by
    rw [show A = {ω | ω 0 = false} from rfl, coinProductMeasure_coord_eq_false p 0]
    dsimp [p, halfProb]
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, one_div]
  have hstep_A : ∀ ω ∈ A, ∀ n ≥ 1, |M (n + 1) ω - M n ω| = 1 := fun ω hωA n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdiff : M (m + 2) ω - M (m + 1) ω = s (m + 1) ω := by
      rw [partialWalk_sub_eq_indicator m ω, Set.indicator_of_mem hωA]
    rw [hdiff]; dsimp [s]; split_ifs <;> norm_num
  have hnot_hasLimit : ¬ shiftedCoinFiltration.HasLimitProcess M μ := by
    intro ⟨g, _, hg⟩
    have hA_ne_zero : μ A ≠ 0 := by rw [hμ_A]; norm_num
    have hex : ∃ ω ∈ A, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 (g ω)) := by
      by_contra hnone; push Not at hnone
      have hsub : A ⊆ {ω | ¬ Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 (g ω))} :=
        fun ω hω ht ↦ hnone ω hω ht
      exact hA_ne_zero (measure_mono_null hsub (ae_iff.mp hg))
    obtain ⟨ω, hωA, hω_lim⟩ := hex
    exact not_exists_tendsto_of_abs_sub_eq_one 1 (hstep_A ω hωA) ⟨g ω, hω_lim⟩
  -- Step 3: Combine the convergent event `{ω 0 = true}` with the oscillation dichotomy on `A`.
  let B : Set (ℕ → Bool) := {ω | ω 0 = true}
  have hB_sub : B ⊆ {ω | (⊥ : EReal) < Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop ∧
      Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 1)} := fun ω hωB ↦ by
    have hω0 : ω 0 = true := hωB
    have hM_one : ∀ n ≥ 1, M n ω = 1 := fun n hn ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hnotA : ω ∉ A := by simp [A, hω0]
      simp [M, s, hω0, Set.indicator_of_notMem hnotA]
    have hM_tend : Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 1) :=
      tendsto_atTop_of_eventually_const (i₀ := 1) hM_one
    exact ⟨(EReal.tendsto_coe.mpr hM_tend).liminf_eq ▸ EReal.bot_lt_coe 1, hM_tend⟩
  have hdich := hM_mg.ae_tendsto_or_liminf_eq_bot_and_limsup_eq_top_of_abs_sub_le zero_le_one
    (fun n ↦ Eventually.of_forall (hM_inc n))
  let Osc := {ω : ℕ → Bool | Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
    Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤}
  have hnull : μ (A \ Osc) = 0 := by
    have hsub : A \ Osc ⊆ {ω | ¬ ((∃ L : ℝ, Filter.Tendsto (fun n ↦ M n ω) Filter.atTop (𝓝 L)) ∨
        (Filter.liminf (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊥ ∧
          Filter.limsup (fun n ↦ (M n ω : EReal)) Filter.atTop = ⊤))} := by
      intro ω ⟨hωA, hωnot⟩ hD
      exact hωnot (hD.resolve_left (not_exists_tendsto_of_abs_sub_eq_one 1 (hstep_A ω hωA)))
    exact measure_mono_null hsub (ae_iff.mp hdich)
  have hA_osc_pos : 0 < μ Osc := by
    have hposA : (0 : ℝ≥0∞) < μ A := by rw [hμ_A]; norm_num
    calc (0 : ℝ≥0∞) < μ A := hposA
      _ ≤ μ ((A \ Osc) ∪ Osc) := measure_mono fun ω hω ↦ by
          by_cases h : ω ∈ Osc <;> simp [h, hω]
      _ ≤ μ (A \ Osc) + μ Osc := measure_union_le _ _
      _ = μ Osc := by rw [hnull, zero_add]
  refine ⟨μ, shiftedCoinFiltration, M, instIsProbabilityMeasureCoinProduct p, hM_mg, hM_inc,
    ?_, hA_osc_pos, hnot_hasLimit⟩
  have hμ_B : μ B = (1 / 2 : ℝ≥0∞) := by
    rw [show B = {ω | ω 0 = true} from rfl, coinProductMeasure_coord_eq_true p 0]
    dsimp [p, halfProb]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  have hposB : (0 : ℝ≥0∞) < μ B := by rw [hμ_B]; norm_num
  exact hposB.trans_le (measure_mono hB_sub)

end Witnesses

end MeasureTheory
