/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Nevanlinna.HalfPlane.CarlemanLogarithm
import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Carleman's Formula, First Fundamental Theorem, and Ahlfors–Shimizu Equivalence on `overline(ℍ)`

This module proves Properties 2 and 3 of Nevanlinna theory on the closed upper half-plane under
standard Lean axioms for functions meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`:

1. **Ahlfors–Shimizu equivalence (`uhpCharacteristic_sub_uhpAhlforsShimizu_isBigO`)**:
   `S(r; f) = S_o(r; f) + O(1)` as `r → ∞` (with explicit uniform bound
   `uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le` for `r ≥ 1`), where
   `S_o(r; f) = uhpAhlforsShimizu f r` carries the `2 / π` normalization.
2. **Carleman's formula / inversion symmetry (`uhpAhlforsShimizu_inv`,
   `uhpCharacteristic_inv_isBigO`)**:
   `S_o(r; f⁻¹) = S_o(r; f)` and `S(r; f⁻¹) = S(r; f) + O(1)` as `r → ∞`.
3. **First Fundamental Theorem (`uhpCharacteristic_inv_sub_isBigO`)**:
   for any `a : ℂ`, `S(r; (f - a)⁻¹) = S(r; f) + O(1)` as `r → ∞`, together with uniform
   bounds `uhpCharacteristic_sub_const_abs_sub_le` and `uhpCharacteristic_inv_sub_abs_sub_le`
   for `r ≥ 1`.
4. **Exponential asymptotics and uniqueness of the `2 / π` normalization**:
   exact evaluation `uhpProximityReal_exp_eq`, explicit `(1 / π) * log r + O(1)` asymptotics for
   `uhpCharacteristic Complex.exp Set.univ r` and `uhpAhlforsShimizu Complex.exp r`, and
   uniqueness of the `2 / π` normalization constant
   (`eq_two_div_pi_of_isBigO_uhpCharacteristic_sub_ahlforsIntegral`).

## Main declarations

* `PaperLib.ValueDistribution.uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le`,
  `PaperLib.ValueDistribution.uhpCharacteristic_sub_uhpAhlforsShimizu_isBigO`
* `PaperLib.ValueDistribution.uhpAhlforsShimizu_inv`,
  `PaperLib.ValueDistribution.uhpCharacteristic_inv_abs_sub_le`,
  `PaperLib.ValueDistribution.uhpCharacteristic_inv_isBigO`
* `PaperLib.ValueDistribution.uhpCharacteristic_sub_const_abs_sub_le`,
  `PaperLib.ValueDistribution.uhpCharacteristic_inv_sub_abs_sub_le`,
  `PaperLib.ValueDistribution.uhpCharacteristic_inv_sub_isBigO`
* `PaperLib.ValueDistribution.uhpProximityReal_exp_eq`,
  `PaperLib.ValueDistribution.uhpCharacteristic_exp_ge`,
  `PaperLib.ValueDistribution.uhpCharacteristic_exp_abs_sub_le`,
  `PaperLib.ValueDistribution.uhpAhlforsShimizu_exp_abs_sub_le`,
  `PaperLib.ValueDistribution.eq_one_of_isBigO_uhpCharacteristic_sub_mul_uhpAhlforsShimizu`,
  `PaperLib.ValueDistribution.eq_two_div_pi_of_isBigO_uhpCharacteristic_sub_ahlforsIntegral`

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5 (Properties 2 and 3).
-/

public section

open Complex Filter InnerProductSpace Laplacian MeasureTheory MeromorphicOn Metric Real Set
open Topology ValueDistribution
open scoped Interval

namespace PaperLib.ValueDistribution

/-! ### Section 1: Connected Component Reduction and Algebraic Preliminaries -/

section SetupAndHelpers

private lemma uhpClosure_subset_connectedComponentIn {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

private lemma uhpCharacteristic_connectedComponentIn {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (r : ℝ) :
    uhpCharacteristic f (connectedComponentIn G Complex.I) r = uhpCharacteristic f G r := by
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀_sub : G₀ ⊆ G := connectedComponentIn_subset G Complex.I
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_connectedComponentIn hG
  have hf₀ : MeromorphicOn f G₀ := hf.mono_set hG₀_sub
  have hpm : ∀ w : ℂ, 0 < w.im → uhpPoleMult f G₀ w = uhpPoleMult f G w := fun w hw ↦ by
    simp only [uhpPoleMult_def]
    rw [divisor_apply hf₀ (hG₀ hw.le), divisor_apply hf (hG hw.le)]
  have hunint : ∀ t : ℝ, uhpCountingUnint f G₀ t = uhpCountingUnint f G t := fun t ↦ by
    simp only [uhpCountingUnint_def]
    congr 1; ext w
    by_cases hcond : 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ t
    · rw [ite_eq_left hcond, ite_eq_left hcond, hpm w hcond.1]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  have hcount : uhpCounting f G₀ r = uhpCounting f G r := by simp only [uhpCounting_def, hunint]
  rw [uhpCharacteristic_def, uhpCharacteristic_def]
  exact congrArg (uhpProximityReal f r + uhpProximityArc f r + ·) hcount

private lemma uhpCharacteristic_eq_zero_of_exists_order_top {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (htop : ∃ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w = ⊤)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic f G r = 0 ∧ uhpAhlforsShimizu f r = 0 := by
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀_open : IsOpen G₀ := hGo.connectedComponentIn
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_connectedComponentIn hG
  have hf₀ : MeromorphicOn f G₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  obtain ⟨w₀, hw₀, hw₀_top⟩ := htop
  have hall_top : ∀ z ∈ G₀, meromorphicOrderAt f z = ⊤ := fun z hz ↦
    hf₀.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_connectedComponentIn hw₀ hz
      hw₀_top
  let F : ℂ → ℂ := toMeromorphicNFOn f G₀
  have hF_nf : MeromorphicNFOn F G₀ := meromorphicNFOn_toMeromorphicNFOn f G₀
  have hF_zero : ∀ z ∈ G₀, F z = 0 := fun z hz ↦ by
    have hne : meromorphicOrderAt F z ≠ 0 := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf₀ hz, hall_top z hz]; exact WithTop.top_ne_coe
    rw [← toMeromorphicNFAt_eq_self.2 (hF_nf hz)]
    exact toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hne
  have hF_sph : ∀ z ∈ G₀, Complex.sphericalDeriv F z = 0 := fun z hz ↦ by
    have hev : F =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (hG₀_open.mem_nhds hz) hF_zero
    simp [Complex.sphericalDeriv_complex_eq, hev.deriv_eq]
  have hdiv_zero : ∀ z : ℂ, uhpPoleMult f G₀ z = 0 := fun z ↦ by
    by_cases hz : z ∈ G₀
    · rw [uhpPoleMult_def, divisor_apply hf₀ hz, hall_top z hz]; simp
    · exact uhpPoleMult_eq_zero_of_notMem hz
  have hcount : uhpCounting F G₀ r = 0 := by
    rw [uhpCounting_toMeromorphicNFOn hf₀ r, uhpCounting_def]
    have hunint : ∀ t : ℝ, uhpCountingUnint f G₀ t = 0 := fun t ↦ by
      rw [uhpCountingUnint_def]
      exact finsum_eq_zero_of_forall_eq_zero fun z ↦ by split_ifs <;> simp [hdiv_zero z]
    simp [hunint]
  have hreal : uhpProximityReal F r = 0 := by
    rw [uhpProximityReal_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ by
      rw [hF_zero _ (hG₀ (by simp)), hF_zero _ (hG₀ (by simp))]; simp,
      intervalIntegral.integral_zero, mul_zero]
  have harc : uhpProximityArc F r = 0 := by
    rw [uhpProximityArc_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hzim := uhpPolarPt_im_nonneg (zero_le_one.trans hr) hθ
      rw [uhpPolarPt_def] at hzim; rw [hF_zero _ (hG₀ hzim)]; simp,
      intervalIntegral.integral_zero, mul_zero]
  have hsh : uhpAhlforsShimizu F r = 0 := by
    rw [uhpAhlforsShimizu_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIcc_of_le hr] at ht
      have hinner : ∫ θ in (0 : ℝ)..Real.pi,
          Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 *
            Real.sin θ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          have hzim := uhpPolarPt_im_nonneg (zero_le_one.trans ht.1) hθ
          rw [uhpPolarPt_def] at hzim; rw [hF_sph _ (hG₀ hzim)]; simp,
          intervalIntegral.integral_zero]
      rw [hinner]; ring, intervalIntegral.integral_zero, mul_zero]
  rw [← uhpCharacteristic_connectedComponentIn hG hf r,
    ← uhpCharacteristic_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr),
    ← uhpAhlforsShimizu_toMeromorphicNFOn hG₀_open hG₀ hf₀ hr,
    uhpCharacteristic_def, hreal, harc, hcount, hsh]
  simp

private lemma half_log_one_add_sq_sub_posLog_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 / 2 : ℝ) * Real.log (1 + x ^ 2) - Real.posLog x ∧
      (1 / 2 : ℝ) * Real.log (1 + x ^ 2) - Real.posLog x ≤ (1 / 2 : ℝ) * Real.log 2 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [(Real.posLog_eq_zero_iff x).mpr (by rw [abs_of_nonneg hx]; exact hx1), sub_zero]
    exact ⟨mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg x])),
      by linarith [Real.log_le_log (by positivity) (by nlinarith : 1 + x ^ 2 ≤ 2)]⟩
  · have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_eq : Real.log (1 + x ^ 2) = 2 * Real.log x + Real.log (1 + 1 / x ^ 2) := by
      rw [show 1 + x ^ 2 = x ^ 2 * (1 + 1 / x ^ 2) by field_simp [hx_pos.ne']; ring,
        Real.log_mul (sq_pos_of_pos hx_pos).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg hx]; exact hx1.le), hlog_eq]
    have hinv_le : 1 / x ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx1.le) (by positivity)
    have hlog_nn : 0 ≤ Real.log (1 + 1 / x ^ 2) :=
      Real.log_nonneg (by linarith [show 0 ≤ 1 / x ^ 2 by positivity])
    have hlog_le : Real.log (1 + 1 / x ^ 2) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩

private lemma analyticOnNhd_finset_prod_sub_pow {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (k : ι → ℕ) (V : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∏ i ∈ s, (z - a i) ^ k i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOnNhd_const]
  | @insert j s hj ih =>
      have hterm : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z - a j) ^ k j) V :=
        (analyticOnNhd_id.sub analyticOnNhd_const).pow _
      simpa only [Finset.prod_insert hj] using hterm.mul ih

private lemma analyticOnNhd_sub_pow_ne_zero {S : Finset ℂ} (k : ℂ → ℕ) {z : ℂ} (hz : z ∉ S) :
    (∏ a ∈ S, (z - a) ^ k a) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ ha ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h ▸ ha))

private lemma countable_preimage_arc_finite {S : Finset ℂ} {s : ℝ} (hs : 0 < s) :
    (Set.Icc 0 Real.pi ∩
      ((fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' (S : Set ℂ))).Countable := by
  have hinj : Set.InjOn (fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I)) (Set.Icc 0 Real.pi) :=
    fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
      have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') heq
      exact Real.injOn_cos hθ₁ hθ₂
        (by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp)
  exact Set.MapsTo.countable_of_injOn (f := fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I))
    (fun _ hθ ↦ hθ.2) (hinj.mono Set.inter_subset_left) S.finite_toSet.countable

private lemma exists_nhds_arc_mem_open {V : Set ℂ} (hVo : IsOpen V) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hV : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt r₀ θ ∈ V) :
    ∃ U ∈ 𝓝 r₀, (∀ s ∈ U, 0 < s) ∧
      ∀ s ∈ U, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
      ext p; exact uhpPolarPt_def p.1 p.2
    rw [hfun]; fun_prop
  have hopen : IsOpen (((fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) ⁻¹' V) ∩ (Set.Ioi 0 ×ˢ Set.univ)) :=
    (hVo.preimage hcont).inter (isOpen_Ioi.prod isOpen_univ)
  have hsub : ({r₀} ×ˢ Set.Icc (0 : ℝ) Real.pi) ⊆
      ((fun p : ℝ × ℝ ↦ uhpPolarPt p.1 p.2) ⁻¹' V) ∩ (Set.Ioi 0 ×ˢ Set.univ) := by
    rintro ⟨s, θ⟩ ⟨hs, hθ⟩; rw [Set.mem_singleton_iff] at hs; subst hs
    exact ⟨hV θ hθ, hr₀, Set.mem_univ _⟩
  obtain ⟨U, W, hUo, _, hr₀U, hpiW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) Real.pi))
      hopen hsub
  refine ⟨U, hUo.mem_nhds (hr₀U rfl), ?_, ?_⟩
  · intro s hs
    have hmem : (s, (0 : ℝ)) ∈ U ×ˢ W := ⟨hs, hpiW ⟨le_rfl, Real.pi_pos.le⟩⟩
    exact (hUW hmem).2.1
  · intro s hs θ hθ
    have hmem : (s, θ) ∈ U ×ˢ W := ⟨hs, hpiW hθ⟩
    exact (hUW hmem).1

private lemma intervalIntegrable_log_norm_sub_uhpRealAvg (a : ℂ) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.log ‖(t : ℂ) - a‖ + Real.log ‖((-t : ℝ) : ℂ) - a‖)) volume r₀ r := by
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) - a‖) volume r₀ r := by
    have hm : MeromorphicOn (fun t : ℝ ↦ (t : ℂ) - a) [[r₀, r]] := fun t _ ↦
      ((Complex.ofRealCLM.analyticAt t).sub analyticAt_const).meromorphicAt
    simpa using hm.intervalIntegrable_log_norm
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖((-t : ℝ) : ℂ) - a‖) volume r₀ r := by
    have hm : MeromorphicOn (fun t : ℝ ↦ ((-t : ℝ) : ℂ) - a) [[r₀, r]] := fun t _ ↦ by
      have ha : AnalyticAt ℝ (fun x : ℝ ↦ -Complex.ofRealCLM x - a) t :=
        ((Complex.ofRealCLM.analyticAt t).neg).sub analyticAt_const
      exact (ha.congr (Eventually.of_forall fun x ↦ by simp)).meromorphicAt
    simpa using hm.intervalIntegrable_log_norm
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2 - 1 / r ^ 2) [[r₀, r]] := by
    rw [uIcc_of_le hr]
    exact (continuousOn_const.div (continuous_pow 2).continuousOn
      fun t (ht : t ∈ Set.Icc r₀ r) ↦ pow_ne_zero 2 (hr₀.trans_le ht.1).ne').sub continuousOn_const
  exact (hi1.add hi2).continuousOn_mul hcont

private lemma intervalIntegrable_log_norm_sub_uhpArcAvg (a : ℂ) (s : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ) volume 0 Real.pi := by
  have hcirc : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖)
      volume 0 (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap, mul_comm] using
      circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (a := a) s
  have hpi := hcirc.mono_set (uIcc_subset_uIcc_left
    (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
  exact hpi.mul_continuousOn Real.continuousOn_sin

private lemma intervalIntegrable_half_log_one_add_real {F : ℂ → ℂ} {S_pole : Finset ℂ}
    {V : Set ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hV : ∀ t ∈ Set.Icc r₀ r, (t : ℂ) ∈ V ∧ ((-t : ℝ) : ℂ) ∈ V)
    {w : ℂ → ℝ} (hw_cont : ContinuousOn w V) (m : ℂ → ℕ)
    (heq : ∀ z ∈ V \ (S_pole : Set ℂ),
      w z = (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2) + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖) :
    let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
    IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (u₁ (t : ℂ) + u₁ ((-t : ℝ) : ℂ))) volume r₀ r := by
  intro u₁
  have hw_r : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (w (t : ℂ) + w ((-t : ℝ) : ℂ))) volume r₀ r := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
        (w (t : ℂ) + w ((-t : ℝ) : ℂ))) [[r₀, r]] := by
      rw [uIcc_of_le hr]
      exact ((continuousOn_const.div (continuous_pow 2).continuousOn
        fun t (ht : t ∈ Set.Icc r₀ r) ↦ pow_ne_zero 2 (hr₀.trans_le ht.1).ne').sub
        continuousOn_const).mul
        ((hw_cont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ (hV t ht).1).add
          (hw_cont.comp (Complex.continuous_ofReal.comp continuous_neg).continuousOn
            fun t ht ↦ (hV t ht).2))
    exact hcont.intervalIntegrable
  have hlog_r : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      ((∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖(t : ℂ) - a‖) +
       (∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖((-t : ℝ) : ℂ) - a‖))) volume r₀ r := by
    have hfun : (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
        ((∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖(t : ℂ) - a‖) +
         (∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖((-t : ℝ) : ℂ) - a‖))) =
        ∑ a ∈ S_pole, fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
          ((m a : ℝ) * Real.log ‖(t : ℂ) - a‖ + (m a : ℝ) * Real.log ‖((-t : ℝ) : ℂ) - a‖) := by
      ext t; rw [Finset.sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hfun]
    exact IntervalIntegrable.sum S_pole fun a _ ↦
      ((intervalIntegrable_log_norm_sub_uhpRealAvg a hr₀ hr).const_mul (m a : ℝ)).congr_ae
        (ae_of_all _ fun t ↦ by ring)
  have hbadR_meas : (volume : Measure ℝ)
      (((fun t : ℝ ↦ (t : ℂ)) ⁻¹' (S_pole : Set ℂ)) ∪
        ((fun t : ℝ ↦ ((-t : ℝ) : ℂ)) ⁻¹' (S_pole : Set ℂ))) = 0 :=
    ((S_pole.finite_toSet.countable.preimage Complex.ofReal_injective).union
      (S_pole.finite_toSet.countable.preimage
        (Complex.ofReal_injective.comp neg_injective))).measure_zero _
  refine (hw_r.sub hlog_r).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hbadR_meas]
    with t ht_not ht
  rw [uIoc_of_le hr] at ht; have ht_icc : t ∈ Set.Icc r₀ r := ⟨ht.1.le, ht.2⟩
  change (1 / t ^ 2 - 1 / r ^ 2) * (w (t : ℂ) + w ((-t : ℝ) : ℂ)) - (1 / t ^ 2 - 1 / r ^ 2) *
      ((∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖(t : ℂ) - a‖) +
        (∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖((-t : ℝ) : ℂ) - a‖)) = _
  rw [heq (t : ℂ) ⟨(hV t ht_icc).1, fun h ↦ ht_not (Or.inl h)⟩,
    heq ((-t : ℝ) : ℂ) ⟨(hV t ht_icc).2, fun h ↦ ht_not (Or.inr h)⟩]; ring

private lemma intervalIntegrable_half_log_one_add_arc {F : ℂ → ℂ} {S_pole : Finset ℂ}
    {V : Set ℂ} {s : ℝ} (hs : 0 < s)
    (hV : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V)
    {w : ℂ → ℝ} (hw_cont : ContinuousOn w V) (m : ℂ → ℕ)
    (heq : ∀ z ∈ V \ (S_pole : Set ℂ),
      w z = (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2) + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖) :
    let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
    IntervalIntegrable
      (fun θ : ℝ ↦ u₁ ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi := by
  intro u₁
  have hp_cont : Continuous (fun θ : ℝ ↦ uhpPolarPt s θ) := by
    rw [show (fun θ : ℝ ↦ uhpPolarPt s θ) =
      fun θ : ℝ ↦ (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from
      funext (uhpPolarPt_def s)]; fun_prop
  have hw_arc : IntervalIntegrable
      (fun θ : ℝ ↦ w ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi := by
    have hcont : ContinuousOn
        (fun θ : ℝ ↦ w (uhpPolarPt s θ) * Real.sin θ) [[(0 : ℝ), Real.pi]] := by
      rw [uIcc_of_le Real.pi_pos.le]
      exact (hw_cont.comp hp_cont.continuousOn hV).mul Real.continuousOn_sin
    simpa [uhpPolarPt_def] using hcont.intervalIntegrable
  have hlog_arc : IntervalIntegrable (fun θ : ℝ ↦ (∑ a ∈ S_pole, (m a : ℝ) *
        Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖) * Real.sin θ) volume 0 Real.pi := by
    have hfun : (fun θ : ℝ ↦ (∑ a ∈ S_pole, (m a : ℝ) *
        Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖) * Real.sin θ) =
        ∑ a ∈ S_pole, fun θ : ℝ ↦ (m a : ℝ) *
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ := by
      ext θ; rw [Finset.sum_apply, Finset.sum_mul]
    rw [hfun]
    exact IntervalIntegrable.sum S_pole fun a _ ↦
      ((intervalIntegrable_log_norm_sub_uhpArcAvg a s).const_mul (m a : ℝ)).congr_ae
        (ae_of_all _ fun θ ↦ by ring)
  refine (hw_arc.sub hlog_arc).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp
    ((countable_preimage_arc_finite (S := S_pole) hs).measure_zero _)] with θ hθ_not hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ; have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
  have heq_z := heq (uhpPolarPt s θ)
    ⟨hV θ hθ_icc, fun h ↦ hθ_not ⟨hθ_icc, by simpa [uhpPolarPt_def] using h⟩⟩
  rw [uhpPolarPt_def] at heq_z
  change w ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ - (∑ a ∈ S_pole, (m a : ℝ) *
      Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖) * Real.sin θ = _
  rw [heq_z]; ring

private lemma laplacian_log_one_add_norm_sq_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    Δ (fun w : ℂ ↦ Real.log (1 + ‖f w‖ ^ 2)) z =
      4 * ‖deriv f z‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 := by
  let ψ : ℂ → ℝ := fun w ↦ Real.log (1 + ‖f w‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 2 ψ z :=
    (contDiffAt_const.add ((hf.contDiffAt (n := 2)).restrict_scalars ℝ |>.norm_sq ℝ)).log
      (by positivity)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv_ψ : ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      fderiv ℝ ψ w v = (2 * ⟪f w, deriv f w * v⟫_ℝ) / (1 + ‖f w‖ ^ 2) := by
    filter_upwards [hf.eventually_analyticAt] with w hfw v
    have hfw_r := hfw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hlog := (hfw_r.norm_sq.const_add 1).log (by positivity)
    rw [hlog.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, innerSL_apply_apply, mul_comm v]
    ring
  have hiter_v (v : ℂ) : iteratedFDeriv ℝ 2 ψ z ![v, v] =
      ((2 * (‖deriv f z * v‖ ^ 2 + ⟪f z, deriv (deriv f) z * v * v⟫_ℝ)) * (1 + ‖f z‖ ^ 2) -
        4 * ⟪f z, deriv f z * v⟫_ℝ ^ 2) / (1 + ‖f z‖ ^ 2) ^ 2 := by
    have hz0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
    have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_id (0 : ℝ))).mul_const v).const_add z
    have hlhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ ψ (z + (t : ℂ) * v) v)
        (iteratedFDeriv ℝ 2 ψ z ![v, v]) 0 := by
      have happ : HasFDerivAt (fun w : ℂ ↦ fderiv ℝ ψ w v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ ψ) z))
          (z + ((0 : ℝ) : ℂ) * v) := by
        rw [hz0]
        exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd_diff.hasFDerivAt
      rw [iteratedFDeriv_two_apply]
      exact happ.comp_hasDerivAt 0 hline
    have hf0 : HasDerivAt f (deriv f z) (z + ((0 : ℝ) : ℂ) * v) :=
      hz0.symm ▸ hf.differentiableAt.hasDerivAt
    have hdf0 : HasDerivAt (deriv f) (deriv (deriv f) z) (z + ((0 : ℝ) : ℂ) * v) :=
      hz0.symm ▸ hf.deriv.differentiableAt.hasDerivAt
    have hg : HasDerivAt (fun t : ℝ ↦ f (z + (t : ℂ) * v)) (deriv f z * v) 0 := by
      simpa [smul_eq_mul, mul_comm, Function.comp_def] using hf0.scomp 0 hline
    have hdg : HasDerivAt (fun t : ℝ ↦ deriv f (z + (t : ℂ) * v) * v)
        (deriv (deriv f) z * v * v) 0 := by
      simpa [smul_eq_mul, mul_comm, Function.comp_def] using (hdf0.scomp 0 hline).mul_const v
    have hnum := (hg.inner ℝ hdg).const_mul 2
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + ‖f (z + (t : ℂ) * v)‖ ^ 2)
        (2 * ⟪f z, deriv f z * v⟫_ℝ) 0 := by
      have hsq : (fun t : ℝ ↦ 1 + ‖f (z + (t : ℂ) * v)‖ ^ 2) =
          fun t : ℝ ↦ 1 + ⟪f (z + (t : ℂ) * v), f (z + (t : ℂ) * v)⟫_ℝ := by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [hsq]
      convert (hg.inner ℝ hg).const_add 1 using 1
      rw [hz0, real_inner_comm (deriv f z * v) (f z)]; ring
    have hev : (fun t : ℝ ↦ fderiv ℝ ψ (z + (t : ℂ) * v) v) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (2 * ⟪f (z + (t : ℂ) * v), deriv f (z + (t : ℂ) * v) * v⟫_ℝ) /
          (1 + ‖f (z + (t : ℂ) * v)‖ ^ 2) :=
      (hline.continuousAt.tendsto.eventually (hz0.symm ▸ hfderiv_ψ)).mono fun _ h ↦ h v
    have hrhs := (hnum.div hden (by positivity)).congr_of_eventuallyEq hev
    rw [hlhs.unique hrhs, hz0, real_inner_self_eq_norm_sq]
    ring
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane ψ) z,
    hiter_v 1, hiter_v I]
  have h1I_sq : ‖deriv f z * I‖ ^ 2 = ‖deriv f z‖ ^ 2 := by simp
  have h1I_cancel : ⟪f z, deriv (deriv f) z⟫_ℝ + ⟪f z, deriv (deriv f) z * I * I⟫_ℝ = 0 := by
    rw [← inner_add_right]
    have hzero : deriv (deriv f) z + deriv (deriv f) z * I * I = 0 := by
      linear_combination deriv (deriv f) z * Complex.I_mul_I
    rw [hzero, inner_zero_right]
  have hinner_sq : ⟪f z, deriv f z⟫_ℝ ^ 2 + ⟪f z, deriv f z * I⟫_ℝ ^ 2 =
      ‖f z‖ ^ 2 * ‖deriv f z‖ ^ 2 := by
    simp only [Complex.inner, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hden_ne : (1 + ‖f z‖ ^ 2) ^ 2 ≠ 0 := by positivity
  simp only [mul_one, show deriv (deriv f) z * I * I = I ^ 2 * deriv (deriv f) z by ring]
    at h1I_cancel ⊢
  field_simp [hden_ne]
  linear_combination 2 * (1 + ‖f z‖ ^ 2) * h1I_sq + 2 * (1 + ‖f z‖ ^ 2) * h1I_cancel -
    4 * hinner_sq

private lemma factorization_potential_props {f : ℂ → ℂ} {G₀ V : Set ℂ} {S : Finset ℂ}
    {g : ℂ → ℂ} (hVo : IsOpen V) (hg_an : AnalyticOnNhd ℂ g V) (hg_ne : ∀ z ∈ V, g z ≠ 0)
    (hF_eq : ∀ z ∈ V, toMeromorphicNFOn f G₀ z = (∏ a ∈ S, (z - a) ^ divisor f G₀ a) * g z) :
    let F := toMeromorphicNFOn f G₀
    let S_zero := S.filter (fun a ↦ 0 ≤ divisor f G₀ a)
    let S_pole := S.filter (fun a ↦ divisor f G₀ a < 0)
    let m : ℂ → ℕ := fun a ↦ (-divisor f G₀ a).toNat
    let N : ℂ → ℂ := fun z ↦ (∏ a ∈ S_zero, (z - a) ^ (divisor f G₀ a).toNat) * g z
    let P : ℂ → ℂ := fun z ↦ ∏ a ∈ S_pole, (z - a) ^ m a
    let w : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (‖N z‖ ^ 2 + ‖P z‖ ^ 2)
    let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
    ContDiffOn ℝ 2 w V ∧
      (∀ z ∈ V \ (S_pole : Set ℂ), P z ≠ 0 ∧ F z = N z / P z) ∧
      (∀ z ∈ V \ (S_pole : Set ℂ),
        w z = u₁ z + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖) ∧
      (∀ z ∈ V \ (S_pole : Set ℂ), (1 / 2 : ℝ) * Δ w z = Complex.sphericalDeriv F z ^ 2) := by
  intro F S_zero S_pole m N P w u₁
  have hN_an : AnalyticOnNhd ℂ N V :=
    (analyticOnNhd_finset_prod_sub_pow S_zero id (fun a ↦ (divisor f G₀ a).toNat) V).mul hg_an
  have hP_an : AnalyticOnNhd ℂ P V := analyticOnNhd_finset_prod_sub_pow S_pole id m V
  have hNP_pos : ∀ z ∈ V, 0 < ‖N z‖ ^ 2 + ‖P z‖ ^ 2 := fun z hz ↦ by
    by_cases hzp : z ∈ S_pole
    · have hz0 : z ∉ S_zero := fun h ↦ by
        have h1 := (Finset.mem_filter.mp h).2; have h2 := (Finset.mem_filter.mp hzp).2; omega
      have hN_ne := mul_ne_zero
        (analyticOnNhd_sub_pow_ne_zero (fun a ↦ (divisor f G₀ a).toNat) hz0) (hg_ne z hz)
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hN_ne), sq_nonneg ‖P z‖]
    · have hP_ne := analyticOnNhd_sub_pow_ne_zero m hzp
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hP_ne), sq_nonneg ‖N z‖]
  have hw_cd : ContDiffOn ℝ 2 w V :=
    contDiffOn_const.mul ((((hN_an.contDiffOn hVo.uniqueDiffOn (n := 2)).restrict_scalars ℝ).norm_sq
      ℝ |>.add (((hP_an.contDiffOn hVo.uniqueDiffOn (n := 2)).restrict_scalars ℝ).norm_sq ℝ)).log
      fun z hz ↦ (hNP_pos z hz).ne')
  have hF_NP : ∀ z ∈ V \ (S_pole : Set ℂ), P z ≠ 0 ∧ F z = N z / P z := fun z hz ↦ by
    refine ⟨analyticOnNhd_sub_pow_ne_zero m hz.2, ?_⟩
    change toMeromorphicNFOn f G₀ z = N z / P z; rw [hF_eq z hz.1]
    have hflt : S.filter (fun a ↦ ¬ 0 ≤ divisor f G₀ a) = S_pole := by
      ext a; simp only [Finset.mem_filter, not_le, S_pole]
    have hS_split : ∏ a ∈ S, (z - a) ^ divisor f G₀ a =
        (∏ a ∈ S_zero, (z - a) ^ divisor f G₀ a) * ∏ a ∈ S_pole, (z - a) ^ divisor f G₀ a := by
      rw [← hflt]; exact (Finset.prod_filter_mul_prod_filter_not S _ _).symm
    have hprod0 : ∏ a ∈ S_zero, (z - a) ^ divisor f G₀ a =
        ∏ a ∈ S_zero, (z - a) ^ (divisor f G₀ a).toNat :=
      Finset.prod_congr rfl fun a ha ↦ by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_filter.mp ha).2]
    have hprodP : ∏ a ∈ S_pole, (z - a) ^ divisor f G₀ a = (P z)⁻¹ := by
      rw [Finset.prod_congr rfl fun a ha ↦ by
        have hneg : divisor f G₀ a < 0 := (Finset.mem_filter.mp ha).2
        rw [show divisor f G₀ a = -(m a : ℤ) by simp only [m]; omega, zpow_neg, zpow_natCast],
        Finset.prod_inv_distrib]
    rw [hS_split, hprod0, hprodP]
    change (∏ a ∈ S_zero, (z - a) ^ (divisor f G₀ a).toNat) * (P z)⁻¹ * g z = N z / P z
    dsimp only [N]; ring
  have hw_split : ∀ z ∈ V \ (S_pole : Set ℂ),
      w z = u₁ z + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖ := fun z hz ↦ by
    obtain ⟨hP_ne, hF_eq_z⟩ := hF_NP z hz
    have hP2_pos : 0 < ‖P z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hP_ne)
    have hsq_eq : ‖N z‖ ^ 2 + ‖P z‖ ^ 2 = ‖P z‖ ^ 2 * (1 + ‖F z‖ ^ 2) := by
      rw [hF_eq_z, norm_div, div_pow]; field_simp [hP2_pos.ne']; ring
    have hlog_P : Real.log ‖P z‖ = ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖ := by
      have hprod_ne : ∀ a ∈ S_pole, ‖z - a‖ ^ m a ≠ 0 := fun a ha ↦
        pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ ha)))
      calc Real.log ‖P z‖
          = Real.log (∏ a ∈ S_pole, ‖z - a‖ ^ m a) := by simp [P, norm_prod, norm_pow]
        _ = ∑ a ∈ S_pole, Real.log (‖z - a‖ ^ m a) := Real.log_prod hprod_ne
        _ = ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖ :=
            Finset.sum_congr rfl fun a _ ↦ Real.log_pow _ _
    dsimp only [w, u₁]
    rw [hsq_eq, Real.log_mul hP2_pos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat, hlog_P]
    ring
  have hlap_eq : ∀ z ∈ V \ (S_pole : Set ℂ),
      (1 / 2 : ℝ) * Δ w z = Complex.sphericalDeriv F z ^ 2 := fun z hz ↦ by
    have hnhds : V \ (S_pole : Set ℂ) ∈ 𝓝 z := (hVo.sdiff S_pole.finite_toSet.isClosed).mem_nhds hz
    have hP_ne : P z ≠ 0 := (hF_NP z hz).1
    have hF_ev : F =ᶠ[𝓝 z] fun ζ ↦ N ζ / P ζ :=
      Filter.eventually_of_mem hnhds fun ζ hζ ↦ (hF_NP ζ hζ).2
    have hNP_an : AnalyticAt ℂ (fun ζ ↦ N ζ / P ζ) z := (hN_an z hz.1).div (hP_an z hz.1) hP_ne
    have hlog_cd : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ Real.log (1 + ‖(N / P) ζ‖ ^ 2)) z :=
      (contDiffAt_const.add
        ((hNP_an.contDiffAt (n := 2)).restrict_scalars ℝ |>.norm_sq ℝ)).log (by positivity)
    have h1 : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ (1 / 2 : ℝ) • Real.log (1 + ‖(N / P) ζ‖ ^ 2)) z :=
      (contDiffAt_const (c := (1 / 2 : ℝ))).smul hlog_cd
    have hP_har := (hP_an z hz.1).harmonicAt_log_norm hP_ne
    have hw_ev : w =ᶠ[𝓝 z] fun ζ : ℂ ↦
        (1 / 2 : ℝ) • Real.log (1 + ‖(N / P) ζ‖ ^ 2) + Real.log ‖P ζ‖ := by
      filter_upwards [hnhds] with ζ hζ
      have hPζ_ne : ‖P ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (hF_NP ζ hζ).1
      have hsq : ‖N ζ‖ ^ 2 + ‖P ζ‖ ^ 2 = ‖P ζ‖ ^ 2 * (1 + ‖(N / P) ζ‖ ^ 2) := by
        simp only [Pi.div_apply, norm_div, div_pow]; field_simp [hPζ_ne]; ring
      dsimp only [w]
      rw [hsq, Real.log_mul (pow_ne_zero 2 hPζ_ne) (by positivity), Real.log_pow, Nat.cast_ofNat,
        smul_eq_mul]; ring
    have hlap_w : Δ w z = (1 / 2 : ℝ) * (4 * ‖deriv (N / P) z‖ ^ 2 /
        (1 + ‖(N / P) z‖ ^ 2) ^ 2) := by
      rw [(laplacian_congr_nhds hw_ev).eq_of_nhds]
      have hfadd : (fun ζ ↦ (1 / 2 : ℝ) • Real.log (1 + ‖(N / P) ζ‖ ^ 2) + Real.log ‖P ζ‖) =
          (fun ζ ↦ (1 / 2 : ℝ) • Real.log (1 + ‖(N / P) ζ‖ ^ 2)) +
            (fun ζ ↦ Real.log ‖P ζ‖) := rfl
      rw [hfadd, h1.laplacian_add hP_har.1, hP_har.2.eq_of_nhds, Pi.zero_apply, add_zero]
      change Δ ((1 / 2 : ℝ) • fun ζ : ℂ ↦ Real.log (1 + ‖(N / P) ζ‖ ^ 2)) z = _
      rw [laplacian_smul (1 / 2 : ℝ) hlog_cd, smul_eq_mul]
      exact congrArg ((1 / 2 : ℝ) * ·) (laplacian_log_one_add_norm_sq_of_analyticAt hNP_an)
    rw [hlap_w, Complex.sphericalDeriv_complex_eq, hF_ev.deriv_eq, hF_ev.eq_of_nhds, div_pow]
    change _ = ‖deriv (N / P) z‖ ^ 2 / (1 + ‖(N / P) z‖ ^ 2) ^ 2; ring
  exact ⟨hw_cd, hF_NP, hw_split, hlap_eq⟩

private lemma uhpCarlemanErr_factorization_split {F : ℂ → ℂ} {S_pole : Finset ℂ} {V : Set ℂ}
    {w : ℂ → ℝ} (hVo : IsOpen V) (hw_cd : ContDiffOn ℝ 2 w V) (m : ℂ → ℕ)
    (hw_split : ∀ z ∈ V \ (S_pole : Set ℂ),
      w z = (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2) + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hV_ann : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V)
    (ha_cond : ∀ a ∈ S_pole, a.im < 0 ∨ ‖a‖ ≠ r₀) :
    let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
    uhpCarlemanErr w r₀ r =
      uhpRealAvg u₁ r₀ r + uhpArcAvg u₁ r - uhpArcAvg u₁ r₀ -
        ((r₀ ^ 3 * deriv (uhpArcAvg u₁) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) +
      ∑ a ∈ S_pole, (m a : ℝ) * uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r := by
  intro u₁
  have hV_real : ∀ t ∈ Set.Icc r₀ r, (t : ℂ) ∈ V ∧ ((-t : ℝ) : ℂ) ∈ V := fun t ht ↦
    ⟨uhpPolarPt_zero t ▸ hV_ann t ht 0 ⟨le_rfl, Real.pi_pos.le⟩,
      uhpPolarPt_pi t ▸ hV_ann t ht Real.pi ⟨Real.pi_pos.le, le_rfl⟩⟩
  have harc_diff_a : ∀ a ∈ S_pole,
      DifferentiableAt ℝ (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀ := fun a ha ↦ by
    rcases ha_cond a ha with him_neg | har₀
    · let Wa : Set ℂ := {z : ℂ | a.im < z.im}
      have ha_har : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - a‖) Wa := fun z hz ↦
        (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
          (sub_ne_zero.mpr fun h ↦ by
            dsimp only [id_eq] at h; rw [h] at hz; exact absurd hz (by simp [Wa]))
      exact differentiableAt_uhpArcAvg_of_contDiffOn
        (isOpen_lt continuous_const Complex.continuous_im) ha_har.contDiffOn hr₀
        fun θ hθ ↦ him_neg.trans_le (uhpPolarPt_im_nonneg hr₀.le hθ)
    · exact (hasDerivAt_uhpArcAvg_log_norm_sub hr₀ har₀).differentiableAt
  have harc_diff_w : DifferentiableAt ℝ (uhpArcAvg w) r₀ :=
    differentiableAt_uhpArcAvg_of_contDiffOn hVo hw_cd hr₀ (hV_ann r₀ ⟨le_rfl, hr⟩)
  let logTerm : ℂ → ℂ → ℝ := fun a z ↦ (m a : ℝ) * Real.log ‖z - a‖
  let sumLog : ℂ → ℝ := fun z ↦ ∑ a ∈ S_pole, logTerm a z
  have hreal_w : uhpRealAvg w r₀ r = uhpRealAvg u₁ r₀ r +
      ∑ a ∈ S_pole, (m a : ℝ) * uhpRealAvg (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r := by
    have hu1_int := intervalIntegrable_half_log_one_add_real hr₀ hr hV_real hw_cd.continuousOn m
      hw_split
    have hlog_int : ∀ a ∈ S_pole, IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
        (logTerm a (t : ℂ) + logTerm a ((-t : ℝ) : ℂ))) volume r₀ r := fun a _ ↦
      ((intervalIntegrable_log_norm_sub_uhpRealAvg a hr₀ hr).const_mul (m a : ℝ)).congr_ae
        (ae_of_all _ fun t ↦ by change _ = (1 / t ^ 2 - 1 / r ^ 2) *
          ((m a : ℝ) * Real.log ‖(t : ℂ) - a‖ + (m a : ℝ) * Real.log ‖((-t : ℝ) : ℂ) - a‖); ring)
    have hsum_int : IntervalIntegrable (fun t : ℝ ↦
        (1 / t ^ 2 - 1 / r ^ 2) * (sumLog (t : ℂ) + sumLog ((-t : ℝ) : ℂ))) volume r₀ r := by
      have hfun : (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
          (sumLog (t : ℂ) + sumLog ((-t : ℝ) : ℂ))) = ∑ a ∈ S_pole, fun t : ℝ ↦
          (1 / t ^ 2 - 1 / r ^ 2) * (logTerm a (t : ℂ) + logTerm a ((-t : ℝ) : ℂ)) := by
        ext t; dsimp only [sumLog]; rw [Finset.sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [hfun]; exact IntervalIntegrable.sum S_pole hlog_int
    have hbadR_meas : (volume : Measure ℝ)
        (((fun t : ℝ ↦ (t : ℂ)) ⁻¹' (S_pole : Set ℂ)) ∪
          ((fun t : ℝ ↦ ((-t : ℝ) : ℂ)) ⁻¹' (S_pole : Set ℂ))) = 0 :=
      ((S_pole.finite_toSet.countable.preimage Complex.ofReal_injective).union
        (S_pole.finite_toSet.countable.preimage
          (Complex.ofReal_injective.comp neg_injective))).measure_zero _
    have hw_congr : uhpRealAvg w r₀ r = uhpRealAvg (fun z ↦ u₁ z + sumLog z) r₀ r := by
      rw [uhpRealAvg_def, uhpRealAvg_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hbadR_meas]
        with t ht_not ht
      rw [uIoc_of_le hr] at ht; have ht_icc : t ∈ Set.Icc r₀ r := ⟨ht.1.le, ht.2⟩
      rw [hw_split (t : ℂ) ⟨(hV_real t ht_icc).1, fun h ↦ ht_not (Or.inl h)⟩,
        hw_split ((-t : ℝ) : ℂ) ⟨(hV_real t ht_icc).2, fun h ↦ ht_not (Or.inr h)⟩]
    rw [hw_congr, uhpRealAvg_add hu1_int hsum_int, uhpRealAvg_sum S_pole logTerm hlog_int]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ uhpRealAvg_const_mul _ _ _ _
  have harc_split_of : ∀ {s : ℝ}, 0 < s →
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V) →
      uhpArcAvg w s = uhpArcAvg u₁ s +
        ∑ a ∈ S_pole, (m a : ℝ) * uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s := by
    intro s hs_pos hVs
    have hu1_int := intervalIntegrable_half_log_one_add_arc hs_pos hVs hw_cd.continuousOn m hw_split
    have hlog_int : ∀ a ∈ S_pole, IntervalIntegrable (fun θ : ℝ ↦
        logTerm a ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi :=
      fun a _ ↦ ((intervalIntegrable_log_norm_sub_uhpArcAvg a s).const_mul (m a : ℝ)).congr_ae
        (ae_of_all _ fun θ : ℝ ↦ by dsimp only [logTerm]; ring)
    have hsum_int : IntervalIntegrable (fun θ : ℝ ↦
        sumLog ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) volume 0 Real.pi := by
      have hfun : (fun θ : ℝ ↦ sumLog ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) =
          ∑ a ∈ S_pole, fun θ : ℝ ↦
            logTerm a ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ := by
        ext θ; dsimp only [sumLog]; rw [Finset.sum_apply, Finset.sum_mul]
      rw [hfun]; exact IntervalIntegrable.sum S_pole hlog_int
    have hw_congr : uhpArcAvg w s = uhpArcAvg (fun z ↦ u₁ z + sumLog z) s := by
      rw [uhpArcAvg_def, uhpArcAvg_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp
        ((countable_preimage_arc_finite (S := S_pole) hs_pos).measure_zero _)] with θ hθ_not hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ; have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
      have heq_z := hw_split (uhpPolarPt s θ)
        ⟨hVs θ hθ_icc, fun h ↦ hθ_not ⟨hθ_icc, by simpa [uhpPolarPt_def] using h⟩⟩
      rw [uhpPolarPt_def] at heq_z; rw [heq_z]
    rw [hw_congr, uhpArcAvg_add hu1_int hsum_int, uhpArcAvg_sum S_pole logTerm hlog_int]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ uhpArcAvg_const_mul _ _ _
  have harc_deriv_w : deriv (uhpArcAvg w) r₀ = deriv (uhpArcAvg u₁) r₀ +
      ∑ a ∈ S_pole, (m a : ℝ) * deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀ := by
    obtain ⟨U, hU_mem, hU_pos, hU_V⟩ :=
      exists_nhds_arc_mem_open hVo hr₀ (hV_ann r₀ ⟨le_rfl, hr⟩)
    let g_sum : ℝ → ℝ := fun s ↦
      ∑ a ∈ S_pole, (m a : ℝ) * uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s
    have hev_eq : uhpArcAvg u₁ =ᶠ[𝓝 r₀] uhpArcAvg w - g_sum := by
      filter_upwards [hU_mem] with s hs
      have hsp := harc_split_of (hU_pos s hs) (hU_V s hs)
      change uhpArcAvg u₁ s = uhpArcAvg w s - g_sum s; linarith [hsp]
    have hdiff_sum : DifferentiableAt ℝ g_sum r₀ :=
      DifferentiableAt.fun_sum fun a ha ↦ (harc_diff_a a ha).const_mul (m a : ℝ)
    have hderiv_sum : deriv g_sum r₀ =
        ∑ a ∈ S_pole, (m a : ℝ) * deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀ := by
      have hsum_fn : g_sum = ∑ a ∈ S_pole, fun s ↦
          (m a : ℝ) * uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s := by ext s; simp [g_sum]
      rw [hsum_fn, deriv_sum fun a ha ↦ (harc_diff_a a ha).const_mul (m a : ℝ)]
      exact Finset.sum_congr rfl fun a ha ↦
        ((harc_diff_a a ha).hasDerivAt.const_mul (m a : ℝ)).deriv
    have hd_eq := hev_eq.deriv_eq
    rw [deriv_sub harc_diff_w hdiff_sum, hderiv_sum] at hd_eq; linarith
  have harc_r := harc_split_of (hr₀.trans_le hr) (hV_ann r ⟨hr, le_rfl⟩)
  have harc_r₀ := harc_split_of hr₀ (hV_ann r₀ ⟨le_rfl, hr⟩)
  simp only [uhpCarlemanErr_def, uhpCarlemanComb_def, hreal_w, harc_r, harc_r₀, harc_deriv_w]
  have hfactor : ((r₀ ^ 3 * (deriv (uhpArcAvg u₁) r₀ + ∑ a ∈ S_pole, (m a : ℝ) *
      deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀)) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) =
      ((r₀ ^ 3 * deriv (uhpArcAvg u₁) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) +
      ∑ a ∈ S_pole, (m a : ℝ) * (((r₀ ^ 3 *
        deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2)) := by
    rw [mul_add, add_div, add_mul]; congr 1
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor]; simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma uhpCounting_sub_poles_err_bounds {f : ℂ → ℂ} {G₀ V : Set ℂ} {S : Finset ℂ}
    {r₀ r : ℝ} (hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀) (hf₀ : MeromorphicOn f G₀)
    (hKV : Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ V)
    (hS_iff : ∀ a, a ∈ S ↔ a ∈ (divisor (toMeromorphicNFOn f G₀) V).support)
    (hD_eq : ∀ z ∈ V, divisor (toMeromorphicNFOn f G₀) V z = divisor f G₀ z)
    (hr₀_gt1 : 1 < r₀) (hr : r₀ ≤ r)
    (hr₀_div : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = r₀ → divisor f G₀ z = 0) :
    let F := toMeromorphicNFOn f G₀
    let S_pole := S.filter (fun a ↦ divisor f G₀ a < 0)
    let m : ℂ → ℕ := fun a ↦ (-divisor f G₀ a).toNat
    let C_pole0 : ℝ := 2 * ∑ᶠ w : ℂ,
      if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r₀ then (uhpPoleMult F G₀ w : ℝ) else 0
    0 ≤ uhpCounting F G₀ r -
        ∑ a ∈ S_pole, (m a : ℝ) * uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r ∧
      uhpCounting F G₀ r -
        ∑ a ∈ S_pole, (m a : ℝ) * uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r ≤ C_pole0 := by
  classical
  intro F S_pole m C_pole0
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr1 : 1 ≤ r := hr₀_gt1.le.trans hr
  have ha_cond : ∀ a ∈ S_pole, a.im < 0 ∨ ‖a‖ ≠ r₀ := fun a ha ↦ by
    by_contra hnot; push Not at hnot
    have ha_div0 : divisor f G₀ a = 0 := hr₀_div a hnot.1 hnot.2
    have ha_neg : divisor f G₀ a < 0 := (Finset.mem_filter.mp ha).2
    omega
  let f_cnt : ℂ → ℝ := fun a ↦
    if 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ < r then
      2 * ((uhpPoleMult F G₀ a : ℝ) * ((1 / ‖a‖ - ‖a‖ / r ^ 2) * (a.im / ‖a‖))) else 0
  let f_err : ℂ → ℝ := fun a ↦
    if 0 < a.im ∧ r₀ < ‖a‖ ∧ ‖a‖ < r then
      2 * ((uhpPoleMult F G₀ a : ℝ) * ((1 / ‖a‖ - ‖a‖ / r ^ 2) * (a.im / ‖a‖))) else 0
  let f_diff : ℂ → ℝ := fun a ↦
    if 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ ≤ r₀ then (uhpPoleMult F G₀ a : ℝ) else 0
  have mem_S_pole : ∀ {a : ℂ}, 0 < a.im → ‖a‖ ≤ r → 0 < uhpPoleMult F G₀ a → a ∈ S_pole := by
    intro a him hle hpos
    have haV : a ∈ V := hKV ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, him.le⟩
    have ha_div : divisor F V a < 0 := by
      rw [hD_eq a haV]; by_contra hnn; push Not at hnn
      have hpm0 : uhpPoleMult F G₀ a = 0 := by
        change uhpPoleMult (toMeromorphicNFOn f G₀) G₀ a = 0
        rw [uhpPoleMult_def, MeromorphicOn.divisor_of_toMeromorphicNFOn hf₀]; omega
      omega
    exact Finset.mem_filter.mpr ⟨(hS_iff a).mpr (Function.mem_support.mpr ha_div.ne),
      hD_eq a haV ▸ ha_div⟩
  have hcnt_eq : uhpCounting F G₀ r = ∑ a ∈ S_pole, f_cnt a := by
    rw [uhpCounting_eq_finsum F hG₀ hr1]
    have hsupp : Function.support (fun a : ℂ ↦
        if 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ < r then
          (uhpPoleMult F G₀ a : ℝ) * ((1 / ‖a‖ - ‖a‖ / r ^ 2) * (a.im / ‖a‖)) else 0) ⊆
        S_pole := fun a ha ↦ by
      rw [Function.mem_support] at ha
      split_ifs at ha with hc
      · exact Finset.mem_coe.mpr (mem_S_pole hc.1 hc.2.2.le
          (Nat.pos_of_ne_zero fun h0 ↦ ha (by simp [h0])))
      · exact absurd rfl ha
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [f_cnt]; split_ifs <;> ring
  have herr_eq : ∑ a ∈ S_pole,
      (m a : ℝ) * uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r = ∑ a ∈ S_pole, f_err a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [uhpCarlemanErr_log_norm_sub hr₀_pos hr (ha_cond a ha)]
    have hpm_eq : (m a : ℝ) = (uhpPoleMult F G₀ a : ℝ) := by
      dsimp only [m, uhpPoleMult_def]
      change ((-(divisor f G₀ a)).toNat : ℝ) =
        ((-(divisor (toMeromorphicNFOn f G₀) G₀ a)).toNat : ℝ)
      rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hf₀]
    dsimp only [f_err]; rw [hpm_eq]; split_ifs <;> ring
  have hdiff_eq : C_pole0 = 2 * ∑ a ∈ S_pole, f_diff a := by
    dsimp only [C_pole0, f_diff]; congr 1
    have hsupp : Function.support f_diff ⊆ S_pole := fun a ha ↦ by
      rw [Function.mem_support] at ha; dsimp only [f_diff] at ha
      split_ifs at ha with hc
      · exact Finset.mem_coe.mpr (mem_S_pole hc.1 (hc.2.2.trans hr)
          (Nat.pos_of_ne_zero fun h0 ↦ ha (by simp [h0])))
      · exact absurd rfl ha
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [hcnt_eq, herr_eq, hdiff_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hker_nn (a : ℂ) (hc : 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ < r) : 0 ≤ 1 / ‖a‖ - ‖a‖ / r ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr1))
      (zero_lt_one.trans hc.2.1)]
    nlinarith [hc.2.2]
  refine ⟨Finset.sum_nonneg fun a _ ↦ ?_, Finset.sum_le_sum fun a _ ↦ ?_⟩
  · dsimp only [f_cnt, f_err]
    by_cases hc : 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ < r
    · by_cases hgt : r₀ < ‖a‖
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hgt, hc.2.2⟩, sub_self]
      · rw [ite_eq_left hc, ite_eq_right (fun h ↦ hgt h.2.1), sub_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hker_nn a hc) (div_nonneg hc.1.le (zero_lt_one.trans hc.2.1).le)))
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.1, hr₀_gt1.trans h.2.1, h.2.2⟩), sub_self]
  · dsimp only [f_cnt, f_err, f_diff]
    by_cases hc : 0 < a.im ∧ 1 < ‖a‖ ∧ ‖a‖ < r
    · have ha_pos : 0 < ‖a‖ := zero_lt_one.trans hc.2.1
      have h1 : 1 / ‖a‖ - ‖a‖ / r ^ 2 ≤ 1 := by
        linarith [div_le_one_of_le₀ hc.2.1.le ha_pos.le, show (0 : ℝ) ≤ ‖a‖ / r ^ 2 by positivity]
      have h2 : a.im / ‖a‖ ≤ 1 :=
        (div_le_one ha_pos).mpr ((le_abs_self a.im).trans (Complex.abs_im_le_norm a))
      have hker_le : (1 / ‖a‖ - ‖a‖ / r ^ 2) * (a.im / ‖a‖) ≤ 1 := by
        nlinarith [hker_nn a hc, div_nonneg hc.1.le ha_pos.le]
      by_cases hgt : r₀ < ‖a‖
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hgt, hc.2.2⟩, sub_self]; split_ifs <;> positivity
      · rw [ite_eq_left hc, ite_eq_right (fun h ↦ hgt h.2.1), sub_zero,
          ite_eq_left ⟨hc.1, hc.2.1, not_lt.mp hgt⟩]
        nlinarith [Nat.cast_nonneg (α := ℝ) (uhpPoleMult F G₀ a)]
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.1, hr₀_gt1.trans h.2.1, h.2.2⟩), sub_self]
      split_ifs <;> positivity

private lemma uhpRealAvg_and_arcAvg_half_log_bounds {F : ℂ → ℂ} {G₀ V : Set ℂ} {S_pole : Finset ℂ}
    (hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀) (hF_m : MeromorphicOn F G₀)
    {w : ℂ → ℝ} (hw_cont : ContinuousOn w V) (m : ℂ → ℕ)
    (hw_split : ∀ z ∈ V \ (S_pole : Set ℂ),
      w z = (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2) + ∑ a ∈ S_pole, (m a : ℝ) * Real.log ‖z - a‖)
    {r₀ r : ℝ} (hr₀_gt1 : 1 < r₀) (hr : r₀ ≤ r)
    (hV_ann : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V) :
    let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
    (0 ≤ uhpRealAvg u₁ r₀ r - (1 / Real.pi) * ∫ t in r₀..r,
        (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) ∧
      uhpRealAvg u₁ r₀ r - (1 / Real.pi) * ∫ t in r₀..r,
        (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) ≤
        (1 / Real.pi) * Real.log 2) ∧
    (0 ≤ uhpArcAvg u₁ r - uhpProximityArc F r ∧
      uhpArcAvg u₁ r - uhpProximityArc F r ≤ (2 / Real.pi) * Real.log 2) := by
  intro u₁
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr1 : 1 ≤ r := hr₀_gt1.le.trans hr
  have hV_real : ∀ t ∈ Set.Icc r₀ r, (t : ℂ) ∈ V ∧ ((-t : ℝ) : ℂ) ∈ V := fun t ht ↦
    ⟨uhpPolarPt_zero t ▸ hV_ann t ht 0 ⟨le_rfl, Real.pi_pos.le⟩,
      uhpPolarPt_pi t ▸ hV_ann t ht Real.pi ⟨Real.pi_pos.le, le_rfl⟩⟩
  refine ⟨?_, ?_⟩
  · have hu1_int := intervalIntegrable_half_log_one_add_real hr₀_pos hr hV_real hw_cont m hw_split
    have hpos_int : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
        (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖)) volume r₀ r :=
      (intervalIntegrable_uhpProximityReal hG₀ hF_m hr1).mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le hr1]; exact ⟨hr₀_gt1.le, hr⟩))
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) [[r₀, r]] := by
      rw [uIcc_of_le hr]
      exact continuousOn_const.div (continuous_pow 2).continuousOn
        fun t (ht : t ∈ Set.Icc r₀ r) ↦ pow_ne_zero 2 (hr₀_pos.trans_le ht.1).ne'
    have hker_cont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2 - 1 / r ^ 2) [[r₀, r]] :=
      hinv_cont.sub continuousOn_const
    have hker_nn : ∀ t ∈ Set.Icc r₀ r, 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := fun t ht ↦
      sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (hr₀_pos.trans_le ht.1))
        (pow_le_pow_left₀ (hr₀_pos.le.trans ht.1) ht.2 2))
    have hker_int_le : ∫ t in r₀..r, (1 / t ^ 2 - 1 / r ^ 2) ≤ 1 := by
      have hmono := intervalIntegral.integral_mono_on hr
        (hker_cont.intervalIntegrable (μ := volume)) (hinv_cont.intervalIntegrable (μ := volume))
        fun _ _ ↦ by linarith [show 0 ≤ 1 / r ^ 2 by positivity]
      have hd : ∀ t ∈ uIcc r₀ r, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (1 / t ^ 2) t := fun t ht ↦ by
        rw [uIcc_of_le hr] at ht
        simpa [one_div] using (hasDerivAt_inv (hr₀_pos.trans_le ht.1).ne').fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hinv_cont.intervalIntegrable (μ := volume))] at hmono
      linarith [inv_le_one_of_one_le₀ hr₀_gt1.le, show (0 : ℝ) ≤ r⁻¹ by positivity]
    rw [uhpRealAvg_def, ← mul_sub, ← intervalIntegral.integral_sub hu1_int hpos_int]
    refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun t ht ↦ ?_), ?_⟩
    · have h1 := (half_log_one_add_sq_sub_posLog_bounds (norm_nonneg (F (t : ℂ)))).1
      have h2 := (half_log_one_add_sq_sub_posLog_bounds (norm_nonneg (F ((-t : ℝ) : ℂ)))).1
      have hk := hker_nn t ht; dsimp only [u₁]; nlinarith
    · calc (1 / Real.pi) * ∫ t in r₀..r, ((1 / t ^ 2 - 1 / r ^ 2) *
            (u₁ (t : ℂ) + u₁ ((-t : ℝ) : ℂ)) - (1 / t ^ 2 - 1 / r ^ 2) *
              (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖))
          ≤ (1 / Real.pi) * ∫ t in r₀..r, (1 / t ^ 2 - 1 / r ^ 2) * Real.log 2 := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr
              (hu1_int.sub hpos_int)
              ((hker_cont.mul continuousOn_const).intervalIntegrable (μ := volume))
              fun t ht ↦ ?_) (by positivity)
            have h1 := (half_log_one_add_sq_sub_posLog_bounds (norm_nonneg (F (t : ℂ)))).2
            have h2 := (half_log_one_add_sq_sub_posLog_bounds (norm_nonneg (F ((-t : ℝ) : ℂ)))).2
            have hk := hker_nn t ht; dsimp only [u₁]; nlinarith
        _ = (1 / Real.pi) * ((∫ t in r₀..r, (1 / t ^ 2 - 1 / r ^ 2)) * Real.log 2) := by
            rw [intervalIntegral.integral_mul_const]
        _ ≤ (1 / Real.pi) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
              (by positivity)
  · have hu1_int := intervalIntegrable_half_log_one_add_arc (hr₀_pos.trans_le hr)
      (hV_ann r ⟨hr, le_rfl⟩) hw_cont m hw_split
    have hpos_int := intervalIntegrable_uhpProximityArc hG₀ hF_m (zero_le_one.trans hr1)
    have hconst_int : IntervalIntegrable
        (fun θ : ℝ ↦ ((1 / 2 : ℝ) * Real.log 2) * Real.sin θ) volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    rw [uhpArcAvg_def, uhpProximityArc_def, ← mul_sub,
      ← intervalIntegral.integral_sub hu1_int hpos_int]
    refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le
        fun θ hθ ↦ ?_), ?_⟩
    · have h1 := (half_log_one_add_sq_sub_posLog_bounds
        (norm_nonneg (F ((r : ℂ) * Complex.exp (θ * Complex.I))))).1
      have hsin := Real.sin_nonneg_of_mem_Icc hθ; dsimp only [u₁]; nlinarith
    · calc (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
            (u₁ ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ -
              Real.posLog ‖F ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ)
          ≤ (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
              ((1 / 2 : ℝ) * Real.log 2) * Real.sin θ := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.pi_pos.le
              (hu1_int.sub hpos_int) hconst_int fun θ hθ ↦ ?_) (by positivity)
            have h2 := (half_log_one_add_sq_sub_posLog_bounds
              (norm_nonneg (F ((r : ℂ) * Complex.exp (θ * Complex.I))))).2
            have hsin := Real.sin_nonneg_of_mem_Icc hθ; dsimp only [u₁]; nlinarith
        _ = (2 / (Real.pi * r)) * Real.log 2 := by
            rw [intervalIntegral.integral_const_mul, integral_sin]
            simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]; ring
        _ ≤ (2 / Real.pi) * Real.log 2 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos
              (le_mul_of_one_le_right Real.pi_pos.le hr1)) (Real.log_nonneg (by norm_num))

private lemma uhp_tail_bounds {F : ℂ → ℂ} {G₀ : Set ℂ}
    (hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀) (hF_m : MeromorphicOn F G₀)
    {w : ℂ → ℝ} {r₀ r : ℝ} (hr₀_gt1 : 1 < r₀) (hr : r₀ ≤ r)
    (hlap_arc_eq : ∀ t ∈ Set.Icc r₀ r, uhpLapArc w t = ∫ θ in (0 : ℝ)..Real.pi,
      Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) :
    let C_real0 : ℝ := (1 / Real.pi) * ∫ t in (1 : ℝ)..r₀,
      (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖)
    let C_sh0 : ℝ := (2 / Real.pi) * ∫ t in (1 : ℝ)..r₀, ∫ θ in (0 : ℝ)..Real.pi,
      Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ
    (0 ≤ uhpProximityReal F r - (1 / Real.pi) * ∫ t in r₀..r,
        (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) ∧
      uhpProximityReal F r - (1 / Real.pi) * ∫ t in r₀..r,
        (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) ≤
        C_real0) ∧
    (0 ≤ uhpAhlforsShimizu F r -
        (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc w t * t ∧
      uhpAhlforsShimizu F r -
        (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc w t * t ≤ C_sh0) := by
  intro C_real0 C_sh0
  have hr1 : 1 ≤ r := hr₀_gt1.le.trans hr
  have hr₀_mem : r₀ ∈ uIcc (1 : ℝ) r := by rw [uIcc_of_le hr1]; exact ⟨hr₀_gt1.le, hr⟩
  refine ⟨?_, ?_⟩
  · have hi_full := intervalIntegrable_uhpProximityReal hG₀ hF_m hr1
    have hi1 := hi_full.mono_set (uIcc_subset_uIcc_left hr₀_mem)
    have hi2 := hi_full.mono_set (uIcc_subset_uIcc_right hr₀_mem)
    have heq_tail : uhpProximityReal F r - (1 / Real.pi) * ∫ t in r₀..r,
          (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) =
        (1 / Real.pi) * ∫ t in (1 : ℝ)..r₀, (1 / t ^ 2 - 1 / r ^ 2) *
          (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) := by
      rw [uhpProximityReal_def, ← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
        hi1 hi2]; ring
    rw [heq_tail]
    have hint_pos : IntervalIntegrable
        (fun t : ℝ ↦ Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖) volume 1 r₀ :=
      (intervalIntegrable_posLog_norm_ofReal hG₀ hF_m 1 r₀).add
        (intervalIntegrable_posLog_norm_neg_ofReal hG₀ hF_m 1 r₀)
    refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr₀_gt1.le fun t ht ↦
      mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
        (sq_pos_of_pos (zero_lt_one.trans_le ht.1))
        (pow_le_pow_left₀ (zero_le_one.trans ht.1) (ht.2.trans hr) 2)))
        (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)),
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr₀_gt1.le hi1 hint_pos
        fun t ht ↦ ?_) (by positivity)⟩
    have hker_le : 1 / t ^ 2 - 1 / r ^ 2 ≤ 1 := by
      linarith [div_le_one_of_le₀ (one_le_pow₀ ht.1) (by positivity : (0 : ℝ) ≤ t ^ 2),
        show (0 : ℝ) ≤ 1 / r ^ 2 by positivity]
    nlinarith [Real.posLog_nonneg (x := ‖F (t : ℂ)‖),
      Real.posLog_nonneg (x := ‖F ((-t : ℝ) : ℂ)‖)]
  · have h_eq : (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc w t * t =
        (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * (∫ θ in (0 : ℝ)..Real.pi,
          Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) *
          t := congrArg _ (intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hr] at ht; rw [hlap_arc_eq t ht])
    have hi_full := intervalIntegrable_uhpAhlforsShimizu hG₀ hF_m hr1
    have hi1 := hi_full.mono_set (uIcc_subset_uIcc_left hr₀_mem)
    have hi2 := hi_full.mono_set (uIcc_subset_uIcc_right hr₀_mem)
    have hsh_tail : uhpAhlforsShimizu F r -
          (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc w t * t =
        (2 / Real.pi) * ∫ t in (1 : ℝ)..r₀, (1 / t - t / r ^ 2) * (∫ θ in (0 : ℝ)..Real.pi,
          Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) *
          t := by
      rw [h_eq, uhpAhlforsShimizu_def, ← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
        hi1 hi2]; ring
    rw [hsh_tail]
    have hinner_nn (t : ℝ) : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ :=
      intervalIntegral.integral_nonneg Real.pi_pos.le
        fun _ hθ ↦ mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ)
    refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr₀_gt1.le fun t ht ↦ ?_),
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr₀_gt1.le hi1
        (intervalIntegrable_uhpAhlforsShimizu_inner hG₀ hF_m hr₀_gt1.le) fun t ht ↦ ?_)
        (by positivity)⟩
    · have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
      have hker : 0 ≤ 1 / t - t / r ^ 2 := by
        rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr1)) ht_pos]
        nlinarith [ht.2.trans hr]
      exact mul_nonneg (mul_nonneg hker (hinner_nn t)) ht_pos.le
    · have ht_ne : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      have hid : (1 / t - t / r ^ 2) * t = 1 - t ^ 2 / r ^ 2 := by field_simp [ht_ne]
      have hker_le : (1 / t - t / r ^ 2) * t ≤ 1 := by
        rw [hid]; linarith [show 0 ≤ t ^ 2 / r ^ 2 by positivity]
      rw [mul_right_comm]; nlinarith [hinner_nn t]

private lemma uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le_of_ntop {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G)
    (hntop : ∀ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |uhpCharacteristic f G r - uhpAhlforsShimizu f r| ≤ C := by
  classical
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀_open : IsOpen G₀ := hGo.connectedComponentIn
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_connectedComponentIn hG
  have hf₀ : MeromorphicOn f G₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  let F : ℂ → ℂ := toMeromorphicNFOn f G₀
  have hF_m : MeromorphicOn F G₀ := (meromorphicNFOn_toMeromorphicNFOn f G₀).meromorphicOn
  obtain ⟨r₀, hr₀_Ioo, hr₀_div⟩ := exists_radius_Ioo_divisor_eq_zero (f := f) hG₀ one_lt_two
  have hr₀_gt1 : 1 < r₀ := hr₀_Ioo.1
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  obtain ⟨M_real, hM_real_nn, hM_real⟩ :=
    exists_bound_uhpProximityReal_on_Icc hG₀ hF_m hr₀_gt1.le
  obtain ⟨M_arc, hM_arc_nn, hM_arc⟩ :=
    exists_bound_uhpProximityArc_on_Icc hG₀_open hG₀ hf₀ hntop hr₀_gt1.le
  let u₁ : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (1 + ‖F z‖ ^ 2)
  let C_bdy : ℝ := |uhpArcAvg u₁ r₀| + (r₀ / 2) * |deriv (uhpArcAvg u₁) r₀|
  let C_real0 : ℝ := (1 / Real.pi) * ∫ t in (1 : ℝ)..r₀,
    (Real.posLog ‖F (t : ℂ)‖ + Real.posLog ‖F ((-t : ℝ) : ℂ)‖)
  let C_pole0 : ℝ := 2 * ∑ᶠ w : ℂ,
    if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r₀ then (uhpPoleMult F G₀ w : ℝ) else 0
  let C_sh0 : ℝ := (2 / Real.pi) * ∫ t in (1 : ℝ)..r₀, ∫ θ in (0 : ℝ)..Real.pi,
    Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ
  let C_small : ℝ := M_real + M_arc + uhpCounting F G₀ r₀ + uhpAhlforsShimizu F r₀
  let C_large : ℝ := C_real0 + C_bdy + C_pole0 + C_sh0 + (3 / Real.pi) * Real.log 2
  have hC_small_nn : 0 ≤ C_small :=
    add_nonneg (add_nonneg (add_nonneg hM_real_nn hM_arc_nn)
      (uhpCounting_nonneg F G₀ hr₀_gt1.le)) (uhpAhlforsShimizu_nonneg F hr₀_gt1.le)
  refine ⟨max C_small C_large, le_max_of_le_left hC_small_nn, fun r hr1 ↦ ?_⟩
  rw [← uhpCharacteristic_connectedComponentIn hG hf r,
    ← uhpCharacteristic_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr1),
    ← uhpAhlforsShimizu_toMeromorphicNFOn hG₀_open hG₀ hf₀ hr1]
  rcases le_or_gt r r₀ with hrr₀ | hr₀r
  · have hA1 := uhpProximityReal_nonneg F hr1
    have hA2 := hM_real r ⟨hr1, hrr₀⟩
    have hB1 := uhpProximityArc_nonneg F (zero_le_one.trans hr1)
    have hB2 : uhpProximityArc F r ≤ M_arc := by
      simpa only [F, uhpProximityArc_toMeromorphicNFOn hG₀_open hG₀ hf₀ (zero_le_one.trans hr1)]
        using hM_arc r ⟨hr1, hrr₀⟩
    have hC1 := uhpCounting_nonneg F G₀ hr1
    have hC2 := monotoneOn_uhpCounting F hG₀ hr1 hr₀_gt1.le hrr₀
    have hS1 := uhpAhlforsShimizu_nonneg F hr1
    have hS2 := monotoneOn_uhpAhlforsShimizu_of_meromorphicOn hG₀ hF_m hr1 hr₀_gt1.le hrr₀
    rw [uhpCharacteristic_def]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  · have hr : r₀ ≤ r := hr₀r.le
    obtain ⟨V, S, g, hVo, hKV, _, hS_iff, hg_an, hg_ne, hD_eq, hF_eq⟩ :=
      exists_open_thickening_factorization hG₀_open hG₀ hf₀ hntop r
    let S_pole : Finset ℂ := S.filter (fun a ↦ divisor f G₀ a < 0)
    let m : ℂ → ℕ := fun a ↦ (-divisor f G₀ a).toNat
    let N : ℂ → ℂ := fun z ↦
      (∏ a ∈ S.filter (fun a ↦ 0 ≤ divisor f G₀ a), (z - a) ^ (divisor f G₀ a).toNat) * g z
    let P : ℂ → ℂ := fun z ↦ ∏ a ∈ S_pole, (z - a) ^ m a
    let w : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (‖N z‖ ^ 2 + ‖P z‖ ^ 2)
    obtain ⟨hw_cd, _, hw_split, hlap_eq⟩ :=
      factorization_potential_props hVo hg_an hg_ne hF_eq
    have hV_ann : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ V :=
      fun s hs θ hθ ↦ hKV ⟨by
        rw [Metric.mem_closedBall, dist_zero_right, norm_uhpPolarPt (hr₀_pos.le.trans hs.1)]
        exact hs.2, uhpPolarPt_im_nonneg (hr₀_pos.le.trans hs.1) hθ⟩
    have ha_cond : ∀ a ∈ S_pole, a.im < 0 ∨ ‖a‖ ≠ r₀ := fun a ha ↦ by
      by_contra hnot; push Not at hnot
      have := hr₀_div a hnot.1 hnot.2; have := (Finset.mem_filter.mp ha).2; omega
    have hcar_w := uhpCarlemanComb_sub_eq_ahlforsIntegral hVo hw_cd hr₀_pos hr hV_ann
    have herr_split := uhpCarlemanErr_factorization_split hVo hw_cd m hw_split hr₀_pos hr hV_ann
      ha_cond
    have hlap_arc_eq : ∀ t ∈ Set.Icc r₀ r, uhpLapArc w t = ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv F ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ := by
      intro t ht
      rw [uhpLapArc_def]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp
        ((countable_preimage_arc_finite (S := S_pole) (hr₀_pos.trans_le ht.1)).measure_zero _)]
        with θ hθ_not hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
      rw [hlap_eq _ ⟨hV_ann t ht θ hθ_icc,
        fun h ↦ hθ_not ⟨hθ_icc, by simpa only [uhpPolarPt_def, Set.mem_preimage] using h⟩⟩,
        uhpPolarPt_def]
    have herr_poles_le := uhpCounting_sub_poles_err_bounds hG₀ hf₀ hKV hS_iff hD_eq hr₀_gt1 hr
      hr₀_div
    obtain ⟨hreal_diff, harc_diff⟩ :=
      uhpRealAvg_and_arcAvg_half_log_bounds hG₀ hF_m hw_cd.continuousOn m hw_split hr₀_gt1 hr
        hV_ann
    obtain ⟨hreal_tail, hsh_tail_bd⟩ := uhp_tail_bounds hG₀ hF_m hr₀_gt1 hr hlap_arc_eq
    have hbdy_le :
        |uhpArcAvg u₁ r₀ + ((r₀ ^ 3 * deriv (uhpArcAvg u₁) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2)| ≤
          C_bdy := by
      have hker_nn : 0 ≤ 1 / r₀ ^ 2 - 1 / r ^ 2 :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hr₀_pos)
          (pow_le_pow_left₀ hr₀_pos.le hr 2))
      have hker_le : 1 / r₀ ^ 2 - 1 / r ^ 2 ≤ 1 / r₀ ^ 2 := by
        linarith [show (0 : ℝ) ≤ 1 / r ^ 2 by positivity]
      have habs : |((r₀ ^ 3 * deriv (uhpArcAvg u₁) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2)| ≤
          (r₀ / 2) * |deriv (uhpArcAvg u₁) r₀| := by
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hr₀_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hker_nn]
        calc ((r₀ ^ 3 * |deriv (uhpArcAvg u₁) r₀|) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2)
            ≤ ((r₀ ^ 3 * |deriv (uhpArcAvg u₁) r₀|) / 2) * (1 / r₀ ^ 2) := by gcongr
          _ = (r₀ / 2) * |deriv (uhpArcAvg u₁) r₀| := by field_simp [hr₀_pos.ne']
      exact (abs_add_le _ _).trans (add_le_add_right habs _)
    have hid_main : (2 / Real.pi) * ∫ t in r₀..r, (1 / t - t / r ^ 2) * uhpLapArc w t * t =
        uhpRealAvg u₁ r₀ r + uhpArcAvg u₁ r - uhpArcAvg u₁ r₀ -
          ((r₀ ^ 3 * deriv (uhpArcAvg u₁) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) +
        ∑ a ∈ S_pole, (m a : ℝ) * uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r := by
      rw [← herr_split, uhpCarlemanErr_def]; exact hcar_w.symm
    have h1 := abs_le.mp hbdy_le
    have hlog_eq : (1 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.log 2 =
        (3 / Real.pi) * Real.log 2 := by ring
    dsimp only [u₁, F, S_pole, m, C_large, C_real0, C_pole0, C_sh0] at *
    rw [uhpCharacteristic_def]
    exact (abs_le.mpr ⟨by linarith [hreal_tail.1, hreal_diff.2, harc_diff.2, herr_poles_le.1,
        h1.1, hsh_tail_bd.2, hlog_eq, hid_main],
      by linarith [hreal_tail.2, hreal_diff.1, harc_diff.1, herr_poles_le.2,
        h1.2, hsh_tail_bd.1, hlog_eq, hid_main]⟩).trans (le_max_right _ _)

end SetupAndHelpers

/-! ### Section 2: Ahlfors–Shimizu Equivalence, Inversion Symmetry, and First Fundamental Theorem -/

section FundamentalTheorems

/-- **Ahlfors–Shimizu equivalence (uniform bound)**: for any `f : ℂ → ℂ` meromorphic on an open
neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`, there exists a constant `C ≥ 0` such that
`|uhpCharacteristic f G r - uhpAhlforsShimizu f r| ≤ C` for all `r ≥ 1`. -/
theorem uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |uhpCharacteristic f G r - uhpAhlforsShimizu f r| ≤ C := by
  classical
  by_cases htop : ∃ w ∈ connectedComponentIn G Complex.I, meromorphicOrderAt f w = ⊤
  · refine ⟨0, le_rfl, fun r hr ↦ ?_⟩
    obtain ⟨h1, h2⟩ := uhpCharacteristic_eq_zero_of_exists_order_top hGo hG hf htop hr
    rw [h1, h2, sub_self, abs_zero]
  · push Not at htop
    exact uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le_of_ntop hGo hG hf htop

/-- **Ahlfors–Shimizu equivalence**: `uhpCharacteristic f G r - uhpAhlforsShimizu f r = O(1)` as
`r → ∞` for any function `f` meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`. -/
theorem uhpCharacteristic_sub_uhpAhlforsShimizu_isBigO {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    (fun r : ℝ ↦ uhpCharacteristic f G r - uhpAhlforsShimizu f r) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ := uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le hGo hG hf
  refine Filter.IsBoundedUnder.isBigO_const ?_ one_ne_zero
  exact ⟨C, eventually_atTop.mpr ⟨1, fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r hr⟩⟩

private lemma sphericalDeriv_inv_eq_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf1 : AnalyticAt ℂ f z) (hf2 : AnalyticAt ℂ f⁻¹ z) :
    Complex.sphericalDeriv f⁻¹ z = Complex.sphericalDeriv f z := by
  by_cases hfz : f z = 0
  · have hprod_cont : ContinuousAt (fun w : ℂ ↦ f w * f⁻¹ w) z :=
      hf1.continuousAt.mul hf2.continuousAt
    have hlt : ∀ᶠ w in 𝓝 z, ‖f w * f⁻¹ w‖ < (1 / 2 : ℝ) :=
      hprod_cont.norm.eventually_lt continuousAt_const (by simp [hfz] : ‖f z * f⁻¹ z‖ < 1 / 2)
    have hfev : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [hlt] with w hw
      by_contra hne
      have h1 : f w * f⁻¹ w = 1 := mul_inv_cancel₀ hne
      rw [h1, norm_one] at hw
      norm_num at hw
    have hfev_inv : f⁻¹ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hfev] with w hw
      simp only [Pi.inv_apply, Pi.zero_apply, hw, inv_zero]
    rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq,
      hfev.deriv_eq, hfev_inv.deriv_eq]
    simp
  · have hd : deriv f⁻¹ z = -deriv f z / f z ^ 2 :=
      deriv_fun_inv'' hf1.differentiableAt hfz
    rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq, hd, Pi.inv_apply,
      norm_div, norm_neg, norm_pow, norm_inv]
    have hnz : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr hfz
    field_simp [hnz]
    ring

/-- **Exact inversion invariance of the Ahlfors–Shimizu characteristic**: for any function `f`
meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}` and any `r ≥ 1`,
`uhpAhlforsShimizu f⁻¹ r = uhpAhlforsShimizu f r`. -/
theorem uhpAhlforsShimizu_inv {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 1 ≤ r) :
    uhpAhlforsShimizu f⁻¹ r = uhpAhlforsShimizu f r := by
  let C : Set ℂ :=
    ({z : ℂ | ¬ AnalyticAt ℂ f z} ∪ {z : ℂ | ¬ AnalyticAt ℂ f⁻¹ z}) ∩ {z : ℂ | 0 ≤ z.im}
  have hC_count : C.Countable := by
    have hC1 : ({z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}).Countable :=
      (hf.mono_set hG).countable_compl_analyticAt_inter
    have hC2 : ({z : ℂ | ¬ AnalyticAt ℂ f⁻¹ z} ∩ {z : ℂ | 0 ≤ z.im}).Countable :=
      (hf.inv.mono_set hG).countable_compl_analyticAt_inter
    have heq : C = ({z : ℂ | ¬ AnalyticAt ℂ f z} ∩ {z : ℂ | 0 ≤ z.im}) ∪
        ({z : ℂ | ¬ AnalyticAt ℂ f⁻¹ z} ∩ {z : ℂ | 0 ≤ z.im}) := by
      ext z; simp only [C, Set.mem_inter_iff, Set.mem_union]; tauto
    rw [heq]; exact hC1.union hC2
  have h_inner : ∀ t : ℝ, 0 < t →
      ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f⁻¹ ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ := by
    intro t ht
    let S : Set ℝ :=
      Set.Icc 0 Real.pi ∩ ((fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' C)
    have hinj : Set.InjOn (fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I))
        (Set.Icc 0 Real.pi) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
      have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne') heq
      exact Real.injOn_cos hθ₁ hθ₂
        (by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp)
    have hS_count : S.Countable := Set.MapsTo.countable_of_injOn
      (f := fun θ : ℝ ↦ (t : ℂ) * Complex.exp (θ * Complex.I))
      (fun _ hθ ↦ hθ.2) (hinj.mono Set.inter_subset_left) hC_count
    have hS_meas : (volume : Measure ℝ) S = 0 := hS_count.measure_zero _
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hS_meas]
      with θ hθ_not hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
    have hzim : 0 ≤ ((t : ℂ) * Complex.exp (θ * Complex.I)).im := by
      have h := uhpPolarPt_im_nonneg ht.le hθ_icc
      rwa [uhpPolarPt_def] at h
    have hz_notC : (t : ℂ) * Complex.exp (θ * Complex.I) ∉ C := fun hc ↦ hθ_not ⟨hθ_icc, hc⟩
    have han : AnalyticAt ℂ f ((t : ℂ) * Complex.exp (θ * Complex.I)) ∧
        AnalyticAt ℂ f⁻¹ ((t : ℂ) * Complex.exp (θ * Complex.I)) := by
      by_contra hnot; apply hz_notC; refine ⟨?_, hzim⟩
      by_cases h1 : AnalyticAt ℂ f ((t : ℂ) * Complex.exp (θ * Complex.I))
      · exact Or.inr fun h2 ↦ hnot ⟨h1, h2⟩
      · exact Or.inl h1
    rw [sphericalDeriv_inv_eq_of_analyticAt han.1 han.2]
  rw [uhpAhlforsShimizu_def, uhpAhlforsShimizu_def]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [uIoc_of_le hr] at ht; rw [h_inner t (zero_lt_one.trans ht.1)]

/-- **Carleman inversion formula (uniform bound)**: for any `f : ℂ → ℂ` meromorphic on an open
neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`, there exists `C ≥ 0` such that
`|uhpCharacteristic f⁻¹ G r - uhpCharacteristic f G r| ≤ C` for all `r ≥ 1`. -/
theorem uhpCharacteristic_inv_abs_sub_le {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |uhpCharacteristic f⁻¹ G r - uhpCharacteristic f G r| ≤ C := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le hGo hG hf
  obtain ⟨C₂, hC₂, hbd₂⟩ := uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le hGo hG hf.inv
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r hr ↦ ?_⟩
  have h1 := hbd₁ r hr
  have h2 := hbd₂ r hr
  rw [uhpAhlforsShimizu_inv hG hf hr] at h2
  calc |uhpCharacteristic f⁻¹ G r - uhpCharacteristic f G r|
      = |(uhpCharacteristic f⁻¹ G r - uhpAhlforsShimizu f r) -
          (uhpCharacteristic f G r - uhpAhlforsShimizu f r)| := by ring_nf
    _ ≤ |uhpCharacteristic f⁻¹ G r - uhpAhlforsShimizu f r| +
          |uhpCharacteristic f G r - uhpAhlforsShimizu f r| := abs_sub _ _
    _ ≤ C₂ + C₁ := add_le_add h2 h1
    _ = C₁ + C₂ := add_comm _ _

/-- **Carleman inversion formula**: `uhpCharacteristic f⁻¹ G r - uhpCharacteristic f G r = O(1)` as
`r → ∞` for any function `f` meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`. -/
theorem uhpCharacteristic_inv_isBigO {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    (fun r : ℝ ↦ uhpCharacteristic f⁻¹ G r - uhpCharacteristic f G r) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ := uhpCharacteristic_inv_abs_sub_le hGo hG hf
  refine Filter.IsBoundedUnder.isBigO_const ?_ one_ne_zero
  exact ⟨C, eventually_atTop.mpr ⟨1, fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r hr⟩⟩

/-- **Translation invariance of `uhpCharacteristic`**: for any `f : ℂ → ℂ` meromorphic on
`G ⊇ {z : ℂ | 0 ≤ z.im}`, `a : ℂ`, and `r ≥ 1`, shifting `f` by `a` changes
`uhpCharacteristic` by at most `(4 / π) * posLog ‖a‖ + 2 * log 2`. -/
theorem uhpCharacteristic_sub_const_abs_sub_le {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (a : ℂ) {r : ℝ} (hr : 1 ≤ r) :
    |uhpCharacteristic (fun z ↦ f z - a) G r - uhpCharacteristic f G r| ≤
      (4 / Real.pi) * Real.posLog ‖a‖ + 2 * Real.log 2 := by
  have h1 : uhpCharacteristic (fun z ↦ f z - a) G r ≤
      uhpCharacteristic f G r + (4 / Real.pi) * Real.posLog ‖a‖ + 2 * Real.log 2 := by
    have hadd := uhpCharacteristic_add_le hG hf (MeromorphicOn.const (-a)) hr
    have hc := uhpCharacteristic_const_le (-a) G hr; rw [norm_neg] at hc
    rw [show (f + fun _ ↦ -a) = fun z ↦ f z - a by ext z; exact (sub_eq_add_neg _ _).symm] at hadd
    linarith
  have h2 : uhpCharacteristic f G r ≤
      uhpCharacteristic (fun z ↦ f z - a) G r + (4 / Real.pi) * Real.posLog ‖a‖ +
        2 * Real.log 2 := by
    have hadd := uhpCharacteristic_add_le hG (hf.sub (MeromorphicOn.const a))
      (MeromorphicOn.const a) hr
    have hc := uhpCharacteristic_const_le a G hr
    rw [show (f - fun _ ↦ a) + (fun _ ↦ a) = f by ext z; simp] at hadd
    change uhpCharacteristic f G r ≤ uhpCharacteristic (fun z ↦ f z - a) G r +
      uhpCharacteristic (fun _ ↦ a) G r + 2 * Real.log 2 at hadd
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **First Fundamental Theorem on the upper half-plane (uniform bound)**: for any `f : ℂ → ℂ`
meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and any `a : ℂ`, there exists
`C ≥ 0` such that `|uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r| ≤ C`
for all `r ≥ 1`. -/
theorem uhpCharacteristic_inv_sub_abs_sub_le {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r| ≤ C := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    uhpCharacteristic_inv_abs_sub_le hGo hG (hf.sub (MeromorphicOn.const a))
  let C₂ : ℝ := (4 / Real.pi) * Real.posLog ‖a‖ + 2 * Real.log 2
  have hC₂ : 0 ≤ C₂ := add_nonneg (mul_nonneg (by positivity) Real.posLog_nonneg)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r hr ↦ ?_⟩
  have h1 := hbd₁ r hr; have h2 := uhpCharacteristic_sub_const_abs_sub_le hG hf a hr
  change |uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r| ≤ C₁ + C₂
  rw [show uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r =
      (uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic (fun z ↦ f z - a) G r) +
        (uhpCharacteristic (fun z ↦ f z - a) G r - uhpCharacteristic f G r) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **First Fundamental Theorem on the upper half-plane**:
`uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r = O(1)` as `r → ∞` for any
function `f` meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and any `a : ℂ`. -/
theorem uhpCharacteristic_inv_sub_isBigO {f : ℂ → ℂ} {G : Set ℂ}
    (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (a : ℂ) :
    (fun r : ℝ ↦ uhpCharacteristic (fun z ↦ (f z - a)⁻¹) G r - uhpCharacteristic f G r)
      =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ := uhpCharacteristic_inv_sub_abs_sub_le hGo hG hf a
  exact Filter.IsBoundedUnder.isBigO_const
    ⟨C, eventually_atTop.mpr ⟨1, fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r hr⟩⟩ one_ne_zero

end FundamentalTheorems

/-! ### Section 3: Exponential Asymptotics and Uniqueness of the `2 / π` Normalization -/

section ExponentialAsymptotics

/-- Exact evaluation of `uhpProximityReal Complex.exp r` for `r ≥ 1`:
`A(r; exp) = (1 / π) * (log r - 1 / 2 + 1 / (2 * r²))`. -/
theorem uhpProximityReal_exp_eq {r : ℝ} (hr : 1 ≤ r) :
    uhpProximityReal Complex.exp r = (1 / Real.pi) * (Real.log r - 1 / 2 + 1 / (2 * r ^ 2)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcongr : ∫ t in (1 : ℝ)..r, (1 / t ^ 2 - 1 / r ^ 2) *
        (Real.posLog ‖Complex.exp (t : ℂ)‖ + Real.posLog ‖Complex.exp ((-t : ℝ) : ℂ)‖) =
      ∫ t in (1 : ℝ)..r, (1 / t - t / r ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr] at ht; have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hpos1 : Real.posLog ‖Complex.exp (t : ℂ)‖ = t := by
      simp only [Complex.norm_exp, Complex.ofReal_re]
      rw [Real.posLog_eq_log (by rw [abs_of_pos (Real.exp_pos t)]; exact Real.one_le_exp ht_pos.le),
        Real.log_exp]
    have hpos2 : Real.posLog ‖Complex.exp ((-t : ℝ) : ℂ)‖ = 0 := by
      simp only [Complex.norm_exp, Complex.ofReal_re]
      rw [Real.posLog_eq_zero_iff, abs_of_pos (Real.exp_pos (-t))]
      exact Real.exp_le_one_iff.mpr (by linarith)
    rw [hpos1, hpos2, add_zero]; field_simp [ht_pos.ne']
  have hderiv : ∀ t ∈ uIcc 1 r,
      HasDerivAt (fun x : ℝ ↦ Real.log x - x ^ 2 / (2 * r ^ 2)) (1 / t - t / r ^ 2) t := by
    intro t ht; rw [uIcc_of_le hr] at ht
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * r ^ 2)) (t / r ^ 2) t :=
      ((hasDerivAt_pow 2 t).div_const (2 * r ^ 2)).congr_deriv
        (by simp only [Nat.cast_ofNat]; field_simp [hr_pos.ne']; ring)
    simpa [one_div] using (Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne').fun_sub h2
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t - t / r ^ 2) (uIcc 1 r) :=
    (continuousOn_const.div continuousOn_id fun t ht ↦ by
      rw [uIcc_of_le hr] at ht; exact (zero_lt_one.trans_le ht.1).ne').sub
      (continuous_id.div_const _).continuousOn
  rw [uhpProximityReal_def, hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_one, zero_sub, show r ^ 2 / (2 * r ^ 2) = 1 / 2 by field_simp [hr_pos.ne'],
    show (1 : ℝ) ^ 2 / (2 * r ^ 2) = 1 / (2 * r ^ 2) by ring]
  ring

/-- Lower bound for `uhpCharacteristic Complex.exp Set.univ r` (`r ≥ 1`). -/
theorem uhpCharacteristic_exp_ge {r : ℝ} (hr : 1 ≤ r) :
    (1 / Real.pi) * Real.log r - 1 / (2 * Real.pi) ≤ uhpCharacteristic Complex.exp Set.univ r := by
  have hB := uhpProximityArc_nonneg Complex.exp (zero_le_one.trans hr)
  have hC := uhpCounting_nonneg Complex.exp Set.univ hr
  have hpi : 0 ≤ (1 / Real.pi) * (1 / (2 * r ^ 2)) := by positivity
  rw [uhpCharacteristic_def, uhpProximityReal_exp_eq hr]
  linarith [show (1 / Real.pi) * (Real.log r - 1 / 2 + 1 / (2 * r ^ 2)) =
    (1 / Real.pi) * Real.log r - 1 / (2 * Real.pi) + (1 / Real.pi) * (1 / (2 * r ^ 2)) by ring]

/-- Explicit `O(1)` asymptotic for `uhpCharacteristic Complex.exp Set.univ r` (`r ≥ 1`):
`|S(r; exp) - (1 / π) * log r| ≤ 4 / π`. -/
theorem uhpCharacteristic_exp_abs_sub_le {r : ℝ} (hr : 1 ≤ r) :
    |uhpCharacteristic Complex.exp Set.univ r - (1 / Real.pi) * Real.log r| ≤ 4 / Real.pi := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hA := uhpProximityReal_exp_eq hr
  have hC_zero : uhpCounting Complex.exp Set.univ r = 0 := by
    rw [uhpCounting_def]
    have hunint : ∀ t : ℝ, uhpCountingUnint Complex.exp Set.univ t = 0 := fun t ↦ by
      rw [uhpCountingUnint_def]
      refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
      split_ifs
      · rw [uhpPoleMult_eq_zero_of_analyticAt (analyticOnNhd_cexp w (Set.mem_univ w))]; simp
      · rfl
    simp [hunint]
  have hB_le : uhpProximityArc Complex.exp r ≤ 4 / Real.pi := by
    rw [uhpProximityArc_def]
    have hcont : ContinuousOn (fun θ : ℝ ↦
        Real.posLog ‖Complex.exp ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ)
        [[(0 : ℝ), Real.pi]] := by
      have hcexp : Continuous (fun θ : ℝ ↦
          Complex.exp ((r : ℂ) * Complex.exp (θ * Complex.I))) := by fun_prop
      exact ((Real.continuous_posLog.comp hcexp.norm).mul Real.continuous_sin).continuousOn
    have hle := intervalIntegral.integral_mono_on Real.pi_pos.le hcont.intervalIntegrable
      (Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.sin θ) 0 Real.pi)
      fun θ hθ ↦ by
        have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re ≤ r := by
          simpa [Complex.exp_ofReal_mul_I_re] using
            mul_le_of_le_one_right hr_pos.le (Real.cos_le_one θ)
        have hpos : Real.posLog ‖Complex.exp ((r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ r := by
          rw [Complex.norm_exp, Real.posLog_def, Pi.sup_apply, Pi.zero_apply, Real.log_exp]
          exact max_le hr_pos.le hre
        exact mul_le_mul_of_nonneg_right hpos (Real.sin_nonneg_of_mem_Icc hθ)
    rw [intervalIntegral.integral_const_mul, integral_sin] at hle
    calc (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.posLog ‖Complex.exp ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ
        ≤ (2 / (Real.pi * r)) * (r * (Real.cos 0 - Real.cos Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 / Real.pi := by simp [Real.cos_zero, Real.cos_pi]; field_simp [hr_pos.ne']; ring
  have hge := uhpCharacteristic_exp_ge hr
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hA_le : uhpProximityReal Complex.exp r ≤ (1 / Real.pi) * Real.log r := by
    rw [hA]
    have h1 : 1 / (2 * r ^ 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hS_le :
      uhpCharacteristic Complex.exp Set.univ r ≤ (1 / Real.pi) * Real.log r + 4 / Real.pi := by
    rw [uhpCharacteristic_def, hC_zero, add_zero]; linarith
  have hpi4 : 1 / (2 * Real.pi) ≤ 4 / Real.pi := by
    have h1 : 1 / (2 * Real.pi) = (1 / 2 : ℝ) * (1 / Real.pi) := by ring
    have h2 : 4 / Real.pi = 4 * (1 / Real.pi) := by ring
    have hpi_nn : 0 ≤ 1 / Real.pi := by positivity
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `O(1)` asymptotic for `uhpAhlforsShimizu Complex.exp r`:
`|S_o(r; exp) - (1 / π) * log r| ≤ C` for all `r ≥ 1`. -/
theorem uhpAhlforsShimizu_exp_abs_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |uhpAhlforsShimizu Complex.exp r - (1 / Real.pi) * Real.log r| ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := uhpCharacteristic_sub_uhpAhlforsShimizu_abs_sub_le
    isOpen_univ (subset_univ _) analyticOnNhd_cexp.meromorphicOn
  refine ⟨C₀ + 4 / Real.pi, by positivity, fun r hr ↦ ?_⟩
  have h1 := hC₀ r hr
  have h2 := uhpCharacteristic_exp_abs_sub_le hr
  calc |uhpAhlforsShimizu Complex.exp r - (1 / Real.pi) * Real.log r|
      = |(uhpCharacteristic Complex.exp Set.univ r - (1 / Real.pi) * Real.log r) -
          (uhpCharacteristic Complex.exp Set.univ r - uhpAhlforsShimizu Complex.exp r)| := by
        ring_nf
    _ ≤ |uhpCharacteristic Complex.exp Set.univ r - (1 / Real.pi) * Real.log r| +
          |uhpCharacteristic Complex.exp Set.univ r - uhpAhlforsShimizu Complex.exp r| :=
        abs_sub _ _
    _ ≤ 4 / Real.pi + C₀ := add_le_add h2 h1
    _ = C₀ + 4 / Real.pi := add_comm _ _

/-- **Uniqueness of the Ahlfors–Shimizu scaling**: if `c * uhpAhlforsShimizu Complex.exp r` differs
from `uhpCharacteristic Complex.exp Set.univ r` by `O(1)` as `r → ∞`, then `c = 1`. -/
theorem eq_one_of_isBigO_uhpCharacteristic_sub_mul_uhpAhlforsShimizu {c : ℝ}
    (h : (fun r : ℝ ↦
        uhpCharacteristic Complex.exp Set.univ r - c * uhpAhlforsShimizu Complex.exp r) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ)) :
    c = 1 := by
  by_contra hne
  have hpos : 0 < |1 - c| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨C₀, _, hC₀⟩ := uhpAhlforsShimizu_exp_abs_sub_le
  rw [Asymptotics.isBigO_const_of_ne one_ne_zero] at h
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hM
  let B : ℝ := |M| + 4 / Real.pi + |c| * C₀
  let R : ℝ := max 1 (max N (Real.exp (Real.pi * ((B + 1) / |1 - c|))))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRN : N ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRexp : Real.exp (Real.pi * ((B + 1) / |1 - c|)) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h1 := uhpCharacteristic_exp_abs_sub_le hR1
  have h2 := hC₀ R hR1
  have h3 :
      |uhpCharacteristic Complex.exp Set.univ R - c * uhpAhlforsShimizu Complex.exp R| ≤ |M| :=
    le_trans (by simpa [Real.norm_eq_abs] using hN R hRN) (le_abs_self M)
  have hsplit : (1 - c) * ((1 / Real.pi) * Real.log R) =
      (uhpCharacteristic Complex.exp Set.univ R - c * uhpAhlforsShimizu Complex.exp R) -
        (uhpCharacteristic Complex.exp Set.univ R - (1 / Real.pi) * Real.log R) +
        c * (uhpAhlforsShimizu Complex.exp R - (1 / Real.pi) * Real.log R) := by ring
  have hlog_nn : 0 ≤ (1 / Real.pi) * Real.log R :=
    mul_nonneg (by positivity) (Real.log_nonneg hR1)
  have hdiff : |1 - c| * ((1 / Real.pi) * Real.log R) ≤ B := by
    rw [← abs_of_nonneg hlog_nn, ← abs_mul, hsplit]
    have htri1 := abs_add_le
      ((uhpCharacteristic Complex.exp Set.univ R - c * uhpAhlforsShimizu Complex.exp R) -
        (uhpCharacteristic Complex.exp Set.univ R - (1 / Real.pi) * Real.log R))
      (c * (uhpAhlforsShimizu Complex.exp R - (1 / Real.pi) * Real.log R))
    have htri2 := abs_sub
      (uhpCharacteristic Complex.exp Set.univ R - c * uhpAhlforsShimizu Complex.exp R)
      (uhpCharacteristic Complex.exp Set.univ R - (1 / Real.pi) * Real.log R)
    have hprod : |c * (uhpAhlforsShimizu Complex.exp R - (1 / Real.pi) * Real.log R)| ≤
        |c| * C₀ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    linarith
  have hlog_ge : (B + 1) / |1 - c| ≤ (1 / Real.pi) * Real.log R := by
    have hlog : Real.pi * ((B + 1) / |1 - c|) ≤ Real.log R :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hRexp)
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / Real.pi)
    rwa [← mul_assoc, one_div_mul_cancel Real.pi_pos.ne', one_mul] at h
  have hmul : B + 1 ≤ |1 - c| * ((1 / Real.pi) * Real.log R) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at h
  linarith

/-- **Uniqueness of the `2 / π` Ahlfors–Shimizu normalization constant**: if `κ` times the
unnormalized Ahlfors–Shimizu integral of `Complex.exp` differs from
`uhpCharacteristic Complex.exp Set.univ r` by `O(1)` as `r → ∞`, then `κ = 2 / π`. -/
theorem eq_two_div_pi_of_isBigO_uhpCharacteristic_sub_ahlforsIntegral {κ : ℝ}
    (h : (fun r : ℝ ↦ uhpCharacteristic Complex.exp Set.univ r -
        κ * ∫ t in (1 : ℝ)..r, (1 / t - t / r ^ 2) *
          (∫ θ in (0 : ℝ)..Real.pi,
            Complex.sphericalDeriv Complex.exp ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 *
              Real.sin θ) * t) =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) :
    κ = 2 / Real.pi := by
  have heq : (fun r : ℝ ↦ uhpCharacteristic Complex.exp Set.univ r -
        (κ * Real.pi / 2) * uhpAhlforsShimizu Complex.exp r) =
      (fun r : ℝ ↦ uhpCharacteristic Complex.exp Set.univ r -
        κ * ∫ t in (1 : ℝ)..r, (1 / t - t / r ^ 2) *
          (∫ θ in (0 : ℝ)..Real.pi,
            Complex.sphericalDeriv Complex.exp ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 *
              Real.sin θ) * t) := by
    ext r; rw [uhpAhlforsShimizu_def, ← mul_assoc]
    congr 2; field_simp [Real.pi_ne_zero]
  have hc := eq_one_of_isBigO_uhpCharacteristic_sub_mul_uhpAhlforsShimizu (heq ▸ h)
  field_simp [Real.pi_ne_zero] at hc ⊢; linarith

end ExponentialAsymptotics

end PaperLib.ValueDistribution
