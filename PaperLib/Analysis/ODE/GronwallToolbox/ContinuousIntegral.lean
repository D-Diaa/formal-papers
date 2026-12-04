/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import PaperLib.Analysis.Real.DiniDeriv
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Analysis.ODE.ComparisonGronwall
import PaperLib.Analysis.ODE.UniformGronwall

/-!
# Continuous Integral, Differential, Dini, and Uniform Grönwall Inequalities

This module provides a unified, self-contained toolbox of continuous scalar and Banach-space
Grönwall inequalities under standard Lean axioms:

1. **$L^1$-kernel integral Grönwall inequalities**: the general Bellman–Grönwall bound for
   `u(t) ≤ α(t) + ∫_a^t β(s) u(s) ds` with a.e. nonnegative integrable kernel `β`, the sharp
   nondecreasing-forcing specialization `u(t) ≤ α(t) exp(∫_a^t β)`, the constant-forcing
   specialization, and the backward-in-time terminal Grönwall inequalities on `[a, b]`.
2. **Differential Grönwall bridges (constant, normed-space, a.e. AC, and Dini)**: clean bridges
   to Mathlib's constant-coefficient and normed-space `gronwallBound` estimates, the absolutely
   continuous almost-everywhere Duhamel comparison bound, and a continuous-coefficient Dini
   differential Grönwall inequality allowing a countable exceptional set where the lower right
   Dini derivative `Real.lowerRightDini` is uncontrolled.
3. **Foias–Temam uniform Grönwall lemmas**: classical continuously-differentiable uniform
   Grönwall bounds on `[t₀ + r, ∞)` (both shifted and unshifted forms) and a locally absolutely
   continuous, locally integrable `L¹` generalization.
4. **Exact saturation witnesses**: exponential and non-constant affine saturation of the integral
   Grönwall inequalities.

## Main results

* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_general`: $L^1$-kernel integral Grönwall
  inequality on `[a, b]`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_nondec`: nondecreasing-forcing
  specialization `u t ≤ α t * Real.exp (∫ s in a..t, β s)` (valid for signed nondecreasing `α`).
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_const`: constant-forcing specialization
  `u t ≤ c * Real.exp (∫ s in a..t, β s)`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_backward`: backward-in-time terminal
  integral Grönwall inequality on `[a, b]`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_backward_antitone`: antitone-forcing
  backward specialization `u t ≤ α t * Real.exp (∫ s in t..b, β s)`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_const`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_const_homog`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_const_of_ne_zero`: constant-coefficient
  scalar differential Grönwall bridges to `gronwallBound` and explicit exponential bounds.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_norm`: universe-polymorphic normed-space
  differential Grönwall bridge to `gronwallBound`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_ae`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_ae_homog`: absolutely continuous
  almost-everywhere Duhamel differential Grönwall inequalities.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_diff_dini`: continuous-coefficient
  lower-right-Dini differential Grönwall inequality off a countable exceptional set.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_uniform`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_uniform_shift`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_uniform_ac`: Foias–Temam uniform Grönwall
  lemmas in classical and locally absolutely continuous $L^1$ form.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_exp_saturation`,
  `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_affine_saturation`: exact saturation
  witnesses for the integral Grönwall inequalities.

## References

* [T. H. Gronwall, *Note on the derivatives with respect to a parameter of the solutions of a
  system of differential equations*][Gronwall_1919] (1919), Annals of Mathematics 20(4),
  292--296, doi:10.2307/1967124.
* I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness problems of
  differential equations* (1956), Acta Mathematica Academiae Scientiarum Hungaricae 7(1),
  81--94, doi:10.1007/bf02022967.
* W. Walter, *Differential and Integral Inequalities* (1970), Springer,
  ISBN 978-3-642-86407-0, doi:10.1007/978-3-642-86405-6.
* R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics* (1997), 2nd ed.,
  Springer, Chapter III, Lemma 1.1.
* D. Andrica and T. M. Rassias, *Differential and Integral Inequalities* (2019), Springer,
  ISBN 978-3-030-27406-1, doi:10.1007/978-3-030-27407-8.

## Tags

Gronwall inequality, integral inequality, differential inequality, Dini derivative,
uniform Gronwall lemma
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Analysis.ODE.GronwallToolbox

/-! ### 1. Private Analytical Helpers -/

private lemma integral_mul_exp_integral_eq {β : ℝ → ℝ} {a t : ℝ}
    (hβ : IntervalIntegrable β volume a t) :
    ∫ s in a..t, β s * Real.exp (∫ r in s..t, β r) = Real.exp (∫ r in a..t, β r) - 1 := by
  let B : ℝ → ℝ := fun s ↦ ∫ r in t..s, β r
  have hB_ac : AbsolutelyContinuousOnInterval B a t :=
    hβ.absolutelyContinuousOnInterval_intervalIntegral' right_mem_uIcc
  let H : ℝ → ℝ := fun s ↦ -Real.exp (-B s)
  have hH_ac : AbsolutelyContinuousOnInterval H a t :=
    hB_ac.comp_of_contDiffAt (φ := fun x : ℝ ↦ -Real.exp (-x)) fun _ _ ↦
      ((Real.contDiff_exp.comp contDiff_neg).neg).contDiffAt
  have hH_deriv : ∀ᵐ s, s ∈ uIoc a t →
      HasDerivAt H (β s * Real.exp (∫ r in s..t, β r)) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hβ] with s hs hst
    have hBs : HasDerivAt B (β s) s :=
      hs (uIoc_subset_uIcc hst) t right_mem_uIcc
    have hneg : HasDerivAt H (β s * Real.exp (-B s)) s := by
      convert (hBs.neg.exp).neg using 1
      simp only [Pi.neg_apply]
      ring
    have hswap : -B s = ∫ r in s..t, β r := by
      dsimp [B]
      rw [intervalIntegral.integral_symm, neg_neg]
    rwa [hswap] at hneg
  have hftc := hH_ac.integral_eq_sub_of_ae_hasDerivAt hH_deriv
  rw [hftc]
  have hBt : B t = 0 := intervalIntegral.integral_same
  have hBa : -B a = ∫ r in a..t, β r := by
    dsimp [B]
    rw [intervalIntegral.integral_symm, neg_neg]
  dsimp [H]
  rw [hBt, hBa, neg_zero, Real.exp_zero]
  ring

private lemma ae_restrict_Icc_comp_neg {P : ℝ → Prop} {a b : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), P s) :
    ∀ᵐ s ∂volume.restrict (Icc (-b) (-a)), P (-s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with s hs hsIcc
  exact hs ⟨by linarith [hsIcc.2], by linarith [hsIcc.1]⟩

private lemma intervalIntegrable_comp_neg {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ f (-s)) volume (-b) (-a) := by
  simpa only [zero_sub] using (hf.comp_sub_left 0).symm

private lemma continuousOn_exp_intervalIntegral_left {β : ℝ → ℝ} {a t : ℝ}
    (hβ : IntervalIntegrable β volume a t) :
    ContinuousOn (fun s ↦ Real.exp (∫ r in s..t, β r)) (uIcc a t) := by
  have hB : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in t..s, β r) a t :=
    hβ.absolutelyContinuousOnInterval_intervalIntegral' right_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-(∫ r in t..s, β r))) a t :=
    hB.comp_of_contDiffAt (φ := fun x : ℝ ↦ Real.exp (-x)) fun _ _ ↦
      (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  refine hE_ac.continuousOn.congr fun s _ ↦ ?_
  rw [intervalIntegral.integral_symm]

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

private lemma integral_Icc_tail_le {f : ℝ → ℝ} {t₀ t' t M τ : ℝ}
    (ht' : t₀ ≤ t') (hf_win : IntervalIntegrable f volume t' t)
    (hf₀ : ∀ᵐ s ∂volume.restrict (Ici t₀), 0 ≤ f s)
    (hf_le : (∫ s in t'..t, f s) ≤ M) (hτ : τ ∈ Icc t' t) :
    (∫ s in τ..t, f s) ≤ M := by
  have hf_left := intervalIntegrable_mono_Icc hf_win le_rfl hτ.1 hτ.2
  have hf_right := intervalIntegrable_mono_Icc hf_win hτ.1 hτ.2 le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals hf_left hf_right
  have hnonneg : 0 ≤ ∫ s in t'..τ, f s :=
    intervalIntegral.integral_nonneg_of_ae_restrict hτ.1
      (ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ ht'.trans hx.1) hf₀)
  linarith

private lemma backward_integral_reflect_ineq {u α β : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in t..b, β s * u s) :
    ∀ x ∈ Icc (-b) (-a), u (-x) ≤ α (-x) + ∫ s in (-b)..x, β (-s) * u (-s) := by
  intro x hx
  have hmem : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp : (∫ s in (-b)..x, β (-s) * u (-s)) = ∫ s in (-x)..b, β s * u s := by
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg (a := -b) (b := x) (f := fun s ↦ β s * u s)
  rw [hcomp]
  exact hu (-x) hmem

private lemma liminf_const_mul_add_le_of_tendsto {α : Type*} {l : Filter α}
    {h g : α → ℝ} {c M L : ℝ} (hc : 0 < c)
    (hh : Filter.liminf (fun y ↦ ((h y : ℝ) : EReal)) l ≤ (M : EReal))
    (hg : Tendsto g l (𝓝 L)) :
    Filter.liminf (fun y ↦ (((c * h y + g y : ℝ) : EReal))) l ≤ ((c * M + L : ℝ) : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  cases b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe b' =>
    have hlt_real : c * M + L < b' := by exact_mod_cast hb
    set ε : ℝ := b' - (c * M + L)
    have hε : 0 < ε := sub_pos.mpr hlt_real
    have hδ1 : 0 < ε / (2 * c) := div_pos hε (by positivity)
    have hδ2 : 0 < ε / 2 := half_pos hε
    have hlt : Filter.liminf (fun y ↦ ((h y : ℝ) : EReal)) l <
        ((M + ε / (2 * c) : ℝ) : EReal) :=
      lt_of_le_of_lt hh (by exact_mod_cast lt_add_of_pos_right M hδ1)
    have hfreq : ∃ᶠ y in l, ((h y : ℝ) : EReal) < ((M + ε / (2 * c) : ℝ) : EReal) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ y in l, g y < L + ε / 2 :=
      hg.eventually (Iio_mem_nhds (lt_add_of_pos_right L hδ2))
    have hcomb : ∃ᶠ y in l, (((c * h y + g y : ℝ) : EReal)) ≤ (b' : EReal) := by
      refine (hfreq.and_eventually hev).mono fun y ⟨hy1, hy2⟩ ↦ ?_
      have hy1' : h y < M + ε / (2 * c) := by exact_mod_cast hy1
      have hineq : c * h y + g y ≤ b' := by
        have hmul : c * h y < c * (M + ε / (2 * c)) := mul_lt_mul_of_pos_left hy1' hc
        have hsimp : c * (M + ε / (2 * c)) = c * M + ε / 2 := by
          field_simp [hc.ne']
        linarith [hy2]
      exact_mod_cast hineq
    exact Filter.liminf_le_of_frequently_le hcomb (by isBoundedDefault)

private lemma lowerRightDini_mul_sub_nonpos {u E J : ℝ → ℝ} {s E' J' M : ℝ}
    (hu_cont : ContinuousAt u s) (hE_pos : 0 < E s)
    (hE_deriv : HasDerivAt E E' s) (hJ_deriv : HasDerivAt J J' s)
    (hDini : Real.lowerRightDini u s ≤ (M : EReal))
    (hbal : E s * M + u s * E' - J' ≤ 0) :
    Real.lowerRightDini (fun t ↦ u t * E t - J t) s ≤ 0 := by
  let g : ℝ → ℝ := fun y ↦ u y * slope E s y - slope J s y
  have hslope_eq : ∀ᶠ y in 𝓝[>] s,
      slope (fun t ↦ u t * E t - J t) s y = E s * slope u s y + g y := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : s < y)
    have hne : y - s ≠ 0 := sub_ne_zero.mpr hy.ne'
    dsimp [g]
    simp only [slope_def_field]
    field_simp [hne]
    ring
  have hg_tendsto : Tendsto g (𝓝[>] s) (𝓝 (u s * E' - J')) := by
    have hu_nhds : Tendsto u (𝓝[>] s) (𝓝 (u s)) := hu_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hE_slope : Tendsto (slope E s) (𝓝[>] s) (𝓝 E') :=
      (hasDerivAt_iff_tendsto_slope.mp hE_deriv).mono_left
        (nhdsWithin_mono s fun y (hy : s < y) ↦ hy.ne')
    have hJ_slope : Tendsto (slope J s) (𝓝[>] s) (𝓝 J') :=
      (hasDerivAt_iff_tendsto_slope.mp hJ_deriv).mono_left
        (nhdsWithin_mono s fun y (hy : s < y) ↦ hy.ne')
    exact (hu_nhds.mul hE_slope).sub hJ_slope
  rw [Real.lowerRightDini_def]
  have hcongr : Filter.liminf (fun y ↦ ((slope (fun t ↦ u t * E t - J t) s y : ℝ) : EReal))
      (𝓝[>] s) =
      Filter.liminf (fun y ↦ (((E s * slope u s y + g y : ℝ) : EReal))) (𝓝[>] s) :=
    Filter.liminf_congr (hslope_eq.mono fun y hy ↦ by rw [hy])
  rw [hcongr]
  have hle := liminf_const_mul_add_le_of_tendsto hE_pos
    (by rwa [← Real.lowerRightDini_def]) hg_tendsto
  refine hle.trans ?_
  have hzero : ((E s * M + (u s * E' - J') : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
    exact_mod_cast (show E s * M + (u s * E' - J') ≤ 0 by linarith)
  simpa using hzero

/-! ### 2. $L^1$-Kernel Forward and Backward Integral Grönwall Inequalities -/

/-- **General $L^1$-kernel integral Grönwall inequality** on `[a, b]` (`a ≤ b`).
If `β` is interval-integrable and almost everywhere nonnegative on `[a, b]`, both `β * u` and
`β * α` are interval-integrable on `[a, b]`, and `u t ≤ α t + ∫ s in a..t, β s * u s` holds for
all `t ∈ [a, b]`, then
`u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r)` for every `t ∈ [a, b]`.
No sign assumption is required on `u` or `α`. -/
theorem gronwall_integral_general {u α β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b)
    (hβ_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntervalIntegrable (fun s ↦ β s * u s) volume a b)
    (hβα : IntervalIntegrable (fun s ↦ β s * α s) volume a b)
    (hu : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b,
      u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
  intro t ht
  let v : ℝ → ℝ := fun r ↦ ∫ s in a..r, β s * u s
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    hβu.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ v s → deriv v s ≤ β s * v s + β s * α s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hβ_nonneg,
      IntervalIntegrable.ae_hasDerivAt_integral hβu] with s hβs hvs hs _
    have hdv : HasDerivAt v (β s * u s) s := hvs (uIcc_of_le hab ▸ hs) a left_mem_uIcc
    rw [hdv.deriv]
    have hus : u s ≤ α s + v s := hu s hs
    have hmul : β s * u s ≤ β s * (α s + v s) := mul_le_mul_of_nonneg_left hus (hβs hs)
    linarith
  have hv_le := ODE.le_variation_of_constants_of_ae_deriv_le hab hv_ac hβ hβα hdiff ht
  have hva : v a = 0 := intervalIntegral.integral_same
  rw [hva, mul_zero, zero_add] at hv_le
  have hint_eq : (∫ s in a..t, Real.exp (∫ r in s..t, β r) * (β s * α s)) =
      ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hint_eq] at hv_le
  linarith [hu t ht]

/-- **Nondecreasing-forcing $L^1$-kernel integral Grönwall inequality** on `[a, b]` (`a ≤ b`).
Under the hypotheses of `gronwall_integral_general` together with `MonotoneOn α (Icc a b)`,
`u t ≤ α t * Real.exp (∫ s in a..t, β s)` holds for every `t ∈ [a, b]`.
This holds even when `α` takes negative values. -/
theorem gronwall_integral_nondec {u α β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b)
    (hβ_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntervalIntegrable (fun s ↦ β s * u s) volume a b)
    (hβα : IntervalIntegrable (fun s ↦ β s * α s) volume a b)
    (hα : MonotoneOn α (Icc a b))
    (hu : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t * Real.exp (∫ s in a..t, β s) := by
  intro t ht
  have hgen := gronwall_integral_general hab hβ hβ_nonneg hβu hβα hu t ht
  have hβ_t := intervalIntegrable_mono_Icc hβ le_rfl ht.1 ht.2
  have hβα_t := intervalIntegrable_mono_Icc hβα le_rfl ht.1 ht.2
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..t, β r)
  have hE_cont : ContinuousOn E (uIcc a t) := continuousOn_exp_intervalIntegral_left hβ_t
  have h1 : IntervalIntegrable (fun s ↦ α s * β s * E s) volume a t := by
    convert hβα_t.mul_continuousOn hE_cont using 1
    ext s
    ring
  have h2 : IntervalIntegrable (fun s ↦ α t * (β s * E s)) volume a t :=
    (hβ_t.mul_continuousOn hE_cont).const_mul (α t)
  have hae : ∀ᵐ s ∂volume.restrict (Icc a t), α s * β s * E s ≤ α t * (β s * E s) := by
    have hsub_icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hβ_t_nonneg : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ β s :=
      ae_restrict_of_ae_restrict_of_subset hsub_icc hβ_nonneg
    rw [ae_restrict_iff' measurableSet_Icc] at hβ_t_nonneg ⊢
    filter_upwards [hβ_t_nonneg] with s hβs hs
    have hα_le : α s ≤ α t := hα (hsub_icc hs) ht hs.2
    have hprod_nonneg : 0 ≤ β s * E s := mul_nonneg (hβs hs) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hα_le hprod_nonneg
    linarith
  have hmono : (∫ s in a..t, α s * β s * E s) ≤ ∫ s in a..t, α t * (β s * E s) :=
    intervalIntegral.integral_mono_ae_restrict ht.1 h1 h2 hae
  rw [intervalIntegral.integral_const_mul, integral_mul_exp_integral_eq hβ_t] at hmono
  linarith [hgen, hmono]

/-- **Constant-forcing $L^1$-kernel integral Grönwall inequality** on `[a, b]` (`a ≤ b`).
If `β` is interval-integrable and a.e. nonnegative on `[a, b]`, `β * u` is interval-integrable on
`[a, b]`, and `u t ≤ c + ∫ s in a..t, β s * u s` on `[a, b]`, then
`u t ≤ c * Real.exp (∫ s in a..t, β s)` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_const {u β : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b)
    (hβ_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntervalIntegrable (fun s ↦ β s * u s) volume a b)
    (hu : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (∫ s in a..t, β s) :=
  gronwall_integral_nondec hab hβ hβ_nonneg hβu (hβ.mul_const c) monotoneOn_const hu

/-- **Backward-in-time terminal $L^1$-kernel integral Grönwall inequality** on `[a, b]` (`a ≤ b`).
If `u t ≤ α t + ∫ s in t..b, β s * u s` holds for all `t ∈ [a, b]` with `β` interval-integrable
and a.e. nonnegative on `[a, b]`, then
`u t ≤ α t + ∫ s in t..b, α s * β s * Real.exp (∫ r in t..s, β r)` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_backward {u α β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b)
    (hβ_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntervalIntegrable (fun s ↦ β s * u s) volume a b)
    (hβα : IntervalIntegrable (fun s ↦ β s * α s) volume a b)
    (hu : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in t..b, β s * u s) :
    ∀ t ∈ Icc a b,
      u t ≤ α t + ∫ s in t..b, α s * β s * Real.exp (∫ r in t..s, β r) := by
  have hfwd := gronwall_integral_general (neg_le_neg hab) (intervalIntegrable_comp_neg hβ)
    (ae_restrict_Icc_comp_neg hβ_nonneg) (intervalIntegrable_comp_neg hβu)
    (intervalIntegrable_comp_neg hβα) (backward_integral_reflect_ineq hu)
  intro t ht
  have hres := hfwd (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  rw [neg_neg] at hres
  have hcomp_rhs :
      (∫ s in (-b)..(-t), α (-s) * β (-s) * Real.exp (∫ r in s..(-t), β (-r))) =
      ∫ s in t..b, α s * β s * Real.exp (∫ r in t..s, β r) := by
    have hinner : ∀ s : ℝ, (∫ r in s..(-t), β (-r)) = ∫ r in t..(-s), β r := fun s ↦ by
      simpa only [neg_neg] using
        intervalIntegral.integral_comp_neg (a := s) (b := -t) (f := β)
    have hcongr :
        (∫ s in (-b)..(-t), α (-s) * β (-s) * Real.exp (∫ r in s..(-t), β (-r))) =
        ∫ s in (-b)..(-t),
          (fun y ↦ α y * β y * Real.exp (∫ r in t..y, β r)) (-s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [hinner]
    rw [hcongr]
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg (a := -b) (b := -t)
        (f := fun y ↦ α y * β y * Real.exp (∫ r in t..y, β r))
  rwa [hcomp_rhs] at hres

/-- **Antitone-forcing backward-in-time integral Grönwall inequality** on `[a, b]` (`a ≤ b`).
Under the hypotheses of `gronwall_integral_backward` together with `AntitoneOn α (Icc a b)`,
`u t ≤ α t * Real.exp (∫ s in t..b, β s)` holds for every `t ∈ [a, b]`. -/
theorem gronwall_integral_backward_antitone {u α β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b)
    (hβ_nonneg : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntervalIntegrable (fun s ↦ β s * u s) volume a b)
    (hβα : IntervalIntegrable (fun s ↦ β s * α s) volume a b)
    (hα : AntitoneOn α (Icc a b))
    (hu : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in t..b, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t * Real.exp (∫ s in t..b, β s) := by
  have hα' : MonotoneOn (fun x ↦ α (-x)) (Icc (-b) (-a)) := by
    intro x hx y hy hxy
    exact hα ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_le_neg hxy)
  have hfwd := gronwall_integral_nondec (neg_le_neg hab) (intervalIntegrable_comp_neg hβ)
    (ae_restrict_Icc_comp_neg hβ_nonneg) (intervalIntegrable_comp_neg hβu)
    (intervalIntegrable_comp_neg hβα) hα' (backward_integral_reflect_ineq hu)
  intro t ht
  have hres := hfwd (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  rw [neg_neg] at hres
  have hcomp : (∫ s in (-b)..(-t), β (-s)) = ∫ s in t..b, β s := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -b) (b := -t) (f := β)
  rwa [hcomp] at hres

/-! ### 3. Differential Grönwall Bridges (Constant, Normed-Space, A.E. AC, and Dini) -/

/-- **Constant-coefficient scalar differential Grönwall inequality** bridging Mathlib's
`le_gronwallBound_of_liminf_deriv_right_le`. If `u` is continuous on `[a, b]` with right
derivative `u' s ≤ K * u s + ε` on `[a, b)`, then `u t ≤ gronwallBound (u a) K ε (t - a)` for
all `t ∈ [a, b]`. -/
theorem gronwall_diff_const {u u' : ℝ → ℝ} {K ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hbound : ∀ s ∈ Ico a b, u' s ≤ K * u s + ε) :
    ∀ t ∈ Icc a b, u t ≤ gronwallBound (u a) K ε (t - a) := by
  refine le_gronwallBound_of_liminf_deriv_right_le hu ?_ le_rfl hbound
  intro s hs r hr
  have htend : Tendsto (slope u s) (𝓝[>] s) (𝓝 (u' s)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hu' s hs))
    refine h.mono_left (nhdsWithin_mono s fun z (hz : s < z) ↦ ⟨hz.le, hz.ne'⟩)
  have hev : ∀ᶠ z in 𝓝[>] s, slope u s z < r := htend.eventually (Iio_mem_nhds hr)
  refine hev.frequently.mono fun z hz ↦ ?_
  simpa only [slope_def_field, div_eq_inv_mul] using hz

/-- **Homogeneous constant-coefficient scalar differential Grönwall inequality**: explicit
exponential form `u t ≤ u a * Real.exp (K * (t - a))` when `ε = 0`. -/
theorem gronwall_diff_const_homog {u u' : ℝ → ℝ} {K a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hbound : ∀ s ∈ Ico a b, u' s ≤ K * u s) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (K * (t - a)) := by
  intro t ht
  have h := gronwall_diff_const (ε := 0) hu hu' (fun s hs ↦ by simpa using hbound s hs) t ht
  rwa [gronwallBound_ε0] at h

/-- **Nonzero-rate constant-coefficient scalar differential Grönwall inequality**: explicit
exponential form when `K ≠ 0`. -/
theorem gronwall_diff_const_of_ne_zero {u u' : ℝ → ℝ} {K ε a b : ℝ} (hK : K ≠ 0)
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hbound : ∀ s ∈ Ico a b, u' s ≤ K * u s + ε) :
    ∀ t ∈ Icc a b,
      u t ≤ u a * Real.exp (K * (t - a)) + ε / K * (Real.exp (K * (t - a)) - 1) := by
  intro t ht
  have h := gronwall_diff_const hu hu' hbound t ht
  rwa [gronwallBound_of_K_ne_0 hK] at h

/-- **Normed-space differential Grönwall inequality** (universe-polymorphic bridge to Mathlib's
`norm_le_gronwallBound_of_norm_deriv_right_le`). If `u : ℝ → E` is continuous on `[a, b]` with
right derivative `u' s` on `[a, b)` satisfying `‖u a‖ ≤ δ` and `‖u' s‖ ≤ K * ‖u s‖ + ε`, then
`‖u t‖ ≤ gronwallBound δ K ε (t - a)` for all `t ∈ [a, b]`. -/
theorem gronwall_diff_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} {δ K ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (ha : ‖u a‖ ≤ δ)
    (hbound : ∀ s ∈ Ico a b, ‖u' s‖ ≤ K * ‖u s‖ + ε) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ gronwallBound δ K ε (t - a) :=
  norm_le_gronwallBound_of_norm_deriv_right_le hu hu' ha hbound

/-- **Absolutely continuous almost-everywhere differential Grönwall inequality** on `[a, b]`.
If `u` is absolutely continuous on `[a, b]`, `β` and `γ` are interval-integrable on `[a, b]`, and
`deriv u s ≤ β s * u s + γ s` holds almost everywhere on `[a, b]` where `u` is differentiable,
then for all `t ∈ [a, b]`,
`u t ≤ Real.exp (∫ r in a..t, β r) * u a + ∫ s in a..t, Real.exp (∫ r in s..t, β r) * γ s`. -/
theorem gronwall_diff_ae {u β γ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hβ : IntervalIntegrable β volume a b)
    (hγ : IntervalIntegrable γ volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ u s → deriv u s ≤ β s * u s + γ s) :
    ∀ t ∈ Icc a b,
      u t ≤ Real.exp (∫ r in a..t, β r) * u a +
        ∫ s in a..t, Real.exp (∫ r in s..t, β r) * γ s :=
  fun _ ht ↦ ODE.le_variation_of_constants_of_ae_deriv_le hab hu_ac hβ hγ hd ht

/-- **Homogeneous absolutely continuous almost-everywhere differential Grönwall inequality**:
specialization of `gronwall_diff_ae` to `γ = 0`. -/
theorem gronwall_diff_ae_homog {u β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hβ : IntervalIntegrable β volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ u s → deriv u s ≤ β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ Real.exp (∫ r in a..t, β r) * u a := by
  intro t ht
  have hd' : ∀ᵐ s ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ u s → deriv u s ≤ β s * u s + (0 : ℝ) := by
    filter_upwards [hd] with s hs hdu
    simpa only [add_zero] using hs hdu
  have h := gronwall_diff_ae hab hu_ac hβ intervalIntegrable_const hd' t ht
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using h

/-- **Dini-derivative differential Grönwall inequality off a countable exceptional set**.
Let `a ≤ b`, let `u, β, γ : ℝ → ℝ` be continuous on `[a, b]`, and let `S : Set ℝ` be countable.
If `Real.lowerRightDini u s ≤ ((β s * u s + γ s : ℝ) : EReal)` holds for every
`s ∈ Ioo a b \ S`, then for every `t ∈ [a, b]`,
`u t ≤ Real.exp (∫ r in a..t, β r) * u a + ∫ s in a..t, Real.exp (∫ r in s..t, β r) * γ s`. -/
theorem gronwall_diff_dini {u β γ : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b))
    (hβ : ContinuousOn β (Icc a b))
    (hγ : ContinuousOn γ (Icc a b))
    (hS : S.Countable)
    (hd : ∀ s ∈ Ioo a b \ S,
      Real.lowerRightDini u s ≤ ((β s * u s + γ s : ℝ) : EReal)) :
    ∀ t ∈ Icc a b,
      u t ≤ Real.exp (∫ r in a..t, β r) * u a +
        ∫ s in a..t, Real.exp (∫ r in s..t, β r) * γ s := by
  have hβ_int : IntervalIntegrable β volume a b :=
    hβ.intervalIntegrable_of_Icc hab
  let A : ℝ → ℝ := fun r ↦ ∫ τ in a..r, β τ
  let E : ℝ → ℝ := fun r ↦ Real.exp (-A r)
  have hA_cont : ContinuousOn A (Icc a b) := by
    have h := hβ_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    simpa only [uIcc_of_le hab] using h.continuousOn
  have hE_cont : ContinuousOn E (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  have hEγ_cont : ContinuousOn (fun r ↦ E r * γ r) (Icc a b) := hE_cont.mul hγ
  have hEγ_int : IntervalIntegrable (fun r ↦ E r * γ r) volume a b :=
    hEγ_cont.intervalIntegrable_of_Icc hab
  let J : ℝ → ℝ := fun r ↦ ∫ s in a..r, E s * γ s
  have hJ_cont : ContinuousOn J (Icc a b) := by
    have h := hEγ_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    simpa only [uIcc_of_le hab] using h.continuousOn
  let F : ℝ → ℝ := fun r ↦ u r * E r - J r
  have hF_cont : ContinuousOn F (Icc a b) := (hu.mul hE_cont).sub hJ_cont
  have hExc : (S ∪ ({a, b} : Set ℝ)).Countable := hS.union ((countable_singleton b).insert a)
  have hF_dini : ∀ s ∈ Icc a b \ (S ∪ ({a, b} : Set ℝ)), Real.lowerRightDini F s ≤ 0 := by
    intro s ⟨hsIcc, hsNot⟩
    have hsa : s ≠ a := fun h ↦ hsNot (Or.inr (Or.inl h))
    have hsb : s ≠ b := fun h ↦ hsNot (Or.inr (Or.inr h))
    have hsS : s ∉ S := fun h ↦ hsNot (Or.inl h)
    have hsIoo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hsIcc.1 hsa.symm, lt_of_le_of_ne hsIcc.2 hsb⟩
    have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hsIoo.1 hsIoo.2
    have hu_at : ContinuousAt u s := hu.continuousAt hnhds
    have hβ_at : ContinuousAt β s := hβ.continuousAt hnhds
    have hEγ_at : ContinuousAt (fun r ↦ E r * γ r) s := hEγ_cont.continuousAt hnhds
    have hβ_s := intervalIntegrable_mono_Icc hβ_int le_rfl hsIcc.1 hsIcc.2
    have hA_deriv : HasDerivAt A (β s) s :=
      intervalIntegral.integral_hasDerivAt_right hβ_s
        ((hβ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hsIoo) hβ_at
    have hE_deriv : HasDerivAt E (-β s * E s) s := by
      convert hA_deriv.neg.exp using 1
      dsimp [E]
      ring
    have hEγ_s := intervalIntegrable_mono_Icc hEγ_int le_rfl hsIcc.1 hsIcc.2
    have hJ_deriv : HasDerivAt J (E s * γ s) s :=
      intervalIntegral.integral_hasDerivAt_right hEγ_s
        ((hEγ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hsIoo)
        hEγ_at
    refine lowerRightDini_mul_sub_nonpos hu_at (Real.exp_pos _) hE_deriv hJ_deriv
      (hd s ⟨hsIoo, hsS⟩) ?_
    linarith
  have hF_anti : AntitoneOn F (Icc a b) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b) hF_cont hExc hF_dini
  intro t ht
  have hFt : F t ≤ F a := hF_anti (left_mem_Icc.mpr hab) ht ht.1
  have hFa : F a = u a := by simp [F, E, A, J]
  rw [hFa] at hFt
  have hle_sum : u t * E t ≤ u a + J t := by
    dsimp [F] at hFt
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle_sum (Real.exp_nonneg (A t))
  have hcancel : u t * E t * Real.exp (A t) = u t := by
    dsimp [E]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrhs_eq : (u a + J t) * Real.exp (A t) =
      Real.exp (A t) * u a + ∫ s in a..t, Real.exp (∫ r in s..t, β r) * γ s := by
    rw [add_mul, mul_comm (u a) (Real.exp (A t))]
    congr 1
    dsimp [J]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    filter_upwards with s (hs : s ∈ Ioc a t)
    dsimp [E, A]
    rw [mul_assoc, mul_comm (γ s) (Real.exp _), ← mul_assoc, ← Real.exp_add]
    congr 2
    have hβ_at := intervalIntegrable_mono_Icc hβ_int le_rfl ht.1 ht.2
    have hβ_as := intervalIntegrable_mono_Icc hβ_int le_rfl hs.1.le (hs.2.trans ht.2)
    rw [neg_add_eq_sub, intervalIntegral.integral_interval_sub_left hβ_at hβ_as]
  rw [hcancel, hrhs_eq] at hmul
  exact hmul

/-! ### 4. Foias–Temam Uniform Grönwall Lemmas -/

/-- **Foias–Temam uniform Grönwall lemma (shifted form on `[t₀, ∞)`)**: under `0 < r`,
continuous nonnegative `u, g, h` on `[t₀, ∞)`, `HasDerivAt u (u' s) s` and
`u' s ≤ g s * u s + h s` on `(t₀, ∞)`, and uniform sliding-window integral bounds `a₁, a₂, a₃`,
every `t ≥ t₀` satisfies `u (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁`. -/
theorem gronwall_uniform_shift {t₀ r a₁ a₂ a₃ : ℝ} {u u' g h : ℝ → ℝ}
    (hr : 0 < r)
    (hu : ContinuousOn u (Ici t₀))
    (hu₀ : ∀ s ∈ Ici t₀, 0 ≤ u s)
    (hg : ContinuousOn g (Ici t₀))
    (hg₀ : ∀ s ∈ Ici t₀, 0 ≤ g s)
    (hh : ContinuousOn h (Ici t₀))
    (hh₀ : ∀ s ∈ Ici t₀, 0 ≤ h s)
    (hu_deriv : ∀ s ∈ Ioi t₀, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Ioi t₀, u' s ≤ g s * u s + h s)
    (hga : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂)
    (hua : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), u s ≤ a₃) :
    ∀ t ∈ Ici t₀, u (t + r) ≤ (a₃ / r + a₂) * Real.exp a₁ :=
  ODE.uniform_gronwall_of_hasDerivAt hr hu hu₀ hg hg₀ hh hh₀ hu_deriv hineq hga hha hua

/-- **Foias–Temam uniform Grönwall lemma on `[t₀ + r, ∞)`**: under the hypotheses of
`gronwall_uniform_shift`, every `t ≥ t₀ + r` satisfies `u t ≤ (a₃ / r + a₂) * Real.exp a₁`. -/
theorem gronwall_uniform {t₀ r a₁ a₂ a₃ : ℝ} {u u' g h : ℝ → ℝ}
    (hr : 0 < r)
    (hu : ContinuousOn u (Ici t₀))
    (hu₀ : ∀ s ∈ Ici t₀, 0 ≤ u s)
    (hg : ContinuousOn g (Ici t₀))
    (hg₀ : ∀ s ∈ Ici t₀, 0 ≤ g s)
    (hh : ContinuousOn h (Ici t₀))
    (hh₀ : ∀ s ∈ Ici t₀, 0 ≤ h s)
    (hu_deriv : ∀ s ∈ Ioi t₀, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Ioi t₀, u' s ≤ g s * u s + h s)
    (hga : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂)
    (hua : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), u s ≤ a₃) :
    ∀ t ∈ Ici (t₀ + r), u t ≤ (a₃ / r + a₂) * Real.exp a₁ := by
  intro t ht
  have ht' : t - r ∈ Ici t₀ := by dsimp [Ici] at ht ⊢; linarith
  have h := gronwall_uniform_shift hr hu hu₀ hg hg₀ hh hh₀ hu_deriv hineq hga hha hua (t - r) ht'
  simpa only [sub_add_cancel] using h

/-- **Locally absolutely continuous $L^1$ Foias–Temam uniform Grönwall lemma** on `[t₀ + r, ∞)`.
Let `r > 0`. Suppose `u` is nonnegative on `[t₀, ∞)` and absolutely continuous on every window
`[t, t + r]` (`t ≥ t₀`), `g, h` are interval-integrable on every window `[t, t + r]` and a.e.
nonnegative on `[t₀, ∞)`, `deriv u s ≤ g s * u s + h s` holds a.e. on `[t₀, ∞)` where `u` is
differentiable, and the uniform sliding-window integral bounds `a₁, a₂, a₃` hold for all `t ≥ t₀`.
Then `u t ≤ (a₃ / r + a₂) * Real.exp a₁` for all `t ∈ [t₀ + r, ∞)`. -/
theorem gronwall_uniform_ac {t₀ r a₁ a₂ a₃ : ℝ} {u g h : ℝ → ℝ}
    (hr : 0 < r)
    (hu_ac : ∀ t ∈ Ici t₀, AbsolutelyContinuousOnInterval u t (t + r))
    (hu₀ : ∀ s ∈ Ici t₀, 0 ≤ u s)
    (hg_int : ∀ t ∈ Ici t₀, IntervalIntegrable g volume t (t + r))
    (hg₀ : ∀ᵐ s ∂volume.restrict (Ici t₀), 0 ≤ g s)
    (hh_int : ∀ t ∈ Ici t₀, IntervalIntegrable h volume t (t + r))
    (hh₀ : ∀ᵐ s ∂volume.restrict (Ici t₀), 0 ≤ h s)
    (hd : ∀ᵐ s ∂volume.restrict (Ici t₀),
      DifferentiableAt ℝ u s → deriv u s ≤ g s * u s + h s)
    (hga : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), g s ≤ a₁)
    (hha : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), h s ≤ a₂)
    (hua : ∀ t ∈ Ici t₀, ∫ s in t..(t + r), u s ≤ a₃) :
    ∀ t ∈ Ici (t₀ + r), u t ≤ (a₃ / r + a₂) * Real.exp a₁ := by
  intro t ht
  -- Step 1: restrict window hypotheses to `[t', t] := [t - r, t]`.
  set t' : ℝ := t - r
  have ht' : t' ∈ Ici t₀ := by dsimp [t', Ici] at ht ⊢; linarith
  have ht_eq : t' + r = t := sub_add_cancel t r
  have ht't : t' ≤ t := by linarith
  have hu_win : AbsolutelyContinuousOnInterval u t' t := ht_eq ▸ hu_ac t' ht'
  have hg_win : IntervalIntegrable g volume t' t := ht_eq ▸ hg_int t' ht'
  have hh_win : IntervalIntegrable h volume t' t := ht_eq ▸ hh_int t' ht'
  have hga_win : (∫ s in t'..t, g s) ≤ a₁ := ht_eq ▸ hga t' ht'
  have hha_win : (∫ s in t'..t, h s) ≤ a₂ := ht_eq ▸ hha t' ht'
  have hua_win : (∫ s in t'..t, u s) ≤ a₃ := ht_eq ▸ hua t' ht'
  -- Step 2: pointwise upper bound `u t ≤ Real.exp a₁ * (u s + a₂)` for `s ∈ [t', t]`.
  have hpt : ∀ s ∈ Icc t' t, u t ≤ Real.exp a₁ * (u s + a₂) := by
    intro s hs
    have hsub_st : uIcc s t ⊆ uIcc t' t := by
      rw [uIcc_of_le hs.2, uIcc_of_le ht't]
      exact Icc_subset_Icc_left hs.1
    have hsub_ici : Icc s t ⊆ Ici t₀ := fun x hx ↦ ht'.trans (hs.1.trans hx.1)
    have hdu := ODE.le_variation_of_constants_of_ae_deriv_le hs.2 (hu_win.mono hsub_st)
      (hg_win.mono_set hsub_st) (hh_win.mono_set hsub_st)
      (ae_restrict_of_ae_restrict_of_subset hsub_ici hd) (right_mem_Icc.mpr hs.2)
    have hsub_int_g : ∀ τ ∈ Icc t' t, (∫ σ in τ..t, g σ) ≤ a₁ := fun τ hτ ↦
      integral_Icc_tail_le ht' hg_win hg₀ hga_win hτ
    have hterm1 : Real.exp (∫ σ in s..t, g σ) * u s ≤ Real.exp a₁ * u s :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsub_int_g s hs))
        (hu₀ s (ht'.trans hs.1))
    have hterm2 : (∫ τ in s..t, Real.exp (∫ σ in τ..t, g σ) * h τ) ≤ Real.exp a₁ * a₂ := by
      have hE_cont : ContinuousOn (fun τ ↦ Real.exp (∫ σ in τ..t, g σ)) (uIcc s t) :=
        continuousOn_exp_intervalIntegral_left (hg_win.mono_set hsub_st)
      have h1 : IntervalIntegrable (fun τ ↦ Real.exp (∫ σ in τ..t, g σ) * h τ) volume s t :=
        (hh_win.mono_set hsub_st).continuousOn_mul hE_cont
      have h2 : IntervalIntegrable (fun τ ↦ Real.exp a₁ * h τ) volume s t :=
        (hh_win.mono_set hsub_st).const_mul (Real.exp a₁)
      have hmono : (∫ τ in s..t, Real.exp (∫ σ in τ..t, g σ) * h τ) ≤
          ∫ τ in s..t, Real.exp a₁ * h τ := by
        refine intervalIntegral.integral_mono_ae_restrict hs.2 h1 h2 ?_
        have hh_st : ∀ᵐ τ ∂volume.restrict (Icc s t), 0 ≤ h τ :=
          ae_restrict_of_ae_restrict_of_subset hsub_ici hh₀
        change ∀ᵐ τ ∂volume.restrict (Icc s t),
          Real.exp (∫ σ in τ..t, g σ) * h τ ≤ Real.exp a₁ * h τ
        rw [ae_restrict_iff' measurableSet_Icc] at hh_st ⊢
        filter_upwards [hh_st] with τ hτ₀ hτ
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (hsub_int_g τ ⟨hs.1.trans hτ.1, hτ.2⟩)) (hτ₀ hτ)
      have hh_st_le : (∫ τ in s..t, h τ) ≤ a₂ :=
        integral_Icc_tail_le ht' hh_win hh₀ hha_win hs
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hh_st_le (Real.exp_nonneg a₁))
    linarith
  -- Step 3: average over `[t', t]` of length `r > 0`.
  have hu_int : IntervalIntegrable u volume t' t :=
    hu_win.continuousOn.intervalIntegrable
  have hrhs_int : IntervalIntegrable (fun s ↦ Real.exp a₁ * (u s + a₂)) volume t' t :=
    (hu_int.add intervalIntegrable_const).const_mul (Real.exp a₁)
  have hint_le : (∫ _ in t'..t, u t) ≤ ∫ s in t'..t, Real.exp a₁ * (u s + a₂) :=
    intervalIntegral.integral_mono_on ht't intervalIntegrable_const hrhs_int hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hu_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hdiff_eq : t - t' = r := by dsimp [t']; ring
  rw [hdiff_eq] at hint_le
  have hstep : r * u t ≤ Real.exp a₁ * (a₃ + r * a₂) := by
    have hle : Real.exp a₁ * ((∫ s in t'..t, u s) + r * a₂) ≤ Real.exp a₁ * (a₃ + r * a₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg a₁)
    exact hint_le.trans hle
  have hdiv := (le_div_iff₀' hr).mpr hstep
  refine hdiv.trans_eq ?_
  field_simp [hr.ne']

/-! ### 5. Exact Saturation Witnesses and Non-Vacuity Example -/

/-- **Exponential saturation witness** for `gronwall_integral_general` and
`gronwall_integral_nondec`. For any `a ≤ b`, `c : ℝ`, and `0 ≤ k`, the exponential trajectory
`u t = c * Real.exp (k * (t - a))` satisfies all hypotheses of both theorems with constant
forcing `α ≡ c` and constant kernel `β ≡ k`, and achieves exact equality in the integral
inequality and in both Grönwall upper bounds for every `t ∈ [a, b]`. -/
theorem gronwall_integral_exp_saturation {a b c k : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) :
    let u : ℝ → ℝ := fun t ↦ c * Real.exp (k * (t - a))
    (Icc a b).Nonempty ∧
    IntervalIntegrable (fun _ : ℝ ↦ k) volume a b ∧
    (∀ᵐ _ ∂volume.restrict (Icc a b), (0 : ℝ) ≤ k) ∧
    IntervalIntegrable (fun s ↦ k * u s) volume a b ∧
    IntervalIntegrable (fun _ : ℝ ↦ k * c) volume a b ∧
    MonotoneOn (fun _ : ℝ ↦ c) (Icc a b) ∧
    (∀ t ∈ Icc a b,
      u t = c + ∫ s in a..t, k * u s ∧
      u t = c + ∫ s in a..t, c * k * Real.exp (∫ _ in s..t, k) ∧
      u t = c * Real.exp (∫ _ in a..t, k)) := by
  intro u
  refine ⟨nonempty_Icc.mpr hab, intervalIntegrable_const, ae_of_all _ fun _ ↦ hk,
    (Continuous.intervalIntegrable (by fun_prop) a b), intervalIntegrable_const,
    monotoneOn_const, fun t _ ↦ ?_⟩
  have hderiv : ∀ s ∈ uIcc a t, HasDerivAt u (k * u s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ k * (r - a)) k s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul k
    convert hlin.exp.const_mul c using 1
    dsimp [u]
    ring
  have hint_ku : (∫ s in a..t, k * u s) = u t - c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a t)
    simpa [u] using h
  have hint_exp : (∫ s in a..t, c * k * Real.exp (∫ _ in s..t, k)) =
      c * (Real.exp (∫ _ in a..t, k) - 1) := by
    have hpull : (∫ s in a..t, c * k * Real.exp (∫ _ in s..t, k)) =
        c * ∫ s in a..t, k * Real.exp (∫ _ in s..t, k) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, integral_mul_exp_integral_eq intervalIntegrable_const]
  have hint_k : (∫ _ in a..t, k) = k * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hint_exp, hint_k]; dsimp [u]; ring
  · rw [hint_k]

/-- **Non-constant affine-forcing saturation witness** for `gronwall_integral_general`.
On `[0, b]` (`0 ≤ b`), with non-constant forcing `α t = 1 + t` and kernel `β ≡ 1`, the function
`u t = 2 * Real.exp t - 1` satisfies the integral equation `u t = α t + ∫ s in 0..t, u s` and
achieves exact equality in `gronwall_integral_general` for every `t ∈ [0, b]`. -/
theorem gronwall_integral_affine_saturation {b : ℝ} (hb : 0 ≤ b) :
    let α : ℝ → ℝ := fun t ↦ 1 + t
    let β : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun t ↦ 2 * Real.exp t - 1
    (Icc (0 : ℝ) b).Nonempty ∧
    IntervalIntegrable β volume 0 b ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 b), 0 ≤ β s) ∧
    IntervalIntegrable (fun s ↦ β s * u s) volume 0 b ∧
    IntervalIntegrable (fun s ↦ β s * α s) volume 0 b ∧
    (∀ t ∈ Icc 0 b,
      u t = α t + ∫ s in (0 : ℝ)..t, β s * u s ∧
      u t = α t + ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r)) := by
  intro α β u
  refine ⟨nonempty_Icc.mpr hb, intervalIntegrable_const, ae_of_all _ fun _ ↦ zero_le_one,
    Continuous.intervalIntegrable (by fun_prop) 0 b,
    Continuous.intervalIntegrable (by fun_prop) 0 b, fun t _ ↦ ?_⟩
  have h1 : (∫ s in (0 : ℝ)..t, β s * u s) = 2 * Real.exp t - 2 - t := by
    let F : ℝ → ℝ := fun s ↦ 2 * Real.exp s - s
    have hF : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (β s * u s) s := fun s _ ↦ by
      have hd : HasDerivAt F (2 * Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).const_mul 2).sub (hasDerivAt_id s)
      convert hd using 1
      dsimp [β, u]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    dsimp [F]
    rw [Real.exp_zero]
    ring
  have h2 : (∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r)) =
      2 * Real.exp t - 2 - t := by
    have hcongr : (∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r)) =
        ∫ s in (0 : ℝ)..t, (1 + s) * Real.exp (t - s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [α, β]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_one]
    rw [hcongr]
    let G : ℝ → ℝ := fun s ↦ (-2 - s) * Real.exp (t - s)
    have hG : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt G ((1 + s) * Real.exp (t - s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 - r) (-1) s :=
        (hasDerivAt_id s).const_sub (-2 : ℝ)
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (t - r)) (-Real.exp (t - s)) s := by
        simpa using ((hasDerivAt_id s).const_sub t).exp
      convert hlin.mul hexp using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    dsimp [G]
    rw [sub_self, sub_zero, Real.exp_zero]
    ring_nf
  constructor <;> · dsimp [α, u]; linarith

example :
    let u : ℝ → ℝ := fun t ↦ max 0 (t - 1)
    ContinuousOn u (Icc 0 2) ∧
    ¬ DifferentiableAt ℝ u 1 ∧
    (∀ s ∈ Ioo (0 : ℝ) 2 \ {1}, Real.lowerRightDini u s ≤ ((1 * u s + 1 : ℝ) : EReal)) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, u t ≤ Real.exp t - 1) := by
  intro u
  have hu_cont : ContinuousOn u (Icc 0 2) :=
    (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  have hnot_diff : ¬ DifferentiableAt ℝ u 1 := by
    intro hdiff
    have hd : HasDerivAt u (deriv u 1) 1 := hdiff.hasDerivAt
    have hright : HasDerivWithinAt u 1 (Ioi 1) 1 := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ t - 1) 1 (Ioi 1) 1 :=
        ((hasDerivAt_id 1).sub_const 1).hasDerivWithinAt
      refine h1.congr (fun t (ht : 1 < t) ↦ ?_) (by simp [u])
      dsimp [u]
      exact max_eq_right (by linarith)
    have hleft : HasDerivWithinAt u 0 (Iio 1) 1 := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iio 1) 1 :=
        (hasDerivAt_const 1 (0 : ℝ)).hasDerivWithinAt
      refine h0.congr (fun t (ht : t < 1) ↦ ?_) (by simp [u])
      dsimp [u]
      exact max_eq_left (by linarith)
    have hd1 : deriv u 1 = 1 := by
      have h := (uniqueDiffWithinAt_Ioi (1 : ℝ)).eq hd.hasDerivWithinAt hright
      simpa using congr_arg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
    have hd0 : deriv u 1 = 0 := by
      have h := (uniqueDiffWithinAt_Iio (1 : ℝ)).eq hd.hasDerivWithinAt hleft
      simpa using congr_arg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
    linarith
  have hdini : ∀ s ∈ Ioo (0 : ℝ) 2 \ {1},
      Real.lowerRightDini u s ≤ ((1 * u s + 1 : ℝ) : EReal) := by
    intro s ⟨_, hs1⟩
    have hu_nonneg : 0 ≤ u s := le_max_left 0 (s - 1)
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp hs1) with hlt | hgt
    · have hev : u =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1)
        exact max_eq_left (by linarith)
      have hd0 : HasDerivAt u 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      have hval : Real.lowerRightDini u s = (0 : EReal) :=
        (Real.hasDerivAt_iff_dini.mp hd0).2.1
      rw [hval]
      exact_mod_cast (show (0 : ℝ) ≤ 1 * u s + 1 by linarith)
    · have hev : u =ᶠ[𝓝 s] fun t ↦ t - 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 < t)
        exact max_eq_right (by linarith)
      have hd1 : HasDerivAt u 1 s :=
        ((hasDerivAt_id s).sub_const 1).congr_of_eventuallyEq hev
      have hval : Real.lowerRightDini u s = (1 : EReal) :=
        (Real.hasDerivAt_iff_dini.mp hd1).2.1
      rw [hval]
      exact_mod_cast (show (1 : ℝ) ≤ 1 * u s + 1 by linarith)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 2, u t ≤ Real.exp t - 1 := by
    intro t ht
    have h := gronwall_diff_dini (a := 0) (b := 2) (S := {1}) (β := fun _ ↦ 1) (γ := fun _ ↦ 1)
      (by norm_num) hu_cont continuousOn_const continuousOn_const (countable_singleton 1) hdini t ht
    have hu0 : u 0 = 0 := by dsimp [u]; norm_num
    have hint : (∫ s in (0 : ℝ)..t, Real.exp (∫ _ in s..t, (1 : ℝ)) * 1) = Real.exp t - 1 := by
      have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (∫ _ in s..t, (1 : ℝ)) * 1) =
          ∫ s in (0 : ℝ)..t, 1 * Real.exp (∫ _ in s..t, (1 : ℝ)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hcongr, integral_mul_exp_integral_eq intervalIntegrable_const]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [hu0, mul_zero, zero_add, hint] at h
    exact h
  exact ⟨hu_cont, hnot_diff, hdini, hbound⟩

end PaperLib.Analysis.ODE.GronwallToolbox
