/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.PiecewiseSmooth
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Super-Exponential Logarithmic Decay, Power Rescalings, and `θ^ℤ` Characters

This module complements `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.PiecewiseSmooth` with:

1. **Power-rescaling and `cpow` twists** of piecewise `C¹` functions on `(0, ∞)`:
   `MeasureTheory.eulerHomogOp_cpow_mul_comp_rpow` and
   `MeasureTheory.IsPiecewiseC1Pos.comp_rpow_mul_cpow`.
2. **Super-exponential decay in `|log t|`**: `MeasureTheory.HasLogSuperExpDecay`, implying
   all-order `O(t^{-a})` bounds at `+∞` and `0⁺`, global Mellin convergence of `φ` and
   `eulerHomogOp φ` on all of `ℂ`, and closure under `t ↦ (t : ℂ) ^ w * φ (t ^ a)`.
3. **Characters on `θ^ℤ` and logarithmic representatives**: `MeasureTheory.zpowSubgroup`,
   `MeasureTheory.zpowGen`, `MeasureTheory.IsLogCharVal`, and `MeasureTheory.logCharVal`, proving
   existence of `x ∈ ℝ` with `χ (θ^m) = θ^{i m x}` and uniqueness of `i x` modulo
   `2π i ℤ / log θ`.

## Main declarations

* `MeasureTheory.eulerHomogOp_cpow_mul_comp_rpow`,
  `MeasureTheory.IsPiecewiseC1Pos.comp_rpow_mul_cpow`.
* `MeasureTheory.HasLogSuperExpDecay`, `MeasureTheory.HasLogSuperExpDecay.exp_decay_real`,
  `MeasureTheory.HasLogSuperExpDecay.isBigO_rpow_atTop`,
  `MeasureTheory.HasLogSuperExpDecay.isBigO_rpow_nhdsGT_zero`,
  `MeasureTheory.HasLogSuperExpDecay.mellinConvergent`,
  `MeasureTheory.HasLogSuperExpDecay.mellinConvergent_euler`,
  `MeasureTheory.HasLogSuperExpDecay.comp_rpow_mul_cpow`.
* `MeasureTheory.zpowSubgroup`, `MeasureTheory.zpowGen`, `MeasureTheory.IsLogCharVal`,
  `MeasureTheory.logCharVal`, `MeasureTheory.isLogCharVal_logCharVal`,
  `MeasureTheory.isLogCharVal_iff_exists_int_shift`, `MeasureTheory.exists_real_zpow_char`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped Topology

namespace MeasureTheory

/-! ### 1. Power-Rescaling and Complex-Power Twists of Piecewise `C¹` Functions -/

section PowerRescaling

/-- For `t > 0`, `a : ℝ`, and `w : ℂ`, `eulerHomogOp` acts on `t ↦ (t : ℂ) ^ w * φ (t ^ a)` by
`w * (t : ℂ) ^ w * φ (t ^ a) + (a : ℂ) * (t : ℂ) ^ w * eulerHomogOp φ (t ^ a)` whenever `φ` is
differentiable at `t ^ a`. -/
theorem eulerHomogOp_cpow_mul_comp_rpow {φ : ℝ → ℂ} {t a : ℝ} (ht : 0 < t) (w : ℂ)
    (hdiff : DifferentiableAt ℝ φ (t ^ a)) :
    eulerHomogOp (fun x : ℝ ↦ (x : ℂ) ^ w * φ (x ^ a)) t =
      w * (t : ℂ) ^ w * φ (t ^ a) + (a : ℂ) * (t : ℂ) ^ w * eulerHomogOp φ (t ^ a) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
    rcases eq_or_ne w 0 with rfl | hw
    · simpa using hasDerivAt_const t (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const ht.ne' hw
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ φ (x ^ a)) ((a * t ^ (a - 1)) • deriv φ (t ^ a)) t :=
    hdiff.hasDerivAt.scomp t hrpow
  have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w * φ (x ^ a))
      (w * (t : ℂ) ^ (w - 1) * φ (t ^ a) + (t : ℂ) ^ w * ((a * t ^ (a - 1)) • deriv φ (t ^ a)))
      t :=
    h1.mul h2
  rw [eulerHomogOp_apply, hmul.deriv, eulerHomogOp_apply]
  have htw : (t : ℂ) * (t : ℂ) ^ (w - 1) = (t : ℂ) ^ w := by
    calc (t : ℂ) * (t : ℂ) ^ (w - 1) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (w - 1) := by rw [cpow_one]
      _ = (t : ℂ) ^ (1 + (w - 1)) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ w := by ring_nf
  have hta : t * (a * t ^ (a - 1)) = a * t ^ a := by
    rw [← mul_assoc, mul_comm t a, mul_assoc]
    congr 1
    calc t * t ^ (a - 1) = t ^ (1 : ℝ) * t ^ (a - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (a - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ a := by ring_nf
  simp only [Complex.real_smul]
  calc (t : ℂ) * (w * (t : ℂ) ^ (w - 1) * φ (t ^ a) +
        (t : ℂ) ^ w * ((a * t ^ (a - 1) : ℝ) * deriv φ (t ^ a)))
      = w * ((t : ℂ) * (t : ℂ) ^ (w - 1)) * φ (t ^ a) +
          (t : ℂ) ^ w * ((t * (a * t ^ (a - 1)) : ℝ) * deriv φ (t ^ a)) := by push_cast; ring
    _ = w * (t : ℂ) ^ w * φ (t ^ a) + (a : ℂ) * (t : ℂ) ^ w * ((t ^ a : ℝ) * deriv φ (t ^ a)) := by
          rw [htw, hta]; push_cast; ring

/-- Twist and power-change invariance of `IsPiecewiseC1Pos`: if `φ` is piecewise `C¹` on `(0, ∞)`
with singularities `S`, then for any `a ≠ 0` and `w : ℂ`, `t ↦ (t : ℂ) ^ w * φ (t ^ a)` is
piecewise `C¹` on `(0, ∞)` with singularities `S.image (· ^ a⁻¹)`. -/
theorem IsPiecewiseC1Pos.comp_rpow_mul_cpow {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) {a : ℝ} (ha : a ≠ 0) (w : ℂ) :
    IsPiecewiseC1Pos (fun t : ℝ ↦ (t : ℂ) ^ w * φ (t ^ a)) (S.image fun t ↦ t ^ a⁻¹) := by
  classical
  set S' : Finset ℝ := S.image fun t ↦ t ^ a⁻¹
  have hS'_pos : ∀ t ∈ S', 0 < t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact Real.rpow_pos_of_pos (hφ.pos u hu) _
  have hmaps : MapsTo (fun t : ℝ ↦ t ^ a) (Ioi 0 \ (S' : Set ℝ)) (Ioi 0 \ (S : Set ℝ)) := by
    intro t ⟨ht0, htS'⟩
    refine ⟨Real.rpow_pos_of_pos ht0 a, fun hmem ↦ htS' ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨t ^ a, hmem, ?_⟩
    rw [← Real.rpow_mul ht0.le, mul_inv_cancel₀ ha, Real.rpow_one]
  have hlog_cd : ContDiffOn ℝ 1 Real.log (Ioi (0 : ℝ) \ (S' : Set ℝ)) :=
    Real.contDiffOn_log.mono (fun t (ht : t ∈ Ioi (0 : ℝ) \ (S' : Set ℝ)) ↦ ht.1.ne')
  have hcpow_cont : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t : ℂ) ^ w) (Ioi 0 \ (S' : Set ℝ)) := by
    have hfun : EqOn (fun t : ℝ ↦ (t : ℂ) ^ w) (fun t : ℝ ↦ Complex.exp (w * (Real.log t : ℂ)))
        (Ioi 0 \ (S' : Set ℝ)) := by
      intro t ht
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
        Complex.ofReal_log ht.1.le, mul_comm]
    exact (ContDiffOn.cexp
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog_cd))).congr hfun
  have hrpow_cont : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ a) (Ioi 0 \ (S' : Set ℝ)) := by
    have hfun : EqOn (fun t : ℝ ↦ t ^ a) (fun t : ℝ ↦ Real.exp (a * Real.log t))
        (Ioi 0 \ (S' : Set ℝ)) := by
      intro t ht
      dsimp only
      rw [Real.rpow_def_of_pos ht.1, mul_comm]
    exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hlog_cd)).congr hfun
  have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t : ℂ) ^ w * φ (t ^ a)) (Ioi 0 \ (S' : Set ℝ)) :=
    hcpow_cont.mul (hφ.contDiffOn.comp hrpow_cont hmaps)
  have hopen_pos : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hcomp_lim : ∀ {g : ℝ → ℂ} {t : ℝ}, 0 < t →
      (∃ l, Tendsto g (𝓝[>] (t ^ a)) (𝓝 l)) → (∃ l, Tendsto g (𝓝[<] (t ^ a)) (𝓝 l)) →
      (∃ l, Tendsto (fun x : ℝ ↦ g (x ^ a)) (𝓝[>] t) (𝓝 l)) ∧
      (∃ l, Tendsto (fun x : ℝ ↦ g (x ^ a)) (𝓝[<] t) (𝓝 l)) := by
    intro g t ht hR hL
    have hrpow_contAt : ContinuousAt (fun x : ℝ ↦ x ^ a) t :=
      Real.continuousAt_rpow_const t a (Or.inl ht.ne')
    rcases ha.lt_or_gt with hneg | hpos
    · constructor
      · obtain ⟨l, hl⟩ := hL
        refine ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hrpow_contAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
        filter_upwards [self_mem_nhdsWithin] with x (hx : t < x)
        exact Real.rpow_lt_rpow_of_neg ht hx hneg
      · obtain ⟨l, hl⟩ := hR
        refine ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hrpow_contAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
        filter_upwards [Ioo_mem_nhdsLT ht] with x hx
        exact Real.rpow_lt_rpow_of_neg hx.1 hx.2 hneg
    · constructor
      · obtain ⟨l, hl⟩ := hR
        refine ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hrpow_contAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
        filter_upwards [self_mem_nhdsWithin] with x (hx : t < x)
        exact Real.rpow_lt_rpow ht.le hx hpos
      · obtain ⟨l, hl⟩ := hL
        refine ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hrpow_contAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
        filter_upwards [Ioo_mem_nhdsLT ht] with x hx
        exact Real.rpow_lt_rpow hx.1.le hx.2 hpos
  have hlim_φ : ∀ t ∈ S',
      (∃ l, Tendsto (fun x : ℝ ↦ φ (x ^ a)) (𝓝[>] t) (𝓝 l)) ∧
      (∃ l, Tendsto (fun x : ℝ ↦ φ (x ^ a)) (𝓝[<] t) (𝓝 l)) := by
    intro t ht
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp ht
    have hu0 : 0 < u := hφ.pos u huS
    have hta : (u ^ a⁻¹) ^ a = u := by
      rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ ha, Real.rpow_one]
    exact hcomp_lim (Real.rpow_pos_of_pos hu0 _)
      (by rw [hta]; exact hφ.hasRightLim u huS)
      (by rw [hta]; exact hφ.hasLeftLim u huS)
  have hlim_eul : ∀ t ∈ S',
      (∃ l, Tendsto (fun x : ℝ ↦ eulerHomogOp φ (x ^ a)) (𝓝[>] t) (𝓝 l)) ∧
      (∃ l, Tendsto (fun x : ℝ ↦ eulerHomogOp φ (x ^ a)) (𝓝[<] t) (𝓝 l)) := by
    intro t ht
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp ht
    have hu0 : 0 < u := hφ.pos u huS
    have hta : (u ^ a⁻¹) ^ a = u := by
      rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ ha, Real.rpow_one]
    exact hcomp_lim (Real.rpow_pos_of_pos hu0 _)
      (by rw [hta]; exact hφ.hasRightLim_euler u huS)
      (by rw [hta]; exact hφ.hasLeftLim_euler u huS)
  refine
    { pos := hS'_pos
      contDiffOn := hcd
      hasRightLim := ?_
      hasLeftLim := ?_
      hasRightLim_euler := ?_
      hasLeftLim_euler := ?_ }
  · intro t ht
    obtain ⟨l, hl⟩ := (hlim_φ t ht).1
    have hct := Complex.continuousAt_ofReal_cpow_const t w (Or.inr (hS'_pos t ht).ne')
    exact ⟨(t : ℂ) ^ w * l, (hct.tendsto.mono_left nhdsWithin_le_nhds).mul hl⟩
  · intro t ht
    obtain ⟨l, hl⟩ := (hlim_φ t ht).2
    have hct := Complex.continuousAt_ofReal_cpow_const t w (Or.inr (hS'_pos t ht).ne')
    exact ⟨(t : ℂ) ^ w * l, (hct.tendsto.mono_left nhdsWithin_le_nhds).mul hl⟩
  · intro t ht
    obtain ⟨l1, hl1⟩ := (hlim_φ t ht).1
    obtain ⟨l2, hl2⟩ := (hlim_eul t ht).1
    have hct := Complex.continuousAt_ofReal_cpow_const t w (Or.inr (hS'_pos t ht).ne')
    have hsum : Tendsto (fun x : ℝ ↦ w * (x : ℂ) ^ w * φ (x ^ a) +
        (a : ℂ) * (x : ℂ) ^ w * eulerHomogOp φ (x ^ a)) (𝓝[>] t)
        (𝓝 (w * (t : ℂ) ^ w * l1 + (a : ℂ) * (t : ℂ) ^ w * l2)) :=
      ((tendsto_const_nhds.mul (hct.tendsto.mono_left nhdsWithin_le_nhds)).mul hl1).add
        ((tendsto_const_nhds.mul (hct.tendsto.mono_left nhdsWithin_le_nhds)).mul hl2)
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ioc_disjoint_of_finite_inter_Icc zero_lt_one
      (finite_inter_Icc_of_finite S'.finite_toSet t (t + 1))
    refine ⟨_, hsum.congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right t hδ.1)] with x hx
    have hx0 : 0 < x := (hS'_pos t ht).trans hx.1
    have hxS' : x ∉ (S' : Set ℝ) := Set.disjoint_right.mp hdisj hx
    have hdiff : DifferentiableAt ℝ φ (x ^ a) :=
      (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hopen_pos.mem_nhds (hmaps ⟨hx0, hxS'⟩))
    exact (eulerHomogOp_cpow_mul_comp_rpow hx0 w hdiff).symm
  · intro t ht
    obtain ⟨l1, hl1⟩ := (hlim_φ t ht).2
    obtain ⟨l2, hl2⟩ := (hlim_eul t ht).2
    have hct := Complex.continuousAt_ofReal_cpow_const t w (Or.inr (hS'_pos t ht).ne')
    have hsum : Tendsto (fun x : ℝ ↦ w * (x : ℂ) ^ w * φ (x ^ a) +
        (a : ℂ) * (x : ℂ) ^ w * eulerHomogOp φ (x ^ a)) (𝓝[<] t)
        (𝓝 (w * (t : ℂ) ^ w * l1 + (a : ℂ) * (t : ℂ) ^ w * l2)) :=
      ((tendsto_const_nhds.mul (hct.tendsto.mono_left nhdsWithin_le_nhds)).mul hl1).add
        ((tendsto_const_nhds.mul (hct.tendsto.mono_left nhdsWithin_le_nhds)).mul hl2)
    have htpos : 0 < t := hS'_pos t ht
    obtain ⟨δ, hδ, hdisj⟩ := exists_Ico_disjoint_of_finite_inter_Icc htpos
      (finite_inter_Icc_of_finite S'.finite_toSet (t - t) t)
    refine ⟨_, hsum.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self t hδ.1)] with x hx
    have hx0 : 0 < x := by linarith [hx.1, hδ.2]
    have hxS' : x ∉ (S' : Set ℝ) := Set.disjoint_right.mp hdisj hx
    have hdiff : DifferentiableAt ℝ φ (x ^ a) :=
      (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hopen_pos.mem_nhds (hmaps ⟨hx0, hxS'⟩))
    exact (eulerHomogOp_cpow_mul_comp_rpow hx0 w hdiff).symm

end PowerRescaling

/-! ### 2. Super-Exponential Logarithmic Decay -/

section LogSuperExpDecay

/-- A function `φ : ℝ → ℂ` has super-exponential decay in `|log t|` (along with `eulerHomogOp φ`)
if for every `N : ℕ` there exist `C > 0` and `T > 0` such that
`‖φ t‖ < C * Real.exp (-(N : ℝ) * |Real.log t|)` and
`‖eulerHomogOp φ t‖ < C * Real.exp (-(N : ℝ) * |Real.log t|)` for all `t > 0` with
`T < |Real.log t|`. -/
@[expose] def HasLogSuperExpDecay (φ : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C > 0, ∃ T > 0, ∀ t > 0, T < |Real.log t| →
    ‖φ t‖ < C * Real.exp (-(N : ℝ) * |Real.log t|) ∧
    ‖eulerHomogOp φ t‖ < C * Real.exp (-(N : ℝ) * |Real.log t|)

/-- Logarithmic-coordinate form of `HasLogSuperExpDecay`: for every `N : ℕ`, there exist `C > 0`
and `T > 0` such that `‖φ (Real.exp u)‖ < C * Real.exp (-N * |u|)` and
`‖eulerHomogOp φ (Real.exp u)‖ < C * Real.exp (-N * |u|)` whenever `T < |u|`. -/
theorem HasLogSuperExpDecay.exp_decay_real {φ : ℝ → ℂ} (hφ : HasLogSuperExpDecay φ) (N : ℕ) :
    ∃ C > 0, ∃ T > 0, ∀ u : ℝ, T < |u| →
      ‖φ (Real.exp u)‖ < C * Real.exp (-(N : ℝ) * |u|) ∧
      ‖eulerHomogOp φ (Real.exp u)‖ < C * Real.exp (-(N : ℝ) * |u|) := by
  obtain ⟨C, hC, T, hT, h⟩ := hφ N
  refine ⟨C, hC, T, hT, fun u hu ↦ ?_⟩
  simpa [Real.log_exp] using h (Real.exp u) (Real.exp_pos u) (by simpa [Real.log_exp] using hu)

/-- `HasLogSuperExpDecay` implies `φ =O[atTop] (· ^ (-a))` for every `a : ℝ`. -/
theorem HasLogSuperExpDecay.isBigO_rpow_atTop {φ : ℝ → ℂ} (hφ : HasLogSuperExpDecay φ) (a : ℝ) :
    φ =O[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max a 0)
  obtain ⟨C, hC, T, hT, h⟩ := hφ N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨Real.exp (T + 1), fun t ht ↦ ?_⟩⟩
  have ht1 : 1 < t := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  have hlogT : T < |Real.log t| := by
    rw [abs_of_pos hlog_pos]
    have := Real.log_le_log (Real.exp_pos _) ht
    rw [Real.log_exp] at this
    linarith
  have h1 := (h t ht0 hlogT).1.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_def_of_pos ht0]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [abs_of_pos hlog_pos]
  have haN : a ≤ (N : ℝ) := (le_max_left a 0).trans hN
  nlinarith

/-- `HasLogSuperExpDecay` implies `eulerHomogOp φ =O[atTop] (· ^ (-a))` for every `a : ℝ`. -/
theorem HasLogSuperExpDecay.isBigO_euler_rpow_atTop {φ : ℝ → ℂ} (hφ : HasLogSuperExpDecay φ)
    (a : ℝ) : eulerHomogOp φ =O[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max a 0)
  obtain ⟨C, hC, T, hT, h⟩ := hφ N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨Real.exp (T + 1), fun t ht ↦ ?_⟩⟩
  have ht1 : 1 < t := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  have hlogT : T < |Real.log t| := by
    rw [abs_of_pos hlog_pos]
    have := Real.log_le_log (Real.exp_pos _) ht
    rw [Real.log_exp] at this
    linarith
  have h1 := (h t ht0 hlogT).2.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_def_of_pos ht0]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [abs_of_pos hlog_pos]
  have haN : a ≤ (N : ℝ) := (le_max_left a 0).trans hN
  nlinarith

/-- `HasLogSuperExpDecay` implies `φ =O[𝓝[>] 0] (· ^ (-b))` for every `b : ℝ`. -/
theorem HasLogSuperExpDecay.isBigO_rpow_nhdsGT_zero {φ : ℝ → ℂ} (hφ : HasLogSuperExpDecay φ)
    (b : ℝ) : φ =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-b) 0)
  obtain ⟨C, hC, T, hT, h⟩ := hφ N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-(T + 1)))) fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hlog_lt : Real.log t < -(T + 1) := by
    have := Real.log_lt_log ht0 ht.2
    rwa [Real.log_exp] at this
  have hlog_neg : Real.log t < 0 := by linarith
  have hlogT : T < |Real.log t| := by
    rw [abs_of_neg hlog_neg]
    linarith
  have h1 := (h t ht0 hlogT).1.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_def_of_pos ht0]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [abs_of_neg hlog_neg]
  have hbN : -b ≤ (N : ℝ) := (le_max_left (-b) 0).trans hN
  nlinarith

/-- `HasLogSuperExpDecay` implies `eulerHomogOp φ =O[𝓝[>] 0] (· ^ (-b))` for every `b : ℝ`. -/
theorem HasLogSuperExpDecay.isBigO_euler_rpow_nhdsGT_zero {φ : ℝ → ℂ} (hφ : HasLogSuperExpDecay φ)
    (b : ℝ) : eulerHomogOp φ =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-b) 0)
  obtain ⟨C, hC, T, hT, h⟩ := hφ N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-(T + 1)))) fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hlog_lt : Real.log t < -(T + 1) := by
    have := Real.log_lt_log ht0 ht.2
    rwa [Real.log_exp] at this
  have hlog_neg : Real.log t < 0 := by linarith
  have hlogT : T < |Real.log t| := by
    rw [abs_of_neg hlog_neg]
    linarith
  have h1 := (h t ht0 hlogT).2.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_def_of_pos ht0]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [abs_of_neg hlog_neg]
  have hbN : -b ≤ (N : ℝ) := (le_max_left (-b) 0).trans hN
  nlinarith

/-- A piecewise `C¹` function on `(0, ∞)` with super-exponential logarithmic decay is Mellin
convergent at every `s : ℂ`. -/
theorem HasLogSuperExpDecay.mellinConvergent {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    MellinConvergent φ s :=
  mellinConvergent_of_isBigO_rpow hφ.locallyIntegrableOn
    (hdec.isBigO_rpow_atTop (s.re + 1)) (lt_add_one s.re)
    (hdec.isBigO_rpow_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- For piecewise `C¹` `φ` with super-exponential logarithmic decay, `eulerHomogOp φ` is Mellin
convergent at every `s : ℂ`. -/
theorem HasLogSuperExpDecay.mellinConvergent_euler {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) (s : ℂ) :
    MellinConvergent (eulerHomogOp φ) s :=
  mellinConvergent_of_isBigO_rpow hφ.locallyIntegrableOn_euler
    (hdec.isBigO_euler_rpow_atTop (s.re + 1)) (lt_add_one s.re)
    (hdec.isBigO_euler_rpow_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- `HasLogSuperExpDecay` is preserved under power-rescaling and `cpow` twisting
`t ↦ (t : ℂ) ^ w * φ (t ^ a)` for any `a ≠ 0` and `w : ℂ` (assuming `IsPiecewiseC1Pos φ S`). -/
theorem HasLogSuperExpDecay.comp_rpow_mul_cpow {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : IsPiecewiseC1Pos φ S) (hdec : HasLogSuperExpDecay φ) {a : ℝ} (ha : a ≠ 0) (w : ℂ) :
    HasLogSuperExpDecay (fun t : ℝ ↦ (t : ℂ) ^ w * φ (t ^ a)) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hopen_pos : IsOpen (Ioi (0 : ℝ) \ (S : Set ℝ)) :=
    isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hS_bdd : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ u ∈ S, |Real.log u| ≤ T₀ := by
    let M₀ : ℕ := S.sup fun v ↦ ⌈|Real.log v|⌉₊
    refine ⟨(M₀ : ℝ) + 1, by positivity, fun u hu ↦ ?_⟩
    have hle : ⌈|Real.log u|⌉₊ ≤ M₀ := Finset.le_sup (f := fun v ↦ ⌈|Real.log v|⌉₊) hu
    have h1 : |Real.log u| ≤ (⌈|Real.log u|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈|Real.log u|⌉₊ : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hle
    linarith
  obtain ⟨T₀, hT₀, hT₀_bound⟩ := hS_bdd
  intro N
  obtain ⟨M, hM⟩ := exists_nat_ge (((N : ℝ) + |w.re|) / |a|)
  obtain ⟨C, hC, T, hT, h⟩ := hdec M
  set K : ℝ := (1 + ‖w‖ + |a|) * C
  have hK : 0 < K := mul_pos (by positivity) hC
  set T' : ℝ := max ((T + 1) / |a|) ((T₀ + 1) / |a|)
  have hT' : 0 < T' := lt_of_lt_of_le (div_pos (by linarith) ha_pos) (le_max_left _ _)
  refine ⟨K, hK, T', hT', fun t ht hlog ↦ ?_⟩
  have hlog_ta : |Real.log (t ^ a)| = |a| * |Real.log t| := by
    rw [Real.log_rpow ht, abs_mul]
  have hgtT : T < |Real.log (t ^ a)| := by
    rw [hlog_ta]
    have h1 : (T + 1) / |a| < |Real.log t| := lt_of_le_of_lt (le_max_left _ _) hlog
    have h2 : T + 1 < |a| * |Real.log t| := by
      have := (div_lt_iff₀ ha_pos).mp h1
      linarith
    linarith
  have hgtT₀ : T₀ < |Real.log (t ^ a)| := by
    rw [hlog_ta]
    have h1 : (T₀ + 1) / |a| < |Real.log t| := lt_of_le_of_lt (le_max_right _ _) hlog
    have h2 : T₀ + 1 < |a| * |Real.log t| := by
      have := (div_lt_iff₀ ha_pos).mp h1
      linarith
    linarith
  have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  have hta_notS : t ^ a ∉ (S : Set ℝ) := fun hmem ↦ by
    have := hT₀_bound (t ^ a) hmem
    linarith
  have hnorm_tw : ‖(t : ℂ) ^ w‖ ≤ Real.exp (|w.re| * |Real.log t|) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_def_of_pos ht]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log t * w.re ≤ |Real.log t * w.re| := le_abs_self _
      _ = |w.re| * |Real.log t| := by rw [abs_mul, mul_comm]
  have hexp_le : Real.exp (|w.re| * |Real.log t|) * Real.exp (-(M : ℝ) * (|a| * |Real.log t|)) ≤
      Real.exp (-(N : ℝ) * |Real.log t|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hMa : (N : ℝ) + |w.re| ≤ (M : ℝ) * |a| := (div_le_iff₀ ha_pos).mp hM
    nlinarith [abs_nonneg (Real.log t)]
  have hbd := h (t ^ a) hta_pos hgtT
  rw [hlog_ta] at hbd
  have hbound_val : ‖(t : ℂ) ^ w * φ (t ^ a)‖ < C * Real.exp (-(N : ℝ) * |Real.log t|) := by
    calc ‖(t : ℂ) ^ w * φ (t ^ a)‖ = ‖(t : ℂ) ^ w‖ * ‖φ (t ^ a)‖ := norm_mul _ _
      _ ≤ Real.exp (|w.re| * |Real.log t|) * ‖φ (t ^ a)‖ :=
            mul_le_mul_of_nonneg_right hnorm_tw (norm_nonneg _)
      _ < Real.exp (|w.re| * |Real.log t|) * (C * Real.exp (-(M : ℝ) * (|a| * |Real.log t|))) :=
            mul_lt_mul_of_pos_left hbd.1 (Real.exp_pos _)
      _ = C * (Real.exp (|w.re| * |Real.log t|) *
            Real.exp (-(M : ℝ) * (|a| * |Real.log t|))) := by ring
      _ ≤ C * Real.exp (-(N : ℝ) * |Real.log t|) :=
            mul_le_mul_of_nonneg_left hexp_le hC.le
  constructor
  · refine hbound_val.trans_le (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 0 ≤ (‖w‖ + |a|) * C := mul_nonneg (by positivity) hC.le
    dsimp only [K]; linarith
  · have hdiff : DifferentiableAt ℝ φ (t ^ a) :=
      (hφ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hopen_pos.mem_nhds ⟨hta_pos, hta_notS⟩)
    rw [eulerHomogOp_cpow_mul_comp_rpow ht w hdiff]
    have hbound_eul :
        ‖(t : ℂ) ^ w * eulerHomogOp φ (t ^ a)‖ < C * Real.exp (-(N : ℝ) * |Real.log t|) := by
      calc ‖(t : ℂ) ^ w * eulerHomogOp φ (t ^ a)‖ = ‖(t : ℂ) ^ w‖ * ‖eulerHomogOp φ (t ^ a)‖ :=
            norm_mul _ _
        _ ≤ Real.exp (|w.re| * |Real.log t|) * ‖eulerHomogOp φ (t ^ a)‖ :=
              mul_le_mul_of_nonneg_right hnorm_tw (norm_nonneg _)
        _ < Real.exp (|w.re| * |Real.log t|) *
              (C * Real.exp (-(M : ℝ) * (|a| * |Real.log t|))) :=
              mul_lt_mul_of_pos_left hbd.2 (Real.exp_pos _)
        _ = C * (Real.exp (|w.re| * |Real.log t|) *
              Real.exp (-(M : ℝ) * (|a| * |Real.log t|))) := by ring
        _ ≤ C * Real.exp (-(N : ℝ) * |Real.log t|) :=
              mul_le_mul_of_nonneg_left hexp_le hC.le
    calc ‖w * (t : ℂ) ^ w * φ (t ^ a) + (a : ℂ) * (t : ℂ) ^ w * eulerHomogOp φ (t ^ a)‖
        ≤ ‖w * ((t : ℂ) ^ w * φ (t ^ a))‖ +
            ‖(a : ℂ) * ((t : ℂ) ^ w * eulerHomogOp φ (t ^ a))‖ := by
          rw [mul_assoc w, mul_assoc (a : ℂ)]
          exact norm_add_le _ _
      _ = ‖w‖ * ‖(t : ℂ) ^ w * φ (t ^ a)‖ + |a| * ‖(t : ℂ) ^ w * eulerHomogOp φ (t ^ a)‖ := by
          rw [norm_mul w, norm_mul (a : ℂ), Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖w‖ * (C * Real.exp (-(N : ℝ) * |Real.log t|)) +
            |a| * (C * Real.exp (-(N : ℝ) * |Real.log t|)) := by
          gcongr
      _ = (‖w‖ + |a|) * C * Real.exp (-(N : ℝ) * |Real.log t|) := by ring
      _ < K * Real.exp (-(N : ℝ) * |Real.log t|) := by
          refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
          dsimp only [K]; linarith

end LogSuperExpDecay

/-! ### 3. Characters on `θ^ℤ` and Logarithmic Representatives -/

section ZPowCharacters

/-- The cyclic multiplicative subgroup `θ^ℤ ⊆ ℝˣ` generated by `θ > 0`. -/
def zpowSubgroup (θ : ℝ) (hθ : 0 < θ) : Subgroup ℝˣ :=
  Subgroup.zpowers (Units.mk0 θ hθ.ne')

/-- The canonical generator `θ ∈ θ^ℤ`. -/
def zpowGen (θ : ℝ) (hθ : 0 < θ) : zpowSubgroup θ hθ :=
  ⟨Units.mk0 θ hθ.ne', Subgroup.mem_zpowers _⟩

/-- Coercion of `zpowGen θ hθ` to `ℝ` equals `θ`. -/
@[simp]
theorem coe_zpowGen (θ : ℝ) (hθ : 0 < θ) :
    (((zpowGen θ hθ : zpowSubgroup θ hθ) : ℝˣ) : ℝ) = θ := by
  rfl

/-- Coercion of `zpowGen θ hθ ^ m` to `ℝ` equals `θ ^ m`. -/
theorem coe_zpowGen_zpow (θ : ℝ) (hθ : 0 < θ) (m : ℤ) :
    (((zpowGen θ hθ ^ m : zpowSubgroup θ hθ) : ℝˣ) : ℝ) = θ ^ m := by
  simp [zpowGen]

/-- Predicate asserting that `c : ℂ` is a choice of `log χ(θ) ∈ iℝ` for a character
`χ : θ^ℤ → Circle`, meaning `c.re = 0` and `χ (θ^m) = exp (m * c * log θ)` for all `m : ℤ`. -/
@[expose] def IsLogCharVal (θ : ℝ) (hθ : 0 < θ) (χ : zpowSubgroup θ hθ →* Circle) (c : ℂ) : Prop :=
  c.re = 0 ∧ ∀ m : ℤ, (χ (zpowGen θ hθ ^ m) : ℂ) = Complex.exp ((m : ℂ) * c * (Real.log θ : ℂ))

/-- Explicit principal choice of `log χ(θ) = Complex.log (χ θ) / Real.log θ`. -/
def logCharVal (θ : ℝ) (hθ : 0 < θ) (χ : zpowSubgroup θ hθ →* Circle) : ℂ :=
  Complex.log (χ (zpowGen θ hθ) : ℂ) / (Real.log θ : ℂ)

/-- For `0 < θ` with `θ ≠ 1`, `logCharVal θ hθ χ` satisfies `IsLogCharVal θ hθ χ`. -/
theorem isLogCharVal_logCharVal {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) :
    IsLogCharVal θ hθ χ (logCharVal θ hθ χ) := by
  have hlog : Real.log θ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hθ hθ1
  have hlogC : (Real.log θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  set z : ℂ := (χ (zpowGen θ hθ) : ℂ)
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  have hre_log : (Complex.log z).re = 0 := by
    rw [Complex.log_re, hz_norm, Real.log_one]
  refine ⟨?_, ?_⟩
  · rw [logCharVal, Complex.div_ofReal_re, hre_log, zero_div]
  · intro m
    rw [map_zpow, Circle.coe_zpow]
    change z ^ m = Complex.exp ((m : ℂ) * logCharVal θ hθ χ * (Real.log θ : ℂ))
    have hexp_eq : (m : ℂ) * logCharVal θ hθ χ * (Real.log θ : ℂ) = (m : ℂ) * Complex.log z := by
      rw [logCharVal, mul_assoc, div_mul_cancel₀ _ hlogC]
    rw [hexp_eq, Complex.exp_int_mul, Complex.exp_log hz_ne]

/-- Every character `χ : θ^ℤ → Circle` (`0 < θ`, `θ ≠ 1`) has the form
`χ (θ^m) = θ^{i m x}` for some `x : ℝ`. -/
theorem exists_real_zpow_char {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (χ : zpowSubgroup θ hθ →* Circle) :
    ∃ x : ℝ, ∀ m : ℤ,
      (χ (zpowGen θ hθ ^ m) : ℂ) = (θ : ℂ) ^ (Complex.I * (m : ℂ) * (x : ℂ)) := by
  have hval := isLogCharVal_logCharVal hθ hθ1 χ
  set x : ℝ := (logCharVal θ hθ χ).im
  refine ⟨x, fun m ↦ ?_⟩
  have hc : logCharVal θ hθ χ = (x : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hval.1]
    · simp [x]
  rw [hval.2 m, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hθ.ne'),
    Complex.ofReal_log hθ.le, hc]
  congr 1
  ring

/-- Two choices `c₁, c₂ : ℂ` of `log χ(θ)` differ by an integer multiple of `2π i / log θ`. -/
theorem isLogCharVal_iff_exists_int_shift {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    {χ : zpowSubgroup θ hθ →* Circle} {c₁ c₂ : ℂ} (h₁ : IsLogCharVal θ hθ χ c₁) :
    IsLogCharVal θ hθ χ c₂ ↔
      ∃ k : ℤ, c₂ - c₁ = (2 * Real.pi * Complex.I * (k : ℂ)) / (Real.log θ : ℂ) := by
  have hlog : Real.log θ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hθ hθ1
  have hlogC : (Real.log θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  constructor
  · intro h₂
    have heq1 : Complex.exp (c₂ * (Real.log θ : ℂ)) = Complex.exp (c₁ * (Real.log θ : ℂ)) := by
      have hm1 := h₁.2 1
      have hm2 := h₂.2 1
      simp only [zpow_one, Int.cast_one, one_mul] at hm1 hm2
      exact hm2.symm.trans hm1
    rw [Complex.exp_eq_exp_iff_exists_int] at heq1
    obtain ⟨k, hk⟩ := heq1
    refine ⟨k, ?_⟩
    rw [eq_div_iff hlogC, sub_mul]
    linear_combination hk
  · rintro ⟨k, hk⟩
    have hc2 : c₂ = c₁ + (2 * Real.pi * Complex.I * (k : ℂ)) / (Real.log θ : ℂ) :=
      eq_add_of_sub_eq' hk
    constructor
    · rw [hc2, Complex.add_re, h₁.1, zero_add, Complex.div_ofReal_re]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)).re = 0 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, zero_div]
    · intro m
      rw [h₁.2 m, hc2]
      have harg :
          (m : ℂ) * (c₁ + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (Real.log θ : ℂ)) *
              (Real.log θ : ℂ) =
            (m : ℂ) * c₁ * (Real.log θ : ℂ) +
              ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hlogC]
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- In `IsLogCharVal`, `exp (m * c * log θ)` equals `(θ : ℂ) ^ (m * c)`. -/
theorem IsLogCharVal.apply_eq_cpow {θ : ℝ} {hθ : 0 < θ}
    {χ : zpowSubgroup θ hθ →* Circle} {c : ℂ} (hc : IsLogCharVal θ hθ χ c) (m : ℤ) :
    (χ (zpowGen θ hθ ^ m) : ℂ) = (θ : ℂ) ^ ((m : ℂ) * c) := by
  rw [hc.2 m, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hθ.ne'),
    Complex.ofReal_log hθ.le]
  congr 1
  ring

end ZPowCharacters

end MeasureTheory
