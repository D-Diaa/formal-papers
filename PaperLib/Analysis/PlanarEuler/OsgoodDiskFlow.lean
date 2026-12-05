/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Log-Lipschitz Osgood Flow on Closed Balls and Super-Exponential ODE Barriers

Reusable non-Lipschitz ODE theory on closed balls in proper real inner product spaces:
1. $C^1$ concave log-Lipschitz Osgood modulus (`PlanarEuler.logLipModulus`) with Bihari–LaSalle
   Hölder and uniform smallness bounds.
2. Global Osgood flow on `Metric.closedBall c R` (`0 < R`) via radial extension
   (`PlanarEuler.ballRadialExt`), invariance of `closedBall c R`, `ball c R`, and `sphere c R`,
   semigroup law, homeomorphisms (`PlanarEuler.osgoodBallFlowHomeomorph`), spatial Hölder modulus,
   joint continuity, and uniform stability (`PlanarEuler.tendstoUniformlyOn_osgoodBallFlow`).
3. 1D ODE comparison (`PlanarEuler.le_of_deriv_le_of_logLip`), exact affine Grönwall
   (`PlanarEuler.le_affine_gronwall`), super-exponential barriers, and sharpness witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace PlanarEuler

/-! ### Section 1: $C^1$ Concave Log-Lipschitz Osgood Modulus -/

section LogLipModulus

/-- The **$C^1$ concave log-Lipschitz Osgood modulus**: `0` for `r ≤ 0`, `r * (2 - Real.log r)`
for `0 < r ≤ 1`, and `r + 1` for `r > 1`. -/
noncomputable def logLipModulus (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 then r * (2 - Real.log r) else r + 1

/-- Defining equation for `PlanarEuler.logLipModulus`. -/
theorem logLipModulus_def (r : ℝ) :
    logLipModulus r = if r ≤ 0 then 0 else if r ≤ 1 then r * (2 - Real.log r) else r + 1 := rfl

@[simp, grind =] theorem logLipModulus_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    logLipModulus r = 0 := by simp [logLipModulus_def, hr]

theorem logLipModulus_of_pos_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    logLipModulus r = r * (2 - Real.log r) := by simp [logLipModulus_def, not_le.mpr hr0, hr1]

theorem logLipModulus_of_one_lt {r : ℝ} (hr : 1 < r) : logLipModulus r = r + 1 := by
  simp [logLipModulus_def, not_le.mpr (zero_lt_one.trans hr), not_le.mpr hr]

@[grind =] theorem logLipModulus_zero : logLipModulus 0 = 0 := logLipModulus_of_nonpos le_rfl

@[simp, grind =] theorem logLipModulus_one : logLipModulus 1 = 2 := by
  rw [logLipModulus_of_pos_le_one zero_lt_one le_rfl, Real.log_one]; ring

theorem logLipModulus_pos {r : ℝ} (hr : 0 < r) : 0 < logLipModulus r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [logLipModulus_of_pos_le_one hr hr1]
    exact mul_pos hr (by linarith [Real.log_nonpos hr.le hr1])
  · rw [logLipModulus_of_one_lt hr1]; linarith

theorem logLipModulus_nonneg (r : ℝ) : 0 ≤ logLipModulus r :=
  (le_or_gt r 0).elim (fun hr ↦ by simp [hr]) fun hr ↦ (logLipModulus_pos hr).le

/-- Exact derivative of `PlanarEuler.logLipModulus` on `(0, ∞)`. -/
theorem hasDerivAt_logLipModulus {r : ℝ} (hr : 0 < r) :
    HasDerivAt logLipModulus (if r ≤ 1 then 1 - Real.log r else 1) r := by
  have hmid (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t ↦ t * (2 - Real.log t)) (1 - Real.log x) x :=
    ((hasDerivAt_id x).mul (by simpa using (Real.hasDerivAt_log hx.ne').const_sub 2)).congr_deriv
      (by simp only [id_eq, one_mul, mul_neg, mul_inv_cancel₀ hx.ne']; ring)
  rcases lt_trichotomy r 1 with hr1 | rfl | hr1
  · simp only [hr1.le, ↓reduceIte]
    exact (hmid r hr).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hr hr1] with x hx; exact logLipModulus_of_pos_le_one hx.1 hx.2.le
  · simp only [le_rfl, ↓reduceIte, Real.log_one, sub_zero]
    have hL : HasDerivWithinAt logLipModulus 1 (Iic 1) 1 :=
      (by simpa [Real.log_one] using (hmid 1 zero_lt_one).hasDerivWithinAt :
        HasDerivWithinAt (fun t ↦ t * (2 - Real.log t)) 1 (Iic 1) 1).congr_of_eventuallyEq_of_mem
        (by filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with x hx
            exact logLipModulus_of_pos_le_one hx.1 hx.2) self_mem_Iic
    have hR : HasDerivWithinAt logLipModulus 1 (Ici 1) 1 :=
      ((hasDerivAt_id 1).add_const 1).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact hx.eq_or_lt.elim (fun h ↦ by subst h; norm_num [logLipModulus_one])
              logLipModulus_of_one_lt) self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · simp only [hr1.not_ge, ↓reduceIte]
    exact ((hasDerivAt_id r).add_const 1).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hr1] with x hx; exact logLipModulus_of_one_lt hx

/-- Global continuity of `PlanarEuler.logLipModulus` on `ℝ`. -/
theorem continuous_logLipModulus : Continuous logLipModulus :=
  continuous_iff_continuousAt.mpr fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact continuousAt_const.congr <| by
        filter_upwards [Iio_mem_nhds hr] with x hx; exact (logLipModulus_of_nonpos hx.le).symm
    · have hc : Continuous (fun x : ℝ ↦ 2 * x - x * Real.log x) :=
        (continuous_const.mul continuous_id).sub Real.continuous_mul_log
      refine continuousAt_iff_continuous_left_right.mpr
        ⟨continuousWithinAt_const.congr (fun _ hx ↦ logLipModulus_of_nonpos hx) logLipModulus_zero,
         hc.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp)⟩
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with x hx
      exact hx.1.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hp ↦ by
        rw [logLipModulus_of_pos_le_one hp hx.2.le]; ring
    · exact (hasDerivAt_logLipModulus hr).continuousAt

/-- Continuity of `PlanarEuler.logLipModulus` on `[0, ∞)`. -/
theorem continuousOn_logLipModulus : ContinuousOn logLipModulus (Ici 0) :=
  continuous_logLipModulus.continuousOn

/-- Monotonicity of `PlanarEuler.logLipModulus` on `[0, ∞)`. -/
theorem monotoneOn_logLipModulus : MonotoneOn logLipModulus (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) continuousOn_logLipModulus
    (by rw [interior_Ici]
        exact fun _ hr ↦ (hasDerivAt_logLipModulus hr).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ici]; intro r hr; rw [(hasDerivAt_logLipModulus hr).deriv]
        split_ifs with hr1 <;> [linarith [Real.log_nonpos hr.le hr1]; norm_num])

/-- Concavity of `PlanarEuler.logLipModulus` on `[0, ∞)`. -/
theorem concaveOn_logLipModulus : ConcaveOn ℝ (Ici 0) logLipModulus :=
  (show AntitoneOn (deriv logLipModulus) (interior (Ici 0)) by
    rw [interior_Ici]; intro x hx y hy hxy
    rw [(hasDerivAt_logLipModulus hx).deriv, (hasDerivAt_logLipModulus hy).deriv]
    by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1 <;> simp only [hx1, hy1, ↓reduceIte]
    · linarith [Real.log_le_log hx hxy]
    · linarith [Real.log_nonpos hx.le hx1]
    · exact False.elim (hx1 (hxy.trans hy1))
    · exact le_rfl).concaveOn_of_deriv (convex_Ici 0) continuousOn_logLipModulus
      (by rw [interior_Ici]
          exact fun _ hr ↦ (hasDerivAt_logLipModulus hr).differentiableAt.differentiableWithinAt)

/-- Comparison `r * (2 - Real.log (min r 1)) ≤ 2 * logLipModulus r` for `r > 0`. -/
theorem mul_two_sub_log_min_le_logLipModulus {r : ℝ} (hr : 0 < r) :
    r * (2 - Real.log (min r 1)) ≤ 2 * logLipModulus r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [min_eq_left hr1, logLipModulus_of_pos_le_one hr hr1]
    linarith [logLipModulus_pos hr, logLipModulus_of_pos_le_one hr hr1]
  · rw [min_eq_right hr1.le, Real.log_one, logLipModulus_of_one_lt hr1]; linarith

/-- Comparison `logLipModulus r ≤ r * (2 - Real.log (min r 1))` for `r > 0`. -/
theorem logLipModulus_le_mul_two_sub_log_min {r : ℝ} (hr : 0 < r) :
    logLipModulus r ≤ r * (2 - Real.log (min r 1)) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [min_eq_left hr1, logLipModulus_of_pos_le_one hr hr1]
  · rw [min_eq_right hr1.le, Real.log_one, logLipModulus_of_one_lt hr1]; linarith

/-- Sub-homogeneity: `logLipModulus (c * r) ≤ c * logLipModulus r` for `1 ≤ c` and `0 ≤ r`. -/
theorem logLipModulus_mul_le {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) :
    logLipModulus (c * r) ≤ c * logLipModulus r := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have h := concaveOn_logLipModulus.2 self_mem_Ici (mul_nonneg hc0.le hr)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)) (inv_nonneg.mpr hc0.le) (sub_add_cancel 1 c⁻¹)
  simp only [smul_eq_mul, mul_zero, zero_add, logLipModulus_zero, ← mul_assoc,
    inv_mul_cancel₀ hc0.ne', one_mul] at h
  simpa only [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] using
    mul_le_mul_of_nonneg_left h hc0.le

private lemma bihariPrimitive_logLipModulus_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ODE.bihariPrimitive logLipModulus 1 r = Real.log 2 - Real.log (2 - Real.log r) := by
  rw [ODE.bihariPrimitive_def, intervalIntegral.integral_symm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.log (2 - Real.log t))
      (fun x hx ↦ by
        rw [uIcc_of_le hr1] at hx; have hx0 : 0 < x := hr0.trans_le hx.1
        have h2 : 0 < 2 - Real.log x := by linarith [Real.log_nonpos hx0.le hx.2]
        refine ((by simpa using (Real.hasDerivAt_log hx0.ne').const_sub 2 :
          HasDerivAt (fun t ↦ 2 - Real.log t) (-x⁻¹) x).log h2.ne').neg.congr_deriv ?_
        rw [logLipModulus_of_pos_le_one hx0 hx.2]; field_simp [hx0.ne', h2.ne'])
      (uIcc_of_le hr1 ▸ ((continuousOn_logLipModulus.mono fun x (hx : x ∈ Icc r 1) ↦
        (hr0.trans_le hx.1).le).inv₀ fun x hx ↦
          (logLipModulus_pos (hr0.trans_le hx.1)).ne')).intervalIntegrable,
    Real.log_one, sub_zero]; ring

/-- `PlanarEuler.logLipModulus` is an Osgood modulus of continuity (`ODE.IsOsgoodModulus`). -/
theorem isOsgoodModulus_logLipModulus : ODE.IsOsgoodModulus logLipModulus := by
  refine ⟨continuousOn_logLipModulus, monotoneOn_logLipModulus, logLipModulus_zero,
    fun _ hr ↦ logLipModulus_pos hr, fun δ hδ ↦ ?_⟩
  let δ₀ : ℝ := min δ 1; have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  refine (((Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (2 : ℝ))).add_atTop
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))).atTop_add
        (tendsto_const_nhds (x := -Real.log (2 - Real.log δ₀)))).atTop_add
          (tendsto_const_nhds (x := ∫ r in δ₀..δ, (logLipModulus r)⁻¹))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  have hco := continuousOn_logLipModulus.mono Ioi_subset_Ici_self
  have hadj := ODE.bihariPrimitive_add_adjacent hco (fun _ hr ↦ logLipModulus_pos hr) hε.1 hδ₀ hδ
  have h1 := ODE.bihariPrimitive_add_adjacent hco (fun _ hr ↦ logLipModulus_pos hr)
    zero_lt_one hε.1 hδ₀
  rw [bihariPrimitive_logLipModulus_one hε.1 (hε.2.le.trans (min_le_right δ 1)),
    bihariPrimitive_logLipModulus_one hδ₀ (min_le_right δ 1)] at h1
  simp only [ODE.bihariPrimitive_def, Function.comp_apply, ← sub_eq_add_neg] at hadj h1 ⊢; linarith

private lemma exists_last_le_of_continuousOn {φ : ℝ → ℝ} {a b C : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hab : a ≤ b) (ha : φ a ≤ C) (hb : C < φ b) :
    ∃ s ∈ Ico a b, φ s = C ∧ ∀ r ∈ Ioo s b, C < φ r := by
  let S : Set ℝ := {s ∈ Icc a b | φ s ≤ C}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun _ hs ↦ hs.1
  let s : ℝ := sSup S; have hs : s ∈ S := hS.sSup_mem ⟨a, left_mem_Icc.2 hab, ha⟩
  have hslt : s < b := lt_of_le_of_ne hs.1.2 fun h ↦ by linarith [h ▸ hs.2]
  have hgt : ∀ r ∈ Ioo s b, C < φ r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact hr.1.not_ge (le_csSup hS.bddAbove ⟨⟨hs.1.1.trans hr.1.le, hr.2.le⟩, hle⟩)
  refine ⟨s, ⟨hs.1.1, hslt⟩, le_antisymm hs.2 ?_, hgt⟩
  have : (𝓝[Ioo s b] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hslt.ne]; exact left_mem_Icc.2 hslt.le
  exact ge_of_tendsto ((hφ s hs.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.1)))
    (eventually_nhdsWithin_of_forall fun r hr ↦ (hgt r hr).le)

private lemma holder_env_mono {r₀ L t₁ t₂ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    (hL : 0 ≤ L) (ht : t₁ ≤ t₂) :
    Real.exp 2 * (r₀ / Real.exp 2) ^ Real.exp (-L * t₁) ≤
      Real.exp 2 * (r₀ / Real.exp 2) ^ Real.exp (-L * t₂) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hr₀_pos (Real.exp_pos 2))
    ((div_le_one (Real.exp_pos 2)).mpr <|
      hr₀_le.trans (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]))
    (Real.exp_le_exp.mpr (by nlinarith))) (Real.exp_pos 2).le

private lemma holder_bound_of_le_one {u : ℝ → ℝ} {a b r₀ L : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hu₁ : ∀ t ∈ Icc a b, u t ≤ 1) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1) (hL : 0 ≤ L)
    (hle : ∀ t ∈ Icc a b, u t ≤ r₀ + L * ∫ s in a..t, logLipModulus (u s)) :
    ∀ t ∈ Icc a b, u t ≤ Real.exp 2 * (r₀ / Real.exp 2) ^ Real.exp (-L * (t - a)) := fun t ht ↦ by
  have hbp : 0 < r₀ / Real.exp 2 := div_pos hr₀_pos (Real.exp_pos 2)
  rcases (hu₀ t ht).eq_or_lt with h0 | hpos
  · exact h0 ▸ mul_nonneg (Real.exp_pos 2).le (Real.rpow_nonneg hbp.le _)
  · have hbih := ODE.bihari_lasalle hu hu₀ continuousOn_const (fun _ _ ↦ hL) hr₀_pos zero_lt_one
      continuousOn_logLipModulus monotoneOn_logLipModulus (fun _ hr ↦ logLipModulus_pos hr)
      (fun s hs ↦ by simpa only [intervalIntegral.integral_const_mul] using hle s hs) ht hpos
    rw [bihariPrimitive_logLipModulus_one hpos (hu₁ t ht),
      bihariPrimitive_logLipModulus_one hr₀_pos hr₀_le,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) L] at hbih
    have hexp := Real.exp_le_exp.mpr
      (show Real.log (2 - Real.log r₀) + (-L * (t - a)) ≤ Real.log (2 - Real.log (u t)) by linarith)
    rw [Real.exp_add, Real.exp_log (by linarith [Real.log_nonpos hr₀_pos.le hr₀_le]),
      Real.exp_log (by linarith [Real.log_nonpos hpos.le (hu₁ t ht)])] at hexp
    simpa only [Real.exp_log hpos, Real.exp_add, ← Real.rpow_def_of_pos hbp] using
      Real.exp_le_exp.mpr (show Real.log (u t) ≤
        2 + Real.log (r₀ / Real.exp 2) * Real.exp (-L * (t - a)) by
          rw [Real.log_div hr₀_pos.ne' (Real.exp_pos 2).ne', Real.log_exp]; linarith)

/-- **Explicit Bihari–LaSalle Hölder bound for `PlanarEuler.logLipModulus`.** -/
theorem holder_bound_of_le_add_integral_logLipModulus {u : ℝ → ℝ} {a b r₀ L : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1) (hL : 0 ≤ L)
    (hle : ∀ t ∈ Icc a b, u t ≤ r₀ + L * ∫ s in a..t, logLipModulus (u s))
    (hsmall : Real.exp 2 * (r₀ / Real.exp 2) ^ Real.exp (-L * (b - a)) < 1) :
    ∀ t ∈ Icc a b, u t ≤ Real.exp 2 * (r₀ / Real.exp 2) ^ Real.exp (-L * (t - a)) := by
  refine holder_bound_of_le_one hu hu₀ (fun t ht ↦ ?_) hr₀_pos hr₀_le hL hle
  by_contra hut₁; push Not at hut₁
  have hua : u a < 1 := by
    have h0 := holder_env_mono hr₀_pos hr₀_le hL (sub_nonneg.mpr (ht.1.trans ht.2))
    rw [mul_zero, Real.exp_zero, Real.rpow_one, mul_div_cancel₀ _ (Real.exp_pos 2).ne'] at h0
    exact (by simpa using hle a (left_mem_Icc.2 (ht.1.trans ht.2)) : u a ≤ r₀).trans_lt
      (h0.trans_lt hsmall)
  obtain ⟨s₀, hs₀, hu_eq, hu_gt⟩ := exists_last_le_of_continuousOn (φ := fun s ↦ -u (a + t - s))
    (C := -1) ((hu.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      show a + t - s ∈ Icc a b from ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩).neg)
    ht.1 (by simpa using hut₁.le) (by simpa using hua)
  let tStar : ℝ := a + t - s₀
  have hsub : Icc a tStar ⊆ Icc a b :=
    Icc_subset_Icc_right (by dsimp [tStar]; linarith [hs₀.1, ht.2])
  have hle_tStar : ∀ s ∈ Icc a tStar, u s ≤ 1 := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hgt; · exact hua.le
    rcases hs.2.eq_or_lt with rfl | hlt; · linarith [hu_eq]
    have h := hu_gt (a + t - s) ⟨by dsimp [tStar] at hlt; linarith, by linarith⟩
    simp only [sub_sub_cancel] at h; linarith
  have hbound := holder_bound_of_le_one (hu.mono hsub) (fun s hs ↦ hu₀ s (hsub hs)) hle_tStar
    hr₀_pos hr₀_le hL (fun s hs ↦ hle s (hsub hs)) tStar
    ⟨by dsimp [tStar]; linarith [hs₀.2], le_rfl⟩
  linarith [holder_env_mono hr₀_pos hr₀_le hL
    (show tStar - a ≤ b - a by dsimp [tStar]; linarith [hs₀.1, ht.2])]

/-- **Uniform smallness modulus for `PlanarEuler.logLipModulus`.** -/
theorem tendsto_zero_of_le_add_integral_logLipModulus {L T ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {a b : ℝ} {u : ℝ → ℝ}, b - a ≤ T → ContinuousOn u (Icc a b) →
      (∀ t ∈ Icc a b, 0 ≤ u t) →
      (∀ t ∈ Icc a b, u t ≤ δ + L * ∫ s in a..t, logLipModulus (u s)) →
      ∀ t ∈ Icc a b, u t < ε := by
  let η : ℝ := min ε 1; have hη : 0 < η := lt_min hε zero_lt_one
  let δ₀ : ℝ := Real.exp 2 * (η / Real.exp 2) ^ Real.exp (L * T); have hδ₀ : 0 < δ₀ := by positivity
  let δ : ℝ := (1 / 2) * min 1 δ₀; have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by have := min_le_left 1 δ₀; dsimp only [δ]; linarith
  have hsmall_η : Real.exp 2 * (δ / Real.exp 2) ^ Real.exp (-L * T) < η := by
    have hlt : δ / Real.exp 2 < (η / Real.exp 2) ^ Real.exp (L * T) :=
      (div_lt_iff₀ (Real.exp_pos 2)).mpr (by
        have := min_le_right 1 δ₀; dsimp only [δ, δ₀] at *; linarith)
    have hr := Real.rpow_lt_rpow (div_nonneg hδ.le (Real.exp_pos 2).le) hlt (Real.exp_pos (-L * T))
    rw [← Real.rpow_mul (div_nonneg hη.le (Real.exp_pos 2).le), ← Real.exp_add,
      show L * T + -L * T = 0 by ring, Real.exp_zero, Real.rpow_one] at hr
    simpa only [mul_div_cancel₀ _ (Real.exp_pos 2).ne'] using
      mul_lt_mul_of_pos_left hr (Real.exp_pos 2)
  refine ⟨δ, hδ, fun {a b u} hba hu hu₀ hle t ht ↦ ?_⟩
  have hsb := (holder_env_mono hδ hδ1 hL hba).trans_lt hsmall_η
  exact ((holder_bound_of_le_add_integral_logLipModulus hu hu₀ hδ hδ1 hL hle
    (hsb.trans_le (min_le_right ε 1)) t ht).trans
    (holder_env_mono hδ hδ1 hL (sub_le_sub_right ht.2 a))).trans_lt
      (hsb.trans_le (min_le_left ε 1))

end LogLipModulus

/-! ### Section 2: Global Osgood Flow on a Closed Ball -/
section OsgoodBallFlow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private noncomputable def dirSign (s t : ℝ) : ℝ := if s ≤ t then 1 else -1

private lemma abs_dirSign (s t : ℝ) : |dirSign s t| = 1 := by unfold dirSign; split_ifs <;> norm_num

private lemma hasDerivAt_dirPath (s t τ : ℝ) :
    HasDerivAt (fun r ↦ s + dirSign s t * r) (dirSign s t) τ :=
  (by simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul (dirSign s t) :
    HasDerivAt (fun r ↦ dirSign s t * r) (dirSign s t) τ).const_add s

private lemma dirPath_mem_Icc {a b s t τ : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hτ : τ ∈ Icc 0 |t - s|) : s + dirSign s t * τ ∈ Icc a b := by
  unfold dirSign; split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hτ
    exact ⟨by linarith [hs.1, hτ.1], by linarith [ht.2, hτ.2]⟩
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp h)), neg_sub] at hτ
    exact ⟨by linarith [ht.1, hτ.2], by linarith [hs.2, hτ.1]⟩

private lemma dirPath_end (s t : ℝ) : s + dirSign s t * |t - s| = t := by
  unfold dirSign; split_ifs with h <;> [rw [abs_of_nonneg (sub_nonneg.mpr h)];
    rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]] <;> ring

private lemma hasDerivWithinAt_primitive_Ici {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) {r : ℝ} (hr : r ∈ Ico a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g r) (Ici r) r :=
  intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.integrableOn_Icc.mono_set
      (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2.le)).intervalIntegrable)
    ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hr)))
    ((hg r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hr))

private lemma continuousOn_const_add_primitive {g : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun r ↦ δ + ∫ s in a..r, g s) (Icc a b) :=
  continuousOn_const.add (uIcc_of_le hab ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg.integrableOn_Icc))

/-- Radial extension of `v : ℝ → E → E` from `closedBall c R` to `E`. -/
noncomputable def ballRadialExt (c : E) (R : ℝ) (v : ℝ → E → E) (t : ℝ) (x : E) : E :=
  v t (TauCeti.centeredRadialRetraction c R x)

/-- Defining equation for `PlanarEuler.ballRadialExt`. -/
theorem ballRadialExt_def (c : E) (R : ℝ) (v : ℝ → E → E) (t : ℝ) (x : E) :
    ballRadialExt c R v t x = v t (TauCeti.centeredRadialRetraction c R x) := rfl

@[simp, grind =] theorem ballRadialExt_of_mem_closedBall {c : E} {R : ℝ} {v : ℝ → E → E} {t : ℝ}
    {x : E} (hx : x ∈ closedBall c R) : ballRadialExt c R v t x = v t x := by
  rw [ballRadialExt_def, TauCeti.centeredRadialRetraction_of_mem_closedBall hx]

/-- Joint continuity of `PlanarEuler.ballRadialExt` on `ℝ × E`. -/
theorem continuous_uncurry_ballRadialExt {c : E} {R : ℝ} {v : ℝ → E → E} (hR : 0 ≤ R)
    (hv : ContinuousOn (uncurry v) (univ ×ˢ closedBall c R)) :
    Continuous (uncurry (ballRadialExt c R v)) :=
  hv.comp_continuous (continuous_fst.prodMk
    ((TauCeti.lipschitzWith_centeredRadialRetraction hR).continuous.comp continuous_snd))
    fun p ↦ ⟨mem_univ _, TauCeti.centeredRadialRetraction_mem_closedBall hR p.2⟩

/-- Spatial log-Lipschitz estimate for `PlanarEuler.ballRadialExt` with factor `2 * L`. -/
theorem ballRadialExt_logLip {c : E} {R L : ℝ} {v : ℝ → E → E} {t : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hv : ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖) (x y : E) :
    ‖ballRadialExt c R v t x - ballRadialExt c R v t y‖ ≤ 2 * L * logLipModulus ‖x - y‖ := by
  have hlip : ‖TauCeti.centeredRadialRetraction c R x - TauCeti.centeredRadialRetraction c R y‖ ≤
      2 * ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      (TauCeti.lipschitzWith_centeredRadialRetraction (x₀ := c) hR).dist_le_mul x y
  have h1 := hv _ (TauCeti.centeredRadialRetraction_mem_closedBall hR x) _
    (TauCeti.centeredRadialRetraction_mem_closedBall hR y)
  have h2 := (monotoneOn_logLipModulus (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))
    hlip).trans (logLipModulus_mul_le one_le_two (norm_nonneg _))
  rw [ballRadialExt_def, ballRadialExt_def]; linarith [mul_le_mul_of_nonneg_left h2 hL]

/-- Outside and on `sphere c R`, `ballRadialExt c R v t x` is orthogonal to `x - c`. -/
theorem inner_ballRadialExt_eq_zero_of_le_norm {c : E} {R : ℝ} {v : ℝ → E → E} {t : ℝ} {x : E}
    (hR : 0 < R) (hv_tan : ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
    (hx : R ≤ ‖x - c‖) : inner ℝ (ballRadialExt c R v t x) (x - c) = 0 := by
  have hxd : R ≤ dist x c := by rwa [dist_eq_norm]
  let y : E := TauCeti.centeredRadialRetraction c R x
  have h0 := hv_tan y (by
    rw [← dist_eq_norm, TauCeti.dist_centeredRadialRetraction hR.le x, min_eq_right hxd])
  rw [show y - c = (R / ‖x - c‖) • (x - c) by
    rw [show y = c + (R / dist x c) • (x - c) from
      TauCeti.centeredRadialRetraction_of_le_dist hxd, add_sub_cancel_left, dist_eq_norm],
    inner_smul_right] at h0
  exact (mul_eq_zero.mp h0).resolve_left (div_pos hR (hR.trans_le hx)).ne'

private lemma mem_closedBall_of_hasDerivAt_ballRadialExt {c : E} {R a b t₀ : ℝ}
    {v : ℝ → E → E} {γ : ℝ → E} (hR : 0 < R)
    (hv_tan : ∀ t : ℝ, ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (ballRadialExt c R v t (γ t)) t)
    (ht₀ : t₀ ∈ Icc a b) (hγ₀ : γ t₀ ∈ closedBall c R) :
    ∀ t ∈ Icc a b, γ t ∈ closedBall c R := fun t ht ↦ by
  let ψ : ℝ → ℝ := fun τ ↦ ‖γ (t₀ + dirSign t₀ t * τ) - c‖ ^ 2
  have hψc : ContinuousOn ψ (Icc 0 |t - t₀|) :=
    ((hγ_cont.sub continuousOn_const).norm.pow 2).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun _ hτ ↦ dirPath_mem_Icc ht₀ ht hτ
  have hsq : ‖γ t - c‖ ^ 2 ≤ R ^ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨sStar, hsStar, hψs, hψgt⟩ := exists_last_le_of_continuousOn (C := R ^ 2) hψc
      (abs_nonneg _)
      (by have h : ‖γ t₀ - c‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hγ₀
          simp only [ψ, mul_zero, add_zero]; nlinarith [norm_nonneg (γ t₀ - c)])
      (by simpa [ψ, dirPath_end] using hgt)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hsStar.2
      (hψc.mono (Icc_subset_Icc_left hsStar.1)) fun τ hτ ↦ by
        have hoo : t₀ + dirSign t₀ t * τ ∈ Ioo a b := by
          unfold dirSign; split_ifs with h
          · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hτ
            exact ⟨by linarith [ht₀.1, hsStar.1, hτ.1], by linarith [ht.2, hτ.2]⟩
          · rw [abs_of_neg (sub_neg.mpr (not_le.mp h)), neg_sub] at hτ
            exact ⟨by linarith [ht.1, hτ.2], by linarith [ht₀.2, hsStar.1, hτ.1]⟩
        have hz := inner_ballRadialExt_eq_zero_of_le_norm (x := γ (t₀ + dirSign t₀ t * τ)) hR
          (hv_tan (t₀ + dirSign t₀ t * τ))
          (by nlinarith [hψgt τ hτ, norm_nonneg (γ (t₀ + dirSign t₀ t * τ) - c)])
        rw [real_inner_comm] at hz
        have hd : HasDerivAt (fun r ↦ ‖γ r - c‖ ^ 2) 0 (t₀ + dirSign t₀ t * τ) := by
          simpa [hz] using ((hγ_deriv _ hoo).sub_const c).norm_sq
        simpa [ψ, Function.comp_def] using hd.comp τ (hasDerivAt_dirPath t₀ t τ)
    have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hsStar.2).ne'
    simp only [ψ, dirPath_end] at h0; linarith
  rw [mem_closedBall, dist_eq_norm]; nlinarith [norm_nonneg (γ t - c)]

/-- Global uniqueness of trajectories of a locally log-Lipschitz vector field on `closedBall`. -/
theorem eq_of_hasDerivAt_closedBall {c : E} {R s : ℝ} {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hγ₁_mem : ∀ t, γ₁ t ∈ closedBall c R) (hγ₁_d : ∀ t, HasDerivAt γ₁ (v t (γ₁ t)) t)
    (hγ₂_mem : ∀ t, γ₂ t ∈ closedBall c R) (hγ₂_d : ∀ t, HasDerivAt γ₂ (v t (γ₂ t)) t)
    (hinit : γ₁ s = γ₂ s) : γ₁ = γ₂ := funext fun t ↦ by
  obtain ⟨L, hL, hLb⟩ := hv_lip (min s t - 1) (max s t + 1)
  exact ODE.solution_unique_of_osgood_Ioo (s := fun _ ↦ closedBall c R) (β := fun _ ↦ L)
    isOsgoodModulus_logLipModulus ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    continuousOn_const (fun _ _ ↦ hL) (fun τ hτ ↦ hLb τ (Ioo_subset_Icc_self hτ))
    (fun τ _ ↦ hγ₁_d τ) (fun τ _ ↦ hγ₁_mem τ) (fun τ _ ↦ hγ₂_d τ) (fun τ _ ↦ hγ₂_mem τ) hinit
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩

/-- Boundary-sphere invariance for trajectories in `closedBall c R`. -/
theorem mem_sphere_of_hasDerivAt_closedBall {c : E} {R s : ℝ} {v : ℝ → E → E} {γ : ℝ → E}
    (hR : 0 < R)
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
    (hγ_mem : ∀ t, γ t ∈ closedBall c R) (hγ_d : ∀ t, HasDerivAt γ (v t (γ t)) t)
    (hs : γ s ∈ sphere c R) : ∀ t, γ t ∈ sphere c R := fun t ↦ by
  obtain ⟨L, hL, hLb⟩ := hv_lip (min s t) (max s t)
  let C : ℝ := max (1 / R) 1; have hC1 : 1 ≤ C := le_max_right _ _
  let K : ℝ := 2 * R * L * C; have hK : 0 ≤ K := by positivity
  let p : ℝ → ℝ := fun τ ↦ s + dirSign s t * τ
  let ψ : ℝ → ℝ := fun τ ↦ R ^ 2 - ‖γ (p τ) - c‖ ^ 2
  have hnl (τ : ℝ) : ‖γ (p τ) - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hγ_mem (p τ)
  have hψ₀ (τ : ℝ) : 0 ≤ ψ τ := by dsimp [ψ]; nlinarith [hnl τ, norm_nonneg (γ (p τ) - c)]
  have hψ_d (τ : ℝ) :
      HasDerivAt ψ (-2 * dirSign s t * inner ℝ (v (p τ) (γ (p τ))) (γ (p τ) - c)) τ :=
    ((((hγ_d (p τ)).scomp τ (hasDerivAt_dirPath s t τ)).sub_const c).norm_sq.const_sub
      (R ^ 2)).congr_deriv (by rw [Function.comp_apply, inner_smul_right, real_inner_comm]; ring)
  have hψ_b : ∀ τ ∈ Icc 0 |t - s|,
      -2 * dirSign s t * inner ℝ (v (p τ) (γ (p τ))) (γ (p τ) - c) ≤
        K * logLipModulus (ψ τ) := fun τ hτ ↦ by
    have hpm := dirPath_mem_Icc ⟨min_le_left s t, le_max_left s t⟩
      ⟨min_le_right s t, le_max_right s t⟩ hτ
    refine (le_abs_self _).trans ?_
    by_cases h0 : γ (p τ) = c
    · simp only [h0, sub_self, inner_zero_right, mul_zero, abs_zero]
      exact mul_nonneg hK (logLipModulus_nonneg _)
    · let u : E := γ (p τ) - c; have hnp : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      let z : E := c + (R / ‖u‖) • u
      have hzn : ‖z - c‖ = R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hnp),
          div_mul_cancel₀ _ hnp.ne']
      have htz : inner ℝ (v (p τ) z) u = 0 := by
        have h := hv_tan (p τ) z hzn; rw [add_sub_cancel_left, inner_smul_right] at h
        exact (mul_eq_zero.mp h).resolve_left (div_pos hR hnp).ne'
      have hdl : ‖γ (p τ) - z‖ ≤ C * ψ τ := by
        rw [show γ (p τ) - z = (1 - R / ‖u‖) • u by simp only [z, u, sub_smul, one_smul]; abel,
          norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_div hnp).mpr (hnl τ))), neg_sub, sub_mul,
          div_mul_cancel₀ _ hnp.ne', one_mul]
        refine (show R - ‖u‖ ≤ (1 / R) * ψ τ by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hR]
          nlinarith [show (R - ‖u‖) * (R + ‖u‖) = ψ τ by dsimp [ψ, u]; ring, hnp, hnl τ]).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hψ₀ τ))
      have hlog := (monotoneOn_logLipModulus (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hC1) (hψ₀ τ)) hdl).trans (logLipModulus_mul_le hC1 (hψ₀ τ))
      have hlip := hLb (p τ) hpm _ (hγ_mem (p τ)) z (by rw [mem_closedBall, dist_eq_norm, hzn])
      rw [show inner ℝ (v (p τ) (γ (p τ))) u = inner ℝ (v (p τ) (γ (p τ)) - v (p τ) z) u by
            rw [inner_sub_left, htz, sub_zero],
        abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_dirSign, mul_one]
      have h2 := (mul_le_mul hlip (hnl τ) (norm_nonneg _)
        (mul_nonneg hL (logLipModulus_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hL) hR.le)
      linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v (p τ) (γ (p τ)) - v (p τ) z) u)
        zero_le_two, show 2 * (L * (C * logLipModulus (ψ τ)) * R) = K * logLipModulus (ψ τ) by
          dsimp [K]; ring]
  have hψc : ContinuousOn ψ (Icc 0 |t - s|) := fun τ _ ↦ (hψ_d τ).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun τ ↦ K * logLipModulus (ψ τ)) (Icc 0 |t - s|) :=
    continuousOn_const.mul (continuousOn_logLipModulus.comp hψc fun τ _ ↦ hψ₀ τ)
  have hz := ODE.eq_zero_of_le_integral_mul_osgood isOsgoodModulus_logLipModulus hψc
    (fun τ _ ↦ hψ₀ τ) continuousOn_const (fun _ _ ↦ hK) (fun r hr ↦ by
      simpa only [zero_add] using image_le_of_deriv_right_le_deriv_boundary hψc
        (fun τ _ ↦ (hψ_d τ).hasDerivWithinAt)
        (by simp [ψ, p, show ‖γ s - c‖ = R by simpa only [mem_sphere, dist_eq_norm] using hs])
        (continuousOn_const_add_primitive (abs_nonneg _) hgc)
        (fun τ hτ ↦ (hasDerivWithinAt_primitive_Ici hgc hτ).const_add 0)
        (fun τ hτ ↦ hψ_b τ (Ico_subset_Icc_self hτ)) hr) |t - s| ⟨abs_nonneg _, le_rfl⟩
  rw [mem_sphere, dist_eq_norm]; simp only [ψ, p, dirPath_end] at hz
  nlinarith [norm_nonneg (γ t - c)]

private lemma trajectory_diff_integral_dir {c : E} {R a b s t L η : ℝ}
    {v₁ v₂ : ℝ → E → E} {γ₁ γ₂ : ℝ → E} (hη : 0 ≤ η) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hv₂_lip : ∀ τ ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖v₂ τ x - v₂ τ y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_diff : ∀ τ ∈ Icc a b, ∀ x ∈ closedBall c R, ‖v₁ τ x - v₂ τ x‖ ≤ η)
    (hγ₁_m : ∀ τ ∈ Icc a b, γ₁ τ ∈ closedBall c R)
    (hγ₁_d : ∀ τ ∈ Icc a b, HasDerivAt γ₁ (v₁ τ (γ₁ τ)) τ)
    (hγ₂_m : ∀ τ ∈ Icc a b, γ₂ τ ∈ closedBall c R)
    (hγ₂_d : ∀ τ ∈ Icc a b, HasDerivAt γ₂ (v₂ τ (γ₂ τ)) τ) :
    ContinuousOn (fun τ ↦ ‖γ₁ (s + dirSign s t * τ) - γ₂ (s + dirSign s t * τ)‖) (Icc 0 |t - s|) ∧
    ∀ r ∈ Icc 0 |t - s|, ‖γ₁ (s + dirSign s t * r) - γ₂ (s + dirSign s t * r)‖ ≤
      ‖γ₁ s - γ₂ s‖ + η * |t - s| +
        L * ∫ τ in (0 : ℝ)..r,
          logLipModulus ‖γ₁ (s + dirSign s t * τ) - γ₂ (s + dirSign s t * τ)‖ := by
  let p : ℝ → ℝ := fun τ ↦ s + dirSign s t * τ
  have hwd : ∀ τ ∈ Icc 0 |t - s|, HasDerivAt (fun r ↦ γ₁ (p r) - γ₂ (p r))
      (dirSign s t • (v₁ (p τ) (γ₁ (p τ)) - v₂ (p τ) (γ₂ (p τ)))) τ := fun τ hτ ↦ by
    have hm := dirPath_mem_Icc hs ht hτ
    simpa [Function.comp_def, smul_sub] using
      ((hγ₁_d (p τ) hm).sub (hγ₂_d (p τ) hm)).scomp τ (hasDerivAt_dirPath s t τ)
  have hwc : ContinuousOn (fun τ ↦ γ₁ (p τ) - γ₂ (p τ)) (Icc 0 |t - s|) :=
    fun τ hτ ↦ (hwd τ hτ).continuousAt.continuousWithinAt
  refine ⟨hwc.norm, fun r hr ↦ ?_⟩
  have hlc : ContinuousOn (fun τ ↦ logLipModulus ‖γ₁ (p τ) - γ₂ (p τ)‖) (Icc 0 |t - s|) :=
    continuousOn_logLipModulus.comp hwc.norm fun _ _ ↦ norm_nonneg _
  have hgc : ContinuousOn (fun τ ↦ η + L * logLipModulus ‖γ₁ (p τ) - γ₂ (p τ)‖) (Icc 0 |t - s|) :=
    continuousOn_const.add (continuousOn_const.mul hlc)
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hwc
    (fun τ hτ ↦ (hwd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) (by simp [p])
    (continuousOn_const_add_primitive (abs_nonneg _) hgc)
    (fun τ hτ ↦ (hasDerivWithinAt_primitive_Ici hgc hτ).const_add ‖γ₁ s - γ₂ s‖) (fun τ hτ ↦ by
      have hm := dirPath_mem_Icc hs ht (Ico_subset_Icc_self hτ)
      rw [norm_smul, Real.norm_eq_abs, abs_dirSign, one_mul,
        show v₁ (p τ) (γ₁ (p τ)) - v₂ (p τ) (γ₂ (p τ)) =
          (v₁ (p τ) (γ₁ (p τ)) - v₂ (p τ) (γ₁ (p τ))) +
            (v₂ (p τ) (γ₁ (p τ)) - v₂ (p τ) (γ₂ (p τ))) by abel]
      exact (norm_add_le _ _).trans (add_le_add (hv_diff (p τ) hm _ (hγ₁_m (p τ) hm))
        (hv₂_lip (p τ) hm _ (hγ₁_m (p τ) hm) _ (hγ₂_m (p τ) hm)))) hr
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((hlc.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable).const_mul L),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul] at h1
  nlinarith [hr.2]

/-- **Uniform stability of Osgood flows on `closedBall c R`.** -/
theorem tendstoUniformlyOn_osgoodBallFlow {c : E} {R a b L : ℝ}
    {v : ℝ → E → E} {v_n : ℕ → ℝ → E → E} {Φ : ℝ → ℝ → E → E} {Φ_n : ℕ → ℝ → ℝ → E → E}
    (hab : a ≤ b) (hL : 0 ≤ L)
    (hv_lip : ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
      ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hΦ_id : ∀ s ∈ Icc a b, ∀ x ∈ closedBall c R, Φ s s x = x)
    (hΦ_mem : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R, Φ s t x ∈ closedBall c R)
    (hΦ_d : ∀ s ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ t ∈ Icc a b,
      HasDerivAt (fun τ ↦ Φ s τ x) (v t (Φ s t x)) t)
    (hΦn_id : ∀ n, ∀ s ∈ Icc a b, ∀ x ∈ closedBall c R, Φ_n n s s x = x)
    (hΦn_mem : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R,
      Φ_n n s t x ∈ closedBall c R)
    (hΦn_d : ∀ n, ∀ s ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ t ∈ Icc a b,
      HasDerivAt (fun τ ↦ Φ_n n s τ x) (v_n n t (Φ_n n s t x)) t)
    (hconv : TendstoUniformlyOn (fun n (p : ℝ × E) ↦ v_n n p.1 p.2) (uncurry v) atTop
      (Icc a b ×ˢ closedBall c R)) :
    TendstoUniformlyOn (fun n (p : (ℝ × ℝ) × E) ↦ Φ_n n p.1.1 p.1.2 p.2)
      (fun p : (ℝ × ℝ) × E ↦ Φ p.1.1 p.1.2 p.2) atTop
      ((Icc a b ×ˢ Icc a b) ×ˢ closedBall c R) := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := tendsto_zero_of_le_add_integral_logLipModulus (T := b - a) hL hε
  let η : ℝ := δ / (b - a + 1); have hη : 0 < η := div_pos hδ_pos (by linarith)
  have hη_mul : η * (b - a) ≤ δ := by
    dsimp [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  filter_upwards [hconv η hη] with n hn
  rintro ⟨⟨s, t⟩, x⟩ ⟨⟨hs, ht⟩, hx⟩; rw [dist_comm, dist_eq_norm]
  have ⟨huc, hineq⟩ := trajectory_diff_integral_dir hη.le hs ht hv_lip
    (fun τ hτ z hz ↦ by
      have h := hn (τ, z) ⟨hτ, hz⟩; rw [dist_comm, dist_eq_norm] at h; exact h.le)
    (fun τ hτ ↦ hΦn_mem n s hs τ hτ x hx) (hΦn_d n s hs x hx)
    (fun τ hτ ↦ hΦ_mem s hs τ hτ x hx) (hΦ_d s hs x hx)
  rw [hΦn_id n s hs x hx, hΦ_id s hs x hx, sub_self, norm_zero, zero_add] at hineq
  have hts : |t - s| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
  simpa only [dirPath_end] using hδ_spec (by linarith) huc (fun _ _ ↦ norm_nonneg _)
    (fun r hr ↦ (hineq r hr).trans (by nlinarith [hη.le])) |t - s| ⟨abs_nonneg _, le_rfl⟩

section ProperFlow
variable [ProperSpace E] {c : E} {R : ℝ} (hR : 0 < R) {v : ℝ → E → E}
  (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall c R))
  (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
    ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
  (hv_tan : ∀ t : ℝ, ∀ y : E, ‖y - c‖ = R → inner ℝ (v t y) (y - c) = 0)
include hR hv_cont hv_lip hv_tan

/-- Existence and uniqueness of a global trajectory in `closedBall c R` starting at `(s, x)`. -/
theorem exists_unique_osgoodBallTrajectory (s : ℝ) {x : E} (hx : x ∈ closedBall c R) :
    ∃! γ : ℝ → E, γ s = x ∧ (∀ t, γ t ∈ closedBall c R) ∧
      (∀ t, HasDerivAt γ (v t (γ t)) t) := by
  let rad : ℕ → ℝ := fun n ↦ |s| + n + 2
  have hs_mem (n : ℕ) : s ∈ Ioo (-rad n) (rad n) :=
    abs_lt.mp (by dsimp [rad]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hex_n : ∀ n : ℕ, ∃ α : ℝ → E, α s = x ∧ (∀ t ∈ Icc (-rad n) (rad n), α t ∈ closedBall c R) ∧
      (∀ t ∈ Ioo (-rad n) (rad n), HasDerivAt α (v t (α t)) t) := fun n ↦ by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall c R)).exists_bound_of_continuousOn
      (hv_cont.mono (prod_subset_prod_left (subset_univ _)))
    let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right _ _
    have hrad : 0 < rad n := by dsimp [rad]; linarith [abs_nonneg s, Nat.cast_nonneg (α := ℝ) n]
    have hmul : M * max (rad n - s) (s - (-rad n)) ≤ M * (2 * rad n) + 1 := by
      have hmax : max (rad n - s) (s - (-rad n)) ≤ 2 * rad n :=
        max_le (by linarith [(hs_mem n).1]) (by linarith [(hs_mem n).2])
      linarith [mul_le_mul_of_nonneg_left hmax hM]
    obtain ⟨α, hα_c, hα_s, -, hα_d⟩ := ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn
      (Ioo_subset_Icc_self (hs_mem n)) (by positivity) hM hmul
      (continuous_uncurry_ballRadialExt hR.le hv_cont).continuousOn
      (fun t ht y _ ↦ (hM₀ (t, TauCeti.centeredRadialRetraction c R y)
        ⟨ht, TauCeti.centeredRadialRetraction_mem_closedBall hR.le y⟩).trans (le_max_left _ _))
    have hα_b := mem_closedBall_of_hasDerivAt_ballRadialExt hR hv_tan hα_c.continuousOn hα_d
      (Ioo_subset_Icc_self (hs_mem n)) (hα_s ▸ hx)
    exact ⟨α, hα_s, hα_b, fun t ht ↦ by
      simpa only [ballRadialExt_of_mem_closedBall (hα_b t (Ioo_subset_Icc_self ht))]
        using hα_d t ht⟩
  choose α hα_s hα_ball hα_d using hex_n
  have hα_agree (m n : ℕ) :
      EqOn (α m) (α n) (Ioo (-min (rad m) (rad n)) (min (rad m) (rad n))) := by
    let r := min (rad m) (rad n); obtain ⟨L, hL, hLb⟩ := hv_lip (-r) r
    have hsm :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left (rad m) (rad n))) (min_le_left (rad m) (rad n))
    have hsn :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right (rad m) (rad n))) (min_le_right (rad m) (rad n))
    exact ODE.solution_unique_of_osgood_Ioo (s := fun _ ↦ closedBall c R) (β := fun _ ↦ L)
      isOsgoodModulus_logLipModulus
      (abs_lt.mp (lt_min (abs_lt.mpr (hs_mem m)) (abs_lt.mpr (hs_mem n))))
      continuousOn_const (fun _ _ ↦ hL) (fun τ hτ ↦ hLb τ (Ioo_subset_Icc_self hτ))
      (fun τ hτ ↦ hα_d m τ (hsm hτ)) (fun τ hτ ↦ hα_ball m τ (Ioo_subset_Icc_self (hsm hτ)))
      (fun τ hτ ↦ hα_d n τ (hsn hτ)) (fun τ hτ ↦ hα_ball n τ (Ioo_subset_Icc_self (hsn hτ)))
      (by rw [hα_s m, hα_s n])
  let γ : ℝ → E := fun t ↦ α ⌈|t|⌉₊ t
  have hlt (n : ℕ) (r : ℝ) (hr : |r| ≤ n) : |r| < rad n := by dsimp [rad]; linarith [abs_nonneg s]
  have hγ_ev (t₀ : ℝ) : γ =ᶠ[𝓝 t₀] α (⌈|t₀|⌉₊ + 1) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with τ hτ
    have hτN : |τ| ≤ ((⌈|t₀|⌉₊ + 1 : ℕ) : ℝ) := by
      have : |τ| ≤ |t₀| + 1 := abs_le.mpr
        ⟨by linarith [hτ.1, neg_abs_le t₀], by linarith [hτ.2, le_abs_self t₀]⟩
      push_cast; linarith [Nat.le_ceil |t₀|]
    exact hα_agree ⌈|τ|⌉₊ _ (abs_lt.mp (lt_min (hlt _ τ (Nat.le_ceil _)) (hlt _ τ hτN)))
  have hγ_m (t : ℝ) : γ t ∈ closedBall c R :=
    hα_ball ⌈|t|⌉₊ t (Ioo_subset_Icc_self (abs_lt.mp (hlt _ t (Nat.le_ceil _))))
  have hγ_d (t : ℝ) : HasDerivAt γ (v t (γ t)) t := by
    have htN : |t| ≤ ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil |t|]
    rw [(hγ_ev t).self_of_nhds]
    exact (hα_d _ t (abs_lt.mp (hlt _ t htN))).congr_of_eventuallyEq (hγ_ev t)
  exact ⟨γ, ⟨hα_s ⌈|s|⌉₊, hγ_m, hγ_d⟩, fun γ' ⟨hγ'_s, hγ'_m, hγ'_d⟩ ↦
    eq_of_hasDerivAt_closedBall hv_lip hγ'_m hγ'_d hγ_m hγ_d (hγ'_s.trans (hα_s ⌈|s|⌉₊).symm)⟩

/-- Canonical global Osgood flow on `closedBall c R` (identity outside `closedBall c R`). -/
noncomputable def osgoodBallFlow (s t : ℝ) (x : E) : E := by
  classical exact if hx : x ∈ closedBall c R then
    (exists_unique_osgoodBallTrajectory hR hv_cont hv_lip hv_tan s hx).choose t else x

@[simp, grind =] theorem osgoodBallFlow_self (s : ℝ) (x : E) :
    osgoodBallFlow hR hv_cont hv_lip hv_tan s s x = x := by
  unfold osgoodBallFlow; split_ifs with hx
  · exact (exists_unique_osgoodBallTrajectory hR hv_cont hv_lip hv_tan s hx).choose_spec.1.1
  · rfl

/-- Closed-ball invariance of `osgoodBallFlow`. -/
theorem osgoodBallFlow_mem_closedBall (s t : ℝ) {x : E} (hx : x ∈ closedBall c R) :
    osgoodBallFlow hR hv_cont hv_lip hv_tan s t x ∈ closedBall c R := by
  simpa only [osgoodBallFlow, hx, ↓reduceDIte] using
    (exists_unique_osgoodBallTrajectory hR hv_cont hv_lip hv_tan s hx).choose_spec.1.2.1 t

/-- Differential equation satisfied by `osgoodBallFlow` for every `x ∈ closedBall c R`. -/
theorem osgoodBallFlow_hasDerivAt (s t : ℝ) {x : E} (hx : x ∈ closedBall c R) :
    HasDerivAt (fun τ ↦ osgoodBallFlow hR hv_cont hv_lip hv_tan s τ x)
      (v t (osgoodBallFlow hR hv_cont hv_lip hv_tan s t x)) t := by
  simpa only [osgoodBallFlow, hx, ↓reduceDIte] using
    (exists_unique_osgoodBallTrajectory hR hv_cont hv_lip hv_tan s hx).choose_spec.1.2.2 t

/-- Uniqueness characterization of `osgoodBallFlow` among trajectories in `closedBall c R`. -/
theorem osgoodBallFlow_eq_of_hasDerivAt {s : ℝ} {x : E} {γ : ℝ → E} (hx : x ∈ closedBall c R)
    (hγ_s : γ s = x) (hγ_m : ∀ t, γ t ∈ closedBall c R) (hγ_d : ∀ t, HasDerivAt γ (v t (γ t)) t) :
    ∀ t, γ t = osgoodBallFlow hR hv_cont hv_lip hv_tan s t x := fun t ↦
  congrFun (eq_of_hasDerivAt_closedBall hv_lip hγ_m hγ_d
    (fun τ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hx)
    (fun τ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s τ hx)
    (by rw [hγ_s, osgoodBallFlow_self])) t

/-- Semigroup law for `osgoodBallFlow` on `closedBall c R`. -/
theorem osgoodBallFlow_comp (t₁ t₂ t₃ : ℝ) {x : E} (hx : x ∈ closedBall c R) :
    osgoodBallFlow hR hv_cont hv_lip hv_tan t₂ t₃
      (osgoodBallFlow hR hv_cont hv_lip hv_tan t₁ t₂ x) =
      osgoodBallFlow hR hv_cont hv_lip hv_tan t₁ t₃ x :=
  (osgoodBallFlow_eq_of_hasDerivAt hR hv_cont hv_lip hv_tan
    (osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan t₁ t₂ hx) rfl
    (fun τ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan t₁ τ hx)
    (fun τ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan t₁ τ hx) t₃).symm

/-- Boundary-sphere invariance of `osgoodBallFlow`. -/
theorem osgoodBallFlow_mem_sphere (s t : ℝ) {x : E} (hx : x ∈ sphere c R) :
    osgoodBallFlow hR hv_cont hv_lip hv_tan s t x ∈ sphere c R :=
  mem_sphere_of_hasDerivAt_closedBall hR hv_lip hv_tan
    (fun τ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ
      (sphere_subset_closedBall hx))
    (fun τ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s τ (sphere_subset_closedBall hx))
    (by rwa [osgoodBallFlow_self]) t

/-- Open-ball invariance of `osgoodBallFlow`. -/
theorem osgoodBallFlow_mem_ball (s t : ℝ) {x : E} (hx : x ∈ ball c R) :
    osgoodBallFlow hR hv_cont hv_lip hv_tan s t x ∈ ball c R := by
  refine lt_of_le_of_ne (mem_closedBall.mp
    (osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s t (ball_subset_closedBall hx)))
    fun heq ↦ (mem_ball.mp hx).ne ?_
  have hb := osgoodBallFlow_mem_sphere hR hv_cont hv_lip hv_tan t s (mem_sphere.mpr heq)
  rwa [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s t s (ball_subset_closedBall hx),
    osgoodBallFlow_self, mem_sphere] at hb

/-- Explicit spatial Hölder modulus for `osgoodBallFlow`. -/
theorem norm_osgoodBallFlow_sub_le {a b s t L : ℝ} {x y : E} (hL : 0 ≤ L) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    (hv_lip_ab : ∀ τ ∈ Icc a b, ∀ p ∈ closedBall c R, ∀ q ∈ closedBall c R,
      ‖v τ p - v τ q‖ ≤ L * logLipModulus ‖p - q‖)
    (hxy_pos : 0 < ‖x - y‖) (hxy_le : ‖x - y‖ ≤ 1)
    (hsmall : Real.exp 2 * (‖x - y‖ / Real.exp 2) ^ Real.exp (-L * |t - s|) < 1) :
    ‖osgoodBallFlow hR hv_cont hv_lip hv_tan s t x -
      osgoodBallFlow hR hv_cont hv_lip hv_tan s t y‖ ≤
        Real.exp 2 * (‖x - y‖ / Real.exp 2) ^ Real.exp (-L * |t - s|) := by
  have ⟨huc, hineq⟩ := trajectory_diff_integral_dir le_rfl hs ht hv_lip_ab (fun _ _ _ _ ↦ by simp)
    (fun τ _ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hx)
    (fun τ _ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s τ hx)
    (fun τ _ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hy)
    (fun τ _ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s τ hy)
  simp only [zero_mul, add_zero, osgoodBallFlow_self] at hineq
  simpa only [dirPath_end, sub_zero] using
    holder_bound_of_le_add_integral_logLipModulus huc (fun _ _ ↦ norm_nonneg _) hxy_pos hxy_le hL
      hineq (by simpa only [sub_zero] using hsmall) |t - s| ⟨abs_nonneg _, le_rfl⟩

/-- **Joint continuity** of `osgoodBallFlow` in `(s, t, x)` on `(ℝ × ℝ) × closedBall c R`. -/
theorem continuousOn_osgoodBallFlow :
    ContinuousOn (fun p : (ℝ × ℝ) × E ↦ osgoodBallFlow hR hv_cont hv_lip hv_tan p.1.1 p.1.2 p.2)
      ((univ ×ˢ univ) ×ˢ closedBall c R) := by
  let Φ := osgoodBallFlow hR hv_cont hv_lip hv_tan
  rw [Metric.continuousOn_iff]; rintro ⟨⟨s₀, t₀⟩, x₀⟩ ⟨-, hx₀⟩ ε hε
  let a : ℝ := min s₀ t₀ - 1; let b : ℝ := max s₀ t₀ + 1
  have hs₀ : s₀ ∈ Icc a b := ⟨by linarith [min_le_left s₀ t₀], by linarith [le_max_left s₀ t₀]⟩
  have ht₀ : t₀ ∈ Icc a b := ⟨by linarith [min_le_right s₀ t₀], by linarith [le_max_right s₀ t₀]⟩
  obtain ⟨L, hL, hL_ab⟩ := hv_lip a b
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall c R)).exists_bound_of_continuousOn
    (hv_cont.mono (prod_subset_prod_left (subset_univ _)))
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    tendsto_zero_of_le_add_integral_logLipModulus (T := b - a) hL (half_pos hε)
  have htlip : ∀ s ∈ Icc a b, ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, ∀ z ∈ closedBall c R,
      ‖Φ s r₁ z - Φ s r₂ z‖ ≤ M * |r₁ - r₂| := fun s _ r₁ hr₁ r₂ hr₂ z hz ↦ by
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s τ hz).hasDerivWithinAt)
      (fun τ hτ ↦ (hM₀ (τ, Φ s τ z) ⟨hτ,
        osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s τ hz⟩).trans (le_max_left _ _))
      hr₂ hr₁
  let δ : ℝ := min 1 (min ε δ₁ / (2 * (M + 1))); refine ⟨δ, by positivity, ?_⟩
  rintro ⟨⟨s, t⟩, x⟩ ⟨-, hx⟩ hdist; rw [Prod.dist_eq, Prod.dist_eq] at hdist
  have hs_d : |s - s₀| < δ := by
    simpa only [Real.dist_eq] using ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hdist
  have ht_d : |t - t₀| < δ := by
    simpa only [Real.dist_eq] using ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hdist
  have hx_d : ‖x - x₀‖ < δ := by simpa only [dist_eq_norm] using (le_max_right _ _).trans_lt hdist
  have hs_m : s ∈ Icc a b :=
    ⟨by linarith [(abs_lt.mp (hs_d.trans_le (min_le_left _ _))).1, min_le_left s₀ t₀],
     by linarith [(abs_lt.mp (hs_d.trans_le (min_le_left _ _))).2, le_max_left s₀ t₀]⟩
  have ht_m : t ∈ Icc a b :=
    ⟨by linarith [(abs_lt.mp (ht_d.trans_le (min_le_left _ _))).1, min_le_right s₀ t₀],
     by linarith [(abs_lt.mp (ht_d.trans_le (min_le_left _ _))).2, le_max_right s₀ t₀]⟩
  have hδM : (M + 1) * δ ≤ min ε δ₁ / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (min ε δ₁ / (2 * (M + 1))))
      (by linarith : 0 ≤ M + 1)
    rwa [show (M + 1) * (min ε δ₁ / (2 * (M + 1))) = min ε δ₁ / 2 by
      field_simp [(by linarith : M + 1 ≠ 0)]] at h
  have h1 : ‖Φ s t x - Φ s t₀ x‖ < ε / 2 := by
    have := htlip s hs_m t ht_m t₀ ht₀ x hx; nlinarith [min_le_left ε δ₁, abs_nonneg (t - t₀)]
  have hshift : ‖Φ s s₀ x - x₀‖ ≤ δ₁ := by
    have hle := htlip s hs_m s₀ hs₀ s hs_m x hx; rw [abs_sub_comm] at hle
    have htri := norm_sub_le_norm_sub_add_norm_sub (Φ s s₀ x) (Φ s s x) x₀
    rw [show Φ s s x = x from osgoodBallFlow_self hR hv_cont hv_lip hv_tan s x] at htri hle
    nlinarith [min_le_right ε δ₁, abs_nonneg (s - s₀)]
  have h2 : ‖Φ s t₀ x - Φ s₀ t₀ x₀‖ < ε / 2 := by
    rw [show Φ s t₀ x = Φ s₀ t₀ (Φ s s₀ x) from
      (osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s s₀ t₀ hx).symm]
    have hss := osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s s₀ hx
    have ⟨huc, hineq⟩ := trajectory_diff_integral_dir le_rfl hs₀ ht₀ hL_ab (fun _ _ _ _ ↦ by simp)
      (fun τ _ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s₀ τ hss)
      (fun τ _ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s₀ τ hss)
      (fun τ _ ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s₀ τ hx₀)
      (fun τ _ ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s₀ τ hx₀)
    simpa only [dirPath_end] using hδ₁_spec (by
        rw [sub_zero]
        exact abs_sub_le_iff.mpr ⟨by linarith [ht₀.2, hs₀.1], by linarith [hs₀.2, ht₀.1]⟩)
      huc (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ (hineq r hr).trans (by
        simp only [osgoodBallFlow_self, zero_mul, add_zero]; linarith))
      |t₀ - s₀| ⟨abs_nonneg _, le_rfl⟩
  rw [dist_eq_norm]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add h1 h2)).trans_eq
    (add_halves ε)

/-- Time-slice homeomorphism `closedBall c R ≃ₜ closedBall c R` induced by `osgoodBallFlow`. -/
noncomputable def osgoodBallFlowHomeomorph (s t : ℝ) : closedBall c R ≃ₜ closedBall c R where
  toFun x := ⟨osgoodBallFlow hR hv_cont hv_lip hv_tan s t x.1,
    osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s t x.2⟩
  invFun x := ⟨osgoodBallFlow hR hv_cont hv_lip hv_tan t s x.1,
    osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan t s x.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan s t s x.2, osgoodBallFlow_self]
  right_inv x := Subtype.ext <| by
    dsimp only; rw [osgoodBallFlow_comp hR hv_cont hv_lip hv_tan t s t x.2, osgoodBallFlow_self]
  continuous_toFun := ((continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp_continuous
    ((continuous_const (y := (s, t))).prodMk continuous_subtype_val)
    fun x ↦ ⟨⟨mem_univ _, mem_univ _⟩, x.2⟩).subtype_mk _
  continuous_invFun := ((continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan).comp_continuous
    ((continuous_const (y := (t, s))).prodMk continuous_subtype_val)
    fun x ↦ ⟨⟨mem_univ _, mem_univ _⟩, x.2⟩).subtype_mk _

@[simp, grind =] theorem osgoodBallFlowHomeomorph_apply (s t : ℝ) (x : closedBall c R) :
    (osgoodBallFlowHomeomorph hR hv_cont hv_lip hv_tan s t x : E) =
      osgoodBallFlow hR hv_cont hv_lip hv_tan s t x.1 := rfl

@[simp, grind =] theorem osgoodBallFlowHomeomorph_symm_apply (s t : ℝ) (x : closedBall c R) :
    ((osgoodBallFlowHomeomorph hR hv_cont hv_lip hv_tan s t).symm x : E) =
      osgoodBallFlow hR hv_cont hv_lip hv_tan t s x.1 := rfl

/-- **Existence and uniqueness of the global Osgood flow on `closedBall c R`.** -/
theorem exists_unique_osgoodBallFlow :
    ∃ Φ : ℝ → ℝ → E → E, (∀ s x, Φ s s x = x) ∧
      (∀ s t, ∀ x ∈ closedBall c R, Φ s t x ∈ closedBall c R) ∧
      (∀ s t, ∀ x ∈ ball c R, Φ s t x ∈ ball c R) ∧
      (∀ s t, ∀ x ∈ sphere c R, Φ s t x ∈ sphere c R) ∧
      (∀ s, ∀ x ∈ closedBall c R, ∀ t, HasDerivAt (fun τ ↦ Φ s τ x) (v t (Φ s t x)) t) ∧
      (∀ t₁ t₂ t₃, ∀ x ∈ closedBall c R, Φ t₂ t₃ (Φ t₁ t₂ x) = Φ t₁ t₃ x) ∧
      ContinuousOn (fun p : (ℝ × ℝ) × E ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ univ) ×ˢ closedBall c R) ∧
      (∀ (s : ℝ) (x : E) (γ : ℝ → E), x ∈ closedBall c R → γ s = x →
        (∀ t, γ t ∈ closedBall c R) → (∀ t, HasDerivAt γ (v t (γ t)) t) →
        ∀ t, γ t = Φ s t x) :=
  ⟨osgoodBallFlow hR hv_cont hv_lip hv_tan, osgoodBallFlow_self hR hv_cont hv_lip hv_tan,
    fun s t _ hx ↦ osgoodBallFlow_mem_closedBall hR hv_cont hv_lip hv_tan s t hx,
    fun s t _ hx ↦ osgoodBallFlow_mem_ball hR hv_cont hv_lip hv_tan s t hx,
    fun s t _ hx ↦ osgoodBallFlow_mem_sphere hR hv_cont hv_lip hv_tan s t hx,
    fun s _ hx t ↦ osgoodBallFlow_hasDerivAt hR hv_cont hv_lip hv_tan s t hx,
    fun t₁ t₂ t₃ _ hx ↦ osgoodBallFlow_comp hR hv_cont hv_lip hv_tan t₁ t₂ t₃ hx,
    continuousOn_osgoodBallFlow hR hv_cont hv_lip hv_tan,
    fun _ _ _ hx hγs hγm hγd ↦
      osgoodBallFlow_eq_of_hasDerivAt hR hv_cont hv_lip hv_tan hx hγs hγm hγd⟩

end ProperFlow
end OsgoodBallFlow

/-! ### Section 3: 1D ODE Comparison, Exact Affine Grönwall, and Super-Exponential Barriers -/
section BarrierODEs
private lemma le_gronwall_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b K ε : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ K * f t + ε) :
    ∀ t ∈ Icc a b, f t ≤ gronwallBound (f a) K ε (t - a) :=
  le_gronwallBound_of_liminf_deriv_right_le hf (fun t ht _ hr ↦ by
    simpa only [slope_def_field, div_eq_inv_mul] using (hf' t ht).liminf_right_slope_le hr)
    le_rfl hle

/-- **Exact affine differential Grönwall inequality.** -/
theorem le_affine_gronwall {f f' : ℝ → ℝ} {a b c C : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ c * f t + C) :
    ∀ t ∈ Icc a b, f t ≤ (f a + C / c) * Real.exp (c * (t - a)) - C / c := fun t ht ↦ by
  have h := le_gronwall_of_hasDerivWithinAt hf hf' hle t ht
  rw [gronwallBound_of_K_ne_0 hc.ne'] at h; linarith

/-- **Unified 1D log-Lipschitz ODE comparison principle on `[a, b]`.** -/
theorem le_of_deriv_le_of_le_deriv_of_logLip {g : ℝ → ℝ → ℝ} {x x' y y' : ℝ → ℝ} {a b L : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ t ∈ Ico a b, ∀ u v : ℝ, |g t u - g t v| ≤ L * logLipModulus |u - v|)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (x' t) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hx_le : ∀ t ∈ Ico a b, x' t ≤ g t (x t)) (hy_ge : ∀ t ∈ Ico a b, g t (y t) ≤ y' t)
    (ha : x a ≤ y a) : ∀ t ∈ Icc a b, x t ≤ y t := by
  let d : ℝ → ℝ := fun t ↦ x t - y t; let φ : ℝ → ℝ := fun t ↦ max (d t) 0
  have hφ_c : ContinuousOn φ (Icc a b) :=
    continuous_max.comp_continuousOn ((hx.sub hy).prodMk continuousOn_const)
  have hgc : ContinuousOn (fun s ↦ L * logLipModulus (φ s)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_logLipModulus.comp hφ_c fun _ _ ↦ le_max_right _ _)
  have hint_le : ∀ t ∈ Icc a b, φ t ≤ ∫ s in a..t, L * logLipModulus (φ s) := fun t₁ ht₁ ↦ by
    let B : ℝ → ℝ := fun r ↦ ∫ s in a..r, L * logLipModulus (φ s)
    have hB0 (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ B r :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ mul_nonneg hL (logLipModulus_nonneg _)
    rcases le_or_gt (d t₁) 0 with hdt₁ | hdt₁
    · rw [show φ t₁ = 0 from max_eq_right hdt₁]; exact hB0 t₁ ht₁
    · obtain ⟨sStar, hsStar, hd0, hd_pos⟩ := exists_last_le_of_continuousOn
        ((hx.sub hy).mono (Icc_subset_Icc_right ht₁.2)) ht₁.1 (sub_nonpos.mpr ha) hdt₁
      have hst : Icc sStar t₁ ⊆ Icc a b := Icc_subset_Icc hsStar.1 ht₁.2
      have hB_c : ContinuousOn B (Icc a b) := uIcc_of_le (ht₁.1.trans ht₁.2) ▸
        intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le (ht₁.1.trans ht₁.2) ▸ hgc.integrableOn_Icc)
      have hd_le : d t₁ ≤ B t₁ := image_le_of_deriv_right_le_deriv_boundary ((hx.sub hy).mono hst)
        (fun r hr ↦ (hx' r ⟨hsStar.1.trans hr.1, hr.2.trans_le ht₁.2⟩).sub
          (hy' r ⟨hsStar.1.trans hr.1, hr.2.trans_le ht₁.2⟩))
        (hd0.trans_le (hB0 sStar ⟨hsStar.1, hsStar.2.le.trans ht₁.2⟩)) (hB_c.mono hst)
        (fun r hr ↦ hasDerivWithinAt_primitive_Ici hgc ⟨hsStar.1.trans hr.1, hr.2.trans_le ht₁.2⟩)
        (fun r hr ↦ by
          have hr_ab : r ∈ Ico a b := ⟨hsStar.1.trans hr.1, hr.2.trans_le ht₁.2⟩
          have hdr : 0 ≤ d r :=
            hr.1.eq_or_lt.elim (fun h ↦ h ▸ hd0.ge) fun h ↦ (hd_pos r ⟨h, hr.2⟩).le
          rw [show φ r = |x r - y r| by rw [show φ r = d r from max_eq_left hdr, abs_of_nonneg hdr]]
          exact ((sub_le_sub (hx_le r hr_ab) (hy_ge r hr_ab)).trans (le_abs_self _)).trans
            (hg_lip r hr_ab (x r) (y r))) ⟨hsStar.2.le, le_rfl⟩
      rwa [show φ t₁ = d t₁ from max_eq_left hdt₁.le]
  exact fun t ht ↦ sub_nonpos.mp ((le_max_left (d t) 0).trans
    (ODE.eq_zero_of_le_integral_mul_osgood isOsgoodModulus_logLipModulus hφ_c
      (fun _ _ ↦ le_max_right _ _) continuousOn_const (fun _ _ ↦ hL) hint_le t ht).le)

/-- **1D log-Lipschitz ODE comparison (subsolution vs. solution).** -/
theorem le_of_deriv_le_of_logLip {g : ℝ → ℝ → ℝ} {x x' y : ℝ → ℝ} {a b L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ t ∈ Ico a b, ∀ u v : ℝ, |g t u - g t v| ≤ L * logLipModulus |u - v|)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (x' t) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (g t (y t)) (Ici t) t)
    (hx_le : ∀ t ∈ Ico a b, x' t ≤ g t (x t)) (ha : x a ≤ y a) : ∀ t ∈ Icc a b, x t ≤ y t :=
  le_of_deriv_le_of_le_deriv_of_logLip hL hg_lip hx hx' hy hy' hx_le (fun _ _ ↦ le_rfl) ha

/-- **1D log-Lipschitz ODE comparison (solution vs. supersolution).** -/
theorem le_of_le_deriv_of_logLip {g : ℝ → ℝ → ℝ} {x y y' : ℝ → ℝ} {a b L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ t ∈ Ico a b, ∀ u v : ℝ, |g t u - g t v| ≤ L * logLipModulus |u - v|)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (g t (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hy_ge : ∀ t ∈ Ico a b, g t (y t) ≤ y' t) (ha : x a ≤ y a) : ∀ t ∈ Icc a b, x t ≤ y t :=
  le_of_deriv_le_of_le_deriv_of_logLip hL hg_lip hx hx' hy hy' (fun _ _ ↦ le_rfl) hy_ge ha

/-- **Super-exponential lower barrier.** -/
theorem superexp_lower_bound_of_deriv_ge {y y' : ℝ → ℝ} {a b c : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hy_pos : ∀ t ∈ Icc a b, 0 < y t)
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hge : ∀ t ∈ Ico a b, c * (-Real.log (y t)) * y t ≤ y' t) :
    ∀ t ∈ Icc a b, Real.exp (Real.log (y a) * Real.exp (-c * (t - a))) ≤ y t := fun t ht ↦ by
  have h := le_gronwall_of_hasDerivWithinAt (f := fun τ ↦ -Real.log (y τ))
    (f' := fun τ ↦ -(y' τ / y τ)) (K := -c) (ε := 0) ((hy.log fun τ hτ ↦ (hy_pos τ hτ).ne').neg)
    (fun τ hτ ↦ ((hy' τ hτ).log (hy_pos τ (Ico_subset_Icc_self hτ)).ne').neg)
    (fun τ hτ ↦ by linarith [(le_div_iff₀ (hy_pos τ (Ico_subset_Icc_self hτ))).mpr (hge τ hτ)]) t ht
  rw [gronwallBound_ε0] at h
  simpa only [Real.exp_log (hy_pos t ht)] using
    Real.exp_le_exp.mpr (show Real.log (y a) * Real.exp (-c * (t - a)) ≤ Real.log (y t) by linarith)

/-- **Super-exponential upper barrier.** -/
theorem superexp_upper_bound_of_deriv_le {y y' : ℝ → ℝ} {a b c : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hy_pos : ∀ t ∈ Icc a b, 0 < y t)
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, y' t ≤ -c * (-Real.log (y t)) * y t) :
    ∀ t ∈ Icc a b, y t ≤ Real.exp (Real.log (y a) * Real.exp (c * (t - a))) := fun t ht ↦ by
  have h := le_gronwall_of_hasDerivWithinAt (f := fun τ ↦ Real.log (y τ))
    (f' := fun τ ↦ y' τ / y τ) (K := c) (ε := 0) (hy.log fun τ hτ ↦ (hy_pos τ hτ).ne')
    (fun τ hτ ↦ (hy' τ hτ).log (hy_pos τ (Ico_subset_Icc_self hτ)).ne') (fun τ hτ ↦ by
      rw [add_zero]
      exact (div_le_iff₀ (hy_pos τ (Ico_subset_Icc_self hτ))).mpr (by linarith [hle τ hτ])) t ht
  rw [gronwallBound_ε0] at h
  simpa only [Real.exp_log (hy_pos t ht)] using Real.exp_le_exp.mpr h

/-! ### Sharpness Witnesses -/
/-- **Positive exact-equality witness for `PlanarEuler.le_affine_gronwall`.** -/
theorem affine_gronwall_eq_witness {c : ℝ} (hc : 0 < c) (C f₀ a : ℝ) :
    ∃ f : ℝ → ℝ, f a = f₀ ∧ (∀ t : ℝ, HasDerivAt f (c * f t + C) t) ∧
      ∀ t : ℝ, f t = (f a + C / c) * Real.exp (c * (t - a)) - C / c := by
  let f : ℝ → ℝ := fun t ↦ (f₀ + C / c) * Real.exp (c * (t - a)) - C / c
  have hfa : f a = f₀ := by simp [f]
  refine ⟨f, hfa, fun t ↦ ?_, fun t ↦ by simp [f, hfa]⟩
  have h1 : HasDerivAt (fun r ↦ c * (r - a)) c t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul c
  exact ((h1.exp.const_mul (f₀ + C / c)).sub_const (C / c)).congr_deriv
    (by dsimp [f]; field_simp [hc.ne']; ring)

/-- **Negative sharpness witness for `PlanarEuler.le_affine_gronwall` without the `1 / c` factor.**
For `c = 1 / 8`, `C = 2`, `f₀ = -3`, and `t = 8`, `(f 0 + C) * Real.exp (c * 8) < f 8`. -/
theorem affine_gronwall_without_inv_c_counterexample :
    ∃ f : ℝ → ℝ, f 0 = -3 ∧ (∀ t : ℝ, HasDerivAt f ((1 / 8 : ℝ) * f t + 2) t) ∧
      (f 0 + 2) * Real.exp ((1 / 8 : ℝ) * 8) < f 8 := by
  obtain ⟨f, hf0, hfd, hfeq⟩ := affine_gronwall_eq_witness (c := (1 / 8 : ℝ)) (by norm_num) 2 (-3) 0
  refine ⟨f, hf0, hfd, ?_⟩; rw [hfeq 8, hf0]
  have : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  norm_num; linarith

end BarrierODEs
end PlanarEuler
