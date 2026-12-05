/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PiecewiseLinearApprox

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Optimal $O(D^{-2})$ Piecewise Linear Approximation of Convex and Concave Functions

Unconditional Guérin–Marcotte–Savard $O(D^{-2})$ $L^1$ approximation theorems for univariate convex
and concave functions by continuous $D$-piece linear interpolants on compact intervals
$[a, b] \subset \mathbb{R}$, proved under standard Lean axioms.

## Source correspondence

1. `exists_isDLinearInterp_Icc_le_triangle_unit`, `exists_isDLinearInterp_Icc_le_unit`
   (`thm:cvx-oca-gms-unit`): normalized Guérin–Marcotte–Savard triangle and $1 / 8$-slope bounds on
   `[0, 1]` via affine bounding-triangle normalization and monotone knot selection.
2. `exists_isDLinearInterp_Icc_le_triangle_of_concaveOn`,
   `exists_isDLinearInterp_Icc_le_triangle_of_convexOn`,
   `exists_isDLinearInterp_Icc_le_of_concaveOn`, `exists_isDLinearInterp_Icc_le_of_convexOn`,
   `exists_isDLinearInterp_Icc_le_inv_of_concaveOn`,
   `exists_isDLinearInterp_Icc_le_inv_of_convexOn`,
   `exists_isDLinearInterp_Icc_le_inv_right_of_concaveOn`,
   `exists_isDLinearInterp_Icc_le_inv_left_of_concaveOn`,
   `exists_isDLinearInterp_Icc_le_inv_left_of_convexOn`,
   `exists_isDLinearInterp_Icc_le_inv_right_of_convexOn` (`thm:cvx-oca-gms-general`): general
   `[a, b]` triangle, $1 / 8$-slope, and $1 / 8$-inverse-slope bounds, including one-sided infinite
   endpoint derivatives via inverse-function $L^1$-isometry.
3. `exists_isDLinearInterp_sqrt_unit`, `exists_isDLinearInterp_quad_unit`
   (`ex:cvx-oca-witnesses`): concrete non-vacuity witnesses on `[0, 1]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Convex

/-! ### 1. Support-Line and Inverse-Function Helpers -/

section Helpers

private lemma integral_const_mul_sub_left (c u v : ℝ) :
    ∫ x in u..v, c * (x - u) = (1 / 2 : ℝ) * c * (v - u) ^ 2 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume u v := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hid (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_const_mul_sub_right (c u v : ℝ) :
    ∫ x in u..v, c * (v - x) = (1 / 2 : ℝ) * c * (v - u) ^ 2 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume u v := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hid,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring

private lemma intervalIntegral_sub_chord_le_of_support {f : ℝ → ℝ} {a b d_a d_b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hchord : ∀ x ∈ Icc a b, chordInterp f a b x ≤ f x)
    (hle_a : ∀ x ∈ Icc a b, f x ≤ f a + d_a * (x - a))
    (hle_b : ∀ x ∈ Icc a b, f x ≤ f b + d_b * (x - b)) :
    (d_b < d_a → ∫ x in a..b, |f x - chordInterp f a b x| ≤
      (1 / 2 : ℝ) * ((d_a * (b - a) - (f b - f a)) * ((f b - f a) - d_b * (b - a))) /
        (d_a - d_b)) ∧
    (d_a = d_b → ∫ x in a..b, |f x - chordInterp f a b x| = 0) := by
  have hp : 0 < b - a := sub_pos.mpr hab
  have hc_abs : ContinuousOn (fun x ↦ |f x - chordInterp f a b x|) (Icc a b) :=
    (hcont.sub (continuous_chordInterp f a b).continuousOn).abs
  have hΔa : f b - f a ≤ d_a * (b - a) := by linarith [hle_a b ⟨hab.le, le_rfl⟩]
  have hΔb : d_b * (b - a) ≤ f b - f a := by linarith [hle_b a ⟨le_rfl, hab.le⟩]
  constructor
  · intro hlt; have hd : 0 < d_a - d_b := sub_pos.mpr hlt
    let x₀ : ℝ := a + ((f b - f a) - d_b * (b - a)) / (d_a - d_b)
    have hge : a ≤ x₀ := by dsimp only [x₀]; linarith [div_nonneg (sub_nonneg.mpr hΔb) hd.le]
    have hle : x₀ ≤ b := by
      dsimp only [x₀]
      have hdiv : ((f b - f a) - d_b * (b - a)) / (d_a - d_b) ≤ b - a :=
        (div_le_iff₀ hd).mpr (by nlinarith)
      linarith
    have hi1 : IntervalIntegrable (fun x ↦ |f x - chordInterp f a b x|) volume a x₀ :=
      (hc_abs.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hge
    have hi2 : IntervalIntegrable (fun x ↦ |f x - chordInterp f a b x|) volume x₀ b :=
      (hc_abs.mono (Icc_subset_Icc_left hge)).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; let Δ := (f b - f a) / (b - a)
    have h1 : ∫ x in a..x₀, |f x - chordInterp f a b x| ≤
        (1 / 2 : ℝ) * (d_a - Δ) * (x₀ - a) ^ 2 := by
      rw [← integral_const_mul_sub_left]; refine intervalIntegral.integral_mono_on hge hi1
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        fun x hx ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hchord x ⟨hx.1, hx.2.trans hle⟩))]
      simp only [chordInterp_def, Δ]; linarith [hle_a x ⟨hx.1, hx.2.trans hle⟩]
    have h2 : ∫ x in x₀..b, |f x - chordInterp f a b x| ≤
        (1 / 2 : ℝ) * (Δ - d_b) * (b - x₀) ^ 2 := by
      rw [← integral_const_mul_sub_right]; refine intervalIntegral.integral_mono_on hle hi2
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        fun x hx ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hchord x ⟨hge.trans hx.1, hx.2⟩)),
        show chordInterp f a b x = f b + Δ * (x - b) by
          simp only [chordInterp_def, Δ]; field_simp [hp.ne']; ring]
      linarith [hle_b x ⟨hge.trans hx.1, hx.2⟩]
    calc _ ≤ (1 / 2 : ℝ) * (d_a - Δ) * (x₀ - a) ^ 2 + (1 / 2 : ℝ) * (Δ - d_b) * (b - x₀) ^ 2 := by
          linarith
      _ = _ := by dsimp only [x₀, Δ]; field_simp [hp.ne', hd.ne']; ring
  · rintro rfl
    have heq : ∀ x ∈ Icc a b, f x = chordInterp f a b x := fun x hx ↦
      le_antisymm ((show chordInterp f a b x = f a + d_a * (x - a) by
        simp only [chordInterp_def, le_antisymm hΔa hΔb]; field_simp [hp.ne']) ▸ hle_a x hx)
        (hchord x hx)
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx; simp [heq x hx], intervalIntegral.integral_zero]

private lemma concaveOn_le_tangent_left {f : ℝ → ℝ} {a b d_a : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hd : HasDerivWithinAt f d_a (Ici a) a) :
    ∀ x ∈ Icc a b, f x ≤ f a + d_a * (x - a) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt; · simp
  have hs := hf.slope_le_of_hasDerivWithinAt_Ioi ⟨le_rfl, hab.le⟩ hx hlt
    (hd.mono Ioi_subset_Ici_self)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs; linarith

private lemma concaveOn_le_tangent_right {f : ℝ → ℝ} {a b d_b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hd : HasDerivWithinAt f d_b (Iic b) b) :
    ∀ x ∈ Icc a b, f x ≤ f b + d_b * (x - b) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt; · simp
  have hs := hf.le_slope_of_hasDerivWithinAt_Iio hx ⟨hab.le, le_rfl⟩ hlt
    (hd.mono Iio_subset_Iic_self)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith

private lemma concaveOn_slope_bounds {f : ℝ → ℝ} {a b d_a d_b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hda : HasDerivWithinAt f d_a (Ici a) a)
    (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    d_b ≤ (f b - f a) / (b - a) ∧ (f b - f a) / (b - a) ≤ d_a :=
  ⟨(le_div_iff₀ (sub_pos.mpr hab)).mpr (by
      linarith [concaveOn_le_tangent_right hab hf hdb a ⟨le_rfl, hab.le⟩]),
   (div_le_iff₀ (sub_pos.mpr hab)).mpr (by
      linarith [concaveOn_le_tangent_left hab hf hda b ⟨hab.le, le_rfl⟩])⟩

private lemma triangle_le_inv_bound {Δ d_a d_b len : ℝ}
    (hlt : d_b < d_a) (hsign : 0 < d_a * d_b) :
    (len ^ 2 / 2) * ((d_a - Δ) * (Δ - d_b)) / (d_a - d_b) ≤
      ((Δ * len) ^ 2 / 8) * |1 / d_a - 1 / d_b| := by
  have hd : 0 < d_a - d_b := sub_pos.mpr hlt
  have ha : d_a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb : d_b ≠ 0 := fun h ↦ by simp [h] at hsign
  rw [show |1 / d_a - 1 / d_b| = (d_a - d_b) / (d_a * d_b) by
      rw [show 1 / d_a - 1 / d_b = -((d_a - d_b) / (d_a * d_b)) by field_simp [ha, hb]; ring,
        abs_neg, abs_of_pos (div_pos hd hsign)], div_le_iff₀ hd]
  calc len ^ 2 / 2 * ((d_a - Δ) * (Δ - d_b))
      = len ^ 2 * (4 * (d_a * d_b) * ((d_a - Δ) * (Δ - d_b)) / (8 * (d_a * d_b))) := by
          field_simp [hsign.ne']; ring
    _ ≤ len ^ 2 * (Δ ^ 2 * (d_a - d_b) ^ 2 / (8 * (d_a * d_b))) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Δ * (d_a + d_b) - 2 * d_a * d_b)])
            (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp [hsign.ne']

private lemma concaveOn_comp_reflect {f : ℝ → ℝ} {a b : ℝ} (hf : ConcaveOn ℝ (Icc a b) f) :
    ConcaveOn ℝ (Icc a b) (fun t ↦ f (a + b - t)) :=
  ⟨convex_Icc a b, fun u hu v hv α β hα hβ hsum ↦ by
    have hc : a + b - (α • u + β • v) = α • (a + b - u) + β • (a + b - v) := by
      simp only [smul_eq_mul]; linear_combination (a + b) * hsum.symm
    dsimp only; rw [hc]
    exact hf.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩
      hα hβ hsum⟩

private lemma hasDerivWithinAt_comp_reflect_left {f : ℝ → ℝ} {a b d_a : ℝ}
    (hda : HasDerivWithinAt f d_a (Ici a) a) :
    HasDerivWithinAt (fun t ↦ f (a + b - t)) (-d_a) (Iic b) b := by
  simpa [Function.comp_def] using HasDerivWithinAt.comp b
    (show HasDerivWithinAt f d_a (Ici a) (a + b - b) by simpa using hda)
    (((hasDerivAt_id b).const_sub (a + b)).hasDerivWithinAt (s := Iic b))
    (fun t (ht : t ≤ b) ↦ show a ≤ a + b - t by linarith)

private lemma strictMonoOn_invFunOn_props {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_mono : StrictMonoOn f (Icc a b)) (hf_cont : ContinuousOn f (Icc a b)) :
    MapsTo f (Icc a b) (Icc (f a) (f b)) ∧
    MapsTo (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) (Icc a b) ∧
    RightInvOn (Function.invFunOn f (Icc a b)) f (Icc (f a) (f b)) ∧
    LeftInvOn (Function.invFunOn f (Icc a b)) f (Icc a b) ∧
    StrictMonoOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) ∧
    ContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
  have himg : f '' Icc a b = Icc (f a) (f b) := Subset.antisymm
    (fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ⟨hf_mono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
      hf_mono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩) (intermediate_value_Icc hab hf_cont)
  have hmaps : MapsTo f (Icc a b) (Icc (f a) (f b)) := fun x hx ↦ himg.subset ⟨x, hx, rfl⟩
  have hImaps : MapsTo (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) (Icc a b) := fun _ hy ↦
    Function.invFunOn_mem (himg.symm.subset hy)
  have hrinv : RightInvOn (Function.invFunOn f (Icc a b)) f (Icc (f a) (f b)) := fun _ hy ↦
    Function.invFunOn_eq (himg.symm.subset hy)
  have hlinv : LeftInvOn (Function.invFunOn f (Icc a b)) f (Icc a b) := fun x hx ↦
    hf_mono.injOn (hImaps (hmaps hx)) hx (hrinv (hmaps hx))
  have hImono : StrictMonoOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := fun _ h1 _ h2 _ ↦
    by by_contra hge; exact not_lt_of_ge (hf_mono.monotoneOn (hImaps h2) (hImaps h1)
        (le_of_not_gt hge)) (by rwa [hrinv h1, hrinv h2])
  have hIcont : ContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
    refine (himg ▸ hf_cont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hf_mono.injOn (by simp)).congr fun y hy ↦ rfl
  exact ⟨hmaps, hImaps, hrinv, hlinv, hImono, hIcont⟩

private lemma exists_isDLinearInterp_Icc_neg {D : ℕ} {f : ℝ → ℝ} {a b B : ℝ}
    (h : ∃ g : ℝ → ℝ, IsDLinearInterp D (-f) g a b ∧ ∫ x in Icc a b, |(-f) x - g x| ≤ B) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧ ∫ x in Icc a b, |f x - g x| ≤ B := by
  obtain ⟨g, hg, hle⟩ := h
  refine ⟨-g, by simpa [Pi.neg_def] using hg.const_sub 0, ?_⟩
  rwa [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ |(-f) x - g x|) fun x _ ↦ by
    simp only [Pi.neg_apply]; rw [show f x - -g x = -((-f x) - g x) by ring, abs_neg]]

private lemma exists_isDLinearInterp_affine {f : ℝ → ℝ} {a b m : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hfx : ∀ x ∈ Icc a b, f x = f a + m * (x - a)) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧ ∫ x in Icc a b, |f x - g x| = 0 := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hL : 0 < b - a := sub_pos.mpr hab
  let x : Fin (D + 1) → ℝ := fun i ↦ a + (i.val : ℝ) / D * (b - a)
  have hx : Order.IsStrictIntervalSubdivision x a b := Order.isStrictIntervalSubdivision_iff.mpr
    ⟨fun i j hij ↦ by
        have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast Fin.lt_def.mp hij
        dsimp only [x]; nlinarith [div_lt_div_of_pos_right hlt hDp],
      by simp [x], by simp only [x, Fin.val_last]; rw [div_self hDp.ne']; ring⟩
  refine ⟨f, ⟨hD, x, hx, fun _ ↦ rfl, fun i t ht ↦ ?_⟩, by simp⟩
  have hm := hx.isIntervalSubdivision.mem_Icc
  rw [chordInterp_def, hfx _ (hm i.castSucc), hfx _ (hm i.succ),
    hfx t ⟨(hm i.castSucc).1.trans ht.1, ht.2.trans (hm i.succ).2⟩]
  field_simp [(sub_pos.mpr (hx.apply_castSucc_lt_succ i)).ne']; ring

end Helpers

/-! ### 2. Normalized Guérin–Marcotte–Savard $O(D^{-2})$ Bounds on `[0, 1]` -/

section NormalizedGMS

private lemma concaveOn_slope_Icc_unit_bounds {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hd0 : HasDerivWithinAt f a (Ici 0) 0)
    (hd1 : HasDerivWithinAt f b (Iic 1) 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    b ≤ slope f x y ∧ slope f x y ≤ a := by
  have hdy : 0 < y - x := sub_pos.mpr hxy; rw [slope_def_field]; constructor
  · have hch := chordInterp_le_of_concaveOn
      (hf.subset (Icc_subset_Icc_left hx.1) (convex_Icc _ _)) ⟨hxy.le, hy.2⟩
    have ht := concaveOn_le_tangent_right zero_lt_one hf hd1 x hx
    simp only [chordInterp_def] at hch
    have hq : b ≤ (f 1 - f x) / (1 - x) := (le_div_iff₀ (sub_pos.mpr (hxy.trans_le hy.2))).mpr
      (by linarith)
    exact (le_div_iff₀ hdy).mpr (by nlinarith)
  · have hy0 : 0 < y := hx.1.trans_lt hxy
    have hch := chordInterp_le_of_concaveOn
      (hf.subset (Icc_subset_Icc_right hy.2) (convex_Icc _ _)) ⟨hx.1, hxy.le⟩
    have ht := concaveOn_le_tangent_left zero_lt_one hf hd0 y hy
    simp only [chordInterp_def, sub_zero] at hch
    have hq : (f y - f 0) / y ≤ a := (div_le_iff₀ hy0).mpr (by linarith)
    have : f 0 + (f y - f 0) / y * x + (f y - f 0) / y * (y - x) = f y := by
      field_simp [hy0.ne']; ring
    exact (div_le_iff₀ hdy).mpr (by nlinarith)

private lemma concaveOn_slope_anti_triple {f : ℝ → ℝ} {a b u v w : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hw : w ∈ Icc a b)
    (huv : u < v) (hvw : v < w) : slope f v w ≤ slope f u v := by
  have h1 := hf.neg.slope_mono hu ⟨hv, huv.ne'⟩ ⟨hw, (huv.trans hvw).ne'⟩ hvw.le
  have h2 := hf.neg.slope_mono hw ⟨hu, (huv.trans hvw).ne⟩ ⟨hv, hvw.ne⟩ huv.le
  rw [slope_comm (-f) w u, slope_comm (-f) w v] at h2
  have hneg : ∀ p q, slope (-f) p q = -slope f p q := fun p q ↦ by
    simp only [slope_def_field, Pi.neg_apply]; ring
  rw [hneg, hneg] at h1 h2; linarith

private def lSlope (f : ℝ → ℝ) (a x : ℝ) : ℝ := if 0 < x then sInf (slope f x '' Ico 0 x) else a

private def rSlope (f : ℝ → ℝ) (b x : ℝ) : ℝ := if x < 1 then sSup (slope f x '' Ioc x 1) else b

private lemma lSlope_rSlope_props {f : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hd0 : HasDerivWithinAt f a (Ici 0) 0)
    (hd1 : HasDerivWithinAt f b (Iic 1) 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, b ≤ rSlope f b x ∧ rSlope f b x ≤ lSlope f a x ∧ lSlope f a x ≤ a) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
      lSlope f a y ≤ slope f x y ∧ slope f x y ≤ rSlope f b x) := by
  have hl_bdd : ∀ x ∈ Icc (0 : ℝ) 1, BddBelow (slope f x '' Ico 0 x) := fun x hx ↦
    ⟨b, by rintro _ ⟨u, hu, rfl⟩; rw [slope_comm]
           exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 ⟨hu.1, hu.2.le.trans hx.2⟩ hx hu.2).1⟩
  have hr_bdd : ∀ x ∈ Icc (0 : ℝ) 1, BddAbove (slope f x '' Ioc x 1) := fun x hx ↦
    ⟨a, by rintro _ ⟨u, hu, rfl⟩
           exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hx ⟨hx.1.trans hu.1.le, hu.2⟩ hu.1).2⟩
  refine ⟨fun x hx ↦ ⟨?_, ?_, ?_⟩, fun x hx y hy hxy ↦ ⟨?_, ?_⟩⟩
  · dsimp only [rSlope]; split_ifs with h1
    · exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hx ⟨zero_le_one, le_rfl⟩ h1).1.trans
        (le_csSup (hr_bdd x hx) ⟨1, ⟨h1, le_rfl⟩, rfl⟩)
    · exact le_rfl
  · dsimp only [rSlope, lSlope]; split_ifs with h1 h0 h0'
    · refine csSup_le ⟨_, 1, ⟨h1, le_rfl⟩, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩
      refine le_csInf ⟨_, 0, ⟨le_rfl, h0⟩, rfl⟩ ?_; rintro _ ⟨z, hz, rfl⟩; rw [slope_comm f x z]
      exact concaveOn_slope_anti_triple hf ⟨hz.1, hz.2.le.trans hx.2⟩ hx
        ⟨hx.1.trans hy.1.le, hy.2⟩ hz.2 hy.1
    · refine csSup_le ⟨_, 1, ⟨h1, le_rfl⟩, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩
      exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hx ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1).2
    · refine le_csInf ⟨_, 0, ⟨le_rfl, h0'⟩, rfl⟩ ?_; rintro _ ⟨z, hz, rfl⟩; rw [slope_comm]
      exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 ⟨hz.1, hz.2.le.trans hx.2⟩ hx hz.2).1
    · exact hab.le
  · dsimp only [lSlope]; split_ifs with h0
    · exact (csInf_le (hl_bdd x hx) ⟨0, ⟨le_rfl, h0⟩, rfl⟩).trans (by
        rw [slope_comm]
        exact (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 ⟨le_rfl, zero_le_one⟩ hx h0).2)
    · exact le_rfl
  · simp only [lSlope, hx.1.trans_lt hxy, ↓reduceIte]; rw [slope_comm]
    exact csInf_le (hl_bdd y hy) ⟨x, ⟨hx.1, hxy⟩, rfl⟩
  · simp only [rSlope, hxy.trans_le hy.2, ↓reduceIte]
    exact le_csSup (hr_bdd x hx) ⟨y, ⟨hxy, hy.2⟩, rfl⟩

private lemma gms_select_knot {f W θ : ℝ → ℝ} {a b t : ℝ} (hab : b < a)
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hd0 : HasDerivWithinAt f a (Ici 0) 0) (hd1 : HasDerivWithinAt f b (Iic 1) 1)
    (hW0 : W 0 = 0) (hW1 : W 1 = 2) (hW_cont : ContinuousOn W (Icc 0 1))
    (hθa : θ a = 0) (hθb : θ b = 1) (hθ_cont : ContinuousOn θ (Icc b a))
    (hθ_anti : StrictAntiOn θ (Icc b a)) (ht : t ∈ Icc (0 : ℝ) 3) :
    ∃ x ∈ Icc (0 : ℝ) 1, θ (lSlope f a x) + W x ≤ t ∧ t ≤ θ (rSlope f b x) + W x := by
  obtain ⟨hbnd, hord⟩ := lSlope_rSlope_props hab hf hd0 hd1
  have hlm : ∀ x ∈ Icc (0 : ℝ) 1, lSlope f a x ∈ Icc b a := fun x hx ↦
    ⟨(hbnd x hx).1.trans (hbnd x hx).2.1, (hbnd x hx).2.2⟩
  have hrm : ∀ x ∈ Icc (0 : ℝ) 1, rSlope f b x ∈ Icc b a := fun x hx ↦
    ⟨(hbnd x hx).1, (hbnd x hx).2.1.trans (hbnd x hx).2.2⟩
  let St : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | t ≤ θ (rSlope f b x) + W x}
  have h1_mem : (1 : ℝ) ∈ St := ⟨⟨zero_le_one, le_rfl⟩, by
    simp only [rSlope, lt_irrefl, ↓reduceIte, hθb, hW1]; linarith [ht.2]⟩
  have hSt_bdd : BddBelow St := ⟨0, fun _ hx ↦ hx.1.1⟩
  set xt := sInf St
  have hxt : xt ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, h1_mem⟩ fun _ hx ↦ hx.1.1, csInf_le hSt_bdd h1_mem⟩
  refine ⟨xt, hxt, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hxt0 : 0 < xt := lt_of_le_of_ne hxt.1 fun h0 ↦ by
      rw [← h0] at hlt; simp only [lSlope, lt_irrefl, ↓reduceIte, hθa, hW0] at hlt; linarith [ht.1]
    obtain ⟨η, hη, hθη⟩ := Metric.continuousOn_iff.mp hθ_cont (lSlope f a xt) (hlm xt hxt)
      ((θ (lSlope f a xt) + W xt - t) / 2) (by linarith)
    have hl_eq : lSlope f a xt = sInf (slope f xt '' Ico 0 xt) := by simp [lSlope, hxt0]
    have hne_l : (slope f xt '' Ico 0 xt).Nonempty := ⟨_, 0, ⟨le_rfl, hxt0⟩, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt hne_l
      (by linarith : _ < lSlope f a xt + η)
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans hxt.2⟩
    have hθu : t < θ (slope f u xt) + W xt := by
      have h1 := hθη _ (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 huI hxt hu.2) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hord u huI xt hxt hu.2).1)]
        rw [slope_comm] at hu_lt; linarith)
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
    set m := (u + xt) / 2
    have hum : u < m := by dsimp only [m]; linarith [hu.2]
    have hmxt : m < xt := by dsimp only [m]; linarith [hu.2]
    let h : ℝ → ℝ := fun z ↦ θ (slope f u z) + W z
    have hsc : ContinuousOn (fun z ↦ slope f u z) (Icc m xt) := by
      simp_rw [slope_def_field]
      exact ((hcont.mono (Icc_subset_Icc (hu.1.trans hum.le) hxt.2)).sub
        continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        fun z hz ↦ (sub_pos.mpr (hum.trans_le hz.1)).ne'
    have hh_c : ContinuousOn h (Icc m xt) := (hθ_cont.comp hsc fun z hz ↦
      concaveOn_slope_Icc_unit_bounds hf hd0 hd1 huI
        ⟨hu.1.trans (hum.le.trans hz.1), hz.2.trans hxt.2⟩ (hum.trans_le hz.1)).add
      (hW_cont.mono (Icc_subset_Icc (hu.1.trans hum.le) hxt.2))
    obtain ⟨δ, hδ, hhδ⟩ := Metric.continuousOn_iff.mp hh_c xt ⟨hmxt.le, le_rfl⟩
      (h xt - t) (by dsimp only [h]; linarith)
    set z := max m (xt - δ / 2)
    have hz_mem : z ∈ Icc m xt := ⟨le_max_left _ _, max_le hmxt.le (by linarith)⟩
    have hz_lt : z < xt := max_lt hmxt (by linarith)
    have hhz : t < h z := by
      have h1 := hhδ z hz_mem (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
                                  linarith [le_max_right m (xt - δ / 2)])
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans (hum.le.trans hz_mem.1), hz_lt.le.trans hxt.2⟩
    have hθle := hθ_anti.antitoneOn (hrm z hzI)
      (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 huI hzI (hum.trans_le hz_mem.1))
      ((hbnd z hzI).2.1.trans (hord u huI z hzI (hum.trans_le hz_mem.1)).1)
    exact not_lt_of_ge (csInf_le hSt_bdd ⟨hzI, by dsimp only [h] at hhz; linarith⟩) hz_lt
  · by_contra hlt; push Not at hlt
    have hxt1 : xt < 1 := lt_of_le_of_ne hxt.2 fun h1 ↦ by
      rw [h1] at hlt; simp only [rSlope, lt_irrefl, ↓reduceIte, hθb, hW1] at hlt; linarith [ht.2]
    obtain ⟨η, hη, hθη⟩ := Metric.continuousOn_iff.mp hθ_cont (rSlope f b xt) (hrm xt hxt)
      ((t - (θ (rSlope f b xt) + W xt)) / 2) (by linarith)
    have hr_eq : rSlope f b xt = sSup (slope f xt '' Ioc xt 1) := by simp [rSlope, hxt1]
    have hne_r : (slope f xt '' Ioc xt 1).Nonempty := ⟨_, 1, ⟨hxt1, le_rfl⟩, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup hne_r
      (by linarith : rSlope f b xt - η < _)
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hxt.1.trans hu.1.le, hu.2⟩
    have hθu : θ (slope f xt u) + W xt < t := by
      have h1 := hθη _ (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hxt huI hu.1) (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hord xt hxt u huI hu.1).2)]; linarith)
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
    set m := (xt + u) / 2
    have hxtm : xt < m := by dsimp only [m]; linarith [hu.1]
    have hmu : m < u := by dsimp only [m]; linarith [hu.1]
    let h : ℝ → ℝ := fun z ↦ θ (slope f z u) + W z
    have hsc : ContinuousOn (fun z ↦ slope f z u) (Icc xt m) := by
      simp_rw [slope_def_field]
      exact (continuousOn_const.sub (hcont.mono (Icc_subset_Icc hxt.1
        (hmu.le.trans hu.2)))).div (continuousOn_const.sub continuousOn_id)
        fun z hz ↦ (sub_pos.mpr (hz.2.trans_lt hmu)).ne'
    have hh_c : ContinuousOn h (Icc xt m) := (hθ_cont.comp hsc fun z hz ↦
      concaveOn_slope_Icc_unit_bounds hf hd0 hd1
        ⟨hxt.1.trans hz.1, (hz.2.trans hmu.le).trans hu.2⟩ huI (hz.2.trans_lt hmu)).add
      (hW_cont.mono (Icc_subset_Icc hxt.1 (hmu.le.trans hu.2)))
    obtain ⟨δ, hδ, hhδ⟩ := Metric.continuousOn_iff.mp hh_c xt ⟨le_rfl, hxtm.le⟩
      (t - h xt) (by dsimp only [h]; linarith)
    set r := min m (xt + δ / 2)
    refine not_lt_of_ge (le_csInf ⟨1, h1_mem⟩ fun w hw ↦ ?_)
      (show xt < r from lt_min hxtm (by linarith))
    by_contra hwr; push Not at hwr; have hwx : xt ≤ w := csInf_le hSt_bdd hw
    have hhw : h w < t := by
      have h1 := hhδ w ⟨hwx, hwr.le.trans (min_le_left _ _)⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hwx)]
        linarith [min_le_right m (xt + δ / 2)])
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
    have hwu : w < u := lt_of_lt_of_le hwr ((min_le_left _ _).trans hmu.le)
    have hθle := hθ_anti.antitoneOn (concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hw.1 huI hwu)
      (hrm w hw.1) (hord w hw.1 u huI hwu).2
    exact not_lt_of_ge hw.2 (by dsimp only [h] at hhw; linarith)

private lemma gms_cell_bound {a b c₁ c₂ A l₀ l₁ u v D θ₀ θ₁ Y : ℝ}
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hab : 0 < a - b)
    (hA_eq : A = 1 / (2 * c₁ * c₂ * (a - b))) (hA_pos : 0 < A) (hlt_l : l₁ < l₀)
    (hD0 : 0 < c₁ * (a - l₀) + c₂ * (l₀ - b)) (hD1 : 0 < c₁ * (a - l₁) + c₂ * (l₁ - b))
    (hθ0 : θ₀ = c₁ * (a - l₀) / (c₁ * (a - l₀) + c₂ * (l₀ - b)))
    (hθ1 : θ₁ = c₁ * (a - l₁) / (c₁ * (a - l₁) + c₂ * (l₁ - b)))
    (hY : Y = c₁ * (a * u - v) + c₂ * (v - b * u))
    (hX_pos : 0 < θ₁ - θ₀) (hY_pos : 0 < Y) (hXY : (θ₁ - θ₀) + Y = 3 / D) :
    (1 / 2 : ℝ) * ((l₀ * u - v) * (v - l₁ * u)) / (l₀ - l₁) ≤ A / D ^ 3 := by
  set X := θ₁ - θ₀; set p := c₁ * (a * u - v)
  have hX_eq : X = c₁ * c₂ * (a - b) * (l₀ - l₁) /
      ((c₁ * (a - l₁) + c₂ * (l₁ - b)) * (c₁ * (a - l₀) + c₂ * (l₀ - b))) := by
    dsimp only [X]; rw [hθ0, hθ1]; field_simp [hD0.ne', hD1.ne']; ring
  have hid : (1 / 2 : ℝ) * ((l₀ * u - v) * (v - l₁ * u)) / (l₀ - l₁) =
      A * ((p - θ₀ * Y) * (θ₁ * Y - p)) / X := by
    rw [hA_eq, hX_eq, hθ0, hθ1, hY]; dsimp only [p]
    field_simp [hc1.ne', hc2.ne', hab.ne', (sub_pos.mpr hlt_l).ne', hD0.ne', hD1.ne']; ring
  rw [hid]
  have ham : 4 * ((p - θ₀ * Y) * (θ₁ * Y - p)) ≤ (X * Y) ^ 2 := by
    have : (p - θ₀ * Y) + (θ₁ * Y - p) = X * Y := by dsimp only [X]; ring
    nlinarith [sq_nonneg ((p - θ₀ * Y) - (θ₁ * Y - p))]
  have hcub : 27 * (X * Y ^ 2) ≤ 4 * (X + Y) ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ X + 4 * Y by linarith) (sq_nonneg (2 * X - Y))]
  have hs1 : A * ((p - θ₀ * Y) * (θ₁ * Y - p)) / X ≤ (A / 4) * (X * Y ^ 2) := by
    rw [div_le_iff₀ hX_pos]; nlinarith
  have hcub' : X * Y ^ 2 ≤ 4 / D ^ 3 := by
    have h3 : 4 * (X + Y) ^ 3 = 27 * (4 / D ^ 3) := by rw [hXY]; ring
    linarith
  exact hs1.trans ((mul_le_mul_of_nonneg_left hcub' (by linarith)).trans_eq (by ring))

private lemma gms_extend_knots {D : ℕ} (hD : 1 ≤ D) (f : ℝ → ℝ) (xk : Fin (D + 1) → ℝ)
    (h0 : xk 0 = 0) (h1 : xk (Fin.last D) = 1) (hmem : ∀ k, xk k ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g 0 1 ∧ ∀ k, g (xk k) = f (xk k) := by
  classical
  have hS_sub : (Finset.univ.image xk : Set ℝ) ⊆ Icc 0 1 := by
    rintro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
    exact hmem k
  have hS_card : (Finset.univ.image xk).card ≤ D + 1 := Finset.card_image_le.trans (by simp)
  obtain ⟨R, hR_sub, hR_card⟩ := ((Set.Icc_infinite zero_lt_one).sdiff
    (Finset.finite_toSet (Finset.univ.image xk))).exists_subset_card_eq
    (D + 1 - (Finset.univ.image xk).card)
  let T : Finset ℝ := Finset.univ.image xk ∪ R
  have hT_card : T.card = D + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1' h2' ↦ (hR_sub h2').2 h1'),
      hR_card]; omega
  have hT_sub : ∀ z ∈ T, z ∈ Icc (0 : ℝ) 1 := fun z hz ↦
    (Finset.mem_union.mp hz).elim (fun h ↦ hS_sub h) (fun h ↦ (hR_sub h).1)
  have hy : Order.IsStrictIntervalSubdivision (T.orderEmbOfFin hT_card) 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨(T.orderEmbOfFin hT_card).strictMono,
        le_antisymm (by change (T.orderEmbOfFin hT_card) ⟨0, by omega⟩ ≤ 0
                        rw [Finset.orderEmbOfFin_zero hT_card (by omega)]
                        exact Finset.min'_le T 0 (Finset.mem_union_left R
                          (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0⟩)))
          (hT_sub _ (T.orderEmbOfFin_mem hT_card 0)).1,
        le_antisymm (hT_sub _ (T.orderEmbOfFin_mem hT_card (Fin.last D))).2
          (by change 1 ≤ (T.orderEmbOfFin hT_card) ⟨D + 1 - 1, by omega⟩
              rw [Finset.orderEmbOfFin_last hT_card (by omega)]
              exact Finset.le_max' T 1 (Finset.mem_union_left R
                (Finset.mem_image.mpr ⟨Fin.last D, Finset.mem_univ _, h1⟩)))⟩
  let P := IntervalSubdivision.ofIsIntervalSubdivision hD hy.isIntervalSubdivision
  refine ⟨P.piecewiseLinear f, isDLinearInterp_piecewiseLinear P hy.strictMono f, fun k ↦ ?_⟩
  have hm : xk k ∈ (T : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_union_left R
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
  rw [← Finset.range_orderEmbOfFin T hT_card] at hm
  obtain ⟨j, hj⟩ := hm; rw [← hj]; exact P.piecewiseLinear_pts f j

private lemma intervalIntegral_sum_fin {n : ℕ} {g : ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hi : ∀ i : Fin n, IntervalIntegrable g volume (x i.castSucc) (x i.succ)) :
    IntervalIntegrable g volume (x 0) (x (Fin.last n)) ∧
    ∑ i : Fin n, ∫ t in (x i.castSucc)..(x i.succ), g t = ∫ t in (x 0)..(x (Fin.last n)), g t := by
  induction n with
  | zero => exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ m ih =>
    have hprev := ih (x := fun j ↦ x j.castSucc) fun i ↦ by
      simpa only [Fin.succ_castSucc] using hi i.castSucc
    have h0 : x (0 : Fin (m + 1)).castSucc = x 0 := by rw [Fin.castSucc_zero]
    have hhi : IntervalIntegrable g volume (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) := by
      simpa only [Fin.succ_last] using hi (Fin.last m)
    refine ⟨(h0 ▸ hprev.1).trans hhi, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin m, ∫ t in (x i.castSucc.castSucc)..(x i.castSucc.succ), g t =
        ∫ t in (x 0)..(x (Fin.last m).castSucc), g t := by
      simpa only [Fin.succ_castSucc, h0] using hprev.2
    rw [hsum, show (Fin.last m).succ = Fin.last (m + 1) from Fin.succ_last m]
    exact intervalIntegral.integral_add_adjacent_intervals (h0 ▸ hprev.1) hhi

/-- Normalized Guérin–Marcotte–Savard $O(D^{-2})$ triangle $L^1$ bound on `[0, 1]` for a concave
function. -/
theorem exists_isDLinearInterp_Icc_le_triangle_unit {f : ℝ → ℝ} {d₀ d₁ : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd0 : HasDerivWithinAt f d₀ (Ici 0) 0)
    (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) (hlt : d₁ < d₀) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g 0 1 ∧
      ∫ x in Icc (0 : ℝ) 1, |f x - g x| ≤
        (1 / (2 * (D : ℝ) ^ 2)) * ((d₀ - 1) * (1 - d₁)) / (d₀ - d₁) := by
  classical
  obtain ⟨hd1_le, hd0_ge⟩ := concaveOn_slope_bounds zero_lt_one hf hd0 hd1
  simp only [hf0, hf1, sub_zero, div_one] at hd1_le hd0_ge
  have hDp : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  by_cases hdeg : d₀ = 1 ∨ d₁ = 1
  · obtain ⟨g, hg, hint⟩ := exists_isDLinearInterp_affine (f := f) (m := 1) hD zero_lt_one
      fun x hx ↦ by
        have hge : x ≤ f x := by
          simpa [chordInterp_def, hf0, hf1] using chordInterp_le_of_concaveOn hf hx
        rw [hf0, zero_add, one_mul, sub_zero]
        rcases hdeg with rfl | rfl
        · exact le_antisymm (by simpa [hf0] using concaveOn_le_tangent_left zero_lt_one hf hd0 x hx)
            hge
        · exact le_antisymm (by linarith [concaveOn_le_tangent_right zero_lt_one hf hd1 x hx]) hge
    exact ⟨g, hg, hint.le.trans (div_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hd0_ge) (sub_nonneg.mpr hd1_le))) (sub_pos.mpr hlt).le)⟩
  push Not at hdeg; set a := d₀; set b := d₁
  have ha1 : 0 < a - 1 := sub_pos.mpr (lt_of_le_of_ne hd0_ge hdeg.1.symm)
  have hb1 : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne hd1_le hdeg.2)
  have hab : 0 < a - b := sub_pos.mpr hlt
  set c₁ := 1 / (a - 1); set c₂ := 1 / (1 - b); set A := (a - 1) * (1 - b) / (2 * (a - b))
  have hc1 : 0 < c₁ := by positivity
  have hc2 : 0 < c₂ := by positivity
  have hA_eq : A = 1 / (2 * c₁ * c₂ * (a - b)) := by
    dsimp only [A, c₁, c₂]; field_simp [ha1.ne', hb1.ne', hab.ne']
  have hA_pos : 0 < A := by positivity
  let W : ℝ → ℝ := fun x ↦ c₁ * (a * x - f x) + c₂ * (f x - b * x)
  have hW0 : W 0 = 0 := by simp [W, hf0]
  have hW1 : W 1 = 2 := by simp only [W, hf1, mul_one, c₁, c₂]; field_simp [ha1.ne', hb1.ne']; ring
  have hW_c : ContinuousOn W (Icc 0 1) :=
    (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).sub hcont)).add
      (continuousOn_const.mul (hcont.sub (continuousOn_const.mul continuousOn_id)))
  have hW_m : StrictMonoOn W (Icc 0 1) := fun x hx y hy hxy ↦ by
    obtain ⟨hsb, hsa⟩ := concaveOn_slope_Icc_unit_bounds hf hd0 hd1 hx hy hxy
    have hdy : 0 < y - x := sub_pos.mpr hxy; rw [slope_def_field] at hsb hsa
    have h1 : 0 ≤ a * (y - x) - (f y - f x) := by linarith [(div_le_iff₀ hdy).mp hsa]
    have h2 : 0 ≤ (f y - f x) - b * (y - x) := by linarith [(le_div_iff₀ hdy).mp hsb]
    have : W y - W x = c₁ * (a * (y - x) - (f y - f x)) + c₂ * ((f y - f x) - b * (y - x)) := by
      dsimp only [W]; ring
    nlinarith [mul_pos (lt_min hc1 hc2) (mul_pos hab hdy), min_le_left c₁ c₂, min_le_right c₁ c₂]
  let Dθ : ℝ → ℝ := fun l ↦ c₁ * (a - l) + c₂ * (l - b)
  have hDθ_pos : ∀ l ∈ Icc b a, 0 < Dθ l := fun l hl ↦ by
    dsimp only [Dθ]
    nlinarith [mul_pos (lt_min hc1 hc2) hab, min_le_left c₁ c₂, min_le_right c₁ c₂,
      sub_nonneg.mpr hl.2, sub_nonneg.mpr hl.1]
  let θ : ℝ → ℝ := fun l ↦ c₁ * (a - l) / Dθ l
  have hθa : θ a = 0 := by simp [θ]
  have hθb : θ b = 1 := by simp [θ, Dθ, div_self (mul_pos hc1 hab).ne']
  have hθ_c : ContinuousOn θ (Icc b a) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      fun l hl ↦ (hDθ_pos l hl).ne'
  have hθ_anti : StrictAntiOn θ (Icc b a) := fun l₁ h1 l₀ h0 hlt' ↦ by
    have hsub : θ l₁ - θ l₀ = c₁ * c₂ * (a - b) * (l₀ - l₁) / (Dθ l₁ * Dθ l₀) := by
      have h0' : c₁ * (a - l₀) + c₂ * (l₀ - b) ≠ 0 := (hDθ_pos l₀ h0).ne'
      have h1' : c₁ * (a - l₁) + c₂ * (l₁ - b) ≠ 0 := (hDθ_pos l₁ h1).ne'
      dsimp only [θ, Dθ]; field_simp [h0', h1']; ring
    have : 0 < θ l₁ - θ l₀ := by
      rw [hsub]
      exact div_pos (mul_pos (mul_pos (mul_pos hc1 hc2) hab) (sub_pos.mpr hlt'))
        (mul_pos (hDθ_pos l₁ h1) (hDθ_pos l₀ h0))
    linarith
  have hθ_mem : ∀ l ∈ Icc b a, θ l ∈ Icc (0 : ℝ) 1 := fun l hl ↦
    ⟨hθa ▸ hθ_anti.antitoneOn hl ⟨hlt.le, le_rfl⟩ hl.2,
     hθb ▸ hθ_anti.antitoneOn ⟨le_rfl, hlt.le⟩ hl hl.1⟩
  obtain ⟨hbnd, hord⟩ := lSlope_rSlope_props hlt hf hd0 hd1
  have hlm : ∀ x ∈ Icc (0 : ℝ) 1, lSlope f a x ∈ Icc b a := fun x hx ↦
    ⟨(hbnd x hx).1.trans (hbnd x hx).2.1, (hbnd x hx).2.2⟩
  have hrm : ∀ x ∈ Icc (0 : ℝ) 1, rSlope f b x ∈ Icc b a := fun x hx ↦
    ⟨(hbnd x hx).1, (hbnd x hx).2.1.trans (hbnd x hx).2.2⟩
  have hsel := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) ↦
    gms_select_knot hlt hf hcont hd0 hd1 hW0 hW1 hW_c hθa hθb hθ_c hθ_anti ht
  let tk : Fin (D + 1) → ℝ := fun k ↦ 3 * (k.val : ℝ) / D
  have htk_mem : ∀ k : Fin (D + 1), tk k ∈ Icc (0 : ℝ) 3 := fun k ↦
    ⟨by dsimp only [tk]; positivity,
      (div_le_iff₀ hDp).mpr (by have : (k.val : ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt_succ k.isLt
                                nlinarith)⟩
  let xk : Fin (D + 1) → ℝ := fun k ↦
    if k = 0 then 0 else if k = Fin.last D then 1 else (hsel (tk k) (htk_mem k)).choose
  have hxk0 : xk 0 = 0 := by simp [xk]
  have hD0 : D ≠ 0 := by omega
  have hxk1 : xk (Fin.last D) = 1 := by simp [xk, Fin.last_eq_zero_iff.not.mpr hD0]
  have hxk_mem : ∀ k, xk k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp only [xk]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact (hsel (tk k) (htk_mem k)).choose_spec.1
  have hxk_sand : ∀ k, θ (lSlope f a (xk k)) + W (xk k) ≤ tk k ∧
      tk k ≤ θ (rSlope f b (xk k)) + W (xk k) := fun k ↦ by
    dsimp only [xk]; split_ifs with h0 hl
    · subst h0; simp only [tk, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, hW0, add_zero]
      exact ⟨by simp [lSlope, hθa], (hθ_mem _ (hrm 0 ⟨le_rfl, zero_le_one⟩)).1⟩
    · subst hl; simp only [tk, Fin.val_last, mul_div_cancel_right₀ _ hDp.ne', hW1]
      exact ⟨by linarith [(hθ_mem _ (hlm 1 ⟨zero_le_one, le_rfl⟩)).2],
        by simp [rSlope, hθb]; norm_num⟩
    · exact (hsel (tk k) (htk_mem k)).choose_spec.2
  have hlk_ex : ∀ k, ∃ l ∈ Icc (rSlope f b (xk k)) (lSlope f a (xk k)), θ l = tk k - W (xk k) :=
    fun k ↦ intermediate_value_Icc' (hbnd _ (hxk_mem k)).2.1
      (hθ_c.mono (Icc_subset_Icc (hrm _ (hxk_mem k)).1 (hlm _ (hxk_mem k)).2))
      ⟨by linarith [(hxk_sand k).1], by linarith [(hxk_sand k).2]⟩
  let lk : Fin (D + 1) → ℝ := fun k ↦ (hlk_ex k).choose
  have hlk_sand : ∀ k, lk k ∈ Icc (rSlope f b (xk k)) (lSlope f a (xk k)) := fun k ↦
    (hlk_ex k).choose_spec.1
  have hlk_eq : ∀ k, θ (lk k) + W (xk k) = tk k := fun k ↦ by linarith [(hlk_ex k).choose_spec.2]
  have hxk_mono : Monotone xk := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt_ij; · exact le_rfl
    by_contra hgt; push Not at hgt
    have h2 := hθ_anti.antitoneOn (hlm _ (hxk_mem i)) (hrm _ (hxk_mem j))
      ((hord _ (hxk_mem j) _ (hxk_mem i) hgt).1.trans (hord _ (hxk_mem j) _ (hxk_mem i) hgt).2)
    have hti : tk i < tk j := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by exact_mod_cast Fin.lt_def.mp hlt_ij) (by norm_num)) hDp
    linarith [hW_m (hxk_mem j) (hxk_mem i) hgt, (hxk_sand i).1, (hxk_sand j).2]
  obtain ⟨g, hg, hg_xk⟩ := gms_extend_knots hD f xk hxk0 hxk1 hxk_mem
  refine ⟨g, hg, ?_⟩
  have hsup : ∀ x ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (rSlope f b x) (lSlope f a x), ∀ y ∈ Icc (0 : ℝ) 1,
      f y ≤ f x + l * (y - x) := fun x hx l hl y hy' ↦ by
    rcases lt_trichotomy x y with hlt_xy | rfl | hgt_xy
    · have hs := (hord x hx y hy' hlt_xy).2.trans hl.1
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt_xy)] at hs; linarith
    · simp
    · have hs := hl.2.trans (hord y hy' x hx hgt_xy).1
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt_xy)] at hs; linarith
  have hcell : ∀ k : Fin D,
      ∫ t in (xk k.castSucc)..(xk k.succ), |f t - g t| ≤ A / (D : ℝ) ^ 3 := by
    intro k; set x₀ := xk k.castSucc; set x₁ := xk k.succ
    have hx01 : x₀ ≤ x₁ := hxk_mono (Fin.castSucc_le_succ k)
    rcases eq_or_lt_of_le hx01 with hEq | hlt_x
    · rw [hEq, intervalIntegral.integral_same]; positivity
    have hsub : Icc x₀ x₁ ⊆ Icc 0 1 := Icc_subset_Icc (hxk_mem _).1 (hxk_mem _).2
    have hi_fg : IntervalIntegrable (fun t ↦ |f t - g t|) volume x₀ x₁ :=
      ((hcont.sub hg.continuousOn).abs.mono hsub).intervalIntegrable_of_Icc hx01
    have hi_fc : IntervalIntegrable (fun t ↦ |f t - chordInterp f x₀ x₁ t|) volume x₀ x₁ :=
      ((hcont.mono hsub).sub
        (continuous_chordInterp f x₀ x₁).continuousOn).abs.intervalIntegrable_of_Icc hx01
    refine (intervalIntegral.integral_mono_on hx01 hi_fg hi_fc fun t ht ↦ ?_).trans ?_
    · have hgle := hg.le_of_concaveOn hf t (hsub ht)
      have hch_le : chordInterp f x₀ x₁ t ≤ g t := by
        rw [show chordInterp f x₀ x₁ t = chordInterp g x₀ x₁ t by
          simp only [chordInterp_def, show g x₀ = f x₀ from hg_xk k.castSucc,
            show g x₁ = f x₁ from hg_xk k.succ]]
        exact chordInterp_le_of_concaveOn ((hg.concaveOn hf).subset hsub (convex_Icc _ _)) ht
      rw [abs_of_nonneg (sub_nonneg.mpr hgle), abs_of_nonneg (sub_nonneg.mpr (hch_le.trans hgle))]
      linarith
    set l₀ := lk k.castSucc; set l₁ := lk k.succ
    have hl0_m : l₀ ∈ Icc b a := ⟨(hrm _ (hxk_mem _)).1.trans (hlk_sand _).1,
      (hlk_sand _).2.trans (hlm _ (hxk_mem _)).2⟩
    have hl1_m : l₁ ∈ Icc b a := ⟨(hrm _ (hxk_mem _)).1.trans (hlk_sand _).1,
      (hlk_sand _).2.trans (hlm _ (hxk_mem _)).2⟩
    have hsupp := intervalIntegral_sub_chord_le_of_support hlt_x (hcont.mono hsub)
      (fun t ht ↦ chordInterp_le_of_concaveOn (hf.subset hsub (convex_Icc _ _)) ht)
      (fun t ht ↦ hsup x₀ (hxk_mem _) l₀ (hlk_sand _) t (hsub ht))
      (fun t ht ↦ hsup x₁ (hxk_mem _) l₁ (hlk_sand _) t (hsub ht))
    rcases eq_or_lt_of_le
      (((hlk_sand k.succ).2.trans (hord x₀ (hxk_mem _) x₁ (hxk_mem _) hlt_x).1).trans
      ((hord x₀ (hxk_mem _) x₁ (hxk_mem _) hlt_x).2.trans (hlk_sand k.castSucc).1)) with
      hEq_l | hlt_l
    · rw [hsupp.2 hEq_l.symm]; positivity
    refine (hsupp.1 hlt_l).trans (gms_cell_bound hc1 hc2 hab hA_eq hA_pos hlt_l
      (hDθ_pos l₀ hl0_m) (hDθ_pos l₁ hl1_m) rfl rfl (by dsimp only [W]; ring)
      (sub_pos.mpr (hθ_anti hl1_m hl0_m hlt_l)) (sub_pos.mpr (hW_m (hxk_mem _) (hxk_mem _) hlt_x))
      (by have hs : tk k.succ - tk k.castSucc = 3 / (D : ℝ) := by
            simp only [tk, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
          linarith [hlk_eq k.castSucc, hlk_eq k.succ]))
  rw [setIntegral_Icc_eq_intervalIntegral zero_le_one,
    show ∫ t in (0 : ℝ)..1, |f t - g t| = ∑ k : Fin D, ∫ t in (xk k.castSucc)..(xk k.succ),
        |f t - g t| by
      rw [← hxk0, ← hxk1]
      exact (intervalIntegral_sum_fin fun k ↦ ((hcont.sub hg.continuousOn).abs.mono
        (Icc_subset_Icc (hxk_mem _).1 (hxk_mem _).2)).intervalIntegrable_of_Icc
        (hxk_mono (Fin.castSucc_le_succ k))).2.symm]
  calc ∑ k : Fin D, ∫ t in (xk k.castSucc)..(xk k.succ), |f t - g t|
      ≤ ∑ _ : Fin D, (A / (D : ℝ) ^ 3) := Finset.sum_le_sum fun k _ ↦ hcell k
    _ = (D : ℝ) * (A / (D : ℝ) ^ 3) := by simp
    _ = _ := by dsimp only [A, a, b]; field_simp [hDp.ne', hab.ne']

/-- Normalized Guérin–Marcotte–Savard $O(D^{-2})$ $1 / 8$-slope $L^1$ bound on `[0, 1]` for a
concave function. -/
theorem exists_isDLinearInterp_Icc_le_unit {f : ℝ → ℝ} {d₀ d₁ : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd0 : HasDerivWithinAt f d₀ (Ici 0) 0)
    (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g 0 1 ∧
      ∫ x in Icc (0 : ℝ) 1, |f x - g x| ≤ (1 / (8 * (D : ℝ) ^ 2)) * (d₀ - d₁) := by
  obtain ⟨h1, h0⟩ := concaveOn_slope_bounds zero_lt_one hf hd0 hd1
  simp only [hf0, hf1, sub_zero, div_one] at h1 h0
  rcases eq_or_lt_of_le (h1.trans h0) with hEq | hlt
  · obtain ⟨g, hg, hint⟩ := exists_isDLinearInterp_affine (f := f) (m := 1) hD zero_lt_one
      fun x hx ↦ by
        rw [hf0, zero_add, one_mul, sub_zero]
        exact le_antisymm (by simpa [hf0, show d₀ = 1 by linarith] using
          concaveOn_le_tangent_left zero_lt_one hf hd0 x hx)
          (by simpa [chordInterp_def, hf0, hf1] using chordInterp_le_of_concaveOn hf hx)
    exact ⟨g, hg, by rw [hint, hEq]; simp⟩
  · obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_triangle_unit hD hf hcont hf0 hf1 hd0 hd1
      hlt
    refine ⟨g, hg, hle.trans ?_⟩
    rw [div_le_iff₀ (sub_pos.mpr hlt),
      show (1 / (2 * (D : ℝ) ^ 2)) * ((d₀ - 1) * (1 - d₁)) =
        (4 * ((d₀ - 1) * (1 - d₁))) / (8 * (D : ℝ) ^ 2) by ring,
      show (1 / (8 * (D : ℝ) ^ 2)) * (d₀ - d₁) * (d₀ - d₁) =
        (d₀ - d₁) ^ 2 / (8 * (D : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((d₀ - 1) - (1 - d₁))])
      (by positivity)

end NormalizedGMS

/-! ### 3. General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ Bounds -/

section GeneralGMS

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ triangle $L^1$ bound for a concave
function. -/
theorem exists_isDLinearInterp_Icc_le_triangle_of_concaveOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hne : d_a ≠ d_b) :
    let Δ := (f b - f a) / (b - a)
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤
        ((b - a) ^ 2 / (2 * (D : ℝ) ^ 2)) * (|d_a - Δ| * |Δ - d_b|) / |d_a - d_b| := by
  intro Δ; set L := b - a; have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
  have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) hne.symm
  let h : ℝ → ℝ := fun t ↦ (f (a + L * t) - f a) / L + (1 - Δ) * t
  have hmap : MapsTo (fun t : ℝ ↦ a + L * t) (Icc 0 1) (Icc a b) := fun _ ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hh_conc : ConcaveOn ℝ (Icc 0 1) h := ⟨convex_Icc 0 1, fun u hu v hv α β hα hβ hsum ↦ by
    have hf2 := hf.2 (hmap hu) (hmap hv) hα hβ hsum; simp only [smul_eq_mul, h] at hf2 ⊢
    rw [show a + L * (α * u + β * v) = α * (a + L * u) + β * (a + L * v) by
      linear_combination a * hsum.symm]
    have hdiv := div_le_div_of_nonneg_right (show α * f (a + L * u) + β * f (a + L * v) -
      (α + β) * f a ≤ f (α * (a + L * u) + β * (a + L * v)) - f a by rw [hsum, one_mul]; linarith)
      hL.le
    linarith [show α * ((f (a + L * u) - f a) / L + (1 - Δ) * u) +
        β * ((f (a + L * v) - f a) / L + (1 - Δ) * v) =
        (α * f (a + L * u) + β * f (a + L * v) - (α + β) * f a) / L +
          (1 - Δ) * (α * u + β * v) by ring]⟩
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (((hcont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmap).sub
      continuousOn_const).div_const L).add (continuousOn_const.mul continuousOn_id)
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a + L * s) L t := fun t ↦
    (((hasDerivAt_id t).const_mul L).const_add a).congr_deriv (mul_one L)
  have hhd0 : HasDerivWithinAt h (d_a + 1 - Δ) (Ici 0) 0 := by
    have h1 := HasDerivWithinAt.comp (0 : ℝ) (show HasDerivWithinAt f d_a (Ici a) (a + L * 0) by
      simpa using hda) ((hlin 0).hasDerivWithinAt (s := Ici 0))
      (fun t (ht : 0 ≤ t) ↦ show a ≤ a + L * t by nlinarith)
    exact (show d_a * L / L + (1 - Δ) * 1 = d_a + 1 - Δ by field_simp [hL.ne']; ring) ▸
      ((h1.sub_const (f a)).div_const L).add
        ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_mul (1 - Δ))
  have hhd1 : HasDerivWithinAt h (d_b + 1 - Δ) (Iic 1) 1 := by
    have h1 := HasDerivWithinAt.comp (1 : ℝ) (show HasDerivWithinAt f d_b (Iic b) (a + L * 1) by
      simpa [L] using hdb) ((hlin 1).hasDerivWithinAt (s := Iic 1))
      (fun t (ht : t ≤ 1) ↦ show a + L * t ≤ b by nlinarith)
    exact (show d_b * L / L + (1 - Δ) * 1 = d_b + 1 - Δ by field_simp [hL.ne']; ring) ▸
      ((h1.sub_const (f a)).div_const L).add
        ((hasDerivWithinAt_id (1 : ℝ) (Iic 1)).const_mul (1 - Δ))
  obtain ⟨g₀, hg₀, hbound⟩ := exists_isDLinearInterp_Icc_le_triangle_unit hD hh_conc hh_cont
    (by simp [h]) (by simp only [h, mul_one, show a + L = b by dsimp only [L]; ring, Δ, L]; ring)
    hhd0 hhd1 (by linarith)
  let g : ℝ → ℝ := fun x ↦ L * (g₀ ((1 / L) * x + (-a / L)) + -(1 - Δ) *
    ((1 / L) * x + (-a / L)) + 0) + f a
  have h0' : 1 / L * a + -a / L = 0 := by field_simp [hL.ne']; ring
  have h1' : 1 / L * b + -a / L = 1 := by dsimp only [L]; field_simp [hL.ne']; ring
  have hg : IsDLinearInterp D f g a b := by
    have h1 : IsDLinearInterp D (fun t ↦ h t + -(1 - Δ) * t + 0)
        (fun t ↦ g₀ t + -(1 - Δ) * t + 0) (1 / L * a + -a / L) (1 / L * b + -a / L) := by
      rw [h0', h1']; exact hg₀.add_linear (-(1 - Δ)) 0
    have h2 := h1.comp_affine (a := a) (b := b) (α := L) (β := f a) (p := 1 / L) (q := -a / L)
      (by positivity)
    rwa [show (fun x ↦ L * (h (1 / L * x + -a / L) + -(1 - Δ) * (1 / L * x + -a / L) + 0) + f a) =
        f by funext x; dsimp only [h]
             rw [show a + L * (1 / L * x + -a / L) = x by field_simp [hL.ne']; ring]
             field_simp [hL.ne']; ring] at h2
  refine ⟨g, hg, ?_⟩
  have hint_eq : ∫ x in Icc a b, |f x - g x| = L ^ 2 * ∫ t in Icc (0 : ℝ) 1, |h t - g₀ t| := by
    rw [setIntegral_Icc_eq_intervalIntegral hab.le, setIntegral_Icc_eq_intervalIntegral zero_le_one]
    simp_rw [show ∀ x, |f x - g x| = L * |h (1 / L * x + -a / L) - g₀ (1 / L * x + -a / L)| from
      fun x ↦ by
        rw [show f x - g x = L * (h (1 / L * x + -a / L) - g₀ (1 / L * x + -a / L)) by
          dsimp only [g, h]
          rw [show a + L * (1 / L * x + -a / L) = x by field_simp [hL.ne']; ring]
          field_simp [hL.ne']; ring, abs_mul, abs_of_pos hL]]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add
      (fun t ↦ |h t - g₀ t|) (a := a) (b := b) (c := 1 / L) (d := -a / L) (by positivity),
      h0', h1', smul_eq_mul]; field_simp [hL.ne']
  rw [hint_eq]; refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg L)).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
    abs_of_pos (sub_pos.mpr hlt)]; dsimp only [L]; ring

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ triangle $L^1$ bound for a convex
function. -/
theorem exists_isDLinearInterp_Icc_le_triangle_of_convexOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hne : d_a ≠ d_b) :
    let Δ := (f b - f a) / (b - a)
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤
        ((b - a) ^ 2 / (2 * (D : ℝ) ^ 2)) * (|d_a - Δ| * |Δ - d_b|) / |d_a - d_b| := by
  intro Δ; obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_triangle_of_concaveOn hD hab
    hf.neg hcont.neg hda.neg hdb.neg (neg_inj.ne.mpr hne)
  exact exists_isDLinearInterp_Icc_neg ⟨g, hg, hle.trans_eq (by
    rw [show ((-f) b - (-f) a) / (b - a) = -Δ by simp [Δ]; ring,
      show -d_a - -Δ = -(d_a - Δ) by ring, show -Δ - -d_b = -(Δ - d_b) by ring,
      show -d_a - -d_b = -(d_a - d_b) by ring, abs_neg, abs_neg, abs_neg])⟩

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ $1 / 8$-slope $L^1$ bound for a concave
function. -/
theorem exists_isDLinearInterp_Icc_le_of_concaveOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((b - a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |d_a - d_b| := by
  by_cases hne : d_a = d_b
  · subst hne; obtain ⟨h1, h2⟩ := concaveOn_slope_bounds hab hf hda hdb
    obtain ⟨g, hg, hint⟩ := exists_isDLinearInterp_affine (f := f) (m := d_a) hD hab fun x hx ↦
      le_antisymm (concaveOn_le_tangent_left hab hf hda x hx)
        (by have h := chordInterp_le_of_concaveOn hf hx
            rwa [chordInterp_def, le_antisymm h2 h1] at h)
    exact ⟨g, hg, by simp [hint]⟩
  · obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_triangle_of_concaveOn hD hab hf hcont
      hda hdb hne
    refine ⟨g, hg, hle.trans ?_⟩
    obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
    have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) (Ne.symm hne)
    set Δ := (f b - f a) / (b - a)
    rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
      abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt),
      show (b - a) ^ 2 / (2 * (D : ℝ) ^ 2) * ((d_a - Δ) * (Δ - d_b)) =
        (b - a) ^ 2 * (4 * ((d_a - Δ) * (Δ - d_b))) / (8 * (D : ℝ) ^ 2) by ring,
      show (b - a) ^ 2 / (8 * (D : ℝ) ^ 2) * (d_a - d_b) * (d_a - d_b) =
        (b - a) ^ 2 * (d_a - d_b) ^ 2 / (8 * (D : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ((d_a - Δ) - (Δ - d_b))]) (sq_nonneg _)) (by positivity)

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ $1 / 8$-slope $L^1$ bound for a convex
function. -/
theorem exists_isDLinearInterp_Icc_le_of_convexOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((b - a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |d_a - d_b| := by
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_of_concaveOn hD hab hf.neg hcont.neg
    hda.neg hdb.neg
  exact exists_isDLinearInterp_Icc_neg ⟨g, hg, hle.trans_eq (by
    rw [show -d_a - -d_b = -(d_a - d_b) by ring, abs_neg])⟩

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ $1 / 8$-inverse-slope $L^1$ bound for a
concave function with same-sign nonzero endpoint derivatives (`0 < d_a * d_b`). -/
theorem exists_isDLinearInterp_Icc_le_inv_of_concaveOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hsign : 0 < d_a * d_b) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤
        ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |1 / d_a - 1 / d_b| := by
  by_cases hne : d_a = d_b
  · obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_of_concaveOn hD hab hf hcont hda hdb
    rw [hne, sub_self, abs_zero, mul_zero] at hle; exact ⟨g, hg, hle.trans (by rw [hne]; simp)⟩
  · obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_triangle_of_concaveOn hD hab hf hcont
      hda hdb hne
    refine ⟨g, hg, hle.trans ?_⟩
    obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
    have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) (Ne.symm hne)
    set Δ := (f b - f a) / (b - a)
    rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
      abs_of_pos (sub_pos.mpr hlt),
      show f b - f a = Δ * (b - a) by dsimp only [Δ]; field_simp [(sub_pos.mpr hab).ne'],
      show (b - a) ^ 2 / (2 * (D : ℝ) ^ 2) * ((d_a - Δ) * (Δ - d_b)) / (d_a - d_b) =
        ((b - a) ^ 2 / 2 * ((d_a - Δ) * (Δ - d_b)) / (d_a - d_b)) / (D : ℝ) ^ 2 by ring,
      show (Δ * (b - a)) ^ 2 / (8 * (D : ℝ) ^ 2) * |1 / d_a - 1 / d_b| =
        ((Δ * (b - a)) ^ 2 / 8 * |1 / d_a - 1 / d_b|) / (D : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (triangle_le_inv_bound hlt hsign) (sq_nonneg _)

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ $1 / 8$-inverse-slope $L^1$ bound for a
convex function with same-sign nonzero endpoint derivatives (`0 < d_a * d_b`). -/
theorem exists_isDLinearInterp_Icc_le_inv_of_convexOn {f : ℝ → ℝ} {a b d_a d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hsign : 0 < d_a * d_b) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤
        ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |1 / d_a - 1 / d_b| := by
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_inv_of_concaveOn hD hab hf.neg hcont.neg
    hda.neg hdb.neg (by linarith)
  exact exists_isDLinearInterp_Icc_neg ⟨g, hg, hle.trans_eq (by
    rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring,
      show 1 / -d_a - 1 / -d_b = -(1 / d_a - 1 / d_b) by ring, abs_neg])⟩

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ inverse-slope $L^1$ bound for a concave
function with positive left derivative `d_b` at `b` (allowing infinite right derivative at `a`). -/
theorem exists_isDLinearInterp_Icc_le_inv_right_of_concaveOn {f : ℝ → ℝ} {a b d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hdb : HasDerivWithinAt f d_b (Iic b) b) (hdb_pos : 0 < d_b) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * (1 / d_b) := by
  have hf_mono : StrictMonoOn f (Icc a b) := fun x hx y hy hxy ↦ by
    have hch := chordInterp_le_of_concaveOn
      (hf.subset (Icc_subset_Icc_left hx.1) (convex_Icc _ _)) ⟨hxy.le, hy.2⟩
    have ht := concaveOn_le_tangent_right hab hf hdb x hx
    have hq : d_b ≤ (f b - f x) / (b - x) := (le_div_iff₀ (sub_pos.mpr (hxy.trans_le hy.2))).mpr
      (by linarith)
    simp only [chordInterp_def] at hch; nlinarith [sub_pos.mpr hxy]
  have hfab : f a < f b := hf_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  obtain ⟨hf_maps, hfInv_maps, hf_rinv, hf_linv, hfInv_mono, hfInv_cont⟩ :=
    strictMonoOn_invFunOn_props hab.le hf_mono hcont
  set fInv := Function.invFunOn f (Icc a b)
  have hfInv_conv : ConvexOn ℝ (Icc (f a) (f b)) fInv := ⟨convex_Icc _ _,
    fun y₁ h1 y₂ h2 α β hα hβ hsum ↦ by
      have hx := (convex_Icc a b) (hfInv_maps h1) (hfInv_maps h2) hα hβ hsum
      have hle : α • y₁ + β • y₂ ≤ f (α • fInv y₁ + β • fInv y₂) := by
        simpa [hf_rinv h1, hf_rinv h2] using hf.2 (hfInv_maps h1) (hfInv_maps h2) hα hβ hsum
      exact (hfInv_mono.monotoneOn ((convex_Icc _ _) h1 h2 hα hβ hsum) (hf_maps hx) hle).trans_eq
        (hf_linv hx)⟩
  have hd_right : HasDerivWithinAt fInv (1 / d_b) (Iic (f b)) (f b) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, one_div]
    have hmem : Ioo (f a) (f b) ∈ 𝓝[Iio (f b)] (f b) := Ioo_mem_nhdsLT hfab
    have htf : Tendsto fInv (𝓝[Iio (f b)] (f b)) (𝓝[Iio b] b) := tendsto_nhdsWithin_iff.mpr
      ⟨((hfInv_cont (f b) ⟨hfab.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset hmem Ioo_subset_Icc_self))).trans (by rw [hf_linv ⟨hab.le, le_rfl⟩]),
        eventually_of_mem hmem fun y hy ↦ by
          have := hfInv_mono ⟨hy.1.le, hy.2.le⟩ ⟨hfab.le, le_rfl⟩ hy.2
          rwa [hf_linv ⟨hab.le, le_rfl⟩] at this⟩
    have hdb' := hasDerivWithinAt_iff_tendsto_slope.mp hdb; rw [Iic_sdiff_right] at hdb'
    refine ((hdb'.comp htf).inv₀ hdb_pos.ne').congr' (eventually_of_mem hmem fun y hy ↦ ?_)
    simp only [Function.comp_apply, slope_def_field, hf_rinv ⟨hy.1.le, hy.2.le⟩,
      hf_linv ⟨hab.le, le_rfl⟩]; rw [inv_div]
  set c₀ := sInf (slope fInv (f a) '' Ioc (f a) (f b))
  have hc0_lb : ∀ z ∈ slope fInv (f a) '' Ioc (f a) (f b), 0 ≤ z := by
    rintro _ ⟨y, hy, rfl⟩; rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hfInv_mono.monotoneOn ⟨le_rfl, hfab.le⟩
      ⟨hy.1.le, hy.2⟩ hy.1.le)) (sub_pos.mpr hy.1).le
  have hne_s : (slope fInv (f a) '' Ioc (f a) (f b)).Nonempty := ⟨_, f b, ⟨hfab, le_rfl⟩, rfl⟩
  have hc0_nn : 0 ≤ c₀ := le_csInf hne_s hc0_lb
  have hd_left : HasDerivWithinAt fInv c₀ (Ici (f a)) (f a) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt hne_s (show c₀ < c₀ + ε by linarith)
    refine eventually_of_mem (Ioo_mem_nhdsGT hy₀.1) fun y hy ↦ ?_
    have hge : c₀ ≤ slope fInv (f a) y := csInf_le ⟨0, hc0_lb⟩ ⟨y, ⟨hy.1, hy.2.le.trans hy₀.2⟩, rfl⟩
    have hle := hfInv_conv.slope_mono ⟨le_rfl, hfab.le⟩ ⟨⟨hy.1.le, hy.2.le.trans hy₀.2⟩, hy.1.ne'⟩
      ⟨⟨hy₀.1.le, hy₀.2⟩, hy₀.1.ne'⟩ hy.2.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
  obtain ⟨gInv, hgInv, hbound⟩ := exists_isDLinearInterp_Icc_le_of_convexOn hD hfab hfInv_conv
    hfInv_cont hd_left hd_right
  have hga : gInv (f a) = a := hgInv.apply_left.trans (hf_linv ⟨le_rfl, hab.le⟩)
  have hgb : gInv (f b) = b := hgInv.apply_right.trans (hf_linv ⟨hab.le, le_rfl⟩)
  obtain ⟨hgInv_maps, hg_maps, _, hg_linv, _, _⟩ := strictMonoOn_invFunOn_props hfab.le
    (hgInv.strictMonoOn hfInv_mono) hgInv.continuousOn
  rw [hga, hgb] at hgInv_maps hg_maps
  set g := Function.invFunOn gInv (Icc (f a) (f b))
  have hg : IsDLinearInterp D f g a b := by
    simpa [hf_linv ⟨le_rfl, hab.le⟩, hf_linv ⟨hab.le, le_rfl⟩] using
      hgInv.inv_of_strictMonoOn hfInv_mono hf_rinv hg_linv
  have hisom := setIntegral_Icc_abs_sub_eq_inv_of_strictMonoOn hf_mono (hg.strictMonoOn hf_mono)
    hcont hg.continuousOn hf_maps hg_maps hfInv_maps hgInv_maps hf_rinv hg_linv
  have hc0_le : c₀ ≤ 1 / d_b := by
    obtain ⟨h1, h2⟩ := concaveOn_slope_bounds hfab hfInv_conv.neg hd_left.neg hd_right.neg; linarith
  refine ⟨g, hg, hisom.le.trans (hbound.trans ?_)⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hc0_le)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ inverse-slope $L^1$ bound for a concave
function with negative right derivative `d_a` at `a` (allowing infinite left derivative at `b`). -/
theorem exists_isDLinearInterp_Icc_le_inv_left_of_concaveOn {f : ℝ → ℝ} {a b d_a : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hda_neg : d_a < 0) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |1 / d_a| := by
  have href : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨g₀, hg₀, hle⟩ := exists_isDLinearInterp_Icc_le_inv_right_of_concaveOn hD hab
    (concaveOn_comp_reflect hf) (hcont.comp (continuous_const.sub continuous_id).continuousOn href)
    (hasDerivWithinAt_comp_reflect_left hda) (neg_pos.mpr hda_neg)
  refine ⟨fun t ↦ g₀ (a + b - t), by simpa [sub_sub_cancel] using hg₀.comp_reflect, ?_⟩
  have heq : (∫ x in Icc a b, |f x - g₀ (a + b - x)|) =
      ∫ x in Icc a b, |f (a + b - x) - g₀ x| := by
    rw [setIntegral_Icc_eq_intervalIntegral hab.le, setIntegral_Icc_eq_intervalIntegral hab.le]
    simpa [show a + b - b = a by ring, show a + b - a = b by ring, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (fun x ↦ |f (a + b - x) - g₀ x|) (a + b)
        (a := a) (b := b)
  rw [heq]; exact hle.trans_eq (by
    rw [show a + b - b = a by ring, show a + b - a = b by ring,
      show (f a - f b) ^ 2 = (f b - f a) ^ 2 by ring,
      abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hda_neg)]; ring)

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ inverse-slope $L^1$ bound for a convex
function with positive right derivative `d_a` at `a` (allowing infinite left derivative at `b`). -/
theorem exists_isDLinearInterp_Icc_le_inv_left_of_convexOn {f : ℝ → ℝ} {a b d_a : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hda_pos : 0 < d_a) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * (1 / d_a) := by
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_inv_left_of_concaveOn hD hab hf.neg hcont.neg
    hda.neg (neg_lt_zero.mpr hda_pos)
  exact exists_isDLinearInterp_Icc_neg ⟨g, hg, hle.trans_eq (by
    rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring, div_neg, abs_neg,
      abs_of_pos (div_pos zero_lt_one hda_pos)])⟩

/-- General `[a, b]` Guérin–Marcotte–Savard $O(D^{-2})$ inverse-slope $L^1$ bound for a convex
function with negative left derivative `d_b` at `b` (allowing infinite right derivative at `a`). -/
theorem exists_isDLinearInterp_Icc_le_inv_right_of_convexOn {f : ℝ → ℝ} {a b d_b : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b))
    (hdb : HasDerivWithinAt f d_b (Iic b) b) (hdb_neg : d_b < 0) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D f g a b ∧
      ∫ x in Icc a b, |f x - g x| ≤ ((f b - f a) ^ 2 / (8 * (D : ℝ) ^ 2)) * |1 / d_b| := by
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_inv_right_of_concaveOn hD hab hf.neg
    hcont.neg hdb.neg (neg_pos.mpr hdb_neg)
  exact exists_isDLinearInterp_Icc_neg ⟨g, hg, hle.trans_eq (by
    rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring,
      show 1 / -d_b = |1 / d_b| by
        rw [abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hdb_neg)]; ring])⟩

end GeneralGMS

/-! ### 4. Concrete Approximation Witnesses -/

section ConcreteWitnesses

/-- Concrete witness: `Real.sqrt` on `[0, 1]` admits a `D`-piece linear interpolation with $L^1$
error at most `1 / (4 * D ^ 2)` despite having infinite right derivative at `0`. -/
theorem exists_isDLinearInterp_sqrt_unit {D : ℕ} (hD : 1 ≤ D) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D Real.sqrt g 0 1 ∧
      ∫ x in Icc (0 : ℝ) 1, |Real.sqrt x - g x| ≤ 1 / (4 * (D : ℝ) ^ 2) := by
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) Real.sqrt :=
    ((Real.concaveOn_rpow (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).subset
      (fun _ (hx : _ ∈ Icc (0 : ℝ) 1) ↦ hx.1) (convex_Icc 0 1)).congr fun x _ ↦
        (Real.sqrt_eq_rpow x).symm
  have hd1 : HasDerivWithinAt Real.sqrt (1 / 2) (Iic 1) 1 := by
    rw [show Real.sqrt = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
    simpa using (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := (1 : ℝ))
      (Or.inl one_ne_zero)).hasDerivWithinAt
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_inv_right_of_concaveOn hD zero_lt_one hconc
    Real.continuous_sqrt.continuousOn hd1 (by norm_num)
  exact ⟨g, hg, hle.trans_eq (by norm_num; ring)⟩

/-- Concrete witness: `x ↦ 2 * x - x ^ 2` on `[0, 1]` admits a `D`-piece linear interpolation with
$L^1$ error at most `1 / (4 * D ^ 2)`. -/
theorem exists_isDLinearInterp_quad_unit {D : ℕ} (hD : 1 ≤ D) :
    ∃ g : ℝ → ℝ, IsDLinearInterp D (fun x ↦ 2 * x - x ^ 2) g 0 1 ∧
      ∫ x in Icc (0 : ℝ) 1, |(2 * x - x ^ 2) - g x| ≤ 1 / (4 * (D : ℝ) ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f := ⟨convex_Icc 0 1, fun u _ v _ α β hα hβ hsum ↦ by
    simp only [f, smul_eq_mul]
    have hid : (2 * (α * u + β * v) - (α * u + β * v) ^ 2) -
        (α * (2 * u - u ^ 2) + β * (2 * v - v ^ 2)) =
        α * β * (u - v) ^ 2 + (1 - (α + β)) * (α * u ^ 2 + β * v ^ 2) := by ring
    rw [hsum] at hid; nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u - v))]⟩
  have hderiv : ∀ x : ℝ, HasDerivAt f (2 - 2 * x) x := fun x ↦ by
    simpa [f, Pi.sub_def] using ((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_pow 2 x)
  obtain ⟨g, hg, hle⟩ := exists_isDLinearInterp_Icc_le_unit hD hconc (by fun_prop)
    (by simp [f]) (by norm_num [f])
    (by simpa using (hderiv 0).hasDerivWithinAt) (by simpa using (hderiv 1).hasDerivWithinAt)
  exact ⟨g, hg, hle.trans_eq (by ring)⟩

end ConcreteWitnesses

end Convex

end
