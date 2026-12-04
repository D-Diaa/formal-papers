/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConcaveEnvelope
public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D
public import PaperLib.Optimization.Convex.McCormickEnvelope
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# McCormick Envelopes, Hausdorff Relaxation Gaps, and Spatial Branch-and-Bound

Exact McCormick convex/concave envelope characterizations (`Al-Khayyal–Falk`) for bounded bilinear
products, quadratic `1/4` relaxation gaps and Hausdorff distance bounds between
`mccormickPolyhedron` and `bilinearGraphOnBox`, Horst–Tuy abstract spatial branch-and-bound
convergence on compact sets in metric spaces, and concrete 2D longest-edge bisection with McCormick
bounds and explicit non-vacuity/sharpness witnesses under standard Lean axioms.

Anchored 1-to-1.
-/

public section

open Filter Set
open scoped Topology

namespace Optimization.FractionalGlobal

/-! ### 1. Canonical McCormick Under- and Over-Estimators -/

section McCormickReexports
/-- McCormick convex underestimator of `x * y` over `[xL, xU] × [yL, yU]`, re-exporting
`Optimization.mccormickUnder`. -/
abbrev mccormickUnder := Optimization.mccormickUnder
/-- McCormick concave overestimator of `x * y` over `[xL, xU] × [yL, yU]`, re-exporting
`Optimization.mccormickOver`. -/
abbrev mccormickOver := Optimization.mccormickOver
theorem mccormickUnder_eq_optimization (xL xU yL yU x y : ℝ) :
    mccormickUnder xL xU yL yU x y = Optimization.mccormickUnder xL xU yL yU x y := rfl
theorem mccormickOver_eq_optimization (xL xU yL yU x y : ℝ) :
    mccormickOver xL xU yL yU x y = Optimization.mccormickOver xL xU yL yU x y := rfl
theorem mccormickUnder_def (xL xU yL yU x y : ℝ) : mccormickUnder xL xU yL yU x y =
    max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU) :=
  Optimization.mccormickUnder_def xL xU yL yU x y
theorem mccormickOver_def (xL xU yL yU x y : ℝ) : mccormickOver xL xU yL yU x y =
    min (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU) :=
  Optimization.mccormickOver_def xL xU yL yU x y
theorem mccormickUnder_le_mul {xL xU yL yU x y : ℝ} (hxL : xL ≤ x) (hxU : x ≤ xU)
    (hyL : yL ≤ y) (hyU : y ≤ yU) : mccormickUnder xL xU yL yU x y ≤ x * y :=
  Optimization.mccormickUnder_le_mul hxL hxU hyL hyU
theorem mul_le_mccormickOver {xL xU yL yU x y : ℝ} (hxL : xL ≤ x) (hxU : x ≤ xU)
    (hyL : yL ≤ y) (hyU : y ≤ yU) : x * y ≤ mccormickOver xL xU yL yU x y :=
  Optimization.mul_le_mccormickOver hxL hxU hyL hyU
theorem mccormickUnder_le_mccormickOver {xL xU yL yU x y : ℝ} (hxL : xL ≤ x) (hxU : x ≤ xU)
    (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickUnder xL xU yL yU x y ≤ mccormickOver xL xU yL yU x y :=
  Optimization.mccormickUnder_le_mccormickOver hxL hxU hyL hyU
theorem convexOn_mccormickUnder_box (xL xU yL yU : ℝ) : ConvexOn ℝ
    (Set.Icc xL xU ×ˢ Set.Icc yL yU) (fun p : ℝ × ℝ ↦ mccormickUnder xL xU yL yU p.1 p.2) :=
  (Optimization.convexOn_mccormickUnder xL xU yL yU).subset (Set.subset_univ _)
    ((convex_Icc xL xU).prod (convex_Icc yL yU))
theorem concaveOn_mccormickOver_box (xL xU yL yU : ℝ) : ConcaveOn ℝ
    (Set.Icc xL xU ×ˢ Set.Icc yL yU) (fun p : ℝ × ℝ ↦ mccormickOver xL xU yL yU p.1 p.2) :=
  (Optimization.concaveOn_mccormickOver xL xU yL yU).subset (Set.subset_univ _)
    ((convex_Icc xL xU).prod (convex_Icc yL yU))
end McCormickReexports

/-! ### 2. Al-Khayyal–Falk Exact Bilinear Convex and Concave Envelope Theorems -/

section McCormickExactEnvelopes
private theorem exists_convex_combo_boxCorners {xL xU yL yU x y w : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU)
    (hprod : Optimization.IsMcCormickProduct xL xU yL yU x y w) :
    ∃ (lam : Fin 4 → ℝ) (cornerXY : Fin 4 → ℝ × ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 4)), cornerXY i ∈ Set.Icc xL xU ×ˢ Set.Icc yL yU) ∧
      ∑ i : Fin 4, lam i • cornerXY i = (x, y) ∧
      ∑ i : Fin 4, lam i * ((cornerXY i).1 * (cornerXY i).2) = w := by
  obtain ⟨lam, hlam0, hlam1, hsum⟩ := Optimization.exists_convex_combo_mccormickCorner hprod
  let c : Fin 4 → ℝ × ℝ := fun i ↦ let k := Optimization.mccormickCorner xL xU yL yU i; (k.1, k.2.1)
  have hm := fun i ↦ Optimization.mem_bilinearGraphOnBox_iff.mp
    (Optimization.mccormickCorner_mem_bilinearGraphOnBox hx hy i)
  refine ⟨lam, c, hlam0, hlam1, fun i _ ↦ ⟨⟨(hm i).1, (hm i).2.1⟩, ⟨(hm i).2.2.1, (hm i).2.2.2.1⟩⟩,
    Prod.ext ?_ ?_, ?_⟩
  · simpa [c, Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hsum
  · simpa [c, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hsum
  · have hw : ∑ i : Fin 4, lam i * (Optimization.mccormickCorner xL xU yL yU i).2.2 = w := by
      simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using
        congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hsum
    exact hw ▸ Finset.sum_congr rfl fun i _ ↦ by simp only [c, (hm i).2.2.2.2]

/-- **Al-Khayyal–Falk (1983) Exact Convex Envelope Theorem**: `mccormickUnder xL xU yL yU` is the
exact convex envelope of `(x, y) ↦ x * y` on `Set.Icc xL xU ×ˢ Set.Icc yL yU`. -/
theorem mccormick_isExactConvexEnvelope_box {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Convex.IsConvexEnvelopeOn (Set.Icc xL xU ×ˢ Set.Icc yL yU)
      (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun p : ℝ × ℝ ↦ mccormickUnder xL xU yL yU p.1 p.2) := by
  refine ⟨⟨convexOn_mccormickUnder_box xL xU yL yU, fun ⟨_, _⟩ ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩ ↦
    mccormickUnder_le_mul hxL hxU hyL hyU⟩, fun h hh ⟨_, _⟩ ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩ ↦ ?_⟩
  obtain ⟨lam, _, hlam0, hlam1, hmem, hxy, hw⟩ := exists_convex_combo_boxCorners hx hy
    (Optimization.isMcCormickProduct_iff.mpr
      ⟨hxL, hxU, hyL, hyU, le_rfl, mccormickUnder_le_mccormickOver hxL hxU hyL hyU⟩)
  exact (hxy ▸ hh.le_sum_of_convexComb (fun i _ ↦ hlam0 i) hlam1 hmem).trans_eq hw

/-- **Al-Khayyal–Falk (1983) Exact Concave Envelope Theorem**: `mccormickOver xL xU yL yU` is the
exact concave envelope of `(x, y) ↦ x * y` on `Set.Icc xL xU ×ˢ Set.Icc yL yU`. -/
theorem mccormick_isExactConcaveEnvelope_box {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Convex.IsConcaveEnvelopeOn (Set.Icc xL xU ×ˢ Set.Icc yL yU)
      (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun p : ℝ × ℝ ↦ mccormickOver xL xU yL yU p.1 p.2) := by
  refine ⟨⟨concaveOn_mccormickOver_box xL xU yL yU, fun ⟨_, _⟩ ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩ ↦
    mul_le_mccormickOver hxL hxU hyL hyU⟩, fun h hh ⟨_, _⟩ ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩ ↦ ?_⟩
  obtain ⟨lam, _, hlam0, hlam1, hmem, hxy, hw⟩ := exists_convex_combo_boxCorners hx hy
    (Optimization.isMcCormickProduct_iff.mpr
      ⟨hxL, hxU, hyL, hyU, mccormickUnder_le_mccormickOver hxL hxU hyL hyU, le_rfl⟩)
  exact hw.symm.trans_le ((hh.sum_le_of_convexComb (fun i _ ↦ hlam0 i) hlam1 hmem).trans_eq
    (by rw [hxy]))

/-- Pointwise supremum characterization of `mccormickUnder` over all convex minorants. -/
theorem mccormickUnder_eq_sSup_convexMinorant {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickUnder xL xU yL yU x y = sSup {z : ℝ | ∃ k, Convex.IsConvexMinorantOn
      (Set.Icc xL xU ×ˢ Set.Icc yL yU) (fun p : ℝ × ℝ ↦ p.1 * p.2) k ∧ k (x, y) = z} :=
  (mccormick_isExactConvexEnvelope_box (hxL.trans hxU) (hyL.trans hyU)).eq_sSup (x := (x, y))
    ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩

/-- Pointwise infimum characterization of `mccormickOver` over all concave majorants. -/
theorem mccormickOver_eq_sInf_concaveMajorant {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickOver xL xU yL yU x y = sInf {z : ℝ | ∃ k, Convex.IsConcaveMajorantOn
      (Set.Icc xL xU ×ˢ Set.Icc yL yU) (fun p : ℝ × ℝ ↦ p.1 * p.2) k ∧ k (x, y) = z} :=
  (mccormick_isExactConcaveEnvelope_box (hxL.trans hxU) (hyL.trans hyU)).eq_sInf (x := (x, y))
    ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩
end McCormickExactEnvelopes

/-! ### 3. Exact Quadratic 1/4 Supremum Gaps and Hausdorff Relaxation Distance -/

section McCormickGapAndHausdorff
theorem sSup_mul_sub_mccormickUnder_box {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    sSup ((fun p : ℝ × ℝ ↦ p.1 * p.2 - mccormickUnder xL xU yL yU p.1 p.2) ''
        (Set.Icc xL xU ×ˢ Set.Icc yL yU)) = (xU - xL) * (yU - yL) / 4 :=
  IsGreatest.csSup_eq ⟨⟨((xL + xU) / 2, (yL + yU) / 2), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, Optimization.mul_sub_mccormickUnder_midpoint xL xU yL yU⟩,
    fun _ ⟨_, ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩, hp⟩ ↦
      hp ▸ Optimization.mul_sub_mccormickUnder_le hxL hxU hyL hyU⟩
theorem sSup_mccormickOver_sub_mul_box {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    sSup ((fun p : ℝ × ℝ ↦ mccormickOver xL xU yL yU p.1 p.2 - p.1 * p.2) ''
        (Set.Icc xL xU ×ˢ Set.Icc yL yU)) = (xU - xL) * (yU - yL) / 4 :=
  IsGreatest.csSup_eq ⟨⟨((xL + xU) / 2, (yL + yU) / 2), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, Optimization.mccormickOver_sub_mul_midpoint xL xU yL yU⟩,
    fun _ ⟨_, ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩, hp⟩ ↦
      hp ▸ Optimization.mccormickOver_sub_mul_le hxL hxU hyL hyU⟩
theorem sSup_mccormickOver_sub_mccormickUnder_box {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    sSup ((fun p : ℝ × ℝ ↦ mccormickOver xL xU yL yU p.1 p.2 -
        mccormickUnder xL xU yL yU p.1 p.2) '' (Set.Icc xL xU ×ˢ Set.Icc yL yU)) =
      (xU - xL) * (yU - yL) / 2 :=
  IsGreatest.csSup_eq ⟨⟨((xL + xU) / 2, (yL + yU) / 2), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩,
      Optimization.mccormickOver_sub_mccormickUnder_midpoint xL xU yL yU⟩,
    fun _ ⟨⟨x, y⟩, _, hp⟩ ↦ hp ▸ Optimization.mccormickOver_sub_mccormickUnder_le xL xU yL yU x y⟩
private theorem dist_triple_vertical (x y a b : ℝ) : dist (x, y, a) (x, y, b) = |a - b| := by
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
    max_eq_right (le_max_left 0 _), max_eq_right (abs_nonneg _)]
private theorem nonempty_bilinearGraphOnBox {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    (Optimization.bilinearGraphOnBox xL xU yL yU).Nonempty :=
  ⟨(xL, yL, xL * yL), Optimization.mem_bilinearGraphOnBox_iff.mpr ⟨le_rfl, hx, le_rfl, hy, rfl⟩⟩

/-- Hausdorff distance between `Optimization.mccormickPolyhedron` and
`Optimization.bilinearGraphOnBox` is bounded by `(xU - xL) * (yU - yL) / 4`. -/
theorem hausdorffDist_mccormickPolyhedron_bilinearGraphOnBox_le {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Metric.hausdorffDist (Optimization.mccormickPolyhedron xL xU yL yU)
        (Optimization.bilinearGraphOnBox xL xU yL yU) ≤ (xU - xL) * (yU - yL) / 4 := by
  have hr : 0 ≤ (xU - xL) * (yU - yL) / 4 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (by norm_num)
  refine Metric.hausdorffDist_le_of_mem_dist hr (fun ⟨x, y, _⟩ hp ↦ ?_) fun ⟨x, y, w⟩ hq ↦
    ⟨(x, y, w), Optimization.bilinearGraphOnBox_subset_mccormickPolyhedron xL xU yL yU hq,
      by simpa [dist_self] using hr⟩
  rw [Optimization.mem_mccormickPolyhedron_iff] at hp
  refine ⟨(x, y, x * y), Optimization.mem_bilinearGraphOnBox_iff.mpr
    ⟨hp.left_lower, hp.left_upper, hp.right_lower, hp.right_upper, rfl⟩, ?_⟩
  rw [dist_triple_vertical]; exact Optimization.abs_sub_mul_le_of_isMcCormickProduct hp

/-- Sharpness of the `1/4` relaxation bound via vertical distances at the box midpoint. -/
theorem mccormick_midpoint_vertical_dist_eq {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    let xm := (xL + xU) / 2; let ym := (yL + yU) / 2
    (xm, ym, mccormickUnder xL xU yL yU xm ym) ∈ Optimization.mccormickPolyhedron xL xU yL yU ∧
      (xm, ym, mccormickOver xL xU yL yU xm ym) ∈ Optimization.mccormickPolyhedron xL xU yL yU ∧
      (xm, ym, xm * ym) ∈ Optimization.bilinearGraphOnBox xL xU yL yU ∧
      dist (xm, ym, xm * ym) (xm, ym, mccormickUnder xL xU yL yU xm ym) =
        (xU - xL) * (yU - yL) / 4 ∧
      dist (xm, ym, mccormickOver xL xU yL yU xm ym) (xm, ym, xm * ym) =
        (xU - xL) * (yU - yL) / 4 ∧
      dist (xm, ym, mccormickOver xL xU yL yU xm ym) (xm, ym, mccormickUnder xL xU yL yU xm ym) =
        (xU - xL) * (yU - yL) / 2 := by
  intro xm ym; have hxL : xL ≤ xm := by dsimp [xm]; linarith
  have hxU : xm ≤ xU := by dsimp [xm]; linarith
  have hyL : yL ≤ ym := by dsimp [ym]; linarith
  have hyU : ym ≤ yU := by dsimp [ym]; linarith
  have h0 : 0 ≤ (xU - xL) * (yU - yL) / 4 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (by norm_num)
  refine ⟨Optimization.mem_mccormickPolyhedron_iff.mpr (Optimization.isMcCormickProduct_iff.mpr
      ⟨hxL, hxU, hyL, hyU, le_rfl, mccormickUnder_le_mccormickOver hxL hxU hyL hyU⟩),
    Optimization.mem_mccormickPolyhedron_iff.mpr (Optimization.isMcCormickProduct_iff.mpr
      ⟨hxL, hxU, hyL, hyU, mccormickUnder_le_mccormickOver hxL hxU hyL hyU, le_rfl⟩),
    Optimization.mem_bilinearGraphOnBox_iff.mpr ⟨hxL, hxU, hyL, hyU, rfl⟩, ?_, ?_, ?_⟩ <;>
    rw [dist_triple_vertical]
  · exact (congrArg abs (Optimization.mul_sub_mccormickUnder_midpoint xL xU yL yU)).trans
      (abs_of_nonneg h0)
  · exact (congrArg abs (Optimization.mccormickOver_sub_mul_midpoint xL xU yL yU)).trans
      (abs_of_nonneg h0)
  · exact (congrArg abs (Optimization.mccormickOver_sub_mccormickUnder_midpoint xL xU yL yU)).trans
      (abs_of_nonneg (by linarith))

/-- `Optimization.bilinearGraphOnBox` is closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_bilinearGraphOnBox (xL xU yL yU : ℝ) :
    IsClosed (Optimization.bilinearGraphOnBox xL xU yL yU) := by
  rw [show Optimization.bilinearGraphOnBox xL xU yL yU = (Set.Icc xL xU ×ˢ Set.Icc yL yU ×ˢ
      Set.univ) ∩ {p : ℝ × ℝ × ℝ | p.2.2 = p.1 * p.2.1} by
    ext ⟨x, y, w⟩; simp [Optimization.mem_bilinearGraphOnBox_iff, and_assoc]]
  exact (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
/-- `Optimization.mccormickPolyhedron` is bounded. -/
theorem isBounded_mccormickPolyhedron (xL xU yL yU : ℝ) :
    Bornology.IsBounded (Optimization.mccormickPolyhedron xL xU yL yU) :=
  ((Metric.isBounded_Icc xL xU).prod ((Metric.isBounded_Icc yL yU).prod (Metric.isBounded_Icc
    (Optimization.mccormickBoxMin xL xU yL yU) (Optimization.mccormickBoxMax xL xU yL yU)))).subset
    fun ⟨_, _, _⟩ hp ↦ by
      rw [Optimization.mem_mccormickPolyhedron_iff] at hp
      exact ⟨⟨hp.left_lower, hp.left_upper⟩, ⟨hp.right_lower, hp.right_upper⟩,
        ⟨Optimization.mccormickBoxMin_le_of_isMcCormickProduct hp,
          Optimization.le_mccormickBoxMax_of_isMcCormickProduct hp⟩⟩
/-- `Optimization.bilinearGraphOnBox` is bounded. -/
theorem isBounded_bilinearGraphOnBox (xL xU yL yU : ℝ) :
    Bornology.IsBounded (Optimization.bilinearGraphOnBox xL xU yL yU) :=
  (isBounded_mccormickPolyhedron xL xU yL yU).subset
    (Optimization.bilinearGraphOnBox_subset_mccormickPolyhedron xL xU yL yU)
theorem hausdorffEDist_mccormickPolyhedron_bilinearGraphOnBox_ne_top {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) : Metric.hausdorffEDist (Optimization.mccormickPolyhedron
      xL xU yL yU) (Optimization.bilinearGraphOnBox xL xU yL yU) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ((nonempty_bilinearGraphOnBox hx hy).mono
    (Optimization.bilinearGraphOnBox_subset_mccormickPolyhedron xL xU yL yU))
    (nonempty_bilinearGraphOnBox hx hy) (isBounded_mccormickPolyhedron xL xU yL yU)
    (isBounded_bilinearGraphOnBox xL xU yL yU)

/-- On every non-degenerate box, the Hausdorff distance between the McCormick polyhedron and the
bilinear graph is strictly positive. -/
theorem hausdorffDist_mccormickPolyhedron_bilinearGraphOnBox_pos {xL xU yL yU : ℝ}
    (hx : xL < xU) (hy : yL < yU) : 0 < Metric.hausdorffDist (Optimization.mccormickPolyhedron
      xL xU yL yU) (Optimization.bilinearGraphOnBox xL xU yL yU) := by
  obtain ⟨p, hp_poly, hp_not_graph⟩ :=
    Optimization.exists_mem_mccormickPolyhedron_not_mem_bilinearGraphOnBox hx hy
  exact (((isClosed_bilinearGraphOnBox xL xU yL yU).notMem_iff_infDist_pos
    (nonempty_bilinearGraphOnBox hx.le hy.le)).mp hp_not_graph).trans_le
      (Metric.infDist_le_hausdorffDist_of_mem hp_poly
        (hausdorffEDist_mccormickPolyhedron_bilinearGraphOnBox_ne_top hx.le hy.le))
end McCormickGapAndHausdorff

/-! ### 4. Horst–Tuy Abstract Spatial Branch-and-Bound Convergence Theory -/

section HorstTuySpatialBnB

universe u

/-- Abstract state trace of a spatial branch-and-bound algorithm on a metric space `E`, recording
active partition sets, a node lower-bounding functional `lb`, global lower bounds `globalLB`,
feasible incumbents `incumbent`, and selected branch sets `selected`. -/
@[ext] structure SpatialBnBRun (E : Type u) where
  /-- Active partition sets at iteration `k`. -/ active : ℕ → Finset (Set E)
  /-- Node lower bound on `M : Set E`. -/ lb : Set E → ℝ
  /-- Global lower bound sequence `L_k`. -/ globalLB : ℕ → ℝ
  /-- Global incumbent sequence `x_k`. -/ incumbent : ℕ → E
  /-- Selected branching set at iteration `k`. -/ selected : ℕ → Set E

/-- Branch-and-bound scheme validity predicate for minimizing `f` over `X` (Horst–Tuy
Chapter IV). -/
structure IsBranchBoundRun {E : Type u} (X : Set E) (f : E → ℝ) (run : SpatialBnBRun E) : Prop where
  /-- Feasibility of incumbents. -/ incumbent_mem : ∀ k, run.incumbent k ∈ X
  /-- Incumbent objective values are non-increasing. -/
  incumbent_antitone : ∀ k, f (run.incumbent (k + 1)) ≤ f (run.incumbent k)
  /-- Monotone global lower bounds. -/ globalLB_mono : ∀ k, run.globalLB k ≤ run.globalLB (k + 1)
  /-- Each active node lower bound validly minorizes `f` on `M ∩ X`. -/
  lb_le_of_mem : ∀ k, ∀ M ∈ run.active k, ∀ x ∈ M ∩ X, run.lb M ≤ f x
  /-- `globalLB k` is at most every active node lower bound. -/
  globalLB_le_lb : ∀ k, ∀ M ∈ run.active k, run.globalLB k ≤ run.lb M
  /-- `globalLB k` never exceeds the incumbent objective value. -/
  globalLB_le_incumbent : ∀ k, run.globalLB k ≤ f (run.incumbent k)
  /-- Once `active` empties, `globalLB = f ∘ incumbent` and stays empty. -/
  empty_active : ∀ k, run.active k = ∅ →
    run.globalLB k = f (run.incumbent k) ∧ run.active (k + 1) = ∅
  /-- Every feasible point either lies in an active node or is pruned against the incumbent. -/
  cover_or_pruned : ∀ k, ∀ x ∈ X, (∃ M ∈ run.active k, x ∈ M) ∨ f (run.incumbent k) ≤ f x
  /-- When `active k` is nonempty, `selected k` is active and active sets at `k + 1`
  either persist untouched or are contained in `selected k`. -/
  branch_step : ∀ k, (run.active k).Nonempty → run.selected k ∈ run.active k ∧
    ∀ M ∈ run.active (k + 1), (M ∈ run.active k ∧ M ≠ run.selected k) ∨ M ⊆ run.selected k

/-- Exhaustive subdivision: selected active sets are bounded and every nested subsequence of
selected sets shrinks in diameter to `0`. -/
@[expose] def IsExhaustiveSubdivision {E : Type u} [PseudoMetricSpace E]
    (run : SpatialBnBRun E) : Prop :=
  (∀ k, (run.active k).Nonempty → Bornology.IsBounded (run.selected k)) ∧
    ∀ k : ℕ → ℕ, StrictMono k → (∀ r, run.selected (k (r + 1)) ⊆ run.selected (k r)) →
      Filter.Tendsto (fun r ↦ Metric.diam (run.selected (k r))) Filter.atTop (nhds 0)
@[simp, grind =] theorem isExhaustiveSubdivision_def {E : Type u} [PseudoMetricSpace E]
    (run : SpatialBnBRun E) : IsExhaustiveSubdivision run ↔
      (∀ k, (run.active k).Nonempty → Bornology.IsBounded (run.selected k)) ∧ ∀ k : ℕ → ℕ,
        StrictMono k → (∀ r, run.selected (k (r + 1)) ⊆ run.selected (k r)) →
        Filter.Tendsto (fun r ↦ Metric.diam (run.selected (k r))) Filter.atTop (nhds 0) := Iff.rfl

/-- Consistent bounding: along every bounded nested chain of selected sets with diameter tending
to `0`, the gap `f (incumbent (k r)) - lb (selected (k r))` tends to `0`. -/
@[expose] def IsConsistentBounding {E : Type u} [PseudoMetricSpace E]
    (f : E → ℝ) (run : SpatialBnBRun E) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → (∀ r, run.selected (k (r + 1)) ⊆ run.selected (k r)) →
    (∀ r, Bornology.IsBounded (run.selected (k r))) →
    Filter.Tendsto (fun r ↦ Metric.diam (run.selected (k r))) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun r ↦ f (run.incumbent (k r)) - run.lb (run.selected (k r)))
      Filter.atTop (nhds 0)
@[simp, grind =] theorem isConsistentBounding_def {E : Type u} [PseudoMetricSpace E]
    (f : E → ℝ) (run : SpatialBnBRun E) : IsConsistentBounding f run ↔
      ∀ k : ℕ → ℕ, StrictMono k → (∀ r, run.selected (k (r + 1)) ⊆ run.selected (k r)) →
        (∀ r, Bornology.IsBounded (run.selected (k r))) →
        Filter.Tendsto (fun r ↦ Metric.diam (run.selected (k r))) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun r ↦ f (run.incumbent (k r)) - run.lb (run.selected (k r)))
          Filter.atTop (nhds 0) := Iff.rfl

/-- Uniform lower-bound gap property: as `Metric.diam M → 0` on bounded nodes intersecting `X`,
`f x - lb M` vanishes uniformly for all `x ∈ M ∩ X`. -/
@[expose] def HasUniformLowerBoundGap {E : Type u} [PseudoMetricSpace E]
    (X : Set E) (f : E → ℝ) (lb : Set E → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ M : Set E, Bornology.IsBounded M → (M ∩ X).Nonempty →
    Metric.diam M < δ → ∀ x ∈ M ∩ X, f x - lb M ≤ ε
@[simp, grind =] theorem hasUniformLowerBoundGap_def {E : Type u} [PseudoMetricSpace E]
    (X : Set E) (f : E → ℝ) (lb : Set E → ℝ) : HasUniformLowerBoundGap X f lb ↔
      ∀ ε > 0, ∃ δ > 0, ∀ M : Set E, Bornology.IsBounded M → (M ∩ X).Nonempty →
        Metric.diam M < δ → ∀ x ∈ M ∩ X, f x - lb M ≤ ε := Iff.rfl

/-- Sampled-incumbent condition: every `M ∈ active k` has `x ∈ M ∩ X` with
`f (incumbent k) ≤ f x`. -/
@[expose] def IsSampledIncumbent {E : Type u} (X : Set E) (f : E → ℝ)
    (run : SpatialBnBRun E) : Prop :=
  ∀ k, ∀ M ∈ run.active k, ∃ x ∈ M ∩ X, f (run.incumbent k) ≤ f x
@[simp, grind =] theorem isSampledIncumbent_def {E : Type u} (X : Set E) (f : E → ℝ)
    (run : SpatialBnBRun E) : IsSampledIncumbent X f run ↔
      ∀ k, ∀ M ∈ run.active k, ∃ x ∈ M ∩ X, f (run.incumbent k) ≤ f x := Iff.rfl

/-- Best-bound selection: whenever `active k` is nonempty, `selected k` achieves `globalLB k`. -/
@[expose] def IsBestBoundSelection {E : Type u} (run : SpatialBnBRun E) : Prop :=
  ∀ k, (run.active k).Nonempty → run.lb (run.selected k) = run.globalLB k
@[simp, grind =] theorem isBestBoundSelection_def {E : Type u} (run : SpatialBnBRun E) :
    IsBestBoundSelection run ↔
      ∀ k, (run.active k).Nonempty → run.lb (run.selected k) = run.globalLB k := Iff.rfl

/-- Horst–Tuy bound-improving selection: either `active` eventually empties, or an element
attaining `globalLB k` is selected infinitely often. -/
@[expose] def IsBoundImprovingSelection {E : Type u} (run : SpatialBnBRun E) : Prop :=
  (∃ k, run.active k = ∅) ∨
    ∃ᶠ k in Filter.atTop, (run.active k).Nonempty ∧ run.lb (run.selected k) = run.globalLB k
@[simp, grind =] theorem isBoundImprovingSelection_def {E : Type u} (run : SpatialBnBRun E) :
    IsBoundImprovingSelection run ↔ (∃ k, run.active k = ∅) ∨ ∃ᶠ k in Filter.atTop,
      (run.active k).Nonempty ∧ run.lb (run.selected k) = run.globalLB k := Iff.rfl

/-- Monotonicity of node lower bounds along nested selected regions. -/
@[expose] def IsNestedMonotoneLB {E : Type u} (run : SpatialBnBRun E) : Prop :=
  ∀ k₁ k₂, k₁ ≤ k₂ → run.selected k₂ ⊆ run.selected k₁ →
    run.lb (run.selected k₁) ≤ run.lb (run.selected k₂)
@[simp, grind =] theorem isNestedMonotoneLB_def {E : Type u} (run : SpatialBnBRun E) :
    IsNestedMonotoneLB run ↔ ∀ k₁ k₂, k₁ ≤ k₂ → run.selected k₂ ⊆ run.selected k₁ →
      run.lb (run.selected k₁) ≤ run.lb (run.selected k₂) := Iff.rfl
theorem IsBestBoundSelection.isBoundImprovingSelection {E : Type u} {run : SpatialBnBRun E}
    (hBest : IsBestBoundSelection run) : IsBoundImprovingSelection run := by
  by_cases hEmpty : ∃ k, run.active k = ∅
  · exact .inl hEmpty
  · push Not at hEmpty; exact .inr (.of_forall fun k ↦ ⟨hEmpty k, hBest k (hEmpty k)⟩)

/-- Uniform lower-bound gap with feasible node sampling and non-fathomed selected lower bounds
(`lb (selected k) ≤ f (incumbent k)`) implies sequential bounding consistency. -/
theorem isConsistentBounding_of_hasUniformLowerBoundGap {E : Type u} [PseudoMetricSpace E]
    {X : Set E} {f : E → ℝ} {run : SpatialBnBRun E} (hValid : IsBranchBoundRun X f run)
    (hAllNonempty : ∀ k, (run.active k).Nonempty)
    (hSelLB : ∀ k, run.lb (run.selected k) ≤ f (run.incumbent k))
    (hGap : HasUniformLowerBoundGap X f run.lb) (hSample : IsSampledIncumbent X f run) :
    IsConsistentBounding f run := fun k _ _ hBdd hDiam ↦ by
  rw [Metric.tendsto_atTop] at hDiam ⊢; intro ε hε
  obtain ⟨δ, hδ, hδSpec⟩ := hGap (ε / 2) (half_pos hε)
  refine (hDiam δ hδ).imp fun R hR r hr ↦ ?_
  have hd : Metric.diam (run.selected (k r)) < δ := by
    have := hR r hr; rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
  obtain ⟨x, hx, _⟩ := hSample (k r) _ (hValid.branch_step (k r) (hAllNonempty (k r))).1
  have := hδSpec (run.selected (k r)) (hBdd r) ⟨x, hx⟩ hd x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hSelLB (k r)))]; linarith
private theorem active_empty_ge {E : Type u} {X : Set E} {f : E → ℝ} {run : SpatialBnBRun E}
    (hV : IsBranchBoundRun X f run) {k₀ : ℕ} (hk₀ : run.active k₀ = ∅) :
    ∀ k ≥ k₀, run.active k = ∅ := fun k hk ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; induction m with
  | zero => simpa using hk₀ | succ m ih => simpa [Nat.add_assoc] using (hV.empty_active _ ih).2

/-- Monotone sandwiching of `fStar = sInf (f '' X)` between `globalLB` and `f (incumbent k)`. -/
theorem spatialBranchBound_sandwich {E : Type u} [TopologicalSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X)
    {f : E → ℝ} (hCont : ContinuousOn f X) {run : SpatialBnBRun E}
    (hValid : IsBranchBoundRun X f run) (k : ℕ) :
    run.globalLB k ≤ run.globalLB (k + 1) ∧ run.globalLB (k + 1) ≤ sInf (f '' X) ∧
      sInf (f '' X) ≤ f (run.incumbent (k + 1)) ∧
        f (run.incumbent (k + 1)) ≤ f (run.incumbent k) := by
  have hB := (hXcomp.image_of_continuousOn hCont).bddBelow
  obtain ⟨xStar, hxStar, hxMin⟩ := hXcomp.exists_isMinOn hXne hCont
  have hfStar : f xStar = sInf (f '' X) := le_antisymm
    (le_csInf (hXne.image f) fun _ ⟨_, hy, h⟩ ↦ h ▸ hxMin hy) (csInf_le hB ⟨_, hxStar, rfl⟩)
  refine ⟨hValid.globalLB_mono k, ?_,
    csInf_le hB ⟨run.incumbent (k + 1), hValid.incumbent_mem (k + 1), rfl⟩,
    hValid.incumbent_antitone k⟩
  rw [← hfStar]; rcases hValid.cover_or_pruned (k + 1) xStar hxStar with ⟨M, hM, hxM⟩ | hp
  · exact (hValid.globalLB_le_lb _ M hM).trans (hValid.lb_le_of_mem _ M hM xStar ⟨hxM, hxStar⟩)
  · exact (hValid.globalLB_le_incumbent _).trans hp

/-! #### Private König Ray Extraction on Step-Parent Trees -/

private def bnbStepPred {E : Type u} (run : SpatialBnBRun E) (k j : ℕ) : Prop :=
  ¬ (run.selected k ∈ run.active j ∧ run.selected k ≠ run.selected j)
private noncomputable def bnbStepParent {E : Type u} (run : SpatialBnBRun E) (k : ℕ) :
    Option ℕ := by
  classical
  let S := (Finset.range k).filter (bnbStepPred run k)
  exact if hS : S.Nonempty then some (S.max' hS) else none
private theorem bnbStepParent_lt {E : Type u} (run : SpatialBnBRun E) {k j : ℕ}
    (hp : bnbStepParent run k = some j) : j < k := by
  classical
  dsimp only [bnbStepParent] at hp; split_ifs at hp with hS
  exact Finset.mem_range.mp (Finset.mem_filter.mp ((Option.some.inj hp) ▸ Finset.max'_mem _ hS)).1
private theorem bnbStepParent_spec {E : Type u} {X : Set E} {f : E → ℝ} {run : SpatialBnBRun E}
    (hV : IsBranchBoundRun X f run) (hNe : ∀ k, (run.active k).Nonempty) {k j : ℕ}
    (hp : bnbStepParent run k = some j) :
    run.selected k ∈ run.active (j + 1) ∧ run.selected k ⊆ run.selected j := by
  classical
  dsimp only [bnbStepParent] at hp; split_ifs at hp with hS
  have hmem := (Option.some.inj hp) ▸ Finset.max'_mem _ hS
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hsucc : run.selected k ∈ run.active (j + 1) := by
    by_cases hjk : j + 1 = k
    · exact hjk ▸ (hV.branch_step k (hNe k)).1
    · by_contra hnot
      have hle := Finset.le_max' _ (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_le_of_ne hlt hjk), show bnbStepPred run k (j + 1) from fun h ↦ hnot h.1⟩)
      rw [Option.some.inj hp] at hle; omega
  exact ⟨hsucc, ((hV.branch_step j (hNe j)).2 _ hsucc).resolve_left (Finset.mem_filter.mp hmem).2⟩
private theorem bnbStepParent_injOn {E : Type u} (run : SpatialBnBRun E) (p : Option ℕ) :
    Set.InjOn run.selected {k : ℕ | bnbStepParent run k = p} := by
  classical
  have hlt : ∀ {a b : ℕ}, a < b → bnbStepParent run a = p → bnbStepParent run b = p →
      run.selected a ≠ run.selected b := fun {a b} hab ha hb heq ↦ by
    have hnot : a ∉ (Finset.range b).filter (bnbStepPred run b) := by
      dsimp only [bnbStepParent] at hb; split_ifs at hb with hS
      · have := bnbStepParent_lt run (hb ▸ ha); intro hm; have := Finset.le_max' _ _ hm; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact Finset.notMem_empty a
    exact (not_not.mp fun hc ↦ hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hab, hc⟩)).2 heq.symm
  intro a ha b hb heq; rcases lt_trichotomy a b with h | rfl | h
  exacts [False.elim (hlt h ha hb heq), rfl, False.elim (hlt h hb ha heq.symm)]
private inductive ParentAnc (parent : ℕ → Option ℕ) : ℕ → ℕ → Prop
  | refl (j : ℕ) : ParentAnc parent j j
  | step {j c g : ℕ} : parent c = some j → ParentAnc parent c g → ParentAnc parent j g
private theorem bnb_konig_ray {E : Type u} {X : Set E} {f : E → ℝ} {run : SpatialBnBRun E}
    (hV : IsBranchBoundRun X f run) (hNe : ∀ k, (run.active k).Nonempty) {P : ℕ → Prop}
    (hPinf : {g : ℕ | P g}.Infinite) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ r, run.selected (φ (r + 1)) ⊆ run.selected (φ r)) ∧
      (∀ r, ∃ g, P g ∧ φ r ≤ g ∧ run.selected g ⊆ run.selected (φ r)) := by
  classical
  let parent := bnbStepParent run
  have hroots : {k : ℕ | parent k = none}.Finite := Set.Finite.of_finite_image
    (f := run.selected) ((run.active 0).finite_toSet.subset fun _ ⟨k, hk, e⟩ ↦ e ▸ by
      by_cases hk0 : k = 0; · exact hk0 ▸ (hV.branch_step 0 (hNe 0)).1
      · change bnbStepParent run k = none at hk; dsimp only [bnbStepParent] at hk
        split_ifs at hk with hS; by_contra hnot
        have hm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0),
          show bnbStepPred run k 0 from fun h ↦ hnot h.1⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hm; exact Finset.notMem_empty 0 hm)
    (bnbStepParent_injOn run none)
  have hchildren : ∀ j : ℕ, {k : ℕ | parent k = some j}.Finite := fun j ↦
    Set.Finite.of_finite_image (f := run.selected) ((run.active (j + 1)).finite_toSet.subset
      fun _ ⟨_, hk, e⟩ ↦ e ▸ (bnbStepParent_spec hV hNe hk).1) (bnbStepParent_injOn run (some j))
  have htrans : ∀ {a b c}, ParentAnc parent a b → ParentAnc parent b c → ParentAnc parent a c :=
    fun h₁ h₂ ↦ by induction h₁ with | refl => exact h₂ | step hp _ ih => exact .step hp (ih h₂)
  have hle : ∀ {a b}, ParentAnc parent a b → a ≤ b := fun h ↦ by induction h with
    | refl => exact le_rfl | step hp _ ih => exact (bnbStepParent_lt run hp).le.trans ih
  have hsub : ∀ {a b}, ParentAnc parent a b → run.selected b ⊆ run.selected a := fun h ↦ by
    induction h with
    | refl => exact Set.Subset.rfl | step hp _ ih => exact ih.trans (bnbStepParent_spec hV hNe hp).2
  let Desc : ℕ → Set ℕ := fun j ↦ {g : ℕ | P g ∧ ParentAnc parent j g}
  have hStep : ∀ j, (Desc j).Infinite → ∃ c, parent c = some j ∧ (Desc c).Infinite := fun j hj ↦ by
    by_contra hnot; push Not at hnot
    refine hj (((hchildren j).biUnion fun c hc ↦ hnot c hc).insert j |>.subset ?_)
    rintro g ⟨hgP, hanc⟩; cases hanc with
    | refl => exact Set.mem_insert _ _
    | step hpc hcg => exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨_, hpc, hgP, hcg⟩)
  have hRoot : ∃ r₀, parent r₀ = none ∧ (Desc r₀).Infinite := by
    have hRA : ∀ g, ∃ r, parent r = none ∧ ParentAnc parent r g := fun g ↦ by
      induction g using Nat.strongRecOn with
      | ind g ih =>
        cases hpg : parent g with
        | none => exact ⟨g, hpg, .refl g⟩
        | some p => obtain ⟨r, hr0, hrg⟩ := ih p (bnbStepParent_lt run hpg)
                    exact ⟨r, hr0, htrans hrg (.step hpg (.refl g))⟩
    by_contra hnot; push Not at hnot
    refine hPinf ((hroots.biUnion fun r hr ↦ hnot r hr).subset fun g hgP ↦ ?_)
    obtain ⟨r, hr0, hanc⟩ := hRA g; exact Set.mem_iUnion₂.mpr ⟨r, hr0, hgP, hanc⟩
  let seq : ℕ → {j : ℕ // (Desc j).Infinite} := Nat.rec ⟨hRoot.choose, hRoot.choose_spec.2⟩
    fun _ cur ↦ let h := hStep cur.1 cur.2; ⟨h.choose, h.choose_spec.2⟩
  refine ⟨fun r ↦ (seq r).1, strictMono_nat_of_lt_succ fun r ↦
      bnbStepParent_lt run (hStep (seq r).1 (seq r).2).choose_spec.1,
    fun r ↦ (bnbStepParent_spec hV hNe (hStep (seq r).1 (seq r).2).choose_spec.1).2, fun r ↦
      let ⟨g, hgP, hanc⟩ := (seq r).2.nonempty; ⟨g, hgP, hle hanc, hsub hanc⟩⟩
private theorem bnb_convergence_of_bound_bridge {E : Type u} [PseudoMetricSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X)
    {f : E → ℝ} (hCont : ContinuousOn f X) {run : SpatialBnBRun E}
    (hValid : IsBranchBoundRun X f run) (hExh : IsExhaustiveSubdivision run)
    (hCons : IsConsistentBounding f run) {P : ℕ → Prop}
    (hP : (∀ k, (run.active k).Nonempty) → {g : ℕ | P g}.Infinite)
    (hBridge : ∀ k₁ k₂, k₁ ≤ k₂ → (run.active k₁).Nonempty → P k₂ →
      run.selected k₂ ⊆ run.selected k₁ → ∃ k', run.lb (run.selected k₁) ≤ run.globalLB k') :
    Filter.Tendsto run.globalLB Filter.atTop (nhds (sInf (f '' X))) ∧
      Filter.Tendsto (fun k ↦ f (run.incumbent k)) Filter.atTop (nhds (sInf (f '' X))) := by
  let fStar := sInf (f '' X)
  have hSw := fun k ↦ spatialBranchBound_sandwich hXne hXcomp hCont hValid k
  have hLB_le : ∀ k, run.globalLB k ≤ fStar := fun k ↦ (hSw k).1.trans (hSw k).2.1
  have hfStar_le : ∀ k, fStar ≤ f (run.incumbent k) := fun k ↦ (hSw k).2.2.1.trans (hSw k).2.2.2
  by_cases hTerm : ∃ k₀, run.active k₀ = ∅
  · obtain ⟨k₀, hk₀⟩ := hTerm
    have heq : ∀ k ≥ k₀, run.globalLB k = fStar ∧ f (run.incumbent k) = fStar := fun k hk ↦
      have hlb := (hValid.empty_active k (active_empty_ge hValid hk₀ k hk)).1
      have hub : f (run.incumbent k) = fStar := le_antisymm (hlb ▸ hLB_le k) (hfStar_le k)
      ⟨hlb.trans hub, hub⟩
    exact ⟨tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ (heq k hk).1,
      tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ (heq k hk).2⟩
  · push Not at hTerm
    obtain ⟨φ, hφ_mono, hφ_sub, hφ_good⟩ := bnb_konig_ray hValid hTerm (hP hTerm)
    let L := ⨆ k, run.globalLB k; let U := ⨅ k, f (run.incumbent k)
    have hLB_bdd : BddAbove (Set.range run.globalLB) := ⟨fStar, Set.forall_mem_range.mpr hLB_le⟩
    have hUB_bdd : BddBelow (Set.range (fun k ↦ f (run.incumbent k))) :=
      ⟨fStar, Set.forall_mem_range.mpr hfStar_le⟩
    have hL_t := tendsto_atTop_ciSup (monotone_nat_of_le_succ hValid.globalLB_mono) hLB_bdd
    have hU_t := tendsto_atTop_ciInf (antitone_nat_of_succ_le hValid.incumbent_antitone) hUB_bdd
    have hUL : U - L ≤ 0 := ge_of_tendsto (hCons φ hφ_mono hφ_sub
      (fun r ↦ hExh.1 (φ r) (hTerm (φ r))) (hExh.2 φ hφ_mono hφ_sub))
      (Filter.Eventually.of_forall fun r ↦ by
        obtain ⟨g, hgP, hle, hsub⟩ := hφ_good r
        obtain ⟨k', hk'⟩ := hBridge (φ r) g hle (hTerm (φ r)) hgP hsub
        linarith [hk'.trans (le_ciSup hLB_bdd k'), ciInf_le hUB_bdd (φ r)])
    have hL_le : L ≤ fStar := ciSup_le hLB_le; have hU_ge : fStar ≤ U := le_ciInf hfStar_le
    rw [show (⨆ k, run.globalLB k) = fStar by change L = fStar; linarith] at hL_t
    rw [show (⨅ k, f (run.incumbent k)) = fStar by change U = fStar; linarith] at hU_t
    exact ⟨hL_t, hU_t⟩

/-- **Horst–Tuy Consistent Convergence Theorem (Best-Bound Selection)**: under best-bound
selection (`lb (selected k) = globalLB k` when active is nonempty), exhaustive subdivision, and
consistent bounding, `globalLB` and `f ∘ incumbent` both converge to `sInf (f '' X)`. -/
theorem spatialBranchBound_bestBound_convergence {E : Type u} [PseudoMetricSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {run : SpatialBnBRun E} (hValid : IsBranchBoundRun X f run) (hExh : IsExhaustiveSubdivision run)
    (hCons : IsConsistentBounding f run) (hBest : IsBestBoundSelection run) :
    Filter.Tendsto run.globalLB Filter.atTop (nhds (sInf (f '' X))) ∧
      Filter.Tendsto (fun k ↦ f (run.incumbent k)) Filter.atTop (nhds (sInf (f '' X))) :=
  bnb_convergence_of_bound_bridge hXne hXcomp hCont hValid hExh hCons (P := fun _ ↦ True)
    (fun _ ↦ Set.infinite_univ) (fun k₁ _ _ hne₁ _ _ ↦ ⟨k₁, (hBest k₁ hne₁).le⟩)

/-- Cluster-point global minimality from convergence of `f ∘ incumbent` to `sInf (f '' X)`. -/
theorem spatialBranchBound_clusterPt_isMinOn {E : Type u} [MetricSpace E]
    {X : Set E} (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {u : ℕ → E} (hMem : ∀ k, u k ∈ X)
    (hTend : Filter.Tendsto (fun k ↦ f (u k)) Filter.atTop (nhds (sInf (f '' X))))
    {xStar : E} (hClust : MapClusterPt xStar Filter.atTop u) : xStar ∈ X ∧ IsMinOn f X xStar := by
  have hB := (hXcomp.image_of_continuousOn hCont).bddBelow
  have hxStar : xStar ∈ X := hXcomp.isClosed.closure_eq ▸ mem_closure_iff_clusterPt.mpr
    (ClusterPt.mono hClust (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hMem)))
  refine ⟨hxStar, fun y hy ↦ (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (csInf_le hB ⟨xStar, hxStar, rfl⟩)) ▸ csInf_le hB ⟨y, hy, rfl⟩⟩
  obtain ⟨δ, hδ, hδS⟩ := Metric.continuousWithinAt_iff.mp (hCont xStar hxStar) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hTend (ε / 2) (half_pos hε)
  obtain ⟨k, hkK, hkB⟩ := Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hClust
    (Metric.ball xStar δ) (Metric.ball_mem_nhds xStar hδ)) K
  have h1 := hδS (hMem k) hkB; have h2 := hK k hkK; rw [Real.dist_eq] at h1 h2
  linarith [abs_lt.mp h1, abs_lt.mp h2]

/-- **Horst–Tuy Consistent Convergence Theorem (Bound-Improving Selection)**: under Horst–Tuy
bound-improving selection, nested monotone lower bounding, exhaustive subdivision, and consistent
bounding, `globalLB` and `f ∘ incumbent` converge to `sInf (f '' X)`, and every cluster point of
`incumbent` belongs to `X` and minimizes `f` on `X`. -/
theorem spatialBranchBound_consistent_convergence {E : Type u} [MetricSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {run : SpatialBnBRun E} (hValid : IsBranchBoundRun X f run) (hExh : IsExhaustiveSubdivision run)
    (hCons : IsConsistentBounding f run) (hImprove : IsBoundImprovingSelection run)
    (hMonoLB : IsNestedMonotoneLB run) :
    Filter.Tendsto run.globalLB Filter.atTop (nhds (sInf (f '' X))) ∧
      Filter.Tendsto (fun k ↦ f (run.incumbent k)) Filter.atTop (nhds (sInf (f '' X))) ∧
      ∀ xStar : E, MapClusterPt xStar Filter.atTop run.incumbent →
        xStar ∈ X ∧ IsMinOn f X xStar := by
  have hConv := bnb_convergence_of_bound_bridge hXne hXcomp hCont hValid hExh hCons
    (P := fun k ↦ (run.active k).Nonempty ∧ run.lb (run.selected k) = run.globalLB k)
    (fun hAll ↦ Set.infinite_of_forall_exists_gt fun n ↦
      let ⟨m, hm, hp⟩ := Filter.frequently_atTop.mp
        (hImprove.resolve_left (by push Not; exact hAll)) (n + 1); ⟨m, hp, hm⟩)
    (fun k₁ k₂ hle _ ⟨_, hgl⟩ hsub ↦ ⟨k₂, (hMonoLB k₁ k₂ hle hsub).trans_eq hgl⟩)
  exact ⟨hConv.1, hConv.2, fun xStar hClust ↦
    spatialBranchBound_clusterPt_isMinOn hXcomp hCont hValid.incumbent_mem hConv.2 hClust⟩

/-- Finite `ε`-global optimality: under `spatialBranchBound_consistent_convergence`, for any
`ε > 0` there is `k` with `f (incumbent k) - globalLB k ≤ ε` and
`f (incumbent k) ≤ sInf (f '' X) + ε`. -/
theorem spatialBranchBound_finite_eps_optimal {E : Type u} [MetricSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {run : SpatialBnBRun E} (hValid : IsBranchBoundRun X f run) (hExh : IsExhaustiveSubdivision run)
    (hCons : IsConsistentBounding f run) (hImprove : IsBoundImprovingSelection run)
    (hMonoLB : IsNestedMonotoneLB run) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (run.incumbent k) - run.globalLB k ≤ ε ∧ f (run.incumbent k) ≤ sInf (f '' X) + ε := by
  obtain ⟨hL, hU, -⟩ := spatialBranchBound_consistent_convergence
    hXne hXcomp hCont hValid hExh hCons hImprove hMonoLB
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hU (ε / 2) (half_pos hε)
  have h1 := hK₁ (max K₁ K₂) (le_max_left _ _); have h2 := hK₂ (max K₁ K₂) (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  exact ⟨max K₁ K₂, by linarith [abs_lt.mp h1, abs_lt.mp h2], by linarith [abs_lt.mp h2]⟩

/-- Existence of a global-minimizing cluster point of `run.incumbent` on compact `X`. -/
theorem spatialBranchBound_exists_clusterPt_isMinOn {E : Type u} [MetricSpace E]
    {X : Set E} (hXne : X.Nonempty) (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {run : SpatialBnBRun E} (hValid : IsBranchBoundRun X f run) (hExh : IsExhaustiveSubdivision run)
    (hCons : IsConsistentBounding f run) (hImprove : IsBoundImprovingSelection run)
    (hMonoLB : IsNestedMonotoneLB run) :
    ∃ xStar ∈ X, MapClusterPt xStar Filter.atTop run.incumbent ∧ IsMinOn f X xStar := by
  obtain ⟨-, -, hClust⟩ := spatialBranchBound_consistent_convergence
    hXne hXcomp hCont hValid hExh hCons hImprove hMonoLB
  obtain ⟨xStar, hxStar, hmap⟩ := hXcomp.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hValid.incumbent_mem))
  exact ⟨xStar, hxStar, hmap, (hClust xStar hmap).2⟩

/-- Cantor intersection global-minimizer theorem along any nested exhaustive sequence `M r` of
bounded closed sets with `(M r ∩ X).Nonempty`, `lb (M r) ≤ fStar`, and `f (x r) - lb (M r) → 0`. -/
theorem spatialBranchBound_cantor_intersection {E : Type u} [MetricSpace E]
    {X : Set E} (hXcomp : IsCompact X) {f : E → ℝ} (hCont : ContinuousOn f X)
    {M : ℕ → Set E} (hClosed : ∀ r, IsClosed (M r)) (hBdd : ∀ r, Bornology.IsBounded (M r))
    (hNested : ∀ r, M (r + 1) ⊆ M r) (hNe : ∀ r, (M r ∩ X).Nonempty)
    (hDiam : Filter.Tendsto (fun r ↦ Metric.diam (M r)) Filter.atTop (nhds 0))
    {lb : Set E → ℝ} (hLbLe : ∀ r, lb (M r) ≤ sInf (f '' X)) {x : ℕ → E}
    (hxMem : ∀ r, x r ∈ M r ∩ X)
    (hGap : Filter.Tendsto (fun r ↦ f (x r) - lb (M r)) Filter.atTop (nhds 0)) :
    ∃ xBar : E, (⋂ r, M r ∩ X) = {xBar} ∧ xBar ∈ X ∧
      Filter.Tendsto x Filter.atTop (nhds xBar) ∧ IsMinOn f X xBar := by
  obtain ⟨xBar, hxBar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun r ↦ M r ∩ X) (fun r _ ⟨hM, hX⟩ ↦ ⟨hNested r hM, hX⟩) hNe
    (hXcomp.inter_left (hClosed 0)) (fun r ↦ (hClosed r).inter hXcomp.isClosed)
  have hxm : ∀ r, xBar ∈ M r ∩ X := Set.mem_iInter.mp hxBar
  have hdl : ∀ {ε}, 0 < ε → ∃ R, ∀ r ≥ R, Metric.diam (M r) < ε := fun hε ↦
    (Metric.tendsto_atTop.mp hDiam _ hε).imp fun R hR r hr ↦ by
      have := hR r hr; rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
  have hxt : Filter.Tendsto x Filter.atTop (nhds xBar) := Metric.tendsto_atTop.mpr fun ε hε ↦
    (hdl hε).imp fun R hR r hr ↦ (Metric.dist_le_diam_of_mem (hBdd r) (hxMem r).1 (hxm r).1
      ).trans_lt (hR r hr)
  have hB := (hXcomp.image_of_continuousOn hCont).bddBelow
  have hfs : Filter.Tendsto (fun r ↦ f (x r)) Filter.atTop (nhds (sInf (f '' X))) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ (Metric.tendsto_atTop.mp hGap ε hε).imp fun R hR r hr ↦ by
      have hg := hR r hr; rw [Real.dist_eq, sub_zero] at hg
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hB ⟨x r, (hxMem r).2, rfl⟩))]
      linarith [hLbLe r, (le_abs_self (f (x r) - lb (M r))).trans_lt hg]
  have hfe := tendsto_nhds_unique ((hCont xBar (hxm 0).2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hxt, Filter.Eventually.of_forall fun r ↦ (hxMem r).2⟩)) hfs
  refine ⟨xBar, ?_, (hxm 0).2, hxt, fun y hy ↦ hfe ▸ csInf_le hB ⟨y, hy, rfl⟩⟩
  ext y; refine ⟨fun hy ↦ eq_of_forall_dist_le fun ε hε ↦ ?_, fun hy ↦ hy ▸ hxBar⟩
  obtain ⟨R, hR⟩ := hdl hε; exact (Metric.dist_le_diam_of_mem (hBdd R) (Set.mem_iInter.mp hy R).1
    (hxm R).1).trans (hR R le_rfl).le

end HorstTuySpatialBnB

/-! ### 5. Two-Dimensional Box Bisection, McCormick Lower Bounds, and Witnesses -/

section BoxBisectionAndWitnesses

/-- Canonical two-dimensional closed interval box, re-exporting `NumericalAnalysis.Box2D`. -/
abbrev Box2D := NumericalAnalysis.Box2D
/-- Closed product set `Set.Icc xL xU ×ˢ Set.Icc yL yU` represented by a `Box2D`. -/
abbrev Box2D.toSet := NumericalAnalysis.Box2D.toSet
/-- Construct a `Box2D` from coordinate bounds `xL ≤ xU` and `yL ≤ yU`. -/
@[expose] def Box2D.mkBounds (xL xU yL yU : ℝ) (hx : xL ≤ xU) (hy : yL ≤ yU) : Box2D :=
  ⟨⟨xL, xU, hx⟩, ⟨yL, yU, hy⟩⟩
/-- Lower `x`-endpoint of `B`. -/ @[expose] def Box2D.xL (B : Box2D) : ℝ := B.x.lo
/-- Upper `x`-endpoint of `B`. -/ @[expose] def Box2D.xU (B : Box2D) : ℝ := B.x.hi
/-- Lower `y`-endpoint of `B`. -/ @[expose] def Box2D.yL (B : Box2D) : ℝ := B.y.lo
/-- Upper `y`-endpoint of `B`. -/ @[expose] def Box2D.yU (B : Box2D) : ℝ := B.y.hi
/-- Width `xU - xL`. -/ @[expose] noncomputable def Box2D.width (B : Box2D) : ℝ := B.x.wid
/-- Height `yU - yL`. -/ @[expose] noncomputable def Box2D.height (B : Box2D) : ℝ := B.y.wid
/-- Sup-norm diameter `max width height`. -/
@[expose] noncomputable def Box2D.longestEdge (B : Box2D) : ℝ := B.wid
/-- Box area `width * height`. -/
@[expose] noncomputable def Box2D.area (B : Box2D) : ℝ := Box2D.width B * Box2D.height B
/-- Quadratic McCormick relaxation gap `area / 4` on `B`. -/
@[expose] noncomputable def Box2D.mccormickGap (B : Box2D) : ℝ := Box2D.area B / 4
@[simp] theorem Box2D.xL_mkBounds (xL xU yL yU : ℝ) (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Box2D.xL (Box2D.mkBounds xL xU yL yU hx hy) = xL := rfl
@[simp] theorem Box2D.xU_mkBounds (xL xU yL yU : ℝ) (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Box2D.xU (Box2D.mkBounds xL xU yL yU hx hy) = xU := rfl
@[simp] theorem Box2D.yL_mkBounds (xL xU yL yU : ℝ) (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Box2D.yL (Box2D.mkBounds xL xU yL yU hx hy) = yL := rfl
@[simp] theorem Box2D.yU_mkBounds (xL xU yL yU : ℝ) (hx : xL ≤ xU) (hy : yL ≤ yU) :
    Box2D.yU (Box2D.mkBounds xL xU yL yU hx hy) = yU := rfl
@[simp] theorem Box2D.width_def (B : Box2D) : Box2D.width B = Box2D.xU B - Box2D.xL B :=
  B.x.wid_def
@[simp] theorem Box2D.height_def (B : Box2D) : Box2D.height B = Box2D.yU B - Box2D.yL B :=
  B.y.wid_def
@[simp] theorem Box2D.longestEdge_def (B : Box2D) :
    Box2D.longestEdge B = Max.max (Box2D.width B) (Box2D.height B) := B.wid_eq_max_wid
@[simp] theorem Box2D.area_def (B : Box2D) : Box2D.area B = Box2D.width B * Box2D.height B := rfl
@[simp] theorem Box2D.mccormickGap_def (B : Box2D) : Box2D.mccormickGap B = Box2D.area B / 4 := rfl
theorem Box2D.toSet_eq_Icc (B : Box2D) :
    Box2D.toSet B = Set.Icc (Box2D.xL B) (Box2D.xU B) ×ˢ Set.Icc (Box2D.yL B) (Box2D.yU B) := by
  rw [Box2D.toSet, NumericalAnalysis.Box2D.toSet_def,
    NumericalAnalysis.RealInterval.toSet_def, NumericalAnalysis.RealInterval.toSet_def]; rfl
theorem Box2D.width_nonneg (B : Box2D) : 0 ≤ Box2D.width B := B.x.wid_nonneg
theorem Box2D.height_nonneg (B : Box2D) : 0 ≤ Box2D.height B := B.y.wid_nonneg
theorem Box2D.longestEdge_nonneg (B : Box2D) : 0 ≤ Box2D.longestEdge B := B.wid_nonneg
theorem Box2D.area_nonneg (B : Box2D) : 0 ≤ Box2D.area B :=
  mul_nonneg B.width_nonneg B.height_nonneg
theorem Box2D.mccormickGap_nonneg (B : Box2D) : 0 ≤ Box2D.mccormickGap B :=
  div_nonneg B.area_nonneg (by norm_num)
theorem Box2D.isCompact_toSet (B : Box2D) : IsCompact (Box2D.toSet B) :=
  NumericalAnalysis.Box2D.isCompact_toSet B
theorem Box2D.isClosed_toSet (B : Box2D) : IsClosed (Box2D.toSet B) := B.isCompact_toSet.isClosed
theorem Box2D.isBounded_toSet (B : Box2D) : Bornology.IsBounded (Box2D.toSet B) :=
  B.isCompact_toSet.isBounded
theorem Box2D.nonempty_toSet (B : Box2D) : (Box2D.toSet B).Nonempty :=
  NumericalAnalysis.Box2D.nonempty_toSet B

/-- Exact diameter identity on `ℝ × ℝ`: `Metric.diam (Box2D.toSet B) = Box2D.longestEdge B`. -/
theorem Box2D.diam_toSet_eq_longestEdge (B : Box2D) :
    Metric.diam (Box2D.toSet B) = Box2D.longestEdge B := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le B.longestEdge_nonneg fun p hp q hq ↦ ?_) ?_
  · rw [Box2D.toSet_eq_Icc] at hp hq; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Box2D.longestEdge_def, Box2D.width_def, Box2D.height_def]
    exact max_le_max (abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.1,
      hq.1.2]⟩) (abs_sub_le_iff.mpr ⟨by linarith [hp.2.2, hq.2.1], by linarith [hp.2.1, hq.2.2]⟩)
  · have hlo : (B.x.lo, B.y.lo) ∈ Box2D.toSet B :=
      Box2D.toSet_eq_Icc B ▸ ⟨⟨le_rfl, B.x.le⟩, ⟨le_rfl, B.y.le⟩⟩
    have hhi : (B.x.hi, B.y.hi) ∈ Box2D.toSet B :=
      Box2D.toSet_eq_Icc B ▸ ⟨⟨B.x.le, le_rfl⟩, ⟨B.y.le, le_rfl⟩⟩
    exact (show Box2D.longestEdge B = dist (B.x.lo, B.y.lo) (B.x.hi, B.y.hi) by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Box2D.longestEdge_def, Box2D.width_def,
        Box2D.height_def, abs_sub_comm, abs_sub_comm B.y.lo,
        abs_of_nonneg (sub_nonneg.mpr B.x.le), abs_of_nonneg (sub_nonneg.mpr B.y.le)]; rfl) ▸
      Metric.dist_le_diam_of_mem B.isBounded_toSet hlo hhi
theorem Box2D.toSet_injective : Function.Injective Box2D.toSet := by
  intro ⟨⟨x₁, X₁, hx₁⟩, ⟨y₁, Y₁, hy₁⟩⟩ ⟨⟨x₂, X₂, hx₂⟩, ⟨y₂, Y₂, hy₂⟩⟩ h
  have e1 := (Set.Icc_eq_Icc_iff hx₁).mp (by
    simpa only [Box2D.toSet, NumericalAnalysis.Box2D.toSet_def,
      NumericalAnalysis.RealInterval.toSet_def, Set.fst_image_prod _ (Set.nonempty_Icc.mpr hy₁),
      Set.fst_image_prod _ (Set.nonempty_Icc.mpr hy₂)] using congrArg (Prod.fst '' ·) h)
  have e2 := (Set.Icc_eq_Icc_iff hy₁).mp (by
    simpa only [Box2D.toSet, NumericalAnalysis.Box2D.toSet_def,
      NumericalAnalysis.RealInterval.toSet_def, Set.snd_image_prod (Set.nonempty_Icc.mpr hx₁) _,
      Set.snd_image_prod (Set.nonempty_Icc.mpr hx₂) _] using congrArg (Prod.snd '' ·) h)
  cases e1.1; cases e1.2; cases e2.1; cases e2.2; rfl
private noncomputable def bisectChild (right : Bool) (B : Box2D) : Box2D := by
  classical
  have hxm := NumericalAnalysis.RealInterval.mid_def B.x ▸
    show B.x.lo ≤ (B.x.lo + B.x.hi) / 2 ∧ (B.x.lo + B.x.hi) / 2 ≤ B.x.hi from
      ⟨by linarith [B.x.le], by linarith [B.x.le]⟩
  have hym := NumericalAnalysis.RealInterval.mid_def B.y ▸
    show B.y.lo ≤ (B.y.lo + B.y.hi) / 2 ∧ (B.y.lo + B.y.hi) / 2 ≤ B.y.hi from
      ⟨by linarith [B.y.le], by linarith [B.y.le]⟩
  exact if Box2D.height B ≤ Box2D.width B then
    if right then Box2D.mkBounds B.x.mid B.x.hi B.y.lo B.y.hi hxm.2 B.y.le
    else Box2D.mkBounds B.x.lo B.x.mid B.y.lo B.y.hi hxm.1 B.y.le
  else if right then Box2D.mkBounds B.x.lo B.x.hi B.y.mid B.y.hi B.x.le hym.2
    else Box2D.mkBounds B.x.lo B.x.hi B.y.lo B.y.mid B.x.le hym.1

/-- Left child obtained by bisecting the longest edge of `B`. -/
noncomputable def bisectBoxLeft (B : Box2D) : Box2D := bisectChild false B
/-- Right child obtained by bisecting the longest edge of `B`. -/
noncomputable def bisectBoxRight (B : Box2D) : Box2D := bisectChild true B
theorem bisectBoxLeft_xL (B : Box2D) : Box2D.xL (bisectBoxLeft B) = Box2D.xL B := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
theorem bisectBoxLeft_xU_of_le {B : Box2D} (h : Box2D.height B ≤ Box2D.width B) :
    Box2D.xU (bisectBoxLeft B) = (Box2D.xL B + Box2D.xU B) / 2 := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs
  simp [Box2D.xU, Box2D.xL, Box2D.mkBounds, NumericalAnalysis.RealInterval.mid_def]
theorem bisectBoxLeft_xU_of_lt {B : Box2D} (h : Box2D.width B < Box2D.height B) :
    Box2D.xU (bisectBoxLeft B) = Box2D.xU B := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs with hc
  · exact absurd (hc.trans_lt h) (lt_irrefl _)
  · rfl
theorem bisectBoxLeft_yL (B : Box2D) : Box2D.yL (bisectBoxLeft B) = Box2D.yL B := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
theorem bisectBoxLeft_yU_of_le {B : Box2D} (h : Box2D.height B ≤ Box2D.width B) :
    Box2D.yU (bisectBoxLeft B) = Box2D.yU B := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs; rfl
theorem bisectBoxLeft_yU_of_lt {B : Box2D} (h : Box2D.width B < Box2D.height B) :
    Box2D.yU (bisectBoxLeft B) = (Box2D.yL B + Box2D.yU B) / 2 := by
  simp only [bisectBoxLeft, bisectChild, Bool.false_eq_true, ↓reduceIte]; split_ifs with hc
  · exact absurd (hc.trans_lt h) (lt_irrefl _)
  · simp [Box2D.yU, Box2D.yL, Box2D.mkBounds, NumericalAnalysis.RealInterval.mid_def]
theorem bisectBoxRight_xL_of_le {B : Box2D} (h : Box2D.height B ≤ Box2D.width B) :
    Box2D.xL (bisectBoxRight B) = (Box2D.xL B + Box2D.xU B) / 2 := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs
  simp [Box2D.xL, Box2D.xU, Box2D.mkBounds, NumericalAnalysis.RealInterval.mid_def]
theorem bisectBoxRight_xL_of_lt {B : Box2D} (h : Box2D.width B < Box2D.height B) :
    Box2D.xL (bisectBoxRight B) = Box2D.xL B := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs with hc
  · exact absurd (hc.trans_lt h) (lt_irrefl _)
  · rfl
theorem bisectBoxRight_xU (B : Box2D) : Box2D.xU (bisectBoxRight B) = Box2D.xU B := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs <;> rfl
theorem bisectBoxRight_yL_of_le {B : Box2D} (h : Box2D.height B ≤ Box2D.width B) :
    Box2D.yL (bisectBoxRight B) = Box2D.yL B := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs; rfl
theorem bisectBoxRight_yL_of_lt {B : Box2D} (h : Box2D.width B < Box2D.height B) :
    Box2D.yL (bisectBoxRight B) = (Box2D.yL B + Box2D.yU B) / 2 := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs with hc
  · exact absurd (hc.trans_lt h) (lt_irrefl _)
  · simp [Box2D.yL, Box2D.yU, Box2D.mkBounds, NumericalAnalysis.RealInterval.mid_def]
theorem bisectBoxRight_yU (B : Box2D) : Box2D.yU (bisectBoxRight B) = Box2D.yU B := by
  simp only [bisectBoxRight, bisectChild, ↓reduceIte]; split_ifs <;> rfl
private theorem bisectChild_toSet_subset (right : Bool) (B : Box2D) :
    Box2D.toSet (bisectChild right B) ⊆ Box2D.toSet B := by
  classical
  intro ⟨x, y⟩ hm; rw [Box2D.toSet_eq_Icc] at hm ⊢
  cases right <;> by_cases hhw : Box2D.height B ≤ Box2D.width B <;> simp only [bisectChild, hhw,
    ↓reduceIte, Bool.false_eq_true, Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU, Box2D.mkBounds,
    NumericalAnalysis.RealInterval.mid_def] at hm ⊢ <;> exact ⟨⟨by linarith [B.x.le, hm.1.1],
      by linarith [B.x.le, hm.1.2]⟩, ⟨by linarith [B.y.le, hm.2.1], by linarith [B.y.le, hm.2.2]⟩⟩
theorem bisectBoxLeft_toSet_subset (B : Box2D) :
    Box2D.toSet (bisectBoxLeft B) ⊆ Box2D.toSet B := bisectChild_toSet_subset false B
theorem bisectBoxRight_toSet_subset (B : Box2D) :
    Box2D.toSet (bisectBoxRight B) ⊆ Box2D.toSet B := bisectChild_toSet_subset true B
theorem toSet_bisectBox_union (B : Box2D) :
    Box2D.toSet (bisectBoxLeft B) ∪ Box2D.toSet (bisectBoxRight B) = Box2D.toSet B := by
  classical
  refine Set.Subset.antisymm (Set.union_subset (bisectBoxLeft_toSet_subset B)
    (bisectBoxRight_toSet_subset B)) fun ⟨x, y⟩ hm ↦ ?_
  rw [Box2D.toSet_eq_Icc] at hm; simp only [Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU] at hm
  by_cases hhw : Box2D.height B ≤ Box2D.width B <;>
    simp only [bisectBoxLeft, bisectBoxRight, bisectChild, hhw, ↓reduceIte, Bool.false_eq_true]
  · rcases le_total x B.x.mid with h | h <;> [left; right] <;> simp only [Box2D.toSet_eq_Icc,
      Box2D.xL_mkBounds, Box2D.xU_mkBounds, Box2D.yL_mkBounds, Box2D.yU_mkBounds]
    exacts [⟨⟨hm.1.1, h⟩, hm.2⟩, ⟨⟨h, hm.1.2⟩, hm.2⟩]
  · rcases le_total y B.y.mid with h | h <;> [left; right] <;> simp only [Box2D.toSet_eq_Icc,
      Box2D.xL_mkBounds, Box2D.xU_mkBounds, Box2D.yL_mkBounds, Box2D.yU_mkBounds]
    exacts [⟨hm.1, ⟨hm.2.1, h⟩⟩, ⟨hm.1, ⟨h, hm.2.2⟩⟩]
private theorem width_height_bisectChild (right : Bool) (B : Box2D) :
    (Box2D.height B ≤ Box2D.width B → Box2D.width (bisectChild right B) = Box2D.width B / 2 ∧
      Box2D.height (bisectChild right B) = Box2D.height B) ∧
    (Box2D.width B < Box2D.height B → Box2D.width (bisectChild right B) = Box2D.width B ∧
      Box2D.height (bisectChild right B) = Box2D.height B / 2) := by
  classical
  cases right <;> by_cases hhw : Box2D.height B ≤ Box2D.width B <;> constructor <;> intro h
  all_goals first | exact absurd h hhw | exact absurd h (not_lt.mpr hhw) |
    (simp only [bisectChild, hhw, ↓reduceIte, Bool.false_eq_true]
     simp only [Box2D.width_def, Box2D.height_def, Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU,
       Box2D.mkBounds, NumericalAnalysis.RealInterval.mid_def]
     first | exact ⟨by ring, trivial⟩ | exact ⟨trivial, by ring⟩)
private theorem width_height_bisect {A A' : Box2D}
    (h : A' = bisectBoxLeft A ∨ A' = bisectBoxRight A) :
    (Box2D.height A ≤ Box2D.width A → Box2D.width A' = Box2D.width A / 2 ∧
      Box2D.height A' = Box2D.height A) ∧
    (Box2D.width A < Box2D.height A → Box2D.width A' = Box2D.width A ∧
      Box2D.height A' = Box2D.height A / 2) :=
  h.elim (· ▸ width_height_bisectChild false A) (· ▸ width_height_bisectChild true A)
private theorem area_bisectChild (right : Bool) (B : Box2D) :
    Box2D.area (bisectChild right B) = Box2D.area B / 2 := by
  simp only [Box2D.area_def]; rcases le_or_gt (Box2D.height B) (Box2D.width B) with h | h
  · obtain ⟨hw, hh⟩ := (width_height_bisectChild right B).1 h; rw [hw, hh]; ring
  · obtain ⟨hw, hh⟩ := (width_height_bisectChild right B).2 h; rw [hw, hh]; ring
theorem area_bisectBoxLeft (B : Box2D) : Box2D.area (bisectBoxLeft B) = Box2D.area B / 2 :=
  area_bisectChild false B
theorem area_bisectBoxRight (B : Box2D) : Box2D.area (bisectBoxRight B) = Box2D.area B / 2 :=
  area_bisectChild true B
theorem mccormickGap_bisectBoxLeft (B : Box2D) :
    Box2D.mccormickGap (bisectBoxLeft B) = Box2D.mccormickGap B / 2 := by
  simp only [Box2D.mccormickGap_def, area_bisectBoxLeft]; ring
theorem mccormickGap_bisectBoxRight (B : Box2D) :
    Box2D.mccormickGap (bisectBoxRight B) = Box2D.mccormickGap B / 2 := by
  simp only [Box2D.mccormickGap_def, area_bisectBoxRight]; ring
theorem longestEdge_bisectBox_le {B B' : Box2D}
    (h : B' = bisectBoxLeft B ∨ B' = bisectBoxRight B) :
    Box2D.longestEdge B' ≤ Box2D.longestEdge B := by
  simp only [Box2D.longestEdge_def]; rcases le_or_gt (Box2D.height B) (Box2D.width B) with h1 | h2
  · obtain ⟨hw, hh⟩ := (width_height_bisect h).1 h1; rw [hw, hh]
    exact max_le (by linarith [B.width_nonneg, le_max_left B.width B.height]) (le_max_right _ _)
  · obtain ⟨hw, hh⟩ := (width_height_bisect h).2 h2; rw [hw, hh]
    exact max_le (le_max_left _ _) (by linarith [B.height_nonneg, le_max_right B.width B.height])

/-- Any two consecutive longest-edge bisection steps halve the longest edge length. -/
theorem longestEdge_twoStep_bisect_le {B B₁ B₂ : Box2D}
    (h₁ : B₁ = bisectBoxLeft B ∨ B₁ = bisectBoxRight B)
    (h₂ : B₂ = bisectBoxLeft B₁ ∨ B₂ = bisectBoxRight B₁) :
    Box2D.longestEdge B₂ ≤ Box2D.longestEdge B / 2 := by
  simp only [Box2D.longestEdge_def]
  rcases le_or_gt (Box2D.height B) (Box2D.width B) with hB | hB <;>
    [obtain ⟨hw₁, hh₁⟩ := (width_height_bisect h₁).1 hB;
     obtain ⟨hw₁, hh₁⟩ := (width_height_bisect h₁).2 hB] <;>
    rcases le_or_gt (Box2D.height B₁) (Box2D.width B₁) with hB₁ | hB₁ <;>
    [obtain ⟨hw₂, hh₂⟩ := (width_height_bisect h₂).1 hB₁;
     obtain ⟨hw₂, hh₂⟩ := (width_height_bisect h₂).2 hB₁;
     obtain ⟨hw₂, hh₂⟩ := (width_height_bisect h₂).1 hB₁;
     obtain ⟨hw₂, hh₂⟩ := (width_height_bisect h₂).2 hB₁] <;>
    (rw [hw₂, hh₂, hw₁, hh₁]; exact max_le
      (by linarith [B.width_nonneg, B.height_nonneg, le_max_left B.width B.height,
        le_max_right B.width B.height])
      (by linarith [B.width_nonneg, B.height_nonneg, le_max_left B.width B.height,
        le_max_right B.width B.height]))

/-- Reflexive-transitive closure of longest-edge bisection on `Box2D`. -/
inductive BisectDesc : Box2D → Box2D → Prop
  | refl (B : Box2D) : BisectDesc B B
  | child {C B A : Box2D} : BisectDesc C B → (B = bisectBoxLeft A ∨ B = bisectBoxRight A) →
      BisectDesc C A

/-- Strict descendant relation: `C` lies inside a left or right bisection child of `A`. -/
@[expose] def StrictBisectDesc (C A : Box2D) : Prop :=
  ∃ B, (B = bisectBoxLeft A ∨ B = bisectBoxRight A) ∧ BisectDesc C B
theorem BisectDesc.step_child {D C A : Box2D} (hDC : D = bisectBoxLeft C ∨ D = bisectBoxRight C) :
    BisectDesc C A → BisectDesc D A
  | .refl _ => .child (.refl D) hDC | .child hCB hBA => .child (hCB.step_child hDC) hBA
theorem StrictBisectDesc.step_child {D C A : Box2D}
    (hDC : D = bisectBoxLeft C ∨ D = bisectBoxRight C) : StrictBisectDesc C A → StrictBisectDesc D A
  | ⟨B, hBA, hCB⟩ => ⟨B, hBA, hCB.step_child hDC⟩
theorem BisectDesc.toSet_subset {C A : Box2D} : BisectDesc C A → Box2D.toSet C ⊆ Box2D.toSet A
  | .refl _ => Set.Subset.rfl
  | .child hCB (.inl rfl) => hCB.toSet_subset.trans (bisectBoxLeft_toSet_subset _)
  | .child hCB (.inr rfl) => hCB.toSet_subset.trans (bisectBoxRight_toSet_subset _)
theorem BisectDesc.area_le {C A : Box2D} : BisectDesc C A → Box2D.area C ≤ Box2D.area A
  | .refl _ => le_rfl
  | .child hCB (.inl rfl) => hCB.area_le.trans (by
      rw [area_bisectBoxLeft]; linarith [A.area_nonneg])
  | .child hCB (.inr rfl) => hCB.area_le.trans (by
      rw [area_bisectBoxRight]; linarith [A.area_nonneg])
theorem BisectDesc.longestEdge_le {C A : Box2D} :
    BisectDesc C A → Box2D.longestEdge C ≤ Box2D.longestEdge A
  | .refl _ => le_rfl | .child hCB hBA => hCB.longestEdge_le.trans (longestEdge_bisectBox_le hBA)
theorem BisectDesc.mccormickGap_le {C A : Box2D} (h : BisectDesc C A) :
    Box2D.mccormickGap C ≤ Box2D.mccormickGap A := by
  simp only [Box2D.mccormickGap_def]; linarith [h.area_le]
theorem StrictBisectDesc.area_le_half {C A : Box2D} :
    StrictBisectDesc C A → Box2D.area C ≤ Box2D.area A / 2
  | ⟨_, .inl rfl, hCB⟩ => hCB.area_le.trans_eq (area_bisectBoxLeft A)
  | ⟨_, .inr rfl, hCB⟩ => hCB.area_le.trans_eq (area_bisectBoxRight A)
theorem StrictBisectDesc.mccormickGap_le_half {C A : Box2D} (h : StrictBisectDesc C A) :
    Box2D.mccormickGap C ≤ Box2D.mccormickGap A / 2 := by
  simp only [Box2D.mccormickGap_def]; linarith [h.area_le_half]
theorem StrictBisectDesc.longestEdge_le_half_two {D C A : Box2D}
    (hDC : StrictBisectDesc D C) (hCA : StrictBisectDesc C A) :
    Box2D.longestEdge D ≤ Box2D.longestEdge A / 2 := by
  obtain ⟨B₁, hB₁A, hCB₁⟩ := hCA; obtain ⟨B₂, hB₂C, hDB₂⟩ := hDC; cases hCB₁ with
  | refl => exact hDB₂.longestEdge_le.trans (longestEdge_twoStep_bisect_le hB₁A hB₂C)
  | child hCB' hB'B₁ => exact ((hDB₂.longestEdge_le.trans (longestEdge_bisectBox_le hB₂C)).trans
      hCB'.longestEdge_le).trans (longestEdge_twoStep_bisect_le hB₁A hB'B₁)

/-- Along any strictly descending chain of bisection boxes, `Metric.diam (Box2D.toSet (B r))`
converges to `0`. -/
theorem tendsto_diam_bisectChain {B : ℕ → Box2D}
    (hChain : ∀ r, StrictBisectDesc (B (r + 1)) (B r)) :
    Filter.Tendsto (fun r ↦ Metric.diam (Box2D.toSet (B r))) Filter.atTop (nhds 0) := by
  have hAll : ∀ n, Box2D.longestEdge (B n) ≤ (1 / 2 : ℝ) ^ (n / 2) * Box2D.longestEdge (B 0) := by
    intro n; induction n using Nat.strongRecOn with | ind n ih => match n with
      | 0 => simp
      | 1 => obtain ⟨B', hB', h1⟩ := hChain 0
             simpa using h1.longestEdge_le.trans (longestEdge_bisectBox_le hB')
      | m + 2 => have h2 := (hChain (m + 1)).longestEdge_le_half_two (hChain m); have hih := ih m
                   (by omega); rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ']; linarith
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_const (Box2D.longestEdge (B 0))
  rw [zero_mul] at htend; simp_rw [Box2D.diam_toSet_eq_longestEdge]
  exact squeeze_zero (fun n ↦ (B n).longestEdge_nonneg) hAll
    (htend.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun n hn ↦ by omega⟩))

/-- Along any strictly descending chain of bisection boxes, the McCormick relaxation gap
`Box2D.mccormickGap (B r)` converges to `0`. -/
theorem tendsto_mccormickGap_bisectChain {B : ℕ → Box2D}
    (hChain : ∀ r, StrictBisectDesc (B (r + 1)) (B r)) :
    Filter.Tendsto (fun r ↦ Box2D.mccormickGap (B r)) Filter.atTop (nhds 0) := by
  have hBound : ∀ r, Box2D.mccormickGap (B r) ≤ (1 / 2 : ℝ) ^ r * Box2D.mccormickGap (B 0) := by
    intro r; induction r with
    | zero => simp | succ r ih => rw [pow_succ']; linarith [(hChain r).mccormickGap_le_half]
  exact squeeze_zero (fun r ↦ (B r).mccormickGap_nonneg) hBound (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (Box2D.mccormickGap (B 0)))

/-! #### 6C. McCormick Set Lower Bounds and Uniform Gap Property -/

/-- Coordinatewise bounding box `(xInf, xSup, yInf, ySup)` of a subset `M ⊆ ℝ × ℝ`. -/
@[expose] noncomputable def mccormickSetBox (M : Set (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  (sInf (Prod.fst '' M), sSup (Prod.fst '' M), sInf (Prod.snd '' M), sSup (Prod.snd '' M))
theorem mccormickSetBox_def (M : Set (ℝ × ℝ)) : mccormickSetBox M =
    (sInf (Prod.fst '' M), sSup (Prod.fst '' M), sInf (Prod.snd '' M), sSup (Prod.snd '' M)) := rfl

/-- Pointwise McCormick bilinear relaxation plus `g` on the bounding box of `M`. -/
@[expose] noncomputable def mccormickSetFun (g : ℝ × ℝ → ℝ) (M : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  let b := mccormickSetBox M; mccormickUnder b.1 b.2.1 b.2.2.1 b.2.2.2 p.1 p.2 + g p
theorem mccormickSetFun_def (g : ℝ × ℝ → ℝ) (M : Set (ℝ × ℝ)) (p : ℝ × ℝ) : mccormickSetFun g M p =
    let b := mccormickSetBox M; mccormickUnder b.1 b.2.1 b.2.2.1 b.2.2.2 p.1 p.2 + g p := rfl

/-- Infimum McCormick lower bound for `(x, y) ↦ x * y + g (x, y)` over `M ∩ X`. -/
@[expose] noncomputable def mccormickSetLB (X : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : Set (ℝ × ℝ)) :
    ℝ := sInf (mccormickSetFun g M '' (M ∩ X))
theorem mccormickSetLB_def (X : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : Set (ℝ × ℝ)) :
    mccormickSetLB X g M = sInf (mccormickSetFun g M '' (M ∩ X)) := rfl
theorem mccormickSetBox_toSet (B : Box2D) :
    mccormickSetBox (Box2D.toSet B) = (Box2D.xL B, Box2D.xU B, Box2D.yL B, Box2D.yU B) := by
  simp only [mccormickSetBox_def, show Prod.fst '' Box2D.toSet B = B.x.toSet by
    simpa [Box2D.toSet, NumericalAnalysis.Box2D.toSet_def] using
      Set.fst_image_prod B.x.toSet B.y.nonempty_toSet,
    show Prod.snd '' Box2D.toSet B = B.y.toSet by
    simpa [Box2D.toSet, NumericalAnalysis.Box2D.toSet_def] using
      Set.snd_image_prod B.x.nonempty_toSet B.y.toSet,
    B.x.sInf_toSet, B.x.sSup_toSet, B.y.sInf_toSet, B.y.sSup_toSet]; rfl
private theorem mccormickSetBox_bounds {M : Set (ℝ × ℝ)} (hBdd : Bornology.IsBounded M)
    (hNe : M.Nonempty) : let b := mccormickSetBox M
    (∀ p ∈ M, b.1 ≤ p.1 ∧ p.1 ≤ b.2.1 ∧ b.2.2.1 ≤ p.2 ∧ p.2 ≤ b.2.2.2) ∧
      b.2.1 - b.1 ≤ Metric.diam M ∧ b.2.2.2 - b.2.2.1 ≤ Metric.diam M := by
  intro b; obtain ⟨q₀, hq₀⟩ := hNe
  have hd : ∀ p ∈ M, ∀ q ∈ M, p.1 - q.1 ≤ Metric.diam M ∧ p.2 - q.2 ≤ Metric.diam M :=
    fun p hp q hq ↦ let h := Metric.dist_le_diam_of_mem hBdd hp hq
    by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
       exact ⟨(le_abs_self _).trans ((le_max_left _ _).trans h),
         (le_abs_self _).trans ((le_max_right _ _).trans h)⟩
  have hxw : b.2.1 - Metric.diam M ≤ b.1 := le_csInf ⟨q₀.1, q₀, hq₀, rfl⟩ fun _ ⟨q, hq, h⟩ ↦ h ▸
    sub_le_iff_le_add.mpr (csSup_le ⟨q₀.1, q₀, hq₀, rfl⟩ fun _ ⟨p, hp, e⟩ ↦ e ▸ by
      linarith [(hd p hp q hq).1])
  have hyw : b.2.2.2 - Metric.diam M ≤ b.2.2.1 := le_csInf ⟨q₀.2, q₀, hq₀, rfl⟩ fun _ ⟨q, hq, h⟩ ↦
    h ▸ sub_le_iff_le_add.mpr (csSup_le ⟨q₀.2, q₀, hq₀, rfl⟩ fun _ ⟨p, hp, e⟩ ↦ e ▸ by
      linarith [(hd p hp q hq).2])
  refine ⟨fun p hp ↦ ⟨csInf_le ⟨q₀.1 - Metric.diam M, ?_⟩ ⟨p, hp, rfl⟩,
    le_csSup ⟨q₀.1 + Metric.diam M, ?_⟩ ⟨p, hp, rfl⟩, csInf_le ⟨q₀.2 - Metric.diam M, ?_⟩
      ⟨p, hp, rfl⟩, le_csSup ⟨q₀.2 + Metric.diam M, ?_⟩ ⟨p, hp, rfl⟩⟩, by linarith, by linarith⟩
  all_goals rintro _ ⟨r, hr, rfl⟩; linarith [(hd q₀ hq₀ r hr).1, (hd r hr q₀ hq₀).1,
    (hd q₀ hq₀ r hr).2, (hd r hr q₀ hq₀).2]
private theorem bddBelow_mccormickSetFun {X : Set (ℝ × ℝ)} (hXcomp : IsCompact X)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g X) (M : Set (ℝ × ℝ)) :
    BddBelow (mccormickSetFun g M '' (M ∩ X)) := by
  let b := mccormickSetBox M
  have hc : Continuous (fun p : ℝ × ℝ ↦ mccormickUnder b.1 b.2.1 b.2.2.1 b.2.2.2 p.1 p.2) := by
    simp_rw [mccormickUnder_def]; fun_prop
  exact (hXcomp.image_of_continuousOn (hc.continuousOn.add hg)).bddBelow.mono
    (Set.image_mono Set.inter_subset_right)
theorem mccormickSetLB_le_of_mem {X : Set (ℝ × ℝ)} (hXcomp : IsCompact X)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g X) {M : Set (ℝ × ℝ)} (hBdd : Bornology.IsBounded M)
    {p : ℝ × ℝ} (hp : p ∈ M ∩ X) : mccormickSetLB X g M ≤ p.1 * p.2 + g p := by
  have hbp := (mccormickSetBox_bounds hBdd ⟨p, hp.1⟩).1 p hp.1
  exact (csInf_le (bddBelow_mccormickSetFun hXcomp hg M) ⟨p, hp, rfl⟩).trans
    (add_le_add (mccormickUnder_le_mul hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2) le_rfl)
theorem mccormickSetLB_mono_subset {X : Set (ℝ × ℝ)} (hXcomp : IsCompact X)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g X) {M₁ M₂ : Set (ℝ × ℝ)} (hSub : M₁ ⊆ M₂)
    (hBdd₂ : Bornology.IsBounded M₂) (hNe₁ : (M₁ ∩ X).Nonempty) :
    mccormickSetLB X g M₂ ≤ mccormickSetLB X g M₁ := by
  obtain ⟨p₀, hp₀⟩ := hNe₁; have hb₁ := (mccormickSetBox_bounds (hBdd₂.subset hSub) ⟨p₀, hp₀.1⟩).1
  have hb₂ := (mccormickSetBox_bounds hBdd₂ ⟨p₀, hSub hp₀.1⟩).1
  refine le_csInf ⟨_, p₀, hp₀, rfl⟩ fun _ ⟨q, hq, e⟩ ↦ e ▸ ?_; have hq₁ := hb₁ q hq.1
  refine (csInf_le (bddBelow_mccormickSetFun hXcomp hg M₂) ⟨q, ⟨hSub hq.1, hq.2⟩, rfl⟩).trans
    (add_le_add (Optimization.mccormickUnder_mono_subbox ?_ hq₁.1 hq₁.2.1 ?_ ?_ hq₁.2.2.1
      hq₁.2.2.2 ?_) le_rfl) <;> first
    | exact le_csInf ⟨p₀.1, p₀, hp₀.1, rfl⟩ fun _ ⟨r, hr, h⟩ ↦ h ▸ (hb₂ r (hSub hr)).1
    | exact csSup_le ⟨p₀.1, p₀, hp₀.1, rfl⟩ fun _ ⟨r, hr, h⟩ ↦ h ▸ (hb₂ r (hSub hr)).2.1
    | exact le_csInf ⟨p₀.2, p₀, hp₀.1, rfl⟩ fun _ ⟨r, hr, h⟩ ↦ h ▸ (hb₂ r (hSub hr)).2.2.1
    | exact csSup_le ⟨p₀.2, p₀, hp₀.1, rfl⟩ fun _ ⟨r, hr, h⟩ ↦ h ▸ (hb₂ r (hSub hr)).2.2.2

/-- Uniform lower-bound gap for `mccormickSetLB X g` on any compact feasible set `X` and
continuous additive term `g`. -/
theorem hasUniformLowerBoundGap_mccormickSetLB {X : Set (ℝ × ℝ)} (hXcomp : IsCompact X)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g X) :
    HasUniformLowerBoundGap X (fun p : ℝ × ℝ ↦ p.1 * p.2 + g p) (mccormickSetLB X g) := by
  intro ε hε; obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hXcomp.uniformContinuousOn_of_continuous ((continuousOn_fst.mul continuousOn_snd).add hg))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (Real.sqrt (2 * ε)), lt_min hδ₁ (Real.sqrt_pos.mpr (by linarith)),
    fun M hBdd _ hdiam x hx ↦ ?_⟩
  obtain ⟨hb, hdx, hdy⟩ := mccormickSetBox_bounds hBdd ⟨x, hx.1⟩
  have hdiam_sq : (Metric.diam M) ^ 2 < 2 * ε := by
    have := hdiam.trans_le (min_le_right _ _)
    nlinarith [Metric.diam_nonneg (s := M), Real.sq_sqrt (show 0 ≤ 2 * ε by linarith)]
  rw [mccormickSetLB_def, sub_le_comm]; refine le_csInf ⟨_, x, hx, rfl⟩ fun _ ⟨q, hq, e⟩ ↦ ?_
  have hfxq := huc x hx.2 q hq.2 ((Metric.dist_le_diam_of_mem hBdd hx.1 hq.1).trans_lt
    (hdiam.trans_le (min_le_left _ _)))
  rw [Real.dist_eq] at hfxq; change |x.1 * x.2 + g x - (q.1 * q.2 + g q)| < ε / 2 at hfxq
  have hqb := hb q hq.1
  have hmul := Optimization.mul_sub_mccormickUnder_le hqb.1 hqb.2.1 hqb.2.2.1 hqb.2.2.2
  have hgap : ((mccormickSetBox M).2.1 - (mccormickSetBox M).1) * ((mccormickSetBox M).2.2.2 -
      (mccormickSetBox M).2.2.1) / 4 ≤ (Metric.diam M) ^ 2 / 4 := by
    nlinarith [mul_le_mul hdx hdy (show 0 ≤ (mccormickSetBox M).2.2.2 -
      (mccormickSetBox M).2.2.1 by linarith [hqb.2.2.1, hqb.2.2.2]) Metric.diam_nonneg]
  rw [← e, mccormickSetFun_def]; dsimp only; linarith [(abs_lt.mp hfxq).2]

/-! #### 6D. Concrete 2D McCormick Branch-and-Bound Instantiation and Witnesses -/

/-- Non-vacuity and sharpness witness for exact McCormick envelopes and `1/4` Hausdorff bound
on `[0, 2] × [0, 2]`. -/
theorem mccormick_box_envelope_witness :
    Convex.IsConvexEnvelopeOn (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2) (fun p ↦ p.1 * p.2)
      (fun p ↦ mccormickUnder 0 2 0 2 p.1 p.2) ∧ Convex.IsConcaveEnvelopeOn (Set.Icc (0 : ℝ) 2 ×ˢ
      Set.Icc 0 2) (fun p ↦ p.1 * p.2) (fun p ↦ mccormickOver 0 2 0 2 p.1 p.2) ∧
    mccormickUnder 0 2 0 2 1 1 = 0 ∧ (1 : ℝ) * 1 = 1 ∧ mccormickOver 0 2 0 2 1 1 = 2 ∧
    (∀ h, Convex.IsConvexMinorantOn (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2)
      (fun p ↦ p.1 * p.2) h → h (1, 1) ≤ 0) ∧
    ¬ Convex.IsConvexMinorantOn (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2) (fun p ↦ p.1 * p.2)
      (fun _ ↦ (1 / 2 : ℝ)) ∧ ¬ Convex.IsConcaveMajorantOn (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2)
      (fun p ↦ p.1 * p.2) (fun _ ↦ (3 / 2 : ℝ)) ∧ 0 < Metric.hausdorffDist
      (Optimization.mccormickPolyhedron 0 2 0 2) (Optimization.bilinearGraphOnBox 0 2 0 2) ∧
    Metric.hausdorffDist (Optimization.mccormickPolyhedron 0 2 0 2)
      (Optimization.bilinearGraphOnBox 0 2 0 2) ≤ 1 := by
  have hx : (0 : ℝ) ≤ 2 := by norm_num
  have hcvx := mccormick_isExactConvexEnvelope_box hx hx
  have hu : mccormickUnder 0 2 0 2 1 1 = 0 := by rw [mccormickUnder_def]; norm_num
  have h02 : ∀ a : ℝ, 0 ≤ a → a ≤ 2 → (a, a) ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2 :=
    fun a h1 h2 ↦ ⟨⟨h1, h2⟩, ⟨h1, h2⟩⟩
  refine ⟨hcvx, mccormick_isExactConcaveEnvelope_box hx hx, hu, one_mul 1,
    by rw [mccormickOver_def]; norm_num,
    fun h hh ↦ (hcvx.2 h hh (1, 1) (h02 1 (by norm_num) (by norm_num))).trans_eq hu,
    fun hh ↦ (by have := hh.le_of_mem (x := (0, 0)) (h02 0 le_rfl (by norm_num)); norm_num at this),
    fun hh ↦ (by have := hh.le_of_mem (x := (2, 2)) (h02 2 (by norm_num) le_rfl); norm_num at this),
    hausdorffDist_mccormickPolyhedron_bilinearGraphOnBox_pos (by norm_num) (by norm_num),
    (hausdorffDist_mccormickPolyhedron_bilinearGraphOnBox_le hx hx).trans_eq (by norm_num)⟩
private noncomputable def boxMid (B : Box2D) : ℝ × ℝ := (B.x.mid, B.y.mid)
private def boxInt (B : Box2D) : Set (ℝ × ℝ) :=
  Set.Ioo (Box2D.xL B) (Box2D.xU B) ×ˢ Set.Ioo (Box2D.yL B) (Box2D.yU B)
private theorem boxMid_mem (B : Box2D) : boxMid B ∈ Box2D.toSet B := by
  rw [Box2D.toSet_eq_Icc]; simp only [boxMid, Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU,
    NumericalAnalysis.RealInterval.mid_def]
  exact ⟨⟨by linarith [B.x.le], by linarith [B.x.le]⟩, ⟨by linarith [B.y.le], by linarith [B.y.le]⟩⟩
private theorem boxMid_mem_boxInt {B : Box2D} (hx : Box2D.xL B < Box2D.xU B)
    (hy : Box2D.yL B < Box2D.yU B) : boxMid B ∈ boxInt B := by
  simp only [boxMid, boxInt, Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU,
    NumericalAnalysis.RealInterval.mid_def] at hx hy ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private theorem boxInt_subset {B₁ B₂ : Box2D} (hsub : Box2D.toSet B₁ ⊆ Box2D.toSet B₂) :
    boxInt B₁ ⊆ boxInt B₂ := fun _ hx ↦
  have hlo := Box2D.toSet_eq_Icc B₂ ▸ hsub (Box2D.toSet_eq_Icc B₁ ▸
    ⟨⟨le_rfl, B₁.x.le⟩, ⟨le_rfl, B₁.y.le⟩⟩ : (Box2D.xL B₁, Box2D.yL B₁) ∈ Box2D.toSet B₁)
  have hhi := Box2D.toSet_eq_Icc B₂ ▸ hsub (Box2D.toSet_eq_Icc B₁ ▸
    ⟨⟨B₁.x.le, le_rfl⟩, ⟨B₁.y.le, le_rfl⟩⟩ : (Box2D.xU B₁, Box2D.yU B₁) ∈ Box2D.toSet B₁)
  ⟨⟨hlo.1.1.trans_lt hx.1.1, hx.1.2.trans_le hhi.1.2⟩,
    ⟨hlo.2.1.trans_lt hx.2.1, hx.2.2.trans_le hhi.2.2⟩⟩
private theorem boxInt_bisectChild (right : Bool) {B : Box2D} (hx : Box2D.xL B < Box2D.xU B)
    (hy : Box2D.yL B < Box2D.yU B) :
    (Box2D.xL (bisectChild right B) < Box2D.xU (bisectChild right B) ∧
      Box2D.yL (bisectChild right B) < Box2D.yU (bisectChild right B)) ∧
      boxInt (bisectChild right B) ⊆ boxInt B := by
  refine ⟨?_, boxInt_subset (bisectChild_toSet_subset right B)⟩
  classical
  cases right <;> by_cases hhw : Box2D.height B ≤ Box2D.width B <;> simp only [bisectChild, hhw,
    ↓reduceIte, Bool.false_eq_true, Box2D.xL, Box2D.xU, Box2D.yL, Box2D.yU, Box2D.mkBounds,
    NumericalAnalysis.RealInterval.mid_def] at hx hy ⊢ <;> constructor <;> linarith
private theorem boxInt_bisect_disjoint (B : Box2D) :
    Disjoint (boxInt (bisectBoxLeft B)) (boxInt (bisectBoxRight B)) := by
  classical
  refine Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ ?_
  dsimp only [bisectBoxLeft, bisectBoxRight, bisectChild, boxInt] at h1 h2
  by_cases h : Box2D.height B ≤ Box2D.width B <;> simp only [h, ↓reduceIte, Bool.false_eq_true,
    Box2D.xL_mkBounds, Box2D.xU_mkBounds, Box2D.yL_mkBounds, Box2D.yU_mkBounds] at h1 h2
  exacts [by linarith [h1.1.2, h2.1.1], by linarith [h1.2.2, h2.2.1]]
private noncomputable def boxBnBSeq (B₀ : Box2D) (g : ℝ × ℝ → ℝ) :
    ℕ → Finset Box2D × Finset (ℝ × ℝ)
  | 0 => ({B₀}, {boxMid B₀})
  | k + 1 => by
    classical
    let s := boxBnBSeq B₀ g k
    exact if hs : s.1.Nonempty then let sel := (Finset.exists_min_image s.1
      (fun B ↦ mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B)) hs).choose
      (insert (bisectBoxLeft sel) (insert (bisectBoxRight sel) (s.1.erase sel)),
        insert (boxMid (bisectBoxLeft sel)) (insert (boxMid (bisectBoxRight sel)) s.2)) else s
private theorem boxBnB_nonempty (B₀ : Box2D) (g : ℝ × ℝ → ℝ) (k : ℕ) :
    (boxBnBSeq B₀ g k).1.Nonempty ∧ (boxBnBSeq B₀ g k).2.Nonempty := by
  classical
  induction k with
  | zero => exact ⟨⟨B₀, Finset.mem_singleton_self B₀⟩, ⟨boxMid B₀, Finset.mem_singleton_self _⟩⟩
  | succ _ ih => dsimp only [boxBnBSeq]; split_ifs with h
                 exacts [⟨⟨_, Finset.mem_insert_self _ _⟩, ⟨_, Finset.mem_insert_self _ _⟩⟩,
                   absurd ih.1 h]
private noncomputable def boxBnBSel (B₀ : Box2D) (g : ℝ × ℝ → ℝ) (k : ℕ) : Box2D := by
  classical
  exact (Finset.exists_min_image (boxBnBSeq B₀ g k).1
    (fun B ↦ mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B)) (boxBnB_nonempty B₀ g k).1).choose
private theorem boxBnBSel_spec (B₀ : Box2D) (g : ℝ × ℝ → ℝ) (k : ℕ) :
    boxBnBSel B₀ g k ∈ (boxBnBSeq B₀ g k).1 ∧ ∀ B ∈ (boxBnBSeq B₀ g k).1,
      mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet (boxBnBSel B₀ g k)) ≤
        mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B) := by
  classical
  exact (Finset.exists_min_image (boxBnBSeq B₀ g k).1 (fun B ↦
    mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B)) (boxBnB_nonempty B₀ g k).1).choose_spec
private theorem boxBnBSeq_mem_succ (B₀ : Box2D) (g : ℝ × ℝ → ℝ) (k : ℕ) :
    (∀ B, B ∈ (boxBnBSeq B₀ g (k + 1)).1 ↔ B = bisectBoxLeft (boxBnBSel B₀ g k) ∨
      B = bisectBoxRight (boxBnBSel B₀ g k) ∨
      (B ∈ (boxBnBSeq B₀ g k).1 ∧ B ≠ boxBnBSel B₀ g k)) ∧
    (∀ p, p ∈ (boxBnBSeq B₀ g (k + 1)).2 ↔ p = boxMid (bisectBoxLeft (boxBnBSel B₀ g k)) ∨
      p = boxMid (bisectBoxRight (boxBnBSel B₀ g k)) ∨ p ∈ (boxBnBSeq B₀ g k).2) := by
  classical
  dsimp only [boxBnBSeq]; split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [boxBnBSel, Finset.mem_insert, Finset.mem_erase,
      and_comm]
  · exact absurd (boxBnB_nonempty B₀ g k).1 h

/-- Canonical best-bound 2D spatial branch-and-bound run minimizing `(x, y) ↦ x * y + g (x, y)`
over `Box2D.toSet B₀` using longest-edge box bisection and McCormick set lower bounds. -/
noncomputable def boxBnBRun (B₀ : Box2D) (g : ℝ × ℝ → ℝ) : SpatialBnBRun (ℝ × ℝ) := by
  classical
  exact
    { active := fun k ↦ (boxBnBSeq B₀ g k).1.image Box2D.toSet
      lb := mccormickSetLB (Box2D.toSet B₀) g
      globalLB := fun k ↦ mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet (boxBnBSel B₀ g k))
      incumbent := fun k ↦ (Finset.exists_min_image (boxBnBSeq B₀ g k).2
        (fun p ↦ p.1 * p.2 + g p) (boxBnB_nonempty B₀ g k).2).choose
      selected := fun k ↦ Box2D.toSet (boxBnBSel B₀ g k) }
private theorem boxBnB_inv {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) (g : ℝ × ℝ → ℝ) (k : ℕ) :
    (∀ B ∈ (boxBnBSeq B₀ g k).1, Box2D.toSet B ⊆ Box2D.toSet B₀ ∧
      boxMid B ∈ (boxBnBSeq B₀ g k).2 ∧ Box2D.xL B < Box2D.xU B ∧ Box2D.yL B < Box2D.yU B) ∧
    (∀ p ∈ (boxBnBSeq B₀ g k).2, p ∈ Box2D.toSet B₀) ∧
    (∀ x ∈ Box2D.toSet B₀, ∃ B ∈ (boxBnBSeq B₀ g k).1, x ∈ Box2D.toSet B) ∧
    (∀ A ∈ (boxBnBSeq B₀ g k).1, ∀ B ∈ (boxBnBSeq B₀ g k).1,
      A ≠ B → Disjoint (boxInt A) (boxInt B)) := by
  induction k with
  | zero =>
    exact ⟨fun _ h ↦ by rcases Finset.mem_singleton.mp h with rfl
                        exact ⟨.rfl, Finset.mem_singleton_self _, hx, hy⟩,
      fun _ h ↦ (Finset.mem_singleton.mp h) ▸ boxMid_mem B₀,
      fun x hx' ↦ ⟨B₀, Finset.mem_singleton_self B₀, hx'⟩, fun _ hA _ hB hne ↦
      absurd ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm) hne⟩
  | succ k ih =>
    rcases ih with ⟨hBox, hSam, hCov, hDisj⟩; have hs := (boxBnBSel_spec B₀ g k).1
    have hm := boxBnBSeq_mem_succ B₀ g k
    have hL := (bisectBoxLeft_toSet_subset (boxBnBSel B₀ g k)).trans (hBox _ hs).1
    have hR := (bisectBoxRight_toSet_subset (boxBnBSel B₀ g k)).trans (hBox _ hs).1
    have hLi := boxInt_bisectChild false (hBox _ hs).2.2.1 (hBox _ hs).2.2.2
    have hRi := boxInt_bisectChild true (hBox _ hs).2.2.1 (hBox _ hs).2.2.2
    refine ⟨fun B hB ↦ ?_, fun p hp ↦ ?_, fun x hx' ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · rcases (hm.1 B).mp hB with rfl | rfl | ⟨hBk, _⟩
      exacts [⟨hL, (hm.2 _).mpr (.inl rfl), hLi.1⟩, ⟨hR, (hm.2 _).mpr (.inr (.inl rfl)), hRi.1⟩,
        ⟨(hBox B hBk).1, (hm.2 _).mpr (.inr (.inr (hBox B hBk).2.1)), (hBox B hBk).2.2⟩]
    · rcases (hm.2 p).mp hp with rfl | rfl | hpk <;>
        [exact hL (boxMid_mem _); exact hR (boxMid_mem _); exact hSam p hpk]
    · obtain ⟨B, hBk, hxB⟩ := hCov x hx'; by_cases hBs : B = boxBnBSel B₀ g k
      · rcases (toSet_bisectBox_union _ ▸ hBs ▸ hxB : x ∈ Box2D.toSet (bisectBoxLeft _) ∪
            Box2D.toSet (bisectBoxRight _)) with h | h <;>
          [exact ⟨_, (hm.1 _).mpr (.inl rfl), h⟩; exact ⟨_, (hm.1 _).mpr (.inr (.inl rfl)), h⟩]
      · exact ⟨B, (hm.1 B).mpr (.inr (.inr ⟨hBk, hBs⟩)), hxB⟩
    · rcases (hm.1 A).mp hA with rfl | rfl | ⟨hAk, hAn⟩ <;>
        rcases (hm.1 B).mp hB with rfl | rfl | ⟨hBk, hBn⟩ <;> first
      | exact absurd rfl hne | exact boxInt_bisect_disjoint _
      | exact (boxInt_bisect_disjoint _).symm | exact hDisj A hAk B hBk hne
      | exact (hDisj _ hBk _ hs hBn).symm.mono_left hLi.2
      | exact (hDisj _ hBk _ hs hBn).symm.mono_left hRi.2
      | exact (hDisj _ hAk _ hs hAn).mono_right hLi.2
      | exact (hDisj _ hAk _ hs hAn).mono_right hRi.2
private theorem boxBnB_desc_or_disjoint {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) (g : ℝ × ℝ → ℝ) (k₁ d : ℕ) :
    ∀ B ∈ (boxBnBSeq B₀ g (k₁ + 1 + d)).1, StrictBisectDesc B (boxBnBSel B₀ g k₁) ∨
      Disjoint (boxInt B) (boxInt (boxBnBSel B₀ g k₁)) := by
  induction d with
  | zero => intro B hB
            rcases (boxBnBSeq_mem_succ B₀ g k₁).1 B |>.mp hB with rfl | rfl | ⟨hBk, hne⟩ <;> first
              | exact .inl ⟨_, .inl rfl, .refl _⟩ | exact .inl ⟨_, .inr rfl, .refl _⟩
              | exact .inr ((boxBnB_inv hx hy g k₁).2.2.2 B hBk _
                  (boxBnBSel_spec B₀ g k₁).1 hne)
  | succ d ih =>
    intro B hB; have hs := (boxBnBSel_spec B₀ g (k₁ + 1 + d)).1
    have hSxy := ((boxBnB_inv hx hy g (k₁ + 1 + d)).1 _ hs).2.2
    rcases (boxBnBSeq_mem_succ B₀ g (k₁ + 1 + d)).1 B |>.mp hB with rfl | rfl | ⟨hBk, _⟩ <;> first
      | exact (ih _ hs).elim (fun h ↦ .inl (h.step_child (.inl rfl)))
          fun h ↦ .inr (h.mono_left (boxInt_bisectChild false hSxy.1 hSxy.2).2)
      | exact (ih _ hs).elim (fun h ↦ .inl (h.step_child (.inr rfl)))
          fun h ↦ .inr (h.mono_left (boxInt_bisectChild true hSxy.1 hSxy.2).2)
      | exact ih B hBk

/-- Node lower-bound functional of `boxBnBRun B₀ g`. -/
@[simp, grind =] theorem boxBnBRun_lb (B₀ : Box2D) (g : ℝ × ℝ → ℝ) :
    (boxBnBRun B₀ g).lb = mccormickSetLB (Box2D.toSet B₀) g := by rfl
theorem boxBnBRun_active_nonempty (B₀ : Box2D) (g : ℝ × ℝ → ℝ) (k : ℕ) :
    ((boxBnBRun B₀ g).active k).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (boxBnBSel_spec B₀ g k).1⟩
theorem boxBnBRun_isBranchBoundRun {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Box2D.toSet B₀)) :
    IsBranchBoundRun (Box2D.toSet B₀) (fun p ↦ p.1 * p.2 + g p) (boxBnBRun B₀ g) := by
  have hXcomp := B₀.isCompact_toSet; have hInv := boxBnB_inv hx hy g
  have hIncSpec : ∀ k, (boxBnBRun B₀ g).incumbent k ∈ (boxBnBSeq B₀ g k).2 ∧
      ∀ p ∈ (boxBnBSeq B₀ g k).2,
        ((boxBnBRun B₀ g).incumbent k).1 * ((boxBnBRun B₀ g).incumbent k).2 +
          g ((boxBnBRun B₀ g).incumbent k) ≤ p.1 * p.2 + g p := fun k ↦
    (Finset.exists_min_image (boxBnBSeq B₀ g k).2 (fun p ↦ p.1 * p.2 + g p)
      (boxBnB_nonempty B₀ g k).2).choose_spec
  have hCM : ∀ k B, (B = bisectBoxLeft (boxBnBSel B₀ g k) ∨
      B = bisectBoxRight (boxBnBSel B₀ g k)) → B ∈ (boxBnBSeq B₀ g (k + 1)).1 →
      mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet (boxBnBSel B₀ g k)) ≤
        mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B) := fun k B hLR hB ↦
    mccormickSetLB_mono_subset hXcomp hg (hLR.elim (· ▸ bisectBoxLeft_toSet_subset _)
      (· ▸ bisectBoxRight_toSet_subset _)) (Box2D.isBounded_toSet _)
      ⟨boxMid B, boxMid_mem B, ((hInv (k + 1)).1 B hB).1 (boxMid_mem B)⟩
  exact
    { incumbent_mem := fun k ↦ (hInv k).2.1 _ (hIncSpec k).1
      incumbent_antitone := fun k ↦ (hIncSpec (k + 1)).2 _
        ((boxBnBSeq_mem_succ B₀ g k).2 _ |>.mpr (.inr (.inr (hIncSpec k).1)))
      globalLB_mono := fun k ↦ by
        rcases (boxBnBSeq_mem_succ B₀ g k).1 _ |>.mp (boxBnBSel_spec B₀ g (k + 1)).1 with
          h | h | ⟨hBk, _⟩ <;> [exact hCM k _ (.inl h) (boxBnBSel_spec B₀ g (k + 1)).1;
            exact hCM k _ (.inr h) (boxBnBSel_spec B₀ g (k + 1)).1;
            exact (boxBnBSel_spec B₀ g k).2 _ hBk]
      lb_le_of_mem := fun _ _ hM _ hp ↦ by
        obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hM
        exact mccormickSetLB_le_of_mem hXcomp hg (Box2D.isBounded_toSet B) hp
      globalLB_le_lb := fun k _ hM ↦
        let ⟨B, hB, e⟩ := Finset.mem_image.mp hM; e ▸ (boxBnBSel_spec B₀ g k).2 B hB
      globalLB_le_incumbent := fun k ↦
        let ⟨B, hB, hpB⟩ := (hInv k).2.2.1 _ ((hInv k).2.1 _ (hIncSpec k).1)
        ((boxBnBSel_spec B₀ g k).2 B hB).trans
          (mccormickSetLB_le_of_mem hXcomp hg (Box2D.isBounded_toSet B)
            ⟨hpB, (hInv k).2.1 _ (hIncSpec k).1⟩)
      empty_active := fun k hk ↦ absurd (boxBnBRun_active_nonempty B₀ g k)
        (Finset.not_nonempty_iff_eq_empty.mpr hk)
      cover_or_pruned := fun k x hxB₀ ↦
        let ⟨B, hB, hxB⟩ := (hInv k).2.2.1 x hxB₀; .inl ⟨_, Finset.mem_image_of_mem _ hB, hxB⟩
      branch_step := fun k _ ↦ ⟨Finset.mem_image_of_mem _ (boxBnBSel_spec B₀ g k).1, fun M hM ↦ by
        obtain ⟨B, hBk1, rfl⟩ := Finset.mem_image.mp hM
        rcases (boxBnBSeq_mem_succ B₀ g k).1 B |>.mp hBk1 with rfl | rfl | ⟨hBk, hne⟩
        exacts [.inr (bisectBoxLeft_toSet_subset _), .inr (bisectBoxRight_toSet_subset _),
          .inl ⟨Finset.mem_image_of_mem _ hBk, fun h ↦ hne (Box2D.toSet_injective h)⟩]⟩ }
theorem boxBnBRun_isExhaustiveSubdivision {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) (g : ℝ × ℝ → ℝ) :
    IsExhaustiveSubdivision (boxBnBRun B₀ g) :=
  ⟨fun k _ ↦ Box2D.isBounded_toSet _, fun φ hφ hsub ↦ tendsto_diam_bisectChain fun r ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hφ (Nat.lt_succ_self r))
    exact (hd ▸ boxBnB_desc_or_disjoint hx hy g (φ r) d _
      (hd ▸ (boxBnBSel_spec B₀ g (φ (r + 1))).1)).resolve_right fun hdisj ↦
      let hxy := ((boxBnB_inv hx hy g (φ (r + 1))).1 _ (boxBnBSel_spec B₀ g (φ (r + 1))).1).2.2
      hdisj.notMem_of_mem_left (boxMid_mem_boxInt hxy.1 hxy.2)
        (boxInt_subset (hsub r) (boxMid_mem_boxInt hxy.1 hxy.2))⟩
theorem boxBnBRun_isSampledIncumbent {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) (g : ℝ × ℝ → ℝ) :
    IsSampledIncumbent (Box2D.toSet B₀) (fun p ↦ p.1 * p.2 + g p) (boxBnBRun B₀ g) :=
  fun k _ hM ↦ let ⟨B, hBk, e⟩ := Finset.mem_image.mp hM
  ⟨boxMid B, ⟨e ▸ boxMid_mem B, ((boxBnB_inv hx hy g k).1 B hBk).1 (boxMid_mem B)⟩,
    (Finset.exists_min_image (boxBnBSeq B₀ g k).2 (fun p ↦ p.1 * p.2 + g p)
      (boxBnB_nonempty B₀ g k).2).choose_spec.2 _ ((boxBnB_inv hx hy g k).1 B hBk).2.1⟩
theorem boxBnBRun_isConsistentBounding {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Box2D.toSet B₀)) :
    IsConsistentBounding (fun p ↦ p.1 * p.2 + g p) (boxBnBRun B₀ g) :=
  have hValid := boxBnBRun_isBranchBoundRun hx hy hg
  isConsistentBounding_of_hasUniformLowerBoundGap hValid (boxBnBRun_active_nonempty B₀ g)
    hValid.globalLB_le_incumbent (hasUniformLowerBoundGap_mccormickSetLB B₀.isCompact_toSet hg)
    (boxBnBRun_isSampledIncumbent hx hy g)
theorem boxBnBRun_isBestBoundSelection (B₀ : Box2D) (g : ℝ × ℝ → ℝ) :
    IsBestBoundSelection (boxBnBRun B₀ g) := fun _ _ ↦ rfl
theorem boxBnBRun_isBoundImprovingSelection (B₀ : Box2D) (g : ℝ × ℝ → ℝ) :
    IsBoundImprovingSelection (boxBnBRun B₀ g) :=
  (boxBnBRun_isBestBoundSelection B₀ g).isBoundImprovingSelection
theorem boxBnBRun_isNestedMonotoneLB {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Box2D.toSet B₀)) :
    IsNestedMonotoneLB (boxBnBRun B₀ g) := fun k₁ k₂ hle _ ↦
  ((boxBnBRun_isBestBoundSelection B₀ g k₁ (boxBnBRun_active_nonempty B₀ g k₁)).trans_le
    (monotone_nat_of_le_succ (boxBnBRun_isBranchBoundRun hx hy hg).globalLB_mono hle)).trans_eq
    (boxBnBRun_isBestBoundSelection B₀ g k₂ (boxBnBRun_active_nonempty B₀ g k₂)).symm

/-- Exact convergence theorem for `boxBnBRun` on any non-degenerate box `B₀` and continuous `g`. -/
theorem boxBnBRun_converges {B₀ : Box2D} (hx : Box2D.xL B₀ < Box2D.xU B₀)
    (hy : Box2D.yL B₀ < Box2D.yU B₀) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Box2D.toSet B₀)) :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 + g p; let run := boxBnBRun B₀ g
    Filter.Tendsto run.globalLB Filter.atTop (nhds (sInf (f '' Box2D.toSet B₀))) ∧
      Filter.Tendsto (fun k ↦ f (run.incumbent k)) Filter.atTop (nhds (sInf (f '' Box2D.toSet B₀)))
      ∧ ∃ xStar ∈ Box2D.toSet B₀, MapClusterPt xStar Filter.atTop run.incumbent ∧
        IsMinOn f (Box2D.toSet B₀) xStar := by
  intro f run; have hValid := boxBnBRun_isBranchBoundRun hx hy hg
  obtain ⟨hL, hU, hCl⟩ := spatialBranchBound_consistent_convergence B₀.nonempty_toSet
    B₀.isCompact_toSet ((continuousOn_fst.mul continuousOn_snd).add hg) hValid
    (boxBnBRun_isExhaustiveSubdivision hx hy g) (boxBnBRun_isConsistentBounding hx hy hg)
    (boxBnBRun_isBoundImprovingSelection B₀ g) (boxBnBRun_isNestedMonotoneLB hx hy hg)
  obtain ⟨xStar, hxStar, hmap⟩ := B₀.isCompact_toSet.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hValid.incumbent_mem))
  exact ⟨hL, hU, xStar, hxStar, hmap, (hCl xStar hmap).2⟩

/-- Explicit non-convex bilinear global optimization witness minimizing
`x * y + (x - 1)^2 + (y - 1)^2` on `[0, 2]^2` via `boxBnBRun` (jointly inhabiting all
Horst–Tuy branch-and-bound hypotheses and converging to `2/3`). -/
theorem bilinear_bnb_run_witness :
    let B₀ := Box2D.mkBounds 0 2 0 2 (by norm_num) (by norm_num)
    let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1) ^ 2 + (p.2 - 1) ^ 2
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 + g p
    let run := boxBnBRun B₀ g
    IsBranchBoundRun (Box2D.toSet B₀) f run ∧ IsExhaustiveSubdivision run ∧
      IsConsistentBounding f run ∧ IsSampledIncumbent (Box2D.toSet B₀) f run ∧
      IsBestBoundSelection run ∧ IsBoundImprovingSelection run ∧ IsNestedMonotoneLB run ∧
      sInf (f '' Box2D.toSet B₀) = 2 / 3 ∧ IsMinOn f (Box2D.toSet B₀) (2 / 3, 2 / 3) ∧
      mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B₀) = 0 ∧
      (1 / 5 : ℝ) ≤ mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet (bisectBoxLeft B₀)) ∧
      Filter.Tendsto run.globalLB Filter.atTop (nhds (2 / 3)) ∧
      Filter.Tendsto (fun k ↦ f (run.incumbent k)) Filter.atTop (nhds (2 / 3)) ∧
      ∃ xStar ∈ Box2D.toSet B₀, MapClusterPt xStar Filter.atTop run.incumbent ∧
        IsMinOn f (Box2D.toSet B₀) xStar := by
  intro B₀ g f run; have hXcomp := B₀.isCompact_toSet
  have hgCont : ContinuousOn g (Box2D.toSet B₀) := by dsimp [g]; fun_prop
  have hx : Box2D.xL B₀ < Box2D.xU B₀ := by norm_num [B₀]
  have hy : Box2D.yL B₀ < Box2D.yU B₀ := by norm_num [B₀]
  have hBox : Box2D.toSet B₀ = Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 2 := by simp [Box2D.toSet_eq_Icc, B₀]
  have hx0 : ((2 / 3, 2 / 3) : ℝ × ℝ) ∈ Box2D.toSet B₀ := by rw [hBox]; norm_num
  have h11 : ((1, 1) : ℝ × ℝ) ∈ Box2D.toSet B₀ := by rw [hBox]; norm_num
  have hf_ge : ∀ p : ℝ × ℝ, (2 / 3 : ℝ) ≤ f p := fun ⟨x, y⟩ ↦ by
    dsimp [f, g]; nlinarith [sq_nonneg (x - 2 / 3 + (y - 2 / 3) / 2), sq_nonneg (y - 2 / 3)]
  have hfStar : sInf (f '' Box2D.toSet B₀) = 2 / 3 := le_antisymm ((show f (2 / 3, 2 / 3) = 2 / 3
    by dsimp [f, g]; norm_num) ▸ csInf_le (hXcomp.image_of_continuousOn
      ((continuousOn_fst.mul continuousOn_snd).add hgCont)).bddBelow ⟨_, hx0, rfl⟩)
    (le_csInf ⟨_, _, hx0, rfl⟩ fun _ ⟨p, _, hp⟩ ↦ hp ▸ hf_ge p)
  have hLB0 : mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet B₀) = 0 := by
    rw [mccormickSetLB_def]; refine le_antisymm ((show mccormickSetFun g (Box2D.toSet B₀) (1, 1) =
      0 by simp [mccormickSetFun_def, mccormickSetBox_toSet, mccormickUnder_def, B₀, g]; norm_num) ▸
      csInf_le (bddBelow_mccormickSetFun hXcomp hgCont _) ⟨_, ⟨h11, h11⟩, rfl⟩)
      (le_csInf ⟨_, _, ⟨h11, h11⟩, rfl⟩ fun _ ⟨⟨x, y⟩, _, hp⟩ ↦ ?_)
    simp only [← hp, mccormickSetFun_def, mccormickSetBox_toSet, Box2D.xL_mkBounds,
      Box2D.xU_mkBounds, Box2D.yL_mkBounds, Box2D.yU_mkBounds, mccormickUnder_def, B₀, g]
    nlinarith [show (0 : ℝ) ≤ max (0 * x + 0 * y - 0 * 0) (2 * x + 2 * y - 2 * 2) from
      le_max_of_le_left (by norm_num), sq_nonneg (x - 1), sq_nonneg (y - 1)]
  have hLB1 : (1 / 5 : ℝ) ≤ mccormickSetLB (Box2D.toSet B₀) g (Box2D.toSet (bisectBoxLeft B₀)) := by
    rw [mccormickSetLB_def]
    refine le_csInf ⟨_, boxMid _, ⟨boxMid_mem _, bisectBoxLeft_toSet_subset B₀ (boxMid_mem _)⟩, rfl⟩
      fun _ ⟨⟨x, y⟩, _, hp⟩ ↦ ?_
    have hhw : Box2D.height B₀ ≤ Box2D.width B₀ := by simp [B₀]
    have hLbox : Box2D.xL (bisectBoxLeft B₀) = 0 ∧ Box2D.xU (bisectBoxLeft B₀) = 1 ∧
        Box2D.yL (bisectBoxLeft B₀) = 0 ∧ Box2D.yU (bisectBoxLeft B₀) = 2 :=
      ⟨by simp [bisectBoxLeft_xL, B₀], by simp [bisectBoxLeft_xU_of_le hhw, B₀],
        by simp [bisectBoxLeft_yL, B₀], by simp [bisectBoxLeft_yU_of_le hhw, B₀]⟩
    rw [← hp, mccormickSetFun_def, mccormickSetBox_toSet]; dsimp only
    rw [hLbox.1, hLbox.2.1, hLbox.2.2.1, hLbox.2.2.2, mccormickUnder_def]; dsimp only [g]
    rcases le_total (2 * x + y) 2 with hle | hge
    · exact (by nlinarith [sq_nonneg (2 * x + y - 3), sq_nonneg (x - 2 * y + 1),
          show (2 * x + y - 3) ^ 2 ≥ 1 by nlinarith] : (1 / 5 : ℝ) ≤ (x - 1) ^ 2 + (y - 1) ^ 2
        ).trans (le_add_of_nonneg_of_le (le_max_of_le_left (by norm_num)) le_rfl)
    · exact (by nlinarith [sq_nonneg (2 * x + y - 1 / 2), sq_nonneg (x - 2 * y + 1),
          show (2 * x + y - 1 / 2) ^ 2 ≥ (3 / 2 : ℝ) ^ 2 by nlinarith] :
          (1 / 5 : ℝ) ≤ 2 * x + 1 * y - 1 * 2 + ((x - 1) ^ 2 + (y - 1) ^ 2)).trans
        (add_le_add (le_max_right _ _) le_rfl)
  have hConv := boxBnBRun_converges hx hy hgCont
  dsimp only at hConv; rw [hfStar] at hConv
  exact ⟨boxBnBRun_isBranchBoundRun hx hy hgCont, boxBnBRun_isExhaustiveSubdivision hx hy g,
    boxBnBRun_isConsistentBounding hx hy hgCont, boxBnBRun_isSampledIncumbent hx hy g,
    boxBnBRun_isBestBoundSelection B₀ g, boxBnBRun_isBoundImprovingSelection B₀ g,
    boxBnBRun_isNestedMonotoneLB hx hy hgCont, hfStar,
    fun p _ ↦ (show f (2 / 3, 2 / 3) = 2 / 3 by dsimp [f, g]; norm_num).le.trans (hf_ge p),
    hLB0, hLB1, hConv.1, hConv.2.1, hConv.2.2⟩

end BoxBisectionAndWitnesses

end Optimization.FractionalGlobal
