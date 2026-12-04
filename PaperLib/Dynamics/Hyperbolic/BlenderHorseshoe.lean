/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.BlenderBox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Center-Unstable Blender-Horseshoes: Symbolic Dynamics, Blending, and Model Witness

Cone-field hyperbolicity, symbolic dynamics, blending intersection property, and concrete
non-vacuity witness for three-dimensional center-unstable (cu-)blender-horseshoes following
Bonatti and Díaz (Trans. Amer. Math. Soc. 364 (2012), §3.2 and Lemma 3.9).

Given a reference box `B : Dynamics.CuBlenderBox` and a map `F : ℝ³ → ℝ³` satisfying the
strict `C¹`-open criterion `Dynamics.IsStrictCuBlenderMap B F` from
`PaperLib.Dynamics.Hyperbolic.BlenderBox`, we prove uniform exponential orbit contraction,
symbolic semiconjugacy (`IsStrictCuBlenderMap.semiconj_shift`), full topological conjugacy to
the two-sided Bernoulli 2-shift under injectivity on `B.box`
(`IsStrictCuBlenderMap.horseshoe_conjugate_shift`), existence of two distinct fixed points
(`IsStrictCuBlenderMap.exists_two_fixedPoints`), the blending intersection property that every
`uu`-curve in superposition intersects `B.localStableSet F`
(`IsStrictCuBlenderMap.inter_localStableSet_nonempty`), and an explicit polynomial non-vacuity
witness (`modelCuBlenderBox`, `modelCuBlenderMap`, `isStrictCuBlenderMap_model`).

## Main declarations

* `Dynamics.IsStrictCuBlenderMap.semiconj_shift`: continuous surjective symbolic coding of
  `maximalInvariantSet B F` by the two-sided Bernoulli 2-shift.
* `Dynamics.IsStrictCuBlenderMap.horseshoe_conjugate_shift`: topological conjugacy between
  `maximalInvariantSet B F` and the two-sided Bernoulli 2-shift when `F` is injective on `B.box`.
* `Dynamics.IsStrictCuBlenderMap.exists_two_fixedPoints`: existence of two distinct fixed points
  in `maximalInvariantSet B F`, one in each horizontal slab.
* `Dynamics.IsStrictCuBlenderMap.inter_localStableSet_nonempty`: every `uu`-curve in superposition
  intersects `B.localStableSet F`.
* `Dynamics.modelCuBlenderBox`, `Dynamics.modelCuBlenderMap`,
  `Dynamics.isStrictCuBlenderMap_model`: explicit polynomial non-vacuity witness.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Topology

namespace Dynamics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Internal core, mean-value matrix, cone dynamics, and uniform orbit contraction -/

private structure Core (B : CuBlenderBox) (F : E3 → E3) where
  U : Set E3
  δGap : ℝ
  εL : ℝ
  mY : ℝ
  MY : ℝ
  mZ : ℝ
  MZ : ℝ
  ηBdy : ℝ
  ηSup : ℝ
  y0MidLo : ℝ
  y0MidHi : ℝ
  y1MidLo : ℝ
  y1MidHi : ℝ
  tU : ℝ
  hU_open : IsOpen U
  hU_sub : B.box ⊆ U
  hF_diff : ContDiffOn ℝ 1 F U
  hPos : 0 < δGap ∧ 0 < ηBdy ∧ 0 < ηSup
  hMidOrd : B.y0Lo < y0MidLo ∧ y0MidLo < y0MidHi ∧ y0MidHi < B.y0Hi ∧
    B.y1Lo < y1MidLo ∧ y1MidLo < y1MidHi ∧ y1MidHi < B.y1Hi
  hCompat : B.HasConeCompatibility εL mY MY mZ MZ tU
  hGap : (∀ p ∈ B.box, p 1 ≤ B.y0Lo → B.yHi + δGap < (F p) 1) ∧
    (∀ p ∈ B.box, B.y0Hi ≤ p 1 → p 1 ≤ B.y1Lo → (F p) 1 < B.yLo - δGap) ∧
    (∀ p ∈ B.box, B.y1Hi ≤ p 1 → B.yHi + δGap < (F p) 1)
  hDeriv : ∀ b : Bool, ∀ p ∈ B.slab b,
    HasBlenderMatrixBounds b εL mY MY mZ MZ (fun i j ↦ clmEntry (fderiv ℝ F p) i j)
  hBdy : ∀ b : Bool, ∀ p ∈ B.slab b,
    B.xLo + ηBdy < (F p) 0 ∧ (F p) 0 < B.xHi - ηBdy ∧
    (p 2 = B.zLo → (F p) 2 < B.zLo - ηBdy) ∧ (p 2 = B.zHi → B.zHi + ηBdy < (F p) 2)
  hMid : (∀ p ∈ B.slab false, p 1 = y0MidLo → B.yMid + ηBdy < (F p) 1) ∧
    (∀ p ∈ B.slab false, p 1 = y0MidHi → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidLo → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidHi → B.yMid + ηBdy < (F p) 1)
  hSup : (∀ p ∈ B.slab true, p 1 ∈ Icc y1MidLo y1MidHi →
      p 2 ∈ Icc (B.zSupLo - B.αz * (y1MidHi - B.yMid)) (B.zMid + B.αz * (y1MidHi - B.yMid)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup) ∧
    (∀ p ∈ B.slab false, p 1 ∈ Icc y0MidLo y0MidHi →
      p 2 ∈ Icc (B.zMid - B.αz * (B.yMid - y0MidLo)) (B.zSupHi + B.αz * (B.yMid - y0MidLo)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup)

private lemma Core.of_isStrict {B : CuBlenderBox} {F : E3 → E3} (hF : IsStrictCuBlenderMap B F) :
    Nonempty (Core B F) := by
  rw [isStrictCuBlenderMap_iff] at hF
  rcases hF with ⟨U, δGap, εL, mY, MY, mZ, MZ, ηBdy, ηSup, y0MidLo, y0MidHi, y1MidLo, y1MidHi, tU,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24⟩
  exact ⟨⟨U, δGap, εL, mY, MY, mZ, MZ, ηBdy, ηSup, y0MidLo, y0MidHi, y1MidLo, y1MidHi, tU,
    h1, h2, h3, ⟨h4, h5, h6⟩, ⟨h7, h8, h9, h10, h11, h12⟩, h13, ⟨h14, h15, h16⟩, h17, h18,
    ⟨h19, h20, h21, h22⟩, ⟨h23, h24⟩⟩⟩

private lemma Core.continuousOn_F {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) :
    ContinuousOn F B.box := c.hF_diff.continuousOn.mono c.hU_sub

private lemma Core.continuousOn_entry {B : CuBlenderBox} {F : E3 → E3} (c : Core B F)
    (i j : Fin 3) : ContinuousOn (fun p ↦ clmEntry (fderiv ℝ F p) i j) B.box := by
  have h1 : (fun p ↦ clmEntry (fderiv ℝ F p) i j) =
      fun p ↦ (fderiv ℝ F p (EuclideanSpace.single j 1)) i := by
    funext p; exact clmEntry_eq _ _ _
  rw [h1]
  exact ((EuclideanSpace.proj i).continuous.comp
    (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_continuousOn
    ((c.hF_diff.continuousOn_fderiv_of_isOpen c.hU_open le_rfl).mono c.hU_sub)

private lemma abs_lin3_le (a b c x y z : ℝ) :
    |a * x + b * y + c * z| ≤ |a| * |x| + |b| * |y| + |c| * |z| := by
  calc |a * x + b * y + c * z| ≤ |a * x + b * y| + |c * z| := abs_add_le _ _
    _ ≤ |a * x| + |b * y| + |c * z| := by gcongr; exact abs_add_le _ _
    _ = _ := by simp [abs_mul]

private lemma abs_lin3_ge (a b c x y z : ℝ) :
    |a| * |x| - |b| * |y| - |c| * |z| ≤ |a * x + b * y + c * z| := by
  have h1 := abs_sub_abs_le_abs_sub (a * x) (-(b * y + c * z))
  rw [show a * x - -(b * y + c * z) = a * x + b * y + c * z by ring, abs_neg, abs_mul] at h1
  have h2 := abs_add_le (b * y) (c * z); rw [abs_mul, abs_mul] at h2; linarith

private lemma norm_e3_le_sum (v : E3) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have h1 : ‖v‖ ≤ ‖v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ +
      ‖v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ := by
    conv_lhs => rw [hv]
    exact norm_add_le _ _
  have h2 := norm_add_le (v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  simp only [norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one,
    mul_one] at h1 h2
  linarith

private lemma integral_lt_of_continuousOn_lt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {r : ℝ} (hlt : ∀ t ∈ Icc (0 : ℝ) 1, g t < r) : ∫ t in (0 : ℝ)..1, g t < r := by
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hg
  have hle : ∫ t in (0 : ℝ)..1, g t ≤ ∫ _ in (0 : ℝ)..1, g t0 :=
    intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const (fun t ht ↦ isMaxOn_iff.mp hmax t ht)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
  exact hle.trans_lt (hlt t0 ht0)

private lemma integral_gt_of_continuousOn_gt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {r : ℝ} (hgt : ∀ t ∈ Icc (0 : ℝ) 1, r < g t) : r < ∫ t in (0 : ℝ)..1, g t := by
  have h := integral_lt_of_continuousOn_lt (g := fun t ↦ -g t) hg.neg (r := -r)
    (fun t ht ↦ neg_lt_neg (hgt t ht))
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma Core.mvt_matrix {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {b : Bool}
    {p q : E3} (hp : p ∈ B.slab b) (hq : q ∈ B.slab b) :
    ∃ M : Fin 3 → Fin 3 → ℝ, HasBlenderMatrixBounds b c.εL c.mY c.MY c.mZ c.MZ M ∧
      ∀ i : Fin 3, (F p - F q) i = M i 0 * (p - q) 0 + M i 1 * (p - q) 1 + M i 2 * (p - q) 2 := by
  let γ : ℝ → E3 := fun t ↦ (1 - t) • q + t • p
  have hγ_slab : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B.slab b := fun t ht ↦
    B.convex_slab b hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hce (i j : Fin 3) : ContinuousOn (fun t ↦ clmEntry (fderiv ℝ F (γ t)) i j) (Icc 0 1) :=
    (c.continuousOn_entry i j).comp hγ_cont.continuousOn
      (fun t ht ↦ B.slab_subset_box b (hγ_slab t ht))
  have h11c : ContinuousOn (fun t ↦ CuBlenderBox.slabSign b * clmEntry (fderiv ℝ F (γ t)) 1 1)
      (Icc 0 1) := continuousOn_const.mul (hce 1 1)
  let M : Fin 3 → Fin 3 → ℝ := fun i j ↦ ∫ t in (0 : ℝ)..1, clmEntry (fderiv ℝ F (γ t)) i j
  have habs_int {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {a r : ℝ}
      (h : ∀ t ∈ Icc (0 : ℝ) 1, |g t - a| < r) : |(∫ t in (0 : ℝ)..1, g t) - a| < r := by
    have hgt := integral_gt_of_continuousOn_gt hg (r := a - r)
      (fun t ht ↦ by linarith [(abs_lt.mp (h t ht)).1])
    have hlt := integral_lt_of_continuousOn_lt hg (r := a + r)
      (fun t ht ↦ by linarith [(abs_lt.mp (h t ht)).2])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs0 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {r : ℝ}
      (h : ∀ t ∈ Icc (0 : ℝ) 1, |g t| < r) : |∫ t in (0 : ℝ)..1, g t| < r := by
    simpa using habs_int hg (a := 0) (by simpa using h)
  have hDb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp (c.hDeriv b (γ t) (hγ_slab t ht))
  refine ⟨M, (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mpr
    ⟨habs0 (hce 0 0) (fun t ht ↦ (hDb t ht).1),
     habs_int (hce 0 1) (fun t ht ↦ (hDb t ht).2.1),
     habs0 (hce 0 2) (fun t ht ↦ (hDb t ht).2.2.1),
     habs0 (hce 1 0) (fun t ht ↦ (hDb t ht).2.2.2.1),
     by simpa only [M, intervalIntegral.integral_const_mul] using
       integral_gt_of_continuousOn_gt h11c (fun t ht ↦ (hDb t ht).2.2.2.2.1),
     by simpa only [M, intervalIntegral.integral_const_mul] using
       integral_lt_of_continuousOn_lt h11c (fun t ht ↦ (hDb t ht).2.2.2.2.2.1),
     habs0 (hce 1 2) (fun t ht ↦ (hDb t ht).2.2.2.2.2.2.1),
     habs0 (hce 2 0) (fun t ht ↦ (hDb t ht).2.2.2.2.2.2.2.1),
     habs_int (hce 2 1) (fun t ht ↦ (hDb t ht).2.2.2.2.2.2.2.2.1),
     integral_gt_of_continuousOn_gt (hce 2 2) (fun t ht ↦ (hDb t ht).2.2.2.2.2.2.2.2.2.1),
     integral_lt_of_continuousOn_lt (hce 2 2) (fun t ht ↦ (hDb t ht).2.2.2.2.2.2.2.2.2.2)⟩,
    fun i ↦ ?_⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ (F (γ s)) i)
      (clmEntry (fderiv ℝ F (γ t)) i 0 * (p - q) 0 + clmEntry (fderiv ℝ F (γ t)) i 1 * (p - q) 1 +
       clmEntry (fderiv ℝ F (γ t)) i 2 * (p - q) 2) t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hγU : γ t ∈ c.U := c.hU_sub (B.slab_subset_box b (hγ_slab t ht))
    have hFd := ((c.hF_diff.differentiableOn (by simp) (γ t) hγU).differentiableAt
      (c.hU_open.mem_nhds hγU)).hasFDerivAt
    have hγd : HasDerivAt γ (p - q) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • q + s • p)
          (((0 : ℝ) - 1) • q + (1 : ℝ) • p) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q).add
          ((hasDerivAt_id t).smul_const p)
      simpa [γ, sub_eq_add_neg, add_comm] using h1
    rw [← clmEntry_apply (fderiv ℝ F (γ t)) (p - q) i]
    exact ((EuclideanSpace.proj i).hasFDerivAt.comp (γ t) hFd).comp_hasDerivAt t hγd
  have hint (j : Fin 3) : IntervalIntegrable
      (fun t ↦ clmEntry (fderiv ℝ F (γ t)) i j * (p - q) j) volume 0 1 :=
    ((hce i j).mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hint 0).add (hint 1)).add (hint 2))
  rw [show (F (γ 1)) i - (F (γ 0)) i = (F p - F q) i by simp [γ, PiLp.sub_apply],
    intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2),
    intervalIntegral.integral_add (hint 0) (hint 1), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hftc
  exact hftc.symm

private lemma Core.gap_slab {B : CuBlenderBox} {F : E3 → E3} (c : Core B F)
    {p : E3} (hp : p ∈ B.box) (hFp : F p ∈ B.box) : p ∈ B.slab false ∨ p ∈ B.slab true := by
  by_contra h; push Not at h; rcases h with ⟨h0, h1⟩
  have hpb := CuBlenderBox.mem_box.mp hp
  have hFpb := CuBlenderBox.mem_box.mp hFp
  have h0' : p 1 < B.y0Lo ∨ B.y0Hi < p 1 := by
    by_contra hc; push Not at hc
    exact h0 (CuBlenderBox.mem_slab.mpr ⟨hpb.1, by simpa using hc, hpb.2.2⟩)
  have h1' : p 1 < B.y1Lo ∨ B.y1Hi < p 1 := by
    by_contra hc; push Not at hc
    exact h1 (CuBlenderBox.mem_slab.mpr ⟨hpb.1, by simpa using hc, hpb.2.2⟩)
  rcases h0' with hlt0 | hgt0
  · linarith [c.hGap.1 p hp hlt0.le, hFpb.2.1.2, c.hPos.1]
  · rcases h1' with hlt1 | hgt1
    · linarith [c.hGap.2.1 p hp hgt0.le hlt1.le, hFpb.2.1.1, c.hPos.1]
    · linarith [c.hGap.2.2 p hp hgt1.le, hFpb.2.1.2, c.hPos.1]

private lemma Core.uu_step {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {b : Bool}
    {M : Fin 3 → Fin 3 → ℝ} (hM : HasBlenderMatrixBounds b c.εL c.mY c.MY c.mZ c.MZ M)
    {u w : E3} (hw : ∀ i : Fin 3, w i = M i 0 * u 0 + M i 1 * u 1 + M i 2 * u 2)
    (hu : u ∈ B.uuCone) :
    w ∈ B.uuCone ∧
      (0 ≤ u 1 → (c.mY - c.εL * (B.αx + B.αz)) * u 1 ≤ CuBlenderBox.slabSign b * w 1) := by
  rcases (B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat with
    ⟨hεL, _, _, hmZ, hMZ, _, _, _, hcUUx, hcUUz, _⟩
  rcases (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp hM with
    ⟨h00, h01, h02, h10, h11l, _, h12, h20, h21, _, h22u⟩
  rcases CuBlenderBox.mem_uuCone.mp hu with ⟨hux, huz⟩
  have hsgn : |CuBlenderBox.slabSign b| = 1 := CuBlenderBox.abs_slabSign b
  have hM11 : c.mY ≤ |M 1 1| := by
    rw [← one_mul |M 1 1|, ← hsgn, ← abs_mul]; exact h11l.le.trans (le_abs_self _)
  have h01' : |M 0 1| ≤ 1 + c.εL := by linarith [abs_sub_abs_le_abs_sub (M 0 1) 1, abs_one (α := ℝ)]
  have h21' : |M 2 1| ≤ 1 + c.εL := by linarith [abs_sub_abs_le_abs_sub (M 2 1) 1, abs_one (α := ℝ)]
  have h22' : |M 2 2| ≤ c.MZ := abs_le.mpr ⟨by linarith, h22u.le⟩
  have hw1 : (c.mY - c.εL * (B.αx + B.αz)) * |u 1| ≤ |w 1| := by
    have hge := abs_lin3_ge (M 1 1) (M 1 0) (M 1 2) (u 1) (u 0) (u 2)
    rw [show M 1 1 * u 1 + M 1 0 * u 0 + M 1 2 * u 2 = w 1 by rw [hw 1]; ring] at hge
    linarith [mul_le_mul h10.le hux (abs_nonneg _) hεL.le,
      mul_le_mul h12.le huz (abs_nonneg _) hεL.le,
      mul_le_mul_of_nonneg_right hM11 (abs_nonneg (u 1)),
      show c.εL * (B.αx * |u 1|) + c.εL * (B.αz * |u 1|) = c.εL * (B.αx + B.αz) * |u 1| by ring]
  have hw0 : |w 0| ≤ (1 + c.εL * (1 + B.αx + B.αz)) * |u 1| := by
    have hle := abs_lin3_le (M 0 0) (M 0 1) (M 0 2) (u 0) (u 1) (u 2); rw [← hw 0] at hle
    linarith [mul_le_mul h00.le hux (abs_nonneg _) hεL.le,
      mul_le_mul_of_nonneg_right h01' (abs_nonneg (u 1)),
      mul_le_mul h02.le huz (abs_nonneg _) hεL.le,
      show c.εL * (B.αx * |u 1|) + (1 + c.εL) * |u 1| + c.εL * (B.αz * |u 1|) =
        (1 + c.εL * (1 + B.αx + B.αz)) * |u 1| by ring]
  have hw2 : |w 2| ≤ (1 + c.εL * (1 + B.αx + B.αz) + c.MZ * B.αz) * |u 1| := by
    have hle := abs_lin3_le (M 2 0) (M 2 1) (M 2 2) (u 0) (u 1) (u 2); rw [← hw 2] at hle
    have hpos : 0 ≤ c.εL * B.αz * |u 1| := mul_nonneg (mul_nonneg hεL.le B.hαz.le) (abs_nonneg _)
    linarith [mul_le_mul h20.le hux (abs_nonneg _) hεL.le,
      mul_le_mul_of_nonneg_right h21' (abs_nonneg (u 1)),
      mul_le_mul h22' huz (abs_nonneg _) (by linarith),
      show c.εL * (B.αx * |u 1|) + (1 + c.εL) * |u 1| + c.MZ * (B.αz * |u 1|) +
        c.εL * B.αz * |u 1| = (1 + c.εL * (1 + B.αx + B.αz) + c.MZ * B.αz) * |u 1| by ring]
  refine ⟨CuBlenderBox.mem_uuCone.mpr
    ⟨hw0.trans ((mul_le_mul_of_nonneg_right hcUUx.le (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw1 B.hαx.le)),
     hw2.trans ((mul_le_mul_of_nonneg_right hcUUz.le (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw1 B.hαz.le))⟩, fun hu1 ↦ ?_⟩
  rw [abs_of_nonneg hu1] at hux huz
  rw [show CuBlenderBox.slabSign b * w 1 = CuBlenderBox.slabSign b * M 1 1 * u 1 +
    CuBlenderBox.slabSign b * M 1 0 * u 0 + CuBlenderBox.slabSign b * M 1 2 * u 2 by
    rw [hw 1]; ring]
  have ha : |CuBlenderBox.slabSign b * M 1 0 * u 0| ≤ c.εL * B.αx * u 1 := by
    rw [abs_mul, abs_mul, hsgn, one_mul, mul_assoc]
    exact mul_le_mul h10.le hux (abs_nonneg _) hεL.le
  have hb : |CuBlenderBox.slabSign b * M 1 2 * u 2| ≤ c.εL * B.αz * u 1 := by
    rw [abs_mul, abs_mul, hsgn, one_mul, mul_assoc]
    exact mul_le_mul h12.le huz (abs_nonneg _) hεL.le
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).1, mul_le_mul_of_nonneg_right h11l.le hu1,
    show (c.mY - c.εL * (B.αx + B.αz)) * u 1 =
      c.mY * u 1 - c.εL * B.αx * u 1 - c.εL * B.αz * u 1 by ring]

private lemma Core.uCone_step {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {b : Bool}
    {M : Fin 3 → Fin 3 → ℝ} (hM : HasBlenderMatrixBounds b c.εL c.mY c.MY c.mZ c.MZ M)
    {u w : E3} (hw : ∀ i : Fin 3, w i = M i 0 * u 0 + M i 1 * u 1 + M i 2 * u 2)
    (hu : u ∈ B.uCone) :
    w ∈ B.uCone ∧
      min (c.mY - c.εL * B.β - B.cWeight * (1 + c.εL * (1 + B.β)))
          (c.mZ - c.εL * B.β - c.εL * (1 + B.β) / B.cWeight) * B.uWeightNorm u ≤
        B.uWeightNorm w := by
  rcases (B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat with
    ⟨hεL, _, _, _, _, htU0, htU1, _, _, _, hcU1, hcU2, _⟩
  rcases (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp hM with
    ⟨h00, h01, h02, h10, h11l, _, h12, h20, h21, h22l, _⟩
  have hsgn : |CuBlenderBox.slabSign b| = 1 := CuBlenderBox.abs_slabSign b
  have hM11 : c.mY ≤ |M 1 1| := by
    rw [← one_mul |M 1 1|, ← hsgn, ← abs_mul]; exact h11l.le.trans (le_abs_self _)
  have hM22 : c.mZ ≤ |M 2 2| := h22l.le.trans (le_abs_self _)
  have h01' : |M 0 1| ≤ 1 + c.εL := by linarith [abs_sub_abs_le_abs_sub (M 0 1) 1, abs_one (α := ℝ)]
  have h21' : |M 2 1| ≤ 1 + c.εL := by linarith [abs_sub_abs_le_abs_sub (M 2 1) 1, abs_one (α := ℝ)]
  set R := max |u 1| |u 2|
  have hR0 : 0 ≤ R := le_max_of_le_left (abs_nonneg _)
  have hu0 : |u 0| ≤ B.β * R := CuBlenderBox.mem_uCone.mp hu
  have hw0_le : |w 0| ≤ (1 + c.εL) * |u 1| + c.εL * (B.β + 1) * R := by
    have hle := abs_lin3_le (M 0 0) (M 0 1) (M 0 2) (u 0) (u 1) (u 2); rw [← hw 0] at hle
    linarith [mul_le_mul h00.le hu0 (abs_nonneg _) hεL.le,
      mul_le_mul_of_nonneg_right h01' (abs_nonneg (u 1)),
      mul_le_mul h02.le (le_max_right |u 1| |u 2|) (abs_nonneg _) hεL.le,
      show c.εL * (B.β * R) + c.εL * R = c.εL * (B.β + 1) * R by ring]
  have hw1_ge : c.mY * |u 1| - c.εL * |u 0| - c.εL * |u 2| ≤ |w 1| := by
    have hge := abs_lin3_ge (M 1 1) (M 1 0) (M 1 2) (u 1) (u 0) (u 2)
    rw [show M 1 1 * u 1 + M 1 0 * u 0 + M 1 2 * u 2 = w 1 by rw [hw 1]; ring] at hge
    linarith [mul_le_mul_of_nonneg_right hM11 (abs_nonneg (u 1)),
      mul_le_mul_of_nonneg_right h10.le (abs_nonneg (u 0)),
      mul_le_mul_of_nonneg_right h12.le (abs_nonneg (u 2))]
  have hw2_ge : c.mZ * |u 2| - (1 + c.εL) * |u 1| - c.εL * |u 0| ≤ |w 2| := by
    have hge := abs_lin3_ge (M 2 2) (M 2 0) (M 2 1) (u 2) (u 0) (u 1)
    rw [show M 2 2 * u 2 + M 2 0 * u 0 + M 2 1 * u 1 = w 2 by rw [hw 2]; ring] at hge
    linarith [mul_le_mul_of_nonneg_right hM22 (abs_nonneg (u 2)),
      mul_le_mul_of_nonneg_right h20.le (abs_nonneg (u 0)),
      mul_le_mul_of_nonneg_right h21' (abs_nonneg (u 1))]
  constructor
  · rw [CuBlenderBox.mem_uCone]
    by_cases hcase : c.tU * R ≤ |u 1|
    · have hdiv : c.εL * (B.β + 1) * R ≤ c.εL * (B.β + 1) / c.tU * |u 1| := by
        calc c.εL * (B.β + 1) * R ≤ c.εL * (B.β + 1) * (|u 1| / c.tU) :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ htU0).mpr (by linarith))
                (mul_nonneg hεL.le (by linarith [B.hβ]))
          _ = _ := by ring
      have h02 : c.εL * |u 0| + c.εL * |u 2| ≤ c.εL * (B.β + 1) * R := by
        linarith [mul_le_mul_of_nonneg_left hu0 hεL.le,
          mul_le_mul_of_nonneg_left (le_max_right |u 1| |u 2|) hεL.le,
          show c.εL * (B.β * R) + c.εL * R = c.εL * (B.β + 1) * R by ring]
      have hw1' : (c.mY - c.εL * (B.β + 1) / c.tU) * |u 1| ≤ |w 1| := by
        linarith [show (c.mY - c.εL * (B.β + 1) / c.tU) * |u 1| =
          c.mY * |u 1| - c.εL * (B.β + 1) / c.tU * |u 1| by ring]
      calc |w 0| ≤ (1 + c.εL + c.εL * (B.β + 1) / c.tU) * |u 1| := by linarith
        _ ≤ B.β * (c.mY - c.εL * (B.β + 1) / c.tU) * |u 1| :=
          mul_le_mul_of_nonneg_right hcU1.le (abs_nonneg _)
        _ ≤ B.β * max |w 1| |w 2| := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw1'.trans (le_max_left _ _)) B.hβ.le
    · push Not at hcase
      have hu2_eq : |u 2| = R := by
        rcases eq_or_lt_of_le hR0 with h0 | hpos
        · linarith [abs_nonneg (u 2), le_max_right |u 1| |u 2|]
        · have hlt : |u 1| < R := hcase.trans (by nlinarith)
          rcases le_total |u 1| |u 2| with hle | hle
          · simp [R, max_eq_right hle]
          · exfalso; rw [show R = |u 1| from max_eq_left hle] at hlt; exact lt_irrefl _ hlt
      rw [hu2_eq] at hw2_ge
      have h1m := mul_le_mul_of_nonneg_left hcase.le (by linarith : (0 : ℝ) ≤ 1 + c.εL)
      have h0m := mul_le_mul_of_nonneg_left hu0 hεL.le
      have hw2' : (c.mZ - (1 + c.εL) * c.tU - c.εL * B.β) * R ≤ |w 2| := by
        linarith [show (c.mZ - (1 + c.εL) * c.tU - c.εL * B.β) * R =
          c.mZ * R - (1 + c.εL) * (c.tU * R) - c.εL * (B.β * R) by ring]
      calc |w 0| ≤ ((1 + c.εL) * c.tU + c.εL * (B.β + 1)) * R := by
            linarith [show (1 + c.εL) * (c.tU * R) + c.εL * (B.β + 1) * R =
              ((1 + c.εL) * c.tU + c.εL * (B.β + 1)) * R by ring]
        _ ≤ B.β * (c.mZ - (1 + c.εL) * c.tU - c.εL * B.β) * R :=
          mul_le_mul_of_nonneg_right hcU2.le hR0
        _ ≤ B.β * max |w 1| |w 2| := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw2'.trans (le_max_right _ _)) B.hβ.le
  · have hu0_sum : |u 0| ≤ B.β * (|u 1| + |u 2|) :=
      hu0.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
        B.hβ.le)
    have hdiv : c.εL * (1 + B.β) / B.cWeight * (B.cWeight * |u 2|) =
        c.εL * (1 + B.β) * |u 2| := by field_simp [B.hcWeight.ne']
    have h1 : c.εL * |u 0| ≤ c.εL * B.β * (|u 1| + |u 2|) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu0_sum hεL.le
    have hcomb : (c.mY - c.εL * B.β - B.cWeight * (1 + c.εL * (1 + B.β))) * |u 1| +
        (c.mZ - c.εL * B.β - c.εL * (1 + B.β) / B.cWeight) * (B.cWeight * |u 2|) ≤
        |w 1| + B.cWeight * |w 2| := by
      linarith [mul_le_mul_of_nonneg_left hw2_ge B.hcWeight.le,
        mul_le_mul_of_nonneg_left h1 B.hcWeight.le]
    simp only [CuBlenderBox.uWeightNorm_apply]
    linarith [mul_le_mul_of_nonneg_right
        (min_le_left (c.mY - c.εL * B.β - B.cWeight * (1 + c.εL * (1 + B.β)))
          (c.mZ - c.εL * B.β - c.εL * (1 + B.β) / B.cWeight)) (abs_nonneg (u 1)),
      mul_le_mul_of_nonneg_right
        (min_le_right (c.mY - c.εL * B.β - B.cWeight * (1 + c.εL * (1 + B.β)))
          (c.mZ - c.εL * B.β - c.εL * (1 + B.β) / B.cWeight))
        (mul_nonneg B.hcWeight.le (abs_nonneg (u 2)))]

private lemma Core.sCone_step {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {b : Bool}
    {M : Fin 3 → Fin 3 → ℝ} (hM : HasBlenderMatrixBounds b c.εL c.mY c.MY c.mZ c.MZ M)
    {u w : E3} (hw : ∀ i : Fin 3, w i = M i 0 * u 0 + M i 1 * u 1 + M i 2 * u 2)
    (hu : u ∈ B.sCone) (hws : w ∈ B.sCone) :
    |w 0| ≤ ((1 + c.εL) * (c.εL * (1 + B.β⁻¹) ^ 2 / (c.mY - B.β⁻¹ * (1 + c.εL))) +
      c.εL * (1 + B.β⁻¹)) * |u 0| := by
  rcases (B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat with
    ⟨hεL, _, _, _, _, _, _, _, _, _, _, _, _, _, hcS1, _⟩
  rcases (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp hM with
    ⟨h00, h01, h02, h10, h11l, _, h12, _, _, _, _⟩
  have hsgn : |CuBlenderBox.slabSign b| = 1 := CuBlenderBox.abs_slabSign b
  have hM11 : c.mY ≤ |M 1 1| := by
    rw [← one_mul |M 1 1|, ← hsgn, ← abs_mul]; exact h11l.le.trans (le_abs_self _)
  have h01' : |M 0 1| ≤ 1 + c.εL := by linarith [abs_sub_abs_le_abs_sub (M 0 1) 1, abs_one (α := ℝ)]
  have hu2 : |u 2| ≤ B.β⁻¹ * |u 0| := (le_max_right _ _).trans (CuBlenderBox.mem_sCone.mp hu)
  have hw1_le : |w 1| ≤ B.β⁻¹ * |w 0| := (le_max_left _ _).trans (CuBlenderBox.mem_sCone.mp hws)
  have hw0_le : |w 0| ≤ (1 + c.εL) * |u 1| + c.εL * (1 + B.β⁻¹) * |u 0| := by
    have hle := abs_lin3_le (M 0 0) (M 0 1) (M 0 2) (u 0) (u 1) (u 2); rw [← hw 0] at hle
    linarith [mul_le_mul_of_nonneg_right h00.le (abs_nonneg (u 0)),
      mul_le_mul_of_nonneg_right h01' (abs_nonneg (u 1)),
      mul_le_mul h02.le hu2 (abs_nonneg _) hεL.le,
      show c.εL * |u 0| + c.εL * (B.β⁻¹ * |u 0|) = c.εL * (1 + B.β⁻¹) * |u 0| by ring]
  have hw1_ge : c.mY * |u 1| - c.εL * (1 + B.β⁻¹) * |u 0| ≤ |w 1| := by
    have hge := abs_lin3_ge (M 1 1) (M 1 0) (M 1 2) (u 1) (u 0) (u 2)
    rw [show M 1 1 * u 1 + M 1 0 * u 0 + M 1 2 * u 2 = w 1 by rw [hw 1]; ring] at hge
    linarith [mul_le_mul_of_nonneg_right hM11 (abs_nonneg (u 1)),
      mul_le_mul_of_nonneg_right h10.le (abs_nonneg (u 0)),
      mul_le_mul h12.le hu2 (abs_nonneg _) hεL.le,
      show c.εL * |u 0| + c.εL * (B.β⁻¹ * |u 0|) = c.εL * (1 + B.β⁻¹) * |u 0| by ring]
  have hu1_le : |u 1| ≤ (c.εL * (1 + B.β⁻¹) ^ 2 / (c.mY - B.β⁻¹ * (1 + c.εL))) * |u 0| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hcS1)]
    have hcomb := hw1_ge.trans (hw1_le.trans (mul_le_mul_of_nonneg_left hw0_le
      (inv_nonneg.mpr B.hβ.le)))
    linarith [show c.εL * (1 + B.β⁻¹) * |u 0| + B.β⁻¹ * (c.εL * (1 + B.β⁻¹) * |u 0|) =
        c.εL * (1 + B.β⁻¹) ^ 2 * |u 0| by ring,
      show (c.mY - B.β⁻¹ * (1 + c.εL)) * |u 1| =
        c.mY * |u 1| - B.β⁻¹ * ((1 + c.εL) * |u 1|) by ring]
  linarith [mul_le_mul_of_nonneg_left hu1_le (by linarith : (0 : ℝ) ≤ 1 + c.εL),
    show ((1 + c.εL) * (c.εL * (1 + B.β⁻¹) ^ 2 / (c.mY - B.β⁻¹ * (1 + c.εL))) +
        c.εL * (1 + B.β⁻¹)) * |u 0| =
      (1 + c.εL) * (c.εL * (1 + B.β⁻¹) ^ 2 / (c.mY - B.β⁻¹ * (1 + c.εL)) * |u 0|) +
        c.εL * (1 + B.β⁻¹) * |u 0| by ring]

private lemma Core.orbit_dist_le {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (N : ℕ) (sym : ℤ → Bool) (orb₁ orb₂ : ℤ → E3),
        (∀ k ∈ Icc (-(N : ℤ)) N, orb₁ k ∈ B.slab (sym k) ∧ orb₂ k ∈ B.slab (sym k)) →
        (∀ k ∈ Ico (-(N : ℤ)) N, F (orb₁ k) = orb₁ (k + 1) ∧ F (orb₂ k) = orb₂ (k + 1)) →
        ‖orb₁ 0 - orb₂ 0‖ ≤ C * ρ ^ N := by
  rcases (B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat with
    ⟨hεL, _, _, _, _, _, _, _, _, _, _, _, hcW1, hcW2, hcS1, hcS2, _, _⟩
  let lamU := min (c.mY - c.εL * B.β - B.cWeight * (1 + c.εL * (1 + B.β)))
    (c.mZ - c.εL * B.β - c.εL * (1 + B.β) / B.cWeight)
  let lamS := (1 + c.εL) * (c.εL * (1 + B.β⁻¹) ^ 2 / (c.mY - B.β⁻¹ * (1 + c.εL))) +
    c.εL * (1 + B.β⁻¹)
  have hlamU : 1 < lamU := lt_min hcW1 hcW2
  have hlamU0 : 0 < lamU := zero_lt_one.trans hlamU
  have hlamS0 : 0 ≤ lamS := by
    have := sub_pos.mpr hcS1; have := inv_pos.mpr B.hβ; positivity
  let ρ := max lamU⁻¹ lamS
  have hρ0 : 0 ≤ ρ := le_max_of_le_right hlamS0
  have hρ1 : ρ < 1 := max_lt (inv_lt_one_of_one_lt₀ hlamU) hcS2
  let Du := (B.yHi - B.yLo) + B.cWeight * (B.zHi - B.zLo)
  let Cu := (B.β * max 1 B.cWeight⁻¹ + 1 + B.cWeight⁻¹) * Du
  let Cs := (1 + 2 * B.β⁻¹) * (B.xHi - B.xLo)
  let C := max Cu Cs
  have hDu : 0 ≤ Du := by
    have := B.yLo_lt_yHi; have := B.zLo_lt_zHi; have := B.hcWeight; positivity
  have hCu : 0 ≤ Cu := by have := B.hβ; have := B.hcWeight; positivity
  refine ⟨C, ρ, le_max_of_le_left hCu, hρ0, hρ1, fun N sym orb₁ orb₂ hslab hstep ↦ ?_⟩
  have hstep_mvt (k : ℤ) (hk : k ∈ Ico (-(N : ℤ)) N) :
      ∃ M : Fin 3 → Fin 3 → ℝ, HasBlenderMatrixBounds (sym k) c.εL c.mY c.MY c.mZ c.MZ M ∧
        ∀ i : Fin 3, (orb₁ (k + 1) - orb₂ (k + 1)) i =
          M i 0 * (orb₁ k - orb₂ k) 0 + M i 1 * (orb₁ k - orb₂ k) 1 +
          M i 2 * (orb₁ k - orb₂ k) 2 := by
    obtain ⟨M, hM, hMeq⟩ := c.mvt_matrix (hslab k ⟨hk.1, hk.2.le⟩).1 (hslab k ⟨hk.1, hk.2.le⟩).2
    exact ⟨M, hM, fun i ↦ by rw [← (hstep k hk).1, ← (hstep k hk).2]; exact hMeq i⟩
  by_cases hu0 : orb₁ 0 - orb₂ 0 ∈ B.uCone
  · have hind : ∀ n : ℕ, n ≤ N → orb₁ n - orb₂ n ∈ B.uCone ∧
        lamU ^ n * B.uWeightNorm (orb₁ 0 - orb₂ 0) ≤ B.uWeightNorm (orb₁ n - orb₂ n) := by
      intro n hn; induction n with
      | zero => simp [hu0]
      | succ m ih =>
        obtain ⟨hum, hwm⟩ := ih (Nat.le_of_succ_le hn)
        obtain ⟨M, hM, hMeq⟩ := hstep_mvt m ⟨by omega, by omega⟩
        obtain ⟨hu', hw'⟩ := c.uCone_step hM hMeq hum
        exact ⟨by simpa [Nat.cast_succ] using hu', by
          simpa [Nat.cast_succ, pow_succ, mul_assoc, mul_left_comm] using
            (mul_le_mul_of_nonneg_left hwm hlamU0.le).trans hw'⟩
    have hWN : B.uWeightNorm (orb₁ N - orb₂ N) ≤ Du := by
      have hN := hslab N ⟨by omega, le_rfl⟩
      have hN1 := CuBlenderBox.mem_box.mp (B.slab_subset_box _ hN.1)
      have hN2 := CuBlenderBox.mem_box.mp (B.slab_subset_box _ hN.2)
      have h1 : |(orb₁ N - orb₂ N) 1| ≤ B.yHi - B.yLo := by
        rw [PiLp.sub_apply, abs_le]
        exact ⟨by linarith [hN1.2.1.1, hN2.2.1.2], by linarith [hN1.2.1.2, hN2.2.1.1]⟩
      have h2 : |(orb₁ N - orb₂ N) 2| ≤ B.zHi - B.zLo := by
        rw [PiLp.sub_apply, abs_le]
        exact ⟨by linarith [hN1.2.2.1, hN2.2.2.2], by linarith [hN1.2.2.2, hN2.2.2.1]⟩
      simp only [CuBlenderBox.uWeightNorm_apply, Du]
      linarith [mul_le_mul_of_nonneg_left h2 B.hcWeight.le]
    have hW0 : B.uWeightNorm (orb₁ 0 - orb₂ 0) ≤ Du * ρ ^ N := by
      have h1 : B.uWeightNorm (orb₁ 0 - orb₂ 0) ≤ Du * lamU⁻¹ ^ N := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hlamU0 N)]; linarith [(hind N le_rfl).2]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hlamU0.le) (le_max_left _ _) N) hDu)
    set v := orb₁ 0 - orb₂ 0
    have hv1 : |v 1| ≤ B.uWeightNorm v := by
      simp only [CuBlenderBox.uWeightNorm_apply]
      linarith [mul_nonneg B.hcWeight.le (abs_nonneg (v 2))]
    have hv2 : |v 2| ≤ B.cWeight⁻¹ * B.uWeightNorm v := by
      rw [inv_mul_eq_div, le_div_iff₀ B.hcWeight]; simp only [CuBlenderBox.uWeightNorm_apply]
      linarith [abs_nonneg (v 1)]
    have hv0 : |v 0| ≤ B.β * max 1 B.cWeight⁻¹ * B.uWeightNorm v := by
      have h1 : |v 1| ≤ max 1 B.cWeight⁻¹ * B.uWeightNorm v := by
        have hm := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) B.cWeight⁻¹)
          (B.uWeightNorm_nonneg v)
        linarith
      have h2 : |v 2| ≤ max 1 B.cWeight⁻¹ * B.uWeightNorm v :=
        hv2.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) B.cWeight⁻¹)
          (B.uWeightNorm_nonneg v))
      exact (CuBlenderBox.mem_uCone.mp hu0).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (max_le h1 h2) B.hβ.le)
    calc ‖v‖ ≤ (B.β * max 1 B.cWeight⁻¹ + 1 + B.cWeight⁻¹) * B.uWeightNorm v := by
          linarith [norm_e3_le_sum v]
      _ ≤ Cu * ρ ^ N := by
          have : 0 ≤ B.β * max 1 B.cWeight⁻¹ + 1 + B.cWeight⁻¹ := by
            have := B.hβ; have := B.hcWeight; positivity
          simpa [Cu, mul_assoc] using mul_le_mul_of_nonneg_left hW0 this
      _ ≤ C * ρ ^ N := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ0 N)
  · have hnotu : ∀ n : ℕ, n ≤ N → orb₁ (-(n : ℤ)) - orb₂ (-(n : ℤ)) ∉ B.uCone := by
      intro n hn hmem
      have hfwd : ∀ k : ℕ, k ≤ n → orb₁ (-(n : ℤ) + k) - orb₂ (-(n : ℤ) + k) ∈ B.uCone := by
        intro k hk; induction k with
        | zero => simpa using hmem
        | succ m ih =>
          obtain ⟨M, hM, hMeq⟩ := hstep_mvt (-(n : ℤ) + m) ⟨by omega, by omega⟩
          have hk' : -(n : ℤ) + ↑m + 1 = -(n : ℤ) + ↑(m + 1) := by omega
          simpa [hk'] using (c.uCone_step hM hMeq (ih (Nat.le_of_succ_le hk))).1
      have hfin := hfwd n le_rfl; rw [neg_add_cancel] at hfin; exact hu0 hfin
    have hscone (n : ℕ) (hn : n ≤ N) : orb₁ (-(n : ℤ)) - orb₂ (-(n : ℤ)) ∈ B.sCone := by
      have h := hnotu n hn; simp only [CuBlenderBox.mem_uCone, not_le] at h
      rw [CuBlenderBox.mem_sCone, inv_mul_eq_div, le_div_iff₀ B.hβ]; linarith
    have hind : ∀ n : ℕ, n ≤ N →
        |(orb₁ 0 - orb₂ 0) 0| ≤ lamS ^ n * |(orb₁ (-(n : ℤ)) - orb₂ (-(n : ℤ))) 0| := by
      intro n hn; induction n with
      | zero => simp
      | succ m ih =>
        obtain ⟨M, hM, hMeq⟩ := hstep_mvt (-((m + 1 : ℕ) : ℤ)) ⟨by omega, by omega⟩
        rw [show (-((m + 1 : ℕ) : ℤ) + 1) = -(m : ℤ) by omega] at hMeq
        have h1 : |(orb₁ (-(m : ℤ)) - orb₂ (-(m : ℤ))) 0| ≤
            lamS * |(orb₁ (-((m + 1 : ℕ) : ℤ)) - orb₂ (-((m + 1 : ℕ) : ℤ))) 0| :=
          c.sCone_step hM hMeq (hscone (m + 1) hn) (hscone m (Nat.le_of_succ_le hn))
        calc |(orb₁ 0 - orb₂ 0) 0|
            ≤ lamS ^ m * |(orb₁ (-(m : ℤ)) - orb₂ (-(m : ℤ))) 0| := ih (Nat.le_of_succ_le hn)
          _ ≤ lamS ^ (m + 1) * |(orb₁ (-((m + 1 : ℕ) : ℤ)) - orb₂ (-((m + 1 : ℕ) : ℤ))) 0| := by
            simpa [pow_succ, mul_assoc, mul_left_comm] using
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hlamS0 m)
    have hxN : |(orb₁ (-(N : ℤ)) - orb₂ (-(N : ℤ))) 0| ≤ B.xHi - B.xLo := by
      have hN := hslab (-(N : ℤ)) ⟨le_rfl, by omega⟩
      have hN1 := CuBlenderBox.mem_box.mp (B.slab_subset_box _ hN.1)
      have hN2 := CuBlenderBox.mem_box.mp (B.slab_subset_box _ hN.2)
      rw [PiLp.sub_apply, abs_le]
      exact ⟨by linarith [hN1.1.1, hN2.1.2], by linarith [hN1.1.2, hN2.1.1]⟩
    have hv0 : |(orb₁ 0 - orb₂ 0) 0| ≤ (B.xHi - B.xLo) * ρ ^ N := by
      calc |(orb₁ 0 - orb₂ 0) 0|
          ≤ lamS ^ N * |(orb₁ (-(N : ℤ)) - orb₂ (-(N : ℤ))) 0| := hind N le_rfl
        _ ≤ lamS ^ N * (B.xHi - B.xLo) := mul_le_mul_of_nonneg_left hxN (pow_nonneg hlamS0 N)
        _ = (B.xHi - B.xLo) * lamS ^ N := mul_comm _ _
        _ ≤ (B.xHi - B.xLo) * ρ ^ N := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlamS0 (le_max_right _ _) N) (sub_nonneg.mpr B.hx.le)
    have hs0 := hscone 0 (Nat.zero_le N)
    simp only [Nat.cast_zero, neg_zero, CuBlenderBox.mem_sCone] at hs0
    set v := orb₁ 0 - orb₂ 0
    have hv1 : |v 1| ≤ B.β⁻¹ * |v 0| := (le_max_left _ _).trans hs0
    have hv2 : |v 2| ≤ B.β⁻¹ * |v 0| := (le_max_right _ _).trans hs0
    calc ‖v‖ ≤ (1 + 2 * B.β⁻¹) * |v 0| := by linarith [norm_e3_le_sum v]
      _ ≤ Cs * ρ ^ N := by
        simpa [Cs, mul_assoc] using mul_le_mul_of_nonneg_left hv0 (by have := B.hβ; positivity)
      _ ≤ C * ρ ^ N := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0 N)

/-! ### 2. Graph pushforward, symbolic dynamics, and fixed points -/

private lemma Core.pushUSurface {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) (b : Bool)
    {S : ℝ × ℝ → E3} (hS : IsUSurface B S) :
    ∃ S' : ℝ × ℝ → E3, IsUSurface B S' ∧
      ∀ q ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi,
        ∃ p ∈ Icc (B.slabYLo b) (B.slabYHi b) ×ˢ Icc B.zLo B.zHi, F (S p) = S' q := by
  rcases isUSurface_iff.mp hS with ⟨hS_cont, hS_id, hS_box, hS_cone⟩
  rcases (B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat with
    ⟨hεL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcSrf1, _⟩
  set Y := Icc B.yLo B.yHi; set Yb := Icc (B.slabYLo b) (B.slabYHi b); set Z := Icc B.zLo B.zHi
  have hS_slab {p : ℝ × ℝ} (hp : p ∈ Yb ×ˢ Z) : S p ∈ B.slab b := by
    have hpY : p ∈ Y ×ˢ Z := ⟨B.slabY_subset b hp.1, hp.2⟩
    have hb := CuBlenderBox.mem_box.mp (hS_box p hpY)
    exact CuBlenderBox.mem_slab.mpr ⟨hb.1, by rw [(hS_id p hpY).1]; exact hp.1, hb.2.2⟩
  have hden : 0 < c.mY - c.εL * B.β := by linarith [mul_pos hεL (by linarith [B.hβ] : 0 < 1 + B.β)]
  let cYZ := c.εL * (1 + B.β) / (c.mY - c.εL * B.β)
  have hcYZ0 : 0 ≤ cYZ := div_nonneg (mul_nonneg hεL.le (by linarith [B.hβ])) hden.le
  have hy_lip {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ Yb ×ˢ Z) (hp₂ : p₂ ∈ Yb ×ˢ Z)
      (h1eq : (F (S p₁)) 1 = (F (S p₂)) 1) : |p₁.1 - p₂.1| ≤ cYZ * |p₁.2 - p₂.2| := by
    obtain ⟨M, hM, hMeq⟩ := c.mvt_matrix (hS_slab hp₁) (hS_slab hp₂)
    have hM' := (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp hM
    have hu1 : (S p₁ - S p₂) 1 = p₁.1 - p₂.1 := by
      rw [PiLp.sub_apply, (hS_id _ ⟨B.slabY_subset b hp₁.1, hp₁.2⟩).1,
        (hS_id _ ⟨B.slabY_subset b hp₂.1, hp₂.2⟩).1]
    have hu2 : (S p₁ - S p₂) 2 = p₁.2 - p₂.2 := by
      rw [PiLp.sub_apply, (hS_id _ ⟨B.slabY_subset b hp₁.1, hp₁.2⟩).2,
        (hS_id _ ⟨B.slabY_subset b hp₂.1, hp₂.2⟩).2]
    have hu0 : |(S p₁ - S p₂) 0| ≤ B.β * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
      have hu := hS_cone p₁ ⟨B.slabY_subset b hp₁.1, hp₁.2⟩ p₂ ⟨B.slabY_subset b hp₂.1, hp₂.2⟩
      rw [CuBlenderBox.mem_uCone, hu1, hu2] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
        B.hβ.le)
    have hsgn : |CuBlenderBox.slabSign b| = 1 := CuBlenderBox.abs_slabSign b
    have hM11 : c.mY ≤ |M 1 1| := by
      rw [← one_mul |M 1 1|, ← hsgn, ← abs_mul]; exact hM'.2.2.2.2.1.le.trans (le_abs_self _)
    have hge := abs_lin3_ge (M 1 1) (M 1 0) (M 1 2) ((S p₁ - S p₂) 1) ((S p₁ - S p₂) 0)
      ((S p₁ - S p₂) 2)
    have h0 : M 1 1 * (S p₁ - S p₂) 1 + M 1 0 * (S p₁ - S p₂) 0 + M 1 2 * (S p₁ - S p₂) 2 = 0 := by
      have := hMeq 1; rw [PiLp.sub_apply, h1eq, sub_self] at this; linarith
    rw [h0, abs_zero, hu1, hu2] at hge; rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith [mul_le_mul_of_nonneg_right hM11 (abs_nonneg (p₁.1 - p₂.1)),
      mul_le_mul hM'.2.2.2.1.le hu0 (abs_nonneg _) hεL.le,
      mul_le_mul_of_nonneg_right hM'.2.2.2.2.2.2.1.le (abs_nonneg (p₁.2 - p₂.2)),
      show (c.mY - c.εL * B.β) * |p₁.1 - p₂.1| =
        c.mY * |p₁.1 - p₂.1| - c.εL * (B.β * |p₁.1 - p₂.1|) by ring,
      show c.εL * (1 + B.β) * |p₁.2 - p₂.2| =
        c.εL * (B.β * |p₁.2 - p₂.2|) + c.εL * |p₁.2 - p₂.2| by ring]
  have hy_ex (yStar : ℝ) (hyStar : yStar ∈ Y) (z : ℝ) (hz : z ∈ Z) :
      ∃ y ∈ Yb, (F (S (y, z))) 1 = yStar := by
    have hcont : ContinuousOn (fun y ↦ (F (S (y, z))) 1) Yb :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
        (c.continuousOn_F.comp (hS_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun y hy ↦ ⟨B.slabY_subset b hy, hz⟩))
          (fun y hy ↦ hS_box _ ⟨B.slabY_subset b hy, hz⟩))
    cases b with
    | true =>
      simp only [Yb, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true] at hcont ⊢
      have hlo : (F (S (B.y1Lo, z))) 1 < B.yLo := by
        have hp : (B.y1Lo, z) ∈ Y ×ˢ Z :=
          ⟨B.slabY_subset true (by simp [B.hy1.le]), hz⟩
        linarith [c.hGap.2.1 _ (hS_box _ hp) (by linarith [B.hy0Mid, B.hyMid1, (hS_id _ hp).1])
          (hS_id _ hp).1.le, c.hPos.1]
      have hhi : B.yHi < (F (S (B.y1Hi, z))) 1 := by
        have hp : (B.y1Hi, z) ∈ Y ×ˢ Z :=
          ⟨B.slabY_subset true (by simp [B.hy1.le]), hz⟩
        linarith [c.hGap.2.2 _ (hS_box _ hp) (hS_id _ hp).1.ge, c.hPos.1]
      exact intermediate_value_Icc B.hy1.le hcont ⟨hlo.le.trans hyStar.1, hyStar.2.trans hhi.le⟩
    | false =>
      simp only [Yb, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false] at hcont ⊢
      have hlo : B.yHi < (F (S (B.y0Lo, z))) 1 := by
        have hp : (B.y0Lo, z) ∈ Y ×ˢ Z :=
          ⟨B.slabY_subset false (by simp [B.hy0.le]), hz⟩
        linarith [c.hGap.1 _ (hS_box _ hp) (hS_id _ hp).1.le, c.hPos.1]
      have hhi : (F (S (B.y0Hi, z))) 1 < B.yLo := by
        have hp : (B.y0Hi, z) ∈ Y ×ˢ Z :=
          ⟨B.slabY_subset false (by simp [B.hy0.le]), hz⟩
        linarith [c.hGap.2.1 _ (hS_box _ hp) (hS_id _ hp).1.ge
          (by linarith [B.hy0Mid, B.hyMid1, (hS_id _ hp).1]), c.hPos.1]
      exact intermediate_value_Icc' B.hy0.le hcont ⟨hhi.le.trans hyStar.1, hyStar.2.trans hlo.le⟩
  have hsol (q : ℝ × ℝ) (hq : q ∈ Y ×ˢ Z) :
      ∃ p ∈ Yb ×ˢ Z, (F (S p)) 1 = q.1 ∧ (F (S p)) 2 = q.2 := by
    let ySol : ℝ → ℝ := fun z ↦ if hz : z ∈ Z then (hy_ex q.1 hq.1 z hz).choose else 0
    have hySol_mem {z : ℝ} (hz : z ∈ Z) : ySol z ∈ Yb := by
      simp only [ySol, hz, ↓reduceDIte]; exact (hy_ex q.1 hq.1 z hz).choose_spec.1
    have hySol_eq {z : ℝ} (hz : z ∈ Z) : (F (S (ySol z, z))) 1 = q.1 := by
      simp only [ySol, hz, ↓reduceDIte]; exact (hy_ex q.1 hq.1 z hz).choose_spec.2
    have hySol_cont : ContinuousOn ySol Z := by
      rw [Metric.continuousOn_iff]; intro z hz ε hε
      refine ⟨ε / (cYZ + 1), div_pos hε (by linarith), fun z' hz' hdist ↦ ?_⟩
      have hlip := hy_lip ⟨hySol_mem hz', hz'⟩ ⟨hySol_mem hz, hz⟩
        ((hySol_eq hz').trans (hySol_eq hz).symm)
      rw [Real.dist_eq] at hdist ⊢
      calc |ySol z' - ySol z| ≤ cYZ * |z' - z| := hlip
        _ ≤ (cYZ + 1) * |z' - z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (cYZ + 1) * (ε / (cYZ + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := by field_simp [show cYZ + 1 ≠ 0 by linarith]
    have hg_cont : ContinuousOn (fun z ↦ (F (S (ySol z, z))) 2) Z :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
        (c.continuousOn_F.comp (hS_cont.comp (hySol_cont.prodMk continuousOn_id)
          (fun z hz ↦ ⟨B.slabY_subset b (hySol_mem hz), hz⟩))
          (fun z hz ↦ hS_box _ ⟨B.slabY_subset b (hySol_mem hz), hz⟩))
    have hlo : (F (S (ySol B.zLo, B.zLo))) 2 < B.zLo := by
      have hz0 : B.zLo ∈ Z := ⟨le_rfl, B.zLo_lt_zHi.le⟩
      have hid := (hS_id (ySol B.zLo, B.zLo) ⟨B.slabY_subset b (hySol_mem hz0), hz0⟩).2
      linarith [(c.hBdy b _ (hS_slab ⟨hySol_mem hz0, hz0⟩)).2.2.1 hid, c.hPos.2.1]
    have hhi : B.zHi < (F (S (ySol B.zHi, B.zHi))) 2 := by
      have hz1 : B.zHi ∈ Z := ⟨B.zLo_lt_zHi.le, le_rfl⟩
      have hid := (hS_id (ySol B.zHi, B.zHi) ⟨B.slabY_subset b (hySol_mem hz1), hz1⟩).2
      linarith [(c.hBdy b _ (hS_slab ⟨hySol_mem hz1, hz1⟩)).2.2.2 hid, c.hPos.2.1]
    obtain ⟨z, hz, hzeq⟩ :=
      intermediate_value_Icc B.zLo_lt_zHi.le hg_cont ⟨hlo.le.trans hq.2.1, hq.2.2.trans hhi.le⟩
    exact ⟨(ySol z, z), ⟨hySol_mem hz, hz⟩, hySol_eq hz, hzeq⟩
  classical
  let P : ℝ × ℝ → ℝ × ℝ := fun q ↦ if hq : q ∈ Y ×ˢ Z then (hsol q hq).choose else (0, 0)
  have hP_mem {q : ℝ × ℝ} (hq : q ∈ Y ×ˢ Z) : P q ∈ Yb ×ˢ Z := by
    simp only [P, hq, ↓reduceDIte]; exact (hsol q hq).choose_spec.1
  have hP_eq {q : ℝ × ℝ} (hq : q ∈ Y ×ˢ Z) : (F (S (P q))) 1 = q.1 ∧ (F (S (P q))) 2 = q.2 := by
    simp only [P, hq, ↓reduceDIte]; exact (hsol q hq).choose_spec.2
  let S' : ℝ × ℝ → E3 := fun q ↦ F (S (P q))
  have hS'_cone : ∀ q₁ ∈ Y ×ˢ Z, ∀ q₂ ∈ Y ×ˢ Z, S' q₁ - S' q₂ ∈ B.uCone := by
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨M, hM, hMeq⟩ := c.mvt_matrix (hS_slab (hP_mem hq₁)) (hS_slab (hP_mem hq₂))
    exact (c.uCone_step hM hMeq (hS_cone _ ⟨B.slabY_subset b (hP_mem hq₁).1, (hP_mem hq₁).2⟩ _
      ⟨B.slabY_subset b (hP_mem hq₂).1, (hP_mem hq₂).2⟩)).1
  refine ⟨S', isUSurface_iff.mpr ⟨?_, fun q hq ↦ hP_eq hq, fun q hq ↦ ?_, hS'_cone⟩,
    fun q hq ↦ ⟨P q, hP_mem hq, rfl⟩⟩
  · rw [Metric.continuousOn_iff]; intro q hq ε hε
    refine ⟨ε / (B.β + 2), div_pos hε (by linarith [B.hβ]), fun q' hq' hdist ↦ ?_⟩
    have hc := hS'_cone q' hq' q hq; rw [CuBlenderBox.mem_uCone] at hc
    have h1 : (S' q' - S' q) 1 = q'.1 - q.1 := by rw [PiLp.sub_apply, (hP_eq hq').1, (hP_eq hq).1]
    have h2 : (S' q' - S' q) 2 = q'.2 - q.2 := by rw [PiLp.sub_apply, (hP_eq hq').2, (hP_eq hq).2]
    have hd1 : |q'.1 - q.1| ≤ dist q' q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hd2 : |q'.2 - q.2| ≤ dist q' q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have h0 : |(S' q' - S' q) 0| ≤ B.β * dist q' q := by
      rw [h1, h2] at hc; exact hc.trans (mul_le_mul_of_nonneg_left (max_le hd1 hd2) B.hβ.le)
    rw [dist_eq_norm]
    calc ‖S' q' - S' q‖ ≤ |(S' q' - S' q) 0| + |(S' q' - S' q) 1| + |(S' q' - S' q) 2| :=
          norm_e3_le_sum _
      _ ≤ (B.β + 2) * dist q' q := by rw [h1, h2]; linarith
      _ < (B.β + 2) * (ε / (B.β + 2)) := mul_lt_mul_of_pos_left hdist (by linarith [B.hβ])
      _ = ε := by field_simp [show B.β + 2 ≠ 0 by linarith [B.hβ]]
  · have hb := c.hBdy b _ (hS_slab (hP_mem hq))
    exact CuBlenderBox.mem_box.mpr ⟨⟨by linarith [c.hPos.2.1], by linarith [c.hPos.2.1]⟩,
      by rw [(hP_eq hq).1]; exact hq.1, by rw [(hP_eq hq).2]; exact hq.2⟩

private lemma Core.exists_finite_orbit {B : CuBlenderBox} {F : E3 → E3} (c : Core B F)
    (s : ℕ → Bool) (m : ℕ) :
    ∃ orb : ℕ → E3, ∀ j < m, orb j ∈ B.slab (s j) ∧ F (orb j) = orb (j + 1) := by
  have hind : ∀ n : ℕ, ∃ S : ℝ × ℝ → E3, IsUSurface B S ∧
      ∀ q ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, ∃ orb : ℕ → E3,
        orb n = S q ∧ ∀ j < n, orb j ∈ B.slab (s j) ∧ F (orb j) = orb (j + 1) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun q ↦ WithLp.toLp 2 ![B.xLo, q.1, q.2], isUSurface_iff.mpr ⟨?_, fun q _ ↦ by simp,
        fun q hq ↦ CuBlenderBox.mem_box.mpr
          ⟨⟨le_rfl, B.hx.le⟩, by simpa using hq.1, by simpa using hq.2⟩,
        fun q₁ _ q₂ _ ↦ ?_⟩, fun q _ ↦ ⟨fun _ ↦ WithLp.toLp 2 ![B.xLo, q.1, q.2], rfl,
          fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩
      · exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ by
            fin_cases i
            · exact continuous_const
            · exact continuous_fst
            · exact continuous_snd)).continuousOn
      · rw [CuBlenderBox.mem_uCone]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, sub_self,
          abs_zero]
        exact mul_nonneg B.hβ.le (le_max_of_le_left (abs_nonneg _))
    | succ k ih =>
      obtain ⟨S, hS, hSk⟩ := ih; obtain ⟨S', hS', hpush⟩ := c.pushUSurface (s k) hS
      have hS'u := isUSurface_iff.mp hS
      refine ⟨S', hS', fun q hq ↦ ?_⟩
      obtain ⟨p, hp, hFp⟩ := hpush q hq
      have hpY : p ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi := ⟨B.slabY_subset (s k) hp.1, hp.2⟩
      obtain ⟨orb, horb_k, horb⟩ := hSk p hpY
      refine ⟨fun j ↦ if j ≤ k then orb j else S' q, by simp, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simpa [hlt.le, Nat.succ_le_of_lt hlt] using horb j hlt
      · have hSb := CuBlenderBox.mem_box.mp (hS'u.2.2.1 p hpY)
        refine ⟨?_, by simp [horb_k, hFp]⟩
        simp only [le_refl, ↓reduceIte, horb_k]
        exact CuBlenderBox.mem_slab.mpr
          ⟨hSb.1, by rw [(hS'u.2.1 p hpY).1]; exact hp.1, hSb.2.2⟩
  obtain ⟨S, _, hSm⟩ := hind m
  obtain ⟨orb, _, horb⟩ := hSm (B.yMid, B.zMid)
    ⟨⟨B.yLo_lt_yMid.le, B.yMid_lt_yHi.le⟩,
     ⟨(B.zLo_lt_zSupLo.trans B.hzSupMidLo).le, (B.hzSupMidHi.trans B.zSupHi_lt_zHi).le⟩⟩
  exact ⟨orb, horb⟩

/-- Symbolic semiconjugacy onto `maximalInvariantSet B F` from the two-sided Bernoulli shift. -/
theorem IsStrictCuBlenderMap.semiconj_shift {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsStrictCuBlenderMap B F) :
    ∃ φ : (ℤ → Bool) → maximalInvariantSet B F,
      Continuous φ ∧ Function.Surjective φ ∧
      (∀ s : ℤ → Bool, (φ s : EuclideanSpace ℝ (Fin 3)) ∈ B.slab (s 0)) ∧
      (∀ s : ℤ → Bool, F (φ s) = φ (fun n ↦ s (n + 1))) := by
  obtain ⟨c⟩ := Core.of_isStrict hF
  obtain ⟨C, ρ, hC0, hρ0, hρ1, hdist⟩ := c.orbit_dist_le
  have hlim : Tendsto (fun N : ℕ ↦ C * ρ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  have huniq : ∀ (sym : ℤ → Bool) (orb₁ orb₂ : ℤ → E3),
      (∀ k, orb₁ k ∈ B.slab (sym k) ∧ orb₂ k ∈ B.slab (sym k)) →
      (∀ k, F (orb₁ k) = orb₁ (k + 1) ∧ F (orb₂ k) = orb₂ (k + 1)) → orb₁ = orb₂ := by
    intro sym orb₁ orb₂ hs hf; ext k
    have h0 : ‖orb₁ k - orb₂ k‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
      have hb := hdist N (fun t ↦ sym (k + t)) (fun t ↦ orb₁ (k + t)) (fun t ↦ orb₂ (k + t))
        (fun t _ ↦ hs (k + t)) (fun t _ ↦ by simpa [add_assoc] using hf (k + t))
      simp only [add_zero] at hb; linarith
    exact congr_fun (congr_arg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp h0))) _
  have hex : ∀ sym : ℤ → Bool, ∃ orb : ℤ → E3,
      (∀ k, orb k ∈ B.slab (sym k)) ∧ (∀ k, F (orb k) = orb (k + 1)) := by
    intro sym
    have hfin (N : ℕ) : ∃ o : ℤ → E3, (∀ k ∈ Icc (-(N : ℤ)) N, o k ∈ B.slab (sym k)) ∧
        (∀ k ∈ Ico (-(N : ℤ)) N, F (o k) = o (k + 1)) := by
      obtain ⟨o0, ho0⟩ := c.exists_finite_orbit (fun j ↦ sym (-(N : ℤ) + j)) (2 * N + 1)
      refine ⟨fun k ↦ o0 (k + N).toNat, fun k ⟨hk1, hk2⟩ ↦ ?_, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
      · have hlt : (k + N).toNat < 2 * N + 1 := by omega
        have heq : -(N : ℤ) + ((k + N).toNat : ℤ) = k := by omega
        have h1 := (ho0 (k + N).toNat hlt).1
        rw [heq] at h1; exact h1
      · have hlt : (k + N).toNat < 2 * N + 1 := by omega
        have heq : (k + 1 + N).toNat = (k + N).toNat + 1 := by omega
        change F (o0 (k + N).toNat) = o0 (k + 1 + N).toNat; rw [heq]; exact (ho0 _ hlt).2
    choose approx happrox_slab happrox_step using hfin
    have hcauchy (k : ℤ) : CauchySeq (fun N ↦ approx N k) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨M, hM⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
      refine ⟨M + k.natAbs, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hb := hdist M (fun t ↦ sym (k + t)) (fun t ↦ approx m (k + t))
        (fun t ↦ approx n (k + t))
        (fun t ⟨ht1, ht2⟩ ↦ ⟨happrox_slab m (k + t) ⟨by omega, by omega⟩,
          happrox_slab n (k + t) ⟨by omega, by omega⟩⟩)
        (fun t ⟨ht1, ht2⟩ ↦
          ⟨by simpa [add_assoc] using happrox_step m (k + t) ⟨by omega, by omega⟩,
           by simpa [add_assoc] using happrox_step n (k + t) ⟨by omega, by omega⟩⟩)
      simp only [add_zero] at hb; exact hb.trans_lt hM
    choose lim hlim_t using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy k)
    have hmem (k : ℤ) : lim k ∈ B.slab (sym k) :=
      (B.isCompact_slab _).isClosed.mem_of_tendsto (hlim_t k)
        (Filter.eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ happrox_slab N k ⟨by omega, by omega⟩⟩)
    refine ⟨lim, hmem, fun k ↦ ?_⟩
    have hF_t : Tendsto (fun N ↦ F (approx N k)) atTop (𝓝 (F (lim k))) :=
      (c.continuousOn_F.continuousWithinAt (B.slab_subset_box _ (hmem k))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim_t k)
          (Filter.eventually_atTop.mpr ⟨k.natAbs,
            fun N hN ↦ B.slab_subset_box _ (happrox_slab N k ⟨by omega, by omega⟩)⟩))
    have hshift_t : Tendsto (fun N ↦ F (approx N k)) atTop (𝓝 (lim (k + 1))) :=
      (hlim_t (k + 1)).congr' (Filter.eventually_atTop.mpr ⟨(k + 1).natAbs + 1,
        fun N hN ↦ (happrox_step N k ⟨by omega, by omega⟩).symm⟩)
    exact tendsto_nhds_unique hF_t hshift_t
  choose limOrb hlim_slab hlim_step using hex
  let φ : (ℤ → Bool) → maximalInvariantSet B F := fun s ↦
    ⟨limOrb s 0, mem_maximalInvariantSet.mpr
      ⟨limOrb s, rfl, fun k ↦ B.slab_subset_box _ (hlim_slab s k), hlim_step s⟩⟩
  refine ⟨φ, Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun s ↦
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) _, fun ⟨p, hp⟩ ↦ ?_,
    fun s ↦ hlim_slab s 0, fun s ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
    have hopen : IsOpen {s' : ℤ → Bool | ∀ k ∈ Finset.Icc (-(N : ℤ)) N, s' k = s k} := by
      have heq : {s' : ℤ → Bool | ∀ k ∈ Finset.Icc (-(N : ℤ)) N, s' k = s k} =
          ⋂ k ∈ Finset.Icc (-(N : ℤ)) N, (fun s' : ℤ → Bool ↦ s' k) ⁻¹' {s k} := by ext; simp
      rw [heq]
      exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete {s k}).preimage (continuous_apply k)
    refine Filter.mem_of_superset (hopen.mem_nhds fun _ _ ↦ rfl) fun s' hs' ↦ ?_
    change dist (limOrb s' 0) (limOrb s 0) < ε; rw [dist_eq_norm]
    exact (hdist N s (limOrb s') (limOrb s)
      (fun k hk ↦ ⟨hs' k (Finset.mem_Icc.mpr hk) ▸ hlim_slab s' k, hlim_slab s k⟩)
      (fun k _ ↦ ⟨hlim_step s' k, hlim_step s k⟩)).trans_lt hN
  · obtain ⟨orb, h0, hbox, hstep⟩ := mem_maximalInvariantSet.mp hp
    classical
    let sym : ℤ → Bool := fun k ↦ decide (orb k ∈ B.slab true)
    have hsym : ∀ k, orb k ∈ B.slab (sym k) := fun k ↦ by
      by_cases h : orb k ∈ B.slab true
      · simp only [sym, h, decide_true]
      · simp only [sym, h, decide_false]
        exact (c.gap_slab (hbox k) (hstep k ▸ hbox (k + 1))).resolve_right h
    refine ⟨sym, Subtype.ext ?_⟩
    exact (congr_fun (huniq sym (limOrb sym) orb (fun k ↦ ⟨hlim_slab sym k, hsym k⟩)
      (fun k ↦ ⟨hlim_step sym k, hstep k⟩)) 0).trans h0
  · have hsh := huniq (fun n ↦ s (n + 1)) (limOrb (fun n ↦ s (n + 1))) (fun n ↦ limOrb s (n + 1))
      (fun k ↦ ⟨hlim_slab (fun n ↦ s (n + 1)) k, hlim_slab s (k + 1)⟩)
      (fun k ↦ ⟨hlim_step (fun n ↦ s (n + 1)) k, hlim_step s (k + 1)⟩)
    simpa [φ, hlim_step s 0] using (congr_fun hsh 0).symm

/-- Topological conjugacy to the two-sided Bernoulli 2-shift when `F` is injective on `B.box`. -/
theorem IsStrictCuBlenderMap.horseshoe_conjugate_shift {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsStrictCuBlenderMap B F) (hInj : InjOn F B.box) :
    ∃ h : maximalInvariantSet B F ≃ₜ (ℤ → Bool),
      (∀ x : maximalInvariantSet B F, (x : EuclideanSpace ℝ (Fin 3)) ∈ B.slab (h x 0)) ∧
      (∀ s : ℤ → Bool, F (h.symm s) = h.symm (fun n ↦ s (n + 1))) := by
  obtain ⟨φ, hφ_cont, hφ_surj, hφ_slab, hφ_conj⟩ := hF.semiconj_shift
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ heq
    have hfwd : ∀ n : ℕ, (φ (fun k ↦ s₁ (k + n)) : E3) = φ (fun k ↦ s₂ (k + n)) := by
      intro n; induction n with
      | zero => simpa using congr_arg Subtype.val heq
      | succ m ih =>
        have h1 : (fun k : ℤ ↦ s₁ (k + ↑(m + 1))) = fun k ↦ s₁ (k + 1 + ↑m) := by
          funext k; congr 1; omega
        have h2 : (fun k : ℤ ↦ s₂ (k + ↑(m + 1))) = fun k ↦ s₂ (k + 1 + ↑m) := by
          funext k; congr 1; omega
        rw [h1, h2, ← hφ_conj (fun k ↦ s₁ (k + m)), ← hφ_conj (fun k ↦ s₂ (k + m)), ih]
    have hbwd : ∀ n : ℕ, (φ (fun k ↦ s₁ (k - n)) : E3) = φ (fun k ↦ s₂ (k - n)) := by
      intro n; induction n with
      | zero => simpa using congr_arg Subtype.val heq
      | succ m ih =>
        have h1 : F (φ (fun k ↦ s₁ (k - ↑(m + 1)))) = φ (fun k ↦ s₁ (k - ↑m)) := by
          rw [hφ_conj]; congr 2; funext k; congr 1; omega
        have h2 : F (φ (fun k ↦ s₂ (k - ↑(m + 1)))) = φ (fun k ↦ s₂ (k - ↑m)) := by
          rw [hφ_conj]; congr 2; funext k; congr 1; omega
        exact hInj (B.slab_subset_box _ (hφ_slab _)) (B.slab_subset_box _ (hφ_slab _))
          (by rw [h1, h2, ih])
    funext k
    have hEqk : (φ (fun j ↦ s₁ (j + k)) : E3) = φ (fun j ↦ s₂ (j + k)) := by
      cases k with
      | ofNat n => simpa using hfwd n
      | negSucc n =>
        have hsub (s : ℤ → Bool) : (fun j : ℤ ↦ s (j + Int.negSucc n)) =
            fun j ↦ s (j - ↑(n + 1)) := by
          funext j; congr 1
        rw [hsub s₁, hsub s₂]; exact hbwd (n + 1)
    have h1 : (φ (fun j ↦ s₁ (j + k)) : E3) ∈ B.slab (s₁ k) := by
      simpa [zero_add] using hφ_slab (fun j ↦ s₁ (j + k))
    have h2 : (φ (fun j ↦ s₁ (j + k)) : E3) ∈ B.slab (s₂ k) := by
      rw [hEqk]; simpa [zero_add] using hφ_slab (fun j ↦ s₂ (j + k))
    cases hb1 : s₁ k <;> cases hb2 : s₂ k
    · rfl
    · rw [hb1] at h1; rw [hb2] at h2
      exact (Set.disjoint_left.mp B.disjoint_slab_false_true h1 h2).elim
    · rw [hb1] at h1; rw [hb2] at h2
      exact (Set.disjoint_left.mp B.disjoint_slab_false_true h2 h1).elim
    · rfl
  let e : (ℤ → Bool) ≃ₜ maximalInvariantSet B F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont
  refine ⟨e.symm, fun x ↦ ?_, fun s ↦ hφ_conj s⟩
  have he : (φ (e.symm x) : E3) = (x : E3) := congr_arg Subtype.val (e.apply_symm_apply x)
  rw [← he]; exact hφ_slab (e.symm x)

/-- Every strict cu-blender map has two distinct fixed points in `maximalInvariantSet B F`,
one in `B.slab false` and one in `B.slab true`. -/
theorem IsStrictCuBlenderMap.exists_two_fixedPoints {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsStrictCuBlenderMap B F) :
    ∃ p₀ p₁ : EuclideanSpace ℝ (Fin 3),
      p₀ ∈ B.slab false ∧ p₁ ∈ B.slab true ∧ p₀ ≠ p₁ ∧
      p₀ ∈ maximalInvariantSet B F ∧ p₁ ∈ maximalInvariantSet B F ∧
      F p₀ = p₀ ∧ F p₁ = p₁ := by
  obtain ⟨φ, _, _, hφ_slab, hφ_conj⟩ := hF.semiconj_shift
  refine ⟨φ (fun _ ↦ false), φ (fun _ ↦ true), hφ_slab (fun _ ↦ false), hφ_slab (fun _ ↦ true),
    ?_, (φ (fun _ ↦ false)).2, (φ (fun _ ↦ true)).2,
    hφ_conj (fun _ ↦ false), hφ_conj (fun _ ↦ true)⟩
  intro heq
  exact Set.disjoint_left.mp B.disjoint_slab_false_true (hφ_slab (fun _ ↦ false))
    (heq ▸ hφ_slab (fun _ ↦ true))

/-! ### 3. Blending property: `uu`-curves in superposition hit the local stable set -/

private lemma Core.pushUuCurve {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {γ : ℝ → E3}
    (hγ : InSuperposition B γ) :
    ∃ γ' : ℝ → E3, InSuperposition B γ' ∧
      ∀ y ∈ Icc B.yLo B.yHi, ∃ y0 ∈ Icc B.yLo B.yHi, F (γ y0) = γ' y := by
  rcases inSuperposition_iff.mp hγ with ⟨hγ_uu, hγ_sup⟩
  rcases isUuCurve_iff.mp hγ_uu with ⟨hγ_cont, hγ_id, hγ_box, hγ_cone⟩
  set Y := Icc B.yLo B.yHi
  have hyMidY : B.yMid ∈ Y := ⟨B.yLo_lt_yMid.le, B.yMid_lt_yHi.le⟩
  have hpush (b : Bool) (hmid_case : if b then (γ B.yMid) 2 ≤ B.zMid else B.zMid ≤ (γ B.yMid) 2) :
      ∃ γ' : ℝ → E3, InSuperposition B γ' ∧ ∀ y ∈ Y, ∃ y0 ∈ Y, F (γ y0) = γ' y := by
    set Yb := Icc (B.slabYLo b) (B.slabYHi b)
    have hγ_slab {y : ℝ} (hy : y ∈ Yb) : γ y ∈ B.slab b := by
      have hb := CuBlenderBox.mem_box.mp (hγ_box y (B.slabY_subset b hy))
      exact CuBlenderBox.mem_slab.mpr
        ⟨hb.1, by rw [hγ_id y (B.slabY_subset b hy)]; exact hy, hb.2.2⟩
    have hmono {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Yb) (hy₂ : y₂ ∈ Yb) (hle : y₂ ≤ y₁) :
        (c.mY - c.εL * (B.αx + B.αz)) * (y₁ - y₂) ≤
          CuBlenderBox.slabSign b * ((F (γ y₁)) 1 - (F (γ y₂)) 1) := by
      obtain ⟨M, hM, hMeq⟩ := c.mvt_matrix (hγ_slab hy₁) (hγ_slab hy₂)
      have hu := hγ_cone y₁ (B.slabY_subset b hy₁) y₂ (B.slabY_subset b hy₂)
      have hu1 : (γ y₁ - γ y₂) 1 = y₁ - y₂ := by
        rw [PiLp.sub_apply, hγ_id y₁ (B.slabY_subset b hy₁), hγ_id y₂ (B.slabY_subset b hy₂)]
      simpa [hu1, PiLp.sub_apply] using (c.uu_step hM hMeq hu).2 (hu1.symm ▸ sub_nonneg.mpr hle)
    have hslope : 0 < c.mY - c.εL * (B.αx + B.αz) := by
      have := ((B.hasConeCompatibility_iff _ _ _ _ _ _).mp c.hCompat).2.2.2.2.2.2.2.1; linarith
    have hex_y (yStar : ℝ) (hyStar : yStar ∈ Y) : ∃ y0 ∈ Yb, (F (γ y0)) 1 = yStar := by
      have hcont : ContinuousOn (fun y ↦ (F (γ y)) 1) Yb :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
          (c.continuousOn_F.comp (hγ_cont.mono (B.slabY_subset b))
            (fun y hy ↦ hγ_box y (B.slabY_subset b hy)))
      cases b with
      | true =>
        simp only [Yb, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true] at hcont ⊢
        have hlo : (F (γ B.y1Lo)) 1 < B.yLo := by
          have hy : B.y1Lo ∈ Y := B.slabY_subset true (by simp [B.hy1.le])
          linarith [c.hGap.2.1 _ (hγ_box _ hy) (by linarith [B.hy0Mid, B.hyMid1, hγ_id _ hy])
            (hγ_id _ hy).le, c.hPos.1]
        have hhi : B.yHi < (F (γ B.y1Hi)) 1 := by
          have hy : B.y1Hi ∈ Y := B.slabY_subset true (by simp [B.hy1.le])
          linarith [c.hGap.2.2 _ (hγ_box _ hy) (hγ_id _ hy).ge, c.hPos.1]
        exact intermediate_value_Icc B.hy1.le hcont ⟨hlo.le.trans hyStar.1, hyStar.2.trans hhi.le⟩
      | false =>
        simp only [Yb, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false] at hcont ⊢
        have hlo : B.yHi < (F (γ B.y0Lo)) 1 := by
          have hy : B.y0Lo ∈ Y := B.slabY_subset false (by simp [B.hy0.le])
          linarith [c.hGap.1 _ (hγ_box _ hy) (hγ_id _ hy).le, c.hPos.1]
        have hhi : (F (γ B.y0Hi)) 1 < B.yLo := by
          have hy : B.y0Hi ∈ Y := B.slabY_subset false (by simp [B.hy0.le])
          linarith [c.hGap.2.1 _ (hγ_box _ hy) (hγ_id _ hy).ge
            (by linarith [B.hy0Mid, B.hyMid1, hγ_id _ hy]), c.hPos.1]
        exact intermediate_value_Icc' B.hy0.le hcont ⟨hhi.le.trans hyStar.1, hyStar.2.trans hlo.le⟩
    classical
    let ψ : ℝ → ℝ := fun y ↦ if hy : y ∈ Y then (hex_y y hy).choose else 0
    have hψ_mem {y : ℝ} (hy : y ∈ Y) : ψ y ∈ Yb := by
      simp only [ψ, hy, ↓reduceDIte]; exact (hex_y y hy).choose_spec.1
    have hψ_eq {y : ℝ} (hy : y ∈ Y) : (F (γ (ψ y))) 1 = y := by
      simp only [ψ, hy, ↓reduceDIte]; exact (hex_y y hy).choose_spec.2
    let γ' : ℝ → E3 := fun y ↦ F (γ (ψ y))
    have hγ'_cone : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, γ' y₁ - γ' y₂ ∈ B.uuCone := by
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨M, hM, hMeq⟩ := c.mvt_matrix (hγ_slab (hψ_mem hy₁)) (hγ_slab (hψ_mem hy₂))
      exact (c.uu_step hM hMeq (hγ_cone _ (B.slabY_subset b (hψ_mem hy₁)) _
        (B.slabY_subset b (hψ_mem hy₂)))).1
    have hγ'_sup : (γ' B.yMid) 2 ∈ Icc B.zSupLo B.zSupHi := by
      set ym := ψ B.yMid
      have hym : ym ∈ Yb := hψ_mem hyMidY
      have hym_eq : (F (γ ym)) 1 = B.yMid := hψ_eq hyMidY
      have hcz := (CuBlenderBox.mem_uuCone.mp (hγ_cone ym (B.slabY_subset b hym) B.yMid hyMidY)).2
      rw [PiLp.sub_apply, PiLp.sub_apply, hγ_id ym (B.slabY_subset b hym), hγ_id B.yMid hyMidY]
        at hcz
      rcases c.hMidOrd with ⟨ho0, ho1, ho2, hi0, hi1, hi2⟩
      cases b with
      | true =>
        simp only [↓reduceIte] at hmid_case
        have hy1Lo_mem : c.y1MidLo ∈ Yb := by
          simp only [Yb, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true]
          exact ⟨hi0.le, (hi1.trans hi2).le⟩
        have hy1Hi_mem : c.y1MidHi ∈ Yb := by
          simp only [Yb, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true]
          exact ⟨(hi0.trans hi1).le, hi2.le⟩
        have hlo : c.y1MidLo ≤ ym := by
          by_contra hlt; push Not at hlt
          have h1 := c.hMid.2.2.1 (γ c.y1MidLo) (hγ_slab hy1Lo_mem)
            (hγ_id _ (B.slabY_subset true hy1Lo_mem))
          have hm := hmono hy1Lo_mem hym hlt.le
          simp only [CuBlenderBox.slabSign_true, one_mul] at hm; nlinarith [c.hPos.2.1]
        have hhi : ym ≤ c.y1MidHi := by
          by_contra hlt; push Not at hlt
          have h1 := c.hMid.2.2.2 (γ c.y1MidHi) (hγ_slab hy1Hi_mem)
            (hγ_id _ (B.slabY_subset true hy1Hi_mem))
          have hm := hmono hym hy1Hi_mem hlt.le
          simp only [CuBlenderBox.slabSign_true, one_mul] at hm; nlinarith [c.hPos.2.1]
        have habs : |ym - B.yMid| ≤ c.y1MidHi - B.yMid := by
          rw [abs_of_nonneg (by linarith [B.hyMid1])]; linarith
        have hle := hcz.trans (mul_le_mul_of_nonneg_left habs B.hαz.le)
        have hs := c.hSup.1 (γ ym) (hγ_slab hym)
          (by rw [hγ_id ym (B.slabY_subset true hym)]; exact ⟨hlo, hhi⟩)
          ⟨by linarith [(abs_le.mp hle).1, hγ_sup.1], by linarith [(abs_le.mp hle).2]⟩
        exact ⟨by linarith [c.hPos.2.2], by linarith [c.hPos.2.2]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hmid_case
        have hy0Lo_mem : c.y0MidLo ∈ Yb := by
          simp only [Yb, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false]
          exact ⟨ho0.le, (ho1.trans ho2).le⟩
        have hy0Hi_mem : c.y0MidHi ∈ Yb := by
          simp only [Yb, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false]
          exact ⟨(ho0.trans ho1).le, ho2.le⟩
        have hlo : c.y0MidLo ≤ ym := by
          by_contra hlt; push Not at hlt
          have h1 := c.hMid.1 (γ c.y0MidLo) (hγ_slab hy0Lo_mem)
            (hγ_id _ (B.slabY_subset false hy0Lo_mem))
          have hm := hmono hy0Lo_mem hym hlt.le
          simp only [CuBlenderBox.slabSign_false] at hm
          nlinarith [c.hPos.2.1]
        have hhi : ym ≤ c.y0MidHi := by
          by_contra hlt; push Not at hlt
          have h1 := c.hMid.2.1 (γ c.y0MidHi) (hγ_slab hy0Hi_mem)
            (hγ_id _ (B.slabY_subset false hy0Hi_mem))
          have hm := hmono hym hy0Hi_mem hlt.le
          simp only [CuBlenderBox.slabSign_false] at hm
          nlinarith [c.hPos.2.1]
        have habs : |ym - B.yMid| ≤ B.yMid - c.y0MidLo := by
          rw [abs_of_nonpos (by linarith [B.hy0Mid])]; linarith
        have hle := hcz.trans (mul_le_mul_of_nonneg_left habs B.hαz.le)
        have hs := c.hSup.2 (γ ym) (hγ_slab hym)
          (by rw [hγ_id ym (B.slabY_subset false hym)]; exact ⟨hlo, hhi⟩)
          ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2, hγ_sup.2]⟩
        exact ⟨by linarith [c.hPos.2.2], by linarith [c.hPos.2.2]⟩
    refine ⟨γ', inSuperposition_iff.mpr
      ⟨isUuCurve_iff.mpr ⟨?_, fun y hy ↦ hψ_eq hy, fun y hy ↦ ?_, hγ'_cone⟩, hγ'_sup⟩,
      fun y hy ↦ ⟨ψ y, B.slabY_subset b (hψ_mem hy), rfl⟩⟩
    · rw [Metric.continuousOn_iff]; intro y hy ε hε
      refine ⟨ε / (B.αx + 1 + B.αz), div_pos hε (by linarith [B.hαx, B.hαz]), fun y' hy' hdist ↦ ?_⟩
      have hc := hγ'_cone y' hy' y hy
      have h1 : (γ' y' - γ' y) 1 = y' - y := by rw [PiLp.sub_apply, hψ_eq hy', hψ_eq hy]
      rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
      calc ‖γ' y' - γ' y‖ ≤ |(γ' y' - γ' y) 0| + |(γ' y' - γ' y) 1| + |(γ' y' - γ' y) 2| :=
            norm_e3_le_sum _
        _ ≤ (B.αx + 1 + B.αz) * |y' - y| := by
            rw [CuBlenderBox.mem_uuCone, h1] at hc; rw [h1]; linarith
        _ < (B.αx + 1 + B.αz) * (ε / (B.αx + 1 + B.αz)) :=
          mul_lt_mul_of_pos_left hdist (by linarith [B.hαx, B.hαz])
        _ = ε := by field_simp [show B.αx + 1 + B.αz ≠ 0 by linarith [B.hαx, B.hαz]]
    · have hb := c.hBdy b _ (hγ_slab (hψ_mem hy))
      have hcz := (CuBlenderBox.mem_uuCone.mp (hγ'_cone y hy B.yMid hyMidY)).2
      rw [PiLp.sub_apply, PiLp.sub_apply, hψ_eq hy, hψ_eq hyMidY] at hcz
      have hdist : |y - B.yMid| ≤ max (B.yMid - B.yLo) (B.yHi - B.yMid) :=
        abs_le.mpr ⟨by linarith [hy.1, le_max_left (B.yMid - B.yLo) (B.yHi - B.yMid)],
          by linarith [hy.2, le_max_right (B.yMid - B.yLo) (B.yHi - B.yMid)]⟩
      have hzle := hcz.trans (mul_le_mul_of_nonneg_left hdist B.hαz.le)
      exact CuBlenderBox.mem_box.mpr ⟨⟨by linarith [c.hPos.2.1], by linarith [c.hPos.2.1]⟩,
        by rw [hψ_eq hy]; exact hy,
        ⟨by linarith [B.hzSpanLo, hγ'_sup.1, (abs_le.mp hzle).1],
         by linarith [B.hzSpanHi, hγ'_sup.2, (abs_le.mp hzle).2]⟩⟩
  rcases le_total ((γ B.yMid) 2) B.zMid with hle | hge
  · exact hpush true hle
  · exact hpush false hge

/-- Blending intersection property: every `uu`-curve in superposition intersects
`B.localStableSet F`. -/
theorem IsStrictCuBlenderMap.inter_localStableSet_nonempty {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsStrictCuBlenderMap B F) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : InSuperposition B γ) : ∃ y ∈ Icc B.yLo B.yHi, γ y ∈ B.localStableSet F := by
  obtain ⟨c⟩ := Core.of_isStrict hF
  have hγ_uu := (isUuCurve_iff.mp (inSuperposition_iff.mp hγ).1)
  set Y := Icc B.yLo B.yHi
  let K : ℕ → Set ℝ := fun n ↦ {y ∈ Y | ∀ k ≤ n, F^[k] (γ y) ∈ B.box}
  have hK0 : K 0 = Y := by
    ext y; simp only [K, mem_ofPred_eq, Nat.le_zero, forall_eq, Function.iterate_zero, id_eq]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hγ_uu.2.2.1 y hy⟩⟩
  have hK_cl_cont : ∀ n : ℕ, IsClosed (K n) ∧ ContinuousOn (fun y ↦ F^[n] (γ y)) (K n) := by
    intro n; induction n with
    | zero => simpa [hK0] using ⟨isClosed_Icc, hγ_uu.1⟩
    | succ m ih =>
      have hcont_next : ContinuousOn (fun y ↦ F^[m + 1] (γ y)) (K m) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          c.continuousOn_F.comp ih.2 (fun y hy ↦ hy.2 m le_rfl)
      have hKsucc : K (m + 1) = K m ∩ (fun y ↦ F^[m + 1] (γ y)) ⁻¹' B.box := by
        ext y; simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨hy, h⟩ ↦ ⟨⟨hy, fun k hk ↦ h k (hk.trans (Nat.le_succ m))⟩, h _ le_rfl⟩,
          fun ⟨⟨hy, h⟩, hm⟩ ↦ ⟨hy, fun k hk ↦
            (Nat.le_succ_iff_eq_or_le.mp hk).elim (fun h' ↦ h' ▸ hm) (h k)⟩⟩
      exact ⟨hKsucc ▸ hcont_next.preimage_isClosed_of_isClosed ih.1 B.isCompact_box.isClosed,
        hcont_next.mono (hKsucc ▸ inter_subset_left)⟩
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := by
    have hind : ∀ n : ℕ, ∃ γn : ℝ → E3, InSuperposition B γn ∧
        ∀ y ∈ Y, ∃ y0 ∈ K n, F^[n] (γ y0) = γn y := by
      intro n; induction n with
      | zero => exact ⟨γ, hγ, fun y hy ↦ ⟨y, hK0.symm ▸ hy, rfl⟩⟩
      | succ m ih =>
        obtain ⟨γm, hγm, hpull⟩ := ih; obtain ⟨γ', hγ', hstep⟩ := c.pushUuCurve hγm
        refine ⟨γ', hγ', fun y hy ↦ ?_⟩
        obtain ⟨y1, hy1, hFy1⟩ := hstep y hy; obtain ⟨y0, hy0, hiter⟩ := hpull y1 hy1
        refine ⟨y0, ⟨hy0.1, fun k hk ↦ ?_⟩, by rw [Function.iterate_succ_apply', hiter, hFy1]⟩
        rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hle
        · rw [Function.iterate_succ_apply', hiter, hFy1]
          exact (isUuCurve_iff.mp (inSuperposition_iff.mp hγ').1).2.2.1 y hy
        · exact hy0.2 k hle
    intro n; obtain ⟨_, _, hpull⟩ := hind n
    obtain ⟨y0, hy0, _⟩ := hpull B.yMid ⟨B.yLo_lt_yMid.le, B.yMid_lt_yHi.le⟩
    exact ⟨y0, hy0⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun i y hy ↦ ⟨hy.1, fun k hk ↦ hy.2 k (hk.trans (Nat.le_succ i))⟩)
    hK_ne (hK0.symm ▸ isCompact_Icc) (fun i ↦ (hK_cl_cont i).1)
  exact ⟨y, hK0 ▸ Set.mem_iInter.mp hy 0,
    CuBlenderBox.mem_localStableSet.mpr fun n ↦ (Set.mem_iInter.mp hy n).2 n le_rfl⟩

/-! ### 4. Concrete non-vacuity witness -/

/-- Canonical concrete reference box witnessing non-vacuity of `IsStrictCuBlenderMap`. -/
noncomputable def modelCuBlenderBox : CuBlenderBox where
  xLo := -4
  xHi := 4
  yLo := -39 / 10
  yHi := 39 / 10
  zLo := -25
  zHi := 25
  y0Lo := -15 / 4
  y0Hi := -9 / 4
  y1Lo := 9 / 4
  y1Hi := 15 / 4
  yMid := 0
  zSupLo := -11 / 2
  zSupHi := 11 / 2
  zMid := 0
  αx := 7 / 20
  αz := 2 / 5
  β := 1 / 2
  cWeight := 1
  hx := by norm_num
  hy0Lo := by norm_num
  hy0 := by norm_num
  hy0Mid := by norm_num
  hyMid1 := by norm_num
  hy1 := by norm_num
  hy1Hi := by norm_num
  hzSupMidLo := by norm_num
  hzSupMidHi := by norm_num
  hαx := by norm_num
  hαz := by norm_num
  hβ := by norm_num
  hcWeight := by norm_num
  hzSpanLo := by norm_num
  hzSpanHi := by norm_num

/-- Concrete polynomial model map `(x, y, z) ↦ (y, -19/2 + y², (237/200) z + y)` on `ℝ³`. -/
noncomputable def modelCuBlenderMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
  (-(19 / 2 : ℝ) + (p 1) ^ 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
  ((237 / 200 : ℝ) * p 2 + p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Coordinate evaluation of `modelCuBlenderMap`. -/
theorem modelCuBlenderMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    (modelCuBlenderMap p) 0 = p 1 ∧ (modelCuBlenderMap p) 1 = -(19 / 2 : ℝ) + (p 1) ^ 2 ∧
    (modelCuBlenderMap p) 2 = (237 / 200 : ℝ) * p 2 + p 1 := by
  simp [modelCuBlenderMap, EuclideanSpace.single]

/-- Non-vacuity witness: `modelCuBlenderMap` is a strict cu-blender map on `modelCuBlenderBox`. -/
theorem isStrictCuBlenderMap_model :
    IsStrictCuBlenderMap modelCuBlenderBox modelCuBlenderMap := by
  have hDiff : ContDiff ℝ 1 modelCuBlenderMap := by
    have hp1 : ContDiff ℝ 1 (fun p : E3 ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
    have hp2 : ContDiff ℝ 1 (fun p : E3 ↦ p 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
    exact ((hp1.smul contDiff_const).add
      ((contDiff_const.add (hp1.pow 2)).smul contDiff_const)).add
      (((contDiff_const.mul hp2).add hp1).smul contDiff_const)
  have hfderiv (p : E3) : fderiv ℝ modelCuBlenderMap p =
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      ((237 / 200 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) +
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    have hp1 : HasFDerivAt (fun q : E3 ↦ q 1)
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) p :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    have hp2 : HasFDerivAt (fun q : E3 ↦ q 2)
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) p :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    have hsq : HasFDerivAt (fun q : E3 ↦ -(19 / 2 : ℝ) + (q 1) ^ 2)
        ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
      have h1 : HasFDerivAt (fun q : E3 ↦ -(19 / 2 : ℝ) + q 1 * q 1)
          (p 1 • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
            p 1 • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) p :=
        (hp1.mul hp1).const_add (-(19 / 2 : ℝ))
      convert h1 using 1
      · funext q; ring
      · ext v; simp [two_mul, add_mul]
    have hlin : HasFDerivAt (fun q : E3 ↦ (237 / 200 : ℝ) * q 2 + q 1)
        ((237 / 200 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) +
          (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) p :=
      (hp2.const_mul (237 / 200 : ℝ)).add hp1
    exact (((hp1.smul_const _).add (hsq.smul_const _)).add (hlin.smul_const _)).fderiv
  have hEntry (p : E3) (i j : Fin 3) :
      clmEntry (fderiv ℝ modelCuBlenderMap p) i j =
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) i *
          (EuclideanSpace.single j (1 : ℝ)) 1 +
        (2 * p 1 * (EuclideanSpace.single j (1 : ℝ)) 1) *
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) i +
        ((237 / 200 : ℝ) * (EuclideanSpace.single j (1 : ℝ)) 2 +
          (EuclideanSpace.single j (1 : ℝ)) 1) *
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) i := by
    rw [clmEntry_eq, hfderiv p]
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring
  rw [isStrictCuBlenderMap_iff]
  refine ⟨univ, 1 / 100, 1 / 20, 89 / 20, 8, 23 / 20, 6 / 5, 1 / 10, 1 / 10,
    -13 / 4, -29 / 10, 29 / 10, 13 / 4, 1 / 5,
    isOpen_univ, subset_univ _, hDiff.contDiffOn,
    by norm_num, by norm_num, by norm_num, by norm_num [modelCuBlenderBox], by norm_num,
    by norm_num [modelCuBlenderBox], by norm_num [modelCuBlenderBox], by norm_num,
    by norm_num [modelCuBlenderBox],
    (modelCuBlenderBox.hasConeCompatibility_iff _ _ _ _ _ _).mpr (by norm_num [modelCuBlenderBox]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hle; rw [(modelCuBlenderMap_apply p).2.1]
    simp only [modelCuBlenderBox] at hle ⊢; nlinarith
  · intro p hp h1 h2; rw [(modelCuBlenderMap_apply p).2.1]
    simp only [modelCuBlenderBox] at h1 h2 ⊢; nlinarith
  · intro p hp hge; rw [(modelCuBlenderMap_apply p).2.1]
    simp only [modelCuBlenderBox] at hge ⊢; nlinarith
  · intro b p hp
    rw [hasBlenderMatrixBounds_iff]
    simp only [hEntry, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    cases b <;> simp only [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_false,
      CuBlenderBox.slabYHi_false, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true,
      CuBlenderBox.slabSign_false, CuBlenderBox.slabSign_true, modelCuBlenderBox, mem_Icc] at hp ⊢
    · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [hp.2.1.2],
        by linarith [hp.2.1.1], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [hp.2.1.1],
        by linarith [hp.2.1.2], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro b p hp; rcases modelCuBlenderMap_apply p with ⟨h0, _, h2⟩; rw [h0, h2]
    have hpy : -15 / 4 ≤ p 1 ∧ p 1 ≤ 15 / 4 := by
      cases b <;> simp only [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_false,
        CuBlenderBox.slabYHi_false, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true,
        modelCuBlenderBox, mem_Icc] at hp <;>
        exact ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
    simp only [modelCuBlenderBox]
    exact ⟨by linarith, by linarith, fun hz ↦ by linarith, fun hz ↦ by linarith⟩
  · intro p _ h; rw [(modelCuBlenderMap_apply p).2.1, h]; norm_num [modelCuBlenderBox]
  · intro p _ h; rw [(modelCuBlenderMap_apply p).2.1, h]; norm_num [modelCuBlenderBox]
  · intro p _ h; rw [(modelCuBlenderMap_apply p).2.1, h]; norm_num [modelCuBlenderBox]
  · intro p _ h; rw [(modelCuBlenderMap_apply p).2.1, h]; norm_num [modelCuBlenderBox]
  · intro p _ hy hz; rw [(modelCuBlenderMap_apply p).2.2]
    simp only [modelCuBlenderBox, mem_Icc] at hy hz ⊢; exact ⟨by linarith, by linarith⟩
  · intro p _ hy hz; rw [(modelCuBlenderMap_apply p).2.2]
    simp only [modelCuBlenderBox, mem_Icc] at hy hz ⊢; exact ⟨by linarith, by linarith⟩

end Dynamics
