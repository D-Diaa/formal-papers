/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRates.Metastability
public import PaperLib.Geometry.Metric.WHyperbolic.Models

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quantitative Metastability of Browder's Approximants in $\mathrm{CAT}(0)$ Spaces

This module (`PaperLib.Geometry.Metric.WHyperbolic.BrowderMetastability`) formalizes
Kohlenbach--Leu\c{s}tean's quantitative metastability theorem for Browder's
approximant sequence $(y_n)$ in complete $\mathrm{CAT}(0)$ spaces (Kohlenbach--Leu\c{s}tean 2012,
Proposition 9.3 and Remark 9.4(i); Kohlenbach 2011, Theorem 4.2):

Given a nonempty closed geodesically convex subset $C$ of a complete $\mathrm{CAT}(0)$ metric
space $X$, a nonexpansive mapping $T : C \to C$, an anchor $u \in C$, and a schedule
$t \in (0, 1]$, the contraction $x \mapsto t u + (1 - t) T x = W(T x, u, t)$ admits a unique
fixed point $y_t^u \in C$ (`PaperLib.Metric.browderApprox`). Using the $\mathrm{CAT}(0)$ geodesic
comparison inequality, we establish the sharp monotonicity and squared-distance difference bound
\[
  0 < s \le t \le 1 \implies
  d(u, y_t^u) \le d(u, y_s^u) \quad \text{and} \quad
  d(y_t^u, y_s^u)^2 \le d(u, y_s^u)^2 - d(u, y_t^u)^2.
\]
From this potential estimate and `PaperLib.Analysis.QuantitativeRates.Metastability`, we derive
explicit rates of metastability for $y_n = y_{\alpha_n}^u$ both when $(\alpha_n) \subseteq (0, 1]$
is nonincreasing and when $\alpha_n \to 0$ with a rate of convergence $\sigma_3$.

## Main declarations

- `PaperLib.Metric.browderApprox`, `PaperLib.Metric.browderApprox_eq`,
  `PaperLib.Metric.browderApprox_unique`
- `PaperLib.Metric.dist_anchor_browderApprox_le`,
  `PaperLib.Metric.dist_browderApprox_sq_le_sub`
- `PaperLib.Metric.isRateOfMetastability_browderApprox_antitone`
- `PaperLib.Metric.isRateOfMetastability_browderApprox_of_tendsto_zero`
- `PaperLib.Metric.browderApprox_witness_real`
-/

public section

open Metric Set

namespace PaperLib.Metric

section BrowderApprox

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
variable {C : Set X}

private noncomputable def browderStep (hCconv : IsGeodesicallyConvex C) (T : C → C) (u : C)
    (t : ℝ) (x : C) : C :=
  ((WSpaceStructure.ofCATZeroSpace X).restrict
    (WSpaceStructure.isConvex_ofCATZeroSpace_iff.mpr hCconv)).combo (T x) u t

omit [CompleteSpace X] in
private lemma browderStep_coe (hCconv : IsGeodesicallyConvex C) (T : C → C) (u : C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : C) :
    (browderStep hCconv T u t x : X) = TauCeti.catZeroGeodesic (T x : X) (u : X) t := by
  simp [browderStep, WSpaceStructure.restrict_combo_of_mem, ht]

omit [CompleteSpace X] in
private lemma contractingWith_browderStep (hCconv : IsGeodesicallyConvex C) {T : C → C}
    (hT : LipschitzWith 1 T) (u : C) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ContractingWith (Real.toNNReal (1 - t)) (browderStep hCconv T u t) := by
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1t_lt : 1 - t < 1 := by linarith [ht.1]
  refine ⟨by exact_mod_cast (by rwa [Real.coe_toNNReal _ h1t_nonneg] :
      (Real.toNNReal (1 - t) : ℝ) < 1), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ h1t_nonneg]
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  change dist (browderStep hCconv T u t x : X) (browderStep hCconv T u t y : X) ≤
    (1 - t) * dist (x : X) (y : X)
  rw [browderStep_coe hCconv T u ht_icc x, browderStep_coe hCconv T u ht_icc y]
  have hw4 := (WSpaceStructure.instIsWHyperbolicOfCATZeroSpace X).dist_combo_combo_le
    (T x : X) (u : X) (T y : X) (u : X) ht_icc
  simp only [WSpaceStructure.ofCATZeroSpace_combo, dist_self, mul_zero, add_zero] at hw4
  have hTxy : dist (T x : X) (T y : X) ≤ dist (x : X) (y : X) := by
    rw [← Subtype.dist_eq (T x) (T y), ← Subtype.dist_eq x y]
    exact (hT.dist_le_mul x y).trans_eq (by simp)
  exact hw4.trans (mul_le_mul_of_nonneg_left hTxy h1t_nonneg)

/-- Canonical Browder approximant $y_t^u \in C$: the unique fixed point of the contraction
$x \mapsto (1 - t) T x + t u = W(T x, u, t)$ on a closed geodesically convex subset $C$ of a
complete $\mathrm{CAT}(0)$ space for $t \in (0, 1]$. -/
noncomputable def browderApprox (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : C :=
  let _ : CompleteSpace C := hCcl.isComplete.completeSpace_coe
  let _ : Nonempty C := ⟨u⟩
  (contractingWith_browderStep hCconv hT u ht).fixedPoint (browderStep hCconv T u t)

/-- Fixed-point equation for `PaperLib.Metric.browderApprox` in ambient coordinates:
$y_t^u = W(T y_t^u, u, t)$. -/
theorem browderApprox_eq (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (browderApprox hCcl hCconv hT u ht : X) =
      TauCeti.catZeroGeodesic (T (browderApprox hCcl hCconv hT u ht) : X) (u : X) t := by
  let _ : CompleteSpace C := hCcl.isComplete.completeSpace_coe
  let _ : Nonempty C := ⟨u⟩
  have hfix : browderStep hCconv T u t (browderApprox hCcl hCconv hT u ht) =
      browderApprox hCcl hCconv hT u ht :=
    (contractingWith_browderStep hCconv hT u ht).fixedPoint_isFixedPt
  have hcoe := congrArg Subtype.val hfix
  rw [browderStep_coe hCconv T u ⟨ht.1.le, ht.2⟩] at hcoe
  exact hcoe.symm

/-- Uniqueness of `PaperLib.Metric.browderApprox`: any $y \in C$ satisfying $y = W(T y, u, t)$
equals `browderApprox`. -/
theorem browderApprox_unique (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {y : C}
    (hy : (y : X) = TauCeti.catZeroGeodesic (T y : X) (u : X) t) :
    y = browderApprox hCcl hCconv hT u ht := by
  let _ : CompleteSpace C := hCcl.isComplete.completeSpace_coe
  let _ : Nonempty C := ⟨u⟩
  refine (contractingWith_browderStep hCconv hT u ht).fixedPoint_unique ?_
  apply Subtype.ext
  rw [browderStep_coe hCconv T u ⟨ht.1.le, ht.2⟩]
  exact hy.symm

/-- At $t = 1$, `browderApprox` equals the anchor `u`. -/
@[simp]
theorem browderApprox_one (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) :
    browderApprox hCcl hCconv hT u (right_mem_Ioc.mpr zero_lt_one) = u := by
  symm
  exact browderApprox_unique hCcl hCconv hT u (right_mem_Ioc.mpr zero_lt_one)
    (by simp [TauCeti.catZeroGeodesic_one])

private lemma browder_cat0_coupling (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t) :
    let ys := browderApprox hCcl hCconv hT u ⟨hs.1, hs.2.le⟩
    let yt := browderApprox hCcl hCconv hT u ⟨ht.1, ht.2.le⟩
    (t + s - t * s) * dist (yt : X) (ys : X) ^ 2 ≤
      (t - s) * ((1 - s) * dist (u : X) (T ys : X) ^ 2 -
        (1 - t) * dist (u : X) (T yt : X) ^ 2) := by
  intro ys yt
  have hys_eq : (ys : X) = TauCeti.catZeroGeodesic (T ys : X) (u : X) s :=
    browderApprox_eq hCcl hCconv hT u ⟨hs.1, hs.2.le⟩
  have hyt_eq : (yt : X) = TauCeti.catZeroGeodesic (T yt : X) (u : X) t :=
    browderApprox_eq hCcl hCconv hT u ⟨ht.1, ht.2.le⟩
  have hcmp1 := (TauCeti.isGeodesicSegment_catZeroGeodesic (T yt : X) (u : X)).dist_sq_le
    (ys : X) ⟨ht.1.le, ht.2.le⟩
  rw [← hyt_eq, dist_comm (ys : X) (yt : X)] at hcmp1
  have hcmp2 := (TauCeti.isGeodesicSegment_catZeroGeodesic (T ys : X) (u : X)).dist_sq_le
    (T yt : X) ⟨hs.1.le, hs.2.le⟩
  rw [← hys_eq, dist_comm (T yt : X) (ys : X), dist_comm (T yt : X) (u : X),
    dist_comm (T ys : X) (u : X)] at hcmp2
  have hT_dist : dist (T yt : X) (T ys : X) ^ 2 ≤ dist (yt : X) (ys : X) ^ 2 := by
    have h1 : dist (T yt : X) (T ys : X) ≤ dist (yt : X) (ys : X) := by
      rw [← Subtype.dist_eq (T yt) (T ys), ← Subtype.dist_eq yt ys]
      exact (hT.dist_le_mul yt ys).trans_eq (by simp)
    nlinarith [dist_nonneg (x := (T yt : X)) (y := (T ys : X))]
  have hys_u : dist (ys : X) (u : X) = (1 - s) * dist (u : X) (T ys : X) := by
    rw [dist_comm (ys : X) (u : X), hys_eq, dist_comm (u : X),
      (TauCeti.isGeodesicSegment_catZeroGeodesic (T ys : X) (u : X)).dist_apply_target
        ⟨hs.1.le, hs.2.le⟩,
      dist_comm (T ys : X) (u : X)]
  have hcomb1 : dist (yt : X) (ys : X) ^ 2 ≤
      (1 - t) * ((1 - s) * dist (yt : X) (ys : X) ^ 2 + s * dist (u : X) (T yt : X) ^ 2 -
        s * (1 - s) * dist (u : X) (T ys : X) ^ 2) +
      t * ((1 - s) * dist (u : X) (T ys : X)) ^ 2 -
      t * (1 - t) * dist (u : X) (T yt : X) ^ 2 := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
    have h2 : dist (ys : X) (T yt : X) ^ 2 ≤
        (1 - s) * dist (yt : X) (ys : X) ^ 2 + s * dist (u : X) (T yt : X) ^ 2 -
        s * (1 - s) * dist (u : X) (T ys : X) ^ 2 := by
      nlinarith [hcmp2, hT_dist, h1s]
    rw [hys_u, dist_comm (T yt : X) (u : X)] at hcmp1
    nlinarith [hcmp1, h2, h1t]
  nlinarith

/-- Fundamental $\mathrm{CAT}(0)$ monotonicity and squared-distance difference bound for
`PaperLib.Metric.browderApprox`: if $0 < s \le t \le 1$, then $d(u, y_t^u) \le d(u, y_s^u)$ and
$d(y_t^u, y_s^u)^2 \le d(u, y_s^u)^2 - d(u, y_t^u)^2$. -/
theorem dist_browderApprox_sq_le_sub (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hst : s ≤ t) :
    let ys := browderApprox hCcl hCconv hT u hs
    let yt := browderApprox hCcl hCconv hT u ht
    dist (u : X) (yt : X) ≤ dist (u : X) (ys : X) ∧
      dist (yt : X) (ys : X) ^ 2 ≤ dist (u : X) (ys : X) ^ 2 - dist (u : X) (yt : X) ^ 2 := by
  intro ys yt
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact ⟨le_rfl, by
      dsimp only [ys, yt]
      rw [dist_self]
      norm_num⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hyt1 : yt = browderApprox hCcl hCconv hT u (right_mem_Ioc.mpr zero_lt_one) := rfl
      rw [hyt1, browderApprox_one]
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        dist_comm (u : X) (ys : X)]
      exact ⟨dist_nonneg, le_rfl⟩
    · have hs1 : s < 1 := hlt.trans ht1
      have hc := browder_cat0_coupling hCcl hCconv hT u ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hlt
      set As : ℝ := dist (u : X) (T ys : X)
      set At : ℝ := dist (u : X) (T yt : X)
      set Xv : ℝ := (1 - s) * As ^ 2
      set Yv : ℝ := (1 - t) * At ^ 2
      have hts_pos : 0 < t - s := sub_pos.mpr hlt
      have hden_pos : 0 < t + s - t * s := by nlinarith [hs.1, ht.1, hs1, ht1]
      have hD_nonneg : 0 ≤ (t + s - t * s) * dist (yt : X) (ys : X) ^ 2 :=
        mul_nonneg hden_pos.le (sq_nonneg _)
      have hXY : Yv ≤ Xv := by
        have hmul : 0 ≤ (t - s) * (Xv - Yv) := hD_nonneg.trans hc
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hts_pos)
      have hY_nonneg : 0 ≤ Yv := mul_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg _)
      have hUs : dist (u : X) (ys : X) = (1 - s) * As := by
        dsimp only [ys]
        rw [dist_comm (u : X), browderApprox_eq hCcl hCconv hT u hs,
          (TauCeti.isGeodesicSegment_catZeroGeodesic (T _ : X) (u : X)).dist_apply_target
            ⟨hs.1.le, hs.2⟩,
          dist_comm (T _ : X) (u : X)]
      have hUt : dist (u : X) (yt : X) = (1 - t) * At := by
        dsimp only [yt]
        rw [dist_comm (u : X), browderApprox_eq hCcl hCconv hT u ht,
          (TauCeti.isGeodesicSegment_catZeroGeodesic (T _ : X) (u : X)).dist_apply_target
            ⟨ht.1.le, ht.2⟩,
          dist_comm (T _ : X) (u : X)]
      have hUs_sq : dist (u : X) (ys : X) ^ 2 = (1 - s) * Xv := by
        rw [hUs]; dsimp [Xv]; ring
      have hUt_sq : dist (u : X) (yt : X) ^ 2 = (1 - t) * Yv := by
        rw [hUt]; dsimp [Yv]; ring
      have hU_sq_le : dist (u : X) (yt : X) ^ 2 ≤ dist (u : X) (ys : X) ^ 2 := by
        rw [hUs_sq, hUt_sq]
        exact mul_le_mul (by linarith) hXY hY_nonneg (sub_nonneg.mpr hs1.le)
      have hU_le : dist (u : X) (yt : X) ≤ dist (u : X) (ys : X) := by
        nlinarith [dist_nonneg (x := (u : X)) (y := (yt : X)),
          dist_nonneg (x := (u : X)) (y := (ys : X))]
      refine ⟨hU_le, ?_⟩
      have hgap_s : t - s ≤ (1 - s) * (t + s - t * s) := by
        have hid : (1 - s) * (t + s - t * s) - (t - s) = s * (1 - t) * (2 - s) := by ring
        have hpos : 0 ≤ s * (1 - t) * (2 - s) :=
          mul_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr ht1.le)) (by linarith)
        linarith
      have hdiv_le : (t - s) / (t + s - t * s) ≤ 1 - s :=
        (div_le_iff₀ hden_pos).mpr hgap_s
      have hdiv_step : dist (yt : X) (ys : X) ^ 2 ≤
          ((t - s) / (t + s - t * s)) * (Xv - Yv) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith [hc]
      have halg : ((t - s) / (t + s - t * s)) * (Xv - Yv) ≤ (1 - s) * Xv - (1 - t) * Yv := by
        set α := (t - s) / (t + s - t * s)
        have hpos1 : 0 ≤ (1 - s - α) * (Xv - Yv) :=
          mul_nonneg (sub_nonneg.mpr hdiv_le) (sub_nonneg.mpr hXY)
        have hpos2 : 0 ≤ (t - s) * Yv := mul_nonneg hts_pos.le hY_nonneg
        linarith
      rw [hUs_sq, hUt_sq]
      exact hdiv_step.trans halg

/-- Monotonicity of $t \mapsto d(u, y_t^u)$ on $(0, 1]$. -/
theorem dist_anchor_browderApprox_le (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (u : C) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hst : s ≤ t) :
    dist (u : X) (browderApprox hCcl hCconv hT u ht : X) ≤
      dist (u : X) (browderApprox hCcl hCconv hT u hs : X) :=
  (dist_browderApprox_sq_le_sub hCcl hCconv hT u hs ht hst).1

/-- **Kohlenbach--Leu\c{s}tean Metastability Theorem (Nonincreasing Schedule)**: if
$(\alpha_n) \subseteq (0, 1]$ is nonincreasing and $M \in \mathbb{N}$ satisfies
$d(y_n, u) \le M$ for all $n \in \mathbb{N}$, then $\Omega^*(k, g) = \tilde{g}^{(M^2 (k+1)^2)}(0)$
is a rate of metastability of $(y_n)$ where $y_n = y_{\alpha_n}^u$. -/
theorem isRateOfMetastability_browderApprox_antitone
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C) {T : C → C} (hT : LipschitzWith 1 T)
    (u : C) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Ioc (0 : ℝ) 1) (hα_anti : Antitone α) {M : ℕ}
    (hM : ∀ n, dist (browderApprox hCcl hCconv hT u (hα n) : X) u ≤ M) :
    IsRateOfMetastability (fun n ↦ (browderApprox hCcl hCconv hT u (hα n) : X))
      (fun k g ↦ (funPlus g)^[M ^ 2 * (k + 1) ^ 2] 0) := by
  let y : ℕ → X := fun n ↦ (browderApprox hCcl hCconv hT u (hα n) : X)
  let f : ℕ → ℝ := fun n ↦ dist (u : X) (y n) ^ 2
  refine isRateOfMetastability_of_dist_sq_le_sub (x := y) (f := f) (M := M)
    (fun _ ↦ sq_nonneg _) (fun m n hmn ↦ ?_) (fun n ↦ ?_) (fun i j hij ↦ ?_)
  · have h1 := dist_anchor_browderApprox_le hCcl hCconv hT u (hα n) (hα m) (hα_anti hmn)
    nlinarith [dist_nonneg (x := (u : X)) (y := y m)]
  · have hn : dist (u : X) (y n) ≤ (M : ℝ) := by rw [dist_comm]; exact hM n
    nlinarith [dist_nonneg (x := (u : X)) (y := y n)]
  · exact (dist_browderApprox_sq_le_sub hCcl hCconv hT u (hα j) (hα i) (hα_anti hij)).2

/-- **Kohlenbach--Leu\c{s}tean Metastability Theorem (Vanishing Schedule)**: if
$(\alpha_n) \subseteq (0, 1]$ converges to $0$ with rate $\sigma_3$, $h : \mathbb{N} \to \mathbb{N}$
satisfies $\alpha_n \ge (h(n) + 1)^{-1}$ for all $n$, and $M \in \mathbb{N}$ satisfies
$d(y_n, u) \le M$ for all $n \in \mathbb{N}$, then
$\Omega^*(k, g) = \sigma_3^+(g_h^{(4 M^2 (k+1)^2)}(0))$ is a rate of metastability of $(y_n)$. -/
theorem isRateOfMetastability_browderApprox_of_tendsto_zero
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C) {T : C → C} (hT : LipschitzWith 1 T)
    (u : C) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Ioc (0 : ℝ) 1) {σ h : ℕ → ℕ}
    (hσ : ∀ k n : ℕ, σ k ≤ n → α n ≤ 1 / ((k : ℝ) + 1))
    (hh : ∀ n : ℕ, 1 / ((h n : ℝ) + 1) ≤ α n)
    {M : ℕ} (hM : ∀ n, dist (browderApprox hCcl hCconv hT u (hα n) : X) u ≤ M) :
    IsRateOfMetastability (fun n ↦ (browderApprox hCcl hCconv hT u (hα n) : X))
      (fun k g ↦ maxPrefix σ
        ((fun n ↦ (Finset.range (funPlus g (σ n) + 1)).sup h)^[4 * M ^ 2 * (k + 1) ^ 2] 0)) := by
  classical
  let z : ℝ → X := fun t ↦
    if ht : t ∈ Ioc (0 : ℝ) 1 then (browderApprox hCcl hCconv hT u ht : X) else (u : X)
  let φ : ℝ → ℝ := fun t ↦ dist (u : X) (z t) ^ 2
  have hz_eq (n : ℕ) : z (α n) = (browderApprox hCcl hCconv hT u (hα n) : X) := by
    dsimp only [z]
    exact dite_eq_left (hα n)
  have hmain := isRateOfMetastability_of_dist_sq_le_sub_nonmonotone (z := z) (φ := φ)
    (α := α) (σ := σ) (h := h) (M := M)
    (fun n ↦ (hα n).1) (fun n ↦ (hα n).2) hσ hh
    (fun _ ↦ sq_nonneg _)
    (fun {s t} hs ht hst ↦ by
      dsimp only [φ, z]
      rw [dite_eq_left hs, dite_eq_left ht]
      have h1 := dist_anchor_browderApprox_le hCcl hCconv hT u hs ht hst
      nlinarith [dist_nonneg (x := (u : X)) (y := (browderApprox hCcl hCconv hT u ht : X))])
    (fun {t} ht ↦ by
      set k : ℕ := Nat.ceil (1 / t)
      set n : ℕ := σ k
      have hα_le_t : α n ≤ t := by
        have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / (1 / t) :=
          one_div_le_one_div_of_le (one_div_pos.mpr ht.1)
            (by linarith [Nat.le_ceil (1 / t)])
        rw [one_div_one_div] at hk1
        exact (hσ k n le_rfl).trans hk1
      have hdist_le : dist (u : X) (z t) ≤ dist (u : X) (z (α n)) := by
        dsimp only [z]
        rw [dite_eq_left ht, dite_eq_left (hα n)]
        exact dist_anchor_browderApprox_le hCcl hCconv hT u (hα n) ht hα_le_t
      have hMn : dist (u : X) (z (α n)) ≤ (M : ℝ) := by
        rw [hz_eq n, dist_comm]
        exact hM n
      have hleM : dist (u : X) (z t) ≤ (M : ℝ) := hdist_le.trans hMn
      dsimp only [φ]
      nlinarith [dist_nonneg (x := (u : X)) (y := z t)])
    (fun {s t} hs ht hst ↦ by
      dsimp only [φ, z]
      rw [dite_eq_left hs, dite_eq_left ht]
      exact (dist_browderApprox_sq_le_sub hCcl hCconv hT u hs ht hst).2)
  simpa only [hz_eq] using hmain

end BrowderApprox

section Witnesses

/-- Active intended-domain witness for `PaperLib.Metric.browderApprox` and its metastability rate
on the closed unit interval $C = [0, 1] \subseteq \mathbb{R}$ with $T(x) = 0$, $u = 1$, and
$\alpha_n = (n + 1)^{-1}$, where $y_n = \alpha_n$. -/
theorem browderApprox_witness_real :
    let C : Set ℝ := Icc 0 1
    let T : C → C := fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let u : C := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    ∃ (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C) (hT : LipschitzWith 1 T)
      (hα : ∀ n, α n ∈ Ioc (0 : ℝ) 1),
      (∀ n, (browderApprox hCcl hCconv hT u (hα n) : ℝ) = α n) ∧
        IsRateOfMetastability (fun n ↦ (browderApprox hCcl hCconv hT u (hα n) : ℝ))
          (fun k g ↦ (funPlus g)^[1 ^ 2 * (k + 1) ^ 2] 0) := by
  intro C T u α
  have hCcl : IsClosed C := isClosed_Icc
  have hCconv : IsGeodesicallyConvex C := isGeodesicallyConvex_Icc_zero_one
  have hT : LipschitzWith 1 T := LipschitzWith.const' _
  have hα : ∀ n, α n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [α]; positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  refine ⟨hCcl, hCconv, hT, hα, fun n ↦ ?_, ?_⟩
  · have heq : (⟨α n, (hα n).1.le, (hα n).2⟩ : C) =
        browderApprox hCcl hCconv hT u (hα n) := by
      refine browderApprox_unique hCcl hCconv hT u (hα n) ?_
      change α n = TauCeti.catZeroGeodesic (0 : ℝ) (1 : ℝ) (α n)
      have hgeod := TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 1
      rw [← hgeod.eq_catZeroGeodesic ⟨(hα n).1.le, (hα n).2⟩, AffineMap.lineMap_apply_ring']
      ring
    exact congrArg Subtype.val heq.symm
  · refine isRateOfMetastability_browderApprox_antitone hCcl hCconv hT u hα ?_ fun n ↦ ?_
    · intro m n hmn
      dsimp [α]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · have hsub : (browderApprox hCcl hCconv hT u (hα n) : ℝ) ∈ Icc 0 1 :=
        (browderApprox hCcl hCconv hT u (hα n)).2
      rw [Real.dist_eq, Nat.cast_one]
      change |(browderApprox hCcl hCconv hT u (hα n) : ℝ) - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hsub.1, hsub.2]

end Witnesses

end PaperLib.Metric
