/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison

/-!
# One-Dimensional Binary Bounded-Variation Functions `BV((a, b); {-1, 1})`

Structure theory for real-valued functions of bounded distributional variation on a bounded open
interval `(a, b) ⊆ ℝ` taking values in `{-1, 1}` almost everywhere:

1. Exact predicates `MeasureTheory.IsBinaryValued` and `MeasureTheory.MemBinaryBV`, invariant
   under almost-everywhere congruence on `(a, b)` and sign negation `u ↦ -u`, and closed under
   almost-everywhere limits with uniformly bounded total variation.
2. Canonical right-continuous optimal step representative `MeasureTheory.binaryStepRep` on `(a, b)`
   satisfying `binaryStepRep a b u = ±1` everywhere on `(a, b)`, uniqueness up to `(a, b)`
   right-continuity, finiteness of its jump locus `MeasureTheory.binaryJumpSet a b u : Finset ℝ`,
   piecewise-constant behavior off the jump set, alternating local jump signs, and the exact
   distributional variation identity
   `totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u = 2 * (binaryJumpSet a b u).card`.
3. Non-vacuity and step witnesses on `(a, b)` (`±1` constants with `0` jumps and single-step
   functions with `1` jump).

## Main declarations

* `MeasureTheory.IsBinaryValued`, `MeasureTheory.MemBinaryBV`: predicates for `{-1, 1}`-valued
  functions and `BV((a, b); {-1, 1})`.
* `MeasureTheory.binaryStepRep`, `MeasureTheory.binaryJumpSet`: canonical right-continuous step
  representative and finite jump-point `Finset` in `(a, b)`.
* `MeasureTheory.totalVariationOn_Ioo_eq_two_mul_card_binaryJumpSet`: exact jump-counting formula
  for the distributional total variation of `u ∈ BV((a, b); {-1, 1})`.
* `MeasureTheory.binaryStepRep_eqOn_constant_of_disjoint`,
  `MeasureTheory.exists_binaryStepRep_jump_local`: constancy on connected jump-free intervals and
  local alternating-sign jump decomposition.
* `MeasureTheory.memBinaryBV_of_tendsto_ae`, `MeasureTheory.memBinaryBV_of_boundedVariationOn_Ioo`,
  `MeasureTheory.memBinaryBV_singleStep`, `MeasureTheory.binaryJumpSet_singleStep`: closure under
  bounded `a.e.` limits and concrete witnesses.
-/

public section

noncomputable section

open Filter Set TauCeti TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Private structure lemmas for right-continuous `{-1, 1}` representatives -/

section Helpers

private lemma binary_pm_one_edist_eq {x y : ℝ} (hx : x = -1 ∨ x = 1)
    (hy : y = -1 ∨ y = 1) (hxy : x ≠ y) : edist x y = 2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rw [edist_dist, Real.dist_eq]; norm_num
  · rw [edist_dist, Real.dist_eq]; norm_num
  · exact absurd rfl hxy

private lemma binary_pm_one_abs_lt_one_eq {x y : ℝ} (hx : x = -1 ∨ x = 1)
    (hy : y = -1 ∨ y = 1) (h : |x - y| < 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

private lemma binary_rightContinuous_mem_pm_one {a b : ℝ} {g : ℝ → ℝ}
    (hg_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), g y = -1 ∨ g y = 1)
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x) :
    ∀ x ∈ Ioo a b, g x = -1 ∨ g x = 1 := by
  intro x hx
  by_contra! hnot
  set r0 : ℝ := min |(-1 : ℝ) - g x| |1 - g x|
  have hr0 : 0 < r0 :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1.symm))
      (abs_pos.mpr (sub_ne_zero.mpr hnot.2.symm))
  have hnhds : ∀ᶠ y in 𝓝[Ici x] x, |g y - g x| < r0 :=
    (hg_rc x hx).eventually (Metric.ball_mem_nhds (g x) hr0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let r := min (x + δ) b
  have hxr : x < r := lt_min (lt_add_of_pos_right x hδ_pos) hx.2
  have hpos : 0 < volume (Ioo x r) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxr)
  have hIoo_sub : Ioo x r ⊆ Ioo a b := fun y hy ↦
    ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩
  obtain ⟨y, hy_mem, hy_val⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae_restrict_of_subset hIoo_sub hg_ae)
  have hy_ball : y ∈ Metric.ball x δ ∩ Ici x := by
    refine ⟨?_, hy_mem.1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_mem.1)]
    have hyr : y < x + δ := hy_mem.2.trans_le (min_le_left _ _)
    linarith
  have hy_dist : |g y - g x| < r0 := hδ hy_ball
  rcases hy_val with hy1 | hy2
  · rw [hy1] at hy_dist
    linarith [hy_dist, min_le_left |(-1 : ℝ) - g x| |1 - g x|]
  · rw [hy2] at hy_dist
    linarith [hy_dist, min_le_right |(-1 : ℝ) - g x| |1 - g x|]

private lemma binary_rightContinuous_const_Ico {a b : ℝ} {g : ℝ → ℝ}
    (hg_val : ∀ y ∈ Ioo a b, g y = -1 ∨ g y = 1)
    (hg_rc : ∀ y ∈ Ioo a b, ContinuousWithinAt g (Ici y) y)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ δ > 0, x + δ ≤ b ∧ ∀ y ∈ Ico x (x + δ), g y = g x := by
  have hnhds : ∀ᶠ y in 𝓝[Ici x] x, |g y - g x| < 1 :=
    (hg_rc x hx).eventually (Metric.ball_mem_nhds (g x) zero_lt_one)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let δ := min δ₀ (b - x)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (sub_pos.mpr hx.2)
  have hδ_le₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_b : δ ≤ b - x := min_le_right _ _
  refine ⟨δ, hδ_pos, by linarith, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Ioo a b := ⟨hx.1.trans_le hy.1, by linarith [hy.2]⟩
  have hy_ball : y ∈ Metric.ball x δ₀ ∩ Ici x := by
    refine ⟨?_, hy.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  exact binary_pm_one_abs_lt_one_eq (hg_val y hy_mem) (hg_val x hx) (hδ₀ hy_ball)

private lemma binary_bv_const_left {a b : ℝ} {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b)) (hg_val : ∀ y ∈ Ioo a b, g y = -1 ∨ g y = 1)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ L : ℝ, (L = -1 ∨ L = 1) ∧
      ∃ δ > 0, a ≤ x - δ ∧ ∀ y ∈ Ioo (x - δ) x, g y = L := by
  obtain ⟨L, hL⟩ := hbv.exists_tendsto_left x
  have hmem_pm : L = -1 ∨ L = 1 := by
    by_contra! hnot
    set r0 : ℝ := min |(-1 : ℝ) - L| |1 - L|
    have hr0 : 0 < r0 :=
      lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1.symm))
        (abs_pos.mpr (sub_ne_zero.mpr hnot.2.symm))
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hL.eventually (Metric.ball_mem_nhds L hr0))
    let r := min δ (x - a)
    have hr_pos : 0 < r := lt_min hδ_pos (sub_pos.mpr hx.1)
    have hr_le_δ : r ≤ δ := min_le_left _ _
    have hr_le_xa : r ≤ x - a := min_le_right _ _
    let y := x - r / 2
    have hy_a : a < y := by dsimp [y]; linarith
    have hy_b : y < b := by dsimp [y]; linarith [hx.2]
    have hy_x : y < x := by dsimp [y]; linarith
    have hy_in : y ∈ Ioo a b ∩ Iio x := ⟨⟨hy_a, hy_b⟩, hy_x⟩
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [y]; linarith)]
      dsimp [y]; linarith
    have hy_dist : |g y - L| < r0 := hδ ⟨hy_ball, hy_in⟩
    rcases hg_val y hy_in.1 with hy1 | hy2
    · rw [hy1] at hy_dist
      linarith [hy_dist, min_le_left |(-1 : ℝ) - L| |1 - L|]
    · rw [hy2] at hy_dist
      linarith [hy_dist, min_le_right |(-1 : ℝ) - L| |1 - L|]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))
  let δ := min δ₀ (x - a)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (sub_pos.mpr hx.1)
  have hδ_le₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_xa : δ ≤ x - a := min_le_right _ _
  refine ⟨L, hmem_pm, δ, hδ_pos, by linarith, fun y hy ↦ ?_⟩
  have hy_in : y ∈ Ioo a b ∩ Iio x :=
    ⟨⟨by linarith [hy.1], hy.2.trans hx.2⟩, hy.2⟩
  have hy_ball : y ∈ Metric.ball x δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
    linarith [hy.1]
  exact binary_pm_one_abs_lt_one_eq (hg_val y hy_in.1) hmem_pm (hδ₀ ⟨hy_ball, hy_in⟩)

private lemma binary_rightContinuous_continuousAt_iff {a b : ℝ} {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b)) (hg_val : ∀ y ∈ Ioo a b, g y = -1 ∨ g y = 1)
    (hg_rc : ∀ y ∈ Ioo a b, ContinuousWithinAt g (Ici y) y)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    ContinuousAt g x ↔
      ∃ δ > 0, a ≤ x - δ ∧ x + δ ≤ b ∧ ∀ y ∈ Ioo (x - δ) (x + δ), g y = g x := by
  refine ⟨fun hc ↦ ?_, fun ⟨δ, hδ, _, _, hconst⟩ ↦ ?_⟩
  · obtain ⟨δr, hδr, hδr_b, hr⟩ := binary_rightContinuous_const_Ico hg_val hg_rc hx
    obtain ⟨L, hL, δl, hδl, hδl_a, hl⟩ := binary_bv_const_left hbv hg_val hx
    have hL_eq : L = g x := by
      have hnhds := hc.eventually (Metric.ball_mem_nhds (g x) zero_lt_one)
      obtain ⟨δc, hδc, hδc_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let m := min δl δc
      have hm_pos : 0 < m := lt_min hδl hδc
      have hm_l : m ≤ δl := min_le_left _ _
      have hm_c : m ≤ δc := min_le_right _ _
      let y := x - m / 2
      have hy_l : y ∈ Ioo (x - δl) x := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hy_c : y ∈ Metric.ball x δc := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [y]; linarith)]
        dsimp [y]; linarith
      have hgy := hl y hy_l
      have hdist : |g y - g x| < 1 := hδc_sub hy_c
      rw [hgy] at hdist
      exact binary_pm_one_abs_lt_one_eq hL (hg_val x hx) hdist
    let δ := min δl δr
    have hδ_pos : 0 < δ := lt_min hδl hδr
    have hδ_l : δ ≤ δl := min_le_left _ _
    have hδ_r : δ ≤ δr := min_le_right _ _
    refine ⟨δ, hδ_pos, by linarith, by linarith, fun y hy ↦ ?_⟩
    rcases lt_or_ge y x with hyx | hxy
    · exact (hl y ⟨by linarith [hy.1], hyx⟩).trans hL_eq
    · exact hr y ⟨hxy, by linarith [hy.2]⟩
  · exact Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨δ, hδ, fun y hy ↦ by
      rw [Real.dist_eq] at hy ⊢
      have hyI : y ∈ Ioo (x - δ) (x + δ) := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hy
        exact ⟨by linarith, by linarith⟩
      simpa [hconst y hyI] using hε⟩

private lemma binary_rightContinuous_eq_of_ae_eq {a b : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), g₁ y = -1 ∨ g₁ y = 1)
    (hg₂_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), g₂ y = -1 ∨ g₂ y = 1)
    (hg₁_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g₁ (Ici x) x)
    (hg₂_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g₂ (Ici x) x)
    (hae : g₁ =ᵐ[volume.restrict (Ioo a b)] g₂) :
    ∀ x ∈ Ioo a b, g₁ x = g₂ x := by
  intro x hx
  have hv₁ := binary_rightContinuous_mem_pm_one hg₁_ae hg₁_rc
  have hv₂ := binary_rightContinuous_mem_pm_one hg₂_ae hg₂_rc
  obtain ⟨δ₁, hδ₁, hδ₁_b, hconst₁⟩ := binary_rightContinuous_const_Ico hv₁ hg₁_rc hx
  obtain ⟨δ₂, hδ₂, hδ₂_b, hconst₂⟩ := binary_rightContinuous_const_Ico hv₂ hg₂_rc hx
  let r := x + min δ₁ δ₂
  have hxr : x < r := by dsimp [r]; linarith [lt_min hδ₁ hδ₂]
  have hrb : r ≤ b := by
    dsimp [r]; linarith [min_le_left δ₁ δ₂]
  have hIoo_sub : Ioo x r ⊆ Ioo a b := fun y hy ↦
    ⟨hx.1.trans hy.1, hy.2.trans_le hrb⟩
  have hpos : 0 < volume (Ioo x r) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxr)
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae_restrict_of_subset hIoo_sub hae)
  have h₁ := hconst₁ y
    ⟨hy_mem.1.le, hy_mem.2.trans_le (by dsimp [r]; linarith [min_le_left δ₁ δ₂])⟩
  have h₂ := hconst₂ y
    ⟨hy_mem.1.le, hy_mem.2.trans_le (by dsimp [r]; linarith [min_le_right δ₁ δ₂])⟩
  exact h₁.symm.trans (hy_eq.trans h₂)

private lemma sum_range_sub_of_monotone {f : ℕ → ℕ} (hf : ∀ i, f i ≤ f (i + 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h0n : f 0 ≤ f n :=
      Nat.le_induction le_rfl (fun k _ hk ↦ hk.trans (hf k)) n (Nat.zero_le n)
    have hns : f n ≤ f (n + 1) := hf n
    omega

private lemma binary_rightContinuous_eVariationOn_ge_two_mul_card {a b : ℝ} {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b))
    (hg_val : ∀ y ∈ Ioo a b, g y = -1 ∨ g y = 1)
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (Sfin : Finset ℝ) (hS_sub : (Sfin : Set ℝ) ⊆ Ioo a b)
    (hS_nc : ∀ t ∈ Sfin, ¬ ContinuousAt g t) :
    2 * (Sfin.card : ℝ≥0∞) ≤ eVariationOn g (Ioo a b) := by
  classical
  rcases eq_or_ne Sfin.card 0 with hm0 | hm_pos
  · simp [hm0]
  let m := Sfin.card
  let t : Fin m ↪o ℝ := Sfin.orderEmbOfFin rfl
  have ht_fin (i : Fin m) : t i ∈ Sfin := Finset.mem_coe.mp (Sfin.orderEmbOfFin_mem rfl i)
  have ht_mem (i : Fin m) : t i ∈ Ioo a b := hS_sub (ht_fin i)
  have ht_nc (i : Fin m) : ¬ ContinuousAt g (t i) := hS_nc (t i) (ht_fin i)
  have hjump (i : Fin m) :
      ∃ L : ℝ, (L = -1 ∨ L = 1) ∧ L ≠ g (t i) ∧
        ∃ δ > 0, a ≤ t i - δ ∧ ∀ y ∈ Ioo (t i - δ) (t i), g y = L := by
    obtain ⟨L, hL, δl, hδl, hδl_a, hl⟩ := binary_bv_const_left hbv hg_val (ht_mem i)
    obtain ⟨δr, hδr, hδr_b, hr⟩ := binary_rightContinuous_const_Ico hg_val hg_rc (ht_mem i)
    have hne : L ≠ g (t i) := by
      intro hLeq
      apply ht_nc i
      refine (binary_rightContinuous_continuousAt_iff hbv hg_val hg_rc (ht_mem i)).mpr ?_
      let δ := min δl δr
      have hδ_l : δ ≤ δl := min_le_left _ _
      have hδ_r : δ ≤ δr := min_le_right _ _
      refine ⟨δ, lt_min hδl hδr, by linarith, by linarith, fun y hy ↦ ?_⟩
      rcases lt_or_ge y (t i) with hyx | hxy
      · exact (hl y ⟨by linarith [hy.1], hyx⟩).trans hLeq
      · exact hr y ⟨hxy, by linarith [hy.2]⟩
    exact ⟨L, hL, hne, δl, hδl, hδl_a, hl⟩
  choose L hL hLne δ hδ hδ_a hl using hjump
  let y : Fin m → ℝ := fun i ↦
    let lo := if h0 : i.val = 0 then a else t ⟨i.val - 1, by omega⟩
    (max lo (t i - δ i) + t i) / 2
  have hy_lt (i : Fin m) : y i < t i := by
    dsimp [y]
    split_ifs with h0
    · linarith [max_lt (ht_mem i).1 (sub_lt_self (t i) (hδ i))]
    · have hprev : t ⟨i.val - 1, by omega⟩ < t i :=
        t.strictMono (by simp [Fin.lt_def]; omega)
      linarith [max_lt hprev (sub_lt_self (t i) (hδ i))]
  have hlo_lt_y (i : Fin m) :
      (if h0 : i.val = 0 then a else t ⟨i.val - 1, by omega⟩) < y i := by
    dsimp [y]
    split_ifs with h0
    · linarith [le_max_left a (t i - δ i), max_lt (ht_mem i).1 (sub_lt_self (t i) (hδ i))]
    · have hprev : t ⟨i.val - 1, by omega⟩ < t i :=
        t.strictMono (by simp [Fin.lt_def]; omega)
      linarith [le_max_left (t ⟨i.val - 1, by omega⟩) (t i - δ i),
        max_lt hprev (sub_lt_self (t i) (hδ i))]
  have hy_in_left (i : Fin m) : y i ∈ Ioo (t i - δ i) (t i) := by
    refine ⟨?_, hy_lt i⟩
    dsimp [y]
    split_ifs with h0
    · linarith [le_max_right a (t i - δ i), max_lt (ht_mem i).1 (sub_lt_self (t i) (hδ i))]
    · have hprev : t ⟨i.val - 1, by omega⟩ < t i :=
        t.strictMono (by simp [Fin.lt_def]; omega)
      linarith [le_max_right (t ⟨i.val - 1, by omega⟩) (t i - δ i),
        max_lt hprev (sub_lt_self (t i) (hδ i))]
  have hy_mem (i : Fin m) : y i ∈ Ioo a b :=
    ⟨(hδ_a i).trans_lt (hy_in_left i).1, (hy_lt i).trans (ht_mem i).2⟩
  let u : ℕ → ℝ := fun k ↦
    if hk : k / 2 < m then
      if k % 2 = 0 then y ⟨k / 2, hk⟩ else t ⟨k / 2, hk⟩
    else b
  have hu_mono : MonotoneOn u (Iic (2 * m - 1)) := by
    have hsucc : ∀ k, k + 1 ≤ 2 * m - 1 → u k ≤ u (k + 1) := fun k hk ↦ by
      dsimp [u]
      have hk1 : k / 2 < m := by omega
      have hk2 : (k + 1) / 2 < m := by omega
      rw [dite_eq_left hk1, dite_eq_left hk2]
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · have hk_eq : (k + 1) / 2 = k / 2 := by omega
        have hm1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [he, ↓reduceIte, hm1, hk_eq]
        exact (hy_lt ⟨k / 2, hk1⟩).le
      · have hk_eq : (k + 1) / 2 = k / 2 + 1 := by omega
        have hk0 : k % 2 ≠ 0 := by omega
        have hm0 : (k + 1) % 2 = 0 := by omega
        simp only [hk0, ↓reduceIte, hm0]
        have hlo := hlo_lt_y ⟨(k + 1) / 2, hk2⟩
        have hne0 : (⟨(k + 1) / 2, hk2⟩ : Fin m).val ≠ 0 := by dsimp; omega
        rw [dite_eq_right hne0] at hlo
        have heq_idx : (⟨(⟨(k + 1) / 2, hk2⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
            ⟨k / 2, hk1⟩ := by ext; simp; omega
        rw [heq_idx] at hlo
        exact hlo.le
    intro i hi j hj hij
    rw [mem_Iic] at hi hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (Nat.le_of_succ_le hj)).trans (hsucc j hj)
  have hu_mem : ∀ i ∈ Iic (2 * m - 1), u i ∈ Ioo a b := fun k hk ↦ by
    rw [mem_Iic] at hk
    dsimp [u]
    have hk1 : k / 2 < m := by omega
    rw [dite_eq_left hk1]
    split_ifs
    · exact hy_mem ⟨k / 2, hk1⟩
    · exact ht_mem ⟨k / 2, hk1⟩
  have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := g) hu_mono hu_mem
  let E : Finset ℕ := (Finset.range m).image (fun j ↦ 2 * j)
  have hE_sub : E ⊆ Finset.range (2 * m - 1) := fun k hk ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hj ⊢
    omega
  calc
    2 * (Sfin.card : ℝ≥0∞) = ∑ _ ∈ Finset.range m, (2 : ℝ≥0∞) := by
      simp [m, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ E, edist (g (u (k + 1))) (g (u k)) := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hj1 : (2 * j) / 2 < m := by omega
      have hj2 : (2 * j + 1) / 2 < m := by omega
      have hmod0 : (2 * j) % 2 = 0 := by omega
      have hmod1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have hidx0 : (⟨(2 * j) / 2, hj1⟩ : Fin m) = ⟨j, hjm⟩ := by ext; dsimp; omega
      have hidx1 : (⟨(2 * j + 1) / 2, hj2⟩ : Fin m) = ⟨j, hjm⟩ := by ext; dsimp; omega
      dsimp [u]
      rw [dite_eq_left hj1, dite_eq_left hj2, ite_eq_left hmod0, ite_eq_right hmod1, hidx0, hidx1]
      rw [hl ⟨j, hjm⟩ (y ⟨j, hjm⟩) (hy_in_left ⟨j, hjm⟩)]
      exact (binary_pm_one_edist_eq (hg_val (t ⟨j, hjm⟩) (ht_mem ⟨j, hjm⟩))
        (hL ⟨j, hjm⟩) (hLne ⟨j, hjm⟩).symm).symm
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1), edist (g (u (k + 1))) (g (u k)) :=
      Finset.sum_le_sum_of_subset hE_sub
    _ ≤ eVariationOn g (Ioo a b) := hsum

private lemma binary_rightContinuous_finite_jumps {a b : ℝ} {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b))
    (hg_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), g y = -1 ∨ g y = 1)
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x) :
    {t ∈ Ioo a b | ¬ ContinuousAt g t}.Finite := by
  have hg_val := binary_rightContinuous_mem_pm_one hg_ae hg_rc
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((eVariationOn g (Ioo a b)).toReal / 2)
  obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hvar_ge : (2 * ((N + 1 : ℕ) : ℝ≥0∞)) ≤ eVariationOn g (Ioo a b) := by
    simpa only [hFcard] using binary_rightContinuous_eVariationOn_ge_two_mul_card hbv hg_val hg_rc F
      (fun t ht ↦ (hFS ht).1) (fun t ht ↦ (hFS ht).2)
  have htoReal : (2 * ((N + 1 : ℕ) : ℝ)) ≤ (eVariationOn g (Ioo a b)).toReal := by
    have hle := ENNReal.toReal_mono hbv hvar_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hle
    exact hle
  push_cast at htoReal
  linarith

private lemma binary_rightContinuous_const_on_connected {a b : ℝ} {g : ℝ → ℝ}
    (hg_val : ∀ y ∈ Ioo a b, g y = -1 ∨ g y = 1)
    {J : Set ℝ} (hJc : IsPreconnected J) (hJ_sub : J ⊆ Ioo a b)
    (hJ_disj : Disjoint J {t ∈ Ioo a b | ¬ ContinuousAt g t}) :
    ∀ x ∈ J, ∀ y ∈ J, g x = g y := by
  have hJ_cont : ContinuousOn g J := fun z hz ↦ by
    have hca : ContinuousAt g z := by
      by_contra hnc
      exact Set.disjoint_left.mp hJ_disj hz ⟨hJ_sub hz, hnc⟩
    exact hca.continuousWithinAt
  have him_pre : IsPreconnected (g '' J) := hJc.image g hJ_cont
  have him_sub : g '' J ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hg_val z (hJ_sub hz) with h1 | h1 <;> rw [h1]
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  have hdisj_zero : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ lt_irrefl z (h1.trans h2)
  have hsplit := him_pre.subset_or_subset isOpen_Iio isOpen_Ioi hdisj_zero him_sub
  intro x hx y hy
  rcases hsplit with hlt | hgt
  · have hx1 : g x = -1 := (hg_val x (hJ_sub hx)).resolve_right fun h ↦ by
      have hm := hlt ⟨x, hx, rfl⟩; rw [h] at hm; norm_num at hm
    have hy1 : g y = -1 := (hg_val y (hJ_sub hy)).resolve_right fun h ↦ by
      have hm := hlt ⟨y, hy, rfl⟩; rw [h] at hm; norm_num at hm
    exact hx1.trans hy1.symm
  · have hx1 : g x = 1 := (hg_val x (hJ_sub hx)).resolve_left fun h ↦ by
      have hm := hgt ⟨x, hx, rfl⟩; rw [h] at hm; norm_num at hm
    have hy1 : g y = 1 := (hg_val y (hJ_sub hy)).resolve_left fun h ↦ by
      have hm := hgt ⟨y, hy, rfl⟩; rw [h] at hm; norm_num at hm
    exact hx1.trans hy1.symm

private lemma binary_rightContinuous_eVariationOn_eq {a b : ℝ} {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b))
    (hg_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), g y = -1 ∨ g y = 1)
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (Sfin : Finset ℝ) (hS : (Sfin : Set ℝ) = {t ∈ Ioo a b | ¬ ContinuousAt g t}) :
    eVariationOn g (Ioo a b) = 2 * (Sfin.card : ℝ≥0∞) := by
  classical
  have hg_val := binary_rightContinuous_mem_pm_one hg_ae hg_rc
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, ⟨p, hp_mono, hp_mem⟩⟩ ↦ ?_
    dsimp only
    let idx : ℝ → ℕ := fun x ↦ (Sfin.filter (· ≤ x)).card
    have hidx_mono : Monotone idx := fun x y hxy ↦
      Finset.card_le_card fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hxy⟩
    have hidx_le (x : ℝ) : idx x ≤ Sfin.card := Finset.card_filter_le _ _
    have hstep (i : ℕ) :
        edist (g (p (i + 1))) (g (p i)) ≤
          2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by
      have hle_p : p i ≤ p (i + 1) := hp_mono (Nat.le_succ i)
      rcases eq_or_ne (idx (p i)) (idx (p (i + 1))) with heq | hne
      · have hIoc_disj : Disjoint (Ioc (p i) (p (i + 1))) {t ∈ Ioo a b | ¬ ContinuousAt g t} := by
          rw [← hS, Set.disjoint_left]
          intro z hz hzs
          have hz_mem : z ∈ Sfin.filter (· ≤ p (i + 1)) :=
            Finset.mem_filter.mpr ⟨hzs, hz.2⟩
          have hz_not : z ∉ Sfin.filter (· ≤ p i) := by
            intro hm
            exact hz.1.not_ge (Finset.mem_filter.mp hm).2
          have hsub : Sfin.filter (· ≤ p i) ⊂ Sfin.filter (· ≤ p (i + 1)) :=
            Finset.ssubset_iff_of_subset (fun w hw ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
                (Finset.mem_filter.mp hw).2.trans hle_p⟩) |>.mpr ⟨z, hz_mem, hz_not⟩
          exact (Finset.card_lt_card hsub).ne heq
        rcases eq_or_lt_of_le hle_p with hpeq | hplt
        · rw [hpeq, edist_self]; exact zero_le
        · have hIoc_sub : Ioc (p i) (p (i + 1)) ⊆ Ioo a b := fun z hz ↦
            ⟨(hp_mem i).1.trans hz.1, hz.2.trans_lt (hp_mem (i + 1)).2⟩
          have hconst := binary_rightContinuous_const_on_connected hg_val
            isPreconnected_Ioc hIoc_sub hIoc_disj
          obtain ⟨δ, hδ_pos, _, hrc⟩ :=
            binary_rightContinuous_const_Ico hg_val hg_rc (hp_mem i)
          let w := min (p i + δ / 2) (p (i + 1))
          have hw_left : p i < w := lt_min (by linarith) hplt
          have hw_Ioc : w ∈ Ioc (p i) (p (i + 1)) := ⟨hw_left, min_le_right _ _⟩
          have hw_Ico : w ∈ Ico (p i) (p i + δ) :=
            ⟨hw_left.le, (min_le_left _ _).trans_lt (by linarith)⟩
          have hg_eq : g (p i) = g (p (i + 1)) :=
            (hrc w hw_Ico).symm.trans (hconst w hw_Ioc (p (i + 1)) ⟨hplt, le_rfl⟩)
          rw [hg_eq, edist_self]; exact zero_le
      · have hlt : idx (p i) < idx (p (i + 1)) :=
          lt_of_le_of_ne (hidx_mono hle_p) hne
        have hed : edist (g (p (i + 1))) (g (p i)) ≤ 2 := by
          rcases eq_or_ne (g (p (i + 1))) (g (p i)) with he | hne_g
          · rw [he, edist_self]; exact zero_le
          · rw [binary_pm_one_edist_eq (hg_val _ (hp_mem (i + 1)))
              (hg_val _ (hp_mem i)) hne_g]
        calc
          edist (g (p (i + 1))) (g (p i)) ≤ 2 := hed
          _ = 2 * ((1 : ℕ) : ℝ≥0∞) := by simp
          _ ≤ 2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by
            gcongr; omega
    calc
      ∑ i ∈ Finset.range n, edist (g (p (i + 1))) (g (p i))
          ≤ ∑ i ∈ Finset.range n, 2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = 2 * ∑ i ∈ Finset.range n, ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by
        rw [Finset.mul_sum]
      _ = 2 * ((∑ i ∈ Finset.range n, (idx (p (i + 1)) - idx (p i)) : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
      _ = 2 * ((idx (p n) - idx (p 0) : ℕ) : ℝ≥0∞) := by
        rw [sum_range_sub_of_monotone (fun i ↦ hidx_mono (hp_mono (Nat.le_succ i))) n]
      _ ≤ 2 * (Sfin.card : ℝ≥0∞) := by
        gcongr
        exact (Nat.sub_le _ _).trans (hidx_le _)
  · exact binary_rightContinuous_eVariationOn_ge_two_mul_card hbv hg_val hg_rc Sfin
      (fun t ht ↦ by have htm : t ∈ (Sfin : Set ℝ) := ht; rw [hS] at htm; exact htm.1)
      (fun t ht ↦ by have htm : t ∈ (Sfin : Set ℝ) := ht; rw [hS] at htm; exact htm.2)

end Helpers

/-! ### Predicates `IsBinaryValued` and `MemBinaryBV` -/

section Predicates

/-- Predicate asserting that `u : ℝ → ℝ` takes values in `{-1, 1}` almost everywhere on
`(a, b)`. Note that this predicate does not itself require measurability of `u` (measurability
enters via `MemBV` in `MemBinaryBV`). -/
def IsBinaryValued (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ioo a b), u x = -1 ∨ u x = 1

theorem isBinaryValued_def (a b : ℝ) (u : ℝ → ℝ) :
    IsBinaryValued a b u ↔ ∀ᵐ x ∂volume.restrict (Ioo a b), u x = -1 ∨ u x = 1 :=
  Iff.rfl

theorem isBinaryValued_iff (a b : ℝ) (u : ℝ → ℝ) :
    IsBinaryValued a b u ↔ ∀ᵐ x ∂volume.restrict (Ioo a b), u x = -1 ∨ u x = 1 :=
  Iff.rfl

/-- `IsBinaryValued` is invariant under almost-everywhere equality on `(a, b)`. -/
theorem IsBinaryValued.congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (hu : IsBinaryValued a b u) (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsBinaryValued a b v := by
  filter_upwards [hu, h] with x hxu hxv
  rwa [← hxv]

/-- Monotonicity of `IsBinaryValued` under interval inclusion `(c, d) ⊆ (a, b)`. -/
theorem IsBinaryValued.mono_Ioo {a b c d : ℝ} {u : ℝ → ℝ}
    (hu : IsBinaryValued a b u) (hac : a ≤ c) (hdb : d ≤ b) :
    IsBinaryValued c d u :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac hdb) hu

@[simp] theorem isBinaryValued_neg_iff (a b : ℝ) (u : ℝ → ℝ) :
    IsBinaryValued a b (-u) ↔ IsBinaryValued a b u := by
  simp only [isBinaryValued_def, Pi.neg_apply]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · rcases hx with hx1 | hx1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rcases hx with hx1 | hx1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

@[simp] theorem isBinaryValued_const_one (a b : ℝ) :
    IsBinaryValued a b (fun _ ↦ (1 : ℝ)) :=
  Eventually.of_forall fun _ ↦ Or.inr rfl

@[simp] theorem isBinaryValued_const_neg_one (a b : ℝ) :
    IsBinaryValued a b (fun _ ↦ (-1 : ℝ)) :=
  Eventually.of_forall fun _ ↦ Or.inl rfl

/-- Membership of `u : ℝ → ℝ` in `BV((a, b); {-1, 1})`: `u` has bounded distributional variation
on `(a, b)` (`TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`) and takes values in `{-1, 1}`
almost everywhere on `(a, b)`. -/
def MemBinaryBV (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧ IsBinaryValued a b u

theorem memBinaryBV_iff (a b : ℝ) (u : ℝ → ℝ) :
    MemBinaryBV a b u ↔ MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧ IsBinaryValued a b u :=
  Iff.rfl

/-- `MemBinaryBV` is invariant under almost-everywhere equality on `(a, b)`. -/
theorem MemBinaryBV.congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (hu : MemBinaryBV a b u) (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    MemBinaryBV a b v :=
  ⟨(memBV_congr_ae (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) h).mp hu.1, hu.2.congr_ae h⟩

/-- Monotonicity of `MemBinaryBV` under interval inclusion `(c, d) ⊆ (a, b)`. -/
theorem MemBinaryBV.mono_Ioo {a b c d : ℝ} {u : ℝ → ℝ}
    (hu : MemBinaryBV a b u) (hac : a ≤ c) (hdb : d ≤ b) :
    MemBinaryBV c d u :=
  ⟨hu.1.mono (U := ⟨Ioo c d, isOpen_Ioo⟩) (Ioo_subset_Ioo hac hdb), hu.2.mono_Ioo hac hdb⟩

@[simp] theorem memBinaryBV_neg_iff (a b : ℝ) (u : ℝ → ℝ) :
    MemBinaryBV a b (-u) ↔ MemBinaryBV a b u := by
  rw [memBinaryBV_iff, memBinaryBV_iff, memBV_neg_iff, isBinaryValued_neg_iff]

@[simp] theorem memBinaryBV_const_one (a b : ℝ) :
    MemBinaryBV a b (fun _ ↦ (1 : ℝ)) := by
  refine ⟨memBV_iff.mpr ⟨?_, ?_⟩, isBinaryValued_const_one a b⟩
  · have hmeas : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    exact integrableOn_const hmeas.ne
  · simp

@[simp] theorem memBinaryBV_const_neg_one (a b : ℝ) :
    MemBinaryBV a b (fun _ ↦ (-1 : ℝ)) := by
  simpa only [show (fun _ : ℝ ↦ (-1 : ℝ)) = -(fun _ ↦ (1 : ℝ)) from rfl, memBinaryBV_neg_iff] using
    memBinaryBV_const_one a b

/-- Any a.e. strongly measurable function of bounded pointwise variation on `(a, b)` taking values
in `{-1, 1}` almost everywhere belongs to `BV((a, b); {-1, 1})`. -/
theorem memBinaryBV_of_boundedVariationOn_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hbv : BoundedVariationOn u (Ioo a b)) (hu_bin : IsBinaryValued a b u)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    MemBinaryBV a b u := by
  refine ⟨memBV_Ioo_iff_eEssVariationOn.mpr ⟨?_, ?_⟩, hu_bin⟩
  · refine ⟨hu_meas, ?_⟩
    have hle1 : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖u x‖ₑ ≤ 1 := by
      filter_upwards [hu_bin] with x hx
      rcases hx with hx1 | hx1 <;> rw [hx1] <;> simp
    have hfin : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    exact ((lintegral_mono_ae hle1).trans_eq (by simp)).trans_lt hfin
  · exact (eEssVariationOn_le_eVariationOn u (Ioo a b)).trans_lt (lt_top_iff_ne_top.mpr hbv)

/-- Any measurable limit almost everywhere on `(a, b)` of a sequence in `BV((a, b); {-1, 1})`
with uniformly bounded total variation remains in `BV((a, b); {-1, 1})`. -/
theorem memBinaryBV_of_tendsto_ae {a b : ℝ} {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ n, MemBinaryBV a b (u n))
    (hvar : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ (u n) ≤ C)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (htend : ∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    MemBinaryBV a b v := by
  obtain ⟨C, hC_lt, hC_le⟩ := hvar
  have hv_bin : IsBinaryValued a b v := by
    have hall : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ n, u n x = -1 ∨ u n x = 1 :=
      ae_all_iff.mpr fun n ↦ (hu n).2
    filter_upwards [htend, hall] with x htx hux
    by_contra! hnot
    set r0 : ℝ := min |(-1 : ℝ) - v x| |1 - v x|
    have hr0 : 0 < r0 :=
      lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1.symm))
        (abs_pos.mpr (sub_ne_zero.mpr hnot.2.symm))
    obtain ⟨n, hn⟩ := (htx.eventually (Metric.ball_mem_nhds (v x) hr0)).exists
    rw [Real.dist_eq] at hn
    rcases hux n with h1 | h1
    · rw [h1] at hn; linarith [hn, min_le_left |(-1 : ℝ) - v x| |1 - v x|]
    · rw [h1] at hn; linarith [hn, min_le_right |(-1 : ℝ) - v x| |1 - v x|]
  have hfin_Ioo : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hv_int : IntegrableOn v (Ioo a b) volume := by
    refine ⟨hv_meas, ?_⟩
    have hle1 : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖v x‖ₑ ≤ 1 := by
      filter_upwards [hv_bin] with x hx
      rcases hx with hx1 | hx1 <;> rw [hx1] <;> simp
    exact ((lintegral_mono_ae hle1).trans_eq (by simp)).trans_lt hfin_Ioo
  have hL1_loc : ∀ K, IsCompact K → K ⊆ Ioo a b →
      Tendsto (fun n ↦ ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0) := fun K _ hK ↦ by
    have hconv :
        Tendsto (fun n ↦ ∫⁻ x in Ioo a b, ‖u n x - v x‖ₑ) atTop (𝓝 0) := by
      have hdom : ∀ n, ∀ᵐ x ∂volume.restrict (Ioo a b), ‖u n x - v x‖ₑ ≤ (2 : ℝ≥0∞) := by
        intro n
        filter_upwards [(hu n).2, hv_bin] with x h1 h2
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1 <;> rw [ha1, hb1] <;> norm_num
      let hm : ∀ n, AEStronglyMeasurable (fun x ↦ u n x - v x) (volume.restrict (Ioo a b)) :=
        fun n ↦ (hu n).1.integrableOn.aestronglyMeasurable.sub hv_meas
      let F : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ‖(hm n).mk (fun x ↦ u n x - v x) x‖ₑ
      have hF_meas : ∀ n, Measurable (F n) := fun n ↦ (hm n).stronglyMeasurable_mk.measurable.eNorm
      have hF_eq : ∀ n, (∫⁻ x in Ioo a b, ‖u n x - v x‖ₑ) = ∫⁻ x in Ioo a b, F n x := fun n ↦
        lintegral_congr_ae ((hm n).ae_eq_mk.mono fun x hx ↦ by
          dsimp only at hx; dsimp only [F]; rw [hx])
      have hdom' : ∀ n, ∀ᵐ x ∂volume.restrict (Ioo a b), F n x ≤ (2 : ℝ≥0∞) := fun n ↦ by
        filter_upwards [(hm n).ae_eq_mk, hdom n] with x hmk hx
        dsimp only [F]; rwa [← hmk]
      have hconst_int : ∫⁻ _ in Ioo a b, (2 : ℝ≥0∞) ≠ ⊤ := by
        simp only [lintegral_const, Measure.restrict_apply_univ]
        exact (ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hfin_Ioo).ne
      have hzero_eq : (∫⁻ _ in Ioo a b, (0 : ℝ≥0∞)) = 0 := lintegral_zero
      simp_rw [hF_eq]
      rw [← hzero_eq]
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (2 : ℝ≥0∞))
        hF_meas hdom' hconst_int ?_
      have hmk_all : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ n,
          (hm n).mk (fun x ↦ u n x - v x) x = u n x - v x :=
        ae_all_iff.mpr fun n ↦ (hm n).ae_eq_mk.symm
      filter_upwards [htend, hmk_all] with x htx hmk
      have hsub : Tendsto (fun n ↦ ENNReal.ofReal |u n x - v x|) atTop (𝓝 0) := by
        simpa [sub_self, ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal ((htx.sub (tendsto_const_nhds (x := v x))).abs)
      exact hsub.congr fun n ↦ by dsimp only [F]; rw [hmk n, ← Real.eNorm_eq_ofReal_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact lintegral_mono_set hK
  have htv_le :
      totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ v ≤ C :=
    (totalVariationOn_le_liminf
      (Eventually.of_forall fun n ↦ (hu n).1.integrableOn.locallyIntegrableOn)
      hv_int.locallyIntegrableOn hL1_loc).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hC_le).frequently)
  exact ⟨memBV_iff.mpr ⟨hv_int, htv_le.trans_lt hC_lt⟩, hv_bin⟩

end Predicates

/-! ### Canonical right-continuous step representative and jump set -/

section Structure

private lemma exists_binaryStepRep_spec {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x) ∧
      eVariationOn g (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
  exists_ae_eq_rightContinuous_eVariationOn_Ioo hab
    hu.1.integrableOn.locallyIntegrableOn hu.1.totalVariationOn_lt_top

/-- Canonical right-continuous optimal step representative of `u ∈ BV((a, b); {-1, 1})` on
`(a, b)`. When `b ≤ a` or `u ∉ BV((a, b); {-1, 1})`, it defaults to `0`. -/
def binaryStepRep (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : a < b ∧ MemBinaryBV a b u then
    (exists_binaryStepRep_spec h.1 h.2).choose t
  else 0

/-- Outside the intended regime `a < b` and `MemBinaryBV a b u`, `binaryStepRep a b u` vanishes
identically. -/
theorem binaryStepRep_eq_zero_of_not {a b : ℝ} {u : ℝ → ℝ}
    (h : ¬ (a < b ∧ MemBinaryBV a b u)) (t : ℝ) :
    binaryStepRep a b u t = 0 := by
  classical
  rw [binaryStepRep, dite_eq_right]
  intro h'; exact absurd h' h

/-- Almost-everywhere agreement of `binaryStepRep a b u` with `u` on `(a, b)`. -/
theorem binaryStepRep_ae_eq_self {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : MemBinaryBV a b u) :
    binaryStepRep a b u =ᵐ[volume.restrict (Ioo a b)] u := by
  classical
  have heq : binaryStepRep a b u = (exists_binaryStepRep_spec hab hu).choose := by
    ext t; simp [binaryStepRep, hab, hu]
  rw [heq]
  exact (exists_binaryStepRep_spec hab hu).choose_spec.1

/-- Right-continuity of `binaryStepRep a b u` at every point of `(a, b)`. -/
theorem binaryStepRep_rightContinuous {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) :
    ∀ x ∈ Ioo a b, ContinuousWithinAt (binaryStepRep a b u) (Ici x) x := by
  classical
  have heq : binaryStepRep a b u = (exists_binaryStepRep_spec hab hu).choose := by
    ext t; simp [binaryStepRep, hab, hu]
  rw [heq]
  exact (exists_binaryStepRep_spec hab hu).choose_spec.2.1

/-- Equality between the pointwise Jordan variation of `binaryStepRep a b u` and the distributional
total variation of `u` on `(a, b)`. -/
theorem binaryStepRep_eVariationOn_eq {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) :
    eVariationOn (binaryStepRep a b u) (Ioo a b) =
      totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
  classical
  have heq : binaryStepRep a b u = (exists_binaryStepRep_spec hab hu).choose := by
    ext t; simp [binaryStepRep, hab, hu]
  rw [heq]
  exact (exists_binaryStepRep_spec hab hu).choose_spec.2.2

/-- Combined specification of `binaryStepRep a b u` on `(a, b)` for `a < b` and
`u ∈ BV((a, b); {-1, 1})`. -/
theorem binaryStepRep_spec {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : MemBinaryBV a b u) :
    binaryStepRep a b u =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt (binaryStepRep a b u) (Ici x) x) ∧
      eVariationOn (binaryStepRep a b u) (Ioo a b) =
        totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u :=
  ⟨binaryStepRep_ae_eq_self hab hu, binaryStepRep_rightContinuous hab hu,
    binaryStepRep_eVariationOn_eq hab hu⟩

/-- Every point of `(a, b)` takes value `-1` or `1` under `binaryStepRep a b u`. -/
theorem binaryStepRep_mem_pm_one {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : MemBinaryBV a b u)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    binaryStepRep a b u t = -1 ∨ binaryStepRep a b u t = 1 :=
  binary_rightContinuous_mem_pm_one
    (hu.2.congr_ae (binaryStepRep_ae_eq_self hab hu).symm)
    (binaryStepRep_rightContinuous hab hu) t ht

/-- Almost-everywhere congruence of `binaryStepRep a b` on `(a, b)`. -/
theorem binaryStepRep_eqOn_congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    EqOn (binaryStepRep a b u) (binaryStepRep a b v) (Ioo a b) := by
  intro t ht
  have hab : a < b := ht.1.trans ht.2
  by_cases hu : MemBinaryBV a b u
  · have hv : MemBinaryBV a b v := hu.congr_ae h
    refine binary_rightContinuous_eq_of_ae_eq
      (hu.2.congr_ae (binaryStepRep_ae_eq_self hab hu).symm)
      (hv.2.congr_ae (binaryStepRep_ae_eq_self hab hv).symm)
      (binaryStepRep_rightContinuous hab hu)
      (binaryStepRep_rightContinuous hab hv) ?_ t ht
    exact (binaryStepRep_ae_eq_self hab hu).trans (h.trans (binaryStepRep_ae_eq_self hab hv).symm)
  · have hv : ¬ MemBinaryBV a b v := fun hv' ↦ hu (hv'.congr_ae h.symm)
    rw [binaryStepRep_eq_zero_of_not (fun h' ↦ hu h'.2),
      binaryStepRep_eq_zero_of_not (fun h' ↦ hv h'.2)]

/-- Any function agreeing almost everywhere with `u` on `(a, b)` that is right-continuous on
`(a, b)` agrees pointwise on `(a, b)` with `binaryStepRep a b u`. -/
theorem eqOn_binaryStepRep_of_rightContinuous {a b : ℝ} {u g : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u)
    (hg_ae : g =ᵐ[volume.restrict (Ioo a b)] u)
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x) :
    EqOn g (binaryStepRep a b u) (Ioo a b) :=
  binary_rightContinuous_eq_of_ae_eq
    (hu.2.congr_ae hg_ae.symm)
    (hu.2.congr_ae (binaryStepRep_ae_eq_self hab hu).symm)
    hg_rc (binaryStepRep_rightContinuous hab hu)
    (hg_ae.trans (binaryStepRep_ae_eq_self hab hu).symm)

private lemma binaryStepRep_neg_eqOn {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : MemBinaryBV a b u) :
    EqOn (binaryStepRep a b (-u)) (-binaryStepRep a b u) (Ioo a b) := by
  have hneg : MemBinaryBV a b (-u) := (memBinaryBV_neg_iff a b u).mpr hu
  have hrc : ∀ x ∈ Ioo a b, ContinuousWithinAt (-binaryStepRep a b u) (Ici x) x :=
    fun x hx ↦ (binaryStepRep_rightContinuous hab hu x hx).neg
  exact (eqOn_binaryStepRep_of_rightContinuous hab hneg
    ((binaryStepRep_ae_eq_self hab hu).neg) hrc).symm

private lemma binaryStepRep_discontinuity_finite {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) :
    {t ∈ Ioo a b | ¬ ContinuousAt (binaryStepRep a b u) t}.Finite := by
  have hbv : BoundedVariationOn (binaryStepRep a b u) (Ioo a b) := by
    rw [BoundedVariationOn, binaryStepRep_eVariationOn_eq hab hu]
    exact hu.1.totalVariationOn_lt_top.ne
  exact binary_rightContinuous_finite_jumps hbv
    (hu.2.congr_ae (binaryStepRep_ae_eq_self hab hu).symm)
    (binaryStepRep_rightContinuous hab hu)

/-- The canonical finite jump-point set `S(u) ⊆ (a, b)` of `u ∈ BV((a, b); {-1, 1})`, defined as
the discontinuity locus of `binaryStepRep a b u` in `(a, b)` (and `∅` when `b ≤ a` or
`u ∉ BV((a, b); {-1, 1})`). -/
def binaryJumpSet (a b : ℝ) (u : ℝ → ℝ) : Finset ℝ := by
  classical
  exact if h : a < b ∧ MemBinaryBV a b u then
    (binaryStepRep_discontinuity_finite h.1 h.2).toFinset
  else ∅

/-- Outside the intended regime `a < b` and `MemBinaryBV a b u`, `binaryJumpSet a b u` is empty. -/
theorem binaryJumpSet_eq_empty_of_not {a b : ℝ} {u : ℝ → ℝ}
    (h : ¬ (a < b ∧ MemBinaryBV a b u)) :
    binaryJumpSet a b u = ∅ := by
  classical
  rw [binaryJumpSet, dite_eq_right]
  intro h'; exact absurd h' h

/-- Membership characterization for `binaryJumpSet a b u` when `a < b` and
`u ∈ BV((a, b); {-1, 1})`. -/
theorem mem_binaryJumpSet_iff {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : MemBinaryBV a b u)
    {t : ℝ} :
    t ∈ binaryJumpSet a b u ↔ t ∈ Ioo a b ∧ ¬ ContinuousAt (binaryStepRep a b u) t := by
  classical
  simp [binaryJumpSet, hab, hu]

/-- Every element of `binaryJumpSet a b u` lies in `(a, b)`. -/
theorem binaryJumpSet_subset_Ioo (a b : ℝ) (u : ℝ → ℝ) :
    (binaryJumpSet a b u : Set ℝ) ⊆ Ioo a b := by
  intro t ht
  by_cases h : a < b ∧ MemBinaryBV a b u
  · exact ((mem_binaryJumpSet_iff h.1 h.2).mp ht).1
  · rw [binaryJumpSet_eq_empty_of_not h] at ht
    simp at ht

/-- Almost-everywhere congruence of `binaryJumpSet` on `(a, b)`. -/
theorem binaryJumpSet_congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    binaryJumpSet a b u = binaryJumpSet a b v := by
  classical
  rcases le_or_gt b a with hba | hab
  · simp [binaryJumpSet_eq_empty_of_not, hba]
  · by_cases hu : MemBinaryBV a b u
    · have hv : MemBinaryBV a b v := hu.congr_ae h
      ext t
      rw [mem_binaryJumpSet_iff hab hu, mem_binaryJumpSet_iff hab hv]
      refine and_congr_right fun ht ↦ ?_
      have hev : binaryStepRep a b u =ᶠ[𝓝 t] binaryStepRep a b v := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
        exact binaryStepRep_eqOn_congr_ae h hy
      rw [continuousAt_congr hev]
    · have hv : ¬ MemBinaryBV a b v := fun hv' ↦ hu (hv'.congr_ae h.symm)
      rw [binaryJumpSet_eq_empty_of_not (fun h' ↦ hu h'.2),
        binaryJumpSet_eq_empty_of_not (fun h' ↦ hv h'.2)]

@[simp] theorem binaryJumpSet_neg (a b : ℝ) (u : ℝ → ℝ) :
    binaryJumpSet a b (-u) = binaryJumpSet a b u := by
  classical
  rcases le_or_gt b a with hba | hab
  · simp [binaryJumpSet_eq_empty_of_not, hba]
  · by_cases hu : MemBinaryBV a b u
    · have hneg : MemBinaryBV a b (-u) := (memBinaryBV_neg_iff a b u).mpr hu
      ext t
      rw [mem_binaryJumpSet_iff hab hneg, mem_binaryJumpSet_iff hab hu]
      refine and_congr_right fun ht ↦ ?_
      have hev : binaryStepRep a b (-u) =ᶠ[𝓝 t] -binaryStepRep a b u := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
        exact binaryStepRep_neg_eqOn hab hu hy
      rw [continuousAt_congr hev, continuousAt_neg_iff]
    · have hneg : ¬ MemBinaryBV a b (-u) := fun h ↦ hu ((memBinaryBV_neg_iff a b u).mp h)
      rw [binaryJumpSet_eq_empty_of_not (fun h' ↦ hneg h'.2),
        binaryJumpSet_eq_empty_of_not (fun h' ↦ hu h'.2)]

@[simp] theorem binaryJumpSet_const_one (a b : ℝ) :
    binaryJumpSet a b (fun _ ↦ (1 : ℝ)) = ∅ := by
  classical
  rcases le_or_gt b a with hba | hab
  · simp [binaryJumpSet_eq_empty_of_not, hba]
  · have hu : MemBinaryBV a b (fun _ ↦ (1 : ℝ)) := memBinaryBV_const_one a b
    have hrep : EqOn (fun _ : ℝ ↦ (1 : ℝ)) (binaryStepRep a b (fun _ ↦ (1 : ℝ))) (Ioo a b) :=
      eqOn_binaryStepRep_of_rightContinuous hab hu EventuallyEq.rfl
        fun _ _ ↦ continuousWithinAt_const
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    rw [mem_binaryJumpSet_iff hab hu] at ht
    have hev : binaryStepRep a b (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht.1] with y hy
      exact (hrep hy).symm
    exact ht.2 ((continuousAt_congr hev).mpr continuousAt_const)

@[simp] theorem binaryJumpSet_const_neg_one (a b : ℝ) :
    binaryJumpSet a b (fun _ ↦ (-1 : ℝ)) = ∅ := by
  simpa only [show (fun _ : ℝ ↦ (-1 : ℝ)) = -(fun _ ↦ (1 : ℝ)) from rfl] using
    (binaryJumpSet_neg a b (fun _ ↦ (1 : ℝ))).trans (binaryJumpSet_const_one a b)

/-- **Exact jump-counting identity for `BV((a, b); {-1, 1})`**: the distributional total variation
of `u ∈ BV((a, b); {-1, 1})` equals `2 * #(binaryJumpSet a b u)`. -/
theorem totalVariationOn_Ioo_eq_two_mul_card_binaryJumpSet {a b : ℝ} {u : ℝ → ℝ}
    (hu : MemBinaryBV a b u) :
    totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u = 2 * ((binaryJumpSet a b u).card : ℝ≥0∞) := by
  rcases le_or_gt b a with hba | hab
  · have hae : u =ᵐ[volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)] 0 := by
      change u =ᵐ[volume.restrict (Ioo a b)] 0
      simp [EventuallyEq, Ioo_eq_empty_of_le hba]
    rw [totalVariationOn_congr_ae hae, totalVariationOn_zero,
      binaryJumpSet_eq_empty_of_not (fun h ↦ (not_lt_of_ge hba) h.1)]
    simp
  · have hbv : BoundedVariationOn (binaryStepRep a b u) (Ioo a b) := by
      rw [BoundedVariationOn, binaryStepRep_eVariationOn_eq hab hu]
      exact hu.1.totalVariationOn_lt_top.ne
    have hcoe : ((binaryJumpSet a b u : Finset ℝ) : Set ℝ) =
        {t ∈ Ioo a b | ¬ ContinuousAt (binaryStepRep a b u) t} := by
      ext t
      rw [Finset.mem_coe, mem_binaryJumpSet_iff hab hu]
      rfl
    rw [← binaryStepRep_eVariationOn_eq hab hu]
    exact binary_rightContinuous_eVariationOn_eq hbv
      (hu.2.congr_ae (binaryStepRep_ae_eq_self hab hu).symm)
      (binaryStepRep_rightContinuous hab hu) (binaryJumpSet a b u) hcoe

/-- Restriction of the jump set to a subinterval `(c, d) ⊆ (a, b)`. -/
theorem binaryJumpSet_mono_Ioo {a b c d : ℝ} {u : ℝ → ℝ}
    (hu : MemBinaryBV a b u) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    binaryJumpSet c d u = (binaryJumpSet a b u).filter (· ∈ Ioo c d) := by
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  have hcd_mem : MemBinaryBV c d u := hu.mono_Ioo hac hdb
  have hrep : EqOn (binaryStepRep a b u) (binaryStepRep c d u) (Ioo c d) :=
    eqOn_binaryStepRep_of_rightContinuous hcd hcd_mem
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac hdb)
        (binaryStepRep_ae_eq_self hab hu))
      fun x hx ↦ binaryStepRep_rightContinuous hab hu x (Ioo_subset_Ioo hac hdb hx)
  ext t
  rw [Finset.mem_filter, mem_binaryJumpSet_iff hcd hcd_mem, mem_binaryJumpSet_iff hab hu]
  refine ⟨fun ⟨ht_cd, hnc⟩ ↦ ⟨⟨Ioo_subset_Ioo hac hdb ht_cd, fun hc ↦ hnc ?_⟩, ht_cd⟩,
    fun ⟨⟨_, hnc⟩, ht_cd⟩ ↦ ⟨ht_cd, fun hc ↦ hnc ?_⟩⟩
  · have hev : binaryStepRep c d u =ᶠ[𝓝 t] binaryStepRep a b u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_cd] with y hy
      exact (hrep hy).symm
    exact (continuousAt_congr hev).mpr hc
  · have hev : binaryStepRep a b u =ᶠ[𝓝 t] binaryStepRep c d u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_cd] with y hy
      exact hrep hy
    exact (continuousAt_congr hev).mpr hc

/-- On any connected subset `J ⊆ (a, b)` disjoint from `binaryJumpSet a b u`, the canonical
step representative `binaryStepRep a b u` takes a constant value in `{-1, 1}`. -/
theorem binaryStepRep_eqOn_constant_of_disjoint {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) {J : Set ℝ}
    (hJc : IsPreconnected J) (hJne : J.Nonempty) (hJ_sub : J ⊆ Ioo a b)
    (hJ_disj : Disjoint J (binaryJumpSet a b u : Set ℝ)) :
    ∃ v : ℝ, (v = -1 ∨ v = 1) ∧ ∀ t ∈ J, binaryStepRep a b u t = v := by
  have hS_eq : (binaryJumpSet a b u : Set ℝ) =
      {t ∈ Ioo a b | ¬ ContinuousAt (binaryStepRep a b u) t} := by
    ext t; rw [Finset.mem_coe, mem_binaryJumpSet_iff hab hu]; rfl
  obtain ⟨t₀, ht₀⟩ := hJne
  refine ⟨binaryStepRep a b u t₀, binaryStepRep_mem_pm_one hab hu (hJ_sub ht₀), fun t ht ↦ ?_⟩
  exact binary_rightContinuous_const_on_connected
    (fun y hy ↦ binaryStepRep_mem_pm_one hab hu hy) hJc hJ_sub (hS_eq ▸ hJ_disj) t ht t₀ ht₀

/-- **Right-closed interval constancy**: if `c < d` with `(c, d) ⊆ (a, b)`, `c ∈ (a, b)`, and
`(c, d)` is disjoint from `binaryJumpSet a b u`, then `binaryStepRep a b u` is constant on the
half-open interval `[c, d)` (taking a single value in `{-1, 1}`). -/
theorem binaryStepRep_eqOn_Ico_constant_of_disjoint {a b c d : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) (hc : a < c) (hcd : c < d) (hd : d ≤ b)
    (hdisj : Disjoint (Ioo c d) (binaryJumpSet a b u : Set ℝ)) :
    ∃ v : ℝ, (v = -1 ∨ v = 1) ∧ ∀ t ∈ Ico c d, binaryStepRep a b u t = v := by
  obtain ⟨v, hv, hIoo⟩ := binaryStepRep_eqOn_constant_of_disjoint hab hu isPreconnected_Ioo
    ⟨(c + d) / 2, by linarith, by linarith⟩ (Ioo_subset_Ioo hc.le hd) hdisj
  have hc_mem : c ∈ Ioo a b := ⟨hc, hcd.trans_le hd⟩
  obtain ⟨δ, hδ_pos, _, hrc⟩ := binary_rightContinuous_const_Ico
    (fun y hy ↦ binaryStepRep_mem_pm_one hab hu hy)
    (binaryStepRep_rightContinuous hab hu) hc_mem
  let w := c + min (δ / 2) ((d - c) / 2)
  have hw_Ioo : w ∈ Ioo c d := by
    dsimp [w]
    exact ⟨by linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hcd))],
      by linarith [min_le_right (δ / 2) ((d - c) / 2)]⟩
  have hw_Ico : w ∈ Ico c (c + δ) := by
    dsimp [w]
    exact ⟨by linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hcd))],
      by linarith [min_le_left (δ / 2) ((d - c) / 2), hδ_pos]⟩
  have hc_eq : binaryStepRep a b u c = v := (hrc w hw_Ico).symm.trans (hIoo w hw_Ioo)
  refine ⟨v, hv, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hct
  · exact hc_eq
  · exact hIoo t ⟨hct, ht.2⟩

/-- **Local jump-point structure**: for any isolated jump point `t₀ ∈ binaryJumpSet a b u` in an
interval `(t₀ - ρ, t₀ + ρ) ⊆ (a, b)` meeting `binaryJumpSet a b u` only at `t₀`, `binaryStepRep`
(and hence `u` a.e.) takes opposite constant values `s` and `-s` on `(t₀ - ρ, t₀)` and
`[t₀, t₀ + ρ)` respectively, with `s ∈ {-1, 1}`. -/
theorem exists_binaryStepRep_jump_local {a b t₀ ρ : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u)
    (ht₀ : t₀ ∈ binaryJumpSet a b u) (hρ : 0 < ρ) (ha : a ≤ t₀ - ρ) (hb : t₀ + ρ ≤ b)
    (hiso : ∀ t ∈ binaryJumpSet a b u, t ∈ Ioo (t₀ - ρ) (t₀ + ρ) → t = t₀) :
    ∃ s : ℝ, (s = -1 ∨ s = 1) ∧
      (∀ t ∈ Ioo (t₀ - ρ) t₀, binaryStepRep a b u t = s) ∧
      (∀ t ∈ Ico t₀ (t₀ + ρ), binaryStepRep a b u t = -s) := by
  have hleft_disj : Disjoint (Ioo (t₀ - ρ) t₀) (binaryJumpSet a b u : Set ℝ) :=
    Set.disjoint_left.mpr fun t ht hts ↦
      ht.2.ne (hiso t hts ⟨ht.1, ht.2.trans (lt_add_of_pos_right t₀ hρ)⟩)
  have hright_disj : Disjoint (Ioo t₀ (t₀ + ρ)) (binaryJumpSet a b u : Set ℝ) :=
    Set.disjoint_left.mpr fun t ht hts ↦
      ht.1.ne' (hiso t hts ⟨(sub_lt_self t₀ hρ).trans ht.1, ht.2⟩)
  obtain ⟨s, hs, hs_left⟩ := binaryStepRep_eqOn_constant_of_disjoint hab hu isPreconnected_Ioo
    ⟨t₀ - ρ / 2, by linarith, by linarith⟩
    (Ioo_subset_Ioo ha (by linarith)) hleft_disj
  obtain ⟨r, hr, hr_right⟩ := binaryStepRep_eqOn_Ico_constant_of_disjoint hab hu
    (ha.trans_lt (sub_lt_self t₀ hρ)) (lt_add_of_pos_right t₀ hρ) hb hright_disj
  have hne : s ≠ r := by
    intro hsr
    have hnc : ¬ ContinuousAt (binaryStepRep a b u) t₀ :=
      ((mem_binaryJumpSet_iff hab hu).mp ht₀).2
    apply hnc
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ρ, hρ, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at ht
    have hgt : binaryStepRep a b u t = binaryStepRep a b u t₀ := by
      rcases lt_or_ge t t₀ with htt₀ | ht₀t
      · rw [hs_left t ⟨by linarith, htt₀⟩, hr_right t₀ ⟨le_rfl, lt_add_of_pos_right t₀ hρ⟩, hsr]
      · rw [hr_right t ⟨ht₀t, by linarith⟩, hr_right t₀ ⟨le_rfl, lt_add_of_pos_right t₀ hρ⟩]
    simpa [hgt] using hε
  have hr_eq : r = -s := by
    rcases hs with rfl | rfl <;> rcases hr with rfl | rfl
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  refine ⟨s, hs, hs_left, fun t ht ↦ ?_⟩
  rw [hr_right t ht, hr_eq]

/-- **Open-interval a.e. constancy**: if `a ≤ c < d ≤ b` and `(c, d)` is disjoint from
`binaryJumpSet a b u`, then `u` equals a single constant `v ∈ {-1, 1}` almost everywhere on
`(c, d)`. -/
theorem ae_eq_const_of_disjoint_binaryJumpSet {a b c d : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemBinaryBV a b u) (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b)
    (hdisj : Disjoint (Ioo c d) (binaryJumpSet a b u : Set ℝ)) :
    ∃ v : ℝ, (v = -1 ∨ v = 1) ∧ u =ᵐ[volume.restrict (Ioo c d)] fun _ ↦ v := by
  obtain ⟨v, hv, hconst⟩ := binaryStepRep_eqOn_constant_of_disjoint hab hu isPreconnected_Ioo
    ⟨(c + d) / 2, by linarith, by linarith⟩ (Ioo_subset_Ioo hc hd) hdisj
  refine ⟨v, hv, ?_⟩
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hc hd)
    (binaryStepRep_ae_eq_self hab hu)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t htu ht
  exact htu.symm.trans (hconst t ht)

end Structure

/-! ### Non-vacuity and step-function witnesses -/

section Witnesses

private lemma isBoundedVariationOn_step {a b x₀ l r : ℝ} :
    BoundedVariationOn (fun t : ℝ ↦ if t < x₀ then l else r) (Ioo a b) := by
  rw [BoundedVariationOn]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |r - l|)) ?_
  rw [eVariationOn]
  refine iSup_le fun ⟨n, ⟨p, hp_mono, _⟩⟩ ↦ ?_
  dsimp only
  let idx : ℝ → ℕ := fun t ↦ if t < x₀ then 0 else 1
  have hidx_mono : Monotone idx := fun x y hxy ↦ by
    dsimp [idx]
    split_ifs <;> first | omega | linarith
  have hstep (i : ℕ) :
      edist (if p (i + 1) < x₀ then l else r) (if p i < x₀ then l else r) ≤
        ENNReal.ofReal |r - l| * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by
    have hp : p i ≤ p (i + 1) := hp_mono (Nat.le_succ i)
    dsimp [idx]
    split_ifs with h1 h2
    · rw [edist_self]; exact zero_le
    · exact absurd (hp.trans_lt h1) h2
    · rw [edist_dist, Real.dist_eq, Nat.cast_one, mul_one]
    · rw [edist_self]; exact zero_le
  calc
    ∑ i ∈ Finset.range n,
        edist (if p (i + 1) < x₀ then l else r) (if p i < x₀ then l else r)
        ≤ ∑ i ∈ Finset.range n,
            ENNReal.ofReal |r - l| * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ENNReal.ofReal |r - l| *
          ((∑ i ∈ Finset.range n, (idx (p (i + 1)) - idx (p i)) : ℕ) : ℝ≥0∞) := by
      rw [← Finset.mul_sum, Nat.cast_sum]
    _ = ENNReal.ofReal |r - l| * ((idx (p n) - idx (p 0) : ℕ) : ℝ≥0∞) := by
      rw [sum_range_sub_of_monotone (fun i ↦ hidx_mono (hp_mono (Nat.le_succ i))) n]
    _ ≤ ENNReal.ofReal |r - l| := by
      have hle1 : idx (p n) - idx (p 0) ≤ 1 := by
        dsimp [idx]; split_ifs <;> omega
      calc
        ENNReal.ofReal |r - l| * ((idx (p n) - idx (p 0) : ℕ) : ℝ≥0∞)
            ≤ ENNReal.ofReal |r - l| * ((1 : ℕ) : ℝ≥0∞) := by gcongr
        _ = ENNReal.ofReal |r - l| := by simp

/-- A single-step jump function `t ↦ if t < x₀ then -1 else 1` belongs to `BV((a, b); {-1, 1})`
for any `a, b, x₀ : ℝ`. -/
theorem memBinaryBV_singleStep (a b x₀ : ℝ) :
    MemBinaryBV a b (fun t : ℝ ↦ if t < x₀ then -1 else 1) := by
  refine memBinaryBV_of_boundedVariationOn_Ioo isBoundedVariationOn_step
    (Eventually.of_forall fun t ↦ by dsimp only; split_ifs <;> simp) ?_
  exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable

/-- For `x₀ ∈ (a, b)`, the single-step function `t ↦ if t < x₀ then -1 else 1` has jump set
`{x₀}`, cardinality `1`, and distributional total variation `2`. -/
theorem binaryJumpSet_singleStep {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    binaryJumpSet a b (fun t : ℝ ↦ if t < x₀ then -1 else 1) = {x₀} := by
  let u : ℝ → ℝ := fun t ↦ if t < x₀ then -1 else 1
  have hab : a < b := hx₀.1.trans hx₀.2
  have hu : MemBinaryBV a b u := memBinaryBV_singleStep a b x₀
  have hrc : ∀ x ∈ Ioo a b, ContinuousWithinAt u (Ici x) x := fun x _ ↦ by
    rcases lt_or_ge x x₀ with hxx₀ | hx₀x
    · have hev : u =ᶠ[𝓝[Ici x] x] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxx₀)] with y hy
        simp [u, mem_Iio.mp hy]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [u, hxx₀])
    · have hev : u =ᶠ[𝓝[Ici x] x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [u, not_lt.mpr (hx₀x.trans hy)]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [u, not_lt.mpr hx₀x])
  have hrep : EqOn u (binaryStepRep a b u) (Ioo a b) :=
    eqOn_binaryStepRep_of_rightContinuous hab hu EventuallyEq.rfl hrc
  ext t
  rw [Finset.mem_singleton, mem_binaryJumpSet_iff hab hu]
  constructor
  · rintro ⟨ht, hnc⟩
    by_contra hne
    have hev : binaryStepRep a b u =ᶠ[𝓝 t] fun _ ↦ u t := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · filter_upwards [isOpen_Ioo.mem_nhds ht, Iio_mem_nhds hlt] with y hyI hyx₀
        rw [← hrep hyI]
        simp [u, hlt, mem_Iio.mp hyx₀]
      · filter_upwards [isOpen_Ioo.mem_nhds ht, Ioi_mem_nhds hgt] with y hyI hyx₀
        rw [← hrep hyI]
        simp [u, not_lt.mpr hgt.le, not_lt.mpr (mem_Ioi.mp hyx₀).le]
    exact hnc ((continuousAt_congr hev).mpr continuousAt_const)
  · intro ht_eq
    subst t
    refine ⟨hx₀, fun hc ↦ ?_⟩
    have hnhds := hc.eventually (Metric.ball_mem_nhds (binaryStepRep a b u x₀) zero_lt_one)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    let m := min (δ / 2) ((x₀ - a) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hx₀.1))
    have hm_l : m ≤ δ / 2 := min_le_left _ _
    have hm_r : m ≤ (x₀ - a) / 2 := min_le_right _ _
    let y := x₀ - m
    have hy_Ioo : y ∈ Ioo a b := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith [hx₀.2]⟩
    have hy_lt : y < x₀ := by dsimp [y]; linarith
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
      dsimp [y]; linarith
    have hdist : dist (binaryStepRep a b u y) (binaryStepRep a b u x₀) < 1 := hδ hy_ball
    rw [← hrep hy_Ioo, ← hrep hx₀] at hdist
    simp only [u, hy_lt, ↓reduceIte, lt_irrefl, Real.dist_eq] at hdist
    norm_num at hdist

end Witnesses

end MeasureTheory

end
