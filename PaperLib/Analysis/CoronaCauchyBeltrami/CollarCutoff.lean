/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DyadicWhitney
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected

/-!
# Hole-Free Grid Thickenings and Smooth Collar Cutoffs

This module imports `DyadicWhitney` and proves two geometric-analytic building blocks for
`CarlesonContour`:

1. **Uniform mesh refinement and no-holes thickening**: `gridRefine M S`, 4-adjacency `gridAdj4`,
   4-connected paths `GridPath4`, open `1/8`-thickening `gridThickening M s`, and
   `filledHull_gridThickening_eq_self`
   (`TauCeti.filledHull (gridThickening M s) = gridThickening M s`).
2. **Smooth `C^∞` collar cutoff**: `bump1D`, `squareBump`, `collarCutoff S`, equal to `1` on
   `⋃ q ∈ S, dyadicSquare q.1 q.2`, equal to `0` outside `⋃ q ∈ S, dyadicDilateQuarter q.1 q.2`,
   and satisfying the universal gradient bound
   `‖fderiv ℝ (collarCutoff S) z‖ ≤ C * 2^m / (1 - ‖z‖)`.
-/

noncomputable section

open Complex Metric Set Filter Topology

namespace Complex

/-! ### Section 1: Uniform Refinement, 4-Adjacency, and Hole-Free Thickening -/

/-- Refinement of a single level-`n` square to level `M` (`n ≤ M`). -/
@[expose] public def gridRefineSquare (M n : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico (p.1 * (2 : ℤ) ^ (M - n)) ((p.1 + 1) * (2 : ℤ) ^ (M - n)) ×ˢ
  Finset.Ico (p.2 * (2 : ℤ) ^ (M - n)) ((p.2 + 1) * (2 : ℤ) ^ (M - n))

/-- Uniform level-`M` refinement of a finite collection of dyadic squares. -/
@[expose] public def gridRefine (M : ℕ) (S : Finset (ℕ × ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.biUnion fun q ↦ gridRefineSquare M q.1 q.2

public lemma biUnion_gridRefineSquare_eq {M n : ℕ} (hnM : n ≤ M) (p : ℤ × ℤ) :
    (⋃ q ∈ gridRefineSquare M n p, dyadicSquare M q) = dyadicSquare n p := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, hq, hzq⟩
    rw [gridRefineSquare, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hq
    have hanc : dyadicParent^[M - n] q = p :=
      (dyadicParent_iter_eq_iff (M - n) q p).mpr ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
    have heq : n + (M - n) = M := by omega
    exact hanc ▸ dyadicSquare_subset_anc n (M - n) q (heq.symm ▸ hzq)
  · intro hz
    obtain ⟨q, hq, hzq⟩ := exists_dyadicDesc_mem (M - n) hz
    have heq : n + (M - n) = M := by omega
    have hbounds := (dyadicParent_iter_eq_iff (M - n) q p).mp hq
    refine ⟨q, ?_, heq ▸ hzq⟩
    rw [gridRefineSquare, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨hbounds.1, hbounds.2.1⟩, ⟨hbounds.2.2.1, hbounds.2.2.2⟩⟩

public lemma biUnion_gridRefine_eq {M : ℕ} {S : Finset (ℕ × ℤ × ℤ)} (hM : ∀ q ∈ S, q.1 ≤ M) :
    (⋃ p ∈ gridRefine M S, dyadicSquare M p) = ⋃ q ∈ S, dyadicSquare q.1 q.2 := by
  ext z
  simp only [gridRefine, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨q, hqS, hpq⟩, hzp⟩
    refine ⟨q, hqS, ?_⟩
    rw [← biUnion_gridRefineSquare_eq (hM q hqS) q.2]
    exact Set.mem_biUnion hpq hzp
  · rintro ⟨q, hqS, hzq⟩
    rw [← biUnion_gridRefineSquare_eq (hM q hqS) q.2] at hzq
    rcases Set.mem_iUnion₂.mp hzq with ⟨p, hpq, hzp⟩
    exact ⟨p, ⟨q, hqS, hpq⟩, hzp⟩

/-- 4-adjacency on `ℤ × ℤ` (sharing a full edge). -/
@[expose] public def gridAdj4 (p q : ℤ × ℤ) : Prop :=
  (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)

public lemma gridRefineSquare_def (M n : ℕ) (p : ℤ × ℤ) :
    gridRefineSquare M n p =
      Finset.Ico (p.1 * (2 : ℤ) ^ (M - n)) ((p.1 + 1) * (2 : ℤ) ^ (M - n)) ×ˢ
      Finset.Ico (p.2 * (2 : ℤ) ^ (M - n)) ((p.2 + 1) * (2 : ℤ) ^ (M - n)) := rfl

public lemma gridRefine_def (M : ℕ) (S : Finset (ℕ × ℤ × ℤ)) :
    gridRefine M S = S.biUnion fun q ↦ gridRefineSquare M q.1 q.2 := rfl

public lemma gridAdj4_def (p q : ℤ × ℤ) :
    gridAdj4 p q = ((|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)) := rfl

@[simp] public lemma gridRefine_empty (M : ℕ) : gridRefine M ∅ = ∅ := by simp [gridRefine]

/-- 4-connected path inside a predicate `P : ℤ × ℤ → Prop`. -/
@[expose] public def GridPath4 (P : ℤ × ℤ → Prop) (p q : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun a b ↦ P a ∧ P b ∧ gridAdj4 a b) p q

/-- Open `1/8`-thickening of a finite set of level-`M` grid squares. -/
@[expose] public def gridThickening (M : ℕ) (s : Finset (ℤ × ℤ)) : Set ℂ :=
  ⋃ p ∈ s, {z : ℂ | ((p.1 : ℝ) - 1 / 8) * dyadicSide M < z.re ∧
    z.re < ((p.1 : ℝ) + 9 / 8) * dyadicSide M ∧
    ((p.2 : ℝ) - 1 / 8) * dyadicSide M < z.im ∧
    z.im < ((p.2 : ℝ) + 9 / 8) * dyadicSide M}

public lemma isOpen_gridThickening (M : ℕ) (s : Finset (ℤ × ℤ)) :
    IsOpen (gridThickening M s) := by
  refine isOpen_biUnion fun p _ ↦ ?_
  have heq : {z : ℂ | ((p.1 : ℝ) - 1 / 8) * dyadicSide M < z.re ∧
      z.re < ((p.1 : ℝ) + 9 / 8) * dyadicSide M ∧
      ((p.2 : ℝ) - 1 / 8) * dyadicSide M < z.im ∧
      z.im < ((p.2 : ℝ) + 9 / 8) * dyadicSide M} =
      ({z : ℂ | ((p.1 : ℝ) - 1 / 8) * dyadicSide M < z.re} ∩
        {z : ℂ | z.re < ((p.1 : ℝ) + 9 / 8) * dyadicSide M}) ∩
      ({z : ℂ | ((p.2 : ℝ) - 1 / 8) * dyadicSide M < z.im} ∩
        {z : ℂ | z.im < ((p.2 : ℝ) + 9 / 8) * dyadicSide M}) := by
    ext z; simp [and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

public lemma biUnion_dyadicSquare_subset_gridThickening (M : ℕ) (s : Finset (ℤ × ℤ)) :
    (⋃ p ∈ s, dyadicSquare M p) ⊆ gridThickening M s := by
  intro z hz
  rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, ⟨h1, h2, h3, h4⟩⟩
  refine Set.mem_biUnion hp ?_
  have hs := dyadicSide_pos M
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma joinedIn_of_segment_subset {U : Set ℂ} {z w : ℂ} (h : segment ℝ z w ⊆ U) :
    JoinedIn U z w := by
  refine ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • z + (t : ℝ) • w, by fun_prop⟩,
    by simp, by simp⟩, fun t ↦ h ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1,
      sub_add_cancel _ _, rfl⟩⟩

private lemma segment_mem_re_im {z w u : ℂ} (hu : u ∈ segment ℝ z w) :
    (min z.re w.re ≤ u.re ∧ u.re ≤ max z.re w.re) ∧
    (min z.im w.im ≤ u.im ∧ u.im ≤ max z.im w.im) := by
  rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
  have hre : ((a • z + b • w : ℂ)).re = a * z.re + b * w.re := by simp
  have him : ((a • z + b • w : ℂ)).im = a * z.im + b * w.im := by simp
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left z.re w.re) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right z.re w.re) hb
    have h3 : (a + b) * min z.re w.re = min z.re w.re := by rw [hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left z.re w.re) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right z.re w.re) hb
    have h3 : (a + b) * max z.re w.re = max z.re w.re := by rw [hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left z.im w.im) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right z.im w.im) hb
    have h3 : (a + b) * min z.im w.im = min z.im w.im := by rw [hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left z.im w.im) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right z.im w.im) hb
    have h3 : (a + b) * max z.im w.im = max z.im w.im := by rw [hab, one_mul]
    linarith

/-- Connect any point `z ∈ dyadicSquare M p \ gridThickening M s` to `dyadicCenter M p` inside
`(gridThickening M s)ᶜ`. -/
private lemma joinedIn_compl_gridThickening_to_center {M : ℕ} {s : Finset (ℤ × ℤ)}
    {p : ℤ × ℤ} (hp : p ∉ s) {z : ℂ} (hz : z ∈ dyadicSquare M p)
    (hzU : z ∉ gridThickening M s) :
    JoinedIn (gridThickening M s)ᶜ z (dyadicCenter M p) := by
  set d := dyadicSide M
  have hd : 0 < d := dyadicSide_pos M
  have hvert : ∀ {w : ℂ}, w ∈ dyadicSquare M p → w ∉ gridThickening M s →
      ((p.1 : ℝ) + 1 / 8) * d ≤ w.re → w.re ≤ ((p.1 : ℝ) + 7 / 8) * d →
      JoinedIn (gridThickening M s)ᶜ w (dyadicCenter M p) := by
    intro w hw hwU hx1 hx2
    let m : ℂ := ⟨w.re, ((p.2 : ℝ) + 1 / 2) * d⟩
    have hseg1 : segment ℝ w m ⊆ (gridThickening M s)ᶜ := by
      intro u hu huU
      rcases Set.mem_iUnion₂.mp huU with ⟨r, hr, hur⟩
      have hne : r ≠ p := fun h ↦ hp (h ▸ hr)
      have hri := segment_mem_re_im hu
      have hure : u.re = w.re := by
        have h1 := hri.1.1; have h2 := hri.1.2; dsimp [m] at h1 h2
        linarith [min_self w.re, max_self w.re]
      by_cases hr1 : r.1 = p.1
      · have hr2 : r.2 ≠ p.2 := fun h ↦ hne (Prod.ext hr1 h)
        have hwx : ((r.1 : ℝ) - 1 / 8) * d < w.re ∧ w.re < ((r.1 : ℝ) + 9 / 8) * d := by
          rw [hr1]; constructor <;> nlinarith
        rcases lt_or_gt_of_ne hr2 with hlt | hgt
        · have hle : (r.2 : ℝ) ≤ p.2 - 1 := by exact_mod_cast (by omega : r.2 ≤ p.2 - 1)
          have hwim : w.im < ((r.2 : ℝ) + 9 / 8) * d := by
            have := hri.2.1; dsimp [m] at this
            rcases le_total w.im (((p.2 : ℝ) + 1 / 2) * d) with hwm | hwm
            · rw [min_eq_left hwm] at this; nlinarith [hur.2.2.2]
            · rw [min_eq_right hwm] at this; nlinarith [hur.2.2.2]
          have hwim2 : ((r.2 : ℝ) - 1 / 8) * d < w.im := by nlinarith [hw.2.2.1]
          exact hwU (Set.mem_biUnion hr ⟨hwx.1, hwx.2, hwim2, hwim⟩)
        · have hge : (p.2 : ℝ) + 1 ≤ r.2 := by exact_mod_cast (by omega : p.2 + 1 ≤ r.2)
          have hwim : ((r.2 : ℝ) - 1 / 8) * d < w.im := by
            have := hri.2.2; dsimp [m] at this
            rcases le_total w.im (((p.2 : ℝ) + 1 / 2) * d) with hwm | hwm
            · rw [max_eq_right hwm] at this; nlinarith [hur.2.2.1]
            · rw [max_eq_left hwm] at this; nlinarith [hur.2.2.1]
          have hwim2 : w.im < ((r.2 : ℝ) + 9 / 8) * d := by nlinarith [hw.2.2.2]
          exact hwU (Set.mem_biUnion hr ⟨hwx.1, hwx.2, hwim, hwim2⟩)
      · rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · have hle : (r.1 : ℝ) ≤ p.1 - 1 := by exact_mod_cast (by omega : r.1 ≤ p.1 - 1)
          nlinarith [hur.2.1]
        · have hge : (p.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast (by omega : p.1 + 1 ≤ r.1)
          nlinarith [hur.1]
    have hseg2 : segment ℝ m (dyadicCenter M p) ⊆ (gridThickening M s)ᶜ := by
      intro u hu huU
      rcases Set.mem_iUnion₂.mp huU with ⟨r, hr, hur⟩
      have hne : r ≠ p := fun h ↦ hp (h ▸ hr)
      have hri := segment_mem_re_im hu
      have huim : u.im = ((p.2 : ℝ) + 1 / 2) * d := by
        have h1 := hri.2.1; have h2 := hri.2.2
        dsimp [m, wCenter_def] at h1 h2
        linarith [min_self (((p.2 : ℝ) + 1 / 2) * d), max_self (((p.2 : ℝ) + 1 / 2) * d)]
      have hure1 : ((p.1 : ℝ) + 1 / 8) * d ≤ u.re := by
        have := hri.1.1; dsimp [m, wCenter_def] at this
        have : min w.re (((p.1 : ℝ) + 1 / 2) * d) ≥ ((p.1 : ℝ) + 1 / 8) * d :=
          le_min hx1 (by nlinarith)
        linarith
      have hure2 : u.re ≤ ((p.1 : ℝ) + 7 / 8) * d := by
        have := hri.1.2; dsimp [m, wCenter_def] at this
        have : max w.re (((p.1 : ℝ) + 1 / 2) * d) ≤ ((p.1 : ℝ) + 7 / 8) * d :=
          max_le hx2 (by nlinarith)
        linarith
      by_cases hr1 : r.1 = p.1
      · have hr2 : r.2 ≠ p.2 := fun h ↦ hne (Prod.ext hr1 h)
        rcases lt_or_gt_of_ne hr2 with hlt | hgt
        · have hle : (r.2 : ℝ) ≤ p.2 - 1 := by exact_mod_cast (by omega : r.2 ≤ p.2 - 1)
          nlinarith [hur.2.2.2]
        · have hge : (p.2 : ℝ) + 1 ≤ r.2 := by exact_mod_cast (by omega : p.2 + 1 ≤ r.2)
          nlinarith [hur.2.2.1]
      · rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · have hle : (r.1 : ℝ) ≤ p.1 - 1 := by exact_mod_cast (by omega : r.1 ≤ p.1 - 1)
          nlinarith [hur.2.1]
        · have hge : (p.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast (by omega : p.1 + 1 ≤ r.1)
          nlinarith [hur.1]
    exact (joinedIn_of_segment_subset hseg1).trans (joinedIn_of_segment_subset hseg2)
  by_cases hmid : ((p.1 : ℝ) + 1 / 8) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 7 / 8) * d
  · exact hvert hz hzU hmid.1 hmid.2
  · let w : ℂ := ⟨((p.1 : ℝ) + 1 / 2) * d, z.im⟩
    have hw_sq : w ∈ dyadicSquare M p := by
      refine ⟨?_, ?_, hz.2.2.1, hz.2.2.2⟩ <;> dsimp [w] <;> nlinarith
    have hseg : segment ℝ z w ⊆ (gridThickening M s)ᶜ := by
      intro u hu huU
      rcases Set.mem_iUnion₂.mp huU with ⟨r, hr, hur⟩
      have hri := segment_mem_re_im hu
      have huim : u.im = z.im := by
        have h1 := hri.2.1; have h2 := hri.2.2; dsimp [w] at h1 h2
        linarith [min_self z.im, max_self z.im]
      rcases lt_or_ge z.re (((p.1 : ℝ) + 1 / 8) * d) with hlt | hge
      · have hure1 : z.re ≤ u.re := by
          have := hri.1.1; dsimp [w] at this
          rwa [min_eq_left (by nlinarith : z.re ≤ ((p.1 : ℝ) + 1 / 2) * d)] at this
        have hure2 : u.re ≤ ((p.1 : ℝ) + 1 / 2) * d := by
          have := hri.1.2; dsimp [w] at this
          rwa [max_eq_right (by nlinarith : z.re ≤ ((p.1 : ℝ) + 1 / 2) * d)] at this
        by_cases h1 : r.1 ≥ p.1 + 1
        · have : (p.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast h1
          nlinarith [hur.1]
        · by_cases h2 : r.1 ≤ p.1 - 2
          · have : (r.1 : ℝ) ≤ p.1 - 2 := by exact_mod_cast h2
            nlinarith [hz.1, hur.2.1]
          · have hcases : r.1 = p.1 - 1 ∨ r.1 = p.1 := by omega
            rcases hcases with hr1 | hr1
            · have hzre1 : ((r.1 : ℝ) - 1 / 8) * d < z.re := by
                rw [hr1]; push_cast; nlinarith [hz.1]
              have hzre2 : z.re < ((r.1 : ℝ) + 9 / 8) * d := by
                rw [hr1]; push_cast; nlinarith
              exact hzU (Set.mem_biUnion hr ⟨hzre1, hzre2, huim ▸ hur.2.2.1, huim ▸ hur.2.2.2⟩)
            · have hzre1 : ((r.1 : ℝ) - 1 / 8) * d < z.re := by rw [hr1]; nlinarith [hz.1]
              have hzre2 : z.re < ((r.1 : ℝ) + 9 / 8) * d := by rw [hr1]; nlinarith [hz.2.1]
              exact hzU (Set.mem_biUnion hr ⟨hzre1, hzre2, huim ▸ hur.2.2.1, huim ▸ hur.2.2.2⟩)
      · have hgt : ((p.1 : ℝ) + 7 / 8) * d < z.re := by
          by_contra hle; exact hmid ⟨hge, not_lt.mp hle⟩
        have hure1 : ((p.1 : ℝ) + 1 / 2) * d ≤ u.re := by
          have := hri.1.1; dsimp [w] at this
          rwa [min_eq_right (by nlinarith : ((p.1 : ℝ) + 1 / 2) * d ≤ z.re)] at this
        have hure2 : u.re ≤ z.re := by
          have := hri.1.2; dsimp [w] at this
          rwa [max_eq_left (by nlinarith : ((p.1 : ℝ) + 1 / 2) * d ≤ z.re)] at this
        by_cases h1 : r.1 ≤ p.1 - 1
        · have : (r.1 : ℝ) ≤ p.1 - 1 := by exact_mod_cast h1
          nlinarith [hur.2.1]
        · by_cases h2 : r.1 ≥ p.1 + 2
          · have : (p.1 : ℝ) + 2 ≤ r.1 := by exact_mod_cast h2
            nlinarith [hz.2.1, hur.1]
          · have hcases : r.1 = p.1 + 1 ∨ r.1 = p.1 := by omega
            rcases hcases with hr1 | hr1
            · have hzre1 : ((r.1 : ℝ) - 1 / 8) * d < z.re := by
                rw [hr1]; push_cast; nlinarith
              have hzre2 : z.re < ((r.1 : ℝ) + 9 / 8) * d := by
                rw [hr1]; push_cast; nlinarith [hz.2.1]
              exact hzU (Set.mem_biUnion hr ⟨hzre1, hzre2, huim ▸ hur.2.2.1, huim ▸ hur.2.2.2⟩)
            · have hzre1 : ((r.1 : ℝ) - 1 / 8) * d < z.re := by rw [hr1]; nlinarith [hz.1]
              have hzre2 : z.re < ((r.1 : ℝ) + 9 / 8) * d := by rw [hr1]; nlinarith [hz.2.1]
              exact hzU (Set.mem_biUnion hr ⟨hzre1, hzre2, huim ▸ hur.2.2.1, huim ▸ hur.2.2.2⟩)
    have hwU : w ∉ gridThickening M s := hseg (right_mem_segment ℝ z w)
    exact (joinedIn_of_segment_subset hseg).trans
      (hvert hw_sq hwU (by dsimp [w]; nlinarith) (by dsimp [w]; nlinarith))

/-- Segment between centers of 4-adjacent cells outside `s` avoids `gridThickening M s`. -/
private lemma joinedIn_compl_gridThickening_adj4 {M : ℕ} {s : Finset (ℤ × ℤ)}
    {p q : ℤ × ℤ} (hp : p ∉ s) (hq : q ∉ s) (hadj : gridAdj4 p q) :
    JoinedIn (gridThickening M s)ᶜ (dyadicCenter M p) (dyadicCenter M q) := by
  set d := dyadicSide M
  have hd : 0 < d := dyadicSide_pos M
  refine joinedIn_of_segment_subset fun u hu huU ↦ ?_
  rcases Set.mem_iUnion₂.mp huU with ⟨r, hr, hur⟩
  have hrp : r ≠ p := fun h ↦ hp (h ▸ hr)
  have hrq : r ≠ q := fun h ↦ hq (h ▸ hr)
  have hri := segment_mem_re_im hu
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have huim : u.im = ((p.2 : ℝ) + 1 / 2) * d := by
      have h1 := hri.2.1; have h2 := hri.2.2; dsimp [wCenter_def] at h1 h2
      rw [← hy] at h1 h2
      linarith [min_self (((p.2 : ℝ) + 1 / 2) * d), max_self (((p.2 : ℝ) + 1 / 2) * d)]
    by_cases hr2 : r.2 = p.2
    · have h1 : r.1 ≠ p.1 := fun h ↦ hrp (Prod.ext h hr2)
      have h2 : r.1 ≠ q.1 := fun h ↦ hrq (Prod.ext h (hr2.trans hy))
      have hcase : q.1 = p.1 + 1 ∨ q.1 = p.1 - 1 := by
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hx; omega
      rcases hcase with hq1 | hq1
      · have hure1 : ((p.1 : ℝ) + 1 / 2) * d ≤ u.re := by
          have := hri.1.1; dsimp [wCenter_def] at this; rw [hq1] at this; push_cast at this
          rwa [min_eq_left (by nlinarith)] at this
        have hure2 : u.re ≤ ((p.1 : ℝ) + 3 / 2) * d := by
          have := hri.1.2; dsimp [wCenter_def] at this; rw [hq1] at this; push_cast at this
          rw [max_eq_right (by nlinarith)] at this; linarith
        have hsep : r.1 ≤ p.1 - 1 ∨ p.1 + 2 ≤ r.1 := by omega
        rcases hsep with hlo | hhi
        · have : (r.1 : ℝ) ≤ p.1 - 1 := by exact_mod_cast hlo
          nlinarith [hur.2.1]
        · have : (p.1 : ℝ) + 2 ≤ r.1 := by exact_mod_cast hhi
          nlinarith [hur.1]
      · have hure1 : ((p.1 : ℝ) - 1 / 2) * d ≤ u.re := by
          have := hri.1.1; dsimp [wCenter_def] at this; rw [hq1] at this; push_cast at this
          rw [min_eq_right (by nlinarith)] at this; linarith
        have hure2 : u.re ≤ ((p.1 : ℝ) + 1 / 2) * d := by
          have := hri.1.2; dsimp [wCenter_def] at this; rw [hq1] at this; push_cast at this
          rwa [max_eq_left (by nlinarith)] at this
        have hsep : r.1 ≤ p.1 - 2 ∨ p.1 + 1 ≤ r.1 := by omega
        rcases hsep with hlo | hhi
        · have : (r.1 : ℝ) ≤ p.1 - 2 := by exact_mod_cast hlo
          nlinarith [hur.2.1]
        · have : (p.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast hhi
          nlinarith [hur.1]
    · rcases lt_or_gt_of_ne hr2 with hlt | hgt
      · have : (r.2 : ℝ) ≤ p.2 - 1 := by exact_mod_cast (by omega : r.2 ≤ p.2 - 1)
        nlinarith [hur.2.2.2]
      · have : (p.2 : ℝ) + 1 ≤ r.2 := by exact_mod_cast (by omega : p.2 + 1 ≤ r.2)
        nlinarith [hur.2.2.1]
  · have hure : u.re = ((p.1 : ℝ) + 1 / 2) * d := by
      have h1 := hri.1.1; have h2 := hri.1.2; dsimp [wCenter_def] at h1 h2
      rw [← hx] at h1 h2
      linarith [min_self (((p.1 : ℝ) + 1 / 2) * d), max_self (((p.1 : ℝ) + 1 / 2) * d)]
    by_cases hr1 : r.1 = p.1
    · have h1 : r.2 ≠ p.2 := fun h ↦ hrp (Prod.ext hr1 h)
      have h2 : r.2 ≠ q.2 := fun h ↦ hrq (Prod.ext (hr1.trans hx) h)
      have hcase : q.2 = p.2 + 1 ∨ q.2 = p.2 - 1 := by
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hy; omega
      rcases hcase with hq2 | hq2
      · have huim1 : ((p.2 : ℝ) + 1 / 2) * d ≤ u.im := by
          have := hri.2.1; dsimp [wCenter_def] at this; rw [hq2] at this; push_cast at this
          rwa [min_eq_left (by nlinarith)] at this
        have huim2 : u.im ≤ ((p.2 : ℝ) + 3 / 2) * d := by
          have := hri.2.2; dsimp [wCenter_def] at this; rw [hq2] at this; push_cast at this
          rw [max_eq_right (by nlinarith)] at this; linarith
        have hsep : r.2 ≤ p.2 - 1 ∨ p.2 + 2 ≤ r.2 := by omega
        rcases hsep with hlo | hhi
        · have : (r.2 : ℝ) ≤ p.2 - 1 := by exact_mod_cast hlo
          nlinarith [hur.2.2.2]
        · have : (p.2 : ℝ) + 2 ≤ r.2 := by exact_mod_cast hhi
          nlinarith [hur.2.2.1]
      · have huim1 : ((p.2 : ℝ) - 1 / 2) * d ≤ u.im := by
          have := hri.2.1; dsimp [wCenter_def] at this; rw [hq2] at this; push_cast at this
          rw [min_eq_right (by nlinarith)] at this; linarith
        have huim2 : u.im ≤ ((p.2 : ℝ) + 1 / 2) * d := by
          have := hri.2.2; dsimp [wCenter_def] at this; rw [hq2] at this; push_cast at this
          rwa [max_eq_left (by nlinarith)] at this
        have hsep : r.2 ≤ p.2 - 2 ∨ p.2 + 1 ≤ r.2 := by omega
        rcases hsep with hlo | hhi
        · have : (r.2 : ℝ) ≤ p.2 - 2 := by exact_mod_cast hlo
          nlinarith [hur.2.2.2]
        · have : (p.2 : ℝ) + 1 ≤ r.2 := by exact_mod_cast hhi
          nlinarith [hur.2.2.1]
    · rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · have : (r.1 : ℝ) ≤ p.1 - 1 := by exact_mod_cast (by omega : r.1 ≤ p.1 - 1)
        nlinarith [hur.2.1]
      · have : (p.1 : ℝ) + 1 ≤ r.1 := by exact_mod_cast (by omega : p.1 + 1 ≤ r.1)
        nlinarith [hur.1]

private lemma joinedIn_compl_gridThickening_path4 {M : ℕ} {s : Finset (ℤ × ℤ)}
    {p q : ℤ × ℤ} (hpath : GridPath4 (fun a ↦ a ∉ s) p q)
    (hp_out : dyadicCenter M p ∈ (gridThickening M s)ᶜ) :
    JoinedIn (gridThickening M s)ᶜ (dyadicCenter M p) (dyadicCenter M q) := by
  induction hpath with
  | refl => exact JoinedIn.refl hp_out
  | tail _ hstep ih =>
    exact ih.trans (joinedIn_compl_gridThickening_adj4 hstep.1 hstep.2.1 hstep.2.2)

/-- **No-Holes Theorem**: if every cell outside `s` is 4-connected in `(ℤ × ℤ) \ s` to the exterior
of a box strictly enclosing `s`, then `gridThickening M s` has path-connected unbounded complement,
hence `TauCeti.filledHull (gridThickening M s) = gridThickening M s`. -/
public theorem filledHull_gridThickening_eq_self (M : ℕ) (s : Finset (ℤ × ℤ)) (R : ℤ)
    (hR0 : 0 ≤ R) (hsR : ∀ r ∈ s, max |r.1| |r.2| ≤ R)
    (hconn : ∀ p, p ∉ s → ∃ q, R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ s) p q) :
    TauCeti.filledHull (gridThickening M s) = gridThickening M s := by
  set d := dyadicSide M
  have hd : 0 < d := dyadicSide_pos M
  have hR0r : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  let U := gridThickening M s
  let B : ℝ := ((R : ℝ) + 2) * d
  have hBpos : 0 < B := by dsimp [B]; nlinarith
  have hU_in_box : ∀ z ∈ U, |z.re| < B ∧ |z.im| < B := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨r, hr, hzr⟩
    have hrmax := hsR r hr
    have hr1 : |(r.1 : ℝ)| ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hrmax
    have hr2 : |(r.2 : ℝ)| ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hrmax
    rw [abs_le] at hr1 hr2
    refine ⟨abs_lt.mpr ⟨by dsimp [B]; nlinarith [hzr.1], by dsimp [B]; nlinarith [hzr.2.1]⟩,
      abs_lt.mpr ⟨by dsimp [B]; nlinarith [hzr.2.2.1], by dsimp [B]; nlinarith [hzr.2.2.2]⟩⟩
  let z₀ : ℂ := ⟨B + d, 0⟩
  have hz₀ : z₀ ∈ Uᶜ := by
    intro hz; have := (hU_in_box z₀ hz).1
    dsimp [z₀] at this; rw [abs_of_pos (by linarith)] at this; linarith
  have hext_join : ∀ w : ℂ, B ≤ max |w.re| |w.im| → JoinedIn Uᶜ w z₀ := by
    intro w hw
    have hseg_out : ∀ {a b : ℂ}, (∀ u ∈ segment ℝ a b, B ≤ max |u.re| |u.im|) →
        JoinedIn Uᶜ a b := fun h ↦ joinedIn_of_segment_subset fun u hu huU ↦ by
      have hlt := hU_in_box u huU
      exact not_lt.mpr (h u hu) (max_lt hlt.1 hlt.2)
    let c1 : ℂ := ⟨B + d, B + d⟩
    let c2 : ℂ := ⟨-(B + d), B + d⟩
    let c4 : ℂ := ⟨B + d, -(B + d)⟩
    have hc1z : JoinedIn Uᶜ c1 z₀ := hseg_out fun u hu ↦ by
      have hri := segment_mem_re_im hu; dsimp [c1, z₀] at hri
      have : u.re = B + d := by linarith [hri.1.1, hri.1.2, min_self (B + d), max_self (B + d)]
      exact le_max_of_le_left (by rw [this, abs_of_pos (by linarith)]; linarith)
    have hc4z : JoinedIn Uᶜ c4 z₀ := hseg_out fun u hu ↦ by
      have hri := segment_mem_re_im hu; dsimp [c4, z₀] at hri
      have : u.re = B + d := by linarith [hri.1.1, hri.1.2, min_self (B + d), max_self (B + d)]
      exact le_max_of_le_left (by rw [this, abs_of_pos (by linarith)]; linarith)
    have hc2c1 : JoinedIn Uᶜ c2 c1 := hseg_out fun u hu ↦ by
      have hri := segment_mem_re_im hu; dsimp [c2, c1] at hri
      have : u.im = B + d := by linarith [hri.2.1, hri.2.2, min_self (B + d), max_self (B + d)]
      exact le_max_of_le_right (by rw [this, abs_of_pos (by linarith)]; linarith)
    rcases le_max_iff.mp hw with hre | him
    · rcases le_abs.mp hre with hpos | hneg
      · let m : ℂ := ⟨B + d, w.im⟩
        have hwm : JoinedIn Uᶜ w m := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m] at hri
          have h1 : B ≤ u.re := le_trans (le_min hpos (by linarith)) hri.1.1
          exact le_max_of_le_left (h1.trans (le_abs_self _))
        have hmz : JoinedIn Uᶜ m z₀ := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m, z₀] at hri
          have : u.re = B + d := by linarith [hri.1.1, hri.1.2, min_self (B + d), max_self (B + d)]
          exact le_max_of_le_left (by rw [this, abs_of_pos (by linarith)]; linarith)
        exact hwm.trans hmz
      · let m : ℂ := ⟨-(B + d), w.im⟩
        have hwm : JoinedIn Uᶜ w m := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m] at hri
          have h1 : u.re ≤ -B := hri.1.2.trans (max_le (by linarith) (by linarith))
          exact le_max_of_le_left (by rw [le_abs]; right; linarith)
        have hmc2 : JoinedIn Uᶜ m c2 := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m, c2] at hri
          have : u.re = -(B + d) := by
            linarith [hri.1.1, hri.1.2, min_self (-(B + d)), max_self (-(B + d))]
          exact le_max_of_le_left (by rw [this, abs_neg, abs_of_pos (by linarith)]; linarith)
        exact (hwm.trans hmc2).trans (hc2c1.trans hc1z)
    · rcases le_abs.mp him with hpos | hneg
      · let m : ℂ := ⟨w.re, B + d⟩
        have hwm : JoinedIn Uᶜ w m := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m] at hri
          have h1 : B ≤ u.im := le_trans (le_min hpos (by linarith)) hri.2.1
          exact le_max_of_le_right (h1.trans (le_abs_self _))
        have hmc1 : JoinedIn Uᶜ m c1 := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m, c1] at hri
          have : u.im = B + d := by linarith [hri.2.1, hri.2.2, min_self (B + d), max_self (B + d)]
          exact le_max_of_le_right (by rw [this, abs_of_pos (by linarith)]; linarith)
        exact (hwm.trans hmc1).trans hc1z
      · let m : ℂ := ⟨w.re, -(B + d)⟩
        have hwm : JoinedIn Uᶜ w m := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m] at hri
          have h1 : u.im ≤ -B := hri.2.2.trans (max_le (by linarith) (by linarith))
          exact le_max_of_le_right (by rw [le_abs]; right; linarith)
        have hmc4 : JoinedIn Uᶜ m c4 := hseg_out fun u hu ↦ by
          have hri := segment_mem_re_im hu; dsimp [m, c4] at hri
          have : u.im = -(B + d) := by
            linarith [hri.2.1, hri.2.2, min_self (-(B + d)), max_self (-(B + d))]
          exact le_max_of_le_right (by rw [this, abs_neg, abs_of_pos (by linarith)]; linarith)
        exact (hwm.trans hmc4).trans hc4z
  have hpath : IsPathConnected Uᶜ := by
    refine ⟨z₀, hz₀, fun z hz ↦ ?_⟩
    obtain ⟨p, hzp⟩ := exists_dyadicSquare_mem M z
    have hp : p ∉ s := fun hps ↦
      hz (biUnion_dyadicSquare_subset_gridThickening M s (Set.mem_biUnion hps hzp))
    have hzc : JoinedIn Uᶜ z (dyadicCenter M p) :=
      joinedIn_compl_gridThickening_to_center hp hzp hz
    obtain ⟨q, hqR, hpath4⟩ := hconn p hp
    have hpq : JoinedIn Uᶜ (dyadicCenter M p) (dyadicCenter M q) :=
      joinedIn_compl_gridThickening_path4 hpath4 hzc.target_mem
    have hq_out : B ≤ max |(dyadicCenter M q).re| |(dyadicCenter M q).im| := by
      dsimp [wCenter_def, B]
      rcases le_max_iff.mp hqR with h1 | h2
      · refine le_max_of_le_left ?_
        rw [abs_mul, abs_of_pos hd]
        have h1r : (R : ℝ) + 3 ≤ |(q.1 : ℝ)| := by exact_mod_cast h1
        have htri : |(q.1 : ℝ)| - 1 / 2 ≤ |(q.1 : ℝ) + 1 / 2| := by
          have := abs_add_le ((q.1 : ℝ) + 1 / 2) (-(1 / 2))
          have hsim : (q.1 : ℝ) + 1 / 2 + -(1 / 2) = (q.1 : ℝ) := by ring
          rw [hsim, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
        nlinarith
      · refine le_max_of_le_right ?_
        rw [abs_mul, abs_of_pos hd]
        have h2r : (R : ℝ) + 3 ≤ |(q.2 : ℝ)| := by exact_mod_cast h2
        have htri : |(q.2 : ℝ)| - 1 / 2 ≤ |(q.2 : ℝ) + 1 / 2| := by
          have := abs_add_le ((q.2 : ℝ) + 1 / 2) (-(1 / 2))
          have hsim : (q.2 : ℝ) + 1 / 2 + -(1 / 2) = (q.2 : ℝ) := by ring
          rw [hsim, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
        nlinarith
    exact ((hzc.trans hpq).trans (hext_join _ hq_out)).symm
  have hunb : ¬ Bornology.IsBounded Uᶜ := by
    intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.mp hb
    let X : ℝ := max (|C| + 1) (B + 1)
    have hX : (X : ℂ) ∈ Uᶜ := by
      intro hmem; have := (hU_in_box (X : ℂ) hmem).1
      simp only [Complex.ofReal_re] at this
      have hXB : B < X := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hXpos : 0 < X := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      rw [abs_of_pos hXpos] at this; linarith
    have hlt := mem_ball_zero_iff.mp (hC hX)
    simp only [Complex.norm_real, Real.norm_eq_abs] at hlt
    have hXC : |C| + 1 ≤ X := le_max_left _ _
    have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hXC
    rw [abs_of_pos hXpos] at hlt
    linarith [le_abs_self C]
  exact TauCeti.filledHull_eq_self hpath.isConnected.isPreconnected hunb

/-! ### Section 2: Smooth `C^∞` Collar Cutoff -/

/-- 1D smooth bump equal to `1` on `[a, b]` and `0` outside `(a - (b-a)/4, b + (b-a)/4)`. -/
@[expose] public def bump1D (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a - (b - a) / 4)) / ((b - a) / 4)) *
  Real.smoothTransition (((b + (b - a) / 4) - x) / ((b - a) / 4))

/-- 2D smooth square bump equal to `1` on `dyadicSquare q.1 q.2` and `0` outside its
`1/4`-dilate. -/
@[expose] public def squareBump (q : ℕ × ℤ × ℤ) (z : ℂ) : ℝ :=
  bump1D ((q.2.1 : ℝ) * dyadicSide q.1) (((q.2.1 : ℝ) + 1) * dyadicSide q.1) z.re *
  bump1D ((q.2.2 : ℝ) * dyadicSide q.1) (((q.2.2 : ℝ) + 1) * dyadicSide q.1) z.im

/-- Smooth collar cutoff `1 - ∏_{q ∈ S} (1 - squareBump q z)`. -/
@[expose] public def collarCutoff (S : Finset (ℕ × ℤ × ℤ)) (z : ℂ) : ℝ :=
  1 - ∏ q ∈ S, (1 - squareBump q z)

private lemma prod_le_one_of_mem_Icc {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma deriv_smoothTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  have hmin : IsLocalMin Real.smoothTransition x :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [Real.smoothTransition.zero_of_nonpos hx]; exact Real.smoothTransition.nonneg y
  exact hmin.deriv_eq_zero

private lemma deriv_smoothTransition_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  have hmax : IsLocalMax Real.smoothTransition x :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [Real.smoothTransition.one_of_one_le hx]; exact Real.smoothTransition.le_one y
  exact hmax.deriv_eq_zero

private lemma exists_deriv_smoothTransition_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 C₀, le_max_left _ _, fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [deriv_smoothTransition_eq_zero_of_nonpos hx0, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [deriv_smoothTransition_eq_zero_of_one_le hx1, abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · have hle : |deriv Real.smoothTransition x| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ x ⟨hx0.le, hx1.le⟩
      exact hle.trans (le_max_right _ _)

private lemma contDiff_bump1D {a b : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (bump1D a b) := by
  unfold bump1D
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma bump1D_mem_Icc (a b x : ℝ) : 0 ≤ bump1D a b x ∧ bump1D a b x ≤ 1 := by
  unfold bump1D
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma bump1D_eq_one_of_mem {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    bump1D a b x = 1 := by
  have hd : 0 < (b - a) / 4 := by linarith
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith)), mul_one]

private lemma bump1D_eq_zero_of_not_mem {a b x : ℝ} (hab : a < b)
    (hx : x ≤ a - (b - a) / 4 ∨ b + (b - a) / 4 ≤ x) : bump1D a b x = 0 := by
  have hd : 0 < (b - a) / 4 := by linarith
  unfold bump1D
  rcases hx with h | h
  · have h1 : Real.smoothTransition ((x - (a - (b - a) / 4)) / ((b - a) / 4)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    rw [h1, zero_mul]
  · have h2 : Real.smoothTransition (((b + (b - a) / 4) - x) / ((b - a) / 4)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    rw [h2, mul_zero]

private lemma deriv_bump1D_eq_zero_of_not_mem {a b x : ℝ} (hab : a < b)
    (hx : x ≤ a - (b - a) / 4 ∨ b + (b - a) / 4 ≤ x) : deriv (bump1D a b) x = 0 := by
  set d := (b - a) / 4
  have hd : 0 < d := by dsimp [d]; linarith
  let f₁ : ℝ → ℝ := Real.smoothTransition ∘ fun t ↦ (t - (a - d)) / d
  let f₂ : ℝ → ℝ := Real.smoothTransition ∘ fun t ↦ ((b + d) - t) / d
  have hf1 : HasDerivAt f₁ (deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹) x := by
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x - (a - d)) / d))
        ((x - (a - d)) / d) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hlin : HasDerivAt (fun t ↦ (t - (a - d)) / d) (1 / d) x :=
      ((hasDerivAt_id x).sub_const _).div_const d
    simpa [f₁, one_div] using hst.comp x hlin
  have hf2 : HasDerivAt f₂ (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹)) x := by
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (((b + d) - x) / d))
        (((b + d) - x) / d) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hlin : HasDerivAt (fun t ↦ ((b + d) - t) / d) (-1 / d) x := by
      simpa using ((hasDerivAt_const x (b + d)).sub (hasDerivAt_id x)).div_const d
    simpa [f₂, neg_div, one_div] using hst.comp x hlin
  have hmul : HasDerivAt (bump1D a b)
      (deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹ * f₂ x +
        f₁ x * (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹))) x :=
    hf1.mul hf2
  rw [hmul.deriv]
  rcases hx with h | h
  · have hle : (x - (a - d)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [deriv_smoothTransition_eq_zero_of_nonpos hle,
      show f₁ x = 0 from Real.smoothTransition.zero_of_nonpos hle]
    ring
  · have hle : ((b + d) - x) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [deriv_smoothTransition_eq_zero_of_nonpos hle,
      show f₂ x = 0 from Real.smoothTransition.zero_of_nonpos hle]
    ring

private lemma abs_deriv_bump1D_le {a b x C : ℝ} (hab : a < b)
    (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C) :
    |deriv (bump1D a b) x| ≤ (8 * C) / (b - a) := by
  set d := (b - a) / 4
  have hd : 0 < d := by dsimp [d]; linarith
  let f₁ : ℝ → ℝ := Real.smoothTransition ∘ fun t ↦ (t - (a - d)) / d
  let f₂ : ℝ → ℝ := Real.smoothTransition ∘ fun t ↦ ((b + d) - t) / d
  have hf1 : HasDerivAt f₁ (deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹) x := by
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x - (a - d)) / d))
        ((x - (a - d)) / d) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hlin : HasDerivAt (fun t ↦ (t - (a - d)) / d) (1 / d) x :=
      ((hasDerivAt_id x).sub_const _).div_const d
    simpa [f₁, one_div] using hst.comp x hlin
  have hf2 : HasDerivAt f₂ (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹)) x := by
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (((b + d) - x) / d))
        (((b + d) - x) / d) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hlin : HasDerivAt (fun t ↦ ((b + d) - t) / d) (-1 / d) x := by
      simpa using ((hasDerivAt_const x (b + d)).sub (hasDerivAt_id x)).div_const d
    simpa [f₂, neg_div, one_div] using hst.comp x hlin
  have hmul : HasDerivAt (bump1D a b)
      (deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹ * f₂ x +
        f₁ x * (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹))) x :=
    hf1.mul hf2
  rw [hmul.deriv]
  have h1 : |deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹ * f₂ x| ≤ C * d⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd),
      abs_of_nonneg (show 0 ≤ f₂ x from Real.smoothTransition.nonneg _)]
    have hle1 : f₂ x ≤ 1 := Real.smoothTransition.le_one _
    have hleC := hC ((x - (a - d)) / d)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hleC
    calc |deriv Real.smoothTransition ((x - (a - d)) / d)| * d⁻¹ * f₂ x
        ≤ (C * d⁻¹) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hleC (inv_pos.mpr hd).le)
          hle1 (Real.smoothTransition.nonneg _) (by positivity)
      _ = C * d⁻¹ := mul_one _
  have h2 : |f₁ x * (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹))| ≤ C * d⁻¹ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hd),
      abs_of_nonneg (show 0 ≤ f₁ x from Real.smoothTransition.nonneg _)]
    have hle1 : f₁ x ≤ 1 := Real.smoothTransition.le_one _
    have hleC := hC (((b + d) - x) / d)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hleC
    calc f₁ x * (|deriv Real.smoothTransition (((b + d) - x) / d)| * d⁻¹)
        ≤ 1 * (C * d⁻¹) := mul_le_mul hle1 (mul_le_mul_of_nonneg_right hleC (inv_pos.mpr hd).le)
          (by positivity) zero_le_one
      _ = C * d⁻¹ := one_mul _
  have htri : |deriv Real.smoothTransition ((x - (a - d)) / d) * d⁻¹ * f₂ x +
      f₁ x * (deriv Real.smoothTransition (((b + d) - x) / d) * (-d⁻¹))| ≤ 2 * (C * d⁻¹) :=
    (abs_add_le _ _).trans (by linarith)
  have heq : 2 * (C * d⁻¹) = (8 * C) / (b - a) := by
    dsimp [d]; field_simp; ring
  linarith

public lemma contDiff_squareBump (q : ℕ × ℤ × ℤ) : ContDiff ℝ (⊤ : ℕ∞) (squareBump q) := by
  unfold squareBump
  exact (contDiff_bump1D.comp Complex.reCLM.contDiff).mul
    (contDiff_bump1D.comp Complex.imCLM.contDiff)

public lemma contDiff_collarCutoff (S : Finset (ℕ × ℤ × ℤ)) :
    ContDiff ℝ (⊤ : ℕ∞) (collarCutoff S) := by
  classical
  unfold collarCutoff
  refine contDiff_const.sub ?_
  induction S using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ q ∈ insert a s, (1 - squareBump q z)) =
        fun z ↦ (1 - squareBump a z) * ∏ q ∈ s, (1 - squareBump q z) := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (contDiff_const.sub (contDiff_squareBump a)).mul ih

public lemma squareBump_mem_Icc (q : ℕ × ℤ × ℤ) (z : ℂ) :
    0 ≤ squareBump q z ∧ squareBump q z ≤ 1 := by
  unfold squareBump
  have h1 := bump1D_mem_Icc ((q.2.1 : ℝ) * dyadicSide q.1)
    (((q.2.1 : ℝ) + 1) * dyadicSide q.1) z.re
  have h2 := bump1D_mem_Icc ((q.2.2 : ℝ) * dyadicSide q.1)
    (((q.2.2 : ℝ) + 1) * dyadicSide q.1) z.im
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

public lemma collarCutoff_mem_Icc (S : Finset (ℕ × ℤ × ℤ)) (z : ℂ) :
    0 ≤ collarCutoff S z ∧ collarCutoff S z ≤ 1 := by
  unfold collarCutoff
  have h0 : 0 ≤ ∏ q ∈ S, (1 - squareBump q z) :=
    Finset.prod_nonneg fun q _ ↦ sub_nonneg.mpr (squareBump_mem_Icc q z).2
  have h1 : ∏ q ∈ S, (1 - squareBump q z) ≤ 1 :=
    prod_le_one_of_mem_Icc S (fun q ↦ 1 - squareBump q z)
      (fun q _ ↦ sub_nonneg.mpr (squareBump_mem_Icc q z).2)
      (fun q _ ↦ sub_le_self _ (squareBump_mem_Icc q z).1)
  exact ⟨by linarith, by linarith⟩

public lemma collarCutoff_eq_one_of_mem {S : Finset (ℕ × ℤ × ℤ)} {q : ℕ × ℤ × ℤ} (hq : q ∈ S)
    {z : ℂ} (hz : z ∈ dyadicSquare q.1 q.2) : collarCutoff S z = 1 := by
  have hs := dyadicSide_pos q.1
  have hab1 : (q.2.1 : ℝ) * dyadicSide q.1 < ((q.2.1 : ℝ) + 1) * dyadicSide q.1 := by nlinarith
  have hab2 : (q.2.2 : ℝ) * dyadicSide q.1 < ((q.2.2 : ℝ) + 1) * dyadicSide q.1 := by nlinarith
  have hb : squareBump q z = 1 := by
    unfold squareBump
    rw [bump1D_eq_one_of_mem hab1 hz.1 hz.2.1, bump1D_eq_one_of_mem hab2 hz.2.2.1 hz.2.2.2,
      mul_one]
  unfold collarCutoff
  rw [Finset.prod_eq_zero hq (by rw [hb, sub_self]), sub_zero]

public lemma collarCutoff_eq_zero_of_not_mem {S : Finset (ℕ × ℤ × ℤ)} {z : ℂ}
    (hz : ∀ q ∈ S, z ∉ dyadicDilateQuarter q.1 q.2) : collarCutoff S z = 0 := by
  unfold collarCutoff
  have hprod : ∏ q ∈ S, (1 - squareBump q z) = 1 := by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hs := dyadicSide_pos q.1
    have hnot := hz q hq
    have hsub1 : ((q.2.1 : ℝ) + 1) * dyadicSide q.1 - (q.2.1 : ℝ) * dyadicSide q.1 =
        dyadicSide q.1 := by ring
    have hsub2 : ((q.2.2 : ℝ) + 1) * dyadicSide q.1 - (q.2.2 : ℝ) * dyadicSide q.1 =
        dyadicSide q.1 := by ring
    have hab1 : (q.2.1 : ℝ) * dyadicSide q.1 < ((q.2.1 : ℝ) + 1) * dyadicSide q.1 := by linarith
    have hab2 : (q.2.2 : ℝ) * dyadicSide q.1 < ((q.2.2 : ℝ) + 1) * dyadicSide q.1 := by linarith
    have hzero : squareBump q z = 0 := by
      unfold squareBump
      by_cases hx : z.re ≤ (q.2.1 : ℝ) * dyadicSide q.1 - dyadicSide q.1 / 4 ∨
          ((q.2.1 : ℝ) + 1) * dyadicSide q.1 + dyadicSide q.1 / 4 ≤ z.re
      · rw [bump1D_eq_zero_of_not_mem hab1 (by rwa [hsub1]), zero_mul]
      · push Not at hx
        have hy : z.im ≤ (q.2.2 : ℝ) * dyadicSide q.1 - dyadicSide q.1 / 4 ∨
            ((q.2.2 : ℝ) + 1) * dyadicSide q.1 + dyadicSide q.1 / 4 ≤ z.im := by
          by_contra hy; push Not at hy
          exact hnot ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        rw [bump1D_eq_zero_of_not_mem hab2 (by rwa [hsub2]), mul_zero]
    rw [hzero, sub_zero]
  rw [hprod, sub_self]

private lemma hasFDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℂ → ℝ) (f' : ι → ℂ →L[ℝ] ℝ) {z : ℂ} (hf : ∀ i ∈ S, HasFDerivAt (f i) (f' i) z) :
    HasFDerivAt (fun w ↦ ∏ i ∈ S, f i w)
      (∑ i ∈ S, (∏ j ∈ S.erase i, f j z) • f' i) z := by
  induction S using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) z
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun w ↦ ∏ i ∈ insert a s, f i w) =
        fun w ↦ f a w * ∏ i ∈ s, f i w := by ext w; exact Finset.prod_insert ha
    rw [hprod]
    convert hfa.mul hfs using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_smul]

/-- Universal gradient bound `‖fderiv ℝ (collarCutoff S) z‖ ≤ C * 2^m / (1 - ‖z‖)` for any finite
`W_m`-family `S` and `z ∈ ball 0 1`. -/
public theorem exists_norm_fderiv_collarCutoff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (S : Finset (ℕ × ℤ × ℤ)),
      (∀ q ∈ S, IsWhitneySub m q.1 q.2) →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖fderiv ℝ (collarCutoff S) z‖ ≤ C * (2 : ℝ) ^ m / (1 - ‖z‖) := by
  classical
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_deriv_smoothTransition_bound
  refine ⟨75 * (16 * C₀) * 34, by positivity, fun m S hS z hz ↦ ?_⟩
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  let f : (ℕ × ℤ × ℤ) → ℂ → ℝ := fun q w ↦ 1 - squareBump q w
  have hf_diff : ∀ q ∈ S, DifferentiableAt ℝ (f q) z := fun q _ ↦
    ((contDiff_const.sub (contDiff_squareBump q)).differentiable (by simp) z)
  have hprod_deriv := hasFDerivAt_finset_prod S f (fun q ↦ fderiv ℝ (f q) z)
    (fun q hq ↦ (hf_diff q hq).hasFDerivAt)
  have hcut_deriv : HasFDerivAt (collarCutoff S)
      (-(∑ q ∈ S, (∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z)) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hprod_deriv
    have heq : ((fun _ : ℂ ↦ (1 : ℝ)) - fun w ↦ ∏ q ∈ S, f q w) = collarCutoff S := rfl
    simpa [heq] using h1
  rw [hcut_deriv.fderiv, norm_neg]
  have hfd_f_eq : ∀ q : ℕ × ℤ × ℤ, fderiv ℝ (f q) z = -fderiv ℝ (squareBump q) z := fun q ↦ by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).sub
      ((contDiff_squareBump q).differentiable (by simp) z).hasFDerivAt
    have heq : ((fun _ : ℂ ↦ (1 : ℝ)) - squareBump q) = f q := rfl
    simpa [heq] using h1.fderiv
  have hfd_sb : ∀ q : ℕ × ℤ × ℤ,
      fderiv ℝ (squareBump q) z =
        bump1D ((q.2.1 : ℝ) * dyadicSide q.1) (((q.2.1 : ℝ) + 1) * dyadicSide q.1) z.re •
          (deriv (bump1D ((q.2.2 : ℝ) * dyadicSide q.1) (((q.2.2 : ℝ) + 1) * dyadicSide q.1))
            z.im • Complex.imCLM) +
        bump1D ((q.2.2 : ℝ) * dyadicSide q.1) (((q.2.2 : ℝ) + 1) * dyadicSide q.1) z.im •
          (deriv (bump1D ((q.2.1 : ℝ) * dyadicSide q.1) (((q.2.1 : ℝ) + 1) * dyadicSide q.1))
            z.re • Complex.reCLM) := fun q ↦ by
    set a₁ := (q.2.1 : ℝ) * dyadicSide q.1
    set b₁ := ((q.2.1 : ℝ) + 1) * dyadicSide q.1
    set a₂ := (q.2.2 : ℝ) * dyadicSide q.1
    set b₂ := ((q.2.2 : ℝ) + 1) * dyadicSide q.1
    have hg1 : HasFDerivAt (fun w : ℂ ↦ bump1D a₁ b₁ w.re)
        (deriv (bump1D a₁ b₁) z.re • Complex.reCLM) z := by
      have hd1 : HasDerivAt (bump1D a₁ b₁) (deriv (bump1D a₁ b₁) z.re) z.re :=
        ((contDiff_bump1D (a := a₁) (b := b₁)).differentiable (by simp) z.re).hasDerivAt
      have h1 := hd1.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
      have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv (bump1D a₁ b₁) z.re) ∘L
          Complex.reCLM = deriv (bump1D a₁ b₁) z.re • Complex.reCLM := by
        ext w; simp [mul_comm]
      rw [heq] at h1
      exact h1
    have hg2 : HasFDerivAt (fun w : ℂ ↦ bump1D a₂ b₂ w.im)
        (deriv (bump1D a₂ b₂) z.im • Complex.imCLM) z := by
      have hd2 : HasDerivAt (bump1D a₂ b₂) (deriv (bump1D a₂ b₂) z.im) z.im :=
        ((contDiff_bump1D (a := a₂) (b := b₂)).differentiable (by simp) z.im).hasDerivAt
      have h2 := hd2.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
      have heq : ContinuousLinearMap.toSpanSingleton ℝ (deriv (bump1D a₂ b₂) z.im) ∘L
          Complex.imCLM = deriv (bump1D a₂ b₂) z.im • Complex.imCLM := by
        ext w; simp [mul_comm]
      rw [heq] at h2
      exact h2
    have hsb := hg1.mul hg2
    have heq : ((fun w : ℂ ↦ bump1D a₁ b₁ w.re) * fun w : ℂ ↦ bump1D a₂ b₂ w.im) =
        squareBump q := rfl
    rw [heq] at hsb
    exact hsb.fderiv
  let A := S.filter fun q ↦ z ∈ dyadicDilateQuarter q.1 q.2
  have hzero_out : ∀ q ∈ S, q ∉ A → fderiv ℝ (f q) z = 0 := by
    intro q hq hqA
    have hnot : z ∉ dyadicDilateQuarter q.1 q.2 := fun h ↦ hqA (Finset.mem_filter.mpr ⟨hq, h⟩)
    rw [hfd_f_eq q, neg_eq_zero, hfd_sb q]
    set a₁ := (q.2.1 : ℝ) * dyadicSide q.1
    set b₁ := ((q.2.1 : ℝ) + 1) * dyadicSide q.1
    set a₂ := (q.2.2 : ℝ) * dyadicSide q.1
    set b₂ := ((q.2.2 : ℝ) + 1) * dyadicSide q.1
    have hs := dyadicSide_pos q.1
    have hsub1 : b₁ - a₁ = dyadicSide q.1 := by dsimp [a₁, b₁]; ring
    have hsub2 : b₂ - a₂ = dyadicSide q.1 := by dsimp [a₂, b₂]; ring
    by_cases hx : z.re ≤ a₁ - (b₁ - a₁) / 4 ∨ b₁ + (b₁ - a₁) / 4 ≤ z.re
    · rw [bump1D_eq_zero_of_not_mem (by linarith) hx,
        deriv_bump1D_eq_zero_of_not_mem (by linarith) hx]
      simp
    · push Not at hx
      have hy : z.im ≤ a₂ - (b₂ - a₂) / 4 ∨ b₂ + (b₂ - a₂) / 4 ≤ z.im := by
        by_contra hy; push Not at hy
        exact hnot ⟨by dsimp [a₁, b₁] at hx; nlinarith, by dsimp [a₁, b₁] at hx; nlinarith,
          by dsimp [a₂, b₂] at hy; nlinarith, by dsimp [a₂, b₂] at hy; nlinarith⟩
      rw [bump1D_eq_zero_of_not_mem (by linarith) hy,
        deriv_bump1D_eq_zero_of_not_mem (by linarith) hy]
      simp
  have hsum_eq : (∑ q ∈ S, (∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z) =
      ∑ q ∈ A, (∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqS hqA ↦ ?_
    rw [hzero_out q hqS hqA, smul_zero]
  rw [hsum_eq]
  have hterm : ∀ q ∈ A,
      ‖(∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z‖ ≤
        (16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖) := by
    intro q hqA
    obtain ⟨hqS, hqdil⟩ := Finset.mem_filter.mp hqA
    have hprod_le : |∏ r ∈ S.erase q, f r z| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (squareBump_mem_Icc r z).2)]
      exact prod_le_one_of_mem_Icc (S.erase q) (fun r ↦ f r z)
        (fun r _ ↦ sub_nonneg.mpr (squareBump_mem_Icc r z).2)
        (fun r _ ↦ sub_le_self _ (squareBump_mem_Icc r z).1)
    have hfd_norm : ‖fderiv ℝ (f q) z‖ ≤ (16 * C₀) / dyadicSide q.1 := by
      rw [hfd_f_eq q, norm_neg, hfd_sb q]
      set a₁ := (q.2.1 : ℝ) * dyadicSide q.1
      set b₁ := ((q.2.1 : ℝ) + 1) * dyadicSide q.1
      set a₂ := (q.2.2 : ℝ) * dyadicSide q.1
      set b₂ := ((q.2.2 : ℝ) + 1) * dyadicSide q.1
      have hs := dyadicSide_pos q.1
      have hsub1 : b₁ - a₁ = dyadicSide q.1 := by dsimp [a₁, b₁]; ring
      have hsub2 : b₂ - a₂ = dyadicSide q.1 := by dsimp [a₂, b₂]; ring
      have hre_n : ‖Complex.reCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm w
      have him_n : ‖Complex.imCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
          simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm w
      have hd1 : |deriv (bump1D a₁ b₁) z.re| ≤ 8 * C₀ / dyadicSide q.1 := by
        rw [← hsub1]; exact abs_deriv_bump1D_le (by linarith) hC₀
      have hd2 : |deriv (bump1D a₂ b₂) z.im| ≤ 8 * C₀ / dyadicSide q.1 := by
        rw [← hsub2]; exact abs_deriv_bump1D_le (by linarith) hC₀
      have hb1 := bump1D_mem_Icc a₁ b₁ z.re
      have hb2 := bump1D_mem_Icc a₂ b₂ z.im
      have hb1_le : bump1D a₁ b₁ z.re ≤ 1 := hb1.2
      have hb2_le : bump1D a₂ b₂ z.im ≤ 1 := hb2.2
      calc ‖bump1D a₁ b₁ z.re • (deriv (bump1D a₂ b₂) z.im • Complex.imCLM) +
            bump1D a₂ b₂ z.im • (deriv (bump1D a₁ b₁) z.re • Complex.reCLM)‖
          ≤ ‖bump1D a₁ b₁ z.re • (deriv (bump1D a₂ b₂) z.im • Complex.imCLM)‖ +
            ‖bump1D a₂ b₂ z.im • (deriv (bump1D a₁ b₁) z.re • Complex.reCLM)‖ := norm_add_le _ _
        _ = |bump1D a₁ b₁ z.re| * (|deriv (bump1D a₂ b₂) z.im| * ‖Complex.imCLM‖) +
            |bump1D a₂ b₂ z.im| * (|deriv (bump1D a₁ b₁) z.re| * ‖Complex.reCLM‖) := by
              simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (8 * C₀ / dyadicSide q.1 * 1) + 1 * (8 * C₀ / dyadicSide q.1 * 1) := by
              rw [abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
              gcongr
        _ = 16 * C₀ / dyadicSide q.1 := by ring
    obtain ⟨n_z, p_z, hsub_z, hz_sq⟩ := exists_isWhitneySub_mem m hz
    have htouch := isWhitneySub_touch_of_mem_dilateQuarter (hS q hqS) hsub_z hqdil hz_sq
    have hlev := isWhitneySub_adj_level (hS q hqS) hsub_z htouch
    have hside_ge : dyadicSide n_z ≤ 2 * dyadicSide q.1 := by
      rcases le_total q.1 n_z with h | h
      · exact (dyadicSide_anti h).trans (by linarith [dyadicSide_pos q.1])
      · have hle : q.1 ≤ n_z + 1 := hlev.1
        rcases eq_or_lt_of_le h with rfl | hlt
        · linarith [dyadicSide_pos q.1]
        · have heq : q.1 = n_z + 1 := by omega
          rw [heq, dyadicSide_succ]; linarith [dyadicSide_pos n_z]
    have hdist_le : 1 - ‖z‖ ≤ 34 * (2 : ℝ) ^ m * dyadicSide q.1 := by
      have h1 := (isWhitneySub_bounds hsub_z hz_sq).2
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      nlinarith
    have hinv : 1 / dyadicSide q.1 ≤ 34 * (2 : ℝ) ^ m / (1 - ‖z‖) := by
      rw [div_le_div_iff₀ (dyadicSide_pos q.1) h1z]; linarith
    calc ‖(∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z‖
        = |∏ r ∈ S.erase q, f r z| * ‖fderiv ℝ (f q) z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (16 * C₀ / dyadicSide q.1) := by gcongr
      _ = (16 * C₀) * (1 / dyadicSide q.1) := by ring
      _ ≤ (16 * C₀) * (34 * (2 : ℝ) ^ m / (1 - ‖z‖)) := by gcongr
      _ = (16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖) := by ring
  have hcard : (A.card : ℝ) ≤ 75 := by
    exact_mod_cast card_filter_mem_dilateQuarter_le hS hz (fun q hq ↦ Finset.mem_filter.mp hq)
  calc ‖∑ q ∈ A, (∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z‖
      ≤ ∑ q ∈ A, ‖(∏ r ∈ S.erase q, f r z) • fderiv ℝ (f q) z‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ A, ((16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖)) := Finset.sum_le_sum hterm
    _ = (A.card : ℝ) * ((16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 75 * ((16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 75 * (16 * C₀) * 34 * (2 : ℝ) ^ m / (1 - ‖z‖) := by ring

end Complex
