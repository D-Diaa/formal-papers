/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potentially Optimal Partitions in Lipschitz Global Optimization

Theory of Jones–Perttunen–Stuckman (1993) potentially optimal partitioned cells for DIRECT-style
Lipschitz global optimization, developed in natural generality over arbitrary index types `ι`
(with `[Fintype ι]` where finite maxima/minima are formed), real cell objective values
`val : ι → ℝ`, and cell sizes / half-diameters `size : ι → ℝ`.

Given a partition indexed by `ι` with cell values `val i` and cell sizes `size i`, a reference
minimum value `fMin`, and a relative improvement tolerance `ε`, cell `j` is *potentially optimal*
if there exists a positive Lipschitz constant `L > 0` such that the affine lower bound
`val j - L * size j` lies below `val i - L * size i` for every cell `i` and also meets the
sufficient-decrease threshold `fMin - ε * |fMin|`.

This module establishes:
- Pairwise secant slopes (`PaperLib.LipschitzOpt.pairSlope`), relative-improvement lower slope
  bounds (`PaperLib.LipschitzOpt.improvementSlopeBound`), and strict size partitions
  (`PaperLib.LipschitzOpt.shorterCells`, `PaperLib.LipschitzOpt.longerCells`).
- The potentially optimal cell predicates (`PaperLib.LipschitzOpt.IsPotentiallyOptimalWith`,
  `PaperLib.LipschitzOpt.IsPotentiallyOptimal`), reindexing equivalence, tolerance monotonicity,
  and positive multiplicative scaling invariance (both for general `fMin` and for the finite
  minimum `Finset.univ.inf'`).
- Exact secant slope-envelope `iff` characterizations, both for a fixed `L > 0` and after
  eliminating `L` across all three partition regimes (both shorter and longer cells nonempty,
  no shorter cells, and no longer cells).
- The critical translation shift (`PaperLib.LipschitzOpt.criticalTranslationShift`), exact
  algebraic slope decomposition, nonnegativity for potentially optimal cells, strict breakdown of
  potential optimality under constant objective shifts `val + δ` exceeding
  `criticalTranslationShift / ε`, and the exact `iff` threshold characterization on finite
  partitions.
- One-dimensional subinterval specialization
  (`PaperLib.LipschitzOpt.IsPotentiallyOptimalSubintervalWith`,
  `PaperLib.LipschitzOpt.IsPotentiallyOptimalSubinterval`) evaluated at `midpoint ℝ (a i) (b i)`
  with half-length `(b i - a i) / 2`.
- Concrete non-vacuity, non-tautology, and translation-breakdown witnesses on `Fin 2`.

## Main declarations

- `PaperLib.LipschitzOpt.pairSlope`, `PaperLib.LipschitzOpt.improvementSlopeBound`,
  `PaperLib.LipschitzOpt.shorterCells`, `PaperLib.LipschitzOpt.longerCells`,
  `PaperLib.LipschitzOpt.exists_min_pairSlope_of_lt`:
  secant slopes, relative-improvement slope bounds, and strict size partitions.
- `PaperLib.LipschitzOpt.IsPotentiallyOptimalWith`, `PaperLib.LipschitzOpt.IsPotentiallyOptimal`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_comp_equiv_iff`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_const_mul_iff`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_const_mul_inf'_iff`:
  potentially optimal cell predicates and invariance properties.
- `PaperLib.LipschitzOpt.val_le_of_isPotentiallyOptimal_of_size_eq`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimalWith_iff_slope_bounds`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_iff_slope_bounds`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_iff_sup'_inf'`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_iff_inf'_of_shorter_empty`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_iff_of_longer_empty`:
  secant slope-envelope characterizations.
- `PaperLib.LipschitzOpt.criticalTranslationShift`,
  `PaperLib.LipschitzOpt.div_add_criticalTranslationShift_div_eq`,
  `PaperLib.LipschitzOpt.criticalTranslationShift_nonneg_of_isPotentiallyOptimal`,
  `PaperLib.LipschitzOpt.pairSlope_lt_improvementSlopeBound_add_const`,
  `PaperLib.LipschitzOpt.not_isPotentiallyOptimal_add_const`,
  `PaperLib.LipschitzOpt.not_isPotentiallyOptimal_add_const_of_isPotentiallyOptimal`,
  `PaperLib.LipschitzOpt.isPotentiallyOptimal_add_const_iff`:
  critical translation shift and translation-shift breakdown.
- `PaperLib.LipschitzOpt.IsPotentiallyOptimalSubintervalWith`,
  `PaperLib.LipschitzOpt.IsPotentiallyOptimalSubinterval`,
  `PaperLib.LipschitzOpt.not_isPotentiallyOptimalSubinterval_add_const`:
  one-dimensional subinterval specialization.
- `PaperLib.LipschitzOpt.exists_isPotentiallyOptimal_fin2`,
  `PaperLib.LipschitzOpt.exists_not_isPotentiallyOptimal_fin2`,
  `PaperLib.LipschitzOpt.exists_isPotentiallyOptimal_and_not_add_const_fin2`,
  `PaperLib.LipschitzOpt.exists_isPotentiallyOptimalSubinterval_and_not_add_const_fin2`:
  concrete `Fin 2` witnesses.
-/

public section

namespace PaperLib.LipschitzOpt

section SlopesAndPartitions

variable {ι ι' : Type*}

/-- Pairwise secant slope `(val i - val j) / (size i - size j)` between cells `j` and `i` in the
`(size, val)` diagram. -/
noncomputable def pairSlope (val size : ι → ℝ) (j i : ι) : ℝ :=
  (val i - val j) / (size i - size j)

theorem pairSlope_def (val size : ι → ℝ) :
    pairSlope val size = fun j i ↦ (val i - val j) / (size i - size j) := by
  rfl

@[simp, grind =]
theorem pairSlope_apply (val size : ι → ℝ) (j i : ι) :
    pairSlope val size j i = (val i - val j) / (size i - size j) := by
  rfl

/-- The pairwise secant slope of a cell with itself vanishes. -/
theorem pairSlope_self (val size : ι → ℝ) (j : ι) :
    pairSlope val size j j = 0 := by
  simp [pairSlope_apply]

/-- The pairwise secant slope is symmetric in the two cell indices. -/
theorem pairSlope_comm (val size : ι → ℝ) (i j : ι) :
    pairSlope val size i j = pairSlope val size j i := by
  simp only [pairSlope_apply]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Adding a constant shift `δ` to all cell values leaves every pairwise secant slope unchanged. -/
theorem pairSlope_add_const (val size : ι → ℝ) (δ : ℝ) (j i : ι) :
    pairSlope (fun k ↦ val k + δ) size j i = pairSlope val size j i := by
  simp only [pairSlope_apply, add_sub_add_right_eq_sub]

/-- Scaling all cell values by `s` scales every pairwise secant slope by `s`. -/
theorem pairSlope_const_mul (val size : ι → ℝ) (s : ℝ) (j i : ι) :
    pairSlope (fun k ↦ s * val k) size j i = s * pairSlope val size j i := by
  simp only [pairSlope_apply]
  ring

/-- Reindexing cell values and sizes by a map `f` composes with `pairSlope`. -/
theorem pairSlope_comp (val size : ι → ℝ) (f : ι' → ι) (j i : ι') :
    pairSlope (val ∘ f) (size ∘ f) j i = pairSlope val size (f j) (f i) := by
  rfl

/-- Relative-improvement lower slope bound `(val j - fMin + ε * |fMin|) / size j` required for
cell `j` to achieve a decrease of at least `ε * |fMin|` below `fMin`. -/
noncomputable def improvementSlopeBound (val size : ι → ℝ) (fMin ε : ℝ) (j : ι) : ℝ :=
  (val j - fMin + ε * |fMin|) / size j

theorem improvementSlopeBound_def (val size : ι → ℝ) (fMin ε : ℝ) :
    improvementSlopeBound val size fMin ε =
      fun j ↦ (val j - fMin + ε * |fMin|) / size j := by
  rfl

@[simp, grind =]
theorem improvementSlopeBound_apply (val size : ι → ℝ) (fMin ε : ℝ) (j : ι) :
    improvementSlopeBound val size fMin ε j = (val j - fMin + ε * |fMin|) / size j := by
  rfl

/-- Under positive cell size, `fMin ≤ val j`, and nonnegative tolerance `ε`, the improvement
slope bound is nonnegative. -/
theorem improvementSlopeBound_nonneg {val size : ι → ℝ} {fMin ε : ℝ} {j : ι}
    (hsize : 0 < size j) (hmin : fMin ≤ val j) (hε : 0 ≤ ε) :
    0 ≤ improvementSlopeBound val size fMin ε j := by
  rw [improvementSlopeBound_apply]
  have hnum : 0 ≤ val j - fMin + ε * |fMin| := by
    have h1 : 0 ≤ val j - fMin := sub_nonneg.mpr hmin
    have h2 : 0 ≤ ε * |fMin| := mul_nonneg hε (abs_nonneg fMin)
    linarith
  exact div_nonneg hnum hsize.le

/-- Under positive cell size, `fMin ≤ val j`, positive tolerance `ε`, and nonzero `fMin`, the
improvement slope bound is strictly positive. -/
theorem improvementSlopeBound_pos {val size : ι → ℝ} {fMin ε : ℝ} {j : ι}
    (hsize : 0 < size j) (hmin : fMin ≤ val j) (hε : 0 < ε) (hfMin : fMin ≠ 0) :
    0 < improvementSlopeBound val size fMin ε j := by
  rw [improvementSlopeBound_apply]
  have hnum : 0 < val j - fMin + ε * |fMin| := by
    have h1 : 0 ≤ val j - fMin := sub_nonneg.mpr hmin
    have h2 : 0 < ε * |fMin| := mul_pos hε (abs_pos.mpr hfMin)
    linarith
  exact div_pos hnum hsize

/-- When `0 ≤ fMin` and `0 ≤ fMin + δ`, shifting cell values and `fMin` by `δ` shifts the
improvement slope bound by `ε * δ / size j`. -/
theorem improvementSlopeBound_add_const_of_add_nonneg {val size : ι → ℝ} {fMin ε δ : ℝ} {j : ι}
    (hfMin : 0 ≤ fMin) (hsum : 0 ≤ fMin + δ) :
    improvementSlopeBound (fun i ↦ val i + δ) size (fMin + δ) ε j =
      improvementSlopeBound val size fMin ε j + ε * δ / size j := by
  simp only [improvementSlopeBound_apply, abs_of_nonneg hfMin, abs_of_nonneg hsum]
  ring

/-- When `0 ≤ fMin` and `0 ≤ δ`, shifting cell values and `fMin` by `δ` shifts the improvement
slope bound by `ε * δ / size j`. -/
theorem improvementSlopeBound_add_const_of_nonneg {val size : ι → ℝ} {fMin ε δ : ℝ} {j : ι}
    (hfMin : 0 ≤ fMin) (hδ : 0 ≤ δ) :
    improvementSlopeBound (fun i ↦ val i + δ) size (fMin + δ) ε j =
      improvementSlopeBound val size fMin ε j + ε * δ / size j :=
  improvementSlopeBound_add_const_of_add_nonneg hfMin (add_nonneg hfMin hδ)

/-- Multiplying cell values and `fMin` by a positive scalar `s` scales the improvement slope bound
by `s`. -/
theorem improvementSlopeBound_const_mul_of_pos {val size : ι → ℝ} {fMin ε s : ℝ} {j : ι}
    (hs : 0 < s) :
    improvementSlopeBound (fun i ↦ s * val i) size (s * fMin) ε j =
      s * improvementSlopeBound val size fMin ε j := by
  simp only [improvementSlopeBound_apply, abs_mul, abs_of_pos hs]
  ring

/-- Finite set of cells strictly smaller than cell `j` (`size i < size j`). -/
noncomputable def shorterCells [Fintype ι] (size : ι → ℝ) (j : ι) : Finset ι :=
  @Finset.filter ι (fun i ↦ size i < size j) (Classical.decPred _) Finset.univ

theorem shorterCells_def [Fintype ι] (size : ι → ℝ) (j : ι) :
    shorterCells size j =
      @Finset.filter ι (fun i ↦ size i < size j) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_shorterCells_iff [Fintype ι] (size : ι → ℝ) (j i : ι) :
    i ∈ shorterCells size j ↔ size i < size j := by
  simp [shorterCells_def]

/-- Cell `j` does not belong to `shorterCells size j`. -/
theorem not_mem_shorterCells_self [Fintype ι] (size : ι → ℝ) (j : ι) :
    j ∉ shorterCells size j := by
  simp

/-- Nonemptiness of `shorterCells size j` is equivalent to the existence of a strictly smaller
cell. -/
theorem nonempty_shorterCells_iff [Fintype ι] (size : ι → ℝ) (j : ι) :
    (shorterCells size j).Nonempty ↔ ∃ i, size i < size j := by
  simp [Finset.Nonempty]

/-- Finite set of cells strictly larger than cell `j` (`size j < size i`). -/
noncomputable def longerCells [Fintype ι] (size : ι → ℝ) (j : ι) : Finset ι :=
  @Finset.filter ι (fun i ↦ size j < size i) (Classical.decPred _) Finset.univ

theorem longerCells_def [Fintype ι] (size : ι → ℝ) (j : ι) :
    longerCells size j =
      @Finset.filter ι (fun i ↦ size j < size i) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_longerCells_iff [Fintype ι] (size : ι → ℝ) (j i : ι) :
    i ∈ longerCells size j ↔ size j < size i := by
  simp [longerCells_def]

/-- Cell `j` does not belong to `longerCells size j`. -/
theorem not_mem_longerCells_self [Fintype ι] (size : ι → ℝ) (j : ι) :
    j ∉ longerCells size j := by
  simp

/-- Nonemptiness of `longerCells size j` is equivalent to the existence of a strictly larger
cell. -/
theorem nonempty_longerCells_iff [Fintype ι] (size : ι → ℝ) (j : ι) :
    (longerCells size j).Nonempty ↔ ∃ i, size j < size i := by
  simp [Finset.Nonempty]

/-- Whenever `longerCells size j` is nonempty, the minimum pairwise secant slope over strictly
larger cells is attained at some `iPlus ∈ longerCells size j`. -/
theorem exists_min_pairSlope_of_lt [Fintype ι] (val size : ι → ℝ) (j : ι)
    (hlong : (longerCells size j).Nonempty) :
    ∃ iPlus ∈ longerCells size j,
      (longerCells size j).inf' hlong (pairSlope val size j) = pairSlope val size j iPlus := by
  rcases Finset.exists_mem_eq_inf' hlong (pairSlope val size j) with ⟨iPlus, hiPlus, hEq⟩
  exact ⟨iPlus, hiPlus, hEq⟩

/-- Whenever `shorterCells size j` is nonempty, the maximum pairwise secant slope over strictly
smaller cells is attained at some `iMinus ∈ shorterCells size j`. -/
theorem exists_max_pairSlope_of_lt [Fintype ι] (val size : ι → ℝ) (j : ι)
    (hshort : (shorterCells size j).Nonempty) :
    ∃ iMinus ∈ shorterCells size j,
      (shorterCells size j).sup' hshort (pairSlope val size j) = pairSlope val size j iMinus := by
  rcases Finset.exists_mem_eq_sup' hshort (pairSlope val size j) with ⟨iMinus, hiMinus, hEq⟩
  exact ⟨iMinus, hiMinus, hEq⟩

end SlopesAndPartitions

section PotentiallyOptimal

variable {ι ι' : Type*}

/-- Jones–Perttunen–Stuckman (1993) potential-optimality witness predicate: cell `j` is
potentially optimal with positive Lipschitz constant `L` relative to reference minimum `fMin` and
improvement tolerance `ε`. -/
def IsPotentiallyOptimalWith (val size : ι → ℝ) (fMin ε L : ℝ) (j : ι) : Prop :=
  0 < L ∧
    (∀ i, val j - L * size j ≤ val i - L * size i) ∧
    val j - L * size j ≤ fMin - ε * |fMin|

@[grind =]
theorem isPotentiallyOptimalWith_iff (val size : ι → ℝ) (fMin ε L : ℝ) (j : ι) :
    IsPotentiallyOptimalWith val size fMin ε L j ↔
      0 < L ∧
        (∀ i, val j - L * size j ≤ val i - L * size i) ∧
        val j - L * size j ≤ fMin - ε * |fMin| :=
  Iff.rfl

/-- Jones–Perttunen–Stuckman (1993) potentially optimal cell predicate: there exists a positive
Lipschitz constant `L > 0` witnessing `IsPotentiallyOptimalWith val size fMin ε L j`. -/
def IsPotentiallyOptimal (val size : ι → ℝ) (fMin ε : ℝ) (j : ι) : Prop :=
  ∃ L : ℝ, IsPotentiallyOptimalWith val size fMin ε L j

@[grind =]
theorem isPotentiallyOptimal_iff (val size : ι → ℝ) (fMin ε : ℝ) (j : ι) :
    IsPotentiallyOptimal val size fMin ε j ↔
      ∃ L : ℝ, IsPotentiallyOptimalWith val size fMin ε L j :=
  Iff.rfl

/-- Potential optimality with a fixed Lipschitz constant is invariant under reindexing by an
equivalence `e : ι' ≃ ι`. -/
theorem isPotentiallyOptimalWith_comp_equiv_iff (e : ι' ≃ ι) (val size : ι → ℝ)
    (fMin ε L : ℝ) (j : ι') :
    IsPotentiallyOptimalWith (val ∘ e) (size ∘ e) fMin ε L j ↔
      IsPotentiallyOptimalWith val size fMin ε L (e j) := by
  simp only [isPotentiallyOptimalWith_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Potential optimality is invariant under reindexing by an equivalence `e : ι' ≃ ι`. -/
theorem isPotentiallyOptimal_comp_equiv_iff (e : ι' ≃ ι) (val size : ι → ℝ)
    (fMin ε : ℝ) (j : ι') :
    IsPotentiallyOptimal (val ∘ e) (size ∘ e) fMin ε j ↔
      IsPotentiallyOptimal val size fMin ε (e j) := by
  simp only [isPotentiallyOptimal_iff]
  exact exists_congr fun L ↦ isPotentiallyOptimalWith_comp_equiv_iff e val size fMin ε L j

/-- Potential optimality with a fixed Lipschitz constant is antitone in the relative improvement
tolerance `ε`. -/
theorem isPotentiallyOptimalWith_mono_ε {val size : ι → ℝ} {fMin ε₁ ε₂ L : ℝ} {j : ι}
    (hε : ε₁ ≤ ε₂) (h : IsPotentiallyOptimalWith val size fMin ε₂ L j) :
    IsPotentiallyOptimalWith val size fMin ε₁ L j := by
  rcases h with ⟨hL, hdom, himp⟩
  refine ⟨hL, hdom, ?_⟩
  have hmul : ε₁ * |fMin| ≤ ε₂ * |fMin| := mul_le_mul_of_nonneg_right hε (abs_nonneg fMin)
  linarith

/-- Potential optimality is antitone in the relative improvement tolerance `ε`. -/
theorem isPotentiallyOptimal_mono_ε {val size : ι → ℝ} {fMin ε₁ ε₂ : ℝ} {j : ι}
    (hε : ε₁ ≤ ε₂) (h : IsPotentiallyOptimal val size fMin ε₂ j) :
    IsPotentiallyOptimal val size fMin ε₁ j :=
  let ⟨L, hL⟩ := h
  ⟨L, isPotentiallyOptimalWith_mono_ε hε hL⟩

/-- Positive multiplicative scaling of cell values, `fMin`, and the Lipschitz constant preserves
`IsPotentiallyOptimalWith`. -/
theorem isPotentiallyOptimalWith_const_mul_iff {val size : ι → ℝ} {fMin ε L s : ℝ} {j : ι}
    (hs : 0 < s) :
    IsPotentiallyOptimalWith (fun i ↦ s * val i) size (s * fMin) ε (s * L) j ↔
      IsPotentiallyOptimalWith val size fMin ε L j := by
  simp only [isPotentiallyOptimalWith_iff, abs_mul, abs_of_pos hs]
  constructor
  · rintro ⟨hsL, hdom, himp⟩
    refine ⟨(mul_pos_iff_of_pos_left hs).mp hsL, fun i ↦ ?_, ?_⟩
    · have hi : s * (val j - L * size j) ≤ s * (val i - L * size i) := by
        linarith [hdom i]
      exact (mul_le_mul_iff_right₀ hs).mp hi
    · have hi : s * (val j - L * size j) ≤ s * (fMin - ε * |fMin|) := by
        linarith [himp]
      exact (mul_le_mul_iff_right₀ hs).mp hi
  · rintro ⟨hL, hdom, himp⟩
    refine ⟨mul_pos hs hL, fun i ↦ ?_, ?_⟩
    · have hi := mul_le_mul_of_nonneg_left (hdom i) hs.le
      linarith
    · have hi := mul_le_mul_of_nonneg_left himp hs.le
      linarith

/-- Potential optimality is invariant under scaling all cell values and `fMin` by a positive
scalar `s`. -/
theorem isPotentiallyOptimal_const_mul_iff {val size : ι → ℝ} {fMin ε s : ℝ} {j : ι}
    (hs : 0 < s) :
    IsPotentiallyOptimal (fun i ↦ s * val i) size (s * fMin) ε j ↔
      IsPotentiallyOptimal val size fMin ε j := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L / s, ?_⟩
    have hEq : s * (L / s) = L := mul_div_cancel₀ L hs.ne'
    rw [← isPotentiallyOptimalWith_const_mul_iff hs, hEq]
    exact hL
  · rintro ⟨L, hL⟩
    exact ⟨s * L, (isPotentiallyOptimalWith_const_mul_iff hs).mpr hL⟩

private theorem inf'_const_mul_eq [Fintype ι] [Nonempty ι] (val : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ s * val i) =
      s * Finset.univ.inf' Finset.univ_nonempty val := by
  apply le_antisymm
  · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty val with ⟨i₀, hi₀, hEq⟩
    rw [hEq]
    exact Finset.inf'_le (fun i ↦ s * val i) hi₀
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le val hi) hs.le

/-- Potential optimality with `fMin` equal to the finite minimum `Finset.univ.inf' ... val` is
invariant under positive multiplicative scaling of all cell values. -/
theorem isPotentiallyOptimal_const_mul_inf'_iff [Fintype ι] [Nonempty ι]
    {val size : ι → ℝ} {ε s : ℝ} {j : ι} (hs : 0 < s) :
    IsPotentiallyOptimal (fun i ↦ s * val i) size
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ s * val i)) ε j ↔
      IsPotentiallyOptimal val size (Finset.univ.inf' Finset.univ_nonempty val) ε j := by
  rw [inf'_const_mul_eq val hs]
  exact isPotentiallyOptimal_const_mul_iff hs

end PotentiallyOptimal

section SlopeEnvelope

variable {ι : Type*}

/-- Any potentially optimal cell achieves the minimum objective value among all cells of the same
size. -/
theorem val_le_of_isPotentiallyOptimal_of_size_eq {val size : ι → ℝ} {fMin ε : ℝ} {i j : ι}
    (hopt : IsPotentiallyOptimal val size fMin ε j) (heq : size i = size j) :
    val j ≤ val i := by
  rcases hopt with ⟨L, _, hdom, _⟩
  have h := hdom i
  rw [heq] at h
  linarith

/-- Exact slope-envelope characterization of `IsPotentiallyOptimalWith` for a cell of positive
size `0 < size j`. -/
theorem isPotentiallyOptimalWith_iff_slope_bounds {val size : ι → ℝ} {fMin ε L : ℝ} {j : ι}
    (hsize : 0 < size j) :
    IsPotentiallyOptimalWith val size fMin ε L j ↔
      0 < L ∧
        (∀ i, size i = size j → val j ≤ val i) ∧
        (∀ i, size i < size j → pairSlope val size j i ≤ L) ∧
        (∀ i, size j < size i → L ≤ pairSlope val size j i) ∧
        improvementSlopeBound val size fMin ε j ≤ L := by
  rw [isPotentiallyOptimalWith_iff]
  have hdom_iff :
      (∀ i, val j - L * size j ≤ val i - L * size i) ↔
        (∀ i, size i = size j → val j ≤ val i) ∧
        (∀ i, size i < size j → pairSlope val size j i ≤ L) ∧
        (∀ i, size j < size i → L ≤ pairSlope val size j i) := by
    constructor
    · intro hdom
      refine ⟨fun i heq ↦ ?_, fun i hlt ↦ ?_, fun i hgt ↦ ?_⟩
      · have h := hdom i
        rw [heq] at h
        linarith
      · have hpos : 0 < size j - size i := sub_pos.mpr hlt
        rw [pairSlope_apply, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos]
        linarith [hdom i]
      · have hpos : 0 < size i - size j := sub_pos.mpr hgt
        rw [pairSlope_apply, le_div_iff₀ hpos]
        linarith [hdom i]
    · rintro ⟨heqBranch, hltBranch, hgtBranch⟩ i
      rcases lt_trichotomy (size i) (size j) with hlt | heq | hgt
      · have hpos : 0 < size j - size i := sub_pos.mpr hlt
        have h := hltBranch i hlt
        rw [pairSlope_apply, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos] at h
        linarith
      · have h := heqBranch i heq
        rw [heq]
        linarith
      · have hpos : 0 < size i - size j := sub_pos.mpr hgt
        have h := hgtBranch i hgt
        rw [pairSlope_apply, le_div_iff₀ hpos] at h
        linarith
  have himp_iff :
      val j - L * size j ≤ fMin - ε * |fMin| ↔ improvementSlopeBound val size fMin ε j ≤ L := by
    rw [improvementSlopeBound_apply, div_le_iff₀ hsize]
    constructor <;> intro h <;> linarith
  rw [hdom_iff, himp_iff]
  tauto

/-- Exact secant slope-envelope characterization of `IsPotentiallyOptimal` on a finite partition
for a cell of positive size `0 < size j`. -/
theorem isPotentiallyOptimal_iff_slope_bounds [Finite ι] {val size : ι → ℝ} {fMin ε : ℝ} {j : ι}
    (hsize : 0 < size j) :
    IsPotentiallyOptimal val size fMin ε j ↔
      (∀ i, size i = size j → val j ≤ val i) ∧
        (∀ i₂, size j < size i₂ → 0 < pairSlope val size j i₂) ∧
        (∀ i₂, size j < size i₂ →
          improvementSlopeBound val size fMin ε j ≤ pairSlope val size j i₂) ∧
        (∀ i₁, size i₁ < size j → ∀ i₂, size j < size i₂ →
          pairSlope val size j i₁ ≤ pairSlope val size j i₂) := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨L, hL⟩
    rcases (isPotentiallyOptimalWith_iff_slope_bounds hsize).mp hL with
      ⟨hLpos, heq, hlo, hhi, himp⟩
    refine ⟨heq, fun i₂ hi₂ ↦ lt_of_lt_of_le hLpos (hhi i₂ hi₂),
      fun i₂ hi₂ ↦ le_trans himp (hhi i₂ hi₂),
      fun i₁ hi₁ i₂ hi₂ ↦ le_trans (hlo i₁ hi₁) (hhi i₂ hi₂)⟩
  · rintro ⟨heq, hpos, himp, hsep⟩
    by_cases hlong : (longerCells size j).Nonempty
    · let U : ℝ := (longerCells size j).inf' hlong (pairSlope val size j)
      rcases exists_min_pairSlope_of_lt val size j hlong with ⟨iPlus, hiPlus, hUEq⟩
      have hiPlus_gt : size j < size iPlus := (mem_longerCells_iff size j iPlus).mp hiPlus
      refine ⟨U, (isPotentiallyOptimalWith_iff_slope_bounds hsize).mpr ?_⟩
      refine ⟨?_, heq, fun i₁ hi₁ ↦ ?_, fun i₂ hi₂ ↦ ?_, ?_⟩
      · simpa only [U, hUEq] using hpos iPlus hiPlus_gt
      · simpa only [U, hUEq] using hsep i₁ hi₁ iPlus hiPlus_gt
      · exact Finset.inf'_le (pairSlope val size j) ((mem_longerCells_iff size j i₂).mpr hi₂)
      · simpa only [U, hUEq] using himp iPlus hiPlus_gt
    · have hnoLong : ∀ i₂, ¬ size j < size i₂ := fun i₂ hi₂ ↦
        hlong ⟨i₂, (mem_longerCells_iff size j i₂).mpr hi₂⟩
      by_cases hshort : (shorterCells size j).Nonempty
      · let M : ℝ := (shorterCells size j).sup' hshort (pairSlope val size j)
        let L : ℝ := max 1 (max (improvementSlopeBound val size fMin ε j) M)
        refine ⟨L, (isPotentiallyOptimalWith_iff_slope_bounds hsize).mpr ?_⟩
        refine ⟨?_, heq, fun i₁ hi₁ ↦ ?_, fun i₂ hi₂ ↦ (hnoLong i₂ hi₂).elim, ?_⟩
        · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        · have hleM : pairSlope val size j i₁ ≤ M :=
            Finset.le_sup' (pairSlope val size j) ((mem_shorterCells_iff size j i₁).mpr hi₁)
          exact le_trans hleM (le_trans (le_max_right _ _) (le_max_right _ _))
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · let L : ℝ := max 1 (improvementSlopeBound val size fMin ε j)
        refine ⟨L, (isPotentiallyOptimalWith_iff_slope_bounds hsize).mpr ?_⟩
        refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), heq, fun i₁ hi₁ ↦ ?_,
          fun i₂ hi₂ ↦ (hnoLong i₂ hi₂).elim, le_max_right _ _⟩
        exact (hshort ⟨i₁, (mem_shorterCells_iff size j i₁).mpr hi₁⟩).elim

/-- `Finset.sup'`/`Finset.inf'` slope-envelope characterization when both `shorterCells size j`
and `longerCells size j` are nonempty. -/
theorem isPotentiallyOptimal_iff_sup'_inf' [Fintype ι] {val size : ι → ℝ} {fMin ε : ℝ} {j : ι}
    (hsize : 0 < size j)
    (hshort : (shorterCells size j).Nonempty)
    (hlong : (longerCells size j).Nonempty) :
    IsPotentiallyOptimal val size fMin ε j ↔
      (∀ i, size i = size j → val j ≤ val i) ∧
        0 < (longerCells size j).inf' hlong (pairSlope val size j) ∧
        improvementSlopeBound val size fMin ε j ≤
          (longerCells size j).inf' hlong (pairSlope val size j) ∧
        (shorterCells size j).sup' hshort (pairSlope val size j) ≤
          (longerCells size j).inf' hlong (pairSlope val size j) := by
  rw [isPotentiallyOptimal_iff_slope_bounds hsize, Finset.lt_inf'_iff, Finset.le_inf'_iff,
    Finset.sup'_le_iff]
  simp only [mem_longerCells_iff, mem_shorterCells_iff, Finset.le_inf'_iff]

/-- `Finset.inf'` slope-envelope characterization when `shorterCells size j = ∅` and
`longerCells size j` is nonempty. -/
theorem isPotentiallyOptimal_iff_inf'_of_shorter_empty [Fintype ι] {val size : ι → ℝ}
    {fMin ε : ℝ} {j : ι} (hsize : 0 < size j)
    (hshort : shorterCells size j = ∅)
    (hlong : (longerCells size j).Nonempty) :
    IsPotentiallyOptimal val size fMin ε j ↔
      (∀ i, size i = size j → val j ≤ val i) ∧
        0 < (longerCells size j).inf' hlong (pairSlope val size j) ∧
        improvementSlopeBound val size fMin ε j ≤
          (longerCells size j).inf' hlong (pairSlope val size j) := by
  rw [isPotentiallyOptimal_iff_slope_bounds hsize, Finset.lt_inf'_iff, Finset.le_inf'_iff]
  simp only [mem_longerCells_iff]
  have hnoShort : ∀ i₁, ¬ size i₁ < size j := fun i₁ hi₁ ↦ by
    have hmem : i₁ ∈ shorterCells size j := (mem_shorterCells_iff size j i₁).mpr hi₁
    rw [hshort] at hmem
    exact Finset.notMem_empty i₁ hmem
  constructor
  · rintro ⟨heq, hpos, himp, _⟩
    exact ⟨heq, hpos, himp⟩
  · rintro ⟨heq, hpos, himp⟩
    exact ⟨heq, hpos, himp, fun i₁ hi₁ ↦ (hnoShort i₁ hi₁).elim⟩

/-- Characterization of potential optimality for a largest-size cell (`longerCells size j = ∅`)
of positive size: it is potentially optimal if and only if it minimizes `val` among all cells of
the same size. -/
theorem isPotentiallyOptimal_iff_of_longer_empty [Fintype ι] {val size : ι → ℝ}
    {fMin ε : ℝ} {j : ι} (hsize : 0 < size j) (hlong : longerCells size j = ∅) :
    IsPotentiallyOptimal val size fMin ε j ↔
      ∀ i, size i = size j → val j ≤ val i := by
  rw [isPotentiallyOptimal_iff_slope_bounds hsize]
  have hnoLong : ∀ i₂, ¬ size j < size i₂ := fun i₂ hi₂ ↦ by
    have hmem : i₂ ∈ longerCells size j := (mem_longerCells_iff size j i₂).mpr hi₂
    rw [hlong] at hmem
    exact Finset.notMem_empty i₂ hmem
  constructor
  · intro h
    exact h.1
  · intro heq
    exact ⟨heq, fun i₂ hi₂ ↦ (hnoLong i₂ hi₂).elim, fun i₂ hi₂ ↦ (hnoLong i₂ hi₂).elim,
      fun _ _ i₂ hi₂ ↦ (hnoLong i₂ hi₂).elim⟩

end SlopeEnvelope

section TranslationBreakdown

variable {ι : Type*}

/-- Critical numerator threshold `Δ` governing when adding a constant shift `δ` destroys potential
optimality of cell `j` against a strictly larger cell `iPlus`: when `0 ≤ fMin`, `0 < ε`, and
`δ > criticalTranslationShift val size fMin ε j iPlus / ε`, the shifted improvement slope bound
exceeds the invariant secant slope `pairSlope val size j iPlus`. -/
noncomputable def criticalTranslationShift (val size : ι → ℝ) (fMin ε : ℝ) (j iPlus : ι) : ℝ :=
  (val iPlus - val j) * (size j / (size iPlus - size j)) - val j + (1 - ε) * fMin

theorem criticalTranslationShift_def (val size : ι → ℝ) (fMin ε : ℝ) :
    criticalTranslationShift val size fMin ε =
      fun j iPlus ↦
        (val iPlus - val j) * (size j / (size iPlus - size j)) - val j + (1 - ε) * fMin := by
  rfl

@[simp, grind =]
theorem criticalTranslationShift_apply (val size : ι → ℝ) (fMin ε : ℝ) (j iPlus : ι) :
    criticalTranslationShift val size fMin ε j iPlus =
      (val iPlus - val j) * (size j / (size iPlus - size j)) - val j + (1 - ε) * fMin := by
  rfl

/-- `criticalTranslationShift` is invariant under multiplying all cell sizes by a nonzero
constant `c`. -/
theorem criticalTranslationShift_size_const_mul (val size : ι → ℝ) {c : ℝ} (hc : c ≠ 0)
    (fMin ε : ℝ) (j iPlus : ι) :
    criticalTranslationShift val (fun i ↦ c * size i) fMin ε j iPlus =
      criticalTranslationShift val size fMin ε j iPlus := by
  simp only [criticalTranslationShift_apply]
  have hdiv : c * size j / (c * size iPlus - c * size j) = size j / (size iPlus - size j) := by
    rw [← mul_sub, mul_div_mul_left _ _ hc]
  rw [hdiv]

/-- Exact algebraic identity decomposing `pairSlope val size j iPlus` via
`criticalTranslationShift`. -/
theorem div_add_criticalTranslationShift_div_eq {val size : ι → ℝ} {fMin ε : ℝ} {j iPlus : ι}
    (hsize : size j ≠ 0) (hne : size iPlus ≠ size j) :
    (val j - fMin) / size j +
        (ε * fMin + criticalTranslationShift val size fMin ε j iPlus) / size j =
      pairSlope val size j iPlus := by
  have hdiff : size iPlus - size j ≠ 0 := sub_ne_zero.mpr hne
  simp only [criticalTranslationShift_apply, pairSlope_apply]
  field_simp [hsize, hdiff]
  ring

/-- When `0 ≤ fMin`, the secant slope `pairSlope val size j iPlus` equals the improvement slope
bound plus `criticalTranslationShift / size j`. -/
theorem pairSlope_eq_improvementSlopeBound_add_shift_div {val size : ι → ℝ} {fMin : ℝ} (ε : ℝ)
    {j iPlus : ι} (hsize : size j ≠ 0) (hne : size iPlus ≠ size j) (hfMin : 0 ≤ fMin) :
    pairSlope val size j iPlus =
      improvementSlopeBound val size fMin ε j +
        criticalTranslationShift val size fMin ε j iPlus / size j := by
  rw [← div_add_criticalTranslationShift_div_eq (fMin := fMin) (ε := ε) hsize hne]
  simp only [improvementSlopeBound_apply, abs_of_nonneg hfMin]
  ring

/-- For a potentially optimal cell `j` of positive size with `0 ≤ fMin`, the critical translation
shift relative to every strictly larger cell `iPlus` is nonnegative. -/
theorem criticalTranslationShift_nonneg_of_isPotentiallyOptimal {val size : ι → ℝ} {fMin ε : ℝ}
    {j iPlus : ι} (hsize : 0 < size j) (hgt : size j < size iPlus) (hfMin : 0 ≤ fMin)
    (hopt : IsPotentiallyOptimal val size fMin ε j) :
    0 ≤ criticalTranslationShift val size fMin ε j iPlus := by
  rcases hopt with ⟨L, hL⟩
  rcases (isPotentiallyOptimalWith_iff_slope_bounds hsize).mp hL with ⟨_, _, _, hhi, himp⟩
  have hle : improvementSlopeBound val size fMin ε j ≤ pairSlope val size j iPlus :=
    le_trans himp (hhi iPlus hgt)
  rw [pairSlope_eq_improvementSlopeBound_add_shift_div ε hsize.ne' hgt.ne' hfMin] at hle
  have hdiv : 0 ≤ criticalTranslationShift val size fMin ε j iPlus / size j :=
    le_of_add_le_add_left (a := improvementSlopeBound val size fMin ε j) (by simpa using hle)
  exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ (not_le_of_gt hsize h.2).elim)

/-- Shifting `val` and `fMin` by `δ > criticalTranslationShift / ε` forces the shifted
improvement slope bound strictly above the invariant secant slope `pairSlope val size j iPlus`. -/
theorem pairSlope_lt_improvementSlopeBound_add_const {val size : ι → ℝ} {fMin ε δ : ℝ}
    {j iPlus : ι} (hsize : 0 < size j) (hgt : size j < size iPlus)
    (hfMin : 0 ≤ fMin) (hε : 0 < ε) (hsum : 0 ≤ fMin + δ)
    (hδ : criticalTranslationShift val size fMin ε j iPlus / ε < δ) :
    pairSlope val size j iPlus <
      improvementSlopeBound (fun i ↦ val i + δ) size (fMin + δ) ε j := by
  rw [pairSlope_eq_improvementSlopeBound_add_shift_div ε hsize.ne' hgt.ne' hfMin,
    improvementSlopeBound_add_const_of_add_nonneg hfMin hsum]
  have hmul : criticalTranslationShift val size fMin ε j iPlus < ε * δ := by
    have h := (div_lt_iff₀ hε).mp hδ
    linarith
  have hdiv : criticalTranslationShift val size fMin ε j iPlus / size j < ε * δ / size j :=
    div_lt_div_of_pos_right hmul hsize
  exact add_lt_add_right hdiv _

/-- Any constant objective shift `δ > criticalTranslationShift / ε` (with `0 ≤ fMin + δ`)
destroys potential optimality of cell `j` against a strictly larger cell `iPlus`. -/
theorem not_isPotentiallyOptimal_add_const {val size : ι → ℝ} {fMin ε δ : ℝ} {j iPlus : ι}
    (hsize : 0 < size j) (hgt : size j < size iPlus)
    (hfMin : 0 ≤ fMin) (hε : 0 < ε) (hsum : 0 ≤ fMin + δ)
    (hδ : criticalTranslationShift val size fMin ε j iPlus / ε < δ) :
    ¬ IsPotentiallyOptimal (fun i ↦ val i + δ) size (fMin + δ) ε j := by
  intro hopt
  rcases hopt with ⟨L, hL⟩
  rcases (isPotentiallyOptimalWith_iff_slope_bounds hsize).mp hL with ⟨_, _, _, hhi, himp⟩
  have hle : improvementSlopeBound (fun i ↦ val i + δ) size (fMin + δ) ε j ≤
      pairSlope val size j iPlus := by
    have h := le_trans himp (hhi iPlus hgt)
    rwa [pairSlope_add_const] at h
  exact not_lt_of_ge hle
    (pairSlope_lt_improvementSlopeBound_add_const hsize hgt hfMin hε hsum hδ)

/-- If cell `j` of positive size is initially potentially optimal with `0 ≤ fMin`, `0 < ε`, and
`size j < size iPlus`, then every shift `δ > criticalTranslationShift / ε` is strictly positive
and destroys potential optimality of cell `j`. -/
theorem not_isPotentiallyOptimal_add_const_of_isPotentiallyOptimal {val size : ι → ℝ}
    {fMin ε δ : ℝ} {j iPlus : ι} (hsize : 0 < size j) (hgt : size j < size iPlus)
    (hfMin : 0 ≤ fMin) (hε : 0 < ε) (hopt : IsPotentiallyOptimal val size fMin ε j)
    (hδ : criticalTranslationShift val size fMin ε j iPlus / ε < δ) :
    0 < δ ∧ ¬ IsPotentiallyOptimal (fun i ↦ val i + δ) size (fMin + δ) ε j := by
  have hcrit : 0 ≤ criticalTranslationShift val size fMin ε j iPlus :=
    criticalTranslationShift_nonneg_of_isPotentiallyOptimal hsize hgt hfMin hopt
  have hδpos : 0 < δ := lt_of_le_of_lt (div_nonneg hcrit hε.le) hδ
  have hsum : 0 ≤ fMin + δ := add_nonneg hfMin hδpos.le
  exact ⟨hδpos, not_isPotentiallyOptimal_add_const hsize hgt hfMin hε hsum hδ⟩

/-- Exact threshold characterization of translation survival on a finite partition: when cell `j`
of positive size is initially potentially optimal with `0 ≤ fMin`, `0 < ε`, and `0 ≤ fMin + δ`,
cell `j` remains potentially optimal after shifting by `δ` if and only if
`δ ≤ criticalTranslationShift val size fMin ε j iPlus / ε` for every strictly larger cell
`iPlus`. -/
theorem isPotentiallyOptimal_add_const_iff [Finite ι] {val size : ι → ℝ} {fMin ε δ : ℝ} {j : ι}
    (hsize : 0 < size j) (hfMin : 0 ≤ fMin) (hε : 0 < ε) (hsum : 0 ≤ fMin + δ)
    (hopt : IsPotentiallyOptimal val size fMin ε j) :
    IsPotentiallyOptimal (fun i ↦ val i + δ) size (fMin + δ) ε j ↔
      ∀ iPlus, size j < size iPlus →
        δ ≤ criticalTranslationShift val size fMin ε j iPlus / ε := by
  rcases (isPotentiallyOptimal_iff_slope_bounds hsize).mp hopt with ⟨heq, hpos, _, hsep⟩
  rw [isPotentiallyOptimal_iff_slope_bounds hsize]
  constructor
  · intro h iPlus hgt
    have himp := h.2.2.1 iPlus hgt
    rw [pairSlope_add_const,
      pairSlope_eq_improvementSlopeBound_add_shift_div ε hsize.ne' hgt.ne' hfMin,
      improvementSlopeBound_add_const_of_add_nonneg hfMin hsum] at himp
    have hdiv : ε * δ / size j ≤
        criticalTranslationShift val size fMin ε j iPlus / size j :=
      le_of_add_le_add_left himp
    have hmul : δ * ε ≤ criticalTranslationShift val size fMin ε j iPlus := by
      have h' := (div_le_div_iff_of_pos_right hsize).mp hdiv
      linarith
    exact (le_div_iff₀ hε).mpr hmul
  · intro hbound
    refine ⟨fun i hi ↦ add_le_add_left (heq i hi) δ,
      fun i₂ hi₂ ↦ by rw [pairSlope_add_const]; exact hpos i₂ hi₂,
      fun i₂ hi₂ ↦ ?_,
      fun i₁ hi₁ i₂ hi₂ ↦ by
        rw [pairSlope_add_const, pairSlope_add_const]
        exact hsep i₁ hi₁ i₂ hi₂⟩
    rw [pairSlope_add_const,
      pairSlope_eq_improvementSlopeBound_add_shift_div ε hsize.ne' hi₂.ne' hfMin,
      improvementSlopeBound_add_const_of_add_nonneg hfMin hsum]
    have hmul : ε * δ ≤ criticalTranslationShift val size fMin ε j i₂ := by
      have h' := (le_div_iff₀ hε).mp (hbound i₂ hi₂)
      linarith
    have hdiv : ε * δ / size j ≤ criticalTranslationShift val size fMin ε j i₂ / size j :=
      div_le_div_of_nonneg_right hmul hsize.le
    exact add_le_add_right hdiv _

end TranslationBreakdown

section SubintervalSpecialization

variable {ι : Type*}

/-- One-dimensional subinterval specialization of `IsPotentiallyOptimalWith`, evaluating `f` at
each subinterval midpoint `midpoint ℝ (a i) (b i)` with cell half-length `(b i - a i) / 2`. -/
def IsPotentiallyOptimalSubintervalWith (f : ℝ → ℝ) (a b : ι → ℝ) (fMin ε L : ℝ) (j : ι) : Prop :=
  IsPotentiallyOptimalWith
    (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε L j

@[simp, grind =]
theorem isPotentiallyOptimalSubintervalWith_iff (f : ℝ → ℝ) (a b : ι → ℝ)
    (fMin ε L : ℝ) (j : ι) :
    IsPotentiallyOptimalSubintervalWith f a b fMin ε L j ↔
      IsPotentiallyOptimalWith
        (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε L j :=
  Iff.rfl

/-- One-dimensional subinterval specialization of `IsPotentiallyOptimal`, evaluating `f` at each
subinterval midpoint `midpoint ℝ (a i) (b i)` with cell half-length `(b i - a i) / 2`. -/
def IsPotentiallyOptimalSubinterval (f : ℝ → ℝ) (a b : ι → ℝ) (fMin ε : ℝ) (j : ι) : Prop :=
  IsPotentiallyOptimal
    (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε j

@[simp, grind =]
theorem isPotentiallyOptimalSubinterval_iff (f : ℝ → ℝ) (a b : ι → ℝ) (fMin ε : ℝ) (j : ι) :
    IsPotentiallyOptimalSubinterval f a b fMin ε j ↔
      IsPotentiallyOptimal
        (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε j :=
  Iff.rfl

/-- Positive multiplicative scaling of a 1D objective `f` and `fMin` preserves potential optimality
of subintervals. -/
theorem isPotentiallyOptimalSubinterval_const_mul_iff {f : ℝ → ℝ} {a b : ι → ℝ}
    {fMin ε s : ℝ} {j : ι} (hs : 0 < s) :
    IsPotentiallyOptimalSubinterval (fun x ↦ s * f x) a b (s * fMin) ε j ↔
      IsPotentiallyOptimalSubinterval f a b fMin ε j :=
  isPotentiallyOptimal_const_mul_iff hs

/-- Shifting a 1D objective `f` and `fMin` by `δ` exceeding the critical translation shift ratio
destroys potential optimality of subinterval `[a j, b j]` against a strictly longer subinterval
`[a iPlus, b iPlus]`. -/
theorem not_isPotentiallyOptimalSubinterval_add_const {f : ℝ → ℝ} {a b : ι → ℝ}
    {fMin ε δ : ℝ} {j iPlus : ι} (hpos : a j < b j)
    (hlen : b j - a j < b iPlus - a iPlus)
    (hfMin : 0 ≤ fMin) (hε : 0 < ε) (hsum : 0 ≤ fMin + δ)
    (hδ : criticalTranslationShift
      (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε j iPlus / ε < δ) :
    ¬ IsPotentiallyOptimalSubinterval (fun x ↦ f x + δ) a b (fMin + δ) ε j := by
  have hsize : 0 < (b j - a j) / 2 := by linarith
  have hgt : (b j - a j) / 2 < (b iPlus - a iPlus) / 2 := by linarith
  exact not_isPotentiallyOptimal_add_const hsize hgt hfMin hε hsum hδ

/-- If subinterval `[a j, b j]` (with `a j < b j`) is initially potentially optimal for `f` with
`0 ≤ fMin`, `0 < ε`, and a strictly longer subinterval `[a iPlus, b iPlus]`, then any shift `δ`
exceeding the critical translation shift ratio is positive and destroys potential optimality. -/
theorem not_isPotentiallyOptimalSubinterval_add_const_of_opt {f : ℝ → ℝ} {a b : ι → ℝ}
    {fMin ε δ : ℝ} {j iPlus : ι} (hpos : a j < b j)
    (hlen : b j - a j < b iPlus - a iPlus)
    (hfMin : 0 ≤ fMin) (hε : 0 < ε)
    (hopt : IsPotentiallyOptimalSubinterval f a b fMin ε j)
    (hδ : criticalTranslationShift
      (fun i ↦ f (midpoint ℝ (a i) (b i))) (fun i ↦ (b i - a i) / 2) fMin ε j iPlus / ε < δ) :
    0 < δ ∧ ¬ IsPotentiallyOptimalSubinterval (fun x ↦ f x + δ) a b (fMin + δ) ε j := by
  have hsize : 0 < (b j - a j) / 2 := by linarith
  have hgt : (b j - a j) / 2 < (b iPlus - a iPlus) / 2 := by linarith
  exact not_isPotentiallyOptimal_add_const_of_isPotentiallyOptimal
    hsize hgt hfMin hε hopt hδ

end SubintervalSpecialization

section Witnesses

/-- Non-vacuity witness on `Fin 2`: cell `0` of `(val, size) = (![1, 3], ![1, 2])` is potentially
optimal with `fMin = 1`, `ε = 1 / 2`, and `L = 1`. -/
theorem exists_isPotentiallyOptimal_fin2 :
    ∃ (val size : Fin 2 → ℝ) (fMin ε : ℝ) (j : Fin 2),
      IsPotentiallyOptimal val size fMin ε j := by
  refine ⟨![1, 3], ![1, 2], 1, 1 / 2, 0, 1, ?_⟩
  refine ⟨by norm_num, fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- Non-tautology witness on `Fin 2`: cell `0` of `(val, size) = (![2, 1], ![1, 1])` fails
potential optimality for any `fMin` and `ε` because cell `1` has the same size and a strictly
smaller objective value. -/
theorem exists_not_isPotentiallyOptimal_fin2 :
    ∃ (val size : Fin 2 → ℝ) (fMin ε : ℝ) (j : Fin 2),
      ¬ IsPotentiallyOptimal val size fMin ε j := by
  refine ⟨![2, 1], ![1, 1], 1, 1 / 2, 0, fun hopt ↦ ?_⟩
  have hle : (![2, 1] : Fin 2 → ℝ) 0 ≤ (![2, 1] : Fin 2 → ℝ) 1 :=
    val_le_of_isPotentiallyOptimal_of_size_eq hopt (by norm_num)
  norm_num at hle

/-- Translation-breakdown witness on `Fin 2`: cell `0` of `(![1, 3], ![1, 2])` is potentially
optimal at `fMin = 1`, `ε = 1 / 2`, yet loses potential optimality after adding `δ = 4`. -/
theorem exists_isPotentiallyOptimal_and_not_add_const_fin2 :
    ∃ (val size : Fin 2 → ℝ) (fMin ε δ : ℝ) (j : Fin 2),
      0 < ε ∧ 0 < δ ∧
        IsPotentiallyOptimal val size fMin ε j ∧
        ¬ IsPotentiallyOptimal (fun i ↦ val i + δ) size (fMin + δ) ε j := by
  refine ⟨![1, 3], ![1, 2], 1, 1 / 2, 4, 0, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨1, by norm_num, fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> norm_num
  · refine not_isPotentiallyOptimal_add_const (iPlus := (1 : Fin 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp [criticalTranslationShift_apply]
    norm_num

/-- One-dimensional subinterval translation-breakdown witness on `Fin 2`: for `f x = 2 * x - 1`
on subintervals `[0, 2]` and `[0, 4]`, subinterval `0` is potentially optimal at `fMin = 1`,
`ε = 1 / 2`, yet loses potential optimality after shifting `f` by `δ = 4`. -/
theorem exists_isPotentiallyOptimalSubinterval_and_not_add_const_fin2 :
    ∃ (f : ℝ → ℝ) (a b : Fin 2 → ℝ) (fMin ε δ : ℝ) (j : Fin 2),
      (∀ i, a i < b i) ∧ 0 < ε ∧ 0 < δ ∧
        IsPotentiallyOptimalSubinterval f a b fMin ε j ∧
        ¬ IsPotentiallyOptimalSubinterval (fun x ↦ f x + δ) a b (fMin + δ) ε j := by
  refine ⟨fun x ↦ 2 * x - 1, ![0, 0], ![2, 4], 1, 1 / 2, 4, 0, ?_, by norm_num, by norm_num,
    ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · refine ⟨1, by norm_num, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [midpoint_eq_smul_add]; norm_num
    · simp [midpoint_eq_smul_add]
      norm_num
  · refine not_isPotentiallyOptimalSubinterval_add_const (iPlus := (1 : Fin 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp [criticalTranslationShift_apply, midpoint_eq_smul_add]
    norm_num

end Witnesses

end PaperLib.LipschitzOpt
