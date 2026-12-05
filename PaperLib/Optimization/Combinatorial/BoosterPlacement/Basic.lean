module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Operating-Window Booster Placement and Terminal Pressure Pinning

Domain-agnostic optimization infrastructure for multi-span operating-window booster placement,
piecewise-linear sawtooth corridor pressure profiles, additive network segment decomposition, and
terminal inlet-controlled pressure pinning over non-monotone terrain profiles.

## Main declarations

- `PaperLib.Optimization.BoosterPlacement.boosterSpan`,
  `PaperLib.Optimization.BoosterPlacement.IsFeasibleBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.canonicalDropPartition`,
  `PaperLib.Optimization.BoosterPlacement.isFeasibleBoosterCount_iff_capacity`,
  `PaperLib.Optimization.BoosterPlacement.not_isFeasibleBoosterCount_of_drop_gt`,
  `PaperLib.Optimization.BoosterPlacement.minBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.isLeast_minBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.minBoosterCount_eq_zero_iff`,
  `PaperLib.Optimization.BoosterPlacement.minBoosterCount_mono_totalDrop`,
  `PaperLib.Optimization.BoosterPlacement.minBoosterCount_anti_pSet`,
  `PaperLib.Optimization.BoosterPlacement.minBoosterCount_mono_pMin`.
- `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_strictAntiOn`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_zero_eq_pInit`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_succ_zero_eq_pSet`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_min_at_one`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_mem_Icc`,
  `PaperLib.Optimization.BoosterPlacement.sawtoothSpanPot_balance`.
- `PaperLib.Optimization.BoosterPlacement.networkBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.networkBoosterCount_le_of_feasible`,
  `PaperLib.Optimization.BoosterPlacement.isLeast_networkBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.networkBoosterCount_mono_totalDrop`,
  `PaperLib.Optimization.BoosterPlacement.networkBoosterCount_anti_pSet`.
- `PaperLib.Optimization.BoosterPlacement.elevationFrictionDrop`,
  `PaperLib.Optimization.BoosterPlacement.terminalPinnedPot`,
  `PaperLib.Optimization.BoosterPlacement.IsTerminalInletFeasible`,
  `PaperLib.Optimization.BoosterPlacement.terminalPinnedPot_at_end`,
  `PaperLib.Optimization.BoosterPlacement.le_pInCtrl_of_isTerminalInletFeasible`,
  `PaperLib.Optimization.BoosterPlacement.pMin_lt_pInCtrl_of_isTerminalInletFeasible`,
  `PaperLib.Optimization.BoosterPlacement.isTerminalInletFeasible_mono_window`,
  `PaperLib.Optimization.BoosterPlacement.isTerminalInletFeasible_iff_bounds`.
- `PaperLib.Optimization.BoosterPlacement.exists_isFeasibleBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.exists_not_isFeasibleBoosterCount`,
  `PaperLib.Optimization.BoosterPlacement.exists_isTerminalInletFeasible`,
  `PaperLib.Optimization.BoosterPlacement.exists_not_isTerminalInletFeasible`.
-/

public section

open Set

namespace PaperLib.Optimization.BoosterPlacement

/-! ### 1. Operating-window booster feasibility and minimum booster count -/

section BoosterFeasibility

/-- Usable pressure drop across a single booster span from discharge setpoint `pSet` down to
`pMin`. -/
@[expose] def boosterSpan (pMin pSet : ℝ) : ℝ := pSet - pMin

theorem boosterSpan_def (pMin pSet : ℝ) : boosterSpan pMin pSet = pSet - pMin := rfl

@[simp, grind =] theorem boosterSpan_self (p : ℝ) : boosterSpan p p = 0 := sub_self p

@[simp, grind =] theorem boosterSpan_pos_iff (pMin pSet : ℝ) :
    0 < boosterSpan pMin pSet ↔ pMin < pSet := sub_pos

@[simp, grind =] theorem boosterSpan_nonneg_iff (pMin pSet : ℝ) :
    0 ≤ boosterSpan pMin pSet ↔ pMin ≤ pSet := sub_nonneg

@[simp, grind =] theorem boosterSpan_add_const (pMin pSet c : ℝ) :
    boosterSpan (pMin + c) (pSet + c) = boosterSpan pMin pSet := by
  simp only [boosterSpan_def]; ring

theorem boosterSpan_mul (s pMin pSet : ℝ) :
    boosterSpan (s * pMin) (s * pSet) = s * boosterSpan pMin pSet := by
  simp only [boosterSpan_def]; ring

theorem boosterSpan_mono_right {pMin pSet₁ pSet₂ : ℝ} (h : pSet₁ ≤ pSet₂) :
    boosterSpan pMin pSet₁ ≤ boosterSpan pMin pSet₂ := sub_le_sub_right h pMin

theorem boosterSpan_anti_left {pMin₁ pMin₂ pSet : ℝ} (h : pMin₁ ≤ pMin₂) :
    boosterSpan pMin₂ pSet ≤ boosterSpan pMin₁ pSet := sub_le_sub_left h pSet

/-- Constructive multi-span feasibility of placing `k` booster stations with discharge setpoint
`pSet` inside `[pMin, pMax]` for inlet pressure `pInit` and total pressure drop `totalDrop`. -/
def IsFeasibleBoosterCount (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ) : Prop :=
  pInit ∈ Icc pMin pMax ∧ pSet ∈ Icc pMin pMax ∧
  ∃ d : Fin (k + 1) → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i = totalDrop) ∧
    pMin ≤ pInit - d 0 ∧ ∀ i : Fin k, pMin ≤ pSet - d i.succ

theorem isFeasibleBoosterCount_def (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k ↔
      pInit ∈ Icc pMin pMax ∧ pSet ∈ Icc pMin pMax ∧
      ∃ d : Fin (k + 1) → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i = totalDrop) ∧
        pMin ≤ pInit - d 0 ∧ ∀ i : Fin k, pMin ≤ pSet - d i.succ := Iff.rfl

@[grind =] theorem isFeasibleBoosterCount_iff (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k ↔
      pInit ∈ Icc pMin pMax ∧ pSet ∈ Icc pMin pMax ∧
      ∃ d : Fin (k + 1) → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i = totalDrop) ∧
        pMin ≤ pInit - d 0 ∧ ∀ i : Fin k, pMin ≤ pSet - d i.succ := Iff.rfl

/-- Canonical greedy-initial / uniform-tail drop partition across `k + 1` spans. -/
@[expose] noncomputable def canonicalDropPartition (pMin pInit totalDrop : ℝ) (k : ℕ) :
    Fin (k + 1) → ℝ :=
  Fin.cases (min totalDrop (pInit - pMin))
    (fun _ ↦ (totalDrop - min totalDrop (pInit - pMin)) / (k : ℝ))

theorem canonicalDropPartition_def (pMin pInit totalDrop : ℝ) (k : ℕ) :
    canonicalDropPartition pMin pInit totalDrop k =
      Fin.cases (min totalDrop (pInit - pMin))
        (fun _ ↦ (totalDrop - min totalDrop (pInit - pMin)) / (k : ℝ)) := rfl

@[simp, grind =] theorem canonicalDropPartition_zero (pMin pInit totalDrop : ℝ) (k : ℕ) :
    canonicalDropPartition pMin pInit totalDrop k 0 = min totalDrop (pInit - pMin) := rfl

@[simp, grind =] theorem canonicalDropPartition_succ (pMin pInit totalDrop : ℝ) (k : ℕ)
    (i : Fin k) :
    canonicalDropPartition pMin pInit totalDrop k i.succ =
      (totalDrop - min totalDrop (pInit - pMin)) / (k : ℝ) := rfl

/-- Minimum number of booster stations required for inlet pressure `pInit`, total pressure drop
`totalDrop`, lower limit `pMin`, and discharge setpoint `pSet`. -/
@[expose] noncomputable def minBoosterCount (pMin pSet pInit totalDrop : ℝ) : ℕ :=
  ⌈(totalDrop - (pInit - pMin)) / (pSet - pMin)⌉₊

theorem minBoosterCount_def (pMin pSet pInit totalDrop : ℝ) :
    minBoosterCount pMin pSet pInit totalDrop =
      ⌈(totalDrop - (pInit - pMin)) / (pSet - pMin)⌉₊ := rfl

variable {pMin pMin' pMin₁ pMin₂ pSet pSet₁ pSet₂ pMax pMax' pInit pInit₁ pInit₂ : ℝ}
variable {totalDrop totalDrop₁ totalDrop₂ : ℝ} {k k₁ k₂ : ℕ}

theorem IsFeasibleBoosterCount.pInit_mem
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k) : pInit ∈ Icc pMin pMax := h.1

theorem IsFeasibleBoosterCount.pSet_mem
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k) : pSet ∈ Icc pMin pMax := h.2.1

/-- Any feasible booster placement requires a nonnegative total pressure drop. -/
theorem IsFeasibleBoosterCount.totalDrop_nonneg
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k) : 0 ≤ totalDrop := by
  rcases h.2.2 with ⟨d, hd_nonneg, hd_sum, _, _⟩
  rw [← hd_sum]
  exact Finset.sum_nonneg fun i _ ↦ hd_nonneg i

/-- Every feasible `k`-booster corridor obeys the aggregate capacity bound. -/
theorem IsFeasibleBoosterCount.totalDrop_le_capacity
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k) :
    totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin) := by
  rcases h.2.2 with ⟨d, _, hd_sum, hd0, hd_succ⟩
  have hsum_succ : ∑ i : Fin k, d i.succ ≤ (k : ℝ) * (pSet - pMin) := by
    calc
      ∑ i : Fin k, d i.succ ≤ ∑ _i : Fin k, (pSet - pMin) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hd_succ i]
      _ = (k : ℝ) * (pSet - pMin) := by simp; ring
  have hsplit : ∑ i : Fin (k + 1), d i = d 0 + ∑ i : Fin k, d i.succ := Fin.sum_univ_succ d
  linarith

/-- Exceeding the `k`-booster capacity bound makes `k` boosters infeasible. -/
theorem not_isFeasibleBoosterCount_of_drop_gt
    (hgt : (pInit - pMin) + (k : ℝ) * (pSet - pMin) < totalDrop) :
    ¬ IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k :=
  fun h ↦ not_le_of_gt hgt h.totalDrop_le_capacity

/-- Each span drop in `canonicalDropPartition` is nonnegative when `pMin ≤ pInit` and
`0 ≤ totalDrop`. -/
theorem canonicalDropPartition_nonneg (hInit : pMin ≤ pInit) (hDrop : 0 ≤ totalDrop)
    (i : Fin (k + 1)) : 0 ≤ canonicalDropPartition pMin pInit totalDrop k i := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · simp only [canonicalDropPartition_zero, le_min_iff]
    exact ⟨hDrop, sub_nonneg.mpr hInit⟩
  · simp only [canonicalDropPartition_succ]
    exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (Nat.cast_nonneg k)

/-- The canonical drop partition sums to `totalDrop` whenever `k ≥ 1` or
`totalDrop ≤ pInit - pMin`. -/
theorem sum_canonicalDropPartition (hCap : k = 0 → totalDrop ≤ pInit - pMin) :
    ∑ i : Fin (k + 1), canonicalDropPartition pMin pInit totalDrop k i = totalDrop := by
  rw [Fin.sum_univ_succ]
  simp only [canonicalDropPartition_zero, canonicalDropPartition_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [min_eq_left (hCap rfl)]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]; ring

/-- The canonical drop partition satisfies all span feasibility conditions under the capacity
bound. -/
theorem canonicalDropPartition_feasible_spec (hInit : pMin ≤ pInit) (hSet : pMin ≤ pSet)
    (hDrop : 0 ≤ totalDrop) (hCap : totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin)) :
    (∀ i, 0 ≤ canonicalDropPartition pMin pInit totalDrop k i) ∧
    (∑ i, canonicalDropPartition pMin pInit totalDrop k i = totalDrop) ∧
    pMin ≤ pInit - canonicalDropPartition pMin pInit totalDrop k 0 ∧
    ∀ i : Fin k, pMin ≤ pSet - canonicalDropPartition pMin pInit totalDrop k i.succ := by
  refine ⟨canonicalDropPartition_nonneg hInit hDrop,
    sum_canonicalDropPartition fun hk ↦ by subst hk; simpa using hCap, ?_, ?_⟩
  · simp only [canonicalDropPartition_zero]; linarith [min_le_right totalDrop (pInit - pMin)]
  · intro i
    simp only [canonicalDropPartition_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
    have hrem : totalDrop - min totalDrop (pInit - pMin) ≤ (k : ℝ) * (pSet - pMin) := by
      rcases le_total totalDrop (pInit - pMin) with hle | hge
      · rw [min_eq_left hle, sub_self]
        exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hSet)
      · rw [min_eq_right hge]; linarith
    have hdiv : (totalDrop - min totalDrop (pInit - pMin)) / (k : ℝ) ≤ pSet - pMin :=
      (div_le_iff₀ hk_pos).mpr (by simpa [mul_comm] using hrem)
    linarith

/-- Exact algebraic characterization of `k`-booster operating-window feasibility via the aggregate
capacity inequality. -/
theorem isFeasibleBoosterCount_iff_capacity (hInit : pInit ∈ Icc pMin pMax)
    (hSet : pSet ∈ Icc pMin pMax) (hDrop : 0 ≤ totalDrop) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k ↔
      totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin) :=
  ⟨fun h ↦ h.totalDrop_le_capacity, fun hCap ↦
    ⟨hInit, hSet, canonicalDropPartition pMin pInit totalDrop k,
      canonicalDropPartition_feasible_spec hInit.1 hSet.1 hDrop hCap⟩⟩

/-- Characterization of zero-booster feasibility. -/
theorem isFeasibleBoosterCount_zero_iff :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop 0 ↔
      pInit ∈ Icc pMin pMax ∧ pSet ∈ Icc pMin pMax ∧ 0 ≤ totalDrop ∧
        totalDrop ≤ pInit - pMin := by
  constructor
  · intro h
    exact ⟨h.pInit_mem, h.pSet_mem, h.totalDrop_nonneg, by simpa using h.totalDrop_le_capacity⟩
  · rintro ⟨hInit, hSet, hDrop, hle⟩
    rw [isFeasibleBoosterCount_iff_capacity hInit hSet hDrop]
    simpa using hle

/-- Adding extra boosters preserves operating-window feasibility. -/
theorem IsFeasibleBoosterCount.mono_k
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k₁) (hk : k₁ ≤ k₂) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k₂ := by
  rw [isFeasibleBoosterCount_iff_capacity h.pInit_mem h.pSet_mem h.totalDrop_nonneg]
  have hCap := h.totalDrop_le_capacity
  have hSpan : 0 ≤ pSet - pMin := sub_nonneg.mpr h.pSet_mem.1
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  nlinarith

/-- Widening the operating window `[pMin, pMax]` preserves booster feasibility. -/
theorem IsFeasibleBoosterCount.mono_window
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k)
    (hMin : pMin' ≤ pMin) (hMax : pMax ≤ pMax') :
    IsFeasibleBoosterCount pMin' pSet pMax' pInit totalDrop k := by
  have hInit' : pInit ∈ Icc pMin' pMax' := ⟨hMin.trans h.pInit_mem.1, h.pInit_mem.2.trans hMax⟩
  have hSet' : pSet ∈ Icc pMin' pMax' := ⟨hMin.trans h.pSet_mem.1, h.pSet_mem.2.trans hMax⟩
  rw [isFeasibleBoosterCount_iff_capacity hInit' hSet' h.totalDrop_nonneg]
  have hCap := h.totalDrop_le_capacity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Reducing a nonnegative total pressure drop preserves booster feasibility. -/
theorem IsFeasibleBoosterCount.anti_totalDrop
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop₂ k)
    (hDrop₁ : 0 ≤ totalDrop₁) (hle : totalDrop₁ ≤ totalDrop₂) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop₁ k := by
  rw [isFeasibleBoosterCount_iff_capacity h.pInit_mem h.pSet_mem hDrop₁]
  exact hle.trans h.totalDrop_le_capacity

/-- Universal inequality characterization of `minBoosterCount` for `pMin < pSet`. -/
theorem minBoosterCount_le_iff (hSpan : pMin < pSet) :
    minBoosterCount pMin pSet pInit totalDrop ≤ k ↔
      totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin) := by
  rw [minBoosterCount_def, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr hSpan)]
  constructor <;> intro h <;> linarith

/-- Strict lower-bound characterization of `minBoosterCount` for `pMin < pSet`. -/
theorem lt_minBoosterCount_iff (hSpan : pMin < pSet) :
    k < minBoosterCount pMin pSet pInit totalDrop ↔
      (pInit - pMin) + (k : ℝ) * (pSet - pMin) < totalDrop := by
  rw [← not_le, minBoosterCount_le_iff hSpan, not_le]

/-- Zero boosters are optimal iff the total pressure drop fits within `pInit - pMin`. -/
theorem minBoosterCount_eq_zero_iff (hSpan : pMin < pSet) :
    minBoosterCount pMin pSet pInit totalDrop = 0 ↔ totalDrop ≤ pInit - pMin := by
  rw [← Nat.le_zero, minBoosterCount_le_iff hSpan]; simp

/-- At least one booster is required iff the total drop strictly exceeds `pInit - pMin`. -/
theorem minBoosterCount_pos_iff (hSpan : pMin < pSet) :
    0 < minBoosterCount pMin pSet pInit totalDrop ↔ pInit - pMin < totalDrop := by
  simpa using lt_minBoosterCount_iff (pMin := pMin) (pSet := pSet) (pInit := pInit)
    (totalDrop := totalDrop) (k := 0) hSpan

/-- Equivalence between `k`-booster feasibility and `minBoosterCount ≤ k`. -/
theorem isFeasibleBoosterCount_iff_minBoosterCount_le (hSpan : pMin < pSet) (hSetMax : pSet ≤ pMax)
    (hInit : pInit ∈ Icc pMin pMax) (hDrop : 0 ≤ totalDrop) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k ↔
      minBoosterCount pMin pSet pInit totalDrop ≤ k := by
  rw [isFeasibleBoosterCount_iff_capacity hInit ⟨hSpan.le, hSetMax⟩ hDrop,
    minBoosterCount_le_iff hSpan]

/-- `minBoosterCount` is itself a feasible booster count. -/
theorem isFeasibleBoosterCount_minBoosterCount (hSpan : pMin < pSet) (hSetMax : pSet ≤ pMax)
    (hInit : pInit ∈ Icc pMin pMax) (hDrop : 0 ≤ totalDrop) :
    IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop
      (minBoosterCount pMin pSet pInit totalDrop) :=
  (isFeasibleBoosterCount_iff_minBoosterCount_le hSpan hSetMax hInit hDrop).mpr le_rfl

/-- Every feasible booster count is at least `minBoosterCount`. -/
theorem minBoosterCount_le_of_isFeasibleBoosterCount (hSpan : pMin < pSet)
    (h : IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k) :
    minBoosterCount pMin pSet pInit totalDrop ≤ k :=
  (minBoosterCount_le_iff hSpan).mpr h.totalDrop_le_capacity

/-- `minBoosterCount` is the least element of the set of feasible booster counts. -/
theorem isLeast_minBoosterCount (hSpan : pMin < pSet) (hSetMax : pSet ≤ pMax)
    (hInit : pInit ∈ Icc pMin pMax) (hDrop : 0 ≤ totalDrop) :
    IsLeast {k : ℕ | IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k}
      (minBoosterCount pMin pSet pInit totalDrop) :=
  ⟨isFeasibleBoosterCount_minBoosterCount hSpan hSetMax hInit hDrop,
    fun _ hk ↦ minBoosterCount_le_of_isFeasibleBoosterCount hSpan hk⟩

/-- `minBoosterCount` is monotone nondecreasing in `totalDrop`. -/
theorem minBoosterCount_mono_totalDrop (hSpan : pMin < pSet) (hDrop : totalDrop₁ ≤ totalDrop₂) :
    minBoosterCount pMin pSet pInit totalDrop₁ ≤ minBoosterCount pMin pSet pInit totalDrop₂ := by
  rw [minBoosterCount_le_iff hSpan]
  exact hDrop.trans ((minBoosterCount_le_iff hSpan).mp le_rfl)

/-- `minBoosterCount` is antitone nonincreasing in `pInit`. -/
theorem minBoosterCount_anti_pInit (hSpan : pMin < pSet) (hInit : pInit₁ ≤ pInit₂) :
    minBoosterCount pMin pSet pInit₂ totalDrop ≤ minBoosterCount pMin pSet pInit₁ totalDrop := by
  rw [minBoosterCount_le_iff hSpan]
  have hCap := (minBoosterCount_le_iff (pInit := pInit₁) (totalDrop := totalDrop) hSpan).mp le_rfl
  linarith

/-- `minBoosterCount` is antitone nonincreasing in the booster discharge setpoint `pSet`. -/
theorem minBoosterCount_anti_pSet (hSpan₁ : pMin < pSet₁) (hSet : pSet₁ ≤ pSet₂) :
    minBoosterCount pMin pSet₂ pInit totalDrop ≤ minBoosterCount pMin pSet₁ pInit totalDrop := by
  rw [minBoosterCount_le_iff (lt_of_lt_of_le hSpan₁ hSet)]
  have hCap := (minBoosterCount_le_iff (pSet := pSet₁) (pInit := pInit)
    (totalDrop := totalDrop) hSpan₁).mp le_rfl
  have hk0 : (0 : ℝ) ≤ (minBoosterCount pMin pSet₁ pInit totalDrop : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `minBoosterCount` is monotone nondecreasing in the lower operating limit `pMin`. -/
theorem minBoosterCount_mono_pMin (hMin : pMin₁ ≤ pMin₂) (hSpan₂ : pMin₂ < pSet) :
    minBoosterCount pMin₁ pSet pInit totalDrop ≤ minBoosterCount pMin₂ pSet pInit totalDrop := by
  rw [minBoosterCount_le_iff (lt_of_le_of_lt hMin hSpan₂)]
  have hCap := (minBoosterCount_le_iff (pMin := pMin₂) (pInit := pInit)
    (totalDrop := totalDrop) hSpan₂).mp le_rfl
  have hk0 : (0 : ℝ) ≤ (minBoosterCount pMin₂ pSet pInit totalDrop : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Adding `m` full booster spans to a drop meeting or exceeding `pInit - pMin` increases
`minBoosterCount` by exactly `m`. -/
theorem minBoosterCount_add_mul_span (hSpan : pMin < pSet) (hExcess : pInit - pMin ≤ totalDrop)
    (m : ℕ) :
    minBoosterCount pMin pSet pInit (totalDrop + (m : ℝ) * (pSet - pMin)) =
      minBoosterCount pMin pSet pInit totalDrop + m := by
  set k := minBoosterCount pMin pSet pInit totalDrop
  apply le_antisymm
  · rw [minBoosterCount_le_iff hSpan]
    have hk : totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin) :=
      (minBoosterCount_le_iff hSpan).mp le_rfl
    push_cast; linarith
  · by_contra hlt
    push Not at hlt
    set n := minBoosterCount pMin pSet pInit (totalDrop + (m : ℝ) * (pSet - pMin))
    have hn : totalDrop + (m : ℝ) * (pSet - pMin) ≤ (pInit - pMin) + (n : ℝ) * (pSet - pMin) :=
      (minBoosterCount_le_iff hSpan).mp le_rfl
    have hPos : 0 < pSet - pMin := sub_pos.mpr hSpan
    rcases lt_or_ge n m with hnm | hmn
    · have hnmR : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm; nlinarith
    · have hgt : (pInit - pMin) + ((n - m : ℕ) : ℝ) * (pSet - pMin) < totalDrop :=
        (lt_minBoosterCount_iff hSpan).mp (by omega : n - m < k)
      rw [Nat.cast_sub hmn] at hgt; linarith

/-- Subadditivity of `minBoosterCount` when starting from `pMin`. -/
theorem minBoosterCount_add_le_at_pMin (hSpan : pMin < pSet) :
    minBoosterCount pMin pSet pMin (totalDrop₁ + totalDrop₂) ≤
      minBoosterCount pMin pSet pMin totalDrop₁ + minBoosterCount pMin pSet pMin totalDrop₂ := by
  rw [minBoosterCount_le_iff hSpan]
  have h1 := (minBoosterCount_le_iff (pMin := pMin) (pSet := pSet) (pInit := pMin)
    (totalDrop := totalDrop₁) hSpan).mp le_rfl
  have h2 := (minBoosterCount_le_iff (pMin := pMin) (pSet := pSet) (pInit := pMin)
    (totalDrop := totalDrop₂) hSpan).mp le_rfl
  push_cast; linarith

/-- Gauge-shift invariance of `IsFeasibleBoosterCount`. -/
theorem isFeasibleBoosterCount_add_const_iff (pMin pSet pMax pInit totalDrop c : ℝ) (k : ℕ) :
    IsFeasibleBoosterCount (pMin + c) (pSet + c) (pMax + c) (pInit + c) totalDrop k ↔
      IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k := by
  simp only [isFeasibleBoosterCount_iff, mem_Icc, add_le_add_iff_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h0, hs⟩ <;> exact ⟨by linarith, fun i ↦ by linarith [hs i]⟩

/-- Gauge-shift invariance of `minBoosterCount`. -/
@[simp, grind =] theorem minBoosterCount_add_const (pMin pSet pInit totalDrop c : ℝ) :
    minBoosterCount (pMin + c) (pSet + c) (pInit + c) totalDrop =
      minBoosterCount pMin pSet pInit totalDrop := by
  simp only [minBoosterCount_def]; congr 1; ring_nf

/-- Positive unit-scaling invariance of `IsFeasibleBoosterCount`. -/
theorem isFeasibleBoosterCount_mul_pos_iff {s : ℝ} (hs : 0 < s)
    (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ) :
    IsFeasibleBoosterCount (s * pMin) (s * pSet) (s * pMax) (s * pInit) (s * totalDrop) k ↔
      IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k := by
  constructor
  · intro h
    have hInit : pInit ∈ Icc pMin pMax :=
      ⟨le_of_mul_le_mul_left h.pInit_mem.1 hs, le_of_mul_le_mul_left h.pInit_mem.2 hs⟩
    have hSet : pSet ∈ Icc pMin pMax :=
      ⟨le_of_mul_le_mul_left h.pSet_mem.1 hs, le_of_mul_le_mul_left h.pSet_mem.2 hs⟩
    rw [isFeasibleBoosterCount_iff_capacity hInit hSet
      (nonneg_of_mul_nonneg_right h.totalDrop_nonneg hs)]
    have hCap := h.totalDrop_le_capacity
    exact le_of_mul_le_mul_left (by linarith : s * totalDrop ≤
      s * ((pInit - pMin) + (k : ℝ) * (pSet - pMin))) hs
  · intro h
    have hInit : s * pInit ∈ Icc (s * pMin) (s * pMax) :=
      ⟨mul_le_mul_of_nonneg_left h.pInit_mem.1 hs.le,
        mul_le_mul_of_nonneg_left h.pInit_mem.2 hs.le⟩
    have hSet : s * pSet ∈ Icc (s * pMin) (s * pMax) :=
      ⟨mul_le_mul_of_nonneg_left h.pSet_mem.1 hs.le,
        mul_le_mul_of_nonneg_left h.pSet_mem.2 hs.le⟩
    rw [isFeasibleBoosterCount_iff_capacity hInit hSet (mul_nonneg hs.le h.totalDrop_nonneg)]
    have hCap := mul_le_mul_of_nonneg_left h.totalDrop_le_capacity hs.le
    linarith

/-- Positive unit-scaling invariance of `minBoosterCount`. -/
theorem minBoosterCount_mul_pos {s : ℝ} (hs : 0 < s) (pMin pSet pInit totalDrop : ℝ) :
    minBoosterCount (s * pMin) (s * pSet) (s * pInit) (s * totalDrop) =
      minBoosterCount pMin pSet pInit totalDrop := by
  simp only [minBoosterCount_def]; congr 1
  have hnum : s * totalDrop - (s * pInit - s * pMin) = s * (totalDrop - (pInit - pMin)) := by ring
  have hden : s * pSet - s * pMin = s * (pSet - pMin) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hs.ne']

end BoosterFeasibility

/-! ### 2. Sawtooth pressure profile along a `k`-booster corridor -/

section SawtoothProfile

/-- Affine pressure potential along span `i : Fin (k + 1)` of a `k`-booster sawtooth corridor,
starting from `pInit` on span `0` and from `pSet` on each subsequent span `i.succ`. -/
@[expose] def sawtoothSpanPot (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) (t : ℝ) : ℝ :=
  (if i.val = 0 then pInit else pSet) - t * d i

theorem sawtoothSpanPot_def (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) (t : ℝ) :
    sawtoothSpanPot pInit pSet d i t = (if i.val = 0 then pInit else pSet) - t * d i := rfl

@[simp, grind =] theorem sawtoothSpanPot_zero_apply (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ)
    (t : ℝ) : sawtoothSpanPot pInit pSet d 0 t = pInit - t * d 0 := by simp [sawtoothSpanPot_def]

@[simp, grind =] theorem sawtoothSpanPot_succ_apply (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ)
    (i : Fin k) (t : ℝ) : sawtoothSpanPot pInit pSet d i.succ t = pSet - t * d i.succ := by
  simp [sawtoothSpanPot_def]

/-- Initial-span inlet pressure at `t = 0` equals `pInit`. -/
theorem sawtoothSpanPot_zero_eq_pInit (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ) :
    sawtoothSpanPot pInit pSet d 0 0 = pInit := by simp

/-- Downstream booster discharge pressure at `t = 0` of span `i.succ` equals `pSet`. -/
theorem sawtoothSpanPot_succ_zero_eq_pSet (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ)
    (i : Fin k) : sawtoothSpanPot pInit pSet d i.succ 0 = pSet := by simp

theorem sawtoothSpanPot_at_zero (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    sawtoothSpanPot pInit pSet d i 0 = if i.val = 0 then pInit else pSet := by
  simp [sawtoothSpanPot_def]

theorem sawtoothSpanPot_sub_one (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    sawtoothSpanPot pInit pSet d i 0 - sawtoothSpanPot pInit pSet d i 1 = d i := by
  simp only [sawtoothSpanPot_def]; ring

variable {pMin pSet pMax pInit totalDrop : ℝ} {k : ℕ} {d : Fin (k + 1) → ℝ}

/-- Along any span with `0 ≤ d i`, `sawtoothSpanPot` is antitone on `ℝ`. -/
theorem sawtoothSpanPot_anti {i : Fin (k + 1)} (hd : 0 ≤ d i) :
    Antitone (sawtoothSpanPot pInit pSet d i) := by
  intro t₁ t₂ ht; simp only [sawtoothSpanPot_def]
  linarith [mul_le_mul_of_nonneg_right ht hd]

/-- Along any span with `0 ≤ d i`, `sawtoothSpanPot` is antitone on `[0, 1]`. -/
theorem sawtoothSpanPot_antiOn {i : Fin (k + 1)} (hd : 0 ≤ d i) :
    AntitoneOn (sawtoothSpanPot pInit pSet d i) (Icc 0 1) :=
  (sawtoothSpanPot_anti hd).antitoneOn _

/-- Along any span with `0 < d i`, `sawtoothSpanPot` is strictly antitone on `ℝ`. -/
theorem sawtoothSpanPot_strictAnti {i : Fin (k + 1)} (hd : 0 < d i) :
    StrictAnti (sawtoothSpanPot pInit pSet d i) := by
  intro t₁ t₂ ht; simp only [sawtoothSpanPot_def]
  linarith [mul_lt_mul_of_pos_right ht hd]

/-- Along any span with `0 < d i`, `sawtoothSpanPot` is strictly antitone on `[0, 1]`. -/
theorem sawtoothSpanPot_strictAntiOn {i : Fin (k + 1)} (hd : 0 < d i) :
    StrictAntiOn (sawtoothSpanPot pInit pSet d i) (Icc 0 1) :=
  (sawtoothSpanPot_strictAnti hd).strictAntiOn _

/-- On any span with `0 ≤ d i`, the sawtooth pressure attains its minimum on `[0, 1]` at `t = 1`
and its maximum at `t = 0`. -/
theorem sawtoothSpanPot_min_at_one {i : Fin (k + 1)} {t : ℝ} (hd : 0 ≤ d i)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sawtoothSpanPot pInit pSet d i 1 ≤ sawtoothSpanPot pInit pSet d i t ∧
      sawtoothSpanPot pInit pSet d i t ≤ sawtoothSpanPot pInit pSet d i 0 :=
  ⟨sawtoothSpanPot_anti hd ht.2, sawtoothSpanPot_anti hd ht.1⟩

/-- For any feasible drop partition, the sawtooth pressure profile stays inside `[pMin, pMax]` for
every span `i` and normalized coordinate `t ∈ [0, 1]`. -/
theorem sawtoothSpanPot_mem_Icc (hInit : pInit ∈ Icc pMin pMax) (hSet : pSet ∈ Icc pMin pMax)
    (hd_nonneg : ∀ j, 0 ≤ d j) (hd0 : pMin ≤ pInit - d 0)
    (hd_succ : ∀ j : Fin k, pMin ≤ pSet - d j.succ) (i : Fin (k + 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : sawtoothSpanPot pInit pSet d i t ∈ Icc pMin pMax := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rcases sawtoothSpanPot_min_at_one (pInit := pInit) (pSet := pSet) (hd_nonneg 0) ht with
      ⟨hlo, hhi⟩
    simp only [sawtoothSpanPot_zero_apply, one_mul, zero_mul, sub_zero] at hlo hhi ⊢
    exact ⟨hd0.trans hlo, hhi.trans hInit.2⟩
  · rcases sawtoothSpanPot_min_at_one (pInit := pInit) (pSet := pSet) (hd_nonneg j.succ) ht with
      ⟨hlo, hhi⟩
    simp only [sawtoothSpanPot_succ_apply, one_mul, zero_mul, sub_zero] at hlo hhi ⊢
    exact ⟨(hd_succ j).trans hlo, hhi.trans hSet.2⟩

/-- The sawtooth profile of `canonicalDropPartition` remains within `[pMin, pMax]` under the
capacity bound. -/
theorem sawtoothSpanPot_canonicalDropPartition_mem_Icc (hInit : pInit ∈ Icc pMin pMax)
    (hSet : pSet ∈ Icc pMin pMax) (hDrop : 0 ≤ totalDrop)
    (hCap : totalDrop ≤ (pInit - pMin) + (k : ℝ) * (pSet - pMin)) (i : Fin (k + 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sawtoothSpanPot pInit pSet (canonicalDropPartition pMin pInit totalDrop k) i t ∈
      Icc pMin pMax := by
  rcases canonicalDropPartition_feasible_spec hInit.1 hSet.1 hDrop hCap with ⟨hnn, _, hd0, hd_succ⟩
  exact sawtoothSpanPot_mem_Icc hInit hSet hnn hd0 hd_succ i ht

/-- Pressure restoration jump across booster station `j : Fin k`. -/
theorem sawtoothSpanPot_boosterJump (pInit pSet : ℝ) {k : ℕ} (d : Fin (k + 1) → ℝ) (j : Fin k) :
    sawtoothSpanPot pInit pSet d j.succ 0 - sawtoothSpanPot pInit pSet d j.castSucc 1 =
      (pSet - sawtoothSpanPot pInit pSet d j.castSucc 0) + d j.castSucc := by
  rw [sawtoothSpanPot_succ_zero_eq_pSet]; simp only [sawtoothSpanPot_def]; ring

/-- Every booster restoration jump is nonnegative when `pInit ≤ pSet` and `0 ≤ d j.castSucc`. -/
theorem sawtoothSpanPot_boosterJump_nonneg {j : Fin k} (hInitSet : pInit ≤ pSet)
    (hd : 0 ≤ d j.castSucc) :
    0 ≤ sawtoothSpanPot pInit pSet d j.succ 0 - sawtoothSpanPot pInit pSet d j.castSucc 1 := by
  rw [sawtoothSpanPot_boosterJump, sawtoothSpanPot_at_zero]; split_ifs <;> linarith

/-- Global telescoping pressure balance across a `k`-booster sawtooth corridor. -/
theorem sawtoothSpanPot_balance (pInit pSet : ℝ) :
    ∀ {k : ℕ} (d : Fin (k + 1) → ℝ),
      pInit +
        (∑ j : Fin k,
          (sawtoothSpanPot pInit pSet d j.succ 0 - sawtoothSpanPot pInit pSet d j.castSucc 1)) -
        (∑ i : Fin (k + 1), d i) =
      sawtoothSpanPot pInit pSet d (Fin.last k) 1
  | 0, d => by simp [sawtoothSpanPot_zero_apply]
  | k + 1, d => by
      let d' : Fin (k + 1) → ℝ := fun i ↦ d i.castSucc
      have ih := sawtoothSpanPot_balance pInit pSet d'
      have hcast_pot : ∀ (i : Fin (k + 1)) (t : ℝ),
          sawtoothSpanPot pInit pSet d i.castSucc t = sawtoothSpanPot pInit pSet d' i t := by
        intro i t; simp only [sawtoothSpanPot_def, d', Fin.val_castSucc]
      have hsum_jump :
          (∑ j : Fin (k + 1),
            (sawtoothSpanPot pInit pSet d j.succ 0 -
              sawtoothSpanPot pInit pSet d j.castSucc 1)) =
          (∑ j : Fin k,
            (sawtoothSpanPot pInit pSet d' j.succ 0 -
              sawtoothSpanPot pInit pSet d' j.castSucc 1)) +
          (sawtoothSpanPot pInit pSet d (Fin.last (k + 1)) 0 -
            sawtoothSpanPot pInit pSet d' (Fin.last k) 1) := by
        rw [Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hsucc, hcast_pot, hcast_pot]
        · rw [Fin.succ_last, hcast_pot]
      have hsum_drop :
          (∑ i : Fin (k + 2), d i) = (∑ i : Fin (k + 1), d' i) + d (Fin.last (k + 1)) := by
        rw [Fin.sum_univ_castSucc]
      have hlast_sub := sawtoothSpanPot_sub_one pInit pSet d (Fin.last (k + 1))
      rw [hsum_jump, hsum_drop]; linarith

end SawtoothProfile

/-! ### 3. Network segment additive decomposition -/

section NetworkDecomposition

variable {ι : Type*} [Fintype ι]

/-- Total minimum booster count across a finite network of independent segments indexed by `ι`. -/
@[expose] noncomputable def networkBoosterCount (pMin pSet : ℝ) (pInit totalDrop : ι → ℝ) : ℕ :=
  ∑ i, minBoosterCount pMin pSet (pInit i) (totalDrop i)

theorem networkBoosterCount_def (pMin pSet : ℝ) (pInit totalDrop : ι → ℝ) :
    networkBoosterCount pMin pSet pInit totalDrop =
      ∑ i, minBoosterCount pMin pSet (pInit i) (totalDrop i) := rfl

@[simp, grind =] theorem networkBoosterCount_empty [IsEmpty ι]
    (pMin pSet : ℝ) (pInit totalDrop : ι → ℝ) :
    networkBoosterCount pMin pSet pInit totalDrop = 0 := by simp [networkBoosterCount_def]

@[simp, grind =] theorem networkBoosterCount_unique [Unique ι]
    (pMin pSet : ℝ) (pInit totalDrop : ι → ℝ) :
    networkBoosterCount pMin pSet pInit totalDrop =
      minBoosterCount pMin pSet (pInit default) (totalDrop default) := by
  simp [networkBoosterCount_def]

variable {pMin pMin₁ pMin₂ pSet pSet₁ pSet₂ pMax : ℝ}
variable {pInit pInit₁ pInit₂ totalDrop totalDrop₁ totalDrop₂ : ι → ℝ}

/-- `networkBoosterCount` lower-bounds the total booster count of every sectionwise feasible
allocation `k : ι → ℕ`. -/
theorem networkBoosterCount_le_of_feasible {k : ι → ℕ} (hSpan : pMin < pSet)
    (hFeas : ∀ i, IsFeasibleBoosterCount pMin pSet pMax (pInit i) (totalDrop i) (k i)) :
    networkBoosterCount pMin pSet pInit totalDrop ≤ ∑ i, k i := by
  rw [networkBoosterCount_def]
  exact Finset.sum_le_sum fun i _ ↦ minBoosterCount_le_of_isFeasibleBoosterCount hSpan (hFeas i)

/-- `networkBoosterCount` is the least total booster count attainable by any sectionwise feasible
allocation across `ι`. -/
theorem isLeast_networkBoosterCount (hSpan : pMin < pSet) (hSetMax : pSet ≤ pMax)
    (hInit : ∀ i, pInit i ∈ Icc pMin pMax) (hDrop : ∀ i, 0 ≤ totalDrop i) :
    IsLeast
      {N : ℕ | ∃ k : ι → ℕ,
        (∀ i, IsFeasibleBoosterCount pMin pSet pMax (pInit i) (totalDrop i) (k i)) ∧
          ∑ i, k i = N}
      (networkBoosterCount pMin pSet pInit totalDrop) := by
  refine ⟨⟨fun i ↦ minBoosterCount pMin pSet (pInit i) (totalDrop i),
    fun i ↦ isFeasibleBoosterCount_minBoosterCount hSpan hSetMax (hInit i) (hDrop i), rfl⟩, ?_⟩
  rintro N ⟨k, hFeas, rfl⟩
  exact networkBoosterCount_le_of_feasible hSpan hFeas

/-- Zero boosters suffice network-wide iff every segment drop fits inside its initial margin. -/
theorem networkBoosterCount_eq_zero_iff (hSpan : pMin < pSet) :
    networkBoosterCount pMin pSet pInit totalDrop = 0 ↔
      ∀ i, totalDrop i ≤ pInit i - pMin := by
  simp only [networkBoosterCount_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    minBoosterCount_eq_zero_iff hSpan]

/-- `networkBoosterCount` is monotone nondecreasing under pointwise increases in `totalDrop`. -/
theorem networkBoosterCount_mono_totalDrop (hSpan : pMin < pSet)
    (hDrop : ∀ i, totalDrop₁ i ≤ totalDrop₂ i) :
    networkBoosterCount pMin pSet pInit totalDrop₁ ≤
      networkBoosterCount pMin pSet pInit totalDrop₂ := by
  rw [networkBoosterCount_def, networkBoosterCount_def]
  exact Finset.sum_le_sum fun i _ ↦ minBoosterCount_mono_totalDrop hSpan (hDrop i)

/-- `networkBoosterCount` is antitone nonincreasing under pointwise increases in `pInit`. -/
theorem networkBoosterCount_anti_pInit (hSpan : pMin < pSet) (hInit : ∀ i, pInit₁ i ≤ pInit₂ i) :
    networkBoosterCount pMin pSet pInit₂ totalDrop ≤
      networkBoosterCount pMin pSet pInit₁ totalDrop := by
  rw [networkBoosterCount_def, networkBoosterCount_def]
  exact Finset.sum_le_sum fun i _ ↦ minBoosterCount_anti_pInit hSpan (hInit i)

/-- `networkBoosterCount` is antitone nonincreasing in the shared booster setpoint `pSet`. -/
theorem networkBoosterCount_anti_pSet (hSpan₁ : pMin < pSet₁) (hSet : pSet₁ ≤ pSet₂) :
    networkBoosterCount pMin pSet₂ pInit totalDrop ≤
      networkBoosterCount pMin pSet₁ pInit totalDrop := by
  rw [networkBoosterCount_def, networkBoosterCount_def]
  exact Finset.sum_le_sum fun i _ ↦ minBoosterCount_anti_pSet hSpan₁ hSet

/-- `networkBoosterCount` is monotone nondecreasing in the shared lower operating limit `pMin`. -/
theorem networkBoosterCount_mono_pMin (hMin : pMin₁ ≤ pMin₂) (hSpan₂ : pMin₂ < pSet) :
    networkBoosterCount pMin₁ pSet pInit totalDrop ≤
      networkBoosterCount pMin₂ pSet pInit totalDrop := by
  rw [networkBoosterCount_def, networkBoosterCount_def]
  exact Finset.sum_le_sum fun i _ ↦ minBoosterCount_mono_pMin hMin hSpan₂

/-- Reindexing segments via a bijection preserves `networkBoosterCount`. -/
theorem networkBoosterCount_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (pMin pSet : ℝ) (pInit totalDrop : ι → ℝ) :
    networkBoosterCount pMin pSet (pInit ∘ e) (totalDrop ∘ e) =
      networkBoosterCount pMin pSet pInit totalDrop := by
  simp only [networkBoosterCount_def, Function.comp_apply]
  exact Equiv.sum_comp e fun i ↦ minBoosterCount pMin pSet (pInit i) (totalDrop i)

/-- Additivity of `networkBoosterCount` over disjoint unions of segment index types. -/
theorem networkBoosterCount_sum {κ : Type*} [Fintype κ]
    (pMin pSet : ℝ) (pInit₁ totalDrop₁ : ι → ℝ) (pInit₂ totalDrop₂ : κ → ℝ) :
    networkBoosterCount pMin pSet (Sum.elim pInit₁ pInit₂) (Sum.elim totalDrop₁ totalDrop₂) =
      networkBoosterCount pMin pSet pInit₁ totalDrop₁ +
        networkBoosterCount pMin pSet pInit₂ totalDrop₂ := by
  simp only [networkBoosterCount_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end NetworkDecomposition

/-! ### 4. Terminal inlet-controlled pressure pinning over terrain profiles -/

section TerminalPinning

/-- Cumulative pressure drop combining frictional loss `fricDrop x` and hydrostatic elevation head
`rhoG * (h x - h 0)` relative to the corridor inlet `x = 0`. -/
@[expose] def elevationFrictionDrop (fricDrop : ℝ → ℝ) (rhoG : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  fricDrop x + rhoG * (h x - h 0)

theorem elevationFrictionDrop_def (fricDrop : ℝ → ℝ) (rhoG : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    elevationFrictionDrop fricDrop rhoG h x = fricDrop x + rhoG * (h x - h 0) := rfl

@[simp, grind =] theorem elevationFrictionDrop_zero (fricDrop : ℝ → ℝ) (rhoG : ℝ) (h : ℝ → ℝ) :
    elevationFrictionDrop fricDrop rhoG h 0 = fricDrop 0 := by simp [elevationFrictionDrop_def]

/-- Difference of `elevationFrictionDrop` between two corridor positions `y` and `x`. -/
theorem elevationFrictionDrop_sub (fricDrop : ℝ → ℝ) (rhoG : ℝ) (h : ℝ → ℝ) (x y : ℝ) :
    elevationFrictionDrop fricDrop rhoG h y - elevationFrictionDrop fricDrop rhoG h x =
      (fricDrop y - fricDrop x) + rhoG * (h y - h x) := by
  simp only [elevationFrictionDrop_def]; ring

theorem elevationFrictionDrop_const_elev (fricDrop : ℝ → ℝ) (rhoG c : ℝ) (x : ℝ) :
    elevationFrictionDrop fricDrop rhoG (fun _ ↦ c) x = fricDrop x := by
  simp [elevationFrictionDrop_def]

/-- Monotonicity of `elevationFrictionDrop` on `s` when both friction loss and elevation are
monotone on `s` and `0 ≤ rhoG`. -/
theorem elevationFrictionDrop_monoOn {fricDrop h : ℝ → ℝ} {rhoG : ℝ} {s : Set ℝ}
    (hFric : MonotoneOn fricDrop s) (hRhoG : 0 ≤ rhoG) (hElev : MonotoneOn h s) :
    MonotoneOn (elevationFrictionDrop fricDrop rhoG h) s := by
  intro x hx y hy hxy
  simp only [elevationFrictionDrop_def]
  have h1 : fricDrop x ≤ fricDrop y := hFric hx hy hxy
  have h2 : rhoG * (h x - h 0) ≤ rhoG * (h y - h 0) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hElev hx hy hxy) (h 0)) hRhoG
  linarith

/-- Pressure profile along a corridor when the terminal pressure at `x = L` is pinned to `pInCtrl`
under cumulative drop profile `D`. -/
@[expose] def terminalPinnedPot (pInCtrl L : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  pInCtrl + (D L - D x)

theorem terminalPinnedPot_def (pInCtrl L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    terminalPinnedPot pInCtrl L D x = pInCtrl + (D L - D x) := rfl

/-- At the terminal endpoint `x = L`, `terminalPinnedPot` equals `pInCtrl`. -/
@[simp, grind =] theorem terminalPinnedPot_at_end (pInCtrl L : ℝ) (D : ℝ → ℝ) :
    terminalPinnedPot pInCtrl L D L = pInCtrl := by simp [terminalPinnedPot_def]

/-- Total-head conservation along a terminally pinned corridor. -/
theorem terminalPinnedPot_add_drop (pInCtrl L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    terminalPinnedPot pInCtrl L D x + D x = pInCtrl + D L := by
  simp only [terminalPinnedPot_def]; ring

theorem terminalPinnedPot_sub (pInCtrl L : ℝ) (D : ℝ → ℝ) (x y : ℝ) :
    terminalPinnedPot pInCtrl L D x - terminalPinnedPot pInCtrl L D y = D y - D x := by
  simp only [terminalPinnedPot_def]; ring

theorem terminalPinnedPot_add_const (pInCtrl c L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    terminalPinnedPot (pInCtrl + c) L D x = terminalPinnedPot pInCtrl L D x + c := by
  simp only [terminalPinnedPot_def]; ring

/-- Terminal inlet-controlled feasibility: pinning the terminal pressure at `x = L` to `pInCtrl`
keeps the corridor pressure profile on `[0, L]` inside `[pMin, pMax]`. -/
def IsTerminalInletFeasible (pMin pMax pInCtrl L : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, terminalPinnedPot pInCtrl L D x ∈ Icc pMin pMax

theorem isTerminalInletFeasible_def (pMin pMax pInCtrl L : ℝ) (D : ℝ → ℝ) :
    IsTerminalInletFeasible pMin pMax pInCtrl L D ↔
      ∀ x ∈ Icc 0 L, terminalPinnedPot pInCtrl L D x ∈ Icc pMin pMax := Iff.rfl

@[grind =] theorem isTerminalInletFeasible_iff (pMin pMax pInCtrl L : ℝ) (D : ℝ → ℝ) :
    IsTerminalInletFeasible pMin pMax pInCtrl L D ↔
      ∀ x ∈ Icc 0 L, terminalPinnedPot pInCtrl L D x ∈ Icc pMin pMax := Iff.rfl

variable {pMin pMin' pMax pMax' pInCtrl L x₀ xMin xMax : ℝ} {D : ℝ → ℝ}

/-- If `D` is monotone on `s`, then `terminalPinnedPot` is antitone on `s`. -/
theorem terminalPinnedPot_antiOn {s : Set ℝ} (hD : MonotoneOn D s) :
    AntitoneOn (terminalPinnedPot pInCtrl L D) s := by
  intro x hx y hy hxy; simp only [terminalPinnedPot_def]; linarith [hD hx hy hxy]

/-- If `D` is strictly monotone on `s`, then `terminalPinnedPot` is strictly antitone on `s`. -/
theorem terminalPinnedPot_strictAntiOn {s : Set ℝ} (hD : StrictMonoOn D s) :
    StrictAntiOn (terminalPinnedPot pInCtrl L D) s := by
  intro x hx y hy hxy; simp only [terminalPinnedPot_def]; linarith [hD hx hy hxy]

/-- Pointwise lower bound on `pInCtrl` forced by terminal inlet feasibility at `x₀ ∈ [0, L]`. -/
theorem le_pInCtrl_of_isTerminalInletFeasible
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L D) (hx₀ : x₀ ∈ Icc 0 L) :
    pMin + (D x₀ - D L) ≤ pInCtrl := by
  have hlo := (hFeas x₀ hx₀).1; rw [terminalPinnedPot_def] at hlo; linarith

/-- Pointwise upper bound on `pInCtrl` forced by terminal inlet feasibility at `x₀ ∈ [0, L]`. -/
theorem pInCtrl_le_of_isTerminalInletFeasible
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L D) (hx₀ : x₀ ∈ Icc 0 L) :
    pInCtrl ≤ pMax - (D L - D x₀) := by
  have hhi := (hFeas x₀ hx₀).2; rw [terminalPinnedPot_def] at hhi; linarith

/-- Strict crest-pinning theorem: if some `x₀ ∈ [0, L]` has `D L < D x₀`, then terminal inlet
feasibility strictly forces `pMin < pInCtrl`. -/
theorem pMin_lt_pInCtrl_of_isTerminalInletFeasible
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L D)
    (hx₀ : x₀ ∈ Icc 0 L) (hCrest : D L < D x₀) : pMin < pInCtrl := by
  linarith [le_pInCtrl_of_isTerminalInletFeasible hFeas hx₀]

/-- Dual valley-pinning bound: if some `x₀ ∈ [0, L]` has `D x₀ < D L`, then terminal inlet
feasibility strictly forces `pInCtrl < pMax`. -/
theorem pInCtrl_lt_pMax_of_isTerminalInletFeasible
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L D)
    (hx₀ : x₀ ∈ Icc 0 L) (hDrop : D x₀ < D L) : pInCtrl < pMax := by
  linarith [pInCtrl_le_of_isTerminalInletFeasible hFeas hx₀]

/-- Elevation-friction crest corollary: if the hydrostatic descent from `x₀ ∈ [0, L]` to `L`
strictly exceeds the intervening frictional loss, then terminal inlet feasibility forces
`pMin < pInCtrl`. -/
theorem pMin_lt_pInCtrl_of_elevationFrictionDrop_crest {rhoG : ℝ} {fricDrop h : ℝ → ℝ}
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L (elevationFrictionDrop fricDrop rhoG h))
    (hx₀ : x₀ ∈ Icc 0 L) (hCrest : fricDrop L - fricDrop x₀ < rhoG * (h x₀ - h L)) :
    pMin < pInCtrl := by
  refine pMin_lt_pInCtrl_of_isTerminalInletFeasible hFeas hx₀ ?_
  linarith [elevationFrictionDrop_sub fricDrop rhoG h x₀ L]

/-- Widening the operating window `[pMin, pMax]` preserves terminal inlet feasibility. -/
theorem isTerminalInletFeasible_mono_window
    (hFeas : IsTerminalInletFeasible pMin pMax pInCtrl L D)
    (hMin : pMin' ≤ pMin) (hMax : pMax ≤ pMax') :
    IsTerminalInletFeasible pMin' pMax' pInCtrl L D :=
  fun x hx ↦ ⟨hMin.trans (hFeas x hx).1, (hFeas x hx).2.trans hMax⟩

/-- Exact characterization of `IsTerminalInletFeasible` when `D` attains its minimum at `xMin` and
its maximum at `xMax` on `[0, L]`. -/
theorem isTerminalInletFeasible_iff_bounds (hxMin : xMin ∈ Icc 0 L)
    (hMin : IsMinOn D (Icc 0 L) xMin) (hxMax : xMax ∈ Icc 0 L)
    (hMax : IsMaxOn D (Icc 0 L) xMax) :
    IsTerminalInletFeasible pMin pMax pInCtrl L D ↔
      pMin + (D xMax - D L) ≤ pInCtrl ∧ pInCtrl ≤ pMax - (D L - D xMin) := by
  constructor
  · intro hFeas
    exact ⟨le_pInCtrl_of_isTerminalInletFeasible hFeas hxMax,
      pInCtrl_le_of_isTerminalInletFeasible hFeas hxMin⟩
  · rintro ⟨hlo, hhi⟩ x hx
    have hDmin : D xMin ≤ D x := hMin hx
    have hDmax : D x ≤ D xMax := hMax hx
    rw [terminalPinnedPot_def]
    exact ⟨by linarith, by linarith⟩

/-- A terminally inlet-feasible setpoint exists iff `D xMax - D xMin ≤ pMax - pMin`. -/
theorem exists_isTerminalInletFeasible_iff (hxMin : xMin ∈ Icc 0 L)
    (hMin : IsMinOn D (Icc 0 L) xMin) (hxMax : xMax ∈ Icc 0 L)
    (hMax : IsMaxOn D (Icc 0 L) xMax) :
    (∃ pInCtrl, IsTerminalInletFeasible pMin pMax pInCtrl L D) ↔
      D xMax - D xMin ≤ pMax - pMin := by
  simp only [isTerminalInletFeasible_iff_bounds hxMin hMin hxMax hMax]
  exact ⟨fun ⟨_, hlo, hhi⟩ ↦ by linarith, fun hosc ↦ ⟨pMin + (D xMax - D L), le_rfl, by linarith⟩⟩

/-- For a monotone drop profile on `[0, L]` (`0 ≤ L`), terminal inlet feasibility reduces to
checking the two endpoints `x = L` and `x = 0`. -/
theorem isTerminalInletFeasible_iff_endpoints_of_monotoneOn (hL : 0 ≤ L)
    (hMono : MonotoneOn D (Icc 0 L)) :
    IsTerminalInletFeasible pMin pMax pInCtrl L D ↔
      pMin ≤ pInCtrl ∧ pInCtrl + (D L - D 0) ≤ pMax := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  rw [isTerminalInletFeasible_iff_bounds h0 (fun _ hx ↦ hMono h0 hx hx.1)
    hLmem (fun _ hx ↦ hMono hx hLmem hx.2)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end TerminalPinning

/-! ### 5. Non-degenerate witnesses on `ℝ` and `Fin 2` -/

section Witnesses

/-- Concrete positive witness: `IsFeasibleBoosterCount 10 50 60 40 95 2`. -/
private theorem isFeasibleBoosterCount_witness : IsFeasibleBoosterCount 10 50 60 40 95 2 := by
  rw [isFeasibleBoosterCount_iff_capacity (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Concrete negative witness: `¬ IsFeasibleBoosterCount 10 50 60 40 95 1`. -/
private theorem not_isFeasibleBoosterCount_witness : ¬ IsFeasibleBoosterCount 10 50 60 40 95 1 :=
  not_isFeasibleBoosterCount_of_drop_gt (by norm_num)

/-- Exact evaluation witness: `minBoosterCount 10 50 40 95 = 2`. -/
private theorem minBoosterCount_witness : minBoosterCount 10 50 40 95 = 2 := by
  apply le_antisymm
  · rw [minBoosterCount_le_iff (by norm_num)]; norm_num
  · have hlt : 1 < minBoosterCount 10 50 40 95 := by
      rw [lt_minBoosterCount_iff (by norm_num)]; norm_num
    omega

/-- Non-vacuity witness for `IsFeasibleBoosterCount` over `ℝ`. -/
theorem exists_isFeasibleBoosterCount :
    ∃ (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ),
      IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k :=
  ⟨10, 50, 60, 40, 95, 2, isFeasibleBoosterCount_witness⟩

/-- Non-tautology witness for `IsFeasibleBoosterCount` over `ℝ`. -/
theorem exists_not_isFeasibleBoosterCount :
    ∃ (pMin pSet pMax pInit totalDrop : ℝ) (k : ℕ),
      ¬ IsFeasibleBoosterCount pMin pSet pMax pInit totalDrop k :=
  ⟨10, 50, 60, 40, 95, 1, not_isFeasibleBoosterCount_witness⟩

/-- Concrete two-segment network witness on `Fin 2`: `networkBoosterCount = 2 + 1 = 3`. -/
private theorem networkBoosterCount_fin2_witness :
    networkBoosterCount (ι := Fin 2) 10 50 ![40, 25] ![95, 50] = 3 := by
  rw [networkBoosterCount_def, Fin.sum_univ_two]
  have h0 : minBoosterCount 10 50 40 95 = 2 := minBoosterCount_witness
  have h1 : minBoosterCount 10 50 25 50 = 1 := by
    apply le_antisymm
    · rw [minBoosterCount_le_iff (by norm_num)]; norm_num
    · have hlt : 0 < minBoosterCount 10 50 25 50 := by
        rw [minBoosterCount_pos_iff (by norm_num)]; norm_num
      omega
  simp [h0, h1]

/-- Concrete positive ridge-terrain witness: on `[0, 2]` with `fricDrop x = x`, `rhoG = 3`, and
parabolic ridge `h x = x * (2 - x)`, `pInCtrl = 14` is feasible in `[10, 20]`. -/
private theorem isTerminalInletFeasible_ridge_witness :
    IsTerminalInletFeasible 10 20 14 2
      (elevationFrictionDrop (fun x ↦ x) 3 (fun x ↦ x * (2 - x))) := by
  intro x hx
  simp only [terminalPinnedPot_def, elevationFrictionDrop_def, mem_Icc]
  exact ⟨by nlinarith [sq_nonneg (x - 7 / 6)],
    by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩

/-- Concrete negative ridge-terrain witness: `pInCtrl = 11` fails `IsTerminalInletFeasible` because
the ridge crest at `x = 1` drops to pressure `9 < 10`. -/
private theorem not_isTerminalInletFeasible_ridge_witness :
    ¬ IsTerminalInletFeasible 10 20 11 2
      (elevationFrictionDrop (fun x ↦ x) 3 (fun x ↦ x * (2 - x))) := by
  intro hFeas
  have h1 := (hFeas 1 (by norm_num)).1
  simp only [terminalPinnedPot_def, elevationFrictionDrop_def] at h1
  norm_num at h1

/-- Non-vacuity witness for `IsTerminalInletFeasible` over `ℝ`. -/
theorem exists_isTerminalInletFeasible :
    ∃ (pMin pMax pInCtrl L : ℝ) (D : ℝ → ℝ),
      IsTerminalInletFeasible pMin pMax pInCtrl L D :=
  ⟨10, 20, 14, 2, elevationFrictionDrop (fun x ↦ x) 3 (fun x ↦ x * (2 - x)),
    isTerminalInletFeasible_ridge_witness⟩

/-- Non-tautology witness for `IsTerminalInletFeasible` over `ℝ`. -/
theorem exists_not_isTerminalInletFeasible :
    ∃ (pMin pMax pInCtrl L : ℝ) (D : ℝ → ℝ),
      ¬ IsTerminalInletFeasible pMin pMax pInCtrl L D :=
  ⟨10, 20, 11, 2, elevationFrictionDrop (fun x ↦ x) 3 (fun x ↦ x * (2 - x)),
    not_isTerminalInletFeasible_ridge_witness⟩

end Witnesses

end PaperLib.Optimization.BoosterPlacement
