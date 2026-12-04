/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Chained Cell Families, Measure-Filling Curves, and Prescribed-Measure Partitions

General metric measure-theoretic construction of $1/m$-Hölder measure-filling curves and
prescribed-measure partitions with optimal $O(\ell_k^{1/m})$ diameter bounds from a nested,
corner-chained, $3^m$-refining cell family on a complete metric probability space:

1. **Chained cell families (`IsChainedCellFamily`)**:
   Axiomatizes a level-indexed sequence of compact cell lists `(C, a, b)` with geometric diameter
   decay $D_0 / 3^k$, two-sided measure bounds $c_0 / (3^m)^k \le \mu_{\mathbb{R}}(C) \le C_0 /
   (3^m)^k$, $3^m$-fold corner-preserving refinement, corner chaining across adjacent cells, and
   pairwise null overlaps.
2. **Breakpoints, approximants, and the $1/m$-Hölder curve**:
   Cumulative breakpoints `chainedCellBreakpoint` ($t_{k, 0} = 0$, $t_{k, N_k} = 1$, strict
   monotonicity, refinement invariance $t_{k + 1, i \cdot 3^m} = t_{k, i}$), uniformly Cauchy
   approximants `chainedCellApproximant` converging on $[0, 1]$ to a continuous surjective
   $1/m$-Hölder map `chainedCellCurve` with explicit constant `chainedCellHolderConst` depending
   only on `(m, D₀, c₀)`, exact cell images `image_Icc_breakpoint`, and exact prefix measure
   `measureReal_image_Icc_zero` ($\mu_{\mathbb{R}}(h([0, a])) = a$).
3. **Prescribed-measure partitions & unit-interval benchmarks**:
   `IsChainedCellFamily.exists_prescribed_measure_partition` and
   `exists_prescribed_measure_partition_of_chainedCellFamily`, plus two concrete instantiations on
   the canonical unit interval `unitInterval` (`isChainedCellFamily_unitInterval` and
   `exists_prescribed_measure_partition_unitInterval`).

## Main declarations

* `PaperLib.MeasureTheory.IsChainedCellFamily`, `PaperLib.MeasureTheory.chainedCellHolderConst`,
  `PaperLib.MeasureTheory.chainedCellHolderConst_pos`,
  `PaperLib.MeasureTheory.chainedCellBreakpoint`, `PaperLib.MeasureTheory.chainedCellIndex`,
  `PaperLib.MeasureTheory.chainedCellApproximant`, `PaperLib.MeasureTheory.chainedCellCurve`.
* `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellBreakpoint_length`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellBreakpoint_strictMono`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellBreakpoint_mono`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellBreakpoint_refine`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellBreakpoint_refine_iter`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.dist_approximant_le`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.tendstoUniformlyOn_chainedCellCurve`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.tendsto_chainedCellCurve`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.chainedCellCurve_mem_cell`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.dist_chainedCellCurve_le`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.continuousOn_chainedCellCurve`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.image_Icc_breakpoint`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.image_Icc_zero_one`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.measureReal_image_Icc_zero`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.exists_holder_measure_filling_curve`,
  `PaperLib.MeasureTheory.IsChainedCellFamily.exists_prescribed_measure_partition`,
  `PaperLib.MeasureTheory.exists_prescribed_measure_partition_of_chainedCellFamily`.
* `PaperLib.MeasureTheory.unitIntervalTriadicCells`,
  `PaperLib.MeasureTheory.isChainedCellFamily_unitInterval`,
  `PaperLib.MeasureTheory.exists_prescribed_measure_partition_unitInterval`.
-/

public section

open MeasureTheory
open scoped ENNReal Topology unitInterval

namespace PaperLib.MeasureTheory

section ChainedCellFamily

/-- A nested, corner-chained, $3^m$-refining family of compact cells on a metric probability space
`(X, μ)` with geometric diameter decay $D_0 / 3^k$ and two-sided volume bounds
$c_0 / (3^m)^k \le \mu_{\mathbb{R}}(C) \le C_0 / (3^m)^k$. -/
structure IsChainedCellFamily {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (m : ℕ) (D₀ c₀ C₀ : ℝ)
    (cells : ℕ → List (Set X × X × X)) : Prop where
  hm : 1 ≤ m
  hD₀ : 0 < D₀
  hc₀ : 0 < c₀
  hC₀ : 0 < C₀
  ne_nil_zero : cells 0 ≠ []
  iUnion_zero : (⋃ e ∈ cells 0, e.1) = Set.univ
  isCompact_mem : ∀ k, ∀ e ∈ cells k, IsCompact e.1
  fst_mem : ∀ k, ∀ e ∈ cells k, e.2.1 ∈ e.1
  snd_mem : ∀ k, ∀ e ∈ cells k, e.2.2 ∈ e.1
  diam_le : ∀ k, ∀ e ∈ cells k, Metric.diam e.1 ≤ D₀ / (3 ^ k : ℝ)
  measureReal_ge : ∀ k, ∀ e ∈ cells k, c₀ / ((3 ^ m : ℝ) ^ k) ≤ μ.real e.1
  measureReal_le : ∀ k, ∀ e ∈ cells k, μ.real e.1 ≤ C₀ / ((3 ^ m : ℝ) ^ k)
  length_succ : ∀ k, (cells (k + 1)).length = (cells k).length * 3 ^ m
  iUnion_refine : ∀ k i (hi : i < (cells k).length),
    (⋃ r : Fin (3 ^ m),
      ((cells (k + 1))[i * 3 ^ m + r.1]'(by
        rw [length_succ k]
        have h1 : (i + 1) * 3 ^ m ≤ (cells k).length * 3 ^ m := Nat.mul_le_mul_right _ hi
        have h2 : i * 3 ^ m + 3 ^ m = (i + 1) * 3 ^ m := by ring
        omega)).1) = ((cells k)[i]'hi).1
  fst_refine : ∀ k i (hi : i < (cells k).length),
    ((cells (k + 1))[i * 3 ^ m]'(by
      rw [length_succ k]; have hpos : 0 < 3 ^ m := by positivity
      have h1 : (i + 1) * 3 ^ m ≤ (cells k).length * 3 ^ m := Nat.mul_le_mul_right _ hi
      have h2 : i * 3 ^ m + 3 ^ m = (i + 1) * 3 ^ m := by ring
      omega)).2.1 = ((cells k)[i]'hi).2.1
  snd_refine : ∀ k i (hi : i < (cells k).length),
    ((cells (k + 1))[i * 3 ^ m + (3 ^ m - 1)]'(by
      rw [length_succ k]; have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity)
      have h1 : (i + 1) * 3 ^ m ≤ (cells k).length * 3 ^ m := Nat.mul_le_mul_right _ hi
      have h2 : i * 3 ^ m + 3 ^ m = (i + 1) * 3 ^ m := by ring
      omega)).2.2 = ((cells k)[i]'hi).2.2
  corner_chain : ∀ k i (hi : i + 1 < (cells k).length),
    ((cells k)[i]'(Nat.lt_of_succ_lt hi)).2.2 = ((cells k)[i + 1]'hi).2.1
  measure_inter_eq_zero : ∀ k i j (hi : i < (cells k).length) (hj : j < (cells k).length),
    i ≠ j → μ (((cells k)[i]'hi).1 ∩ ((cells k)[j]'hj).1) = 0

/-- Explicit $1/m$-Hölder constant depending only on `(m, D₀, c₀)`. -/
noncomputable def chainedCellHolderConst (m : ℕ) (D₀ c₀ : ℝ) : ℝ :=
  max (6 * D₀) (D₀ / c₀) * (1 / c₀) ^ ((1 : ℝ) / (m : ℝ))

/-- Definitional equality for `chainedCellHolderConst`. -/
theorem chainedCellHolderConst_def (m : ℕ) (D₀ c₀ : ℝ) :
    chainedCellHolderConst m D₀ c₀ =
      max (6 * D₀) (D₀ / c₀) * (1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) := by rfl

/-- `chainedCellHolderConst m D₀ c₀` is strictly positive whenever `D₀ > 0` and `c₀ > 0`. -/
theorem chainedCellHolderConst_pos (m : ℕ) {D₀ c₀ : ℝ} (hD₀ : 0 < D₀) (hc₀ : 0 < c₀) :
    0 < chainedCellHolderConst m D₀ c₀ := by
  rw [chainedCellHolderConst_def]
  have : 0 < max (6 * D₀) (D₀ / c₀) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  positivity

/-- Cumulative measure breakpoint $t_{k, i} = \sum_{j < i} \mu_{\mathbb{R}}(C_{k, j})$. -/
noncomputable def chainedCellBreakpoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, if hj : j < (cells k).length then μ.real ((cells k)[j]'hj).1 else 0

/-- Definitional equality for `chainedCellBreakpoint`. -/
theorem chainedCellBreakpoint_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k i : ℕ) :
    chainedCellBreakpoint μ cells k i =
      ∑ j ∈ Finset.range i,
        if hj : j < (cells k).length then μ.real ((cells k)[j]'hj).1 else 0 := by rfl

@[simp, grind =]
theorem chainedCellBreakpoint_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k : ℕ) :
    chainedCellBreakpoint μ cells k 0 = 0 := by simp [chainedCellBreakpoint]

theorem chainedCellBreakpoint_succ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k i : ℕ) (hi : i < (cells k).length) :
    chainedCellBreakpoint μ cells k (i + 1) =
      chainedCellBreakpoint μ cells k i + μ.real ((cells k)[i]'hi).1 := by
  simp [chainedCellBreakpoint, Finset.sum_range_succ, hi]

private lemma index_mul_add_lt {a b i r : ℕ} (hi : i < a) (hr : r < b) :
    i * b + r < a * b := by
  have h1 : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  have h2 : i * b + b = (i + 1) * b := by ring
  omega

/-- Canonical level-`k` cell index for `t ∈ [0, 1]`. -/
noncomputable def chainedCellIndex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k : ℕ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, i < (cells k).length ∧ t ≤ chainedCellBreakpoint μ cells k (i + 1) then
    Nat.find h
  else 0

/-- Level-`k` piecewise-constant approximant `chainedCellApproximant μ cells k t`. -/
noncomputable def chainedCellApproximant {X : Type*} [Nonempty X] [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k : ℕ) (t : ℝ) : X :=
  if hk : chainedCellIndex μ cells k t < (cells k).length then
    ((cells k)[chainedCellIndex μ cells k t]'hk).2.2
  else Classical.arbitrary X

/-- Definitional equality for `chainedCellApproximant`. -/
theorem chainedCellApproximant_def {X : Type*} [Nonempty X] [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (k : ℕ) (t : ℝ) :
    chainedCellApproximant μ cells k t =
      if hk : chainedCellIndex μ cells k t < (cells k).length then
        ((cells k)[chainedCellIndex μ cells k t]'hk).2.2
      else Classical.arbitrary X := by rfl

/-- Measure-filling limit curve `chainedCellCurve μ cells t`. -/
noncomputable def chainedCellCurve {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (t : ℝ) : X :=
  Filter.limUnder Filter.atTop (fun k ↦ chainedCellApproximant μ cells k t)

/-- Definitional equality for `chainedCellCurve`. -/
theorem chainedCellCurve_def {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (cells : ℕ → List (Set X × X × X)) (t : ℝ) :
    chainedCellCurve μ cells t =
      Filter.limUnder Filter.atTop (fun k ↦ chainedCellApproximant μ cells k t) := by rfl

section BasicProps

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable {m : ℕ} {D₀ c₀ C₀ : ℝ} {cells : ℕ → List (Set X × X × X)}

private lemma IsChainedCellFamily.length_eq (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) :
    (cells k).length = (cells 0).length * (3 ^ m) ^ k := by
  induction k with | zero => simp | succ k ih => rw [h.length_succ k, ih, pow_succ, mul_assoc]

private lemma IsChainedCellFamily.length_pos (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) :
    0 < (cells k).length := by
  rw [h.length_eq k]; have := List.length_pos_iff_ne_nil.mpr h.ne_nil_zero; positivity

private lemma IsChainedCellFamily.measureReal_pos (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    (k i : ℕ) (hi : i < (cells k).length) : 0 < μ.real ((cells k)[i]'hi).1 := by
  have hge := h.measureReal_ge k _ (List.getElem_mem hi); have hc := h.hc₀
  have hpos : 0 < c₀ / ((3 ^ m : ℝ) ^ k) := by positivity
  linarith

private lemma IsChainedCellFamily.iUnion_eq_univ (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    (k : ℕ) : (⋃ e ∈ cells k, e.1) = Set.univ := by
  induction k with
  | zero => exact h.iUnion_zero
  | succ k ih =>
    rw [← ih]; ext x; simp only [Set.mem_iUnion, exists_prop, List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨idx, hidx, rfl⟩, hx⟩; have hpos3 : 0 < 3 ^ m := by positivity
      let i := idx / 3 ^ m; let r := idx % 3 ^ m
      have hi : i < (cells k).length := by
        rw [h.length_succ k] at hidx; exact (Nat.div_lt_iff_lt_mul hpos3).mpr hidx
      have hir : i * 3 ^ m + r = idx := by
        dsimp only [i, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (3 ^ m)
      refine ⟨(cells k)[i]'hi, ⟨i, hi, rfl⟩, ?_⟩
      rw [← h.iUnion_refine k i hi]
      exact Set.mem_iUnion.mpr ⟨⟨r, Nat.mod_lt _ hpos3⟩, by simpa [hir] using hx⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      rw [← h.iUnion_refine k i hi] at hx; rcases Set.mem_iUnion.mp hx with ⟨r, hxr⟩
      exact ⟨_, ⟨i * 3 ^ m + r.1, by rw [h.length_succ k]; exact index_mul_add_lt hi r.2, rfl⟩, hxr⟩

private lemma IsChainedCellFamily.subset_of_refine_iter
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k l i j : ℕ)
    (hi : i < (cells k).length) (hj : j < (cells (k + l)).length)
    (hlo : i * (3 ^ m) ^ l ≤ j) (hhi : j < (i + 1) * (3 ^ m) ^ l) :
    ((cells (k + l))[j]'hj).1 ⊆ ((cells k)[i]'hi).1 := by
  induction l generalizing j with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one] at hj hlo hhi ⊢
    obtain rfl : j = i := by omega
    exact Set.Subset.rfl
  | succ l ih =>
    have hpos3 : 0 < 3 ^ m := by positivity
    let q := j / 3 ^ m; let r := j % 3 ^ m
    have hqr : q * 3 ^ m + r = j := by
      dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod j (3 ^ m)
    have hqlt : q < (cells (k + l)).length := by
      rw [← Nat.add_assoc, h.length_succ (k + l)] at hj; exact (Nat.div_lt_iff_lt_mul hpos3).mpr hj
    have hqlo : i * (3 ^ m) ^ l ≤ q := by
      rw [pow_succ, ← mul_assoc] at hlo; exact (Nat.le_div_iff_mul_le hpos3).mpr hlo
    have hqhi : q < (i + 1) * (3 ^ m) ^ l := by
      rw [pow_succ, ← mul_assoc] at hhi; exact (Nat.div_lt_iff_lt_mul hpos3).mpr hhi
    have hstep : ((cells (k + (l + 1)))[j]'hj).1 ⊆ ((cells (k + l))[q]'hqlt).1 := by
      rw [← h.iUnion_refine (k + l) q hqlt]; intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨r, Nat.mod_lt _ hpos3⟩, by simpa [← Nat.add_assoc, hqr] using hx⟩
    exact hstep.trans (ih q hqlt hqlo hqhi)

private lemma IsChainedCellFamily.fst_refine_iter
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k l i : ℕ) (hi : i < (cells k).length) :
    ((cells (k + l))[i * (3 ^ m) ^ l]'(by
      rw [h.length_eq (k + l), pow_add, ← mul_assoc]
      have hpos : 0 < (3 ^ m) ^ l := by positivity
      exact Nat.mul_lt_mul_of_pos_right (by rwa [← h.length_eq k]) hpos)).2.1 =
        ((cells k)[i]'hi).2.1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hpos : 0 < (3 ^ m) ^ l := by positivity
    have hil : i * (3 ^ m) ^ l < (cells (k + l)).length := by
      rw [h.length_eq (k + l), pow_add, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by rwa [← h.length_eq k]) hpos
    simpa only [← Nat.add_assoc, pow_succ, ← mul_assoc] using
      (h.fst_refine (k + l) (i * (3 ^ m) ^ l) hil).trans ih

private lemma IsChainedCellFamily.dist_cell_chain_le (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    (k : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < (cells k).length) {x y : X}
    (hx : x ∈ ((cells k)[i]'(hij.trans_lt hj)).1) (hy : y ∈ ((cells k)[j]'hj).1) :
    dist x y ≤ ((j - i + 1 : ℕ) : ℝ) * (D₀ / (3 ^ k : ℝ)) := by
  induction j generalizing y with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa using (Metric.dist_le_diam_of_mem
      (h.isCompact_mem k _ (List.getElem_mem hj)).isBounded hx hy).trans
      (h.diam_le k _ (List.getElem_mem hj))
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp only [Nat.sub_self, zero_add, Nat.cast_one, one_mul]
      exact (Metric.dist_le_diam_of_mem
        (h.isCompact_mem k _ (List.getElem_mem hj)).isBounded hx hy).trans
        (h.diam_le k _ (List.getElem_mem hj))
    · have hj' : j < (cells k).length := Nat.lt_of_succ_lt hj
      let z := ((cells k)[j]'hj').2.2
      have hz2 : z ∈ ((cells k)[j + 1]'hj).1 := by
        dsimp only [z]; rw [h.corner_chain k j hj]; exact h.fst_mem k _ (List.getElem_mem hj)
      have hd1 := ih (Nat.le_of_lt_succ hlt) hj' hx (h.snd_mem k _ (List.getElem_mem hj'))
      have hd2 : dist z y ≤ D₀ / (3 ^ k : ℝ) :=
        (Metric.dist_le_diam_of_mem
          (h.isCompact_mem k _ (List.getElem_mem hj)).isBounded hz2 hy).trans
          (h.diam_le k _ (List.getElem_mem hj))
      have hcast : ((j + 1 - i + 1 : ℕ) : ℝ) = ((j - i + 1 : ℕ) : ℝ) + 1 := by
        rw [show j + 1 - i + 1 = (j - i + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ ((j - i + 1 : ℕ) : ℝ) * (D₀ / (3 ^ k : ℝ)) + D₀ / (3 ^ k : ℝ) := add_le_add hd1 hd2
        _ = ((j + 1 - i + 1 : ℕ) : ℝ) * (D₀ / (3 ^ k : ℝ)) := by rw [hcast]; ring

/-- Breakpoints at level `k` are strictly increasing on `[0, (cells k).length]`. -/
theorem IsChainedCellFamily.chainedCellBreakpoint_strictMono
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ (cells k).length) :
    chainedCellBreakpoint μ cells k i < chainedCellBreakpoint μ cells k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < (cells k).length := by omega
    rw [chainedCellBreakpoint_succ μ cells k j hj']; have hpos := h.measureReal_pos k j hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · linarith [ih hlt hj'.le]
    · linarith

/-- Breakpoints at level `k` are monotone on `[0, (cells k).length]`. -/
theorem IsChainedCellFamily.chainedCellBreakpoint_mono
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ (cells k).length) :
    chainedCellBreakpoint μ cells k i ≤ chainedCellBreakpoint μ cells k j :=
  hij.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦
    (h.chainedCellBreakpoint_strictMono k hlt hj).le

end BasicProps

section BorelProps

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]
variable {m : ℕ} {D₀ c₀ C₀ : ℝ} {cells : ℕ → List (Set X × X × X)}

private lemma IsChainedCellFamily.measureReal_biUnion_range
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) {s : Finset ℕ}
    (hs : ∀ j ∈ s, j < (cells k).length) :
    μ.real (⋃ j ∈ s, if hj : j < (cells k).length then ((cells k)[j]'hj).1 else ∅) =
      ∑ j ∈ s, if hj : j < (cells k).length then μ.real ((cells k)[j]'hj).1 else 0 := by
  let f : ℕ → Set X := fun j ↦ if hj : j < (cells k).length then ((cells k)[j]'hj).1 else ∅
  have hd : Set.Pairwise (↑s) (Function.onFun (AEDisjoint μ) f) := fun a ha b hb hab ↦ by
    simp only [Function.onFun, AEDisjoint, f, hs a ha, hs b hb, ↓reduceDIte]
    exact h.measure_inter_eq_zero k a b (hs a ha) (hs b hb) hab
  have hm : ∀ j ∈ s, NullMeasurableSet (f j) μ := fun j hj ↦ by
    simp only [f, hs j hj, ↓reduceDIte]
    exact (h.isCompact_mem k _
      (List.getElem_mem (hs j hj))).isClosed.measurableSet.nullMeasurableSet
  rw [Measure.real, measure_biUnion_finset₀ hd hm,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [f, hs j hj, Measure.real]

/-- At the end of level `k`, the cumulative breakpoint equals `1`. -/
theorem IsChainedCellFamily.chainedCellBreakpoint_length
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) :
    chainedCellBreakpoint μ cells k (cells k).length = 1 := by
  rw [chainedCellBreakpoint_def,
    ← h.measureReal_biUnion_range k (fun _ hj ↦ Finset.mem_range.mp hj)]
  have hunion : (⋃ j ∈ Finset.range (cells k).length,
      if hj : j < (cells k).length then ((cells k)[j]'hj).1 else ∅) = Set.univ := by
    rw [← h.iUnion_eq_univ k]; ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_range, List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, by simpa [hj] using hxj⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hxj⟩ ↦ ⟨j, hj, by simpa [hj] using hxj⟩⟩
  rw [hunion, probReal_univ]

/-- Refinement preserves cumulative breakpoints: $t_{k+1, i \cdot 3^m} = t_{k, i}$. -/
theorem IsChainedCellFamily.chainedCellBreakpoint_refine
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k i : ℕ) (hi : i ≤ (cells k).length) :
    chainedCellBreakpoint μ cells (k + 1) (i * 3 ^ m) =
      chainedCellBreakpoint μ cells k i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < (cells k).length := by omega
    rw [show (i + 1) * 3 ^ m = i * 3 ^ m + 3 ^ m by ring, chainedCellBreakpoint_def,
      Finset.sum_range_add, ← chainedCellBreakpoint_def, ih hi'.le,
      chainedCellBreakpoint_succ μ cells k i hi']
    congr 1
    let s := (Finset.range (3 ^ m)).image (fun r ↦ i * 3 ^ m + r)
    have hs : ∀ j ∈ s, j < (cells (k + 1)).length := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      rw [h.length_succ k]; exact index_mul_add_lt hi' (Finset.mem_range.mp hr)
    have hunion : ((cells k)[i]'hi').1 =
        ⋃ j ∈ s, if hj : j < (cells (k + 1)).length then ((cells (k + 1))[j]'hj).1 else ∅ := by
      rw [← h.iUnion_refine k i hi']; ext x
      simp only [Set.mem_iUnion, exists_prop, s, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨r, hxr⟩ ↦
        ⟨i * 3 ^ m + r.1, ⟨r.1, r.2, rfl⟩, by
          simpa [show i * 3 ^ m + r.1 < (cells (k + 1)).length by
            rw [h.length_succ k]; exact index_mul_add_lt hi' r.2] using hxr⟩,
        fun ⟨_, ⟨r, hr, rfl⟩, hxj⟩ ↦
        ⟨⟨r, hr⟩, by
          simpa [show i * 3 ^ m + r < (cells (k + 1)).length by
            rw [h.length_succ k]; exact index_mul_add_lt hi' hr] using hxj⟩⟩
    rw [hunion, h.measureReal_biUnion_range (k + 1) hs,
      Finset.sum_image (fun _ _ _ _ hab ↦ Nat.add_left_cancel hab)]

/-- Iterated breakpoint preservation: $t_{k + l, i \cdot (3^m)^l} = t_{k, i}$. -/
theorem IsChainedCellFamily.chainedCellBreakpoint_refine_iter
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k l i : ℕ) (hi : i ≤ (cells k).length) :
    chainedCellBreakpoint μ cells (k + l) (i * (3 ^ m) ^ l) =
      chainedCellBreakpoint μ cells k i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hil : i * (3 ^ m) ^ l ≤ (cells (k + l)).length := by
      rw [h.length_eq (k + l), pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by rwa [← h.length_eq k])
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc, h.chainedCellBreakpoint_refine (k + l) _ hil, ih]

private lemma IsChainedCellFamily.exists_cellIndex_spec
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let i := chainedCellIndex μ cells k t
    i < (cells k).length ∧
      t ∈ Set.Icc (chainedCellBreakpoint μ cells k i)
        (chainedCellBreakpoint μ cells k (i + 1)) ∧
      (∀ j, j < i → chainedCellBreakpoint μ cells k (j + 1) < t) := by
  classical
  have hNpos := h.length_pos k
  have hex : ∃ j, j < (cells k).length ∧ t ≤ chainedCellBreakpoint μ cells k (j + 1) :=
    ⟨(cells k).length - 1, Nat.sub_lt hNpos Nat.one_pos, by
      rw [Nat.sub_add_cancel hNpos, h.chainedCellBreakpoint_length k]; exact ht.2⟩
  have hdef : chainedCellIndex μ cells k t = Nat.find hex := by simp [chainedCellIndex, hex]
  have hspec := Nat.find_spec hex
  have hmin : ∀ j, j < Nat.find hex → chainedCellBreakpoint μ cells k (j + 1) < t := by
    intro j hj; by_contra! hle; exact Nat.find_min hex hj ⟨hj.trans hspec.1, hle⟩
  refine ⟨hdef ▸ hspec.1, ⟨?_, hdef ▸ hspec.2⟩, fun j hj ↦ hmin j (hdef ▸ hj)⟩
  rw [hdef]
  cases hfind : Nat.find hex with
  | zero => rw [chainedCellBreakpoint_zero]; exact ht.1
  | succ j => exact (hmin j (by omega)).le

private lemma IsChainedCellFamily.approximant_mem_cell_of_mem_Icc
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) [Nonempty X] (k l i : ℕ)
    (hi : i < (cells k).length) {t : ℝ}
    (ht : t ∈ Set.Icc (chainedCellBreakpoint μ cells k i)
      (chainedCellBreakpoint μ cells k (i + 1))) :
    chainedCellApproximant μ cells (k + l) t ∈ ((cells k)[i]'hi).1 := by
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(chainedCellBreakpoint_zero μ cells k ▸
        h.chainedCellBreakpoint_mono k (Nat.zero_le i) hi.le).trans ht.1,
     ht.2.trans ((h.chainedCellBreakpoint_mono k hi le_rfl).trans
        (h.chainedCellBreakpoint_length k).le)⟩
  rcases h.exists_cellIndex_spec (k + l) ht01 with ⟨hj, hmem, hmin⟩
  set j := chainedCellIndex μ cells (k + l) t
  have hbp_lo := h.chainedCellBreakpoint_refine_iter k l i hi.le
  have hbp_hi := h.chainedCellBreakpoint_refine_iter k l (i + 1) hi
  have hj_lt_hi : j < (i + 1) * (3 ^ m) ^ l := by
    by_contra! hge
    have hpos : 0 < (3 ^ m) ^ l := by positivity
    have h1le : 1 ≤ (i + 1) * (3 ^ m) ^ l := Nat.mul_pos (Nat.succ_pos i) hpos
    have hlt := hmin ((i + 1) * (3 ^ m) ^ l - 1) (by omega)
    rw [Nat.sub_add_cancel h1le, hbp_hi] at hlt; linarith [ht.2]
  rw [chainedCellApproximant_def, dite_eq_left (c := chainedCellIndex μ cells (k + l) t < _)]
  · by_cases hj_lo : i * (3 ^ m) ^ l ≤ j
    · exact h.subset_of_refine_iter k l i j hi hj hj_lo hj_lt_hi
        (h.snd_mem (k + l) _ (List.getElem_mem hj))
    · have hj_succ_eq : j + 1 = i * (3 ^ m) ^ l := by
        by_contra hne
        have hlt_idx : j + 1 < i * (3 ^ m) ^ l := by omega
        have hlen_le : i * (3 ^ m) ^ l ≤ (cells (k + l)).length := by
          rw [h.length_eq (k + l), pow_add, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by rw [← h.length_eq k]; exact hi.le)
        have hbp_lt := h.chainedCellBreakpoint_strictMono (k + l) hlt_idx hlen_le
        linarith [hmem.2, ht.1, hbp_lo]
      have hj1 : j + 1 < (cells (k + l)).length := by
        rw [hj_succ_eq, h.length_eq (k + l), pow_add, ← mul_assoc]
        have hpos : 0 < (3 ^ m) ^ l := by positivity
        exact Nat.mul_lt_mul_of_pos_right (by rwa [← h.length_eq k]) hpos
      rw [h.corner_chain (k + l) j hj1]
      have heq : ((cells (k + l))[j + 1]'hj1).2.1 = ((cells k)[i]'hi).2.1 := by
        simpa [hj_succ_eq] using h.fst_refine_iter k l i hi
      rw [heq]; exact h.fst_mem k _ (List.getElem_mem hi)
  · exact hj

/-- Uniform Cauchy estimate for `chainedCellApproximant` on `[0, 1]`. -/
theorem IsChainedCellFamily.dist_approximant_le (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (chainedCellApproximant μ cells k₁ t) (chainedCellApproximant μ cells k₂ t) ≤
      D₀ / (3 ^ k₁ : ℝ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases h.exists_cellIndex_spec k₁ ht with ⟨hi, hmem, _⟩
  exact (Metric.dist_le_diam_of_mem (h.isCompact_mem k₁ _ (List.getElem_mem hi)).isBounded
    (by simpa using h.approximant_mem_cell_of_mem_Icc k₁ 0 _ hi hmem)
    (h.approximant_mem_cell_of_mem_Icc k₁ l _ hi hmem)).trans (h.diam_le k₁ _ (List.getElem_mem hi))

private lemma IsChainedCellFamily.length_zero_le (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) :
    ((cells 0).length : ℝ) ≤ 1 / c₀ := by
  have hc₀ := h.hc₀
  have hsum : ((cells 0).length : ℝ) * c₀ ≤ chainedCellBreakpoint μ cells 0 (cells 0).length := by
    rw [chainedCellBreakpoint_def]
    calc ((cells 0).length : ℝ) * c₀ = ∑ _j ∈ Finset.range (cells 0).length, c₀ := by simp
      _ ≤ ∑ j ∈ Finset.range (cells 0).length,
          if hj : j < (cells 0).length then μ.real ((cells 0)[j]'hj).1 else 0 :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          simpa [hj'] using h.measureReal_ge 0 _ (List.getElem_mem hj')
  rw [h.chainedCellBreakpoint_length 0] at hsum; exact (le_div_iff₀ hc₀).mpr hsum

end BorelProps

section Properties

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]
variable {m : ℕ} {D₀ c₀ C₀ : ℝ} {cells : ℕ → List (Set X × X × X)}

/-- `chainedCellApproximant μ cells` converges uniformly on `[0, 1]` to `chainedCellCurve μ cells`.
-/
theorem IsChainedCellFamily.tendstoUniformlyOn_chainedCellCurve
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) [Nonempty X] :
    TendstoUniformlyOn (fun k ↦ chainedCellApproximant μ cells k)
      (chainedCellCurve μ cells) Filter.atTop (Set.Icc (0 : ℝ) 1) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ D₀ / (3 ^ k : ℝ)) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 3) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, mul_zero] using hinv.const_mul D₀
  have hcauchy : UniformCauchySeqOn (fun k ↦ chainedCellApproximant μ cells k)
      Filter.atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    rcases (Metric.tendsto_atTop.mp h0 ε hε) with ⟨N, hN⟩
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
    have hD₀ := h.hD₀; have h13 : (1 : ℝ) ≤ 3 := by norm_num
    have hlt : D₀ / (3 ^ N : ℝ) < ε := by
      have hnn := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hnn; exact hnn
    have hle : dist (chainedCellApproximant μ cells k₁ t)
        (chainedCellApproximant μ cells k₂ t) ≤ D₀ / (3 ^ N : ℝ) := by
      rcases le_total k₁ k₂ with h12 | h21
      · exact (h.dist_approximant_le h12 ht).trans (by gcongr)
      · rw [dist_comm]; exact (h.dist_approximant_le h21 ht).trans (by gcongr)
    exact hle.trans_lt hlt
  refine hcauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
  rw [chainedCellCurve_def]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht))

/-- Pointwise convergence of `chainedCellApproximant` to `chainedCellCurve` on `[0, 1]`. -/
theorem IsChainedCellFamily.tendsto_chainedCellCurve (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ chainedCellApproximant μ cells k t) Filter.atTop
      (𝓝 (chainedCellCurve μ cells t)) :=
  (h.tendstoUniformlyOn_chainedCellCurve).tendsto_at ht

/-- **Cell localization**: if `t ∈ [t_{k, i}, t_{k, i+1}]`, then `chainedCellCurve μ cells t` lies
in `((cells k)[i]'hi).1`. -/
theorem IsChainedCellFamily.chainedCellCurve_mem_cell (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] (k i : ℕ) (hi : i < (cells k).length) {t : ℝ}
    (ht : t ∈ Set.Icc (chainedCellBreakpoint μ cells k i)
      (chainedCellBreakpoint μ cells k (i + 1))) :
    chainedCellCurve μ cells t ∈ ((cells k)[i]'hi).1 := by
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(chainedCellBreakpoint_zero μ cells k ▸
        h.chainedCellBreakpoint_mono k (Nat.zero_le i) hi.le).trans ht.1,
     ht.2.trans ((h.chainedCellBreakpoint_mono k hi le_rfl).trans
        (h.chainedCellBreakpoint_length k).le)⟩
  have htend : Filter.Tendsto (fun l ↦ chainedCellApproximant μ cells (k + l) t) Filter.atTop
      (𝓝 (chainedCellCurve μ cells t)) := by
    simpa [Function.comp_def, Nat.add_comm] using
      (h.tendsto_chainedCellCurve ht01).comp (Filter.tendsto_add_atTop_nat k)
  exact (h.isCompact_mem k _ (List.getElem_mem hi)).isClosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun l ↦ h.approximant_mem_cell_of_mem_Icc k l i hi ht)

/-- **$1/m$-Hölder continuity** of `chainedCellCurve μ cells` on `[0, 1]` with explicit constant
`chainedCellHolderConst m D₀ c₀` depending only on `(m, D₀, c₀)`. -/
theorem IsChainedCellFamily.dist_chainedCellCurve_le (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (chainedCellCurve μ cells s) (chainedCellCurve μ cells t) ≤
      chainedCellHolderConst m D₀ c₀ * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm)
  have hexp_pos : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  have hc₀ := h.hc₀; have hD₀ := h.hD₀
  rcases eq_or_ne s t with rfl | hne
  · have := chainedCellHolderConst_pos m hD₀ hc₀
    simp only [dist_self, sub_self, abs_zero]; positivity
  have hδpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hbase_gt1 : (1 : ℝ) < (3 ^ m : ℝ) := by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by positivity) h.hm
    exact_mod_cast (show 1 < 3 ^ m by omega)
  by_cases hbig : c₀ ≤ |s - t|
  · rcases h.exists_cellIndex_spec 0 hs with ⟨hi, hsi, _⟩
    rcases h.exists_cellIndex_spec 0 ht with ⟨hj, htj, _⟩
    have hxs := h.chainedCellCurve_mem_cell 0 _ hi hsi
    have hxt := h.chainedCellCurve_mem_cell 0 _ hj htj
    have hdist0 : dist (chainedCellCurve μ cells s) (chainedCellCurve μ cells t) ≤
        ((cells 0).length : ℝ) * D₀ := by
      rcases le_total (chainedCellIndex μ cells 0 s) (chainedCellIndex μ cells 0 t) with hle | hle
      · refine (h.dist_cell_chain_le 0 hle hj hxs hxt).trans ?_
        simp only [pow_zero, div_one]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : _ ≤ (cells 0).length)) hD₀.le
      · rw [dist_comm]; refine (h.dist_cell_chain_le 0 hle hi hxt hxs).trans ?_
        simp only [pow_zero, div_one]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : _ ≤ (cells 0).length)) hD₀.le
    have hrpow : (1 : ℝ) ≤ (1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hδpos.le]
      exact Real.one_le_rpow (by rw [one_div, inv_mul_eq_div, one_le_div hc₀]; exact hbig)
        hexp_pos.le
    calc dist (chainedCellCurve μ cells s) (chainedCellCurve μ cells t)
        ≤ ((cells 0).length : ℝ) * D₀ := hdist0
      _ ≤ (1 / c₀) * D₀ := mul_le_mul_of_nonneg_right h.length_zero_le hD₀.le
      _ = D₀ / c₀ * 1 := by ring
      _ ≤ max (6 * D₀) (D₀ / c₀) *
            ((1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) * |s - t| ^ ((1 : ℝ) / (m : ℝ))) :=
          mul_le_mul (le_max_right _ _) hrpow zero_le_one
            (le_trans (by positivity) (le_max_left _ _))
      _ = chainedCellHolderConst m D₀ c₀ * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
          rw [chainedCellHolderConst_def]; ring
  · push Not at hbig
    have htend : Filter.Tendsto (fun k : ℕ ↦ c₀ / ((3 ^ m : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((3 ^ m : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase_gt1)
      simpa [div_eq_mul_inv, inv_pow, mul_zero] using hinv.const_mul c₀
    have hex : ∃ k : ℕ, c₀ / ((3 ^ m : ℝ) ^ k) ≤ |s - t| := by
      rcases (Metric.tendsto_atTop.mp htend |s - t| hδpos) with ⟨k, hk⟩
      have hlt := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact ⟨k, hlt.le⟩
    classical
    let k := Nat.find hex
    have hk_le : c₀ / ((3 ^ m : ℝ) ^ k) ≤ |s - t| := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have : c₀ ≤ |s - t| := by simpa [show k = 0 by omega] using hk_le
      linarith
    let k' := k - 1; have hk_eq : k = k' + 1 := by omega
    have hk'_gt : |s - t| < c₀ / ((3 ^ m : ℝ) ^ k') := by
      by_contra! hle; exact Nat.find_min hex (show k' < k by omega) hle
    rcases h.exists_cellIndex_spec k' hs with ⟨hi, hsi, _⟩
    rcases h.exists_cellIndex_spec k' ht with ⟨hj, htj, _⟩
    set i := chainedCellIndex μ cells k' s; set j := chainedCellIndex μ cells k' t
    have hxs := h.chainedCellCurve_mem_cell k' i hi hsi
    have hxt := h.chainedCellCurve_mem_cell k' j hj htj
    have hadj : ∀ (a b : ℕ) (_ : a < (cells k').length) (_ : b < (cells k').length),
        a + 2 ≤ b → ∀ u v,
          u ∈ Set.Icc (chainedCellBreakpoint μ cells k' a)
            (chainedCellBreakpoint μ cells k' (a + 1)) →
          v ∈ Set.Icc (chainedCellBreakpoint μ cells k' b)
            (chainedCellBreakpoint μ cells k' (b + 1)) →
          c₀ / ((3 ^ m : ℝ) ^ k') ≤ |u - v| := by
      intro a b ha hb hab u v hu hv
      have ha1 : a + 1 < (cells k').length := by omega
      have hbp_mid := h.chainedCellBreakpoint_mono k' hab hb.le
      have hstep : c₀ / ((3 ^ m : ℝ) ^ k') ≤
          chainedCellBreakpoint μ cells k' (a + 2) -
            chainedCellBreakpoint μ cells k' (a + 1) := by
        rw [chainedCellBreakpoint_succ μ cells k' (a + 1) ha1, add_sub_cancel_left]
        exact h.measureReal_ge k' _ (List.getElem_mem ha1)
      calc c₀ / ((3 ^ m : ℝ) ^ k') ≤ v - u := hstep.trans (by linarith [hu.2, hv.1, hbp_mid])
        _ ≤ |v - u| := le_abs_self _
        _ = |u - v| := abs_sub_comm v u
    have hdist_k' : dist (chainedCellCurve μ cells s) (chainedCellCurve μ cells t) ≤
        2 * (D₀ / (3 ^ k' : ℝ)) := by
      have hnn : 0 ≤ D₀ / (3 ^ k' : ℝ) := by positivity
      rcases le_total i j with hle | hle
      · have hdiff : j ≤ i + 1 := by by_contra! hgt; linarith [hadj i j hi hj hgt s t hsi htj]
        have hnat : ((j - i + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show j - i + 1 ≤ 2 by omega)
        exact (h.dist_cell_chain_le k' hle hj hxs hxt).trans (by nlinarith)
      · have hdiff : i ≤ j + 1 := by
          by_contra! hgt; rw [abs_sub_comm] at hk'_gt; linarith [hadj j i hj hi hgt t s htj hsi]
        rw [dist_comm]
        have hnat : ((i - j + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show i - j + 1 ≤ 2 by omega)
        exact (h.dist_cell_chain_le k' hle hi hxt hxs).trans (by nlinarith)
    have hpow_le : (1 : ℝ) / ((3 ^ k : ℝ) ^ m) ≤ |s - t| / c₀ := by
      rw [le_div_iff₀ hc₀, ← pow_mul, mul_comm k m, pow_mul]
      have h2 : (1 : ℝ) / ((3 ^ m : ℝ) ^ k) * c₀ ≤ |s - t| := by
        rw [one_div_mul_eq_div]; exact hk_le
      simpa [← Nat.cast_pow, Nat.pow_right_comm] using h2
    have hrpow_step : (1 : ℝ) / (3 ^ k : ℝ) ≤ (|s - t| / c₀) ^ ((1 : ℝ) / (m : ℝ)) := by
      have hbase_nn : (0 : ℝ) ≤ 1 / (3 ^ k : ℝ) := by positivity
      have hlhs : ((1 : ℝ) / (3 ^ k : ℝ)) =
          (((1 : ℝ) / (3 ^ k : ℝ)) ^ (m : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hmpos.ne', Real.rpow_one]
      rw [hlhs, Real.rpow_natCast, one_div_pow]
      exact Real.rpow_le_rpow (by positivity) hpow_le hexp_pos.le
    have hscale : 2 * (D₀ / (3 ^ k' : ℝ)) ≤
        6 * D₀ * (1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
      have h3 : (3 ^ k : ℝ) = (3 ^ k' : ℝ) * 3 := by rw [hk_eq, pow_succ]
      have h1 : 2 * (D₀ / (3 ^ k' : ℝ)) = 6 * D₀ * (1 / (3 ^ k : ℝ)) := by
        rw [h3]; field_simp; ring
      have hmul_rpow : (|s - t| / c₀) ^ ((1 : ℝ) / (m : ℝ)) =
          (1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) hδpos.le, one_div_mul_eq_div]
      calc 2 * (D₀ / (3 ^ k' : ℝ)) = 6 * D₀ * (1 / (3 ^ k : ℝ)) := h1
        _ ≤ 6 * D₀ * (|s - t| / c₀) ^ ((1 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_step (by positivity)
        _ = 6 * D₀ * (1 / c₀) ^ ((1 : ℝ) / (m : ℝ)) * |s - t| ^ ((1 : ℝ) / (m : ℝ)) := by
            rw [hmul_rpow]; ring
    exact hdist_k'.trans (hscale.trans (by
      rw [chainedCellHolderConst_def]; gcongr; exact le_max_left _ _))

/-- `chainedCellCurve μ cells` is continuous on `[0, 1]`. -/
theorem IsChainedCellFamily.continuousOn_chainedCellCurve
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) [Nonempty X] :
    ContinuousOn (chainedCellCurve μ cells) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  have hBpos : 0 < chainedCellHolderConst m D₀ c₀ := chainedCellHolderConst_pos m h.hD₀ h.hc₀
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm)
  have hexp_pos : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  let δ : ℝ := (ε / (2 * chainedCellHolderConst m D₀ c₀)) ^ m
  refine ⟨δ, by positivity, fun s hs hst ↦ ?_⟩
  have hlt : |s - t| < δ := by simpa [Real.dist_eq] using hst
  have hrpow : |s - t| ^ ((1 : ℝ) / (m : ℝ)) ≤ ε / (2 * chainedCellHolderConst m D₀ c₀) := by
    have hr := Real.rpow_le_rpow (abs_nonneg _) hlt.le hexp_pos.le
    have hδr : δ ^ ((1 : ℝ) / (m : ℝ)) = ε / (2 * chainedCellHolderConst m D₀ c₀) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hmpos.ne', Real.rpow_one]
    exact hδr ▸ hr
  calc dist (chainedCellCurve μ cells s) (chainedCellCurve μ cells t)
      ≤ chainedCellHolderConst m D₀ c₀ * |s - t| ^ ((1 : ℝ) / (m : ℝ)) :=
        h.dist_chainedCellCurve_le hs ht
    _ ≤ chainedCellHolderConst m D₀ c₀ * (ε / (2 * chainedCellHolderConst m D₀ c₀)) :=
        mul_le_mul_of_nonneg_left hrpow hBpos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Exact cell image**: `h '' [t_{k, i}, t_{k, i+1}] = ((cells k)[i]'hi).1`. -/
theorem IsChainedCellFamily.image_Icc_breakpoint (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] (k i : ℕ) (hi : i < (cells k).length) :
    chainedCellCurve μ cells ''
      Set.Icc (chainedCellBreakpoint μ cells k i) (chainedCellBreakpoint μ cells k (i + 1)) =
      ((cells k)[i]'hi).1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩; exact h.chainedCellCurve_mem_cell k i hi ht
  · intro x hx
    have hstep : ∀ (l j : ℕ) (hj : j < (cells (k + l)).length),
        x ∈ ((cells (k + l))[j]'hj).1 →
        ∃ (j' : ℕ) (hj' : j' < (cells (k + (l + 1))).length),
          j * 3 ^ m ≤ j' ∧ j' < (j + 1) * 3 ^ m ∧ x ∈ ((cells (k + (l + 1)))[j']'hj').1 := by
      intro l j hj hxj; rw [← h.iUnion_refine (k + l) j hj] at hxj
      rcases Set.mem_iUnion.mp hxj with ⟨r, hxr⟩
      have hj' : j * 3 ^ m + r.1 < (cells (k + (l + 1))).length := by
        rw [← Nat.add_assoc, h.length_succ (k + l)]; exact index_mul_add_lt hj r.2
      refine ⟨j * 3 ^ m + r.1, hj', Nat.le_add_right _ _, ?_, by simpa [← Nat.add_assoc] using hxr⟩
      have hmul : (j + 1) * 3 ^ m = j * 3 ^ m + 3 ^ m := by ring
      omega
    let tower : ∀ l : ℕ, {j : ℕ // ∃ hj : j < (cells (k + l)).length,
        x ∈ ((cells (k + l))[j]'hj).1} :=
      Nat.rec ⟨i, hi, hx⟩ fun l prev ↦
        let hnext := hstep l prev.1 prev.2.1 prev.2.2
        ⟨hnext.choose, hnext.choose_spec.1, hnext.choose_spec.2.2.2⟩
    have htower_step : ∀ l : ℕ,
        (tower l).1 * 3 ^ m ≤ (tower (l + 1)).1 ∧ (tower (l + 1)).1 < ((tower l).1 + 1) * 3 ^ m :=
      fun l ↦
        let hnext := hstep l (tower l).1 (tower l).2.1 (tower l).2.2
        ⟨hnext.choose_spec.2.1, hnext.choose_spec.2.2.1⟩
    let a : ℕ → ℝ := fun l ↦ chainedCellBreakpoint μ cells (k + l) (tower l).1
    let b : ℕ → ℝ := fun l ↦ chainedCellBreakpoint μ cells (k + l) ((tower l).1 + 1)
    have hab : ∀ l : ℕ, a l ≤ b l := fun l ↦
      h.chainedCellBreakpoint_mono (k + l) (Nat.le_succ _) (tower l).2.1
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun l ↦ by
      calc a l = chainedCellBreakpoint μ cells (k + l + 1) ((tower l).1 * 3 ^ m) :=
            (h.chainedCellBreakpoint_refine (k + l) (tower l).1 (tower l).2.1.le).symm
        _ ≤ chainedCellBreakpoint μ cells (k + l + 1) (tower (l + 1)).1 :=
            h.chainedCellBreakpoint_mono (k + l + 1) (htower_step l).1 (tower (l + 1)).2.1.le
    have hb_anti : Antitone b := antitone_nat_of_succ_le fun l ↦ by
      have hlen_le : ((tower l).1 + 1) * 3 ^ m ≤ (cells (k + l + 1)).length := by
        rw [h.length_succ (k + l)]; exact Nat.mul_le_mul_right _ (tower l).2.1
      calc b (l + 1) ≤ chainedCellBreakpoint μ cells (k + l + 1) (((tower l).1 + 1) * 3 ^ m) :=
            h.chainedCellBreakpoint_mono (k + l + 1) (htower_step l).2 hlen_le
        _ = b l := h.chainedCellBreakpoint_refine (k + l) ((tower l).1 + 1) (tower l).2.1
    have ha_bdd : BddAbove (Set.range a) := ⟨b 0, by
      rintro _ ⟨l, rfl⟩; exact (hab l).trans (hb_anti (Nat.zero_le l))⟩
    let t := ⨆ l, a l
    have ht_mem : ∀ l : ℕ, t ∈ Set.Icc (a l) (b l) := fun l ↦
      ⟨le_ciSup ha_bdd l, ciSup_le fun j ↦ by
        rcases le_total j l with hjl | hlj
        · exact (ha_mono hjl).trans (hab l)
        · exact (hab j).trans (hb_anti hlj)⟩
    refine ⟨t, ht_mem 0, ?_⟩
    have hdist_le : ∀ l : ℕ, dist (chainedCellCurve μ cells t) x ≤ D₀ / (3 ^ (k + l) : ℝ) := fun l ↦
      (Metric.dist_le_diam_of_mem
        (h.isCompact_mem (k + l) _ (List.getElem_mem (tower l).2.1)).isBounded
        (h.chainedCellCurve_mem_cell (k + l) (tower l).1 (tower l).2.1 (ht_mem l))
        (tower l).2.2).trans (h.diam_le (k + l) _ (List.getElem_mem (tower l).2.1))
    have htend0 : Filter.Tendsto (fun l : ℕ ↦ D₀ / (3 ^ (k + l) : ℝ)) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun l : ℕ ↦ ((1 : ℝ) / 3) ^ l) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [pow_add, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm, inv_pow,
        mul_zero] using hinv.const_mul (D₀ / (3 ^ k : ℝ))
    exact dist_le_zero.mp (ge_of_tendsto' htend0 hdist_le)

/-- **Surjectivity**: `chainedCellCurve μ cells '' Set.Icc 0 1 = Set.univ`. -/
theorem IsChainedCellFamily.image_Icc_zero_one (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells)
    [Nonempty X] : chainedCellCurve μ cells '' Set.Icc (0 : ℝ) 1 = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]
  have hx : x ∈ ⋃ e ∈ cells 0, e.1 := h.iUnion_zero.symm ▸ Set.mem_univ x
  simp only [Set.mem_iUnion, exists_prop, List.mem_iff_getElem] at hx
  rcases hx with ⟨_, ⟨i, hi, rfl⟩, hxi⟩; rw [← h.image_Icc_breakpoint 0 i hi] at hxi
  rcases hxi with ⟨t, ht, rfl⟩
  exact ⟨t, ⟨(chainedCellBreakpoint_zero μ cells 0 ▸
      h.chainedCellBreakpoint_mono 0 (Nat.zero_le i) hi.le).trans ht.1,
    ht.2.trans ((h.chainedCellBreakpoint_mono 0 hi le_rfl).trans
      (h.chainedCellBreakpoint_length 0).le)⟩, rfl⟩

/-- **Exact prefix measure**: for every `a ∈ Set.Icc 0 1`, `μ.real (h '' Set.Icc 0 a) = a`. -/
theorem IsChainedCellFamily.measureReal_image_Icc_zero
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) [Nonempty X] {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    μ.real (chainedCellCurve μ cells '' Set.Icc 0 a) = a := by
  have hbound : ∀ k : ℕ, |μ.real (chainedCellCurve μ cells '' Set.Icc 0 a) - a| ≤
      C₀ / ((3 ^ m : ℝ) ^ k) := by
    intro k; rcases h.exists_cellIndex_spec k ha with ⟨hi, hai, _⟩
    set i := chainedCellIndex μ cells k a
    let Ulo : Set X := ⋃ j ∈ Finset.range i,
      if hj : j < (cells k).length then ((cells k)[j]'hj).1 else ∅
    let Uhi : Set X := ⋃ j ∈ Finset.range (i + 1),
      if hj : j < (cells k).length then ((cells k)[j]'hj).1 else ∅
    have hsub_lo : Ulo ⊆ chainedCellCurve μ cells '' Set.Icc 0 a := by
      intro x hx; simp only [Ulo, Set.mem_iUnion, exists_prop, Finset.mem_range] at hx
      rcases hx with ⟨j, hj, hxj⟩; have hj' : j < (cells k).length := hj.trans hi
      simp only [hj', ↓reduceDIte] at hxj; rw [← h.image_Icc_breakpoint k j hj'] at hxj
      rcases hxj with ⟨t, ht, rfl⟩
      exact ⟨t, ⟨(chainedCellBreakpoint_zero μ cells k ▸
          h.chainedCellBreakpoint_mono k (Nat.zero_le j) hj'.le).trans ht.1,
        ht.2.trans ((h.chainedCellBreakpoint_mono k hj hi.le).trans hai.1)⟩, rfl⟩
    have hsub_hi : chainedCellCurve μ cells '' Set.Icc 0 a ⊆ Uhi := by
      rintro _ ⟨t, ht, rfl⟩
      rcases h.exists_cellIndex_spec k ⟨ht.1, ht.2.trans ha.2⟩ with ⟨hj, htj, hmin_t⟩
      set j := chainedCellIndex μ cells k t
      have hj_le : j ≤ i := by by_contra! hgt; linarith [hmin_t i hgt, ht.2, hai.2]
      simp only [Uhi, Set.mem_iUnion, exists_prop, Finset.mem_range]
      exact ⟨j, Nat.lt_succ_of_le hj_le, by simpa [hj] using h.chainedCellCurve_mem_cell k j hj htj⟩
    have hμlo : μ.real Ulo = chainedCellBreakpoint μ cells k i := by
      rw [h.measureReal_biUnion_range k (fun j hj ↦ (Finset.mem_range.mp hj).trans hi),
        chainedCellBreakpoint_def]
    have hμhi : μ.real Uhi = chainedCellBreakpoint μ cells k (i + 1) := by
      rw [h.measureReal_biUnion_range k (fun j hj ↦ by have := Finset.mem_range.mp hj; omega),
        chainedCellBreakpoint_def]
    have hle1 : chainedCellBreakpoint μ cells k i ≤
        μ.real (chainedCellCurve μ cells '' Set.Icc 0 a) := by
      rw [← hμlo, Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_lo)
    have hle2 : μ.real (chainedCellCurve μ cells '' Set.Icc 0 a) ≤
        chainedCellBreakpoint μ cells k (i + 1) := by
      rw [← hμhi, Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_hi)
    have hgap : chainedCellBreakpoint μ cells k (i + 1) - chainedCellBreakpoint μ cells k i ≤
        C₀ / ((3 ^ m : ℝ) ^ k) := by
      rw [chainedCellBreakpoint_succ μ cells k i hi, add_sub_cancel_left]
      exact h.measureReal_le k _ (List.getElem_mem hi)
    rw [abs_le]; exact ⟨by linarith [hai.2], by linarith [hai.1]⟩
  have hbase_gt1 : (1 : ℝ) < (3 ^ m : ℝ) := by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by positivity) h.hm
    exact_mod_cast (show 1 < 3 ^ m by omega)
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ C₀ / ((3 ^ m : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((3 ^ m : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase_gt1)
    simpa [div_eq_mul_inv, inv_pow, mul_zero] using hinv.const_mul C₀
  have habs0 : |μ.real (chainedCellCurve μ cells '' Set.Icc 0 a) - a| ≤ 0 :=
    ge_of_tendsto' htend0 hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _)))

/-- Existence form of the $1/m$-Hölder measure-filling curve theorem for a chained cell family. -/
theorem IsChainedCellFamily.exists_holder_measure_filling_curve
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) :
    ∃ (B : ℝ) (f : ℝ → X),
      0 < B ∧
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
      f '' Set.Icc (0 : ℝ) 1 = Set.univ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (f s) (f t) ≤ B * |s - t| ^ ((1 : ℝ) / (m : ℝ))) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, μ.real (f '' Set.Icc 0 a) = a) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  exact ⟨chainedCellHolderConst m D₀ c₀, chainedCellCurve μ cells,
    chainedCellHolderConst_pos m h.hD₀ h.hc₀, h.continuousOn_chainedCellCurve,
    h.image_Icc_zero_one, fun _ hs _ ht ↦ h.dist_chainedCellCurve_le hs ht,
    fun _ ha ↦ h.measureReal_image_Icc_zero ha⟩

/-- **Prescribed-measure partition theorem** for any chained cell family: given positive weights
`ℓ : Fin n → ℝ` summing to `1`, there is a measurable pairwise disjoint partition `V : Fin n → Set
X` with `μ.real (V k) = ℓ k`, `μ (V k) = ENNReal.ofReal (ℓ k)`, and
`Metric.diam (V k) ≤ chainedCellHolderConst m D₀ c₀ * (ℓ k) ^ (1 / m)`. -/
theorem IsChainedCellFamily.exists_prescribed_measure_partition
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) {n : ℕ} (hn : 1 ≤ n)
    (ℓ : Fin n → ℝ) (hℓ_pos : ∀ k, 0 < ℓ k) (hℓ_sum : ∑ k, ℓ k = 1) :
    ∃ V : Fin n → Set X,
      (∀ k, MeasurableSet (V k)) ∧
      (⋃ k, V k) = Set.univ ∧
      Pairwise (Function.onFun Disjoint V) ∧
      (∀ k, μ.real (V k) = ℓ k) ∧
      (∀ k, μ (V k) = ENNReal.ofReal (ℓ k)) ∧
      (∀ k, Metric.diam (V k) ≤ chainedCellHolderConst m D₀ c₀ * (ℓ k) ^ ((1 : ℝ) / (m : ℝ))) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let f := chainedCellCurve μ cells; let B := chainedCellHolderConst m D₀ c₀
  have hBpos : 0 < B := chainedCellHolderConst_pos m h.hD₀ h.hc₀
  let s : ℕ → ℝ := fun r ↦ ∑ j : Fin n, if j.1 < r then ℓ j else 0
  have hs0 : s 0 = 0 := by simp [s]
  have hsn : s n = 1 := by simpa [s, Fin.is_lt] using hℓ_sum
  have hs_succ : ∀ k : Fin n, s (k.1 + 1) = s k.1 + ℓ k := by
    intro k; simp only [s]
    have hsplit : ∀ j : Fin n,
        (if j.1 < k.1 + 1 then ℓ j else 0) =
          (if j.1 < k.1 then ℓ j else 0) + (if j = k then ℓ j else 0) := by
      intro j; by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
        simp [hjk, show j.1 < k.1 + 1 ↔ j.1 < k.1 by omega]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun r ↦
    Finset.sum_le_sum fun j _ ↦ by
      by_cases h1 : j.1 < r
      · simp [h1, Nat.lt_succ_of_lt h1]
      · by_cases h2 : j.1 < r + 1
        · simp [h1, h2, (hℓ_pos j).le]
        · simp [h1, h2]
  have hs_mem : ∀ r, r ≤ n → s r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦
    ⟨hs0 ▸ hs_mono (Nat.zero_le r), hsn ▸ hs_mono hr⟩
  let P : ℕ → Set X := fun r ↦ f '' Set.Icc 0 (s r)
  have hP_meas : ∀ r, r ≤ n → MeasurableSet (P r) := fun r hr ↦ by
    have hcont := h.continuousOn_chainedCellCurve.mono (Set.Icc_subset_Icc_right (hs_mem r hr).2)
    exact (isCompact_Icc.image_of_continuousOn hcont).isClosed.measurableSet
  have hP_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → P r₁ ⊆ P r₂ := fun h12 ↦
    Set.image_mono (Set.Icc_subset_Icc_right (hs_mono h12))
  have hP_real : ∀ r, r ≤ n → μ.real (P r) = s r := fun r hr ↦
    h.measureReal_image_Icc_zero (hs_mem r hr)
  let V : Fin n → Set X := fun k ↦ if k.1 = 0 then P 1 else P (k.1 + 1) \ P k.1
  have hV_meas : ∀ k : Fin n, MeasurableSet (V k) := fun k ↦ by
    dsimp only [V]; split_ifs
    · exact hP_meas 1 hn
    · exact (hP_meas (k.1 + 1) k.2).diff (hP_meas k.1 k.2.le)
  have hV_sub_img : ∀ k : Fin n, V k ⊆ f '' Set.Icc (s k.1) (s (k.1 + 1)) := by
    intro k x hx; dsimp only [V] at hx; split_ifs at hx with hk0
    · simpa only [hk0, hs0] using hx
    · rcases hx with ⟨⟨t, ht, rfl⟩, hxnot⟩
      exact ⟨t, ⟨by by_contra! hlt; exact hxnot ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩, ht.2⟩, rfl⟩
  have hV_union : (⋃ k, V k) = Set.univ := by
    have hprefix : ∀ r (_ : 1 ≤ r) (_ : r ≤ n), P r = ⋃ (k : Fin n) (_ : k.1 < r), V k := by
      intro r hr; induction r with
      | zero => omega
      | succ r ih =>
        intro hrn; cases r with
        | zero =>
          ext x; simp only [Set.mem_iUnion, exists_prop]
          exact ⟨fun hx ↦ ⟨⟨0, hn⟩, Nat.zero_lt_one, by simp [V, hx]⟩,
            fun ⟨k, hk, hxk⟩ ↦ by simpa [V, show k.1 = 0 by omega] using hxk⟩
        | succ r =>
          have hih := ih (Nat.succ_pos r) (Nat.le_of_succ_le hrn)
          ext x
          rw [show P (r + 2) = P (r + 1) ∪ (P (r + 2) \ P (r + 1)) from
            (Set.union_sdiff_cancel (hP_mono (Nat.le_succ _))).symm]
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (hx1 | hx2)
            · rw [hih] at hx1; rcases Set.mem_iUnion₂.mp hx1 with ⟨k, hk, hxk⟩
              exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
            · exact ⟨⟨r + 1, hrn⟩, Nat.lt_succ_self _, by simp [V, hx2]⟩
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
            · exact Or.inl (hih.symm ▸ Set.mem_iUnion₂.mpr ⟨k, hlt, hxk⟩)
            · exact Or.inr (by simpa [V, heq] using hxk)
    have hPn : P n = Set.univ := by dsimp only [P]; rw [hsn]; exact h.image_Icc_zero_one
    rw [← hPn, hprefix n hn le_rfl]; ext x; simp [Fin.is_lt]
  have hV_disj : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    have hlt_disj : ∀ a b : Fin n, a.1 < b.1 → Disjoint (V a) (V b) := by
      intro a b hab; rw [Set.disjoint_left]; intro x hxa hxb
      have hxb_diff : x ∈ P (b.1 + 1) \ P b.1 := by simpa [V, show b.1 ≠ 0 by omega] using hxb
      have hxa_P : x ∈ P (a.1 + 1) := by
        dsimp only [V] at hxa; split_ifs at hxa with ha0
        · simpa [ha0] using hxa
        · exact hxa.1
      exact hxb_diff.2 (hP_mono hab hxa_P)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj i j hlt
    · exact (hlt_disj j i hgt).symm
  have hV_real : ∀ k : Fin n, μ.real (V k) = ℓ k := by
    intro k; dsimp only [V]; split_ifs with hk0
    · rw [hP_real 1 hn]
      have h1 := hs_succ k; rw [hk0, zero_add, hs0, zero_add] at h1; exact h1
    · have hsub := hP_mono (Nat.le_succ k.1)
      have hnm : NullMeasurableSet (P k.1) μ := (hP_meas k.1 k.2.le).nullMeasurableSet
      rw [Measure.real, measure_sdiff hsub hnm (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
        ← Measure.real, ← Measure.real, hP_real (k.1 + 1) k.2, hP_real k.1 k.2.le,
        hs_succ k, add_sub_cancel_left]
  have hV_meas_eq : ∀ k : Fin n, μ (V k) = ENNReal.ofReal (ℓ k) := fun k ↦ by
    rw [← hV_real k, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (V k))]
  have hV_diam : ∀ k : Fin n, Metric.diam (V k) ≤ B * (ℓ k) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro k; have hℓ_nn : 0 ≤ ℓ k := (hℓ_pos k).le
    have hhm : 0 ≤ (1 : ℝ) / (m : ℝ) := by positivity
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rcases hV_sub_img k hx with ⟨t₁, ht₁, rfl⟩; rcases hV_sub_img k hy with ⟨t₂, ht₂, rfl⟩
    have ht₁01 : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hs_mem k.1 k.2.le).1.trans ht₁.1, ht₁.2.trans (hs_mem (k.1 + 1) k.2).2⟩
    have ht₂01 : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hs_mem k.1 k.2.le).1.trans ht₂.1, ht₂.2.trans (hs_mem (k.1 + 1) k.2).2⟩
    have hdiff : |t₁ - t₂| ≤ ℓ k := by
      have hlen : s (k.1 + 1) - s k.1 = ℓ k := by rw [hs_succ k]; ring
      rw [abs_le]; exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    calc dist (f t₁) (f t₂) ≤ B * |t₁ - t₂| ^ ((1 : ℝ) / (m : ℝ)) :=
          h.dist_chainedCellCurve_le ht₁01 ht₂01
      _ ≤ B * (ℓ k) ^ ((1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hhm) hBpos.le
  exact ⟨V, hV_meas, hV_union, hV_disj, hV_real, hV_meas_eq, hV_diam⟩

/-- Existential uniform-constant form of the prescribed-measure partition theorem. -/
theorem exists_prescribed_measure_partition_of_chainedCellFamily
    (h : IsChainedCellFamily μ m D₀ c₀ C₀ cells) :
    ∃ B > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ℓ : Fin n → ℝ), (∀ k, 0 < ℓ k) → ∑ k, ℓ k = 1 →
      ∃ V : Fin n → Set X,
        (∀ k, MeasurableSet (V k)) ∧
        (⋃ k, V k) = Set.univ ∧
        Pairwise (Function.onFun Disjoint V) ∧
        (∀ k, μ.real (V k) = ℓ k) ∧
        (∀ k, μ (V k) = ENNReal.ofReal (ℓ k)) ∧
        (∀ k, Metric.diam (V k) ≤ B * (ℓ k) ^ ((1 : ℝ) / (m : ℝ))) :=
  ⟨chainedCellHolderConst m D₀ c₀, chainedCellHolderConst_pos m h.hD₀ h.hc₀,
    fun _ hn ℓ hpos hsum ↦ h.exists_prescribed_measure_partition hn ℓ hpos hsum⟩

end Properties

end ChainedCellFamily

/-! ### Concrete sanity checks on the canonical unit interval `unitInterval` (`I`) -/

section UnitIntervalBenchmark

private noncomputable def mkUnitPt (k i : ℕ) (hi : i ≤ 3 ^ k) : I :=
  ⟨(i : ℝ) / (3 ^ k : ℝ), by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hi⟩

/-- Triadic level-`k` cell list on `unitInterval`, consisting of the `3 ^ k` consecutive closed
subintervals `[i / 3^k, (i + 1) / 3^k]`. -/
noncomputable def unitIntervalTriadicCells (k : ℕ) : List (Set I × I × I) :=
  List.ofFn fun i : Fin (3 ^ k) ↦
    let a := mkUnitPt k i.1 i.2.le
    let b := mkUnitPt k (i.1 + 1) i.2
    (Set.Icc a b, a, b)

/-- Sanity check 1: the triadic partition `unitIntervalTriadicCells` of the canonical probability
space `(I, volume)` satisfies `IsChainedCellFamily` with `m = 1`, `D₀ = 1`, `c₀ = 1`, `C₀ = 1`. -/
theorem isChainedCellFamily_unitInterval :
    IsChainedCellFamily (volume : Measure I) 1 1 1 1 unitIntervalTriadicCells := by
  have hlen : ∀ k, (unitIntervalTriadicCells k).length = 3 ^ k := fun k ↦ by
    simp [unitIntervalTriadicCells]
  have hget : ∀ k i (hi : i < (unitIntervalTriadicCells k).length),
      (unitIntervalTriadicCells k)[i]'hi =
        (Set.Icc (mkUnitPt k i (by rw [hlen] at hi; exact hi.le))
          (mkUnitPt k (i + 1) (by rw [hlen] at hi; exact hi)),
          mkUnitPt k i (by rw [hlen] at hi; exact hi.le),
          mkUnitPt k (i + 1) (by rw [hlen] at hi; exact hi)) := fun k i hi ↦ by
    simp [unitIntervalTriadicCells]
  have hle_pt : ∀ k i (hi : i < 3 ^ k), mkUnitPt k i hi.le ≤ mkUnitPt k (i + 1) hi := fun k i hi ↦
    Subtype.mk_le_mk.mpr (by
      change (i : ℝ) / (3 ^ k : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ)
      gcongr; exact_mod_cast Nat.le_succ i)
  have hvol : ∀ k i (hi : i < 3 ^ k),
      (volume : Measure I).real (Set.Icc (mkUnitPt k i hi.le) (mkUnitPt k (i + 1) hi)) =
        1 / (3 ^ k : ℝ) := fun k i hi ↦ by
    have himg : Subtype.val '' (Set.Icc (mkUnitPt k i hi.le) (mkUnitPt k (i + 1) hi)) =
        Set.Icc ((i : ℝ) / (3 ^ k : ℝ)) (((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ)) := by
      ext x; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨hy1, hy2⟩
      · rintro ⟨hx1, hx2⟩
        have hxI : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(mkUnitPt k i hi.le).2.1.trans hx1, hx2.trans (mkUnitPt k (i + 1) hi).2.2⟩
        exact ⟨⟨x, hxI⟩, ⟨hx1, hx2⟩, rfl⟩
    rw [Measure.real, unitInterval.volume_apply, himg, Real.volume_Icc]
    have hdiff : ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) - (i : ℝ) / (3 ^ k : ℝ) = 1 / (3 ^ k : ℝ) := by
      push_cast; ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
  refine
    { hm := le_rfl, hD₀ := zero_lt_one, hc₀ := zero_lt_one, hC₀ := zero_lt_one
      ne_nil_zero := by rw [← List.length_pos_iff_ne_nil, hlen]; positivity
      iUnion_zero := by
        ext x; simp only [Set.mem_iUnion, exists_prop, List.mem_iff_getElem, Set.mem_univ, iff_true]
        refine ⟨(unitIntervalTriadicCells 0)[0]'(by rw [hlen]; positivity),
          ⟨0, by rw [hlen]; positivity, rfl⟩, ?_⟩
        rw [hget 0 0]
        refine ⟨Subtype.mk_le_mk.mpr ?_, Subtype.mk_le_mk.mpr ?_⟩
        · change ((0 : ℕ) : ℝ) / (3 ^ 0 : ℝ) ≤ x.1; simpa using x.2.1
        · change x.1 ≤ ((0 + 1 : ℕ) : ℝ) / (3 ^ 0 : ℝ); simpa using x.2.2
      isCompact_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi]; exact isCompact_Icc
      fst_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi]; exact Set.left_mem_Icc.mpr (hle_pt k i (by rwa [← hlen]))
      snd_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi]; exact Set.right_mem_Icc.mpr (hle_pt k i (by rwa [← hlen]))
      diam_le := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi]
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
        have hx1 : (i : ℝ) / (3 ^ k : ℝ) ≤ x.1 := hx.1
        have hx2 : x.1 ≤ ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) := hx.2
        have hy1 : (i : ℝ) / (3 ^ k : ℝ) ≤ y.1 := hy.1
        have hy2 : y.1 ≤ ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) := hy.2
        have hdiff : ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) - (i : ℝ) / (3 ^ k : ℝ) = 1 / (3 ^ k : ℝ) := by
          push_cast; ring
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]; constructor <;> linarith
      measureReal_ge := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi, hvol k i (by rwa [← hlen])]; simp
      measureReal_le := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget k i hi, hvol k i (by rwa [← hlen])]; simp
      length_succ := fun k ↦ by simp [hlen, pow_succ]
      iUnion_refine := fun k i hi ↦ by
        rw [hget k i hi]; ext x
        simp only [Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro ⟨r, hxr⟩
          rw [hget (k + 1) (i * 3 ^ 1 + r.1)] at hxr
          have hxr1 : ((i * 3 ^ 1 + r.1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) ≤ x.1 := hxr.1
          have hxr2 : x.1 ≤ ((i * 3 ^ 1 + r.1 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) := hxr.2
          have hpow : (3 ^ (k + 1) : ℝ) = (3 ^ k : ℝ) * 3 := by rw [pow_succ]
          have h1 : (i : ℝ) / (3 ^ k : ℝ) ≤ ((i * 3 ^ 1 + r.1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) := by
            rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            have : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
          have h2 : (((i * 3 ^ 1 + r.1 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)) ≤
              ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) := by
            rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            have hrle : (r.1 : ℝ) + 1 ≤ 3 := by exact_mod_cast r.2
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
          exact ⟨h1.trans hxr1, hxr2.trans h2⟩
        · rintro ⟨hx1, hx2⟩
          have hx1' : (i : ℝ) / (3 ^ k : ℝ) ≤ x.1 := hx1
          have hx2' : x.1 ≤ ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) := hx2
          by_cases h1 : x.1 ≤ ((i * 3 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)
          · refine ⟨⟨0, by norm_num⟩, ?_⟩
            rw [hget (k + 1) _]
            refine ⟨?_, ?_⟩
            · change ((i * 3 ^ 1 + 0 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) ≤ x.1
              have heq : ((i * 3 ^ 1 + 0 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) =
                  (i : ℝ) / (3 ^ k : ℝ) := by
                rw [pow_succ]; push_cast; field_simp; ring
              exact heq ▸ hx1'
            · change x.1 ≤ ((i * 3 ^ 1 + 0 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)
              simpa using h1
          · by_cases h2 : x.1 ≤ ((i * 3 + 2 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)
            · refine ⟨⟨1, by norm_num⟩, ?_⟩
              rw [hget (k + 1) _]
              exact ⟨Subtype.mk_le_mk.mpr (by
                       change ((i * 3 ^ 1 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) ≤ x.1
                       simpa using (lt_of_not_ge h1).le),
                     Subtype.mk_le_mk.mpr (by
                       change x.1 ≤ ((i * 3 ^ 1 + 1 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)
                       have heq : ((i * 3 ^ 1 + 1 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) =
                           ((i * 3 + 2 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) := by push_cast; ring
                       exact heq.symm ▸ h2)⟩
            · refine ⟨⟨2, by norm_num⟩, ?_⟩
              rw [hget (k + 1) _]
              refine ⟨by change ((i * 3 ^ 1 + 2 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) ≤ x.1
                         simpa using (lt_of_not_ge h2).le, ?_⟩
              change x.1 ≤ ((i * 3 ^ 1 + 2 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ)
              have heq : ((i * 3 ^ 1 + 2 + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) =
                  ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) := by
                rw [pow_succ]; push_cast; field_simp; ring
              exact heq ▸ hx2'
      fst_refine := fun k i hi ↦ by
        rw [hget (k + 1) _, hget k i hi]
        apply Subtype.ext; change ((i * 3 ^ 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) = (i : ℝ) / (3 ^ k : ℝ)
        rw [pow_succ]; push_cast; field_simp; ring
      snd_refine := fun k i hi ↦ by
        rw [hget (k + 1) _, hget k i hi]
        apply Subtype.ext
        change ((i * 3 ^ 1 + (3 ^ 1 - 1) + 1 : ℕ) : ℝ) / (3 ^ (k + 1) : ℝ) =
          ((i + 1 : ℕ) : ℝ) / (3 ^ k : ℝ)
        rw [pow_succ]; push_cast; field_simp; ring
      corner_chain := fun k i hi ↦ by
        rw [hget k i (Nat.lt_of_succ_lt hi), hget k (i + 1) hi]
      measure_inter_eq_zero := fun k i j hi hj hne ↦ by
        rw [hget k i hi, hget k j hj]
        have hlt_null : ∀ a b (ha : a < 3 ^ k) (hb : b < 3 ^ k), a < b →
            (volume : Measure I) (Set.Icc (mkUnitPt k a ha.le) (mkUnitPt k (a + 1) ha) ∩
              Set.Icc (mkUnitPt k b hb.le) (mkUnitPt k (b + 1) hb)) = 0 := by
          intro a b ha hb hab
          have hsub : Set.Icc (mkUnitPt k a ha.le) (mkUnitPt k (a + 1) ha) ∩
              Set.Icc (mkUnitPt k b hb.le) (mkUnitPt k (b + 1) hb) ⊆ {mkUnitPt k (a + 1) ha} := by
            intro x ⟨hx1, hx2⟩
            have hle : mkUnitPt k (a + 1) ha ≤ mkUnitPt k b hb.le :=
              Subtype.mk_le_mk.mpr (by
                change ((a + 1 : ℕ) : ℝ) / (3 ^ k : ℝ) ≤ (b : ℝ) / (3 ^ k : ℝ)
                gcongr; exact_mod_cast hab)
            exact Set.mem_singleton_iff.mpr (le_antisymm hx1.2 (hle.trans hx2.1))
          exact measure_mono_null hsub (measure_singleton _)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_null i j (by rwa [← hlen]) (by rwa [← hlen]) hlt
        · rw [Set.inter_comm]; exact hlt_null j i (by rwa [← hlen]) (by rwa [← hlen]) hgt }

/-- Sanity check 2: concrete prescribed-measure partition of the canonical unit interval `I` into
measurable pairwise disjoint regions with `volume.real (V k) = ℓ k` and `diam (V k) ≤ 6 * ℓ k`. -/
theorem exists_prescribed_measure_partition_unitInterval {n : ℕ} (hn : 1 ≤ n)
    (ℓ : Fin n → ℝ) (hℓ_pos : ∀ k, 0 < ℓ k) (hℓ_sum : ∑ k, ℓ k = 1) :
    ∃ V : Fin n → Set I,
      (∀ k, MeasurableSet (V k)) ∧
      (⋃ k, V k) = Set.univ ∧
      Pairwise (Function.onFun Disjoint V) ∧
      (∀ k, (volume : Measure I).real (V k) = ℓ k) ∧
      (∀ k, Metric.diam (V k) ≤ 6 * ℓ k) := by
  have hfam := isChainedCellFamily_unitInterval
  rcases hfam.exists_prescribed_measure_partition hn ℓ hℓ_pos hℓ_sum with
    ⟨V, hVm, hVu, hVd, hVr, _, hVdiam⟩
  refine ⟨V, hVm, hVu, hVd, hVr, fun k ↦ ?_⟩
  have hB : chainedCellHolderConst 1 1 1 = 6 := by rw [chainedCellHolderConst_def]; norm_num
  have hpow : (ℓ k) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = ℓ k := by simp
  have hk := hVdiam k; rw [hB, hpow] at hk; exact hk

end UnitIntervalBenchmark

end PaperLib.MeasureTheory
