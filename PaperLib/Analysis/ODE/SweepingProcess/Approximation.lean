/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Mazur Convex-Combination Extraction in `Lp` and $L^1$/$L^2$ Dyadic Cell Averages

This module provides two analytical approximation tools used in existence, uniqueness, and
convergence arguments for Hilbert-space sweeping processes and Bochner-integrable ODEs:

1. **Mazur's lemma in `Lp E 2 μ`**:
   For any real normed space `E` and measure space `(α, μ)`, weak convergence in `Lp E 2 μ`
   yields finite convex combinations supported on arbitrarily high tail indices `≥ N` converging
   in `L²` norm (`ODE.exists_convexCombo_tendsto_Lp_of_tendsto_toWeakSpace`), and hence a sequence
   of tail convex combinations converging almost everywhere to the weak limit
   (`ODE.exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace`).
2. **Dyadic cell averages on `[a, b]`**:
   For `a < b` and `h : ℝ → E` in an arbitrary real normed space `E` (without any separability
   assumption), `ODE.dyadicCellAvg h a b k` replaces `h` on each of the `2^k` dyadic subintervals
   `Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))` by its Bochner cell average
   `(dyadicStep a b k)⁻¹ • ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s` (and `0`
   outside `Ioc a b`). We establish:
   - measurability and integrability (`ODE.dyadicCellAvg_aestronglyMeasurable`,
     `ODE.dyadicCellAvg_integrable`, `ODE.dyadicCellAvg_intervalIntegrable`),
   - preservation of uniform almost-everywhere norm bounds
     (`ODE.norm_dyadicCellAvg_le_of_ae_norm_le`),
   - $L^1$ norm contraction (`ODE.integral_norm_dyadicCellAvg_le`,
     `ODE.integral_norm_dyadicCellAvg_sub_le`),
   - $L^1$ convergence `∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ → 0` for any
     `IntervalIntegrable h volume a b` into a real Banach space `E` via bounded continuous
     approximation and uniform continuity on `[a, b]`
     (`ODE.tendsto_integral_norm_dyadicCellAvg_sub`),
   - $L^2$ convergence `∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ ^ 2 → 0` under a uniform
     almost-everywhere norm bound (`ODE.tendsto_integral_sq_dyadicCellAvg_sub`).

## Main declarations

* `ODE.exists_convexCombo_tendsto_Lp_of_tendsto_toWeakSpace`: tail finite convex combinations
  converging in `Lp E 2 μ` norm from weak convergence in `Lp E 2 μ`.
* `ODE.exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace`: sequence of tail finite convex
  combinations converging `μ`-almost everywhere from weak convergence in `Lp E 2 μ`.
* `ODE.dyadicStep`, `ODE.dyadicStep_def`, `ODE.dyadicStep_zero`, `ODE.dyadicStep_pos`,
  `ODE.dyadicStep_nonneg`: dyadic mesh step size `(b - a) / 2 ^ k`.
* `ODE.dyadicGrid`, `ODE.dyadicGrid_def`, `ODE.dyadicGrid_zero`, `ODE.dyadicGrid_two_pow`,
  `ODE.dyadicGrid_succ`, `ODE.dyadicGrid_sub_dyadicGrid`: dyadic grid points on `[a, b]`.
* `ODE.dyadicCellAvg`, `ODE.dyadicCellAvg_def`, `ODE.dyadicCellAvg_eq_on_cell`,
  `ODE.dyadicCellAvg_of_notMem`, `ODE.dyadicCellAvg_zero`, `ODE.dyadicCellAvg_sub`,
  `ODE.dyadicCellAvg_const`: dyadic piecewise-constant cell averages on `Ioc a b`.
* `ODE.dyadicCellAvg_aestronglyMeasurable`, `ODE.dyadicCellAvg_integrable`,
  `ODE.dyadicCellAvg_intervalIntegrable`: measurability and integrability of dyadic cell averages.
* `ODE.norm_dyadicCellAvg_le_of_ae_norm_le`: preservation of uniform a.e. norm bounds.
* `ODE.integral_norm_dyadicCellAvg_le`, `ODE.integral_norm_dyadicCellAvg_sub_le`,
  `ODE.integral_dyadicCellAvg`: $L^1$ contraction and integral preservation.
* `ODE.tendsto_integral_norm_dyadicCellAvg_sub`: $L^1([a, b]; E)$ convergence of dyadic cell
  averages for arbitrary `IntervalIntegrable` functions into a real Banach space.
* `ODE.tendsto_integral_sq_dyadicCellAvg_sub`: $L^2([a, b]; E)$ convergence under a uniform
  almost-everywhere norm bound.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Interval

namespace ODE

/-! ### 1. Mazur's Lemma in `Lp E 2 μ` -/

section LpMazur

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Tail Mazur approximation in `Lp E 2 μ`**: if `u : ℕ → Lp E 2 μ` converges weakly to `u₀` in
`Lp E 2 μ`, then for every tail threshold `N : ℕ` and every `ε > 0`, there exist a finite index
set `s : Finset ℕ` and weights `c : ℕ → ℝ` supported on `≥ N` with `0 ≤ c j`, `∑ j ∈ s, c j = 1`,
and `‖(∑ j ∈ s, c j • u j) - u₀‖ < ε`. -/
theorem exists_convexCombo_tendsto_Lp_of_tendsto_toWeakSpace
    {u : ℕ → Lp E 2 μ} {u₀ : Lp E 2 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) u₀)))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      (∀ j ∈ s, N ≤ j ∧ 0 ≤ c j) ∧ ∑ j ∈ s, c j = 1 ∧ ‖(∑ j ∈ s, c j • u j) - u₀‖ < ε := by
  obtain ⟨s₀, w, hw, hsum, hmem⟩ :=
    TauCeti.exists_sum_smul_mem_of_tendsto_weak hu N (Metric.ball_mem_nhds u₀ hε)
  have hnorm : ‖(∑ i ∈ s₀, w i • u (N + i)) - u₀‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hmem
  let s : Finset ℕ := s₀.image (N + ·)
  let c : ℕ → ℝ := fun j ↦ w (j - N)
  have hinj : Function.Injective (N + ·) := fun i j hij ↦ Nat.add_left_cancel hij
  refine ⟨s, c, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact ⟨Nat.le_add_right N i, by simpa [c] using hw i hi⟩
  · simpa [s, c, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)] using hsum
  · simpa [s, c, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)] using hnorm

/-- **Sequential almost-everywhere Mazur lemma in `Lp E 2 μ`**: if `(hu n).toLp (u n)` converges
weakly to `hu₀.toLp u₀` in `Lp E 2 μ`, then there exist `s : ℕ → Finset ℕ` and `c : ℕ → ℕ → ℝ`
such that for every `N`, `s N` is supported in `≥ N`, `0 ≤ c N j` for `j ∈ s N`,
`∑ j ∈ s N, c N j = 1`, and `∑ j ∈ s N, c N j • u j t → u₀ t` for `μ`-almost every `t`. -/
theorem exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace
    {u : ℕ → α → E} {u₀ : α → E}
    (hu : ∀ n, MemLp (u n) 2 μ) (hu₀ : MemLp u₀ 2 μ)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) ((hu n).toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hu₀.toLp u₀)))) :
    ∃ (s : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ),
      (∀ N, ∀ j ∈ s N, N ≤ j ∧ 0 ≤ c N j) ∧
      (∀ N, ∑ j ∈ s N, c N j = 1) ∧
      ∀ᵐ t ∂μ, Tendsto (fun N ↦ ∑ j ∈ s N, c N j • u j t) atTop (𝓝 (u₀ t)) := by
  let uLp : ℕ → Lp E 2 μ := fun n ↦ (hu n).toLp (u n)
  let u₀Lp : Lp E 2 μ := hu₀.toLp u₀
  have happrox (k : ℕ) :=
    exists_convexCombo_tendsto_Lp_of_tendsto_toWeakSpace hlim k (ε := (2 : ℝ)⁻¹ ^ (k + 1))
      (by positivity)
  choose s₀ c₀ hsc₀ hsum₀ hdist₀ using happrox
  let w : ℕ → Lp E 2 μ := fun k ↦ ∑ j ∈ s₀ k, c₀ k j • uLp j
  have hw_lim : Tendsto w atTop (𝓝 u₀Lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hdist₀ k).le) ?_
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hpow.comp (tendsto_add_atTop_nat 1)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw_lim).exists_seq_tendsto_ae
  have hw_ae (k : ℕ) : (w k : α → E) =ᵐ[μ] fun t ↦ ∑ j ∈ s₀ k, c₀ k j • u j t := by
    have hterm (j : ℕ) : (⇑(c₀ k j • uLp j) : α → E) =ᵐ[μ] fun t ↦ c₀ k j • u j t := by
      filter_upwards [Lp.coeFn_smul (c₀ k j) (uLp j), (hu j).coeFn_toLp] with t ht₁ ht₂
      rw [ht₁, Pi.smul_apply]
      exact congrArg (c₀ k j • ·) ht₂
    have hsum_ae := eventuallyEq_sum (s := s₀ k) fun j _ ↦ hterm j
    refine (Lp.coeFn_finsetSum (s₀ k) (fun j ↦ c₀ k j • uLp j)).trans ?_
    filter_upwards [hsum_ae] with t ht
    simpa only [Finset.sum_apply] using ht
  have h_ae_all :
      ∀ᵐ t ∂μ, Tendsto (fun k ↦ ∑ j ∈ s₀ (φ k), c₀ (φ k) j • u j t) atTop (𝓝 (u₀ t)) := by
    filter_upwards [hφ_ae, hu₀.coeFn_toLp, ae_all_iff.mpr hw_ae] with t ht_lim ht₀ ht_w
    have hcongr : (fun k ↦ (w (φ k)) t) = fun k ↦ ∑ j ∈ s₀ (φ k), c₀ (φ k) j • u j t :=
      funext fun k ↦ ht_w (φ k)
    rwa [hcongr, ht₀] at ht_lim
  refine ⟨fun k ↦ s₀ (φ k), fun k ↦ c₀ (φ k), fun k j hj ↦ ?_, fun k ↦ hsum₀ (φ k), h_ae_all⟩
  have hge := hsc₀ (φ k) j hj
  exact ⟨(hφ_mono.id_le k).trans hge.1, hge.2⟩

end LpMazur

/-! ### 2. Dyadic Grid and Dyadic Cell Averages on `[a, b]` -/

section DyadicGrid

/-- Step size `(b - a) / 2 ^ k` of the level-`k` uniform dyadic partition of `[a, b]`. -/
def dyadicStep (a b : ℝ) (k : ℕ) : ℝ :=
  (b - a) / (2 : ℝ) ^ k

/-- Definitional unfolding of `ODE.dyadicStep`. -/
lemma dyadicStep_def (a b : ℝ) (k : ℕ) :
    dyadicStep a b k = (b - a) / (2 : ℝ) ^ k :=
  rfl

/-- At level `0`, `ODE.dyadicStep a b 0` equals `b - a`. -/
@[simp]
lemma dyadicStep_zero (a b : ℝ) : dyadicStep a b 0 = b - a := by
  simp [dyadicStep]

/-- When `a < b`, `ODE.dyadicStep a b k` is strictly positive for all `k`. -/
@[simp]
lemma dyadicStep_pos {a b : ℝ} (hab : a < b) (k : ℕ) : 0 < dyadicStep a b k :=
  div_pos (sub_pos.mpr hab) (by positivity)

/-- When `a ≤ b`, `ODE.dyadicStep a b k` is nonnegative for all `k`. -/
lemma dyadicStep_nonneg {a b : ℝ} (hab : a ≤ b) (k : ℕ) : 0 ≤ dyadicStep a b k :=
  div_nonneg (sub_nonneg.mpr hab) (by positivity)

private lemma two_pow_mul_dyadicStep (a b : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * dyadicStep a b k = b - a := by
  rw [dyadicStep, mul_div_cancel₀ _ (by positivity)]

private lemma tendsto_dyadicStep_zero (a b : ℝ) :
    Tendsto (dyadicStep a b) atTop (𝓝 0) := by
  have heq : dyadicStep a b = fun k : ℕ ↦ (b - a) * (2 : ℝ)⁻¹ ^ k := by
    ext k
    simp [dyadicStep, div_eq_mul_inv, inv_pow]
  have hpow : Tendsto (fun k : ℕ ↦ (b - a) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 ((b - a) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [heq]
  simpa only [mul_zero] using hpow

/-- The `j`-th grid node `a + j * dyadicStep a b k` of the level-`k` dyadic partition of
`[a, b]`. -/
def dyadicGrid (a b : ℝ) (k j : ℕ) : ℝ :=
  a + (j : ℝ) * dyadicStep a b k

/-- Definitional unfolding of `ODE.dyadicGrid`. -/
lemma dyadicGrid_def (a b : ℝ) (k j : ℕ) :
    dyadicGrid a b k j = a + (j : ℝ) * dyadicStep a b k :=
  rfl

/-- The `0`-th dyadic grid node equals `a`. -/
@[simp]
lemma dyadicGrid_zero (a b : ℝ) (k : ℕ) : dyadicGrid a b k 0 = a := by
  simp [dyadicGrid]

/-- The `2 ^ k`-th dyadic grid node equals `b`. -/
@[simp]
lemma dyadicGrid_two_pow (a b : ℝ) (k : ℕ) : dyadicGrid a b k (2 ^ k) = b := by
  simp [dyadicGrid, two_pow_mul_dyadicStep]

/-- Successor formula for adjacent dyadic grid nodes. -/
lemma dyadicGrid_succ (a b : ℝ) (k j : ℕ) :
    dyadicGrid a b k (j + 1) = dyadicGrid a b k j + dyadicStep a b k := by
  simp only [dyadicGrid, Nat.cast_add, Nat.cast_one]
  ring

/-- Width of a single level-`k` dyadic cell equals `dyadicStep a b k`. -/
lemma dyadicGrid_sub_dyadicGrid (a b : ℝ) (k j : ℕ) :
    dyadicGrid a b k (j + 1) - dyadicGrid a b k j = dyadicStep a b k := by
  rw [dyadicGrid_succ, add_sub_cancel_left]

/-- For `a ≤ b`, `dyadicGrid a b k` is monotone in the cell index `j`. -/
lemma dyadicGrid_monotone {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    Monotone (dyadicGrid a b k) := by
  intro i j hij
  dsimp [dyadicGrid]
  have hstep : 0 ≤ dyadicStep a b k := dyadicStep_nonneg hab k
  gcongr

/-- For `a < b`, `dyadicGrid a b k` is strictly monotone in the cell index `j`. -/
lemma dyadicGrid_strictMono {a b : ℝ} (hab : a < b) (k : ℕ) :
    StrictMono (dyadicGrid a b k) := by
  intro i j hij
  dsimp [dyadicGrid]
  have hstep : 0 < dyadicStep a b k := dyadicStep_pos hab k
  gcongr

/-- For `a ≤ b` and `j ≤ 2 ^ k`, `dyadicGrid a b k j` belongs to `Icc a b`. -/
lemma dyadicGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    dyadicGrid a b k j ∈ Icc a b :=
  ⟨(dyadicGrid_zero a b k).ge.trans (dyadicGrid_monotone hab k (Nat.zero_le j)),
    (dyadicGrid_monotone hab k hj).trans (dyadicGrid_two_pow a b k).le⟩

/-- Every level-`k` dyadic cell `Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))` with
`j < 2 ^ k` is contained in `Ioc a b`. -/
lemma Ioc_dyadicGrid_subset_Ioc {a b : ℝ} {k j : ℕ} (hj : j < 2 ^ k) :
    Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)) ⊆ Ioc a b := by
  rcases le_or_gt a b with hab | hba
  · exact Ioc_subset_Ioc
      ((dyadicGrid_mem_Icc hab (Nat.le_of_lt hj)).1)
      ((dyadicGrid_mem_Icc hab hj).2)
  · intro t ht
    have hstep : dyadicStep a b k < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hba) (by positivity)
    have hle : dyadicGrid a b k (j + 1) ≤ dyadicGrid a b k j := by
      rw [dyadicGrid_succ]; linarith
    exact False.elim (not_lt_of_ge hle (ht.1.trans_le ht.2))

private lemma pairwise_disjoint_Ioc_dyadicGrid (a b : ℝ) (k : ℕ) :
    Pairwise (Disjoint on fun j ↦ Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))) := by
  intro i j hij
  rcases le_or_gt a b with hab | hba
  · wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((Nat.lt_or_gt_of_ne hij).resolve_left hlt)).symm
    exact Set.Ioc_disjoint_Ioc_of_le (dyadicGrid_monotone hab k hlt)
  · have hstep : dyadicStep a b k < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hba) (by positivity)
    have hempty : Ioc (dyadicGrid a b k i) (dyadicGrid a b k (i + 1)) = ∅ :=
      Ioc_eq_empty (not_lt.mpr (by rw [dyadicGrid_succ]; linarith))
    change Disjoint (Ioc (dyadicGrid a b k i) (dyadicGrid a b k (i + 1))) _
    rw [hempty]
    exact disjoint_bot_left

private lemma exists_mem_Ioc_dyadicGrid {a b t : ℝ} {k : ℕ} (ht : t ∈ Ioc a b) :
    ∃ j < 2 ^ k, t ∈ Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)) := by
  classical
  let S : Finset ℕ := (Finset.range (2 ^ k)).filter (fun j ↦ t ≤ dyadicGrid a b k (j + 1))
  have hpow_pos : 0 < 2 ^ k := by positivity
  have hlast : 2 ^ k - 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.sub_lt hpow_pos one_pos, ?_⟩
    rw [Nat.sub_add_cancel hpow_pos, dyadicGrid_two_pow]
    exact ht.2
  let j : ℕ := S.min' ⟨2 ^ k - 1, hlast⟩
  have hj_mem : j ∈ S := Finset.min'_mem S ⟨2 ^ k - 1, hlast⟩
  rw [Finset.mem_filter, Finset.mem_range] at hj_mem
  refine ⟨j, hj_mem.1, ?_, hj_mem.2⟩
  by_cases hj0 : j = 0
  · rw [hj0, dyadicGrid_zero]
    exact ht.1
  · have hpred_lt : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos
    have hpred_not : j - 1 ∉ S := fun hm ↦ not_le_of_gt hpred_lt (Finset.min'_le S (j - 1) hm)
    rw [Finset.mem_filter, Finset.mem_range, not_and] at hpred_not
    have hlt := lt_of_not_ge (hpred_not (hpred_lt.trans hj_mem.1))
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hlt

end DyadicGrid

/-! ### 3. Dyadic Cell Averages, $L^1$ Contraction, and $L^1$/$L^2$ Convergence -/

section DyadicCellAvg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Level-`k` dyadic piecewise-constant cell average of `h : ℝ → E` on `[a, b]`: equal on each
dyadic subinterval `Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))` (`j < 2 ^ k`) to the
cell average `(dyadicStep a b k)⁻¹ • ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s`,
and `0` outside `Ioc a b`. -/
def dyadicCellAvg (h : ℝ → E) (a b : ℝ) (k : ℕ) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (2 ^ k),
    (Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))).indicator
      (fun _ ↦ (dyadicStep a b k)⁻¹ •
        ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s) t

/-- Definitional unfolding of `ODE.dyadicCellAvg`. -/
lemma dyadicCellAvg_def (h : ℝ → E) (a b : ℝ) (k : ℕ) (t : ℝ) :
    dyadicCellAvg h a b k t =
      ∑ j ∈ Finset.range (2 ^ k),
        (Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))).indicator
          (fun _ ↦ (dyadicStep a b k)⁻¹ •
            ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s) t :=
  rfl

/-- Evaluation of `ODE.dyadicCellAvg` on a single level-`k` dyadic cell
`Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))` (`j < 2 ^ k`). -/
lemma dyadicCellAvg_eq_on_cell {h : ℝ → E} {a b : ℝ} {k j : ℕ} {t : ℝ}
    (hj : j < 2 ^ k) (ht : t ∈ Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))) :
    dyadicCellAvg h a b k t =
      (dyadicStep a b k)⁻¹ •
        ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s := by
  rw [dyadicCellAvg_def, Finset.sum_eq_single j]
  · simp [ht]
  · intro i _ hij
    have hdisj := pairwise_disjoint_Ioc_dyadicGrid a b k hij
    exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj ht) _
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr hj))

/-- Outside `Ioc a b`, `ODE.dyadicCellAvg h a b k t` vanishes identically. -/
@[simp]
lemma dyadicCellAvg_of_notMem {h : ℝ → E} {a b : ℝ} {k : ℕ} {t : ℝ} (ht : t ∉ Ioc a b) :
    dyadicCellAvg h a b k t = 0 := by
  rw [dyadicCellAvg_def]
  refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem ?_ _
  exact fun htj ↦ ht (Ioc_dyadicGrid_subset_Ioc (Finset.mem_range.mp hj) htj)

/-- The dyadic cell average of the zero function vanishes identically. -/
@[simp]
lemma dyadicCellAvg_zero (a b : ℝ) (k : ℕ) (t : ℝ) :
    dyadicCellAvg (fun _ : ℝ ↦ (0 : E)) a b k t = 0 := by
  simp [dyadicCellAvg]

/-- Linearity of `ODE.dyadicCellAvg` with respect to subtraction of interval-integrable
functions on `[a, b]`. -/
lemma dyadicCellAvg_sub {h₁ h₂ : ℝ → E} {a b : ℝ}
    (hh₁ : IntervalIntegrable h₁ volume a b) (hh₂ : IntervalIntegrable h₂ volume a b)
    (k : ℕ) (t : ℝ) :
    dyadicCellAvg (fun s ↦ h₁ s - h₂ s) a b k t =
      dyadicCellAvg h₁ a b k t - dyadicCellAvg h₂ a b k t := by
  rcases le_or_gt a b with hab | hba
  · rw [dyadicCellAvg_def, dyadicCellAvg_def, dyadicCellAvg_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
    have hsub_uIcc :
        uIcc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)) ⊆ uIcc a b :=
      uIcc_subset_uIcc (uIcc_of_le hab ▸ dyadicGrid_mem_Icc hab hj_lt.le)
        (uIcc_of_le hab ▸ dyadicGrid_mem_Icc hab (Nat.succ_le_of_lt hj_lt))
    have h1j := hh₁.mono_set hsub_uIcc
    have h2j := hh₂.mono_set hsub_uIcc
    by_cases hmem : t ∈ Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))
    · simp only [Set.indicator_of_mem hmem]
      rw [intervalIntegral.integral_sub h1j h2j, smul_sub]
    · simp [hmem]
  · have hnot : t ∉ Ioc a b := fun ht ↦ not_lt_of_ge hba.le (ht.1.trans_le ht.2)
    simp [hnot]

/-- For a real Banach space `E` and `a < b`, the dyadic cell average of a constant function
`fun _ ↦ c` equals `c` at every point `t ∈ Ioc a b`. -/
lemma dyadicCellAvg_const [CompleteSpace E] {a b : ℝ} (hab : a < b) (c : E) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioc a b) :
    dyadicCellAvg (fun _ : ℝ ↦ c) a b k t = c := by
  obtain ⟨j, hj, htj⟩ := exists_mem_Ioc_dyadicGrid ht
  have hstep_pos : 0 < dyadicStep a b k := dyadicStep_pos hab k
  rw [dyadicCellAvg_eq_on_cell hj htj, intervalIntegral.integral_const,
    dyadicGrid_sub_dyadicGrid, smul_smul, inv_mul_cancel₀ hstep_pos.ne', one_smul]

/-- `ODE.dyadicCellAvg h a b k` is strongly measurable almost everywhere with respect to every
measure `μ` on `ℝ`. -/
theorem dyadicCellAvg_aestronglyMeasurable (h : ℝ → E) (a b : ℝ) (k : ℕ) {μ : Measure ℝ} :
    AEStronglyMeasurable (dyadicCellAvg h a b k) μ := by
  rw [show dyadicCellAvg h a b k = fun t ↦ ∑ j ∈ Finset.range (2 ^ k),
      (Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))).indicator
        (fun _ ↦ (dyadicStep a b k)⁻¹ •
          ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s) t from rfl]
  exact Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
    aestronglyMeasurable_const.indicator measurableSet_Ioc

/-- `ODE.dyadicCellAvg h a b k` is Bochner integrable on `ℝ` (with respect to Lebesgue
measure). -/
theorem dyadicCellAvg_integrable (h : ℝ → E) (a b : ℝ) (k : ℕ) :
    Integrable (dyadicCellAvg h a b k) volume := by
  rw [show dyadicCellAvg h a b k = fun t ↦ ∑ j ∈ Finset.range (2 ^ k),
      (Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))).indicator
        (fun _ ↦ (dyadicStep a b k)⁻¹ •
          ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s) t from rfl]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  let c : E := (dyadicStep a b k)⁻¹ •
    ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (s := Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))) (C := c)
      (hs := measure_Ioc_lt_top.ne))

/-- `ODE.dyadicCellAvg h a b k` is interval-integrable on `[a, b]`. -/
theorem dyadicCellAvg_intervalIntegrable (h : ℝ → E) (a b : ℝ) (k : ℕ) :
    IntervalIntegrable (dyadicCellAvg h a b k) volume a b :=
  (dyadicCellAvg_integrable h a b k).intervalIntegrable

/-- Dyadic cell averages preserve uniform almost-everywhere norm bounds on `[a, b]`: if `0 ≤ M`
and `‖h t‖ ≤ M` almost everywhere on `Icc a b`, then `‖dyadicCellAvg h a b k t‖ ≤ M` for
every `t : ℝ` and `k : ℕ`. -/
theorem norm_dyadicCellAvg_le_of_ae_norm_le {h : ℝ → E} {a b M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), ‖h t‖ ≤ M) (k : ℕ) (t : ℝ) :
    ‖dyadicCellAvg h a b k t‖ ≤ M := by
  by_cases ht : t ∈ Ioc a b
  · obtain ⟨j, hj, htj⟩ := exists_mem_Ioc_dyadicGrid ht
    have hab : a < b := ht.1.trans_le ht.2
    have huv : dyadicGrid a b k j ≤ dyadicGrid a b k (j + 1) := htj.1.le.trans htj.2
    have hsub : Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)) ⊆ Icc a b :=
      (Ioc_dyadicGrid_subset_Ioc hj).trans Ioc_subset_Icc_self
    have hh_cell :
        ∀ᵐ s ∂volume.restrict (Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1))),
          ‖h s‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hsub hh
    have hint_norm :
        ‖∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s‖ ≤
          M * dyadicStep a b k := by
      rw [intervalIntegral.integral_of_le huv]
      refine (MeasureTheory.norm_integral_le_of_norm_le_const hh_cell).trans_eq ?_
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le huv,
        dyadicGrid_sub_dyadicGrid]
    have hstep_pos : 0 < dyadicStep a b k := dyadicStep_pos hab k
    rw [dyadicCellAvg_eq_on_cell hj htj, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le)]
    calc (dyadicStep a b k)⁻¹ *
          ‖∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s‖
        ≤ (dyadicStep a b k)⁻¹ * (M * dyadicStep a b k) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hstep_pos.le)
      _ = M := by field_simp [hstep_pos.ne']
  · rw [dyadicCellAvg_of_notMem ht, norm_zero]
    exact hM

private lemma sum_intervalIntegral_dyadicGrid {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ k),
      ∫ t in dyadicGrid a b k j..dyadicGrid a b k (j + 1), f t =
        ∫ t in a..b, f t := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := dyadicGrid a b k) (n := 2 ^ k) (f := f) (μ := volume) fun j hj ↦
      hf.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ dyadicGrid_mem_Icc hab hj.le)
        (uIcc_of_le hab ▸ dyadicGrid_mem_Icc hab (Nat.succ_le_of_lt hj)))
  simpa only [dyadicGrid_zero, dyadicGrid_two_pow] using hsum

/-- Single-function $L^1$ norm bound for dyadic cell averages on `[a, b]` (`a ≤ b`). -/
theorem integral_norm_dyadicCellAvg_le {h : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) (k : ℕ) :
    ∫ t in a..b, ‖dyadicCellAvg h a b k t‖ ≤ ∫ t in a..b, ‖h t‖ := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  · have hsplit_avg := sum_intervalIntegral_dyadicGrid hab.le
      (dyadicCellAvg_integrable h a b k).norm.intervalIntegrable k
    have hsplit_h := sum_intervalIntegral_dyadicGrid hab.le hh.norm k
    rw [← hsplit_avg, ← hsplit_h]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
    have huv : dyadicGrid a b k j ≤ dyadicGrid a b k (j + 1) :=
      (dyadicGrid_strictMono hab k (Nat.lt_succ_self j)).le
    have hstep_pos : 0 < dyadicStep a b k := dyadicStep_pos hab k
    have hcell :
        ∫ t in dyadicGrid a b k j..dyadicGrid a b k (j + 1), ‖dyadicCellAvg h a b k t‖ =
          ‖∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s‖ := by
      rw [intervalIntegral.integral_of_le huv]
      have hconst_eq :
          ∫ t in Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)),
            ‖dyadicCellAvg h a b k t‖ =
          ∫ _ in Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)),
            (dyadicStep a b k)⁻¹ *
              ‖∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s‖ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [dyadicCellAvg_eq_on_cell hj_lt ht, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le)]
      rw [hconst_eq, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le huv,
        dyadicGrid_sub_dyadicGrid]
      field_simp [hstep_pos.ne']
    rw [hcell]
    exact intervalIntegral.norm_integral_le_integral_norm huv

/-- **$L^1$ contraction** for dyadic cell averages on `[a, b]` (`a ≤ b`). -/
theorem integral_norm_dyadicCellAvg_sub_le {h₁ h₂ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh₁ : IntervalIntegrable h₁ volume a b) (hh₂ : IntervalIntegrable h₂ volume a b)
    (k : ℕ) :
    ∫ t in a..b, ‖dyadicCellAvg h₁ a b k t - dyadicCellAvg h₂ a b k t‖ ≤
      ∫ t in a..b, ‖h₁ t - h₂ t‖ := by
  have hcongr :
      (fun t ↦ ‖dyadicCellAvg h₁ a b k t - dyadicCellAvg h₂ a b k t‖) =
        fun t ↦ ‖dyadicCellAvg (fun s ↦ h₁ s - h₂ s) a b k t‖ := by
    ext t
    rw [dyadicCellAvg_sub hh₁ hh₂]
  rw [hcongr]
  exact integral_norm_dyadicCellAvg_le hab (hh₁.sub hh₂) k

/-- For `a ≤ b` and any `IntervalIntegrable h volume a b` into a real Banach space `E`,
the dyadic cell average preserves the total Bochner integral over `[a, b]`. -/
theorem integral_dyadicCellAvg [CompleteSpace E] {h : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) (k : ℕ) :
    ∫ t in a..b, dyadicCellAvg h a b k t = ∫ t in a..b, h t := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  · rw [← sum_intervalIntegral_dyadicGrid hab.le (dyadicCellAvg_intervalIntegrable h a b k) k,
      ← sum_intervalIntegral_dyadicGrid hab.le hh k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
    have huv : dyadicGrid a b k j ≤ dyadicGrid a b k (j + 1) :=
      (dyadicGrid_strictMono hab k (Nat.lt_succ_self j)).le
    have hstep_pos : 0 < dyadicStep a b k := dyadicStep_pos hab k
    rw [intervalIntegral.integral_of_le huv]
    have hconst_eq :
        ∫ t in Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)), dyadicCellAvg h a b k t =
          ∫ _ in Ioc (dyadicGrid a b k j) (dyadicGrid a b k (j + 1)),
            (dyadicStep a b k)⁻¹ •
              ∫ s in dyadicGrid a b k j..dyadicGrid a b k (j + 1), h s :=
      setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ dyadicCellAvg_eq_on_cell hj_lt ht
    rw [hconst_eq, setIntegral_const, Real.volume_real_Ioc_of_le huv,
      dyadicGrid_sub_dyadicGrid, smul_smul, mul_inv_cancel₀ hstep_pos.ne', one_smul]

private lemma tendsto_integral_norm_dyadicCellAvg_sub_of_continuousOn [CompleteSpace E]
    {g : ℝ → E} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun k ↦ ∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let η : ℝ := ε / (2 * (b - a))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hg)
      η hη_pos
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadicStep_zero a b)) δ hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hstep_pos : 0 < dyadicStep a b k := dyadicStep_pos hab k
  have hstep_lt : dyadicStep a b k < δ := by
    simpa [Real.dist_eq, abs_of_pos hstep_pos] using hK k hk
  have hpt : ∀ t ∈ Ioc a b, ‖dyadicCellAvg g a b k t - g t‖ ≤ η := by
    intro t ht
    obtain ⟨j, hj, htj⟩ := exists_mem_Ioc_dyadicGrid ht
    let u : ℝ := dyadicGrid a b k j
    let v : ℝ := dyadicGrid a b k (j + 1)
    have huv : u ≤ v := htj.1.le.trans htj.2
    have hsub_Icc : Icc u v ⊆ Icc a b :=
      Icc_subset_Icc (dyadicGrid_mem_Icc hab.le hj.le).1
        (dyadicGrid_mem_Icc hab.le (Nat.succ_le_of_lt hj)).2
    have hg_int : IntervalIntegrable g volume u v :=
      (hg.mono hsub_Icc).intervalIntegrable_of_Icc huv
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ g t) volume u v :=
      intervalIntegrable_const
    have hgt_eq : g t = (dyadicStep a b k)⁻¹ • ∫ _ in u..v, g t := by
      rw [intervalIntegral.integral_const, dyadicGrid_sub_dyadicGrid, smul_smul,
        inv_mul_cancel₀ hstep_pos.ne', one_smul]
    have hdiff : dyadicCellAvg g a b k t - g t =
        (dyadicStep a b k)⁻¹ • ∫ s in u..v, (g s - g t) := by
      rw [dyadicCellAvg_eq_on_cell hj htj]
      conv_lhs => rhs; rw [hgt_eq]
      rw [← smul_sub, ← intervalIntegral.integral_sub hg_int hconst_int]
    have hosc : ∀ s ∈ uIoc u v, ‖g s - g t‖ ≤ η := by
      intro s hs
      rw [uIoc_of_le huv] at hs
      have hs_mem : s ∈ Icc a b := hsub_Icc ⟨hs.1.le, hs.2⟩
      have ht_mem : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hvu : v - u = dyadicStep a b k := dyadicGrid_sub_dyadicGrid a b k j
        refine ⟨?_, ?_⟩
        · linarith [hs.1, htj.2]
        · linarith [hs.2, htj.1]
      rw [← dist_eq_norm]
      exact (huc s hs_mem t ht_mem hdist).le
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hosc
    rw [dyadicGrid_sub_dyadicGrid, abs_of_pos hstep_pos] at hint_norm
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hstep_pos.le)]
    calc (dyadicStep a b k)⁻¹ * ‖∫ s in u..v, (g s - g t)‖
        ≤ (dyadicStep a b k)⁻¹ * (η * dyadicStep a b k) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hstep_pos.le)
      _ = η := by field_simp [hstep_pos.ne']
  have h1 : IntervalIntegrable (fun t ↦ ‖dyadicCellAvg g a b k t - g t‖) volume a b :=
    ((dyadicCellAvg_intervalIntegrable g a b k).sub
      (hg.intervalIntegrable_of_Icc hab.le)).norm
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ η) volume a b := intervalIntegrable_const
  have hint_nonneg : 0 ≤ ∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖ :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
  have hint_le : ∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖ ≤ ε / 2 := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hle_const :
        ∫ t in Ioc a b, ‖dyadicCellAvg g a b k t - g t‖ ≤ ∫ _ in Ioc a b, η :=
      setIntegral_mono_on h1.1 h2.1 measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le] at hle_const
    refine hle_const.trans_eq ?_
    dsimp [η]
    field_simp [hba_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  exact hint_le.trans_lt (half_lt_self hε)

/-- **$L^1$ convergence of dyadic cell averages on `[a, b]`**: for `a ≤ b`, any real Banach
space `E` (with no separability hypothesis), and any `IntervalIntegrable h volume a b`,
`∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ → 0` as `k → ∞`. -/
theorem tendsto_integral_norm_dyadicCellAvg_sub [CompleteSpace E]
    {h : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hh : IntervalIntegrable h volume a b) :
    Tendsto (fun k ↦ ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hh_int : Integrable h (volume.restrict (Ioc a b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hh
    obtain ⟨g, hg_err, _⟩ :=
      hh_int.exists_boundedContinuous_integral_sub_le (ε := ε / 3) (by positivity)
    have hg_err' : ∫ t in a..b, ‖h t - g t‖ ≤ ε / 3 := by
      rwa [intervalIntegral.integral_of_le hab.le]
    have hg_int : IntervalIntegrable (g : ℝ → E) volume a b :=
      g.continuous.intervalIntegrable a b
    have hlim_g :=
      tendsto_integral_norm_dyadicCellAvg_sub_of_continuousOn hab g.continuous.continuousOn
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_g) (ε / 3) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hnonneg : 0 ≤ ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
    have hg_k : ∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖ < ε / 3 := by
      have hg_nonneg : 0 ≤ ∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖ :=
        intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
      simpa [Real.dist_eq, abs_of_nonneg hg_nonneg] using hK k hk
    have hi_h : IntervalIntegrable (fun t ↦ ‖dyadicCellAvg h a b k t - h t‖) volume a b :=
      ((dyadicCellAvg_intervalIntegrable h a b k).sub hh).norm
    have hi_1 :
        IntervalIntegrable (fun t ↦ ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖)
          volume a b :=
      ((dyadicCellAvg_intervalIntegrable h a b k).sub
        (dyadicCellAvg_intervalIntegrable g a b k)).norm
    have hi_2 : IntervalIntegrable (fun t ↦ ‖dyadicCellAvg g a b k t - g t‖) volume a b :=
      ((dyadicCellAvg_intervalIntegrable g a b k).sub hg_int).norm
    have hi_3 : IntervalIntegrable (fun t ↦ ‖g t - h t‖) volume a b :=
      (hg_int.sub hh).norm
    have htri (t : ℝ) :
        ‖dyadicCellAvg h a b k t - h t‖ ≤
          ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖ +
            ‖dyadicCellAvg g a b k t - g t‖ + ‖g t - h t‖ :=
      calc ‖dyadicCellAvg h a b k t - h t‖
          = ‖(dyadicCellAvg h a b k t - dyadicCellAvg g a b k t) +
              ((dyadicCellAvg g a b k t - g t) + (g t - h t))‖ := by
            congr 1; abel
        _ ≤ ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖ +
              ‖(dyadicCellAvg g a b k t - g t) + (g t - h t)‖ := norm_add_le _ _
        _ ≤ ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖ +
              (‖dyadicCellAvg g a b k t - g t‖ + ‖g t - h t‖) := by
            gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hint_le :
        ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ ≤
          (∫ t in a..b, ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖) +
            (∫ t in a..b, ‖dyadicCellAvg g a b k t - g t‖) +
            (∫ t in a..b, ‖g t - h t‖) := by
      have hmono := intervalIntegral.integral_mono hab.le hi_h ((hi_1.add hi_2).add hi_3) htri
      rwa [intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
        intervalIntegral.integral_add hi_1 hi_2] at hmono
    have hcontr :
        ∫ t in a..b, ‖dyadicCellAvg h a b k t - dyadicCellAvg g a b k t‖ ≤ ε / 3 :=
      (integral_norm_dyadicCellAvg_sub_le hab.le hh hg_int k).trans hg_err'
    have hg_err_rev : ∫ t in a..b, ‖g t - h t‖ ≤ ε / 3 := by
      simpa only [norm_sub_rev] using hg_err'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

/-- **$L^2$ convergence of bounded dyadic cell averages on `[a, b]`**: if `a ≤ b`,
`IntervalIntegrable h volume a b` into a real Banach space `E`, and `‖h t‖ ≤ M` almost
everywhere on `Icc a b`, then `∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ ^ 2 → 0` as
`k → ∞`. -/
theorem tendsto_integral_sq_dyadicCellAvg_sub [CompleteSpace E]
    {h : ℝ → E} {a b M : ℝ} (hab : a ≤ b) (hh : IntervalIntegrable h volume a b)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b), ‖h t‖ ≤ M) :
    Tendsto (fun k ↦ ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ ^ 2) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  · let M' : ℝ := max M 0
    have hM' : 0 ≤ M' := le_max_right M 0
    have hbound' : ∀ᵐ t ∂volume.restrict (Icc a b), ‖h t‖ ≤ M' :=
      hbound.mono fun _ ht ↦ ht.trans (le_max_left M 0)
    have hdiff_bound (k : ℕ) :
        ∀ᵐ t ∂volume.restrict (Icc a b), ‖dyadicCellAvg h a b k t - h t‖ ≤ 2 * M' := by
      filter_upwards [hbound'] with t ht
      calc ‖dyadicCellAvg h a b k t - h t‖
          ≤ ‖dyadicCellAvg h a b k t‖ + ‖h t‖ := norm_sub_le _ _
        _ ≤ M' + M' := add_le_add (norm_dyadicCellAvg_le_of_ae_norm_le hM' hbound' k t) ht
        _ = 2 * M' := by ring
    have hsq_le (k : ℕ) :
        ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ ^ 2 ≤
          2 * M' * ∫ t in a..b, ‖dyadicCellAvg h a b k t - h t‖ := by
      have hi_lin :
          IntervalIntegrable (fun t ↦ 2 * M' * ‖dyadicCellAvg h a b k t - h t‖) volume a b :=
        ((dyadicCellAvg_intervalIntegrable h a b k).sub hh).norm.const_mul (2 * M')
      have hi_sq : IntervalIntegrable (fun t ↦ ‖dyadicCellAvg h a b k t - h t‖ ^ 2) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        have hmeas :
            AEStronglyMeasurable (fun t ↦ ‖dyadicCellAvg h a b k t - h t‖ ^ 2)
              (volume.restrict (Ioc a b)) :=
          ((dyadicCellAvg_aestronglyMeasurable h a b k).sub
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hh).aestronglyMeasurable
            ).norm.pow 2
        refine (integrable_const ((2 * M') ^ 2)).mono' hmeas ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
          (hdiff_bound k)] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ht 2
      have hae_le :
          (fun t ↦ ‖dyadicCellAvg h a b k t - h t‖ ^ 2) ≤ᵐ[volume.restrict (Icc a b)]
            fun t ↦ 2 * M' * ‖dyadicCellAvg h a b k t - h t‖ := by
        filter_upwards [hdiff_bound k] with t ht
        rw [sq]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      simpa only [intervalIntegral.integral_const_mul] using
        intervalIntegral.integral_mono_ae_restrict hab.le hi_sq hi_lin hae_le
    refine squeeze_zero (fun k ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
      hsq_le ?_
    simpa only [mul_zero] using
      (tendsto_integral_norm_dyadicCellAvg_sub hab.le hh).const_mul (2 * M')

end DyadicCellAvg

end ODE
