/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.LassoRestrictedEigenMinimax.HolderMinimaxLower

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Tsybakov Hölder Histogram Upper Bounds and Unified Nonparametric Minimax Rates

Matching uniform-grid histogram upper bounds and unified two-sided minimax rates over the
`(β, Kβ)`-Hölder smoothness ball `Statistics.SnellQuantileLassoMinimax.holderBall d β Kβ` on
`EuclideanSpace.closedUnitCube d` under i.i.d. uniform covariates and additive Gaussian noise
`N(0, σ²)` (`Statistics.SnellQuantileLassoMinimax.holderRegressionFamily d σ n`), measured in
squared $L^2([0, 1]^d)$ loss (`Statistics.SnellQuantileLassoMinimax.holderL2Loss d`).

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Statistics.HighDimensional.cubeHistogramCell`: uniform-grid histogram cell
  $C_{d,m,\alpha} \subseteq [0, 1]^d$ indexed by $\alpha : \mathrm{Fin}\, d \to \mathrm{Fin}\, m$.
* `PaperLib.Statistics.HighDimensional.cubeHistogramCellVal`: sample cell average on
  $C_{d,m,\alpha}$ with fallback value when no covariate falls in the cell.
* `PaperLib.Statistics.HighDimensional.cubeHistogramEstimator`: piecewise-constant uniform-grid
  histogram regression estimator on $[0, 1]^d$.

## Main results

* `PaperLib.Statistics.HighDimensional.measurableSet_cubeHistogramCell`,
  `PaperLib.Statistics.HighDimensional.cubeHistogramCell_subset_closedUnitCube`,
  `PaperLib.Statistics.HighDimensional.pairwiseDisjoint_cubeHistogramCell`,
  `PaperLib.Statistics.HighDimensional.iUnion_cubeHistogramCell_eq_closedUnitCube`,
  `PaperLib.Statistics.HighDimensional.volume_cubeHistogramCell`: Borel measurability, pairwise
  disjointness, unit-cube partition, and exact Lebesgue volume $m^{-d}$ of histogram cells.
* `PaperLib.Statistics.HighDimensional.cubeHistogramEstimator_risk_le`: non-asymptotic squared
  $L^2([0, 1]^d)$ bias–variance risk bound valid for all `0 < β`.
* `PaperLib.Statistics.HighDimensional.tsybakovHolder_histogram_upperBound`: matching
  $n^{-2\beta / (2\beta + d)}$ histogram minimax upper bound on `holderBall d β Kβ` for
  `0 < β < 1`.
* `PaperLib.Statistics.HighDimensional.tsybakovHolder_varshamovGilbert_minimaxRate`: unified
  extended-real lower bound (`0 < β`) and matching two-sided real-valued minimax rate (`0 < β < 1`).

## References

* L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer, New York (2002), Ch. 4.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 3 & Ch. 4,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York (2009), Ch. 1 & Ch. 2.
* [L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*][wasserman2004]
  (2004), Springer Texts in Statistics, Springer, New York, Ch. 20,
  doi:10.1007/978-0-387-21736-9, ISBN 0-387-40272-1.

## Tags

nonparametric regression, histogram estimator, Holder smoothness, minimax rate,
Varshamov-Gilbert, bias-variance decomposition
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open Statistics.SnellQuantileLassoMinimax (holderBall mem_holderBall holderRegressionFamily
  holderRegressionFamily_def holderL2Loss holderL2Loss_of_aemeasurable minimaxRiskENNReal
  minimaxRiskENNReal_le_of_estimator minimaxRisk minimaxRisk_def minimaxRisk_le_of_estimator
  tsybakovHolder_varshamovGilbert_lowerBound_rate)
open scoped ENNReal NNReal BigOperators

namespace PaperLib.Statistics.HighDimensional

/-! ### Section 1: Uniform-Grid Histogram Partition and Estimator -/

section HistogramUpperBound

private lemma isProb_cube' (d : ℕ) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (EuclideanSpace.closedUnitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, EuclideanSpace.volume_closedUnitCube]⟩

private lemma measurable_regSampleMap (d n : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      fun i : Fin n ↦ (p.1 i, f (p.1 i) + p.2 i) :=
  measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd))

/-- Uniform grid cell in `EuclideanSpace.closedUnitCube d` indexed by `α : Fin d → Fin m`,
partitioning `[0, 1]^d` into `m ^ d` congruent subcubes of side length `1 / m`. -/
def cubeHistogramCell (d m : ℕ) (α : Fin d → Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, ((α j : ℕ) : ℝ) / (m : ℝ) ≤ x j ∧
    if (α j : ℕ) + 1 = m then x j ≤ 1 else x j < (((α j : ℕ) : ℝ) + 1) / (m : ℝ)}

/-- Definitional unfolding of `cubeHistogramCell`. -/
theorem cubeHistogramCell_def (d m : ℕ) (α : Fin d → Fin m) :
    cubeHistogramCell d m α =
      {x | ∀ j : Fin d, ((α j : ℕ) : ℝ) / (m : ℝ) ≤ x j ∧
        if (α j : ℕ) + 1 = m then x j ≤ 1 else x j < (((α j : ℕ) : ℝ) + 1) / (m : ℝ)} := by
  rfl

/-- Membership characterization for `cubeHistogramCell`. -/
@[grind =]
theorem mem_cubeHistogramCell {d m : ℕ} {α : Fin d → Fin m}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeHistogramCell d m α ↔
      ∀ j : Fin d, ((α j : ℕ) : ℝ) / (m : ℝ) ≤ x j ∧
        if (α j : ℕ) + 1 = m then x j ≤ 1 else x j < (((α j : ℕ) : ℝ) + 1) / (m : ℝ) :=
  Iff.rfl

/-- Every `cubeHistogramCell d m α` is Borel measurable. -/
@[measurability]
theorem measurableSet_cubeHistogramCell (d m : ℕ) (α : Fin d → Fin m) :
    MeasurableSet (cubeHistogramCell d m α) := by
  have heq : cubeHistogramCell d m α = ⋂ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹'
      (if (α j : ℕ) + 1 = m then Set.Icc (((α j : ℕ) : ℝ) / (m : ℝ)) 1
        else Set.Ico (((α j : ℕ) : ℝ) / (m : ℝ)) ((((α j : ℕ) : ℝ) + 1) / (m : ℝ))) := by
    ext x
    simp only [mem_cubeHistogramCell, Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun j ↦ by split_ifs <;> rfl
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    (by split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico])

/-- Every `cubeHistogramCell d m α` lies inside `EuclideanSpace.closedUnitCube d` when `1 ≤ m`. -/
theorem cubeHistogramCell_subset_closedUnitCube {d m : ℕ} (hm : 1 ≤ m) (α : Fin d → Fin m) :
    cubeHistogramCell d m α ⊆ EuclideanSpace.closedUnitCube d := fun x hx ↦ by
  rw [EuclideanSpace.mem_closedUnitCube]
  intro j
  obtain ⟨hlo, hhi⟩ := (mem_cubeHistogramCell.mp hx) j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨le_trans (by positivity) hlo, ?_⟩
  split_ifs at hhi
  · exact hhi
  · have : (((α j : ℕ) : ℝ) + 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast (α j).isLt
    linarith

/-- Distinct histogram cells are pairwise disjoint when `1 ≤ m`. -/
theorem pairwiseDisjoint_cubeHistogramCell {d m : ℕ} (hm : 1 ≤ m) :
    Pairwise fun α β : Fin d → Fin m ↦
      Disjoint (cubeHistogramCell d m α) (cubeHistogramCell d m β) := fun α β hne ↦ by
  dsimp only
  rw [Set.disjoint_left]
  intro x hα hβ
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (mem_cubeHistogramCell.mp hα) j
  have h2 := (mem_cubeHistogramCell.mp hβ) j
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hne1 : (α j : ℕ) + 1 ≠ m := by have := (β j).isLt; omega
    have hlt' : (((α j : ℕ) : ℝ) + 1) / (m : ℝ) ≤ ((β j : ℕ) : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_pos.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at h1
    linarith [h1.2, h2.1]
  · have hne2 : (β j : ℕ) + 1 ≠ m := by have := (α j).isLt; omega
    have hlt' : (((β j : ℕ) : ℝ) + 1) / (m : ℝ) ≤ ((α j : ℕ) : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hm_pos.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at h2
    linarith [h2.2, h1.1]

/-- The `m ^ d` histogram cells partition `EuclideanSpace.closedUnitCube d` when `1 ≤ m`. -/
theorem iUnion_cubeHistogramCell_eq_closedUnitCube {d m : ℕ} (hm : 1 ≤ m) :
    (⋃ α : Fin d → Fin m, cubeHistogramCell d m α) = EuclideanSpace.closedUnitCube d := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun α ↦ cubeHistogramCell_subset_closedUnitCube hm α)
    fun x hx ↦ Set.mem_iUnion.mpr ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun j ↦ ⟨min (m - 1) (Nat.floor ((m : ℝ) * x j)), by omega⟩, fun j ↦ ?_⟩
  obtain ⟨hx0, hx1⟩ := (EuclideanSpace.mem_closedUnitCube.mp hx) j
  dsimp only
  by_cases hfl : m - 1 ≤ Nat.floor ((m : ℝ) * x j)
  · simp only [min_eq_left hfl]
    refine ⟨?_, by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact hx1⟩
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact (by exact_mod_cast hfl : ((m - 1 : ℕ) : ℝ) ≤ (Nat.floor ((m : ℝ) * x j) : ℝ)).trans
      (Nat.floor_le (by positivity))
  · push Not at hfl
    simp only [min_eq_right hfl.le]
    refine ⟨by rw [div_le_iff₀ hm_pos, mul_comm]; exact Nat.floor_le (by positivity), ?_⟩
    split_ifs
    · exact hx1
    · rw [lt_div_iff₀ hm_pos, mul_comm]
      exact Nat.lt_floor_add_one _

/-- Exact Lebesgue volume `(m : ℝ)⁻¹ ^ d` of each histogram cell when `1 ≤ m`. -/
theorem volume_cubeHistogramCell {d m : ℕ} (hm : 1 ≤ m) (α : Fin d → Fin m) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (cubeHistogramCell d m α) =
      ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) := by
  let I : Fin d → Set ℝ := fun j ↦
    if (α j : ℕ) + 1 = m then Set.Icc (((α j : ℕ) : ℝ) / (m : ℝ)) 1
    else Set.Ico (((α j : ℕ) : ℝ) / (m : ℝ)) ((((α j : ℕ) : ℝ) + 1) / (m : ℝ))
  have hI_m : ∀ j, MeasurableSet (I j) := fun j ↦ by
    dsimp only [I]
    split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  rw [← show (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi I) =
      cubeHistogramCell d m α by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, mem_cubeHistogramCell, I]
    exact forall_congr' fun j ↦ by split_ifs <;> rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi hI_m).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi I) = _
  rw [Measure.pi_pi]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.prod_congr rfl fun j _ ↦ show (volume : Measure ℝ) (I j) =
    ENNReal.ofReal ((m : ℝ)⁻¹) by
      dsimp only [I]
      split_ifs with heq
      · rw [Real.volume_Icc]
        congr 1
        have : ((α j : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq
        field_simp [hm_ne]
        linarith
      · rw [Real.volume_Ico]
        congr 1
        field_simp [hm_ne]
        ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

private lemma norm_sub_le_of_mem_cubeHistogramCell {d m : ℕ} (hm : 1 ≤ m) {α : Fin d → Fin m}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeHistogramCell d m α)
    (hy : y ∈ cubeHistogramCell d m α) : ‖x - y‖ ≤ Real.sqrt d / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoord : ∀ j : Fin d, |x j - y j| ≤ 1 / (m : ℝ) := fun j ↦ by
    have hup : ∀ w ∈ cubeHistogramCell d m α,
        ((α j : ℕ) : ℝ) / (m : ℝ) ≤ w j ∧ w j ≤ (((α j : ℕ) : ℝ) + 1) / (m : ℝ) := fun w hw ↦ by
      obtain ⟨hlo, hhi⟩ := (mem_cubeHistogramCell.mp hw) j
      refine ⟨hlo, ?_⟩
      split_ifs at hhi with heq
      · have : (((α j : ℕ) : ℝ) + 1) / (m : ℝ) = 1 := by
          rw [div_eq_one_iff_eq hm_pos.ne']
          exact_mod_cast heq
        linarith
      · exact hhi.le
    obtain ⟨hx1, hx2⟩ := hup x hx
    obtain ⟨hy1, hy2⟩ := hup y hy
    have : (((α j : ℕ) : ℝ) + 1) / (m : ℝ) - ((α j : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, div_eq_mul_inv,
    ← Real.sqrt_sq (inv_nonneg.mpr hm_pos.le), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, dist (x j) (y j) ^ 2
      ≤ ∑ _j : Fin d, (1 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    _ = (d : ℝ) * (m : ℝ)⁻¹ ^ 2 := by simp [one_div]

private lemma norm_sub_le_sqrt_of_mem_closedUnitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ EuclideanSpace.closedUnitCube d) (hy : y ∈ EuclideanSpace.closedUnitCube d) :
    ‖x - y‖ ≤ Real.sqrt d := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, dist (x j) (y j) ^ 2
      ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        obtain ⟨hx0, hx1⟩ := (EuclideanSpace.mem_closedUnitCube.mp hx) j
        obtain ⟨hy0, hy1⟩ := (EuclideanSpace.mem_closedUnitCube.mp hy) j
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    _ = (d : ℝ) := by simp

/-- Cell-level sample average on `cubeHistogramCell d m α`, falling back to `(z ⟨0, h⟩).2` when
no sample point falls in cell `α` (and `0` when `n = 0`). -/
def cubeHistogramCellVal (d m n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (α : Fin d → Fin m) : ℝ :=
  let idx := @Finset.filter (Fin n) (fun i ↦ (z i).1 ∈ cubeHistogramCell d m α)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  if idx.Nonempty then (idx.card : ℝ)⁻¹ * ∑ i ∈ idx, (z i).2
  else if h : 0 < n then (z ⟨0, h⟩).2 else 0

/-- Evaluation of `cubeHistogramCellVal` using any decidable cell-membership predicate. -/
theorem cubeHistogramCellVal_apply {d m n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (α : Fin d → Fin m)
    [DecidablePred fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α] :
    cubeHistogramCellVal d m n z α =
      let idx := Finset.univ.filter fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α
      if idx.Nonempty then (idx.card : ℝ)⁻¹ * ∑ i ∈ idx, (z i).2
      else if h : 0 < n then (z ⟨0, h⟩).2 else 0 := by
  have hidx : @Finset.filter (Fin n) (fun i ↦ (z i).1 ∈ cubeHistogramCell d m α)
      (fun _ ↦ Classical.propDecidable _) Finset.univ =
      Finset.univ.filter fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α := by
    ext i
    simp
  dsimp only [cubeHistogramCellVal]
  rw [hidx]

/-- At `n = 0`, `cubeHistogramCellVal` vanishes identically. -/
@[simp]
theorem cubeHistogramCellVal_zero (d m : ℕ) (z : Fin 0 → EuclideanSpace ℝ (Fin d) × ℝ)
    (α : Fin d → Fin m) : cubeHistogramCellVal d m 0 z α = 0 := by
  simp [cubeHistogramCellVal]

/-- When no covariate falls inside cell `α` and `0 < n`, `cubeHistogramCellVal` returns the
fallback response `(z ⟨0, hn⟩).2`. -/
theorem cubeHistogramCellVal_of_forall_notMem {d m n : ℕ} (hn : 0 < n)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) {α : Fin d → Fin m}
    (h : ∀ i, (z i).1 ∉ cubeHistogramCell d m α) :
    cubeHistogramCellVal d m n z α = (z ⟨0, hn⟩).2 := by
  classical
  rw [cubeHistogramCellVal_apply]
  have hem : (Finset.univ.filter fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ h i
  simp [hem, hn]

/-- Uniform-grid histogram regression estimator on `EuclideanSpace.closedUnitCube d`. -/
def cubeHistogramEstimator (d m n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin d → Fin m, (cubeHistogramCell d m α).indicator
    (fun _ ↦ cubeHistogramCellVal d m n z α) x

/-- Definitional unfolding of `cubeHistogramEstimator`. -/
theorem cubeHistogramEstimator_def (d m n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    cubeHistogramEstimator d m n z = fun x ↦ ∑ α : Fin d → Fin m,
      (cubeHistogramCell d m α).indicator (fun _ ↦ cubeHistogramCellVal d m n z α) x := by
  rfl

/-- Evaluation of `cubeHistogramEstimator` at a point `x ∈ cubeHistogramCell d m α`. -/
theorem cubeHistogramEstimator_apply_of_mem {d m n : ℕ} (hm : 1 ≤ m)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) {α : Fin d → Fin m}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeHistogramCell d m α) :
    cubeHistogramEstimator d m n z x = cubeHistogramCellVal d m n z α := by
  classical
  rw [cubeHistogramEstimator_def]
  exact (Finset.sum_eq_single α (fun β _ hβα ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (pairwiseDisjoint_cubeHistogramCell hm hβα.symm) hx) _)
    (fun h ↦ absurd (Finset.mem_univ α) h)).trans (Set.indicator_of_mem hx _)

private lemma measurable_cubeHistogramCellVal (d m n : ℕ) (α : Fin d → Fin m) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ cubeHistogramCellVal d m n z α := by
  classical
  let E : Finset (Fin n) → Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := fun S ↦
    {z | (Finset.univ.filter fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α) = S}
  have hE_m : ∀ S : Finset (Fin n), MeasurableSet (E S) := fun S ↦ by
    rw [show E S = (⋂ i ∈ S, {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (z i).1 ∈ cubeHistogramCell d m α}) ∩ (⋂ i ∈ Sᶜ, {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (z i).1 ∉ cubeHistogramCell d m α}) by
      ext z
      simp only [E, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi hc ↦ hi ((h i).mp hc)⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨fun hc ↦ by by_contra hi; exact h2 i hi hc, h1 i⟩⟩]
    exact (MeasurableSet.biInter (Finset.countable_toSet S) fun i _ ↦
      (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_cubeHistogramCell d m α)).inter
      (MeasurableSet.biInter (Finset.countable_toSet Sᶜ) fun i _ ↦
        ((measurable_fst.comp (measurable_pi_apply i))
          (measurableSet_cubeHistogramCell d m α)).compl)
  let valS : Finset (Fin n) → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun S z ↦
    if S.Nonempty then (S.card : ℝ)⁻¹ * ∑ i ∈ S, (z i).2 else if h : 0 < n then (z ⟨0, h⟩).2 else 0
  have hvalS_m : ∀ S, Measurable (valS S) := fun S ↦ by
    dsimp only [valS]
    split_ifs
    · exact measurable_const.mul (Finset.measurable_sum S fun i _ ↦
        measurable_snd.comp (measurable_pi_apply i))
    · exact measurable_snd.comp (measurable_pi_apply _)
    · exact measurable_const
  rw [show (fun z ↦ cubeHistogramCellVal d m n z α) =
      fun z ↦ ∑ S : Finset (Fin n), (E S).indicator (valS S) z by
    ext z
    let S₀ := Finset.univ.filter fun i : Fin n ↦ (z i).1 ∈ cubeHistogramCell d m α
    symm
    refine (Finset.sum_eq_single S₀ (fun S _ hne ↦ Set.indicator_of_notMem
      (fun (hz : S₀ = S) ↦ hne hz.symm) _) (fun h ↦ absurd (Finset.mem_univ S₀) h)).trans ?_
    rw [Set.indicator_of_mem (show z ∈ E S₀ from rfl)]
    have hidx : @Finset.filter (Fin n) (fun i ↦ (z i).1 ∈ cubeHistogramCell d m α)
        (fun _ ↦ Classical.propDecidable _) Finset.univ = S₀ := by
      ext i
      simp [S₀]
    simp only [cubeHistogramCellVal, valS, hidx]]
  exact Finset.measurable_sum Finset.univ fun S _ ↦ (hvalS_m S).indicator (hE_m S)

private lemma measurable_cubeHistogramEstimator_uncurry (d m n : ℕ) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      cubeHistogramEstimator d m n p.1 p.2 := by
  classical
  rw [show (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      cubeHistogramEstimator d m n p.1 p.2) = fun p ↦ ∑ α : Fin d → Fin m,
        (Set.univ ×ˢ cubeHistogramCell d m α).indicator
          (fun q ↦ cubeHistogramCellVal d m n q.1 α) p by
    ext ⟨z, x⟩
    rw [cubeHistogramEstimator_def]
    exact Finset.sum_congr rfl fun α _ ↦ by by_cases hx : x ∈ cubeHistogramCell d m α <;> simp [hx]]
  exact Finset.measurable_sum Finset.univ fun α _ ↦
    ((measurable_cubeHistogramCellVal d m n α).comp measurable_fst).indicator
      (MeasurableSet.univ.prod (measurableSet_cubeHistogramCell d m α))

private lemma measurable_holderL2Loss_cubeHistogramEstimator (d m n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable fun z ↦ holderL2Loss d f (cubeHistogramEstimator d m n z) := by
  have heq : (fun z ↦ holderL2Loss d f (cubeHistogramEstimator d m n z)) = fun z ↦
      ∫⁻ x, ENNReal.ofReal ((f x - cubeHistogramEstimator d m n z x) ^ 2) ∂
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d))
          := by
    ext z
    exact holderL2Loss_of_aemeasurable d (hf.sub ((measurable_cubeHistogramEstimator_uncurry
      d m n).comp (measurable_const.prodMk measurable_id))).aemeasurable
  rw [heq]
  have := isProb_cube' d
  exact Measurable.lintegral_prod_right <| ENNReal.measurable_ofReal.comp <|
    ((hf.comp measurable_snd).sub (measurable_cubeHistogramEstimator_uncurry d m n)).pow_const 2

private lemma lintegral_sq_sub_gaussian_avg {n : ℕ} (hn : 1 ≤ n) (σ b : ℝ) (S : Finset (Fin n)) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let noise : (Fin n → ℝ) → ℝ := fun ε ↦
      if S.Nonempty then (S.card : ℝ)⁻¹ * ∑ i ∈ S, ε i else ε ⟨0, hn⟩
    ∫⁻ ε, ENNReal.ofReal ((b - noise ε) ^ 2) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) =
      ENNReal.ofReal (b ^ 2 + if S.Nonempty then σ ^ 2 / (S.card : ℝ) else σ ^ 2) := by
  intro v noise
  let νn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 v
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) νn (gaussianReal 0 v) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v)
  have hcoord_mem2 : ∀ i : Fin n, MemLp (fun ε : Fin n → ℝ ↦ ε i) 2 νn := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp i)
  have hcoord_mean : ∀ i : Fin n, ∫ ε, ε i ∂νn = 0 := fun i ↦ by
    have h1 := integral_map (μ := νn) (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [(hmp i).map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  have hcoord_var : ∀ i : Fin n, variance (fun ε : Fin n → ℝ ↦ ε i) νn = σ ^ 2 := fun i ↦ by
    change variance (id ∘ Function.eval i) νn = σ ^ 2
    rw [← variance_map aestronglyMeasurable_id.aemeasurable (measurable_pi_apply i).aemeasurable,
      (hmp i).map_eq, variance_id_gaussianReal]
    rfl
  have hnoise_mem2 : MemLp noise 2 νn := by
    dsimp only [noise]
    split_ifs
    · exact (memLp_finsetSum S fun i _ ↦ hcoord_mem2 i).const_mul _
    · exact hcoord_mem2 ⟨0, hn⟩
  have hnoise_mean : ∫ ε, noise ε ∂νn = 0 := by
    dsimp only [noise]
    split_ifs
    · rw [integral_const_mul, integral_finsetSum S fun i _ ↦ (hcoord_mem2 i).integrable one_le_two]
      simp [hcoord_mean]
    · exact hcoord_mean ⟨0, hn⟩
  have hnoise_var : variance noise νn = if S.Nonempty then σ ^ 2 / (S.card : ℝ) else σ ^ 2 := by
    dsimp only [noise]
    split_ifs with hne
    · rw [variance_const_mul,
        show (fun ε : Fin n → ℝ ↦ ∑ i ∈ S, ε i) = ∑ i ∈ S, fun ε ↦ ε i from by ext; simp,
        IndepFun.variance_sum (fun i _ ↦ hcoord_mem2 i)
          (fun i _ j _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 v)
            (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun hij)]
      simp_rw [hcoord_var]
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hne.card_pos.ne']
    · exact hcoord_var ⟨0, hn⟩
  have hsub_mem2 : MemLp (fun ε ↦ b - noise ε) 2 νn := (memLp_const b).sub hnoise_mem2
  rw [← ofReal_integral_eq_lintegral_ofReal hsub_mem2.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  have hsub_var := variance_eq_sub hsub_mem2
  rw [variance_const_sub hnoise_mem2.aestronglyMeasurable, hnoise_var,
    integral_sub (integrable_const b) (hnoise_mem2.integrable one_le_two),
    integral_const, probReal_univ, one_smul, hnoise_mean, sub_zero] at hsub_var
  dsimp only [Pi.pow_apply] at hsub_var
  linarith

private lemma one_sub_pow_le_inv_mul {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - p) ^ n ≤ ((n : ℝ) * p)⁻¹ := by
  have hnp : (0 : ℝ) < (n : ℝ) * p := mul_pos (Nat.cast_pos.mpr (by omega)) hp0
  have hprod : (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ 1 := calc
    (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ (1 - p) ^ n * (1 + p) ^ n :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
    _ = (1 - p ^ 2) ^ n := by rw [← mul_pow]; congr 1; ring
    _ ≤ 1 ^ n := pow_le_pow_left₀ (by nlinarith) (by nlinarith) n
    _ = 1 := one_pow n
  rw [inv_eq_one_div, le_div_iff₀ hnp]
  nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - p) n]

private lemma sum_choose_inv_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k) ≤
      2 / ((n : ℝ) * p) := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k) ≤
        (2 / (((n : ℝ) + 1) * p)) *
          (((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1))) :=
    fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsucc : ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((n : ℝ) + 1) * (n.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      have hinv_le : (k : ℝ)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hk_pos (by positivity)]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      rw [show (2 / (((n : ℝ) + 1) * p)) *
          (((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1))) =
          (n.choose k : ℝ) * (2 / ((k : ℝ) + 1)) * p ^ k * (1 - p) ^ (n - k) by
        rw [show n + 1 - (k + 1) = n - k by omega, pow_succ]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1, hk1', hp0.ne']
        rw [show ((n + 1).choose (k + 1) : ℝ) * (1 - p) ^ (n - k) * ((k : ℝ) + 1) =
            (((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (1 - p) ^ (n - k) by ring, hsucc]
        ring]
      have h1p : 0 ≤ (1 - p) ^ (n - k) := pow_nonneg (by linarith) _
      gcongr
  have hsum_le : ∑ k ∈ Finset.Icc 1 n,
      ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) ≤ 1 := by
    rw [show ∑ k ∈ Finset.Icc 1 n,
          ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) =
        ∑ j ∈ (Finset.Icc 1 n).image (· + 1),
          ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) by
      rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]]
    calc ∑ j ∈ (Finset.Icc 1 n).image (· + 1),
          ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)
        ≤ ∑ j ∈ Finset.range (n + 2),
            ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
            fun _ _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
              (pow_nonneg (by linarith) _)
      _ = (p + (1 - p)) ^ (n + 1) := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := by rw [add_sub_cancel, one_pow]
  calc ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k)
      ≤ (2 / (((n : ℝ) + 1) * p)) * ∑ k ∈ Finset.Icc 1 n,
          ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ ≤ (2 / (((n : ℝ) + 1) * p)) * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ 2 / ((n : ℝ) * p) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (Nat.cast_pos.mpr (by omega)) hp0)
          (by nlinarith)

private lemma lintegral_binomial_cell_terms {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α : Fin d → Fin m) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let μX :=
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
    let S : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) := fun X ↦
      @Finset.filter (Fin n) (fun i ↦ X i ∈ cubeHistogramCell d m α)
        (fun _ ↦ Classical.propDecidable _) Finset.univ
    ∫⁻ X, ENNReal.ofReal (if S X = ∅ then A else B / ((S X).card : ℝ)) ∂
        (Measure.pi fun _ : Fin n ↦ μX) ≤
      ENNReal.ofReal ((A + 2 * B) * ((m : ℝ) ^ d / (n : ℝ))) := by
  classical
  intro μX S
  have := isProb_cube' d
  let μXn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ μX
  -- Step 1: Compute cell occupancy probabilities under `μXn`.
  let C := cubeHistogramCell d m α
  have hC_m : MeasurableSet C := measurableSet_cubeHistogramCell d m α
  let p : ℝ := (m : ℝ)⁻¹ ^ d
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hμC : μX C = ENNReal.ofReal p := by
    rw [Measure.restrict_apply hC_m,
      Set.inter_eq_left.mpr (cubeHistogramCell_subset_closedUnitCube hm α),
      volume_cubeHistogramCell hm α]
  have hμCc : μX Cᶜ = ENNReal.ofReal (1 - p) := by
    rw [prob_compl_eq_one_sub hC_m, hμC, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0.le]
  let E : Finset (Fin n) → Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun T ↦ {X | S X = T}
  have hE_eq : ∀ T, E T = Set.univ.pi fun i : Fin n ↦ if i ∈ T then C else Cᶜ := fun T ↦ by
    ext X
    simp only [E, S, C, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_univ_pi]
    exact forall_congr' fun i ↦ by split_ifs with hi <;> simp [hi]
  have hE_m : ∀ T, MeasurableSet (E T) := fun T ↦ by
    rw [hE_eq T]
    exact MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hC_m; exact hC_m.compl]
  have hE_vol : ∀ T : Finset (Fin n),
      μXn (E T) = ENNReal.ofReal (p ^ T.card * (1 - p) ^ (n - T.card)) := fun T ↦ by
    rw [hE_eq T, Measure.pi_pi, ← Finset.prod_mul_prod_compl T]
    have hprod1 : ∏ i ∈ T, μX (if i ∈ T then C else Cᶜ) = ∏ _i ∈ T, ENNReal.ofReal p :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hi, hμC]
    have hprod2 : ∏ i ∈ Tᶜ, μX (if i ∈ T then C else Cᶜ) = ∏ _i ∈ Tᶜ, ENNReal.ofReal (1 - p) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi, hμCc]
    rw [hprod1, hprod2, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      ← ENNReal.ofReal_pow hp0.le, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (pow_nonneg hp0.le _)]
  -- Step 2: Expand the integral over occupancy subsets `T ⊆ Fin n` and group by `T.card`.
  simp_rw [fun X ↦ show ENNReal.ofReal (if S X = ∅ then A else B / ((S X).card : ℝ)) =
      ∑ T : Finset (Fin n), (E T).indicator
        (fun _ ↦ ENNReal.ofReal (if T = ∅ then A else B / (T.card : ℝ))) X by
    symm
    exact (Finset.sum_eq_single (S X) (fun T _ hne ↦ Set.indicator_of_notMem
      (fun (h : S X = T) ↦ hne h.symm) _) (fun h ↦ absurd (Finset.mem_univ _) h)).trans
      (Set.indicator_of_mem (show X ∈ E (S X) from rfl) _)]
  rw [lintegral_finsetSum _ fun T _ ↦ measurable_const.indicator (hE_m T),
    Finset.sum_congr rfl fun T _ ↦ by
      rw [lintegral_indicator (hE_m T), setLIntegral_const, hE_vol],
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [↓reduceIte, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
  have h1p : 0 ≤ 1 - p := by linarith
  have hrem : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      ENNReal.ofReal (if T = ∅ then A else B / (T.card : ℝ)) *
        ENNReal.ofReal (p ^ T.card * (1 - p) ^ (n - T.card)) =
      ENNReal.ofReal (B * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k)) := by
    rw [show ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        ENNReal.ofReal (if T = ∅ then A else B / (T.card : ℝ)) *
          ENNReal.ofReal (p ^ T.card * (1 - p) ^ (n - T.card)) =
        ENNReal.ofReal (∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          (B / (T.card : ℝ)) * (p ^ T.card * (1 - p) ^ (n - T.card))) by
      rw [ENNReal.ofReal_sum_of_nonneg fun T _ ↦ by positivity]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hT).1,
        ← ENNReal.ofReal_mul (by positivity)]]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)
      (fun T hT ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1),
        by simpa [Fintype.card_fin] using Finset.card_le_univ T⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcard_fib : ((Finset.univ.erase (∅ : Finset (Fin n))).filter fun T ↦ T.card = k).card =
        n.choose k := by
      rw [show ((Finset.univ.erase (∅ : Finset (Fin n))).filter fun T ↦ T.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) by
        ext T
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
          intro he
          subst he
          simp only [Finset.card_empty] at h
          have := (Finset.mem_Icc.mp hk).1
          omega, h⟩⟩,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const,
      nsmul_eq_mul, hcard_fib]
    ring
  -- Step 3: Apply the binomial inverse-moment bounds.
  rw [hrem, ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpinv : ((n : ℝ) * p)⁻¹ = (m : ℝ) ^ d / (n : ℝ) := by
    dsimp only [p]
    rw [inv_pow, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  calc A * (1 - p) ^ n + B * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k)
      ≤ A * ((n : ℝ) * p)⁻¹ + B * (2 / ((n : ℝ) * p)) :=
        add_le_add (mul_le_mul_of_nonneg_left (one_sub_pow_le_inv_mul hn hp0 hp1) hA)
          (mul_le_mul_of_nonneg_left (sum_choose_inv_mul_pow_le hn hp0 hp1) hB)
    _ = (A + 2 * B) * ((m : ℝ) ^ d / (n : ℝ)) := by rw [div_eq_mul_inv, hpinv]; ring

private lemma lintegral_sq_sub_cubeHistogramCell_le {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {β Kβ σ : ℝ} (hβ0 : 0 < β) (hKβ : 0 ≤ Kβ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f)
    (hLip : ∀ x ∈ EuclideanSpace.closedUnitCube d, ∀ y ∈ EuclideanSpace.closedUnitCube d,
      |f y - f x| ≤ Kβ * ‖x - y‖ ^ β)
    (α : Fin d → Fin m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeHistogramCell d m α) :
    let μX :=
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
    let μXn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ μX
    let νn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) →
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := fun p i ↦ (p.1 i, f (p.1 i) + p.2 i)
    ∫⁻ p, ENNReal.ofReal ((f x - cubeHistogramEstimator d m n (Φ p) x) ^ 2) ∂(μXn.prod νn) ≤
      ENNReal.ofReal (Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) +
        (Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * ((m : ℝ) ^ d / (n : ℝ))) := by
  classical
  intro μX μXn νn Φ
  have := isProb_cube' d
  have : IsProbabilityMeasure μXn := inferInstance
  have : IsProbabilityMeasure νn :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦
      instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have hΦ_m : Measurable Φ := measurable_regSampleMap d n hf
  have hjoint : Measurable fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((f q.2 - cubeHistogramEstimator d m n (Φ q.1) q.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp <| ((hf.comp measurable_snd).sub
      ((measurable_cubeHistogramEstimator_uncurry d m n).comp
        ((hΦ_m.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  have hm_x : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      ENNReal.ofReal ((f x - cubeHistogramEstimator d m n (Φ p) x) ^ 2) :=
    hjoint.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hm_x.aemeasurable]
  -- Step 1: Almost surely, all sample covariates lie in `[0, 1]^d`.
  have hX_ae : ∀ᵐ X ∂μXn, ∀ i : Fin n, X i ∈ EuclideanSpace.closedUnitCube d := by
    rw [ae_all_iff]
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μX) i
    rw [ae_iff]
    change μXn (Function.eval i ⁻¹' (EuclideanSpace.closedUnitCube d)ᶜ) = 0
    rw [hmp.measure_preimage
      (EuclideanSpace.measurableSet_closedUnitCube d).compl.nullMeasurableSet,
      Measure.restrict_apply (EuclideanSpace.measurableSet_closedUnitCube d).compl]
    simp
  have hsq_d : (Real.sqrt d) ^ (2 * β) = (d : ℝ) ^ β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]
    congr 1
    ring
  let S : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (Fin n) := fun X ↦
    @Finset.filter (Fin n) (fun i ↦ X i ∈ cubeHistogramCell d m α)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
  -- Step 2: Condition on `X` and integrate out the Gaussian noise for occupied vs. empty cells.
  have hinner : ∀ᵐ X ∂μXn,
      ∫⁻ ε, ENNReal.ofReal ((f x - cubeHistogramEstimator d m n (Φ (X, ε)) x) ^ 2) ∂νn ≤
        ENNReal.ofReal (Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β))) +
        ENNReal.ofReal (if S X = ∅ then Kβ ^ 2 * (d : ℝ) ^ β + σ ^ 2
          else σ ^ 2 / ((S X).card : ℝ)) := by
    filter_upwards [hX_ae] with X hXcube
    let μHat : ℝ := if (S X).Nonempty then ((S X).card : ℝ)⁻¹ * ∑ i ∈ S X, f (X i)
      else f (X ⟨0, hn⟩)
    let noise : (Fin n → ℝ) → ℝ := fun ε ↦
      if (S X).Nonempty then ((S X).card : ℝ)⁻¹ * ∑ i ∈ S X, ε i else ε ⟨0, hn⟩
    simp_rw [fun ε ↦ show f x - cubeHistogramEstimator d m n (Φ (X, ε)) x =
        (f x - μHat) - noise ε by
      rw [cubeHistogramEstimator_apply_of_mem hm _ hx]
      dsimp only [cubeHistogramCellVal, Φ, μHat, noise, S]
      split_ifs with hne hpos
      · rw [Finset.sum_add_distrib, mul_add]; ring
      · ring
      · exact absurd (by omega : 0 < n) hpos]
    rw [lintegral_sq_sub_gaussian_avg hn σ (f x - μHat) (S X),
      ← ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hne : (S X).Nonempty
    · have hne0 : S X ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      have hbias : |f x - μHat| ≤ Kβ * (Real.sqrt d / (m : ℝ)) ^ β := by
        dsimp only [μHat]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
        have hc : (0 : ℝ) < ((S X).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        rw [show f x - ((S X).card : ℝ)⁻¹ * ∑ i ∈ S X, f (X i) =
            ((S X).card : ℝ)⁻¹ * ∑ i ∈ S X, (f x - f (X i)) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
            inv_mul_cancel₀ hc.ne', one_mul], abs_mul, abs_of_pos (inv_pos.mpr hc)]
        calc ((S X).card : ℝ)⁻¹ * |∑ i ∈ S X, (f x - f (X i))|
            ≤ ((S X).card : ℝ)⁻¹ * ∑ _i ∈ S X, Kβ * (Real.sqrt d / (m : ℝ)) ^ β :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i hi ↦
                  (hLip (X i) (cubeHistogramCell_subset_closedUnitCube hm α
                      (Finset.mem_filter.mp hi).2)
                    x (cubeHistogramCell_subset_closedUnitCube hm α hx)).trans
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
                      (norm_sub_le_of_mem_cubeHistogramCell hm (Finset.mem_filter.mp hi).2 hx)
                      hβ0.le) hKβ))) (by positivity)
          _ = Kβ * (Real.sqrt d / (m : ℝ)) ^ β := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      have hsq : (f x - μHat) ^ 2 ≤ Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) := by
        calc (f x - μHat) ^ 2 = |f x - μHat| ^ 2 := (sq_abs _).symm
          _ ≤ (Kβ * (Real.sqrt d / (m : ℝ)) ^ β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbias 2
          _ = Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ β) 2, ← Real.rpow_mul (by positivity),
                show β * (2 : ℕ) = 2 * β by push_cast; ring,
                Real.div_rpow (Real.sqrt_nonneg _) (Nat.cast_nonneg m), hsq_d,
                div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m), mul_assoc]
      linarith
    · have hem : S X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hem h]
      have hbias : |f x - μHat| ≤ Kβ * (Real.sqrt d) ^ β := by
        dsimp only [μHat]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact (hLip (X ⟨0, hn⟩) (hXcube ⟨0, hn⟩) x
            (cubeHistogramCell_subset_closedUnitCube hm α hx)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
            (norm_sub_le_sqrt_of_mem_closedUnitCube (hXcube ⟨0, hn⟩)
              (cubeHistogramCell_subset_closedUnitCube hm α hx)) hβ0.le) hKβ)
      have hsq : (f x - μHat) ^ 2 ≤ Kβ ^ 2 * (d : ℝ) ^ β := by
        calc (f x - μHat) ^ 2 = |f x - μHat| ^ 2 := (sq_abs _).symm
          _ ≤ (Kβ * (Real.sqrt d) ^ β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbias 2
          _ = Kβ ^ 2 * (d : ℝ) ^ β := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ β) 2, ← Real.rpow_mul (Real.sqrt_nonneg _),
                show β * (2 : ℕ) = 2 * β by push_cast; ring, hsq_d]
      have : 0 ≤ Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) := by positivity
      linarith
  -- Step 3: Average over `X` using the binomial occupancy lemma.
  refine (lintegral_mono_ae hinner).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add le_rfl (lintegral_binomial_cell_terms hm hn α
    (by positivity : 0 ≤ Kβ ^ 2 * (d : ℝ) ^ β + σ ^ 2) (sq_nonneg σ))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- **Histogram estimator squared $L^2$ risk bound for all `0 < β`**: for any measurable
function `f` satisfying `|f y - f x| ≤ Kβ * ‖x - y‖ ^ β` on `EuclideanSpace.closedUnitCube d`,
the uniform-grid histogram estimator with `m ^ d` cells achieves expected squared $L^2$ risk at
most `Kβ ^ 2 * d ^ β * m ^ (-2β) + (Kβ ^ 2 * d ^ β + 3 * σ ^ 2) * (m ^ d / n)`. -/
theorem cubeHistogramEstimator_risk_le {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {β Kβ σ : ℝ} (hβ0 : 0 < β) (hKβ : 0 ≤ Kβ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hLip : ∀ x ∈ EuclideanSpace.closedUnitCube d, ∀ y ∈ EuclideanSpace.closedUnitCube d,
      |f y - f x| ≤ Kβ * ‖x - y‖ ^ β) :
    ∫⁻ z, holderL2Loss d f (cubeHistogramEstimator d m n z) ∂(holderRegressionFamily d σ n f) ≤
      ENNReal.ofReal (Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) +
        (Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * ((m : ℝ) ^ d / (n : ℝ))) := by
  let μX : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
  have := isProb_cube' d
  let μXn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ μX
  let νn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure μXn := inferInstance
  have : IsProbabilityMeasure νn :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦
      instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := fun p i ↦ (p.1 i, f (p.1 i) + p.2 i)
  have hΦ_m : Measurable Φ := measurable_regSampleMap d n hf
  -- Step 1: Pull back the sample integral to `(X, ε)` and apply Tonelli's theorem.
  have hpull : ∫⁻ z, holderL2Loss d f (cubeHistogramEstimator d m n z) ∂
      (holderRegressionFamily d σ n f) =
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal ((f x - cubeHistogramEstimator d m n (Φ p) x) ^ 2) ∂μX ∂
        (μXn.prod νn) := by
    rw [holderRegressionFamily_def,
      lintegral_map (measurable_holderL2Loss_cubeHistogramEstimator d m n hf) hΦ_m]
    exact lintegral_congr fun p ↦ holderL2Loss_of_aemeasurable d
      (hf.sub ((measurable_cubeHistogramEstimator_uncurry d m n).comp
        (measurable_const.prodMk measurable_id))).aemeasurable
  have hjoint : Measurable fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((f q.2 - cubeHistogramEstimator d m n (Φ q.1) q.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp <| ((hf.comp measurable_snd).sub
      ((measurable_cubeHistogramEstimator_uncurry d m n).comp
        ((hΦ_m.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  rw [hpull, lintegral_lintegral_swap hjoint.aemeasurable]
  -- Step 2: Apply the pointwise cellwise risk bound a.e. on `closedUnitCube d` and integrate.
  refine (lintegral_mono_ae ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [ae_restrict_mem (EuclideanSpace.measurableSet_closedUnitCube d)] with x hx
  rw [← iUnion_cubeHistogramCell_eq_closedUnitCube hm] at hx
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hx
  exact lintegral_sq_sub_cubeHistogramCell_le hm hn hβ0 hKβ hf hLip α hα

/-- **Matching histogram minimax upper bound for `0 < β < 1` on `holderBall d β Kβ`**:
choosing `m = ⌊n ^ (1 / (2 * β + d))⌋₊` yields an explicit finite upper bound at the exact
nonparametric minimax rate `n ^ (-(2 * β) / (2 * β + d))` for every `1 ≤ n`. -/
theorem tsybakovHolder_histogram_upperBound {d : ℕ} {β Kβ σ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hKβ : 0 ≤ Kβ) {n : ℕ} (hn : 1 ≤ n) :
    minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ≤
      ENNReal.ofReal ((5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) *
        (n : ℝ) ^ (-(2 * β) / (2 * β + d))) ∧
    minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ≠ ⊤ ∧
    minimaxRisk (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ≤
      (5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * (n : ℝ) ^ (-(2 * β) / (2 * β + d)) := by
  have hden : 0 < 2 * β + (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (n : ℝ) ^ (1 / (2 * β + (d : ℝ)))
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  let m : ℕ := Nat.floor u
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hu1)
  have hm_pow_d : (m : ℝ) ^ d / (n : ℝ) ≤ (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) := by
    calc (m : ℝ) ^ d / (n : ℝ)
        ≤ u ^ d / (n : ℝ) := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (by linarith)) d) hn_pos.le
      _ = (n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))) * (n : ℝ) ^ (-1 : ℝ) := by
            dsimp only [u]
            rw [← Real.rpow_natCast (_ ^ _) d, ← Real.rpow_mul hn_pos.le,
              one_div_mul_eq_div, div_eq_mul_inv, ← Real.rpow_neg_one]
      _ = (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            field_simp [hden.ne']
            ring
  have hm_pow_neg : (m : ℝ) ^ (-(2 * β)) ≤ 4 * (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : u / 2 ≤ (m : ℝ) := by
      have hfl_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have h1 : (m : ℝ) ^ (-(2 * β)) ≤ (u / 2) ^ (-(2 * β)) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hinv (by positivity))
    have h2 : (2 : ℝ) ^ (2 * β) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * β ≤
        2)).trans_eq (by norm_num)
    have h3 : (u / 2) ^ (-(2 * β)) =
        (2 : ℝ) ^ (2 * β) * (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) := by
      rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv, Real.rpow_neg zero_le_two,
        inv_inv, mul_comm]
      congr 1
      dsimp only [u]
      rw [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
    exact (h1.trans_eq h3).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hbound : ∀ f ∈ holderBall d β Kβ,
      ∫⁻ z, holderL2Loss d f (cubeHistogramEstimator d m n z) ∂(holderRegressionFamily d σ n f) ≤
        ENNReal.ofReal ((5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) *
          (n : ℝ) ^ (-(2 * β) / (2 * β + d))) := fun f hf ↦ by
    obtain ⟨hf_m, hf_h⟩ := mem_holderBall.mp hf
    have hLip : ∀ x ∈ EuclideanSpace.closedUnitCube d, ∀ y ∈ EuclideanSpace.closedUnitCube d,
        |f y - f x| ≤ Kβ * ‖x - y‖ ^ β := fun x hx y hy ↦ by
      have hsm := (ProbabilityTheory.isHolderSmoothOn_iff.mp hf_h).2.2.2 x hx y hy
      rwa [Nat.floor_eq_zero.mpr hβ1, EuclideanSpace.taylorPolyOrder_zero] at hsm
    refine (cubeHistogramEstimator_risk_le hm1 hn hβ0 hKβ hf_m hLip).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc Kβ ^ 2 * (d : ℝ) ^ β * (m : ℝ) ^ (-(2 * β)) +
          (Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * ((m : ℝ) ^ d / (n : ℝ))
        ≤ Kβ ^ 2 * (d : ℝ) ^ β * (4 * (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ)))) +
          (Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hm_pow_neg (by positivity))
            (mul_le_mul_of_nonneg_left hm_pow_d (by positivity))
      _ = (5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) * (n : ℝ) ^ (-(2 * β) / (2 * β + d)) := by ring
  have henn : minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n)
      (holderL2Loss d) ≤
      ENNReal.ofReal ((5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2) *
        (n : ℝ) ^ (-(2 * β) / (2 * β + d))) :=
    (minimaxRiskENNReal_le_of_estimator (cubeHistogramEstimator d m n)
      fun f hf ↦ measurable_holderL2Loss_cubeHistogramEstimator d m n
        (mem_holderBall.mp hf).1).trans (iSup₂_le hbound)
  exact ⟨henn, (henn.trans_lt ENNReal.ofReal_lt_top).ne,
    minimaxRisk_le_of_estimator (by positivity) (cubeHistogramEstimator d m n)
      (fun f hf ↦ measurable_holderL2Loss_cubeHistogramEstimator d m n (mem_holderBall.mp hf).1)
      hbound⟩

end HistogramUpperBound

/-! ### Section 2: Unified Tsybakov Minimax Rate Theorem and Witnesses -/

section UnifiedMinimaxRate

/-- **Unified Tsybakov–Varshamov–Gilbert Hölder nonparametric regression minimax rate theorem**:
1. For every `1 ≤ d`, `0 < β`, `0 < Kβ`, and `0 < σ`, the extended-real minimax risk is bounded
   below by `c_lo * n ^ (-(2 * β) / (2 * β + d))` for all `1 ≤ n`.
2. For every `1 ≤ d`, `0 < β < 1`, `0 < Kβ`, and `0 < σ`, the minimax risk is finite and satisfies
   the matching two-sided real-valued rate
   `c_lo * n ^ (-(2 * β) / (2 * β + d)) ≤ minimaxRisk ... ≤ C_hi * n ^ (-(2 * β) / (2 * β + d))`
   for all `1 ≤ n`. -/
theorem tsybakovHolder_varshamovGilbert_minimaxRate :
    (∀ {d : ℕ}, 1 ≤ d → ∀ {β Kβ σ : ℝ}, 0 < β → 0 < Kβ → 0 < σ →
      ∃ cLo : ℝ, 0 < cLo ∧ ∀ {n : ℕ}, 1 ≤ n →
        ENNReal.ofReal (cLo * (n : ℝ) ^ (-(2 * β) / (2 * β + d))) ≤
          minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ {β Kβ σ : ℝ}, 0 < β → β < 1 → 0 < Kβ → 0 < σ →
      ∃ cLo cHi : ℝ, 0 < cLo ∧ 0 < cHi ∧ ∀ {n : ℕ}, 1 ≤ n →
        minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ≠ ⊤ ∧
        cLo * (n : ℝ) ^ (-(2 * β) / (2 * β + d)) ≤
          minimaxRisk (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ∧
        minimaxRisk (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) ≤
          cHi * (n : ℝ) ^ (-(2 * β) / (2 * β + d))) := by
  refine ⟨fun {_} hd {_ _ _} hβ hKβ hσ ↦
      tsybakovHolder_varshamovGilbert_lowerBound_rate hd hβ hKβ hσ,
    fun {d} hd {β Kβ σ} hβ0 hβ1 hKβ hσ ↦ ?_⟩
  obtain ⟨cLo, hcLo, hlb⟩ := tsybakovHolder_varshamovGilbert_lowerBound_rate hd hβ0 hKβ hσ
  let cHi : ℝ := 5 * Kβ ^ 2 * (d : ℝ) ^ β + 3 * σ ^ 2
  refine ⟨cLo, cHi, hcLo, by dsimp only [cHi]; positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨_, hne_top, hub⟩ :=
    tsybakovHolder_histogram_upperBound (d := d) (σ := σ) hβ0 hβ1 hKβ.le hn
  refine ⟨hne_top, ?_, hub⟩
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal (by positivity :
    0 ≤ cLo * (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))))]
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne_top).mpr (hlb hn)

-- Concrete positive and zero-risk sharpness sanity checks at `(1, 1/2, 1, 1, 1)`,
-- `(1, 1, 1, 1, 1)`, and the noiseless constant-function regime `(1, 1/2, 0, 0, 1)`.
example :
    minimaxRiskENNReal (holderBall 1 (1 / 2) 1) (holderRegressionFamily 1 1 1) (holderL2Loss 1) ≠
      ⊤ ∧
    0 < minimaxRisk (holderBall 1 (1 / 2) 1) (holderRegressionFamily 1 1 1) (holderL2Loss 1) ∧
    minimaxRisk (holderBall 1 (1 / 2) 1) (holderRegressionFamily 1 1 1) (holderL2Loss 1) ≤ 8 ∧
    0 < minimaxRiskENNReal (holderBall 1 1 1) (holderRegressionFamily 1 1 1) (holderL2Loss 1) ∧
    minimaxRisk (holderBall 1 (1 / 2) 0) (holderRegressionFamily 1 0 1) (holderL2Loss 1) = 0 := by
  obtain ⟨hlow, htwo⟩ := tsybakovHolder_varshamovGilbert_minimaxRate
  obtain ⟨cLo, _, hcLo, _, hrate⟩ :=
    htwo (d := 1) le_rfl (β := 1 / 2) (Kβ := 1) (σ := 1) (by norm_num) (by norm_num) one_pos one_pos
  obtain ⟨hfin, hlb, _⟩ := hrate (n := 1) le_rfl
  obtain ⟨_, _, hub⟩ := tsybakovHolder_histogram_upperBound (d := 1) (β := 1 / 2) (Kβ := 1)
    (σ := 1) (by norm_num) (by norm_num) zero_le_one (n := 1) le_rfl
  obtain ⟨cLo1, hcLo1, hlb1⟩ :=
    hlow (d := 1) le_rfl (β := 1) (Kβ := 1) (σ := 1) one_pos one_pos one_pos
  obtain ⟨_, _, hzero_le⟩ := tsybakovHolder_histogram_upperBound (d := 1) (β := 1 / 2)
    (Kβ := 0) (σ := 0) (by norm_num) (by norm_num) le_rfl (n := 1) le_rfl
  refine ⟨hfin, lt_of_lt_of_le (by simpa using hcLo) hlb,
    (by simpa using hub : minimaxRisk (holderBall 1 (1 / 2) 1)
      (holderRegressionFamily 1 1 1) (holderL2Loss 1) ≤ 5 + 3).trans (by norm_num), ?_, ?_⟩
  · have hpos :
        (0 : ℝ≥0∞) < ENNReal.ofReal (cLo1 * (1 : ℝ) ^ (-(2 * (1 : ℝ)) / (2 * 1 + 1))) := by
      rw [ENNReal.ofReal_pos]
      positivity
    exact lt_of_lt_of_le hpos (by simpa using hlb1 (n := 1) le_rfl)
  · refine le_antisymm (by simpa using hzero_le) ?_
    rw [minimaxRisk_def]
    exact ENNReal.toReal_nonneg

end UnifiedMinimaxRate

end PaperLib.Statistics.HighDimensional
