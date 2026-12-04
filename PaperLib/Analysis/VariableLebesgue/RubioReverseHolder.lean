/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# Rubio de Francia $A_1$ Majorants, Reverse Hölder Inequality, and Left-Openness of $\mathscr{B}$

Establishes Diening's left-openness theorem for the maximal-boundedness class
$\mathscr{B}(\mathbb{R}^n)$ under standard Lean axioms via the Rubio de Francia iteration and
Coifman–Fefferman dyadic reverse Hölder self-improvement:

1. **Half-open cube partitions and dyadic subcubes**:
   half-open coordinate cells `AxisCube.toIco`, exact volume agreement with closed cubes, and
   dyadic subcube partitions `AxisCube.dyadicSubcube` with tree dichotomy and Lebesgue
   differentiation along shrinking dyadic cells.
2. **Variable Luxemburg norm subadditivity and monotone convergence**:
   triangle inequality, finite-sum and countable-sum bounds for $\mathscr{P}_1(\mathbb{R}^n)$,
   monotone convergence of `varLpNormENNReal`, and local integrability on cubes.
3. **Rubio de Francia $A_1$ majorants and dyadic reverse Hölder**:
   construction of `rubioMajorant`, uniform $A_1$ cube-average bounds, bounded truncation closure,
   dyadic Calderón–Zygmund reverse Hölder self-improvement, and `exists_div_memClassB_of_memClassB`.

## Main declarations

- `MeasureTheory.VariableLebesgue.AxisCube.toIco`
- `MeasureTheory.VariableLebesgue.AxisCube.dyadicSubcube`
- `MeasureTheory.VariableLebesgue.varLpNormENNReal_add_le`
- `MeasureTheory.VariableLebesgue.varLpNormENNReal_iSup_le`
- `MeasureTheory.VariableLebesgue.varLpNormENNReal_tsum_le`
- `MeasureTheory.VariableLebesgue.rubioMajorant`
- `MeasureTheory.VariableLebesgue.exists_div_memClassB_of_memClassB`
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Half-open cube cells and dyadic subcube partitions -/

namespace AxisCube

variable {n : ℕ}

/-- The half-open subset $\prod_i [c_i - \ell/2, c_i + \ell/2)$ associated with an axis-parallel
cube `Q`. -/
def toIco (Q : AxisCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2)}

/-- Definitional unfolding of `AxisCube.toIco`. -/
lemma toIco_def (Q : AxisCube n) :
    Q.toIco =
      {x | ∀ i, x i ∈ Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2)} := rfl

@[simp, grind =]
lemma mem_toIco {Q : AxisCube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Q.toIco ↔
      ∀ i, x i ∈ Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) := Iff.rfl

/-- Inclusion of the half-open cell `Q.toIco` inside the closed cube `Q.toSet`. -/
lemma toIco_subset_toSet (Q : AxisCube n) : Q.toIco ⊆ Q.toSet := fun _ hx ↦
  mem_toSet_iff_Icc.mpr fun i ↦ Ico_subset_Icc_self (hx i)

/-- The center of `Q` belongs to `Q.toIco`. -/
lemma center_mem_toIco (Q : AxisCube n) : Q.center ∈ Q.toIco := fun _ ↦
  ⟨by linarith [Q.half_sideLength_pos], by linarith [Q.half_sideLength_pos]⟩

/-- Borel measurability of `Q.toIco`. -/
lemma measurableSet_toIco (Q : AxisCube n) : MeasurableSet Q.toIco := by
  have h : Q.toIco = ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) := by
    ext x; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable

/-- The Lebesgue measure of `Q.toIco` equals `ENNReal.ofReal Q.volume`. -/
theorem measure_toIco (Q : AxisCube n) :
    MeasureTheory.volume Q.toIco = ENNReal.ofReal Q.volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    Q.measurableSet_toIco.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' Q.toIco =
      Set.univ.pi fun i ↦
        Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) := by
    ext x; simp
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico]
  have hsub : ∀ i : Fin n,
      (Q.center i + Q.sideLength / 2) - (Q.center i - Q.sideLength / 2) = Q.sideLength :=
    fun _ ↦ by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow Q.sideLength_nonneg, volume_def]

/-- Finiteness of `volume Q.toIco`. -/
lemma measure_toIco_ne_top (Q : AxisCube n) : MeasureTheory.volume Q.toIco ≠ ⊤ := by
  rw [Q.measure_toIco]; exact ENNReal.ofReal_ne_top

/-- The boundary `Q.toSet \ Q.toIco` has Lebesgue measure zero. -/
lemma measure_toSet_diff_toIco (Q : AxisCube n) :
    MeasureTheory.volume (Q.toSet \ Q.toIco) = 0 := by
  rw [measure_sdiff Q.toIco_subset_toSet Q.measurableSet_toIco.nullMeasurableSet
    Q.measure_toIco_ne_top, Q.measure_toSet, Q.measure_toIco, tsub_self]

/-- Agreement of unsigned Lebesgue integrals over `Q.toIco` and `Q.toSet`. -/
lemma setLIntegral_toIco (Q : AxisCube n) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y in Q.toIco, g y = ∫⁻ y in Q.toSet, g y := by
  refine le_antisymm (lintegral_mono' (Measure.restrict_mono Q.toIco_subset_toSet le_rfl) le_rfl) ?_
  calc ∫⁻ y in Q.toSet, g y
      = ∫⁻ y in Q.toIco ∪ (Q.toSet \ Q.toIco), g y := by
        rw [Set.union_sdiff_cancel Q.toIco_subset_toSet]
    _ ≤ (∫⁻ y in Q.toIco, g y) + ∫⁻ y in Q.toSet \ Q.toIco, g y :=
        lintegral_union_le g Q.toIco (Q.toSet \ Q.toIco)
    _ = ∫⁻ y in Q.toIco, g y := by
        rw [setLIntegral_measure_zero _ _ Q.measure_toSet_diff_toIco, add_zero]

/-- The inscribed closed Euclidean ball of radius `Q.sideLength / 2` lies inside `Q.toSet`. -/
lemma closedBall_subset_toSet (Q : AxisCube n) :
    Metric.closedBall Q.center (Q.sideLength / 2) ⊆ Q.toSet := by
  intro x hx i
  have hdist : ‖x - Q.center‖ ≤ Q.sideLength / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  calc |x i - Q.center i| = ‖(x - Q.center) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - Q.center‖ := PiLp.norm_apply_le (x - Q.center) i
    _ ≤ Q.sideLength / 2 := hdist

/-- Compactness of `Q.toSet`. -/
lemma isCompact_toSet (Q : AxisCube n) : IsCompact Q.toSet :=
  (isCompact_closedBall Q.center (Real.sqrt n * (Q.sideLength / 2))).of_isClosed_subset
    Q.isClosed_toSet fun _ hx ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Q.norm_sub_center_le hx

/-- The generation-`d` dyadic subcube of `Q` indexed by `idx : Fin n → Fin (2 ^ d)`. -/
noncomputable def dyadicSubcube (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    AxisCube n where
  center := WithLp.toLp 2 fun i ↦
    Q.center i - Q.sideLength / 2 + ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d)
  sideLength := Q.sideLength / (2 : ℝ) ^ d
  sideLength_pos := div_pos Q.sideLength_pos (by positivity)

/-- Definitional unfolding of `AxisCube.dyadicSubcube`. -/
lemma dyadicSubcube_def (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    Q.dyadicSubcube d idx =
      ⟨WithLp.toLp 2 fun i ↦
        Q.center i - Q.sideLength / 2 + ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d),
       Q.sideLength / (2 : ℝ) ^ d,
       div_pos Q.sideLength_pos (by positivity)⟩ := rfl

@[simp]
lemma dyadicSubcube_sideLength (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    (Q.dyadicSubcube d idx).sideLength = Q.sideLength / (2 : ℝ) ^ d := rfl

@[simp]
lemma dyadicSubcube_volume (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    (Q.dyadicSubcube d idx).volume = Q.volume / ((2 : ℝ) ^ n) ^ d := by
  rw [volume_def, dyadicSubcube_sideLength, div_pow, volume_def, ← pow_mul, mul_comm d n, pow_mul]

@[simp]
lemma dyadicSubcube_zero (Q : AxisCube n) (idx : Fin n → Fin (2 ^ 0)) :
    Q.dyadicSubcube 0 idx = Q := by
  ext i
  · have hi : (idx i : ℕ) = 0 := Nat.lt_one_iff.mp (idx i).isLt
    change Q.center i - Q.sideLength / 2 +
      (((idx i : ℕ) : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ 0) = Q.center i
    rw [hi]; push_cast; ring
  · simp

/-- Explicit coordinate-interval formula for `(Q.dyadicSubcube d idx).toIco`. -/
lemma mem_dyadicSubcube_toIco {Q : AxisCube n} {d : ℕ} {idx : Fin n → Fin (2 ^ d)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (Q.dyadicSubcube d idx).toIco ↔
      ∀ i, x i ∈ Ico
        (Q.center i - Q.sideLength / 2 + (idx i : ℝ) * (Q.sideLength / (2 : ℝ) ^ d))
        (Q.center i - Q.sideLength / 2 + ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d)) := by
  simp only [mem_toIco]
  refine forall_congr' fun i ↦ ?_
  have h1 : (Q.dyadicSubcube d idx).center i - (Q.dyadicSubcube d idx).sideLength / 2 =
      Q.center i - Q.sideLength / 2 + (idx i : ℝ) * (Q.sideLength / (2 : ℝ) ^ d) := by
    change (Q.center i - Q.sideLength / 2 +
      ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d)) -
      (Q.sideLength / (2 : ℝ) ^ d) / 2 = _; ring
  have h2 : (Q.dyadicSubcube d idx).center i + (Q.dyadicSubcube d idx).sideLength / 2 =
      Q.center i - Q.sideLength / 2 + ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d) := by
    change (Q.center i - Q.sideLength / 2 +
      ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d)) +
      (Q.sideLength / (2 : ℝ) ^ d) / 2 = _; ring
  rw [h1, h2]

/-- Ancestor index at generation `d₂ ≤ d₁` of a generation-`d₁` dyadic index. -/
def dyadicAncestorIdx {d₁ d₂ : ℕ} (h : d₂ ≤ d₁) (idx : Fin n → Fin (2 ^ d₁)) :
    Fin n → Fin (2 ^ d₂) := fun i ↦
  ⟨(idx i : ℕ) / 2 ^ (d₁ - d₂),
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.sub_add_cancel h]; exact (idx i).isLt)⟩

@[simp]
lemma val_dyadicAncestorIdx {d₁ d₂ : ℕ} (h : d₂ ≤ d₁) (idx : Fin n → Fin (2 ^ d₁)) (i : Fin n) :
    (dyadicAncestorIdx h idx i : ℕ) = (idx i : ℕ) / 2 ^ (d₁ - d₂) := rfl

/-- Nesting of half-open dyadic cells under `dyadicAncestorIdx`. -/
lemma dyadicSubcube_toIco_subset_ancestor (Q : AxisCube n) {d₁ d₂ : ℕ} (h : d₂ ≤ d₁)
    (idx : Fin n → Fin (2 ^ d₁)) :
    (Q.dyadicSubcube d₁ idx).toIco ⊆
      (Q.dyadicSubcube d₂ (dyadicAncestorIdx h idx)).toIco := by
  intro x hx
  rw [mem_dyadicSubcube_toIco] at hx ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  set k : ℕ := d₁ - d₂
  have hd : (2 : ℝ) ^ d₁ = (2 : ℝ) ^ k * (2 : ℝ) ^ d₂ := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hstep : Q.sideLength / (2 : ℝ) ^ d₂ =
      (2 : ℝ) ^ k * (Q.sideLength / (2 : ℝ) ^ d₁) := by
    rw [hd]; field_simp
  have hdiv_le : ((2 ^ k * ((idx i : ℕ) / 2 ^ k) : ℕ) : ℝ) ≤ (idx i : ℝ) := by
    exact_mod_cast Nat.mul_div_le (idx i : ℕ) (2 ^ k)
  have hdiv_gt : (idx i : ℝ) + 1 ≤ ((2 ^ k * ((idx i : ℕ) / 2 ^ k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (idx i : ℕ) (pow_pos (by decide) k)
  have hh1 : 0 < Q.sideLength / (2 : ℝ) ^ d₁ := div_pos Q.sideLength_pos (by positivity)
  constructor
  · calc Q.center i - Q.sideLength / 2 +
          ((dyadicAncestorIdx h idx i : ℕ) : ℝ) * (Q.sideLength / (2 : ℝ) ^ d₂)
        = Q.center i - Q.sideLength / 2 +
          ((2 ^ k * ((idx i : ℕ) / 2 ^ k) : ℕ) : ℝ) * (Q.sideLength / (2 : ℝ) ^ d₁) := by
          rw [hstep]; dsimp [dyadicAncestorIdx]; push_cast; ring
      _ ≤ Q.center i - Q.sideLength / 2 + (idx i : ℝ) * (Q.sideLength / (2 : ℝ) ^ d₁) := by
          nlinarith
      _ ≤ x i := hlo
  · calc x i
        < Q.center i - Q.sideLength / 2 +
            ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d₁) := hhi
      _ ≤ Q.center i - Q.sideLength / 2 +
            ((2 ^ k * ((idx i : ℕ) / 2 ^ k + 1) : ℕ) : ℝ) * (Q.sideLength / (2 : ℝ) ^ d₁) := by
          nlinarith
      _ = Q.center i - Q.sideLength / 2 +
            (((dyadicAncestorIdx h idx i : ℕ) : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d₂) := by
          rw [hstep]; dsimp [dyadicAncestorIdx]; push_cast; ring

/-- Every generation-`d` half-open dyadic subcube cell lies inside `Q.toIco`. -/
lemma dyadicSubcube_toIco_subset (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    (Q.dyadicSubcube d idx).toIco ⊆ Q.toIco := by
  simpa using Q.dyadicSubcube_toIco_subset_ancestor (Nat.zero_le d) idx

/-- Every generation-`d` closed dyadic subcube lies inside `Q.toSet`. -/
lemma dyadicSubcube_toSet_subset (Q : AxisCube n) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    (Q.dyadicSubcube d idx).toSet ⊆ Q.toSet := by
  intro x hx
  rw [mem_toSet_iff_Icc] at hx ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  have hh : 0 < Q.sideLength / (2 : ℝ) ^ d := div_pos Q.sideLength_pos (by positivity)
  have hle : (idx i : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast (idx i).isLt
  have hge : (0 : ℝ) ≤ (idx i : ℝ) := Nat.cast_nonneg _
  have h1 : (Q.dyadicSubcube d idx).center i - (Q.dyadicSubcube d idx).sideLength / 2 =
      Q.center i - Q.sideLength / 2 + (idx i : ℝ) * (Q.sideLength / (2 : ℝ) ^ d) := by
    change (Q.center i - Q.sideLength / 2 +
      ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d)) -
      (Q.sideLength / (2 : ℝ) ^ d) / 2 = _; ring
  have h2 : (Q.dyadicSubcube d idx).center i + (Q.dyadicSubcube d idx).sideLength / 2 =
      Q.center i - Q.sideLength / 2 + ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d) := by
    change (Q.center i - Q.sideLength / 2 +
      ((idx i : ℝ) + 1 / 2) * (Q.sideLength / (2 : ℝ) ^ d)) +
      (Q.sideLength / (2 : ℝ) ^ d) / 2 = _; ring
  rw [h1] at hlo; rw [h2] at hhi
  have htop : ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d) ≤ Q.sideLength := by
    calc ((idx i : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d)
        ≤ (2 : ℝ) ^ d * (Q.sideLength / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right hle hh.le
      _ = Q.sideLength := mul_div_cancel₀ _ (by positivity)
  exact ⟨by nlinarith, by linarith⟩

/-- Pairwise disjointness of distinct generation-`d` half-open dyadic cells. -/
lemma disjoint_dyadicSubcube_toIco (Q : AxisCube n) (d : ℕ) {idx₁ idx₂ : Fin n → Fin (2 ^ d)}
    (hne : idx₁ ≠ idx₂) :
    Disjoint (Q.dyadicSubcube d idx₁).toIco (Q.dyadicSubcube d idx₂).toIco := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i, idx₁ i ≠ idx₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  rw [mem_dyadicSubcube_toIco] at hx₁ hx₂
  have hh : 0 < Q.sideLength / (2 : ℝ) ^ d := div_pos Q.sideLength_pos (by positivity)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hle : (idx₁ i : ℝ) + 1 ≤ (idx₂ i : ℝ) := by exact_mod_cast hlt
    linarith [(hx₁ i).2, (hx₂ i).1, mul_le_mul_of_nonneg_right hle hh.le]
  · have hle : (idx₂ i : ℝ) + 1 ≤ (idx₁ i : ℝ) := by exact_mod_cast hgt
    linarith [(hx₂ i).2, (hx₁ i).1, mul_le_mul_of_nonneg_right hle hh.le]

/-- Tree dichotomy for half-open dyadic cells: if `d₂ ≤ d₁` and two cells intersect, then the
finer cell is contained in the coarser cell and `idx₂` is the `dyadicAncestorIdx` of `idx₁`. -/
lemma dyadicSubcube_toIco_subset_of_nonempty_inter (Q : AxisCube n) {d₁ d₂ : ℕ} (h : d₂ ≤ d₁)
    {idx₁ : Fin n → Fin (2 ^ d₁)} {idx₂ : Fin n → Fin (2 ^ d₂)}
    (hinter : ((Q.dyadicSubcube d₁ idx₁).toIco ∩ (Q.dyadicSubcube d₂ idx₂).toIco).Nonempty) :
    idx₂ = dyadicAncestorIdx h idx₁ ∧
      (Q.dyadicSubcube d₁ idx₁).toIco ⊆ (Q.dyadicSubcube d₂ idx₂).toIco := by
  obtain ⟨x, hx₁, hx₂⟩ := hinter
  have hanc := Q.dyadicSubcube_toIco_subset_ancestor h idx₁ hx₁
  have heq : idx₂ = dyadicAncestorIdx h idx₁ := by
    by_contra hne
    exact Set.disjoint_left.mp (Q.disjoint_dyadicSubcube_toIco d₂ hne) hx₂ hanc
  exact ⟨heq, heq ▸ Q.dyadicSubcube_toIco_subset_ancestor h idx₁⟩

/-- Strictness of dyadic cell inclusion in positive dimension: if `1 ≤ n` and `d₂ < d₁`, no
generation-`d₁` cell can contain a generation-`d₂` cell. -/
lemma not_dyadicSubcube_toIco_subset_of_lt (Q : AxisCube n) (hn : 1 ≤ n) {d₁ d₂ : ℕ}
    (hlt : d₂ < d₁) (idx₁ : Fin n → Fin (2 ^ d₁)) (idx₂ : Fin n → Fin (2 ^ d₂)) :
    ¬ (Q.dyadicSubcube d₂ idx₂).toIco ⊆ (Q.dyadicSubcube d₁ idx₁).toIco := by
  intro hsub
  have hm := measure_mono (μ := MeasureTheory.volume) hsub
  rw [(Q.dyadicSubcube d₂ idx₂).measure_toIco, (Q.dyadicSubcube d₁ idx₁).measure_toIco] at hm
  have hvol := (ENNReal.ofReal_le_ofReal_iff (Q.dyadicSubcube d₁ idx₁).volume_nonneg).mp hm
  rw [dyadicSubcube_volume, dyadicSubcube_volume] at hvol
  have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.pos_of_ne_zero (by omega)).ne'
  have hpow : ((2 : ℝ) ^ n) ^ d₂ < ((2 : ℝ) ^ n) ^ d₁ := pow_lt_pow_right₀ h2n hlt
  have hdiv : Q.volume / ((2 : ℝ) ^ n) ^ d₁ < Q.volume / ((2 : ℝ) ^ n) ^ d₂ :=
    div_lt_div_of_pos_left Q.volume_pos (by positivity) hpow
  linarith

/-- The unique generation-`d` dyadic index containing a point `x ∈ Q.toIco`. -/
noncomputable def dyadicIdxAt (Q : AxisCube n) (d : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Fin n → Fin (2 ^ d) := fun i ↦
  if hx : x i ∈ Ico (Q.center i - Q.sideLength / 2) (Q.center i + Q.sideLength / 2) then
    ⟨Nat.floor ((x i - (Q.center i - Q.sideLength / 2)) / (Q.sideLength / (2 : ℝ) ^ d)), by
      have hh : 0 < Q.sideLength / (2 : ℝ) ^ d := div_pos Q.sideLength_pos (by positivity)
      have hnonneg : 0 ≤ (x i - (Q.center i - Q.sideLength / 2)) / (Q.sideLength / (2 : ℝ) ^ d) :=
        div_nonneg (sub_nonneg.mpr hx.1) hh.le
      rw [← Nat.cast_lt (α := ℝ)]
      refine (Nat.floor_le hnonneg).trans_lt ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hh]
      have hmul : (2 : ℝ) ^ d * (Q.sideLength / (2 : ℝ) ^ d) = Q.sideLength :=
        mul_div_cancel₀ _ (by positivity)
      linarith [hx.2, hmul]⟩
  else ⟨0, pow_pos (by decide) d⟩

/-- Every `x ∈ Q.toIco` belongs to `(Q.dyadicSubcube d (Q.dyadicIdxAt d x)).toIco`. -/
lemma mem_dyadicSubcube_dyadicIdxAt (Q : AxisCube n) (d : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Q.toIco) : x ∈ (Q.dyadicSubcube d (Q.dyadicIdxAt d x)).toIco := by
  rw [mem_dyadicSubcube_toIco]
  intro i
  have hxi := hx i
  have hh : 0 < Q.sideLength / (2 : ℝ) ^ d := div_pos Q.sideLength_pos (by positivity)
  set t := (x i - (Q.center i - Q.sideLength / 2)) / (Q.sideLength / (2 : ℝ) ^ d)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxi.1) hh.le
  have hidx : (Q.dyadicIdxAt d x i : ℕ) = Nat.floor t := by simp [dyadicIdxAt, hxi, t]
  rw [hidx]
  have hfl_le : (Nat.floor t : ℝ) * (Q.sideLength / (2 : ℝ) ^ d) ≤
      x i - (Q.center i - Q.sideLength / 2) := (le_div_iff₀ hh).mp (Nat.floor_le ht0)
  have hfl_gt : x i - (Q.center i - Q.sideLength / 2) <
      ((Nat.floor t : ℝ) + 1) * (Q.sideLength / (2 : ℝ) ^ d) :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one t)
  exact ⟨by linarith, by linarith⟩

/-- Compatibility between `dyadicIdxAt` and `dyadicAncestorIdx`. -/
lemma dyadicAncestorIdx_dyadicIdxAt (Q : AxisCube n) {d₁ d₂ : ℕ} (h : d₂ ≤ d₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toIco) :
    dyadicAncestorIdx h (Q.dyadicIdxAt d₁ x) = Q.dyadicIdxAt d₂ x :=
  ((Q.dyadicSubcube_toIco_subset_of_nonempty_inter h
    ⟨x, Q.mem_dyadicSubcube_dyadicIdxAt d₁ hx, Q.mem_dyadicSubcube_dyadicIdxAt d₂ hx⟩).1).symm

/-- Exact partition identity `Q.toIco = ⋃ idx, (Q.dyadicSubcube d idx).toIco`. -/
lemma toIco_eq_iUnion_dyadicSubcube (Q : AxisCube n) (d : ℕ) :
    Q.toIco = ⋃ idx : Fin n → Fin (2 ^ d), (Q.dyadicSubcube d idx).toIco :=
  Subset.antisymm
    (fun x hx ↦ mem_iUnion.mpr ⟨Q.dyadicIdxAt d x, Q.mem_dyadicSubcube_dyadicIdxAt d hx⟩)
    (iUnion_subset fun idx ↦ Q.dyadicSubcube_toIco_subset d idx)

end AxisCube

/-! ### Variable Luxemburg norm subadditivity and monotone convergence -/

section NormSupplements

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma ennreal_le_of_forall_pos_le_add' {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have htop : ∀ ε : ℝ, b + ENNReal.ofReal ε ≠ ⊤ := fun _ ↦
    ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (htop 1) (h 1 one_pos)),
    ← ENNReal.ofReal_toReal hb]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hmono := ENNReal.toReal_mono (htop ε) (h ε hε)
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hmono

private lemma varModularENNReal_le_one_of_norm_lt {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq : ∀ x, 0 ≤ q x) {η : ℝ≥0∞} (hη : varLpNormENNReal q Ω g < η) :
    varModularENNReal q Ω (fun x ↦ g x / η) ≤ 1 := by
  rw [varLpNormENNReal_def] at hη
  obtain ⟨ξ, ⟨_, _, hmod⟩, hξlt⟩ := sInf_lt_iff.mp hη
  exact (varModularENNReal_mono hq fun x ↦ ENNReal.div_le_div_left hξlt.le (g x)).trans hmod

/-- Triangle inequality for `varLpNormENNReal` when $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem varLpNormENNReal_add_le (hq : MemP1 q) {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    varLpNormENNReal q Ω (fun x ↦ g₁ x + g₂ x) ≤
      varLpNormENNReal q Ω g₁ + varLpNormENNReal q Ω g₂ := by
  set a := varLpNormENNReal q Ω g₁
  set b := varLpNormENNReal q Ω g₂
  by_cases hab : a + b = ⊤
  · rw [hab]; exact le_top
  have ha_top : a ≠ ⊤ := fun h ↦ hab (by simp [h])
  have hb_top : b ≠ ⊤ := fun h ↦ hab (by simp [h])
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ (hq.memP0.pos x).le
  refine ennreal_le_of_forall_pos_le_add' hab fun ε hε ↦ ?_
  set δ := ENNReal.ofReal (ε / 2)
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hδt : δ ≠ ⊤ := ENNReal.ofReal_ne_top
  set η₁ := a + δ
  set η₂ := b + δ
  have hη₁0 : 0 < η₁ := hδ0.trans_le le_add_self
  have hη₂0 : 0 < η₂ := hδ0.trans_le le_add_self
  have hη₁t : η₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha_top, hδt⟩
  have hη₂t : η₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hb_top, hδt⟩
  have hm₁ : varModularENNReal q Ω (fun x ↦ g₁ x / η₁) ≤ 1 :=
    varModularENNReal_le_one_of_norm_lt hq0 (ENNReal.lt_add_right ha_top hδ0.ne')
  have hm₂ : varModularENNReal q Ω (fun x ↦ g₂ x / η₂) ≤ 1 :=
    varModularENNReal_le_one_of_norm_lt hq0 (ENNReal.lt_add_right hb_top hδ0.ne')
  set η := η₁ + η₂
  have hη0 : 0 < η := hη₁0.trans_le le_self_add
  have hηt : η ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hη₁t, hη₂t⟩
  have hfin₁ : ∀ᵐ x ∂volume.restrict Ω, g₁ x ≠ ⊤ :=
    ae_ne_top_of_varLpNormENNReal_lt_top hq.memP0 hg₁.aemeasurable (lt_top_iff_ne_top.mpr ha_top)
  have hfin₂ : ∀ᵐ x ∂volume.restrict Ω, g₂ x ≠ ⊤ :=
    ae_ne_top_of_varLpNormENNReal_lt_top hq.memP0 hg₂.aemeasurable (lt_top_iff_ne_top.mpr hb_top)
  have hη_eq : η = a + b + ENNReal.ofReal ε := by
    have hdd : δ + δ = ENNReal.ofReal ε := by
      dsimp [δ]
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    calc η = a + b + (δ + δ) := by dsimp [η, η₁, η₂]; ac_rfl
      _ = a + b + ENNReal.ofReal ε := by rw [hdd]
  rw [← hη_eq]
  refine varLpNormENNReal_le_of_varModularENNReal_le_one hη0 (lt_top_iff_ne_top.mpr hηt) ?_
  set w₁ : ℝ := η₁.toReal / η.toReal
  set w₂ : ℝ := η₂.toReal / η.toReal
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηt
  have hη₁r : 0 < η₁.toReal := ENNReal.toReal_pos hη₁0.ne' hη₁t
  have hη₂r : 0 < η₂.toReal := ENNReal.toReal_pos hη₂0.ne' hη₂t
  have hw₁0 : 0 ≤ w₁ := div_nonneg hη₁r.le hηr.le
  have hw₂0 : 0 ≤ w₂ := div_nonneg hη₂r.le hηr.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, ← ENNReal.toReal_add hη₁t hη₂t, div_self hηr.ne']
  have hae : (fun x ↦ ((g₁ x + g₂ x) / η) ^ q x) ≤ᵐ[volume.restrict Ω]
      fun x ↦ ENNReal.ofReal w₁ * (g₁ x / η₁) ^ q x +
        ENNReal.ofReal w₂ * (g₂ x / η₂) ^ q x := by
    filter_upwards [hfin₁, hfin₂] with x hx₁ hx₂
    have hsum_eq : ((g₁ x + g₂ x) / η).toReal =
        w₁ * (g₁ x / η₁).toReal + w₂ * (g₂ x / η₂).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_add hx₁ hx₂, ENNReal.toReal_div, ENNReal.toReal_div]
      dsimp [w₁, w₂]
      field_simp [hηr.ne', hη₁r.ne', hη₂r.ne']
    have hconv := (convexOn_rpow (hq.one_le x)).2
      (show (g₁ x / η₁).toReal ∈ Ici (0 : ℝ) from ENNReal.toReal_nonneg)
      (show (g₂ x / η₂).toReal ∈ Ici (0 : ℝ) from ENNReal.toReal_nonneg) hw₁0 hw₂0 hw_sum
    simp only [smul_eq_mul] at hconv
    rw [← hsum_eq] at hconv
    have hlhs_nt : (g₁ x + g₂ x) / η ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hx₁, hx₂⟩) hη0.ne'
    have hr₁_nt : g₁ x / η₁ ≠ ⊤ := ENNReal.div_ne_top hx₁ hη₁0.ne'
    have hr₂_nt : g₂ x / η₂ ≠ ⊤ := ENNReal.div_ne_top hx₂ hη₂0.ne'
    rw [← ENNReal.ofReal_toReal hlhs_nt,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hq0 x),
      ← ENNReal.ofReal_toReal hr₁_nt,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hq0 x),
      ← ENNReal.ofReal_toReal hr₂_nt,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hq0 x),
      ← ENNReal.ofReal_mul hw₁0, ← ENNReal.ofReal_mul hw₂0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hconv
  rw [varModularENNReal_def]
  calc ∫⁻ x in Ω, ((g₁ x + g₂ x) / η) ^ q x
      ≤ ∫⁻ x in Ω, (ENNReal.ofReal w₁ * (g₁ x / η₁) ^ q x +
          ENNReal.ofReal w₂ * (g₂ x / η₂) ^ q x) := lintegral_mono_ae hae
    _ = ENNReal.ofReal w₁ * varModularENNReal q Ω (fun x ↦ g₁ x / η₁) +
          ENNReal.ofReal w₂ * varModularENNReal q Ω (fun x ↦ g₂ x / η₂) := by
        rw [lintegral_add_left (((hg₁.div_const η₁).pow hq.1).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← varModularENNReal_def, ← varModularENNReal_def]
    _ ≤ ENNReal.ofReal w₁ * 1 + ENNReal.ofReal w₂ * 1 :=
        add_le_add (mul_le_mul_right hm₁ _) (mul_le_mul_right hm₂ _)
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hw₁0 hw₂0, hw_sum, ENNReal.ofReal_one]

/-- Finite-sum subadditivity of `varLpNormENNReal` for $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem varLpNormENNReal_finset_sum_le {ι : Type*} (hq : MemP1 q) (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : ∀ i ∈ s, Measurable (u i)) :
    varLpNormENNReal q Ω (fun x ↦ ∑ i ∈ s, u i x) ≤
      ∑ i ∈ s, varLpNormENNReal q Ω (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [varLpNormENNReal_zero hq.memP0.pos]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (varLpNormENNReal_add_le hq (hu a (Finset.mem_insert_self a s))
      (Finset.measurable_sum s fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))).trans ?_
    exact add_le_add le_rfl (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Monotone convergence upper bound for `varLpNormENNReal` ($q \in \mathscr{P}_0$). -/
theorem varLpNormENNReal_iSup_le (hq : MemP0 q)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu_meas : ∀ k, Measurable (u k))
    (hu_mono : Monotone u) {B : ℝ≥0∞} (hB : ∀ k, varLpNormENNReal q Ω (u k) ≤ B) :
    varLpNormENNReal q Ω (fun x ↦ ⨆ k, u k x) ≤ B := by
  by_cases hBt : B = ⊤
  · rw [hBt]; exact le_top
  refine ennreal_le_of_forall_pos_le_add' hBt fun ε hε ↦ ?_
  set η := B + ENNReal.ofReal ε
  have hη0 : 0 < η := (ENNReal.ofReal_pos.mpr hε).trans_le le_add_self
  have hηt : η < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hBt, ENNReal.ofReal_lt_top⟩
  refine varLpNormENNReal_le_of_varModularENNReal_le_one hη0 hηt ?_
  rw [varModularENNReal_def]
  have hsup_eq : ∀ x, ((⨆ k, u k x) / η) ^ q x = ⨆ k, (u k x / η) ^ q x := fun x ↦ by
    have hdiv : (⨆ k, u k x) / η = ⨆ k, (u k x / η) := by
      simp_rw [ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]
    rw [hdiv]
    have hlim : Tendsto (fun k ↦ u k x / η) atTop (𝓝 (⨆ k, u k x / η)) :=
      tendsto_atTop_iSup fun j k hjk ↦ ENNReal.div_le_div_right (hu_mono hjk x) η
    exact (iSup_eq_of_tendsto
      (fun j k hjk ↦ ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (hu_mono hjk x) η)
        (hq.pos x).le)
      (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hlim)).symm
  simp_rw [hsup_eq]
  rw [lintegral_iSup
    (fun k ↦ ((hu_meas k).div_const η).pow hq.1)
    (fun j k hjk x ↦ ENNReal.rpow_le_rpow
      (ENNReal.div_le_div_right (hu_mono hjk x) η) (hq.pos x).le)]
  exact iSup_le fun k ↦ varModularENNReal_le_one_of_norm_lt (fun x ↦ (hq.pos x).le)
    ((hB k).trans_lt (ENNReal.lt_add_right hBt (ENNReal.ofReal_pos.mpr hε).ne'))

/-- Countable subadditivity of `varLpNormENNReal` for $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem varLpNormENNReal_tsum_le (hq : MemP1 q)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu_meas : ∀ k, Measurable (u k)) :
    varLpNormENNReal q Ω (fun x ↦ ∑' k, u k x) ≤ ∑' k, varLpNormENNReal q Ω (u k) := by
  have heq : (fun x ↦ ∑' k, u k x) = fun x ↦ ⨆ N, ∑ k ∈ Finset.range N, u k x :=
    funext fun _ ↦ ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact varLpNormENNReal_iSup_le hq.memP0 (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hu_meas k)
    (fun _ _ hjk _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hjk))
    fun N ↦ (varLpNormENNReal_finset_sum_le hq _ fun k _ ↦ hu_meas k).trans (sum_le_tsum _)

/-- Finiteness of `varLpNormENNReal` for bounded cube indicators ($q \in \mathscr{P}_1$). -/
lemma varLpNormENNReal_indicator_toSet_lt_top (hq : MemP1 q) (Q : AxisCube n)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    varLpNormENNReal q Set.univ (Q.toSet.indicator fun _ ↦ c) < ⊤ := by
  set V : ℝ≥0∞ := max 1 (ENNReal.ofReal Q.volume)
  set C : ℝ≥0∞ := max 1 c
  set η : ℝ≥0∞ := C * V
  have hC0 : 0 < C := zero_lt_one.trans_le (le_max_left 1 c)
  have hCt : C < ⊤ := max_lt ENNReal.one_lt_top (lt_top_iff_ne_top.mpr hc)
  have hV0 : 0 < V := zero_lt_one.trans_le (le_max_left 1 _)
  have hVt : V < ⊤ := max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top
  have hη0 : 0 < η := ENNReal.mul_pos hC0.ne' hV0.ne'
  have hηt : η < ⊤ := ENNReal.mul_lt_top hCt hVt
  refine (varLpNormENNReal_le_of_varModularENNReal_le_one hη0 hηt ?_).trans_lt hηt
  rw [varModularENNReal_def, Measure.restrict_univ]
  have hle : ∀ x, (Q.toSet.indicator (fun _ ↦ c) x / η) ^ q x ≤
      Q.toSet.indicator (fun _ ↦ V⁻¹) x := fun x ↦ by
    by_cases hx : x ∈ Q.toSet
    · simp only [hx, indicator_of_mem]
      have hdiv_le : c / η ≤ V⁻¹ := by
        have hCc : C⁻¹ * c ≤ 1 := by
          calc C⁻¹ * c ≤ C⁻¹ * C := mul_le_mul_right (le_max_right 1 c) _
            _ = 1 := ENNReal.inv_mul_cancel hC0.ne' hCt.ne
        calc c / η = V⁻¹ * (C⁻¹ * c) := by
              dsimp [η]
              rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hC0.ne') (Or.inl hCt.ne)]
              ac_rfl
          _ ≤ V⁻¹ * 1 := mul_le_mul_right hCc _
          _ = V⁻¹ := mul_one _
      calc (c / η) ^ q x
          ≤ (V⁻¹) ^ q x := ENNReal.rpow_le_rpow hdiv_le (hq.memP0.pos x).le
        _ ≤ (V⁻¹) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr (le_max_left 1 _))
              (hq.one_le x)
        _ = V⁻¹ := ENNReal.rpow_one _
    · simp [hx, ENNReal.zero_rpow_of_pos (hq.memP0.pos x)]
  calc ∫⁻ x, (Q.toSet.indicator (fun _ ↦ c) x / η) ^ q x
      ≤ ∫⁻ x, Q.toSet.indicator (fun _ ↦ V⁻¹) x := lintegral_mono hle
    _ = V⁻¹ * volume Q.toSet := by
        rw [lintegral_indicator Q.measurableSet_toSet, setLIntegral_const]
    _ ≤ V⁻¹ * V := by
        rw [Q.measure_toSet]
        exact mul_le_mul_right (le_max_right 1 _) _
    _ = 1 := ENNReal.inv_mul_cancel hV0.ne' hVt.ne

/-- Finite `varLpNormENNReal` ($q \in \mathscr{P}_1$) implies finite integral on every cube. -/
lemma setLIntegral_lt_top_of_varLpNormENNReal_lt_top (hq : MemP1 q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hu : varLpNormENNReal q Set.univ u < ⊤) (Q : AxisCube n) :
    ∫⁻ x in Q.toSet, u x < ⊤ := by
  set η : ℝ≥0∞ := varLpNormENNReal q Set.univ u + 1
  have hη0 : 0 < η := zero_lt_one.trans_le le_add_self
  have hηt : η < ⊤ := ENNReal.add_lt_top.mpr ⟨hu, ENNReal.one_lt_top⟩
  have hmod : varModularENNReal q Set.univ (fun x ↦ u x / η) ≤ 1 :=
    varModularENNReal_le_one_of_norm_lt (fun x ↦ (hq.memP0.pos x).le)
      (ENNReal.lt_add_right hu.ne one_ne_zero)
  have hpt : ∀ x, u x ≤ η + η * (u x / η) ^ q x := fun x ↦ by
    rcases le_or_gt (u x / η) 1 with hle | hgt
    · have hu_le : u x ≤ η := by
        calc u x = (u x / η) * η := (ENNReal.div_mul_cancel hη0.ne' hηt.ne).symm
          _ ≤ 1 * η := mul_le_mul_left hle η
          _ = η := one_mul η
      exact hu_le.trans le_self_add
    · have hu_le : u x ≤ η * (u x / η) ^ q x := by
        calc u x = η * (u x / η) ^ (1 : ℝ) := by
              rw [ENNReal.rpow_one, mul_comm, ENNReal.div_mul_cancel hη0.ne' hηt.ne]
          _ ≤ η * (u x / η) ^ q x :=
              mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_le hgt.le (hq.one_le x)) η
      exact hu_le.trans le_add_self
  calc ∫⁻ x in Q.toSet, u x
      ≤ ∫⁻ x in Q.toSet, (η + η * (u x / η) ^ q x) := lintegral_mono hpt
    _ = (∫⁻ _x in Q.toSet, η) + ∫⁻ x in Q.toSet, η * (u x / η) ^ q x :=
        lintegral_add_left measurable_const _
    _ ≤ η * volume Q.toSet + η * varModularENNReal q Set.univ (fun x ↦ u x / η) := by
        rw [setLIntegral_const, lintegral_const_mul' _ _ hηt.ne, varModularENNReal_def,
          Measure.restrict_univ]
        exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral _ _) η)
    _ ≤ η * volume Q.toSet + η * 1 := add_le_add le_rfl (mul_le_mul_right hmod η)
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top hηt (lt_top_iff_ne_top.mpr Q.measure_toSet_ne_top),
         by simpa using hηt⟩

end NormSupplements

/-! ### Rubio de Francia $A_1$ majorants -/

section RubioDeFrancia

variable {n : ℕ}

/-- Iterated uncentered Hardy–Littlewood maximal operator $M^k f$. -/
noncomputable def iterMaximal :
    ℕ → (EuclideanSpace ℝ (Fin n) → ℝ≥0∞) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞
  | 0, f => f
  | k + 1, f => hardyLittlewoodMaximalENNReal (iterMaximal k f)

@[simp]
lemma iterMaximal_zero (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : iterMaximal 0 f = f := rfl

@[simp]
lemma iterMaximal_succ (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    iterMaximal (k + 1) f = hardyLittlewoodMaximalENNReal (iterMaximal k f) := rfl

lemma measurable_iterMaximal (k : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (iterMaximal k f) := by
  induction k with
  | zero => exact hf
  | succ k _ => exact measurable_hardyLittlewoodMaximalENNReal _

/-- Rubio de Francia $A_1$ majorant $\mathcal{R}_A f(x) = \sum_{k=0}^\infty (2 A)^{-k} M^k f(x)$. -/
noncomputable def rubioMajorant (A : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x

/-- Definitional unfolding of `rubioMajorant`. -/
lemma rubioMajorant_def (A : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    rubioMajorant A f x = ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x := rfl

/-- Pointwise domination `f x ≤ rubioMajorant A f x`. -/
lemma le_rubioMajorant (A : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : f x ≤ rubioMajorant A f x := by
  simpa [rubioMajorant_def] using
    le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x) 0

/-- Borel measurability of `rubioMajorant A f` when `f` is measurable. -/
lemma measurable_rubioMajorant (A : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rubioMajorant A f) :=
  Measurable.tsum fun k ↦ (measurable_iterMaximal k hf).const_mul _

/-- Norm bound `‖rubioMajorant A f‖_{L^{p(·)}} ≤ 2 ‖f‖_{L^{p(·)}}` when `M` is bounded on
$L^{p(\cdot)}(\mathbb{R}^n)$ with constant $A > 0$. -/
lemma varLpNormENNReal_rubioMajorant_le {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemP p)
    {A : ℝ} (hA : 0 < A)
    (hM : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, varLpNormENNReal p Set.univ g < ⊤ →
      varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal A * varLpNormENNReal p Set.univ g)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_fin : varLpNormENNReal p Set.univ f < ⊤) :
    varLpNormENNReal p Set.univ (rubioMajorant A f) ≤
      2 * varLpNormENNReal p Set.univ f := by
  have hiter : ∀ k : ℕ, varLpNormENNReal p Set.univ (iterMaximal k f) ≤
      ENNReal.ofReal A ^ k * varLpNormENNReal p Set.univ f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_fin : varLpNormENNReal p Set.univ (iterMaximal k f) < ⊤ :=
        ih.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf_fin)
      calc varLpNormENNReal p Set.univ (iterMaximal (k + 1) f)
          ≤ ENNReal.ofReal A * varLpNormENNReal p Set.univ (iterMaximal k f) := hM _ hk_fin
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal A ^ k * varLpNormENNReal p Set.univ f) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal A ^ (k + 1) * varLpNormENNReal p Set.univ f := by
            rw [pow_succ', mul_assoc]
  have hterm : ∀ k : ℕ,
      varLpNormENNReal p Set.univ
        (fun x ↦ ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * varLpNormENNReal p Set.univ f := fun k ↦ by
    rw [varLpNormENNReal_const_mul hp.memP1.memP0.pos
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
    refine (mul_le_mul_right (hiter k) _).trans_eq ?_
    rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity),
      show (2 * A)⁻¹ * A = 2⁻¹ by field_simp [hA.ne'],
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc varLpNormENNReal p Set.univ (rubioMajorant A f)
      ≤ ∑' k : ℕ, varLpNormENNReal p Set.univ
          (fun x ↦ ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x) :=
        varLpNormENNReal_tsum_le hp.memP1
          (fun k ↦ (measurable_iterMaximal k hf_meas).const_mul _)
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k * varLpNormENNReal p Set.univ f :=
        tsum_le_tsum hterm
    _ = 2 * varLpNormENNReal p Set.univ f := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- Uniform $A_1$ cube-average bound: for every cube `Q` and every `x ∈ Q.toSet`,
`cubeAverageENNReal Q (rubioMajorant A f) ≤ ENNReal.ofReal (2 * A) * rubioMajorant A f x`. -/
lemma cubeAverageENNReal_rubioMajorant_le {A : ℝ} (hA : 0 < A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f)
    (Q : AxisCube n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    cubeAverageENNReal Q (rubioMajorant A f) ≤
      ENNReal.ofReal (2 * A) * rubioMajorant A f x := by
  have h2A : 0 < 2 * A := by positivity
  rw [cubeAverageENNReal_def]
  have htsum : ∫⁻ y in Q.toSet, rubioMajorant A f y =
      ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ k * ∫⁻ y in Q.toSet, iterMaximal k f y := by
    simp_rw [rubioMajorant_def]
    rw [lintegral_tsum fun k ↦ (((measurable_iterMaximal k hf).const_mul _).aemeasurable).restrict]
    exact tsum_congr fun k ↦ lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  rw [htsum, ← ENNReal.tsum_mul_left]
  calc ∑' k : ℕ, (ENNReal.ofReal Q.volume)⁻¹ *
          (ENNReal.ofReal ((2 * A)⁻¹) ^ k * ∫⁻ y in Q.toSet, iterMaximal k f y)
      = ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ k * cubeAverageENNReal Q (iterMaximal k f) :=
        tsum_congr fun k ↦ by rw [cubeAverageENNReal_def]; ac_rfl
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal (k + 1) f x :=
        tsum_le_tsum fun k ↦ mul_le_mul_right
          (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q hx) _
    _ = ENNReal.ofReal (2 * A) *
          ∑' k : ℕ, ENNReal.ofReal ((2 * A)⁻¹) ^ (k + 1) * iterMaximal (k + 1) f x := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h2A.le,
          mul_inv_cancel₀ h2A.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (2 * A) * rubioMajorant A f x := by
        refine mul_le_mul_right ?_ _
        rw [rubioMajorant_def, ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N ↦ ?_
        have hsum_succ := Finset.sum_range_succ'
          (fun k ↦ ENNReal.ofReal ((2 * A)⁻¹) ^ k * iterMaximal k f x) N
        exact le_self_add.trans (hsum_succ.symm.trans_le (sum_le_tsum (Finset.range (N + 1))))

end RubioDeFrancia

/-! ### Dyadic reverse Hölder inequality for $A_1$ functions and Diening left-openness -/

section ReverseHolderAndLeftOpen

variable {n : ℕ}

private lemma cubeAverage_abs_sub_le_ballAverage {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LocallyIntegrable v volume)
    (R : AxisCube n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ R.toSet) :
    |⨍ y in R.toSet, v y ∂volume - v x| ≤
      (2 * Real.sqrt n) ^ n *
        (⨍ y in Metric.closedBall x (Real.sqrt n * R.sideLength), ‖v y - v x‖ ∂volume) := by
  set r := Real.sqrt n * R.sideLength
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) R.sideLength_pos
  have hR_sub : R.toSet ⊆ Metric.closedBall x r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - x = (y - R.center) - (x - R.center) by abel]
    calc ‖(y - R.center) - (x - R.center)‖
        ≤ ‖y - R.center‖ + ‖x - R.center‖ := norm_sub_le _ _
      _ ≤ Real.sqrt n * (R.sideLength / 2) + Real.sqrt n * (R.sideLength / 2) :=
          add_le_add (R.norm_sub_center_le hy) (R.norm_sub_center_le hx)
      _ = r := by dsimp [r]; ring
  let Rbig : AxisCube n := ⟨x, 2 * r, by positivity⟩
  have hB_sub : Metric.closedBall x r ⊆ Rbig.toSet := by
    simpa [Rbig] using Rbig.closedBall_subset_toSet
  have hB_ne_top : volume (Metric.closedBall x r) ≠ ⊤ :=
    ne_top_of_le_ne_top Rbig.measure_toSet_ne_top (measure_mono hB_sub)
  have hB_pos : 0 < (volume (Metric.closedBall x r)).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le R.measure_toSet_pos (measure_mono hR_sub)).ne' hB_ne_top
  have hB_vol : (volume (Metric.closedBall x r)).toReal ≤ (2 * Real.sqrt n) ^ n * R.volume := by
    calc (volume (Metric.closedBall x r)).toReal
        ≤ (volume Rbig.toSet).toReal :=
          ENNReal.toReal_mono Rbig.measure_toSet_ne_top (measure_mono hB_sub)
      _ = (2 * Real.sqrt n) ^ n * R.volume := by
          rw [Rbig.measureReal_toSet, AxisCube.volume_def]
          dsimp [Rbig, r]
          rw [← mul_assoc, mul_pow, AxisCube.volume_def]
  have hvR : IntegrableOn v R.toSet volume := hv.integrableOn_isCompact R.isCompact_toSet
  have hcR : IntegrableOn (fun _ ↦ v x) R.toSet volume :=
    integrableOn_const (hs := R.measure_toSet_ne_top)
  have hInt_B : IntegrableOn (fun y ↦ ‖v y - v x‖) (Metric.closedBall x r) volume :=
    ((hv.integrableOn_isCompact (isCompact_closedBall x r)).sub
      (integrableOn_const (hs := hB_ne_top))).norm
  have hsub_avg : ⨍ y in R.toSet, v y ∂volume - v x =
      R.volume⁻¹ * ∫ y in R.toSet, (v y - v x) := by
    rw [setAverage_eq, measureReal_def, R.measureReal_toSet, smul_eq_mul, integral_sub hvR hcR,
      setIntegral_const, measureReal_def, R.measureReal_toSet, smul_eq_mul]
    field_simp [R.volume_ne_zero]
  have hint_le : |∫ y in R.toSet, (v y - v x)| ≤
      ∫ y in Metric.closedBall x r, ‖v y - v x‖ := by
    calc |∫ y in R.toSet, (v y - v x)|
        ≤ ∫ y in R.toSet, ‖v y - v x‖ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict R.toSet) (fun y ↦ v y - v x)
      _ ≤ ∫ y in Metric.closedBall x r, ‖v y - v x‖ :=
          setIntegral_mono_set hInt_B (ae_of_all _ fun _ ↦ norm_nonneg _) hR_sub.eventuallySubset
  have havg_B : ∫ y in Metric.closedBall x r, ‖v y - v x‖ =
      (volume (Metric.closedBall x r)).toReal *
        (⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume) := by
    rw [setAverage_eq, measureReal_def, smul_eq_mul, mul_inv_cancel_left₀ hB_pos.ne']
  have hball_nn : 0 ≤ ⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _)
  rw [hsub_avg, abs_mul, abs_of_pos (inv_pos.mpr R.volume_pos)]
  calc R.volume⁻¹ * |∫ y in R.toSet, (v y - v x)|
      ≤ R.volume⁻¹ * ∫ y in Metric.closedBall x r, ‖v y - v x‖ :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr R.volume_nonneg)
    _ = (R.volume⁻¹ * (volume (Metric.closedBall x r)).toReal) *
          (⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume) := by rw [havg_B, mul_assoc]
    _ ≤ (R.volume⁻¹ * ((2 * Real.sqrt n) ^ n * R.volume)) *
          (⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB_vol (inv_nonneg.mpr R.volume_nonneg)) hball_nn
    _ = (2 * Real.sqrt n) ^ n *
          (⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume) := by
        field_simp [R.volume_ne_zero]

private lemma ae_tendsto_dyadicSubcube_toReal_average (hn : 1 ≤ n) (Q₀ : AxisCube n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_meas : Measurable v)
    (hv_nn : ∀ x, 0 ≤ v x) {B : ℝ} (hB : ∀ x, v x ≤ B) :
    ∀ᵐ x ∂volume.restrict Q₀.toIco,
      Tendsto (fun d : ℕ ↦
        (cubeAverageENNReal (Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x))
          (fun y ↦ ENNReal.ofReal (v y))).toReal)
        atTop (𝓝 (v x)) := by
  have hv_loc : LocallyIntegrable v volume :=
    (memLp_top_of_bound hv_meas.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hv_nn x)]; exact hB x)).locallyIntegrable
      le_top
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  rw [ae_restrict_iff' Q₀.measurableSet_toIco]
  filter_upwards [VitaliFamily.ae_tendsto_average_norm_sub
    (Besicovitch.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n)))) hv_loc]
    with x hx hxQ₀
  have hball : Tendsto
      (fun r ↦ ⨍ y in Metric.closedBall x r, ‖v y - v x‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hside : Tendsto (fun d : ℕ ↦ Q₀.sideLength / (2 : ℝ) ^ d) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun d : ℕ ↦ ((1 / 2 : ℝ)) ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [show (fun d : ℕ ↦ Q₀.sideLength / (2 : ℝ) ^ d) =
        fun d : ℕ ↦ Q₀.sideLength * ((1 / 2 : ℝ)) ^ d from
      funext fun _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]]
    simpa using hhalf.const_mul Q₀.sideLength
  have hr_lim : Tendsto
      (fun d : ℕ ↦ Real.sqrt n * (Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x)).sideLength)
      atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa [AxisCube.dyadicSubcube_sideLength] using hside.const_mul (Real.sqrt n),
      Eventually.of_forall fun d ↦ mul_pos hsqrt_pos (Q₀.dyadicSubcube d _).sideLength_pos⟩
  have hcomp : Tendsto
      (fun d : ℕ ↦ (2 * Real.sqrt n) ^ n *
        (⨍ y in Metric.closedBall x
          (Real.sqrt n * (Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x)).sideLength),
          ‖v y - v x‖ ∂volume))
      atTop (𝓝 0) := by
    simpa using (hball.comp hr_lim).const_mul ((2 * Real.sqrt n) ^ n)
  have havg_eq : ∀ d : ℕ,
      (cubeAverageENNReal (Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x))
        (fun y ↦ ENNReal.ofReal (v y))).toReal =
      ⨍ y in (Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x)).toSet, v y ∂volume := fun d ↦ by
    set R := Q₀.dyadicSubcube d (Q₀.dyadicIdxAt d x)
    have hvR : IntegrableOn v R.toSet volume := hv_loc.integrableOn_isCompact R.isCompact_toSet
    rw [cubeAverageENNReal_def, ← ofReal_integral_eq_lintegral_ofReal hvR
      (ae_of_all _ hv_nn), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal R.volume_nonneg,
      ENNReal.toReal_ofReal (setIntegral_nonneg R.measurableSet_toSet fun y _ ↦ hv_nn y),
      setAverage_eq, measureReal_def, R.measureReal_toSet, smul_eq_mul]
  simp_rw [havg_eq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun d ↦ by
      rw [Real.norm_eq_abs]
      exact cubeAverage_abs_sub_le_ballAverage hn hv_loc _
        ((Q₀.dyadicSubcube d _).toIco_subset_toSet (Q₀.mem_dyadicSubcube_dyadicIdxAt d hxQ₀)))
    hcomp

private lemma dyadic_a1_superlevel_lintegral_le (hn : 1 ≤ n) (Q₀ : AxisCube n)
    {K : ℝ} (hK : 1 ≤ K) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_meas : Measurable v) (hv_nn : ∀ x, 0 ≤ v x) {B : ℝ} (hB : ∀ x, v x ≤ B)
    (hv_A1 : ∀ (R : AxisCube n), ∀ y ∈ R.toSet,
      cubeAverageENNReal R (fun z ↦ ENNReal.ofReal (v z)) ≤ ENNReal.ofReal (K * v y))
    {t : ℝ} (ht0 : 0 < t)
    (ht_avg : (cubeAverageENNReal Q₀ (fun z ↦ ENNReal.ofReal (v z))).toReal ≤ t) :
    ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, ENNReal.ofReal (v x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * t) * volume {y ∈ Q₀.toIco | t / K < v y} := by
  classical
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (v z)
  let avg (d : ℕ) (idx : Fin n → Fin (2 ^ d)) : ℝ :=
    (cubeAverageENNReal (Q₀.dyadicSubcube d idx) w).toReal
  have havg_fin : ∀ d idx, cubeAverageENNReal (Q₀.dyadicSubcube d idx) w ≠ ⊤ := fun d idx ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hardyLittlewoodMaximalENNReal_le_const (c := ENNReal.ofReal B)
        (fun z ↦ ENNReal.ofReal_le_ofReal (hB z)) (Q₀.dyadicSubcube d idx).center |>.trans'
        (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal _
          (Q₀.dyadicSubcube d idx).center_mem_toSet))
  let IsStop (d : ℕ) (idx : Fin n → Fin (2 ^ d)) : Prop :=
    t < avg d idx ∧ ∀ d' (h : d' < d), avg d' (AxisCube.dyadicAncestorIdx h.le idx) ≤ t
  let Stop := {p : Σ d : ℕ, Fin n → Fin (2 ^ d) // IsStop p.1 p.2}
  let cell (p : Stop) : Set (EuclideanSpace ℝ (Fin n)) :=
    (Q₀.dyadicSubcube p.1.1 p.1.2).toIco
  have hcell_meas : ∀ p : Stop, MeasurableSet (cell p) :=
    fun p ↦ (Q₀.dyadicSubcube p.1.1 p.1.2).measurableSet_toIco
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    rintro ⟨⟨d₁, idx₁⟩, hp_stop⟩ ⟨⟨d₂, idx₂⟩, hq_stop⟩ hpq
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    rcases le_or_gt d₁ d₂ with hle | hgt
    · obtain ⟨hidx, _⟩ := Q₀.dyadicSubcube_toIco_subset_of_nonempty_inter hle
        (Set.inter_comm _ _ ▸ Set.nonempty_iff_ne_empty.mpr hne)
      rcases hle.eq_or_lt with hd_eq | hd_lt
      · subst hd_eq
        have hid : AxisCube.dyadicAncestorIdx le_rfl idx₂ = idx₂ := by
          ext i; simp [AxisCube.dyadicAncestorIdx]
        rw [hid] at hidx
        exact hpq (Subtype.ext (Sigma.ext rfl (heq_of_eq hidx)))
      · linarith [hp_stop.1, hidx ▸ hq_stop.2 d₁ hd_lt]
    · obtain ⟨hidx, _⟩ := Q₀.dyadicSubcube_toIco_subset_of_nonempty_inter hgt.le
        (Set.nonempty_iff_ne_empty.mpr hne)
      linarith [hq_stop.1, hidx ▸ hp_stop.2 d₂ hgt]
  have hparent : ∀ p : Stop,
      ∫⁻ y in cell p, w y ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t) * volume (cell p) := by
    rintro ⟨⟨d, idx⟩, hgt, hanc⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      have h0 : avg 0 idx = (cubeAverageENNReal Q₀ w).toReal := by
        simp [avg, AxisCube.dyadicSubcube_zero]
      linarith
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    let pidx := AxisCube.dyadicAncestorIdx d'.le_succ idx
    have hp_le : avg d' pidx ≤ t := hanc d' (Nat.lt_succ_self d')
    have hp_int : ∫⁻ y in (Q₀.dyadicSubcube d' pidx).toIco, w y ≤
        ENNReal.ofReal t * volume (Q₀.dyadicSubcube d' pidx).toIco := by
      rw [(Q₀.dyadicSubcube d' pidx).setLIntegral_toIco,
        (Q₀.dyadicSubcube d' pidx).measure_toIco, mul_comm]
      have h1 : cubeAverageENNReal (Q₀.dyadicSubcube d' pidx) w ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal (havg_fin d' pidx)]
        exact ENNReal.ofReal_le_ofReal hp_le
      have h2 := mul_le_mul_right h1 (ENNReal.ofReal (Q₀.dyadicSubcube d' pidx).volume)
      rwa [cubeAverageENNReal_def, ← mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (Q₀.dyadicSubcube d' pidx).volume_pos).ne'
        ENNReal.ofReal_ne_top, one_mul] at h2
    have hvol_eq : volume (Q₀.dyadicSubcube d' pidx).toIco =
        ENNReal.ofReal ((2 : ℝ) ^ n) * volume (Q₀.dyadicSubcube (d' + 1) idx).toIco := by
      rw [(Q₀.dyadicSubcube d' pidx).measure_toIco,
        (Q₀.dyadicSubcube (d' + 1) idx).measure_toIco,
        AxisCube.dyadicSubcube_volume, AxisCube.dyadicSubcube_volume,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_succ]; field_simp
    calc ∫⁻ y in (Q₀.dyadicSubcube (d' + 1) idx).toIco, w y
        ≤ ∫⁻ y in (Q₀.dyadicSubcube d' pidx).toIco, w y :=
          lintegral_mono' (Measure.restrict_mono
            (Q₀.dyadicSubcube_toIco_subset_ancestor d'.le_succ idx) le_rfl) le_rfl
      _ ≤ ENNReal.ofReal t * volume (Q₀.dyadicSubcube d' pidx).toIco := hp_int
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * t) *
            volume (Q₀.dyadicSubcube (d' + 1) idx).toIco := by
          rw [hvol_eq, ← mul_assoc, ← ENNReal.ofReal_mul ht0.le, mul_comm t]
  have hsub_A1 : (⋃ p : Stop, cell p) ⊆ {y ∈ Q₀.toIco | t / K < v y} := by
    intro y hy
    obtain ⟨p, hyp⟩ := mem_iUnion.mp hy
    refine ⟨Q₀.dyadicSubcube_toIco_subset p.1.1 p.1.2 hyp, ?_⟩
    have hA1 := hv_A1 (Q₀.dyadicSubcube p.1.1 p.1.2) y
      ((Q₀.dyadicSubcube p.1.1 p.1.2).toIco_subset_toSet hyp)
    have hlt : ENNReal.ofReal t < ENNReal.ofReal (K * v y) := by
      refine lt_of_lt_of_le ?_ hA1
      rw [← ENNReal.ofReal_toReal (havg_fin p.1.1 p.1.2)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr p.2.1
    have hKv : t < K * v y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hlt
    rwa [div_lt_iff₀ hK0, mul_comm]
  have hae_cov : ∀ᵐ x ∂volume,
      x ∈ {x ∈ Q₀.toIco | t < v x} → x ∈ ⋃ p : Stop, cell p := by
    have hdiff := ae_tendsto_dyadicSubcube_toReal_average hn Q₀ hv_meas hv_nn hB
    rw [ae_restrict_iff' Q₀.measurableSet_toIco] at hdiff
    filter_upwards [hdiff] with x hx ⟨hxQ₀, htv⟩
    have hex : ∃ d : ℕ, t < avg d (Q₀.dyadicIdxAt d x) :=
      ((hx hxQ₀).eventually (Ioi_mem_nhds htv)).exists
    let d₀ : ℕ := Nat.find hex
    have hd₀_spec : t < avg d₀ (Q₀.dyadicIdxAt d₀ x) := Nat.find_spec hex
    have hd₀_min : ∀ d' (h : d' < d₀),
        avg d' (AxisCube.dyadicAncestorIdx h.le (Q₀.dyadicIdxAt d₀ x)) ≤ t := fun d' h ↦ by
      rw [Q₀.dyadicAncestorIdx_dyadicIdxAt h.le hxQ₀]
      exact not_lt.mp (Nat.find_min hex h)
    exact mem_iUnion.mpr ⟨⟨⟨d₀, Q₀.dyadicIdxAt d₀ x⟩, hd₀_spec, hd₀_min⟩,
      Q₀.mem_dyadicSubcube_dyadicIdxAt d₀ hxQ₀⟩
  have hmeas_S : MeasurableSet {x ∈ Q₀.toIco | t < v x} :=
    Q₀.measurableSet_toIco.inter (measurableSet_lt measurable_const hv_meas)
  have hmeas_U : MeasurableSet (⋃ p : Stop, cell p) := MeasurableSet.iUnion hcell_meas
  calc ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, w x
      = ∫⁻ x, ({x ∈ Q₀.toIco | t < v x}.indicator w) x :=
        (lintegral_indicator hmeas_S w).symm
    _ ≤ ∫⁻ x, ((⋃ p : Stop, cell p).indicator w) x := by
        refine lintegral_mono_ae (hae_cov.mono fun x hx ↦ ?_)
        by_cases hmem : x ∈ {x ∈ Q₀.toIco | t < v x}
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hx hmem)]
        · rw [Set.indicator_of_notMem hmem]; positivity
    _ = ∑' p : Stop, ∫⁻ x in cell p, w x := by
        rw [lintegral_indicator hmeas_U w, lintegral_iUnion hcell_meas hdisj]
    _ ≤ ∑' p : Stop, ENNReal.ofReal ((2 : ℝ) ^ n * t) * volume (cell p) :=
        tsum_le_tsum hparent
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * t) * volume (⋃ p : Stop, cell p) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hcell_meas]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t) * volume {y ∈ Q₀.toIco | t / K < v y} :=
        mul_le_mul_right (measure_mono hsub_A1) _

private lemma lintegral_Ioi_rpow_indicator_sub {ε a r : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    ∫⁻ t in Ioi a,
      {t : ℝ | t < r}.indicator (fun t ↦ ENNReal.ofReal (ε * t ^ (ε - 1))) t =
      ENNReal.ofReal (if a < r then r ^ ε - a ^ ε else 0) := by
  have hm : MeasurableSet {t : ℝ | t < r} := measurableSet_Iio
  rw [lintegral_indicator hm, Measure.restrict_restrict hm]
  split_ifs with har
  · have hset : {t : ℝ | t < r} ∩ Ioi a = Ioo a r := by
      ext t; simp [and_comm]
    have h0b : ∀ b : ℝ, 0 ≤ b →
        intervalIntegral (fun t : ℝ ↦ ε * t ^ (ε - 1)) 0 b volume = b ^ ε := fun b _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hε.ne', sub_zero, mul_div_cancel₀ _ hε.ne']
    have hint_0r : IntervalIntegrable (fun t : ℝ ↦ ε * t ^ (ε - 1)) volume 0 r :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ε
    have hint_0a : IntervalIntegrable (fun t : ℝ ↦ ε * t ^ (ε - 1)) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ε
    have hint_ar : IntervalIntegrable (fun t : ℝ ↦ ε * t ^ (ε - 1)) volume a r :=
      hint_0r.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hr]; exact ⟨ha, har.le⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ar
    rw [h0b a ha, h0b r hr] at hsplit
    rw [hset, setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le har.le).mp hint_ar)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mul_nonneg hε.le (Real.rpow_nonneg (ha.trans ht.1.le) _)),
      ← intervalIntegral.integral_of_le har.le]
    congr 1; linarith
  · have hemp : {t : ℝ | t < r} ∩ Ioi a = ∅ := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_empty_iff_false, iff_false]
      rintro ⟨htr, hta⟩; exact har (hta.trans htr)
    simp [hemp]

private lemma reverse_holder_bounded_a1 (hn : 1 ≤ n) (Q₀ : AxisCube n)
    {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (hε_small : (2 : ℝ) ^ n * ε * K ^ (1 + ε) ≤ 1 / 2)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_meas : Measurable v)
    (hv_nn : ∀ x, 0 ≤ v x) {B : ℝ} (hB : ∀ x, v x ≤ B)
    (hv_A1 : ∀ (R : AxisCube n), ∀ y ∈ R.toSet,
      cubeAverageENNReal R (fun z ↦ ENNReal.ofReal (v z)) ≤ ENNReal.ofReal (K * v y)) :
    cubeAverageENNReal Q₀ (fun z ↦ ENNReal.ofReal (v z) ^ (1 + ε)) ≤
      2 * cubeAverageENNReal Q₀ (fun z ↦ ENNReal.ofReal (v z)) ^ (1 + ε) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h1ε : 0 < 1 + ε := by linarith
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (v z)
  have hw_fin : cubeAverageENNReal Q₀ w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (cubeAverageENNReal_mono Q₀ fun y _ ↦ ENNReal.ofReal_le_ofReal (hB y)).trans_eq
        (cubeAverageENNReal_const Q₀ _)
  set lam : ℝ := (cubeAverageENNReal Q₀ w).toReal
  have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
  let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ε * t ^ (ε - 1))
  have hφ_meas : Measurable φ :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (ε - 1)))
  let G (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ≥0∞ :=
    w x * {t : ℝ | t < v x}.indicator φ t
  have hG_meas : Measurable (Function.uncurry G) := by
    have hind : Function.uncurry G = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        w p.1 * ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < v p.1}.indicator (fun p ↦ φ p.2) p) := by
      ext ⟨x, t⟩; dsimp [G]; by_cases h : t < v x <;> simp [h]
    rw [hind]
    exact (ENNReal.measurable_ofReal.comp (hv_meas.comp measurable_fst)).mul
      ((hφ_meas.comp measurable_snd).indicator
        (measurableSet_lt measurable_snd (hv_meas.comp measurable_fst)))
  have hlhs_swap :
      ∫⁻ x in Q₀.toIco, ENNReal.ofReal (if lam < v x then v x * (v x ^ ε - lam ^ ε) else 0) =
      ∫⁻ t in Ioi lam, φ t * ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, w x := by
    have hfib1 : ∀ x, ∫⁻ t in Ioi lam, G x t =
        ENNReal.ofReal (if lam < v x then v x * (v x ^ ε - lam ^ ε) else 0) := fun x ↦ by
      dsimp only [G]
      rw [lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_rpow_indicator_sub hε hlam0 (hv_nn x), ← ENNReal.ofReal_mul (hv_nn x)]
      congr 1; split_ifs <;> ring
    have hfib2 : ∀ t, ∫⁻ x in Q₀.toIco, G x t =
        φ t * ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, w x := fun t ↦ by
      have heq : ∀ x, G x t = {x | t < v x}.indicator (fun x ↦ φ t * w x) x := fun x ↦ by
        dsimp [G]; by_cases h : t < v x <;> simp [h, mul_comm]
      simp_rw [heq]
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | t < v x} :=
        measurableSet_lt measurable_const hv_meas
      rw [lintegral_indicator hm, Measure.restrict_restrict hm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hset : {x | t < v x} ∩ Q₀.toIco = {x ∈ Q₀.toIco | t < v x} := by ext x; exact and_comm
      rw [hset]
    rw [← lintegral_congr hfib1,
      lintegral_lintegral_swap (μ := volume.restrict Q₀.toIco) (ν := volume.restrict (Ioi lam))
        hG_meas.aemeasurable,
      lintegral_congr hfib2]
  let ψ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 + ε) * t ^ ((1 + ε) - 1))
  have hψ_meas : Measurable ψ :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const ((1 + ε) - 1)))
  let H (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ≥0∞ :=
    {t : ℝ | t < K * v y}.indicator ψ t
  have hH_meas : Measurable (Function.uncurry H) := by
    have hind : Function.uncurry H =
        {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < K * v p.1}.indicator (fun p ↦ ψ p.2) := by
      ext ⟨y, t⟩; dsimp [H]; by_cases h : t < K * v y <;> simp [h]
    rw [hind]
    exact (hψ_meas.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd (measurable_const.mul (hv_meas.comp measurable_fst)))
  have hrhs_layer :
      ∫⁻ t in Ioi (0 : ℝ), ψ t * volume {y ∈ Q₀.toIco | t < K * v y} =
      ENNReal.ofReal (K ^ (1 + ε)) * ∫⁻ y in Q₀.toIco, w y ^ (1 + ε) := by
    have hfib_t : ∀ t, ∫⁻ y in Q₀.toIco, H y t = ψ t * volume {y ∈ Q₀.toIco | t < K * v y} :=
      fun t ↦ by
        have heq : ∀ y, H y t = {y | t < K * v y}.indicator (fun _ ↦ ψ t) y := fun y ↦ by
          dsimp [H]; by_cases h : t < K * v y <;> simp [h]
        simp_rw [heq]
        have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | t < K * v y} :=
          measurableSet_lt measurable_const (measurable_const.mul hv_meas)
        rw [lintegral_indicator hm, Measure.restrict_restrict hm, setLIntegral_const]
        congr 2; ext y; exact and_comm
    have hfib_y : ∀ y, ∫⁻ t in Ioi (0 : ℝ), H y t =
        ENNReal.ofReal (K ^ (1 + ε)) * w y ^ (1 + ε) := fun y ↦ by
      dsimp only [H, ψ]
      rw [lintegral_Ioi_rpow_indicator_sub h1ε le_rfl (mul_nonneg hK0.le (hv_nn y))]
      by_cases hvy : 0 < v y
      · have hpos : 0 < K * v y := mul_pos hK0 hvy
        simp only [hpos, ↓reduceIte]
        rw [Real.zero_rpow h1ε.ne', sub_zero,
          Real.mul_rpow hK0.le (hv_nn y), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (hv_nn y) h1ε.le]
      · have hv0 : v y = 0 := le_antisymm (not_lt.mp hvy) (hv_nn y)
        simp [w, hv0, ENNReal.zero_rpow_of_pos h1ε]
    rw [← lintegral_congr hfib_t,
      ← lintegral_lintegral_swap (μ := volume.restrict Q₀.toIco) (ν := volume.restrict (Ioi 0))
        hH_meas.aemeasurable,
      lintegral_congr hfib_y, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have htail_int :
      ∫⁻ t in Ioi lam, φ t * ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, w x ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ y in Q₀.toIco, w y ^ (1 + ε) := by
    calc ∫⁻ t in Ioi lam, φ t * ∫⁻ x in {x ∈ Q₀.toIco | t < v x}, w x
        ≤ ∫⁻ t in Ioi lam, ENNReal.ofReal ((2 : ℝ) ^ n * ε / (1 + ε)) *
            (ψ t * volume {y ∈ Q₀.toIco | t < K * v y}) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          have ht_lam : lam < t := ht
          have ht0 : 0 < t := hlam0.trans_lt ht_lam
          have hsup := dyadic_a1_superlevel_lintegral_le hn Q₀ hK hv_meas hv_nn hB hv_A1 ht0
            ht_lam.le
          have hset_eq : {y ∈ Q₀.toIco | t / K < v y} = {y ∈ Q₀.toIco | t < K * v y} := by
            ext y; simp [div_lt_iff₀ hK0, mul_comm]
          rw [hset_eq] at hsup
          refine (mul_le_mul_right hsup (φ t)).trans_eq ?_
          dsimp only [φ, ψ]
          rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hε.le (Real.rpow_nonneg ht0.le _)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [add_sub_cancel_left]
          have hpow : t ^ (ε - 1) * t = t ^ ε := by
            rw [← Real.rpow_add_one ht0.ne' (ε - 1), sub_add_cancel]
          calc ε * t ^ (ε - 1) * ((2 : ℝ) ^ n * t)
              = (2 : ℝ) ^ n * ε * (t ^ (ε - 1) * t) := by ring
            _ = (2 : ℝ) ^ n * ε / (1 + ε) * ((1 + ε) * t ^ ε) := by
                rw [hpow]; field_simp [h1ε.ne']
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 : ℝ) ^ n * ε / (1 + ε)) *
            (ψ t * volume {y ∈ Q₀.toIco | t < K * v y}) :=
          lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi hlam0) le_rfl) le_rfl
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * ε * K ^ (1 + ε) / (1 + ε)) *
            ∫⁻ y in Q₀.toIco, w y ^ (1 + ε) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrhs_layer, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ y in Q₀.toIco, w y ^ (1 + ε) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc (2 : ℝ) ^ n * ε * K ^ (1 + ε) / (1 + ε)
              ≤ (2 : ℝ) ^ n * ε * K ^ (1 + ε) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
            _ ≤ 1 / 2 := by linarith
  set I₁ : ℝ≥0∞ := ∫⁻ x in Q₀.toIco, w x
  set Ip : ℝ≥0∞ := ∫⁻ x in Q₀.toIco, w x ^ (1 + ε)
  have hB0 : 0 ≤ B := (hv_nn 0).trans (hB 0)
  have hIp_fin : Ip ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Q₀.measure_toIco_ne_top)
    ((setLIntegral_mono' Q₀.measurableSet_toIco fun x _ ↦
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hB x)) h1ε.le).trans_eq
      (by rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg hB0 h1ε.le]))
  have hI₁_fin : I₁ ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Q₀.measure_toIco_ne_top)
    ((setLIntegral_mono' Q₀.measurableSet_toIco fun x _ ↦
        ENNReal.ofReal_le_ofReal (hB x)).trans_eq (setLIntegral_const _ _))
  have hpt_decomp : ∀ x, w x ^ (1 + ε) ≤ ENNReal.ofReal (lam ^ ε) * w x +
      ENNReal.ofReal (if lam < v x then v x * (v x ^ ε - lam ^ ε) else 0) := fun x ↦ by
    dsimp only [w]
    rw [ENNReal.ofReal_rpow_of_nonneg (hv_nn x) h1ε.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam0 _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hlam0 _) (hv_nn x))
        (by split_ifs with h
            · exact mul_nonneg (hv_nn x) (sub_nonneg.mpr (Real.rpow_le_rpow hlam0 h.le hε.le))
            · exact le_rfl)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add' (hv_nn x) h1ε.ne', Real.rpow_one]
    split_ifs with h
    · linarith
    · have hle : v x ^ ε ≤ lam ^ ε := Real.rpow_le_rpow (hv_nn x) (not_lt.mp h) hε.le
      nlinarith [hv_nn x]
  have hIp_bound : Ip ≤ ENNReal.ofReal (lam ^ ε) * I₁ + ENNReal.ofReal (1 / 2) * Ip := by
    calc Ip ≤ ∫⁻ x in Q₀.toIco, (ENNReal.ofReal (lam ^ ε) * w x +
            ENNReal.ofReal (if lam < v x then v x * (v x ^ ε - lam ^ ε) else 0)) :=
          lintegral_mono hpt_decomp
      _ = ENNReal.ofReal (lam ^ ε) * I₁ +
            ∫⁻ x in Q₀.toIco,
              ENNReal.ofReal (if lam < v x then v x * (v x ^ ε - lam ^ ε) else 0) := by
          have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (lam ^ ε) * w x) :=
            (ENNReal.measurable_ofReal.comp hv_meas).const_mul _
          rw [lintegral_add_left hw_meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (lam ^ ε) * I₁ + ENNReal.ofReal (1 / 2) * Ip :=
          add_le_add le_rfl (hlhs_swap.trans_le htail_int)
  have hIp_le_two : Ip ≤ 2 * (ENNReal.ofReal (lam ^ ε) * I₁) := by
    have hlamI_nt : ENNReal.ofReal (lam ^ ε) * I₁ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₁_fin
    have hrt : ENNReal.ofReal (lam ^ ε) * I₁ + ENNReal.ofReal (1 / 2) * Ip ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hlamI_nt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIp_fin⟩
    have htr := ENNReal.toReal_mono hrt hIp_bound
    rw [ENNReal.toReal_add hlamI_nt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIp_fin),
      ENNReal.toReal_mul (a := ENNReal.ofReal (1 / 2)),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htr
    rw [← ENNReal.ofReal_toReal hIp_fin, ← ENNReal.ofReal_toReal hlamI_nt,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [cubeAverageENNReal_def, ← Q₀.setLIntegral_toIco]
  have hI₁_avg : (ENNReal.ofReal Q₀.volume)⁻¹ * I₁ = cubeAverageENNReal Q₀ w := by
    rw [cubeAverageENNReal_def, ← Q₀.setLIntegral_toIco]
  have hlam_eq : ENNReal.ofReal (lam ^ ε) = cubeAverageENNReal Q₀ w ^ ε := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hlam0 hε.le, ENNReal.ofReal_toReal hw_fin]
  calc (ENNReal.ofReal Q₀.volume)⁻¹ * Ip
      ≤ (ENNReal.ofReal Q₀.volume)⁻¹ * (2 * (ENNReal.ofReal (lam ^ ε) * I₁)) :=
        mul_le_mul_right hIp_le_two _
    _ = 2 * (ENNReal.ofReal (lam ^ ε) * ((ENNReal.ofReal Q₀.volume)⁻¹ * I₁)) := by ac_rfl
    _ = 2 * cubeAverageENNReal Q₀ w ^ (1 + ε) := by
        rw [hlam_eq, hI₁_avg, mul_comm (cubeAverageENNReal Q₀ w ^ ε)]
        congr 1
        nth_rw 1 [← ENNReal.rpow_one (cubeAverageENNReal Q₀ w)]
        exact (ENNReal.rpow_add_of_nonneg 1 ε zero_le_one hε.le).symm

private lemma reverse_holder_ennreal_a1 (hn : 1 ≤ n) (Q₀ : AxisCube n)
    {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (hε_small : (2 : ℝ) ^ n * ε * K ^ (1 + ε) ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu_meas : Measurable u)
    (hu_A1 : ∀ (R : AxisCube n), ∀ y ∈ R.toSet,
      cubeAverageENNReal R u ≤ ENNReal.ofReal K * u y) :
    cubeAverageENNReal Q₀ (fun z ↦ u z ^ (1 + ε)) ≤
      2 * cubeAverageENNReal Q₀ u ^ (1 + ε) := by
  have h1ε : 0 < 1 + ε := by linarith
  let v (M : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ := (min (u z) (M : ℝ≥0∞)).toReal
  have hofReal_v : ∀ (M : ℕ) z, ENNReal.ofReal (v M z) = min (u z) (M : ℝ≥0∞) := fun M z ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
  have hv_step : ∀ M : ℕ,
      cubeAverageENNReal Q₀ (fun z ↦ min (u z) (M : ℝ≥0∞) ^ (1 + ε)) ≤
        2 * cubeAverageENNReal Q₀ u ^ (1 + ε) := fun M ↦ by
    have hv_meas : Measurable (v M) := (hu_meas.min measurable_const).ennreal_toReal
    have hv_nn : ∀ z, 0 ≤ v M z := fun _ ↦ ENNReal.toReal_nonneg
    have hv_bdd : ∀ z, v M z ≤ (M : ℝ) := fun z ↦ by
      have hle : min (u z) (M : ℝ≥0∞) ≤ ENNReal.ofReal (M : ℝ) := by simp
      simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg M)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hv_A1 : ∀ (R : AxisCube n), ∀ y ∈ R.toSet,
        cubeAverageENNReal R (fun z ↦ ENNReal.ofReal (v M z)) ≤
          ENNReal.ofReal (K * v M y) := fun R y hy ↦ by
      simp_rw [hofReal_v]
      have h1 : cubeAverageENNReal R (fun z ↦ min (u z) (M : ℝ≥0∞)) ≤ ENNReal.ofReal K * u y :=
        (cubeAverageENNReal_mono R fun z _ ↦ min_le_left _ _).trans (hu_A1 R y hy)
      have h2 : cubeAverageENNReal R (fun z ↦ min (u z) (M : ℝ≥0∞)) ≤
          ENNReal.ofReal K * (M : ℝ≥0∞) := by
        calc cubeAverageENNReal R (fun z ↦ min (u z) (M : ℝ≥0∞))
            ≤ cubeAverageENNReal R (fun _ ↦ (M : ℝ≥0∞)) :=
              cubeAverageENNReal_mono R fun _ _ ↦ min_le_right _ _
          _ = 1 * (M : ℝ≥0∞) := by rw [cubeAverageENNReal_const, one_mul]
          _ ≤ ENNReal.ofReal K * (M : ℝ≥0∞) :=
              mul_le_mul_left (ENNReal.one_le_ofReal.mpr hK) _
      calc cubeAverageENNReal R (fun z ↦ min (u z) (M : ℝ≥0∞))
          ≤ min (ENNReal.ofReal K * u y) (ENNReal.ofReal K * (M : ℝ≥0∞)) := le_min h1 h2
        _ = ENNReal.ofReal K * min (u y) (M : ℝ≥0∞) := by
            rcases le_total (u y) (M : ℝ≥0∞) with huy | huy
            · rw [min_eq_left huy, min_eq_left (mul_le_mul_right huy _)]
            · rw [min_eq_right huy, min_eq_right (mul_le_mul_right huy _)]
        _ = ENNReal.ofReal (K * v M y) := by
            rw [← hofReal_v, ← ENNReal.ofReal_mul (zero_le_one.trans hK)]
    have hrh := reverse_holder_bounded_a1 hn Q₀ hK hε hε_small hv_meas hv_nn hv_bdd hv_A1
    simp_rw [hofReal_v] at hrh
    exact hrh.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
      (cubeAverageENNReal_mono Q₀ fun _ _ ↦ min_le_left _ _) h1ε.le) _)
  have hiSup_u : ∀ z, (⨆ M : ℕ, min (u z) (M : ℝ≥0∞) ^ (1 + ε)) = u z ^ (1 + ε) := fun z ↦ by
    have hmin_sup : (⨆ M : ℕ, min (u z) (M : ℝ≥0∞)) = u z := by
      refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
      by_cases huz : u z = ⊤
      · rw [huz]; simp [ENNReal.iSup_natCast]
      · let M₀ : ℕ := Nat.ceil (u z).toReal
        have hle : u z ≤ (M₀ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal huz, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
        exact (min_eq_left hle).symm.trans_le (le_iSup (fun M : ℕ ↦ min (u z) (M : ℝ≥0∞)) M₀)
    have hlim : Tendsto (fun M : ℕ ↦ min (u z) (M : ℝ≥0∞)) atTop (𝓝 (u z)) := by
      have h := tendsto_atTop_iSup fun j k hjk ↦ min_le_min_left (u z) (Nat.cast_le.mpr hjk)
      rwa [hmin_sup] at h
    exact iSup_eq_of_tendsto
      (fun j k hjk ↦ ENNReal.rpow_le_rpow (min_le_min_left (u z) (Nat.cast_le.mpr hjk)) h1ε.le)
      (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hlim)
  rw [cubeAverageENNReal_def]
  simp_rw [← hiSup_u]
  rw [lintegral_iSup
    (fun M ↦ (hu_meas.min measurable_const).pow_const (1 + ε))
    (fun j k hjk z ↦ ENNReal.rpow_le_rpow (min_le_min_left (u z) (Nat.cast_le.mpr hjk)) h1ε.le),
    ENNReal.mul_iSup]
  exact iSup_le fun M ↦ by rw [← cubeAverageENNReal_def]; exact hv_step M

/-- Diening's left-openness theorem via Rubio de Francia $A_1$ majorization and dyadic reverse
Hölder self-improvement: if $p \in \mathscr{B}(\mathbb{R}^n)$, then there exists
$p_0 \in (1, p_-)$ such that $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem exists_div_memClassB_of_memClassB {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemClassB p) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hp₀_1 : 1 < (1 + expInfUniv p) / 2 := by linarith [hp.memP.2.1]
    have hp₀_lt : (1 + expInfUniv p) / 2 < expInfUniv p := by linarith [hp.memP.2.1]
    exact ⟨(1 + expInfUniv p) / 2, hp₀_1, hp₀_lt,
      memClassB_zero_dim (hp.memP.div_const (zero_lt_one.trans hp₀_1) hp₀_lt)⟩
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  obtain ⟨hpP, C₀, hC₀, hbd₀⟩ := memClassB_iff.mp hp
  set A : ℝ := max 1 C₀
  have hA1 : 1 ≤ A := le_max_left 1 C₀
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hM : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, varLpNormENNReal p Set.univ g < ⊤ →
      varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal A * varLpNormENNReal p Set.univ g := fun g hg ↦
    (hbd₀ g hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C₀)) _)
  set K : ℝ := 2 * A
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set ε : ℝ := min ((expInfUniv p - 1) / 2) (min 1 (1 / (2 * (2 : ℝ) ^ n * K ^ 2)))
  have hε0 : 0 < ε := by
    refine lt_min (half_pos (sub_pos.mpr hpP.2.1)) (lt_min zero_lt_one ?_)
    positivity
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_small : (2 : ℝ) ^ n * ε * K ^ (1 + ε) ≤ 1 / 2 := by
    have hε_bound : ε ≤ 1 / (2 * (2 : ℝ) ^ n * K ^ 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hKpow : K ^ (1 + ε) ≤ K ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    rw [Real.rpow_two] at hKpow
    calc (2 : ℝ) ^ n * ε * K ^ (1 + ε)
        = (2 : ℝ) ^ n * (ε * K ^ (1 + ε)) := by ring
      _ ≤ (2 : ℝ) ^ n * ((1 / (2 * (2 : ℝ) ^ n * K ^ 2)) * K ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hε_bound hKpow (by positivity) (by positivity)) (by positivity)
      _ = 1 / 2 := by field_simp [hK0.ne']
  set p₀ : ℝ := 1 + ε
  have hp₀1 : 1 < p₀ := by dsimp [p₀]; linarith
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀1
  have hp₀_lt : p₀ < expInfUniv p := by
    have hle : ε ≤ (expInfUniv p - 1) / 2 := min_le_left _ _
    dsimp [p₀]; linarith [hpP.2.1]
  have hp_div : MemP (fun x ↦ p x / p₀) := hpP.div_const hp₀0 hp₀_lt
  refine ⟨p₀, hp₀1, hp₀_lt, memClassB_iff.mpr ⟨hp_div, 2 * (2 * K) ^ p₀, by positivity, ?_⟩⟩
  intro F hF_fin
  obtain ⟨H, hH_meas, hHF, hMH⟩ := exists_measurable_le_maximal_eq F
  have hH_norm : varLpNormENNReal (fun x ↦ p x / p₀) Set.univ H ≤
      varLpNormENNReal (fun x ↦ p x / p₀) Set.univ F :=
    varLpNormENNReal_mono (fun x ↦ (hp_div.memP1.memP0.pos x).le) hHF
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ H x ^ p₀⁻¹
  have hf_meas : Measurable f := hH_meas.pow_const p₀⁻¹
  have hf_pow_eq : varLpNormENNReal (fun x ↦ p x / p₀) Set.univ H =
      varLpNormENNReal p Set.univ f ^ p₀ := by
    have hfH : H = fun x ↦ f x ^ p₀ := funext fun x ↦ by
      dsimp [f]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀0.ne', ENNReal.rpow_one]
    have hp_mul : (fun x ↦ p₀ * (p x / p₀)) = p := funext fun x ↦ mul_div_cancel₀ _ hp₀0.ne'
    conv_lhs => rw [hfH]
    simpa [hp_mul] using
      varLpNormENNReal_rpow (q := fun x ↦ p x / p₀) (Ω := Set.univ) (g := f) hp₀0
  have hf_fin : varLpNormENNReal p Set.univ f < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hH_top : varLpNormENNReal (fun x ↦ p x / p₀) Set.univ H = ⊤ := by
      rw [hf_pow_eq, htop, ENNReal.top_rpow_of_pos hp₀0]
    exact (hH_norm.trans_lt hF_fin).ne hH_top
  let u := rubioMajorant A f
  have hu_meas : Measurable u := measurable_rubioMajorant A hf_meas
  have hu_A1 : ∀ (R : AxisCube n), ∀ y ∈ R.toSet,
      cubeAverageENNReal R u ≤ ENNReal.ofReal K * u y :=
    fun R y hy ↦ cubeAverageENNReal_rubioMajorant_le hA0 hf_meas R hy
  have hpt : ∀ x, hardyLittlewoodMaximalENNReal F x ≤
      ENNReal.ofReal (2 * K ^ p₀) * u x ^ p₀ := fun x ↦ by
    rw [← hMH, hardyLittlewoodMaximalENNReal_def]
    refine iSup₂_le fun Q₀ hxQ₀ ↦ ?_
    have hHf : ∀ z, H z ≤ u z ^ p₀ := fun z ↦ by
      calc H z = f z ^ p₀ := by
            dsimp [f]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀0.ne', ENNReal.rpow_one]
        _ ≤ u z ^ p₀ := ENNReal.rpow_le_rpow (le_rubioMajorant A f z) hp₀0.le
    calc cubeAverageENNReal Q₀ H
        ≤ cubeAverageENNReal Q₀ (fun z ↦ u z ^ p₀) :=
          cubeAverageENNReal_mono Q₀ fun z _ ↦ hHf z
      _ ≤ 2 * cubeAverageENNReal Q₀ u ^ p₀ :=
          reverse_holder_ennreal_a1 hn Q₀ hK1 hε0 hε_small hu_meas hu_A1
      _ ≤ 2 * (ENNReal.ofReal K * u x) ^ p₀ :=
          mul_le_mul_right (ENNReal.rpow_le_rpow (hu_A1 Q₀ x hxQ₀) hp₀0.le) 2
      _ = ENNReal.ofReal (2 * K ^ p₀) * u x ^ p₀ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀0.le, ← mul_assoc,
            ENNReal.ofReal_rpow_of_nonneg hK0.le hp₀0.le,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hu_pow_eq : varLpNormENNReal (fun x ↦ p x / p₀) Set.univ (fun x ↦ u x ^ p₀) =
      varLpNormENNReal p Set.univ u ^ p₀ := by
    have hp_mul : (fun x ↦ p₀ * (p x / p₀)) = p := funext fun x ↦ mul_div_cancel₀ _ hp₀0.ne'
    simpa [hp_mul] using
      varLpNormENNReal_rpow (q := fun x ↦ p x / p₀) (Ω := Set.univ) (g := u) hp₀0
  calc varLpNormENNReal (fun x ↦ p x / p₀) Set.univ (hardyLittlewoodMaximalENNReal F)
      ≤ varLpNormENNReal (fun x ↦ p x / p₀) Set.univ
          (fun x ↦ ENNReal.ofReal (2 * K ^ p₀) * u x ^ p₀) :=
        varLpNormENNReal_mono (fun x ↦ (hp_div.memP1.memP0.pos x).le) hpt
    _ = ENNReal.ofReal (2 * K ^ p₀) * varLpNormENNReal p Set.univ u ^ p₀ := by
        rw [varLpNormENNReal_const_mul hp_div.memP1.memP0.pos ENNReal.ofReal_ne_top, hu_pow_eq]
    _ ≤ ENNReal.ofReal (2 * K ^ p₀) * (2 * varLpNormENNReal p Set.univ f) ^ p₀ :=
        mul_le_mul_right (ENNReal.rpow_le_rpow
          (varLpNormENNReal_rubioMajorant_le hpP hA0 hM hf_meas hf_fin) hp₀0.le) _
    _ = ENNReal.ofReal (2 * (2 * K) ^ p₀) *
          varLpNormENNReal (fun x ↦ p x / p₀) Set.univ H := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀0.le, ← mul_assoc, ← hf_pow_eq]
        congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg zero_le_two hp₀0.le,
          ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hK0.le]
        ring_nf
    _ ≤ ENNReal.ofReal (2 * (2 * K) ^ p₀) *
          varLpNormENNReal (fun x ↦ p x / p₀) Set.univ F :=
        mul_le_mul_right hH_norm _

end ReverseHolderAndLeftOpen

end MeasureTheory.VariableLebesgue
