module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lattice Point Counting and Shell Asymptotics in $\ell^r$ Balls

Develops finite-dimensional $\ell^r$ quasi-norms on $\mathbb{R}^d$ (`Fin d → ℝ`) for
$r \in [0, \infty]$, exact Lebesgue volumes of $\ell^r$ unit balls for $r \in \{1, 2, \infty\}$,
unit-cube tiling bounds for integer lattice point counts in dilated $\ell^r$ balls, sharp
$s^{d-1}$ shell growth asymptotics, and asymptotic inversion bounds for the radial lattice ball
index.

## Main declarations

- `lpQuasiNorm`, `lpQuasiUnitBall`, `lpQuasiBallVolume`, `lpCubeRadius`, `latticeLpBallCount`,
  `latticeLpShellCount`, `latticeBallIndex`.
- `lpQuasiNorm_nonneg`, `lpQuasiNorm_smul`, `lpQuasiNorm_add_le`, `lpQuasiNorm_add_le_of_lt_one`,
  `lpQuasiNorm_le_sup`, `sup_le_lpQuasiNorm`.
- `lpQuasiBallVolume_pos`, `lpQuasiBallVolume_lt_top`, `lpQuasiBallVolume_top`,
  `lpQuasiBallVolume_one`, `lpQuasiBallVolume_two`.
- `latticeLpBallCount_bounds`, `latticeLpShellCount_asymp`, `latticeBallIndex_bounds`,
  `latticeBallIndex_bounds_self`.
- `latticeBallCounting_witness_top`, `latticeBallCounting_witness_two`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Finite-Dimensional $\ell^r$ Quasi-Norms and Unit Balls -/

section LpQuasiNorm

/-- The $\ell^r$ quasi-norm on $\mathbb{R}^d$ (`Fin d → ℝ`) for $r \in [0, \infty]$, defined as
$\sup_{i} |x_i|$ for $r = \infty$, $(\sum_i |x_i|^r)^{1/r}$ for $0 < r < \infty$, and $0$ for
$r = 0$. -/
noncomputable def lpQuasiNorm {d : ℕ} (r : ℝ≥0∞) (x : Fin d → ℝ) : ℝ :=
  if r = 0 then 0
  else if r = ∞ then ⨆ i : Fin d, |x i|
  else (∑ i : Fin d, |x i| ^ r.toReal) ^ (1 / r.toReal)

/-- Definitional unfolding of `lpQuasiNorm`. -/
theorem lpQuasiNorm_def {d : ℕ} (r : ℝ≥0∞) (x : Fin d → ℝ) :
    lpQuasiNorm r x =
      if r = 0 then 0
      else if r = ∞ then ⨆ i : Fin d, |x i|
      else (∑ i : Fin d, |x i| ^ r.toReal) ^ (1 / r.toReal) := by
  unfold lpQuasiNorm; rfl

@[simp] theorem lpQuasiNorm_zero_exp {d : ℕ} (x : Fin d → ℝ) : lpQuasiNorm 0 x = 0 := by
  simp [lpQuasiNorm_def]

@[simp] theorem lpQuasiNorm_top {d : ℕ} (x : Fin d → ℝ) : lpQuasiNorm ∞ x = ⨆ i : Fin d, |x i| := by
  simp [lpQuasiNorm_def]

@[simp] theorem lpQuasiNorm_of_ne {d : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (x : Fin d → ℝ) : lpQuasiNorm r x = (∑ i : Fin d, |x i| ^ r.toReal) ^ (1 / r.toReal) := by
  simp [lpQuasiNorm_def, hr0, hrtop]

@[simp] theorem lpQuasiNorm_zero_dim {r : ℝ≥0∞} (x : Fin 0 → ℝ) : lpQuasiNorm r x = 0 := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · simp [hrtop]
    · have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [lpQuasiNorm_of_ne hr0 hrtop, Finset.univ_eq_empty, Finset.sum_empty,
        Real.zero_rpow (one_div_ne_zero hp.ne')]

@[simp] theorem lpQuasiNorm_zero_vec {d : ℕ} (r : ℝ≥0∞) : lpQuasiNorm r (0 : Fin d → ℝ) = 0 := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · simp [hrtop]
    · have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [lpQuasiNorm_of_ne hr0 hrtop]
      simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero,
        Real.zero_rpow (one_div_ne_zero hp.ne')]

@[simp] theorem lpQuasiNorm_neg {d : ℕ} (r : ℝ≥0∞) (x : Fin d → ℝ) :
    lpQuasiNorm r (-x) = lpQuasiNorm r x := by
  simp [lpQuasiNorm_def]

theorem lpQuasiNorm_one {d : ℕ} (x : Fin d → ℝ) : lpQuasiNorm 1 x = ∑ i : Fin d, |x i| := by
  rw [lpQuasiNorm_of_ne one_ne_zero ENNReal.one_ne_top]; simp

theorem lpQuasiNorm_two {d : ℕ} (x : Fin d → ℝ) :
    lpQuasiNorm 2 x = (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [lpQuasiNorm_of_ne (by norm_num) (by norm_num)]; simp

/-- Nonnegativity of `lpQuasiNorm`. -/
theorem lpQuasiNorm_nonneg {d : ℕ} (r : ℝ≥0∞) (x : Fin d → ℝ) : 0 ≤ lpQuasiNorm r x := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · rw [hrtop, lpQuasiNorm_top]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact le_trans (abs_nonneg (x ⟨0, hd⟩))
          (le_ciSup (Finite.bddAbove_range fun i : Fin d ↦ |x i|) (⟨0, hd⟩ : Fin d))
    · rw [lpQuasiNorm_of_ne hr0 hrtop]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Coordinatewise bound `|x i| ≤ lpQuasiNorm r x` for `0 < r`. -/
theorem abs_le_lpQuasiNorm {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ lpQuasiNorm r x := by
  have hr_ne : r ≠ 0 := hr0.ne'
  by_cases hrtop : r = ∞
  · rw [hrtop, lpQuasiNorm_top]; exact le_ciSup (Finite.bddAbove_range fun j : Fin d ↦ |x j|) i
  · rw [lpQuasiNorm_of_ne hr_ne hrtop]
    have hp : 0 < r.toReal := ENNReal.toReal_pos hr_ne hrtop
    have h1 : |x i| ^ r.toReal ≤ ∑ j : Fin d, |x j| ^ r.toReal :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    calc
      |x i| = (|x i| ^ r.toReal) ^ (1 / r.toReal) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (∑ j : Fin d, |x j| ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 (one_div_nonneg.mpr hp.le)

/-- Definiteness of `lpQuasiNorm` for `0 < r`. -/
theorem lpQuasiNorm_eq_zero_iff {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (x : Fin d → ℝ) :
    lpQuasiNorm r x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp (h ▸ abs_le_lpQuasiNorm hr0 x i), fun h ↦ by simp [h]⟩

/-- Absolute homogeneity of `lpQuasiNorm`. -/
theorem lpQuasiNorm_smul {d : ℕ} (r : ℝ≥0∞) (c : ℝ) (x : Fin d → ℝ) :
    lpQuasiNorm r (c • x) = |c| * lpQuasiNorm r x := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · rw [hrtop, lpQuasiNorm_top, lpQuasiNorm_top]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact (Real.mul_iSup_of_nonneg (abs_nonneg c) fun i : Fin d ↦ |x i|).symm
    · rw [lpQuasiNorm_of_ne hr0 hrtop, lpQuasiNorm_of_ne hr0 hrtop]
      have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      have hsum : ∑ i : Fin d, |(c • x) i| ^ r.toReal =
          |c| ^ r.toReal * ∑ i : Fin d, |x i| ^ r.toReal := by
        simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul,
          Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Minkowski triangle inequality for `lpQuasiNorm` when `1 ≤ r ≤ ∞`. -/
theorem lpQuasiNorm_add_le {d : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r) (x y : Fin d → ℝ) :
    lpQuasiNorm r (x + y) ≤ lpQuasiNorm r x + lpQuasiNorm r y := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases hrtop : r = ∞
  · rw [hrtop, lpQuasiNorm_top, lpQuasiNorm_top, lpQuasiNorm_top]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact ciSup_le fun i ↦ (abs_add_le (x i) (y i)).trans
        (add_le_add (le_ciSup (Finite.bddAbove_range fun j : Fin d ↦ |x j|) i)
          (le_ciSup (Finite.bddAbove_range fun j : Fin d ↦ |y j|) i))
  · rw [lpQuasiNorm_of_ne hr0 hrtop, lpQuasiNorm_of_ne hr0 hrtop, lpQuasiNorm_of_ne hr0 hrtop]
    exact Real.Lp_add_le (s := Finset.univ) x y
      ((ENNReal.toReal_mono hrtop hr).trans_eq' ENNReal.toReal_one.symm)

/-- Quasi-triangle inequality for `lpQuasiNorm` when `0 < r < 1`. -/
theorem lpQuasiNorm_add_le_of_lt_one {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1)
    (x y : Fin d → ℝ) :
    lpQuasiNorm r (x + y) ≤ (2 : ℝ) ^ (1 / r.toReal) * (lpQuasiNorm r x + lpQuasiNorm r y) := by
  have hr_ne : r ≠ 0 := hr0.ne'
  have hrtop : r ≠ ∞ := (hr1.trans ENNReal.one_lt_top).ne
  have hp0 : 0 < r.toReal := ENNReal.toReal_pos hr_ne hrtop
  have hp1 : r.toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hr1.le).trans_eq ENNReal.toReal_one
  set p := r.toReal
  have hsum : ∑ i : Fin d, |(x + y) i| ^ p ≤ ∑ i : Fin d, |x i| ^ p + ∑ i : Fin d, |y i| ^ p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (x i) (y i)) hp0.le).trans
        (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le hp1)
  have hpow : ∀ z : Fin d → ℝ, ∑ i : Fin d, |z i| ^ p = (lpQuasiNorm r z) ^ p := fun z ↦ by
    rw [lpQuasiNorm_of_ne hr_ne hrtop, ← Real.rpow_mul
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hA := lpQuasiNorm_nonneg r x
  have hB := lpQuasiNorm_nonneg r y
  have hAB : (lpQuasiNorm r x) ^ p + (lpQuasiNorm r y) ^ p ≤
      2 * (lpQuasiNorm r x + lpQuasiNorm r y) ^ p := by
    linarith [Real.rpow_le_rpow hA (le_add_of_nonneg_right hB) hp0.le,
      Real.rpow_le_rpow hB (le_add_of_nonneg_left hA) hp0.le]
  rw [lpQuasiNorm_of_ne hr_ne hrtop]
  calc
    (∑ i : Fin d, |(x + y) i| ^ p) ^ (1 / p)
        ≤ (2 * (lpQuasiNorm r x + lpQuasiNorm r y) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hsum.trans (hpow x ▸ hpow y ▸ hAB)) (one_div_nonneg.mpr hp0.le)
    _ = (2 : ℝ) ^ (1 / p) * (lpQuasiNorm r x + lpQuasiNorm r y) := by
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (add_nonneg hA hB) _),
        ← Real.rpow_mul (add_nonneg hA hB), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Comparison `lpQuasiNorm ∞ x ≤ lpQuasiNorm r x` for `0 < r`. -/
theorem sup_le_lpQuasiNorm {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (x : Fin d → ℝ) :
    lpQuasiNorm ∞ x ≤ lpQuasiNorm r x := by
  rw [lpQuasiNorm_top]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact ciSup_le fun i ↦ abs_le_lpQuasiNorm hr0 x i

/-- Comparison `lpQuasiNorm r x ≤ d ^ (1 / r.toReal) * lpQuasiNorm ∞ x` for `0 < r < ∞`. -/
theorem lpQuasiNorm_le_sup {d : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (x : Fin d → ℝ) :
    lpQuasiNorm r x ≤ (d : ℝ) ^ (1 / r.toReal) * lpQuasiNorm ∞ x := by
  rw [lpQuasiNorm_of_ne hr0 hrtop]
  have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hM := lpQuasiNorm_nonneg ∞ x
  have hsum : ∑ i : Fin d, |x i| ^ r.toReal ≤ (d : ℝ) * (lpQuasiNorm ∞ x) ^ r.toReal :=
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      (abs_le_lpQuasiNorm ENNReal.zero_lt_top x i) hp.le).trans_eq (by simp)
  calc
    (∑ i : Fin d, |x i| ^ r.toReal) ^ (1 / r.toReal)
        ≤ ((d : ℝ) * (lpQuasiNorm ∞ x) ^ r.toReal) ^ (1 / r.toReal) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum (one_div_nonneg.mpr hp.le)
    _ = (d : ℝ) ^ (1 / r.toReal) * lpQuasiNorm ∞ x := by
      rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hM _),
        ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The closed unit ball $\{x \in \mathbb{R}^d \mid \|x\|_r \le 1\}$ in the $\ell^r$ quasi-norm. -/
def lpQuasiUnitBall (d : ℕ) (r : ℝ≥0∞) : Set (Fin d → ℝ) :=
  {x | lpQuasiNorm r x ≤ 1}

/-- Definitional unfolding of `lpQuasiUnitBall`. -/
theorem lpQuasiUnitBall_def (d : ℕ) (r : ℝ≥0∞) :
    lpQuasiUnitBall d r = {x : Fin d → ℝ | lpQuasiNorm r x ≤ 1} := by
  unfold lpQuasiUnitBall; rfl

@[simp, grind =] theorem mem_lpQuasiUnitBall_iff {d : ℕ} {r : ℝ≥0∞} {x : Fin d → ℝ} :
    x ∈ lpQuasiUnitBall d r ↔ lpQuasiNorm r x ≤ 1 := by
  rw [lpQuasiUnitBall_def, Set.mem_ofPred_eq]

/-- The origin belongs to the closed $\ell^r$ unit ball. -/
theorem zero_mem_lpQuasiUnitBall (d : ℕ) (r : ℝ≥0∞) :
    (0 : Fin d → ℝ) ∈ lpQuasiUnitBall d r := by simp

/-- The $\ell^\infty$ unit ball coincides with the hypercube $[-1, 1]^d$. -/
theorem lpQuasiUnitBall_top_eq_Icc (d : ℕ) :
    lpQuasiUnitBall d ∞ = Set.Icc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
  ext x; rw [mem_lpQuasiUnitBall_iff, lpQuasiNorm_top, Set.mem_Icc]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    simp only [ciSup_le_iff (Finite.bddAbove_range fun i : Fin d ↦ |x i|), abs_le, Pi.le_def]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

theorem lpQuasiUnitBall_subset_top {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) :
    lpQuasiUnitBall d r ⊆ lpQuasiUnitBall d ∞ :=
  fun _ hx ↦ (sup_le_lpQuasiNorm hr0 _).trans hx

/-- Closedness of the $\ell^r$ unit ball for all $d \in \mathbb{N}$ and $r \in [0, \infty]$. -/
theorem isClosed_lpQuasiUnitBall (d : ℕ) (r : ℝ≥0∞) : IsClosed (lpQuasiUnitBall d r) := by
  rw [lpQuasiUnitBall_def]
  by_cases hr0 : r = 0
  · subst hr0; have h : {x : Fin d → ℝ | lpQuasiNorm 0 x ≤ 1} = Set.univ := by ext x; simp
    rw [h]; exact isClosed_univ
  · by_cases hrtop : r = ∞
    · rw [hrtop, ← lpQuasiUnitBall_def, lpQuasiUnitBall_top_eq_Icc]; exact isClosed_Icc
    · have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      have hcont : Continuous (fun x : Fin d → ℝ ↦ lpQuasiNorm r x) := by
        simp_rw [lpQuasiNorm_of_ne hr0 hrtop]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((continuous_abs.comp (continuous_apply a)).rpow_const fun _ ↦ Or.inr hp.le).add ih
      exact isClosed_le hcont continuous_const

theorem measurableSet_lpQuasiUnitBall (d : ℕ) (r : ℝ≥0∞) : MeasurableSet (lpQuasiUnitBall d r) :=
  (isClosed_lpQuasiUnitBall d r).measurableSet

end LpQuasiNorm

/-! ### 2. Lebesgue Volumes of $\ell^r$ Unit Balls -/

section LpBallVolume

/-- The $d$-dimensional Lebesgue volume of the $\ell^r$ unit ball. -/
noncomputable def lpQuasiBallVolume (d : ℕ) (r : ℝ≥0∞) : ℝ :=
  (volume (lpQuasiUnitBall d r)).toReal

/-- Definitional unfolding of `lpQuasiBallVolume`. -/
theorem lpQuasiBallVolume_def (d : ℕ) (r : ℝ≥0∞) :
    lpQuasiBallVolume d r = (volume (lpQuasiUnitBall d r)).toReal := by
  unfold lpQuasiBallVolume; rfl

/-- The $\ell^\infty$ unit ball $[-1, 1]^d$ has volume $2^d$. -/
@[simp] theorem lpQuasiBallVolume_top (d : ℕ) : lpQuasiBallVolume d ∞ = (2 : ℝ) ^ d := by
  rw [lpQuasiBallVolume_def, lpQuasiUnitBall_top_eq_Icc,
    Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num : (fun _ : Fin d ↦ (-1 : ℝ)) ≤ fun _ ↦ 1)]
  norm_num

/-- Finiteness of the $\ell^r$ unit ball volume for `0 < r`. -/
theorem lpQuasiBallVolume_lt_top {d : ℕ} {r : ℝ≥0∞} (_hd : 1 ≤ d) (hr0 : 0 < r) :
    volume (lpQuasiUnitBall d r) < ⊤ := by
  refine (measure_mono (lpQuasiUnitBall_subset_top hr0)).trans_lt ?_
  rw [lpQuasiUnitBall_top_eq_Icc, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Positivity of `lpQuasiBallVolume d r` for `1 ≤ d` and `0 < r`. -/
theorem lpQuasiBallVolume_pos {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr0 : 0 < r) :
    0 < lpQuasiBallVolume d r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hrtop : r = ∞
  · rw [hrtop, lpQuasiBallVolume_top]; positivity
  · have hr_ne : r ≠ 0 := hr0.ne'
    have hp : 0 < r.toReal := ENNReal.toReal_pos hr_ne hrtop
    set c : ℝ := 1 / (2 * (d : ℝ) ^ (1 / r.toReal))
    have hc : 0 < c := by positivity
    have hsub : Set.Icc (fun _ : Fin d ↦ -c) (fun _ ↦ c) ⊆ lpQuasiUnitBall d r := by
      intro x hx; rw [mem_lpQuasiUnitBall_iff]
      have hsup : lpQuasiNorm ∞ x ≤ c := by
        rw [lpQuasiNorm_top]; have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
        exact ciSup_le fun i ↦ abs_le.mpr ⟨hx.1 i, hx.2 i⟩
      calc
        lpQuasiNorm r x ≤ (d : ℝ) ^ (1 / r.toReal) * lpQuasiNorm ∞ x :=
          lpQuasiNorm_le_sup hr_ne hrtop x
        _ ≤ (d : ℝ) ^ (1 / r.toReal) * c :=
          mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        _ = 1 / 2 := by
          dsimp [c]; have hne : (d : ℝ) ^ (1 / r.toReal) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
          field_simp [hne]
        _ ≤ 1 := by norm_num
    have htoReal := ENNReal.toReal_mono (lpQuasiBallVolume_lt_top hd hr0).ne (measure_mono hsub)
    rw [Real.volume_Icc_pi_toReal (fun _ ↦ by linarith), ← lpQuasiBallVolume_def] at htoReal
    exact (Finset.prod_pos fun _ _ ↦ by linarith).trans_le htoReal

/-- Exact volume $2^d / d!$ of the $\ell^1$ unit ball in $\mathbb{R}^d$. -/
@[simp] theorem lpQuasiBallVolume_one (d : ℕ) :
    lpQuasiBallVolume d 1 = (2 : ℝ) ^ d / (d.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : lpQuasiUnitBall 0 1 = Set.univ.pi fun _ : Fin 0 ↦ Set.univ := by ext x; simp
    rw [lpQuasiBallVolume_def, h, volume_pi_pi]; simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hset : lpQuasiUnitBall d 1 =
        {x : Fin d → ℝ | (∑ i : Fin d, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
      ext x; simp [mem_lpQuasiUnitBall_iff]
    rw [lpQuasiBallVolume_def, hset, MeasureTheory.volume_sum_rpow_le (Fin d) (p := 1) le_rfl 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, div_one]
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one,
      Real.Gamma_nat_eq_factorial d, ENNReal.toReal_ofReal (by positivity)]

/-- Exact Euclidean ball volume $\pi^{d/2} / \Gamma(d/2 + 1)$ of the $\ell^2$ unit ball in
$\mathbb{R}^d$, deduced from `EuclideanSpace.volume_ball`. -/
@[simp] theorem lpQuasiBallVolume_two (d : ℕ) :
    lpQuasiBallVolume d 2 = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : lpQuasiUnitBall 0 2 = Set.univ.pi fun _ : Fin 0 ↦ Set.univ := by ext x; simp
    rw [lpQuasiBallVolume_def, h, volume_pi_pi]; simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hpre : lpQuasiUnitBall d 2 =
        WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext x; simp only [mem_lpQuasiUnitBall_iff, lpQuasiNorm_two, Set.mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖WithLp.toLp 2 x‖ = (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_eq_sum (p := (2 : ℝ≥0∞))
          (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (WithLp.toLp 2 x))
      rw [hnorm]
    rw [lpQuasiBallVolume_def, hpre,
      (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]
    ring_nf

end LpBallVolume

/-! ### 3. Lattice Point Counts, Unit-Cube Tiling, Shell Asymptotics, and Radial Index -/

section LatticeCounting

/-- Half-diameter of the unit hypercube $[-1/2, 1/2]^d$ in the $\ell^r$ quasi-norm:
$d^{1/r}/2$ for $0 < r < \infty$, $1/2$ for $r = \infty$, and $0$ for $r = 0$. -/
noncomputable def lpCubeRadius (d : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = 0 then 0
  else if r = ∞ then 1 / 2
  else (d : ℝ) ^ (1 / r.toReal) / 2

/-- Definitional unfolding of `lpCubeRadius`. -/
theorem lpCubeRadius_def (d : ℕ) (r : ℝ≥0∞) :
    lpCubeRadius d r =
      if r = 0 then 0
      else if r = ∞ then 1 / 2
      else (d : ℝ) ^ (1 / r.toReal) / 2 := by
  unfold lpCubeRadius; rfl

@[simp] theorem lpCubeRadius_zero_exp (d : ℕ) : lpCubeRadius d 0 = 0 := by simp [lpCubeRadius_def]

@[simp] theorem lpCubeRadius_top (d : ℕ) : lpCubeRadius d ∞ = 1 / 2 := by simp [lpCubeRadius_def]

@[simp] theorem lpCubeRadius_of_ne (d : ℕ) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) :
    lpCubeRadius d r = (d : ℝ) ^ (1 / r.toReal) / 2 := by simp [lpCubeRadius_def, hr0, hrtop]

theorem lpCubeRadius_nonneg (d : ℕ) (r : ℝ≥0∞) : 0 ≤ lpCubeRadius d r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · norm_num [hrtop]
    · rw [lpCubeRadius_of_ne d hr0 hrtop]; positivity

/-- Every point in $[-1/2, 1/2]^d$ has $\ell^r$ quasi-norm at most `lpCubeRadius d r`. -/
theorem lpQuasiNorm_le_lpCubeRadius {d : ℕ} (r : ℝ≥0∞) {y : Fin d → ℝ}
    (hy : ∀ i : Fin d, |y i| ≤ 1 / 2) : lpQuasiNorm r y ≤ lpCubeRadius d r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · rw [hrtop, lpQuasiNorm_top, lpCubeRadius_top]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact ciSup_le hy
    · rw [lpCubeRadius_of_ne d hr0 hrtop]
      have hsup : lpQuasiNorm ∞ y ≤ 1 / 2 := by
        rw [lpQuasiNorm_top]; rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact ciSup_le hy
      exact (lpQuasiNorm_le_sup hr0 hrtop y).trans
        ((mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans_eq
          (by ring))

/-- Finite set of lattice points $k \in \mathbb{Z}^d$ with $\|k\|_r \le s$, carved out of the
coordinate box $[-\lceil \max(s, 0) \rceil, \lceil \max(s, 0) \rceil]^d$. -/
noncomputable def latticeLpBallFinset (d : ℕ) (r : ℝ≥0∞) (s : ℝ) : Finset (Fin d → ℤ) :=
  let B : ℤ := ⌈max s 0⌉
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B).filter fun k ↦
    lpQuasiNorm r (fun i ↦ (k i : ℝ)) ≤ s

/-- Number of integer lattice points $k \in \mathbb{Z}^d$ in the closed $\ell^r$ ball of radius
$s$. -/
noncomputable def latticeLpBallCount (d : ℕ) (r : ℝ≥0∞) (s : ℝ) : ℕ :=
  (latticeLpBallFinset d r s).card

/-- Definitional unfolding of `latticeLpBallCount`. -/
theorem latticeLpBallCount_def (d : ℕ) (r : ℝ≥0∞) (s : ℝ) :
    latticeLpBallCount d r s = (latticeLpBallFinset d r s).card := by
  unfold latticeLpBallCount; rfl

theorem mem_latticeLpBallFinset_iff {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (s : ℝ) (k : Fin d → ℤ) :
    k ∈ latticeLpBallFinset d r s ↔ lpQuasiNorm r (fun i ↦ (k i : ℝ)) ≤ s := by
  simp only [latticeLpBallFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk i
  have hB : s ≤ (⌈max s 0⌉ : ℝ) := (le_max_left s 0).trans (Int.le_ceil _)
  have habs := abs_le.mp ((abs_le_lpQuasiNorm hr0 (fun j ↦ (k j : ℝ)) i).trans (hk.trans hB))
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

theorem latticeLpBallCount_eq_natCard {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (s : ℝ) :
    latticeLpBallCount d r s =
      Nat.card {k : Fin d → ℤ | lpQuasiNorm r (fun i ↦ (k i : ℝ)) ≤ s} := by
  rw [latticeLpBallCount_def, Nat.card_coe_set_eq]
  have heq : {k : Fin d → ℤ | lpQuasiNorm r (fun i ↦ (k i : ℝ)) ≤ s} =
      (latticeLpBallFinset d r s : Set (Fin d → ℤ)) := by
    ext k; simp [mem_latticeLpBallFinset_iff hr0]
  rw [heq, Set.ncard_coe_finset]

theorem latticeLpBallCount_of_neg {d : ℕ} (r : ℝ≥0∞) {s : ℝ} (hs : s < 0) :
    latticeLpBallCount d r s = 0 := by
  rw [latticeLpBallCount_def, Finset.card_eq_zero]; ext k
  simp only [latticeLpBallFinset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hk; linarith [lpQuasiNorm_nonneg r (fun i ↦ (k i : ℝ))]

theorem latticeLpBallCount_mono {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    latticeLpBallCount d r s₁ ≤ latticeLpBallCount d r s₂ :=
  Finset.card_le_card fun _ hk ↦ (mem_latticeLpBallFinset_iff hr0 _ _).mpr
    (((mem_latticeLpBallFinset_iff hr0 _ _).mp hk).trans hs)

theorem one_le_latticeLpBallCount {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ latticeLpBallCount d r s := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [mem_latticeLpBallFinset_iff hr0]
  have h0 : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
  rw [h0, lpQuasiNorm_zero_vec]; exact hs

@[simp] theorem latticeLpBallCount_zero_radius {d : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) :
    latticeLpBallCount d r 0 = 1 := by
  have heq : latticeLpBallFinset d r 0 = {0} := by
    ext k; rw [mem_latticeLpBallFinset_iff hr0, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hk0 := (lpQuasiNorm_eq_zero_iff hr0 _).mp (le_antisymm h (lpQuasiNorm_nonneg r _))
      ext i; exact Int.cast_eq_zero.mp (congr_fun hk0 i)
    · subst h; have h0 : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [h0, lpQuasiNorm_zero_vec]
  rw [latticeLpBallCount_def, heq, Finset.card_singleton]

private noncomputable def shiftedUnitCube {d : ℕ} (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)

private noncomputable def roundToLattice {d : ℕ} (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i ↦ ⌊x i + 1 / 2⌋

private theorem mem_shiftedUnitCube_iff {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ shiftedUnitCube k ↔ roundToLattice x = k := by
  simp only [shiftedUnitCube, Set.mem_univ_pi, Set.mem_Ico, roundToLattice, funext_iff,
    Int.floor_eq_iff]
  exact ⟨fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
    fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩

private theorem offset_le_lpCubeRadius_of_mem_shiftedUnitCube {d : ℕ} (r : ℝ≥0∞)
    {k : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ shiftedUnitCube k) :
    lpQuasiNorm r (x - fun i ↦ (k i : ℝ)) ≤ lpCubeRadius d r := by
  refine lpQuasiNorm_le_lpCubeRadius r fun i ↦ ?_
  have hi := hx i trivial; rw [Set.mem_Ico] at hi; rw [Pi.sub_apply, abs_le]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem volume_lpScaledBall_toReal {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr0 : 0 < r)
    {R : ℝ} (hR : 0 ≤ R) :
    (volume {x : Fin d → ℝ | lpQuasiNorm r x ≤ R}).toReal = lpQuasiBallVolume d r * R ^ d := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have h0 : {x : Fin d → ℝ | lpQuasiNorm r x ≤ 0} = Set.univ.pi fun _ : Fin d ↦ {0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
      exact ⟨fun h i ↦ congr_fun ((lpQuasiNorm_eq_zero_iff hr0 x).mp
        (le_antisymm h (lpQuasiNorm_nonneg r x))) i,
        fun _ ↦ by rw [show x = 0 from funext ‹_›, lpQuasiNorm_zero_vec]⟩
    rw [h0, volume_pi_pi]; simp [zero_pow (Nat.pos_iff_ne_zero.mp hd)]
  · have hscale : R • lpQuasiUnitBall d r = {x : Fin d → ℝ | lpQuasiNorm r x ≤ R} := by
      ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR_pos.ne']
      simp only [mem_lpQuasiUnitBall_iff, lpQuasiNorm_smul, abs_inv, abs_of_pos hR_pos,
        Set.mem_ofPred_eq]
      rw [inv_mul_le_iff₀ hR_pos, mul_one]
    rw [← hscale, MeasureTheory.Measure.addHaar_smul_of_nonneg volume hR (lpQuasiUnitBall d r),
      Module.finrank_pi, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← lpQuasiBallVolume_def, mul_comm]

/-- Unit-cube tiling volume bounds for lattice point counts in dilated $\ell^r$ balls
($1 \le d$, $1 \le r \le \infty$, $0 \le s$). -/
theorem latticeLpBallCount_bounds {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr : 1 ≤ r) {s : ℝ}
    (hs : 0 ≤ s) :
    lpQuasiBallVolume d r * (max 0 (s - lpCubeRadius d r)) ^ d ≤ (latticeLpBallCount d r s : ℝ) ∧
      (latticeLpBallCount d r s : ℝ) ≤ lpQuasiBallVolume d r * (s + lpCubeRadius d r) ^ d := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set S := latticeLpBallFinset d r s
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint shiftedUnitCube := by
    intro k₁ _ k₂ _ hne
    change Disjoint (shiftedUnitCube k₁) (shiftedUnitCube k₂)
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [mem_shiftedUnitCube_iff] at hx₁ hx₂; exact hne (hx₁.symm.trans hx₂)
  have hmeas : ∀ k ∈ S, MeasurableSet (shiftedUnitCube k) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcube : ∀ k : Fin d → ℤ, volume (shiftedUnitCube k) = 1 := fun k ↦ by
    rw [shiftedUnitCube, Real.volume_pi_Ico]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [show ((k i : ℝ) + 1 / 2) - ((k i : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one]
  have h_union_vol : volume (⋃ k ∈ S, shiftedUnitCube k) = (S.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdisj hmeas]; simp [hcube]
  refine ⟨?_, ?_⟩
  · set R₁ := max 0 (s - lpCubeRadius d r)
    have hR₁ : 0 ≤ R₁ := le_max_left 0 _
    have hsub₁ : {x : Fin d → ℝ | lpQuasiNorm r x ≤ R₁} ⊆ ⋃ k ∈ S, shiftedUnitCube k := by
      intro x hx; rw [Set.mem_ofPred_eq] at hx
      set k := roundToLattice x
      have hxk : x ∈ shiftedUnitCube k := (mem_shiftedUnitCube_iff k x).mpr rfl
      refine Set.mem_iUnion₂.mpr ⟨k, ?_, hxk⟩
      rw [mem_latticeLpBallFinset_iff hr0]
      rcases le_total (s - lpCubeRadius d r) 0 with hle | hge
      · have hx0 : x = 0 := (lpQuasiNorm_eq_zero_iff hr0 x).mp
          (le_antisymm (hx.trans (max_eq_left hle).le) (lpQuasiNorm_nonneg r x))
        have hk0 : k = 0 := by
          rw [← mem_shiftedUnitCube_iff, hx0]
          simp only [shiftedUnitCube, Set.mem_univ_pi, Pi.zero_apply, Int.cast_zero,
            zero_sub, zero_add, Set.mem_Ico]
          exact fun _ ↦ ⟨by norm_num, by norm_num⟩
        have h0_cast : (fun i : Fin d ↦ (k i : ℝ)) = 0 := by ext i; simp [hk0]
        rw [h0_cast, lpQuasiNorm_zero_vec]; exact hs
      · have hR₁s : R₁ = s - lpCubeRadius d r := max_eq_right hge
        have hk_eq : (fun i ↦ (k i : ℝ)) = x + ((fun i ↦ (k i : ℝ)) - x) := by abel
        have hdiff : lpQuasiNorm r ((fun i ↦ (k i : ℝ)) - x) ≤ lpCubeRadius d r := by
          rw [← lpQuasiNorm_neg, neg_sub]; exact offset_le_lpCubeRadius_of_mem_shiftedUnitCube r hxk
        have htri : lpQuasiNorm r (fun i ↦ (k i : ℝ)) ≤
            lpQuasiNorm r x + lpQuasiNorm r ((fun i ↦ (k i : ℝ)) - x) := by
          conv_lhs => rw [hk_eq]
          exact lpQuasiNorm_add_le hr _ _
        linarith
    have hvol₁ := ENNReal.toReal_mono (by rw [h_union_vol]; exact ENNReal.natCast_ne_top _)
      (measure_mono hsub₁)
    rw [volume_lpScaledBall_toReal hd hr0 hR₁, h_union_vol, ENNReal.toReal_natCast] at hvol₁
    exact hvol₁
  · set R₂ := s + lpCubeRadius d r
    have hR₂ : 0 ≤ R₂ := add_nonneg hs (lpCubeRadius_nonneg d r)
    have hsub₂ : (⋃ k ∈ S, shiftedUnitCube k) ⊆ {x : Fin d → ℝ | lpQuasiNorm r x ≤ R₂} := by
      intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨k, hkS, hxk⟩
      rw [mem_latticeLpBallFinset_iff hr0] at hkS; rw [Set.mem_ofPred_eq]
      have hx_eq : x = (fun i ↦ (k i : ℝ)) + (x - fun i ↦ (k i : ℝ)) := by abel
      have htri : lpQuasiNorm r x ≤ lpQuasiNorm r (fun i ↦ (k i : ℝ)) +
          lpQuasiNorm r (x - fun i ↦ (k i : ℝ)) := by
        conv_lhs => rw [hx_eq]
        exact lpQuasiNorm_add_le hr _ _
      have hoff := offset_le_lpCubeRadius_of_mem_shiftedUnitCube r hxk
      linarith
    have hsub_top : {x : Fin d → ℝ | lpQuasiNorm r x ≤ R₂} ⊆
        Set.Icc (fun _ : Fin d ↦ -R₂) (fun _ ↦ R₂) := fun x hx ↦
      ⟨fun i ↦ (abs_le.mp ((abs_le_lpQuasiNorm hr0 x i).trans hx)).1,
       fun i ↦ (abs_le.mp ((abs_le_lpQuasiNorm hr0 x i).trans hx)).2⟩
    have hfin₂ : volume {x : Fin d → ℝ | lpQuasiNorm r x ≤ R₂} ≠ ⊤ := by
      refine ((measure_mono hsub_top).trans_lt ?_).ne
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
    have hvol₂ := ENNReal.toReal_mono hfin₂ (measure_mono hsub₂)
    rw [h_union_vol, ENNReal.toReal_natCast, volume_lpScaledBall_toReal hd hr0 hR₂] at hvol₂
    exact hvol₂

/-- Number of lattice points $k \in \mathbb{Z}^d$ in the spherical $\ell^r$ shell
$s - 1 < \|k\|_r \le s$ for $s \ge 1$ (and $\|k\|_r \le 0$ for $s = 0$). -/
noncomputable def latticeLpShellCount (d : ℕ) (r : ℝ≥0∞) (s : ℕ) : ℕ :=
  if s = 0 then latticeLpBallCount d r 0
  else latticeLpBallCount d r s - latticeLpBallCount d r ((s - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `latticeLpShellCount`. -/
theorem latticeLpShellCount_def (d : ℕ) (r : ℝ≥0∞) (s : ℕ) :
    latticeLpShellCount d r s =
      if s = 0 then latticeLpBallCount d r 0
      else latticeLpBallCount d r s - latticeLpBallCount d r ((s - 1 : ℕ) : ℝ) := by
  unfold latticeLpShellCount; rfl

@[simp] theorem latticeLpShellCount_zero (d : ℕ) (r : ℝ≥0∞) :
    latticeLpShellCount d r 0 = latticeLpBallCount d r 0 := by simp [latticeLpShellCount_def]

theorem latticeLpShellCount_of_pos (d : ℕ) (r : ℝ≥0∞) {s : ℕ} (hs : 1 ≤ s) :
    latticeLpShellCount d r s =
      latticeLpBallCount d r s - latticeLpBallCount d r ((s : ℝ) - 1) := by
  simp [latticeLpShellCount_def, Nat.pos_iff_ne_zero.mp hs, Nat.cast_sub hs]

private def prependVec {m : ℕ} {α : Type*} (a : α) (v : Fin m → α) : Fin (m + 1) → α :=
  Fin.cons a v

@[simp] private theorem prependVec_zero {m : ℕ} {α : Type*} (a : α) (v : Fin m → α) :
    prependVec a v 0 = a := rfl

@[simp] private theorem prependVec_succ {m : ℕ} {α : Type*} (a : α) (v : Fin m → α) (j : Fin m) :
    prependVec a v j.succ = v j := rfl

private theorem lpQuasiNorm_cons_zero_norm {m : ℕ} (r : ℝ≥0∞) (v : Fin m → ℝ) :
    lpQuasiNorm r (prependVec 0 v) = lpQuasiNorm r v := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ∞
    · rw [hrtop, lpQuasiNorm_top, lpQuasiNorm_top]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        refine le_antisymm (ciSup_le fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)
          (ciSup_le fun j ↦ le_trans (by simp)
            (le_ciSup (Finite.bddAbove_range fun l : Fin (m + 1) ↦ |prependVec 0 v l|) j.succ))
        · simp only [prependVec_zero, abs_zero]
          exact le_trans (abs_nonneg (v ⟨0, hm⟩))
            (le_ciSup (Finite.bddAbove_range fun l : Fin m ↦ |v l|) ⟨0, hm⟩)
        · simp only [prependVec_succ]
          exact le_ciSup (Finite.bddAbove_range fun l : Fin m ↦ |v l|) j
    · have hp : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [lpQuasiNorm_of_ne hr0 hrtop, lpQuasiNorm_of_ne hr0 hrtop, Fin.sum_univ_succ]
      simp [Real.zero_rpow hp.ne']

private theorem lpQuasiNorm_cons_unit {m : ℕ} {r : ℝ≥0∞} (hr0 : 0 < r) (a : ℝ) :
    lpQuasiNorm r (prependVec a (0 : Fin m → ℝ)) = |a| := by
  have hr_ne : r ≠ 0 := hr0.ne'
  by_cases hrtop : r = ∞
  · rw [hrtop, lpQuasiNorm_top]
    refine le_antisymm (ciSup_le fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i) ?_
    exact le_trans (by simp) (le_ciSup (Finite.bddAbove_range fun i : Fin (m + 1) ↦
      |prependVec a (0 : Fin m → ℝ) i|) (0 : Fin (m + 1)))
  · have hp : 0 < r.toReal := ENNReal.toReal_pos hr_ne hrtop
    rw [lpQuasiNorm_of_ne hr_ne hrtop, Fin.sum_univ_succ]
    simp only [prependVec_zero, prependVec_succ, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne',
      Finset.sum_const_zero, add_zero]
    rw [← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem one_le_latticeLpShellCount {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {s : ℕ} (hs : 1 ≤ s) : 1 ≤ latticeLpShellCount d r s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [latticeLpShellCount_of_pos d r hs]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  let k₀ : Fin (m + 1) → ℤ := prependVec (s : ℤ) 0
  have hnorm : lpQuasiNorm r (fun i ↦ (k₀ i : ℝ)) = (s : ℝ) := by
    have hfun : (fun i : Fin (m + 1) ↦ (k₀ i : ℝ)) = prependVec (s : ℝ) 0 := by
      ext i; refine Fin.cases (by simp [k₀]) (fun j ↦ by simp [k₀]) i
    rw [hfun, lpQuasiNorm_cons_unit hr0, abs_of_nonneg (Nat.cast_nonneg s)]
  have hsub : latticeLpBallFinset (m + 1) r ((s : ℝ) - 1) ⊆ latticeLpBallFinset (m + 1) r s :=
    fun k hk ↦ (mem_latticeLpBallFinset_iff hr0 _ _).mpr
      (by linarith [(mem_latticeLpBallFinset_iff hr0 _ _).mp hk])
  rw [latticeLpBallCount_def, latticeLpBallCount_def, ← Finset.card_sdiff_of_subset hsub]
  refine Finset.card_pos.mpr ⟨k₀, ?_⟩
  rw [Finset.mem_sdiff, mem_latticeLpBallFinset_iff hr0, mem_latticeLpBallFinset_iff hr0, hnorm]
  exact ⟨le_rfl, by linarith⟩

private theorem latticeLpBallCount_half_le_shell {m : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {s : ℕ} (hs : 2 ≤ s) :
    latticeLpBallCount m r ((s : ℝ) / 2) ≤ latticeLpShellCount (m + 1) r s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [latticeLpShellCount_of_pos (m + 1) r (by omega)]
  have hsub : latticeLpBallFinset (m + 1) r ((s : ℝ) - 1) ⊆ latticeLpBallFinset (m + 1) r s :=
    fun k hk ↦ (mem_latticeLpBallFinset_iff hr0 _ _).mpr
      (by linarith [(mem_latticeLpBallFinset_iff hr0 _ _).mp hk])
  rw [latticeLpBallCount_def m, latticeLpBallCount_def (m + 1), latticeLpBallCount_def (m + 1),
    ← Finset.card_sdiff_of_subset hsub]
  let f : (Fin m → ℤ) → ℝ := fun k' ↦ lpQuasiNorm r (fun j ↦ (k' j : ℝ))
  let g : (Fin m → ℤ) → ℕ → ℝ := fun k' n ↦
    lpQuasiNorm r (prependVec (n : ℝ) (fun j ↦ (k' j : ℝ)))
  have hg_step : ∀ k' n, g k' (n + 1) ≤ g k' n + 1 := fun k' n ↦ by
    have hvec : prependVec ((n + 1 : ℕ) : ℝ) (fun j : Fin m ↦ (k' j : ℝ)) =
        prependVec (n : ℝ) (fun j ↦ (k' j : ℝ)) + prependVec (1 : ℝ) (0 : Fin m → ℝ) := by
      ext i; refine Fin.cases (by simp [Nat.cast_add]) (fun j ↦ by simp) i
    dsimp [g]; rw [hvec]
    exact (lpQuasiNorm_add_le hr _ _).trans_eq (by rw [lpQuasiNorm_cons_unit hr0, abs_one])
  have hex : ∀ k' ∈ latticeLpBallFinset m r ((s : ℝ) / 2), ∃ n : ℕ, (s : ℝ) - 1 < g k' n :=
    fun k' _ ↦ ⟨s, by
      have h := abs_le_lpQuasiNorm hr0 (prependVec (s : ℝ) (fun j : Fin m ↦ (k' j : ℝ))) 0
      simp only [prependVec_zero] at h; linarith [(le_abs_self (s : ℝ)).trans h]⟩
  classical
  let lift : (Fin m → ℤ) → (Fin (m + 1) → ℤ) := fun k' ↦
    if h : k' ∈ latticeLpBallFinset m r ((s : ℝ) / 2) then
      prependVec (Nat.find (hex k' h) : ℤ) k' else 0
  refine Finset.card_le_card_of_injOn lift (fun k' hk' ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
  · have hk'_mem : k' ∈ latticeLpBallFinset m r ((s : ℝ) / 2) := Finset.mem_coe.mp hk'
    have hlift : lift k' = prependVec (Nat.find (hex k' hk'_mem) : ℤ) k' := by simp [lift, hk'_mem]
    rw [hlift, Finset.mem_coe, Finset.mem_sdiff,
      mem_latticeLpBallFinset_iff hr0, mem_latticeLpBallFinset_iff hr0]
    have hfun : (fun i : Fin (m + 1) ↦
        ((prependVec (Nat.find (hex k' hk'_mem) : ℤ) k') i : ℝ)) =
        prependVec (Nat.find (hex k' hk'_mem) : ℝ) (fun j ↦ (k' j : ℝ)) := by
      ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
    rw [hfun]; set n₀ := Nat.find (hex k' hk'_mem)
    have hn₀_gt : (s : ℝ) - 1 < g k' n₀ := Nat.find_spec (hex k' hk'_mem)
    have hk'le : f k' ≤ (s : ℝ) / 2 := (mem_latticeLpBallFinset_iff hr0 _ _).mp hk'_mem
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hg0 : g k' 0 ≤ (s : ℝ) - 1 := by
      have : g k' 0 = f k' := by
        dsimp [g, f]; simpa using lpQuasiNorm_cons_zero_norm r (fun j ↦ (k' j : ℝ))
      linarith
    have hn₀_pos : 1 ≤ n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
      · exfalso; rw [h0] at hn₀_gt; linarith
      · exact hpos
    have hpred : g k' (n₀ - 1) ≤ (s : ℝ) - 1 :=
      not_lt.mp (Nat.find_min (hex k' hk'_mem) (Nat.sub_lt hn₀_pos zero_lt_one))
    have hstep := hg_step k' (n₀ - 1); rw [Nat.sub_add_cancel hn₀_pos] at hstep
    exact ⟨by dsimp [g] at hstep; linarith, not_le.mpr hn₀_gt⟩
  · have hk₁_mem := Finset.mem_coe.mp hk₁; have hk₂_mem := Finset.mem_coe.mp hk₂
    have h1 : lift k₁ = prependVec (Nat.find (hex k₁ hk₁_mem) : ℤ) k₁ := by simp [lift, hk₁_mem]
    have h2 : lift k₂ = prependVec (Nat.find (hex k₂ hk₂_mem) : ℤ) k₂ := by simp [lift, hk₂_mem]
    rw [h1, h2] at heq; ext j; simpa using congr_fun heq j.succ

/-- Sharp $s^{d-1}$ shell growth asymptotics: for $1 \le d$ and $1 \le r \le \infty$, there exist
constants $0 < K_1 \le K_2$ such that $K_1 s^{d-1} \le N_{\mathrm{shell}}(s) \le K_2 s^{d-1}$ for
all integers $s \ge 1$. -/
theorem latticeLpShellCount_asymp {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ s : ℕ, 1 ≤ s →
        K₁ * (s : ℝ) ^ (d - 1) ≤ (latticeLpShellCount d r s : ℝ) ∧
          (latticeLpShellCount d r s : ℝ) ≤ K₂ * (s : ℝ) ^ (d - 1) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set V := lpQuasiBallVolume d r; set ρ := lpCubeRadius d r
  have hV : 0 < V := lpQuasiBallVolume_pos hd hr0; have hρ : 0 ≤ ρ := lpCubeRadius_nonneg d r
  let K₂ : ℝ := V * (1 + ρ) ^ d * (2 + ρ) + V * (1 + 2 * ρ) * (d : ℝ) * (1 + ρ) ^ (d - 1)
  have hK₂_pos : 0 < K₂ := by positivity
  have hupper : ∀ s : ℕ, 1 ≤ s → (latticeLpShellCount d r s : ℝ) ≤ K₂ * (s : ℝ) ^ (d - 1) := by
    intro s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [latticeLpShellCount_of_pos d r hs,
      Nat.cast_sub (latticeLpBallCount_mono hr0 (by linarith))]
    have hb_hi := (latticeLpBallCount_bounds hd hr (by positivity : (0 : ℝ) ≤ s)).2
    have hb_lo := (latticeLpBallCount_bounds hd hr (by linarith : (0 : ℝ) ≤ (s : ℝ) - 1)).1
    have hdiff : (latticeLpBallCount d r s : ℝ) - latticeLpBallCount d r ((s : ℝ) - 1) ≤
        V * ((s + ρ) ^ d - (max 0 ((s : ℝ) - 1 - ρ)) ^ d) := by linarith
    have hs_plus : (s : ℝ) + ρ ≤ (1 + ρ) * (s : ℝ) := by nlinarith
    have hpow_nonneg : 0 ≤ (s : ℝ) ^ (d - 1) := pow_nonneg hs_pos.le (d - 1)
    rcases lt_or_ge (s : ℝ) (2 + ρ) with hsmall | hlarge
    · have hmax_nonneg : 0 ≤ (max 0 ((s : ℝ) - 1 - ρ)) ^ d := by positivity
      have hsd : (s : ℝ) ^ d = (s : ℝ) * (s : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      have h1 : V * (((1 + ρ) * (s : ℝ)) ^ d) ≤ V * (1 + ρ) ^ d * (2 + ρ) * (s : ℝ) ^ (d - 1) := by
        rw [mul_pow, hsd]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall.le hpow_nonneg)
          (by positivity : 0 ≤ V * (1 + ρ) ^ d)
        linarith
      have hterm : 0 ≤ V * (1 + 2 * ρ) * (d : ℝ) * (1 + ρ) ^ (d - 1) * (s : ℝ) ^ (d - 1) := by
        positivity
      dsimp [K₂]; nlinarith [pow_le_pow_left₀ (by positivity) hs_plus d]
    · have hmax_eq : max 0 ((s : ℝ) - 1 - ρ) = (s : ℝ) - 1 - ρ := max_eq_right (by linarith)
      have ha_nonneg : 0 ≤ (s : ℝ) - 1 - ρ := by linarith
      have hb_nonneg : 0 ≤ (s : ℝ) + ρ := by positivity
      have hgeom : (s + ρ) ^ d - ((s : ℝ) - 1 - ρ) ^ d ≤
          (1 + 2 * ρ) * (d : ℝ) * ((1 + ρ) * (s : ℝ)) ^ (d - 1) := by
        rw [← geom_sum₂_mul, mul_comm,
          show ((s : ℝ) + ρ) - ((s : ℝ) - 1 - ρ) = 1 + 2 * ρ by ring]
        have hsum_le : ∑ i ∈ Finset.range d, ((s : ℝ) + ρ) ^ i * ((s : ℝ) - 1 - ρ) ^ (d - 1 - i) ≤
            (d : ℝ) * ((s : ℝ) + ρ) ^ (d - 1) :=
          (Finset.sum_le_sum fun i hi ↦ by
            have hi_lt : i < d := Finset.mem_range.mp hi
            calc
              ((s : ℝ) + ρ) ^ i * ((s : ℝ) - 1 - ρ) ^ (d - 1 - i)
                  ≤ ((s : ℝ) + ρ) ^ i * ((s : ℝ) + ρ) ^ (d - 1 - i) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ ha_nonneg (by linarith) _) (pow_nonneg hb_nonneg _)
              _ = ((s : ℝ) + ρ) ^ (d - 1) := by rw [← pow_add]; congr 1; omega).trans_eq
            (by simp)
        rw [mul_assoc (1 + 2 * ρ) (d : ℝ)]
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nonneg hs_plus _) (Nat.cast_nonneg d))
            (by positivity))
      have hterm : 0 ≤ V * (1 + ρ) ^ d * (2 + ρ) * (s : ℝ) ^ (d - 1) := by positivity
      rw [hmax_eq] at hdiff
      have hmul := mul_le_mul_of_nonneg_left hgeom hV.le
      rw [mul_pow] at hmul; dsimp [K₂]; linarith
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨min 1 K₂, K₂, lt_min zero_lt_one hK₂_pos, min_le_right _ _, fun s hs ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ latticeLpShellCount 1 r s := by
      exact_mod_cast one_le_latticeLpShellCount le_rfl hr hs
    exact ⟨by rw [Nat.sub_self, pow_zero, mul_one]; exact (min_le_left 1 K₂).trans h1, hupper s hs⟩
  · obtain ⟨m, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hm : 1 ≤ m := by omega
    set Vₘ := lpQuasiBallVolume m r; set ρₘ := lpCubeRadius m r
    have hVₘ : 0 < Vₘ := lpQuasiBallVolume_pos hm hr0; have hρₘ : 0 ≤ ρₘ := lpCubeRadius_nonneg m r
    let S₀ : ℕ := 4 * ⌈ρₘ⌉₊ + 4
    let c_asymp : ℝ := Vₘ / (4 : ℝ) ^ m; let c_small : ℝ := 1 / (S₀ : ℝ) ^ m
    let K₁ : ℝ := min (min c_asymp c_small) K₂
    have hS₀_pos : (0 : ℝ) < S₀ := by positivity
    have hK₁_pos : 0 < K₁ := by
      dsimp [K₁, c_asymp, c_small]; exact lt_min (lt_min (by positivity) (by positivity)) hK₂_pos
    refine ⟨K₁, K₂, hK₁_pos, min_le_right _ _, fun s hs ↦ ⟨?_, hupper s hs⟩⟩
    rw [hd_eq, Nat.succ_sub_one]
    rcases lt_or_ge s S₀ with hsmall | hlarge
    · have hs_le : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hsmall.le
      have h1 : (1 : ℝ) ≤ latticeLpShellCount (m + 1) r s := by
        exact_mod_cast one_le_latticeLpShellCount (by omega : 1 ≤ m + 1) hr hs
      have hc : K₁ ≤ c_small := (min_le_left _ _).trans (min_le_right _ _)
      calc
        K₁ * (s : ℝ) ^ m ≤ c_small * (S₀ : ℝ) ^ m :=
          mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le m)
            (pow_nonneg (Nat.cast_nonneg s) m) (by positivity)
        _ = 1 := by dsimp [c_small]; field_simp [hS₀_pos.ne']
        _ ≤ latticeLpShellCount (m + 1) r s := h1
    · have hs2 : 2 ≤ s := by omega
      have hceil : ρₘ ≤ (⌈ρₘ⌉₊ : ℝ) := Nat.le_ceil ρₘ
      have hS₀_le : (4 * ⌈ρₘ⌉₊ + 4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlarge
      have hrad : (s : ℝ) / 4 ≤ (s : ℝ) / 2 - ρₘ := by linarith
      have hshell_ge : (latticeLpBallCount m r ((s : ℝ) / 2) : ℝ) ≤
          latticeLpShellCount (m + 1) r s := by
        exact_mod_cast latticeLpBallCount_half_le_shell hr hs2
      have hball_ge := (latticeLpBallCount_bounds hm hr (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2)).1
      have hc : K₁ ≤ c_asymp := (min_le_left _ _).trans (min_le_left _ _)
      calc
        K₁ * (s : ℝ) ^ m ≤ c_asymp * (s : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg s) m)
        _ = Vₘ * ((s : ℝ) / 4) ^ m := by dsimp [c_asymp]; rw [div_pow]; ring
        _ ≤ Vₘ * (max 0 ((s : ℝ) / 2 - ρₘ)) ^ m :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (hrad.trans (le_max_right 0 _)) m) hVₘ.le
        _ ≤ latticeLpBallCount m r ((s : ℝ) / 2) := hball_ge
        _ ≤ latticeLpShellCount (m + 1) r s := hshell_ge

/-- Minimal integer radius $n_s \in \mathbb{N}$ whose $\ell^r$ ball contains at least $s$
integer lattice points. -/
noncomputable def latticeBallIndex (d : ℕ) (r : ℝ≥0∞) (s : ℕ) : ℕ :=
  sInf {n : ℕ | s ≤ latticeLpBallCount d r n}

/-- Definitional unfolding of `latticeBallIndex`. -/
theorem latticeBallIndex_def (d : ℕ) (r : ℝ≥0∞) (s : ℕ) :
    latticeBallIndex d r s = sInf {n : ℕ | s ≤ latticeLpBallCount d r n} := by
  unfold latticeBallIndex; rfl

private theorem exists_le_latticeLpBallCount {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr0 : 0 < r)
    (s : ℕ) : ∃ n : ℕ, s ≤ latticeLpBallCount d r n := by
  refine ⟨s, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  let emb : ℕ → (Fin (m + 1) → ℤ) := fun j ↦ prependVec (j : ℤ) 0
  have hinj : Set.InjOn emb (Finset.range s : Set ℕ) := fun a _ b _ heq ↦ by
    simpa [emb] using congr_fun heq 0
  have hsub : (Finset.range s).image emb ⊆ latticeLpBallFinset (m + 1) r s := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [mem_latticeLpBallFinset_iff hr0]
    have hfun : (fun i : Fin (m + 1) ↦ ((emb j) i : ℝ)) = prependVec (j : ℝ) 0 := by
      ext i; refine Fin.cases (by simp [emb]) (fun l ↦ by simp [emb]) i
    rw [hfun, lpQuasiNorm_cons_unit hr0, abs_of_nonneg (Nat.cast_nonneg j)]
    exact Nat.cast_le.mpr (Finset.mem_range.mp hj).le
  calc
    s = (Finset.range s).card := (Finset.card_range s).symm
    _ = ((Finset.range s).image emb).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ latticeLpBallCount (m + 1) r s := Finset.card_le_card hsub

/-- Characterization of `latticeBallIndex d r s` for `2 ≤ s` (where `n_s ≥ 1`). -/
theorem latticeBallIndex_spec {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr0 : 0 < r) {s : ℕ}
    (hs : 2 ≤ s) :
    1 ≤ latticeBallIndex d r s ∧
      latticeLpBallCount d r ((latticeBallIndex d r s - 1 : ℕ) : ℝ) < s ∧
      s ≤ latticeLpBallCount d r (latticeBallIndex d r s) := by
  have hex : {n : ℕ | s ≤ latticeLpBallCount d r n}.Nonempty :=
    exists_le_latticeLpBallCount hd hr0 s
  set n := latticeBallIndex d r s
  have hle : s ≤ latticeLpBallCount d r n := Nat.sInf_mem hex
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso; rw [h0, Nat.cast_zero, latticeLpBallCount_zero_radius hr0] at hle; omega
    · exact hpos
  have hlt : latticeLpBallCount d r ((n - 1 : ℕ) : ℝ) < s := by
    by_contra hnot
    have hle_pred : n ≤ n - 1 := Nat.sInf_le (not_lt.mp hnot)
    omega
  exact ⟨hn1, hlt, hle⟩

/-- Asymptotic radial inversion bounds for any index `n ≥ 1` bracketing `s` between consecutive
lattice ball counts. -/
theorem latticeBallIndex_bounds {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr : 1 ≤ r) {s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hlt : (latticeLpBallCount d r ((n - 1 : ℕ) : ℝ) : ℝ) < (s : ℝ))
    (hle : (s : ℝ) ≤ (latticeLpBallCount d r n : ℝ)) :
    max 0 (((s : ℝ) / lpQuasiBallVolume d r) ^ (1 / (d : ℝ)) - lpCubeRadius d r) ≤ (n : ℝ) ∧
      (n : ℝ) < ((s : ℝ) / lpQuasiBallVolume d r) ^ (1 / (d : ℝ)) + lpCubeRadius d r + 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set V := lpQuasiBallVolume d r; set ρ := lpCubeRadius d r
  have hV : 0 < V := lpQuasiBallVolume_pos hd hr0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine ⟨?_, ?_⟩
  · refine max_le (Nat.cast_nonneg n) ?_
    have hb_hi := (latticeLpBallCount_bounds hd hr (Nat.cast_nonneg n)).2
    have hpow : (s : ℝ) / V ≤ ((n : ℝ) + ρ) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]; exact (div_le_iff₀ hV).mpr (by linarith)
    have hrpow := Real.rpow_le_rpow (div_nonneg hs_pos.le hV.le) hpow
      (one_div_nonneg.mpr hd_pos.le)
    rw [← Real.rpow_mul (add_nonneg (Nat.cast_nonneg n) (lpCubeRadius_nonneg d r)),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
    linarith
  · have hb_lo := (latticeLpBallCount_bounds hd hr (Nat.cast_nonneg (n - 1))).1
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast_sub] at hb_lo
    have hlt_mul : (max 0 ((n : ℝ) - 1 - ρ)) ^ d * V < (s : ℝ) := by
      calc
        (max 0 ((n : ℝ) - 1 - ρ)) ^ d * V
            = V * (max 0 ((n : ℝ) - 1 - ρ)) ^ d := mul_comm _ _
        _ ≤ (latticeLpBallCount d r ((n : ℝ) - 1) : ℝ) := hb_lo
        _ < (s : ℝ) := by rwa [← hcast_sub]
    have hlt_pow : (max 0 ((n : ℝ) - 1 - ρ)) ^ d < (s : ℝ) / V := (lt_div_iff₀ hV).mpr hlt_mul
    rcases le_or_gt ((n : ℝ) - 1 - ρ) 0 with hnonpos | hpos
    · have hrpow_pos : 0 < ((s : ℝ) / lpQuasiBallVolume d r) ^ (1 / (d : ℝ)) :=
        Real.rpow_pos_of_pos (div_pos hs_pos hV) _
      linarith
    · have hmax : max 0 ((n : ℝ) - 1 - ρ) = (n : ℝ) - 1 - ρ := max_eq_right hpos.le
      rw [hmax, ← Real.rpow_natCast] at hlt_pow
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hpos.le _) hlt_pow
        (one_div_pos.mpr hd_pos)
      rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
      linarith

/-- Self-instantiation of `latticeBallIndex_bounds` on `latticeBallIndex d r s` for `2 ≤ s`. -/
theorem latticeBallIndex_bounds_self {d : ℕ} {r : ℝ≥0∞} (hd : 1 ≤ d) (hr : 1 ≤ r) {s : ℕ}
    (hs : 2 ≤ s) :
    max 0 (((s : ℝ) / lpQuasiBallVolume d r) ^ (1 / (d : ℝ)) - lpCubeRadius d r) ≤
        (latticeBallIndex d r s : ℝ) ∧
      (latticeBallIndex d r s : ℝ) <
        ((s : ℝ) / lpQuasiBallVolume d r) ^ (1 / (d : ℝ)) + lpCubeRadius d r + 1 := by
  obtain ⟨hn1, hlt, hle⟩ := latticeBallIndex_spec hd (zero_lt_one.trans_le hr) hs
  exact latticeBallIndex_bounds hd hr (by omega) hn1 (by exact_mod_cast hlt) (by exact_mod_cast hle)

end LatticeCounting

/-! ### 4. Concrete Non-Vacuity Witnesses ($d = 2, r = \infty$ and $d = 2, r = 2$) -/

section Witnesses

private theorem latticeLpBallCount_two_top_one : latticeLpBallCount 2 ∞ 1 = 9 := by
  have heq : latticeLpBallFinset 2 ∞ 1 =
      Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 1 := by
    ext k; simp only [latticeLpBallFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    have hceil : (⌈max (1 : ℝ) 0⌉ : ℤ) = 1 := by norm_num
    rw [hceil]; refine ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, ?_⟩⟩
    rw [lpQuasiNorm_top]; refine ciSup_le fun i ↦ ?_
    have hi := hk i; rw [abs_le]; exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  rw [latticeLpBallCount_def, heq, Fintype.card_piFinset]; norm_num

private theorem latticeLpBallCount_two_two_one : latticeLpBallCount 2 2 1 = 5 := by
  let S : Finset (Fin 2 → ℤ) := {0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have hS_card : S.card = 5 := by decide
  have heq : latticeLpBallFinset 2 2 1 = S := by
    ext k; rw [mem_latticeLpBallFinset_iff (by norm_num : (0 : ℝ≥0∞) < 2),
      lpQuasiNorm_two, Fin.sum_univ_two]
    have hbox : (|(k 0 : ℝ)| ^ (2 : ℝ) + |(k 1 : ℝ)| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ 1 ↔
        k 0 ^ 2 + k 1 ^ 2 ≤ 1 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left zero_le_one]; norm_num [sq_abs]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    rw [hbox]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hk0_lo : (-1 : ℤ) ≤ k 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have hk0_hi : k 0 ≤ 1 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have hk1_lo : (-1 : ℤ) ≤ k 1 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have hk1_hi : k 1 ≤ 1 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have hpair : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
      rw [hpair]; interval_cases h0 : k 0 <;> interval_cases h1 : k 1 <;> norm_num at h <;> decide
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [latticeLpBallCount_def, heq, hS_card]

/-- Non-vacuity witness on $(d, r) = (2, \infty)$: $\mathrm{vol}(B_\infty^2) = 4$,
$N_\infty^2(1) = 9$, $N_{\mathrm{shell},\infty}^2(1) = 8$, and $n_5 = 1$. -/
theorem latticeBallCounting_witness_top :
    lpQuasiBallVolume 2 ∞ = 4 ∧
      lpCubeRadius 2 ∞ = 1 / 2 ∧
      latticeLpBallCount 2 ∞ 1 = 9 ∧
      latticeLpShellCount 2 ∞ 1 = 8 ∧
      latticeBallIndex 2 ∞ 5 = 1 := by
  have h0 := latticeLpBallCount_zero_radius (d := 2) ENNReal.zero_lt_top
  have h1 := latticeLpBallCount_two_top_one
  refine ⟨by norm_num, by norm_num, h1, ?_, ?_⟩
  · rw [latticeLpShellCount_of_pos 2 ∞ le_rfl]; norm_num [h0, h1]
  · obtain ⟨hn1, _, _⟩ := latticeBallIndex_spec (by norm_num : 1 ≤ 2) ENNReal.zero_lt_top
      (by norm_num : 2 ≤ 5)
    have hle1 : latticeBallIndex 2 ∞ 5 ≤ 1 := Nat.sInf_le (by norm_num [h1])
    omega

/-- Non-vacuity witness on $(d, r) = (2, 2)$: $\mathrm{vol}(B_2^2) = \pi$,
$N_2^2(1) = 5$, $N_{\mathrm{shell},2}^2(1) = 4$, and $n_5 = 1$. -/
theorem latticeBallCounting_witness_two :
    lpQuasiBallVolume 2 2 = Real.pi ∧
      lpCubeRadius 2 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) / 2 ∧
      latticeLpBallCount 2 2 1 = 5 ∧
      latticeLpShellCount 2 2 1 = 4 ∧
      latticeBallIndex 2 2 5 = 1 := by
  have hr0 : (0 : ℝ≥0∞) < 2 := by norm_num
  have h0 := latticeLpBallCount_zero_radius (d := 2) hr0
  have h1 := latticeLpBallCount_two_two_one
  refine ⟨?_, by simp, h1, ?_, ?_⟩
  · rw [lpQuasiBallVolume_two]
    have hg : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
      have h2 : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
      rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hg]; norm_num
  · rw [latticeLpShellCount_of_pos 2 2 le_rfl]; norm_num [h0, h1]
  · obtain ⟨hn1, _, _⟩ := latticeBallIndex_spec (by norm_num : 1 ≤ 2) hr0 (by norm_num : 2 ≤ 5)
    have hle1 : latticeBallIndex 2 2 5 ≤ 1 := Nat.sInf_le (by norm_num [h1])
    omega

end Witnesses

end MeasureTheory

end
