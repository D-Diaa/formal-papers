/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BernoulliRate

import TauCeti.Probability.Moments.Basic

/-!
# Geometric Median in Normed and Hilbert Spaces, Breakdown Point, and Concentration

Spatial (Fermat–Weber / Haldane) geometric median on normed and Hilbert spaces, existence on proper
normed spaces and finite-dimensional linear-seminorm pullbacks, Minsker's sharp deterministic
Hilbert-space breakdown bound below contamination fraction `1 / 2`, exponential binary
Kullback–Leibler concentration, heavy-tailed second-moment tail bounds, and planar witnesses.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.geometricMedianLoss`: Fermat–Weber objective `∑ i : ι, ‖y i - z‖`.
* `ProbabilityTheory.IsGeometricMedian`: global minimizer predicate for `geometricMedianLoss`.
* `ProbabilityTheory.geometricMedian`: canonical geometric median selector on proper normed groups.
* `ProbabilityTheory.minskerBreakdownConst`: Minsker's breakdown constant
  `C_α = (1 - α) / √(1 - 2 α)`.

## Main results

* `ProbabilityTheory.continuous_geometricMedianLoss`,
  `ProbabilityTheory.convexOn_geometricMedianLoss`,
  `ProbabilityTheory.geometricMedianLoss_add_right`,
  `ProbabilityTheory.geometricMedianLoss_sub_right`,
  `ProbabilityTheory.geometricMedianLoss_comp_equiv`,
  `ProbabilityTheory.geometricMedianLoss_comp_isometry`,
  `ProbabilityTheory.isGeometricMedian_add_right`,
  `ProbabilityTheory.isGeometricMedian_comp_isometryEquiv`: continuity, convexity, and equivariance
  of the geometric median objective and minimizer predicate.
* `ProbabilityTheory.norm_sub_le_two_mul_of_isGeometricMedian`,
  `ProbabilityTheory.norm_sub_le_of_isGeometricMedian`: `2 * r` ball containment in general
  seminormed groups and sharp `r` ball containment in real inner product spaces.
* `ProbabilityTheory.exists_isGeometricMedian`,
  `ProbabilityTheory.isGeometricMedian_geometricMedian`,
  `ProbabilityTheory.exists_isMin_sum_norm_comp`,
  `ProbabilityTheory.exists_isMin_sum_norm_comp_of_finiteDimensional`: existence on proper normed
  groups and finite-dimensional linear-seminorm pullbacks `z ↦ ∑ i, ‖L (y i - z)‖`.
* `ProbabilityTheory.minskerBreakdownConst_pos`, `ProbabilityTheory.one_lt_minskerBreakdownConst`,
  `ProbabilityTheory.minskerBreakdownConst_three_eighths`,
  `ProbabilityTheory.minskerBreakdownConst_sqrt_three_div`, `ProbabilityTheory.bernoulliKL_pos`,
  `ProbabilityTheory.one_ninth_le_bernoulliKL_one_ninth_three_eighths`,
  `ProbabilityTheory.bernoulliKL_one_ninth_three_eighths_ge`: analytic bounds on
  `minskerBreakdownConst` and `bernoulliKL`.
* `ProbabilityTheory.norm_sub_le_minskerBreakdownConst_mul_of_isGeometricMedian`,
  `ProbabilityTheory.norm_geometricMedian_sub_le_minskerBreakdownConst_mul`: Minsker's
  deterministic Hilbert-space breakdown bound below contamination fraction `1 / 2`.
* `ProbabilityTheory.measureReal_card_filter_gt_ge_le_exp_bernoulliKL`,
  `ProbabilityTheory.measureReal_card_filter_gt_lt_le_exp_bernoulliKL`,
  `ProbabilityTheory.measureReal_gt_minskerBreakdownConst_mul_le`,
  `ProbabilityTheory.measureReal_ge_four_mul_of_second_moment_le`,
  `ProbabilityTheory.measureReal_gt_four_mul_of_second_moment_le`: Bernoulli Kullback–Leibler
  Chernoff bounds, exponential Hilbert-space concentration, and `4 R` second-moment tail bounds.
* `ProbabilityTheory.exists_euclidean_outlier_resistance`,
  `ProbabilityTheory.exists_breakdown_at_half`: planar outlier-resistance and `1 / 2`-breakdown
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* J. B. S. Haldane, *Note on the median of a multivariate distribution*, Biometrika 35 (1948),
  414–417, doi:10.1093/biomet/35.3-4.414.
* J. H. B. Kemperman, *The median of a finite measure on a Banach space*, in *Statistical Data
  Analysis Based on the $L_1$-Norm and Related Methods* (Neuchâtel, 1987), North-Holland, 1987,
  217–230.
* S. Minsker, *Geometric median and robust estimation in Banach spaces*, Bernoulli 21(4) (2015),
  2308–2335, doi:10.3150/14-bej645, arXiv:1308.1334.
* P. J. Huber and E. M. Ronchetti, *Robust Statistics*, 2nd ed., John Wiley & Sons, 2009,
  doi:10.1002/9780470434697.
* I. Diakonikolas and D. M. Kane, *Algorithmic High-Dimensional Robust Statistics*, Cambridge
  University Press, 2023, doi:10.1017/9781108943161.

## Tags

geometric median, spatial median, breakdown point, concentration inequality, Minsker
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

section Seminormed

variable {ι κ E F : Type*} [Fintype ι] [SeminormedAddCommGroup E]

/-- The **geometric median objective** (Fermat–Weber loss) `∑ i : ι, ‖y i - z‖`. -/
@[expose] def geometricMedianLoss (y : ι → E) (z : E) : ℝ := ∑ i : ι, ‖y i - z‖

lemma geometricMedianLoss_def :
    (geometricMedianLoss : (ι → E) → E → ℝ) = fun y z ↦ ∑ i : ι, ‖y i - z‖ := rfl

@[simp, grind =] lemma geometricMedianLoss_apply (y : ι → E) (z : E) :
    geometricMedianLoss y z = ∑ i : ι, ‖y i - z‖ := rfl

/-- Nonnegativity of `ProbabilityTheory.geometricMedianLoss`. -/
theorem geometricMedianLoss_nonneg (y : ι → E) (z : E) : 0 ≤ geometricMedianLoss y z :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Vanishing of `ProbabilityTheory.geometricMedianLoss` on an empty index type. -/
lemma geometricMedianLoss_of_isEmpty [IsEmpty ι] (y : ι → E) (z : E) :
    geometricMedianLoss y z = 0 := by simp [geometricMedianLoss_apply]

/-- Continuity of `z ↦ geometricMedianLoss y z`. -/
@[fun_prop] theorem continuous_geometricMedianLoss (y : ι → E) :
    Continuous (geometricMedianLoss y) := by
  unfold geometricMedianLoss
  fun_prop

/-- Convexity of `z ↦ geometricMedianLoss y z` on any real seminormed space. -/
theorem convexOn_geometricMedianLoss [NormedSpace ℝ E] (y : ι → E) :
    ConvexOn ℝ Set.univ (geometricMedianLoss y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [geometricMedianLoss_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdecomp : y i - (a • z₁ + b • z₂) = a • (y i - z₁) + b • (y i - z₂) := by
    calc y i - (a • z₁ + b • z₂) = (a + b) • y i - (a • z₁ + b • z₂) := by rw [hab, one_smul]
      _ = a • (y i - z₁) + b • (y i - z₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])

/-- Translation invariance of `ProbabilityTheory.geometricMedianLoss` under `· + c`. -/
theorem geometricMedianLoss_add_right (y : ι → E) (z c : E) :
    geometricMedianLoss (fun i ↦ y i + c) (z + c) = geometricMedianLoss y z := by
  simp only [geometricMedianLoss_apply, add_sub_add_right_eq_sub]

/-- Translation invariance of `ProbabilityTheory.geometricMedianLoss` under `· - c`. -/
theorem geometricMedianLoss_sub_right (y : ι → E) (z c : E) :
    geometricMedianLoss (fun i ↦ y i - c) (z - c) = geometricMedianLoss y z := by
  simp only [geometricMedianLoss_apply, sub_sub_sub_cancel_right]

/-- Reindexing invariance of `ProbabilityTheory.geometricMedianLoss` along a bijection. -/
theorem geometricMedianLoss_comp_equiv [Fintype κ] (e : κ ≃ ι) (y : ι → E) (z : E) :
    geometricMedianLoss (y ∘ e) z = geometricMedianLoss y z := Equiv.sum_comp e fun i ↦ ‖y i - z‖

/-- Invariance of `ProbabilityTheory.geometricMedianLoss` under any metric isometry. -/
theorem geometricMedianLoss_comp_isometry [SeminormedAddCommGroup F] {f : E → F} (hf : Isometry f)
    (y : ι → E) (z : E) : geometricMedianLoss (fun i ↦ f (y i)) (f z) = geometricMedianLoss y z :=
  by simp only [geometricMedianLoss_apply, ← dist_eq_norm, hf.dist_eq]

/-- A point `z : E` is a **geometric median** of `y` if it minimizes `geometricMedianLoss y`. -/
@[expose] def IsGeometricMedian (y : ι → E) (z : E) : Prop :=
  ∀ w : E, geometricMedianLoss y z ≤ geometricMedianLoss y w

lemma isGeometricMedian_def : (IsGeometricMedian : (ι → E) → E → Prop) =
    fun y z ↦ ∀ w : E, geometricMedianLoss y z ≤ geometricMedianLoss y w := rfl

@[simp, grind =] lemma isGeometricMedian_iff {y : ι → E} {z : E} :
    IsGeometricMedian y z ↔ ∀ w : E, geometricMedianLoss y z ≤ geometricMedianLoss y w := Iff.rfl

/-- Over an empty index type, every point is a geometric median. -/
theorem isGeometricMedian_of_isEmpty [IsEmpty ι] (y : ι → E) (z : E) : IsGeometricMedian y z :=
  fun _ ↦ by simp

/-- A constant family `fun _ ↦ c` has `c` as a geometric median. -/
theorem isGeometricMedian_const (c : E) : IsGeometricMedian (fun _ : ι ↦ c) c := fun _ ↦ by
  simp only [geometricMedianLoss_apply, sub_self, norm_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Translation equivariance of `ProbabilityTheory.IsGeometricMedian`. -/
theorem isGeometricMedian_add_right {y : ι → E} {z : E} (c : E) :
    IsGeometricMedian (fun i ↦ y i + c) (z + c) ↔ IsGeometricMedian y z := by
  constructor <;> intro h w
  · simpa only [geometricMedianLoss_add_right] using h (w + c)
  · have h1 := geometricMedianLoss_add_right y (w - c) c
    rw [sub_add_cancel] at h1; rw [geometricMedianLoss_add_right, h1]; exact h (w - c)

/-- Isometric-equivalence equivariance of `ProbabilityTheory.IsGeometricMedian`. -/
theorem isGeometricMedian_comp_isometryEquiv [SeminormedAddCommGroup F] (f : E ≃ᵢ F) {y : ι → E}
    {z : E} : IsGeometricMedian (fun i ↦ f (y i)) (f z) ↔ IsGeometricMedian y z := by
  constructor <;> intro h w
  · simpa only [geometricMedianLoss_comp_isometry f.isometry] using h (f w)
  · have h1 := geometricMedianLoss_comp_isometry f.isometry y (f.symm w)
    rw [f.apply_symm_apply] at h1; rw [geometricMedianLoss_comp_isometry f.isometry, h1]
    exact h (f.symm w)

/-- **General `2 * r` ball containment**: for nonempty `ι`, if `∀ i, ‖y i - θ‖ ≤ r` and `z` is a
geometric median of `y`, then `‖z - θ‖ ≤ 2 * r`. -/
theorem norm_sub_le_two_mul_of_isGeometricMedian [Nonempty ι] {y : ι → E} {θ z : E} {r : ℝ}
    (hy : ∀ i, ‖y i - θ‖ ≤ r) (hz : IsGeometricMedian y z) : ‖z - θ‖ ≤ 2 * r := by
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_θ : geometricMedianLoss y θ ≤ Fintype.card ι * r :=
    (Finset.sum_le_sum fun i _ ↦ hy i).trans_eq (by simp)
  have htri : Fintype.card ι * ‖z - θ‖ ≤ geometricMedianLoss y θ + geometricMedianLoss y z := by
    calc Fintype.card ι * ‖z - θ‖ = ∑ _i : ι, ‖z - θ‖ := by simp
      _ ≤ ∑ i : ι, (‖y i - θ‖ + ‖y i - z‖) := Finset.sum_le_sum fun i _ ↦ by
        have h := norm_sub_le (y i - θ) (y i - z); rwa [sub_sub_sub_cancel_left] at h
      _ = geometricMedianLoss y θ + geometricMedianLoss y z := Finset.sum_add_distrib
  nlinarith [hz θ]

end Seminormed

section NormedStructure

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]

/-- For nonempty `ι` and separated norm, `c` is the unique geometric median of `fun _ ↦ c`. -/
theorem eq_of_isGeometricMedian_const {c z : E} (hz : IsGeometricMedian (fun _ : ι ↦ c) z) :
    z = c := by
  have hle := hz c
  simp only [geometricMedianLoss_apply, sub_self, norm_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_zero] at hle
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hpos))).symm

/-- **Sharp Hilbert-space ball containment**: for nonempty `ι`, if `∀ i, ‖y i - θ‖ ≤ r` and `z` is
a geometric median of `y`, then `‖z - θ‖ ≤ r`. -/
theorem norm_sub_le_of_isGeometricMedian [InnerProductSpace ℝ E] {y : ι → E} {θ z : E} {r : ℝ}
    (hy : ∀ i, ‖y i - θ‖ ≤ r) (hz : IsGeometricMedian y z) : ‖z - θ‖ ≤ r := by
  by_contra hlt; push Not at hlt; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr : 0 ≤ r := (norm_nonneg _).trans (hy i₀)
  set D : ℝ := ‖z - θ‖; have hD : 0 < D := hr.trans_lt hlt
  set s : ℝ := r / D; have hs_nn : 0 ≤ s := div_nonneg hr hD.le
  have hs_lt : s < 1 := (div_lt_one hD).mpr hlt; let w : E := θ + s • (z - θ)
  have hstrict : ∀ i : ι, ‖y i - w‖ < ‖y i - z‖ := fun i ↦ by
    set u : E := y i - θ; set v : E := z - θ
    rw [show y i - z = u - v by dsimp only [u, v]; abel,
      show y i - w = u - s • v by dsimp only [u, v, w]; abel]
    have hcs : ⟪u, v⟫ ≤ r * D :=
      (real_inner_le_norm u v).trans (mul_le_mul_of_nonneg_right (hy i) hD.le)
    have hsq_z : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + D ^ 2 := norm_sub_sq_real u v
    have hsq_w : ‖u - s • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * ⟪u, v⟫ + s ^ 2 * D ^ 2 := by
      rw [norm_sub_sq_real u (s • v), inner_smul_right, norm_smul_of_nonneg hs_nn]; ring
    have h1 : (1 + s) * D ^ 2 = D ^ 2 + r * D := by
      calc (1 + s) * D ^ 2 = D ^ 2 + (s * D) * D := by ring
        _ = D ^ 2 + r * D := by rw [div_mul_cancel₀ r hD.ne']
    have hident : ‖u - v‖ ^ 2 - ‖u - s • v‖ ^ 2 = (1 - s) * ((1 + s) * D ^ 2 - 2 * ⟪u, v⟫) := by
      rw [hsq_z, hsq_w]; ring
    have hfactor : 0 < (1 + s) * D ^ 2 - 2 * ⟪u, v⟫ := by
      nlinarith [mul_lt_mul_of_pos_right hlt hD]
    have hdiff : ‖u - s • v‖ ^ 2 < ‖u - v‖ ^ 2 := by
      linarith [hident, mul_pos (sub_pos.mpr hs_lt) hfactor]
    nlinarith [norm_nonneg (u - s • v), norm_nonneg (u - v)]
  exact (hz w).not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hstrict i)

end NormedStructure

section ProperExistence

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [ProperSpace E]

/-- **Existence of the geometric median on proper normed spaces**. -/
theorem exists_isGeometricMedian (y : ι → E) : ∃ z : E, IsGeometricMedian y z := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · exact ⟨0, isGeometricMedian_of_isEmpty y 0⟩
  · set R : ℝ := geometricMedianLoss y (y i₀)
    have hR : 0 ≤ R := geometricMedianLoss_nonneg y (y i₀)
    obtain ⟨z, _, hz_min⟩ := (isCompact_closedBall (y i₀) R).exists_isMinOn
      ⟨y i₀, Metric.mem_closedBall_self hR⟩ (continuous_geometricMedianLoss y).continuousOn
    refine ⟨z, fun w ↦ ?_⟩
    by_cases hw : w ∈ Metric.closedBall (y i₀) R
    · exact hz_min hw
    · rw [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hw
      exact (hz_min (Metric.mem_closedBall_self hR)).trans
        (hw.le.trans (Finset.single_le_sum (fun i _ ↦ norm_nonneg (y i - w)) (Finset.mem_univ i₀)))

/-- Canonical selector returning a geometric median of `y : ι → E` (`0` when `ι` is empty). -/
@[expose] noncomputable def geometricMedian (y : ι → E) : E :=
  if Fintype.card ι = 0 then 0 else (exists_isGeometricMedian y).choose

lemma geometricMedian_def (y : ι → E) :
    geometricMedian y = if Fintype.card ι = 0 then 0 else (exists_isGeometricMedian y).choose := rfl

@[simp] lemma geometricMedian_of_isEmpty [IsEmpty ι] (y : ι → E) : geometricMedian y = 0 := by
  simp [geometricMedian_def]

/-- `ProbabilityTheory.geometricMedian y` is always a geometric median of `y`. -/
theorem isGeometricMedian_geometricMedian (y : ι → E) :
    IsGeometricMedian y (geometricMedian y) := by
  rw [geometricMedian_def]; split_ifs with hcard
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard; exact isGeometricMedian_of_isEmpty y 0
  · exact (exists_isGeometricMedian y).choose_spec

/-- On a nonempty finite index type, `geometricMedian (fun _ ↦ c) = c`. -/
@[simp] theorem geometricMedian_const [Nonempty ι] (c : E) :
    geometricMedian (fun _ : ι ↦ c) = c :=
  eq_of_isGeometricMedian_const (isGeometricMedian_geometricMedian (fun _ : ι ↦ c))

end ProperExistence

section LinearPullback

variable {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_isMin_sum_norm_comp_of_finiteDimensional_range
    (L : V →ₗ[ℝ] E) [FiniteDimensional ℝ (LinearMap.range L)] (y : ι → V) :
    ∃ z : V, ∀ w : V, (∑ i : ι, ‖L (y i - z)‖) ≤ ∑ i : ι, ‖L (y i - w)‖ := by
  let yRange : ι → LinearMap.range L := fun i ↦ ⟨L (y i), y i, rfl⟩
  have hterm : ∀ (v : V) (i : ι), ‖yRange i - ⟨L v, v, rfl⟩‖ = ‖L (y i - v)‖ := fun v i ↦ by
    change ‖L (y i) - L v‖ = ‖L (y i - v)‖; rw [map_sub]
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := exists_isGeometricMedian yRange
  exact ⟨z, fun w ↦ by simpa only [geometricMedianLoss_apply, hterm] using hz ⟨L w, w, rfl⟩⟩

/-- **Linear-seminorm geometric median existence (finite-dimensional domain)**. -/
theorem exists_isMin_sum_norm_comp [Module.Finite ℝ V] (L : V →ₗ[ℝ] E) (y : ι → V) :
    ∃ z : V, ∀ w : V, (∑ i : ι, ‖L (y i - z)‖) ≤ ∑ i : ι, ‖L (y i - w)‖ :=
  exists_isMin_sum_norm_comp_of_finiteDimensional_range L y

/-- **Linear-seminorm geometric median existence (finite-dimensional codomain)**. -/
theorem exists_isMin_sum_norm_comp_of_finiteDimensional [FiniteDimensional ℝ E]
    (L : V →ₗ[ℝ] E) (y : ι → V) :
    ∃ z : V, ∀ w : V, (∑ i : ι, ‖L (y i - z)‖) ≤ ∑ i : ι, ‖L (y i - w)‖ :=
  exists_isMin_sum_norm_comp_of_finiteDimensional_range L y

end LinearPullback

section ConstantsAndKL

/-- **Minsker's breakdown constant** `C_α = (1 - α) / √(1 - 2 α)`. -/
@[expose] noncomputable def minskerBreakdownConst (α : ℝ) : ℝ :=
  (1 - α) / Real.sqrt (1 - 2 * α)

lemma minskerBreakdownConst_def :
    minskerBreakdownConst = fun α ↦ (1 - α) / Real.sqrt (1 - 2 * α) := rfl

@[simp, grind =] lemma minskerBreakdownConst_apply (α : ℝ) :
    minskerBreakdownConst α = (1 - α) / Real.sqrt (1 - 2 * α) := rfl

lemma minskerBreakdownConst_zero : minskerBreakdownConst 0 = 1 := by
  simp [minskerBreakdownConst_apply]

/-- Positivity of `ProbabilityTheory.minskerBreakdownConst α` for `α < 1 / 2`. -/
theorem minskerBreakdownConst_pos {α : ℝ} (hα : α < 1 / 2) : 0 < minskerBreakdownConst α :=
  div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

/-- Strict lower bound `1 < minskerBreakdownConst α` on `0 < α < 1 / 2`. -/
theorem one_lt_minskerBreakdownConst {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    1 < minskerBreakdownConst α := by
  rw [minskerBreakdownConst_apply, one_lt_div (Real.sqrt_pos.mpr (by linarith)),
    Real.sqrt_lt' (by linarith)]; nlinarith [sq_pos_of_pos hα0]

/-- Exact rational evaluation `minskerBreakdownConst (3 / 8) = 5 / 4`. -/
theorem minskerBreakdownConst_three_eighths : minskerBreakdownConst (3 / 8) = 5 / 4 := by
  rw [minskerBreakdownConst_apply,
    show (1 : ℝ) - 2 * (3 / 8) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact evaluation `minskerBreakdownConst (√3 / (2 + √3)) = 2`. -/
theorem minskerBreakdownConst_sqrt_three_div :
    minskerBreakdownConst (Real.sqrt 3 / (2 + Real.sqrt 3)) = 2 := by
  rw [minskerBreakdownConst_apply]; set s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : 0 < 2 + s := by linarith
  have hnum : 1 - s / (2 + s) = 2 / (2 + s) := by field_simp [hden.ne']; ring
  have hrad : 1 - 2 * (s / (2 + s)) = (1 / (2 + s)) ^ 2 := by
    field_simp [hden.ne']; nlinarith [hs_sq]
  rw [hnum, hrad, Real.sqrt_sq (by positivity)]; field_simp [hden.ne']

/-- Strict positivity of `ProbabilityTheory.bernoulliKL p x` for `p ∈ (0, 1)` and distinct
`x ∈ [0, 1]`. -/
theorem bernoulliKL_pos {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ p) : 0 < bernoulliKL p x := by
  rw [← bernoulliKL_self hp0 hp1]
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictAntiOn_bernoulliKL hp0 hp1 ⟨hx0, hlt.le⟩ ⟨hp0.le, le_rfl⟩ hlt
  · exact strictMonoOn_bernoulliKL hp0 hp1 ⟨le_rfl, hp1.le⟩ ⟨hgt.le, hx1⟩ hgt

/-- Exact rational lower bound `1 / 9 ≤ bernoulliKL (1 / 9) (3 / 8)`. -/
theorem one_ninth_le_bernoulliKL_one_ninth_three_eighths :
    (1 / 9 : ℝ) ≤ bernoulliKL (1 / 9) (3 / 8) := by
  rw [bernoulliKL_def, show (3 / 8 : ℝ) / (1 / 9) = ((2 / 3 : ℝ)⁻¹) ^ 3 by norm_num,
    show ((1 : ℝ) - 3 / 8) / (1 - 1 / 9) = (64 / 45 : ℝ)⁻¹ by norm_num, Real.log_pow, Real.log_inv,
    Real.log_inv, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64 / 45),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]

/-- Decimal lower bound `0.1070 ≤ bernoulliKL (1 / 9) (3 / 8)`. -/
theorem bernoulliKL_one_ninth_three_eighths_ge :
    (0.1070 : ℝ) ≤ bernoulliKL (1 / 9) (3 / 8) :=
  (by norm_num : (0.1070 : ℝ) ≤ 1 / 9).trans one_ninth_le_bernoulliKL_one_ninth_three_eighths

end ConstantsAndKL

section BreakdownBound

variable {ι E : Type*}

private lemma sqrt_sq_sub_sq_mul_norm_le_mul_inner [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e w : E} {D r : ℝ} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ r) (hr : 0 ≤ r) (hrD : r < D) :
    Real.sqrt (D ^ 2 - r ^ 2) * ‖D • e - w‖ ≤ D * ⟪D • e - w, e⟫ := by
  have hD : 0 < D := hr.trans_lt hrD
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set a : ℝ := ⟪w, e⟫; set wp : E := w - a • e
  have hwp_orth : ⟪wp, e⟫ = 0 := by
    dsimp only [wp]; rw [inner_sub_left, inner_smul_left, hee]; simp [a]
  have hw_sq : ‖wp‖ ^ 2 + a ^ 2 ≤ r ^ 2 := by
    have hpyth : ‖w‖ ^ 2 = ‖wp‖ ^ 2 + a ^ 2 := by
      rw [show w = wp + a • e by dsimp only [wp]; abel, norm_add_sq_real wp (a • e),
        inner_smul_right, hwp_orth, norm_smul, he]; simp [sq_abs]
    nlinarith [mul_self_le_mul_self (norm_nonneg w) hw]
  have ha_lt_D : a < D := by nlinarith [sq_nonneg ‖wp‖]
  have hv_sq : ‖D • e - w‖ ^ 2 ≤ (D - a) ^ 2 + (r ^ 2 - a ^ 2) := by
    have hpyth : ‖(D - a) • e - wp‖ ^ 2 = (D - a) ^ 2 + ‖wp‖ ^ 2 := by
      rw [norm_sub_sq_real ((D - a) • e) wp, inner_smul_left, real_inner_comm wp e, hwp_orth,
        norm_smul, he]; simp [sq_abs]
    rw [show D • e - w = (D - a) • e - wp by dsimp only [wp]; rw [sub_smul]; abel, hpyth]; linarith
  have hDr_nn : 0 ≤ D ^ 2 - r ^ 2 := by nlinarith
  rw [show ⟪D • e - w, e⟫ = D - a by rw [inner_sub_left, inner_smul_left, hee]; simp [a]]
  have hrhs_nn : 0 ≤ D * (D - a) := mul_nonneg hD.le (sub_pos.mpr ha_lt_D).le
  have hlhs_nn : 0 ≤ Real.sqrt (D ^ 2 - r ^ 2) * ‖D • e - w‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq_le : (Real.sqrt (D ^ 2 - r ^ 2) * ‖D • e - w‖) ^ 2 ≤ (D * (D - a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDr_nn]
    exact (mul_le_mul_of_nonneg_left hv_sq hDr_nn).trans (by nlinarith [sq_nonneg (D * a - r ^ 2)])
  simpa [abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn] using sq_le_sq.mp hsq_le

private lemma minsker_cone_const_lt {α r D : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr : 0 ≤ r) (hrD : r < D) (hgt : minskerBreakdownConst α * r < D) :
    α / (1 - α) < Real.sqrt (D ^ 2 - r ^ 2) / D := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h1a : 0 < 1 - α := by linarith
  have hD : 0 < D := hr.trans_lt hrD
  have hmul : (1 - α) * r < D * Real.sqrt (1 - 2 * α) := by
    rwa [minskerBreakdownConst_apply, div_mul_eq_mul_div,
      div_lt_iff₀ (Real.sqrt_pos.mpr h12)] at hgt
  have hsq : ((1 - α) * r) ^ 2 < (D * Real.sqrt (1 - 2 * α)) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_of_pos (by positivity)])
  rw [mul_pow, mul_pow, Real.sq_sqrt h12.le] at hsq
  have hDr_sq : (α * D) ^ 2 < ((1 - α) * Real.sqrt (D ^ 2 - r ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
  have hlt_mul : α * D < (1 - α) * Real.sqrt (D ^ 2 - r ^ 2) := by
    by_contra hle; push Not at hle; nlinarith [mul_self_le_mul_self (by positivity) hle]
  rw [div_lt_div_iff₀ h1a hD]; linarith

private lemma minsker_good_point_decrease [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y θ z e : E} {D r c γ t : ℝ} (hr : 0 ≤ r) (hrD : r < D)
    (he_norm : ‖e‖ = 1) (hDe : D • e = z - θ) (hy : ‖y - θ‖ ≤ r)
    (hc_def : c = Real.sqrt (D ^ 2 - r ^ 2) / D) (hγ_pos : 0 < γ) (hcγ_pos : 0 < c - γ)
    (ht_pos : 0 < t) (ht_eq : (1 + c) * t = 2 * γ * (D - r)) :
    t * (c - γ) ≤ ‖y - z‖ - ‖y - (z - t • e)‖ := by
  have hD_pos : 0 < D := hr.trans_lt hrD
  set u : E := z - y
  have hu_eq : u = D • e - (y - θ) := by dsimp only [u]; rw [hDe]; abel
  rw [norm_sub_rev y z, norm_sub_rev y (z - t • e),
    show (z - t • e) - y = u - t • e by dsimp only [u]; abel]
  have hu_ge : D - r ≤ ‖u‖ := by
    have htri : D ≤ ‖u‖ + ‖y - θ‖ := by
      rw [show z - θ = u + (y - θ) by dsimp only [u]; abel] at hDe
      have htri' := norm_add_le u (y - θ)
      rwa [← hDe, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hD_pos] at htri'
    linarith
  have hcone := sqrt_sq_sub_sq_mul_norm_le_mul_inner he_norm hy hr hrD
  rw [← hu_eq] at hcone
  have hinner_ge : c * ‖u‖ ≤ ⟪u, e⟫ := by
    rw [hc_def, div_mul_eq_mul_div, div_le_iff₀ hD_pos]; linarith
  have hV_le : ‖u - t • e‖ ≤ ‖u‖ + t := (norm_sub_le u (t • e)).trans_eq
    (by rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos])
  have hsum_pos : 0 < ‖u‖ + ‖u - t • e‖ :=
    add_pos_of_pos_of_nonneg ((sub_pos.mpr hrD).trans_le hu_ge) (norm_nonneg _)
  have hdiff_sq : (‖u‖ - ‖u - t • e‖) * (‖u‖ + ‖u - t • e‖) = t * (2 * ⟪u, e⟫ - t) := by
    calc (‖u‖ - ‖u - t • e‖) * (‖u‖ + ‖u - t • e‖) = ‖u‖ ^ 2 - ‖u - t • e‖ ^ 2 := by ring
      _ = t * (2 * ⟪u, e⟫ - t) := by
        rw [norm_sub_sq_real u (t • e), inner_smul_right, norm_smul, he_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos ht_pos]; ring
  have h2I : (c - γ) * (2 * ‖u‖ + t) ≤ 2 * ⟪u, e⟫ - t := by
    nlinarith [ht_eq, mul_le_mul_of_nonneg_left hu_ge hγ_pos.le]
  have htcγ : 0 ≤ t * (c - γ) := mul_nonneg ht_pos.le hcγ_pos.le
  have hmul_le : t * (c - γ) * (‖u‖ + ‖u - t • e‖) ≤
      (‖u‖ - ‖u - t • e‖) * (‖u‖ + ‖u - t • e‖) := by
    rw [hdiff_sq]
    calc t * (c - γ) * (‖u‖ + ‖u - t • e‖) ≤ t * (c - γ) * (2 * ‖u‖ + t) :=
          mul_le_mul_of_nonneg_left (by linarith [hV_le]) htcγ
      _ = t * ((c - γ) * (2 * ‖u‖ + t)) := by ring
      _ ≤ t * (2 * ⟪u, e⟫ - t) := mul_le_mul_of_nonneg_left h2I ht_pos.le
  exact le_of_mul_le_mul_right hmul_le hsum_pos

/-- **Minsker's deterministic Hilbert-space breakdown bound**: for nonempty `ι` and `α < 1 / 2`, if
`z` is a geometric median of `y` and at most `α * card ι` points satisfy `r < ‖y i - θ‖`, then
`‖z - θ‖ ≤ minskerBreakdownConst α * r`. -/
theorem norm_sub_le_minskerBreakdownConst_mul_of_isGeometricMedian [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {θ z : E} {α r : ℝ}
    (hα : α < 1 / 2) (hz : IsGeometricMedian y z)
    (hbad : ((Finset.univ.filter fun i : ι ↦ r < ‖y i - θ‖).card : ℝ) ≤ α * Fintype.card ι) :
    ‖z - θ‖ ≤ minskerBreakdownConst α * r := by
  classical
  -- Step 1: Partition indices into `bad` (`‖y i - θ‖ > r`) and `good` (`‖y i - θ‖ ≤ r`).
  set K : ℕ := Fintype.card ι; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr Fintype.card_pos
  set bad : Finset ι := Finset.univ.filter fun i : ι ↦ r < ‖y i - θ‖
  set good : Finset ι := Finset.univ.filter fun i : ι ↦ ¬ r < ‖y i - θ‖
  have hpart_real : (bad.card : ℝ) + (good.card : ℝ) = K := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (fun i : ι ↦ r < ‖y i - θ‖)
  have hbad_nn : (0 : ℝ) ≤ bad.card := Nat.cast_nonneg _
  have hα_nn : 0 ≤ α := by nlinarith
  have hgood_ge : (1 - α) * K ≤ good.card := by linarith
  have hgood_pos : (0 : ℝ) < good.card := by nlinarith
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hgood_pos)
  have hr : 0 ≤ r := (norm_nonneg _).trans (not_lt.mp (Finset.mem_filter.mp hi₀).2)
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · rw [minskerBreakdownConst_zero, one_mul]
    have hbad_zero : bad.card = 0 := by exact_mod_cast le_antisymm (by simpa using hbad) hbad_nn
    refine norm_sub_le_of_isGeometricMedian (fun i ↦ ?_) hz
    by_contra hgt
    have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩
    rw [Finset.card_eq_zero.mp hbad_zero] at hmem; exact Finset.notMem_empty i hmem
  · -- Step 2: For `0 < α < 1 / 2`, assume `‖z - θ‖ > C_α * r` and choose radial step size `t`.
    by_contra hgt; push Not at hgt; set D : ℝ := ‖z - θ‖
    have hrD : r < D :=
      (le_mul_of_one_le_left hr (one_lt_minskerBreakdownConst hα_pos hα).le).trans_lt hgt
    have hD_pos : 0 < D := hr.trans_lt hrD; let e : E := D⁻¹ • (z - θ)
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos)]
      exact inv_mul_cancel₀ hD_pos.ne'
    have hDe : D • e = z - θ := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
    set c : ℝ := Real.sqrt (D ^ 2 - r ^ 2) / D
    have hc_gt : α / (1 - α) < c := minsker_cone_const_lt hα_pos hα hr hrD hgt
    have hc_pos : 0 < c := (div_pos hα_pos (by linarith)).trans hc_gt
    have hGc_gt : (bad.card : ℝ) < (good.card : ℝ) * c := by
      have h1a : 0 < 1 - α := by linarith
      have h1 : α * (K : ℝ) = (1 - α) * K * (α / (1 - α)) := by field_simp [h1a.ne']
      linarith [mul_lt_mul_of_pos_left hc_gt (mul_pos h1a hK_pos),
        mul_le_mul_of_nonneg_right hgood_ge hc_pos.le]
    set γ : ℝ := ((good.card : ℝ) * c - bad.card) / (2 * good.card)
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hGc_gt) (by positivity)
    have hcγ_pos : 0 < c - γ := by
      rw [show c - γ = ((good.card : ℝ) * c + bad.card) / (2 * good.card) by
        dsimp only [γ]; field_simp [hgood_pos.ne']; ring]; positivity
    have hG_strict : (bad.card : ℝ) < (good.card : ℝ) * (c - γ) := by
      have hident : (good.card : ℝ) * (c - γ) = ((good.card : ℝ) * c + bad.card) / 2 := by
        dsimp only [γ]; field_simp [hgood_pos.ne']; ring
      linarith
    set t : ℝ := 2 * γ * (D - r) / (1 + c); let zt : E := z - t • e
    have ht_pos : 0 < t := div_pos (by nlinarith) (by positivity)
    have ht_eq : (1 + c) * t = 2 * γ * (D - r) := by
      dsimp only [t]; field_simp [(by positivity : (0 : ℝ) < 1 + c).ne']
    -- Step 3: Perturb `z` to `z - t • e` and contradict minimality of `z`.
    have hbad_step : ∀ i ∈ bad, ‖y i - zt‖ - ‖y i - z‖ ≤ t := fun i _ ↦ by
      have htri : ‖y i - zt‖ ≤ ‖y i - z‖ + ‖t • e‖ := by
        rw [show y i - zt = (y i - z) + t • e by dsimp only [zt]; abel]; exact norm_add_le _ _
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos] at htri; linarith
    have hgood_step : ∀ i ∈ good, t * (c - γ) ≤ ‖y i - z‖ - ‖y i - zt‖ := fun i hi ↦
      minsker_good_point_decrease hr hrD he_norm hDe (not_lt.mp (Finset.mem_filter.mp hi).2)
        rfl hγ_pos hcγ_pos ht_pos ht_eq
    have hsplit_loss : ∀ w : E,
        geometricMedianLoss y w = (∑ i ∈ bad, ‖y i - w‖) + ∑ i ∈ good, ‖y i - w‖ := fun w ↦
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ r < ‖y i - θ‖)
        (fun i ↦ ‖y i - w‖)).symm
    have hbad_sum : (∑ i ∈ bad, ‖y i - zt‖) - ∑ i ∈ bad, ‖y i - z‖ ≤ bad.card * t := by
      rw [← Finset.sum_sub_distrib]; exact (Finset.sum_le_sum hbad_step).trans_eq (by simp)
    have hgood_sum : (good.card : ℝ) * (t * (c - γ)) ≤
        (∑ i ∈ good, ‖y i - z‖) - ∑ i ∈ good, ‖y i - zt‖ := by
      rw [← Finset.sum_sub_distrib]
      exact (by simp : (good.card : ℝ) * (t * (c - γ)) =
        ∑ _i ∈ good, t * (c - γ)).trans_le (Finset.sum_le_sum hgood_step)
    have hstrict_loss : geometricMedianLoss y zt < geometricMedianLoss y z := by
      rw [hsplit_loss zt, hsplit_loss z]
      linarith [hbad_sum, hgood_sum, mul_lt_mul_of_pos_right hG_strict ht_pos]
    exact (hz zt).not_gt hstrict_loss

/-- Specialization of Minsker's breakdown bound to `ProbabilityTheory.geometricMedian`. -/
theorem norm_geometricMedian_sub_le_minskerBreakdownConst_mul [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {y : ι → E} {θ : E} {α r : ℝ}
    (hα : α < 1 / 2)
    (hbad : ((Finset.univ.filter fun i : ι ↦ r < ‖y i - θ‖).card : ℝ) ≤ α * Fintype.card ι) :
    ‖geometricMedian y - θ‖ ≤ minskerBreakdownConst α * r :=
  norm_sub_le_minskerBreakdownConst_mul_of_isGeometricMedian hα
    (isGeometricMedian_geometricMedian y) hbad

end BreakdownBound

section Concentration

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]

/-- **Bernoulli KL Chernoff bound for exceedance counts (closed tail)**: if `d : ι → Ω → ℝ` is
mutually independent with `P.real {ω | r < d i ω} ≤ p` (`0 < p < α < 1`), then
`P.real {ω | α * card ι ≤ #{i | r < d i ω}} ≤ exp (-card ι * bernoulliKL p α)`. -/
theorem measureReal_card_filter_gt_ge_le_exp_bernoulliKL {d : ι → Ω → ℝ} {r α p : ℝ}
    (hIndep : iIndepFun d P) (hMeas : ∀ i, AEMeasurable (d i) P)
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hp : ∀ i, P.real {ω | r < d i ω} ≤ p) :
    P.real {ω | α * Fintype.card ι ≤ ((Finset.univ.filter fun i : ι ↦ r < d i ω).card : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) * bernoulliKL p α) := by
  classical
  -- Step 1: Convert exceedances into independent `[0, 1]`-valued indicators `Z i` with mean `≤ p`.
  let g : ℝ → ℝ := fun x ↦ if r < x then 1 else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  let Z : ι → Ω → ℝ := fun i ω ↦ g (d i ω)
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i ↦ hg_meas.comp_aemeasurable (hMeas i)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : ∀ i, P[Z i] ≤ p := fun i ↦ by
    have hset : Z i = {ω | r < d i ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
    have hnull : NullMeasurableSet {ω | r < d i ω} P := (hMeas i).nullMeasurable measurableSet_Ioi
    rw [hset, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]; exact hp i
  -- Step 2: Bound the MGF of `∑ i, Z i` at the optimal Chernoff tilt `t = log (α(1-p) / p(1-α))`.
  have h1α : 0 < 1 - α := sub_pos.mpr hα1; have h1p : 0 < 1 - p := by linarith
  have hα0 : 0 < α := hp0.trans hpα; set ratio : ℝ := α * (1 - p) / (p * (1 - α))
  have hratio_gt : 1 < ratio := by dsimp only [ratio]; rw [one_lt_div (mul_pos hp0 h1α)]; nlinarith
  set t : ℝ := Real.log ratio; have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hexp_t : Real.exp t = ratio := Real.exp_log (zero_lt_one.trans hratio_gt)
  have hexp_sub_nn : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht_pos.le]
  have hmgf_single : ∀ i : ι, mgf (Z i) P t ≤ (1 - p) / (1 - α) := fun i ↦ by
    calc mgf (Z i) P t ≤ 1 + P[Z i] * (Real.exp t - 1) :=
          mgf_le_one_add_integral_mul_exp_sub_one (hZ_meas i) (hZ_Icc i) t
      _ ≤ 1 + p * (Real.exp t - 1) := by gcongr; exact hZ_int i
      _ = (1 - p) / (1 - α) := by
        rw [hexp_t]; dsimp only [ratio]; field_simp [hp0.ne', h1α.ne']; ring
  have hmgf_sum : mgf (fun ω ↦ ∑ i : ι, Z i ω) P t ≤ ((1 - p) / (1 - α)) ^ Fintype.card ι := by
    rw [hZ_indep.mgf_sum_of_aemeasurable (s := Finset.univ) fun i _ ↦ hZ_meas i]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ hmgf_single i).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])
  -- Step 3: Apply Markov's inequality and identify the exponent with `-card ι * bernoulliKL p α`.
  have hcard_eq (ω : Ω) :
      ((Finset.univ.filter fun i : ι ↦ r < d i ω).card : ℝ) = ∑ i : ι, Z i ω := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Z, g]; split_ifs <;> simp
  have hev : {ω | α * Fintype.card ι ≤
      ((Finset.univ.filter fun i : ι ↦ r < d i ω).card : ℝ)} =
      {ω | α * Fintype.card ι ≤ ∑ i : ι, Z i ω} := by ext ω; simp only [Set.mem_ofPred_eq, hcard_eq]
  have hchern := measure_ge_le_exp_mul_mgf (α * Fintype.card ι) ht_pos.le
    (hZ_indep.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.univ)
      (fun i _ ↦ hZ_meas i) (fun i _ ↦ hZ_Icc i) t)
  have hpow_exp : ((1 - p) / (1 - α)) ^ Fintype.card ι =
      Real.exp ((Fintype.card ι : ℝ) * Real.log ((1 - p) / (1 - α))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos h1p h1α), mul_comm]
  have hrate : -t * (α * Fintype.card ι) +
      (Fintype.card ι : ℝ) * Real.log ((1 - p) / (1 - α)) =
      -(Fintype.card ι : ℝ) * bernoulliKL p α := by
    have ht_split : t = Real.log (α / p) - Real.log ((1 - α) / (1 - p)) := by
      dsimp only [t, ratio]
      rw [show α * (1 - p) / (p * (1 - α)) = (α / p) / ((1 - α) / (1 - p)) by
        field_simp [hp0.ne', h1α.ne', h1p.ne'],
        Real.log_div (div_pos hα0 hp0).ne' (div_pos h1α h1p).ne']
    rw [ht_split, show Real.log ((1 - p) / (1 - α)) = -Real.log ((1 - α) / (1 - p)) by
      rw [← Real.log_inv, inv_div], bernoulliKL_def]; ring
  rw [hev]
  calc P.real {ω | α * Fintype.card ι ≤ ∑ i : ι, Z i ω}
      ≤ Real.exp (-t * (α * Fintype.card ι)) * mgf (fun ω ↦ ∑ i : ι, Z i ω) P t := hchern
    _ ≤ Real.exp (-t * (α * Fintype.card ι)) * ((1 - p) / (1 - α)) ^ Fintype.card ι := by gcongr
    _ = Real.exp (-(Fintype.card ι : ℝ) * bernoulliKL p α) := by
      rw [hpow_exp, ← Real.exp_add, hrate]

/-- **Bernoulli KL Chernoff bound for exceedance counts (open tail)**:
`P.real {ω | α * card ι < #{i | r < d i ω}} ≤ exp (-card ι * bernoulliKL p α)`. -/
theorem measureReal_card_filter_gt_lt_le_exp_bernoulliKL {d : ι → Ω → ℝ} {r α p : ℝ}
    (hIndep : iIndepFun d P) (hMeas : ∀ i, AEMeasurable (d i) P)
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hp : ∀ i, P.real {ω | r < d i ω} ≤ p) :
    P.real {ω | α * Fintype.card ι < ((Finset.univ.filter fun i : ι ↦ r < d i ω).card : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) * bernoulliKL p α) :=
  (measureReal_mono (fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le)
    (measure_ne_top P _)).trans
    (measureReal_card_filter_gt_ge_le_exp_bernoulliKL hIndep hMeas hp0 hpα hα1 hp)

section HilbertConcentration

variable [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Exponential concentration of the Hilbert-space geometric median**: for mutually independent
`X : ι → Ω → E` with `P.real {ω | r < ‖X i ω - θ‖} ≤ p` (`0 < p < α < 1 / 2`) and any pointwise
geometric median `zHat`,
`P.real {ω | minskerBreakdownConst α * r < ‖zHat ω - θ‖} ≤ exp (-card ι * D)`. -/
theorem measureReal_gt_minskerBreakdownConst_mul_le {X : ι → Ω → E} {zHat : Ω → E} {θ : E}
    {r α p : ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hp0 : 0 < p) (hpα : p < α) (hα : α < 1 / 2) (hp : ∀ i, P.real {ω | r < ‖X i ω - θ‖} ≤ p)
    (hzHat : ∀ ω, IsGeometricMedian (fun i ↦ X i ω) (zHat ω)) :
    P.real {ω | minskerBreakdownConst α * r < ‖zHat ω - θ‖} ≤
      Real.exp (-(Fintype.card ι : ℝ) * bernoulliKL p α) := by
  have hnorm_meas : Measurable fun x : E ↦ ‖x - θ‖ :=
    (continuous_id.sub continuous_const).norm.measurable
  have hd_indep : iIndepFun (fun i ω ↦ ‖X i ω - θ‖) P :=
    hIndep.comp (fun _ x ↦ ‖x - θ‖) (fun _ ↦ hnorm_meas)
  have hd_meas : ∀ i, AEMeasurable (fun ω ↦ ‖X i ω - θ‖) P :=
    fun i ↦ hnorm_meas.comp_aemeasurable (hMeas i)
  have hsub : {ω | minskerBreakdownConst α * r < ‖zHat ω - θ‖} ⊆
      {ω | α * Fintype.card ι <
        ((Finset.univ.filter fun i : ι ↦ r < ‖X i ω - θ‖).card : ℝ)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hle; push Not at hle
    exact hω.not_ge
      (norm_sub_le_minskerBreakdownConst_mul_of_isGeometricMedian hα (hzHat ω) hle)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_card_filter_gt_lt_le_exp_bernoulliKL hd_indep hd_meas hp0 hpα
      (hα.trans (by norm_num)) hp)

/-- **Heavy-tailed second-moment concentration (closed tail for `0 < R`)**: for mutually independent
`X` with `∫ ω, ‖X i ω - θ‖ ^ 2 ∂P ≤ R ^ 2`, any pointwise geometric median `zHat` satisfies
`P.real {ω | 4 * R ≤ ‖zHat ω - θ‖} ≤ exp (-0.1070 * card ι)`. -/
theorem measureReal_ge_four_mul_of_second_moment_le {X : ι → Ω → E} {zHat : Ω → E} {θ : E} {R : ℝ}
    (hR : 0 < R) (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ ‖X i ω - θ‖ ^ 2) P)
    (hMom : ∀ i, (∫ ω, ‖X i ω - θ‖ ^ 2 ∂P) ≤ R ^ 2)
    (hzHat : ∀ ω, IsGeometricMedian (fun i ↦ X i ω) (zHat ω)) :
    P.real {ω | 4 * R ≤ ‖zHat ω - θ‖} ≤ Real.exp (-0.1070 * (Fintype.card ι : ℝ)) := by
  set r : ℝ := (31 / 10) * R; have hr_pos : 0 < r := by positivity
  have hp_cheb : ∀ i : ι, P.real {ω | r < ‖X i ω - θ‖} ≤ 1 / 9 := fun i ↦ by
    have hsub_sq : {ω | r < ‖X i ω - θ‖} ⊆ {ω | r ^ 2 ≤ ‖X i ω - θ‖ ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_nonneg (norm_nonneg _)]; exact hω.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ sq_nonneg ‖X i ω - θ‖) (hInt i) (r ^ 2)
    have hle_R2 : r ^ 2 * P.real {ω | r < ‖X i ω - θ‖} ≤ R ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub_sq (measure_ne_top P _))
        (sq_nonneg r)).trans (hmarkov.trans (hMom i))
    rw [show r ^ 2 = (961 / 100) * R ^ 2 by dsimp only [r]; ring] at hle_R2
    nlinarith [sq_pos_of_pos hR]
  have hsub : {ω | 4 * R ≤ ‖zHat ω - θ‖} ⊆
      {ω | minskerBreakdownConst (3 / 8) * r < ‖zHat ω - θ‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [minskerBreakdownConst_three_eighths]; dsimp only [r]; linarith
  have hconc := measureReal_gt_minskerBreakdownConst_mul_le hIndep hMeas
    (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (1 / 9 : ℝ) < 3 / 8)
    (by norm_num : (3 / 8 : ℝ) < 1 / 2) hp_cheb hzHat
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans hconc).trans
    (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι),
      bernoulliKL_one_ninth_three_eighths_ge]))

/-- **Heavy-tailed second-moment concentration (open tail for `0 ≤ R`)**: for mutually independent
`X` with `∫ ω, ‖X i ω - θ‖ ^ 2 ∂P ≤ R ^ 2`, any pointwise geometric median `zHat` satisfies
`P.real {ω | 4 * R < ‖zHat ω - θ‖} ≤ exp (-0.1070 * card ι)`. -/
theorem measureReal_gt_four_mul_of_second_moment_le {X : ι → Ω → E} {zHat : Ω → E} {θ : E} {R : ℝ}
    (hR : 0 ≤ R) (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ ‖X i ω - θ‖ ^ 2) P)
    (hMom : ∀ i, (∫ ω, ‖X i ω - θ‖ ^ 2 ∂P) ≤ R ^ 2)
    (hzHat : ∀ ω, IsGeometricMedian (fun i ↦ X i ω) (zHat ω)) :
    P.real {ω | 4 * R < ‖zHat ω - θ‖} ≤ Real.exp (-0.1070 * (Fintype.card ι : ℝ)) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hae_each : ∀ i : ι, ∀ᵐ ω ∂P, X i ω = θ := fun i ↦ by
      have hint0 : ∫ ω, ‖X i ω - θ‖ ^ 2 ∂P = 0 :=
        le_antisymm (by simpa using hMom i) (integral_nonneg fun ω ↦ sq_nonneg ‖X i ω - θ‖)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all P fun ω ↦ sq_nonneg ‖X i ω - θ‖) (hInt i)).mp hint0] with ω hω
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
    have hsub : {ω | 4 * (0 : ℝ) < ‖zHat ω - θ‖} ⊆ {ω | ¬ ∀ i : ι, X i ω = θ} := by
      intro ω hω hall; simp only [Set.mem_ofPred_eq, mul_zero] at hω
      simp [eq_of_isGeometricMedian_const (funext hall ▸ hzHat ω)] at hω
    rw [measureReal_def, measure_mono_null hsub (ae_iff.mp (ae_all_iff.mpr hae_each)),
      ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · exact (measureReal_mono (fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le)
      (measure_ne_top P _)).trans
      (measureReal_ge_four_mul_of_second_moment_le hR_pos hIndep hMeas hInt hMom hzHat)

end HilbertConcentration

end Concentration

section Witnesses

private lemma eq_zero_of_isGeometricMedian_two_zeros {E : Type*} [NormedAddCommGroup E]
    (v : E) {z : E} (hz : IsGeometricMedian ![0, 0, v] z) : z = 0 := by
  have hle := hz 0
  simp only [geometricMedianLoss_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_sub, norm_neg, sub_zero, norm_zero, zero_add] at hle
  have htri : ‖v‖ ≤ ‖v - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (v - z) z
  exact norm_le_zero_iff.mp (by linarith)

private lemma norm_smul_piLp_single_zero {M : ℝ} (hM : 0 ≤ M) :
    ‖(M • PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = M := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hM]

/-- **Planar outlier-resistance witness on `EuclideanSpace ℝ (Fin 2)`**: for every `M > 0`,
`y = ![0, 0, (M, 0)]` satisfies `geometricMedian y = 0` while its sample mean has norm `M / 3`. -/
theorem exists_euclidean_outlier_resistance (M : ℝ) (hM : 0 < M) :
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2),
      geometricMedian y = 0 ∧ ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, y i‖ = M / 3 := by
  let v : EuclideanSpace ℝ (Fin 2) := M • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have hv_norm : ‖v‖ = M := norm_smul_piLp_single_zero hM.le
  refine ⟨![0, 0, v], eq_zero_of_isGeometricMedian_two_zeros v
    (isGeometricMedian_geometricMedian ![0, 0, v]), ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, norm_smul,
    hv_norm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]; ring

/-- **Sharpness of the `1 / 2` breakdown threshold on `EuclideanSpace ℝ (Fin 2)`**: for any
`α ≥ 1 / 2`, `r ≥ 0`, and `B : ℝ`, a two-point configuration with `≤ 2 α` outliers admits a
geometric median `z` with `B ≤ ‖z - 0‖`. -/
theorem exists_breakdown_at_half {α r : ℝ} (hα : 1 / 2 ≤ α) (hr : 0 ≤ r) (B : ℝ) :
    ∃ (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)),
      IsGeometricMedian y z ∧
        ((Finset.univ.filter fun i : Fin 2 ↦ r < ‖y i - 0‖).card : ℝ) ≤
          α * Fintype.card (Fin 2) ∧ B ≤ ‖z - 0‖ := by
  set M : ℝ := max B (max (r + 1) 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hM_gt_r : r < M := (lt_add_one r).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  let v : EuclideanSpace ℝ (Fin 2) := M • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have hv_norm : ‖v‖ = M := norm_smul_piLp_single_zero hM_pos.le
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, v]
  refine ⟨y, v, fun w ↦ ?_, ?_, ?_⟩
  · simp only [geometricMedianLoss_apply, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, norm_neg, sub_self, norm_zero, add_zero]
    simpa [add_comm, sub_add_cancel] using norm_add_le (v - w) w
  · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ r < ‖y i - 0‖) = {1} := by
      ext i; fin_cases i <;> simp [y, hr, hv_norm, hM_gt_r]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, Fintype.card_fin]; norm_num; linarith
  · rw [sub_zero, hv_norm]; exact le_max_left B _

end Witnesses

end ProbabilityTheory
