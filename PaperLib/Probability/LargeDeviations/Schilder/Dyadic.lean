module

public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Dyadic Piecewise-Linear Interpolation on Compact Intervals

This module defines dyadic grid nodes `ProbabilityTheory.dyadicGridNode` and piecewise-linear
hat-function interpolation `ProbabilityTheory.dyadicPiecewiseLinear` on `C(Icc a b, ℝ)`,
establishing exact node interpolation (`ProbabilityTheory.dyadicPiecewiseLinear_apply_dyadic`),
unit operator norm (`ProbabilityTheory.norm_dyadicPiecewiseLinear_le`), and uniform convergence
(`ProbabilityTheory.tendsto_dyadicPiecewiseLinear`).

## Main declarations

- `ProbabilityTheory.dyadicGridNode`, `ProbabilityTheory.dyadicGridNode_def`,
  `ProbabilityTheory.dyadicGridNode_apply`, `ProbabilityTheory.dyadicGridNode_mem_Icc`,
  `ProbabilityTheory.dyadicGridNodeIcc`.
- `ProbabilityTheory.dyadicHatFun`, `ProbabilityTheory.dyadicHatFun_apply`,
  `ProbabilityTheory.dyadicHatFun_nonneg`, `ProbabilityTheory.dyadicHatFun_le_one`,
  `ProbabilityTheory.dyadicHatFun_apply_dyadic`,
  `ProbabilityTheory.eq_zero_of_dyadicHatFun_ne_zero`,
  `ProbabilityTheory.sum_dyadicHatFun_eq_one`.
- `ProbabilityTheory.dyadicPiecewiseLinear`, `ProbabilityTheory.dyadicPiecewiseLinear_eq_hatSum`,
  `ProbabilityTheory.dyadicPiecewiseLinear_apply_dyadic`,
  `ProbabilityTheory.norm_dyadicPiecewiseLinear_le`,
  `ProbabilityTheory.tendsto_dyadicPiecewiseLinear`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ProbabilityTheory

/-- The `k`-th dyadic grid point `a + k / 2^m * (b - a)` on `[a, b]` at resolution `m`. -/
def dyadicGridNode (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ :=
  a + (k : ℝ) / (2 : ℝ) ^ m * (b - a)

/-- Definitional expansion of `dyadicGridNode`. -/
theorem dyadicGridNode_def (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) :
    dyadicGridNode a b m k = a + (k : ℝ) / (2 : ℝ) ^ m * (b - a) := rfl

/-- Evaluation of `dyadicGridNode`. -/
@[simp, grind =]
theorem dyadicGridNode_apply (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) :
    dyadicGridNode a b m k = a + (k : ℝ) / (2 : ℝ) ^ m * (b - a) := rfl

/-- Every `dyadicGridNode a b m k` lies in `Icc a b` when `a ≤ b`. -/
theorem dyadicGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin (2 ^ m + 1)) :
    dyadicGridNode a b m k ∈ Icc a b := by
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
  have h01 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ m ∧ (k : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ hk_le (by positivity)⟩
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  exact ⟨by simp only [dyadicGridNode_apply]; nlinarith [h01.1, hba],
    by simp only [dyadicGridNode_apply]; nlinarith [h01.2, hba]⟩

/-- Bundled dyadic grid point in `Icc a b`. -/
def dyadicGridNodeIcc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin (2 ^ m + 1)) : Icc a b :=
  ⟨dyadicGridNode a b m k, dyadicGridNode_mem_Icc hab m k⟩

/-- Real coordinate of `dyadicGridNodeIcc`. -/
@[simp, grind =]
theorem coe_dyadicGridNodeIcc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin (2 ^ m + 1)) :
    (dyadicGridNodeIcc hab m k : ℝ) = dyadicGridNode a b m k := rfl

/-- Dyadic hat basis function on `Icc a b` centered at `dyadicGridNode a b m k`. -/
def dyadicHatFun (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) : C(Icc a b, ℝ) :=
  ⟨fun t : Icc a b ↦ max 0 (1 - |t.1 - dyadicGridNode a b m k| / ((b - a) / (2 : ℝ) ^ m)),
    by fun_prop⟩

/-- Evaluation of `dyadicHatFun`. -/
@[simp, grind =]
theorem dyadicHatFun_apply (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) (t : Icc a b) :
    dyadicHatFun a b m k t =
      max 0 (1 - |t.1 - dyadicGridNode a b m k| / ((b - a) / (2 : ℝ) ^ m)) := rfl

/-- Nonnegativity of `dyadicHatFun`. -/
theorem dyadicHatFun_nonneg (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) (t : Icc a b) :
    0 ≤ dyadicHatFun a b m k t := le_max_left _ _

/-- Upper bound `dyadicHatFun a b m k t ≤ 1` for `a < b`. -/
theorem dyadicHatFun_le_one {a b : ℝ} (hab : a < b) (m : ℕ) (k : Fin (2 ^ m + 1))
    (t : Icc a b) : dyadicHatFun a b m k t ≤ 1 := by
  have hh : 0 < (b - a) / (2 : ℝ) ^ m := div_pos (sub_pos.2 hab) (by positivity)
  exact max_le zero_le_one (sub_le_self 1 (by positivity))

/-- Evaluation of `dyadicHatFun` at dyadic grid nodes. -/
theorem dyadicHatFun_apply_dyadic {a b : ℝ} (hab : a < b) (m : ℕ)
    (j k : Fin (2 ^ m + 1)) :
    dyadicHatFun a b m k (dyadicGridNodeIcc hab.le m j) = if j = k then 1 else 0 := by
  let h : ℝ := (b - a) / (2 : ℝ) ^ m
  have hh : 0 < h := div_pos (sub_pos.2 hab) (by positivity)
  have hdiff : (dyadicGridNodeIcc hab.le m j).1 - dyadicGridNode a b m k =
      ((j : ℝ) - (k : ℝ)) * h := by
    simp only [dyadicGridNodeIcc, dyadicGridNode_apply, h]; ring
  rw [dyadicHatFun_apply, hdiff]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right hjk]
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
    have habs_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdiv_ge : 1 ≤ |((j : ℝ) - (k : ℝ)) * h| / ((b - a) / (2 : ℝ) ^ m) := by
      change 1 ≤ |((j : ℝ) - (k : ℝ)) * h| / h
      rw [abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']
      exact habs_ge
    exact max_eq_left (by linarith)

/-- Support localization of `dyadicHatFun`. -/
theorem eq_zero_of_dyadicHatFun_ne_zero {a b : ℝ} (hab : a < b) (m : ℕ)
    (k : Fin (2 ^ m + 1)) (t : Icc a b) (ht : dyadicHatFun a b m k t ≠ 0) :
    |t.1 - dyadicGridNode a b m k| < (b - a) / (2 : ℝ) ^ m := by
  have hh : 0 < (b - a) / (2 : ℝ) ^ m := div_pos (sub_pos.2 hab) (by positivity)
  by_contra hnot
  have h1 : 1 ≤ |t.1 - dyadicGridNode a b m k| / ((b - a) / (2 : ℝ) ^ m) :=
    (one_le_div hh).2 (not_lt.1 hnot)
  exact ht (max_eq_left (by linarith))

/-- Partition of unity for dyadic hat functions on `Icc a b` (`a < b`). -/
theorem sum_dyadicHatFun_eq_one {a b : ℝ} (hab : a < b) (m : ℕ) (t : Icc a b) :
    ∑ k : Fin (2 ^ m + 1), dyadicHatFun a b m k t = 1 := by
  let h : ℝ := (b - a) / (2 : ℝ) ^ m
  have hh : 0 < h := div_pos (sub_pos.2 hab) (by positivity)
  let u : ℝ := (t.1 - a) / h
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 t.2.1) hh.le
  have huN : u ≤ (2 ^ m : ℕ) := by
    have h2 : (b - a) / h = ((2 ^ m : ℕ) : ℝ) := by
      dsimp only [h]; have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp; norm_cast
    exact (div_le_div_of_nonneg_right (sub_le_sub_right t.2.2 a) hh.le).trans_eq h2
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  let k₀ : ℕ := min ⌊u⌋₊ (2 ^ m - 1)
  have hk₀_le_sub : k₀ ≤ 2 ^ m - 1 := min_le_right _ _
  have hk₀_le_u : (k₀ : ℝ) ≤ u := by
    dsimp only [k₀]
    by_cases hfl : ⌊u⌋₊ ≤ 2 ^ m - 1
    · rw [min_eq_left hfl]; exact Nat.floor_le hu0
    · rw [min_eq_right (le_of_not_ge hfl)]
      exact (Nat.cast_lt.2 (not_le.1 hfl)).le.trans (Nat.floor_le hu0)
  have hu_le_succ : u ≤ (k₀ : ℝ) + 1 := by
    dsimp only [k₀]
    by_cases hfl : ⌊u⌋₊ ≤ 2 ^ m - 1
    · rw [min_eq_left hfl]; exact (Nat.lt_floor_add_one u).le
    · rw [min_eq_right (le_of_not_ge hfl)]
      have hu_eq : u = ((2 ^ m : ℕ) : ℝ) :=
        le_antisymm huN ((Nat.cast_le.2 (by omega : 2 ^ m ≤ ⌊u⌋₊)).trans (Nat.floor_le hu0))
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ^ m - 1 + 1 = 2 ^ m)
      linarith
  let j₀ : Fin (2 ^ m + 1) := ⟨k₀, by omega⟩
  let j₁ : Fin (2 ^ m + 1) := ⟨k₀ + 1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  have hdiff_eq (k : Fin (2 ^ m + 1)) : t.1 - dyadicGridNode a b m k = (u - (k : ℝ)) * h := by
    simp only [dyadicGridNode_apply, u, h]
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp; ring
  have hzero : ∀ k : Fin (2 ^ m + 1), k ≠ j₀ → k ≠ j₁ → dyadicHatFun a b m k t = 0 := by
    intro k hk0 hk1
    have hkv0 : (k : ℕ) ≠ k₀ := fun h ↦ hk0 (Fin.ext h)
    have hkv1 : (k : ℕ) ≠ k₀ + 1 := fun h ↦ hk1 (Fin.ext h)
    have habs_ge : h ≤ |t.1 - dyadicGridNode a b m k| := by
      rw [hdiff_eq k, abs_mul, abs_of_pos hh]
      rcases (by omega : (k : ℕ) + 1 ≤ k₀ ∨ k₀ + 2 ≤ (k : ℕ)) with hlt | hgt
      · have hk_le : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; nlinarith
      · have hk_ge : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; nlinarith
    have hdiv : 1 ≤ |t.1 - dyadicGridNode a b m k| / ((b - a) / (2 : ℝ) ^ m) :=
      (one_le_div hh).2 habs_ge
    exact max_eq_left (by linarith)
  rw [Finset.sum_eq_add j₀ j₁ hj₀₁ (fun k _ hne ↦ hzero k hne.1 hne.2)
    (fun h ↦ absurd (Finset.mem_univ j₀) h) (fun h ↦ absurd (Finset.mem_univ j₁) h)]
  have hj₀_val : dyadicHatFun a b m j₀ t = 1 - (u - (k₀ : ℝ)) := by
    rw [dyadicHatFun_apply, hdiff_eq j₀]
    change max 0 (1 - |(u - ↑k₀) * h| / h) = 1 - (u - ↑k₀)
    rw [abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith), mul_div_cancel_right₀ _ hh.ne']
    exact max_eq_right (by linarith)
  have hj₁_val : dyadicHatFun a b m j₁ t = u - (k₀ : ℝ) := by
    have hj₁_cast : ((j₁ : ℕ) : ℝ) = (k₀ : ℝ) + 1 := by simp [j₁]
    rw [dyadicHatFun_apply, hdiff_eq j₁, hj₁_cast]
    change max 0 (1 - |(u - (↑k₀ + 1)) * h| / h) = u - ↑k₀
    rw [abs_mul, abs_of_pos hh, abs_of_nonpos (by linarith), mul_div_cancel_right₀ _ hh.ne']
    have heq : 1 - -(u - ((k₀ : ℝ) + 1)) = u - (k₀ : ℝ) := by ring
    rw [heq]; exact max_eq_right (by linarith)
  rw [hj₀_val, hj₁_val]; ring

/-- Piecewise linear dyadic interpolation operator from grid evaluations to `C(Icc a b, ℝ)`. -/
@[no_expose]
def dyadicLinearMap (a b : ℝ) (m : ℕ) : C(Icc a b, ℝ) →ₗ[ℝ] C(Icc a b, ℝ) where
  toFun f :=
    if hab : a < b then
      ∑ k : Fin (2 ^ m + 1), f (dyadicGridNodeIcc hab.le m k) • dyadicHatFun a b m k
    else if hab_le : a ≤ b then
      ContinuousMap.const (Icc a b) (f ⟨a, left_mem_Icc.mpr hab_le⟩)
    else
      0
  map_add' f g := by
    split_ifs
    · simp [add_smul, Finset.sum_add_distrib]
    · ext; simp
    · simp
  map_smul' r f := by
    split_ifs
    · simp [Finset.smul_sum, smul_smul]
    · ext; simp
    · simp

theorem dyadicLinearMap_norm_le (a b : ℝ) (m : ℕ) (f : C(Icc a b, ℝ)) :
    ‖dyadicLinearMap a b m f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  dsimp only [dyadicLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hab hab_le
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t ↦ ?_
    simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
      Real.norm_eq_abs]
    calc |∑ k : Fin (2 ^ m + 1), f (dyadicGridNodeIcc hab.le m k) * dyadicHatFun a b m k t|
        ≤ ∑ k : Fin (2 ^ m + 1), ‖f‖ * dyadicHatFun a b m k t := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (dyadicHatFun_nonneg a b m k t)]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using
                f.norm_coe_le_norm (dyadicGridNodeIcc hab.le m k))
              (dyadicHatFun_nonneg a b m k t)
      _ = ‖f‖ * ∑ k : Fin (2 ^ m + 1), dyadicHatFun a b m k t := (Finset.mul_sum _ _ _).symm
      _ = ‖f‖ := by rw [sum_dyadicHatFun_eq_one hab m t, mul_one]
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ ?_
    simpa using f.norm_coe_le_norm ⟨a, left_mem_Icc.mpr hab_le⟩
  · simp [norm_nonneg f]

/-- Dyadic piecewise-linear hat-function interpolation operator on `C(Icc a b, ℝ)` at
resolution `2 ^ (-m)`. -/
def dyadicPiecewiseLinear (a b : ℝ) (m : ℕ) : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  (dyadicLinearMap a b m).mkContinuous 1 (dyadicLinearMap_norm_le a b m)

/-- Hat-function expansion of `dyadicPiecewiseLinear` for `a < b`. -/
theorem dyadicPiecewiseLinear_eq_hatSum {a b : ℝ} (hab : a < b) (m : ℕ) (f : C(Icc a b, ℝ)) :
    dyadicPiecewiseLinear a b m f =
      ∑ k : Fin (2 ^ m + 1), f (dyadicGridNodeIcc hab.le m k) • dyadicHatFun a b m k := by
  change dyadicLinearMap a b m f = _
  exact dite_eq_left hab

/-- Constant-function evaluation of `dyadicPiecewiseLinear` when `¬ a < b` and `a ≤ b`. -/
theorem dyadicPiecewiseLinear_eq_const {a b : ℝ} (hab : ¬ a < b) (hab_le : a ≤ b) (m : ℕ)
    (f : C(Icc a b, ℝ)) :
    dyadicPiecewiseLinear a b m f =
      ContinuousMap.const (Icc a b) (f ⟨a, left_mem_Icc.mpr hab_le⟩) := by
  change dyadicLinearMap a b m f = _
  dsimp only [dyadicLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right hab, dite_eq_left hab_le]

/-- Zero evaluation of `dyadicPiecewiseLinear` when `¬ a ≤ b`. -/
theorem dyadicPiecewiseLinear_eq_zero {a b : ℝ} (hab_le : ¬ a ≤ b) (m : ℕ) (f : C(Icc a b, ℝ)) :
    dyadicPiecewiseLinear a b m f = 0 := by
  change dyadicLinearMap a b m f = _
  dsimp only [dyadicLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right (fun h ↦ hab_le h.le), dite_eq_right hab_le]

/-- `dyadicPiecewiseLinear a b m f` agrees with `f` at every `dyadicGridNodeIcc`. -/
@[simp, grind =]
theorem dyadicPiecewiseLinear_apply_dyadic {a b : ℝ} (hab : a < b) (m : ℕ)
    (f : C(Icc a b, ℝ)) (k : Fin (2 ^ m + 1)) :
    dyadicPiecewiseLinear a b m f (dyadicGridNodeIcc hab.le m k) =
      f (dyadicGridNodeIcc hab.le m k) := by
  rw [dyadicPiecewiseLinear_eq_hatSum hab m f]
  simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
    dyadicHatFun_apply_dyadic hab m k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Operator norm bound `‖dyadicPiecewiseLinear a b m‖ ≤ 1`. -/
theorem norm_dyadicPiecewiseLinear_le (a b : ℝ) (m : ℕ) :
    ‖dyadicPiecewiseLinear a b m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (dyadicLinearMap_norm_le a b m)

/-- Uniform convergence `dyadicPiecewiseLinear a b m f → f` in `C(Icc a b, ℝ)` as `m → ∞`. -/
theorem tendsto_dyadicPiecewiseLinear (a b : ℝ) (f : C(Icc a b, ℝ)) :
    Tendsto (fun m ↦ dyadicPiecewiseLinear a b m f) atTop (𝓝 f) := by
  by_cases hab : a < b
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
    have hstep_lim : Tendsto (fun m : ℕ ↦ (b - a) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
    refine ⟨M, fun m hm ↦ ?_⟩
    have hstep_lt : (b - a) / (2 : ℝ) ^ m < δ := by
      have h1 : dist ((b - a) / (2 : ℝ) ^ m) 0 < δ := hM m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos (sub_pos.2 hab) (by positivity))] at h1
    rw [dist_eq_norm, dyadicPiecewiseLinear_eq_hatSum hab m f]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_)
      (half_lt_self hε)
    have hsub_eq : (∑ k : Fin (2 ^ m + 1),
          f (dyadicGridNodeIcc hab.le m k) • dyadicHatFun a b m k) t - f t =
        ∑ k : Fin (2 ^ m + 1),
          (f (dyadicGridNodeIcc hab.le m k) - f t) * dyadicHatFun a b m k t := by
      simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dyadicHatFun_eq_one hab m t, mul_one]
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, hsub_eq]
    calc |∑ k : Fin (2 ^ m + 1), (f (dyadicGridNodeIcc hab.le m k) - f t) * dyadicHatFun a b m k t|
        ≤ ∑ k : Fin (2 ^ m + 1), (ε / 2) * dyadicHatFun a b m k t := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            by_cases hhat : dyadicHatFun a b m k t = 0
            · simp [hhat]
            · have hdist : dist (dyadicGridNodeIcc hab.le m k) t < δ := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
                exact (eq_zero_of_dyadicHatFun_ne_zero hab m k t hhat).trans hstep_lt
              rw [abs_mul, abs_of_nonneg (dyadicHatFun_nonneg a b m k t)]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hδ_bd hdist).le)
                (dyadicHatFun_nonneg a b m k t)
      _ = (ε / 2) * ∑ k : Fin (2 ^ m + 1), dyadicHatFun a b m k t := (Finset.mul_sum _ _ _).symm
      _ = ε / 2 := by rw [sum_dyadicHatFun_eq_one hab m t, mul_one]
  · by_cases hab_le : a ≤ b
    · have ha_eq_b : a = b := le_antisymm hab_le (not_lt.1 hab)
      subst ha_eq_b
      have hconst : ∀ m, dyadicPiecewiseLinear a a m f = f := fun m ↦ by
        ext t
        have ht_eq : t = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
        change dyadicLinearMap a a m f t = f t
        dsimp only [dyadicLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dite_eq_right hab, dite_eq_left le_rfl, ContinuousMap.const_apply, ht_eq]
      simp [hconst]
    · have hempty : IsEmpty (Icc a b) := ⟨fun t ↦ hab_le (t.2.1.trans t.2.2)⟩
      have hzero : ∀ m, dyadicPiecewiseLinear a b m f = f := fun _ ↦
        ContinuousMap.ext isEmptyElim
      simp [hzero]

end ProbabilityTheory
