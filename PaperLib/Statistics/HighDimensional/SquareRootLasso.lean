/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Square-Root Lasso: Existence, KKT Bounds, Noise-Dual Control, and Self-Normalized Tails

This module develops deterministic optimization and Gaussian self-normalized concentration for
the square-root Lasso (Belloni–Chernozhukov–Wang; van de Geer) over arbitrary finite sample and
covariate index types, proved unconditionally under standard Lean axioms:

1. **Objective and minimizers**: the un-squared empirical $\ell_2$ plus $\ell_1$-penalized
   objective `Matrix.sqrtLassoObj`, global optimality `Matrix.IsSqrtLassoMin`, compactness-based
   existence (`Matrix.exists_isSqrtLassoMin`), canonical selector `Matrix.sqrtLassoEstimate`, and
   nontrivial `Fin 2` witnesses (`Matrix.exists_isSqrtLassoMin_and_not_fin2`).
2. **KKT bounds, basic inequality, and noise-dual control**: KKT stationarity inequalities,
   exact zero-minimizer characterization, directional basic inequality, residual-scaled $\ell_1$
   and compatibility-cone control, and empirical noise-dual control (van de Geer Lemma 3.1,
   `Matrix.IsSqrtLassoMin.vecL1Norm_le_of_empirical_dual_bound`).
3. **Self-normalized Gaussian tails (van de Geer Lemma 8.1)**: orthogonal-projection Chernoff
   bound (`ProbabilityTheory.measureReal_abs_dotProduct_div_norm_gt_gaussianReal`), empirical and
   unit-norm corollaries, columnwise union bound, and high-probability $\ell_1$ control
   (`ProbabilityTheory.sqrtLasso_gaussian_l1_rate`).

## Main definitions

* `Matrix.sqrtLassoObj`: the square-root Lasso objective
  $\|y - Z b\|_2 / \sqrt{|M|} + \lambda \|b\|_1$.
* `Matrix.IsSqrtLassoMin`: global optimality predicate for `Matrix.sqrtLassoObj`.
* `Matrix.sqrtLassoEstimate`: canonical noncomputable minimizer selector when $M$ is nonempty and
  $\lambda > 0$ (defaulting to `0` otherwise).

## Main results

* `Matrix.exists_isSqrtLassoMin`, `Matrix.isSqrtLassoMin_sqrtLassoEstimate`: global existence of
  minimizers and optimality of `Matrix.sqrtLassoEstimate`.
* `Matrix.IsSqrtLassoMin.abs_transpose_mulVec_sub_le`,
  `Matrix.IsSqrtLassoMin.abs_transpose_mulVec_sub_div_le`, `Matrix.isSqrtLassoMin_zero_iff`:
  necessary KKT bounds and exact characterization of `0` as a minimizer.
* `Matrix.IsSqrtLassoMin.basic_inequality`,
  `Matrix.IsSqrtLassoMin.vecL1Norm_le_of_dual_bound`,
  `Matrix.IsSqrtLassoMin.sub_mem_compatibilityCone`,
  `Matrix.IsSqrtLassoMin.vecL1Norm_le_of_empirical_dual_bound`: directional basic inequality,
  compatibility-cone membership, and van de Geer Lemma 3.1 empirical noise-dual control.
* `ProbabilityTheory.measureReal_abs_dotProduct_div_norm_gt_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_empiricalDotProduct_div_empiricalNorm_gt_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_dotProduct_div_empiricalNorm_gt_gaussianReal`,
  `ProbabilityTheory.measureReal_exists_abs_transpose_mulVec_div_norm_gt_gaussianReal`:
  self-normalized Gaussian tail bounds (van de Geer Lemma 8.1) and columnwise union bound.
* `ProbabilityTheory.sqrtLasso_gaussian_l1_rate`: high-probability Gaussian square-root Lasso
  residual lower bound and $\ell_1$-norm control.

## References

* A. Belloni, V. Chernozhukov, and L. Wang, *Square-Root Lasso: Pivotal Recovery of Sparse Signals
  via Conic Programming*, Biometrika 98 (2011), no. 4, 791–806, doi:10.1093/biomet/asr043.
* P. Bühlmann and S. van de Geer, *Statistics for High-Dimensional Data*, Springer, Berlin,
  Heidelberg (2011), doi:10.1007/978-3-642-20192-9.
* S. van de Geer, *Estimation and Testing Under Sparsity*, Springer, Cham (2016), Ch. 3 & 8,
  doi:10.1007/978-3-319-32774-7.

## Tags

square-root lasso, high-dimensional statistics, KKT conditions, compatibility cone,
self-normalized Gaussian tail
-/

public section

noncomputable section

namespace Matrix

open PaperLib.Matrix

private lemma vecL2Norm_pos_of_ne {M : Type*} [Fintype M] {v : M → ℝ} (hv : v ≠ 0) :
    0 < vecL2Norm v :=
  lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hv))

private lemma sqrt_card_pos {M : Type*} [Fintype M] [Nonempty M] :
    (0 : ℝ) < Real.sqrt (Fintype.card M : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-! ### 1. Square-Root Lasso Objective and Minimizer Existence -/

section ObjectiveAndExistence

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Square-root Lasso objective
$\mathcal{S}_{Z, y, \lambda}(b) = \frac{\|y - Z b\|_2}{\sqrt{|M|}} + \lambda \|b\|_1$. -/
@[expose] noncomputable def sqrtLassoObj (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ)
    (b : J → ℝ) : ℝ :=
  vecL2Norm (y - Z *ᵥ b) / Real.sqrt (Fintype.card M : ℝ) + lam * vecL1Norm b

/-- Definitional unfolding of `Matrix.sqrtLassoObj` as a function of $b$. -/
lemma sqrtLassoObj_def (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    Z.sqrtLassoObj y lam = fun b ↦
      vecL2Norm (y - Z *ᵥ b) / Real.sqrt (Fintype.card M : ℝ) + lam * vecL1Norm b := rfl

/-- Pointwise evaluation of `Matrix.sqrtLassoObj`. -/
@[grind =] lemma sqrtLassoObj_apply (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (b : J → ℝ) :
    Z.sqrtLassoObj y lam b =
      vecL2Norm (y - Z *ᵥ b) / Real.sqrt (Fintype.card M : ℝ) + lam * vecL1Norm b := rfl

/-- The square-root Lasso objective is nonnegative whenever $\lambda \ge 0$. -/
lemma sqrtLassoObj_nonneg {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (b : J → ℝ) : 0 ≤ Z.sqrtLassoObj y lam b :=
  add_nonneg (div_nonneg (vecL2Norm_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg hlam (vecL1Norm_nonneg b))

/-- Evaluating `Matrix.sqrtLassoObj` at $b = 0$ leaves $\|y\|_2 / \sqrt{|M|}$. -/
@[simp, grind =] lemma sqrtLassoObj_zero_right (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    Z.sqrtLassoObj y lam 0 = vecL2Norm y / Real.sqrt (Fintype.card M : ℝ) := by
  rw [sqrtLassoObj_apply, mulVec_zero, sub_zero, vecL1Norm_zero, mul_zero, add_zero]

/-- At $\lambda = 0$, `Matrix.sqrtLassoObj` reduces to $\|y - Z b\|_2 / \sqrt{|M|}$. -/
@[simp, grind =] lemma sqrtLassoObj_zero_lam (Z : Matrix M J ℝ) (y : M → ℝ) (b : J → ℝ) :
    Z.sqrtLassoObj y 0 b = vecL2Norm (y - Z *ᵥ b) / Real.sqrt (Fintype.card M : ℝ) := by
  rw [sqrtLassoObj_apply, zero_mul, add_zero]

/-- The square-root Lasso objective $b \mapsto \mathcal{S}_{Z, y, \lambda}(b)$ is continuous. -/
@[continuity, fun_prop]
lemma continuous_sqrtLassoObj (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    Continuous (Z.sqrtLassoObj y lam) := by
  have hnorm : Continuous (vecL2Norm : (M → ℝ) → ℝ) := by
    rw [show (vecL2Norm : (M → ℝ) → ℝ) = fun v ↦ Real.sqrt (∑ i : M, v i ^ 2) from
      funext fun v ↦ by rw [vecL2Norm_def, vecL2NormSq_def]]; fun_prop
  have hmul : Continuous (fun b : J → ℝ ↦ Z *ᵥ b) :=
    continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop
  have h2 : Continuous (fun b : J → ℝ ↦ lam * vecL1Norm b) := by
    rw [show (fun b : J → ℝ ↦ lam * vecL1Norm b) = fun b ↦ lam * ∑ j : J, |b j| from
      funext fun b ↦ by rw [vecL1Norm_def]]; fun_prop
  rw [sqrtLassoObj_def]; exact ((hnorm.comp (continuous_const.sub hmul)).div_const _).add h2

/-- Global optimality predicate: $\hat{b}$ minimizes $\mathcal{S}_{Z, y, \lambda}$ over
$\mathbb{R}^J$. -/
@[expose] def IsSqrtLassoMin (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (bHat : J → ℝ) : Prop :=
  ∀ b : J → ℝ, Z.sqrtLassoObj y lam bHat ≤ Z.sqrtLassoObj y lam b

/-- Definitional unfolding of `Matrix.IsSqrtLassoMin`. -/
lemma isSqrtLassoMin_def (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (bHat : J → ℝ) :
    Z.IsSqrtLassoMin y lam bHat =
      (∀ b : J → ℝ, Z.sqrtLassoObj y lam bHat ≤ Z.sqrtLassoObj y lam b) := rfl

/-- Characterization of `Matrix.IsSqrtLassoMin`. -/
lemma isSqrtLassoMin_iff {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} {bHat : J → ℝ} :
    Z.IsSqrtLassoMin y lam bHat ↔
      ∀ b : J → ℝ, Z.sqrtLassoObj y lam bHat ≤ Z.sqrtLassoObj y lam b := Iff.rfl

/-- Applying global optimality of a square-root Lasso minimizer $\hat{b}$ to a competitor $b$. -/
lemma IsSqrtLassoMin.le {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} {bHat : J → ℝ}
    (h : Z.IsSqrtLassoMin y lam bHat) (b : J → ℝ) :
    Z.sqrtLassoObj y lam bHat ≤ Z.sqrtLassoObj y lam b := h b

/-- For zero response $y = 0$ and $\lambda \ge 0$, the zero vector is a minimizer. -/
lemma isSqrtLassoMin_zero_of_zero_response (Z : Matrix M J ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Z.IsSqrtLassoMin 0 lam 0 := fun b ↦ by
  rw [sqrtLassoObj_zero_right, vecL2Norm_zero, zero_div]
  exact sqrtLassoObj_nonneg hlam b

/-- **Existence of a square-root Lasso minimizer**: when $M$ is nonempty and $\lambda > 0$,
$\mathcal{S}_{Z, y, \lambda}$ attains its global minimum on $\mathbb{R}^J$. -/
theorem exists_isSqrtLassoMin [Nonempty M] (Z : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ}
    (hlam : 0 < lam) : ∃ bHat : J → ℝ, Z.IsSqrtLassoMin y lam bHat := by
  have hn_pos : (0 : ℝ) < Real.sqrt (Fintype.card M : ℝ) := sqrt_card_pos
  set R : ℝ := vecL2Norm y / (Real.sqrt (Fintype.card M : ℝ) * lam)
  set K : Set (J → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hR : 0 ≤ R := div_nonneg (vecL2Norm_nonneg y) (mul_pos hn_pos hlam).le
  have h0K : (0 : J → ℝ) ∈ K := fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩
  obtain ⟨bHat, _, hbHat_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, h0K⟩ (continuous_sqrtLassoObj Z y lam).continuousOn
  classical refine ⟨bHat, fun b ↦ if hbK : b ∈ K then hbHat_min hbK else ?_⟩
  simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hbK
  obtain ⟨j, hj⟩ := hbK
  have hl1_gt : R < vecL1Norm b := (not_le.mp fun hle ↦ hj (abs_le.mp hle)).trans_le (by
    rw [vecL1Norm_def]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ j))
  have hmul : vecL2Norm y / Real.sqrt (Fintype.card M : ℝ) < lam * vecL1Norm b :=
    (show vecL2Norm y / Real.sqrt (Fintype.card M : ℝ) = lam * R by
      dsimp [R]; field_simp [hn_pos.ne', hlam.ne']).symm ▸ mul_lt_mul_of_pos_left hl1_gt hlam
  exact (hbHat_min h0K).trans (by
    rw [sqrtLassoObj_zero_right, sqrtLassoObj_apply]
    linarith [div_nonneg (vecL2Norm_nonneg (y - Z *ᵥ b)) hn_pos.le])

/-- Canonical noncomputable square-root Lasso estimator selecting a global minimizer whenever $M$
is nonempty and $\lambda > 0$, and defaulting to `0` otherwise. -/
@[expose] noncomputable def sqrtLassoEstimate (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    J → ℝ := by
  classical exact if h : Nonempty M ∧ 0 < lam then
    let _ := h.1; (exists_isSqrtLassoMin Z y h.2).choose else 0

/-- Definitional unfolding of `Matrix.sqrtLassoEstimate`. -/
lemma sqrtLassoEstimate_def (Z : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    Z.sqrtLassoEstimate y lam = (by classical exact if h : Nonempty M ∧ 0 < lam then
      let _ := h.1; (exists_isSqrtLassoMin Z y h.2).choose else 0) := rfl

/-- When $M$ is nonempty and $\lambda > 0$, `Matrix.sqrtLassoEstimate Z y lam` is a global
square-root Lasso minimizer. -/
theorem isSqrtLassoMin_sqrtLassoEstimate [Nonempty M] (Z : Matrix M J ℝ) (y : M → ℝ)
    {lam : ℝ} (hlam : 0 < lam) : Z.IsSqrtLassoMin y lam (Z.sqrtLassoEstimate y lam) := by
  classical rw [sqrtLassoEstimate_def]; split_ifs with h
  · exact (exists_isSqrtLassoMin Z y h.2).choose_spec
  · exact absurd ⟨inferInstance, hlam⟩ h

/-- Non-vacuity positive and negative existential `Fin 2` witnesses for `Matrix.IsSqrtLassoMin`,
instantiated at $Z = I_2$, $y = (2, 2)^\top$, $\lambda = 1/2$ by the nonzero minimizer
$(1, 1)^\top$ (with nonzero residual) and non-minimizer $(1, 0)^\top$. -/
theorem exists_isSqrtLassoMin_and_not_fin2 :
    (∃ (Z : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (lam : ℝ) (bHat : Fin 2 → ℝ),
      0 < lam ∧ bHat ≠ 0 ∧ y - Z *ᵥ bHat ≠ 0 ∧ Z.IsSqrtLassoMin y lam bHat) ∧
    (∃ (Z : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (lam : ℝ) (b : Fin 2 → ℝ),
      0 < lam ∧ ¬ Z.IsSqrtLassoMin y lam b) := by
  refine ⟨⟨1, ![2, 2], 1 / 2, ![1, 1], by norm_num,
      fun h0 ↦ by have h := congrFun h0 0; norm_num at h,
      fun h0 ↦ by have h := congrFun h0 0; simp [one_mulVec] at h; norm_num at h, fun b ↦ ?_⟩,
    ⟨1, ![2, 2], 1 / 2, ![1, 0], by norm_num, fun hMin ↦ ?_⟩⟩
  · rw [sqrtLassoObj_apply, sqrtLassoObj_apply, one_mulVec, one_mulVec]
    have hhat : vecL2Norm (![2, 2] - ![1, 1] : Fin 2 → ℝ) / Real.sqrt (Fintype.card (Fin 2) : ℝ)
        + (1 / 2 : ℝ) * vecL1Norm (![1, 1] : Fin 2 → ℝ) = 2 := by
      rw [vecL2Norm_def, vecL2NormSq_def, vecL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two,
        Fintype.card_fin]; norm_num
    have hcs := abs_dotProduct_le_vecL2Norm_mul (![1, 1] : Fin 2 → ℝ) (![2, 2] - b)
    rw [show vecL2Norm (![1, 1] : Fin 2 → ℝ) = Real.sqrt 2 by
        rw [vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; norm_num,
      show dotProduct (![1, 1] : Fin 2 → ℝ) (![2, 2] - b) = 4 - (b 0 + b 1) by
        simp [dotProduct, Fin.sum_univ_two]; ring] at hcs
    have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcs) (Real.sqrt_nonneg 2)
    rw [mul_assoc, mul_comm (vecL2Norm _), ← mul_assoc, ← sq, Real.sq_sqrt zero_le_two] at hm
    have hl2 : (4 - (b 0 + b 1)) / 2 ≤
        vecL2Norm (![2, 2] - b) / Real.sqrt (Fintype.card (Fin 2) : ℝ) := by
      rw [Fintype.card_fin, Nat.cast_ofNat,
        div_le_div_iff₀ zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)]; linarith
    have hl1 : |b 0| + |b 1| = vecL1Norm b := by simp [vecL1Norm_def, Fin.sum_univ_two]
    linarith [le_abs_self (b 0), le_abs_self (b 1)]
  · have hle := hMin ![1, 1]
    rw [sqrtLassoObj_apply, sqrtLassoObj_apply, one_mulVec, one_mulVec, vecL2Norm_def,
      vecL2Norm_def, vecL2NormSq_def, vecL2NormSq_def, vecL1Norm_def, vecL1Norm_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.card_fin] at hle; norm_num at hle
    have hgt : (3 / 2 : ℝ) * Real.sqrt 2 < Real.sqrt 5 := (sq_lt_sq₀ (by positivity)
      (Real.sqrt_nonneg 5)).mp (by rw [mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by norm_num)]; norm_num)
    linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr hgt]

end ObjectiveAndExistence

/-! ### 2. KKT Subgradient Bounds, Basic Inequality, and Noise-Dual Control -/

section KKTAndOptimality

variable {M J : Type*} [Fintype M] [Fintype J]

private lemma dotProduct_transpose_mulVec_eq (Z : Matrix M J ℝ) (r : M → ℝ) (u : J → ℝ) :
    (Zᵀ *ᵥ r) ⬝ᵥ u = r ⬝ᵥ (Z *ᵥ u) := by rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]

private lemma abs_dotProduct_le_mul_vecL1Norm {u v : J → ℝ} {c : ℝ}
    (hu : ∀ j : J, |u j| ≤ c) : u ⬝ᵥ v ≤ c * vecL1Norm v := by
  rw [dotProduct, vecL1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ ((le_abs_self _).trans_eq (abs_mul _ _)).trans
    (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _))

private lemma vecL2NormSq_add_smul_hasDerivAt (r v : M → ℝ) :
    HasDerivAt (fun t : ℝ ↦ vecL2NormSq (r + t • v)) (2 * (r ⬝ᵥ v)) 0 := by
  have hterm (i : M) : HasDerivAt (fun t : ℝ ↦ (r i + t * v i) ^ 2) (2 * (r i * v i)) 0 := by
    simpa [Function.comp_def, mul_assoc, mul_left_comm] using (hasDerivAt_pow 2
      (r i + 0 * v i)).comp 0 (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i))
  rw [show (fun t : ℝ ↦ vecL2NormSq (r + t • v)) = fun t ↦ ∑ i : M, (r i + t * v i) ^ 2 from
    funext fun t ↦ by simp only [vecL2NormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul],
    dotProduct, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ ↦ hterm i

private lemma tendsto_vecL2Norm_add_smul_slope {r : M → ℝ} (hr : r ≠ 0) (v : M → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (vecL2Norm (r + t • v) - vecL2Norm r) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((r ⬝ᵥ v) / vecL2Norm r)) := by
  have h0 : vecL2NormSq (r + (0 : ℝ) • v) ≠ 0 := by
    rw [zero_smul, add_zero]
    exact mt vecL2NormSq_eq_zero_iff.mp hr
  have hd : HasDerivAt (fun t : ℝ ↦ vecL2Norm (r + t • v)) ((r ⬝ᵥ v) / vecL2Norm r) 0 := by
    rw [show (fun t : ℝ ↦ vecL2Norm (r + t • v)) =
      fun t ↦ Real.sqrt (vecL2NormSq (r + t • v)) from funext fun t ↦ vecL2Norm_def _]
    convert (vecL2NormSq_add_smul_hasDerivAt r v).sqrt h0 using 1
    simp only [zero_smul, add_zero, vecL2Norm_def]; ring
  convert hd.tendsto_slope_zero_right using 1
  ext t; simp only [zero_smul, add_zero, zero_add, smul_eq_mul, div_eq_inv_mul]

private lemma vecL1Norm_single_one [DecidableEq J] (j : J) :
    vecL1Norm (Pi.single j (1 : ℝ)) = 1 := by
  simp only [vecL1Norm_def, Pi.single_apply, apply_ite abs, abs_one, abs_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sqrtLassoMin_directional_ineq [Nonempty M] {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {bHat : J → ℝ} (hlam : 0 ≤ lam) (hMin : Z.IsSqrtLassoMin y lam bHat)
    (hr : y - Z *ᵥ bHat ≠ 0) (e : J → ℝ) {c : ℝ}
    (hl1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, vecL1Norm (bHat + t • e) ≤ vecL1Norm bHat + t * c) :
    0 ≤ (y - Z *ᵥ bHat) ⬝ᵥ (-(Z *ᵥ e)) +
      Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm (y - Z *ᵥ bHat) * c := by
  set r := y - Z *ᵥ bHat; set v := -(Z *ᵥ e)
  have hr_pos := vecL2Norm_pos_of_ne hr; have hn_pos := sqrt_card_pos (M := M)
  have hquo (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ (vecL2Norm (r + t • v) - vecL2Norm r) /
      t / Real.sqrt (Fintype.card M : ℝ) + lam * c := by
    have hopt := hMin.le (bHat + t • e)
    rw [sqrtLassoObj_apply, sqrtLassoObj_apply, show y - Z *ᵥ (bHat + t • e) = r + t • v by
      rw [mulVec_add, mulVec_smul]; ext i; simp only [r, v, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring] at hopt
    have hlam_l1 := mul_le_mul_of_nonneg_left (hl1 t ht) hlam
    have hdiv := div_nonneg (by rw [sub_div]; linarith :
      0 ≤ (vecL2Norm (r + t • v) - vecL2Norm r) / Real.sqrt (Fintype.card M : ℝ) +
        t * (lam * c)) ht.1.le
    rwa [add_div, mul_div_cancel_left₀ _ ht.1.ne', div_right_comm] at hdiv
  have hge := ge_of_tendsto (((tendsto_vecL2Norm_add_smul_slope hr v).div_const
    (Real.sqrt (Fintype.card M : ℝ))).add (tendsto_const_nhds (x := lam * c)))
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hquo t ht)
  have hclear := mul_nonneg hge (mul_pos hr_pos hn_pos).le
  rw [div_div, add_mul, div_mul_cancel₀ _ (mul_pos hr_pos hn_pos).ne'] at hclear; linarith

private lemma directional_kkt_bound [Nonempty M] {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {bHat : J → ℝ} (hlam : 0 ≤ lam) (hMin : Z.IsSqrtLassoMin y lam bHat)
    (hr : y - Z *ᵥ bHat ≠ 0) (j : J) {s : ℝ} (hs : |s| = 1) :
    s * (Zᵀ *ᵥ (y - Z *ᵥ bHat)) j ≤
      Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm (y - Z *ᵥ bHat) := by
  classical
  set e : J → ℝ := s • Pi.single j 1
  have hineq := sqrtLassoMin_directional_ineq hlam hMin hr e (c := 1) fun t ht ↦
    (vecL1Norm_add_le _ _).trans_eq (by
      rw [vecL1Norm_smul, vecL1Norm_smul, vecL1Norm_single_one, hs, abs_of_pos ht.1]; ring)
  rw [dotProduct_neg, ← dotProduct_transpose_mulVec_eq] at hineq
  simp only [e, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hineq; linarith

/-- **KKT stationarity inequality for square-root Lasso**: if $\hat{b}$ minimizes
$\mathcal{S}_{Z, y, \lambda}$ with $\lambda \ge 0$, then for every coordinate $j \in J$,
$|(Z^\top (y - Z \hat{b}))_j| \le \sqrt{|M|} \, \lambda \, \|y - Z \hat{b}\|_2$. -/
theorem IsSqrtLassoMin.abs_transpose_mulVec_sub_le {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {bHat : J → ℝ} (hlam : 0 ≤ lam) (hMin : Z.IsSqrtLassoMin y lam bHat) (j : J) :
    |(Zᵀ *ᵥ (y - Z *ᵥ bHat)) j| ≤
      Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm (y - Z *ᵥ bHat) := by
  by_cases hr : y - Z *ᵥ bHat = 0
  · simp [hr]
  have hM_ne : Nonempty M := not_isEmpty_iff.mp fun _ ↦ hr (Subsingleton.elim _ 0)
  exact abs_le.mpr ⟨by linarith [directional_kkt_bound hlam hMin hr j (s := -1) (by norm_num)],
    by simpa only [one_mul] using directional_kkt_bound hlam hMin hr j (s := 1) abs_one⟩

/-- Normalized KKT stationarity inequality: when $y - Z \hat{b} \ne 0$,
$|(Z^\top (y - Z \hat{b}))_j| / \|y - Z \hat{b}\|_2 \le \sqrt{|M|} \, \lambda$. -/
theorem IsSqrtLassoMin.abs_transpose_mulVec_sub_div_le {Z : Matrix M J ℝ} {y : M → ℝ}
    {lam : ℝ} {bHat : J → ℝ} (hlam : 0 ≤ lam) (hMin : Z.IsSqrtLassoMin y lam bHat)
    (hr : y - Z *ᵥ bHat ≠ 0) (j : J) :
    |(Zᵀ *ᵥ (y - Z *ᵥ bHat)) j| / vecL2Norm (y - Z *ᵥ bHat) ≤
      Real.sqrt (Fintype.card M : ℝ) * lam :=
  (div_le_iff₀ (vecL2Norm_pos_of_ne hr)).mpr (hMin.abs_transpose_mulVec_sub_le hlam j)

/-- **Converse KKT condition at $0$**: if $\lambda \ge 0$ and
$|(Z^\top y)_j| \le \sqrt{|M|} \, \lambda \, \|y\|_2$ for all $j \in J$, then $0$ is a global
square-root Lasso minimizer. -/
theorem isSqrtLassoMin_zero_of_abs_transpose_mulVec_le {Z : Matrix M J ℝ} {y : M → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hDual : ∀ j : J, |(Zᵀ *ᵥ y) j| ≤ Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm y) :
    Z.IsSqrtLassoMin y lam 0 := by
  by_cases hy : y = 0
  · subst hy; exact isSqrtLassoMin_zero_of_zero_response Z hlam
  have hy_pos := vecL2Norm_pos_of_ne hy
  have hM_ne : Nonempty M := not_isEmpty_iff.mp fun _ ↦ hy (Subsingleton.elim y 0)
  have hn_pos : (0 : ℝ) < Real.sqrt (Fintype.card M : ℝ) := sqrt_card_pos
  intro b; rw [sqrtLassoObj_zero_right, sqrtLassoObj_apply]
  have hdot : y ⬝ᵥ (Z *ᵥ b) ≤ Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm y * vecL1Norm b :=
    dotProduct_transpose_mulVec_eq Z y b ▸ abs_dotProduct_le_mul_vecL1Norm hDual
  have hcs : y ⬝ᵥ (y - Z *ᵥ b) ≤ vecL2Norm y * vecL2Norm (y - Z *ᵥ b) :=
    (le_abs_self _).trans (abs_dotProduct_le_vecL2Norm_mul _ _)
  have hsum : (vecL2Norm y) ^ 2 = y ⬝ᵥ (y - Z *ᵥ b) + y ⬝ᵥ (Z *ᵥ b) := by
    rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct, ← dotProduct_add, sub_add_cancel]
  have hdiv := div_le_div_of_nonneg_right (by nlinarith : vecL2Norm y ≤
    vecL2Norm (y - Z *ᵥ b) + Real.sqrt (Fintype.card M : ℝ) * lam * vecL1Norm b) hn_pos.le
  rwa [add_div, show Real.sqrt (Fintype.card M : ℝ) * lam * vecL1Norm b /
    Real.sqrt (Fintype.card M : ℝ) = lam * vecL1Norm b by field_simp [hn_pos.ne']] at hdiv

/-- Exact KKT characterization of $0$ as a square-root Lasso minimizer for $\lambda \ge 0$. -/
theorem isSqrtLassoMin_zero_iff {Z : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) :
    Z.IsSqrtLassoMin y lam 0 ↔
      ∀ j : J, |(Zᵀ *ᵥ y) j| ≤ Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm y :=
  ⟨fun hMin j ↦ by
      have h := hMin.abs_transpose_mulVec_sub_le hlam j
      rwa [mulVec_zero, sub_zero] at h,
    isSqrtLassoMin_zero_of_abs_transpose_mulVec_le hlam⟩

/-- **Directional basic inequality for square-root Lasso**: for $y = Z \theta + w$ and any
minimizer $\hat{\theta}$ of $\mathcal{S}_{Z, y, \lambda}$ with $\lambda \ge 0$ and `[Nonempty M]`,
$$\|Z(\hat{\theta} - \theta)\|_2^2 + \sqrt{|M|} \, \lambda \, \|y - Z\hat{\theta}\|_2
(\|\hat{\theta}\|_1 - \|\theta\|_1) \le (Z^\top w) \cdot (\hat{\theta} - \theta).$$ -/
theorem IsSqrtLassoMin.basic_inequality [Nonempty M] {Z : Matrix M J ℝ}
    {θ θHat : J → ℝ} {w : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat) :
    vecL2NormSq (Z *ᵥ (θHat - θ)) +
        Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat) *
          (vecL1Norm θHat - vecL1Norm θ) ≤
      (Zᵀ *ᵥ w) ⬝ᵥ (θHat - θ) := by
  set y : M → ℝ := Z *ᵥ θ + w; set rHat : M → ℝ := y - Z *ᵥ θHat; set Δ : J → ℝ := θHat - θ
  have hwr : w - rHat = Z *ᵥ Δ := by
    rw [mulVec_sub]; ext i
    simp only [y, rHat, Pi.sub_apply, Pi.add_apply]; ring
  by_cases hr : rHat = 0
  · have hZw : Z *ᵥ Δ = w := by rw [← hwr, hr, sub_zero]
    rw [hr, vecL2Norm_zero, mul_zero, zero_mul, add_zero, dotProduct_transpose_mulVec_eq, hZw,
      vecL2NormSq_eq_dotProduct]
  have hineq := sqrtLassoMin_directional_ineq hlam hMin hr (θ - θHat)
    (c := vecL1Norm θ - vecL1Norm θHat) fun t ht ↦ by
      rw [show θHat + t • (θ - θHat) = (1 - t) • θHat + t • θ by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
      exact (vecL1Norm_add_le _ _).trans_eq (by
        rw [vecL1Norm_smul, vecL1Norm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2.le),
          abs_of_nonneg ht.1.le]; ring)
  have hZ : -(Z *ᵥ (θ - θHat)) = w - rHat := by rw [← mulVec_neg, neg_sub, hwr]
  have hdecomp : rHat ⬝ᵥ (w - rHat) = (Zᵀ *ᵥ w) ⬝ᵥ Δ - vecL2NormSq (Z *ᵥ Δ) := by
    have hrHat_eq : rHat = w - Z *ᵥ Δ := (sub_sub_cancel w rHat).symm.trans (congrArg (w - ·) hwr)
    rw [hwr, hrHat_eq, sub_dotProduct, dotProduct_transpose_mulVec_eq, vecL2NormSq_eq_dotProduct]
  rw [show y - Z *ᵥ θHat = rHat from rfl, hZ, hdecomp] at hineq; linarith

private lemma l1_le_of_residual_eq_zero {Z : Matrix M J ℝ} {θ θHat : J → ℝ} {w : M → ℝ}
    {lam a : ℝ} (hlam : 0 < lam) (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat)
    (hr : Z *ᵥ θ + w - Z *ᵥ θHat = 0)
    (hDual : ∀ j : J, |(Zᵀ *ᵥ w) j| ≤
      a * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat)) :
    vecL1Norm θHat ≤ vecL1Norm θ := by
  have hZw : Z *ᵥ (θHat - θ) = w := by
    rw [mulVec_sub]; ext i; have hi := congrFun hr i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  have hw0 : w = 0 := vecL2NormSq_eq_zero_iff.mp (by
    rw [vecL2NormSq_eq_dotProduct, show w ⬝ᵥ w = (Zᵀ *ᵥ w) ⬝ᵥ (θHat - θ) by
      rw [dotProduct_transpose_mulVec_eq, hZw], dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := hDual j
      rw [hr, vecL2Norm_zero, mul_zero, abs_nonpos_iff] at hj
      rw [hj, zero_mul])
  have hopt := hMin.le θ
  rw [sqrtLassoObj_apply, sqrtLassoObj_apply, hr, vecL2Norm_zero, zero_div, zero_add,
    add_sub_cancel_left, hw0, vecL2Norm_zero, zero_div, zero_add] at hopt
  exact le_of_mul_le_mul_left hopt hlam

private lemma dual_cone_step [Nonempty M] {Z : Matrix M J ℝ} {θ θHat : J → ℝ} {w : M → ℝ}
    {lam a A B : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a)
    (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat) (hr : Z *ᵥ θ + w - Z *ᵥ θHat ≠ 0)
    (hDual : ∀ j : J, |(Zᵀ *ᵥ w) j| ≤
      a * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat))
    (h1 : B - A ≤ vecL1Norm θHat - vecL1Norm θ) (h2 : vecL1Norm (θHat - θ) ≤ A + B) :
    B * (1 - a) ≤ (1 + a) * A := by
  set rHat := Z *ᵥ θ + w - Z *ᵥ θHat; set Δ := θHat - θ
  have hbasic := hMin.basic_inequality hlam.le
  have hc0 : 0 ≤ a * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm rHat :=
    mul_nonneg (mul_nonneg (mul_nonneg ha0 hlam.le) sqrt_card_pos.le) (vecL2Norm_nonneg rHat)
  have hdual_dot :=
    (abs_dotProduct_le_mul_vecL1Norm hDual).trans (mul_le_mul_of_nonneg_left h2 hc0)
  have hfac_pos : 0 < Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm rHat :=
    mul_pos (mul_pos sqrt_card_pos hlam) (vecL2Norm_pos_of_ne hr)
  have hnorm_sq := vecL2NormSq_nonneg (Z *ᵥ Δ)
  have hstep := mul_le_mul_of_nonneg_left h1 hfac_pos.le
  exact le_of_mul_le_mul_left (by linarith :
    (Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm rHat) * (B * (1 - a)) ≤
    (Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm rHat) * ((1 + a) * A)) hfac_pos

/-- **Square-root Lasso $\ell_1$ control under residual-scaled dual bound**: if
$y = Z \theta + w$, $\hat{\theta}$ minimizes $\mathcal{S}_{Z, y, \lambda}$ ($\lambda > 0$),
$0 \le a < 1$, and $|(Z^\top w)_j| \le a \lambda \sqrt{|M|} \|y - Z\hat{\theta}\|_2$ for all
$j \in J$, then $\|\hat{\theta}\|_1 \le \frac{1 + a}{1 - a} \|\theta\|_1$. -/
theorem IsSqrtLassoMin.vecL1Norm_le_of_dual_bound [Nonempty M] {Z : Matrix M J ℝ}
    {θ θHat : J → ℝ} {w : M → ℝ} {lam a : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat)
    (hDual : ∀ j : J, |(Zᵀ *ᵥ w) j| ≤
      a * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat)) :
    vecL1Norm θHat ≤ ((1 + a) / (1 - a)) * vecL1Norm θ := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
  by_cases hr : Z *ᵥ θ + w - Z *ᵥ θHat = 0
  · exact (mul_le_mul_of_nonneg_right (l1_le_of_residual_eq_zero hlam hMin hr hDual) h1a.le).trans
      (by nlinarith [vecL1Norm_nonneg θ, ha0])
  exact dual_cone_step hlam ha0 hMin hr hDual le_rfl (by
    have h := vecL1Norm_add_le θHat (-θ)
    rw [vecL1Norm_neg, ← sub_eq_add_neg, add_comm] at h
    exact h)

/-- **Compatibility cone membership for square-root Lasso**: when $\theta$ is supported on $S$,
$\lambda > 0$, $0 \le a < 1$, and
$|(Z^\top w)_j| \le a \lambda \sqrt{|M|} \|y - Z\hat{\theta}\|_2$,
any minimizer error $\hat{\theta} - \theta$ lies in $\mathcal{C}(S, (1 + a)/(1 - a))$. -/
theorem IsSqrtLassoMin.sub_mem_compatibilityCone [Nonempty M] {Z : Matrix M J ℝ}
    {S : Finset J} {θ θHat : J → ℝ} {w : M → ℝ} {lam a : ℝ}
    (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) (hS : ∀ j ∉ S, θ j = 0)
    (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat)
    (hDual : ∀ j : J, |(Zᵀ *ᵥ w) j| ≤
      a * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat)) :
    θHat - θ ∈ compatibilityCone S ((1 + a) / (1 - a)) := by
  classical set Δ : J → ℝ := θHat - θ; have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hsplit_θ : vecL1Norm θ = vecL1NormOn S θ := vecL1Norm_eq_vecL1NormOn_of_support_subset hS
  have hsplit_hat : vecL1Norm θHat = vecL1NormOn S θHat + vecL1NormCompl S Δ := by
    rw [← vecL1NormOn_add_vecL1NormCompl S θHat, vecL1NormCompl_sub_eq_of_support_subset hS]
  have hrev : vecL1NormOn S θ - vecL1NormOn S θHat ≤ vecL1NormOn S Δ := by
    simpa only [show θ - θHat = -Δ by simp [Δ], vecL1NormOn_neg] using
      vecL1NormOn_sub_le S θ θHat
  rw [mem_compatibilityCone_iff, div_mul_eq_mul_div, le_div_iff₀ h1a]
  by_cases hr : Z *ᵥ θ + w - Z *ᵥ θHat = 0
  · have hl1 := l1_le_of_residual_eq_zero hlam hMin hr hDual
    nlinarith [vecL1NormCompl_nonneg S Δ, vecL1NormOn_nonneg S Δ]
  exact dual_cone_step hlam ha0 hMin hr hDual (by linarith)
    (vecL1NormOn_add_vecL1NormCompl S Δ).symm.le

private lemma clear_noise_branch [Nonempty M] {θ : J → ℝ} {w : M → ℝ} {lam a d : ℝ}
    (hd : 0 < d)
    (h : a / d * lam * vecL1Norm θ ≤ vecL2Norm w / Real.sqrt (Fintype.card M : ℝ)) :
    a * Real.sqrt (Fintype.card M : ℝ) * lam * vecL1Norm θ ≤ d * vecL2Norm w := by
  have hn_pos : (0 : ℝ) < Real.sqrt (Fintype.card M : ℝ) := sqrt_card_pos
  have hm := mul_le_mul_of_nonneg_left h (mul_pos hn_pos hd).le
  rw [show a * Real.sqrt (Fintype.card M : ℝ) * lam * vecL1Norm θ =
    Real.sqrt (Fintype.card M : ℝ) * d * (a / d * lam * vecL1Norm θ) by field_simp [hd.ne']]
  exact hm.trans_eq (by field_simp [hn_pos.ne'])

/-- **van de Geer Lemma 3.1 (noise-dual control)**: under $y = Z \theta + w$, $\lambda > 0$,
$0 < a_0 < 1$, $|(Z^\top w)_j| \le a_0 \lambda \sqrt{|M|} \|w\|_2$ for all $j \in J$, and
$$\max\left(\frac{2 a_0}{(1 - \sqrt{a_0})(1 - a_0)},\; \frac{2}{(1 - \sqrt{a_0})^2}\right)
\lambda \|\theta\|_1 \le \frac{\|w\|_2}{\sqrt{|M|}},$$
any square-root Lasso minimizer $\hat{\theta}$ satisfies
$\sqrt{a_0} \|w\|_2 \le \|y - Z\hat{\theta}\|_2$ and
$\|\hat{\theta}\|_1 \le \frac{1 + \sqrt{a_0}}{1 - \sqrt{a_0}} \|\theta\|_1$. -/
theorem IsSqrtLassoMin.vecL1Norm_le_of_empirical_dual_bound [Nonempty M] {Z : Matrix M J ℝ}
    {θ θHat : J → ℝ} {w : M → ℝ} {lam a₀ : ℝ}
    (hlam : 0 < lam) (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < 1)
    (hMin : Z.IsSqrtLassoMin (Z *ᵥ θ + w) lam θHat)
    (hDual_w : ∀ j : J, |(Zᵀ *ᵥ w) j| ≤
      a₀ * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm w)
    (hNoise : max (2 * a₀ / ((1 - Real.sqrt a₀) * (1 - a₀)))
        (2 / (1 - Real.sqrt a₀) ^ 2) * lam * vecL1Norm θ ≤
      vecL2Norm w / Real.sqrt (Fintype.card M : ℝ)) :
    Real.sqrt a₀ * vecL2Norm w ≤ vecL2Norm (Z *ᵥ θ + w - Z *ᵥ θHat) ∧
      vecL1Norm θHat ≤ ((1 + Real.sqrt a₀) / (1 - Real.sqrt a₀)) * vecL1Norm θ := by
  set rHat : M → ℝ := Z *ᵥ θ + w - Z *ᵥ θHat; set Δ : J → ℝ := θHat - θ
  have hn_pos : (0 : ℝ) < Real.sqrt (Fintype.card M : ℝ) := sqrt_card_pos
  have hsqrt_pos := Real.sqrt_pos.mpr ha₀_pos
  have hsqrt_lt : Real.sqrt a₀ < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt ha₀_pos.le ha₀_lt
  have hs1 := sub_pos.mpr hsqrt_lt; have h1a := sub_pos.mpr ha₀_lt
  -- Step 1: Rule out `‖rHat‖₂ < √a₀ * ‖w‖₂` by combining the basic inequality with the SNR bound.
  have hrHat_ge : Real.sqrt a₀ * vecL2Norm w ≤ vecL2Norm rHat := by
    by_contra hlt; rw [not_le] at hlt
    have hw_pos : 0 < vecL2Norm w := vecL2Norm_pos_of_ne fun hw0 ↦
      (not_lt.mpr (vecL2Norm_nonneg rHat)) (by
        rw [hw0, vecL2Norm_zero, mul_zero] at hlt; exact hlt)
    have hZΔ_ge : vecL2Norm w - vecL2Norm rHat ≤ vecL2Norm (Z *ᵥ Δ) := by
      have htri := vecL2Norm_add_le rHat (Z *ᵥ Δ)
      rw [← show w = rHat + Z *ᵥ Δ by
        rw [mulVec_sub]; ext i; simp only [rHat, Pi.add_apply, Pi.sub_apply]; ring] at htri
      linarith
    have hdiff_pos : (1 - Real.sqrt a₀) * vecL2Norm w < vecL2Norm w - vecL2Norm rHat := by
      linarith
    have hZΔ_sq : (1 - Real.sqrt a₀) ^ 2 * (vecL2Norm w) ^ 2 < vecL2NormSq (Z *ᵥ Δ) := by
      rw [← sq_vecL2Norm, ← mul_pow]
      exact pow_lt_pow_left₀ (hdiff_pos.trans_le hZΔ_ge) (by positivity) two_ne_zero
    have hbasic := hMin.basic_inequality hlam.le
    have hΔ_l1 : vecL1Norm Δ ≤ vecL1Norm θHat + vecL1Norm θ := by
      simpa only [Δ, sub_eq_add_neg, vecL1Norm_neg] using vecL1Norm_add_le θHat (-θ)
    have hdual_dot : (Zᵀ *ᵥ w) ⬝ᵥ Δ ≤ a₀ * Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm w *
        (vecL1Norm θHat + vecL1Norm θ) := ((abs_dotProduct_le_mul_vecL1Norm hDual_w).trans
      (mul_le_mul_of_nonneg_left hΔ_l1 (mul_nonneg (mul_nonneg (mul_nonneg ha₀_pos.le hlam.le)
        hn_pos.le) (vecL2Norm_nonneg w)))).trans_eq (by ring)
    have hTerm1 := clear_noise_branch (mul_pos hs1 h1a) ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le) (vecL1Norm_nonneg θ)).trans hNoise)
    have hTerm2 := clear_noise_branch (sq_pos_of_pos hs1) ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le) (vecL1Norm_nonneg θ)).trans hNoise)
    have hcontra_2 (hU : vecL2NormSq (Z *ᵥ Δ) ≤
        2 * Real.sqrt (Fintype.card M : ℝ) * lam * vecL2Norm w * vecL1Norm θ) : False := by
      have := mul_le_mul_of_nonneg_right hTerm2 hw_pos.le; nlinarith
    have hr_le_w : vecL2Norm rHat ≤ vecL2Norm w := by
      linarith [mul_le_mul_of_nonneg_right hsqrt_lt.le (vecL2Norm_nonneg w)]
    -- Step 1a: Case `‖θHat‖₁ ≤ ‖θ‖₁`, and Step 1b: Case `‖θ‖₁ < ‖θHat‖₁` split at `a₀ * ‖w‖₂`.
    by_cases hl1_le : vecL1Norm θHat ≤ vecL1Norm θ
    · apply hcontra_2
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (vecL2Norm_nonneg w) ha₀_lt.le)
        (add_nonneg (vecL1Norm_nonneg θHat) (vecL1Norm_nonneg θ))
      have := mul_le_mul_of_nonneg_right hr_le_w (sub_nonneg.mpr hl1_le)
      nlinarith [mul_le_mul_of_nonneg_left (by linarith :
        a₀ * vecL2Norm w * (vecL1Norm θHat + vecL1Norm θ) + vecL2Norm rHat *
          (vecL1Norm θ - vecL1Norm θHat) ≤ 2 * vecL2Norm w * vecL1Norm θ)
        (mul_nonneg hn_pos.le hlam.le)]
    · have hmin_diff : Real.sqrt (Fintype.card M : ℝ) * lam * (vecL1Norm θHat - vecL1Norm θ) ≤
          vecL2Norm w - vecL2Norm rHat := by
        have hmul := mul_le_mul_of_nonneg_left (hMin.le θ) hn_pos.le
        rw [sqrtLassoObj_apply, sqrtLassoObj_apply, add_sub_cancel_left,
          show Z *ᵥ θ + w - Z *ᵥ θHat = rHat from rfl, mul_add, mul_add,
          mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne'] at hmul; linarith
      by_cases hcase : a₀ * vecL2Norm w ≤ vecL2Norm rHat
      · apply hcontra_2
        have := mul_nonneg (sub_nonneg.mpr hcase)
          (mul_nonneg (mul_nonneg hn_pos.le hlam.le) (sub_nonneg.mpr (le_of_not_ge hl1_le)))
        have := mul_le_of_le_one_left (mul_nonneg (mul_nonneg (mul_nonneg hn_pos.le hlam.le)
          (vecL2Norm_nonneg w)) (vecL1Norm_nonneg θ)) ha₀_lt.le; nlinarith
      · rw [not_le] at hcase
        have hZΔ_sq' : (vecL2Norm w - vecL2Norm rHat) ^ 2 ≤ vecL2NormSq (Z *ᵥ Δ) := by
          rw [← sq_vecL2Norm]; exact pow_le_pow_left₀ (sub_nonneg.mpr hr_le_w) hZΔ_ge 2
        have := mul_le_mul_of_nonneg_left hmin_diff (sub_pos.mpr hcase).le
        have := mul_lt_mul_of_pos_left hdiff_pos (mul_pos h1a hw_pos); nlinarith
  -- Step 2: Upgrade the noise-dual bound to a residual-scaled dual bound with parameter `√a₀`.
  refine ⟨hrHat_ge, hMin.vecL1Norm_le_of_dual_bound hlam hsqrt_pos.le hsqrt_lt fun j ↦ ?_⟩
  have hsq : Real.sqrt a₀ * lam * Real.sqrt (Fintype.card M : ℝ) * (Real.sqrt a₀ * vecL2Norm w) =
      a₀ * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm w := by
    rw [show Real.sqrt a₀ * lam * Real.sqrt (Fintype.card M : ℝ) * (Real.sqrt a₀ * vecL2Norm w) =
      (Real.sqrt a₀ * Real.sqrt a₀) * lam * Real.sqrt (Fintype.card M : ℝ) * vecL2Norm w by ring,
      Real.mul_self_sqrt ha₀_pos.le]
  exact ((hDual_w j).trans_eq hsq.symm).trans
    (mul_le_mul_of_nonneg_left hrHat_ge (by positivity))

end KKTAndOptimality

end Matrix

/-! ### 3. Self-Normalized Gaussian Tail Bound (van de Geer Lemma 8.1) -/

namespace ProbabilityTheory

open MeasureTheory
open scoped RealInnerProductSpace NNReal Matrix

section SelfNormalizedGaussianTail

private lemma hasLaw_toLp_inv_sqrt_stdGaussian {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} {X : Ω → M → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ((Real.sqrt v)⁻¹ • X ω))
      (stdGaussian (EuclideanSpace ℝ M)) P := by
  set σ : ℝ := Real.sqrt v; let vNN : ℝ≥0 := ⟨v, hv.le⟩
  change HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 vNN) P at hX
  have h1 : (gaussianReal 0 vNN).map (σ⁻¹ * ·) = gaussianReal (0 : ℝ) 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv.le]; exact inv_mul_cancel₀ hv.ne'
  have hpi : (Measure.pi fun _ : M ↦ gaussianReal 0 vNN).map (fun x i ↦ σ⁻¹ * x i) =
      Measure.pi fun _ : M ↦ gaussianReal (0 : ℝ) 1 := by
    have : ∀ _ : M, SigmaFinite ((gaussianReal 0 vNN).map (σ⁻¹ * ·)) := fun _ ↦ h1 ▸ inferInstance
    rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ⁻¹).aemeasurable]
    congr 1; funext _; exact h1
  exact (⟨(by fun_prop : Measurable _).aemeasurable, by
    rw [show (fun x : M → ℝ ↦ WithLp.toLp 2 (σ⁻¹ • x)) =
        (WithLp.toLp 2 : (M → ℝ) → EuclideanSpace ℝ M) ∘ (fun x i ↦ σ⁻¹ * x i) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hpi, map_pi_eq_stdGaussian]⟩ :
    HasLaw (fun x : M → ℝ ↦ WithLp.toLp 2 (σ⁻¹ • x)) (stdGaussian (EuclideanSpace ℝ M))
      (Measure.pi fun _ : M ↦ gaussianReal 0 vNN)).fun_comp hX

private lemma norm_sq_orthogonalProjectionOnto_span_and_perp {M : Type*} [Fintype M]
    {hatZ : M → ℝ} (hhatZ : PaperLib.Matrix.vecL2NormSq hatZ = 1) (x : EuclideanSpace ℝ M) :
    ‖(Submodule.span ℝ {WithLp.toLp 2 hatZ}).orthogonalProjectionOnto x‖ ^ 2 =
        (hatZ ⬝ᵥ x.ofLp) ^ 2 ∧
      ‖(Submodule.span ℝ {WithLp.toLp 2 hatZ})ᗮ.orthogonalProjectionOnto x‖ ^ 2 =
        PaperLib.Matrix.vecL2NormSq x.ofLp - (hatZ ⬝ᵥ x.ofLp) ^ 2 := by
  set u : EuclideanSpace ℝ M := WithLp.toLp 2 hatZ
  set K₁ : Submodule ℝ (EuclideanSpace ℝ M) := Submodule.span ℝ {u}
  have hu_norm : ‖u‖ = 1 := (sq_eq_one_iff.mp (by rwa [EuclideanSpace.real_norm_sq_eq,
    ← PaperLib.Matrix.vecL2NormSq_def])).resolve_right (by linarith [norm_nonneg u])
  have hstar : K₁.starProjection x = (inner ℝ u x) • u :=
    Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, real_inner_comm, sub_self]))
  have hinner : inner ℝ u x = hatZ ⬝ᵥ x.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, RCLike.inner_apply, mul_comm]
  have hK₁ : ‖K₁.orthogonalProjectionOnto x‖ ^ 2 = (hatZ ⬝ᵥ x.ofLp) ^ 2 := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply, hstar, norm_smul, hu_norm,
      mul_one, Real.norm_eq_abs, sq_abs, hinner]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal
    (K₁.starProjection_apply_mem x) (K₁ᗮ.starProjection_apply_mem x))
  rw [K₁.starProjection_add_starProjection_orthogonal] at hpyth
  simp only [Submodule.starProjection_apply, Submodule.norm_coe, ← sq] at hpyth hK₁
  rw [EuclideanSpace.real_norm_sq_eq, ← PaperLib.Matrix.vecL2NormSq_def] at hpyth; exact ⟨hK₁,
    by linarith⟩

private lemma integrable_and_integral_exp_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → ℝ} {d c : ℝ} (hd : 0 < d) (hc : c < 2⁻¹)
    (hV : HasLaw V (TauCeti.Probability.chiSquaredMeasure d) P) :
    Integrable (fun ω ↦ Real.exp (c * V ω)) P ∧
      ∫ ω, Real.exp (c * V ω) ∂P = (1 - 2 * c) ^ (-(d / 2 : ℝ)) := by
  refine ⟨hV.integrable_fun_comp (f := fun x : ℝ ↦ Real.exp (c * x)) ?_, ?_⟩
  · change c ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure d)
    rwa [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hd, Set.mem_Iio, one_div]
  · rw [← TauCeti.Probability.mgf_id_chiSquaredMeasure hd.le hc, mgf]
    exact hV.integral_comp (f := fun x : ℝ ↦ Real.exp (c * x)) (by fun_prop)

private lemma tail_bound_algebra {n u : ℝ} (hu1 : 1 < u) (hun : u < n) :
    let t : ℝ := (u - 1) / (2 * u * (n - u))
    (1 - 2 * (t * (n - u))) ^ (-(1 / 2 : ℝ)) *
        (1 - 2 * (-(t * u))) ^ (-((n - 1) / 2 : ℝ)) ≤
      Real.sqrt u * Real.exp (-((u - 1) / 2)) := by
  intro t; have hu0 : 0 < u := lt_trans zero_lt_one hu1
  have hnu : 0 < n - u := sub_pos.mpr hun; have hn1 : 0 < n - 1 := by linarith
  rw [show 1 - 2 * (t * (n - u)) = u⁻¹ by dsimp [t]; field_simp [hu0.ne', hnu.ne']; ring,
    show 1 - 2 * (-(t * u)) = (n - 1) / (n - u) by dsimp [t]; field_simp [hu0.ne', hnu.ne']; ring,
    Real.inv_rpow hu0.le, Real.rpow_neg hu0.le, inv_inv, ← Real.sqrt_eq_rpow,
    Real.rpow_neg (div_pos hn1 hnu).le, ← Real.inv_rpow (div_pos hn1 hnu).le,
    show ((n - 1) / (n - u))⁻¹ = 1 - (u - 1) / (n - 1) by field_simp [hn1.ne', hnu.ne']; ring]
  have h0 : 0 ≤ 1 - (u - 1) / (n - 1) := by rw [sub_nonneg, div_le_one hn1]; linarith
  have hbase : 1 - (u - 1) / (n - 1) ≤ Real.exp (-((u - 1) / (n - 1))) := by
    linarith [Real.add_one_le_exp (-((u - 1) / (n - 1)))]
  refine mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow h0 hbase (by positivity)).trans_eq ?_) (Real.sqrt_nonneg u)
  rw [← Real.exp_mul]; congr 1; field_simp [hn1.ne']

/-- **van de Geer (2016) Lemma 8.1 (self-normalized Gaussian tail bound)**: for an i.i.d. centered
Gaussian vector $X \sim \mathcal{N}(0, v I_M)$ ($v > 0$, $M$ nonempty), any vector
$z \in \mathbb{R}^M$ satisfying $\|z\|_2^2 \le |M|$, and any threshold $u > 1$,
$$P\left(\frac{|z \cdot X|}{\|X\|_2} > \sqrt{u}\right)
\le \mathbf{1}_{u < |M|} \sqrt{u} \exp\left(-\frac{u - 1}{2}\right).$$ -/
theorem measureReal_abs_dotProduct_div_norm_gt_gaussianReal
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Nonempty M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → M → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P)
    {z : M → ℝ} (hz : PaperLib.Matrix.vecL2NormSq z ≤ Fintype.card M) {u : ℝ} (hu : 1 < u) :
    P.real {ω | Real.sqrt u < |z ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)} ≤
      if u < Fintype.card M then Real.sqrt u * Real.exp (-((u - 1) / 2)) else 0 := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_dotProduct, abs_zero, zero_div, not_lt.mpr (Real.sqrt_nonneg u),
      Set.ofPred_false, measureReal_empty]; split_ifs <;> positivity
  by_cases huM : u < Fintype.card M
  swap
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huM, show {ω | Real.sqrt u < |z ⬝ᵥ X ω| /
        Matrix.vecL2Norm (X ω)} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      by_cases hX0 : X ω = 0
      · rw [hX0, dotProduct_zero, abs_zero, Matrix.vecL2Norm_zero, zero_div]
        exact Real.sqrt_nonneg u
      have hX_pos := Matrix.vecL2Norm_pos_of_ne hX0
      exact (div_le_iff₀ hX_pos).mpr ((Matrix.abs_dotProduct_le_vecL2Norm_mul z (X ω)).trans
        (mul_le_mul_of_nonneg_right (Matrix.vecL2Norm_def z ▸
          Real.sqrt_le_sqrt (hz.trans (not_lt.mp huM))) hX_pos.le)), measureReal_empty]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd huM h]
  -- Step 1: Normalize `z` to unit vector `hatZ`, standardize `X`, and project onto `K₁ ⊕ K₂`.
  set n : ℝ := (Fintype.card M : ℝ); have hn1_pos : 0 < n - 1 := sub_pos.mpr (hu.trans huM)
  have hnu_pos := sub_pos.mpr huM; have hz_pos := Matrix.vecL2Norm_pos_of_ne hz0
  set hatZ : M → ℝ := (Matrix.vecL2Norm z)⁻¹ • z
  have hhatZ_sq : PaperLib.Matrix.vecL2NormSq hatZ = 1 := by
    rw [PaperLib.Matrix.vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
      inv_mul_cancel₀ (pow_ne_zero 2 hz_pos.ne')]
  set σ : ℝ := Real.sqrt v; set G : Ω → EuclideanSpace ℝ M := fun ω ↦ WithLp.toLp 2 (σ⁻¹ • X ω)
  have hG := hasLaw_toLp_inv_sqrt_stdGaussian hv hX
  set uVec : EuclideanSpace ℝ M := WithLp.toLp 2 hatZ
  set K₁ : Submodule ℝ (EuclideanSpace ℝ M) := Submodule.span ℝ {uVec}; set K₂ := K₁ᗮ
  have huVec_ne : uVec ≠ 0 := fun h0 ↦ by
    have h1 := congrArg WithLp.ofLp h0
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero] at h1
    rw [h1, PaperLib.Matrix.vecL2NormSq_zero] at hhatZ_sq
    exact zero_ne_one hhatZ_sq
  have hfin1 : Module.finrank ℝ K₁ = 1 := finrank_span_singleton huVec_ne
  have hfin2_cast : (Module.finrank ℝ K₂ : ℝ) = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K₁
    rw [hfin1, finrank_euclideanSpace] at hadd
    rw [show Module.finrank ℝ K₂ = Fintype.card M - 1 by dsimp [K₂]; omega,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  set Y : Ω → ℝ := fun ω ↦ (hatZ ⬝ᵥ (σ⁻¹ • X ω)) ^ 2
  set W : Ω → ℝ := fun ω ↦ PaperLib.Matrix.vecL2NormSq (σ⁻¹ • X ω) - Y ω
  have hY_eq : Y = fun ω ↦ ‖K₁.orthogonalProjectionOnto (G ω)‖ ^ 2 :=
    funext fun ω ↦ (norm_sq_orthogonalProjectionOnto_span_and_perp hhatZ_sq (G ω)).1.symm
  have hW_eq : W = fun ω ↦ ‖K₂.orthogonalProjectionOnto (G ω)‖ ^ 2 :=
    funext fun ω ↦ (norm_sq_orthogonalProjectionOnto_span_and_perp hhatZ_sq (G ω)).2.symm
  have hYW_indep : IndepFun Y W P := by
    have hK_ortho : Pairwise fun b₁ b₂ : Bool ↦
        Submodule.IsOrtho (_root_.cond b₁ K₁ K₂) (_root_.cond b₂ K₁ K₂) := by
      rintro (_ | _) (_ | _) hne <;> first | exact absurd rfl hne |
        exact Submodule.isOrtho_orthogonal_left K₁ | exact Submodule.isOrtho_orthogonal_right K₁
    have hi := (hG.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian
      (fun b : Bool ↦ _root_.cond b K₁ K₂) hK_ortho).indepFun (by decide : (true : Bool) ≠ false)
    rw [hY_eq, hW_eq]; exact hi
  have hY_law : HasLaw Y (TauCeti.Probability.chiSquaredMeasure 1) P := hY_eq ▸ by
    simpa only [hfin1, Nat.cast_one] using hG.norm_sq_orthogonalProjectionOnto_stdGaussian K₁
  have hW_law : HasLaw W (TauCeti.Probability.chiSquaredMeasure (n - 1)) P := by
    rw [hW_eq, ← hfin2_cast]; exact hG.norm_sq_orthogonalProjectionOnto_stdGaussian K₂
  -- Step 2: Embed the self-normalized tail event into `{ω | 0 ≤ (n - u) * Y ω - u * W ω}`.
  set Zc : Ω → ℝ := fun ω ↦ (n - u) * Y ω - u * W ω
  have hsub : {ω | Real.sqrt u < |z ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)} ⊆ {ω | 0 ≤ Zc ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hX_pos : 0 < Matrix.vecL2Norm (X ω) := Matrix.vecL2Norm_pos_of_ne fun h0 ↦ by
      rw [h0, Matrix.vecL2Norm_zero, div_zero] at hω; linarith [Real.sqrt_nonneg u]
    have hsqrt_ineq : Real.sqrt u * Matrix.vecL2Norm (X ω) < Real.sqrt n * |hatZ ⬝ᵥ X ω| := by
      have hlt' := (lt_div_iff₀ hX_pos).mp hω
      rw [show z ⬝ᵥ X ω = Matrix.vecL2Norm z * (hatZ ⬝ᵥ X ω) by
          rw [smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hz_pos.ne'],
        abs_mul, abs_of_pos hz_pos] at hlt'
      exact hlt'.trans_le (mul_le_mul_of_nonneg_right
        (Matrix.vecL2Norm_def z ▸ Real.sqrt_le_sqrt hz) (abs_nonneg _))
    have hsq := pow_lt_pow_left₀ hsqrt_ineq (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt (by linarith),
      Matrix.sq_vecL2Norm, sq_abs] at hsq
    have hv_eq : PaperLib.Matrix.vecL2NormSq (X ω) = v * (Y ω + W ω) := by
      dsimp [W]; rw [add_sub_cancel, PaperLib.Matrix.vecL2NormSq_smul, inv_pow, Real.sq_sqrt hv.le]
      field_simp [hv.ne']
    have hY_scale : (hatZ ⬝ᵥ X ω) ^ 2 = v * Y ω := by
      dsimp [Y]; rw [dotProduct_smul, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hv.le]
      field_simp [hv.ne']
    rw [hv_eq, hY_scale] at hsq; dsimp [Zc]; nlinarith
  -- Step 3: Apply the Chernoff bound at `t = (u - 1) / (2u(n - u))` using χ² MGFs.
  set t : ℝ := (u - 1) / (2 * u * (n - u))
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hu) (mul_pos (mul_pos two_pos hu_pos) hnu_pos)
  have ht1_lt : t * (n - u) < 2⁻¹ := by
    rw [show t * (n - u) = (u - 1) / (2 * u) by dsimp [t]; field_simp [hu_pos.ne', hnu_pos.ne'],
      div_lt_iff₀ (mul_pos two_pos hu_pos)]; linarith
  have ht2_lt : -(t * u) < 2⁻¹ := by linarith [mul_pos ht_pos hu_pos]
  obtain ⟨hf1_int, hI1⟩ := integrable_and_integral_exp_chiSquared zero_lt_one ht1_lt hY_law
  obtain ⟨hf2_int, hI2⟩ := integrable_and_integral_exp_chiSquared hn1_pos ht2_lt hW_law
  have hprod_indep : IndepFun (fun ω ↦ Real.exp (t * (n - u) * Y ω))
      (fun ω ↦ Real.exp (-(t * u) * W ω)) P :=
    hYW_indep.comp (φ := fun y ↦ Real.exp (t * (n - u) * y))
      (ψ := fun w ↦ Real.exp (-(t * u) * w)) (by fun_prop) (by fun_prop)
  have heq_prod : (fun ω ↦ Real.exp (t * Zc ω)) =
      (fun ω ↦ Real.exp (t * (n - u) * Y ω)) * (fun ω ↦ Real.exp (-(t * u) * W ω)) := by
    funext ω; simp only [Pi.mul_apply, ← Real.exp_add, Zc]; congr 1; ring
  have hchernoff : P.real {ω | 0 ≤ Zc ω} ≤ mgf Zc P t := by
    simpa only [neg_mul, mul_zero, Real.exp_zero, inv_one, one_mul] using
      measure_ge_le_exp_mul_mgf (X := Zc) (μ := P) 0 ht_pos.le
        (heq_prod ▸ hprod_indep.integrable_mul hf1_int hf2_int)
  have hmgf : mgf Zc P t = (1 - 2 * (t * (n - u))) ^ (-(1 / 2 : ℝ)) *
      (1 - 2 * (-(t * u))) ^ (-((n - 1) / 2 : ℝ)) := by
    rw [mgf, heq_prod, hprod_indep.integral_mul_eq_mul_integral
      hf1_int.aestronglyMeasurable hf2_int.aestronglyMeasurable, hI1, hI2]
  exact (measureReal_mono hsub).trans
    (hchernoff.trans (hmgf.le.trans (tail_bound_algebra hu huM)))

/-- Empirical-norm form of van de Geer Lemma 8.1: when $\|z\|_2^2 \le |M|$ and $u > 1$,
$$P\left(\frac{|z \cdot X| / |M|}{\|X\|_2 / \sqrt{|M|}} > \sqrt{\frac{u}{|M|}}\right)
\le \mathbf{1}_{u < |M|} \sqrt{u} \exp\left(-\frac{u - 1}{2}\right).$$ -/
theorem measureReal_abs_empiricalDotProduct_div_empiricalNorm_gt_gaussianReal
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Nonempty M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → M → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P)
    {z : M → ℝ} (hz : PaperLib.Matrix.vecL2NormSq z ≤ Fintype.card M) {u : ℝ} (hu : 1 < u) :
    P.real {ω | Real.sqrt (u / Fintype.card M) < (|z ⬝ᵥ X ω| / Fintype.card M) /
        (Matrix.vecL2Norm (X ω) / Real.sqrt (Fintype.card M : ℝ))} ≤
      if u < Fintype.card M then Real.sqrt u * Real.exp (-((u - 1) / 2)) else 0 := by
  have hn_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos := Real.sqrt_pos.mpr hn_pos
  rw [show {ω | Real.sqrt (u / Fintype.card M) < (|z ⬝ᵥ X ω| / Fintype.card M) /
        (Matrix.vecL2Norm (X ω) / Real.sqrt (Fintype.card M : ℝ))} =
      {ω | Real.sqrt u < |z ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)} by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [Real.sqrt_div (by linarith), show (|z ⬝ᵥ X ω| / Fintype.card M) /
        (Matrix.vecL2Norm (X ω) / Real.sqrt (Fintype.card M : ℝ)) =
        (|z ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)) / Real.sqrt (Fintype.card M : ℝ) by
      by_cases hX0 : Matrix.vecL2Norm (X ω) = 0
      · rw [hX0, zero_div, div_zero, div_zero, zero_div]
      · field_simp [hX0, hn_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le],
      div_lt_div_iff_of_pos_right hsqrt_pos]]
  exact measureReal_abs_dotProduct_div_norm_gt_gaussianReal hv hX hz hu

/-- Unit-Euclidean-norm form of van de Geer Lemma 8.1: when $\|z\|_2^2 \le 1$ and $u > 1$,
$$P\left(\frac{|z \cdot X|}{\|X\|_2 / \sqrt{|M|}} > \sqrt{u}\right)
\le \mathbf{1}_{u < |M|} \sqrt{u} \exp\left(-\frac{u - 1}{2}\right).$$ -/
theorem measureReal_abs_dotProduct_div_empiricalNorm_gt_gaussianReal
    {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [Nonempty M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → M → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P)
    {z : M → ℝ} (hz : PaperLib.Matrix.vecL2NormSq z ≤ 1) {u : ℝ} (hu : 1 < u) :
    P.real {ω | Real.sqrt u <
        |z ⬝ᵥ X ω| / (Matrix.vecL2Norm (X ω) / Real.sqrt (Fintype.card M : ℝ))} ≤
      if u < Fintype.card M then Real.sqrt u * Real.exp (-((u - 1) / 2)) else 0 := by
  have hn_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos := Real.sqrt_pos.mpr hn_pos
  set z' : M → ℝ := Real.sqrt (Fintype.card M : ℝ) • z
  have hz' : PaperLib.Matrix.vecL2NormSq z' ≤ Fintype.card M := by
    rw [PaperLib.Matrix.vecL2NormSq_smul, Real.sq_sqrt hn_pos.le]
    exact mul_le_of_le_one_right hn_pos.le hz
  rw [show {ω | Real.sqrt u < |z ⬝ᵥ X ω| /
        (Matrix.vecL2Norm (X ω) / Real.sqrt (Fintype.card M : ℝ))} =
      {ω | Real.sqrt u < |z' ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, z', smul_dotProduct, smul_eq_mul, abs_mul,
      abs_of_pos hsqrt_pos, div_div_eq_mul_div, mul_comm |z ⬝ᵥ X ω|]]
  exact measureReal_abs_dotProduct_div_norm_gt_gaussianReal hv hX hz' hu

/-- **Columnwise union bound for self-normalized Gaussian inner products**: for any design matrix
$Z \in \mathbb{R}^{M \times J}$ with normalized columns ($\|Z_j\|_2^2 \le |M|$ for all $j \in J$)
and $X \sim \mathcal{N}(0, v I_M)$ ($v > 0$, $u > 1$),
$$P\left(\exists j \in J,\, \frac{|(Z^\top X)_j|}{\|X\|_2} > \sqrt{u}\right)
\le \mathbf{1}_{u < |M|} \, |J| \, \sqrt{u} \exp\left(-\frac{u - 1}{2}\right).$$ -/
theorem measureReal_exists_abs_transpose_mulVec_div_norm_gt_gaussianReal
    {Ω M J : Type*} [MeasurableSpace Ω] [Fintype M] [Nonempty M] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → M → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P)
    (Z : Matrix M J ℝ) (hz : ∀ j : J, PaperLib.Matrix.vecL2NormSq (Zᵀ j) ≤ Fintype.card M)
    {u : ℝ} (hu : 1 < u) :
    P.real {ω | ∃ j : J, Real.sqrt u < |(Zᵀ *ᵥ X ω) j| / Matrix.vecL2Norm (X ω)} ≤
      if u < Fintype.card M
      then (Fintype.card J : ℝ) * (Real.sqrt u * Real.exp (-((u - 1) / 2))) else 0 := by
  rw [show {ω | ∃ j : J, Real.sqrt u < |(Zᵀ *ᵥ X ω) j| / Matrix.vecL2Norm (X ω)} =
      ⋃ j : J, {ω | Real.sqrt u < |(Zᵀ j) ⬝ᵥ X ω| / Matrix.vecL2Norm (X ω)} by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; rfl]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦
    measureReal_abs_dotProduct_div_norm_gt_gaussianReal hv hX (hz j) hu).trans_eq ?_)
  split_ifs <;> simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero]

/-- **High-probability Gaussian square-root Lasso $\ell_1$ control**: for i.i.d. centered Gaussian
noise $w \sim \mathcal{N}(0, v I_M)$ ($v > 0$), design $Z$ with $\|Z_j\|_2^2 \le |M|$,
$0 < a_0 < 1$, $1 < u$, and $\lambda = \sqrt{u / |M|} / a_0$, the good event $\mathcal{G}$ has
probability at least $1 - \mathbf{1}_{u < |M|} |J| \sqrt{u} \exp(-(u - 1)/2)$, and on
$\mathcal{G}$, whenever the signal-to-noise condition holds for $w(\omega)$, every minimizer
$\hat{\theta}$ obeys $\sqrt{a_0}\|w(\omega)\|_2 \le \|Z\theta + w(\omega) - Z\hat{\theta}\|_2$
and $\|\hat{\theta}\|_1 \le \frac{1 + \sqrt{a_0}}{1 - \sqrt{a_0}}\|\theta\|_1$. -/
theorem sqrtLasso_gaussian_l1_rate
    {Ω M J : Type*} [MeasurableSpace Ω] [Fintype M] [Nonempty M] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Matrix M J ℝ) (θ : J → ℝ)
    (w : Ω → M → ℝ) {v : ℝ} (hv : 0 < v)
    (hw : HasLaw w (Measure.pi fun _ : M ↦ gaussianReal 0 ⟨v, hv.le⟩) P)
    (hz : ∀ j : J, PaperLib.Matrix.vecL2NormSq (Zᵀ j) ≤ Fintype.card M)
    {a₀ u : ℝ} (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < 1) (hu : 1 < u) :
    let lam : ℝ := Real.sqrt (u / Fintype.card M) / a₀
    let G : Set Ω := {ω | ∀ j : J,
      |(Zᵀ *ᵥ w ω) j| ≤ a₀ * lam * Real.sqrt (Fintype.card M : ℝ) * Matrix.vecL2Norm (w ω)}
    0 < lam ∧ 1 - (if u < Fintype.card M
      then (Fintype.card J : ℝ) * (Real.sqrt u * Real.exp (-((u - 1) / 2))) else 0) ≤ P.real G ∧
      ∀ ω ∈ G,
        max (2 * a₀ / ((1 - Real.sqrt a₀) * (1 - a₀))) (2 / (1 - Real.sqrt a₀) ^ 2) *
            lam * PaperLib.Matrix.vecL1Norm θ ≤
          Matrix.vecL2Norm (w ω) / Real.sqrt (Fintype.card M : ℝ) →
        ∀ θHat : J → ℝ, Z.IsSqrtLassoMin (Z *ᵥ θ + w ω) lam θHat →
          Real.sqrt a₀ * Matrix.vecL2Norm (w ω) ≤
              Matrix.vecL2Norm (Z *ᵥ θ + w ω - Z *ᵥ θHat) ∧
            PaperLib.Matrix.vecL1Norm θHat ≤
              ((1 + Real.sqrt a₀) / (1 - Real.sqrt a₀)) * PaperLib.Matrix.vecL1Norm θ := by
  intro lam G
  have hn_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos := lt_trans zero_lt_one hu
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (div_pos hu_pos hn_pos)) ha₀_pos
  have hfac_eq : a₀ * lam * Real.sqrt (Fintype.card M : ℝ) = Real.sqrt u := by
    dsimp [lam]; rw [Real.sqrt_div hu_pos.le]
    field_simp [ha₀_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hG_compl : Gᶜ =
      {ω | ∃ j : J, Real.sqrt u < |(Zᵀ *ᵥ w ω) j| / Matrix.vecL2Norm (w ω)} := by
    ext ω; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, hfac_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (lt_div_iff₀ (Matrix.vecL2Norm_pos_of_ne fun h0 ↦ by
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply, abs_zero, Matrix.vecL2Norm_zero, mul_zero,
          lt_self_iff_false] at hj
        exact hj)).mpr hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, (lt_div_iff₀ (Matrix.vecL2Norm_pos_of_ne fun h0 ↦
        (not_lt.mpr (Real.sqrt_nonneg u)) (by
          rwa [h0, Matrix.vecL2Norm_zero, div_zero] at hj))).mp hj⟩⟩
  have hbad := measureReal_exists_abs_transpose_mulVec_div_norm_gt_gaussianReal hv hw Z hz hu
  have huniv : (1 : ℝ) ≤ P.real G + P.real Gᶜ :=
    probReal_univ.symm.trans_le (Set.union_compl_self G ▸ measureReal_union_le G Gᶜ)
  exact ⟨hlam_pos, by rw [← hG_compl] at hbad; linarith, fun ω hω hNoise θHat hMin ↦
    hMin.vecL1Norm_le_of_empirical_dual_bound hlam_pos ha₀_pos ha₀_lt hω hNoise⟩

end SelfNormalizedGaussianTail

end ProbabilityTheory
