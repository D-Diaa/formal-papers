/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# Tikhonov-Augmented Weighted Lasso and ISTA Convergence

Finite-dimensional convex analysis and Iterative Shrinkage-Thresholding Algorithm (ISTA) theory
for the Tikhonov-augmented weighted Lasso objective
$$
  F(z) = \frac{1}{2}\|y - A z\|_2^2 + \frac{\kappa}{2}\|W z - d\|_2^2 + \sum_i w_i |z_i|
$$
over arbitrary finite index types $m, p, n$:

1. **Objective, midpoint strong-convexity defect, uniqueness, and coercivity**:
   `Optimization.tikhonovWeightedLassoObj`, `Optimization.weightedLassoObj`,
   `Optimization.IsTikhonovWeightedLassoMin`, and `Optimization.IsWeightedLassoMin`; midpoint
   quadratic defect lower bound; uniqueness under `κ > 0` and injective `W.mulVec`; unconditional
   global minimizer existence under strictly positive $\ell_1$ weights (`∀ i, 0 < w i`) or
   strongly convex Tikhonov regularization (`0 < κ`, injective `W.mulVec`).
2. **Coordinatewise soft thresholding and top-$q$ active-set bound**: non-uniform coordinatewise
   soft thresholding `Optimization.vecSoftThreshold` built on `Real.softThreshold`, with deadzone,
   shrinkage, firm non-expansiveness, proximal optimality, and the energy-based active-set
   cardinality bound `Optimization.card_filter_softThreshold_ne_zero_le_of_sum_sq_le` using
   `Matrix.IsTopMagnitudeSupport`.
3. **ISTA operator, fixed-point optimality, and unconditional convergence**: smooth quadratic
   gradient `Optimization.tikhonovSmoothGrad`, ISTA step `Optimization.tikhonovIstaStep`, exact
   fixed-point optimality `Optimization.isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq`,
   Frobenius smoothness bound `Optimization.tikhonovSmoothLipBound`, unconditional iterate
   convergence `Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep` for
   `0 < t`, `0 < L`, `t * L < 2`, and domain-authentic `Fin 2` positive and negative witnesses.

## Main declarations

* `Optimization.tikhonovWeightedLassoObj`, `Optimization.weightedLassoObj`,
  `Optimization.tikhonovWeightedLassoObj_zero_kappa`,
  `Optimization.IsTikhonovWeightedLassoMin`, `Optimization.IsWeightedLassoMin`,
  `Optimization.tikhonovWeightedLassoObj_midpoint_le`,
  `Optimization.isTikhonovWeightedLassoMin_unique_of_injective`,
  `Optimization.exists_isTikhonovWeightedLassoMin`,
  `Optimization.exists_isTikhonovWeightedLassoMin_of_injective`,
  `Optimization.exists_isWeightedLassoMin`.
* `Optimization.vecSoftThreshold`, `Optimization.vecSoftThreshold_apply`,
  `Optimization.vecSoftThreshold_eq_zero_iff`, `Optimization.abs_vecSoftThreshold_sub_le`,
  `Optimization.vecL2NormSq_vecSoftThreshold_sub_add_le`,
  `Optimization.proximal_gap_vecSoftThreshold`,
  `Optimization.proximal_le_forall_iff_eq_vecSoftThreshold`,
  `Optimization.card_filter_softThreshold_ne_zero_le_of_sum_sq_le`.
* `Optimization.tikhonovSmoothGrad`, `Optimization.tikhonovIstaStep`,
  `Optimization.isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq`,
  `Optimization.tikhonovSmoothLipBound`,
  `Optimization.vecL2NormSq_add_mul_le_tikhonovSmoothLipBound`,
  `Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep`,
  `Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep_of_pos_weight`,
  `Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep_of_injective`.
* `Optimization.exists_isTikhonovWeightedLassoMin_and_not_fin2`,
  `Optimization.exists_isWeightedLassoMin_and_not_fin2`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Topology
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_eq_zero_iff vecL2NormSq_neg
  vecL2NormSq_nonneg vecL2NormSq_smul)

namespace Optimization

/-! ### Private Euclidean and matrix helpers -/

section PrivateHelpers

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma vecL2NormSq_add (u v : n → ℝ) :
    vecL2NormSq (u + v) =
      vecL2NormSq u + 2 * dotProduct u v + vecL2NormSq v := by
  simp only [vecL2NormSq_def, Pi.add_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2NormSq_sub (u v : n → ℝ) :
    vecL2NormSq (u - v) =
      vecL2NormSq u - 2 * dotProduct u v + vecL2NormSq v := by
  simp only [vecL2NormSq_def, Pi.sub_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2NormSq_sub_comm (u v : n → ℝ) :
    vecL2NormSq (u - v) = vecL2NormSq (v - u) := by
  simpa only [neg_sub] using (vecL2NormSq_neg (u - v)).symm

private lemma vecL2NormSq_midpoint (u v : n → ℝ) :
    (1 / 2 : ℝ) * (vecL2NormSq u + vecL2NormSq v) -
        vecL2NormSq ((1 / 2 : ℝ) • (u + v)) =
      (1 / 4 : ℝ) * vecL2NormSq (u - v) := by
  simp only [vecL2NormSq_def, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2NormSq_add_le_two_mul (u v : n → ℝ) :
    vecL2NormSq (u + v) ≤ 2 * vecL2NormSq u + 2 * vecL2NormSq v := by
  simp only [vecL2NormSq_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u i - v i)]

private lemma dotProduct_transpose_mulVec (M : Matrix m n ℝ) (v : m → ℝ) (u : n → ℝ) :
    dotProduct (Mᵀ *ᵥ v) u = dotProduct v (M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_vecL2NormSq : Continuous (vecL2NormSq : (n → ℝ) → ℝ) := by
  rw [show (vecL2NormSq : (n → ℝ) → ℝ) = fun u ↦ ∑ i : n, u i ^ 2 from
    funext vecL2NormSq_def]
  fun_prop

omit [Fintype m] in
private lemma continuous_mulVec (M : Matrix m n ℝ) : Continuous (fun z : n → ℝ ↦ M *ᵥ z) :=
  continuous_pi fun _ ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma norm_le_sqrt_vecL2NormSq (u : n → ℝ) :
    ‖u‖ ≤ Real.sqrt (vecL2NormSq u) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [vecL2NormSq_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)

private lemma vecL2NormSq_mulVec_sub_eq (M : Matrix m n ℝ) (b : m → ℝ) (z z' : n → ℝ) :
    vecL2NormSq (M *ᵥ z' - b) - vecL2NormSq (M *ᵥ z - b) =
      2 * dotProduct (Mᵀ *ᵥ (M *ᵥ z - b)) (z' - z) + vecL2NormSq (M *ᵥ (z' - z)) := by
  rw [show M *ᵥ z' - b = (M *ᵥ z - b) + M *ᵥ (z' - z) by rw [Matrix.mulVec_sub]; ext i; simp,
    vecL2NormSq_add, dotProduct_transpose_mulVec]
  linarith

private lemma vecL2NormSq_mulVec_le_frob (M : Matrix m n ℝ) (u : n → ℝ) :
    vecL2NormSq (M *ᵥ u) ≤ (∑ i : m, ∑ j : n, (M i j) ^ 2) * vecL2NormSq u := by
  rw [vecL2NormSq_def, vecL2NormSq_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ M i j) u

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hq : ∀ s : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s + c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by
      by_contra hne
      have h := hq (-(c + 1) / (2 * b))
      have : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [mul_ne_zero two_ne_zero hne]; ring
      linarith
    simp [hb]
  · have h := hq (-b / a)
    have : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [this] at h
    linarith [((div_nonneg_iff.mp h).resolve_right fun h' ↦ not_le_of_gt ha_pos h'.2).1]

private lemma tendsto_pi_of_vecL2NormSq_tendsto_zero {f : ℕ → n → ℝ} {a : n → ℝ}
    (hf : Tendsto (fun k ↦ vecL2NormSq (f k - a)) atTop (nhds 0)) :
    Tendsto f atTop (nhds a) := by
  rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop] at hf ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hf (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecL2NormSq_nonneg _)] at hlt
  have hcoord : (f k i - a i) ^ 2 ≤ vecL2NormSq (f k - a) := by
    rw [vecL2NormSq_def]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (f k j - a j)) (Finset.mem_univ i)
  have hsq : |f k i - a i| ^ 2 < ε ^ 2 := by rw [sq_abs]; exact lt_of_le_of_lt hcoord hlt
  rw [Real.dist_eq]; nlinarith [abs_nonneg (f k i - a i)]

end PrivateHelpers

/-! ### 1. Tikhonov-augmented weighted Lasso objective, uniqueness, and existence -/

section ObjectiveAndMinimizers

variable {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]

/-- Tikhonov-augmented weighted Lasso objective
$F(z) = \frac{1}{2}\|y - A z\|_2^2 + \frac{\kappa}{2}\|W z - d\|_2^2 + \sum_i w_i |z_i|$. -/
def tikhonovWeightedLassoObj (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ)
    (κ : ℝ) (w z : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) +
    (κ / 2) * vecL2NormSq (W *ᵥ z - d) + ∑ i, w i * |z i|

theorem tikhonovWeightedLassoObj_def (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (κ : ℝ) (w z : n → ℝ) :
    tikhonovWeightedLassoObj A y W d κ w z =
      (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) +
        (κ / 2) * vecL2NormSq (W *ᵥ z - d) + ∑ i, w i * |z i| := rfl

/-- Weighted Lasso objective $F_0(z) = \frac{1}{2}\|y - A z\|_2^2 + \sum_i w_i |z_i|$. -/
def weightedLassoObj (A : Matrix m n ℝ) (y : m → ℝ) (w z : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) + ∑ i, w i * |z i|

theorem weightedLassoObj_def (A : Matrix m n ℝ) (y : m → ℝ) (w z : n → ℝ) :
    weightedLassoObj A y w z =
      (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) + ∑ i, w i * |z i| := rfl

/-- Setting $\kappa = 0$ reduces `tikhonovWeightedLassoObj` to `weightedLassoObj`. -/
@[simp, grind =]
theorem tikhonovWeightedLassoObj_zero_kappa (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (w z : n → ℝ) :
    tikhonovWeightedLassoObj A y W d 0 w z = weightedLassoObj A y w z := by
  simp [tikhonovWeightedLassoObj_def, weightedLassoObj_def]

/-- Predicate asserting that `zHat` globally minimizes `tikhonovWeightedLassoObj A y W d κ w`. -/
def IsTikhonovWeightedLassoMin (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ)
    (κ : ℝ) (w zHat : n → ℝ) : Prop :=
  ∀ z : n → ℝ, tikhonovWeightedLassoObj A y W d κ w zHat ≤ tikhonovWeightedLassoObj A y W d κ w z

@[simp, grind =]
theorem isTikhonovWeightedLassoMin_iff {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ : ℝ} {w zHat : n → ℝ} :
    IsTikhonovWeightedLassoMin A y W d κ w zHat ↔
      ∀ z : n → ℝ,
        tikhonovWeightedLassoObj A y W d κ w zHat ≤ tikhonovWeightedLassoObj A y W d κ w z :=
  Iff.rfl

/-- Predicate asserting that `zHat` globally minimizes `weightedLassoObj A y w`. -/
def IsWeightedLassoMin (A : Matrix m n ℝ) (y : m → ℝ) (w zHat : n → ℝ) : Prop :=
  ∀ z : n → ℝ, weightedLassoObj A y w zHat ≤ weightedLassoObj A y w z

@[simp, grind =]
theorem isWeightedLassoMin_iff {A : Matrix m n ℝ} {y : m → ℝ} {w zHat : n → ℝ} :
    IsWeightedLassoMin A y w zHat ↔
      ∀ z : n → ℝ, weightedLassoObj A y w zHat ≤ weightedLassoObj A y w z := Iff.rfl

/-- When $\kappa = 0$, global minimization of `tikhonovWeightedLassoObj` reduces to
`IsWeightedLassoMin`. -/
@[grind =]
theorem isTikhonovWeightedLassoMin_zero_kappa_iff {A : Matrix m n ℝ} {y : m → ℝ}
    {W : Matrix p n ℝ} {d : p → ℝ} {w zHat : n → ℝ} :
    IsTikhonovWeightedLassoMin A y W d 0 w zHat ↔ IsWeightedLassoMin A y w zHat := by
  simp [isTikhonovWeightedLassoMin_iff, isWeightedLassoMin_iff]

/-- Nonnegativity of `tikhonovWeightedLassoObj` when $0 \le \kappa$ and $0 \le w_i$. -/
theorem tikhonovWeightedLassoObj_nonneg {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ : ℝ} {w : n → ℝ} (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (z : n → ℝ) :
    0 ≤ tikhonovWeightedLassoObj A y W d κ w z := by
  rw [tikhonovWeightedLassoObj_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg (by positivity) (vecL2NormSq_nonneg _))
      (mul_nonneg (by linarith) (vecL2NormSq_nonneg _)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _))

/-- Nonnegativity of `weightedLassoObj` when $0 \le w_i$ for all $i$. -/
theorem weightedLassoObj_nonneg {A : Matrix m n ℝ} {y : m → ℝ} {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (z : n → ℝ) : 0 ≤ weightedLassoObj A y w z := by
  rw [weightedLassoObj_def]
  exact add_nonneg (mul_nonneg (by positivity) (vecL2NormSq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _))

/-- Continuity of `tikhonovWeightedLassoObj` in $z \in \mathbb{R}^n$. -/
@[continuity, fun_prop]
theorem continuous_tikhonovWeightedLassoObj (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (κ : ℝ) (w : n → ℝ) : Continuous (tikhonovWeightedLassoObj A y W d κ w) := by
  rw [show tikhonovWeightedLassoObj A y W d κ w =
      fun z ↦ (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) +
        (κ / 2) * vecL2NormSq (W *ᵥ z - d) + ∑ i, w i * |z i| from
    funext (tikhonovWeightedLassoObj_def A y W d κ w)]
  have hA : Continuous (fun z : n → ℝ ↦ vecL2NormSq (y - A *ᵥ z)) :=
    continuous_vecL2NormSq.comp (continuous_const.sub (continuous_mulVec A))
  have hW : Continuous (fun z : n → ℝ ↦ vecL2NormSq (W *ᵥ z - d)) :=
    continuous_vecL2NormSq.comp ((continuous_mulVec W).sub continuous_const)
  have hl1 : Continuous (fun z : n → ℝ ↦ ∑ i, w i * |z i|) := by fun_prop
  exact ((continuous_const.mul hA).add (continuous_const.mul hW)).add hl1

/-- Continuity of `weightedLassoObj` in $z \in \mathbb{R}^n$. -/
@[continuity, fun_prop]
theorem continuous_weightedLassoObj (A : Matrix m n ℝ) (y : m → ℝ) (w : n → ℝ) :
    Continuous (weightedLassoObj A y w) := by
  have h := continuous_tikhonovWeightedLassoObj A y (0 : Matrix (Fin 0) n ℝ) 0 0 w
  rwa [show tikhonovWeightedLassoObj A y (0 : Matrix (Fin 0) n ℝ) 0 0 w = weightedLassoObj A y w
    from funext fun z ↦ tikhonovWeightedLassoObj_zero_kappa A y _ 0 w z] at h

private lemma affine_vecL2NormSq_midpoint {k : Type*} [Fintype k] (M : Matrix k n ℝ) (b : k → ℝ)
    (u v : n → ℝ) :
    (1 / 2 : ℝ) * (vecL2NormSq (M *ᵥ u - b) + vecL2NormSq (M *ᵥ v - b)) -
        vecL2NormSq (M *ᵥ ((1 / 2 : ℝ) • (u + v)) - b) =
      (1 / 4 : ℝ) * vecL2NormSq (M *ᵥ (u - v)) := by
  rw [show M *ᵥ ((1 / 2 : ℝ) • (u + v)) - b = (1 / 2 : ℝ) • ((M *ᵥ u - b) + (M *ᵥ v - b)) by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Matrix.mulVec_smul, Matrix.mulVec_add]; ring,
    vecL2NormSq_midpoint,
    show (M *ᵥ u - b) - (M *ᵥ v - b) = M *ᵥ (u - v) by
      ext i; simp only [Pi.sub_apply, Matrix.mulVec_sub]; ring]

/-- Midpoint quadratic defect bound for `tikhonovWeightedLassoObj`: for $0 \le w_i$ and
$u, v \in \mathbb{R}^n$,
$\frac{1}{8}\|A(u - v)\|_2^2 + \frac{\kappa}{8}\|W(u - v)\|_2^2 \le
\frac{1}{2}(F(u) + F(v)) - F(\frac{1}{2}(u + v))$. -/
theorem tikhonovWeightedLassoObj_midpoint_le {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ : ℝ} {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : n → ℝ) :
    (1 / 8 : ℝ) * vecL2NormSq (A *ᵥ (u - v)) +
        (κ / 8) * vecL2NormSq (W *ᵥ (u - v)) ≤
      (1 / 2 : ℝ) * (tikhonovWeightedLassoObj A y W d κ w u +
          tikhonovWeightedLassoObj A y W d κ w v) -
        tikhonovWeightedLassoObj A y W d κ w ((1 / 2 : ℝ) • (u + v)) := by
  have hA := affine_vecL2NormSq_midpoint A y u v
  simp only [vecL2NormSq_sub_comm (A *ᵥ _) y] at hA
  have hW_scaled : (κ / 2) * ((1 / 2 : ℝ) *
      (vecL2NormSq (W *ᵥ u - d) + vecL2NormSq (W *ᵥ v - d)) -
      vecL2NormSq (W *ᵥ ((1 / 2 : ℝ) • (u + v)) - d)) =
      (κ / 8) * vecL2NormSq (W *ᵥ (u - v)) := by
    rw [affine_vecL2NormSq_midpoint W d u v]; ring
  have hl1 : ∑ i, w i * |((1 / 2 : ℝ) • (u + v)) i| ≤
      (1 / 2 : ℝ) * ((∑ i, w i * |u i|) + ∑ i, w i * |v i|) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [hw i, abs_add_le (u i) (v i)]
  rw [tikhonovWeightedLassoObj_def, tikhonovWeightedLassoObj_def, tikhonovWeightedLassoObj_def]
  linarith

/-- Uniqueness of the global minimizer under strong Tikhonov convexity: if $0 < \kappa$,
$0 \le w_i$ for all $i$, and `W.mulVec` is injective, then any two minimizers coincide. -/
theorem isTikhonovWeightedLassoMin_unique_of_injective {A : Matrix m n ℝ} {y : m → ℝ}
    {W : Matrix p n ℝ} {d : p → ℝ} {κ : ℝ} {w z₁ z₂ : n → ℝ}
    (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i) (hW : Function.Injective W.mulVec)
    (hz₁ : IsTikhonovWeightedLassoMin A y W d κ w z₁)
    (hz₂ : IsTikhonovWeightedLassoMin A y W d κ w z₂) : z₁ = z₂ := by
  have hmid := tikhonovWeightedLassoObj_midpoint_le (A := A) (y := y) (W := W) (d := d) (κ := κ)
    hw z₁ z₂
  have hA_nn : 0 ≤ (1 / 8 : ℝ) * vecL2NormSq (A *ᵥ (z₁ - z₂)) :=
    mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
  have hW_le : (κ / 8) * vecL2NormSq (W *ᵥ (z₁ - z₂)) ≤ 0 := by
    linarith [hz₁ ((1 / 2 : ℝ) • (z₁ + z₂)), hz₂ ((1 / 2 : ℝ) • (z₁ + z₂))]
  have hW_zero : vecL2NormSq (W *ᵥ (z₁ - z₂)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hW_le (by linarith)) (vecL2NormSq_nonneg _)
  have hmul : W *ᵥ (z₁ - z₂) = 0 := vecL2NormSq_eq_zero_iff.mp hW_zero
  rw [Matrix.mulVec_sub, sub_eq_zero] at hmul
  exact hW hmul

private lemma exists_isTikhonovWeightedLassoMin_of_radius {A : Matrix m n ℝ} {y : m → ℝ}
    {W : Matrix p n ℝ} {d : p → ℝ} {κ R : ℝ} {w : n → ℝ} (hR : 0 ≤ R)
    (hbound : ∀ z : n → ℝ, R < ‖z‖ →
      tikhonovWeightedLassoObj A y W d κ w 0 ≤ tikhonovWeightedLassoObj A y W d κ w z) :
    ∃ zHat : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zHat := by
  obtain ⟨zHat, _, hzHat_min⟩ :=
    (isCompact_closedBall (0 : n → ℝ) R).exists_isMinOn (Metric.nonempty_closedBall.mpr hR)
      (continuous_tikhonovWeightedLassoObj A y W d κ w).continuousOn
  refine ⟨zHat, fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : n → ℝ) R
  · exact hzHat_min hz
  · exact (hzHat_min (Metric.mem_closedBall_self hR)).trans
      (hbound z (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz))

/-- Unconditional minimizer existence under strictly positive $\ell_1$ weights: whenever
$0 \le \kappa$ and $0 < w_i$ for all $i$, `tikhonovWeightedLassoObj` attains a global minimum. -/
theorem exists_isTikhonovWeightedLassoMin {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ : ℝ} {w : n → ℝ} (hκ : 0 ≤ κ) (hw : ∀ i, 0 < w i) :
    ∃ zHat : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zHat := by
  by_cases hn : IsEmpty n
  · exact ⟨0, fun z ↦ by rw [show z = 0 from funext fun i ↦ (hn.false i).elim]⟩
  · have hne : (Finset.univ : Finset n).Nonempty := by
      obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn; exact ⟨i₀, Finset.mem_univ i₀⟩
    let wMin : ℝ := Finset.univ.inf' hne w
    have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hw i
    let F0 : ℝ := tikhonovWeightedLassoObj A y W d κ w 0
    have hR_nn : 0 ≤ F0 / wMin :=
      div_nonneg (tikhonovWeightedLassoObj_nonneg hκ (fun i ↦ (hw i).le) 0) hwMin_pos.le
    refine exists_isTikhonovWeightedLassoMin_of_radius hR_nn fun z hgt ↦ ?_
    have ⟨i₀, hi₀⟩ : ∃ i : n, F0 / wMin < |z i| := by
      by_contra hall; push Not at hall
      have hle : ‖z‖ ≤ F0 / wMin := (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ by
        simpa only [Real.norm_eq_abs] using hall i
      linarith
    have hterm : wMin * |z i₀| ≤ ∑ i, w i * |z i| :=
      (mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i₀)) (abs_nonneg _)).trans
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).le (abs_nonneg _)) (Finset.mem_univ i₀))
    have : wMin * (F0 / wMin) = F0 := mul_div_cancel₀ F0 hwMin_pos.ne'
    have h1 : 0 ≤ (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) :=
      mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
    have h2 : 0 ≤ (κ / 2) * vecL2NormSq (W *ᵥ z - d) :=
      mul_nonneg (by linarith) (vecL2NormSq_nonneg _)
    change F0 ≤ _
    rw [tikhonovWeightedLassoObj_def]; nlinarith

/-- Unconditional minimizer existence under strongly convex Tikhonov regularization: whenever
$0 < \kappa$, $0 \le w_i$ for all $i$, and `W.mulVec` is injective, `tikhonovWeightedLassoObj`
attains a global minimum. -/
theorem exists_isTikhonovWeightedLassoMin_of_injective {A : Matrix m n ℝ} {y : m → ℝ}
    {W : Matrix p n ℝ} {d : p → ℝ} {κ : ℝ} {w : n → ℝ}
    (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i) (hW : Function.Injective W.mulVec) :
    ∃ zHat : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zHat := by
  classical
  by_cases hn : IsEmpty n
  · exact ⟨0, fun z ↦ by rw [show z = 0 from funext fun i ↦ (hn.false i).elim]⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
    have hsphere_ne : (Metric.sphere (0 : n → ℝ) 1).Nonempty :=
      ⟨Pi.single i₀ (1 : ℝ), by rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn hsphere_ne
      (continuous_vecL2NormSq.comp (continuous_mulVec W)).continuousOn
    let c : ℝ := vecL2NormSq (W *ᵥ u₀)
    have hc_pos : 0 < c := lt_of_le_of_ne (vecL2NormSq_nonneg _) fun h0 ↦ by
      have hu0 : u₀ = 0 :=
        hW (by rw [vecL2NormSq_eq_zero_iff.mp h0.symm, Matrix.mulVec_zero])
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu₀_mem; norm_num at hu₀_mem
    have hcoerc : ∀ u : n → ℝ, c * ‖u‖ ^ 2 ≤ vecL2NormSq (W *ᵥ u) := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · have hnp : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hcv : c ≤ vecL2NormSq (W *ᵥ (‖u‖⁻¹ • u)) := hu₀_min <| by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ hnp.ne']
        rw [show W *ᵥ (‖u‖⁻¹ • u) = ‖u‖⁻¹ • (W *ᵥ u) from Matrix.mulVec_smul W _ u,
          vecL2NormSq_smul] at hcv
        have hmul := mul_le_mul_of_nonneg_right hcv (sq_nonneg ‖u‖)
        have : (‖u‖⁻¹) ^ 2 * vecL2NormSq (W *ᵥ u) * ‖u‖ ^ 2 =
            vecL2NormSq (W *ᵥ u) := by field_simp [hnp.ne']
        linarith
    let F0 : ℝ := tikhonovWeightedLassoObj A y W d κ w 0
    have hF0_nn : 0 ≤ F0 := tikhonovWeightedLassoObj_nonneg hκ.le hw 0
    have hkc4_pos : 0 < κ * c / 4 := by positivity
    let M : ℝ := (F0 + (κ / 2) * vecL2NormSq d) / (κ * c / 4)
    have hM_nn : 0 ≤ M := div_nonneg (by nlinarith [vecL2NormSq_nonneg d]) hkc4_pos.le
    refine exists_isTikhonovWeightedLassoMin_of_radius (R := Real.sqrt M + 1)
      (by linarith [Real.sqrt_nonneg M]) fun z hgt ↦ ?_
    have hsq_gt : M < ‖z‖ ^ 2 := by
      have := pow_lt_pow_left₀ (by linarith : Real.sqrt M < ‖z‖) (Real.sqrt_nonneg M) two_ne_zero
      rwa [Real.sq_sqrt hM_nn] at this
    have htri : vecL2NormSq (W *ᵥ z) ≤
        2 * vecL2NormSq (W *ᵥ z - d) + 2 * vecL2NormSq d := by
      simpa only [sub_add_cancel] using vecL2NormSq_add_le_two_mul (W *ᵥ z - d) d
    have hWz : (1 / 2 : ℝ) * (c * ‖z‖ ^ 2) - vecL2NormSq d ≤
        vecL2NormSq (W *ᵥ z - d) := by linarith [hcoerc z]
    have h1 : 0 ≤ (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ z) :=
      mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
    have h3 : 0 ≤ ∑ i, w i * |z i| := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)
    have hmulM : κ * c / 4 * M = F0 + (κ / 2) * vecL2NormSq d :=
      mul_div_cancel₀ _ hkc4_pos.ne'
    have h2 : (κ * c / 4) * ‖z‖ ^ 2 - (κ / 2) * vecL2NormSq d ≤
        (κ / 2) * vecL2NormSq (W *ᵥ z - d) := by nlinarith
    change F0 ≤ _
    rw [tikhonovWeightedLassoObj_def]; nlinarith

/-- Unconditional minimizer existence for `weightedLassoObj` under strictly positive weights. -/
theorem exists_isWeightedLassoMin {A : Matrix m n ℝ} {y : m → ℝ} {w : n → ℝ}
    (hw : ∀ i, 0 < w i) : ∃ zHat : n → ℝ, IsWeightedLassoMin A y w zHat := by
  obtain ⟨zHat, hzHat⟩ := exists_isTikhonovWeightedLassoMin
    (A := A) (y := y) (W := (0 : Matrix (Fin 0) n ℝ)) (d := 0) (κ := 0) le_rfl hw
  exact ⟨zHat, isTikhonovWeightedLassoMin_zero_kappa_iff.mp hzHat⟩

end ObjectiveAndMinimizers

/-! ### 2. Coordinatewise soft thresholding and top-$q$ active-set bound -/

section VecSoftThreshold

/-- Coordinatewise soft thresholding `(vecSoftThreshold τ u) i = Real.softThreshold (τ i) (u i)`. -/
def vecSoftThreshold {n : Type*} (τ u : n → ℝ) : n → ℝ :=
  fun i ↦ Real.softThreshold (τ i) (u i)

theorem vecSoftThreshold_def {n : Type*} (τ u : n → ℝ) :
    vecSoftThreshold τ u = fun i ↦ Real.softThreshold (τ i) (u i) := rfl

@[simp, grind =]
theorem vecSoftThreshold_apply {n : Type*} (τ u : n → ℝ) (i : n) :
    vecSoftThreshold τ u i = Real.softThreshold (τ i) (u i) := rfl

@[simp, grind =]
theorem vecSoftThreshold_zero_left {n : Type*} (u : n → ℝ) :
    vecSoftThreshold 0 u = u := funext fun i ↦ Real.softThreshold_zero_left (u i)

@[simp, grind =]
theorem vecSoftThreshold_neg {n : Type*} (τ u : n → ℝ) :
    vecSoftThreshold τ (-u) = -vecSoftThreshold τ u :=
  funext fun i ↦ Real.softThreshold_neg (τ i) (u i)

/-- Coordinatewise soft-thresholding maps the zero vector to zero when all thresholds are
nonnegative. -/
theorem vecSoftThreshold_zero_right_of_nonneg {n : Type*} {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    vecSoftThreshold τ 0 = 0 := funext fun i ↦ Real.softThreshold_zero_right_of_nonneg (hτ i)

@[continuity, fun_prop]
theorem continuous_vecSoftThreshold {n : Type*} (τ : n → ℝ) : Continuous (vecSoftThreshold τ) :=
  continuous_pi fun i ↦ (Real.continuous_softThreshold (τ i)).comp (continuous_apply i)

/-- Deadzone characterization: for nonnegative `τ`,
`vecSoftThreshold τ u = 0 ↔ ∀ i, |u i| ≤ τ i`. -/
theorem vecSoftThreshold_eq_zero_iff {n : Type*} {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u : n → ℝ) :
    vecSoftThreshold τ u = 0 ↔ ∀ i, |u i| ≤ τ i :=
  funext_iff.trans <| forall_congr' fun i ↦ Real.softThreshold_eq_zero_iff (hτ i)

/-- Shrinkage perturbation bound: for nonnegative `τ`, `|vecSoftThreshold τ u i - u i| ≤ τ i`. -/
theorem abs_vecSoftThreshold_sub_le {n : Type*} {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u : n → ℝ)
    (i : n) : |vecSoftThreshold τ u i - u i| ≤ τ i :=
  Real.abs_softThreshold_sub_self_le (hτ i) (u i)

/-- Firm non-expansiveness of coordinatewise soft thresholding in squared Euclidean norm. -/
theorem vecL2NormSq_vecSoftThreshold_sub_add_le {n : Type*} [Fintype n]
    {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u v : n → ℝ) :
    vecL2NormSq (vecSoftThreshold τ u - vecSoftThreshold τ v) +
        vecL2NormSq ((u - vecSoftThreshold τ u) - (v - vecSoftThreshold τ v)) ≤
      vecL2NormSq (u - v) := by
  rw [vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Pi.sub_apply, vecSoftThreshold_apply] using
      Real.firmly_nonexpansive_softThreshold (hτ i) (u i) (v i)

/-- Non-expansiveness of `vecSoftThreshold` in squared Euclidean norm for nonnegative `τ`. -/
theorem vecL2NormSq_vecSoftThreshold_sub_le {n : Type*} [Fintype n]
    {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u v : n → ℝ) :
    vecL2NormSq (vecSoftThreshold τ u - vecSoftThreshold τ v) ≤
      vecL2NormSq (u - v) := by
  linarith [vecL2NormSq_vecSoftThreshold_sub_add_le hτ u v,
    vecL2NormSq_nonneg ((u - vecSoftThreshold τ u) - (v - vecSoftThreshold τ v))]

/-- Weighted proximal strong-convexity gap for `vecSoftThreshold`. -/
theorem proximal_gap_vecSoftThreshold {n : Type*} [Fintype n]
    {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u z : n → ℝ) :
    (1 / 2 : ℝ) * vecL2NormSq (u - vecSoftThreshold τ u) +
        (∑ i, τ i * |vecSoftThreshold τ u i|) +
        (1 / 2 : ℝ) * vecL2NormSq (z - vecSoftThreshold τ u) ≤
      (1 / 2 : ℝ) * vecL2NormSq (u - z) + ∑ i, τ i * |z i| := by
  simp only [vecL2NormSq_def, Pi.sub_apply, vecSoftThreshold_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Real.proximal_gap_softThreshold (hτ i) (u i) (z i)

/-- Unique proximal variational characterization of `vecSoftThreshold` for nonnegative `τ`. -/
theorem proximal_le_forall_iff_eq_vecSoftThreshold {n : Type*} [Fintype n]
    {τ : n → ℝ} (hτ : ∀ i, 0 ≤ τ i) (u zHat : n → ℝ) :
    (∀ z : n → ℝ,
        (1 / 2 : ℝ) * vecL2NormSq (u - zHat) + ∑ i, τ i * |zHat i| ≤
          (1 / 2 : ℝ) * vecL2NormSq (u - z) + ∑ i, τ i * |z i|) ↔
      zHat = vecSoftThreshold τ u := by
  refine ⟨fun hmin ↦ ?_, fun h z ↦ ?_⟩
  · have hsq_le : vecL2NormSq (zHat - vecSoftThreshold τ u) ≤ 0 := by
      linarith [hmin (vecSoftThreshold τ u), proximal_gap_vecSoftThreshold hτ u zHat]
    exact sub_eq_zero.mp <| vecL2NormSq_eq_zero_iff.mp <|
      le_antisymm hsq_le (vecL2NormSq_nonneg _)
  · subst h
    linarith [proximal_gap_vecSoftThreshold hτ u z,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (vecL2NormSq_nonneg (z - vecSoftThreshold τ u))]

/-- Top-$q$ active-set cardinality bound for soft thresholding: if $\Delta$ is a top-$q$
magnitude support of $u$, $\Delta \subseteq J$, and $\sum_{i \in J} u_i^2 \le (\tau \sqrt{q})^2$
with $q > 0$ and $\tau > 0$, then at most $q$ coordinates satisfy $S_\tau(u_i) \ne 0$. -/
theorem card_filter_softThreshold_ne_zero_le_of_sum_sq_le {n : Type*} [Fintype n]
    {q : ℕ} (hq : 0 < q) {τ : ℝ} (hτ : 0 < τ) (u : n → ℝ) {Δ J : Finset n}
    (hΔ : Matrix.IsTopMagnitudeSupport q u Δ) (hΔJ : Δ ⊆ J)
    (hsum : ∑ i ∈ J, (u i) ^ 2 ≤ (τ * Real.sqrt q) ^ 2) :
    (Finset.univ.filter fun i ↦ Real.softThreshold τ (u i) ≠ 0).card ≤ q := by
  classical
  set S : Finset n := Finset.univ.filter fun i ↦ Real.softThreshold τ (u i) ≠ 0
  by_contra hnot
  have hq_lt : q < S.card := Nat.lt_of_not_le hnot
  have hΔ_card : Δ.card = q := by
    rw [(Matrix.isTopMagnitudeSupport_iff.mp hΔ).1,
      min_eq_left (Nat.le_of_lt (lt_of_lt_of_le hq_lt (Finset.card_le_univ S)))]
  obtain ⟨i₀, hi₀S, hi₀_notΔ⟩ := Finset.not_subset.mp fun hsub ↦
    not_lt_of_ge ((Finset.card_le_card hsub).trans_eq hΔ_card) hq_lt
  have hτ_lt_i₀ : τ < |u i₀| := by
    by_contra hle
    exact (Finset.mem_filter.mp hi₀S).2 ((Real.softThreshold_eq_zero_iff hτ.le).mpr (not_lt.mp hle))
  have hstrict : ∑ _i ∈ Δ, τ ^ 2 < ∑ i ∈ Δ, (u i) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hΔ_card ▸ hq)) fun i hiΔ ↦ ?_
    have hlt := lt_of_lt_of_le hτ_lt_i₀
      ((Matrix.isTopMagnitudeSupport_iff.mp hΔ).2 i hiΔ i₀ hi₀_notΔ)
    rw [← sq_abs (u i)]; exact pow_lt_pow_left₀ hlt hτ.le two_ne_zero
  have hlhs : ∑ _i ∈ Δ, τ ^ 2 = (q : ℝ) * τ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hΔ_card]
  have hrhs_le : ∑ i ∈ Δ, (u i) ^ 2 ≤ ∑ i ∈ J, (u i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hΔJ fun i _ _ ↦ sq_nonneg (u i)
  have hrhs_eq : (τ * Real.sqrt q) ^ 2 = (q : ℝ) * τ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
  linarith

end VecSoftThreshold

/-! ### 3. ISTA operator, fixed-point optimality, and unconditional convergence -/

section IstaConvergence

variable {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]

/-- Gradient of the smooth quadratic part $A^\top(A z - y) + \kappa W^\top(W z - d)$. -/
def tikhonovSmoothGrad (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ)
    (κ : ℝ) (z : n → ℝ) : n → ℝ :=
  Aᵀ *ᵥ (A *ᵥ z - y) + κ • (Wᵀ *ᵥ (W *ᵥ z - d))

theorem tikhonovSmoothGrad_def (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ)
    (κ : ℝ) (z : n → ℝ) :
    tikhonovSmoothGrad A y W d κ z = Aᵀ *ᵥ (A *ᵥ z - y) + κ • (Wᵀ *ᵥ (W *ᵥ z - d)) := rfl

@[simp, grind =]
theorem tikhonovSmoothGrad_zero_kappa (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (z : n → ℝ) :
    tikhonovSmoothGrad A y W d 0 z = Aᵀ *ᵥ (A *ᵥ z - y) := by simp [tikhonovSmoothGrad_def]

@[continuity, fun_prop]
theorem continuous_tikhonovSmoothGrad (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (κ : ℝ) : Continuous (tikhonovSmoothGrad A y W d κ) := by
  rw [show tikhonovSmoothGrad A y W d κ =
      fun z ↦ Aᵀ *ᵥ (A *ᵥ z - y) + κ • (Wᵀ *ᵥ (W *ᵥ z - d)) from
    funext (tikhonovSmoothGrad_def A y W d κ)]
  have h1 : Continuous (fun z : n → ℝ ↦ Aᵀ *ᵥ (A *ᵥ z - y)) :=
    (continuous_mulVec Aᵀ).comp ((continuous_mulVec A).sub continuous_const)
  have h2 : Continuous (fun z : n → ℝ ↦ κ • (Wᵀ *ᵥ (W *ᵥ z - d))) :=
    ((continuous_mulVec Wᵀ).comp ((continuous_mulVec W).sub continuous_const)).const_smul κ
  exact h1.add h2

/-- Forward-backward ISTA step $T_t(z) = S_{t w}(z - t \nabla f(z))$. -/
def tikhonovIstaStep (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ) (κ : ℝ)
    (w : n → ℝ) (t : ℝ) (z : n → ℝ) : n → ℝ :=
  vecSoftThreshold (t • w) (z - t • tikhonovSmoothGrad A y W d κ z)

theorem tikhonovIstaStep_def (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ) (d : p → ℝ)
    (κ : ℝ) (w : n → ℝ) (t : ℝ) (z : n → ℝ) :
    tikhonovIstaStep A y W d κ w t z =
      vecSoftThreshold (t • w) (z - t • tikhonovSmoothGrad A y W d κ z) := rfl

@[continuity, fun_prop]
theorem continuous_tikhonovIstaStep (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (κ : ℝ) (w : n → ℝ) (t : ℝ) : Continuous (tikhonovIstaStep A y W d κ w t) := by
  rw [show tikhonovIstaStep A y W d κ w t =
      fun z ↦ vecSoftThreshold (t • w) (z - t • tikhonovSmoothGrad A y W d κ z) from
    funext (tikhonovIstaStep_def A y W d κ w t)]
  exact (continuous_vecSoftThreshold (t • w)).comp
    (continuous_id.sub ((continuous_tikhonovSmoothGrad A y W d κ).const_smul t))

private lemma tikhonovWeightedLassoObj_sub_eq (A : Matrix m n ℝ) (y : m → ℝ) (W : Matrix p n ℝ)
    (d : p → ℝ) (κ : ℝ) (w z z' : n → ℝ) :
    tikhonovWeightedLassoObj A y W d κ w z' - tikhonovWeightedLassoObj A y W d κ w z =
      dotProduct (tikhonovSmoothGrad A y W d κ z) (z' - z) +
        (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ (z' - z)) +
        (κ / 2) * vecL2NormSq (W *ᵥ (z' - z)) +
        ((∑ i, w i * |z' i|) - ∑ i, w i * |z i|) := by
  have hA := vecL2NormSq_mulVec_sub_eq A y z z'
  rw [vecL2NormSq_sub_comm (A *ᵥ z') y, vecL2NormSq_sub_comm (A *ᵥ z) y] at hA
  have hW_scaled :
      (κ / 2) * (vecL2NormSq (W *ᵥ z' - d) - vecL2NormSq (W *ᵥ z - d)) =
        κ * dotProduct (Wᵀ *ᵥ (W *ᵥ z - d)) (z' - z) +
          (κ / 2) * vecL2NormSq (W *ᵥ (z' - z)) := by
    rw [vecL2NormSq_mulVec_sub_eq W d z z']; ring
  have hdot : dotProduct (tikhonovSmoothGrad A y W d κ z) (z' - z) =
      dotProduct (Aᵀ *ᵥ (A *ᵥ z - y)) (z' - z) +
        κ * dotProduct (Wᵀ *ᵥ (W *ᵥ z - d)) (z' - z) := by
    rw [tikhonovSmoothGrad_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [tikhonovWeightedLassoObj_def, tikhonovWeightedLassoObj_def]; linarith

/-- Exact fixed-point optimality equivalence for ISTA: for $0 \le \kappa$, nonnegative weights $w$,
and $t > 0$, `zHat` minimizes `tikhonovWeightedLassoObj` iff it fixes `tikhonovIstaStep`. -/
theorem isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq {A : Matrix m n ℝ} {y : m → ℝ}
    {W : Matrix p n ℝ} {d : p → ℝ} {κ : ℝ} {w zHat : n → ℝ} {t : ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) :
    IsTikhonovWeightedLassoMin A y W d κ w zHat ↔
      tikhonovIstaStep A y W d κ w t zHat = zHat := by
  let g : n → ℝ := tikhonovSmoothGrad A y W d κ zHat
  let u : n → ℝ := zHat - t • g
  have htw : ∀ i, 0 ≤ (t • w) i := fun i ↦ mul_nonneg ht.le (hw i)
  have hquad_u : ∀ z : n → ℝ,
      (1 / 2 : ℝ) * vecL2NormSq (u - z) - (1 / 2 : ℝ) * vecL2NormSq (u - zHat) =
        t * dotProduct g (z - zHat) + (1 / 2 : ℝ) * vecL2NormSq (z - zHat) := fun z ↦ by
    rw [show u - zHat = -(t • g) by ext i; simp [u],
      show u - z = -(t • g) - (z - zHat) by ext i; simp [u]; ring,
      vecL2NormSq_sub, neg_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have hsum_tw : ∀ z : n → ℝ, ∑ i, (t • w) i * |z i| = t * ∑ i, w i * |z i| := fun z ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro hmin
    have hdir : ∀ z : n → ℝ,
        0 ≤ dotProduct g (z - zHat) + ((∑ i, w i * |z i|) - ∑ i, w i * |zHat i|) := fun z ↦ by
      set D : ℝ := dotProduct g (z - zHat) + ((∑ i, w i * |z i|) - ∑ i, w i * |zHat i|)
      set Q : ℝ := (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ (z - zHat)) +
        (κ / 2) * vecL2NormSq (W *ᵥ (z - zHat))
      have hQ_nn : 0 ≤ Q := add_nonneg (mul_nonneg (by positivity) (vecL2NormSq_nonneg _))
        (mul_nonneg (by linarith) (vecL2NormSq_nonneg _))
      have hray : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ D + s * Q := fun s hs_pos hs_le ↦ by
        let zs : n → ℝ := zHat + s • (z - zHat)
        have hexp := tikhonovWeightedLassoObj_sub_eq A y W d κ w zHat zs
        rw [show zs - zHat = s • (z - zHat) by ext i; simp [zs], dotProduct_smul, smul_eq_mul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, vecL2NormSq_smul,
          vecL2NormSq_smul] at hexp
        have hl1_conv : (∑ i, w i * |zs i|) - (∑ i, w i * |zHat i|) ≤
            s * ((∑ i, w i * |z i|) - ∑ i, w i * |zHat i|) := by
          have hsum_le : ∑ i, w i * |zs i| ≤
              (1 - s) * (∑ i, w i * |zHat i|) + s * ∑ i, w i * |z i| := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpt : |zs i| ≤ (1 - s) * |zHat i| + s * |z i| := by
              rw [show zs i = (1 - s) * zHat i + s * z i by
                simp only [zs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
              calc |(1 - s) * zHat i + s * z i|
                  ≤ |(1 - s) * zHat i| + |s * z i| := abs_add_le _ _
                _ = (1 - s) * |zHat i| + s * |z i| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs_pos.le]
            nlinarith [mul_le_mul_of_nonneg_left hpt (hw i)]
          linarith
        have : s * (D + s * Q) = s * dotProduct g (z - zHat) +
            (1 / 2 : ℝ) * (s ^ 2 * vecL2NormSq (A *ᵥ (z - zHat))) +
            (κ / 2) * (s ^ 2 * vecL2NormSq (W *ᵥ (z - zHat))) +
            s * ((∑ i, w i * |z i|) - ∑ i, w i * |zHat i|) := by dsimp only [D, Q]; ring
        exact nonneg_of_mul_nonneg_right (by linarith [sub_nonneg.mpr (hmin zs)]) hs_pos
      by_contra hD_neg; push Not at hD_neg
      let s₀ : ℝ := min 1 ((-D) / (2 * (Q + 1)))
      have hmulQ : s₀ * Q ≤ (-D) / 2 := calc
        s₀ * Q ≤ ((-D) / (2 * (Q + 1))) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_nn
        _ ≤ ((-D) / (2 * (Q + 1))) * (Q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        _ = (-D) / 2 := by field_simp [show Q + 1 ≠ 0 by linarith]
      linarith [hray s₀ (lt_min zero_lt_one (div_pos (by linarith) (by linarith)))
        (min_le_left _ _)]
    symm; rw [tikhonovIstaStep_def]
    refine (proximal_le_forall_iff_eq_vecSoftThreshold htw u zHat).mp fun z ↦ ?_
    rw [hsum_tw zHat, hsum_tw z]
    nlinarith [hquad_u z, hdir z, vecL2NormSq_nonneg (z - zHat)]
  · intro hfix z
    have hgap := proximal_gap_vecSoftThreshold htw u z
    rw [show vecSoftThreshold (t • w) u = zHat from hfix, hsum_tw zHat, hsum_tw z] at hgap
    have hdir : 0 ≤ dotProduct g (z - zHat) + ((∑ i, w i * |z i|) - ∑ i, w i * |zHat i|) :=
      nonneg_of_mul_nonneg_right (by linarith [hquad_u z]) ht
    have hA_nn : 0 ≤ (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ (z - zHat)) :=
      mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
    have hW_nn : 0 ≤ (κ / 2) * vecL2NormSq (W *ᵥ (z - zHat)) :=
      mul_nonneg (by linarith) (vecL2NormSq_nonneg _)
    linarith [tikhonovWeightedLassoObj_sub_eq A y W d κ w zHat z]

/-- Frobenius smoothness bound $\|A\|_F^2 + \kappa \|W\|_F^2$ for the smooth quadratic part. -/
def tikhonovSmoothLipBound (A : Matrix m n ℝ) (W : Matrix p n ℝ) (κ : ℝ) : ℝ :=
  (∑ i, ∑ j, (A i j) ^ 2) + κ * (∑ i, ∑ j, (W i j) ^ 2)

theorem tikhonovSmoothLipBound_def (A : Matrix m n ℝ) (W : Matrix p n ℝ) (κ : ℝ) :
    tikhonovSmoothLipBound A W κ =
      (∑ i, ∑ j, (A i j) ^ 2) + κ * (∑ i, ∑ j, (W i j) ^ 2) := rfl

@[simp, grind =]
theorem tikhonovSmoothLipBound_zero_kappa (A : Matrix m n ℝ) (W : Matrix p n ℝ) :
    tikhonovSmoothLipBound A W 0 = ∑ i, ∑ j, (A i j) ^ 2 := by simp [tikhonovSmoothLipBound_def]

/-- Nonnegativity of the Frobenius Lipschitz bound `tikhonovSmoothLipBound` for $\kappa \ge 0$. -/
theorem tikhonovSmoothLipBound_nonneg {A : Matrix m n ℝ} {W : Matrix p n ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) : 0 ≤ tikhonovSmoothLipBound A W κ := by
  rw [tikhonovSmoothLipBound_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hκ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Quadratic upper bound controlled by `tikhonovSmoothLipBound`. -/
theorem vecL2NormSq_add_mul_le_tikhonovSmoothLipBound {A : Matrix m n ℝ} {W : Matrix p n ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (u : n → ℝ) :
    vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤
      tikhonovSmoothLipBound A W κ * vecL2NormSq u := by
  rw [tikhonovSmoothLipBound_def, add_mul, mul_assoc]
  exact add_le_add (vecL2NormSq_mulVec_le_frob A u)
    (mul_le_mul_of_nonneg_left (vecL2NormSq_mulVec_le_frob W u) hκ)

private lemma tikhonovSmoothGrad_cocoercive {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (x z : n → ℝ) :
    vecL2NormSq (tikhonovSmoothGrad A y W d κ x - tikhonovSmoothGrad A y W d κ z) ≤
      L * dotProduct (tikhonovSmoothGrad A y W d κ x - tikhonovSmoothGrad A y W d κ z) (x - z) := by
  set u := x - z; set g := tikhonovSmoothGrad A y W d κ x - tikhonovSmoothGrad A y W d κ z
  have hB : ∀ v : n → ℝ,
      dotProduct g v = dotProduct (A *ᵥ u) (A *ᵥ v) + κ * dotProduct (W *ᵥ u) (W *ᵥ v) := fun v ↦ by
    rw [show g = Aᵀ *ᵥ (A *ᵥ u) + κ • (Wᵀ *ᵥ (W *ᵥ u)) by
        ext i; simp only [g, u, tikhonovSmoothGrad_def, Matrix.mulVec_sub, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  have hgu : dotProduct g u = vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) := by
    rw [hB u, vecL2NormSq_def, vecL2NormSq_def]; simp only [dotProduct, sq]
  have hgg : dotProduct g g = vecL2NormSq g := by
    rw [vecL2NormSq_def]; simp only [dotProduct, sq]
  have hnn_u : 0 ≤ vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) :=
    add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hκ (vecL2NormSq_nonneg _))
  have hquad : ∀ s : ℝ,
      0 ≤ (vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u)) * s ^ 2 +
        2 * vecL2NormSq g * s +
        (vecL2NormSq (A *ᵥ g) + κ * vecL2NormSq (W *ᵥ g)) := fun s ↦ by
    have hnn : 0 ≤ vecL2NormSq (A *ᵥ (s • u + g)) +
        κ * vecL2NormSq (W *ᵥ (s • u + g)) :=
      add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hκ (vecL2NormSq_nonneg _))
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      vecL2NormSq_add, vecL2NormSq_add, vecL2NormSq_smul, vecL2NormSq_smul,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hnn
    have hbg := hB g; rw [hgg] at hbg
    have : (vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u)) * s ^ 2 +
          2 * vecL2NormSq g * s +
          (vecL2NormSq (A *ᵥ g) + κ * vecL2NormSq (W *ᵥ g)) =
        s ^ 2 * vecL2NormSq (A *ᵥ u) + 2 * (s * dotProduct (A *ᵥ u) (A *ᵥ g)) +
          vecL2NormSq (A *ᵥ g) +
          κ * (s ^ 2 * vecL2NormSq (W *ᵥ u) + 2 * (s * dotProduct (W *ᵥ u) (W *ᵥ g)) +
            vecL2NormSq (W *ᵥ g)) := by rw [hbg]; ring
    linarith
  have hcs' : (vecL2NormSq g) ^ 2 ≤ dotProduct g u * (L * vecL2NormSq g) := by
    rw [hgu]
    exact (sq_le_mul_of_quad_nonneg hnn_u hquad).trans (mul_le_mul_of_nonneg_left (hLip g) hnn_u)
  rcases eq_or_lt_of_le (vecL2NormSq_nonneg g) with h0 | hpos
  · rw [← h0, hgu]; exact mul_nonneg hL hnn_u
  · nlinarith

private lemma tikhonovIstaStep_fejer_step {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ t L : ℝ} {w : n → ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hL : 0 < L)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (x z : n → ℝ) :
    vecL2NormSq (tikhonovIstaStep A y W d κ w t x - tikhonovIstaStep A y W d κ w t z) +
        vecL2NormSq
          (((x - t • tikhonovSmoothGrad A y W d κ x) - tikhonovIstaStep A y W d κ w t x) -
            ((z - t • tikhonovSmoothGrad A y W d κ z) - tikhonovIstaStep A y W d κ w t z)) +
        (t * (2 - t * L) / L) *
          vecL2NormSq (tikhonovSmoothGrad A y W d κ x - tikhonovSmoothGrad A y W d κ z) ≤
      vecL2NormSq (x - z) := by
  set gx := tikhonovSmoothGrad A y W d κ x; set gz := tikhonovSmoothGrad A y W d κ z
  set ux := x - t • gx; set uz := z - t • gz
  have htw : ∀ i, 0 ≤ (t • w) i := fun i ↦ mul_nonneg ht.le (hw i)
  have hfirm := vecL2NormSq_vecSoftThreshold_sub_add_le htw ux uz
  have hfwd : vecL2NormSq (ux - uz) = vecL2NormSq (x - z) -
      2 * t * dotProduct (gx - gz) (x - z) + t ^ 2 * vecL2NormSq (gx - gz) := by
    rw [show ux - uz = (x - z) - t • (gx - gz) by
      ext i; simp only [ux, uz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      vecL2NormSq_sub, vecL2NormSq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring
  have hco_div : (1 / L) * vecL2NormSq (gx - gz) ≤ dotProduct (gx - gz) (x - z) := by
    have h1 := mul_le_mul_of_nonneg_left
      (tikhonovSmoothGrad_cocoercive (y := y) (d := d) hκ hL.le hLip x z) (inv_nonneg.mpr hL.le)
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h1; simpa only [one_div] using h1
  have hcoeff : 2 * t * ((1 / L) * vecL2NormSq (gx - gz)) -
      t ^ 2 * vecL2NormSq (gx - gz) =
      (t * (2 - t * L) / L) * vecL2NormSq (gx - gz) := by field_simp [hL.ne']
  rw [tikhonovIstaStep_def, tikhonovIstaStep_def]; nlinarith

private lemma tikhonovIstaStep_fejer_anti {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ t L : ℝ} {w zOpt : n → ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (hzOpt : IsTikhonovWeightedLassoMin A y W d κ w zOpt) (z₀ : n → ℝ) :
    Antitone (fun l ↦ vecL2NormSq ((tikhonovIstaStep A y W d κ w t)^[l] z₀ - zOpt)) := by
  let T := tikhonovIstaStep A y W d κ w t
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hfix : T zOpt = zOpt :=
    (isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq hκ hw ht).mp hzOpt
  have hstep := tikhonovIstaStep_fejer_step (A := A) (y := y) (W := W) (d := d)
    hκ hw ht hL hLip (T^[l] z₀) zOpt
  change vecL2NormSq (T (T^[l] z₀) - T zOpt) +
      vecL2NormSq
        (((T^[l] z₀ - t • tikhonovSmoothGrad A y W d κ (T^[l] z₀)) - T (T^[l] z₀)) -
          ((zOpt - t • tikhonovSmoothGrad A y W d κ zOpt) - T zOpt)) +
      (t * (2 - t * L) / L) * _ ≤ _ at hstep
  rw [← Function.iterate_succ_apply' T l z₀, hfix] at hstep
  have hδ_nn : 0 ≤ t * (2 - t * L) / L := div_nonneg (mul_nonneg ht.le (by linarith)) hL.le
  change vecL2NormSq (T^[l + 1] z₀ - zOpt) ≤ vecL2NormSq (T^[l] z₀ - zOpt)
  linarith [vecL2NormSq_nonneg
      (((T^[l] z₀ - t • tikhonovSmoothGrad A y W d κ (T^[l] z₀)) - T^[l + 1] z₀) -
        ((zOpt - t • tikhonovSmoothGrad A y W d κ zOpt) - zOpt)),
    mul_nonneg hδ_nn (vecL2NormSq_nonneg
      (tikhonovSmoothGrad A y W d κ (T^[l] z₀) - tikhonovSmoothGrad A y W d κ zOpt))]

private lemma tikhonovIstaStep_tendsto_diff_zero {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ}
    {d : p → ℝ} {κ t L : ℝ} {w zMin : n → ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (hzMin : IsTikhonovWeightedLassoMin A y W d κ w zMin) (z₀ : n → ℝ) :
    Tendsto (fun l ↦ vecL2NormSq
        ((tikhonovIstaStep A y W d κ w t)^[l] z₀ - (tikhonovIstaStep A y W d κ w t)^[l + 1] z₀))
      atTop (nhds 0) := by
  let T := tikhonovIstaStep A y W d κ w t; let seq : ℕ → n → ℝ := fun l ↦ T^[l] z₀
  have hfix : T zMin = zMin :=
    (isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq hκ hw ht).mp hzMin
  have hδ_pos : 0 < t * (2 - t * L) / L := div_pos (mul_pos ht (by linarith)) hL
  let C : ℝ := max 2 (2 * t * L / (2 - t * L))
  have h2t2 : 2 * t ^ 2 ≤ C * (t * (2 - t * L) / L) := by
    have : 2 * t * L / (2 - t * L) * (t * (2 - t * L) / L) = 2 * t ^ 2 := by
      field_simp [show 2 - t * L ≠ 0 by linarith, hL.ne']
    linarith [mul_le_mul_of_nonneg_right (le_max_right 2 (2 * t * L / (2 - t * L))) hδ_pos.le]
  have hstep_diff : ∀ l : ℕ, vecL2NormSq (seq l - seq (l + 1)) ≤
      C * (vecL2NormSq (seq l - zMin) - vecL2NormSq (seq (l + 1) - zMin)) := by
    intro l
    let rl := ((seq l - t • tikhonovSmoothGrad A y W d κ (seq l)) - seq (l + 1)) -
      ((zMin - t • tikhonovSmoothGrad A y W d κ zMin) - zMin)
    let sl := tikhonovSmoothGrad A y W d κ (seq l) - tikhonovSmoothGrad A y W d κ zMin
    have hstep := tikhonovIstaStep_fejer_step (A := A) (y := y) (W := W) (d := d)
      hκ hw ht hL hLip (seq l) zMin
    change vecL2NormSq (T (seq l) - T zMin) + vecL2NormSq
        (((seq l - t • tikhonovSmoothGrad A y W d κ (seq l)) - T (seq l)) -
          ((zMin - t • tikhonovSmoothGrad A y W d κ zMin) - T zMin)) +
        (t * (2 - t * L) / L) * vecL2NormSq sl ≤
      vecL2NormSq (seq l - zMin) at hstep
    rw [← Function.iterate_succ_apply' T l z₀, hfix] at hstep
    have hbound : vecL2NormSq rl + (t * (2 - t * L) / L) * vecL2NormSq sl ≤
        vecL2NormSq (seq l - zMin) - vecL2NormSq (seq (l + 1) - zMin) := by linarith
    calc vecL2NormSq (seq l - seq (l + 1))
        = vecL2NormSq (rl + t • sl) := by
          congr 1; ext i; simp only [rl, sl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ ≤ 2 * vecL2NormSq rl + 2 * vecL2NormSq (t • sl) :=
          vecL2NormSq_add_le_two_mul rl (t • sl)
      _ = 2 * vecL2NormSq rl + (2 * t ^ 2) * vecL2NormSq sl := by
          rw [vecL2NormSq_smul]; ring
      _ ≤ C * vecL2NormSq rl + (C * (t * (2 - t * L) / L)) * vecL2NormSq sl :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecL2NormSq_nonneg _))
            (mul_le_mul_of_nonneg_right h2t2 (vecL2NormSq_nonneg _))
      _ = C * (vecL2NormSq rl + (t * (2 - t * L) / L) * vecL2NormSq sl) := by ring
      _ ≤ C * (vecL2NormSq (seq l - zMin) - vecL2NormSq (seq (l + 1) - zMin)) :=
          mul_le_mul_of_nonneg_left hbound (by linarith [le_max_left 2 (2 * t * L / (2 - t * L))])
  refine (summable_of_sum_range_le (c := C * vecL2NormSq (z₀ - zMin))
    (fun _ ↦ vecL2NormSq_nonneg _) (fun N ↦ ?_)).tendsto_atTop_zero
  have htele : ∑ l ∈ Finset.range N,
      (vecL2NormSq (seq l - zMin) - vecL2NormSq (seq (l + 1) - zMin)) =
      vecL2NormSq (z₀ - zMin) - vecL2NormSq (seq N - zMin) := by
    induction N with
    | zero => simp [seq]
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ l ∈ Finset.range N, vecL2NormSq (seq l - seq (l + 1))
      ≤ ∑ l ∈ Finset.range N,
          C * (vecL2NormSq (seq l - zMin) - vecL2NormSq (seq (l + 1) - zMin)) :=
        Finset.sum_le_sum fun l _ ↦ hstep_diff l
    _ = C * (vecL2NormSq (z₀ - zMin) - vecL2NormSq (seq N - zMin)) := by
        rw [← Finset.mul_sum, htele]
    _ ≤ C * vecL2NormSq (z₀ - zMin) := by
        nlinarith [le_max_left 2 (2 * t * L / (2 - t * L)),
          vecL2NormSq_nonneg (seq N - zMin)]

/-- Unconditional convergence of ISTA iterates for the Tikhonov-augmented weighted Lasso:
whenever $0 \le \kappa$, $0 \le w_i$ for all $i$, $0 < t$, $0 < L$, $t L < 2$, `hLip` holds, and
a global minimizer exists, the ISTA sequence from any `z₀` converges to a global minimizer. -/
theorem exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep
    {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ} {d : p → ℝ} {κ t L : ℝ} {w : n → ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (hmin : ∃ zMin : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zMin) (z₀ : n → ℝ) :
    ∃ zStar : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zStar ∧
      Tendsto (fun l ↦ (tikhonovIstaStep A y W d κ w t)^[l] z₀) atTop (nhds zStar) := by
  let T := tikhonovIstaStep A y W d κ w t; let seq : ℕ → n → ℝ := fun l ↦ T^[l] z₀
  obtain ⟨zMin, hzMin⟩ := hmin
  have hanti_min := tikhonovIstaStep_fejer_anti hκ hw ht hL htL hLip hzMin z₀
  have hdiff_zero := tikhonovIstaStep_tendsto_diff_zero hκ hw ht hL htL hLip hzMin z₀
  let R : ℝ := Real.sqrt (vecL2NormSq (z₀ - zMin))
  have hseq_ball : ∀ l : ℕ, seq l ∈ Metric.closedBall zMin R := fun l ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_vecL2NormSq _).trans (Real.sqrt_le_sqrt (hanti_min (Nat.zero_le l)))
  obtain ⟨zStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall zMin R).tendsto_subseq hseq_ball
  have hsub_diff : Tendsto (fun k ↦ seq (φ k + 1) - seq (φ k)) atTop (nhds 0) :=
    tendsto_pi_of_vecL2NormSq_tendsto_zero <| by
      simpa only [Function.comp_def, sub_zero, vecL2NormSq_sub_comm (seq (φ _ + 1))] using
        hdiff_zero.comp hφ_mono.tendsto_atTop
  have hsucc_tendsto : Tendsto (fun k ↦ seq (φ k + 1)) atTop (nhds zStar) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hsub_diff.add hφ_tendsto
  have hsucc : ∀ l, seq (l + 1) = T (seq l) := fun l ↦ Function.iterate_succ_apply' T l z₀
  have hT_tendsto : Tendsto (fun k ↦ seq (φ k + 1)) atTop (nhds (T zStar)) := by
    simpa only [Function.comp_def, hsucc] using
      ((continuous_tikhonovIstaStep A y W d κ w t).tendsto zStar).comp hφ_tendsto
  have hzStar_min : IsTikhonovWeightedLassoMin A y W d κ w zStar :=
    (isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq hκ hw ht).mpr
      (tendsto_nhds_unique hT_tendsto hsucc_tendsto)
  have hsub_sq_zero : Tendsto (fun k ↦ vecL2NormSq (seq (φ k) - zStar)) atTop (nhds 0) := by
    have hcont : Continuous (fun z : n → ℝ ↦ vecL2NormSq (z - zStar)) :=
      continuous_vecL2NormSq.comp (continuous_id.sub continuous_const)
    have h0 : vecL2NormSq (zStar - zStar) = 0 := by simp
    simpa only [Function.comp_def, h0] using (hcont.tendsto zStar).comp hφ_tendsto
  have hanti_star := tikhonovIstaStep_fejer_anti hκ hw ht hL htL hLip hzStar_min z₀
  have hfull_sq_zero : Tendsto (fun l ↦ vecL2NormSq (seq l - zStar)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hsub_sq_zero ⊢; intro ε hε
    obtain ⟨K, hK⟩ := hsub_sq_zero ε hε
    refine ⟨φ K, fun l hl ↦ ?_⟩
    have hK_lt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecL2NormSq_nonneg _)] at hK_lt ⊢
    exact lt_of_le_of_lt (hanti_star hl) hK_lt
  exact ⟨zStar, hzStar_min, tendsto_pi_of_vecL2NormSq_tendsto_zero hfull_sq_zero⟩

/-- Unconditional ISTA convergence corollary under strictly positive $\ell_1$ weights. -/
theorem exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep_of_pos_weight
    {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ} {d : p → ℝ} {κ t L : ℝ} {w : n → ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 < w i) (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (z₀ : n → ℝ) :
    ∃ zStar : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zStar ∧
      Tendsto (fun l ↦ (tikhonovIstaStep A y W d κ w t)^[l] z₀) atTop (nhds zStar) :=
  exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep hκ (fun i ↦ (hw i).le) ht hL htL
    hLip (exists_isTikhonovWeightedLassoMin hκ hw) z₀

/-- Unconditional ISTA convergence corollary under strongly convex Tikhonov regularization. -/
theorem exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep_of_injective
    {A : Matrix m n ℝ} {y : m → ℝ} {W : Matrix p n ℝ} {d : p → ℝ} {κ t L : ℝ} {w : n → ℝ}
    (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i) (hW : Function.Injective W.mulVec)
    (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      vecL2NormSq (A *ᵥ u) + κ * vecL2NormSq (W *ᵥ u) ≤ L * vecL2NormSq u)
    (z₀ : n → ℝ) :
    ∃ zStar : n → ℝ, IsTikhonovWeightedLassoMin A y W d κ w zStar ∧
      Tendsto (fun l ↦ (tikhonovIstaStep A y W d κ w t)^[l] z₀) atTop (nhds zStar) :=
  exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep hκ.le hw ht hL htL hLip
    (exists_isTikhonovWeightedLassoMin_of_injective hκ hw hW) z₀

end IstaConvergence

/-! ### 4. Domain-authentic non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Positive and negative witnesses for `IsTikhonovWeightedLassoMin` on `Fin 2 → ℝ`. -/
theorem exists_isTikhonovWeightedLassoMin_and_not_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![2, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := 0
    let w : Fin 2 → ℝ := ![1, 1]
    Nontrivial (Fin 2 → ℝ) ∧
      IsTikhonovWeightedLassoMin A y W d 1 w ![1 / 2, 0] ∧
      ¬ IsTikhonovWeightedLassoMin A y W d 1 w 0 := by
  intro A y W d w
  have hw : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hmin : IsTikhonovWeightedLassoMin A y W d 1 w ![1 / 2, 0] := by
    rw [isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq (t := 1 / 2) (by norm_num) hw
      (by norm_num)]
    funext i; rw [tikhonovIstaStep_def, vecSoftThreshold_apply, tikhonovSmoothGrad_def]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show ((![1 / 2, 0] : Fin 2 → ℝ) - (1 / 2 : ℝ) •
          (Aᵀ *ᵥ (A *ᵥ ![1 / 2, 0] - y) + (1 : ℝ) • (Wᵀ *ᵥ (W *ᵥ ![1 / 2, 0] - d)))) 0 = 1 by
          simp [A, W, y, d]; norm_num,
        show ((1 / 2 : ℝ) • w) 0 = 1 / 2 by simp [w],
        Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [show ((![1 / 2, 0] : Fin 2 → ℝ) - (1 / 2 : ℝ) •
          (Aᵀ *ᵥ (A *ᵥ ![1 / 2, 0] - y) + (1 : ℝ) • (Wᵀ *ᵥ (W *ᵥ ![1 / 2, 0] - d)))) 1 = 0 by
          simp [A, W, y, d],
        show ((1 / 2 : ℝ) • w) 1 = 1 / 2 by simp [w],
        Real.softThreshold_zero_right_of_nonneg (by norm_num)]; rfl
  have hnot : ¬ IsTikhonovWeightedLassoMin A y W d 1 w 0 := fun h0 ↦ by
    have hle := h0 ![1 / 2, 0]
    rw [tikhonovWeightedLassoObj_def, tikhonovWeightedLassoObj_def, vecL2NormSq_def,
      vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def] at hle
    simp only [A, W, y, d, w, Matrix.one_mulVec, Matrix.mulVec_zero, Fin.sum_univ_two,
      Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  exact ⟨inferInstance, hmin, hnot⟩

/-- Positive and negative witnesses for `IsWeightedLassoMin` on `Fin 2 → ℝ`. -/
theorem exists_isWeightedLassoMin_and_not_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![2, 0]
    let w : Fin 2 → ℝ := ![1, 1]
    Nontrivial (Fin 2 → ℝ) ∧
      IsWeightedLassoMin A y w ![1, 0] ∧
      ¬ IsWeightedLassoMin A y w 0 := by
  intro A y w
  have hw : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hmin : IsWeightedLassoMin A y w ![1, 0] := by
    rw [← isTikhonovWeightedLassoMin_zero_kappa_iff (W := (0 : Matrix (Fin 0) (Fin 2) ℝ)) (d := 0),
      isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq (t := 1) le_rfl hw one_pos]
    funext i; rw [tikhonovIstaStep_def, vecSoftThreshold_apply, tikhonovSmoothGrad_zero_kappa]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show ((![1, 0] : Fin 2 → ℝ) - (1 : ℝ) • (Aᵀ *ᵥ (A *ᵥ ![1, 0] - y))) 0 = 2 by simp [A, y],
        show ((1 : ℝ) • w) 0 = 1 by simp [w],
        Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [show ((![1, 0] : Fin 2 → ℝ) - (1 : ℝ) • (Aᵀ *ᵥ (A *ᵥ ![1, 0] - y))) 1 = 0 by simp [A, y],
        show ((1 : ℝ) • w) 1 = 1 by simp [w],
        Real.softThreshold_zero_right_of_nonneg (by norm_num)]; rfl
  have hnot : ¬ IsWeightedLassoMin A y w 0 := fun h0 ↦ by
    have hle := h0 ![1, 0]
    rw [weightedLassoObj_def, weightedLassoObj_def, vecL2NormSq_def,
      vecL2NormSq_def] at hle
    simp only [A, y, w, Matrix.one_mulVec, Matrix.mulVec_zero, Fin.sum_univ_two,
      Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  exact ⟨inferInstance, hmin, hnot⟩

end Witnesses

end Optimization
