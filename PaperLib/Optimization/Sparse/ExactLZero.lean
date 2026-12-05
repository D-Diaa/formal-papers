/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.OrthantMonotone
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Statistics.HighDimensional.SparseRegression

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# Continuous Exact $\ell_0$ (CEL0) Penalty, IRL1 Majorize–Minimize, and Nonnegative $\ell_1$

Finite-dimensional theory of the Continuous Exact $\ell_0$ (CEL0) sparse relaxation
(Soubies–Blanc-Féraud–Aubert 2015), its Iteratively Reweighted $\ell_1$ (IRL1) convex
majorize–minimize (MM) surrogate, unconditional global minimizer existence on `nonnegOrthant` via
`LinearMap.isClosed_image_nonneg` (with no rank, injectivity, or coercivity assumption on $A$),
and the nonnegative weighted $\ell_1$ proximity operator.

## Main declarations

* **Penalty & rescaling**: `Optimization.colNorm`, `Optimization.cel0Threshold`,
  `Optimization.cel0Scalar`, `Optimization.cel0Penalty`, `Optimization.cel0Objective`,
  `Optimization.cel0Scalar_eq_ite`, `Optimization.cel0Scalar_eq_quad_of_le_threshold`,
  `Optimization.not_convexOn_univ_cel0Scalar`, `Optimization.not_convexOn_univ_cel0Penalty`,
  `Optimization.mul_cel0Scalar_one_div_eq_ite`, `Optimization.mul_cel0Objective_one_div`,
  `Optimization.mul_rescaled_cel0Objective`, `Optimization.isMinOn_smul_cel0Objective_iff`.
* **IRL1 & MM majorant**: `Optimization.cel0Weight`, `Optimization.cel0WeightVec`,
  `Optimization.cel0Majorant`, `Optimization.cel0Weight_eq_ite`,
  `Optimization.mul_cel0Weight_one_div_eq_ite`, `Optimization.hasDerivAt_cel0Scalar_of_pos`,
  `Optimization.cel0Scalar_le_tangent`, `Optimization.concaveOn_Ici_cel0Scalar`,
  `Optimization.convexOn_univ_cel0Majorant`, `Optimization.cel0Objective_le_cel0Majorant`,
  `Optimization.cel0Objective_le_of_majorant_le`, `Optimization.cel0Objective_le_of_weightedL1_le`,
  `Optimization.cel0Objective_le_of_isMinOn_weightedL1`.
* **Existence & proximity**: `Optimization.exists_isMinOn_cel0Objective_nonnegOrthant`,
  `Optimization.exists_isMinOn_mul_cel0Objective_one_div_nonnegOrthant`,
  `Optimization.proxNonnegWeightedL1`, `Optimization.vecL2NormSq_proxNonnegWeightedL1_sub_add_le`,
  `Optimization.proximal_gap_proxNonnegWeightedL1`,
  `Optimization.proximal_le_forall_iff_eq_proxNonnegWeightedL1`,
  `Optimization.proxNonnegWeightedL1_eq_softThreshold_of_nonneg`,
  `Optimization.proxNonnegWeightedL1_ne_abs_formula`.
* **Witnesses**: `Optimization.not_convexOn_univ_cel0Penalty_fin1`,
  `Optimization.not_convexOn_univ_cel0Penalty_fin2`,
  `Optimization.exists_isMinOn_cel0Objective_rankDeficient_zeroCol`,
  `Optimization.exists_isMinOn_cel0Objective_rankDeficient_ones`,
  `Optimization.proxNonnegWeightedL1_literal_abs_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Matrix OrthantMonotone Set Topology
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_eq_zero_iff
  vecL2NormSq_neg vecL2NormSq_nonneg)

namespace Optimization

/-! ### 1. Column norms, CEL0 threshold, scalar and vector penalties, and objective rescaling -/

section ColumnNormAndPenalty

variable {m N : Type*} [Fintype m]

/-- Euclidean $\ell_2$ norm of column $i$ of $A \in \mathbb{R}^{m \times N}$,
$\|a_i\|_2 = \sqrt{\sum_r A_{r i}^2}$. -/
def colNorm (A : Matrix m N ℝ) (i : N) : ℝ := Real.sqrt (∑ r, A r i ^ 2)

theorem colNorm_def (A : Matrix m N ℝ) (i : N) : colNorm A i = Real.sqrt (∑ r, A r i ^ 2) := rfl

theorem colNorm_nonneg (A : Matrix m N ℝ) (i : N) : 0 ≤ colNorm A i := Real.sqrt_nonneg _

@[simp, grind =] theorem colNorm_sq (A : Matrix m N ℝ) (i : N) :
    colNorm A i ^ 2 = ∑ r, A r i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem colNorm_zero (i : N) : colNorm (0 : Matrix m N ℝ) i = 0 := by
  simp [colNorm_def]

@[simp, grind =] theorem colNorm_neg (A : Matrix m N ℝ) (i : N) :
    colNorm (-A) i = colNorm A i := by simp [colNorm_def]

theorem colNorm_eq_zero_iff (A : Matrix m N ℝ) (i : N) : colNorm A i = 0 ↔ ∀ r, A r i = 0 := by
  rw [colNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h r ↦ sq_eq_zero_iff.mp (h r (Finset.mem_univ r)),
    fun h r _ ↦ by rw [h r, zero_pow two_ne_zero]⟩

/-- CEL0 saturation threshold $u(\mu, a) = \sqrt{2 \mu} / a$. Theorems guard against division
by zero with explicit $a \ne 0$ or $0 < a$ hypotheses. -/
def cel0Threshold (μ a : ℝ) : ℝ := Real.sqrt (2 * μ) / a

theorem cel0Threshold_def (μ a : ℝ) : cel0Threshold μ a = Real.sqrt (2 * μ) / a := rfl

@[simp, grind =] theorem cel0Threshold_zero_left (a : ℝ) : cel0Threshold 0 a = 0 := by
  simp [cel0Threshold_def]

@[simp, grind =] theorem cel0Threshold_one_right (μ : ℝ) :
    cel0Threshold μ 1 = Real.sqrt (2 * μ) := by simp [cel0Threshold_def]

theorem cel0Threshold_pos {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) : 0 < cel0Threshold μ a :=
  div_pos (Real.sqrt_pos.mpr (by linarith)) ha

theorem cel0Threshold_nonneg {μ a : ℝ} (ha : 0 < a) : 0 ≤ cel0Threshold μ a :=
  div_nonneg (Real.sqrt_nonneg _) ha.le

theorem cel0Threshold_one_div (lam a : ℝ) :
    cel0Threshold (1 / lam) a = Real.sqrt (2 / lam) / a := by
  rw [cel0Threshold_def, show 2 * (1 / lam) = 2 / lam by ring]

/-- Scalar Continuous Exact $\ell_0$ (CEL0) penalty:
$\mu - \frac{a^2}{2}\max(0, \sqrt{2\mu}/a - |t|)^2$ for $a \ne 0$, and $0$ for $a = 0$. -/
def cel0Scalar (μ a t : ℝ) : ℝ :=
  if a = 0 then 0 else μ - (a ^ 2 / 2) * (max 0 (cel0Threshold μ a - |t|)) ^ 2

theorem cel0Scalar_def (μ a t : ℝ) :
    cel0Scalar μ a t =
      if a = 0 then 0 else μ - (a ^ 2 / 2) * (max 0 (Real.sqrt (2 * μ) / a - |t|)) ^ 2 := rfl

private lemma cel0Scalar_of_ne_zero {μ a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    cel0Scalar μ a t = μ - (a ^ 2 / 2) * (max 0 (cel0Threshold μ a - |t|)) ^ 2 := by
  simp [cel0Scalar, ha]

@[simp, grind =] theorem cel0Scalar_zero_col (μ t : ℝ) : cel0Scalar μ 0 t = 0 := by
  simp [cel0Scalar]

@[simp, grind =] theorem cel0Scalar_zero_param (a t : ℝ) : cel0Scalar 0 a t = 0 := by
  by_cases ha : a = 0 <;> simp [cel0Scalar, ha]

@[simp, grind =] theorem cel0Scalar_neg (μ a t : ℝ) : cel0Scalar μ a (-t) = cel0Scalar μ a t := by
  simp [cel0Scalar, abs_neg]

@[simp, grind =] theorem cel0Scalar_abs (μ a t : ℝ) : cel0Scalar μ a |t| = cel0Scalar μ a t := by
  simp [cel0Scalar, abs_abs]

theorem cel0Scalar_zero_of_nonneg {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) : cel0Scalar μ a 0 = 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact cel0Scalar_zero_col μ 0
  · rw [cel0Scalar_of_ne_zero ha_pos.ne', abs_zero, sub_zero,
      max_eq_right (cel0Threshold_nonneg ha_pos), cel0Threshold_def, div_pow,
      Real.sq_sqrt (by linarith)]
    field_simp [ha_pos.ne']; ring

theorem cel0Scalar_of_ge_threshold {μ a t : ℝ} (ha : a ≠ 0) (ht : cel0Threshold μ a ≤ |t|) :
    cel0Scalar μ a t = μ := by
  rw [cel0Scalar_of_ne_zero ha, max_eq_left (sub_nonpos.mpr ht)]; ring

/-- Piecewise quadratic-plateau form of `cel0Scalar` for $a \ne 0$. -/
theorem cel0Scalar_eq_ite {μ a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    cel0Scalar μ a t =
      if cel0Threshold μ a ≤ |t| then μ
      else μ - (a ^ 2 / 2) * (cel0Threshold μ a - |t|) ^ 2 := by
  split_ifs with h
  · exact cel0Scalar_of_ge_threshold ha h
  · rw [cel0Scalar_of_ne_zero ha, max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]

/-- Expanded concave quadratic form $a \sqrt{2 \mu} |t| - \frac{a^2}{2} t^2$ below threshold. -/
theorem cel0Scalar_eq_quad_of_le_threshold {μ a t : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    (ht : |t| ≤ cel0Threshold μ a) :
    cel0Scalar μ a t = a * Real.sqrt (2 * μ) * |t| - (a ^ 2 / 2) * t ^ 2 := by
  rw [cel0Scalar_of_ne_zero ha.ne', max_eq_right (sub_nonneg.mpr ht), cel0Threshold_def,
    show (Real.sqrt (2 * μ) / a - |t|) ^ 2 =
      Real.sqrt (2 * μ) ^ 2 / a ^ 2 - 2 * Real.sqrt (2 * μ) * |t| / a + |t| ^ 2 by ring,
    Real.sq_sqrt (by linarith), sq_abs]
  field_simp [ha.ne']; ring

theorem cel0Scalar_mono_abs (μ a : ℝ) {s t : ℝ} (h : |s| ≤ |t|) :
    cel0Scalar μ a s ≤ cel0Scalar μ a t := by
  by_cases ha : a = 0
  · simp [cel0Scalar, ha]
  · rw [cel0Scalar_of_ne_zero ha, cel0Scalar_of_ne_zero ha]
    have hsq := pow_le_pow_left₀ (le_max_left 0 _)
      (max_le_max le_rfl (sub_le_sub_left h (cel0Threshold μ a))) 2
    nlinarith [sq_nonneg a]

theorem cel0Scalar_nonneg {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) (t : ℝ) : 0 ≤ cel0Scalar μ a t :=
  (cel0Scalar_zero_of_nonneg hμ ha).symm.le.trans (cel0Scalar_mono_abs μ a (by simp [abs_nonneg]))

theorem cel0Scalar_le {μ : ℝ} (hμ : 0 ≤ μ) (a t : ℝ) : cel0Scalar μ a t ≤ μ := by
  by_cases ha : a = 0
  · simp [cel0Scalar, ha, hμ]
  · rw [cel0Scalar_of_ne_zero ha]
    nlinarith [sq_nonneg a, sq_nonneg (max 0 (cel0Threshold μ a - |t|))]

@[continuity, fun_prop]
theorem continuous_cel0Scalar (μ a : ℝ) : Continuous (cel0Scalar μ a) := by
  by_cases ha : a = 0
  · rw [show cel0Scalar μ a = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [cel0Scalar, ha]]
    exact continuous_const
  · rw [show cel0Scalar μ a = fun t ↦ μ - (a ^ 2 / 2) * (max 0 (cel0Threshold μ a - |t|)) ^ 2
        from funext (cel0Scalar_of_ne_zero ha)]
    fun_prop

/-- Piecewise indicator form of the rescaled scalar CEL0 penalty ($\mu = 1 / \lambda$). -/
theorem mul_cel0Scalar_one_div_eq_ite {μ a : ℝ} (hμ : μ ≠ 0) (ha : a ≠ 0) (t : ℝ) :
    μ * cel0Scalar (1 / μ) a t =
      if |t| ≤ Real.sqrt (2 / μ) / a then
        1 - (μ * a ^ 2 / 2) * (|t| - Real.sqrt (2 / μ) / a) ^ 2
      else 1 := by
  rw [cel0Scalar_of_ne_zero ha, cel0Threshold_one_div]
  split_ifs with ht
  · rw [max_eq_right (sub_nonneg.mpr ht)]; field_simp [hμ]; ring
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge ht))]; field_simp [hμ]; ring

/-- Strict non-convexity of `cel0Scalar μ a` on $\mathbb{R}$ whenever $\mu > 0$ and $a > 0$. -/
theorem not_convexOn_univ_cel0Scalar {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    ¬ ConvexOn ℝ Set.univ (cel0Scalar μ a) := by
  intro hconv
  let u : ℝ := cel0Threshold μ a
  have hu : 0 < u := cel0Threshold_pos hμ ha
  have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * u))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm : cel0Scalar μ a u = μ := cel0Scalar_of_ge_threshold ha.ne' (by rw [abs_of_pos hu])
  have h2u : cel0Scalar μ a (2 * u) = μ :=
    cel0Scalar_of_ge_threshold ha.ne' (by rw [abs_of_pos (by linarith)]; linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 2 : ℝ) * (2 * u) = u by ring] at hmid
  rw [hm, cel0Scalar_zero_of_nonneg hμ.le ha.le, h2u] at hmid; linarith

variable [Fintype N]

/-- Separable vector CEL0 penalty
$\Phi_{\mathrm{CEL0}}(\mu, A, x) = \sum_i \phi_{\mathrm{CEL0}}(\mu, \|a_i\|_2, x_i)$. -/
def cel0Penalty (μ : ℝ) (A : Matrix m N ℝ) (x : N → ℝ) : ℝ :=
  ∑ i, cel0Scalar μ (colNorm A i) (x i)

theorem cel0Penalty_def (μ : ℝ) (A : Matrix m N ℝ) (x : N → ℝ) :
    cel0Penalty μ A x = ∑ i, cel0Scalar μ (colNorm A i) (x i) := rfl

@[simp, grind =] theorem cel0Penalty_zero_param (A : Matrix m N ℝ) (x : N → ℝ) :
    cel0Penalty 0 A x = 0 := by simp [cel0Penalty_def]

@[simp, grind =] theorem cel0Penalty_zero_matrix (μ : ℝ) (x : N → ℝ) :
    cel0Penalty μ (0 : Matrix m N ℝ) x = 0 := by simp [cel0Penalty_def]

@[simp, grind =] theorem cel0Penalty_neg (μ : ℝ) (A : Matrix m N ℝ) (x : N → ℝ) :
    cel0Penalty μ A (-x) = cel0Penalty μ A x := by simp [cel0Penalty_def]

theorem cel0Penalty_zero {μ : ℝ} (hμ : 0 ≤ μ) (A : Matrix m N ℝ) : cel0Penalty μ A 0 = 0 :=
  Finset.sum_eq_zero fun i _ ↦ cel0Scalar_zero_of_nonneg hμ (colNorm_nonneg A i)

theorem cel0Penalty_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (A : Matrix m N ℝ) (x : N → ℝ) :
    0 ≤ cel0Penalty μ A x :=
  Finset.sum_nonneg fun i _ ↦ cel0Scalar_nonneg hμ (colNorm_nonneg A i) (x i)

theorem cel0Penalty_le {μ : ℝ} (hμ : 0 ≤ μ) (A : Matrix m N ℝ) (x : N → ℝ) :
    cel0Penalty μ A x ≤ (Fintype.card N : ℝ) * μ :=
  (Finset.sum_le_sum fun _ _ ↦ cel0Scalar_le hμ _ _).trans_eq (by simp)

@[continuity, fun_prop]
theorem continuous_cel0Penalty (μ : ℝ) (A : Matrix m N ℝ) : Continuous (cel0Penalty μ A) := by
  rw [show cel0Penalty μ A = fun x ↦ ∑ i, cel0Scalar μ (colNorm A i) (x i) from
    funext (cel0Penalty_def μ A)]
  fun_prop

/-- Whenever $\mu > 0$ and $A$ has a nonzero column, `cel0Penalty μ A` is not convex on
$\mathbb{R}^N$. -/
theorem not_convexOn_univ_cel0Penalty {μ : ℝ} (hμ : 0 < μ) {A : Matrix m N ℝ}
    (hA : ∃ i, colNorm A i ≠ 0) : ¬ ConvexOn ℝ Set.univ (cel0Penalty μ A) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hA
  let u : ℝ := cel0Threshold μ (colNorm A i₀)
  have hu : 0 < u := cel0Threshold_pos hμ (lt_of_le_of_ne (colNorm_nonneg A i₀) (Ne.symm hi₀))
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (0 : N → ℝ)) (Set.mem_univ (Pi.single i₀ (2 * u)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsingle : ∀ {c : ℝ}, u ≤ c → cel0Penalty μ A (Pi.single i₀ c) = μ := fun hc ↦ by
    rw [cel0Penalty_def, Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]
      exact cel0Scalar_of_ge_threshold hi₀ (by rw [abs_of_pos (by linarith)]; exact hc)
    · exact fun j _ hji ↦ by
        rw [Pi.single_eq_of_ne hji]; exact cel0Scalar_zero_of_nonneg hμ.le (colNorm_nonneg A j)
    · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
  have hhalf : (1 / 2 : ℝ) • (Pi.single i₀ (2 * u) : N → ℝ) = Pi.single i₀ u := by
    ext j; by_cases hj : j = i₀ <;> simp [hj]
  simp only [smul_zero, zero_add, smul_eq_mul] at hmid
  rw [hhalf, hsingle le_rfl, hsingle (by linarith : u ≤ 2 * u), cel0Penalty_zero hμ.le A] at hmid
  linarith

/-- Standard CEL0 regularized least-squares objective
$J_{\mathrm{CEL0}}(\mu, A, b, x) = \frac{1}{2}\|A x - b\|_2^2 + \Phi_{\mathrm{CEL0}}(\mu, A, x)$.
-/
def cel0Objective (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (x : N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A x

theorem cel0Objective_def (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (x : N → ℝ) :
    cel0Objective μ A b x =
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A x := rfl

@[simp, grind =] theorem cel0Objective_zero_param (A : Matrix m N ℝ) (b : m → ℝ) (x : N → ℝ) :
    cel0Objective 0 A b x = (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) := by
  simp [cel0Objective_def]

@[simp, grind =] theorem cel0Objective_zero_matrix (μ : ℝ) (b : m → ℝ) (x : N → ℝ) :
    cel0Objective μ (0 : Matrix m N ℝ) b x = (1 / 2 : ℝ) * vecL2NormSq b := by
  simp [cel0Objective_def]

theorem cel0Objective_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (A : Matrix m N ℝ) (b : m → ℝ) (x : N → ℝ) :
    0 ≤ cel0Objective μ A b x :=
  add_nonneg (mul_nonneg (by positivity) (vecL2NormSq_nonneg _)) (cel0Penalty_nonneg hμ A x)

@[fun_prop]
private lemma continuous_mulVec_sub_sq (A : Matrix m N ℝ) (b : m → ℝ) :
    Continuous (fun x : N → ℝ ↦ vecL2NormSq (A *ᵥ x - b)) := by
  change Continuous fun x : N → ℝ ↦ ∑ r, ((∑ i, A r i * x i) - b r) ^ 2; fun_prop

@[continuity, fun_prop]
theorem continuous_cel0Objective (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) :
    Continuous (cel0Objective μ A b) := by
  rw [show cel0Objective μ A b = fun x ↦
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A x from
    funext (cel0Objective_def μ A b)]
  fun_prop

theorem mul_cel0Objective_one_div (lam : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (x : N → ℝ) :
    lam * cel0Objective (1 / lam) A b x =
      (lam / 2) * vecL2NormSq (A *ᵥ x - b) + lam * cel0Penalty (1 / lam) A x := by
  rw [cel0Objective_def]; ring

theorem mul_rescaled_cel0Objective {lam : ℝ} (hlam : lam ≠ 0) (A : Matrix m N ℝ) (b : m → ℝ)
    (x : N → ℝ) :
    lam * ((1 / (2 * lam)) * vecL2NormSq (A *ᵥ x - b) + (1 / lam) * cel0Penalty lam A x) =
      cel0Objective lam A b x := by
  rw [cel0Objective_def]; field_simp [hlam]

theorem isMinOn_smul_cel0Objective_iff {c : ℝ} (hc : 0 < c) (μ : ℝ) (A : Matrix m N ℝ)
    (b : m → ℝ) (S : Set (N → ℝ)) (xStar : N → ℝ) :
    IsMinOn (fun x ↦ c * cel0Objective μ A b x) S xStar ↔
      IsMinOn (cel0Objective μ A b) S xStar :=
  ⟨fun h _ hx ↦ le_of_mul_le_mul_left (h hx) hc,
   fun h _ hx ↦ mul_le_mul_of_nonneg_left (h hx) hc.le⟩

end ColumnNormAndPenalty

/-! ### 2. IRL1 weights, differentiability, and convex tangent majorant (Majorize–Minimize) -/

section Irl1Majorant

/-- Coordinatewise IRL1 weight $w(\mu, a, t) = a^2 \max(0, \sqrt{2 \mu} / a - |t|)$ for $a \ne 0$,
and $0$ for $a = 0$. -/
def cel0Weight (μ a t : ℝ) : ℝ :=
  if a = 0 then 0 else a ^ 2 * max 0 (cel0Threshold μ a - |t|)

theorem cel0Weight_def (μ a t : ℝ) :
    cel0Weight μ a t =
      if a = 0 then 0 else a ^ 2 * max 0 (Real.sqrt (2 * μ) / a - |t|) := rfl

theorem cel0Weight_eq_mul_max (μ a t : ℝ) :
    cel0Weight μ a t = a ^ 2 * max 0 (cel0Threshold μ a - |t|) := by
  by_cases ha : a = 0 <;> simp [cel0Weight, ha]

@[simp, grind =] theorem cel0Weight_zero_col (μ t : ℝ) : cel0Weight μ 0 t = 0 := by
  simp [cel0Weight]

@[simp, grind =] theorem cel0Weight_zero_param (a t : ℝ) : cel0Weight 0 a t = 0 := by
  by_cases ha : a = 0 <;> simp [cel0Weight, ha]

@[simp, grind =] theorem cel0Weight_neg (μ a t : ℝ) : cel0Weight μ a (-t) = cel0Weight μ a t := by
  simp [cel0Weight, abs_neg]

@[simp, grind =] theorem cel0Weight_abs (μ a t : ℝ) : cel0Weight μ a |t| = cel0Weight μ a t := by
  simp [cel0Weight, abs_abs]

theorem cel0Weight_nonneg (μ a t : ℝ) : 0 ≤ cel0Weight μ a t := by
  rw [cel0Weight_eq_mul_max]; exact mul_nonneg (sq_nonneg a) (le_max_left 0 _)

theorem cel0Weight_of_ge_threshold {μ a t : ℝ} (ht : cel0Threshold μ a ≤ |t|) :
    cel0Weight μ a t = 0 := by
  rw [cel0Weight_eq_mul_max, max_eq_left (sub_nonpos.mpr ht), mul_zero]

theorem cel0Weight_eq_ite {μ a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    cel0Weight μ a t =
      if |t| ≤ cel0Threshold μ a then a * Real.sqrt (2 * μ) - a ^ 2 * |t| else 0 := by
  rw [cel0Weight_eq_mul_max]; split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h), cel0Threshold_def]; field_simp [ha]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]

@[continuity, fun_prop]
theorem continuous_cel0Weight (μ a : ℝ) : Continuous (cel0Weight μ a) := by
  rw [show cel0Weight μ a = fun t ↦ a ^ 2 * max 0 (cel0Threshold μ a - |t|) from
    funext (cel0Weight_eq_mul_max μ a)]
  fun_prop

theorem mul_cel0Weight_one_div_eq_ite {μ a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    μ * cel0Weight (1 / μ) a t =
      if |t| ≤ Real.sqrt (2 / μ) / a then
        μ * (Real.sqrt (2 / μ) * a - a ^ 2 * |t|)
      else 0 := by
  rw [cel0Weight_eq_ite ha t, cel0Threshold_one_div]
  split_ifs with h
  · rw [show 2 * (1 / μ) = 2 / μ by ring]; ring
  · ring

/-- Exact derivative of `cel0Scalar` on $(0, \infty)$, including at the knot $t = \sqrt{2\mu}/a$. -/
theorem hasDerivAt_cel0Scalar_of_pos (μ a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cel0Scalar μ a) (cel0Weight μ a t) t := by
  by_cases ha : a = 0
  · subst ha
    rw [show cel0Scalar μ 0 = fun _ ↦ (0 : ℝ) from funext (cel0Scalar_zero_col μ),
      cel0Weight_zero_col]
    exact hasDerivAt_const t 0
  · let u : ℝ := cel0Threshold μ a
    rcases lt_trichotomy t u with hlt | heq | hgt
    · have hev : cel0Scalar μ a =ᶠ[nhds t] fun s ↦ μ - (a ^ 2 / 2) * ((u - s) * (u - s)) := by
        filter_upwards [Ioo_mem_nhds ht hlt] with s hs
        rw [cel0Scalar_of_ne_zero ha, abs_of_pos hs.1, max_eq_right (sub_nonneg.mpr hs.2.le)]
        dsimp only [u]; ring
      have h1 : HasDerivAt (fun s : ℝ ↦ u - s) (-1) t := (hasDerivAt_id t).const_sub u
      have hd : HasDerivAt (fun s ↦ μ - (a ^ 2 / 2) * ((u - s) * (u - s))) (a ^ 2 * (u - t)) t := by
        convert (((h1.mul h1).const_mul (a ^ 2 / 2)).const_sub μ) using 1; ring
      rw [cel0Weight_eq_mul_max, abs_of_pos ht, max_eq_right (sub_nonneg.mpr hlt.le)]
      exact hd.congr_of_eventuallyEq hev
    · have hbase : cel0Scalar μ a t = μ :=
        cel0Scalar_of_ge_threshold ha (by rw [abs_of_pos ht, heq])
      rw [cel0Weight_of_ge_threshold (by rw [abs_of_pos ht, heq]),
        hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have ha_pos : 0 < a ^ 2 / 2 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min ht (div_pos hc ha_pos))] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hpos : 0 < t + h := by linarith [(abs_lt.mp (lt_of_lt_of_le hh (min_le_left _ _))).1]
      have hdiff : cel0Scalar μ a (t + h) - cel0Scalar μ a t - h • (0 : ℝ) =
          -(a ^ 2 / 2) * (max 0 (-h)) ^ 2 := by
        rw [hbase, smul_zero, sub_zero, cel0Scalar_of_ne_zero ha, abs_of_pos hpos,
          show cel0Threshold μ a - (t + h) = -h by dsimp only [u] at heq; linarith]; ring
      rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos ha_pos, abs_of_nonneg (sq_nonneg _)]
      have hsq_le := pow_le_pow_left₀ (le_max_left 0 _) (max_le (abs_nonneg h) (neg_le_abs h)) 2
      have hbd : a ^ 2 / 2 * |h| ≤ c :=
        (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hh (min_le_right _ _)).le ha_pos.le).trans_eq
          (mul_div_cancel₀ c ha_pos.ne')
      nlinarith [sq_nonneg |h|, abs_nonneg h]
    · have hev : cel0Scalar μ a =ᶠ[nhds t] fun _ ↦ μ := by
        filter_upwards [Ioi_mem_nhds (max_lt ht hgt)] with s hs
        rw [Set.mem_Ioi, max_lt_iff] at hs
        exact cel0Scalar_of_ge_threshold ha (by rw [abs_of_pos hs.1]; exact hs.2.le)
      rw [cel0Weight_of_ge_threshold (by rw [abs_of_pos ht]; exact hgt.le)]
      exact (hasDerivAt_const t μ).congr_of_eventuallyEq hev

/-- Exact tangent majorization inequality for `cel0Scalar`. -/
theorem cel0Scalar_le_tangent (μ a x y : ℝ) :
    cel0Scalar μ a x ≤ cel0Scalar μ a y + cel0Weight μ a y * (|x| - |y|) := by
  by_cases ha : a = 0
  · simp [cel0Scalar, cel0Weight, ha]
  · rw [cel0Scalar_of_ne_zero ha, cel0Scalar_of_ne_zero ha, cel0Weight_eq_mul_max]
    set u := cel0Threshold μ a; set m₁ := max 0 (u - |x|); set m₂ := max 0 (u - |y|)
    have hkey : m₂ ^ 2 - m₁ ^ 2 ≤ 2 * m₂ * (|x| - |y|) := by
      rcases le_total (u - |y|) 0 with hy | hy
      · rw [show m₂ = 0 from max_eq_left hy]; nlinarith [sq_nonneg m₁]
      · have hm₂ : m₂ = u - |y| := max_eq_right hy
        rcases le_total (u - |x|) 0 with hx | hx
        · rw [show m₁ = 0 from max_eq_left hx]; nlinarith
        · have hm₁ : m₁ = u - |x| := max_eq_right hx; nlinarith [sq_nonneg (m₂ - m₁)]
    nlinarith [sq_nonneg a]

/-- Concavity of $t \mapsto \phi_{\mathrm{CEL0}}(\mu, a, t)$ on $[0, \infty)$. -/
theorem concaveOn_Ici_cel0Scalar (μ a : ℝ) : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (cel0Scalar μ a) := by
  refine ⟨convex_Ici 0, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  set z : ℝ := p * x + q * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hy)
  have h1 := cel0Scalar_le_tangent μ a x z; have h2 := cel0Scalar_le_tangent μ a y z
  rw [abs_of_nonneg hx, abs_of_nonneg hz] at h1; rw [abs_of_nonneg hy, abs_of_nonneg hz] at h2
  have hzero : p * (x - z) + q * (y - z) = 0 := by dsimp only [z]; linear_combination -z * hpq
  have hsum : p * cel0Scalar μ a x + q * cel0Scalar μ a y ≤
      (p + q) * cel0Scalar μ a z + cel0Weight μ a z * (p * (x - z) + q * (y - z)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]
  simp only [smul_eq_mul]; rw [hpq, one_mul, hzero, mul_zero, add_zero] at hsum; exact hsum

variable {m N : Type*} [Fintype m]

/-- Coordinatewise IRL1 weight vector $w_i = w(\mu, \|a_i\|_2, y_i)$. -/
def cel0WeightVec (μ : ℝ) (A : Matrix m N ℝ) (y : N → ℝ) : N → ℝ :=
  fun i ↦ cel0Weight μ (colNorm A i) (y i)

theorem cel0WeightVec_def (μ : ℝ) (A : Matrix m N ℝ) (y : N → ℝ) :
    cel0WeightVec μ A y = fun i ↦ cel0Weight μ (colNorm A i) (y i) := rfl

@[simp, grind =] theorem cel0WeightVec_apply (μ : ℝ) (A : Matrix m N ℝ) (y : N → ℝ) (i : N) :
    cel0WeightVec μ A y i = cel0Weight μ (colNorm A i) (y i) := rfl

@[simp, grind =] theorem cel0WeightVec_zero_param (A : Matrix m N ℝ) (y : N → ℝ) :
    cel0WeightVec 0 A y = 0 := funext fun _ ↦ cel0Weight_zero_param _ _

@[simp, grind =] theorem cel0WeightVec_zero_matrix (μ : ℝ) (y : N → ℝ) :
    cel0WeightVec μ (0 : Matrix m N ℝ) y = 0 := funext fun _ ↦ by simp [cel0WeightVec_apply]

theorem cel0WeightVec_nonneg (μ : ℝ) (A : Matrix m N ℝ) (y : N → ℝ) (i : N) :
    0 ≤ cel0WeightVec μ A y i := cel0Weight_nonneg μ (colNorm A i) (y i)

theorem cel0WeightVec_eq_ite (μ : ℝ) {A : Matrix m N ℝ} (y : N → ℝ) {i : N}
    (hi : colNorm A i ≠ 0) :
    cel0WeightVec μ A y i =
      if |y i| ≤ cel0Threshold μ (colNorm A i) then
        colNorm A i * Real.sqrt (2 * μ) - colNorm A i ^ 2 * |y i|
      else 0 := cel0Weight_eq_ite hi (y i)

variable [Fintype N]

theorem cel0Penalty_le_tangent (μ : ℝ) (A : Matrix m N ℝ) (x y : N → ℝ) :
    cel0Penalty μ A x ≤
      cel0Penalty μ A y + ∑ i, cel0WeightVec μ A y i * (|x i| - |y i|) := by
  rw [cel0Penalty_def, cel0Penalty_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ cel0Scalar_le_tangent μ (colNorm A i) (x i) (y i)

/-- Convex IRL1 tangent majorant of `cel0Objective` at basepoint $y \in \mathbb{R}^N$. -/
def cel0Majorant (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y x : N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A y +
    ∑ i, cel0WeightVec μ A y i * (|x i| - |y i|)

theorem cel0Majorant_def (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y x : N → ℝ) :
    cel0Majorant μ A b y x =
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A y +
        ∑ i, cel0WeightVec μ A y i * (|x i| - |y i|) := rfl

@[simp, grind =] theorem cel0Majorant_self (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y : N → ℝ) :
    cel0Majorant μ A b y y = cel0Objective μ A b y := by simp [cel0Majorant_def, cel0Objective_def]

theorem cel0Majorant_eq_weightedL1_add (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y x : N → ℝ) :
    cel0Majorant μ A b y x =
      ((1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + ∑ i, cel0WeightVec μ A y i * |x i|) +
        (cel0Penalty μ A y - ∑ i, cel0WeightVec μ A y i * |y i|) := by
  have hsum : ∑ i, cel0WeightVec μ A y i * (|x i| - |y i|) =
      (∑ i, cel0WeightVec μ A y i * |x i|) - ∑ i, cel0WeightVec μ A y i * |y i| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cel0Majorant_def, hsum]; ring

theorem cel0Majorant_le_iff_weightedL1_le (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ)
    (y x₁ x₂ : N → ℝ) :
    cel0Majorant μ A b y x₁ ≤ cel0Majorant μ A b y x₂ ↔
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x₁ - b) + ∑ i, cel0WeightVec μ A y i * |x₁ i| ≤
        (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x₂ - b) + ∑ i, cel0WeightVec μ A y i * |x₂ i| := by
  rw [cel0Majorant_eq_weightedL1_add, cel0Majorant_eq_weightedL1_add, add_le_add_iff_right]

@[continuity, fun_prop]
theorem continuous_cel0Majorant (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y : N → ℝ) :
    Continuous (cel0Majorant μ A b y) := by
  rw [show cel0Majorant μ A b y = fun x ↦
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) + cel0Penalty μ A y +
        ∑ i, cel0WeightVec μ A y i * (|x i| - |y i|) from funext (cel0Majorant_def μ A b y)]
  fun_prop

/-- Convexity of the IRL1 tangent majorant $x \mapsto Q_{\mathrm{CEL0}}(\mu, A, b, y, x)$. -/
theorem convexOn_univ_cel0Majorant (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y : N → ℝ) :
    ConvexOn ℝ Set.univ (cel0Majorant μ A b y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ p q hp hq hpq ↦ ?_⟩
  simp only [cel0Majorant_eq_weightedL1_add, smul_eq_mul]
  set C : ℝ := cel0Penalty μ A y - ∑ i, cel0WeightVec μ A y i * |y i|
  have hlin : A *ᵥ (p • x₁ + q • x₂) - b = p • (A *ᵥ x₁ - b) + q • (A *ᵥ x₂ - b) := by
    ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]; linear_combination b r * hpq
  have hquad : vecL2NormSq (A *ᵥ (p • x₁ + q • x₂) - b) ≤
      p * vecL2NormSq (A *ᵥ x₁ - b) + q * vecL2NormSq (A *ᵥ x₂ - b) := by
    rw [hlin, vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set u := (A *ᵥ x₁ - b) r; set v := (A *ᵥ x₂ - b) r
    nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u - v)),
      show (p + q) * (p * u ^ 2 + q * v ^ 2) - (p * u + q * v) ^ 2 = p * q * (u - v) ^ 2 by ring,
      show p * u ^ 2 + q * v ^ 2 = (p + q) * (p * u ^ 2 + q * v ^ 2) by rw [hpq, one_mul]]
  have hl1 : ∑ i, cel0WeightVec μ A y i * |(p • x₁ + q • x₂) i| ≤
      p * (∑ i, cel0WeightVec μ A y i * |x₁ i|) + q * ∑ i, cel0WeightVec μ A y i * |x₂ i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |(p • x₁ + q • x₂) i| ≤ p * |x₁ i| + q * |x₂ i| := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hp,
        abs_of_nonneg hq] using abs_add_le (p * x₁ i) (q * x₂ i)
    nlinarith [mul_le_mul_of_nonneg_left habs (cel0WeightVec_nonneg μ A y i)]
  linarith [show p * C + q * C = C by linear_combination C * hpq]

theorem cel0Objective_le_cel0Majorant (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) (y x : N → ℝ) :
    cel0Objective μ A b x ≤ cel0Majorant μ A b y x := by
  rw [cel0Objective_def, cel0Majorant_def]; linarith [cel0Penalty_le_tangent μ A x y]

theorem cel0Objective_le_of_majorant_le {μ : ℝ} {A : Matrix m N ℝ} {b : m → ℝ} {y x' : N → ℝ}
    (h : cel0Majorant μ A b y x' ≤ cel0Majorant μ A b y y) :
    cel0Objective μ A b x' ≤ cel0Objective μ A b y :=
  (cel0Objective_le_cel0Majorant μ A b y x').trans (h.trans_eq (cel0Majorant_self μ A b y))

theorem cel0Objective_le_of_weightedL1_le {μ : ℝ} {A : Matrix m N ℝ} {b : m → ℝ} {y x' : N → ℝ}
    (h : (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x' - b) + ∑ i, cel0WeightVec μ A y i * |x' i| ≤
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ y - b) + ∑ i, cel0WeightVec μ A y i * |y i|) :
    cel0Objective μ A b x' ≤ cel0Objective μ A b y :=
  cel0Objective_le_of_majorant_le ((cel0Majorant_le_iff_weightedL1_le μ A b y x' y).mpr h)

theorem cel0Objective_le_of_isMinOn_weightedL1 {μ : ℝ} {A : Matrix m N ℝ} {b : m → ℝ}
    {S : Set (N → ℝ)} {y x' : N → ℝ} (hy : y ∈ S)
    (hmin : IsMinOn (fun x ↦ (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ x - b) +
      ∑ i, cel0WeightVec μ A y i * |x i|) S x') :
    cel0Objective μ A b x' ≤ cel0Objective μ A b y :=
  cel0Objective_le_of_weightedL1_le (hmin hy)

end Irl1Majorant

/-! ### 3. Unconditional global minimizer existence on the nonnegative orthant -/

section ExistenceOnNonnegOrthant

variable {m N : Type*} [Fintype m] [Fintype N]

private lemma cel0Penalty_eq_of_sub_and_ge_threshold {μ : ℝ} (A : Matrix m N ℝ) {x y : N → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, colNorm A i ≠ 0 →
      x i = y i ∨
        (cel0Threshold μ (colNorm A i) ≤ x i ∧ cel0Threshold μ (colNorm A i) ≤ y i)) :
    cel0Penalty μ A x = cel0Penalty μ A y := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hcol : colNorm A i = 0
  · simp [hcol]
  · rcases h i hcol with heq | ⟨hx_ge, hy_ge⟩
    · rw [heq]
    · rw [cel0Scalar_of_ge_threshold hcol (by rwa [abs_of_nonneg (hx i)]),
        cel0Scalar_of_ge_threshold hcol (by rwa [abs_of_nonneg (hy i)])]

private lemma exists_isMinOn_cel0_slice {μ : ℝ} (A : Matrix m N ℝ) (b : m → ℝ) (I : Finset N)
    (hI : ∀ i ∈ I, colNorm A i ≠ 0) :
    ∃ xStar ∈ nonnegOrthant N,
      ∀ x ∈ nonnegOrthant N, (∀ i ∈ I, x i ≤ cel0Threshold μ (colNorm A i)) →
        (∀ i, i ∉ I → colNorm A i ≠ 0 → cel0Threshold μ (colNorm A i) ≤ x i) →
        cel0Objective μ A b xStar ≤ cel0Objective μ A b x := by
  classical
  let u : N → ℝ := fun i ↦ cel0Threshold μ (colNorm A i)
  have hu_nn : ∀ i, colNorm A i ≠ 0 → 0 ≤ u i := fun i hcol ↦
    cel0Threshold_nonneg (lt_of_le_of_ne (colNorm_nonneg A i) (Ne.symm hcol))
  let B_sub : Set (I → ℝ) := Set.pi Set.univ fun j : I ↦ Set.Icc 0 (u j.1)
  have hB_ne : B_sub.Nonempty := ⟨0, fun j _ ↦ ⟨le_rfl, hu_nn j.1 (hI j.1 j.2)⟩⟩
  let xBase : (I → ℝ) → N → ℝ := fun z i ↦
    if hi : i ∈ I then z ⟨i, hi⟩ else if colNorm A i = 0 then 0 else u i
  let Ic := {i : N // i ∉ I}
  let embed : (Ic → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun v i ↦ if hi : i ∈ I then 0 else v ⟨i, hi⟩
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi] }
  let L : (Ic → ℝ) →ₗ[ℝ] EuclideanSpace ℝ m :=
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ embed v)
      map_add' := fun v₁ v₂ ↦ by
        change WithLp.toLp 2 (A *ᵥ embed (v₁ + v₂)) =
          WithLp.toLp 2 (A *ᵥ embed v₁) + WithLp.toLp 2 (A *ᵥ embed v₂)
        rw [map_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun c v ↦ by
        change WithLp.toLp 2 (A *ᵥ embed (c • v)) = c • WithLp.toLp 2 (A *ᵥ embed v)
        rw [map_smul, Matrix.mulVec_smul, WithLp.toLp_smul] }
  let C_eucl : Set (EuclideanSpace ℝ m) := L '' {v : Ic → ℝ | ∀ j, 0 ≤ v j}
  have hC_closed : IsClosed C_eucl := L.isClosed_image_nonneg
  have hC_ne : C_eucl.Nonempty := ⟨0, 0, fun _ ↦ le_rfl, map_zero L⟩
  let rhs : (I → ℝ) → EuclideanSpace ℝ m := fun z ↦ WithLp.toLp 2 (b - A *ᵥ xBase z)
  let φ : (I → ℝ) → ℝ := fun z ↦
    (1 / 2 : ℝ) * Metric.infDist (rhs z) C_eucl ^ 2 + cel0Penalty μ A (xBase z)
  have hcont_xBase : Continuous xBase := continuous_pi fun i ↦ by
    by_cases hi : i ∈ I
    · simpa [xBase, hi] using continuous_apply (⟨i, hi⟩ : I)
    · simpa [xBase, hi] using (continuous_const : Continuous fun _ : I → ℝ ↦
        if colNorm A i = 0 then (0 : ℝ) else u i)
  have hcont_rhs : Continuous rhs :=
    (EuclideanSpace.equiv m ℝ).symm.continuous.comp
      (continuous_const.sub <| continuous_pi fun r ↦ by
        change Continuous fun z : I → ℝ ↦ ∑ i, A r i * xBase z i; fun_prop)
  have hcont_φ : Continuous φ :=
    (continuous_const.mul (((Metric.continuous_infDist_pt C_eucl).comp hcont_rhs).pow 2)).add
      ((continuous_cel0Penalty μ A).comp hcont_xBase)
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    (isCompact_univ_pi fun _ : I ↦ isCompact_Icc).exists_isMinOn hB_ne hcont_φ.continuousOn
  obtain ⟨_, ⟨vStar, hvStar_nn, rfl⟩, hyStar_dist⟩ :=
    hC_closed.exists_infDist_eq_dist hC_ne (rhs zStar)
  let xStar : N → ℝ := xBase zStar + embed vStar
  have hxBase_nn : ∀ z ∈ B_sub, ∀ i, 0 ≤ xBase z i := fun z hz i ↦ by
    by_cases hi : i ∈ I
    · simpa [xBase, hi] using (hz ⟨i, hi⟩ trivial).1
    · rw [show xBase z i = if colNorm A i = 0 then 0 else u i by simp [xBase, hi]]
      split_ifs with hcol <;> [exact le_rfl; exact hu_nn i hcol]
  have hembed_nn : ∀ {v : Ic → ℝ}, (∀ j, 0 ≤ v j) → ∀ i, 0 ≤ embed v i := fun hv i ↦ by
    by_cases hi : i ∈ I <;> simp [embed, hi, hv]
  have hxStar_nn : xStar ∈ nonnegOrthant N := fun i ↦
    add_nonneg (hxBase_nn zStar hzStar_mem i) (hembed_nn hvStar_nn i)
  have hobj_eq : ∀ z : I → ℝ, ∀ w : N → ℝ,
      cel0Objective μ A b (xBase z + w) =
        (1 / 2 : ℝ) * dist (rhs z) (WithLp.toLp 2 (A *ᵥ w)) ^ 2 +
          cel0Penalty μ A (xBase z + w) := fun z w ↦ by
    rw [cel0Objective_def]; congr 2; dsimp only [rhs]
    rw [dist_eq_norm, ← WithLp.toLp_sub, EuclideanSpace.real_norm_sq_eq,
      ← vecL2NormSq_def, ← vecL2NormSq_neg]
    congr 1; ext r; simp only [Matrix.mulVec_add, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; ring
  have hpen_xStar : cel0Penalty μ A xStar = cel0Penalty μ A (xBase zStar) :=
    cel0Penalty_eq_of_sub_and_ge_threshold A hxStar_nn (hxBase_nn zStar hzStar_mem) fun i hcol ↦ by
      by_cases hi : i ∈ I
      · left; simp [xStar, embed, hi]
      · right; have hb : xBase zStar i = u i := by simp [xBase, hi, hcol]
        exact ⟨by simp only [xStar, Pi.add_apply, hb]; linarith [hembed_nn hvStar_nn i], hb.symm.le⟩
  have hval_xStar : cel0Objective μ A b xStar = φ zStar := by
    dsimp only [xStar, φ]
    rw [hobj_eq, hpen_xStar, ← show L vStar = WithLp.toLp 2 (A *ᵥ embed vStar) from rfl,
      ← hyStar_dist]
  refine ⟨xStar, hxStar_nn, fun x hx hxin hxout ↦ ?_⟩
  let z : I → ℝ := fun j ↦ x j.1
  let v : Ic → ℝ := fun j ↦ x j.1 - xBase z j.1
  have hz_mem : z ∈ B_sub := fun j _ ↦ ⟨hx j.1, hxin j.1 j.2⟩
  have hv_nn : ∀ j : Ic, 0 ≤ v j := fun j ↦ by
    dsimp only [v]
    rw [show xBase z j.1 = if colNorm A j.1 = 0 then 0 else u j.1 by simp [xBase, j.2]]
    split_ifs with hcol <;> [linarith [hx j.1]; linarith [hxout j.1 j.2 hcol]]
  have hx_decomp : x = xBase z + embed v := by
    ext i; by_cases hi : i ∈ I <;> simp [xBase, embed, z, v, hi]
  have hpen_x : cel0Penalty μ A x = cel0Penalty μ A (xBase z) :=
    cel0Penalty_eq_of_sub_and_ge_threshold A hx (hxBase_nn z hz_mem) fun i hcol ↦ by
      by_cases hi : i ∈ I
      · left; simp [xBase, z, hi]
      · right; exact ⟨hxout i hi hcol, le_of_eq (by simp [xBase, hi, hcol]; rfl)⟩
  have hmem : L v ∈ C_eucl := ⟨v, hv_nn, rfl⟩
  have hsq_le : Metric.infDist (rhs z) C_eucl ^ 2 ≤ dist (rhs z) (L v) ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hmem) 2
  have hφ_le : φ z ≤ cel0Objective μ A b x := by
    have hobj_x : cel0Objective μ A b x =
        (1 / 2 : ℝ) * dist (rhs z) (L v) ^ 2 + cel0Penalty μ A x := by
      conv_lhs => rw [hx_decomp]
      rw [hobj_eq, ← hx_decomp]; rfl
    rw [hobj_x, hpen_x]; dsimp only [φ]; nlinarith
  exact hval_xStar.trans_le ((hzStar_min hz_mem).trans hφ_le)

/-- Unconditional global minimizer existence on `nonnegOrthant N` for `cel0Objective μ A b` with
arbitrary $A \in \mathbb{R}^{m \times N}$, $b \in \mathbb{R}^m$, and $\mu \in \mathbb{R}$ (no rank,
injectivity, or coercivity hypothesis on $A$). -/
theorem exists_isMinOn_cel0Objective_nonnegOrthant (μ : ℝ) (A : Matrix m N ℝ) (b : m → ℝ) :
    ∃ xStar ∈ nonnegOrthant N, IsMinOn (cel0Objective μ A b) (nonnegOrthant N) xStar := by
  classical
  let validSlices : Finset (Finset N) :=
    Finset.univ.filter fun I : Finset N ↦ ∀ i ∈ I, colNorm A i ≠ 0
  choose xCand hxCand_nn hxCand_min using
    fun I : validSlices ↦ exists_isMinOn_cel0_slice (μ := μ) A b I.1 (Finset.mem_filter.mp I.2).2
  obtain ⟨IStar, _, hIStar_min⟩ :=
    Finset.exists_min_image Finset.univ (fun I : validSlices ↦ cel0Objective μ A b (xCand I))
      ⟨⟨∅, by simp [validSlices]⟩, Finset.mem_univ _⟩
  refine ⟨xCand IStar, hxCand_nn IStar, fun x hx ↦ ?_⟩
  let Ix : Finset N :=
    Finset.univ.filter fun i : N ↦ colNorm A i ≠ 0 ∧ x i ≤ cel0Threshold μ (colNorm A i)
  have hIx_mem : Ix ∈ validSlices := by
    simp only [validSlices, Ix, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ hi ↦ hi.1
  exact (hIStar_min ⟨Ix, hIx_mem⟩ (Finset.mem_univ _)).trans <|
    hxCand_min ⟨Ix, hIx_mem⟩ x hx (fun i hi ↦ (Finset.mem_filter.mp hi).2.2) fun i hi hcol ↦ by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol, hlt.le⟩)

/-- Unconditional global minimizer existence on `nonnegOrthant N` for the fidelity-weighted CEL0
objective $\mu \cdot J_{\mathrm{CEL0}}(1 / \mu, A, b, x)$ at any $\mu > 0$. -/
theorem exists_isMinOn_mul_cel0Objective_one_div_nonnegOrthant {μ : ℝ} (hμ : 0 < μ)
    (A : Matrix m N ℝ) (b : m → ℝ) :
    ∃ xStar ∈ nonnegOrthant N,
      IsMinOn (fun x ↦ μ * cel0Objective (1 / μ) A b x) (nonnegOrthant N) xStar := by
  obtain ⟨xStar, hxStar_nn, hxStar_min⟩ :=
    exists_isMinOn_cel0Objective_nonnegOrthant (1 / μ) A b
  exact ⟨xStar, hxStar_nn, (isMinOn_smul_cel0Objective_iff hμ (1 / μ) A b _ xStar).mpr hxStar_min⟩

end ExistenceOnNonnegOrthant

/-! ### 4. Nonnegative weighted $\ell_1$ proximity operator -/

section ProxNonnegWeightedL1

variable {N : Type*}

/-- Closed-form proximity operator of $t \mapsto \sum_i w_i |t_i| + \iota_{\mathbb{R}_{\ge 0}^N}(t)$
with quadratic penalty parameter $\beta > 0$: $\max(0, q_i - w_i / \beta)$. -/
def proxNonnegWeightedL1 (w : N → ℝ) (β : ℝ) (q : N → ℝ) : N → ℝ :=
  fun i ↦ max 0 (q i - w i / β)

theorem proxNonnegWeightedL1_def (w : N → ℝ) (β : ℝ) (q : N → ℝ) :
    proxNonnegWeightedL1 w β q = fun i ↦ max 0 (q i - w i / β) := rfl

@[simp, grind =] theorem proxNonnegWeightedL1_apply (w : N → ℝ) (β : ℝ) (q : N → ℝ) (i : N) :
    proxNonnegWeightedL1 w β q i = max 0 (q i - w i / β) := rfl

theorem proxNonnegWeightedL1_mem_nonnegOrthant (w : N → ℝ) (β : ℝ) (q : N → ℝ) :
    proxNonnegWeightedL1 w β q ∈ nonnegOrthant N := fun _ ↦ le_max_left 0 _

theorem proxNonnegWeightedL1_eq_zero_iff (w : N → ℝ) (β : ℝ) (q : N → ℝ) (i : N) :
    proxNonnegWeightedL1 w β q i = 0 ↔ q i ≤ w i / β := by
  rw [proxNonnegWeightedL1_apply, max_eq_left_iff, sub_nonpos]

@[continuity, fun_prop]
theorem continuous_proxNonnegWeightedL1 (w : N → ℝ) (β : ℝ) :
    Continuous (proxNonnegWeightedL1 w β) :=
  continuous_pi fun i ↦ continuous_const.max ((continuous_apply i).sub continuous_const)

/-- Agreement with `Real.softThreshold` on nonnegative inputs when $w_i \ge 0$ and $\beta > 0$. -/
theorem proxNonnegWeightedL1_eq_softThreshold_of_nonneg {w : N → ℝ} {β : ℝ} {q : N → ℝ} {i : N}
    (hβ : 0 < β) (hw : 0 ≤ w i) (hq : 0 ≤ q i) :
    proxNonnegWeightedL1 w β q i = Real.softThreshold (w i / β) (q i) := by
  rw [proxNonnegWeightedL1_apply, Real.softThreshold_def, max_comm,
    max_eq_right (by linarith [div_nonneg hw hβ.le] : -q i - w i / β ≤ 0), sub_zero]

/-- On any coordinate with $q_i < -w_i / \beta$, $w_i \ge 0$, and $\beta > 0$,
`proxNonnegWeightedL1` strictly disagrees with $\max(0, |q_i| - w_i / \beta)$. -/
theorem proxNonnegWeightedL1_ne_abs_formula {w : N → ℝ} {β : ℝ} {q : N → ℝ} {i : N}
    (hw : 0 ≤ w i) (hβ : 0 < β) (hq : q i < -w i / β) :
    proxNonnegWeightedL1 w β q i ≠ max 0 (|q i| - w i / β) := by
  have hwb : 0 ≤ w i / β := div_nonneg hw hβ.le
  rw [neg_div] at hq
  have h0 : proxNonnegWeightedL1 w β q i = 0 :=
    (proxNonnegWeightedL1_eq_zero_iff w β q i).mpr (by linarith)
  have hpos : 0 < max 0 (|q i| - w i / β) := by
    rw [lt_max_iff]; right; rw [abs_of_neg (by linarith), sub_pos]; linarith
  exact h0 ▸ hpos.ne

variable [Fintype N]

/-- Firm non-expansiveness of `proxNonnegWeightedL1 w β` in squared Euclidean norm. -/
theorem vecL2NormSq_proxNonnegWeightedL1_sub_add_le (w : N → ℝ) (β : ℝ) (u v : N → ℝ) :
    vecL2NormSq (proxNonnegWeightedL1 w β u - proxNonnegWeightedL1 w β v) +
        vecL2NormSq ((u - proxNonnegWeightedL1 w β u) - (v - proxNonnegWeightedL1 w β v)) ≤
      vecL2NormSq (u - v) := by
  rw [vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, proxNonnegWeightedL1_apply]
  set a := u i - w i / β; set b := v i - w i / β; set pa := max 0 a; set pb := max 0 b
  have hprod : 0 ≤ (pa - pb) * ((a - pa) - (b - pb)) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      [rw [show pa = a from max_eq_right ha, show pb = b from max_eq_right hb];
       rw [show pa = a from max_eq_right ha, show pb = 0 from max_eq_left hb];
       rw [show pa = 0 from max_eq_left ha, show pb = b from max_eq_right hb];
       rw [show pa = 0 from max_eq_left ha, show pb = 0 from max_eq_left hb]] <;> nlinarith
  nlinarith [show (u i - pa) - (v i - pb) = (a - pa) - (b - pb) by dsimp only [a, b]; ring,
    show u i - v i = a - b by dsimp only [a, b]; ring]

private lemma scalar_proxNonnegWeightedL1_gap {w β q t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (w * max 0 (q - w / β) + (β / 2) * (max 0 (q - w / β) - q) ^ 2) +
        (β / 2) * (t - max 0 (q - w / β)) ^ 2 ≤
      w * t + (β / 2) * (t - q) ^ 2 := by
  set p : ℝ := max 0 (q - w / β)
  have hle : (p - t) * (w + β * (p - q)) ≤ 0 := by
    rcases le_total (q - w / β) 0 with hq | hq
    · rw [show p = 0 from max_eq_left hq]
      have := mul_nonpos_of_nonneg_of_nonpos hβ.le hq
      rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at this; nlinarith
    · rw [show w + β * (p - q) = 0 by
        rw [show p = q - w / β from max_eq_right hq, sub_sub_cancel_left, mul_neg,
          mul_div_cancel₀ _ hβ.ne']; ring, mul_zero]
  nlinarith

/-- Exact quadratic strong-convexity gap for `proxNonnegWeightedL1` on `nonnegOrthant N`. -/
theorem proximal_gap_proxNonnegWeightedL1 (w : N → ℝ) {β : ℝ} (hβ : 0 < β) (q : N → ℝ)
    {t : N → ℝ} (ht : t ∈ nonnegOrthant N) :
    (∑ i, w i * proxNonnegWeightedL1 w β q i +
        (β / 2) * vecL2NormSq (proxNonnegWeightedL1 w β q - q)) +
      (β / 2) * vecL2NormSq (t - proxNonnegWeightedL1 w β q) ≤
    ∑ i, w i * t i + (β / 2) * vecL2NormSq (t - q) := by
  simp only [vecL2NormSq_def, Pi.sub_apply, proxNonnegWeightedL1_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ scalar_proxNonnegWeightedL1_gap hβ (ht i)

/-- Unique global optimality of `proxNonnegWeightedL1` on `nonnegOrthant N`. -/
theorem proximal_le_forall_iff_eq_proxNonnegWeightedL1 (w : N → ℝ) {β : ℝ} (hβ : 0 < β)
    (q tStar : N → ℝ) :
    (tStar ∈ nonnegOrthant N ∧
      ∀ t ∈ nonnegOrthant N,
        ∑ i, w i * |tStar i| + (β / 2) * vecL2NormSq (tStar - q) ≤
          ∑ i, w i * |t i| + (β / 2) * vecL2NormSq (t - q)) ↔
    tStar = proxNonnegWeightedL1 w β q := by
  have habs_eq : ∀ {u : N → ℝ}, u ∈ nonnegOrthant N → ∑ i, w i * |u i| = ∑ i, w i * u i :=
    fun hu ↦ Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hu i)]
  constructor
  · rintro ⟨htStar, hmin⟩
    have hgap := proximal_gap_proxNonnegWeightedL1 w hβ q htStar
    have hle := hmin _ (proxNonnegWeightedL1_mem_nonnegOrthant w β q)
    rw [habs_eq htStar, habs_eq (proxNonnegWeightedL1_mem_nonnegOrthant w β q)] at hle
    exact sub_eq_zero.mp <| vecL2NormSq_eq_zero_iff.mp <| le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) (half_pos hβ)) (vecL2NormSq_nonneg _)
  · rintro rfl
    refine ⟨proxNonnegWeightedL1_mem_nonnegOrthant w β q, fun t ht ↦ ?_⟩
    rw [habs_eq (proxNonnegWeightedL1_mem_nonnegOrthant w β q), habs_eq ht]
    linarith [proximal_gap_proxNonnegWeightedL1 w hβ q ht,
      mul_nonneg (half_pos hβ).le (vecL2NormSq_nonneg (t - proxNonnegWeightedL1 w β q))]

end ProxNonnegWeightedL1

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

theorem not_convexOn_univ_cel0Penalty_fin1 :
    ¬ ConvexOn ℝ Set.univ (cel0Penalty 1 (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ))) :=
  not_convexOn_univ_cel0Penalty zero_lt_one ⟨0, by simp [colNorm_def]⟩

theorem not_convexOn_univ_cel0Penalty_fin2 :
    ¬ ConvexOn ℝ Set.univ (cel0Penalty 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  not_convexOn_univ_cel0Penalty zero_lt_one ⟨0, by simp [colNorm_def, Fin.sum_univ_two]⟩

/-- Singular rank-deficient $1 \times 2$ witness $A = [1, 0]$: `cel0Objective 1 A ![2]` attains its
global minimum value $1$ on `nonnegOrthant (Fin 2)` at both `![2, 0]` and `![2, 1]`. -/
theorem exists_isMinOn_cel0Objective_rankDeficient_zeroCol :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let b : Fin 1 → ℝ := fun _ ↦ 2
    ¬ Function.Injective A.mulVec ∧
      (![2, 0] : Fin 2 → ℝ) ∈ nonnegOrthant (Fin 2) ∧
      (![2, 1] : Fin 2 → ℝ) ∈ nonnegOrthant (Fin 2) ∧
      IsMinOn (cel0Objective 1 A b) (nonnegOrthant (Fin 2)) (![2, 0] : Fin 2 → ℝ) ∧
      IsMinOn (cel0Objective 1 A b) (nonnegOrthant (Fin 2)) (![2, 1] : Fin 2 → ℝ) := by
  intro A b
  have hnotinj : ¬ Function.Injective A.mulVec := fun hinj ↦ by
    have hmul : A *ᵥ (![0, 1] : Fin 2 → ℝ) = A *ᵥ (0 : Fin 2 → ℝ) := by
      ext r; fin_cases r; simp [A, Matrix.mulVec, dotProduct]
    simpa using congr_fun (hinj hmul) 1
  have heval : ∀ x : Fin 2 → ℝ,
      cel0Objective 1 A b x = (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + cel0Scalar 1 1 (x 0) := fun x ↦ by
    rw [cel0Objective_def, vecL2NormSq_def, cel0Penalty_def, Fin.sum_univ_two,
      show colNorm A 0 = 1 by simp [A, colNorm_def],
      show colNorm A 1 = 0 by simp [A, colNorm_def], cel0Scalar_zero_col, add_zero]
    simp [A, b, Matrix.mulVec, dotProduct]
  have hlb : ∀ x ∈ nonnegOrthant (Fin 2), (1 : ℝ) ≤ cel0Objective 1 A b x := fun x hx ↦ by
    rw [heval x]
    by_cases h : Real.sqrt 2 ≤ x 0
    · rw [cel0Scalar_of_ge_threshold one_ne_zero (by simpa [abs_of_nonneg (hx 0)] using h)]
      nlinarith [sq_nonneg (x 0 - 2)]
    · rw [cel0Scalar_eq_quad_of_le_threshold zero_le_one zero_lt_one
        (by simpa [abs_of_nonneg (hx 0)] using (not_le.mp h).le), abs_of_nonneg (hx 0)]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), not_le.mp h,
        show Real.sqrt 2 < 2 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hval : ∀ y : ℝ, cel0Objective 1 A b (![2, y] : Fin 2 → ℝ) = 1 := fun y ↦ by
    rw [heval]; simp only [Matrix.cons_val_zero, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
    exact cel0Scalar_of_ge_threshold one_ne_zero (by
      rw [cel0Threshold_one_right, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  exact ⟨hnotinj, fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
    fun x hx ↦ (hval 0).trans_le (hlb x hx), fun x hx ↦ (hval 1).trans_le (hlb x hx)⟩

/-- Singular rank-deficient $1 \times 2$ witness $A = [1, 1]$ with all columns nonzero. -/
theorem exists_isMinOn_cel0Objective_rankDeficient_ones (b : Fin 1 → ℝ) :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    ¬ Function.Injective A.mulVec ∧ (∀ j : Fin 2, colNorm A j ≠ 0) ∧
      ∃ xStar ∈ nonnegOrthant (Fin 2),
        IsMinOn (cel0Objective 1 A b) (nonnegOrthant (Fin 2)) xStar := by
  intro A
  refine ⟨fun hinj ↦ ?_, fun j ↦ by fin_cases j <;> simp [A, colNorm_def],
    exists_isMinOn_cel0Objective_nonnegOrthant 1 A b⟩
  have hmul : A *ᵥ (![1, -1] : Fin 2 → ℝ) = A *ᵥ (0 : Fin 2 → ℝ) := by
    ext r; fin_cases r; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simpa using congr_fun (hinj hmul) 0

/-- Concrete `Fin 2` counterexample refuting the literal $|q_i|$ proximal formula. -/
theorem proxNonnegWeightedL1_literal_abs_counterexample :
    ∃ (w q : Fin 2 → ℝ) (β : ℝ) (i : Fin 2),
      (∀ j, 0 < w j) ∧ 0 < β ∧ q i < -w i / β ∧
        proxNonnegWeightedL1 w β q i ≠ max 0 (|q i| - w i / β) ∧
        (∑ j, w j * |proxNonnegWeightedL1 w β q j| +
            (β / 2) * vecL2NormSq (proxNonnegWeightedL1 w β q - q)) <
          (∑ j, w j * |max 0 (|q j| - w j / β)| +
            (β / 2) * vecL2NormSq ((fun j ↦ max 0 (|q j| - w j / β)) - q)) := by
  let w : Fin 2 → ℝ := fun _ ↦ 1; let q : Fin 2 → ℝ := ![-2, 0]
  have hneg : q 0 < -w 0 / 1 := by simp only [w, q, Matrix.cons_val_zero]; norm_num
  refine ⟨w, q, 1, 0, fun _ ↦ zero_lt_one, zero_lt_one, hneg,
    proxNonnegWeightedL1_ne_abs_formula zero_le_one zero_lt_one hneg, ?_⟩
  simp only [vecL2NormSq_def, proxNonnegWeightedL1_apply, Fin.sum_univ_two,
    Pi.sub_apply, w, q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Witnesses

end Optimization
