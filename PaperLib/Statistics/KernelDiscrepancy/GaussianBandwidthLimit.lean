/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.KernelDiscrepancy.GaussianKernel
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Large-Bandwidth Asymptotics of the Gaussian Kernel MMD

This module establishes the fourth-order large-bandwidth limit (`σ → ∞`) of the squared Gaussian
radial basis kernel maximum mean discrepancy (`ProbabilityTheory.gaussianMmdSq`) on
`EuclideanSpace ℝ (Fin d)` for bounded-support probability measures with matching first and second
one-dimensional coordinate moments:
\[
  \lim_{\sigma \to \infty} \sigma^4\, \mathrm{MMD}_{\sqrt{2}\,\sigma}^2(\mu, \nu)
  = \sum_{1 \le i < j \le d}
      \bigl(\mathrm{Cov}_{\mu}(X_i, X_j) - \mathrm{Cov}_{\nu}(X_i, X_j)\bigr)^2.
\]
Crucially, equal one-dimensional first and second moments force all second-order (`σ⁻²`) terms and
all diagonal fourth-order (`i = j`, including third and fourth marginal moments) terms in the
Taylor expansion of `exp(-‖x - y‖² / (2σ²))` to cancel identically, leaving only the squared
off-diagonal covariance differences.

## Main declarations

- `ProbabilityTheory.tendsto_mul_pow_four_gaussianMmdSq`: fourth-order large-bandwidth limit of
  `σ ^ 4 * gaussianMmdSq (√2 * σ) μ ν` for bounded-support probability measures with equal
  one-dimensional first and second coordinate moments.
- `ProbabilityTheory.cov_sub_sq_sum_pos_of_ne`: strict positivity of the limiting off-diagonal
  covariance discrepancy whenever `μ` and `ν` differ on some coordinate pair `(i, j)` with `i < j`.
- `ProbabilityTheory.exists_prob_tendsto_mul_pow_four_gaussianMmdSq_pos`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` exhibiting bounded-support probability measures with equal first and
  second coordinate moments and strictly positive fourth-order scaling limit `4`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Auxiliary Taylor, moment, and covariance lemmas -/

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hf t).deriv]
        exact hf' t ht.le)
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem abs_exp_neg_sub_quad_taylor_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u + u ^ 2 / 2)| ≤ u ^ 3 / 6 := by
  have hexp (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hlin (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hsq (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    norm_num
  have hcub (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
    convert (hasDerivAt_pow 3 t).div_const 6 using 1
    norm_num; ring
  have h1 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.exp (-x) - (1 - x) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - (1 - x))
            (-Real.exp (-t) - (-1)) t := (hexp t).sub (hlin t)
        convert hd using 1)
      (fun t ht ↦ by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)])
  have h2 : ∀ x ≥ (0 : ℝ), 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t ↦ by
        have hl : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t :=
          (hlin t).add (hsq t)
        have hd : HasDerivAt (fun x : ℝ ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x))
            ((-1 + t) - (-Real.exp (-t))) t := hl.sub (hexp t)
        convert hd using 1; ring)
      (fun t ht ↦ h1 t ht)
  have h3 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t ↦ by
        have hp : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
            ((-1 + t) - t ^ 2 / 2) t := ((hlin t).add (hsq t)).sub (hcub t)
        have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
            (-Real.exp (-t) - ((-1 + t) - t ^ 2 / 2)) t := (hexp t).sub hp
        convert hd using 1; ring)
      (fun t ht ↦ h2 t ht)
  rw [abs_le]
  constructor <;> linarith [h2 u hu, h3 u hu]

private theorem nonneg_of_ae_mem_closedBall {d : ℕ} {R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) : 0 ≤ R := by
  by_contra hlt
  rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hlt)] at hμ
  simp [MeasureTheory.ae_iff] at hμ

private theorem integrable_bounded_cont_of_closedBall {d : ℕ} {R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_mem_Icc (-C) C hf.aemeasurable
    (by filter_upwards [hμ] with x hx; exact abs_le.mp (hC x hx))

private theorem memLp_two_coord_of_closedBall {d : ℕ} {R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ := by
  refine MemLp.of_bound
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i).aestronglyMeasurable) R ?_
  filter_upwards [hμ] with x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx

private theorem integrable_coord_of_closedBall {d : ℕ} {R : ℝ}
    {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) α :=
  (memLp_two_coord_of_closedBall hα i).integrable one_le_two

private theorem integrable_coord_sq_of_closedBall {d : ℕ} {R : ℝ}
    {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2) α := by
  refine integrable_bounded_cont_of_closedBall hα (by fun_prop) (C := R ^ 2) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le x i).trans hx) 2

private theorem integrable_centered_pow_mul {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (m : Fin d → ℝ) {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (i j : Fin d) (a b : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - m i) ^ a * (x j - m j) ^ b) α := by
  refine integrable_bounded_cont_of_closedBall hα (by fun_prop)
    (C := (R + |m i|) ^ a * (R + |m j|) ^ b) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hbd (k : Fin d) : |x k - m k| ≤ R + |m k| := by
    calc |x k - m k| ≤ |x k| + |m k| := abs_sub _ _
      _ ≤ ‖x‖ + |m k| := add_le_add (PiLp.norm_apply_le x k) le_rfl
      _ ≤ R + |m k| := add_le_add hx le_rfl
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hbd i) a)
    (pow_le_pow_left₀ (abs_nonneg _) (hbd j) b) (by positivity)
    (pow_nonneg (add_nonneg hR (abs_nonneg _)) a)

private theorem integral_centered_sq_eq {d : ℕ} {R : ℝ} (m : Fin d → ℝ)
    {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (i : Fin d) :
    ∫ x, (x i - m i) ^ 2 ∂α =
      (∫ x, (x i) ^ 2 ∂α) - 2 * m i * (∫ x, x i ∂α) + (m i) ^ 2 := by
  have h1 := integrable_coord_of_closedBall hα i
  have h2 := integrable_coord_sq_of_closedBall hα i
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (x i) ^ 2
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 2 * m i * x i
  let f₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ (m i) ^ 2
  have h12 : Integrable (fun x ↦ f₁ x - f₂ x) α := h2.sub (h1.const_mul _)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - m i) ^ 2) =
      fun x ↦ (f₁ x - f₂ x) + f₃ x := by ext x; dsimp [f₁, f₂, f₃]; ring
  rw [heq, integral_add h12 (integrable_const _), integral_sub h2 (h1.const_mul _)]
  simp [integral_const_mul]

private theorem integral_centered_mul_eq_cov {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (m : Fin d → ℝ)
    {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hm : ∀ k, ∫ x, x k ∂α = m k) (i j : Fin d) :
    ∫ x, (x i - m i) * (x j - m j) ∂α = cov[fun x ↦ x i, fun x ↦ x j; α] := by
  rw [covariance_eq_sub (memLp_two_coord_of_closedBall hα i)
    (memLp_two_coord_of_closedBall hα j)]
  have h1i := integrable_coord_of_closedBall hα i
  have h1j := integrable_coord_of_closedBall hα j
  have hij : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j) α := by
    refine integrable_bounded_cont_of_closedBall hα (by fun_prop) (C := R * R) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le x i).trans hx) ((PiLp.norm_apply_le x j).trans hx)
      (abs_nonneg _) hR
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x i * x j
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m i * x j
  let f₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ m j * x i
  let f₄ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ m i * m j
  have h12 : Integrable (fun x ↦ f₁ x - f₂ x) α := hij.sub (h1j.const_mul _)
  have h123 : Integrable (fun x ↦ (f₁ x - f₂ x) - f₃ x) α := h12.sub (h1i.const_mul _)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - m i) * (x j - m j)) =
      fun x ↦ ((f₁ x - f₂ x) - f₃ x) + f₄ x := by ext x; dsimp [f₁, f₂, f₃, f₄]; ring
  rw [heq, integral_add h123 (integrable_const _), integral_sub h12 (h1i.const_mul _),
    integral_sub hij (h1j.const_mul _)]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hm i, hm j]
  change (∫ x, x i * x j ∂α) - m i * m j - m j * m i + m i * m j =
    (∫ x, ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) *
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)) x ∂α) - m i * m j
  simp only [Pi.mul_apply]
  ring

private theorem integral_norm_sub_sq_eq {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (m q : Fin d → ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hα_mean : ∀ i, ∫ x, x i - m i ∂α = 0)
    (hα_sq : ∀ i, ∫ x, (x i - m i) ^ 2 ∂α = q i)
    (hβ_sq : ∀ i, ∫ y, (y i - m i) ^ 2 ∂β = q i) :
    ∫ y, ∫ x, ‖x - y‖ ^ 2 ∂α ∂β = ∑ i : Fin d, 2 * q i := by
  let X : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ x i - m i
  have hnorm (x y : EuclideanSpace ℝ (Fin d)) :
      ‖x - y‖ ^ 2 = ∑ i : Fin d, (X i x - X i y) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs, X]
  simp_rw [hnorm]
  have hx_int (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      Integrable (fun x ↦ (X i x - X i y) ^ 2) α := by
    have heq : (fun x ↦ (X i x - X i y) ^ 2) =
        fun x ↦ ((X i x) ^ 2 - 2 * X i y * X i x) + (X i y) ^ 2 := by ext x; ring
    have h2 : Integrable (fun x ↦ (X i x) ^ 2) α := by
      simpa [X] using integrable_centered_pow_mul hR m hα i i 2 0
    have h1 : Integrable (fun x ↦ X i x) α := by
      simpa [X] using integrable_centered_pow_mul hR m hα i i 1 0
    exact heq ▸ ((h2.sub (h1.const_mul (2 * X i y))).add (integrable_const _))
  have hinner (y : EuclideanSpace ℝ (Fin d)) :
      ∫ x, (∑ i : Fin d, (X i x - X i y) ^ 2) ∂α = ∑ i : Fin d, (q i + (X i y) ^ 2) := by
    rw [integral_finsetSum _ fun i _ ↦ hx_int y i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun x ↦ (X i x - X i y) ^ 2) =
        fun x ↦ ((X i x) ^ 2 - 2 * X i y * X i x) + (X i y) ^ 2 := by ext x; ring
    have h2 : Integrable (fun x ↦ (X i x) ^ 2) α := by
      simpa [X] using integrable_centered_pow_mul hR m hα i i 2 0
    have h1 : Integrable (fun x ↦ X i x) α := by
      simpa [X] using integrable_centered_pow_mul hR m hα i i 1 0
    have h12 : Integrable (fun x ↦ (X i x) ^ 2 - 2 * X i y * X i x) α :=
      h2.sub (h1.const_mul _)
    rw [heq, integral_add h12 (integrable_const _), integral_sub h2 (h1.const_mul _)]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      X, hα_mean i, hα_sq i, mul_zero, sub_zero]
  simp_rw [hinner]
  have hy_int (i : Fin d) : Integrable (fun y ↦ q i + (X i y) ^ 2) β :=
    (integrable_const (q i)).add (by simpa [X] using integrable_centered_pow_mul hR m hβ i i 2 0)
  rw [integral_finsetSum _ fun i _ ↦ hy_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (integrable_const (q i))
    (by simpa [X] using integrable_centered_pow_mul hR m hβ i i 2 0)]
  simp [X, hβ_sq i, two_mul]

private theorem integral_norm_sub_pow_four_term {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (m q : Fin d → ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hα_mean : ∀ i, ∫ x, x i - m i ∂α = 0) (hβ_mean : ∀ i, ∫ y, y i - m i ∂β = 0)
    (hα_sq : ∀ i, ∫ x, (x i - m i) ^ 2 ∂α = q i)
    (hβ_sq : ∀ i, ∫ y, (y i - m i) ^ 2 ∂β = q i)
    (hα_m : ∀ k, ∫ x, x k ∂α = m k) (hβ_m : ∀ k, ∫ y, y k ∂β = m k) (i j : Fin d) :
    Integrable (fun y ↦ ∫ x, ((x i - m i) - (y i - m i)) ^ 2 *
        ((x j - m j) - (y j - m j)) ^ 2 ∂α) β ∧
      ∫ y, ∫ x, ((x i - m i) - (y i - m i)) ^ 2 *
          ((x j - m j) - (y j - m j)) ^ 2 ∂α ∂β =
        (∫ x, (x i - m i) ^ 2 * (x j - m j) ^ 2 ∂α) +
          (∫ y, (y i - m i) ^ 2 * (y j - m j) ^ 2 ∂β) +
          2 * q i * q j +
          4 * cov[fun x ↦ x i, fun x ↦ x j; α] * cov[fun x ↦ x i, fun x ↦ x j; β] := by
  let X : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ x k - m k
  let cα := cov[fun x ↦ x i, fun x ↦ x j; α]
  let cβ := cov[fun x ↦ x i, fun x ↦ x j; β]
  have hinner_x (y : EuclideanSpace ℝ (Fin d)) :
      ∫ x, (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2 ∂α =
        (∫ x, (X i x) ^ 2 * (X j x) ^ 2 ∂α) + (X i y) ^ 2 * (X j y) ^ 2 +
          q i * (X j y) ^ 2 + q j * (X i y) ^ 2 + 4 * cα * (X i y * X j y) -
          2 * (∫ x, (X i x) ^ 2 * X j x ∂α) * X j y -
          2 * (∫ x, X i x * (X j x) ^ 2 ∂α) * X i y := by
    let t₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (X i x) ^ 2 * (X j x) ^ 2
    let t₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ (X i y) ^ 2 * (X j y) ^ 2
    let t₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (X j y) ^ 2 * (X i x) ^ 2
    let t₄ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (X i y) ^ 2 * (X j x) ^ 2
    let t₅ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (4 * (X i y * X j y)) * (X i x * X j x)
    let t₆ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 * X j y) * ((X i x) ^ 2 * X j x)
    let t₇ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 * X i y) * (X i x * (X j x) ^ 2)
    let t₈ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 * (X i y * (X j y) ^ 2)) * X i x
    let t₉ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 * ((X i y) ^ 2 * X j y)) * X j x
    have ht₁ : Integrable t₁ α := integrable_centered_pow_mul hR m hα i j 2 2
    have ht₂ : Integrable t₂ α := integrable_const _
    have ht₃ : Integrable t₃ α := by
      simpa [t₃, X] using (integrable_centered_pow_mul hR m hα i j 2 0).const_mul ((X j y) ^ 2)
    have ht₄ : Integrable t₄ α := by
      simpa [t₄, X] using (integrable_centered_pow_mul hR m hα i j 0 2).const_mul ((X i y) ^ 2)
    have ht₅ : Integrable t₅ α := by
      simpa [t₅, X] using
        (integrable_centered_pow_mul hR m hα i j 1 1).const_mul (4 * (X i y * X j y))
    have ht₆ : Integrable t₆ α := by
      simpa [t₆, X] using (integrable_centered_pow_mul hR m hα i j 2 1).const_mul (2 * X j y)
    have ht₇ : Integrable t₇ α := by
      simpa [t₇, X] using (integrable_centered_pow_mul hR m hα i j 1 2).const_mul (2 * X i y)
    have ht₈ : Integrable t₈ α := by
      simpa [t₈, X] using
        (integrable_centered_pow_mul hR m hα i j 1 0).const_mul (2 * (X i y * (X j y) ^ 2))
    have ht₉ : Integrable t₉ α := by
      simpa [t₉, X] using
        (integrable_centered_pow_mul hR m hα i j 0 1).const_mul (2 * ((X i y) ^ 2 * X j y))
    have hs₂ : Integrable (fun x ↦ t₁ x + t₂ x) α := ht₁.add ht₂
    have hs₃ : Integrable (fun x ↦ (t₁ x + t₂ x) + t₃ x) α := hs₂.add ht₃
    have hs₄ : Integrable (fun x ↦ ((t₁ x + t₂ x) + t₃ x) + t₄ x) α := hs₃.add ht₄
    have hs₅ : Integrable (fun x ↦ (((t₁ x + t₂ x) + t₃ x) + t₄ x) + t₅ x) α := hs₄.add ht₅
    have hs₆ : Integrable (fun x ↦ ((((t₁ x + t₂ x) + t₃ x) + t₄ x) + t₅ x) - t₆ x) α :=
      hs₅.sub ht₆
    have hs₇ : Integrable (fun x ↦ (((((t₁ x + t₂ x) + t₃ x) + t₄ x) + t₅ x) - t₆ x) - t₇ x) α :=
      hs₆.sub ht₇
    have hs₈ : Integrable
        (fun x ↦ ((((((t₁ x + t₂ x) + t₃ x) + t₄ x) + t₅ x) - t₆ x) - t₇ x) - t₈ x) α :=
      hs₇.sub ht₈
    have heq : (fun x ↦ (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2) =
        fun x ↦ (((((((t₁ x + t₂ x) + t₃ x) + t₄ x) + t₅ x) - t₆ x) - t₇ x) - t₈ x) - t₉ x := by
      ext x; dsimp [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉]; ring
    rw [heq, integral_sub hs₈ ht₉, integral_sub hs₇ ht₈, integral_sub hs₆ ht₇,
      integral_sub hs₅ ht₆, integral_add hs₄ ht₅, integral_add hs₃ ht₄,
      integral_add hs₂ ht₃, integral_add ht₁ ht₂]
    simp only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, X, hα_sq i, hα_sq j, hα_mean i, hα_mean j,
      mul_zero, sub_zero, integral_centered_mul_eq_cov hR m hα hα_m i j]
    dsimp [cα]; ring
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ∫ x, (X i x) ^ 2 * (X j x) ^ 2 ∂α
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (X i y) ^ 2 * (X j y) ^ 2
  let u₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q i * (X j y) ^ 2
  let u₄ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q j * (X i y) ^ 2
  let u₅ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (4 * cα) * (X i y * X j y)
  let u₆ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (2 * ∫ x, (X i x) ^ 2 * X j x ∂α) * X j y
  let u₇ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (2 * ∫ x, X i x * (X j x) ^ 2 ∂α) * X i y
  have hu₁ : Integrable u₁ β := integrable_const _
  have hu₂ : Integrable u₂ β := integrable_centered_pow_mul hR m hβ i j 2 2
  have hu₃ : Integrable u₃ β := by
    simpa [u₃, X] using (integrable_centered_pow_mul hR m hβ i j 0 2).const_mul (q i)
  have hu₄ : Integrable u₄ β := by
    simpa [u₄, X] using (integrable_centered_pow_mul hR m hβ i j 2 0).const_mul (q j)
  have hu₅ : Integrable u₅ β := by
    simpa [u₅, X] using (integrable_centered_pow_mul hR m hβ i j 1 1).const_mul (4 * cα)
  have hu₆ : Integrable u₆ β := by
    simpa [u₆, X] using
      (integrable_centered_pow_mul hR m hβ i j 0 1).const_mul (2 * ∫ x, (X i x) ^ 2 * X j x ∂α)
  have hu₇ : Integrable u₇ β := by
    simpa [u₇, X] using
      (integrable_centered_pow_mul hR m hβ i j 1 0).const_mul (2 * ∫ x, X i x * (X j x) ^ 2 ∂α)
  have vs₂ : Integrable (fun y ↦ u₁ y + u₂ y) β := hu₁.add hu₂
  have vs₃ : Integrable (fun y ↦ (u₁ y + u₂ y) + u₃ y) β := vs₂.add hu₃
  have vs₄ : Integrable (fun y ↦ ((u₁ y + u₂ y) + u₃ y) + u₄ y) β := vs₃.add hu₄
  have vs₅ : Integrable (fun y ↦ (((u₁ y + u₂ y) + u₃ y) + u₄ y) + u₅ y) β := vs₄.add hu₅
  have vs₆ : Integrable (fun y ↦ ((((u₁ y + u₂ y) + u₃ y) + u₄ y) + u₅ y) - u₆ y) β :=
    vs₅.sub hu₆
  have vs₇ : Integrable (fun y ↦ (((((u₁ y + u₂ y) + u₃ y) + u₄ y) + u₅ y) - u₆ y) - u₇ y) β :=
    vs₆.sub hu₇
  have heq_y : (fun y ↦ ∫ x, (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2 ∂α) =
      fun y ↦ (((((u₁ y + u₂ y) + u₃ y) + u₄ y) + u₅ y) - u₆ y) - u₇ y := by
    ext y; rw [hinner_x y]
  refine ⟨heq_y ▸ vs₇, ?_⟩
  rw [heq_y, integral_sub vs₆ hu₇, integral_sub vs₅ hu₆, integral_add vs₄ hu₅,
    integral_add vs₃ hu₄, integral_add vs₂ hu₃, integral_add hu₁ hu₂]
  simp only [u₁, u₂, u₃, u₄, u₅, u₆, u₇, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, X, hβ_sq i, hβ_sq j, hβ_mean i, hβ_mean j, mul_zero, sub_zero,
    integral_centered_mul_eq_cov hR m hβ hβ_m i j]
  dsimp [cα, cβ]; ring

private theorem integral_norm_sub_pow_four_eq {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (m q : Fin d → ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hα_mean : ∀ i, ∫ x, x i - m i ∂α = 0) (hβ_mean : ∀ i, ∫ y, y i - m i ∂β = 0)
    (hα_sq : ∀ i, ∫ x, (x i - m i) ^ 2 ∂α = q i)
    (hβ_sq : ∀ i, ∫ y, (y i - m i) ^ 2 ∂β = q i)
    (hα_m : ∀ k, ∫ x, x k ∂α = m k) (hβ_m : ∀ k, ∫ y, y k ∂β = m k) :
    ∫ y, ∫ x, ‖x - y‖ ^ 4 ∂α ∂β =
      ∑ i : Fin d, ∑ j : Fin d,
        ((∫ x, (x i - m i) ^ 2 * (x j - m j) ^ 2 ∂α) +
          (∫ y, (y i - m i) ^ 2 * (y j - m j) ^ 2 ∂β) +
          2 * q i * q j +
          4 * cov[fun x ↦ x i, fun x ↦ x j; α] * cov[fun x ↦ x i, fun x ↦ x j; β]) := by
  let X : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ x k - m k
  have hnorm4 (x y : EuclideanSpace ℝ (Fin d)) :
      ‖x - y‖ ^ 4 = ∑ i : Fin d, ∑ j : Fin d, (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2 := by
    rw [show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
    have hcoord (k : Fin d) : ‖(x - y) k‖ ^ 2 = (X k x - X k y) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs, X]
    simp_rw [hcoord, sq, Finset.sum_mul, Finset.mul_sum]
  have hterm_int (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      Integrable (fun x ↦ (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2) α := by
    refine integrable_bounded_cont_of_closedBall hα (by fun_prop)
      (C := (R + |m i| + |X i y|) ^ 2 * (R + |m j| + |X j y|) ^ 2) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hbd (k : Fin d) : |X k x| ≤ R + |m k| := by
      calc |x k - m k| ≤ |x k| + |m k| := abs_sub _ _
        _ ≤ ‖x‖ + |m k| := add_le_add (PiLp.norm_apply_le x k) le_rfl
        _ ≤ R + |m k| := add_le_add hx le_rfl
    have hi : |X i x - X i y| ≤ R + |m i| + |X i y| :=
      (abs_sub _ _).trans (add_le_add (hbd i) le_rfl)
    have hj : |X j x - X j y| ≤ R + |m j| + |X j y| :=
      (abs_sub _ _).trans (add_le_add (hbd j) le_rfl)
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi 2)
      (pow_le_pow_left₀ (abs_nonneg _) hj 2) (by positivity) (by positivity)
  have houter (i j : Fin d) :=
    integral_norm_sub_pow_four_term hR m q α β hα hβ hα_mean hβ_mean hα_sq hβ_sq hα_m hβ_m i j
  simp_rw [hnorm4]
  have hinner_sum (y : EuclideanSpace ℝ (Fin d)) :
      ∫ x, (∑ i : Fin d, ∑ j : Fin d, (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2) ∂α =
        ∑ i : Fin d, ∑ j : Fin d, ∫ x, (X i x - X i y) ^ 2 * (X j x - X j y) ^ 2 ∂α := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int y i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int y i j
  simp_rw [hinner_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (houter i j).1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (houter i j).1]
  exact Finset.sum_congr rfl fun j _ ↦ (houter i j).2

private theorem sum_sum_eq_two_mul_sum_Ioi {d : ℕ} (M : Fin d → Fin d → ℝ)
    (hdiag : ∀ i, M i i = 0) (hsym : ∀ i j, M i j = M j i) :
    ∑ i : Fin d, ∑ j : Fin d, M i j = 2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, M i j := by
  have hsplit (i : Fin d) :
      ∑ j : Fin d, M i j = (∑ j ∈ Finset.Iio i, M i j) + M i i + (∑ j ∈ Finset.Ioi i, M i j) := by
    have h1 : ∑ j : Fin d, M i j =
        (∑ j : Fin d, if j < i then M i j else 0) +
          (M i i + ∑ j : Fin d, if i < j then M i j else 0) := by
      have hterm (j : Fin d) :
          M i j = (if j < i then M i j else 0) +
            ((if j = i then M i j else 0) + (if i < j then M i j else 0)) := by
        rcases lt_trichotomy j i with h | rfl | h
        · have hne : j ≠ i := h.ne
          have hn : ¬i < j := not_lt.mpr h.le
          simp [h, hne, hn]
        · have hn : ¬j < j := lt_irrefl j
          simp only [hn, ite_false, ite_true, zero_add, add_zero]
        · have hne : j ≠ i := h.ne'
          have hn : ¬j < i := not_lt.mpr h.le
          simp [h, hne, hn]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    have hlo : ∑ j ∈ Finset.Iio i, M i j = ∑ j : Fin d, if j < i then M i j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_Iio, Finset.mem_filter,
        Finset.mem_univ, true_and]) fun _ _ ↦ rfl
    have hhi : ∑ j ∈ Finset.Ioi i, M i j = ∑ j : Fin d, if i < j then M i j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_Ioi, Finset.mem_filter,
        Finset.mem_univ, true_and]) fun _ _ ↦ rfl
    rw [h1, hlo, hhi]; ring
  simp_rw [hsplit, hdiag, add_zero, Finset.sum_add_distrib]
  have hlower : ∑ i : Fin d, ∑ j ∈ Finset.Iio i, M i j =
      ∑ j : Fin d, ∑ i ∈ Finset.Ioi j, M j i := by
    calc ∑ i : Fin d, ∑ j ∈ Finset.Iio i, M i j
        = ∑ i : Fin d, ∑ j : Fin d, if j < i then M i j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp only [Finset.mem_Iio, Finset.mem_filter,
            Finset.mem_univ, true_and]) fun _ _ ↦ rfl
      _ = ∑ j : Fin d, ∑ i : Fin d, if j < i then M i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin d, ∑ i ∈ Finset.Ioi j, M j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext i; simp only [Finset.mem_Ioi, Finset.mem_filter,
            Finset.mem_univ, true_and]) fun i _ ↦ hsym i j
  rw [hlower]; ring

private theorem integrable_prod_norm_sub_pow_closedBall {d : ℕ} {R : ℝ}
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖ ^ k) (β.prod α) := by
  refine Integrable.of_mem_Icc (-(2 * R) ^ k) ((2 * R) ^ k)
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖ ^ k).aemeasurable ?_
  have hmem : ∀ᵐ p ∂(β.prod α), p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∧
      p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_closedBall.preimage measurable_fst).inter
        (measurableSet_closedBall.preimage measurable_snd))).mpr
      (by filter_upwards [hβ] with y hy; filter_upwards [hα] with x hx; exact ⟨hy, hx⟩)
  filter_upwards [hmem] with p ⟨hp1, hp2⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp1 hp2
  have hd : ‖p.2 - p.1‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have h2R : 0 ≤ 2 * R := (norm_nonneg (p.2 - p.1)).trans hd
  exact ⟨by linarith [pow_nonneg (norm_nonneg (p.2 - p.1)) k, pow_nonneg h2R k],
    pow_le_pow_left₀ (norm_nonneg _) hd k⟩

private theorem abs_double_integral_gaussianKernel_sub_taylor_le {d : ℕ} {R σ : ℝ} (hσ : 0 < σ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    |(∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂α ∂β) -
        (1 - (2 * σ ^ 2)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂α ∂β) +
          (8 * σ ^ 4)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂α ∂β))| ≤
      (4 / 3 : ℝ) * R ^ 6 / σ ^ 6 := by
  have hk_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.gaussianKernel (√2 * σ) p.2 p.1) := by
    simp_rw [RKHS.gaussianKernel_def]
    fun_prop
  have hk : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.gaussianKernel (√2 * σ) p.2 p.1) (β.prod α) :=
    Integrable.of_bound hk_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (RKHS.gaussianKernel_pos _ _ _).le]
        exact RKHS.gaussianKernel_le_one _ _ _)
  have h2 := integrable_prod_norm_sub_pow_closedBall α β hα hβ 2
  have h4 := integrable_prod_norm_sub_pow_closedBall α β hα hβ 4
  let P₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let P₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (2 * σ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2
  let P₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (8 * σ ^ 4)⁻¹ * ‖p.2 - p.1‖ ^ 4
  let P : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (P₁ p - P₂ p) + P₃ p
  have hP12 : Integrable (fun p ↦ P₁ p - P₂ p) (β.prod α) :=
    (integrable_const 1).sub (h2.const_mul _)
  have hP_int : Integrable P (β.prod α) := hP12.add (h4.const_mul _)
  have hP_eq : ∫ p, P p ∂(β.prod α) =
      1 - (2 * σ ^ 2)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂α ∂β) +
        (8 * σ ^ 4)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂α ∂β) := by
    dsimp [P]
    rw [integral_add hP12 (h4.const_mul _),
      integral_sub (integrable_const 1) (h2.const_mul _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_prod _ h2, integral_prod _ h4]
  rw [← integral_prod _ hk, ← hP_eq, ← integral_sub hk hP_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmem : ∀ᵐ p ∂(β.prod α), p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∧
      p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_closedBall.preimage measurable_fst).inter
        (measurableSet_closedBall.preimage measurable_snd))).mpr
      (by filter_upwards [hβ] with y hy; filter_upwards [hα] with x hx; exact ⟨hy, hx⟩)
  have hmono : ∫ p, ‖RKHS.gaussianKernel (√2 * σ) p.2 p.1 - P p‖ ∂(β.prod α) ≤
      ∫ _, ((4 / 3 : ℝ) * R ^ 6 / σ ^ 6) ∂(β.prod α) := by
    refine integral_mono_ae (hk.sub hP_int).norm (integrable_const _) ?_
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hp1 hp2
    have hdist : ‖p.2 - p.1‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, RKHS.gaussianKernel_def,
      show (√2 * σ) ^ 2 = 2 * σ ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two]]
    let u := ‖p.2 - p.1‖ ^ 2 / (2 * σ ^ 2)
    have hker_u : -(1 / (2 * σ ^ 2)) * ‖p.2 - p.1‖ ^ 2 = -u := by dsimp [u]; ring
    have hP_u : P p = 1 - u + u ^ 2 / 2 := by dsimp [P, P₁, P₂, P₃, u]; ring
    rw [hker_u, hP_u]
    refine (abs_exp_neg_sub_quad_taylor_le (by positivity)).trans ?_
    have hpow6 : ‖p.2 - p.1‖ ^ 6 ≤ (2 * R) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hdist 6
    calc u ^ 3 / 6 = ‖p.2 - p.1‖ ^ 6 / (48 * σ ^ 6) := by dsimp [u]; ring
      _ ≤ (2 * R) ^ 6 / (48 * σ ^ 6) := div_le_div_of_nonneg_right hpow6 (by positivity)
      _ = (4 / 3 : ℝ) * R ^ 6 / σ ^ 6 := by ring
  simpa using hmono

/-! ### Main large-bandwidth limit theorem -/

/-- Large-bandwidth limit (`σ → ∞`) of the fourth-order rescaled squared Gaussian MMD:
for Borel probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)` supported a.e. in
`Metric.closedBall 0 R` with equal first and second coordinate moments,
`σ ^ 4 * gaussianMmdSq (√2 * σ) μ ν` converges as `σ → ∞` to
`∑ i : Fin d, ∑ j ∈ Finset.Ioi i,`
`(cov[fun x ↦ x i, fun x ↦ x j; μ] - cov[fun x ↦ x i, fun x ↦ x j; ν]) ^ 2`. -/
theorem tendsto_mul_pow_four_gaussianMmdSq {d : ℕ} {R : ℝ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hν : ∀ᵐ y ∂ν, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hm1 : ∀ i : Fin d, ∫ x, x i ∂μ = ∫ x, x i ∂ν)
    (hm2 : ∀ i : Fin d, ∫ x, (x i) ^ 2 ∂μ = ∫ x, (x i) ^ 2 ∂ν) :
    Tendsto (fun σ : ℝ ↦ σ ^ 4 * gaussianMmdSq (√2 * σ) μ ν) atTop
      (𝓝 (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        (cov[fun x ↦ x i, fun x ↦ x j; μ] - cov[fun x ↦ x i, fun x ↦ x j; ν]) ^ 2)) := by
  have hR : 0 ≤ R := nonneg_of_ae_mem_closedBall hμ
  let m : Fin d → ℝ := fun i ↦ ∫ x, x i ∂μ
  let q : Fin d → ℝ := fun i ↦ ∫ x, (x i - m i) ^ 2 ∂μ
  have h1μ : ∀ i, ∫ x, x i - m i ∂μ = 0 := fun i ↦ by
    simp only [integral_sub (integrable_coord_of_closedBall hμ i) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, m, sub_self]
  have h1ν : ∀ i, ∫ x, x i - m i ∂ν = 0 := fun i ↦ by
    simp only [integral_sub (integrable_coord_of_closedBall hν i) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, m, hm1 i, sub_self]
  have h2eq (i : Fin d) : ∫ x, (x i - m i) ^ 2 ∂ν = q i := by
    dsimp [q]
    rw [integral_centered_sq_eq m hμ i, integral_centered_sq_eq m hν i, hm1 i, hm2 i]
  have hQ_mm := integral_norm_sub_sq_eq hR m q μ μ hμ hμ h1μ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hQ_mn := integral_norm_sub_sq_eq hR m q μ ν hμ hν h1μ (fun _ ↦ rfl) h2eq
  have hQ_nn := integral_norm_sub_sq_eq hR m q ν ν hν hν h1ν h2eq h2eq
  have hF_mm := integral_norm_sub_pow_four_eq hR m q μ μ hμ hμ h1μ h1μ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hF_mn := integral_norm_sub_pow_four_eq hR m q μ ν hμ hν h1μ h1ν
    (fun _ ↦ rfl) h2eq (fun _ ↦ rfl) (fun k ↦ (hm1 k).symm)
  have hF_nn := integral_norm_sub_pow_four_eq hR m q ν ν hν hν h1ν h1ν
    h2eq h2eq (fun k ↦ (hm1 k).symm) (fun k ↦ (hm1 k).symm)
  let c_cov (α : Measure (EuclideanSpace ℝ (Fin d))) (i j : Fin d) : ℝ :=
    cov[fun x ↦ x i, fun x ↦ x j; α]
  let T := ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (c_cov μ i j - c_cov ν i j) ^ 2
  have hF_diff : (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂μ) -
      2 * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂ν) +
      (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂ν ∂ν) = 8 * T := by
    rw [hF_mm, hF_mn, hF_nn]
    have hrow (i : Fin d) :
        (∑ j : Fin d, ((∫ x, (x i - m i) ^ 2 * (x j - m j) ^ 2 ∂μ) +
            (∫ y, (y i - m i) ^ 2 * (y j - m j) ^ 2 ∂μ) +
            2 * q i * q j + 4 * c_cov μ i j * c_cov μ i j)) -
          2 * (∑ j : Fin d, ((∫ x, (x i - m i) ^ 2 * (x j - m j) ^ 2 ∂μ) +
            (∫ y, (y i - m i) ^ 2 * (y j - m j) ^ 2 ∂ν) +
            2 * q i * q j + 4 * c_cov μ i j * c_cov ν i j)) +
          ∑ j : Fin d, ((∫ x, (x i - m i) ^ 2 * (x j - m j) ^ 2 ∂ν) +
            (∫ y, (y i - m i) ^ 2 * (y j - m j) ^ 2 ∂ν) +
            2 * q i * q j + 4 * c_cov ν i j * c_cov ν i j) =
        ∑ j : Fin d, 4 * (c_cov μ i j - c_cov ν i j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin d, (((∑ j : Fin d, _) - 2 * ∑ j : Fin d, _) + ∑ j : Fin d, _) =
        ∑ i : Fin d, ∑ j : Fin d, 4 * (c_cov μ i j - c_cov ν i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ hrow i
    have hdiag (i : Fin d) : (c_cov μ i i - c_cov ν i i) ^ 2 = 0 := by
      have heq : c_cov μ i i = c_cov ν i i := by
        dsimp [c_cov]
        rw [← integral_centered_mul_eq_cov hR m hμ (fun _ ↦ rfl) i i,
          ← integral_centered_mul_eq_cov hR m hν (fun k ↦ (hm1 k).symm) i i]
        simp_rw [← sq]
        exact (h2eq i).symm
      simp [heq]
    have hsym (i j : Fin d) :
        (c_cov μ i j - c_cov ν i j) ^ 2 = (c_cov μ j i - c_cov ν j i) ^ 2 := by
      dsimp [c_cov]
      rw [covariance_comm (μ := μ), covariance_comm (μ := ν)]
    have hfinal := sum_sum_eq_two_mul_sum_Ioi
      (fun i j ↦ (c_cov μ i j - c_cov ν i j) ^ 2) hdiag hsym
    calc ∑ i : Fin d, (((∑ j : Fin d, _) - 2 * ∑ j : Fin d, _) + ∑ j : Fin d, _)
        = ∑ i : Fin d, ∑ j : Fin d, 4 * (c_cov μ i j - c_cov ν i j) ^ 2 := hsum
      _ = 4 * ∑ i : Fin d, ∑ j : Fin d, (c_cov μ i j - c_cov ν i j) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = 8 * T := by rw [hfinal]; dsimp [T]; ring
  have hbound (σ : ℝ) (hσ : 0 < σ) :
      |σ ^ 4 * gaussianMmdSq (√2 * σ) μ ν - T| ≤ (16 / 3 : ℝ) * R ^ 6 / σ ^ 2 := by
    have hE1 := abs_double_integral_gaussianKernel_sub_taylor_le hσ μ μ hμ hμ
    have hE2 := abs_double_integral_gaussianKernel_sub_taylor_le hσ μ ν hμ hν
    have hE3 := abs_double_integral_gaussianKernel_sub_taylor_le hσ ν ν hν hν
    rw [gaussianMmdSq_eq_double_integral (√2 * σ) μ ν]
    set I₁ := ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μ ∂μ
    set I₂ := ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μ ∂ν
    set I₃ := ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂ν ∂ν
    set P₁ := 1 - (2 * σ ^ 2)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂μ) +
      (8 * σ ^ 4)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂μ)
    set P₂ := 1 - (2 * σ ^ 2)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂ν) +
      (8 * σ ^ 4)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂ν)
    set P₃ := 1 - (2 * σ ^ 2)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂ν ∂ν) +
      (8 * σ ^ 4)⁻¹ * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂ν ∂ν)
    have hP_eq : P₁ - 2 * P₂ + P₃ = T / σ ^ 4 := by
      dsimp [P₁, P₂, P₃]
      have hQ0 : (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂μ) - 2 * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂ν) +
          (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂ν ∂ν) = 0 := by rw [hQ_mm, hQ_mn, hQ_nn]; ring
      calc P₁ - 2 * P₂ + P₃
          = -(2 * σ ^ 2)⁻¹ * ((∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂μ) -
              2 * (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂μ ∂ν) + (∫ y, ∫ x, ‖x - y‖ ^ 2 ∂ν ∂ν)) +
            (8 * σ ^ 4)⁻¹ * ((∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂μ) -
              2 * (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂μ ∂ν) + (∫ y, ∫ x, ‖x - y‖ ^ 4 ∂ν ∂ν)) := by ring
        _ = (8 * σ ^ 4)⁻¹ * (8 * T) := by rw [hQ0, hF_diff]; ring
        _ = T / σ ^ 4 := by field_simp
    have hcomb : |(I₁ - 2 * I₂ + I₃) - T / σ ^ 4| ≤ (16 / 3 : ℝ) * R ^ 6 / σ ^ 6 := by
      rw [← hP_eq]
      have heq : (I₁ - 2 * I₂ + I₃) - (P₁ - 2 * P₂ + P₃) =
          (I₁ - P₁) + -(2 * (I₂ - P₂)) + (I₃ - P₃) := by ring
      rw [heq]
      have ha := abs_add_le ((I₁ - P₁) + -(2 * (I₂ - P₂))) (I₃ - P₃)
      have hb := abs_add_le (I₁ - P₁) (-(2 * (I₂ - P₂)))
      have hc : |-(2 * (I₂ - P₂))| = 2 * |I₂ - P₂| := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]
      have h16 : 4 * ((4 / 3 : ℝ) * R ^ 6 / σ ^ 6) = (16 / 3 : ℝ) * R ^ 6 / σ ^ 6 := by ring
      linarith
    have hmul : |σ ^ 4 * (I₁ - 2 * I₂ + I₃) - T| = σ ^ 4 * |(I₁ - 2 * I₂ + I₃) - T / σ ^ 4| := by
      rw [show σ ^ 4 * (I₁ - 2 * I₂ + I₃) - T = σ ^ 4 * ((I₁ - 2 * I₂ + I₃) - T / σ ^ 4)
          by field_simp, abs_mul, abs_of_nonneg (pow_nonneg hσ.le 4)]
    rw [hmul]
    calc σ ^ 4 * |(I₁ - 2 * I₂ + I₃) - T / σ ^ 4|
        ≤ σ ^ 4 * ((16 / 3 : ℝ) * R ^ 6 / σ ^ 6) :=
          mul_le_mul_of_nonneg_left hcomb (pow_nonneg hσ.le 4)
      _ = (16 / 3 : ℝ) * R ^ 6 / σ ^ 2 := by field_simp
  have hzero : Tendsto (fun σ : ℝ ↦ (16 / 3 : ℝ) * R ^ 6 / σ ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa [div_eq_mul_inv] using hinv.const_mul ((16 / 3 : ℝ) * R ^ 6)
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hzero ε hε
  refine ⟨max N₀ 1, fun σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right N₀ 1) hσ)
  have hN : N₀ ≤ σ := le_trans (le_max_left N₀ 1) hσ
  have hbound_σ := hbound σ hσ_pos
  have hN₀_σ := hN₀ σ hN
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (by positivity) (sq_nonneg σ))] at hN₀_σ
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound_σ hN₀_σ

/-- Strict positivity of the limiting off-diagonal covariance discrepancy whenever two Borel
measures on `EuclideanSpace ℝ (Fin d)` have distinct covariances on some coordinate pair `i < j`.
-/
theorem cov_sub_sq_sum_pos_of_ne {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hcov : ∃ i j : Fin d, i < j ∧
      cov[fun x ↦ x i, fun x ↦ x j; μ] ≠ cov[fun x ↦ x i, fun x ↦ x j; ν]) :
    0 < ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
      (cov[fun x ↦ x i, fun x ↦ x j; μ] - cov[fun x ↦ x i, fun x ↦ x j; ν]) ^ 2 := by
  obtain ⟨i₀, j₀, hij, hne⟩ := hcov
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
  refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_Ioi.mpr hij, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩⟩

/-- Non-vacuity witness for `tendsto_mul_pow_four_gaussianMmdSq`: on `EuclideanSpace ℝ (Fin 2)`
there exist bounded-support probability measures `μ, ν` sharing identical first and second
one-dimensional coordinate moments (`0` and `1`, respectively) whose rescaled squared Gaussian MMD
converges to a strictly positive limit (`L = 4 > 0`). -/
theorem exists_prob_tendsto_mul_pow_four_gaussianMmdSq_pos :
    ∃ (R : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν) (L : ℝ),
      (∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      (∀ᵐ y ∂ν, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      (∀ i : Fin 2, ∫ x, x i ∂μ = ∫ x, x i ∂ν) ∧
      (∀ i : Fin 2, ∫ x, (x i) ^ 2 ∂μ = ∫ x, (x i) ^ 2 ∂ν) ∧
      0 < L ∧
      Tendsto (fun σ : ℝ ↦ σ ^ 4 * gaussianMmdSq (√2 * σ) μ ν) atTop (𝓝 L) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (fun _ ↦ 1)
  let e₂ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (fun _ ↦ -1)
  let e₃ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (fun i ↦ if i = 0 then 1 else -1)
  let e₄ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (fun i ↦ if i = 0 then -1 else 1)
  let half : ENNReal := 2⁻¹
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := half • Measure.dirac e₁ + half • Measure.dirac e₂
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := half • Measure.dirac e₃ + half • Measure.dirac e₄
  have hprob_pair (a b : EuclideanSpace ℝ (Fin 2)) :
      IsProbabilityMeasure (half • Measure.dirac a + half • Measure.dirac b) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
      (Set.mem_univ _), mul_one, half]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hprobμ : IsProbabilityMeasure μ := hprob_pair e₁ e₂
  have hprobν : IsProbabilityMeasure ν := hprob_pair e₃ e₄
  have hball (v : EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin 2, |v i| ≤ 1) :
      v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsq (i : Fin 2) : ‖v i‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]
      nlinarith [hv i, abs_nonneg (v i)]
    calc ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hsq i
      _ = 2 := by simp
      _ ≤ 2 ^ 2 := by norm_num
  have hae_pair (a b : EuclideanSpace ℝ (Fin 2))
      (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
      ∀ᵐ x ∂(half • Measure.dirac a + half • Measure.dirac b),
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    have ha2 : ‖a‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball a ha
    have hb2 : ‖b‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball b hb
    rw [MeasureTheory.ae_iff]
    simp [add_apply, smul_apply, ha2, hb2]
  have hμ_ball : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    hae_pair e₁ e₂ (fun i ↦ by simp [e₁]) (fun i ↦ by simp [e₂])
  have hν_ball : ∀ᵐ y ∂ν, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    hae_pair e₃ e₄
      (fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | k <;> [simp [e₃]; simp [e₃]; omega])
      (fun ⟨n, hn⟩ ↦ by rcases n with _ | _ | k <;> [simp [e₄]; simp [e₄]; omega])
  have hint_pair (a b : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
      ∫ x, f x ∂(half • Measure.dirac a + half • Measure.dirac b) =
        (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
    have hsm (c : EuclideanSpace ℝ (Fin 2)) :
        Integrable f (half • Measure.dirac c) :=
      (integrable_dirac (by simp : ‖f c‖ₑ < ⊤)).smul_measure (by simp [half])
    rw [integral_add_measure (hsm a) (hsm b), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf : half.toReal = 1 / 2 := by
      simp [half, ENNReal.toReal_inv, one_div]
    rw [hhalf]
  have hm1 : ∀ i : Fin 2, ∫ x, x i ∂μ = ∫ x, x i ∂ν := fun ⟨n, hn⟩ ↦ by
    dsimp [μ, ν]
    rw [hint_pair, hint_pair]
    rcases n with _ | _ | k
    · simp [e₁, e₂, e₃, e₄]
    · simp [e₁, e₂, e₃, e₄]
    · omega
  have hm2 : ∀ i : Fin 2, ∫ x, (x i) ^ 2 ∂μ = ∫ x, (x i) ^ 2 ∂ν := fun ⟨n, hn⟩ ↦ by
    dsimp [μ, ν]
    rw [hint_pair, hint_pair]
    rcases n with _ | _ | k
    · simp [e₁, e₂, e₃, e₄]
    · simp [e₁, e₂, e₃, e₄]
    · omega
  have hlim := tendsto_mul_pow_four_gaussianMmdSq μ ν hμ_ball hν_ball hm1 hm2
  have hcovμ : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1; μ] = 1 := by
    rw [covariance_eq_sub (memLp_two_coord_of_closedBall hμ_ball 0)
      (memLp_two_coord_of_closedBall hμ_ball 1)]
    change (∫ x, x 0 * x 1 ∂μ) - (∫ x, x 0 ∂μ) * (∫ x, x 1 ∂μ) = 1
    dsimp [μ]; rw [hint_pair, hint_pair, hint_pair]; simp [e₁, e₂]; norm_num
  have hcovν : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1; ν] = -1 := by
    rw [covariance_eq_sub (memLp_two_coord_of_closedBall hν_ball 0)
      (memLp_two_coord_of_closedBall hν_ball 1)]
    change (∫ x, x 0 * x 1 ∂ν) - (∫ x, x 0 ∂ν) * (∫ x, x 1 ∂ν) = -1
    dsimp [ν]; rw [hint_pair, hint_pair, hint_pair]; simp [e₃, e₄]; norm_num
  have hL : (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
      (cov[fun x ↦ x i, fun x ↦ x j; μ] - cov[fun x ↦ x i, fun x ↦ x j; ν]) ^ 2) = 4 := by
    rw [Fin.sum_univ_two]
    have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero, hcovμ, hcovν]
    norm_num
  rw [hL] at hlim
  exact ⟨2, μ, ν, hprobμ, hprobν, 4, hμ_ball, hν_ball, hm1, hm2, by norm_num, hlim⟩

end ProbabilityTheory
