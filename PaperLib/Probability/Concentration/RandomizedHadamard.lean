/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds

import PaperLib.Probability.Moments.ExponentialTail
import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Randomized Walsh–Hadamard Transforms and Sub-Gaussian Tail Integrals

This module develops the randomized Walsh–Hadamard transform (Ailon–Chazelle preconditioner) on
`EuclideanSpace ℝ (Fin (2 ^ m))`, its orthogonal isometry API under sign vectors, coordinatewise
sub-Gaussian concentration under the product Rademacher measure `Discrepancy.rademacherPi`,
truncated second-moment tail bounds for general `HasSubgaussianMGF` random variables, the overflow
logarithmic–exponential bound $\log u / u \le e^{-1}$, and concrete non-vacuity and sharpness
witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.randomizedHadamard`: the linear map $R_\sigma = 2^{-m/2} H_m D_\sigma$ on
  `EuclideanSpace ℝ (Fin (2 ^ m))`.
* `ProbabilityTheory.randomizedHadamardAdj`: the Euclidean transpose adjoint
  $R_\sigma^\top = 2^{-m/2} D_\sigma H_m^\top$.
* `ProbabilityTheory.randomizedHadamardIsometry`: $R_\sigma$ bundled as a linear isometric
  equivalence `EuclideanSpace ℝ (Fin (2 ^ m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m))` when
  $\forall k, \sigma_k^2 = 1$.

## Main results

* `ProbabilityTheory.inner_randomizedHadamard_eq_inner_adj`,
  `ProbabilityTheory.measurable_randomizedHadamard`,
  `ProbabilityTheory.measurable_randomizedHadamardAdj`: exact Euclidean adjointness and joint and
  marginal measurability.
* `ProbabilityTheory.randomizedHadamardAdj_comp_self`,
  `ProbabilityTheory.randomizedHadamard_comp_adj`,
  `ProbabilityTheory.inner_randomizedHadamard_eq`,
  `ProbabilityTheory.norm_randomizedHadamard_eq`,
  `ProbabilityTheory.ae_norm_randomizedHadamard_eq_rademacherPi`,
  `ProbabilityTheory.ae_inner_randomizedHadamard_eq_rademacherPi`: exact orthogonality and
  isometry for $\sigma_k^2 = 1$, sign vectors $\sigma \in \{-1, 1\}^{2^m}$, and almost surely under
  `Discrepancy.rademacherPi`.
* `ProbabilityTheory.hasSubgaussianMGF_randomizedHadamard_apply`,
  `ProbabilityTheory.integral_randomizedHadamard_apply_rademacherPi`,
  `ProbabilityTheory.measureReal_abs_randomizedHadamard_ge_le`,
  `ProbabilityTheory.measureReal_abs_randomizedHadamard_gt_sqrt_le`,
  `ProbabilityTheory.measureReal_sup_abs_randomizedHadamard_gt_sqrt_le`,
  `ProbabilityTheory.probReal_forall_abs_randomizedHadamard_le_sqrt_ge`: coordinatewise
  sub-Gaussian concentration and simultaneous $\ell_\infty$ flattening under product Rademacher
  signs.
* `ProbabilityTheory.HasSubgaussianMGF.setIntegral_sq_abs_ge_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_indicator_sq_abs_ge_le`,
  `ProbabilityTheory.HasSubgaussianMGF.setIntegral_sq_abs_gt_le`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_indicator_sq_abs_gt_le`: truncated second-moment
  tail bounds $\int_{\{|Z| \ge t\}} Z^2 \, d\mu \le 2 (2 c + t^2) \exp(-t^2 / (2 c))$ (and strict
  threshold).
* `ProbabilityTheory.log_div_le_exp_neg_one`: sharp overflow bound $\log u / u \le e^{-1}$ for
  $u > 0$.
* `ProbabilityTheory.exists_randomizedHadamard_isometry_flattening_witness`,
  `ProbabilityTheory.exists_randomizedHadamard_subgaussian_witness_fin_four`,
  `ProbabilityTheory.exists_not_norm_randomizedHadamard_of_sq_ne_one`: concrete isometry,
  flattening, concentration, and sharpness witnesses.

## References

* N. Ailon and E. Liberty, *An Almost Optimal Unrestricted Fast Johnson–Lindenstrauss Transform*,
  ACM Trans. Algorithms **9** (2013), doi:10.1145/2483699.2483701.
* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures & Algorithms **22** (2003), doi:10.1002/rsa.10073.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, doi:10.1017/cbo9780511581274.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.
* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Found. Trends Theor. Comput.
  Sci. **10** (2014), doi:10.1561/0400000060.

## Tags

Walsh-Hadamard transform, randomized Hadamard transform, Rademacher, sub-Gaussian, concentration
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Randomized Walsh–Hadamard Transform, Adjoint, and Isometry API -/

section LinearAndIsometry

/-- The **randomized Walsh–Hadamard transform** $R_\sigma = 2^{-m/2} H_m D_\sigma$ on
`EuclideanSpace ℝ (Fin (2 ^ m))` associated with the Sylvester Hadamard matrix $H_m$ and diagonal
weights $\sigma \colon \mathrm{Fin}\,(2^m) \to \mathbb{R}$, given coordinatewise by
$(R_\sigma x)_i = (2^m)^{-1/2} \sum_k (H_m)_{i,k} \sigma_k x_k$. -/
@[expose]
noncomputable def randomizedHadamard (m : ℕ) (σ : Fin (2 ^ m) → ℝ) :
    EuclideanSpace ℝ (Fin (2 ^ m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) where
  toFun x := WithLp.toLp 2 fun i ↦
    (√(2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * x k)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        (∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * (c * x k))) =
          c * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * x k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    ring

/-- Explicit definitional formula for `ProbabilityTheory.randomizedHadamard`. -/
theorem randomizedHadamard_def (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    randomizedHadamard m σ x =
      WithLp.toLp 2 fun i ↦
        (√(2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * x k) :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.randomizedHadamard`. -/
@[simp, grind =]
lemma randomizedHadamard_apply (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (i : Fin (2 ^ m)) :
    randomizedHadamard m σ x i =
      (√(2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * x k) :=
  rfl

/-- The **adjoint randomized Walsh–Hadamard transform** $R_\sigma^\top = 2^{-m/2} D_\sigma H_m^\top$
on `EuclideanSpace ℝ (Fin (2 ^ m))`, given coordinatewise by
$(R_\sigma^\top y)_i = (2^m)^{-1/2} \sigma_i \sum_k (H_m)_{k,i} y_k$. -/
@[expose]
noncomputable def randomizedHadamardAdj (m : ℕ) (σ : Fin (2 ^ m) → ℝ) :
    EuclideanSpace ℝ (Fin (2 ^ m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) where
  toFun y := WithLp.toLp 2 fun i ↦
    (√(2 ^ m : ℝ))⁻¹ * σ i * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * y k
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        (∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * (c * x k)) =
          c * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * x k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    ring

/-- Explicit definitional formula for `ProbabilityTheory.randomizedHadamardAdj`. -/
theorem randomizedHadamardAdj_def (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    randomizedHadamardAdj m σ y =
      WithLp.toLp 2 fun i ↦
        (√(2 ^ m : ℝ))⁻¹ * σ i * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * y k :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.randomizedHadamardAdj`. -/
@[simp, grind =]
lemma randomizedHadamardAdj_apply (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ m))) (i : Fin (2 ^ m)) :
    randomizedHadamardAdj m σ y i =
      (√(2 ^ m : ℝ))⁻¹ * σ i * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * y k :=
  rfl

/-- Exact Euclidean adjoint relation between `randomizedHadamard` and `randomizedHadamardAdj`:
$\langle R_\sigma x, y \rangle = \langle x, R_\sigma^\top y \rangle$ for all weights
$\sigma \colon \mathrm{Fin}\,(2^m) \to \mathbb{R}$. -/
theorem inner_randomizedHadamard_eq_inner_adj (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    inner ℝ (randomizedHadamard m σ x) y = inner ℝ x (randomizedHadamardAdj m σ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    randomizedHadamard_apply, randomizedHadamardAdj_apply]
  calc ∑ i : Fin (2 ^ m), y i * ((√(2 ^ m : ℝ))⁻¹ *
        ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (σ k * x k))
    _ = ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ m),
          (√(2 ^ m : ℝ))⁻¹ * σ k * (Matrix.sylvesterMatrix m i k * y i) * x k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin (2 ^ m), ∑ i : Fin (2 ^ m),
          (√(2 ^ m : ℝ))⁻¹ * σ k * (Matrix.sylvesterMatrix m i k * y i) * x k :=
      Finset.sum_comm
    _ = ∑ k : Fin (2 ^ m), ((√(2 ^ m : ℝ))⁻¹ * σ k *
          ∑ i : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * y i) * x k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]

/-- Joint measurability of `(σ, x) ↦ randomizedHadamard m σ x` on
`(Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m))`. -/
@[fun_prop]
theorem measurable_randomizedHadamard (m : ℕ) :
    Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦
      randomizedHadamard m p.1 p.2 := by
  have hfun : (fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦
      randomizedHadamard m p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦
        (√(2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * (p.1 k * p.2 k) :=
    funext fun p ↦ randomizedHadamard_def m p.1 p.2
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin (2 ^ m) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_)
  have h1 : Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦ p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦ p.2 k :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (2 ^ m) ↦ ℝ) k).measurable).comp measurable_snd
  exact measurable_const.mul (h1.mul h2)

/-- For fixed $x \in \mathbb{R}^{2^m}$, the map $\sigma \mapsto R_\sigma x$ is measurable. -/
@[fun_prop]
theorem measurable_randomizedHadamard_left (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    Measurable fun σ : Fin (2 ^ m) → ℝ ↦ randomizedHadamard m σ x :=
  (measurable_randomizedHadamard m).comp (measurable_id.prodMk measurable_const)

/-- For fixed weights $\sigma \colon \mathrm{Fin}\,(2^m) \to \mathbb{R}$, the linear map $R_\sigma$
is measurable. -/
@[fun_prop]
theorem measurable_randomizedHadamard_right (m : ℕ) (σ : Fin (2 ^ m) → ℝ) :
    Measurable (randomizedHadamard m σ) :=
  (measurable_randomizedHadamard m).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(σ, y) ↦ randomizedHadamardAdj m σ y` on
`(Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m))`. -/
@[fun_prop]
theorem measurable_randomizedHadamardAdj (m : ℕ) :
    Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦
      randomizedHadamardAdj m p.1 p.2 := by
  have hfun : (fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦
      randomizedHadamardAdj m p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦
        (√(2 ^ m : ℝ))⁻¹ * p.1 i * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i * p.2 k :=
    funext fun p ↦ randomizedHadamardAdj_def m p.1 p.2
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin (2 ^ m) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  have h1 : Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  refine (measurable_const.mul h1).mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_)
  have h2 : Measurable fun p : (Fin (2 ^ m) → ℝ) × EuclideanSpace ℝ (Fin (2 ^ m)) ↦ p.2 k :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (2 ^ m) ↦ ℝ) k).measurable).comp measurable_snd
  exact measurable_const.mul h2

/-- For fixed $y \in \mathbb{R}^{2^m}$, the map $\sigma \mapsto R_\sigma^\top y$ is measurable. -/
@[fun_prop]
theorem measurable_randomizedHadamardAdj_left (m : ℕ) (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    Measurable fun σ : Fin (2 ^ m) → ℝ ↦ randomizedHadamardAdj m σ y :=
  (measurable_randomizedHadamardAdj m).comp (measurable_id.prodMk measurable_const)

/-- For fixed weights $\sigma \colon \mathrm{Fin}\,(2^m) \to \mathbb{R}$, the adjoint linear map
$R_\sigma^\top$ is measurable. -/
@[fun_prop]
theorem measurable_randomizedHadamardAdj_right (m : ℕ) (σ : Fin (2 ^ m) → ℝ) :
    Measurable (randomizedHadamardAdj m σ) :=
  (measurable_randomizedHadamardAdj m).comp (measurable_const.prodMk measurable_id)

private lemma inv_sqrt_mul_inv_sqrt {a : ℝ} (ha : 0 ≤ a) :
    (√a)⁻¹ * (√a)⁻¹ = a⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt ha]

private lemma sum_sylvesterMatrix_mul_eq_ite (m : ℕ) (i j : Fin (2 ^ m)) :
    (∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k) =
      if i = j then (2 ^ m : ℝ) else 0 := by
  have h := congrFun (congrFun (Matrix.sylvesterMatrix_mul_transpose m) i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_boole] using h

/-- Left inversion $R_\sigma^\top \circ R_\sigma = \mathrm{id}$ whenever $\sigma_k^2 = 1$ for all
coordinates $k$. -/
theorem randomizedHadamardAdj_comp_self (m : ℕ) (σ : Fin (2 ^ m) → ℝ) (hσ : ∀ k, σ k ^ 2 = 1) :
    (randomizedHadamardAdj m σ).comp (randomizedHadamard m σ) = LinearMap.id := by
  ext x i
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    randomizedHadamardAdj_apply, randomizedHadamard_apply]
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsqrt := inv_sqrt_mul_inv_sqrt hpow.le
  calc (√(2 ^ m : ℝ))⁻¹ * σ i * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m k i *
        ((√(2 ^ m : ℝ))⁻¹ * ∑ j : Fin (2 ^ m), Matrix.sylvesterMatrix m k j * (σ j * x j))
    _ = (2 ^ m : ℝ)⁻¹ * ∑ k : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
          σ i * σ j * x j * (Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k) := by
      rw [← hsqrt]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(Matrix.isSymm_sylvesterMatrix m).apply k i, (Matrix.isSymm_sylvesterMatrix m).apply k j]
      ring
    _ = (2 ^ m : ℝ)⁻¹ * ∑ j : Fin (2 ^ m),
          σ i * σ j * x j * ∑ k : Fin (2 ^ m),
            Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ = (2 ^ m : ℝ)⁻¹ * (σ i * σ i * x i * (2 ^ m : ℝ)) := by
      simp_rw [sum_sylvesterMatrix_mul_eq_ite]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = x i := by
      have hsq : σ i * σ i = 1 := by simpa [sq] using hσ i
      trans (2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ) * ((σ i * σ i) * x i)
      · ring
      · rw [inv_mul_cancel₀ hpow.ne', hsq, one_mul, one_mul]

/-- Right inversion $R_\sigma \circ R_\sigma^\top = \mathrm{id}$ whenever $\sigma_k^2 = 1$ for all
coordinates $k$. -/
theorem randomizedHadamard_comp_adj (m : ℕ) (σ : Fin (2 ^ m) → ℝ) (hσ : ∀ k, σ k ^ 2 = 1) :
    (randomizedHadamard m σ).comp (randomizedHadamardAdj m σ) = LinearMap.id := by
  ext y i
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    randomizedHadamard_apply, randomizedHadamardAdj_apply]
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsqrt := inv_sqrt_mul_inv_sqrt hpow.le
  calc (√(2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), Matrix.sylvesterMatrix m i k *
        (σ k * ((√(2 ^ m : ℝ))⁻¹ * σ k *
          ∑ j : Fin (2 ^ m), Matrix.sylvesterMatrix m j k * y j))
    _ = (2 ^ m : ℝ)⁻¹ * ∑ k : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
          y j * (Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k) := by
      rw [← hsqrt]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : σ k * σ k = 1 := by simpa [sq] using hσ k
      trans (√(2 ^ m : ℝ))⁻¹ * (√(2 ^ m : ℝ))⁻¹ *
          (y j * (Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k)) * (σ k * σ k)
      · ring
      · rw [hsq, mul_one]
    _ = (2 ^ m : ℝ)⁻¹ * ∑ j : Fin (2 ^ m),
          y j * ∑ k : Fin (2 ^ m),
            Matrix.sylvesterMatrix m i k * Matrix.sylvesterMatrix m j k := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ = (2 ^ m : ℝ)⁻¹ * (y i * (2 ^ m : ℝ)) := by
      simp_rw [sum_sylvesterMatrix_mul_eq_ite]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = y i := by
      calc (2 ^ m : ℝ)⁻¹ * (y i * (2 ^ m : ℝ))
        _ = (2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ) * y i := by ring
        _ = y i := by rw [inv_mul_cancel₀ hpow.ne', one_mul]

/-- Pointwise left inverse identity $R_\sigma^\top (R_\sigma x) = x$ when
$\forall k, \sigma_k^2 = 1$. -/
@[simp]
theorem randomizedHadamardAdj_randomizedHadamard (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k ^ 2 = 1) (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    randomizedHadamardAdj m σ (randomizedHadamard m σ x) = x :=
  LinearMap.ext_iff.mp (randomizedHadamardAdj_comp_self m σ hσ) x

/-- Pointwise right inverse identity $R_\sigma (R_\sigma^\top y) = y$ when
$\forall k, \sigma_k^2 = 1$. -/
@[simp]
theorem randomizedHadamard_randomizedHadamardAdj (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k ^ 2 = 1) (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    randomizedHadamard m σ (randomizedHadamardAdj m σ y) = y :=
  LinearMap.ext_iff.mp (randomizedHadamard_comp_adj m σ hσ) y

/-- Orthogonality of `randomizedHadamard`:
$\langle R_\sigma x, R_\sigma y \rangle = \langle x, y \rangle$ whenever
$\forall k, \sigma_k^2 = 1$. -/
theorem inner_randomizedHadamard_eq (m : ℕ) {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ k, σ k ^ 2 = 1)
    (x y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    inner ℝ (randomizedHadamard m σ x) (randomizedHadamard m σ y) = inner ℝ x y := by
  rw [inner_randomizedHadamard_eq_inner_adj, randomizedHadamardAdj_randomizedHadamard m hσ]

/-- Orthogonality of `randomizedHadamardAdj`:
$\langle R_\sigma^\top x, R_\sigma^\top y \rangle = \langle x, y \rangle$ whenever
$\forall k, \sigma_k^2 = 1$. -/
theorem inner_randomizedHadamardAdj_eq (m : ℕ) {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ k, σ k ^ 2 = 1)
    (x y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    inner ℝ (randomizedHadamardAdj m σ x) (randomizedHadamardAdj m σ y) = inner ℝ x y := by
  rw [← inner_randomizedHadamard_eq_inner_adj, randomizedHadamard_randomizedHadamardAdj m hσ]

/-- Euclidean norm preservation $\|R_\sigma x\|_2 = \|x\|_2$ whenever $\forall k, \sigma_k^2 = 1$.
-/
theorem norm_randomizedHadamard_eq (m : ℕ) {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ k, σ k ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    ‖randomizedHadamard m σ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_randomizedHadamard_eq m hσ]

/-- Euclidean norm preservation $\|R_\sigma^\top y\|_2 = \|y\|_2$ whenever
$\forall k, \sigma_k^2 = 1$. -/
theorem norm_randomizedHadamardAdj_eq (m : ℕ) {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ k, σ k ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    ‖randomizedHadamardAdj m σ y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_randomizedHadamardAdj_eq m hσ]

/-- The randomized Walsh–Hadamard transform bundled as a linear isometric equivalence
$R_\sigma \colon \mathbb{R}^{2^m} \simeq_{\mathrm{li}} \mathbb{R}^{2^m}$ when
$\forall k, \sigma_k^2 = 1$, with inverse $R_\sigma^\top$. -/
@[expose]
noncomputable def randomizedHadamardIsometry (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (hσ : ∀ k, σ k ^ 2 = 1) :
    EuclideanSpace ℝ (Fin (2 ^ m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) where
  toLinearEquiv :=
    { toLinearMap := randomizedHadamard m σ
      invFun := randomizedHadamardAdj m σ
      left_inv := randomizedHadamardAdj_randomizedHadamard m hσ
      right_inv := randomizedHadamard_randomizedHadamardAdj m hσ }
  norm_map' := norm_randomizedHadamard_eq m hσ

/-- Forward evaluation of `ProbabilityTheory.randomizedHadamardIsometry`. -/
@[simp]
theorem randomizedHadamardIsometry_apply (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (hσ : ∀ k, σ k ^ 2 = 1) (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    randomizedHadamardIsometry m σ hσ x = randomizedHadamard m σ x :=
  rfl

/-- Inverse evaluation of `ProbabilityTheory.randomizedHadamardIsometry`, given by the adjoint
`ProbabilityTheory.randomizedHadamardAdj`. -/
@[simp]
theorem randomizedHadamardIsometry_symm_apply (m : ℕ) (σ : Fin (2 ^ m) → ℝ)
    (hσ : ∀ k, σ k ^ 2 = 1) (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    (randomizedHadamardIsometry m σ hσ).symm y = randomizedHadamardAdj m σ y :=
  rfl

private lemma sq_eq_one_of_eq_one_or_neg_one {m : ℕ} {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) : ∀ k, σ k ^ 2 = 1 := fun k ↦ by
  rcases hσ k with h | h <;> simp [h]

/-- Left inversion $R_\sigma^\top \circ R_\sigma = \mathrm{id}$ for any sign vector
$\sigma \in \{-1, 1\}^{2^m}$. -/
theorem randomizedHadamardAdj_comp_self_of_eq_one_or_neg_one (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (randomizedHadamardAdj m σ).comp (randomizedHadamard m σ) = LinearMap.id :=
  randomizedHadamardAdj_comp_self m σ (sq_eq_one_of_eq_one_or_neg_one hσ)

/-- Right inversion $R_\sigma \circ R_\sigma^\top = \mathrm{id}$ for any sign vector
$\sigma \in \{-1, 1\}^{2^m}$. -/
theorem randomizedHadamard_comp_adj_of_eq_one_or_neg_one (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (randomizedHadamard m σ).comp (randomizedHadamardAdj m σ) = LinearMap.id :=
  randomizedHadamard_comp_adj m σ (sq_eq_one_of_eq_one_or_neg_one hσ)

/-- Inner-product preservation $\langle R_\sigma x, R_\sigma y \rangle = \langle x, y \rangle$
for any sign vector $\sigma \in \{-1, 1\}^{2^m}$. -/
theorem inner_randomizedHadamard_eq_of_eq_one_or_neg_one (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (x y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    inner ℝ (randomizedHadamard m σ x) (randomizedHadamard m σ y) = inner ℝ x y :=
  inner_randomizedHadamard_eq m (sq_eq_one_of_eq_one_or_neg_one hσ) x y

/-- Euclidean norm preservation $\|R_\sigma x\|_2 = \|x\|_2$ for any sign vector
$\sigma \in \{-1, 1\}^{2^m}$. -/
theorem norm_randomizedHadamard_eq_of_eq_one_or_neg_one (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (x : EuclideanSpace ℝ (Fin (2 ^ m))) :
    ‖randomizedHadamard m σ x‖ = ‖x‖ :=
  norm_randomizedHadamard_eq m (sq_eq_one_of_eq_one_or_neg_one hσ) x

/-- Adjoint Euclidean norm preservation $\|R_\sigma^\top y\|_2 = \|y\|_2$ for any sign vector
$\sigma \in \{-1, 1\}^{2^m}$. -/
theorem norm_randomizedHadamardAdj_eq_of_eq_one_or_neg_one (m : ℕ) {σ : Fin (2 ^ m) → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    ‖randomizedHadamardAdj m σ y‖ = ‖y‖ :=
  norm_randomizedHadamardAdj_eq m (sq_eq_one_of_eq_one_or_neg_one hσ) y

/-- Almost-sure Euclidean norm preservation of $R_\sigma$ under `Discrepancy.rademacherPi`. -/
theorem ae_norm_randomizedHadamard_eq_rademacherPi (m : ℕ) :
    ∀ᵐ σ ∂Discrepancy.rademacherPi (Fin (2 ^ m)),
      ∀ x : EuclideanSpace ℝ (Fin (2 ^ m)), ‖randomizedHadamard m σ x‖ = ‖x‖ := by
  filter_upwards [Discrepancy.ae_isSignVector_rademacherPi] with σ hσ x
  exact norm_randomizedHadamard_eq_of_eq_one_or_neg_one m ((Discrepancy.isSignVector_iff).mp hσ) x

/-- Almost-sure inner-product preservation of $R_\sigma$ under `Discrepancy.rademacherPi`. -/
theorem ae_inner_randomizedHadamard_eq_rademacherPi (m : ℕ) :
    ∀ᵐ σ ∂Discrepancy.rademacherPi (Fin (2 ^ m)),
      ∀ x y : EuclideanSpace ℝ (Fin (2 ^ m)),
        inner ℝ (randomizedHadamard m σ x) (randomizedHadamard m σ y) = inner ℝ x y := by
  filter_upwards [Discrepancy.ae_isSignVector_rademacherPi] with σ hσ x y
  exact inner_randomizedHadamard_eq_of_eq_one_or_neg_one m
    ((Discrepancy.isSignVector_iff).mp hσ) x y

end LinearAndIsometry

/-! ### 2. Rademacher Sub-Gaussian Coordinate Concentration -/

section RademacherConcentration

/-- Coordinatewise sub-Gaussian MGF bound for the randomized Walsh–Hadamard transform: for every
$x \in \mathbb{R}^{2^m}$ and every coordinate $i \in \mathrm{Fin}\,(2^m)$, the random variable
$\sigma \mapsto (R_\sigma x)_i$ is sub-Gaussian with variance proxy $\|x\|_2^2 / 2^m$ under
`Discrepancy.rademacherPi (Fin (2 ^ m))`. -/
theorem hasSubgaussianMGF_randomizedHadamard_apply (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (i : Fin (2 ^ m)) :
    HasSubgaussianMGF (fun σ ↦ randomizedHadamard m σ x i) (‖x‖₊ ^ 2 / 2 ^ m)
      (Discrepancy.rademacherPi (Fin (2 ^ m))) := by
  let a : Fin (2 ^ m) → ℝ := fun k ↦ (√(2 ^ m : ℝ))⁻¹ * Matrix.sylvesterMatrix m i k * x k
  let c : Fin (2 ^ m) → ℝ≥0 := fun k ↦ ⟨(a k) ^ 2, sq_nonneg (a k)⟩
  have hfun : (fun σ ↦ randomizedHadamard m σ x i) = fun σ ↦ ∑ k : Fin (2 ^ m), a k * σ k := by
    ext σ
    simp only [randomizedHadamard_apply, a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hindep :
      iIndepFun (fun (k : Fin (2 ^ m)) (σ : Fin (2 ^ m) → ℝ) ↦ a k * σ k)
        (Discrepancy.rademacherPi (Fin (2 ^ m))) := by
    simpa [Function.comp_def] using
      (Discrepancy.iIndepFun_eval_rademacherPi (Fin (2 ^ m))).comp
        (fun k (s : ℝ) ↦ a k * s) (fun _ ↦ by fun_prop)
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ m))),
      HasSubgaussianMGF (fun σ ↦ a k * σ k) (c k) (Discrepancy.rademacherPi (Fin (2 ^ m))) :=
    fun k _ ↦ by
      convert (Discrepancy.hasSubgaussianMGF_eval_rademacherPi k).const_mul (a k)
      exact (mul_one (c k)).symm
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  have hc_sum : (∑ k : Fin (2 ^ m), c k) = ‖x‖₊ ^ 2 / 2 ^ m := by
    apply NNReal.coe_injective
    have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have ha_sq : ∀ k : Fin (2 ^ m), (a k) ^ 2 = (2 ^ m : ℝ)⁻¹ * (x k) ^ 2 := fun k ↦ by
      dsimp only [a]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpow.le,
        Matrix.sylvesterMatrix_sq_entry m i k]
      ring
    have hc_val : ∀ k : Fin (2 ^ m), (c k : ℝ) = (2 ^ m : ℝ)⁻¹ * (x k) ^ 2 := fun k ↦
      ha_sq k
    rw [NNReal.coe_sum]
    simp_rw [hc_val]
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    push_cast
    rw [div_eq_inv_mul]
  rwa [← hfun, hc_sum] at hsum

/-- Every coordinate $(R_\sigma x)_i$ of the randomized Walsh–Hadamard transform has mean zero
under `Discrepancy.rademacherPi (Fin (2 ^ m))`. -/
theorem integral_randomizedHadamard_apply_rademacherPi (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (i : Fin (2 ^ m)) :
    ∫ σ, randomizedHadamard m σ x i ∂Discrepancy.rademacherPi (Fin (2 ^ m)) = 0 :=
  (hasSubgaussianMGF_randomizedHadamard_apply m x i).integral_eq_zero

/-- Two-sided Chernoff tail bound for a single coordinate of the randomized Walsh–Hadamard
transform: for $x \ne 0$ and $t \ge 0$,
$\mathbb{P}_{\sigma}\{|(R_\sigma x)_i| \ge t\} \le 2 \exp(-t^2 2^m / (2 \|x\|_2^2))$. -/
theorem measureReal_abs_randomizedHadamard_ge_le {m : ℕ}
    {x : EuclideanSpace ℝ (Fin (2 ^ m))} (hx : x ≠ 0) (i : Fin (2 ^ m))
    {t : ℝ} (ht : 0 ≤ t) :
    (Discrepancy.rademacherPi (Fin (2 ^ m))).real
        {σ | t ≤ |randomizedHadamard m σ x i|} ≤
      2 * Real.exp (-t ^ 2 * 2 ^ m / (2 * ‖x‖ ^ 2)) := by
  have hc_pos : 0 < ‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ m := by
    have hnorm : 0 < ‖x‖₊ := nnNorm_pos.mpr hx
    positivity
  have htail :=
    (hasSubgaussianMGF_randomizedHadamard_apply m x i).measure_abs_ge_le hc_pos ht
  refine htail.trans_eq ?_
  have hcoe : ((‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = ‖x‖ ^ 2 / 2 ^ m := by
    push_cast
    rfl
  rw [hcoe]
  congr 2
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  field_simp [hx2]

/-- Division-free confidence-level tail bound for a single coordinate of the randomized
Walsh–Hadamard transform, valid for all $x \in \mathbb{R}^{2^m}$ and $\delta \ge 0$:
$\mathbb{P}_{\sigma}\{|(R_\sigma x)_i| > \sqrt{2 \|x\|_2^2 (\log 2 + \delta) / 2^m}\}
\le e^{-\delta}$. -/
theorem measureReal_abs_randomizedHadamard_gt_sqrt_le (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (i : Fin (2 ^ m)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Discrepancy.rademacherPi (Fin (2 ^ m))).real
        {σ | √(2 * ‖x‖ ^ 2 * (Real.log 2 + δ) / 2 ^ m) <
          |randomizedHadamard m σ x i|} ≤
      Real.exp (-δ) := by
  have htail := (hasSubgaussianMGF_randomizedHadamard_apply m x i).measure_abs_gt_sqrt_le hδ
  have heq :
      2 * ((‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) * (Real.log 2 + δ) =
        2 * ‖x‖ ^ 2 * (Real.log 2 + δ) / 2 ^ m := by
    push_cast
    ring
  rwa [heq] at htail

private lemma randomizedHadamard_sup_threshold_eq {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (δ : ℝ) :
    2 * ((‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) *
        (Real.log (2 * ((Finset.univ : Finset (Fin (2 ^ m))).card : ℝ)) + δ) =
      2 * ‖x‖ ^ 2 * (Real.log (2 * 2 ^ m) + δ) / 2 ^ m := by
  simp only [Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- Division-free simultaneous $\ell_\infty$ upper-tail bound for the randomized Walsh–Hadamard
transform across all $2^m$ coordinates: for every $x \in \mathbb{R}^{2^m}$ and $\delta \ge 0$,
$\mathbb{P}_{\sigma}\{\max_i |(R_\sigma x)_i| >
\sqrt{2 \|x\|_2^2 (\log(2 \cdot 2^m) + \delta) / 2^m}\} \le e^{-\delta}$. -/
theorem measureReal_sup_abs_randomizedHadamard_gt_sqrt_le {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Discrepancy.rademacherPi (Fin (2 ^ m))).real
        {σ | √(2 * ‖x‖ ^ 2 * (Real.log (2 * 2 ^ m) + δ) / 2 ^ m) <
          (Finset.univ : Finset (Fin (2 ^ m))).sup' Finset.univ_nonempty
            (fun i ↦ |randomizedHadamard m σ x i|)} ≤
      Real.exp (-δ) := by
  have htail := measure_sup'_abs_gt_sqrt_le_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset (Fin (2 ^ m)))) Finset.univ_nonempty
    (fun i _ ↦ hasSubgaussianMGF_randomizedHadamard_apply m x i) hδ
  rwa [randomizedHadamard_sup_threshold_eq] at htail

/-- Simultaneous high-probability $\ell_\infty$ flattening bound for the randomized Walsh–Hadamard
transform: for every $x \in \mathbb{R}^{2^m}$ and $\delta \ge 0$, with probability at least
$1 - e^{-\delta}$, every coordinate satisfies
$|(R_\sigma x)_i| \le \sqrt{2 \|x\|_2^2 (\log(2 \cdot 2^m) + \delta) / 2^m}$. -/
theorem probReal_forall_abs_randomizedHadamard_le_sqrt_ge {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-δ) ≤
      (Discrepancy.rademacherPi (Fin (2 ^ m))).real
        {σ | ∀ i : Fin (2 ^ m), |randomizedHadamard m σ x i| ≤
          √(2 * ‖x‖ ^ 2 * (Real.log (2 * 2 ^ m) + δ) / 2 ^ m)} := by
  have hprob := probReal_sup'_abs_le_sqrt_ge_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset (Fin (2 ^ m)))) Finset.univ_nonempty
    (fun i _ ↦ hasSubgaussianMGF_randomizedHadamard_apply m x i) hδ
  have hset :
      {σ | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |randomizedHadamard m σ x i|) ≤
          √(2 * ((‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) *
            (Real.log (2 * ((Finset.univ : Finset (Fin (2 ^ m))).card : ℝ)) + δ))} =
        {σ | ∀ i : Fin (2 ^ m), |randomizedHadamard m σ x i| ≤
          √(2 * ‖x‖ ^ 2 * (Real.log (2 * 2 ^ m) + δ) / 2 ^ m)} := by
    ext σ
    simp only [Set.mem_ofPred_eq, randomizedHadamard_sup_threshold_eq,
      Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  rwa [hset] at hprob

end RademacherConcentration

/-! ### 3. Truncated Sub-Gaussian Second-Moment Tail Bounds -/

section TruncatedSecondMoment

namespace HasSubgaussianMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Z : Ω → ℝ} {c : ℝ≥0}

private lemma hasExpTail_sq_of_pos (h : HasSubgaussianMGF Z c μ) (hc : 0 < c) :
    HasExpTail (fun ω ↦ Z ω ^ 2) 2 (2 * (c : ℝ)) μ := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  refine ⟨by norm_num, mul_pos two_pos (NNReal.coe_pos.mpr hc), fun u hu ↦ ?_⟩
  have hsub : {ω | u < Z ω ^ 2} ⊆ {ω | √u ≤ |Z ω|} := fun ω (hω : u < Z ω ^ 2) ↦
    Real.sqrt_le_iff.mpr ⟨abs_nonneg (Z ω), by simpa only [sq_abs] using hω.le⟩
  calc μ {ω | u < Z ω ^ 2}
    _ ≤ μ {ω | √u ≤ |Z ω|} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | √u ≤ |Z ω|}) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(√u) ^ 2 / (2 * (c : ℝ)))) :=
      ENNReal.ofReal_le_ofReal (h.measure_abs_ge_le hc (Real.sqrt_nonneg u))
    _ = ENNReal.ofReal (2 * Real.exp (-u / (2 * (c : ℝ)))) := by rw [Real.sq_sqrt hu.le]

private lemma setOf_le_abs_eq_sq (Z : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {ω | t ≤ |Z ω|} = {ω | t ^ 2 ≤ Z ω ^ 2} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [← sq_abs (Z ω), sq_le_sq, abs_of_nonneg ht, abs_abs]

private lemma setOf_lt_abs_eq_sq (Z : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {ω | t < |Z ω|} = {ω | t ^ 2 < Z ω ^ 2} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [← sq_abs (Z ω), sq_lt_sq, abs_of_nonneg ht, abs_abs]

/-- Truncated second-moment tail bound (set integral, weak threshold): for any
`HasSubgaussianMGF Z c μ` and $t \ge 0$,
$\int_{\{|Z| \ge t\}} Z^2 \, d\mu \le 2 (2c + t^2) \exp(-t^2 / (2c))$. -/
theorem setIntegral_sq_abs_ge_le (h : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω in {ω | t ≤ |Z ω|}, Z ω ^ 2 ∂μ ≤
      2 * (2 * (c : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hae : (fun ω ↦ Z ω ^ 2) =ᵐ[μ.restrict {ω | t ≤ |Z ω|}] 0 :=
      ae_restrict_of_ae (h.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω])
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
    have hZ2m : AEMeasurable (fun ω ↦ Z ω ^ 2) μ := h.aemeasurable.pow_const 2
    have hExp := h.hasExpTail_sq_of_pos hc
    let s : Set Ω := {ω | t ^ 2 ≤ Z ω ^ 2}
    have hs_eq : {ω | t ≤ |Z ω|} = s := setOf_le_abs_eq_sq Z ht
    have hs_nm : NullMeasurableSet s μ := hZ2m.nullMeasurable measurableSet_Ici
    have hint_t : IntegrableOn (fun _ ↦ t ^ 2) s μ := integrableOn_const (measure_ne_top μ s)
    have hint_sub : IntegrableOn (fun ω ↦ Z ω ^ 2 - t ^ 2) s μ :=
      (integrable_indicator_iff₀ hs_nm).mp
        (integrable_indicator_sub_of_hasExpTail hZ2m hExp (sq_nonneg t))
    have hsplit : ∫ ω in s, Z ω ^ 2 ∂μ =
        (∫ ω in s, t ^ 2 ∂μ) + ∫ ω in s, (Z ω ^ 2 - t ^ 2) ∂μ := by
      rw [← integral_add hint_t hint_sub]
      exact setIntegral_congr_fun₀ hs_nm fun ω _ ↦ by ring
    have h1 : ∫ ω in s, t ^ 2 ∂μ ≤ 2 * t ^ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real s), ← hs_eq]
      nlinarith [h.measure_abs_ge_le hc ht, sq_nonneg t]
    have h2 : ∫ ω in s, (Z ω ^ 2 - t ^ 2) ∂μ ≤
        2 * (2 * (c : ℝ)) * Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
      setIntegral_sub_ge_le_of_hasExpTail hZ2m hExp (sq_nonneg t)
    rw [hs_eq, hsplit]
    linarith

/-- Truncated second-moment tail bound (indicator integral, weak threshold): for any
`HasSubgaussianMGF Z c μ` and $t \ge 0$,
$\int Z^2 \mathbf{1}_{\{|Z| \ge t\}} \, d\mu \le 2 (2c + t^2) \exp(-t^2 / (2c))$. -/
theorem integral_indicator_sq_abs_ge_le (h : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, {ω | t ≤ |Z ω|}.indicator (fun ω ↦ Z ω ^ 2) ω ∂μ ≤
      2 * (2 * (c : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hs : NullMeasurableSet {ω | t ≤ |Z ω|} μ :=
    h.aemeasurable.norm.nullMeasurable measurableSet_Ici
  rw [integral_indicator₀ hs]
  exact h.setIntegral_sq_abs_ge_le ht

/-- Truncated second-moment tail bound (set integral, strict threshold): for any
`HasSubgaussianMGF Z c μ` and $t \ge 0$,
$\int_{\{|Z| > t\}} Z^2 \, d\mu \le 2 (2c + t^2) \exp(-t^2 / (2c))$. -/
theorem setIntegral_sq_abs_gt_le (h : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω in {ω | t < |Z ω|}, Z ω ^ 2 ∂μ ≤
      2 * (2 * (c : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hae : (fun ω ↦ Z ω ^ 2) =ᵐ[μ.restrict {ω | t < |Z ω|}] 0 :=
      ae_restrict_of_ae (h.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω])
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · have hZ2m : AEMeasurable (fun ω ↦ Z ω ^ 2) μ := h.aemeasurable.pow_const 2
    rw [setOf_lt_abs_eq_sq Z ht]
    refine (setIntegral_gt_le_of_hasExpTail (sq_nonneg t) hZ2m (h.hasExpTail_sq_of_pos hc)).trans_eq
      ?_
    ring

/-- Truncated second-moment tail bound (indicator integral, strict threshold): for any
`HasSubgaussianMGF Z c μ` and $t \ge 0$,
$\int Z^2 \mathbf{1}_{\{|Z| > t\}} \, d\mu \le 2 (2c + t^2) \exp(-t^2 / (2c))$. -/
theorem integral_indicator_sq_abs_gt_le (h : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, {ω | t < |Z ω|}.indicator (fun ω ↦ Z ω ^ 2) ω ∂μ ≤
      2 * (2 * (c : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hs : NullMeasurableSet {ω | t < |Z ω|} μ :=
    h.aemeasurable.norm.nullMeasurable measurableSet_Ioi
  rw [integral_indicator₀ hs]
  exact h.setIntegral_sq_abs_gt_le ht

end HasSubgaussianMGF

end TruncatedSecondMoment

/-! ### 4. Overflow Logarithmic–Exponential Bound -/

section OverflowConstants

/-- Sharp logarithmic–exponential upper bound: $\frac{\log u}{u} \le e^{-1}$ for every $u > 0$. -/
theorem log_div_le_exp_neg_one {u : ℝ} (hu : 0 < u) :
    Real.log u / u ≤ Real.exp (-1) := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hexp)
  rw [Real.log_div hu.ne' hexp.ne', Real.log_exp] at hlog
  rw [div_le_iff₀ hu, Real.exp_neg, ← div_eq_inv_mul]
  linarith

end OverflowConstants

/-! ### 5. Concrete Isometry, Flattening, and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2` ($m = 1$) with a non-constant sign vector $\sigma = (1, -1)$:
$R_\sigma$ preserves Euclidean norms and orthogonality, flattens the spiky unit vector $e_0$ from
$\|e_0\|_\infty = 1$ to $\forall i, |(R_\sigma e_0)_i| = 1 / \sqrt{2}$, and satisfies
$R_\sigma^\top \ne R_\sigma$. -/
theorem exists_randomizedHadamard_isometry_flattening_witness :
    ∃ (σ : Fin 2 → ℝ) (hσ : ∀ k, σ k ^ 2 = 1) (x y : EuclideanSpace ℝ (Fin 2)),
      σ 0 ≠ σ 1 ∧
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℝ x y = 0 ∧
      ‖randomizedHadamardIsometry 1 σ hσ x‖ = ‖x‖ ∧
      inner ℝ (randomizedHadamard 1 σ x) (randomizedHadamard 1 σ y) = inner ℝ x y ∧
      (∀ i : Fin 2, |randomizedHadamard 1 σ x i| = 1 / √2) ∧
      randomizedHadamard 1 σ x ≠ (randomizedHadamardIsometry 1 σ hσ).symm x := by
  let σ : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -1
  have hσ : ∀ k : Fin 2, σ k ^ 2 = 1 := fun k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, ↓reduceIte, one_pow, σ]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, neg_one_sq, σ]
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hσ_ne : σ 0 ≠ σ 1 := by
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ne_eq, σ]
    norm_num
  have hx_norm : ‖x‖ = 1 := by simp only [PiLp.norm_single, norm_one, x]
  have hy_norm : ‖y‖ = 1 := by simp only [PiLp.norm_single, norm_one, y]
  have hxy_inner : inner ℝ x y = 0 := by
    simp only [Fin.isValue, EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial,
      x, y]
    norm_num
  have hflat : ∀ i : Fin 2, |randomizedHadamard 1 σ x i| = 1 / √2 := fun i ↦ by
    rw [randomizedHadamard_apply]
    fin_cases i
    · simp only [Nat.reducePow, Fin.zero_eta, Fin.isValue, pow_one,
        Matrix.sylvesterMatrix_one_apply, zero_ne_one, false_and, ↓reduceIte, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq', Finset.mem_univ, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), one_div, σ, x]
    · simp only [Nat.reducePow, Fin.mk_one, Fin.isValue, pow_one,
        Matrix.sylvesterMatrix_one_apply, true_and, zero_ne_one, ↓reduceIte, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq', Finset.mem_univ, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), one_div, σ, x]
  have hne_adj : randomizedHadamard 1 σ x ≠ (randomizedHadamardIsometry 1 σ hσ).symm x := by
    intro heq
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    rw [randomizedHadamard_apply, randomizedHadamardIsometry_symm_apply,
      randomizedHadamardAdj_apply] at h1
    simp only [pow_one, Nat.reducePow, Fin.isValue, Matrix.sylvesterMatrix_one_apply, true_and,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_true, σ, x] at h1
    have hinv_pos : (0 : ℝ) < (√2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    linarith
  refine ⟨σ, hσ, x, y, hσ_ne, hx_norm, hy_norm, hxy_inner,
    (randomizedHadamardIsometry 1 σ hσ).norm_map x,
    inner_randomizedHadamard_eq 1 hσ x y, hflat, hne_adj⟩

/-- Positive coordinatewise concentration witness on `Fin 4` ($m = 2$): for the vector
$x = (1, 1, 1, 1) \in \mathbb{R}^4$ with $\|x\|_2 = 2$, $(R_\sigma x)_0$ is centered and
$1$-sub-Gaussian under `Discrepancy.rademacherPi (Fin 4)`, and the tail event
$\{|(R_\sigma x)_0| \ge 2\}$ has strictly positive probability while obeying the Chernoff bound
$\le 2 \exp(-2)$. -/
theorem exists_randomizedHadamard_subgaussian_witness_fin_four :
    ∃ x : EuclideanSpace ℝ (Fin 4),
      ‖x‖ = 2 ∧
      HasSubgaussianMGF (fun σ ↦ randomizedHadamard 2 σ x 0) 1
        (Discrepancy.rademacherPi (Fin 4)) ∧
      (∫ σ, randomizedHadamard 2 σ x 0 ∂Discrepancy.rademacherPi (Fin 4)) = 0 ∧
      0 < (Discrepancy.rademacherPi (Fin 4)).real {σ | 2 ≤ |randomizedHadamard 2 σ x 0|} ∧
      (Discrepancy.rademacherPi (Fin 4)).real {σ | 2 ≤ |randomizedHadamard 2 σ x 0|} ≤
        2 * Real.exp (-2) := by
  -- Step 1: verify Euclidean norm and 1-sub-Gaussianity of coordinate 0
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
  have hx_norm : ‖x‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hx_nn : ‖x‖₊ ^ 2 / (2 : ℝ≥0) ^ 2 = 1 := by
    apply NNReal.coe_injective
    push_cast
    rw [hx_norm]
    norm_num
  have hsubG : HasSubgaussianMGF (fun σ ↦ randomizedHadamard 2 σ x 0) 1
      (Discrepancy.rademacherPi (Fin 4)) := by
    simpa [hx_nn] using hasSubgaussianMGF_randomizedHadamard_apply 2 x 0
  have hmean : (∫ σ, randomizedHadamard 2 σ x 0 ∂Discrepancy.rademacherPi (Fin 4)) = 0 :=
    integral_randomizedHadamard_apply_rademacherPi 2 x 0
  -- Step 2: Chernoff upper bound on the tail probability
  have htail_le : (Discrepancy.rademacherPi (Fin 4)).real
      {σ | 2 ≤ |randomizedHadamard 2 σ x 0|} ≤ 2 * Real.exp (-2) := by
    have hne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_norm
      norm_num at hx_norm
    have h := measureReal_abs_randomizedHadamard_ge_le (m := 2) hne 0 (by norm_num : (0 : ℝ) ≤ 2)
    refine h.trans_eq ?_
    rw [hx_norm]
    norm_num
  -- Step 3: strict positivity of the tail event via the all-ones sign vector
  have htail_pos : 0 < (Discrepancy.rademacherPi (Fin 4)).real
      {σ | 2 ≤ |randomizedHadamard 2 σ x 0|} := by
    let σ₀ : Fin 4 → ℝ := fun _ ↦ 1
    have h0 : (@finProdFinEquiv (2 ^ 1) 2).symm (0 : Fin (2 ^ 1 * 2)) = (0, 0) :=
      (@finProdFinEquiv (2 ^ 1) 2).symm_apply_eq.mpr rfl
    have hrow0 : ∀ k : Fin 4, Matrix.sylvesterMatrix 2 0 k = 1 := fun k ↦ by
      rw [Matrix.sylvesterMatrix_succ_apply 1 0 k, h0, Matrix.sylvesterMatrix_one_apply]
      simp only [Fin.isValue, zero_ne_one, Nat.pow_eq, Nat.reducePow, Nat.reduceMul, false_and,
        ↓reduceIte, mul_one]
    have hval0 : randomizedHadamard 2 σ₀ x 0 = 2 := by
      rw [randomizedHadamard_apply]
      simp only [σ₀, x, mul_one, hrow0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.sqrt_sq zero_le_two]
      norm_num
    have hmem : σ₀ ∈ {σ | 2 ≤ |randomizedHadamard 2 σ x 0|} := by
      simp only [Nat.reducePow, Fin.isValue, Set.mem_ofPred_eq, hval0, Nat.abs_ofNat, le_refl]
    have hsingle_pos : 0 < (Discrepancy.rademacherPi (Fin 4)).real {σ₀} := by
      rw [Discrepancy.rademacherPi_def, Measure.real,
        Measure.pi_singleton (μ := fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) σ₀]
      simp only [σ₀, TauCeti.Probability.rademacherMeasure_singleton, or_true, ↓reduceIte,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    exact hsingle_pos.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr hmem) (measure_ne_top _ _))
  exact ⟨x, hx_norm, hsubG, hmean, htail_pos, htail_le⟩

/-- Negative sharpness witness showing $\forall k, \sigma_k^2 = 1$ cannot be dropped for norm
preservation or left inversion: on `Fin 2` ($m = 1$), $\sigma = (2, 1)$ satisfies $\sigma_1^2 = 1$
and $\sigma \ne 0$, yet $\|R_\sigma e_0\|_2 = 2 \ne 1 = \|e_0\|_2$ and
$R_\sigma^\top (R_\sigma e_0) \ne e_0$. -/
theorem exists_not_norm_randomizedHadamard_of_sq_ne_one :
    ∃ (σ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      σ 1 ^ 2 = 1 ∧ ‖x‖ = 1 ∧
      ‖randomizedHadamard 1 σ x‖ ≠ ‖x‖ ∧
      randomizedHadamardAdj 1 σ (randomizedHadamard 1 σ x) ≠ x := by
  let σ : Fin 2 → ℝ := ![2, 1]
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by simp only [PiLp.norm_single, norm_one, x]
  have hnorm_sq : ‖randomizedHadamard 1 σ x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 2, (randomizedHadamard 1 σ x i) ^ 2) = 4
    rw [Fin.sum_univ_two, randomizedHadamard_apply, randomizedHadamard_apply]
    simp only [Matrix.sylvesterMatrix_one_apply, σ, x, PiLp.single_apply]
    norm_num [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  have hnorm_ne : ‖randomizedHadamard 1 σ x‖ ≠ ‖x‖ := by
    intro heq
    rw [hx_norm] at heq
    have h4 := congrArg (· ^ 2) heq
    rw [hnorm_sq] at h4
    norm_num at h4
  have hnot_inv : randomizedHadamardAdj 1 σ (randomizedHadamard 1 σ x) ≠ x := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    rw [randomizedHadamardAdj_apply] at h0
    simp only [randomizedHadamard_apply, Matrix.sylvesterMatrix_one_apply,
      σ, x, Matrix.cons_val_zero, PiLp.single_apply] at h0
    norm_num at h0
    linarith [inv_sqrt_mul_inv_sqrt zero_le_two]
  exact ⟨σ, x, by norm_num [σ], hx_norm, hnorm_ne, hnot_inv⟩

end Witnesses

end ProbabilityTheory
