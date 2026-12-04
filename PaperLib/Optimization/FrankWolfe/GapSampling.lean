/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FrankWolfe.BlockCoordinate
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Osokin Non-Uniformity Measure and Gap-Adaptive Block-Coordinate Frank–Wolfe

Gap-adaptive block-coordinate Frank–Wolfe (BCFW) theory on Cartesian products
`Set.univ.pi M ⊆ ∀ i : Fin n, E i` of convex subsets in real vector spaces, following Osokin,
Alayrac, Lukasewitz, Dokania, and Lacoste-Julien (ICML 2016):

1. **Osokin non-uniformity measure**: `Optimization.l1Normalize` and
   `Optimization.nonuniformityMeasure`, defined via `ProbabilityTheory.variance` over the uniform
   probability mass function `ProbabilityTheory.uniformPMF (Fin n)`, together with the discrete
   uniform variance formula (`Optimization.variance_uniformPMF_fin`), Osokin's `ℓ₂`/`ℓ₁` identity
   (`Optimization.norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum`,
   `Optimization.nonuniformityMeasure_sq_mul_sum_sq`,
   `Optimization.nonuniformityMeasure_eq_sqrt_mul_norm_div_sum`), unit-to-`√n` range bounds,
   constant/spike/scaling properties, and the `n ^ (1 / 6)` threshold equivalence.
2. **Gap-proportional block sampling distribution**: `Optimization.gapSamplingPMF`, normalizing
   coordinatewise positive parts `max (g i) 0` and falling back to `ProbabilityTheory.uniformPMF`
   when `∑ j, max (g j) 0 = 0`, with exact probability mass and Bochner expectation formulas.
3. **Gap-rescaled open-loop step sizes and adaptive BCFW convergence**:
   `Optimization.osokinGapStepSize`, `Optimization.blockLinearGapVec`, general adaptive
   sample-path iterates `Optimization.adaptiveBCFWIter`, conditional gap-sampling path laws
   `Optimization.gapBCFWPathPMF`, one-step expected suboptimality recurrence
   `Optimization.gapBCFW_one_step_expected_sub_le`, and the global convergence theorem
   `Optimization.expected_sub_le_of_gapBCFW` (with `osokinGapStepSize` and exact block line-search
   corollaries).
4. **Concrete non-degenerate witnesses and unscaled-step sharpness**: asymmetric two-block spike
   witnesses on `Fin 2 → ℝ`, instantiated `O(1 / k)` convergence on `[0, 1]^2`, and a four-block
   quadratic counterexample `Optimization.exists_unscaled_step_gt_osokin_bound` showing failure of
   the Osokin bound under unscaled `blockFrankWolfeStepSize`.

## Main declarations

* `Optimization.l1Normalize`, `Optimization.nonuniformityMeasure`,
  `Optimization.variance_uniformPMF_fin`,
  `Optimization.norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum`,
  `Optimization.nonuniformityMeasure_sq_mul_sum_sq`,
  `Optimization.nonuniformityMeasure_eq_sqrt_mul_norm_div_sum`,
  `Optimization.nonuniformityMeasure_mem_Icc`, `Optimization.nonuniformityMeasure_const`,
  `Optimization.nonuniformityMeasure_single`, `Optimization.nonuniformityMeasure_smul`,
  `Optimization.sqrt_div_cube_le_one_iff`, `Optimization.nonuniformityMeasure_div_cube_le_sqrt`:
  non-uniformity measure and its Euclidean-norm and extremal identities.
* `Optimization.gapSamplingPMF`, `Optimization.gapSamplingPMF_of_sum_eq_zero`,
  `Optimization.gapSamplingPMF_of_sum_pos`, `Optimization.integral_gapSamplingPMF_of_sum_pos`,
  `Optimization.integral_gapSamplingPMF_of_sum_eq_zero`: gap-proportional block sampling PMF.
* `Optimization.osokinGapStepSize`, `Optimization.osokinGapStepSize_mem_Icc`,
  `Optimization.blockLinearGapVec`, `Optimization.adaptiveBCFWIter`,
  `Optimization.gapBCFWPathPMF`, `Optimization.integral_gapBCFWPathPMF_succ`,
  `Optimization.adaptiveBCFWIter_mem_pi`, `Optimization.gapBCFW_one_step_expected_sub_le`,
  `Optimization.expected_sub_le_of_gapBCFW`, `Optimization.expected_sub_le_of_osokinGapStepSize`,
  `Optimization.expected_sub_le_of_exactLineSearch_gapBCFW`: gap-adaptive BCFW trajectories and
  expected primal suboptimality bounds.
* `Optimization.nonuniformityMeasure_fin2_asym_eq_sqrt_two`,
  `Optimization.gapSamplingPMF_fin2_asym_apply_zero`,
  `Optimization.expected_sq_norm_le_osokinGapBCFW_fin2`,
  `Optimization.exists_unscaled_step_gt_osokin_bound`: concrete non-vacuity and sharpness
  witnesses.
-/

public section

noncomputable section

open Set BigOperators MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Optimization

/-! ### Osokin non-uniformity measure -/

section NonuniformityMeasure

/-- Sum-normalized rescaling `(∑ i, x i)⁻¹ • x` of a coordinate vector `x : Fin n → ℝ`
(agreeing with `ℓ₁`-normalization on nonnegative vectors). -/
def l1Normalize {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := (∑ i : Fin n, x i)⁻¹ • x

/-- Defining formula of `l1Normalize`. -/
theorem l1Normalize_def {n : ℕ} (x : Fin n → ℝ) :
    l1Normalize x = (∑ i : Fin n, x i)⁻¹ • x := by rfl

@[simp, grind =]
theorem l1Normalize_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    l1Normalize x i = (∑ j : Fin n, x j)⁻¹ * x i := by rfl

@[simp, grind =]
theorem l1Normalize_zero (n : ℕ) : l1Normalize (0 : Fin n → ℝ) = 0 := by ext i; simp

private lemma l1Normalize_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    l1Normalize (c • x) = l1Normalize x := by
  ext i
  simp only [l1Normalize_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  by_cases hsum : ∑ j : Fin n, x j = 0 <;> [simp [hsum]; field_simp [hc]]

/-- Osokin's *non-uniformity measure* `χ(x) = √(1 + n^2 * Var(l1Normalize x))` on `Fin n → ℝ`
(`n ≠ 0`), measuring concentration of coordinates relative to the uniform distribution on `Fin n`.
-/
def nonuniformityMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) ^ 2 *
    ProbabilityTheory.variance (l1Normalize x) (ProbabilityTheory.uniformPMF (Fin n)).toMeasure)

/-- Defining formula of `nonuniformityMeasure`. -/
theorem nonuniformityMeasure_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    nonuniformityMeasure x = Real.sqrt (1 + (n : ℝ) ^ 2 *
      ProbabilityTheory.variance (l1Normalize x)
        (ProbabilityTheory.uniformPMF (Fin n)).toMeasure) := by rfl

@[simp, grind =]
theorem nonuniformityMeasure_zero (n : ℕ) [NeZero n] :
    nonuniformityMeasure (0 : Fin n → ℝ) = 1 := by
  rw [nonuniformityMeasure_def, l1Normalize_zero, ProbabilityTheory.variance_zero]; simp

private lemma integral_uniformPMF_fin {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    ∫ i, p i ∂(ProbabilityTheory.uniformPMF (Fin n)).toMeasure =
      (n : ℝ)⁻¹ * ∑ i : Fin n, p i := by
  rw [PMF.integral_eq_sum]
  simp only [ProbabilityTheory.toReal_uniformPMF_apply, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]

/-- Explicit variance formula for any vector `p : Fin n → ℝ` under the uniform probability
measure `(ProbabilityTheory.uniformPMF (Fin n)).toMeasure`. -/
theorem variance_uniformPMF_fin {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    ProbabilityTheory.variance p (ProbabilityTheory.uniformPMF (Fin n)).toMeasure =
      (n : ℝ)⁻¹ * ∑ i : Fin n, p i ^ 2 - ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub MeasureTheory.MemLp.of_discrete]
  change ∫ i, (p i) ^ 2 ∂(ProbabilityTheory.uniformPMF (Fin n)).toMeasure -
      (∫ i, p i ∂(ProbabilityTheory.uniformPMF (Fin n)).toMeasure) ^ 2 =
    (n : ℝ)⁻¹ * ∑ i : Fin n, p i ^ 2 - ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) ^ 2
  rw [integral_uniformPMF_fin (fun i ↦ p i ^ 2), integral_uniformPMF_fin p]

private lemma norm_toLp_two_sq {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖(WithLp.toLp 2 x) i‖ ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by change ‖x i‖ ^ 2 = x i ^ 2; rw [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

private lemma nonuniformityMeasure_sq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    nonuniformityMeasure x ^ 2 = 1 + (n : ℝ) ^ 2 * ProbabilityTheory.variance (l1Normalize x)
      (ProbabilityTheory.uniformPMF (Fin n)).toMeasure := by
  rw [nonuniformityMeasure_def]
  exact Real.sq_sqrt (add_nonneg zero_le_one
    (mul_nonneg (sq_nonneg _) (ProbabilityTheory.variance_nonneg _ _)))

/-- **Osokin Lemma 6 (quadratic form).** For any nonnegative `x : Fin n → ℝ` (`n ≠ 0`),
`χ(x)^2 * (∑ i, x i)^2 = n * ‖x‖_2^2`. -/
theorem nonuniformityMeasure_sq_mul_sum_sq {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    nonuniformityMeasure x ^ 2 * (∑ i : Fin n, x i) ^ 2 = (n : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 := by
  set S : ℝ := ∑ i : Fin n, x i
  by_cases hS : S = 0
  · have hx_eq : x = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hx j)).mp hS i (Finset.mem_univ i)
    subst hx_eq; simp [S]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [nonuniformityMeasure_sq, variance_uniformPMF_fin, norm_toLp_two_sq]
    have hsum_sq : ∑ i : Fin n, l1Normalize x i ^ 2 = S⁻¹ ^ 2 * ∑ i : Fin n, x i ^ 2 := by
      simp only [l1Normalize_apply, mul_pow, ← Finset.mul_sum]; rfl
    have hsum_lin : ∑ i : Fin n, l1Normalize x i = 1 := by
      simp only [l1Normalize_apply, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS
    rw [hsum_sq, hsum_lin]
    field_simp [hn_ne, hS]
    ring

/-- **Osokin Lemma 6 (`ℓ₂`/`ℓ₁` identity).** For every nonnegative `x : Fin n → ℝ` (`n ≠ 0`),
`‖x‖_2 = (χ(x) / √n) * ∑ i, x i`. -/
theorem norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ‖WithLp.toLp 2 x‖ = nonuniformityMeasure x / Real.sqrt n * ∑ i : Fin n, x i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hrhs_nn : 0 ≤ nonuniformityMeasure x / Real.sqrt n * ∑ i : Fin n, x i := by
    rw [nonuniformityMeasure_def]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ hx i)
  refine (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
  have hsq := nonuniformityMeasure_sq_mul_sum_sq hx
  field_simp [hn_pos.ne']; linarith

/-- Explicit Euclidean-norm quotient formula for `nonuniformityMeasure x` when `0 < ∑ i, x i`. -/
theorem nonuniformityMeasure_eq_sqrt_mul_norm_div_sum {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : 0 < ∑ i : Fin n, x i) :
    nonuniformityMeasure x = Real.sqrt n * ‖WithLp.toLp 2 x‖ / ∑ i : Fin n, x i := by
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have hnorm := norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum hx
  field_simp [hsqrt_ne, hpos.ne'] at hnorm ⊢; linarith

/-- Lower bound `1 ≤ nonuniformityMeasure x` for all `x : Fin n → ℝ`. -/
theorem one_le_nonuniformityMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    1 ≤ nonuniformityMeasure x := by
  rw [nonuniformityMeasure_def]
  refine Real.one_le_sqrt.mpr ?_
  linarith [mul_nonneg (sq_nonneg (n : ℝ))
    (ProbabilityTheory.variance_nonneg (l1Normalize x)
      (ProbabilityTheory.uniformPMF (Fin n)).toMeasure)]

/-- Upper bound `nonuniformityMeasure x ≤ √n` for every nonnegative `x : Fin n → ℝ`. -/
theorem nonuniformityMeasure_le_sqrt {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    nonuniformityMeasure x ≤ Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hS_nn : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hx_eq : x = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hx j)).mp hS0.symm i (Finset.mem_univ i)
    subst hx_eq; simpa [nonuniformityMeasure_zero] using Real.one_le_sqrt.mpr hn1
  · have hnorm_le : ‖WithLp.toLp 2 x‖ ≤ ∑ i : Fin n, x i := by
      refine (sq_le_sq₀ (norm_nonneg _) hS_nn).mp ?_
      rw [norm_toLp_two_sq]
      have hterm : ∑ i : Fin n, x i ^ 2 ≤ ∑ i : Fin n, x i * ∑ j : Fin n, x j :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)) (hx i)
      simpa [← Finset.sum_mul, sq] using hterm
    rw [nonuniformityMeasure_eq_sqrt_mul_norm_div_sum hx hS_pos, div_le_iff₀ hS_pos]
    exact mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)

/-- **Osokin Lemma 6 (range bounds).** For every nonnegative `x : Fin n → ℝ`,
`nonuniformityMeasure x ∈ Set.Icc 1 (Real.sqrt n)`. -/
theorem nonuniformityMeasure_mem_Icc {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    nonuniformityMeasure x ∈ Set.Icc (1 : ℝ) (Real.sqrt n) :=
  ⟨one_le_nonuniformityMeasure x, nonuniformityMeasure_le_sqrt hx⟩

/-- Constant nonnegative vectors achieve the minimum non-uniformity `χ(const c) = 1`. -/
theorem nonuniformityMeasure_const {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    nonuniformityMeasure (fun _ : Fin n ↦ c) = 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact nonuniformityMeasure_zero n
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsum_pos : 0 < ∑ _i : Fin n, c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_pos hn_pos hc_pos
    rw [nonuniformityMeasure_eq_sqrt_mul_norm_div_sum (fun _ ↦ hc) hsum_pos]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin n ↦ c)‖ = Real.sqrt n * c := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖(WithLp.toLp 2 (fun _ : Fin n ↦ c)) i‖ ^ 2 = (n : ℝ) * c ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; rw [Real.norm_eq_abs, sq_abs]
      rw [hsum, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hc]
    rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hn_pos.le, div_self (mul_ne_zero hn_pos.ne' hc_pos.ne')]

/-- Single-coordinate positive spikes achieve the maximum non-uniformity `χ(e_i • c) = √n`. -/
theorem nonuniformityMeasure_single {n : ℕ} [NeZero n] (i : Fin n) {c : ℝ} (hc : 0 < c) :
    nonuniformityMeasure (Pi.single i c) = Real.sqrt n := by
  have hx_nn : ∀ j : Fin n, 0 ≤ (Pi.single i c : Fin n → ℝ) j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [hc.le]
    · simp [hj]
  have hsum : ∑ j : Fin n, (Pi.single i c : Fin n → ℝ) j = c := by simp
  rw [nonuniformityMeasure_eq_sqrt_mul_norm_div_sum hx_nn (by rwa [hsum]), hsum]
  have hnorm : ‖WithLp.toLp 2 (Pi.single i c : Fin n → ℝ)‖ = c := by
    refine (sq_eq_sq₀ (norm_nonneg _) hc.le).mp ?_
    rw [norm_toLp_two_sq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hnorm, mul_div_cancel_right₀ _ hc.ne']

/-- Positive scaling invariance of `nonuniformityMeasure`. -/
theorem nonuniformityMeasure_smul {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    nonuniformityMeasure (c • x) = nonuniformityMeasure x := by
  rw [nonuniformityMeasure_def, nonuniformityMeasure_def, l1Normalize_smul_of_ne_zero hc.ne']

/-- Threshold equivalence `√n / χ^3 ≤ 1 ↔ n^(1 / 6) ≤ χ` for `χ > 0` (`n ≠ 0`). -/
theorem sqrt_div_cube_le_one_iff {n : ℕ} [NeZero n] {χ : ℝ} (hχ : 0 < χ) :
    Real.sqrt n / χ ^ 3 ≤ 1 ↔ (n : ℝ) ^ ((1 : ℝ) / 6) ≤ χ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_one (pow_pos hχ 3)]
  constructor
  · intro h
    have hsq : (n : ℝ) ≤ χ ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt hn_pos.le, ← pow_mul] at this
    refine (Real.rpow_le_rpow hn_pos.le hsq (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hχ.le]; norm_num
  · intro h
    have hrpow : (n : ℝ) ≤ χ ^ (6 : ℕ) := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) h 6
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show (1 : ℝ) / 6 * (6 : ℕ) = 1 by norm_num, Real.rpow_one] at this
    have hsq : (Real.sqrt n) ^ 2 ≤ (χ ^ 3) ^ 2 := by rwa [Real.sq_sqrt hn_pos.le, ← pow_mul]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (pow_pos hχ 3).le).mp (by simpa [sq] using hsq)

/-- Worst-case ratio bound `χ(C) / χ(g)^3 ≤ √n` for nonnegative vectors `C` and `g`. -/
theorem nonuniformityMeasure_div_cube_le_sqrt {n : ℕ} [NeZero n] {C g : Fin n → ℝ}
    (hC : ∀ i, 0 ≤ C i) (_hg : ∀ i, 0 ≤ g i) :
    nonuniformityMeasure C / nonuniformityMeasure g ^ 3 ≤ Real.sqrt n := by
  have hC_nn : 0 ≤ nonuniformityMeasure C := by
    rw [nonuniformityMeasure_def]; exact Real.sqrt_nonneg _
  exact (div_le_self hC_nn (one_le_pow₀ (one_le_nonuniformityMeasure g))).trans
    (nonuniformityMeasure_le_sqrt hC)

private lemma nonuniformityMeasure_div_cube_pos {n : ℕ} [NeZero n] (C g : Fin n → ℝ) :
    0 < nonuniformityMeasure C / nonuniformityMeasure g ^ 3 :=
  div_pos (lt_of_lt_of_le one_pos (one_le_nonuniformityMeasure C))
    (pow_pos (lt_of_lt_of_le one_pos (one_le_nonuniformityMeasure g)) 3)

end NonuniformityMeasure

/-! ### Gap-proportional block sampling distribution -/

section GapSamplingPMF

/-- Gap-proportional block sampling `PMF (Fin n)`: assigns probability `g_i^+ / ∑ j, g_j^+` to
block `i` where `g_i^+ = max (g i) 0`, and falls back to `ProbabilityTheory.uniformPMF (Fin n)`
when `∑ j, max (g j) 0 = 0`. -/
def gapSamplingPMF {n : ℕ} [NeZero n] (g : Fin n → ℝ) : PMF (Fin n) :=
  if hzero : ∑ j : Fin n, max (g j) 0 = 0 then
    ProbabilityTheory.uniformPMF (Fin n)
  else
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (max (g i) 0 / ∑ j : Fin n, max (g j) 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (le_max_right _ _)
        (Finset.sum_nonneg fun j _ ↦ le_max_right _ _), ← Finset.sum_div, div_self hzero,
        ENNReal.ofReal_one])

/-- Defining conditional formula of `gapSamplingPMF`. -/
theorem gapSamplingPMF_def {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    gapSamplingPMF g = if hzero : ∑ j : Fin n, max (g j) 0 = 0 then
        ProbabilityTheory.uniformPMF (Fin n)
      else
        PMF.ofFintype (fun i ↦ ENNReal.ofReal (max (g i) 0 / ∑ j : Fin n, max (g j) 0)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (le_max_right _ _)
            (Finset.sum_nonneg fun j _ ↦ le_max_right _ _), ← Finset.sum_div, div_self hzero,
            ENNReal.ofReal_one]) := by rfl

/-- When `g` is coordinatewise nonnegative with total sum `0`, `gapSamplingPMF g` equals the
uniform distribution `ProbabilityTheory.uniformPMF (Fin n)`. -/
theorem gapSamplingPMF_of_sum_eq_zero {n : ℕ} [NeZero n] {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hzero : ∑ j : Fin n, g j = 0) :
    gapSamplingPMF g = ProbabilityTheory.uniformPMF (Fin n) := by
  have hmax : ∑ j : Fin n, max (g j) 0 = 0 := by simpa [fun j ↦ max_eq_left (hg j)] using hzero
  rw [gapSamplingPMF_def]; split_ifs; rfl

/-- When `g` is coordinatewise nonnegative with strictly positive sum `∑ j, g j > 0`, the real
mass assigned to block `i` is `g i / ∑ j, g j`. -/
theorem gapSamplingPMF_of_sum_pos {n : ℕ} [NeZero n] {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hpos : 0 < ∑ j : Fin n, g j) (i : Fin n) :
    (gapSamplingPMF g i).toReal = g i / ∑ j : Fin n, g j := by
  have hmax_each : ∀ j, max (g j) 0 = g j := fun j ↦ max_eq_left (hg j)
  have hmax_sum : ∑ j : Fin n, max (g j) 0 = ∑ j : Fin n, g j :=
    Finset.sum_congr rfl fun j _ ↦ hmax_each j
  rw [gapSamplingPMF_def]
  split_ifs with h
  · exact absurd (hmax_sum ▸ h) hpos.ne'
  · rw [PMF.ofFintype_apply, hmax_each, hmax_sum]
    exact ENNReal.toReal_ofReal (div_nonneg (hg i) hpos.le)

/-- Bochner expectation under `gapSamplingPMF g` when `g ≥ 0` and `0 < ∑ j, g j`. -/
theorem integral_gapSamplingPMF_of_sum_pos {n : ℕ} [NeZero n] {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hpos : 0 < ∑ j : Fin n, g j) (φ : Fin n → ℝ) :
    ∫ i, φ i ∂(gapSamplingPMF g).toMeasure = ∑ i : Fin n, (g i / ∑ j : Fin n, g j) * φ i := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, gapSamplingPMF_of_sum_pos hg hpos i]

/-- Bochner expectation under `gapSamplingPMF g` when `g ≥ 0` and `∑ j, g j = 0`. -/
theorem integral_gapSamplingPMF_of_sum_eq_zero {n : ℕ} [NeZero n] {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hzero : ∑ j : Fin n, g j = 0) (φ : Fin n → ℝ) :
    ∫ i, φ i ∂(gapSamplingPMF g).toMeasure = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i := by
  rw [gapSamplingPMF_of_sum_eq_zero hg hzero, integral_uniformPMF_fin]

end GapSamplingPMF

/-! ### Osokin gap-adaptive BCFW trajectory, step sizes, and expected convergence -/

section GapAdaptiveBCFW

/-- Osokin's *gap-rescaled open-loop step size* `γ_k / χ(g)^2`, shrinking the uniform block step
size `blockFrankWolfeStepSize n k` by the squared non-uniformity `nonuniformityMeasure g ^ 2`. -/
def osokinGapStepSize (n k : ℕ) [NeZero n] (g : Fin n → ℝ) : ℝ :=
  blockFrankWolfeStepSize n k / nonuniformityMeasure g ^ 2

/-- Defining formula of `osokinGapStepSize`. -/
theorem osokinGapStepSize_def (n k : ℕ) [NeZero n] (g : Fin n → ℝ) :
    osokinGapStepSize n k g = blockFrankWolfeStepSize n k / nonuniformityMeasure g ^ 2 := by rfl

@[simp, grind =]
theorem osokinGapStepSize_zero (n : ℕ) [NeZero n] (g : Fin n → ℝ) :
    osokinGapStepSize n 0 g = (nonuniformityMeasure g ^ 2)⁻¹ := by
  rw [osokinGapStepSize_def, blockFrankWolfeStepSize_zero, one_div]

/-- For `n ≠ 0`, `osokinGapStepSize n k g` is strictly positive. -/
theorem osokinGapStepSize_pos {n : ℕ} [NeZero n] (k : ℕ) (g : Fin n → ℝ) :
    0 < osokinGapStepSize n k g := by
  rw [osokinGapStepSize_def]
  exact div_pos (blockFrankWolfeStepSize_pos k)
    (pow_pos (lt_of_lt_of_le one_pos (one_le_nonuniformityMeasure g)) 2)

/-- For `n ≠ 0`, `osokinGapStepSize n k g` is nonnegative. -/
theorem osokinGapStepSize_nonneg {n : ℕ} [NeZero n] (k : ℕ) (g : Fin n → ℝ) :
    0 ≤ osokinGapStepSize n k g := (osokinGapStepSize_pos k g).le

/-- For `n ≠ 0`, `osokinGapStepSize n k g ≤ 1` since `blockFrankWolfeStepSize n k ≤ 1` and
`1 ≤ nonuniformityMeasure g ^ 2`. -/
theorem osokinGapStepSize_le_one {n : ℕ} [NeZero n] (k : ℕ) (g : Fin n → ℝ) :
    osokinGapStepSize n k g ≤ 1 := by
  rw [osokinGapStepSize_def]
  exact (div_le_self (blockFrankWolfeStepSize_nonneg n k)
    (one_le_pow₀ (one_le_nonuniformityMeasure g))).trans (blockFrankWolfeStepSize_le_one n k)

/-- Every Osokin gap-rescaled step size lies in `[0, 1]`. -/
theorem osokinGapStepSize_mem_Icc {n : ℕ} [NeZero n] (k : ℕ) (g : Fin n → ℝ) :
    osokinGapStepSize n k g ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨osokinGapStepSize_nonneg k g, osokinGapStepSize_le_one k g⟩

section Trajectories

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Coordinatewise block linear-minimization gap vector `i ↦ df x i (x i - oracle x i)` at `x`. -/
def blockLinearGapVec (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (x : ∀ i, E i) : Fin n → ℝ :=
  fun i ↦ df x i (x i - oracle x i)

/-- Defining formula of `blockLinearGapVec`. -/
theorem blockLinearGapVec_def (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (x : ∀ i, E i) :
    blockLinearGapVec df oracle x = fun i ↦ df x i (x i - oracle x i) := by rfl

@[simp, grind =]
theorem blockLinearGapVec_apply (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (x : ∀ i, E i) (i : Fin n) :
    blockLinearGapVec df oracle x i = df x i (x i - oracle x i) := by rfl

/-- At a feasible point `x ∈ Set.univ.pi M` with an exact block LMO `oracle`, every coordinate of
`blockLinearGapVec df oracle x` is nonnegative. -/
theorem blockLinearGapVec_nonneg {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {oracle : (∀ i, E i) → ∀ i, E i} {x : ∀ i, E i}
    (hx : x ∈ Set.univ.pi M)
    (horacle : ∀ i, oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (i : Fin n) : 0 ≤ blockLinearGapVec df oracle x i := by
  rw [blockLinearGapVec_apply, map_sub]; linarith [(horacle i).2 (x i) (hx i trivial)]

/-- General adaptive block-coordinate Frank–Wolfe sample-path iterate `x^{(k)}(ω)` under an
arbitrary state-dependent step-size rule `stepRule : ℕ → (∀ i, E i) → Fin n → ℝ`. -/
def adaptiveBCFWIter (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) : ∀ k : ℕ, (Fin k → Fin n) → ∀ i, E i
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
      let xk := adaptiveBCFWIter x₀ oracle stepRule k (Fin.init ω)
      let i := ω (Fin.last k)
      blockConvexUpdate xk i (oracle xk i) (stepRule k xk i)

@[simp, grind =]
theorem adaptiveBCFWIter_zero (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) (ω : Fin 0 → Fin n) :
    adaptiveBCFWIter x₀ oracle stepRule 0 ω = x₀ := by rfl

@[simp, grind =]
theorem adaptiveBCFWIter_succ (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) (k : ℕ) (ω : Fin (k + 1) → Fin n) :
    adaptiveBCFWIter x₀ oracle stepRule (k + 1) ω =
      blockConvexUpdate (adaptiveBCFWIter x₀ oracle stepRule k (Fin.init ω)) (ω (Fin.last k))
        (oracle (adaptiveBCFWIter x₀ oracle stepRule k (Fin.init ω)) (ω (Fin.last k)))
        (stepRule k (adaptiveBCFWIter x₀ oracle stepRule k (Fin.init ω)) (ω (Fin.last k))) := by rfl

/-- Appending block choice `i : Fin n` to path `ω : Fin k → Fin n` performs a single block
update from `adaptiveBCFWIter x₀ oracle stepRule k ω` using `stepRule k`. -/
theorem adaptiveBCFWIter_snoc (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) (k : ℕ) (ω : Fin k → Fin n) (i : Fin n) :
    adaptiveBCFWIter x₀ oracle stepRule (k + 1) (Fin.snoc ω i) =
      blockConvexUpdate (adaptiveBCFWIter x₀ oracle stepRule k ω) i
        (oracle (adaptiveBCFWIter x₀ oracle stepRule k ω) i)
        (stepRule k (adaptiveBCFWIter x₀ oracle stepRule k ω) i) := by
  rw [adaptiveBCFWIter_succ, Fin.init_snoc, Fin.snoc_last]

/-- Sample-path feasibility of `adaptiveBCFWIter` on `Set.univ.pi M` whenever `x₀ ∈ Set.univ.pi M`,
`oracle` maps feasible points into `M`, and `stepRule` takes values in `[0, 1]`. -/
theorem adaptiveBCFWIter_mem_pi {M : ∀ i, Set (E i)} (hM : ∀ i, Convex ℝ (M i))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi M) {oracle : (∀ i, E i) → ∀ i, E i}
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i, oracle x i ∈ M i)
    {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hstep : ∀ k, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule k x i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (ω : Fin k → Fin n) :
    adaptiveBCFWIter x₀ oracle stepRule k ω ∈ Set.univ.pi M := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [adaptiveBCFWIter_succ]
    have hxk := ih (Fin.init ω)
    exact blockConvexUpdate_mem_pi hM hxk (horacle _ hxk (ω (Fin.last k)))
      (hstep k _ hxk (ω (Fin.last k)))

/-- Adaptive `k`-step gap-sampling path law on `Fin k → Fin n` (`n ≠ 0`), selecting each next
block `ω (Fin.last k)` conditionally from `gapSamplingPMF (blockLinearGapVec df oracle x_k)`. -/
def gapBCFWPathPMF [NeZero n] (x₀ : ∀ i, E i) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) :
    ∀ k : ℕ, PMF (Fin k → Fin n)
  | 0 => PMF.ofFintype (fun _ ↦ 1) (by simp)
  | k + 1 => PMF.ofFintype (fun ω ↦
      let ω' := Fin.init ω
      let xk := adaptiveBCFWIter x₀ oracle stepRule k ω'
      gapBCFWPathPMF x₀ df oracle stepRule k ω' *
        gapSamplingPMF (blockLinearGapVec df oracle xk) (ω (Fin.last k))) (by
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin n)),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
      have h1 : ∀ ω', ∑ i, gapSamplingPMF (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule k ω')) i = 1 :=
        fun _ ↦ (tsum_fintype _).symm.trans (gapSamplingPMF _).tsum_coe
      simp_rw [← Finset.mul_sum, h1, mul_one]
      exact (tsum_fintype _).symm.trans (gapBCFWPathPMF x₀ df oracle stepRule k).tsum_coe)

/-- At horizon `k = 0`, `gapBCFWPathPMF` assigns mass `1` to the empty path. -/
theorem gapBCFWPathPMF_zero [NeZero n] (x₀ : ∀ i, E i) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ)
    (ω : Fin 0 → Fin n) : gapBCFWPathPMF x₀ df oracle stepRule 0 ω = 1 := by rfl

/-- Conditional Markov factorization of `gapBCFWPathPMF` at horizon `k + 1`. -/
theorem gapBCFWPathPMF_succ [NeZero n] (x₀ : ∀ i, E i) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (oracle : (∀ i, E i) → ∀ i, E i) (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ)
    (k : ℕ) (ω : Fin (k + 1) → Fin n) :
    gapBCFWPathPMF x₀ df oracle stepRule (k + 1) ω =
      gapBCFWPathPMF x₀ df oracle stepRule k (Fin.init ω) *
        gapSamplingPMF (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule k (Fin.init ω))) (ω (Fin.last k)) := by rfl

/-- Bochner expectation at horizon `k = 0` under `gapBCFWPathPMF` evaluates `φ` at `ω₀`. -/
theorem integral_gapBCFWPathPMF_zero [NeZero n] (x₀ : ∀ i, E i)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) (φ : (Fin 0 → Fin n) → ℝ) (ω₀ : Fin 0 → Fin n) :
    ∫ ω, φ ω ∂(gapBCFWPathPMF x₀ df oracle stepRule 0).toMeasure = φ ω₀ := by
  rw [PMF.integral_eq_sum]
  have huniq : (Finset.univ : Finset (Fin 0 → Fin n)) = {ω₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ ω₀, fun ω _ ↦ Subsingleton.elim ω ω₀⟩
  rw [huniq, Finset.sum_singleton, gapBCFWPathPMF_zero, ENNReal.toReal_one, one_smul]

/-- Tower-property decomposition of Bochner expectations under `gapBCFWPathPMF` from horizon `k`
to `k + 1`. -/
theorem integral_gapBCFWPathPMF_succ [NeZero n] (x₀ : ∀ i, E i)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (oracle : (∀ i, E i) → ∀ i, E i)
    (stepRule : ℕ → (∀ i, E i) → Fin n → ℝ) (k : ℕ) (φ : (Fin (k + 1) → Fin n) → ℝ) :
    ∫ ω, φ ω ∂(gapBCFWPathPMF x₀ df oracle stepRule (k + 1)).toMeasure =
      ∫ ω', (∫ i, φ (Fin.snoc ω' i)
        ∂(gapSamplingPMF (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule k ω'))).toMeasure)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin n)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [PMF.integral_eq_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snocEquiv_apply, gapBCFWPathPMF_succ, Fin.init_snoc, Fin.snoc_last, ENNReal.toReal_mul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma sum_mul_le_norm_toLp_two_mul {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : Fin m, a i * b i ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toLp_two_sq, norm_toLp_two_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private lemma one_step_gap_sampling_sub_le [NeZero n] {M : ∀ i, Set (E i)} {Cblock : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x z : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {step : Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx : x ∈ Set.univ.pi M) (hz : z ∈ Set.univ.pi M)
    (horacle : ∀ y ∈ Set.univ.pi M, ∀ i,
      oracle y i ∈ M i ∧ ∀ w_i ∈ M i, df y i (oracle y i) ≤ df y i w_i) (k : ℕ)
    (hdom : ∀ i, f (blockConvexUpdate x i (oracle x i) (step i)) ≤
      f (blockConvexUpdate x i (oracle x i)
        (osokinGapStepSize n k (blockLinearGapVec df oracle x)))) :
    (∫ i, f (blockConvexUpdate x i (oracle x i) (step i))
        ∂(gapSamplingPMF (blockLinearGapVec df oracle x)).toMeasure) - f z ≤
      (1 - blockFrankWolfeStepSize n k / (n : ℝ)) * (f x - f z) +
        (nonuniformityMeasure Cblock /
          nonuniformityMeasure (blockLinearGapVec df oracle x) ^ 3) *
          ((∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2) := by
  set g : Fin n → ℝ := blockLinearGapVec df oracle x
  set γk : ℝ := blockFrankWolfeStepSize n k
  set γ : ℝ := osokinGapStepSize n k g
  set S : ℝ := ∑ i : Fin n, g i
  set Csum : ℝ := ∑ i : Fin n, Cblock i
  have hg_nn : ∀ i, 0 ≤ g i := blockLinearGapVec_nonneg hx (horacle x hx)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hg_nn i
  have hC_nn : ∀ i, 0 ≤ Cblock i := hcurv.nonneg
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ ↦ hC_nn i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hγk_nn : 0 ≤ γk := blockFrankWolfeStepSize_nonneg n k
  have hgap : f x - f z ≤ S := sub_le_sum_block_gap hsupp hx hz (horacle x hx)
  have hpt : ∀ i : Fin n, f (blockConvexUpdate x i (oracle x i) (step i)) ≤
      f x - γ * g i + Cblock i / 2 * γ ^ 2 := fun i ↦ by
    have hb := hcurv.bound hx i (horacle x hx i).1 (osokinGapStepSize_mem_Icc k g)
    have hneg : df x i (oracle x i - x i) = -g i := by
      rw [← neg_sub (x i) (oracle x i), map_neg]; rfl
    rw [hneg] at hb; linarith [hdom i]
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hg_zero : ∀ i, g i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hg_nn j)).mp hS0.symm i (Finset.mem_univ i)
    have hg_eq0 : g = 0 := funext hg_zero
    have hγ_eq : γ = γk := by simp [γ, γk, osokinGapStepSize_def, hg_eq0, nonuniformityMeasure_zero]
    have h1m_le : 1 - γk / (n : ℝ) ≤ 1 := by
      linarith [div_nonneg hγk_nn hn_pos.le]
    have hsub_le : f x - f z ≤ (1 - γk / (n : ℝ)) * (f x - f z) := by nlinarith
    have hχ_ge : 1 ≤ nonuniformityMeasure Cblock / nonuniformityMeasure g ^ 3 := by
      rw [hg_eq0, nonuniformityMeasure_zero, one_pow, div_one]
      exact one_le_nonuniformityMeasure Cblock
    have hquad_le : Csum / (2 * (n : ℝ)) * γk ^ 2 ≤
        (nonuniformityMeasure Cblock / nonuniformityMeasure g ^ 3) *
          (Csum / (2 * (n : ℝ)) * γk ^ 2) :=
      le_mul_of_one_le_left (by positivity) hχ_ge
    rw [integral_gapSamplingPMF_of_sum_eq_zero hg_nn hS0.symm]
    have hsum_step : ∑ i : Fin n, f (blockConvexUpdate x i (oracle x i) (step i)) ≤
        (n : ℝ) * f x + Csum / 2 * γk ^ 2 := by
      calc ∑ i : Fin n, f (blockConvexUpdate x i (oracle x i) (step i))
          ≤ ∑ i : Fin n, (f x + Cblock i / 2 * γk ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 := hpt i; rwa [hg_zero i, mul_zero, sub_zero, hγ_eq] at h1
        _ = (n : ℝ) * f x + Csum / 2 * γk ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    have hdiv := mul_le_mul_of_nonneg_left hsum_step (inv_nonneg.mpr hn_pos.le)
    have halg : (n : ℝ)⁻¹ * ((n : ℝ) * f x + Csum / 2 * γk ^ 2) - f z =
        (f x - f z) + Csum / (2 * (n : ℝ)) * γk ^ 2 := by field_simp [hn_pos.ne']; ring
    linarith
  · rw [integral_gapSamplingPMF_of_sum_pos hg_nn hS_pos]
    have hsum_step : ∑ i : Fin n, (g i / S) * f (blockConvexUpdate x i (oracle x i) (step i)) ≤
        f x - (γ / S) * ∑ i : Fin n, g i ^ 2 +
          (γ ^ 2 / (2 * S)) * ∑ i : Fin n, g i * Cblock i := by
      refine (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hpt i) (div_nonneg (hg_nn i) hS_pos.le)).trans_eq ?_
      have hterm : ∀ i : Fin n, (g i / S) * (f x - γ * g i + Cblock i / 2 * γ ^ 2) =
          (f x / S) * g i - (γ / S) * g i ^ 2 + (γ ^ 2 / (2 * S)) * (g i * Cblock i) :=
        fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show (f x / S) * ∑ i : Fin n, g i = f x from div_mul_cancel₀ _ hS_pos.ne']
    have hχg_pos : 0 < nonuniformityMeasure g :=
      lt_of_lt_of_le one_pos (one_le_nonuniformityMeasure g)
    have hquad_g : ∑ i : Fin n, g i ^ 2 = nonuniformityMeasure g ^ 2 * S ^ 2 / (n : ℝ) := by
      have hsq := nonuniformityMeasure_sq_mul_sum_sq hg_nn
      rw [← norm_toLp_two_sq g, eq_div_iff hn_pos.ne']; linarith
    have hlin_id : (γ / S) * ∑ i : Fin n, g i ^ 2 = (γk / (n : ℝ)) * S := by
      rw [hquad_g]
      change (γk / nonuniformityMeasure g ^ 2 / S) *
        (nonuniformityMeasure g ^ 2 * S ^ 2 / (n : ℝ)) = (γk / (n : ℝ)) * S
      field_simp [hχg_pos.ne', hS_pos.ne', hn_pos.ne']
    have hnorm_prod : ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 Cblock‖ =
        (nonuniformityMeasure g * nonuniformityMeasure Cblock / (n : ℝ)) * (S * Csum) := by
      rw [norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum hg_nn,
        norm_piLp_two_eq_nonuniformityMeasure_div_sqrt_mul_sum hC_nn]
      calc (nonuniformityMeasure g / Real.sqrt n * S) *
            (nonuniformityMeasure Cblock / Real.sqrt n * Csum)
          = nonuniformityMeasure g * nonuniformityMeasure Cblock /
              (Real.sqrt n * Real.sqrt n) * (S * Csum) := by ring
        _ = (nonuniformityMeasure g * nonuniformityMeasure Cblock / (n : ℝ)) * (S * Csum) := by
            rw [Real.mul_self_sqrt hn_pos.le]
    have hquad_term : (γ ^ 2 / (2 * S)) * ∑ i : Fin n, g i * Cblock i ≤
        (nonuniformityMeasure Cblock / nonuniformityMeasure g ^ 3) *
          (Csum / (2 * (n : ℝ)) * γk ^ 2) := by
      refine (mul_le_mul_of_nonneg_left
        ((sum_mul_le_norm_toLp_two_mul hg_nn hC_nn).trans_eq hnorm_prod)
        (show (0 : ℝ) ≤ γ ^ 2 / (2 * S) by positivity)).trans_eq ?_
      change ((γk / nonuniformityMeasure g ^ 2) ^ 2 / (2 * S)) *
          ((nonuniformityMeasure g * nonuniformityMeasure Cblock / (n : ℝ)) * (S * Csum)) =
        (nonuniformityMeasure Cblock / nonuniformityMeasure g ^ 3) *
          (Csum / (2 * (n : ℝ)) * γk ^ 2)
      field_simp [hχg_pos.ne', hS_pos.ne', hn_pos.ne']
    have hlin_gap : (γk / (n : ℝ)) * (f x - f z) ≤ (γ / S) * ∑ i : Fin n, g i ^ 2 := by
      rw [hlin_id]; exact mul_le_mul_of_nonneg_left hgap (div_nonneg hγk_nn hn_pos.le)
    linarith

/-- **One-step expected suboptimality recurrence for gap-adaptive BCFW.** For any feasible
`stepRule` dominating `osokinGapStepSize`, comparator `z ∈ Set.univ.pi M`, and iteration `k`,
`E[f(x^{(k+1)})] - f(z)` satisfies the Osokin one-step expected decrease recurrence. -/
theorem gapBCFW_one_step_expected_sub_le [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ z : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx₀ : x₀ ∈ Set.univ.pi M) (hz : z ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ w_i ∈ M i, df x i (oracle x i) ≤ df x i w_i)
    (hstep : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule t x i ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i,
      f (blockConvexUpdate x i (oracle x i) (stepRule t x i)) ≤
        f (blockConvexUpdate x i (oracle x i)
          (osokinGapStepSize n t (blockLinearGapVec df oracle x)))) (k : ℕ) :
    ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule (k + 1) ω)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule (k + 1)).toMeasure - f z ≤
      (1 - blockFrankWolfeStepSize n k / (n : ℝ)) *
        (∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule k ω)
            ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure - f z) +
        (∫ ω, nonuniformityMeasure Cblock /
            nonuniformityMeasure (blockLinearGapVec df oracle
              (adaptiveBCFWIter x₀ oracle stepRule k ω)) ^ 3
            ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure) *
          ((∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2) := by
  rw [integral_gapBCFWPathPMF_succ]; simp_rw [adaptiveBCFWIter_snoc]
  set μ := (gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure
  let Φ : (Fin k → Fin n) → ℝ := fun ω' ↦
    ∫ i, f (blockConvexUpdate (adaptiveBCFWIter x₀ oracle stepRule k ω') i
        (oracle (adaptiveBCFWIter x₀ oracle stepRule k ω') i)
        (stepRule k (adaptiveBCFWIter x₀ oracle stepRule k ω') i))
      ∂(gapSamplingPMF (blockLinearGapVec df oracle
        (adaptiveBCFWIter x₀ oracle stepRule k ω'))).toMeasure
  let F : (Fin k → Fin n) → ℝ := fun ω' ↦ f (adaptiveBCFWIter x₀ oracle stepRule k ω') - f z
  let χr : (Fin k → Fin n) → ℝ := fun ω' ↦
    nonuniformityMeasure Cblock / nonuniformityMeasure (blockLinearGapVec df oracle
      (adaptiveBCFWIter x₀ oracle stepRule k ω')) ^ 3
  set a : ℝ := 1 - blockFrankWolfeStepSize n k / (n : ℝ)
  set b : ℝ := (∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2
  have hinner : ∀ ω', Φ ω' - f z ≤ a * F ω' + χr ω' * b := fun ω' ↦ by
    have hxk := adaptiveBCFWIter_mem_pi hM hx₀ (fun y hy i ↦ (horacle y hy i).1) hstep k ω'
    exact one_step_gap_sampling_sub_le hcurv hsupp hxk hz horacle k (hdom k _ hxk)
  have hsub1 : (∫ ω', Φ ω' ∂μ) - f z = ∫ ω', (Φ ω' - f z) ∂μ := by
    rw [integral_sub Integrable.of_finite (integrable_const (f z)), integral_const,
      probReal_univ, one_smul]
  have hmono : ∫ ω', (Φ ω' - f z) ∂μ ≤ ∫ ω', (a * F ω' + χr ω' * b) ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite hinner
  have hrhs : ∫ ω', (a * F ω' + χr ω' * b) ∂μ =
      a * ((∫ ω', f (adaptiveBCFWIter x₀ oracle stepRule k ω') ∂μ) - f z) +
        (∫ ω', χr ω' ∂μ) * b := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_mul_const, integral_sub Integrable.of_finite (integrable_const (f z)),
      integral_const, probReal_univ, one_smul]
  change (∫ ω', Φ ω' ∂μ) - f z ≤ a * ((∫ ω', f (adaptiveBCFWIter x₀ oracle stepRule k ω') ∂μ) -
    f z) + (∫ ω', χr ω' ∂μ) * b
  linarith

private lemma expected_sub_le_of_gapBCFW_horizon [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w) (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hstep : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule t x i ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i,
      f (blockConvexUpdate x i (oracle x i) (stepRule t x i)) ≤
        f (blockConvexUpdate x i (oracle x i)
          (osokinGapStepSize n t (blockLinearGapVec df oracle x))))
    (hxStar : xStar ∈ Set.univ.pi M) (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x)
    {k : ℕ} {χBound : ℝ} (hχ0 : 0 ≤ χBound)
    (hχ : ∀ t < k, ∫ ω, nonuniformityMeasure Cblock /
        nonuniformityMeasure (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule t ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle stepRule t).toMeasure ≤ χBound) :
    ∀ m ≤ k, ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule m ω)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule m).toMeasure - f xStar ≤
      blockFrankWolfeStepSize n m * ((∑ i : Fin n, Cblock i) * χBound + (f x₀ - f xStar)) := by
  set Csum : ℝ := ∑ i : Fin n, Cblock i
  set Ctot : ℝ := Csum * χBound + (f x₀ - f xStar)
  have hCχ_nn : 0 ≤ Csum * χBound := mul_nonneg (Finset.sum_nonneg fun i _ ↦ hcurv.nonneg i) hχ0
  have hh0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hmin x₀ hx₀)
  have hCtot_nn : 0 ≤ Ctot := add_nonneg hCχ_nn hh0_nn
  have hCχ_le : Csum * χBound ≤ Ctot := le_add_of_nonneg_right hh0_nn
  intro m hm
  induction m with
  | zero =>
    rw [integral_gapBCFWPathPMF_zero _ _ _ _ _ (fun _ ↦ 0), adaptiveBCFWIter_zero,
      blockFrankWolfeStepSize_zero, one_mul]; linarith
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have hstep_m := gapBCFW_one_step_expected_sub_le hM hcurv hsupp hx₀ hxStar horacle hstep
      hdom m
    have hmul_ih := mul_le_mul_of_nonneg_left (ih hm_lt.le)
      (one_sub_div_natCast_blockFrankWolfeStepSize_nonneg (n := n) m)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hquad_le1 : (∫ ω, nonuniformityMeasure Cblock /
          nonuniformityMeasure (blockLinearGapVec df oracle
            (adaptiveBCFWIter x₀ oracle stepRule m ω)) ^ 3
          ∂(gapBCFWPathPMF x₀ df oracle stepRule m).toMeasure) *
        (Csum / (2 * (n : ℝ)) * blockFrankWolfeStepSize n m ^ 2) ≤
        (Csum * χBound) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n m ^ 2 :=
      (mul_le_mul_of_nonneg_right (hχ m hm_lt)
        (mul_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hcurv.nonneg i) (by positivity))
          (sq_nonneg _))).trans_eq (by ring)
    have hquad_le2 : (Csum * χBound) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n m ^ 2 ≤
        Ctot / (2 * (n : ℝ)) * blockFrankWolfeStepSize n m ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCχ_le (by positivity)) (sq_nonneg _)
    set d : ℝ := (m : ℝ) + 2 * (n : ℝ)
    have hd_pos : 0 < d := by positivity
    have hγ_eq : blockFrankWolfeStepSize n m = (2 * (n : ℝ)) / d := blockFrankWolfeStepSize_def _ _
    have hcomb : ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule (m + 1) ω)
          ∂(gapBCFWPathPMF x₀ df oracle stepRule (m + 1)).toMeasure - f xStar ≤
        (2 * (n : ℝ)) * (d - 1) / d ^ 2 * Ctot := by
      have halg : (1 - ((2 * (n : ℝ)) / d) / (n : ℝ)) * (((2 * (n : ℝ)) / d) * Ctot) +
          Ctot / (2 * (n : ℝ)) * ((2 * (n : ℝ)) / d) ^ 2 =
          (2 * (n : ℝ)) * (d - 1) / d ^ 2 * Ctot := by field_simp [hn_pos.ne', hd_pos.ne']; ring
      rw [hγ_eq] at hstep_m hmul_ih hquad_le1 hquad_le2; linarith
    refine hcomb.trans ?_
    have hd_next : blockFrankWolfeStepSize n (m + 1) = (2 * (n : ℝ)) / (d + 1) := by
      rw [blockFrankWolfeStepSize_def]; simp only [d, Nat.cast_add, Nat.cast_one]; ring
    rw [hd_next]
    refine mul_le_mul_of_nonneg_right ?_ hCtot_nn
    rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    nlinarith [show (d - 1) * (d + 1) ≤ d ^ 2 by nlinarith]

/-- **Expected sublinear convergence rate of gap-adaptive BCFW (Osokin et al., Theorem 2).**
Under block Jaggi curvature `Cblock`, first-order convexity on `Set.univ.pi M`, an exact block
LMO `oracle`, a feasible step-size rule dominating `osokinGapStepSize`, and a uniform upper
bound `χBound` on `E[χ(Cblock) / χ(g(x^{(t)}))^3]`, for every `k : ℕ`,
`E[f(x^{(k)})] - f(xStar) ≤ (2n / (k + 2n)) * ((∑ i, Cblock i) * χBound + (f x₀ - f xStar))`. -/
theorem expected_sub_le_of_gapBCFW [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w) (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hstep : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule t x i ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i,
      f (blockConvexUpdate x i (oracle x i) (stepRule t x i)) ≤
        f (blockConvexUpdate x i (oracle x i)
          (osokinGapStepSize n t (blockLinearGapVec df oracle x))))
    (hxStar : xStar ∈ Set.univ.pi M) (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x) {χBound : ℝ}
    (hχ : ∀ t : ℕ, ∫ ω, nonuniformityMeasure Cblock /
        nonuniformityMeasure (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule t ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle stepRule t).toMeasure ≤ χBound) (k : ℕ) :
    ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule k ω)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure - f xStar ≤
      blockFrankWolfeStepSize n k * ((∑ i : Fin n, Cblock i) * χBound + (f x₀ - f xStar)) := by
  have hχ0 := hχ 0
  rw [integral_gapBCFWPathPMF_zero _ _ _ _ _ (fun _ ↦ 0), adaptiveBCFWIter_zero] at hχ0
  exact expected_sub_le_of_gapBCFW_horizon hM hcurv hsupp hx₀ horacle hstep hdom hxStar hmin
    ((nonuniformityMeasure_div_cube_pos Cblock _).le.trans hχ0) (fun t _ ↦ hχ t) k le_rfl

/-- Finite-horizon version of `expected_sub_le_of_gapBCFW` requiring the expected
non-uniformity ratio bound `≤ χBound` only for iterations `t < k` (`0 < k`). -/
theorem expected_sub_le_of_gapBCFW_of_lt [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w) (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hstep : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule t x i ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i,
      f (blockConvexUpdate x i (oracle x i) (stepRule t x i)) ≤
        f (blockConvexUpdate x i (oracle x i)
          (osokinGapStepSize n t (blockLinearGapVec df oracle x))))
    (hxStar : xStar ∈ Set.univ.pi M) (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x)
    {k : ℕ} (hk : 0 < k) {χBound : ℝ}
    (hχ : ∀ t < k, ∫ ω, nonuniformityMeasure Cblock /
        nonuniformityMeasure (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule t ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle stepRule t).toMeasure ≤ χBound) :
    ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule k ω)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure - f xStar ≤
      blockFrankWolfeStepSize n k * ((∑ i : Fin n, Cblock i) * χBound + (f x₀ - f xStar)) := by
  have hχ0 := hχ 0 hk
  rw [integral_gapBCFWPathPMF_zero _ _ _ _ _ (fun _ ↦ 0), adaptiveBCFWIter_zero] at hχ0
  exact expected_sub_le_of_gapBCFW_horizon hM hcurv hsupp hx₀ horacle hstep hdom hxStar hmin
    ((nonuniformityMeasure_div_cube_pos Cblock _).le.trans hχ0) hχ k le_rfl

/-- Convergence of gap-adaptive BCFW using the open-loop Osokin step rule
`osokinGapStepSize n t (blockLinearGapVec df oracle x)`. -/
theorem expected_sub_le_of_osokinGapStepSize [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w) (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hxStar : xStar ∈ Set.univ.pi M) (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x) {χBound : ℝ}
    (hχ : ∀ t : ℕ, ∫ ω, nonuniformityMeasure Cblock /
        nonuniformityMeasure (blockLinearGapVec df oracle (adaptiveBCFWIter x₀ oracle
          (fun s x _ ↦ osokinGapStepSize n s (blockLinearGapVec df oracle x)) t ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle
          (fun s x _ ↦ osokinGapStepSize n s (blockLinearGapVec df oracle x)) t).toMeasure ≤
      χBound) (k : ℕ) :
    ∫ ω, f (adaptiveBCFWIter x₀ oracle
          (fun s x _ ↦ osokinGapStepSize n s (blockLinearGapVec df oracle x)) k ω)
        ∂(gapBCFWPathPMF x₀ df oracle
          (fun s x _ ↦ osokinGapStepSize n s (blockLinearGapVec df oracle x)) k).toMeasure -
      f xStar ≤
      blockFrankWolfeStepSize n k * ((∑ i : Fin n, Cblock i) * χBound + (f x₀ - f xStar)) :=
  expected_sub_le_of_gapBCFW hM hcurv hsupp hx₀ horacle
    (fun t _ _ _ ↦ osokinGapStepSize_mem_Icc t _) (fun _ _ _ _ ↦ le_rfl) hxStar hmin hχ k

/-- Convergence of gap-adaptive BCFW using exact per-block line search over `[0, 1]`. -/
theorem expected_sub_le_of_exactLineSearch_gapBCFW [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} {stepRule : ℕ → (∀ i, E i) → Fin n → ℝ}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w) (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hstep_ls : ∀ t, ∀ x ∈ Set.univ.pi M, ∀ i, stepRule t x i ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        f (blockConvexUpdate x i (oracle x i) (stepRule t x i)) ≤
          f (blockConvexUpdate x i (oracle x i) γ))
    (hxStar : xStar ∈ Set.univ.pi M) (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x) {χBound : ℝ}
    (hχ : ∀ t : ℕ, ∫ ω, nonuniformityMeasure Cblock /
        nonuniformityMeasure (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle stepRule t ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle stepRule t).toMeasure ≤ χBound) (k : ℕ) :
    ∫ ω, f (adaptiveBCFWIter x₀ oracle stepRule k ω)
        ∂(gapBCFWPathPMF x₀ df oracle stepRule k).toMeasure - f xStar ≤
      blockFrankWolfeStepSize n k * ((∑ i : Fin n, Cblock i) * χBound + (f x₀ - f xStar)) :=
  expected_sub_le_of_gapBCFW hM hcurv hsupp hx₀ horacle
    (fun t x hx i ↦ (hstep_ls t x hx i).1)
    (fun t x hx i ↦ (hstep_ls t x hx i).2 _ (osokinGapStepSize_mem_Icc t _)) hxStar hmin hχ k

end Trajectories

end GapAdaptiveBCFW

/-! ### Concrete non-degenerate witnesses and unscaled-step sharpness -/

section Witnesses

/-- Asymmetric initial point `(1, 0)` on `Fin 2 → ℝ` for `x ↦ x 0 ^ 2 + x 1 ^ 2` with block
LMO `0` has gap vector `(2, 0)` and strictly non-uniform measure `χ = √2 > 1`. -/
theorem nonuniformityMeasure_fin2_asym_eq_sqrt_two :
    nonuniformityMeasure (blockLinearGapVec
        (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
        (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ))) = Real.sqrt 2 ∧
      1 < nonuniformityMeasure (blockLinearGapVec
        (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
        (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ))) := by
  have hvec : blockLinearGapVec (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
      (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ)) = Pi.single 0 (2 : ℝ) := by ext i; fin_cases i <;> simp
  rw [hvec, nonuniformityMeasure_single (0 : Fin 2) two_pos]
  exact ⟨rfl, Real.lt_sqrt_of_sq_lt (by norm_num)⟩

/-- At `(1, 0)` on `Fin 2 → ℝ` for `x ↦ x 0 ^ 2 + x 1 ^ 2`, `gapSamplingPMF` concentrates unit
mass on the active block `0` and zero mass on block `1`. -/
theorem gapSamplingPMF_fin2_asym_apply_zero :
    gapSamplingPMF (blockLinearGapVec
        (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
        (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ))) 0 = 1 ∧
      gapSamplingPMF (blockLinearGapVec
        (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
        (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ))) 1 = 0 := by
  have hvec : blockLinearGapVec (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * x i) • LinearMap.id)
      (fun _ _ ↦ 0) (Pi.single 0 (1 : ℝ)) = Pi.single 0 (2 : ℝ) := by ext i; fin_cases i <;> simp
  rw [hvec, gapSamplingPMF_def]
  have hsum : ∑ j : Fin 2, max ((Pi.single 0 (2 : ℝ) : Fin 2 → ℝ) j) 0 = 2 := by
    rw [Fin.sum_univ_two]; simp
  split_ifs with h0
  · exfalso; linarith
  · simp only [PMF.ofFintype_apply, hsum]; constructor <;> norm_num

/-- Concrete joint instantiation of `expected_sub_le_of_osokinGapStepSize` on `[0, 1]^2` starting
from `x₀ = (1, 0)` with `Cblock = (2, 2)` and `χBound = 1`, yielding expected suboptimality at
most `5 * blockFrankWolfeStepSize 2 k = 20 / (k + 4)` for all `k : ℕ`. -/
theorem expected_sq_norm_le_osokinGapBCFW_fin2 (k : ℕ) :
    ∫ ω, ((adaptiveBCFWIter (Pi.single 0 (1 : ℝ)) (fun _ _ ↦ 0)
          (fun s x _ ↦ osokinGapStepSize 2 s (blockLinearGapVec
            (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * y i) • LinearMap.id)
            (fun _ _ ↦ 0) x)) k ω 0) ^ 2 +
          (adaptiveBCFWIter (Pi.single 0 (1 : ℝ)) (fun _ _ ↦ 0)
          (fun s x _ ↦ osokinGapStepSize 2 s (blockLinearGapVec
            (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * y i) • LinearMap.id)
            (fun _ _ ↦ 0) x)) k ω 1) ^ 2)
        ∂(gapBCFWPathPMF (Pi.single 0 (1 : ℝ))
          (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * y i) • LinearMap.id) (fun _ _ ↦ 0)
          (fun s x _ ↦ osokinGapStepSize 2 s (blockLinearGapVec
            (fun (y : Fin 2 → ℝ) (i : Fin 2) ↦ (2 * y i) • LinearMap.id)
            (fun _ _ ↦ 0) x)) k).toMeasure ≤
      blockFrankWolfeStepSize 2 k * 5 := by
  let df : (Fin 2 → ℝ) → ∀ i : Fin 2, ℝ →ₗ[ℝ] ℝ := fun y i ↦ (2 * y i) • LinearMap.id
  let oracle : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 0
  let stepRule : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun s x _ ↦ osokinGapStepSize 2 s (blockLinearGapVec df oracle x)
  let x₀ : Fin 2 → ℝ := Pi.single 0 1
  have hχ : ∀ t : ℕ, ∫ ω, nonuniformityMeasure (fun _ : Fin 2 ↦ (2 : ℝ)) /
      nonuniformityMeasure (blockLinearGapVec df oracle
        (adaptiveBCFWIter x₀ oracle stepRule t ω)) ^ 3
      ∂(gapBCFWPathPMF x₀ df oracle stepRule t).toMeasure ≤ 1 := fun t ↦ by
    refine (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦ ?_).trans_eq (by simp)
    rw [nonuniformityMeasure_const zero_le_two]
    exact div_le_one_of_le₀ (one_le_pow₀ (one_le_nonuniformityMeasure _))
      (pow_nonneg (zero_le_one.trans (one_le_nonuniformityMeasure _)) 3)
  have hmain := expected_sub_le_of_osokinGapStepSize (M := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    (fun _ ↦ convex_Icc 0 1) hasBlockJaggiCurvatureOn_fin2_sum_sq
    (fun y _ w _ ↦ by
      rw [Fin.sum_univ_two]; simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
      nlinarith [sq_nonneg (w 0 - y 0), sq_nonneg (w 1 - y 1)])
    (x₀ := x₀) (fun _i _ ↦ by fin_cases _i <;> simp [x₀])
    (oracle := oracle) (fun x hx i ↦ ⟨⟨le_rfl, zero_le_one⟩, fun z hz ↦ by
      simp only [oracle, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (hx i trivial).1) hz.1⟩)
    (xStar := 0) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun x _ ↦ by simp only [Pi.zero_apply]; norm_num; positivity) hχ k
  rw [Fin.sum_univ_two] at hmain; norm_num [x₀] at hmain ⊢; linarith

/-- **Unscaled-step sharpness counterexample on `Fin 4 → ℝ`.** Replacing `osokinGapStepSize` by
the unscaled open-loop step size `blockFrankWolfeStepSize 4 0 = 1` on the four-block quadratic
`f(x) = (x 0 - 9 / 10)^2` over `[0, 1]^4` strictly violates the `k = 1` Osokin convergence bound
(`34 / 75 < 81 / 100`). -/
theorem exists_unscaled_step_gt_osokin_bound :
    ∃ (M : Fin 4 → Set ℝ) (Cblock : Fin 4 → ℝ) (f : (Fin 4 → ℝ) → ℝ)
      (df : (Fin 4 → ℝ) → Fin 4 → ℝ →ₗ[ℝ] ℝ)
      (x₀ xStar : Fin 4 → ℝ) (oracle : (Fin 4 → ℝ) → Fin 4 → ℝ) (χ₀ : ℝ),
      (∀ i, Convex ℝ (M i)) ∧ HasBlockJaggiCurvatureOn M Cblock f df ∧
      (∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
        f y + ∑ i : Fin 4, df y i (w i - y i) ≤ f w) ∧ x₀ ∈ Set.univ.pi M ∧
      (∀ x ∈ Set.univ.pi M, ∀ i,
        oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z) ∧
      xStar ∈ Set.univ.pi M ∧ (∀ x ∈ Set.univ.pi M, f xStar ≤ f x) ∧
      (∫ ω, nonuniformityMeasure Cblock / nonuniformityMeasure (blockLinearGapVec df oracle
          (adaptiveBCFWIter x₀ oracle (fun k _ _ ↦ blockFrankWolfeStepSize 4 k) 0 ω)) ^ 3
        ∂(gapBCFWPathPMF x₀ df oracle (fun k _ _ ↦ blockFrankWolfeStepSize 4 k) 0).toMeasure ≤
        χ₀) ∧
      blockFrankWolfeStepSize 4 1 * ((∑ i : Fin 4, Cblock i) * χ₀ + (f x₀ - f xStar)) <
        ∫ ω, f (adaptiveBCFWIter x₀ oracle (fun k _ _ ↦ blockFrankWolfeStepSize 4 k) 1 ω)
          ∂(gapBCFWPathPMF x₀ df oracle (fun k _ _ ↦ blockFrankWolfeStepSize 4 k) 1).toMeasure -
          f xStar := by
  let M : Fin 4 → Set ℝ := fun _ ↦ Set.Icc 0 1
  let Cblock : Fin 4 → ℝ := Pi.single 0 2
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦ (x 0 - 9 / 10) ^ 2
  let df : (Fin 4 → ℝ) → ∀ i : Fin 4, ℝ →ₗ[ℝ] ℝ :=
    fun x i ↦ if i = 0 then (2 * (x 0 - 9 / 10)) • LinearMap.id else 0
  let oracle : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun x i ↦ if i = 0 then (if 9 / 10 ≤ x 0 then 0 else 1) else 0
  let x₀ : Fin 4 → ℝ := Pi.single 0 1
  let xStar : Fin 4 → ℝ := Pi.single 0 (9 / 10)
  let unscaled : ℕ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun k _ _ ↦ blockFrankWolfeStepSize 4 k
  refine ⟨M, Cblock, f, df, x₀, xStar, oracle, 1 / 4, fun _ ↦ convex_Icc 0 1, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hasBlockJaggiCurvatureOn_iff]
    refine ⟨fun i ↦ by by_cases hi : i = 0 <;> simp [Cblock, hi], fun x hx i s hs γ _ ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 trivial
      have hdiff_sq : (s - x 0) ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2, hs.1, hs.2]
      have hu0 : blockConvexUpdate x 0 s γ 0 = (1 - γ) * x 0 + γ * s := by simp
      dsimp only [f, df, Cblock]
      rw [hu0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Pi.single_eq_same]
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
      nlinarith [sq_nonneg γ, show ((1 - γ) * x 0 + γ * s - 9 / 10) ^ 2 =
        (x 0 - 9 / 10) ^ 2 + γ * (2 * (x 0 - 9 / 10) * (s - x 0)) + (s - x 0) ^ 2 * γ ^ 2 by ring]
    · have hu0 : blockConvexUpdate x i s γ 0 = x 0 := blockConvexUpdate_apply_ne x s γ (Ne.symm hi)
      dsimp only [f, df, Cblock]
      rw [hu0, ite_eq_right_iff.mpr fun h ↦ absurd h hi, Pi.single_eq_of_ne hi]; simp
  · intro y _ w _
    rw [Fin.sum_univ_four]
    simp only [f, df, ↓reduceIte, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, LinearMap.zero_apply, add_zero]
    nlinarith [sq_nonneg (w 0 - y 0)]
  · intro i _; by_cases hi : i = 0 <;> simp [M, x₀, hi]
  · intro x _ i
    by_cases hi : i = 0
    · subst hi; dsimp only [oracle, df]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      split_ifs with h0
      · refine ⟨⟨le_rfl, zero_le_one⟩, fun z hz ↦ ?_⟩
        simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero]
        exact mul_nonneg (by linarith) hz.1
      · refine ⟨⟨zero_le_one, le_rfl⟩, fun z hz ↦ ?_⟩
        simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
        nlinarith [hz.2]
    · dsimp only [oracle, df]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ le_rfl⟩
  · intro i _; by_cases hi : i = 0 <;> simp [M, xStar, hi]; norm_num
  · intro x _; simp only [f, xStar, Pi.single_eq_same]; norm_num; exact sq_nonneg _
  · rw [integral_gapBCFWPathPMF_zero _ _ _ _ _ (fun _ ↦ 0), adaptiveBCFWIter_zero]
    have hgap0 : blockLinearGapVec df oracle x₀ = Pi.single 0 (1 / 5 : ℝ) := by
      ext i; fin_cases i <;> simp [blockLinearGapVec, df, oracle, x₀]; norm_num
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [nonuniformityMeasure_single (0 : Fin 4) two_pos, hgap0,
      nonuniformityMeasure_single (0 : Fin 4) (by norm_num), h4]
    norm_num
  · have hgap0 : blockLinearGapVec df oracle x₀ = Pi.single 0 (1 / 5 : ℝ) := by
      ext i; fin_cases i <;> simp [blockLinearGapVec, df, oracle, x₀]; norm_num
    have hg_nn : ∀ i : Fin 4, 0 ≤ blockLinearGapVec df oracle x₀ i := by
      rw [hgap0]; intro _i; fin_cases _i <;> norm_num
    have hg_sum : ∑ j : Fin 4, blockLinearGapVec df oracle x₀ j = 1 / 5 := by rw [hgap0]; simp
    rw [integral_gapBCFWPathPMF_succ, integral_gapBCFWPathPMF_zero _ _ _ _ _ (fun _ ↦ 0)]
    simp only [adaptiveBCFWIter_snoc, adaptiveBCFWIter_zero]
    rw [integral_gapSamplingPMF_of_sum_pos hg_nn (by linarith), hg_sum]
    conv_rhs => rw [Fin.sum_univ_four]
    have hg0 : blockLinearGapVec df oracle x₀ 0 = 1 / 5 := by rw [hgap0]; simp
    have hg1 : blockLinearGapVec df oracle x₀ 1 = 0 := by rw [hgap0]; simp
    have hg2 : blockLinearGapVec df oracle x₀ 2 = 0 := by rw [hgap0]; simp
    have hg3 : blockLinearGapVec df oracle x₀ 3 = 0 := by rw [hgap0]; simp
    have hf0 : f (blockConvexUpdate x₀ 0 (oracle x₀ 0) (unscaled 0 x₀ 0)) = 81 / 100 := by
      simp [unscaled, f, oracle, x₀]; norm_num
    have hCsum : ∑ i : Fin 4, Cblock i = 2 := by simp [Cblock]
    have hstep1 : blockFrankWolfeStepSize 4 1 = 8 / 9 := by
      rw [blockFrankWolfeStepSize_def]; norm_num
    have hfx0 : f x₀ = 1 / 100 := by simp [f, x₀]; norm_num
    have hfxS : f xStar = 0 := by simp [f, xStar]
    rw [hg0, hg1, hg2, hg3, hf0, hCsum, hstep1, hfx0, hfxS]; norm_num

end Witnesses

end Optimization

end

end
