/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.RelaxationTime

/-!
# Spectral $\ell^2$ Mixing Upper Bounds and Wilson's Eigenfunction Lower Bound

This module establishes eigenbasis $\ell^2(\pi)$ upper bounds on finite-state Markov chain
total-variation distance together with Wilson's eigenfunction lower bound on total-variation
mixing times.

## Main results

* `Matrix.four_mul_sq_tvDistVec_le_sum_eigenbasis`:
  $4\,d_{\mathrm{TV}}((P^t)_x, \pi)^2 \le \sum_{i \ne i_0} \phi_i(x)^2 \lambda_i^{2t}$ for an
  $\ell^2(\pi)$-orthonormal eigenbasis with $\phi_{i_0} \equiv 1$ and $\lambda_{i_0} = 1$.
* `Matrix.maxTvDist_sq_le_sum_eigenbasis`: worst-case total-variation upper bound from a uniform
  eigenbasis sum bound.
* `Matrix.sum_pow_mul_eig_sq_le`: time-$t$ eigenfunction second-moment bound for
  $\frac{1}{2} \le \alpha < 1$ and bounded one-step conditional variance $R \ge 0$.
* `Matrix.wilson_pow_sq_mul_le`: polynomial second-moment core of Wilson's bound for
  $\frac{1}{2} \le \alpha < 1$ and bounded one-step conditional variance $R \ge 0$.
* `Matrix.wilson_mixingTime_lower`, `Matrix.wilson_mixingTime_lower_of_isPrimitive`: Wilson's
  eigenfunction lower bound on $t_{\mathrm{mix}}(\varepsilon)$.
* `Matrix.not_wilson_second_moment_of_alpha_lt_half`: sharpness counterexample showing failure of
  `Matrix.sum_pow_mul_eig_sq_le` when $\alpha < 1/2$.

## References

* P. Diaconis and D. Stroock, "Geometric Bounds for Eigenvalues of Markov Chains",
  *Ann. Appl. Probab.* **1** (1991), 36–61, `doi:10.1214/aoap/1177005980`.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American
  Mathematical Society, 2008, `doi:10.1090/mbk/058`.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, 2017, `doi:10.1090/mbk/107`.
* D. B. Wilson, "Mixing times of lozenge tiling and card shuffling Markov chains",
  *Ann. Appl. Probab.* **14** (2004), 274–325, `doi:10.1214/aoap/1075828054`.

## Tags

Markov chain, spectral mixing, eigenbasis bound, Wilson lower bound, mixing time
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset ProbabilityTheory

namespace Matrix

private lemma mulVec_pow_eq_smul {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    {f : S → ℝ} {r : ℝ} (hf : P *ᵥ f = r • f) (t : ℕ) :
    P ^ t *ᵥ f = (r ^ t) • f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hf, smul_smul, ← pow_succ]

private lemma sum_mul_sub_sq {S : Type*} [Fintype S] (w f : S → ℝ) (c : ℝ) :
    (∑ y : S, w y * (f y - c) ^ 2) =
      (∑ y : S, w y * f y ^ 2) - 2 * c * (∑ y : S, w y * f y) + c ^ 2 * ∑ y : S, w y := by
  have hterm (y : S) :
      w y * (f y - c) ^ 2 = w y * f y ^ 2 - 2 * c * (w y * f y) + c ^ 2 * w y := by ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]

private lemma sq_sum_mul_abs_le {S : Type*} [Fintype S] {w g : S → ℝ} (hw : ∀ y, 0 ≤ w y) :
    (∑ y : S, w y * |g y|) ^ 2 ≤ (∑ y : S, w y) * ∑ y : S, w y * g y ^ 2 := by
  have hrew : ∑ y : S, w y * |g y| = ∑ y : S, √(w y) * (√(w y) * |g y|) := by
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw y)]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun y ↦ √(w y))
    (fun y ↦ √(w y) * |g y|)
  have hL : ∑ y : S, √(w y) ^ 2 = ∑ y : S, w y :=
    sum_congr rfl fun y _ ↦ Real.sq_sqrt (hw y)
  have hR : ∑ y : S, (√(w y) * |g y|) ^ 2 = ∑ y : S, w y * g y ^ 2 := by
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw y), sq_abs]
  rw [hrew]
  rwa [hL, hR] at hcs

private lemma sum_stat_mul_eq {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (g : S → ℝ) :
    (∑ y : S, π y * g y) = ∑ z : S, π z * ∑ y : S, P z y * g y := by
  have hstat_pt (y : S) : π y = ∑ z : S, π z * P z y := by
    have hy := congrFun hstat y
    simpa [vecMul, dotProduct, mul_comm] using hy.symm
  calc
    (∑ y : S, π y * g y)
      = ∑ y : S, (∑ z : S, π z * P z y) * g y :=
          sum_congr rfl fun y _ ↦ congrArg (· * g y) (hstat_pt y)
    _ = ∑ z : S, π z * ∑ y : S, P z y * g y := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun z _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ by ring

private lemma sum_mul_linear_add_const {S : Type*} [Fintype S] {w g : S → ℝ}
    (hw : ∑ z : S, w z = 1) (a b : ℝ) :
    (∑ z : S, w z * (a * g z + b)) = a * (∑ z : S, w z * g z) + b := by
  have hterm (z : S) : w z * (a * g z + b) = a * (w z * g z) + b * w z := by ring
  simp_rw [hterm, sum_add_distrib, ← mul_sum, hw, mul_one]

/-! ### 1. Orthonormal $\ell^2(\pi)$ eigenbasis $L^2$ upper bound -/

section L2Eigenbasis

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- Orthonormal $\ell^2(\pi)$ eigenbasis total-variation bound:
$$4\,d_{\mathrm{TV}}((P^t)_x, \pi)^2 \le \sum_{i \ne i_0} \phi_i(x)^2 \lambda_i^{2t}.$$ -/
theorem four_mul_sq_tvDistVec_le_sum_eigenbasis (P : Matrix S S ℝ) (π : S → ℝ)
    (φ : ι → S → ℝ) (lam : ι → ℝ) (i₀ : ι)
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (hπ : ∀ y : S, 0 < π y)
    (hφ₀ : ∀ y : S, φ i₀ y = 1) (hlam₀ : lam i₀ = 1)
    (heig : ∀ i : ι, P *ᵥ φ i = lam i • φ i)
    (horth : ∀ i j : ι, l2Inner π (φ i) (φ j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Fintype.card S) (t : ℕ) (x : S) :
    4 * tvDistVec ((P ^ t) x) π ^ 2 ≤
      ∑ i ∈ univ.erase i₀, φ i x ^ 2 * lam i ^ (2 * t) := by
  -- Step 1: Lift `{φ i}` to an orthonormal basis `{v i}` of `EuclideanSpace ℝ S`.
  let v : ι → EuclideanSpace ℝ S := fun i ↦ WithLp.toLp 2 (fun y ↦ √(π y) * φ i y)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (φ i) (φ j)]
    exact horth i j
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hv_ortho.linearIndependent, finrank_euclideanSpace, hcard]
  -- Step 2: Expand `w(y) = √(π y) * ((P ^ t) x y / π y)` in `{v i}` and compute its Fourier norms.
  let f : S → ℝ := fun y ↦ (P ^ t) x y / π y
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 (fun y ↦ √(π y) * f y)
  have hw_mem : w ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
  obtain ⟨c0, hc0⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_mem
  let c : ι → ℝ := c0
  have hc : ∑ i : ι, c i • v i = w := by
    simpa [c, Finsupp.sum_fintype] using hc0
  have hc_eq (i : ι) : c i = ⟪v i, w⟫ := by
    have hinner : ⟪v i, w⟫ = ∑ j : ι, c j * ⟪v i, v j⟫ := by
      rw [← hc, inner_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
    rw [hinner]
    have hite : ∀ j : ι, ⟪v i, v j⟫ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp hv_ortho i
    simp [hite]
  have hcoeff (i : ι) : ⟪v i, w⟫ = lam i ^ t * φ i x := by
    rw [← l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (φ i) f, l2Inner_def]
    have hsum : (∑ y : S, π y * (φ i y * f y)) = ((P ^ t) *ᵥ φ i) x := by
      rw [mulVec, dotProduct]
      refine sum_congr rfl fun y _ ↦ ?_
      have hy : π y ≠ 0 := (hπ y).ne'
      dsimp only [f]
      field_simp [hy]
    rw [hsum, mulVec_pow_eq_smul (heig i) t, Pi.smul_apply, smul_eq_mul]
  have hnorm_sq : ∑ y : S, π y * f y ^ 2 = ∑ i : ι, φ i x ^ 2 * lam i ^ (2 * t) := by
    have h1 : ⟪w, w⟫ = ∑ y : S, π y * f y ^ 2 := by
      rw [← l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f, l2Inner_def]
      refine sum_congr rfl fun y _ ↦ by ring
    have h2 : ⟪w, w⟫ = ∑ i : ι, ⟪v i, w⟫ ^ 2 := by
      calc
        ⟪w, w⟫ = ⟪∑ i : ι, c i • v i, w⟫ := by rw [hc]
        _ = ∑ i : ι, c i * ⟪v i, w⟫ := by
          rw [sum_inner]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, conj_trivial]
        _ = ∑ i : ι, ⟪v i, w⟫ ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hc_eq i, sq]
    rw [← h1, h2]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff i]
    ring
  -- Step 3: Subtract the stationary `i₀`-mode to get the `ℓ²(π)` variance identity.
  have hsum_f : ∑ y : S, π y * f y = 1 := by
    have hrow : (∑ y : S, π y * f y) = ∑ y : S, (P ^ t) x y :=
      sum_congr rfl fun y _ ↦ mul_div_cancel₀ _ (hπ y).ne'
    rw [hrow, (hP.pow t).row_sum x]
  have hvar : ∑ y : S, π y * (f y - 1) ^ 2 =
      ∑ i ∈ univ.erase i₀, φ i x ^ 2 * lam i ^ (2 * t) := by
    rw [sum_mul_sub_sq, hsum_f, hπ_prob.sum_eq_one, hnorm_sq]
    have hsplit := add_sum_erase univ (fun i : ι ↦ φ i x ^ 2 * lam i ^ (2 * t)) (mem_univ i₀)
    have hi0 : φ i₀ x ^ 2 * lam i₀ ^ (2 * t) = 1 := by
      rw [hφ₀ x, hlam₀, one_pow, one_pow, mul_one]
    linarith
  -- Step 4: Bound `2 * tvDistVec` by the `ℓ²(π)` norm via weighted Cauchy–Schwarz.
  have hcs : (∑ y : S, |(P ^ t) x y - π y|) ^ 2 ≤ ∑ y : S, π y * (f y - 1) ^ 2 := by
    have hrew : ∑ y : S, |(P ^ t) x y - π y| = ∑ y : S, π y * |f y - 1| := by
      refine sum_congr rfl fun y _ ↦ ?_
      have hy : π y ≠ 0 := (hπ y).ne'
      have hdiv : (P ^ t) x y - π y = π y * (f y - 1) := by
        dsimp only [f]
        field_simp [hy]
      rw [hdiv, abs_mul, abs_of_pos (hπ y)]
    rw [hrew]
    simpa [hπ_prob.sum_eq_one] using sq_sum_mul_abs_le (g := fun y ↦ f y - 1) hπ_prob.nonneg
  rw [tvDistVec_apply]
  nlinarith [hcs, hvar]

/-- Worst-case total-variation squared upper bound from a uniform eigenbasis bound. -/
theorem maxTvDist_sq_le_sum_eigenbasis (P : Matrix S S ℝ) (π : S → ℝ)
    (φ : ι → S → ℝ) (lam : ι → ℝ) (i₀ : ι)
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (hπ : ∀ y : S, 0 < π y)
    (hφ₀ : ∀ y : S, φ i₀ y = 1) (hlam₀ : lam i₀ = 1)
    (heig : ∀ i : ι, P *ᵥ φ i = lam i • φ i)
    (horth : ∀ i j : ι, l2Inner π (φ i) (φ j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Fintype.card S) (t : ℕ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x : S, (∑ i ∈ univ.erase i₀, φ i x ^ 2 * lam i ^ (2 * t)) ≤ B) :
    4 * P.maxTvDist π t ^ 2 ≤ B := by
  by_cases hE : IsEmpty S
  · simp [maxTvDist_def, hB_nn]
  · have : Nonempty S := not_isEmpty_iff.mp hE
    rw [maxTvDist_eq_sup']
    obtain ⟨x₀, _, hx₀⟩ :=
      exists_mem_eq_sup' univ_nonempty (fun x : S ↦ tvDistVec ((P ^ t) x) π)
    rw [hx₀]
    exact (four_mul_sq_tvDistVec_le_sum_eigenbasis P π φ lam i₀ hP hπ_prob hπ hφ₀
      hlam₀ heig horth hcard t x₀).trans (hB x₀)

end L2Eigenbasis

/-! ### 2. Wilson's eigenfunction lower bound -/

section WilsonLowerBound

variable {S : Type*} [Fintype S]

private lemma sum_mul_eig_sq_le (P : Matrix S S ℝ) (Φ : S → ℝ) (α R : ℝ)
    (hP : IsStochasticMatrix P) (heig : P *ᵥ Φ = α • Φ)
    (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R) (z : S) :
    ∑ y : S, P z y * Φ y ^ 2 ≤ (2 * α - 1) * Φ z ^ 2 + R := by
  have hz_eig : ∑ y : S, P z y * Φ y = α * Φ z := by
    have hz := congrFun heig z
    simpa [mulVec, dotProduct] using hz
  have hz_var := hvar z
  rw [sum_mul_sub_sq, hz_eig, hP.row_sum z] at hz_var
  linarith

/-- Time-$t$ eigenfunction second-moment bound for $\frac{1}{2} \le \alpha < 1$ and $R \ge 0$:
$$\sum_y (P^t)_{xy}\,\Phi(y)^2 \le \alpha^{2t}\Phi(x)^2 + \frac{R}{2(1-\alpha)}.$$ -/
theorem sum_pow_mul_eig_sq_le [DecidableEq S] (P : Matrix S S ℝ) (Φ : S → ℝ) (α R : ℝ)
    (hP : IsStochasticMatrix P) (heig : P *ᵥ Φ = α • Φ) (hα_low : 1 / 2 ≤ α) (hα_high : α < 1)
    (hR_nn : 0 ≤ R) (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R) (x : S) (t : ℕ) :
    ∑ y : S, (P ^ t) x y * Φ y ^ 2 ≤ α ^ (2 * t) * Φ x ^ 2 + R / (2 * (1 - α)) := by
  have h2α : 0 ≤ 2 * α - 1 := by linarith
  have h2α_sq : 2 * α - 1 ≤ α ^ 2 := by nlinarith [sq_nonneg (α - 1)]
  induction t with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ↓reduceIte, mul_zero]
    exact le_add_of_nonneg_right (div_nonneg hR_nn (by linarith))
  | succ t ih =>
    have hstep :
        (∑ y : S, (P ^ (t + 1)) x y * Φ y ^ 2) =
          ∑ z : S, (P ^ t) x z * ∑ y : S, P z y * Φ y ^ 2 := by
      simp_rw [pow_succ, Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ by ring
    rw [hstep]
    have hbd1 :
        (∑ z : S, (P ^ t) x z * ∑ y : S, P z y * Φ y ^ 2) ≤
          ∑ z : S, (P ^ t) x z * ((2 * α - 1) * Φ z ^ 2 + R) :=
      sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (sum_mul_eig_sq_le P Φ α R hP heig hvar z)
          ((hP.pow t).nonneg x z)
    have hbd2 :=
      sum_mul_linear_add_const (g := fun z ↦ Φ z ^ 2) ((hP.pow t).row_sum x) (2 * α - 1) R
    have hbd3 :
        (2 * α - 1) * (∑ z : S, (P ^ t) x z * Φ z ^ 2) + R ≤
          (2 * α - 1) * (α ^ (2 * t) * Φ x ^ 2 + R / (2 * (1 - α))) + R := by
      have hmul := mul_le_mul_of_nonneg_left ih h2α
      linarith
    have hbd4 :
        (2 * α - 1) * (α ^ (2 * t) * Φ x ^ 2) ≤ α ^ (2 * (t + 1)) * Φ x ^ 2 := by
      have hpow : α ^ (2 * (t + 1)) = α ^ 2 * α ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]
      rw [hpow, mul_assoc]
      have hnn : 0 ≤ α ^ (2 * t) * Φ x ^ 2 := mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right h2α_sq hnn
    have hconst : (2 * α - 1) * (R / (2 * (1 - α))) + R = R / (2 * (1 - α)) := by
      have h21 : 2 * (1 - α) ≠ 0 := by linarith
      field_simp [h21]
      ring
    linarith [hbd1, hbd2, hbd3, hbd4, hconst]

private lemma sum_stat_mul_eig_eq_zero (P : Matrix S S ℝ) (π Φ : S → ℝ) (α : ℝ)
    (hstat : IsStationaryMeasure P π) (heig : P *ᵥ Φ = α • Φ) (hα : α ≠ 1) :
    ∑ y : S, π y * Φ y = 0 := by
  have h1 : (∑ y : S, π y * Φ y) = ∑ z : S, π z * (P *ᵥ Φ) z :=
    sum_stat_mul_eq hstat Φ
  have h2 : (∑ z : S, π z * (P *ᵥ Φ) z) = α * ∑ z : S, π z * Φ z := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [heig, Pi.smul_apply, smul_eq_mul]
    ring
  have hmul : (1 - α) * ∑ y : S, π y * Φ y = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα.symm)

private lemma sum_stat_mul_eig_sq_le (P : Matrix S S ℝ) (π Φ : S → ℝ) (α R : ℝ)
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (heig : P *ᵥ Φ = α • Φ) (hα_high : α < 1)
    (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R) :
    ∑ y : S, π y * Φ y ^ 2 ≤ R / (2 * (1 - α)) := by
  have h1 : (∑ y : S, π y * Φ y ^ 2) = ∑ z : S, π z * ∑ y : S, P z y * Φ y ^ 2 :=
    sum_stat_mul_eq hstat (fun y ↦ Φ y ^ 2)
  have h2 :
      (∑ z : S, π z * ∑ y : S, P z y * Φ y ^ 2) ≤
        ∑ z : S, π z * ((2 * α - 1) * Φ z ^ 2 + R) :=
    sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left (sum_mul_eig_sq_le P Φ α R hP heig hvar z) (hπ_prob.nonneg z)
  have h3 := sum_mul_linear_add_const (g := fun z ↦ Φ z ^ 2) hπ_prob.sum_eq_one (2 * α - 1) R
  have h21 : 0 < 2 * (1 - α) := by linarith
  exact (le_div_iff₀ h21).mpr (by linarith)

/-- Polynomial core of Wilson's eigenfunction lower bound, valid for all $\frac{1}{2} \le \alpha
< 1$, $R \ge 0$, $x \in S$, and $t \in \mathbb{N}$:
$$\alpha^{2t} \Phi(x)^2 \bigl(1 - d_{\mathrm{TV}}((P^t)_x, \pi)\bigr) (1 - \alpha) \le
  2\,d_{\mathrm{TV}}((P^t)_x, \pi)\,R.$$ -/
theorem wilson_pow_sq_mul_le [DecidableEq S] (P : Matrix S S ℝ) (π Φ : S → ℝ) (α R : ℝ)
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (heig : P *ᵥ Φ = α • Φ) (hα_low : 1 / 2 ≤ α) (hα_high : α < 1)
    (hR_nn : 0 ≤ R) (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R)
    (x : S) (t : ℕ) :
    α ^ (2 * t) * Φ x ^ 2 * (1 - tvDistVec ((P ^ t) x) π) * (1 - α) ≤
      2 * tvDistVec ((P ^ t) x) π * R := by
  -- Step 1: Center `Φ` at the midpoint `m = (1 / 2) * α^t * Φ x` and compute the mean gap.
  set d : ℝ := tvDistVec ((P ^ t) x) π
  set m : ℝ := (1 / 2 : ℝ) * (α ^ t * Φ x)
  have hEt : ∑ y : S, (P ^ t) x y * Φ y = α ^ t * Φ x := by
    have hx := congrFun (mulVec_pow_eq_smul heig t) x
    simpa [mulVec, dotProduct] using hx
  have hEπ : ∑ y : S, π y * Φ y = 0 :=
    sum_stat_mul_eig_eq_zero P π Φ α hstat heig hα_high.ne
  have hdiff : ∑ y : S, ((P ^ t) x y - π y) * (Φ y - m) = α ^ t * Φ x := by
    have hterm (y : S) :
        ((P ^ t) x y - π y) * (Φ y - m) =
          (P ^ t) x y * Φ y - π y * Φ y - m * (P ^ t) x y + m * π y := by
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, (hP.pow t).row_sum x,
      hπ_prob.sum_eq_one, hEt, hEπ]
    ring
  -- Step 2: Apply weighted Cauchy–Schwarz against `|(P ^ t) x y - π y|`.
  have hcs :
      (α ^ t * Φ x) ^ 2 ≤
        (∑ y : S, |(P ^ t) x y - π y|) * (∑ y : S, |(P ^ t) x y - π y| * (Φ y - m) ^ 2) := by
    have h1 : |α ^ t * Φ x| ≤ ∑ y : S, |(P ^ t) x y - π y| * |Φ y - m| := by
      rw [← hdiff]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
      rw [abs_mul]
    have hsq : (α ^ t * Φ x) ^ 2 ≤ (∑ y : S, |(P ^ t) x y - π y| * |Φ y - m|) ^ 2 := by
      rw [← sq_abs (α ^ t * Φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact hsq.trans (sq_sum_mul_abs_le (w := fun y ↦ |(P ^ t) x y - π y|)
      (g := fun y ↦ Φ y - m) (fun _ ↦ abs_nonneg _))
  -- Step 3: Bound the weighted second moment using the time-`t` and stationary recursions.
  have htv_sum : ∑ y : S, |(P ^ t) x y - π y| = 2 * d := by
    rw [show d = tvDistVec ((P ^ t) x) π from rfl, tvDistVec_apply]
    ring
  have hwt_le :
      (∑ y : S, |(P ^ t) x y - π y| * (Φ y - m) ^ 2) ≤
        (∑ y : S, (P ^ t) x y * (Φ y - m) ^ 2) + ∑ y : S, π y * (Φ y - m) ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ ↦ ?_
    have habs : |(P ^ t) x y - π y| ≤ (P ^ t) x y + π y := by
      have ha : 0 ≤ (P ^ t) x y := (hP.pow t).nonneg x y
      have hb : 0 ≤ π y := hπ_prob.nonneg y
      rw [abs_le]
      constructor <;> linarith
    nlinarith [sq_nonneg (Φ y - m)]
  have hmu_bd :
      (∑ y : S, (P ^ t) x y * (Φ y - m) ^ 2) ≤ R / (2 * (1 - α)) + m ^ 2 := by
    have hWt := sum_pow_mul_eig_sq_le P Φ α R hP heig hα_low hα_high hR_nn hvar x t
    rw [sum_mul_sub_sq, hEt, (hP.pow t).row_sum x]
    have hm_eq : -2 * m * (α ^ t * Φ x) + m ^ 2 * 1 = m ^ 2 - α ^ (2 * t) * Φ x ^ 2 := by
      dsimp only [m]
      ring
    linarith
  have hpi_bd :
      (∑ y : S, π y * (Φ y - m) ^ 2) ≤ R / (2 * (1 - α)) + m ^ 2 := by
    have hWpi := sum_stat_mul_eig_sq_le P π Φ α R hP hstat hπ_prob heig hα_high hvar
    rw [sum_mul_sub_sq, hEπ, hπ_prob.sum_eq_one]
    linarith
  -- Step 4: Multiply by `1 - α > 0` and rearrange into Wilson's polynomial inequality.
  have h1α : 0 < 1 - α := sub_pos.mpr hα_high
  have hquad : (α ^ t * Φ x) ^ 2 ≤ 2 * d * (R / (1 - α) + 2 * m ^ 2) := by
    have hd_nn : 0 ≤ d := tvDistVec_nonneg _ _
    have hsum_bd :
        (∑ y : S, |(P ^ t) x y - π y| * (Φ y - m) ^ 2) ≤ R / (1 - α) + 2 * m ^ 2 := by
      have hdiv : R / (2 * (1 - α)) + R / (2 * (1 - α)) = R / (1 - α) := by
        field_simp [h1α.ne']
        ring
      linarith
    rw [htv_sum] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_bd (by linarith))
  have hm2 : 4 * m ^ 2 = α ^ (2 * t) * Φ x ^ 2 := by
    dsimp only [m]
    ring
  have hpow_sq : (α ^ t * Φ x) ^ 2 = α ^ (2 * t) * Φ x ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm t 2]
  have hmul1α : (1 - α) * (R / (1 - α) + 2 * m ^ 2) = R + 2 * (1 - α) * m ^ 2 := by
    field_simp [h1α.ne']
  have hfinal :
      α ^ (2 * t) * Φ x ^ 2 * (1 - α) ≤ 2 * d * (R + 2 * (1 - α) * m ^ 2) := by
    calc
      α ^ (2 * t) * Φ x ^ 2 * (1 - α)
        = (α ^ t * Φ x) ^ 2 * (1 - α) := by rw [hpow_sq]
      _ ≤ 2 * d * (R / (1 - α) + 2 * m ^ 2) * (1 - α) :=
            mul_le_mul_of_nonneg_right hquad h1α.le
      _ = 2 * d * ((1 - α) * (R / (1 - α) + 2 * m ^ 2)) := by ring
      _ = 2 * d * (R + 2 * (1 - α) * m ^ 2) := by rw [hmul1α]
  have hrhs :
      2 * d * (R + 2 * (1 - α) * m ^ 2) =
        2 * d * R + d * (1 - α) * (α ^ (2 * t) * Φ x ^ 2) := by
    rw [← hm2]
    ring
  linarith

/-- Wilson's eigenfunction lower bound on total-variation mixing times, valid for all
$\frac{1}{2} \le \alpha < 1$, $R > 0$, $\Phi(x) \ne 0$, and $0 < \varepsilon < 1$:
$$t_{\mathrm{mix}}(\varepsilon) \ge \frac{1}{2 \log(1/\alpha)}
  \left[\log\left(\frac{(1 - \alpha)\Phi(x)^2}{2 R}\right) +
    \log\left(\frac{1 - \varepsilon}{\varepsilon}\right)\right].$$ -/
theorem wilson_mixingTime_lower [DecidableEq S] (P : Matrix S S ℝ) (π Φ : S → ℝ)
    (α R ε : ℝ) (x : S)
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (heig : P *ᵥ Φ = α • Φ) (hα_low : 1 / 2 ≤ α) (hα_high : α < 1)
    (hR_pos : 0 < R) (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R)
    (hΦx : Φ x ≠ 0) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hmix : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    (Real.log ((1 - α) * Φ x ^ 2 / (2 * R)) + Real.log ((1 - ε) / ε)) /
        (2 * Real.log (1 / α)) ≤
      (P.mixingTime π ε : ℝ) := by
  -- Step 1: Specialize `wilson_pow_sq_mul_le` to `t = P.mixingTime π ε`, where `tvDistVec ≤ ε`.
  have : Nonempty S := ⟨x⟩
  set t : ℕ := P.mixingTime π ε
  have hmax_le : P.maxTvDist π t ≤ ε := maxTvDist_mixingTime_le hmix
  have htv_le : tvDistVec ((P ^ t) x) π ≤ ε := by
    rw [maxTvDist_eq_sup'] at hmax_le
    exact (le_sup' (fun y : S ↦ tvDistVec ((P ^ t) y) π) (mem_univ x)).trans hmax_le
  have hpoly := wilson_pow_sq_mul_le P π Φ α R hP hstat hπ_prob heig hα_low hα_high hR_pos.le
    hvar x t
  have hα_pos : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα_high
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hΦ2 : 0 < Φ x ^ 2 := sq_pos_of_ne_zero hΦx
  have hstep1 :
      α ^ (2 * t) * Φ x ^ 2 * (1 - ε) * (1 - α) ≤
        α ^ (2 * t) * Φ x ^ 2 * (1 - tvDistVec ((P ^ t) x) π) * (1 - α) := by
    have hnn : 0 ≤ α ^ (2 * t) * Φ x ^ 2 * (1 - α) := by positivity
    nlinarith
  have hstep2 : 2 * tvDistVec ((P ^ t) x) π * R ≤ 2 * ε * R := by nlinarith
  have hpow_le : α ^ (2 * t) ≤ 2 * ε * R / ((1 - α) * Φ x ^ 2 * (1 - ε)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Step 2: Take logarithms and divide by `2 * log (1 / α) > 0`.
  have hlog := Real.log_le_log (pow_pos hα_pos (2 * t)) hpow_le
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hinv_gt : 1 < 1 / α := (one_lt_div hα_pos).mpr hα_high
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
  have hlog_α : Real.log α = -Real.log (1 / α) := by simp
  have hlog_rhs :
      Real.log (2 * ε * R / ((1 - α) * Φ x ^ 2 * (1 - ε))) =
        -(Real.log ((1 - α) * Φ x ^ 2 / (2 * R)) + Real.log ((1 - ε) / ε)) := by
    have ha : 0 < (1 - α) * Φ x ^ 2 / (2 * R) := by positivity
    have hb : 0 < (1 - ε) / ε := by positivity
    rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_inv]
    congr 1
    field_simp [h1α.ne', hΦ2.ne', hR_pos.ne', h1ε.ne', hε_pos.ne']
  rw [hlog_α, hlog_rhs] at hlog
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Primitive-chain corollary of `Matrix.wilson_mixingTime_lower`, discharging mixing-set
nonemptiness via `IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le`. -/
theorem wilson_mixingTime_lower_of_isPrimitive [DecidableEq S] (P : Matrix S S ℝ) (π Φ : S → ℝ)
    (α R ε : ℝ) (x : S)
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hstat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (heig : P *ᵥ Φ = α • Φ) (hα_low : 1 / 2 ≤ α) (hα_high : α < 1)
    (hR_pos : 0 < R) (hvar : ∀ z : S, (∑ y : S, P z y * (Φ y - Φ z) ^ 2) ≤ R)
    (hΦx : Φ x ≠ 0) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (Real.log ((1 - α) * Φ x ^ 2 / (2 * R)) + Real.log ((1 - ε) / ε)) /
        (2 * Real.log (1 / α)) ≤
      (P.mixingTime π ε : ℝ) := by
  obtain ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP hstat hπ_prob hε_pos
  exact wilson_mixingTime_lower P π Φ α R ε x hP hstat hπ_prob heig hα_low hα_high hR_pos hvar
    hΦx hε_pos hε_lt ⟨t, maxTvDist_le_of_forall hε_pos.le ht⟩

end WilsonLowerBound

/-! ### 3. Boundary sharpness -/

section Sharpness

/-- Sharpness of $\frac{1}{2} \le \alpha$ in `Matrix.sum_pow_mul_eig_sq_le`: on a reversible
3-state birth-death chain with $\alpha = 1/4 < 1/2$ and one-step second-moment bound $R = 9/16$,
the second moment at $x = 0, t = 2$ strictly exceeds Wilson's recursion upper bound
($25/64 > 97/256$). -/
theorem not_wilson_second_moment_of_alpha_lt_half :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (π Φ : Fin 3 → ℝ),
      IsStochasticMatrix P ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
      P *ᵥ Φ = (1 / 4 : ℝ) • Φ ∧
      (∀ z : Fin 3, (∑ y : Fin 3, P z y * (Φ y - Φ z) ^ 2) ≤ (9 / 16 : ℝ)) ∧
      ((1 / 4 : ℝ) ^ (2 * 2) * Φ 0 ^ 2 + (9 / 16 : ℝ) / (2 * (1 - (1 / 4 : ℝ)))) <
        ∑ y : Fin 3, (P ^ 2) 0 y * Φ y ^ 2 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else if i = 1 then (if j = 2 then 1 / 2 else 1 / 4)
    else if j = 0 then 0 else 1 / 2
  let π : Fin 3 → ℝ := fun x ↦
    if x = 0 then 1 / 9 else 4 / 9
  let Φ : Fin 3 → ℝ := fun x ↦ 1 - 3 / 4 * (x : ℝ)
  have hP : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, P]
  have hProb : IsProbDist π :=
    ⟨fun x ↦ by fin_cases x <;> norm_num [π], by norm_num [Fin.sum_univ_three, π]⟩
  have hStat : IsStationaryMeasure P π := by
    ext y; fin_cases y <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three, P, π]
  have heig : P *ᵥ Φ = (1 / 4 : ℝ) • Φ := by
    ext x; fin_cases x <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, P, Φ]
  have hvar : ∀ z : Fin 3, (∑ y : Fin 3, P z y * (Φ y - Φ z) ^ 2) ≤ (9 / 16 : ℝ) := fun z ↦ by
    fin_cases z <;> norm_num [Fin.sum_univ_three, P, Φ]
  have hgap :
      ((1 / 4 : ℝ) ^ (2 * 2) * Φ 0 ^ 2 + (9 / 16 : ℝ) / (2 * (1 - (1 / 4 : ℝ)))) <
        ∑ y : Fin 3, (P ^ 2) 0 y * Φ y ^ 2 := by
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three, P, Φ]
  exact ⟨P, π, Φ, hP, hProb, hStat, heig, hvar, hgap⟩

end Sharpness

end Matrix
