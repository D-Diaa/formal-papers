/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.ElementaryOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Helton–McCullough–Rodman Descent for `m`-Symmetric Operators

This module develops Hilbert-space adjoint identities, Banach-algebra exponential factorization,
and the Helton–McCullough–Rodman even-to-odd descent theorem for bounded operators annihilated by
powers of the adjoint-paired generalized derivation
`PaperLib.ContinuousLinearMap.genDerivation (star S) S` (`X ↦ star S * X - X * S`).

On a complex Banach space `H`, the exponential of `z • genDerivation S T` in the Banach algebra of
bounded operators on `H →L[ℂ] H` factors as two-sided multiplication
`X ↦ exp (z • S) * X * exp ((-z) • T)`, and truncates to a polynomial of degree `< m` whenever
`(genDerivation S T ^ m) X = 0`. On a complex Hilbert space `H`, specializing to `T = S`,
left factor `star S`, and purely imaginary parameter `z = t * I` (`t : ℝ`) yields the congruence
identity
`exp ((t * I) • genDerivation (star S) S) X = star (exp (-(t * I) • S)) * X * exp (-(t * I) • S)`.
When `X` is positive and `m` is an even positive integer with
`(genDerivation (star S) S ^ m) X = 0`, positivity of this congruence family forces the odd-degree
leading term `(genDerivation (star S) S ^ (m - 1)) X` to vanish. In particular, every
`2`-symmetric bounded operator on a complex Hilbert space (`(genDerivation (star S) S ^ 2) 1 = 0`)
is self-adjoint, whereas a rank-one square-zero witness on `lp (fun _ : ℕ ↦ ℂ) 2` shows that odd
exponents (`m = 3`) do not descend.

## Main results

* `PaperLib.ContinuousLinearMap.genDerivation_pow_eq_zero_of_le`: upward persistence of
  annihilation under powers of a generalized derivation.
* `PaperLib.ContinuousLinearMap.star_elementaryMul_apply`,
  `PaperLib.ContinuousLinearMap.star_elementarySum_apply`,
  `PaperLib.ContinuousLinearMap.star_genDerivation_apply`,
  `PaperLib.ContinuousLinearMap.star_genDerivation_star_left_pow_apply_of_isSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_I_pow_smul_genDerivation_star_left_pow`:
  Hilbert-space adjoint formulas for elementary operators and iterated `δ_{S*, S}` powers.
* `PaperLib.ContinuousLinearMap.exp_elementaryMul_one_right_apply`,
  `PaperLib.ContinuousLinearMap.exp_elementaryMul_one_left_apply`,
  `PaperLib.ContinuousLinearMap.exp_smul_genDerivation_apply`,
  `PaperLib.ContinuousLinearMap.exp_smul_genDerivation_apply_eq_sum_of_pow_eq_zero`,
  `PaperLib.ContinuousLinearMap.exp_ofReal_mul_I_smul_genDerivation_star_left_apply`:
  Banach-algebra exponential factorization, truncation, and Hilbert-space congruence for
  generalized derivations.
* `PaperLib.ContinuousLinearMap.genDerivation_star_left_pow_pred_eq_zero_of_even_of_isPositive`,
  `PaperLib.ContinuousLinearMap.genDerivation_star_left_pow_pred_eq_zero_of_even`,
  `PaperLib.ContinuousLinearMap.genDerivation_star_left_one_eq_zero_iff`,
  `PaperLib.ContinuousLinearMap.genDerivation_star_left_sq_one_eq_zero_iff`:
  Helton–McCullough–Rodman even-to-odd `m`-symmetric descent and the `2`-symmetric
  self-adjointness characterization.
* `PaperLib.ContinuousLinearMap.exists_genDerivation_star_left_cube_eq_zero_sq_ne_zero_lp`:
  odd-`m` sharpness witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, DOI: 10.1007/978-1-4612-5561-1.
* T. Kato, *Perturbation Theory for Linear Operators*,
  Springer, 1995, DOI: 10.1007/978-3-642-66282-9.
* J. Agler and M. Stankus, *m-Isometric transformations of Hilbert space, I*,
  Integral Equations and Operator Theory, 1995, DOI: 10.1007/BF01222016.
-/

public section

open ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

/-! ## Upward persistence and Hilbert-space adjoint identities -/

section Persistence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Upward persistence of local annihilation by powers of a generalized derivation: if `m ≤ n` and
`(genDerivation S T ^ m) X = 0`, then `(genDerivation S T ^ n) X = 0`. -/
theorem genDerivation_pow_eq_zero_of_le {S : F →L[𝕜] F} {T : E →L[𝕜] E} {X : E →L[𝕜] F}
    {m n : ℕ} (hmn : m ≤ n) (h : (genDerivation S T ^ m) X = 0) :
    (genDerivation S T ^ n) X = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_apply_eq_comp, h, map_zero]

end Persistence

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space adjoint of `elementaryMul A B X` swaps and stars the outer factors:
`star (A * X * B) = star B * star X * star A`. -/
theorem star_elementaryMul_apply (A B X : H →L[ℂ] H) :
    star (elementaryMul A B X) = elementaryMul (star B) (star A) (star X) := by
  rw [elementaryMul_apply_eq_mul, elementaryMul_apply_eq_mul, star_mul, star_mul, ← mul_assoc]

/-- The Hilbert-space adjoint of a finite-sum elementary operator `elementarySum s A B X` swaps
and stars the left and right coefficient families. -/
theorem star_elementarySum_apply {ι : Type*} (s : Finset ι) (A B : ι → H →L[ℂ] H)
    (X : H →L[ℂ] H) :
    star (elementarySum s A B X) =
      elementarySum s (fun i ↦ star (B i)) (fun i ↦ star (A i)) (star X) := by
  simp only [elementarySum_def, sum_apply, star_sum, star_elementaryMul_apply]

/-- The Hilbert-space adjoint of `genDerivation S T X` satisfies
`star (genDerivation S T X) = -genDerivation (star T) (star S) (star X)`. -/
theorem star_genDerivation_apply (S T X : H →L[ℂ] H) :
    star (genDerivation S T X) = -genDerivation (star T) (star S) (star X) := by
  rw [genDerivation_apply_eq_mul_sub, genDerivation_apply_eq_mul_sub, star_sub, star_mul,
    star_mul, neg_sub]

/-- On a self-adjoint operator `X`, the `n`-th power of `genDerivation (star S) S` has parity
`(-1)^n` under the Hilbert-space adjoint. -/
theorem star_genDerivation_star_left_pow_apply_of_isSelfAdjoint {S X : H →L[ℂ] H}
    (hX : IsSelfAdjoint X) (n : ℕ) :
    star ((genDerivation (star S) S ^ n) X) =
      (-1 : ℂ) ^ n • (genDerivation (star S) S ^ n) X := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    exact hX.star_eq
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, star_genDerivation_apply, star_star, ih,
      map_smul, ← neg_smul, pow_succ, mul_neg_one]

/-- On a self-adjoint operator `X`, scaling `(genDerivation (star S) S ^ n) X` by `Complex.I ^ n`
produces a self-adjoint operator for every `n : ℕ`. -/
theorem isSelfAdjoint_I_pow_smul_genDerivation_star_left_pow {S X : H →L[ℂ] H}
    (hX : IsSelfAdjoint X) (n : ℕ) :
    IsSelfAdjoint ((Complex.I ^ n) • (genDerivation (star S) S ^ n) X) := by
  rw [isSelfAdjoint_iff, star_smul,
    star_genDerivation_star_left_pow_apply_of_isSelfAdjoint hX n, smul_smul, star_pow,
    Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul_neg, mul_one]

end Adjoint

/-! ## Banach-algebra exponential factorization, congruence, and truncation -/

section BanachExponential

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private lemma hasSum_exp_apply (L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (L ^ n) X) (NormedSpace.exp L X) := by
  simpa [Function.comp_def] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) L).map
    (apply ℂ (H →L[ℂ] H) X) (apply ℂ (H →L[ℂ] H) X).continuous

/-- Exponential of left multiplication `elementaryMul A 1` acts as left multiplication by
`NormedSpace.exp A`. -/
theorem exp_elementaryMul_one_right_apply (A X : H →L[ℂ] H) :
    NormedSpace.exp (elementaryMul A 1) X = NormedSpace.exp A * X := by
  have h₁ := hasSum_exp_apply (elementaryMul A 1) X
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map
    (elementaryMul (1 : H →L[ℂ] H) X) (elementaryMul (1 : H →L[ℂ] H) X).continuous
  refine h₁.unique ?_
  convert h₂ using 1
  · ext n
    simp [elementaryMul_pow, elementaryMul_apply_eq_mul]
  · simp [elementaryMul_apply_eq_mul]

/-- Exponential of right multiplication `elementaryMul 1 B` acts as right multiplication by
`NormedSpace.exp B`. -/
theorem exp_elementaryMul_one_left_apply (B X : H →L[ℂ] H) :
    NormedSpace.exp (elementaryMul 1 B) X = X * NormedSpace.exp B := by
  have h₁ := hasSum_exp_apply (elementaryMul 1 B) X
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map
    (elementaryMul X (1 : H →L[ℂ] H)) (elementaryMul X (1 : H →L[ℂ] H)).continuous
  refine h₁.unique ?_
  convert h₂ using 1
  · ext n
    simp [elementaryMul_pow, elementaryMul_apply_eq_mul]
  · simp [elementaryMul_apply_eq_mul]

/-- In the Banach algebra of bounded operators on `H →L[ℂ] H`, the exponential of
`z • genDerivation S T` acts by `X ↦ exp (z • S) * X * exp ((-z) • T)`. -/
theorem exp_smul_genDerivation_apply (S T X : H →L[ℂ] H) (z : ℂ) :
    NormedSpace.exp (z • genDerivation S T) X =
      NormedSpace.exp (z • S) * X * NormedSpace.exp ((-z) • T) := by
  have hdecomp : z • genDerivation S T =
      elementaryMul (z • S) 1 + elementaryMul 1 ((-z) • T) := by
    ext Y x
    simp [sub_eq_add_neg]
  have hcomm : Commute (elementaryMul (z • S) 1) (elementaryMul 1 ((-z) • T)) :=
    commute_elementaryMul (Commute.one_right (z • S)) (Commute.one_left ((-z) • T))
  let 𝔸 := (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)
  have hexp := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
  rw [hdecomp, hexp, mul_apply_eq_comp,
    exp_elementaryMul_one_left_apply, exp_elementaryMul_one_right_apply, mul_assoc]

/-- If `(genDerivation S T ^ m) X = 0`, then the exponential series for
`NormedSpace.exp (z • genDerivation S T) X` truncates to its partial sum over `Finset.range m`. -/
theorem exp_smul_genDerivation_apply_eq_sum_of_pow_eq_zero {S T X : H →L[ℂ] H} {m : ℕ}
    (h : (genDerivation S T ^ m) X = 0) (z : ℂ) :
    NormedSpace.exp (z • genDerivation S T) X =
      ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹ * z ^ n) • (genDerivation S T ^ n) X := by
  have h₁ := hasSum_exp_apply (z • genDerivation S T) X
  have hterm : (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((z • genDerivation S T) ^ n) X) =
      fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n) • (genDerivation S T ^ n) X :=
    funext fun n ↦ by rw [smul_pow, smul_apply, smul_smul]
  rw [hterm] at h₁
  refine h₁.unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_)
  have hmn : m ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  rw [genDerivation_pow_eq_zero_of_le hmn h, smul_zero]

end BanachExponential

section HilbertCongruence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Purely imaginary exponential congruence identity for `genDerivation (star S) S`: for every
`t : ℝ`, `exp ((t * I) • δ_{S*, S}) X = star (exp (-(t * I) • S)) * X * exp (-(t * I) • S)`. -/
theorem exp_ofReal_mul_I_smul_genDerivation_star_left_apply (S X : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • genDerivation (star S) S) X =
      star (NormedSpace.exp ((-((t : ℂ) * Complex.I)) • S)) * X *
        NormedSpace.exp ((-((t : ℂ) * Complex.I)) • S) := by
  rw [exp_smul_genDerivation_apply, NormedSpace.star_exp, star_smul]
  have hscalar : star (-((t : ℂ) * Complex.I)) = (t : ℂ) * Complex.I := by simp
  rw [hscalar]

end HilbertCongruence

/-! ## Helton–McCullough–Rodman even-to-odd `m`-symmetric descent -/

section PolynomialHelper

private lemma sum_lt_bound_mul_even_pow (k : ℕ) (c : ℕ → ℝ) {u : ℝ} (hu : 1 ≤ |u|) :
    ∑ n ∈ Finset.range (2 * k + 1), c n * u ^ n <
      (1 + ∑ n ∈ Finset.range (2 * k + 1), |c n|) * u ^ (2 * k) := by
  have hu_even : |u| ^ (2 * k) = u ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hu_pos : 0 < u ^ (2 * k) := by
    rw [← hu_even]
    exact pow_pos (lt_of_lt_of_le zero_lt_one hu) (2 * k)
  have hsum : ∑ n ∈ Finset.range (2 * k + 1), c n * u ^ n ≤
      (∑ n ∈ Finset.range (2 * k + 1), |c n|) * u ^ (2 * k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_le : n ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    calc
      c n * u ^ n ≤ |c n * u ^ n| := le_abs_self _
      _ = |c n| * |u| ^ n := by rw [abs_mul, abs_pow]
      _ ≤ |c n| * |u| ^ (2 * k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hn_le) (abs_nonneg _)
      _ = |c n| * u ^ (2 * k) := by rw [hu_even]
  linarith

private lemma leading_coeff_eq_zero_of_odd_of_forall_sum_nonneg {d : ℕ} (hd : Odd d)
    (c : ℕ → ℝ) (hpos : ∀ t : ℝ, 0 ≤ ∑ n ∈ Finset.range (d + 1), c n * t ^ n) :
    c d = 0 := by
  obtain ⟨k, rfl⟩ := hd
  by_contra hc
  let B : ℝ := 1 + ∑ n ∈ Finset.range (2 * k + 1), |c n|
  rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
  · let t : ℝ := max 1 (B / (-c (2 * k + 1)))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_abs : 1 ≤ |t| := ht1.trans (le_abs_self t)
    have ht_div : B / (-c (2 * k + 1)) ≤ t := le_max_right _ _
    have hmul : B ≤ t * (-c (2 * k + 1)) :=
      (div_le_iff₀ (neg_pos.mpr hc_lt)).mp ht_div
    have hlead : c (2 * k + 1) * t ^ (2 * k + 1) ≤ -B * t ^ (2 * k) := by
      have ht_even : 0 ≤ t ^ (2 * k) := by positivity
      calc
        c (2 * k + 1) * t ^ (2 * k + 1) = (c (2 * k + 1) * t) * t ^ (2 * k) := by ring
        _ ≤ (-B) * t ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (by linarith) ht_even
        _ = -B * t ^ (2 * k) := by ring
    have hlow := sum_lt_bound_mul_even_pow k c ht_abs
    have htot := hpos t
    rw [Finset.sum_range_succ] at htot
    linarith
  · let t : ℝ := max 1 (B / c (2 * k + 1))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_abs : 1 ≤ |-t| := by
      rw [abs_neg]
      exact ht1.trans (le_abs_self t)
    have ht_div : B / c (2 * k + 1) ≤ t := le_max_right _ _
    have hmul : B ≤ t * c (2 * k + 1) := (div_le_iff₀ hc_gt).mp ht_div
    have heven_neg : (-t) ^ (2 * k) = t ^ (2 * k) := by
      rw [pow_mul, pow_mul, neg_sq]
    have hlead : c (2 * k + 1) * (-t) ^ (2 * k + 1) ≤ -B * (-t) ^ (2 * k) := by
      have ht_even : 0 ≤ t ^ (2 * k) := by positivity
      calc
        c (2 * k + 1) * (-t) ^ (2 * k + 1)
          = -(c (2 * k + 1) * t) * (-t) ^ (2 * k) := by ring
        _ = -(c (2 * k + 1) * t) * t ^ (2 * k) := by rw [heven_neg]
        _ ≤ (-B) * t ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (by linarith) ht_even
        _ = -B * (-t) ^ (2 * k) := by rw [heven_neg]
    have hlow := sum_lt_bound_mul_even_pow k c ht_abs
    have htot := hpos (-t)
    rw [Finset.sum_range_succ] at htot
    linarith

end PolynomialHelper

section SymmetricDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Helton–McCullough–Rodman even-to-odd descent** on a positive operator: if `X` is positive,
`m` is an even positive integer, and `(genDerivation (star S) S ^ m) X = 0`, then
`(genDerivation (star S) S ^ (m - 1)) X = 0`. -/
theorem genDerivation_star_left_pow_pred_eq_zero_of_even_of_isPositive
    {S X : H →L[ℂ] H} {m : ℕ} (hX : X.IsPositive) (hm : Even m) (hm_pos : 0 < m)
    (h : (genDerivation (star S) S ^ m) X = 0) :
    (genDerivation (star S) S ^ (m - 1)) X = 0 := by
  let d : ℕ := m - 1
  have hdm : d + 1 = m := Nat.sub_add_cancel hm_pos
  have hd_odd : Odd d := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k - 1, by omega⟩
  let Y : ℕ → H →L[ℂ] H := fun n ↦ (Complex.I ^ n) • (genDerivation (star S) S ^ n) X
  have hYd_sa : IsSelfAdjoint (Y d) :=
    isSelfAdjoint_I_pow_smul_genDerivation_star_left_pow hX.isSelfAdjoint d
  have hYd_re : ∀ x : H, RCLike.re (inner ℂ (Y d x) x) = 0 := fun x ↦ by
    let c : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * RCLike.re (inner ℂ (Y n x) x)
    have hpoly : ∀ t : ℝ, 0 ≤ ∑ n ∈ Finset.range (d + 1), c n * t ^ n := fun t ↦ by
      let U : H →L[ℂ] H := NormedSpace.exp ((-((t : ℂ) * Complex.I)) • S)
      have hU_pos : (U.adjoint ∘L X ∘L U).IsPositive := hX.adjoint_conj U
      have hnonneg : 0 ≤ RCLike.re (inner ℂ ((U.adjoint ∘L X ∘L U) x) x) :=
        hU_pos.re_inner_nonneg_left x
      have hcong : U.adjoint ∘L X ∘L U =
          NormedSpace.exp (((t : ℂ) * Complex.I) • genDerivation (star S) S) X := by
        rw [exp_ofReal_mul_I_smul_genDerivation_star_left_apply, star_eq_adjoint, mul_def,
          mul_def, comp_assoc]
      rw [hcong, exp_smul_genDerivation_apply_eq_sum_of_pow_eq_zero h, ← hdm, sum_apply,
        sum_inner, map_sum] at hnonneg
      convert hnonneg using 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hterm : (((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) •
          (genDerivation (star S) S ^ n) X) x =
          ((((n.factorial : ℝ)⁻¹ * t ^ n : ℝ) : ℂ) • Y n) x := by
        simp only [Y, mul_pow, smul_apply, smul_smul]
        congr 1
        push_cast
        ring
      rw [hterm, smul_apply, inner_smul_left, Complex.conj_ofReal]
      dsimp only [c]
      rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
      ring
    have hcd := leading_coeff_eq_zero_of_odd_of_forall_sum_nonneg hd_odd c hpoly
    have hfac : ((d.factorial : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
    exact (mul_eq_zero.mp hcd).resolve_left hfac
  have hYd_zero : Y d = 0 := by
    apply coe_inj.mp
    rw [toLinearMap_zero, ← hYd_sa.isSymmetric.inner_map_self_eq_zero]
    intro x
    rw [← hYd_sa.isSymmetric.coe_re_inner_apply_self, coe_coe, hYd_re x, RCLike.ofReal_zero]
  have hI : Complex.I ^ d ≠ 0 := pow_ne_zero d Complex.I_ne_zero
  exact (smul_eq_zero.mp hYd_zero).resolve_left hI

/-- **Helton–McCullough–Rodman even-to-odd descent** for `m`-symmetric operators: if `m` is an
even positive integer and `(genDerivation (star S) S ^ m) 1 = 0`, then
`(genDerivation (star S) S ^ (m - 1)) 1 = 0`. -/
theorem genDerivation_star_left_pow_pred_eq_zero_of_even {S : H →L[ℂ] H} {m : ℕ}
    (hm : Even m) (hm_pos : 0 < m) (h : (genDerivation (star S) S ^ m) 1 = 0) :
    (genDerivation (star S) S ^ (m - 1)) 1 = 0 :=
  genDerivation_star_left_pow_pred_eq_zero_of_even_of_isPositive isPositive_one hm hm_pos h

/-- A bounded Hilbert-space operator `S` is `1`-symmetric (`genDerivation (star S) S 1 = 0`) if
and only if `S` is self-adjoint. -/
theorem genDerivation_star_left_one_eq_zero_iff {S : H →L[ℂ] H} :
    genDerivation (star S) S 1 = 0 ↔ IsSelfAdjoint S := by
  rw [genDerivation_apply_eq_mul_sub, mul_one, one_mul, sub_eq_zero, isSelfAdjoint_iff]

/-- Every `2`-symmetric bounded operator on a complex Hilbert space is self-adjoint:
`(genDerivation (star S) S ^ 2) 1 = 0 ↔ IsSelfAdjoint S`. -/
theorem genDerivation_star_left_sq_one_eq_zero_iff {S : H →L[ℂ] H} :
    (genDerivation (star S) S ^ 2) 1 = 0 ↔ IsSelfAdjoint S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ ?_⟩
  · have h₁ := genDerivation_star_left_pow_pred_eq_zero_of_even even_two Nat.zero_lt_two h
    rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one, genDerivation_star_left_one_eq_zero_iff] at h₁
  · have h₁ : (genDerivation (star S) S ^ 1) 1 = 0 := by
      rwa [pow_one, genDerivation_star_left_one_eq_zero_iff]
    exact genDerivation_pow_eq_zero_of_le (by omega) h₁

end SymmetricDescent

/-! ## Odd-`m` sharpness witness on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section OddSharpness

/-- Odd-`m` sharpness witness on `lp (fun _ : ℕ ↦ ℂ) 2`: there exists a nonzero square-zero
operator `N` that is `3`-symmetric (`(genDerivation (star N) N ^ 3) 1 = 0`) yet not `2`-symmetric
(`(genDerivation (star N) N ^ 2) 1 ≠ 0`). -/
theorem exists_genDerivation_star_left_cube_eq_zero_sq_ne_zero_lp :
    ∃ N : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      N ≠ 0 ∧ N ^ 2 = 0 ∧
        (genDerivation (star N) N ^ 3) 1 = 0 ∧
        (genDerivation (star N) N ^ 2) 1 ≠ 0 := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁ 1 = 0 := by rw [h0]; rfl
    simp [e₁] at h1
  have h10 : inner ℂ e₁ e₀ = 0 := by
    rw [lp.inner_single_left]
    simp [e₀]
  have h00 : inner ℂ e₀ e₀ = 1 := by
    rw [lp.inner_single_left]
    simp [e₀]
  have h11 : inner ℂ e₁ e₁ = 1 := by
    rw [lp.inner_single_left]
    simp [e₁]
  let N : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  have hN_ne : N ≠ 0 := InnerProductSpace.rankOne_ne_zero he₀_ne he₁_ne
  have hN_sq : N ^ 2 = 0 := by
    rw [sq, mul_def, InnerProductSpace.rankOne_comp_rankOne, h10, zero_smul]
  have hstarN_sq : (star N) ^ 2 = 0 := by
    rw [← star_pow, hN_sq, star_zero]
  have hcube : (genDerivation (star N) N ^ 3) 1 = 0 := by
    rw [genDerivation_pow_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < 4 := Finset.mem_range.mp hk
    rcases (by omega : 2 ≤ 3 - k ∨ 2 ≤ k) with hleft | hright
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hleft
      have hpow0 : (star N) ^ (3 - k) = 0 := by rw [hj, pow_add, hstarN_sq, zero_mul]
      rw [hpow0, zero_comp, smul_zero]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hright
      have hpow0 : N ^ k = 0 := by rw [hj, pow_add, hN_sq, zero_mul]
      rw [hpow0, comp_zero, comp_zero, smul_zero]
  have hsq_ne : (genDerivation (star N) N ^ 2) 1 ≠ 0 := by
    intro hsq0
    have h0 : ((genDerivation (star N) N ^ 2) 1) e₁ = 0 := by
      rw [hsq0]
      rfl
    have hcalc : (genDerivation (star N) N ^ 2) 1 = -(2 : ℂ) • (star N * N) := by
      rw [sq, mul_apply_eq_comp, genDerivation_apply_eq_mul_sub,
        genDerivation_apply_eq_mul_sub, mul_one, one_mul, mul_sub, sub_mul, ← sq, ← sq,
        hN_sq, hstarN_sq, zero_sub, sub_zero, neg_smul, two_smul]
      abel
    have hstarN_N : (star N * N) e₁ = e₁ := by
      rw [mul_apply_eq_comp, star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
      dsimp only [N]
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h11, one_smul, h00,
        one_smul]
    rw [hcalc, neg_smul, neg_apply, smul_apply, hstarN_N] at h0
    have hval : (-((2 : ℂ) • e₁)) 1 = (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 :=
      congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 1) h0
    have he1 : e₁ 1 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
    rw [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_zero, Pi.zero_apply,
      smul_eq_mul, he1, mul_one] at hval
    norm_num at hval
  exact ⟨N, hN_ne, hN_sq, hcube, hsq_ne⟩

end OddSharpness

end PaperLib.ContinuousLinearMap
