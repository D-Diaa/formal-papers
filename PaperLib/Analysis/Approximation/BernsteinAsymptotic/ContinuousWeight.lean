/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BernsteinAsymptotic.BernsteinSzego

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Bernstein's Asymptotic Theorem for Positive Continuous and Singular Weights

Establishes the analytic approximation core of Bernstein's 1931 asymptotic theorem on `[-1, 1]`.
Combining Weierstrass approximation, Chebyshev basis expansions, Chebyshev orthogonality, and
uniform closed-disk convergence of exponential and complex binomial series, we approximate any
strictly positive continuous weight `W` on `[-1, 1]` and algebraic factors `|x - b_k| ^ s_k`
(`b_k ∈ [-1, 1]`, `s_k ≥ 0`) by root-free closed-unit-disk polynomials `q : ℝ[X]`, deducing
explicit asymptotic bounds and the exact weighted Chebyshev limit.

## Main declarations

* `Polynomial.bernsteinSzegoWeight_mul`, `Polynomial.bernsteinSzegoWeight_prod`:
  multiplicativity of `Polynomial.bernsteinSzegoWeight` across polynomial products.
* `Polynomial.exists_bernsteinSzego_approx_of_continuousOn_pos`:
  simultaneous uniform relative approximation of `W` on `[-1, 1]` by `bernsteinSzegoWeight q`
  and of its Szegő geometric mean by `(q.eval 0)⁻¹`.
* `Polynomial.abs_sub_rpow_le_quadratic_exp`, `Polynomial.exists_rootFree_approx_quadratic_rpow`:
  pointwise bound for `|x - b| ^ p` via unit-circle quadratic factors and uniform relative
  approximation of `‖1 - 2 * b * r * e^{iθ} + r ^ 2 * e^{2iθ}‖ ^ a` by root-free real polynomials.
* `Polynomial.exists_monic_two_pow_mul_sSup_continuous_mul_prod_le`,
  `Polynomial.le_two_pow_mul_sSup_continuous_mul_prod`,
  `Polynomial.tendsto_two_pow_mul_sInf_continuous_mul_prod`,
  `Polynomial.tendsto_two_pow_mul_sInf_of_continuousOn_pos`:
  asymptotic upper/lower bounds and Bernstein's asymptotic limit for `W(x) * ∏_k |x - b_k| ^ s_k`
  and its specialization to pure positive continuous weights.
-/

public section

noncomputable section

open scoped Real

namespace Polynomial

open Real

/-- Multiplicativity of `bernsteinSzegoWeight`: `v_{q₁ * q₂}(x) = v_{q₁}(x) * v_{q₂}(x)`. -/
@[simp, grind =]
theorem bernsteinSzegoWeight_mul (q₁ q₂ : ℝ[X]) (x : ℝ) :
    bernsteinSzegoWeight (q₁ * q₂) x =
      bernsteinSzegoWeight q₁ x * bernsteinSzegoWeight q₂ x := by
  rw [bernsteinSzegoWeight_def, bernsteinSzegoWeight_def, bernsteinSzegoWeight_def,
    map_mul, norm_mul, mul_inv]

/-- Multiplicativity of `bernsteinSzegoWeight` over finite products of polynomials. -/
theorem bernsteinSzegoWeight_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    bernsteinSzegoWeight (∏ i ∈ s, f i) x = ∏ i ∈ s, bernsteinSzegoWeight (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private def intervalSup (w : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |w x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)

private def intervalChebyshevInf (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun P : ℝ[X] ↦ intervalSup w P) '' { P : ℝ[X] | P.Monic ∧ P.natDegree = n })

private lemma intervalSup_nonneg (w : ℝ → ℝ) (P : ℝ[X]) : 0 ≤ intervalSup w P :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma abs_mul_eval_le_intervalSup {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1))
    (P : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |w x * P.eval x| ≤ intervalSup w P := by
  rw [abs_mul]
  exact le_csSup
    (isCompact_Icc.image_of_continuousOn (hw.abs.mul P.continuous.continuousOn.abs)).bddAbove
    ⟨x, hx, rfl⟩

private lemma intervalSup_le_of_forall {w : ℝ → ℝ} {P : ℝ[X]} {M : ℝ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w x * P.eval x| ≤ M) : intervalSup w P ≤ M := by
  refine csSup_le ⟨|w 0| * |P.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [← abs_mul]; exact h x hx

private lemma intervalSup_le_mul_of_forall {w₁ w₂ : ℝ → ℝ}
    (hw₂ : ContinuousOn w₂ (Set.Icc (-1 : ℝ) 1)) {P₁ P₂ : ℝ[X]} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w₁ x * P₁.eval x| ≤ C * |w₂ x * P₂.eval x|) :
    intervalSup w₁ P₁ ≤ C * intervalSup w₂ P₂ :=
  intervalSup_le_of_forall fun x hx ↦
    (h x hx).trans (mul_le_mul_of_nonneg_left (abs_mul_eval_le_intervalSup hw₂ P₂ hx) hC)

private lemma intervalChebyshevInf_le (w : ℝ → ℝ) {P : ℝ[X]} (hPm : P.Monic) {n : ℕ}
    (hPn : P.natDegree = n) : intervalChebyshevInf w n ≤ intervalSup w P :=
  csInf_le ⟨0, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ intervalSup_nonneg w Q⟩ ⟨P, ⟨hPm, hPn⟩, rfl⟩

private lemma le_intervalChebyshevInf (w : ℝ → ℝ) (n : ℕ) {M : ℝ}
    (h : ∀ P : ℝ[X], P.Monic → P.natDegree = n → M ≤ intervalSup w P) :
    M ≤ intervalChebyshevInf w n := by
  refine le_csInf ⟨intervalSup w (X ^ n), X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩ ?_
  rintro _ ⟨P, ⟨hPm, hPn⟩, rfl⟩; exact h P hPm hPn

private lemma aeval_real_cast (q : ℝ[X]) (x : ℝ) : aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
  rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.coe_algebraMap]

private lemma rpow_add_of_nonneg_exp {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ a * x ^ b = x ^ (a + b) := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · exact (Real.rpow_add' hx hab).symm

private lemma prod_rpow_of_pos {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (f : ι → ℝ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma exists_rel_bounds_on_closedBall {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hunif : TendstoUniformlyOn F g Filter.atTop (Metric.closedBall (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F m z ≠ 0 ∧ (1 - η) * ‖g z‖ ≤ ‖F m z‖ ∧ ‖F m z‖ ≤ (1 + η) * ‖g z‖ := by
  obtain ⟨z_min, hz_min, hc₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hg_cont.norm
  have hc₀_pos : 0 < ‖g z_min‖ := norm_pos_iff.mpr (hg_ne z_min hz_min)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (η * ‖g z_min‖) (mul_pos hη0 hc₀_pos))
  refine ⟨N, fun m hm z hz ↦ ?_⟩
  have hlt : ‖F m z - g z‖ < η * ‖g z‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hN m hm z hz).trans_le (mul_le_mul_of_nonneg_left (hc₀ hz) hη0.le)
  have h1 := norm_sub_norm_le (g z) (F m z); rw [norm_sub_rev] at h1
  have h2 := norm_le_norm_sub_add (F m z) (g z)
  have hlo : (1 - η) * ‖g z‖ ≤ ‖F m z‖ := by linarith
  have hpos : 0 < ‖F m z‖ :=
    lt_of_lt_of_le (mul_pos (by linarith) (norm_pos_iff.mpr (hg_ne z hz))) hlo
  exact ⟨norm_pos_iff.mp hpos, hlo, by linarith⟩

private lemma two_pow_mul_inv_pred {n A : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + A - 1))⁻¹ = 2 * ((2 : ℝ) ^ A)⁻¹ := by
  rw [show n + A - 1 = (n - 1) + A by omega, pow_add, mul_inv]
  nth_rw 1 [show n = (n - 1) + 1 by omega]; rw [pow_succ]
  have h1 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℝ) ^ A ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-! ### Section 1: Polynomial Approximation of Positive Continuous Weights -/

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h3 : 1 ≤ (1 + 2 * t) * Real.exp (-t) :=
    (by nlinarith : 1 ≤ (1 + 2 * t) * (1 - t)).trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos t).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4

private lemma integral_div_sqrt_eq_integral_cos (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, g x / √(1 - x ^ 2) = ∫ θ in (0 : ℝ)..π, g (cos θ) := by
  have h_div : (fun x : ℝ ↦ g x / √(1 - x ^ 2)) = fun x : ℝ ↦ g x * √((1 - x ^ 2)⁻¹) := by
    ext x; rw [sqrt_inv, div_eq_mul_inv]
  rw [h_div, ← Chebyshev.integral_measureT, Chebyshev.integral_measureT_eq_integral_cos]

private lemma re_ofReal_mul_exp_ofReal_mul_I (a t : ℝ) :
    ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re = a * Real.cos t := by
  rw [Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

private lemma chebyshev_power_poly_props {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    (∑ j : Fin (d + 1), C (Chebyshev.chebyshevReprCoeff d p hp j) * X ^ (j : ℕ)).eval 0 =
        Chebyshev.chebyshevReprCoeff d p hp 0 ∧
      (∀ θ : ℝ, (aeval (Complex.exp (Complex.I * θ))
        (∑ j : Fin (d + 1), C (Chebyshev.chebyshevReprCoeff d p hp j) * X ^ (j : ℕ))).re =
        p.eval (cos θ)) ∧
      ∫ θ in (0 : ℝ)..π, p.eval (cos θ) = Chebyshev.chebyshevReprCoeff d p hp 0 * π := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; have hval : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne hj0; simp [hval]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · intro θ; rw [Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp (cos θ)]
    have hQ : aeval (Complex.exp (Complex.I * θ))
          (∑ j : Fin (d + 1), C (Chebyshev.chebyshevReprCoeff d p hp j) * X ^ (j : ℕ)) =
        ∑ j : Fin (d + 1), ((Chebyshev.chebyshevReprCoeff d p hp j : ℝ) : ℂ) *
          Complex.exp ((((j : ℕ) * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [map_sum, map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X,
        ← Complex.exp_nat_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; push_cast; ring
    rw [hQ, Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [re_ofReal_mul_exp_ofReal_mul_I, Chebyshev.T_real_cos, Int.cast_natCast]
  · rw [← Chebyshev.integral_measureT_eq_integral_cos (f := fun x ↦ p.eval x)]
    have hp_fun : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ ∑ j : Fin (d + 1),
        Chebyshev.chebyshevReprCoeff d p hp j * (Chebyshev.T ℝ j).eval x := by
      ext x; exact Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp x
    rw [hp_fun, MeasureTheory.integral_finsetSum (f := fun j x ↦
        Chebyshev.chebyshevReprCoeff d p hp j * (Chebyshev.T ℝ j).eval x) _ fun j _ ↦
      (Chebyshev.integrable_measureT (Chebyshev.T ℝ j).continuous.continuousOn).const_mul _,
      Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, Nat.cast_zero, MeasureTheory.integral_const_mul,
        Chebyshev.integral_eval_T_real_measureT_zero]
    · intro j _ hj0
      rw [MeasureTheory.integral_const_mul, Chebyshev.integral_eval_T_real_measureT_of_ne_zero
        (Nat.cast_ne_zero.mpr (Fin.val_ne_of_ne hj0)), mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma tendstoUniformlyOn_exp_poly (R : ℝ[X]) :
    TendstoUniformlyOn
      (fun K (z : ℂ) ↦ aeval z (∑ k ∈ Finset.range K, C ((k.factorial : ℝ)⁻¹) * R ^ k))
      (fun z : ℂ ↦ Complex.exp (aeval z R)) Filter.atTop (Metric.closedBall (0 : ℂ) 1) := by
  let D : Set ℂ := Metric.closedBall (0 : ℂ) 1
  obtain ⟨z_max, _, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ R.continuous_aeval.norm.continuousOn
  let B : ℝ := ‖aeval z_max R‖
  have hs_norm : Summable (fun k : ℕ ↦ B ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.norm_expSeries_div_summable B).congr fun k ↦
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) k) (Nat.cast_nonneg _))
  have h_bound : ∀ k : ℕ, ∀ z ∈ D,
      ‖(aeval z R) ^ k / (k.factorial : ℂ)‖ ≤ B ^ k / (k.factorial : ℝ) := fun k z hz ↦ by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB hz) k)
      (Nat.cast_nonneg _)
  have h_unif := tendstoUniformlyOn_tsum_nat hs_norm h_bound
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε; filter_upwards [h_unif ε hε] with K hK z hz
  have h_part : (∑ k ∈ Finset.range K, (aeval z R) ^ k / (k.factorial : ℂ)) =
      aeval z (∑ k ∈ Finset.range K, C ((k.factorial : ℝ)⁻¹) * R ^ k) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [div_eq_inv_mul, mul_comm]
  have h_lim : (∑' k : ℕ, (aeval z R) ^ k / (k.factorial : ℂ)) = Complex.exp (aeval z R) := by
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp (aeval z R)).tsum_eq
  rw [← h_lim, ← h_part]; exact hK z hz

/-- **Uniform closed-unit-disk polynomial approximation of positive continuous weights**:
for `W : ℝ → ℝ` continuous and strictly positive on `[-1, 1]` and `δ ∈ (0, 1 / 2]`, there exists
`q : ℝ[X]` with `0 < q.eval 0` and no roots in `{‖z‖ ≤ 1}` such that `(q.eval 0)⁻¹` and
`bernsteinSzegoWeight q` approximate the Szegő geometric mean and `W` within `1 ± δ`. -/
theorem exists_bernsteinSzego_approx_of_continuousOn_pos {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ q : ℝ[X], 0 < q.eval 0 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) ∧
      (1 - δ) * Real.exp ((1 / Real.pi) *
          ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) ≤ (q.eval 0)⁻¹ ∧
      (q.eval 0)⁻¹ ≤ (1 + δ) * Real.exp ((1 / Real.pi) *
          ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (1 - δ) * bernsteinSzegoWeight q x ≤ W x ∧ W x ≤ (1 + δ) * bernsteinSzegoWeight q x := by
  let η : ℝ := δ / 8
  have hη_pos : 0 < η := by positivity
  have hη_half : η ≤ 1 / 2 := by dsimp [η]; linarith
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log (W x)) (Set.Icc (-1 : ℝ) 1) :=
    hW_cont.log fun x hx ↦ (hW_pos x hx).ne'
  obtain ⟨p, hp_near⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x ↦ -Real.log (W x)) hlog_cont.neg η hη_pos
  have hp_deg : p ∈ Polynomial.degreeLE ℝ p.natDegree :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree
  let a := Chebyshev.chebyshevReprCoeff p.natDegree p hp_deg
  let Q : ℝ[X] := ∑ j : Fin (p.natDegree + 1), C (a j) * X ^ (j : ℕ)
  obtain ⟨hQ0, hQ_re, hp_int⟩ := chebyshev_power_poly_props hp_deg
  let I_W : ℝ := (1 / π) * ∫ x in (-1 : ℝ)..1, Real.log (W x) / √(1 - x ^ 2)
  have ha0_near : |-a 0 - I_W| ≤ η := by
    have hcm : ∀ θ : ℝ, cos θ ∈ Set.Icc (-1 : ℝ) 1 := fun θ ↦ ⟨neg_one_le_cos θ, cos_le_one θ⟩
    have hp_ci : IntervalIntegrable (fun θ : ℝ ↦ p.eval (cos θ)) MeasureTheory.volume 0 π :=
      (p.continuous.comp continuous_cos).intervalIntegrable 0 π
    have hw_ci : IntervalIntegrable (fun θ : ℝ ↦ Real.log (W (cos θ))) MeasureTheory.volume 0 π :=
      (hlog_cont.comp continuous_cos.continuousOn fun θ _ ↦ hcm θ).intervalIntegrable_of_Icc
        pi_pos.le
    have h_diff := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
      (C := η) (f := fun θ ↦ p.eval (cos θ) + Real.log (W (cos θ))) fun θ _ ↦ by
        rw [Real.norm_eq_abs, show p.eval (cos θ) + Real.log (W (cos θ)) =
          p.eval (cos θ) - -Real.log (W (cos θ)) by ring]; exact (hp_near (cos θ) (hcm θ)).le
    rw [intervalIntegral.integral_add hp_ci hw_ci, hp_int,
      ← integral_div_sqrt_eq_integral_cos (fun x ↦ Real.log (W x)),
      Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] at h_diff
    rw [show -a 0 - I_W = -(a 0 * π + ∫ x in (-1 : ℝ)..1, Real.log (W x) / √(1 - x ^ 2)) / π by
      dsimp [I_W]; field_simp [pi_ne_zero]; ring, abs_div, abs_neg, abs_of_pos pi_pos,
      div_le_iff₀ pi_pos]; exact h_diff
  let R : ℝ[X] := Q - C (a 0)
  obtain ⟨N₀, hN₀⟩ := exists_rel_bounds_on_closedBall (tendstoUniformlyOn_exp_poly R)
    (Complex.continuous_exp.comp R.continuous_aeval).continuousOn (fun _ _ ↦ Complex.exp_ne_zero _)
    hη_pos (by linarith)
  let K : ℕ := max 1 N₀
  let S_poly : ℝ[X] := ∑ k ∈ Finset.range K, C ((k.factorial : ℝ)⁻¹) * R ^ k
  let q : ℝ[X] := C (Real.exp (a 0)) * S_poly
  have hR0 : R.eval 0 = 0 := by rw [show R = Q - C (a 0) from rfl, eval_sub, eval_C, hQ0, sub_self]
  have hq0_eq : q.eval 0 = Real.exp (a 0) := by
    rw [show q = _ from rfl, eval_mul, eval_C, ← coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hR0, zero_pow hk0]
    · intro h0; simp only [Finset.mem_range] at h0; have := le_max_left 1 N₀; omega
  have hK_bd := hN₀ K (le_max_right 1 N₀)
  refine ⟨q, hq0_eq ▸ Real.exp_pos (a 0), fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · have hS_ne := (hK_bd z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).1
    rw [show q = C (Real.exp (a 0)) * S_poly from rfl, map_mul, aeval_C, Complex.coe_algebraMap]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hS_ne
  · rw [hq0_eq, ← Real.exp_neg]
    have hexp_lo : Real.exp (-η) * Real.exp I_W ≤ Real.exp (-a 0) := by
      rw [← Real.exp_add, add_comm (-η) I_W, ← sub_eq_add_neg]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp ha0_near).1])
    have h1η : 1 - δ ≤ Real.exp (-η) := by
      have := Real.add_one_le_exp (-η); dsimp [η] at *; linarith
    exact (mul_le_mul_of_nonneg_right h1η (Real.exp_pos _).le).trans hexp_lo
  · rw [hq0_eq, ← Real.exp_neg]
    have hexp_hi : Real.exp (-a 0) ≤ Real.exp η * Real.exp I_W := by
      rw [← Real.exp_add, add_comm η I_W]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp ha0_near).2])
    exact hexp_hi.trans (mul_le_mul_of_nonneg_right
      ((exp_le_one_add_two_mul hη_pos.le hη_half).trans (by dsimp [η]; linarith))
      (Real.exp_pos _).le)
  · intro x hx
    set z := Complex.exp (Complex.I * arccos x)
    obtain ⟨hS_ne, hs_lo, hs_hi⟩ := hK_bd z (by
      simp [z, Metric.mem_closedBall, dist_zero_right, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I])
    have hnorm_q : ‖aeval z q‖ = Real.exp (a 0) * ‖aeval z S_poly‖ := by simp [q]
    have hnorm_exp : Real.exp (a 0) * ‖Complex.exp (aeval z R)‖ = Real.exp (p.eval x) := by
      rw [Complex.norm_exp, ← Real.exp_add,
        show a 0 + (aeval z R).re = (aeval z Q).re by simp [R, map_sub],
        hQ_re (arccos x), cos_arccos hx.1 hx.2]
    have hb_lo : (1 - η) * Real.exp (p.eval x) ≤ ‖aeval z q‖ := by
      rw [hnorm_q, ← hnorm_exp, ← mul_assoc, mul_comm (1 - η), mul_assoc]
      exact mul_le_mul_of_nonneg_left hs_lo (Real.exp_pos _).le
    have hb_hi : ‖aeval z q‖ ≤ (1 + η) * Real.exp (p.eval x) := by
      rw [hnorm_q, ← hnorm_exp, ← mul_assoc, mul_comm (1 + η), mul_assoc]
      exact mul_le_mul_of_nonneg_left hs_hi (Real.exp_pos _).le
    have hqz_pos : 0 < ‖aeval z q‖ := by
      rw [hnorm_q]; exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hS_ne)
    have hWx_pos : 0 < W x := hW_pos x hx
    have hp_abs := abs_lt.mp (hp_near x hx)
    rw [bernsteinSzegoWeight_def]
    change (1 - δ) * ‖aeval z q‖⁻¹ ≤ W x ∧ W x ≤ (1 + δ) * ‖aeval z q‖⁻¹
    rw [mul_inv_le_iff₀ hqz_pos, le_mul_inv_iff₀ hqz_pos]
    constructor
    · have hexp_lo : Real.exp (-η) * (W x)⁻¹ ≤ Real.exp (p.eval x) := by
        rw [← Real.exp_log hWx_pos, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hp_abs.1])
      have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have h3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hWx_pos.le)).trans hexp_lo)
        (by dsimp [η]; linarith)).trans hb_lo) hWx_pos.le
      rw [show W x * ((1 - η) * ((1 - η) * (W x)⁻¹)) = (1 - η) ^ 2 by
        field_simp [hWx_pos.ne']] at h3
      exact (by dsimp [η]; nlinarith : 1 - δ ≤ (1 - η) ^ 2).trans h3
    · have hexp_hi : Real.exp (p.eval x) ≤ Real.exp η * (W x)⁻¹ := by
        rw [← Real.exp_log hWx_pos, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hp_abs.2])
      have h3 := mul_le_mul_of_nonneg_left (hb_hi.trans (mul_le_mul_of_nonneg_left
        (hexp_hi.trans (mul_le_mul_of_nonneg_right (exp_le_one_add_two_mul hη_pos.le hη_half)
          (inv_nonneg.mpr hWx_pos.le))) (by positivity))) hWx_pos.le
      rw [show W x * ((1 + η) * ((1 + 2 * η) * (W x)⁻¹)) = (1 + η) * (1 + 2 * η) by
        field_simp [hWx_pos.ne']] at h3
      exact h3.trans (by dsimp [η] at hη_half ⊢; nlinarith)

/-! ### Section 2: Quadratic Unit-Circle Factors and Interior Singularities -/

private def quadraticCircleFactor (b r : ℝ) (z : ℂ) : ℂ :=
  1 - 2 * (b : ℂ) * (r : ℂ) * z + (r : ℂ) ^ 2 * z ^ 2

private lemma quadraticCircleFactor_eq_mul {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) (r : ℝ) (z : ℂ) :
    quadraticCircleFactor b r z =
      (1 - (r : ℂ) * Complex.exp (Complex.I * arccos b) * z) *
        (1 - (r : ℂ) * Complex.exp (-(Complex.I * arccos b)) * z) := by
  set α := arccos b
  set u := Complex.exp (Complex.I * α); set v := Complex.exp (-(Complex.I * α))
  have huv : u * v = 1 := by dsimp [u, v]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hu_add_v : u + v = 2 * (b : ℂ) := by
    have hu : u = (cos α : ℂ) + (sin α : ℂ) * Complex.I := by
      dsimp [u]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    have hv : v = (cos α : ℂ) - (sin α : ℂ) * Complex.I := by
      dsimp [v]; rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, cos_neg, sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
    rw [hu, hv, cos_arccos hb.1 hb.2]; ring
  calc quadraticCircleFactor b r z
      = 1 - (r : ℂ) * (u + v) * z + (r : ℂ) ^ 2 * (u * v) * z ^ 2 := by
        rw [quadraticCircleFactor, hu_add_v, huv]; ring
    _ = (1 - (r : ℂ) * u * z) * (1 - (r : ℂ) * v * z) := by ring

private lemma quadraticCircleFactor_ne_zero {b r : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : quadraticCircleFactor b r z ≠ 0 := by
  rw [quadraticCircleFactor_eq_mul hb]
  have hfac : ∀ w : ℂ, ‖w‖ = 1 → 1 - (r : ℂ) * w * z ≠ 0 := fun w hw h0 ↦ by
    have hn : ‖(r : ℂ) * w * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw, mul_one]
      exact (mul_le_of_le_one_right hr.1.le hz).trans_lt hr.2
    have heq := congrArg (fun ζ : ℂ ↦ ‖ζ‖) (sub_eq_zero.mp h0); rw [norm_one] at heq; linarith
  refine mul_ne_zero (hfac _ ?_) (hfac _ ?_)
  · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · rw [show -(Complex.I * (arccos b : ℂ)) = ((-arccos b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private lemma two_mul_sub_cos_le_norm_sq (r φ : ℝ) :
    2 * r * (1 - cos φ) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 := by
  have hre : (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).re = 1 - r * cos φ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).im = -(r * sin φ) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him,
    show (1 - r * cos φ) * (1 - r * cos φ) + -(r * sin φ) * -(r * sin φ) =
      (1 - r) ^ 2 + 2 * r * (1 - cos φ) + r ^ 2 * (sin φ ^ 2 + cos φ ^ 2 - 1) by ring,
    sin_sq_add_cos_sq]
  linarith [sq_nonneg (1 - r)]

private lemma one_sub_cos_add_mul_sub_eq_sq (α θ : ℝ) :
    (1 - cos (α + θ)) * (1 - cos (-α + θ)) = (cos θ - cos α) ^ 2 := by
  rw [show -α + θ = θ - α by ring, cos_add, cos_sub]
  have hα : sin α ^ 2 = 1 - cos α ^ 2 := by linarith [sin_sq_add_cos_sq α]
  have hθ : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  calc (1 - (cos α * cos θ - sin α * sin θ)) * (1 - (cos θ * cos α + sin θ * sin α))
      = (1 - cos α * cos θ) ^ 2 - sin α ^ 2 * sin θ ^ 2 := by ring
    _ = (1 - cos α * cos θ) ^ 2 - (1 - cos α ^ 2) * (1 - cos θ ^ 2) := by rw [hα, hθ]
    _ = (cos θ - cos α) ^ 2 := by ring

/-- Pointwise bound on `[-1, 1]` comparing `|x - b| ^ p` with the unit-circle quadratic factor
`‖1 - 2 * b * r * exp (I * arccos x) + r ^ 2 * exp (I * arccos x) ^ 2‖ ^ p`. -/
theorem abs_sub_rpow_le_quadratic_exp {b x r p : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : 0 < r) (hp : 0 ≤ p) :
    |x - b| ^ p ≤ (2 * r) ^ (-p) *
      ‖1 - 2 * (b : ℂ) * (r : ℂ) * Complex.exp (Complex.I * Real.arccos x) +
        (r : ℂ) ^ 2 * Complex.exp (Complex.I * Real.arccos x) ^ 2‖ ^ p := by
  set α := arccos b; set θ := arccos x; set z := Complex.exp (Complex.I * θ)
  change |x - b| ^ p ≤ (2 * r) ^ (-p) * ‖quadraticCircleFactor b r z‖ ^ p
  have hfac : quadraticCircleFactor b r z =
      (1 - (r : ℂ) * Complex.exp (Complex.I * ((α + θ : ℝ) : ℂ))) *
        (1 - (r : ℂ) * Complex.exp (Complex.I * ((-α + θ : ℝ) : ℂ))) := by
    rw [quadraticCircleFactor_eq_mul hb]
    congr 1 <;> (congr 1; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
  have hsq_le : (2 * r * |x - b|) ^ 2 ≤ ‖quadraticCircleFactor b r z‖ ^ 2 := by
    have hmul := mul_le_mul (two_mul_sub_cos_le_norm_sq r (α + θ))
      (two_mul_sub_cos_le_norm_sq r (-α + θ))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)
    calc (2 * r * |x - b|) ^ 2 = 4 * r ^ 2 * (cos θ - cos α) ^ 2 := by
          rw [cos_arccos hx.1 hx.2, cos_arccos hb.1 hb.2, mul_pow, sq_abs]; ring
      _ = (2 * r * (1 - cos (α + θ))) * (2 * r * (1 - cos (-α + θ))) := by
          rw [← one_sub_cos_add_mul_sub_eq_sq]; ring
      _ ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * ((α + θ : ℝ) : ℂ))‖ ^ 2 *
            ‖1 - (r : ℂ) * Complex.exp (Complex.I * ((-α + θ : ℝ) : ℂ))‖ ^ 2 := hmul
      _ = ‖quadraticCircleFactor b r z‖ ^ 2 := by rw [hfac, norm_mul, mul_pow]
  have hlin : 2 * r * |x - b| ≤ ‖quadraticCircleFactor b r z‖ := by
    by_contra hlt; nlinarith [norm_nonneg (quadraticCircleFactor b r z),
      mul_nonneg (by positivity : 0 ≤ 2 * r) (abs_nonneg (x - b))]
  have hdiv : |x - b| ≤ (2 * r)⁻¹ * ‖quadraticCircleFactor b r z‖ :=
    (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
  have hp1 := rpow_le_rpow (abs_nonneg _) hdiv hp
  rwa [mul_rpow (by positivity) (norm_nonneg _), inv_rpow (by positivity),
    ← rpow_neg (by positivity)] at hp1

private def complexBinomialPartialSum (a : ℝ) (w : ℂ) (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range m, C (Ring.choose (a : ℂ) k * w ^ k) * X ^ k

private lemma eval_zero_complexBinomialPartialSum (a : ℝ) (w : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (complexBinomialPartialSum a w m).eval 0 = 1 := by
  rw [complexBinomialPartialSum, ← coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [hk0]
  · intro h0; simp only [Finset.mem_range] at h0; omega

private lemma map_conj_complexBinomialPartialSum (a : ℝ) (w : ℂ) (m : ℕ) :
    (complexBinomialPartialSum a w m).map (starRingEnd ℂ) =
      complexBinomialPartialSum a (star w) m := by
  rw [complexBinomialPartialSum, complexBinomialPartialSum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    map_pow, ← Complex.ofReal_choose, Complex.conj_ofReal, Complex.star_def]

private lemma exists_real_poly_of_map_conj_eq_self {P : ℂ[X]} (hP : P.map (starRingEnd ℂ) = P) :
    ∃ q : ℝ[X], ∀ z : ℂ, aeval z q = P.eval z := by
  refine ⟨∑ d ∈ Finset.range (P.natDegree + 1), C (P.coeff d).re * X ^ d, fun z ↦ ?_⟩
  rw [map_sum, eval_eq_sum_range]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd : (starRingEnd ℂ) (P.coeff d) = P.coeff d := by
    simpa [coeff_map] using congrArg (fun S : ℂ[X] ↦ S.coeff d) hP
  have hre : ((P.coeff d).re : ℂ) = P.coeff d :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp hd).symm
  simp [hre]

private lemma tendstoUniformlyOn_complexBinomialPartialSum (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    TendstoUniformlyOn (fun m (z : ℂ) ↦ (complexBinomialPartialSum a w m).eval z)
      (fun z : ℂ ↦ (1 + w * z) ^ (a : ℂ)) Filter.atTop (Metric.closedBall (0 : ℂ) 1) := by
  let S : FormalMultilinearSeries ℂ ℂ ℂ := binomialSeries ℂ (a : ℂ)
  have hfp : HasFPowerSeriesOnBall (fun ζ : ℂ ↦ (1 + ζ) ^ (a : ℂ)) S 0 1 :=
    Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
  have hball_w : w ∈ Metric.eball (0 : ℂ) S.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hw) hfp.r_le
  have hs_coeff : ∀ k : ℕ, S.coeff k = Ring.choose (a : ℂ) k := fun k ↦ by simp [S, binomialSeries]
  have hs_norm : Summable (fun k : ℕ ↦ ‖Ring.choose (a : ℂ) k‖ * ‖w‖ ^ k) :=
    (S.summable_norm_apply hball_w).congr fun k ↦ by simp [hs_coeff, norm_pow, mul_comm]
  have h_bound : ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(Ring.choose (a : ℂ) k * w ^ k) * z ^ k‖ ≤ ‖Ring.choose (a : ℂ) k‖ * ‖w‖ ^ k :=
    fun k z hz ↦ by
      have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn)
        (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans_eq (mul_one _)
  have h_unif := tendstoUniformlyOn_tsum_nat hs_norm h_bound
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε; filter_upwards [h_unif ε hε] with m hm z hz
  have h_part : (∑ k ∈ Finset.range m, (Ring.choose (a : ℂ) k * w ^ k) * z ^ k) =
      (complexBinomialPartialSum a w m).eval z := by
    rw [complexBinomialPartialSum, ← coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hwz_eball : w * z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg w) hzn).trans_lt hw
  have hhas := hfp.hasSum hwz_eball; rw [zero_add] at hhas
  have h_lim : (∑' k : ℕ, (Ring.choose (a : ℂ) k * w ^ k) * z ^ k) = (1 + w * z) ^ (a : ℂ) :=
    (hhas.congr_fun fun k ↦ by simp [hs_coeff, mul_pow]; ring).tsum_eq
  rw [← h_lim, ← h_part]; exact hm z hz

/-- **Uniform closed-unit-disk polynomial approximation of interior quadratic factors**:
for `b ∈ [-1, 1]`, `a : ℝ`, `r ∈ (0, 1)`, and `δ ∈ (0, 1 / 2]`, there exists `q : ℝ[X]` with
`q.eval 0 = 1` and no roots in `{‖z‖ ≤ 1}` whose modulus on the upper unit semicircle approximates
`‖1 - 2 * b * r * e^{iθ} + r ^ 2 * e^{2iθ}‖ ^ a` within `1 ± δ`. -/
theorem exists_rootFree_approx_quadratic_rpow {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) (a : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∃ q : ℝ[X], q.eval 0 = 1 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q ≠ 0) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        (1 - δ) * ‖1 - 2 * (b : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ) +
            (r : ℂ) ^ 2 * Complex.exp (Complex.I * θ) ^ 2‖ ^ a ≤
          ‖aeval (Complex.exp (Complex.I * θ)) q‖ ∧
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ ≤
          (1 + δ) * ‖1 - 2 * (b : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ) +
            (r : ℂ) ^ 2 * Complex.exp (Complex.I * θ) ^ 2‖ ^ a := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let u : ℂ := Complex.exp (Complex.I * arccos b)
  let v : ℂ := Complex.exp (-(Complex.I * arccos b))
  have hu_star : star u = v := by
    rw [Complex.star_def]; dsimp [u, v]; rw [← Complex.exp_conj]; simp
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hv_norm : ‖v‖ = 1 := by rw [← hu_star, norm_star, hu_norm]
  let w₁ : ℂ := -(r : ℂ) * u; let w₂ : ℂ := -(r : ℂ) * v
  have hw₁_norm : ‖w₁‖ < 1 := by
    dsimp [w₁]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hu_norm,
      mul_one]; exact hr.2
  have hw₂_norm : ‖w₂‖ < 1 := by
    dsimp [w₂]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hv_norm,
      mul_one]; exact hr.2
  let g₁ : ℂ → ℂ := fun z ↦ (1 + w₁ * z) ^ (a : ℂ)
  let g₂ : ℂ → ℂ := fun z ↦ (1 + w₂ * z) ^ (a : ℂ)
  have h_slit : ∀ w : ℂ, ‖w‖ < 1 → ∀ z ∈ K, 1 + w * z ∈ Complex.slitPlane := fun w hw z hz ↦
    Complex.mem_slitPlane_of_norm_lt_one ((norm_mul w z).le.trans_lt
      ((mul_le_of_le_one_right (norm_nonneg w)
        (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz)).trans_lt hw))
  have h_cont : ∀ (w : ℂ), (∀ z ∈ K, 1 + w * z ∈ Complex.slitPlane) →
      ContinuousOn (fun z : ℂ ↦ (1 + w * z) ^ (a : ℂ)) K := fun w hs z hz ↦
    ContinuousWithinAt.cpow ((continuous_const.add (continuous_const.mul
      continuous_id)).continuousWithinAt) continuousWithinAt_const (hs z hz)
  have h_ne : ∀ (w : ℂ), (∀ z ∈ K, 1 + w * z ∈ Complex.slitPlane) →
      ∀ z ∈ K, (1 + w * z) ^ (a : ℂ) ≠ 0 := fun w hs z hz ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (hs z hz)))
  let η : ℝ := δ / 4
  have hη0 : 0 < η := by have := hδ.1; positivity
  have hη1 : η < 1 := by have := hδ.2; dsimp [η]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_rel_bounds_on_closedBall
    (tendstoUniformlyOn_complexBinomialPartialSum a hw₁_norm) (h_cont w₁ (h_slit w₁ hw₁_norm))
    (h_ne w₁ (h_slit w₁ hw₁_norm)) hη0 hη1
  obtain ⟨N₂, hN₂⟩ := exists_rel_bounds_on_closedBall
    (tendstoUniformlyOn_complexBinomialPartialSum a hw₂_norm) (h_cont w₂ (h_slit w₂ hw₂_norm))
    (h_ne w₂ (h_slit w₂ hw₂_norm)) hη0 hη1
  let m : ℕ := max 1 (max N₁ N₂)
  let P₁ : ℂ[X] := complexBinomialPartialSum a w₁ m
  let P₂ : ℂ[X] := complexBinomialPartialSum a w₂ m
  have hP_conj : (P₁ * P₂).map (starRingEnd ℂ) = P₁ * P₂ := by
    have hw₁_star : star w₁ = w₂ := by
      change star (-(r : ℂ) * u) = -(r : ℂ) * v
      rw [star_mul, star_neg, hu_star, Complex.star_def, Complex.conj_ofReal]; ring
    have hw₂_star : star w₂ = w₁ := by rw [← hw₁_star, star_star]
    dsimp [P₁, P₂]; rw [Polynomial.map_mul, map_conj_complexBinomialPartialSum,
      map_conj_complexBinomialPartialSum, hw₁_star, hw₂_star, mul_comm]
  obtain ⟨q, hq_aeval⟩ := exists_real_poly_of_map_conj_eq_self hP_conj
  have hq0 : q.eval 0 = 1 := Complex.ofReal_injective <| by
    rw [← aeval_real_cast, Complex.ofReal_zero, hq_aeval 0, eval_mul,
      eval_zero_complexBinomialPartialSum a w₁ (le_max_left 1 _),
      eval_zero_complexBinomialPartialSum a w₂ (le_max_left 1 _), mul_one, Complex.ofReal_one]
  have hm₁ := hN₁ m (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm₂ := hN₂ m (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨q, hq0, fun z hz ↦ ?_, fun θ _ ↦ ?_⟩
  · have hzK : z ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    rw [hq_aeval z, eval_mul]; exact mul_ne_zero (hm₁ z hzK).1 (hm₂ z hzK).1
  · set z := Complex.exp (Complex.I * θ)
    have hzK : z ∈ K := by
      simp [K, z, Metric.mem_closedBall, dist_zero_right, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I]
    obtain ⟨_, h1_lo, h1_hi⟩ := hm₁ z hzK; obtain ⟨_, h2_lo, h2_hi⟩ := hm₂ z hzK
    have hg_prod : ‖g₁ z‖ * ‖g₂ z‖ = ‖quadraticCircleFactor b r z‖ ^ a := by
      have hn : ∀ (w : ℂ) (hs : 1 + w * z ∈ Complex.slitPlane),
          ‖(1 + w * z) ^ (a : ℂ)‖ = ‖1 + w * z‖ ^ a := fun w hs ↦ by
        rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero hs),
          Complex.ofReal_re, Complex.ofReal_im]; simp [mul_zero, Real.exp_zero, div_one]
      rw [hn w₁ (h_slit w₁ hw₁_norm z hzK), hn w₂ (h_slit w₂ hw₂_norm z hzK),
        ← mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul, quadraticCircleFactor_eq_mul hb]
      congr 2; dsimp [w₁, w₂, u, v]; ring
    have hnorm_q : ‖aeval z q‖ = ‖P₁.eval z‖ * ‖P₂.eval z‖ := by
      rw [hq_aeval z, eval_mul, norm_mul]
    change (1 - δ) * ‖quadraticCircleFactor b r z‖ ^ a ≤ ‖aeval z q‖ ∧
      ‖aeval z q‖ ≤ (1 + δ) * ‖quadraticCircleFactor b r z‖ ^ a
    rw [hnorm_q, ← hg_prod]
    constructor
    · calc (1 - δ) * (‖g₁ z‖ * ‖g₂ z‖) ≤ (1 - η) ^ 2 * (‖g₁ z‖ * ‖g₂ z‖) :=
            mul_le_mul_of_nonneg_right (by dsimp [η]; nlinarith [hδ.1]) (by positivity)
        _ = ((1 - η) * ‖g₁ z‖) * ((1 - η) * ‖g₂ z‖) := by ring
        _ ≤ ‖P₁.eval z‖ * ‖P₂.eval z‖ :=
            mul_le_mul h1_lo h2_lo (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)
    · calc ‖P₁.eval z‖ * ‖P₂.eval z‖ ≤ ((1 + η) * ‖g₁ z‖) * ((1 + η) * ‖g₂ z‖) :=
            mul_le_mul h1_hi h2_hi (norm_nonneg _) (by positivity)
        _ = (1 + η) ^ 2 * (‖g₁ z‖ * ‖g₂ z‖) := by ring
        _ ≤ (1 + δ) * (‖g₁ z‖ * ‖g₂ z‖) :=
            mul_le_mul_of_nonneg_right (by dsimp [η]; nlinarith [hδ.1, hδ.2]) (by positivity)

/-! ### Section 3: Bernstein's Asymptotic Theorem for Continuous and Singular Weights -/

private lemma rootFree_prod_of_forall {q₀ : ℝ[X]} {m : ℕ} {q : Fin m → ℝ[X]}
    (hq₀_pos : 0 < q₀.eval 0) (hq₀_root : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z q₀ ≠ 0)
    (hq_zero : ∀ k, (q k).eval 0 = 1) (hq_root : ∀ k, ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z (q k) ≠ 0) :
    (q₀ * ∏ k : Fin m, q k).eval 0 = q₀.eval 0 ∧ 0 < (q₀ * ∏ k : Fin m, q k).eval 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z (q₀ * ∏ k : Fin m, q k) ≠ 0 := by
  have heval : (q₀ * ∏ k : Fin m, q k).eval 0 = q₀.eval 0 := by
    rw [eval_mul, eval_prod, Finset.prod_eq_one fun k _ ↦ hq_zero k, mul_one]
  refine ⟨heval, heval ▸ hq₀_pos, fun z hz ↦ ?_⟩
  rw [map_mul, map_prod]
  exact mul_ne_zero (hq₀_root z hz) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hq_root k z hz)

private lemma exists_r_delta_near (m : ℕ) (α σ L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |(1 + σ * δ) ^ (m + 2) * (r ^ α * L) - L| < ε := by
  have ht : ContinuousAt (fun r : ℝ ↦ r ^ α * L) 1 :=
    (continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).mul continuousAt_const
  have hr_tend : Filter.Tendsto (fun r : ℝ ↦ r ^ α * L) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
    simpa only [one_rpow, one_mul] using (ht.continuousWithinAt (s := Set.Iio 1)).tendsto
  obtain ⟨r, hr_bd, hr⟩ := ((Metric.tendsto_nhds.mp hr_tend (ε / 2) (half_pos hε)).and
    (Ioo_mem_nhdsLT one_pos)).exists
  rw [Real.dist_eq] at hr_bd
  have hδ_cont : ContinuousAt (fun t : ℝ ↦ (1 + σ * t) ^ (m + 2) * (r ^ α * L)) 0 := by fun_prop
  obtain ⟨δ, hδ_bd, hδ⟩ := ((Metric.tendsto_nhds.mp hδ_cont.continuousWithinAt.tendsto (ε / 2)
    (half_pos hε)).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [Real.dist_eq, mul_zero, add_zero, one_pow, one_mul] at hδ_bd
  refine ⟨r, hr, δ, hδ, ?_⟩
  have htri := abs_add_le ((1 + σ * δ) ^ (m + 2) * (r ^ α * L) - r ^ α * L) (r ^ α * L - L)
  rw [sub_add_sub_cancel] at htri; linarith

/-- **Upper bound in Bernstein's asymptotic theorem for continuous and singular weights**:
for `W` continuous and strictly positive on `[-1, 1]`, `b k ∈ [-1, 1]`, `s k ≥ 0`, and `ε > 0`,
for all sufficiently large `n` there exists a monic degree-`n` polynomial `P` whose weighted sup
norm on `[-1, 1]` scaled by `2 ^ n` is bounded above by the Bernstein limit plus `ε`. -/
theorem exists_monic_two_pow_mul_sSup_continuous_mul_prod_le {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {m : ℕ} {b : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1)
    {s : Fin m → ℝ} (hs : ∀ k, 0 ≤ s k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ P : ℝ[X], P.Monic ∧ P.natDegree = n ∧
      (2 : ℝ) ^ n * sSup ((fun x : ℝ ↦ |W x * ∏ k : Fin m, |x - b k| ^ s k| * |P.eval x|) ''
          Set.Icc (-1 : ℝ) 1) ≤
        2 * Real.exp ((1 / Real.pi) *
            ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
          (2 : ℝ) ^ (-∑ k : Fin m, s k) + ε := by
  let I_W : ℝ := (1 / π) * ∫ x in (-1 : ℝ)..1, Real.log (W x) / √(1 - x ^ 2)
  let S : ℝ := ∑ k : Fin m, s k
  let L : ℝ := 2 * Real.exp I_W * (2 : ℝ) ^ (-S)
  obtain ⟨r, hr, δ, hδ_mem, h_near⟩ := exists_r_delta_near m (-S) 1 L hε
  have hr0 : 0 < r := hr.1; have hδ0 : 0 < δ := hδ_mem.1; have hδ1 : δ ≤ 1 / 2 := hδ_mem.2.le
  obtain ⟨q₀, hq₀_pos, hq₀_root, _, hq₀_inv_hi, hq₀_pt⟩ :=
    exists_bernsteinSzego_approx_of_continuousOn_pos hW_cont hW_pos hδ0 hδ1
  choose qk hqk0 hqk_root hqk_bd using fun k : Fin m ↦
    exists_rootFree_approx_quadratic_rpow (hb k) (-s k) hr ⟨hδ0, hδ1⟩
  let q : ℝ[X] := q₀ * ∏ k : Fin m, qk k
  obtain ⟨hq0_eq, hq0_pos, hq_root⟩ := rootFree_prod_of_forall hq₀_pos hq₀_root hqk0 hqk_root
  obtain ⟨φ, _, hφ0, _, hq_arg⟩ := exists_continuousOn_arg_of_aeval_ne_zero hq0_pos hq_root
  refine ⟨q.natDegree + 1, fun n hn ↦ ?_⟩
  obtain ⟨hPm, hPn⟩ := bernsteinSzegoPoly_monic_and_natDegree hq0_pos.ne' hn
  let P : ℝ[X] := bernsteinSzegoPoly q n
  let wTotal : ℝ → ℝ := fun x ↦ W x * ∏ k : Fin m, |x - b k| ^ s k
  refine ⟨P, hPm, hPn, ?_⟩; change (2 : ℝ) ^ n * intervalSup wTotal P ≤ L + ε
  have h_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |wTotal x * P.eval x| ≤
      (1 + δ) ^ (m + 1) * (2 * r) ^ (-S) * |bernsteinSzegoWeight q x * P.eval x| := fun x hx ↦ by
    set θ := arccos x
    have hθ : θ ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg x, arccos_le_pi x⟩
    have hw_nn : 0 ≤ wTotal x := mul_nonneg (hW_pos x hx).le
      (Finset.prod_nonneg fun k _ ↦ rpow_nonneg (abs_nonneg _) _)
    have hk_le : ∀ k : Fin m, |x - b k| ^ s k ≤
        (1 + δ) * (2 * r) ^ (-s k) * bernsteinSzegoWeight (qk k) x := fun k ↦ by
      have hv_ge : (1 + δ)⁻¹ *
          (‖quadraticCircleFactor (b k) r (Complex.exp (Complex.I * θ))‖ ^ (-s k))⁻¹ ≤
          bernsteinSzegoWeight (qk k) x := by
        nth_rw 1 [← cos_arccos hx.1 hx.2]; rw [bernsteinSzegoWeight_cos hθ, ← mul_inv]
        exact inv_anti₀ (norm_pos_iff.mpr (hqk_root k _
          (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]))) (hqk_bd k θ hθ).2
      rw [rpow_neg (norm_nonneg _), inv_inv] at hv_ge
      calc |x - b k| ^ s k ≤ (2 * r) ^ (-s k) * ((1 + δ) * bernsteinSzegoWeight (qk k) x) :=
            (abs_sub_rpow_le_quadratic_exp (hb k) hx hr0 (hs k)).trans
              (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity)).mp hv_ge)
                (by positivity))
        _ = (1 + δ) * (2 * r) ^ (-s k) * bernsteinSzegoWeight (qk k) x := by ring
    have hprod_le : (∏ k : Fin m, |x - b k| ^ s k) ≤
        (1 + δ) ^ m * (2 * r) ^ (-S) * ∏ k : Fin m, bernsteinSzegoWeight (qk k) x :=
      (Finset.prod_le_prod₀ (fun k _ ↦ rpow_nonneg (abs_nonneg _) _) fun k _ ↦ hk_le k).trans_eq <|
        by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, prod_rpow_of_pos _ (by positivity),
          Finset.sum_neg_distrib]
    have hw_bound : wTotal x ≤ (1 + δ) ^ (m + 1) * (2 * r) ^ (-S) * bernsteinSzegoWeight q x :=
      (mul_le_mul (hq₀_pt x hx).2 hprod_le
        (Finset.prod_nonneg fun k _ ↦ rpow_nonneg (abs_nonneg _) _)
        (by have := bernsteinSzegoWeight_nonneg q₀ x; positivity)).trans_eq <| by
        simp only [q, bernsteinSzegoWeight_mul, bernsteinSzegoWeight_prod, pow_succ]; ring
    rw [abs_mul, abs_of_nonneg hw_nn, abs_mul, abs_of_nonneg (bernsteinSzegoWeight_nonneg q x)]
    exact (mul_le_mul_of_nonneg_right hw_bound (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hsup_le := intervalSup_le_mul_of_forall
    (continuousOn_bernsteinSzegoWeight fun θ hθ ↦ (hq_arg θ hθ).1) (by positivity) h_pt
  have hP_sup : intervalSup (bernsteinSzegoWeight q) P = (q₀.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹ := by
    have h := sSup_bernsteinSzegoWeight_mul_bernsteinSzegoPoly hq0_pos hn hφ0 hq_arg
    rw [hq0_eq] at h; exact h
  rw [hP_sup] at hsup_le
  have h2n := two_pow_mul_inv_pred (A := 0) (by omega : 1 ≤ n)
  simp only [add_zero, pow_zero, inv_one, mul_one] at h2n
  refine (?_ : (2 : ℝ) ^ n * intervalSup wTotal P ≤ (1 + δ) ^ (m + 2) * (r ^ (-S) * L)).trans
    (by rw [one_mul] at h_near; linarith [(abs_lt.mp h_near).2])
  calc (2 : ℝ) ^ n * intervalSup wTotal P
      ≤ (2 : ℝ) ^ n * ((1 + δ) ^ (m + 1) * (2 * r) ^ (-S) *
          (q₀.eval 0 * (2 : ℝ) ^ (n - 1))⁻¹) := by gcongr
    _ = (1 + δ) ^ (m + 1) * r ^ (-S) * (2 : ℝ) ^ (-S) *
          ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n - 1))⁻¹) * (q₀.eval 0)⁻¹ := by
          rw [mul_rpow two_pos.le hr0.le, mul_inv]; ring
    _ = (1 + δ) ^ (m + 1) * r ^ (-S) * (2 : ℝ) ^ (-S) * 2 * (q₀.eval 0)⁻¹ := by rw [h2n]
    _ ≤ (1 + δ) ^ (m + 1) * r ^ (-S) * (2 : ℝ) ^ (-S) * 2 * ((1 + δ) * Real.exp I_W) :=
          mul_le_mul_of_nonneg_left hq₀_inv_hi (by positivity)
    _ = (1 + δ) ^ (m + 2) * (r ^ (-S) * L) := by dsimp [L]; rw [pow_succ]; ring

private lemma lower_pointwise_bound {W : ℝ → ℝ} (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) (hs : ∀ k, 0 ≤ s k)
    {r δ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h1δ_pos : 0 < 1 - δ) {q₀ : ℝ[X]}
    (hq₀_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 - δ) * bernsteinSzegoWeight q₀ x ≤ W x)
    {qk : Fin m → ℝ[X]}
    (hqk_lo : ∀ (k : Fin m), ∀ θ ∈ Set.Icc (0 : ℝ) π,
      (1 - δ) * ‖quadraticCircleFactor (b k) r (Complex.exp (Complex.I * θ))‖ ^
          ((Nat.ceil (s k) : ℝ) - s k) ≤ ‖aeval (Complex.exp (Complex.I * θ)) (qk k)‖)
    (P : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |bernsteinSzegoWeight (q₀ * ∏ k : Fin m, qk k) x *
        ((∏ k : Fin m, (X - C (b k)) ^ Nat.ceil (s k)) * P).eval x| ≤
      ((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-∑ k : Fin m, ((Nat.ceil (s k) : ℝ) - s k)) *
        |(W x * ∏ k : Fin m, |x - b k| ^ s k) * P.eval x| := by
  let γ : Fin m → ℝ := fun k ↦ (Nat.ceil (s k) : ℝ) - s k
  have hγ : ∀ k, 0 ≤ γ k := fun k ↦ sub_nonneg.mpr (Nat.le_ceil (s k))
  have hr0 : 0 < r := hr.1
  set θ := arccos x
  have hθ : θ ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg x, arccos_le_pi x⟩
  have hw_nn : 0 ≤ W x * ∏ k : Fin m, |x - b k| ^ s k := mul_nonneg (hW_pos x hx).le
    (Finset.prod_nonneg fun k _ ↦ rpow_nonneg (abs_nonneg _) _)
  have hM_abs : |(∏ k : Fin m, (X - C (b k)) ^ Nat.ceil (s k)).eval x| =
      (∏ k : Fin m, |x - b k| ^ γ k) * ∏ k : Fin m, |x - b k| ^ s k := by
    rw [eval_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [eval_pow, eval_sub, eval_X, eval_C, abs_pow, ← rpow_natCast,
      rpow_add_of_nonneg_exp (abs_nonneg _) (hγ k) (hs k)]; congr 1; dsimp [γ]; ring
  have hk_prod : ∀ k : Fin m,
      bernsteinSzegoWeight (qk k) x * |x - b k| ^ γ k ≤ (1 - δ)⁻¹ * (2 * r) ^ (-γ k) := fun k ↦ by
    have hq_pos : 0 < ‖quadraticCircleFactor (b k) r (Complex.exp (Complex.I * θ))‖ ^ γ k :=
      rpow_pos_of_pos (norm_pos_iff.mpr (quadraticCircleFactor_ne_zero (hb k) hr
        (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]))) _
    have hv_le : bernsteinSzegoWeight (qk k) x ≤
        (1 - δ)⁻¹ * (‖quadraticCircleFactor (b k) r (Complex.exp (Complex.I * θ))‖ ^ γ k)⁻¹ := by
      nth_rw 1 [← cos_arccos hx.1 hx.2]; rw [bernsteinSzegoWeight_cos hθ, ← mul_inv]
      exact inv_anti₀ (mul_pos h1δ_pos hq_pos) (hqk_lo k θ hθ)
    exact (mul_le_mul hv_le (abs_sub_rpow_le_quadratic_exp (hb k) hx hr0 (hγ k))
      (rpow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq
      (by dsimp [quadraticCircleFactor] at hq_pos ⊢; field_simp [hq_pos.ne']; rfl)
  have hp_le : (∏ k : Fin m, (bernsteinSzegoWeight (qk k) x * |x - b k| ^ γ k)) ≤
      ((1 - δ) ^ m)⁻¹ * (2 * r) ^ (-∑ k : Fin m, γ k) :=
    (Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (bernsteinSzegoWeight_nonneg _ _)
      (rpow_nonneg (abs_nonneg _) _)) fun k _ ↦ hk_prod k).trans_eq <| by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, prod_rpow_of_pos _ (by positivity), Finset.sum_neg_distrib]
  have h_all : bernsteinSzegoWeight (q₀ * ∏ k : Fin m, qk k) x * (∏ k : Fin m, |x - b k| ^ γ k) ≤
      ((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-∑ k : Fin m, γ k) * W x := by
    rw [bernsteinSzegoWeight_mul, bernsteinSzegoWeight_prod, mul_assoc, ← Finset.prod_mul_distrib]
    exact (mul_le_mul ((le_inv_mul_iff₀ h1δ_pos).mpr (hq₀_lo x hx)) hp_le
      (Finset.prod_nonneg fun k _ ↦ mul_nonneg (bernsteinSzegoWeight_nonneg _ _)
        (rpow_nonneg (abs_nonneg _) _)) (by have := hW_pos x hx; positivity)).trans_eq
      (by rw [pow_succ, mul_inv]; ring)
  rw [abs_mul, abs_of_nonneg (bernsteinSzegoWeight_nonneg _ x), eval_mul, abs_mul, hM_abs,
    abs_mul, abs_of_nonneg hw_nn]
  calc bernsteinSzegoWeight (q₀ * ∏ k : Fin m, qk k) x *
        (((∏ k : Fin m, |x - b k| ^ γ k) * ∏ k : Fin m, |x - b k| ^ s k) * |P.eval x|)
      = (bernsteinSzegoWeight (q₀ * ∏ k : Fin m, qk k) x * ∏ k : Fin m, |x - b k| ^ γ k) *
          ((∏ k : Fin m, |x - b k| ^ s k) * |P.eval x|) := by ring
    _ ≤ (((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-∑ k : Fin m, γ k) * W x) *
          ((∏ k : Fin m, |x - b k| ^ s k) * |P.eval x|) :=
        mul_le_mul_of_nonneg_right h_all
          (mul_nonneg (Finset.prod_nonneg fun k _ ↦ rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
    _ = ((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-∑ k : Fin m, γ k) *
          ((W x * ∏ k : Fin m, |x - b k| ^ s k) * |P.eval x|) := by ring

/-- **Lower bound in Bernstein's asymptotic theorem for continuous and singular weights**:
for `W` continuous and strictly positive on `[-1, 1]`, `b k ∈ [-1, 1]`, `s k ≥ 0`, and `ε > 0`,
for all sufficiently large `n` and every monic degree-`n` polynomial `P`, the scaled weighted sup
norm on `[-1, 1]` is bounded below by the Bernstein limit minus `ε`. -/
theorem le_two_pow_mul_sSup_continuous_mul_prod {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {m : ℕ} {b : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1)
    {s : Fin m → ℝ} (hs : ∀ k, 0 ≤ s k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P : ℝ[X], P.Monic → P.natDegree = n →
      2 * Real.exp ((1 / Real.pi) *
          ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
        (2 : ℝ) ^ (-∑ k : Fin m, s k) - ε ≤
        (2 : ℝ) ^ n * sSup ((fun x : ℝ ↦ |W x * ∏ k : Fin m, |x - b k| ^ s k| * |P.eval x|) ''
          Set.Icc (-1 : ℝ) 1) := by
  let I_W : ℝ := (1 / π) * ∫ x in (-1 : ℝ)..1, Real.log (W x) / √(1 - x ^ 2)
  let S : ℝ := ∑ k : Fin m, s k; let L : ℝ := 2 * Real.exp I_W * (2 : ℝ) ^ (-S)
  let a : Fin m → ℕ := fun k ↦ Nat.ceil (s k); let γ : Fin m → ℝ := fun k ↦ (a k : ℝ) - s k
  let A : ℕ := ∑ k : Fin m, a k; let Γ : ℝ := ∑ k : Fin m, γ k
  obtain ⟨r, hr, δ, hδ_mem, h_near⟩ := exists_r_delta_near m Γ (-1) L hε
  have hr0 : 0 < r := hr.1; have hδ0 : 0 < δ := hδ_mem.1; have hδ1 : δ ≤ 1 / 2 := hδ_mem.2.le
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ_mem.2]
  obtain ⟨q₀, hq₀_pos, hq₀_root, hq₀_inv_lo, _, hq₀_pt⟩ :=
    exists_bernsteinSzego_approx_of_continuousOn_pos hW_cont hW_pos hδ0 hδ1
  choose qk hqk0 hqk_root hqk_bd using fun k : Fin m ↦
    exists_rootFree_approx_quadratic_rpow (hb k) (γ k) hr ⟨hδ0, hδ1⟩
  let q : ℝ[X] := q₀ * ∏ k : Fin m, qk k
  obtain ⟨hq0_eq, hq0_pos, hq_root⟩ := rootFree_prod_of_forall hq₀_pos hq₀_root hqk0 hqk_root
  obtain ⟨φ, hφ_cont, hφ0, hφpi, hq_arg⟩ :=
    exists_continuousOn_arg_of_aeval_ne_zero hq0_pos hq_root
  let wTotal : ℝ → ℝ := fun x ↦ W x * ∏ k : Fin m, |x - b k| ^ s k
  have hwTotal_cont : ContinuousOn wTotal (Set.Icc (-1 : ℝ) 1) := by
    have hp_cont : Continuous (fun x : ℝ ↦ ∏ k : Fin m, |x - b k| ^ s k) := by
      rw [← Finset.prod_fn]
      exact Finset.prod_induction (s := Finset.univ) (fun k (x : ℝ) ↦ |x - b k| ^ s k) Continuous
        (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun k _ ↦
          ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (hs k)
    exact hW_cont.mul hp_cont.continuousOn
  refine ⟨q.natDegree + 1, fun n hn P hP_monic hP_deg ↦ ?_⟩
  change L - ε ≤ (2 : ℝ) ^ n * intervalSup wTotal P
  let M_poly : ℝ[X] := ∏ k : Fin m, (X - C (b k)) ^ a k
  have hM_monic : M_poly.Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C (b k)).pow (a k)
  have hM_deg : M_poly.natDegree = A := by
    dsimp [M_poly, A]; rw [natDegree_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C (b k)).pow (a k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(monic_X_sub_C (b k)).natDegree_pow, natDegree_X_sub_C, mul_one]
  let Ndeg : ℕ := n + A
  let R : ℝ[X] := M_poly * P
  have hR_deg : R.natDegree = Ndeg := by
    rw [show R = M_poly * P from rfl, hM_monic.natDegree_mul' hP_monic.ne_zero, hM_deg, hP_deg]
    omega
  have h_bs_lower : (q₀.eval 0 * (2 : ℝ) ^ (Ndeg - 1))⁻¹ ≤
      intervalSup (bernsteinSzegoWeight q) R := by
    have h := le_sSup_bernsteinSzegoWeight_mul hq0_pos (by omega : q.natDegree < Ndeg)
      hφ_cont hφ0 hφpi hq_arg (hM_monic.mul hP_monic) hR_deg
    rw [hq0_eq] at h; exact h
  have hsup_R := intervalSup_le_mul_of_forall hwTotal_cont
    (by positivity : 0 ≤ ((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-Γ)) fun x hx ↦
      lower_pointwise_bound hW_pos hb hs hr h1δ_pos (fun y hy ↦ (hq₀_pt y hy).1)
        (fun k θ hθ ↦ (hqk_bd k θ hθ).1) P hx
  have h_sup_P : (1 - δ) ^ (m + 1) * (2 * r) ^ Γ *
      (q₀.eval 0 * (2 : ℝ) ^ (Ndeg - 1))⁻¹ ≤ intervalSup wTotal P := by
    have h2 := mul_le_mul_of_nonneg_left (h_bs_lower.trans hsup_R)
      (by positivity : 0 ≤ (1 - δ) ^ (m + 1) * (2 * r) ^ Γ)
    have hrp : (2 * r) ^ Γ * (2 * r) ^ (-Γ) = 1 := by
      rw [← rpow_add (by positivity), add_neg_cancel, rpow_zero]
    have h_cancel : (1 - δ) ^ (m + 1) * (2 * r) ^ Γ *
        (((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-Γ)) = 1 := by
      calc (1 - δ) ^ (m + 1) * (2 * r) ^ Γ * (((1 - δ) ^ (m + 1))⁻¹ * (2 * r) ^ (-Γ))
          = ((1 - δ) ^ (m + 1) * ((1 - δ) ^ (m + 1))⁻¹) * ((2 * r) ^ Γ * (2 * r) ^ (-Γ)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ h1δ_pos.ne'), hrp, one_mul]
    rwa [← mul_assoc ((1 - δ) ^ (m + 1) * (2 * r) ^ Γ), h_cancel, one_mul] at h2
  have h2_exp_eq : (2 : ℝ) ^ Γ * ((2 : ℝ) ^ A)⁻¹ = (2 : ℝ) ^ (-S) := by
    rw [← rpow_natCast, ← rpow_neg two_pos.le, ← rpow_add two_pos]
    congr 1; dsimp [Γ, A, S, γ]; rw [Finset.sum_sub_distrib, Nat.cast_sum]; ring
  have hmul_2n := mul_le_mul_of_nonneg_left h_sup_P (by positivity : 0 ≤ (2 : ℝ) ^ n)
  have hrhs_eq : (2 : ℝ) ^ n * ((1 - δ) ^ (m + 1) * (2 * r) ^ Γ *
      (q₀.eval 0 * (2 : ℝ) ^ (Ndeg - 1))⁻¹) =
      (1 - δ) ^ (m + 1) * r ^ Γ * (2 : ℝ) ^ (-S) * 2 * (q₀.eval 0)⁻¹ := by
    calc (2 : ℝ) ^ n * ((1 - δ) ^ (m + 1) * (2 * r) ^ Γ * (q₀.eval 0 * (2 : ℝ) ^ (Ndeg - 1))⁻¹)
        = (1 - δ) ^ (m + 1) * r ^ Γ * (2 : ℝ) ^ Γ *
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ (Ndeg - 1))⁻¹) * (q₀.eval 0)⁻¹ := by
          rw [mul_rpow two_pos.le hr0.le, mul_inv]; ring
      _ = (1 - δ) ^ (m + 1) * r ^ Γ * ((2 : ℝ) ^ Γ * ((2 : ℝ) ^ A)⁻¹) * 2 * (q₀.eval 0)⁻¹ := by
          rw [two_pow_mul_inv_pred (A := A) (by omega : 1 ≤ n)]; ring
      _ = (1 - δ) ^ (m + 1) * r ^ Γ * (2 : ℝ) ^ (-S) * 2 * (q₀.eval 0)⁻¹ := by rw [h2_exp_eq]
  rw [hrhs_eq] at hmul_2n
  have hδ_lo : L - ε ≤ (1 - δ) ^ (m + 2) * (r ^ Γ * L) := by
    rw [show (1 : ℝ) + -1 * δ = 1 - δ by ring] at h_near; linarith [(abs_lt.mp h_near).1]
  refine hδ_lo.trans (?_ : (1 - δ) ^ (m + 2) * (r ^ Γ * L) ≤ _)
  calc (1 - δ) ^ (m + 2) * (r ^ Γ * L)
      = (1 - δ) ^ (m + 1) * r ^ Γ * (2 : ℝ) ^ (-S) * 2 * ((1 - δ) * Real.exp I_W) := by
        dsimp [L]; rw [pow_succ]; ring
    _ ≤ (1 - δ) ^ (m + 1) * r ^ Γ * (2 : ℝ) ^ (-S) * 2 * (q₀.eval 0)⁻¹ :=
        mul_le_mul_of_nonneg_left hq₀_inv_lo (by positivity)
    _ ≤ (2 : ℝ) ^ n * intervalSup wTotal P := hmul_2n

/-- **Bernstein's asymptotic theorem for positive continuous and singular weights**:
for any strictly positive continuous weight `W` on `[-1, 1]`, nodes `b k ∈ [-1, 1]`, and exponents
`s k ≥ 0`, the scaled degree-`n` weighted Chebyshev infimum `2 ^ n * E_n(W * ∏_k |· - b_k| ^ s_k)`
converges to `2 * exp ((1 / π) * ∫ x in (-1)..1, log (W x) / √(1 - x ^ 2)) * 2 ^ (-∑_k s_k)`. -/
theorem tendsto_two_pow_mul_sInf_continuous_mul_prod {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {m : ℕ} {b : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1)
    {s : Fin m → ℝ} (hs : ∀ k, 0 ≤ s k) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |W x * ∏ k : Fin m, |x - b k| ^ s k| * |P.eval x|) ''
          Set.Icc (-1 : ℝ) 1)) '' { P : ℝ[X] | P.Monic ∧ P.natDegree = n }))
      Filter.atTop (nhds (2 * Real.exp ((1 / Real.pi) *
          ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
        (2 : ℝ) ^ (-∑ k : Fin m, s k))) := by
  let wTotal : ℝ → ℝ := fun x ↦ W x * ∏ k : Fin m, |x - b k| ^ s k
  let L : ℝ := 2 * Real.exp ((1 / Real.pi) *
      ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) * (2 : ℝ) ^ (-∑ k : Fin m, s k)
  change Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * intervalChebyshevInf wTotal n)
    Filter.atTop (nhds L)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    exists_monic_two_pow_mul_sSup_continuous_mul_prod_le hW_cont hW_pos hb hs (half_pos hε)
  obtain ⟨N₂, hN₂⟩ :=
    le_two_pow_mul_sSup_continuous_mul_prod hW_cont hW_pos hb hs (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨P, hPm, hPn, hP_bd⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  have h_up : (2 : ℝ) ^ n * intervalChebyshevInf wTotal n ≤ L + ε / 2 :=
    (mul_le_mul_of_nonneg_left (intervalChebyshevInf_le _ hPm hPn) (by positivity)).trans hP_bd
  have h_lo : L - ε / 2 ≤ (2 : ℝ) ^ n * intervalChebyshevInf wTotal n := by
    have hinf := le_intervalChebyshevInf wTotal n
      (M := ((2 : ℝ) ^ n)⁻¹ * (L - ε / 2)) fun Q hQm hQn ↦ by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hN₂ n (le_trans (le_max_right _ _) hn) Q hQm hQn
    rwa [inv_mul_le_iff₀ (by positivity)] at hinf
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Bernstein's asymptotic theorem for positive continuous weights**:
for any strictly positive continuous weight `W` on `[-1, 1]`, the scaled degree-`n` weighted
Chebyshev infimum converges to `2 * exp ((1 / π) * ∫ x in (-1)..1, log (W x) / √(1 - x ^ 2))`. -/
theorem tendsto_two_pow_mul_sInf_of_continuousOn_pos {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |W x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
        { P : ℝ[X] | P.Monic ∧ P.natDegree = n }))
      Filter.atTop (nhds (2 * Real.exp ((1 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)))) := by
  have h := tendsto_two_pow_mul_sInf_continuous_mul_prod hW_cont hW_pos
    (m := 0) (b := Fin.elim0) (s := Fin.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
  simpa using h

end Polynomial

end
