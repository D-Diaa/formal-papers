/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.Approximation.BernsteinAsymptotic.BernsteinSzego
import PaperLib.Analysis.Approximation.BernsteinAsymptotic.SzegoLog
import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic
import Mathlib.Analysis.Analytic.Binomial

/-!
# Bernstein's Asymptotic Theorem for Jacobi Weights

Establishes Bernstein's asymptotic theorem for uniform monic polynomial approximation on `[-1, 1]`
weighted by `Polynomial.jacobiWeight ρα ρβ` with `ρα, ρβ ≥ 0`, proved unconditionally under
standard Lean axioms. Using truncated real binomial series
`PaperLib.Polynomial.binomialPartialSum` to approximate `(1 ∓ r * z) ^ a` uniformly on the closed
unit disk and applying the exact Bernstein–Szegő theorem together with Szegő's logarithmic
geometric-mean evaluation, we derive explicit asymptotic upper and lower bounds for
`2 ^ n * ‖w_{ρα, ρβ} * P‖_{∞, [-1, 1]}` and deduce
`lim_{n → ∞} 2 ^ n * E_n(w_{ρα, ρβ}) = 2 ^ (1 - ρα - ρβ)`, matching the Szegő geometric-mean form
`2 * exp ((1 / π) * ∫ x in (-1)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2))`.

## Main definitions

* `PaperLib.Polynomial.binomialPartialSum`: degree-`< n` partial sum of the real binomial series
  for `(1 + c * X) ^ a`.

## Main results

* `PaperLib.Polynomial.binomialPartialSum_def`, `PaperLib.Polynomial.binomialPartialSum_zero`,
  `PaperLib.Polynomial.binomialPartialSum_one`, `PaperLib.Polynomial.binomialPartialSum_succ`,
  `PaperLib.Polynomial.binomialPartialSum_coeff`,
  `PaperLib.Polynomial.degree_binomialPartialSum_lt`,
  `PaperLib.Polynomial.binomialPartialSum_eval`, `PaperLib.Polynomial.binomialPartialSum_eval_zero`:
  algebraic recurrence, coefficient/degree, and evaluation identities for
  `PaperLib.Polynomial.binomialPartialSum`.
* `PaperLib.Polynomial.exists_monic_two_pow_mul_sSup_jacobiWeight_le`,
  `PaperLib.Polynomial.le_two_pow_mul_sSup_jacobiWeight`:
  explicit asymptotic upper and lower bounds for monic polynomial approximation against
  `Polynomial.jacobiWeight ρα ρβ`.
* `PaperLib.Polynomial.tendsto_two_pow_mul_sInf_jacobiWeight`,
  `PaperLib.Polynomial.tendsto_two_pow_mul_sInf_jacobiWeight_eq_exp`:
  Bernstein's asymptotic theorem for Jacobi weights and its Szegő geometric-mean form.

## References

* S. N. Bernstein, *Sur les polynômes orthogonaux relatifs à un segment fini (Seconde partie)*,
  J. Math. Pures Appl. (9) **10** (1931), 219–286.
* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium
  Publications **23**, Providence, RI, 1975, Sections 2.6 and 12.1–12.7, ISBN 978-0-8218-1023-1.

## Tags

jacobi weight, bernstein asymptotic theorem, chebyshev polynomial, binomial series, szego
-/

public section

noncomputable section

namespace PaperLib.Polynomial

open Real
open _root_.Polynomial
open scoped Real _root_.Polynomial

section BinomialPartialSum

/-- Partial sum of degree `< n` of the real binomial series for `(1 + c * X) ^ a`. -/
@[expose]
def binomialPartialSum (a c : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, C (Ring.choose a k * c ^ k) * X ^ k

/-- Definitional unfolding of `PaperLib.Polynomial.binomialPartialSum`. -/
theorem binomialPartialSum_def (a c : ℝ) (n : ℕ) :
    binomialPartialSum a c n = ∑ k ∈ Finset.range n, C (Ring.choose a k * c ^ k) * X ^ k :=
  rfl

/-- For `n = 0`, `binomialPartialSum a c 0 = 0`. -/
@[simp, grind =]
theorem binomialPartialSum_zero (a c : ℝ) : binomialPartialSum a c 0 = 0 := by
  simp [binomialPartialSum_def]

/-- Step recurrence for `PaperLib.Polynomial.binomialPartialSum`. -/
theorem binomialPartialSum_succ (a c : ℝ) (n : ℕ) :
    binomialPartialSum a c (n + 1) =
      binomialPartialSum a c n + C (Ring.choose a n * c ^ n) * X ^ n := by
  simp [binomialPartialSum_def, Finset.sum_range_succ]

/-- For `n = 1`, `binomialPartialSum a c 1 = 1`. -/
@[simp]
theorem binomialPartialSum_one (a c : ℝ) : binomialPartialSum a c 1 = 1 := by
  simp [binomialPartialSum_succ]

/-- Coefficient formula for `PaperLib.Polynomial.binomialPartialSum`. -/
theorem binomialPartialSum_coeff (a c : ℝ) (n k : ℕ) :
    (binomialPartialSum a c n).coeff k = if k < n then Ring.choose a k * c ^ k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binomialPartialSum_succ, coeff_add, ih, coeff_C_mul_X_pow]
    by_cases hkn : k = n
    · subst hkn
      simp
    · simp only [hkn, ↓reduceIte, add_zero, Nat.lt_succ_iff, le_iff_lt_or_eq, or_false]

/-- Degree bound `(binomialPartialSum a c n).degree < n`. -/
theorem degree_binomialPartialSum_lt (a c : ℝ) (n : ℕ) :
    (binomialPartialSum a c n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binomialPartialSum_succ]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact ih.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

/-- Evaluation formula for `PaperLib.Polynomial.binomialPartialSum`. -/
theorem binomialPartialSum_eval (a c : ℝ) (n : ℕ) (x : ℝ) :
    (binomialPartialSum a c n).eval x = ∑ k ∈ Finset.range n, Ring.choose a k * c ^ k * x ^ k := by
  rw [binomialPartialSum_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- At `x = 0`, `binomialPartialSum a c m` evaluates to `1` for every `m ≥ 1`. -/
theorem binomialPartialSum_eval_zero (a c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (binomialPartialSum a c m).eval 0 = 1 := by
  rw [binomialPartialSum_eval, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · intro h0
    simp only [Finset.mem_range] at h0
    omega

end BinomialPartialSum

section Helpers

private lemma weightedSupNorm_Icc_le_mul {w₁ w₂ : ℝ → ℝ}
    (hw₂ : ContinuousOn w₂ (Set.Icc (-1 : ℝ) 1)) (P : ℝ[X]) {C : ℝ} (hC : 0 ≤ C)
    (h_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w₁ x| ≤ C * |w₂ x|) :
    weightedSupNorm w₁ (Set.Icc (-1 : ℝ) 1) P ≤
      C * weightedSupNorm w₂ (Set.Icc (-1 : ℝ) 1) P := by
  have hbdd : BddAbove ((fun x ↦ |(C * w₂ x) * P.eval x|) '' Set.Icc (-1 : ℝ) 1) :=
    _root_.Polynomial.bddAbove_weightedSupNorm isCompact_Icc (continuousOn_const.mul hw₂) P
  have h_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |w₁ x| ≤ |C * w₂ x| := fun x hx ↦ by
    simpa only [abs_mul, abs_of_nonneg hC] using h_pt x hx
  calc weightedSupNorm w₁ (Set.Icc (-1 : ℝ) 1) P
      ≤ weightedSupNorm (fun x ↦ C * w₂ x) (Set.Icc (-1 : ℝ) 1) P :=
        weightedSupNorm_mono_weight h_abs P hbdd
    _ = C * weightedSupNorm w₂ (Set.Icc (-1 : ℝ) 1) P := by
        rw [weightedSupNorm_const_mul, abs_of_nonneg hC]

private lemma tendsto_rpow_nhdsWithin_one_lt (p : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ r ^ p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have ht : Filter.Tendsto (fun r : ℝ ↦ r ^ p) (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 : ℝ) ^ p)) :=
    (continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).continuousWithinAt
  simpa only [one_rpow] using ht

private lemma norm_one_add_mul_exp_sq (s r θ : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖1 + (s : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - r) ^ 2 + 2 * r * (1 + s * cos θ) := by
  have hre : (1 + (s : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)).re = 1 + s * r * cos θ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (1 + (s : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)).im = s * r * sin θ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_im, Complex.add_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq := sin_sq_add_cos_sq θ
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  calc (1 + s * r * cos θ) * (1 + s * r * cos θ) + s * r * sin θ * (s * r * sin θ)
      = 1 + 2 * s * r * cos θ + s ^ 2 * r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = 1 + 2 * s * r * cos θ + 1 * r ^ 2 * 1 := by rw [hs2, hsq]
    _ = (1 - r) ^ 2 + 2 * r * (1 + s * cos θ) := by ring

private lemma rpow_one_add_mul_cos_le {x r p s : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr0 : 0 < r) (hp : 0 ≤ p) :
    (1 + s * x) ^ p ≤
      (2 * r) ^ (-p) *
        ‖1 + (s : ℂ) * (r : ℂ) * Complex.exp (Complex.I * arccos x)‖ ^ (2 * p) := by
  have hx_nonneg : 0 ≤ 1 + s * x := by rcases hs with rfl | rfl <;> linarith [hx.1, hx.2]
  have hsq_le : 1 + s * x ≤
      (2 * r)⁻¹ * ‖1 + (s : ℂ) * (r : ℂ) * Complex.exp (Complex.I * arccos x)‖ ^ 2 := by
    nth_rw 1 [← cos_arccos hx.1 hx.2]
    rw [le_inv_mul_iff₀ (by positivity), norm_one_add_mul_exp_sq s r (arccos x) hs]
    linarith [sq_nonneg (1 - r)]
  have hp_le := rpow_le_rpow hx_nonneg hsq_le hp
  rwa [mul_rpow (by positivity) (sq_nonneg _), inv_rpow (by positivity),
    ← rpow_neg (by positivity), ← rpow_natCast, ← rpow_mul (norm_nonneg _),
    Nat.cast_ofNat] at hp_le

private lemma rpow_sub_cos_le {x r p : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr0 : 0 < r)
    (hp : 0 ≤ p) :
    (1 - x) ^ p ≤
      (2 * r) ^ (-p) * ‖1 - (r : ℂ) * Complex.exp (Complex.I * arccos x)‖ ^ (2 * p) := by
  simpa [sub_eq_add_neg, neg_mul] using rpow_one_add_mul_cos_le (Or.inr rfl) hx hr0 hp

private lemma rpow_add_cos_le {x r p : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr0 : 0 < r)
    (hp : 0 ≤ p) :
    (1 + x) ^ p ≤
      (2 * r) ^ (-p) * ‖1 + (r : ℂ) * Complex.exp (Complex.I * arccos x)‖ ^ (2 * p) := by
  simpa using rpow_one_add_mul_cos_le (Or.inl rfl) hx hr0 hp

private lemma slitPlane_one_add_mul {c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    1 + (c : ℂ) * z ∈ Complex.slitPlane := by
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hlt : ‖(c : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg c, norm_nonneg z]
  exact Complex.mem_slitPlane_of_norm_lt_one hlt

private lemma continuousOn_one_add_mul_cpow {a c : ℝ} (hc : |c| < 1) :
    ContinuousOn (fun z : ℂ ↦ (1 + (c : ℂ) * z) ^ (a : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
  fun _ hz ↦ ContinuousWithinAt.cpow
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt)
    continuousWithinAt_const (slitPlane_one_add_mul hc hz)

private lemma one_add_mul_cpow_ne_zero {a c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 + (c : ℂ) * z) ^ (a : ℂ) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (slitPlane_one_add_mul hc hz)))

private lemma tendstoUniformlyOn_binomialPartialSum (a c : ℝ) (hc : |c| < 1) :
    TendstoUniformlyOn (fun n (z : ℂ) ↦ aeval z (binomialPartialSum a c n))
      (fun z : ℂ ↦ (1 + (c : ℂ) * z) ^ (a : ℂ)) Filter.atTop
      (Metric.closedBall (0 : ℂ) 1) := by
  let S : FormalMultilinearSeries ℂ ℂ ℂ := binomialSeries ℂ (a : ℂ)
  have hfp : HasFPowerSeriesOnBall (fun w : ℂ ↦ (1 + w) ^ (a : ℂ)) S 0 1 :=
    Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
  have hball_c : ((|c| : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) S.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖((|c| : ℝ) : ℂ)‖ₑ < 1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact ENNReal.ofReal_lt_one.mpr hc
    exact lt_of_lt_of_le hlt hfp.r_le
  have hs_coeff : ∀ k : ℕ, S.coeff k = Ring.choose (a : ℂ) k := fun k ↦ by
    simp [S, binomialSeries]
  have hs_norm : Summable (fun k : ℕ ↦ ‖Ring.choose (a : ℂ) k‖ * |c| ^ k) := by
    refine (S.summable_norm_apply hball_c).congr fun k ↦ ?_
    simp [hs_coeff, Complex.norm_real, Real.norm_eq_abs, abs_abs, norm_pow, mul_comm]
  have h_bound : ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(Ring.choose a k * c ^ k : ℂ) * z ^ k‖ ≤ ‖Ring.choose (a : ℂ) k‖ * |c| ^ k := by
    intro k z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_mul, Complex.ofReal_choose, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    calc ‖Ring.choose (a : ℂ) k‖ * |c| ^ k * ‖z‖ ^ k
        ≤ ‖Ring.choose (a : ℂ) k‖ * |c| ^ k * 1 ^ k := by gcongr
      _ = ‖Ring.choose (a : ℂ) k‖ * |c| ^ k := by simp
  have h_unif := tendstoUniformlyOn_tsum_nat hs_norm h_bound
  have h_eq_part : ∀ n (z : ℂ),
      (∑ k ∈ Finset.range n, (Ring.choose a k * c ^ k : ℂ) * z ^ k) =
        aeval z (binomialPartialSum a c n) := by
    intro n z
    rw [binomialPartialSum_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.coe_algebraMap, Complex.ofReal_choose]
  have h_eq_lim : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (∑' k : ℕ, (Ring.choose a k * c ^ k : ℂ) * z ^ k) = (1 + (c : ℂ) * z) ^ (a : ℂ) := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hcz : ‖(c : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |c| * ‖z‖ ≤ |c| * 1 := by gcongr
        _ < 1 := by simpa using hc
    have hcz_eball : (c : ℂ) * z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hcz
    have hhas := hfp.hasSum hcz_eball
    rw [zero_add] at hhas
    have hhas' : HasSum (fun k : ℕ ↦ (Ring.choose a k * c ^ k : ℂ) * z ^ k)
        ((1 + (c : ℂ) * z) ^ (a : ℂ)) := by
      refine hhas.congr_fun fun k ↦ ?_
      simp only [Complex.ofReal_choose, binomialSeries,
        FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_pow, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, S]
      ring
    exact hhas'.tsum_eq
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε
  filter_upwards [h_unif ε hε] with n hn z hz
  rw [← h_eq_lim z hz, ← h_eq_part n z]
  exact hn z hz

private lemma exists_mul_binomialPartialSum_approx (a₁ a₂ r ε : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) :
    ∃ q : ℝ[X], q.eval 0 = 1 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖aeval z q /
            ((1 + ((-r : ℝ) : ℂ) * z) ^ (a₁ : ℂ) * (1 + (r : ℂ) * z) ^ (a₂ : ℂ)) - 1‖ < ε := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hK_cpt : IsCompact K := isCompact_closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let g₁ : ℂ → ℂ := fun z ↦ (1 + ((-r : ℝ) : ℂ) * z) ^ (a₁ : ℂ)
  let g₂ : ℂ → ℂ := fun z ↦ (1 + (r : ℂ) * z) ^ (a₂ : ℂ)
  let g : ℂ → ℂ := fun z ↦ g₁ z * g₂ z
  have hr_neg : |-r| < 1 := by rw [abs_neg, abs_of_pos hr0]; exact hr1
  have hr_pos : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  have hg₁_cont : ContinuousOn g₁ K := continuousOn_one_add_mul_cpow hr_neg
  have hg₂_cont : ContinuousOn g₂ K := continuousOn_one_add_mul_cpow hr_pos
  have hg_ne : ∀ z ∈ K, g z ≠ 0 := fun _ hz ↦
    mul_ne_zero (one_add_mul_cpow_ne_zero hr_neg hz) (one_add_mul_cpow_ne_zero hr_pos hz)
  obtain ⟨z₁_max, _, hM₁⟩ := hK_cpt.exists_isMaxOn hK_ne hg₁_cont.norm
  obtain ⟨z₂_max, _, hM₂⟩ := hK_cpt.exists_isMaxOn hK_ne hg₂_cont.norm
  obtain ⟨z_min, hz_min, hc₀⟩ := hK_cpt.exists_isMinOn hK_ne (hg₁_cont.mul hg₂_cont).norm
  let M₁ : ℝ := ‖g₁ z₁_max‖ + 1
  let M₂ : ℝ := ‖g₂ z₂_max‖ + 1
  let c₀ : ℝ := ‖g z_min‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hg_ne z_min hz_min)
  let δ : ℝ := min 1 (ε * c₀ / (2 * (M₁ + M₂)))
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_binomialPartialSum a₁ (-r) hr_neg) δ hδ_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_binomialPartialSum a₂ r hr_pos) δ hδ_pos)
  let m : ℕ := max 1 (max N₁ N₂)
  let p₁ : ℝ[X] := binomialPartialSum a₁ (-r) m
  let p₂ : ℝ[X] := binomialPartialSum a₂ r m
  refine ⟨p₁ * p₂, ?_, fun z hz ↦ ?_⟩
  · simp only [eval_mul]
    rw [binomialPartialSum_eval_zero _ _ (le_max_left 1 _),
      binomialPartialSum_eval_zero _ _ (le_max_left 1 _), mul_one]
  · have hp₁_diff : ‖aeval z p₁ - g₁ z‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₁ m (le_trans (le_max_left _ _) (le_max_right _ _)) z hz
    have hp₂_diff : ‖aeval z p₂ - g₂ z‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₂ m (le_trans (le_max_right _ _) (le_max_right _ _)) z hz
    have hp₂_le : ‖aeval z p₂‖ ≤ M₂ := by
      have htri := norm_le_norm_sub_add (aeval z p₂) (g₂ z)
      have hδ_le_one : δ ≤ 1 := min_le_left _ _
      have hg₂_le : ‖g₂ z‖ ≤ ‖g₂ z₂_max‖ := hM₂ hz
      dsimp [M₂]
      linarith
    have hg₁_le : ‖g₁ z‖ ≤ M₁ := by
      have hg₁_le' : ‖g₁ z‖ ≤ ‖g₁ z₁_max‖ := hM₁ hz
      dsimp [M₁]
      linarith
    have hprod_diff : ‖aeval z (p₁ * p₂) - g z‖ < ε * c₀ := by
      have hid : aeval z (p₁ * p₂) - g z =
          (aeval z p₁ - g₁ z) * aeval z p₂ + g₁ z * (aeval z p₂ - g₂ z) := by
        simp only [map_mul, g]
        ring
      rw [hid]
      have htri : ‖(aeval z p₁ - g₁ z) * aeval z p₂ + g₁ z * (aeval z p₂ - g₂ z)‖ ≤
          δ * M₂ + M₁ * δ :=
        ((norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])).trans (by gcongr)
      have hδ_mul : δ * (M₁ + M₂) ≤ ε * c₀ / 2 := by
        have hδ_le : δ ≤ ε * c₀ / (2 * (M₁ + M₂)) := min_le_right _ _
        have hsum : M₁ + M₂ ≠ 0 := by linarith
        calc δ * (M₁ + M₂) ≤ (ε * c₀ / (2 * (M₁ + M₂))) * (M₁ + M₂) := by gcongr
          _ = ε * c₀ / 2 := by field_simp
      linarith [half_lt_self (mul_pos hε0 hc₀_pos)]
    have hc₀_le : c₀ ≤ ‖g z‖ := hc₀ hz
    have hdiv_eq : aeval z (p₁ * p₂) / g z - 1 = (aeval z (p₁ * p₂) - g z) / g z := by
      have hg0 : g z ≠ 0 := hg_ne z hz
      field_simp
    rw [hdiv_eq, norm_div]
    calc ‖aeval z (p₁ * p₂) - g z‖ / ‖g z‖ ≤ ‖aeval z (p₁ * p₂) - g z‖ / c₀ := by gcongr
      _ < (ε * c₀) / c₀ := by gcongr
      _ = ε := mul_div_cancel_right₀ ε hc₀_pos.ne'

private lemma exists_poly_approx_jacobiComplex (a₁ a₂ r ε : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (q : ℝ[X]) (φ : ℝ → ℝ),
      q.eval 0 = 1 ∧ ContinuousOn φ (Set.Icc (0 : ℝ) π) ∧ φ 0 = 0 ∧ φ π = 0 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) π,
        aeval (Complex.exp (Complex.I * θ)) q ≠ 0 ∧
        aeval (Complex.exp (Complex.I * θ)) q =
          ‖aeval (Complex.exp (Complex.I * θ)) q‖ * Complex.exp (Complex.I * φ θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) π,
        (1 - ε) * (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ a₁ *
            ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ a₂) ≤
          ‖aeval (Complex.exp (Complex.I * θ)) q‖ ∧
        ‖aeval (Complex.exp (Complex.I * θ)) q‖ ≤
          (1 + ε) * (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ a₁ *
            ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ a₂)) := by
  -- Step 1: Approximate `(1 - r z) ^ a₁ * (1 + r z) ^ a₂` on the closed unit disk `K`.
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let g₁ : ℂ → ℂ := fun z ↦ (1 + ((-r : ℝ) : ℂ) * z) ^ (a₁ : ℂ)
  let g₂ : ℂ → ℂ := fun z ↦ (1 + (r : ℂ) * z) ^ (a₂ : ℂ)
  let g : ℂ → ℂ := fun z ↦ g₁ z * g₂ z
  obtain ⟨q, hq0, h_close⟩ := exists_mul_binomialPartialSum_approx a₁ a₂ r ε hr0 hr1 hε0
  have hr_neg : |-r| < 1 := by rw [abs_neg, abs_of_pos hr0]; exact hr1
  have hr_pos : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  have hg₁_slit : ∀ z ∈ K, 1 + ((-r : ℝ) : ℂ) * z ∈ Complex.slitPlane :=
    fun _ hz ↦ slitPlane_one_add_mul hr_neg hz
  have hg₂_slit : ∀ z ∈ K, 1 + (r : ℂ) * z ∈ Complex.slitPlane :=
    fun _ hz ↦ slitPlane_one_add_mul hr_pos hz
  have hg_cont : ContinuousOn g K :=
    (continuousOn_one_add_mul_cpow hr_neg).mul (continuousOn_one_add_mul_cpow hr_pos)
  have hg_ne : ∀ z ∈ K, g z ≠ 0 := fun _ hz ↦
    mul_ne_zero (one_add_mul_cpow_ne_zero hr_neg hz) (one_add_mul_cpow_ne_zero hr_pos hz)
  -- Step 2: Build a continuous logarithm `L` of `aeval · q` on `K` that is real on `[-1, 1]`.
  let L : ℂ → ℂ := fun z ↦
    (a₁ : ℂ) * Complex.log (1 + ((-r : ℝ) : ℂ) * z) +
    (a₂ : ℂ) * Complex.log (1 + (r : ℂ) * z) +
    Complex.log (aeval z q / g z)
  have h_ratio_slit : ∀ z ∈ K, aeval z q / g z ∈ Complex.slitPlane := fun z hz ↦ by
    have hlt_one : ‖aeval z q / g z - 1‖ < 1 :=
      (h_close z hz).trans_le (hε1.trans (by norm_num))
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt_one
  have hL_exp : ∀ z ∈ K, Complex.exp (L z) = aeval z q := fun z hz ↦ by
    have hexp_ratio := Complex.exp_log (Complex.slitPlane_ne_zero (h_ratio_slit z hz))
    simp only [L, Complex.exp_add]
    have hcp₁ : Complex.exp ((a₁ : ℂ) * Complex.log (1 + ((-r : ℝ) : ℂ) * z)) = g₁ z := by
      dsimp only [g₁]
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hg₁_slit z hz)), mul_comm]
    have hcp₂ : Complex.exp ((a₂ : ℂ) * Complex.log (1 + (r : ℂ) * z)) = g₂ z := by
      dsimp only [g₂]
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hg₂_slit z hz)), mul_comm]
    rw [hcp₁, hcp₂, hexp_ratio]
    exact mul_div_cancel₀ _ (hg_ne z hz)
  have hL_cont : ContinuousOn L K :=
    ((continuousOn_const.mul fun z hz ↦ ContinuousWithinAt.clog
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt)
      (hg₁_slit z hz)).add
      (continuousOn_const.mul fun z hz ↦ ContinuousWithinAt.clog
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt)
      (hg₂_slit z hz))).add
      fun z hz ↦ ContinuousWithinAt.clog
        ((q.continuous_aeval.continuousWithinAt).div (hg_cont z hz) (hg_ne z hz))
        (h_ratio_slit z hz)
  have hL_real_im : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (L x).im = 0 := fun x hx ↦ by
    have hxK : (x : ℂ) ∈ K := by
      simpa [K, Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_le] using hx
    have hr_abs : |r * x| < 1 := by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [abs_le.mpr hx]
    have hr_abs' : |-r * x| < 1 := by rwa [neg_mul, abs_neg]
    have h1_pos : 0 < 1 + -r * x := by linarith [neg_lt_of_abs_lt hr_abs']
    have h2_pos : 0 < 1 + r * x := by linarith [neg_lt_of_abs_lt hr_abs]
    have h1c : (1 + ((-r : ℝ) : ℂ) * (x : ℂ)) = ((1 + -r * x : ℝ) : ℂ) := by push_cast; ring
    have h2c : (1 + (r : ℂ) * (x : ℂ)) = ((1 + r * x : ℝ) : ℂ) := by push_cast; ring
    have him1 : (Complex.log (1 + ((-r : ℝ) : ℂ) * (x : ℂ))).im = 0 := by
      rw [h1c, ← Complex.ofReal_log h1_pos.le, Complex.ofReal_im]
    have him2 : (Complex.log (1 + (r : ℂ) * (x : ℂ))).im = 0 := by
      rw [h2c, ← Complex.ofReal_log h2_pos.le, Complex.ofReal_im]
    have hg_eq : g (x : ℂ) = (((1 + -r * x) ^ a₁ * (1 + r * x) ^ a₂ : ℝ) : ℂ) := by
      simp only [g, g₁, g₂, h1c, h2c]
      rw [← Complex.ofReal_cpow h1_pos.le, ← Complex.ofReal_cpow h2_pos.le, Complex.ofReal_mul]
    have hq_real : aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, aeval_def,
        Algebra.algebraMap_self, eval₂_id, Complex.coe_algebraMap]
    have hdiv_real : aeval (x : ℂ) q / g (x : ℂ) =
        ((q.eval x / ((1 + -r * x) ^ a₁ * (1 + r * x) ^ a₂) : ℝ) : ℂ) := by
      rw [hq_real, hg_eq, Complex.ofReal_div]
    have hre_pos : 0 < q.eval x / ((1 + -r * x) ^ a₁ * (1 + r * x) ^ a₂) := by
      have hlt1 : ‖aeval (x : ℂ) q / g (x : ℂ) - 1‖ < 1 :=
        (h_close x hxK).trans_le (hε1.trans (by norm_num))
      rw [hdiv_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at hlt1
      linarith
    have him3 : (Complex.log (aeval (x : ℂ) q / g (x : ℂ))).im = 0 := by
      rw [hdiv_real, ← Complex.ofReal_log hre_pos.le, Complex.ofReal_im]
    simp only [L, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      him1, him2, him3, mul_zero, zero_mul, add_zero]
  -- Step 3: Restrict `L.im` to `θ ↦ exp (I * θ)` on `[0, π]` for the continuous argument `φ`.
  let φ : ℝ → ℝ := fun θ ↦ (L (Complex.exp (Complex.I * θ))).im
  have hθK : ∀ θ : ℝ, Complex.exp (Complex.I * θ) ∈ K := fun θ ↦ by
    dsimp only [K]
    rw [Metric.mem_closedBall, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine ⟨q, φ, hq0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_im.comp_continuousOn
      (hL_cont.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn fun θ _ ↦ hθK θ)
  · have hexp_zero : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by simp
    dsimp only [φ]
    rw [hexp_zero]
    exact hL_real_im 1 ⟨by norm_num, le_rfl⟩
  · have hexp_pi : Complex.exp (Complex.I * (π : ℂ)) = ((-1 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_one]
    dsimp only [φ]
    rw [hexp_pi]
    exact hL_real_im (-1) ⟨le_rfl, by norm_num⟩
  · intro θ _
    have hexp := hL_exp (Complex.exp (Complex.I * θ)) (hθK θ)
    have hne : aeval (Complex.exp (Complex.I * θ)) q ≠ 0 := by
      rw [← hexp]
      exact Complex.exp_ne_zero _
    have hsplit : L (Complex.exp (Complex.I * θ)) =
        ((L (Complex.exp (Complex.I * θ))).re : ℂ) + Complex.I * (φ θ : ℂ) := by
      simp only [φ, mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    have h_eq : aeval (Complex.exp (Complex.I * θ)) q =
        ((Real.exp (L (Complex.exp (Complex.I * θ))).re : ℝ) : ℂ) *
          Complex.exp (Complex.I * φ θ) := by
      conv_lhs => rw [← hexp, hsplit, Complex.exp_add]
      rw [Complex.ofReal_exp]
    have hnorm : ‖aeval (Complex.exp (Complex.I * θ)) q‖ =
        Real.exp (L (Complex.exp (Complex.I * θ))).re := by
      rw [h_eq, norm_mul, show Complex.I * (φ θ : ℂ) = (φ θ : ℂ) * Complex.I from mul_comm _ _,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨hne, by rw [hnorm]; exact h_eq⟩
  · intro θ _
    set z := Complex.exp (Complex.I * θ)
    have hz : z ∈ K := hθK θ
    have hc_tri := h_close z hz
    have hg_norm : ‖g z‖ = ‖1 - (r : ℂ) * z‖ ^ a₁ * ‖1 + (r : ℂ) * z‖ ^ a₂ := by
      have hn1 : ‖g₁ z‖ = ‖1 - (r : ℂ) * z‖ ^ a₁ := by
        simp only [g₁]
        rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero (hg₁_slit z hz)),
          Complex.ofReal_re, Complex.ofReal_im]
        simp only [mul_zero, Real.exp_zero, div_one]
        congr 2
        push_cast
        ring
      have hn2 : ‖g₂ z‖ = ‖1 + (r : ℂ) * z‖ ^ a₂ := by
        simp only [g₂]
        rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero (hg₂_slit z hz)),
          Complex.ofReal_re, Complex.ofReal_im]
        simp only [mul_zero, Real.exp_zero, div_one]
      rw [show g z = g₁ z * g₂ z from rfl, norm_mul, hn1, hn2]
    have h_low : 1 - ε ≤ ‖aeval z q / g z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (aeval z q / g z)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have h_up : ‖aeval z q / g z‖ ≤ 1 + ε := by
      have htri := norm_le_norm_sub_add (aeval z q / g z) 1
      rw [norm_one] at htri
      linarith
    have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z hz)
    rw [norm_div, le_div_iff₀ hgz_pos] at h_low
    rw [norm_div, div_le_iff₀ hgz_pos] at h_up
    rw [← hg_norm]
    exact ⟨h_low, h_up⟩

end Helpers

section MainTheorems

/-- **Upper bound in Bernstein's asymptotic theorem for Jacobi weights**:
for all `ρα, ρβ ≥ 0` and `ε > 0`, for all sufficiently large `n`, there exists a monic
polynomial `P` of degree `n` with
`2 ^ n * sSup ((fun x ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' [-1, 1]) ≤ 2 ^ (1 - ρα - ρβ) + ε`.
-/
theorem exists_monic_two_pow_mul_sSup_jacobiWeight_le {ρα ρβ : ℝ}
    (hα : 0 ≤ ρα) (hβ : 0 ≤ ρβ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ P : ℝ[X], P.Monic ∧ P.natDegree = n ∧
      (2 : ℝ) ^ n *
        sSup ((fun x : ℝ ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
          (2 : ℝ) ^ (1 - ρα - ρβ) + ε := by
  -- Step 1: Pick `r < 1` and a root-free polynomial `q` approximating `(1 ∓ r z) ^ (-2 ρ)`.
  let L : ℝ := (2 : ℝ) ^ (1 - ρα - ρβ)
  have hL_pos : 0 < L := by positivity
  have hev_r : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      r ^ (-ρα - ρβ) < 1 + ε / (4 * L) :=
    (tendsto_rpow_nhdsWithin_one_lt (-ρα - ρβ)).eventually
      (gt_mem_nhds (by linarith [div_pos hε (by positivity : 0 < 4 * L)]))
  obtain ⟨r, hr_bound, hr⟩ := (hev_r.and (Ioo_mem_nhdsLT one_pos)).exists
  have hr0 : 0 < r := hr.1
  let δ : ℝ := min (1 / 2) (ε / (4 * L * (1 + ε / (4 * L))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨q, φ, hq0, _, hφ0, _, hq_arg, hq_bd⟩ :=
    exists_poly_approx_jacobiComplex (-2 * ρα) (-2 * ρβ) r δ hr0 hr.2 hδ0 (min_le_left _ _)
  -- Step 2: Compare `jacobiWeight ρα ρβ` against `bernsteinSzegoWeight q` on `[-1, 1]`.
  refine ⟨q.natDegree + 1, fun n hn ↦ ?_⟩
  obtain ⟨hPm, hPn⟩ := bernsteinSzegoPoly_monic_and_natDegree (by linarith) hn
  refine ⟨bernsteinSzegoPoly q n, hPm, hPn, ?_⟩
  simp only [← abs_mul, ← weightedSupNorm_def]
  have h_w_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |jacobiWeight ρα ρβ x| ≤
        (1 + δ) * (2 * r) ^ (-ρα - ρβ) * |bernsteinSzegoWeight q x| := by
    intro x hx
    set θ := arccos x
    have hθ : θ ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg x, arccos_le_pi x⟩
    rw [abs_of_nonneg (jacobiWeight_nonneg ρα ρβ hx),
      abs_of_nonneg (bernsteinSzegoWeight_nonneg q x)]
    have h_norm_prod :
        ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * ρα) *
            ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * ρβ) =
          (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρα) *
            ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρβ))⁻¹ := by
      rw [show (-2 * ρα) = -(2 * ρα) by ring, show (-2 * ρβ) = -(2 * ρβ) by ring,
        rpow_neg (norm_nonneg _), rpow_neg (norm_nonneg _), ← mul_inv, inv_inv]
    have hv_ge : (1 + δ)⁻¹ * (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρα) *
        ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρβ))⁻¹ ≤
        bernsteinSzegoWeight q x := by
      nth_rw 1 [← cos_arccos hx.1 hx.2]
      rw [bernsteinSzegoWeight_cos hθ, ← mul_inv]
      exact inv_anti₀ (norm_pos_iff.mpr (hq_arg θ hθ).1) (hq_bd θ hθ).2
    have hv_ge' : (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρα) *
        ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρβ))⁻¹ ≤
        (1 + δ) * bernsteinSzegoWeight q x :=
      (inv_mul_le_iff₀ (by positivity : 0 < 1 + δ)).mp hv_ge
    calc jacobiWeight ρα ρβ x = (1 - x) ^ ρα * (1 + x) ^ ρβ := jacobiWeight_def ρα ρβ x
      _ ≤ ((2 * r) ^ (-ρα) * ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * ρα)) *
            ((2 * r) ^ (-ρβ) * ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * ρβ)) :=
          mul_le_mul (rpow_sub_cos_le hx hr0 hα) (rpow_add_cos_le hx hr0 hβ)
            (rpow_nonneg (by linarith [hx.1]) _) (by positivity)
      _ = (2 * r) ^ (-ρα - ρβ) *
            (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρα) *
              ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-2 * ρβ))⁻¹ := by
          rw [← h_norm_prod, mul_mul_mul_comm, ← rpow_add (by positivity), ← sub_eq_add_neg]
      _ ≤ (2 * r) ^ (-ρα - ρβ) * ((1 + δ) * bernsteinSzegoWeight q x) := by gcongr
      _ = (1 + δ) * (2 * r) ^ (-ρα - ρβ) * bernsteinSzegoWeight q x := by ring
  have hw_cont : ContinuousOn (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_bernsteinSzegoWeight fun θ hθ ↦ (hq_arg θ hθ).1
  have hsup_le := weightedSupNorm_Icc_le_mul hw_cont (bernsteinSzegoPoly q n)
    (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _)) h_w_abs
  -- Step 3: Evaluate `weightedSupNorm (bernsteinSzegoWeight q)` and close within `L + ε`.
  have hP_sup : weightedSupNorm (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1)
      (bernsteinSzegoPoly q n) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    have h_bs := sSup_bernsteinSzegoWeight_mul_bernsteinSzegoPoly (by linarith) hn hφ0 hq_arg
    simpa [weightedSupNorm_def, abs_mul, hq0] using h_bs
  rw [hP_sup] at hsup_le
  have h_pow_eq : (2 : ℝ) ^ n * ((2 : ℝ) ^ (-ρα - ρβ) * ((2 : ℝ) ^ (n - 1))⁻¹) = L := by
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [pow_succ]
    calc (2 : ℝ) ^ n * ((2 : ℝ) ^ (-ρα - ρβ) * ((2 : ℝ) ^ (n - 1))⁻¹)
        = ((2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1))⁻¹) *
            ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-ρα - ρβ)) := by
          rw [h2n, rpow_one]
          ring
      _ = L := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, ← rpow_add two_pos,
            show (1 : ℝ) + (-ρα - ρβ) = 1 - ρα - ρβ by ring]
  have h2_mul : (2 : ℝ) ^ n *
      weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) (bernsteinSzegoPoly q n) ≤
      (1 + δ) * r ^ (-ρα - ρβ) * L := by
    calc (2 : ℝ) ^ n *
          weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) (bernsteinSzegoPoly q n)
        ≤ (2 : ℝ) ^ n * ((1 + δ) * (2 * r) ^ (-ρα - ρβ) * ((2 : ℝ) ^ (n - 1))⁻¹) := by gcongr
      _ = (1 + δ) * r ^ (-ρα - ρβ) *
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ (-ρα - ρβ) * ((2 : ℝ) ^ (n - 1))⁻¹)) := by
          rw [mul_rpow two_pos.le hr0.le]
          ring
      _ = (1 + δ) * r ^ (-ρα - ρβ) * L := by rw [h_pow_eq]
  have hδ_bound : (1 + δ) * r ^ (-ρα - ρβ) * L ≤ L + ε := by
    have hδ_le : δ ≤ ε / (4 * L * (1 + ε / (4 * L))) := min_le_right _ _
    have hpos_factor : 0 < 1 + ε / (4 * L) := by positivity
    have hmul_lt : (1 + δ) * r ^ (-ρα - ρβ) ≤
        (1 + ε / (4 * L * (1 + ε / (4 * L)))) * (1 + ε / (4 * L)) :=
      mul_le_mul (by linarith) hr_bound.le (rpow_pos_of_pos hr0 _).le (by positivity)
    have hsimp : (1 + ε / (4 * L * (1 + ε / (4 * L)))) * (1 + ε / (4 * L)) =
        1 + ε / (4 * L) + ε / (4 * L) := by field_simp
    rw [hsimp] at hmul_lt
    have hmul_L := mul_le_mul_of_nonneg_right hmul_lt hL_pos.le
    have hLsimp : (1 + ε / (4 * L) + ε / (4 * L)) * L = L + ε / 2 := by
      field_simp
      ring
    linarith
  exact h2_mul.trans hδ_bound

/-- **Lower bound in Bernstein's asymptotic theorem for Jacobi weights**:
for all `ρα, ρβ ≥ 0` and `ε > 0`, for all sufficiently large `n` and every monic polynomial `P`
of degree `n`,
`2 ^ (1 - ρα - ρβ) - ε ≤ 2 ^ n * sSup ((fun x ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' [-1, 1])`.
-/
theorem le_two_pow_mul_sSup_jacobiWeight {ρα ρβ : ℝ}
    (hα : 0 ≤ ρα) (hβ : 0 ≤ ρβ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P : ℝ[X], P.Monic → P.natDegree = n →
      (2 : ℝ) ^ (1 - ρα - ρβ) - ε ≤
        (2 : ℝ) ^ n *
          sSup ((fun x : ℝ ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  -- Step 1: Round exponents up to integers `a, b` and approximate `(1 ∓ r z) ^ (2 γ)` by `q`.
  let L : ℝ := (2 : ℝ) ^ (1 - ρα - ρβ)
  have hL_pos : 0 < L := by positivity
  let a : ℕ := Nat.ceil ρα
  let b : ℕ := Nat.ceil ρβ
  let γα : ℝ := (a : ℝ) - ρα
  let γβ : ℝ := (b : ℝ) - ρβ
  have hγα : 0 ≤ γα := sub_nonneg.mpr (Nat.le_ceil ρα)
  have hγβ : 0 ≤ γβ := sub_nonneg.mpr (Nat.le_ceil ρβ)
  have hev_r : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      1 - ε / (4 * L) < r ^ (γα + γβ) :=
    (tendsto_rpow_nhdsWithin_one_lt (γα + γβ)).eventually
      (lt_mem_nhds (by linarith [div_pos hε (by positivity : 0 < 4 * L)]))
  obtain ⟨r, hr_bound, hr⟩ := (hev_r.and (Ioo_mem_nhdsLT one_pos)).exists
  have hr0 : 0 < r := hr.1
  let δ : ℝ := min (1 / 2) (ε / (4 * L))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨q, φ, hq0, hφ_cont, hφ0, hφpi, hq_arg, hq_bd⟩ :=
    exists_poly_approx_jacobiComplex (2 * γα) (2 * γβ) r δ hr0 hr.2 hδ0 (min_le_left _ _)
  -- Step 2: Lift any monic degree-`n` polynomial `P` to monic `R` of degree `Ndeg = n + a + b`.
  refine ⟨q.natDegree + 1, fun n hn P hP_monic hP_deg ↦ ?_⟩
  simp only [← abs_mul, ← weightedSupNorm_def]
  let Ndeg : ℕ := n + a + b
  let R : ℝ[X] := (-1) ^ a * (1 - X) ^ a * (1 + X) ^ b * P
  have hR_eq : R = (X - C 1) ^ a * (X + C 1) ^ b * P := by
    have hpow_sub : (-1 : ℝ[X]) ^ a * (1 - X) ^ a = (X - C 1) ^ a := by
      rw [← mul_pow]
      congr 1
      simp only [C_1]
      ring
    have hpow_add : (1 + X : ℝ[X]) ^ b = (X + C 1) ^ b := by
      simp only [C_1]
      ring_nf
    calc R = ((-1 : ℝ[X]) ^ a * (1 - X) ^ a) * (1 + X) ^ b * P := rfl
      _ = (X - C 1) ^ a * (X + C 1) ^ b * P := by rw [hpow_sub, hpow_add]
  have hR_monic : R.Monic := by
    rw [hR_eq]
    exact (((monic_X_sub_C (1 : ℝ)).pow a).mul ((monic_X_add_C (1 : ℝ)).pow b)).mul hP_monic
  have hR_deg : R.natDegree = Ndeg := by
    rw [hR_eq]
    have hmonic₁ : ((X - C (1 : ℝ)) ^ a).Monic := (monic_X_sub_C (1 : ℝ)).pow a
    have hmonic₂ : ((X + C (1 : ℝ)) ^ b).Monic := (monic_X_add_C (1 : ℝ)).pow b
    rw [(hmonic₁.mul hmonic₂).natDegree_mul' hP_monic.ne_zero,
      hmonic₁.natDegree_mul' hmonic₂.ne_zero,
      (monic_X_sub_C (1 : ℝ)).natDegree_pow, natDegree_X_sub_C, mul_one,
      (monic_X_add_C (1 : ℝ)).natDegree_pow, natDegree_X_add_C, mul_one, hP_deg]
    omega
  have h_bs_lower : ((2 : ℝ) ^ (Ndeg - 1))⁻¹ ≤
      weightedSupNorm (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) R := by
    have h_bs := le_sSup_bernsteinSzegoWeight_mul (by linarith) (by omega : q.natDegree < Ndeg)
      hφ_cont hφ0 hφpi hq_arg hR_monic hR_deg
    simpa [weightedSupNorm_def, abs_mul, hq0] using h_bs
  -- Step 3: Compare `bernsteinSzegoWeight q * |R|` pointwise against `jacobiWeight ρα ρβ * |P|`.
  have h1δ_pos : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (ε / (4 * L))]
  have h_pt_R : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |bernsteinSzegoWeight q x * R.eval x| ≤
        (1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ) * |jacobiWeight ρα ρβ x * P.eval x| := by
    intro x hx
    set θ := arccos x
    have hθ : θ ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg x, arccos_le_pi x⟩
    have hR_abs : |R.eval x| = jacobiWeight (a : ℝ) (b : ℝ) x * |P.eval x| := by
      have h_eval : R.eval x = (-1 : ℝ) ^ a * (1 - x) ^ a * (1 + x) ^ b * P.eval x := by
        simp [R, eval_mul, eval_pow, eval_sub, eval_add, eval_neg, eval_one, eval_X]
      rw [h_eval, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _),
        abs_of_nonneg (pow_nonneg (by linarith [hx.1]) _),
        jacobiWeight_def, rpow_natCast, rpow_natCast]
    have hθK : Complex.exp (Complex.I * θ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnz1_base : 1 - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
      have hsp := slitPlane_one_add_mul (c := -r) (by rw [abs_neg, abs_of_pos hr0]; exact hr.2) hθK
      simpa [sub_eq_add_neg, neg_mul] using Complex.slitPlane_ne_zero hsp
    have hnz2_base : 1 + (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      Complex.slitPlane_ne_zero (slitPlane_one_add_mul (by rw [abs_of_pos hr0]; exact hr.2) hθK)
    have hv_le : bernsteinSzegoWeight q x ≤
        (1 - δ)⁻¹ * (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γα) *
          ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γβ))⁻¹ := by
      nth_rw 1 [← cos_arccos hx.1 hx.2]
      rw [bernsteinSzegoWeight_cos hθ, ← mul_inv]
      exact inv_anti₀ (mul_pos h1δ_pos (mul_pos
        (rpow_pos_of_pos (norm_pos_iff.mpr hnz1_base) _)
        (rpow_pos_of_pos (norm_pos_iff.mpr hnz2_base) _))) (hq_bd θ hθ).1
    have hjw_split : jacobiWeight (a : ℝ) (b : ℝ) x =
        jacobiWeight γα γβ x * jacobiWeight ρα ρβ x := by
      rw [jacobiWeight_add hx hγα hα hγβ hβ]
      congr 1 <;> simp [γα, γβ]
    have hw_prod : bernsteinSzegoWeight q x * jacobiWeight γα γβ x ≤
        (1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ) := by
      have hjw_ge : 0 ≤ (1 - x) ^ γα * (1 + x) ^ γβ := by
        rw [← jacobiWeight_def]
        exact jacobiWeight_nonneg γα γβ hx
      have hw_mul := mul_le_mul hv_le
        (mul_le_mul (rpow_sub_cos_le hx hr0 hγα) (rpow_add_cos_le hx hr0 hγβ)
          (rpow_nonneg (by linarith [hx.1]) _) (by positivity))
        hjw_ge (by positivity)
      rw [← jacobiWeight_def γα γβ x] at hw_mul
      have hnz1 : ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γα) ≠ 0 :=
        (rpow_pos_of_pos (norm_pos_iff.mpr hnz1_base) _).ne'
      have hnz2 : ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γβ) ≠ 0 :=
        (rpow_pos_of_pos (norm_pos_iff.mpr hnz2_base) _).ne'
      have hid :
          ((1 - δ)⁻¹ * (‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γα) *
            ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γβ))⁻¹) *
            ((2 * r) ^ (-γα) * ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γα) *
              ((2 * r) ^ (-γβ) * ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (2 * γβ))) =
            (1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ) := by
        have hsum : (2 * r) ^ (-γα) * (2 * r) ^ (-γβ) = (2 * r) ^ (-γα - γβ) := by
          rw [← rpow_add (by positivity : 0 < 2 * r), ← sub_eq_add_neg]
        rw [← hsum]
        field_simp
      exact hw_mul.trans_eq hid
    rw [abs_mul, abs_of_nonneg (bernsteinSzegoWeight_nonneg q x),
      abs_mul, abs_of_nonneg (jacobiWeight_nonneg ρα ρβ hx), hR_abs, hjw_split]
    calc bernsteinSzegoWeight q x * (jacobiWeight γα γβ x * jacobiWeight ρα ρβ x * |P.eval x|)
        = (bernsteinSzegoWeight q x * jacobiWeight γα γβ x) *
            (jacobiWeight ρα ρβ x * |P.eval x|) := by ring
      _ ≤ (1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ) * (jacobiWeight ρα ρβ x * |P.eval x|) :=
          mul_le_mul_of_nonneg_right hw_prod
            (mul_nonneg (jacobiWeight_nonneg ρα ρβ hx) (abs_nonneg _))
  have hsup_R : weightedSupNorm (bernsteinSzegoWeight q) (Set.Icc (-1 : ℝ) 1) R ≤
      (1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ) *
        weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) P :=
    weightedSupNorm_le (mul_nonneg (by positivity) (weightedSupNorm_nonneg _ _ _)) fun x hx ↦
      (h_pt_R x hx).trans (mul_le_mul_of_nonneg_left
        (_root_.Polynomial.le_weightedSupNorm_of_continuousOn isCompact_Icc
          (continuousOn_jacobiWeight_Icc hα hβ) P hx)
        (by positivity))
  -- Step 4: Rearrange powers of `2` and close within `L - ε`.
  have h_sup_P : (1 - δ) * (2 * r) ^ (γα + γβ) * ((2 : ℝ) ^ (Ndeg - 1))⁻¹ ≤
      weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) P := by
    have hmul_left := mul_le_mul_of_nonneg_left (h_bs_lower.trans hsup_R)
      (by positivity : 0 ≤ (1 - δ) * (2 * r) ^ (γα + γβ))
    have h_cancel :
        (1 - δ) * (2 * r) ^ (γα + γβ) * ((1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ)) = 1 := by
      have hrp : (2 * r) ^ (γα + γβ) * (2 * r) ^ (-γα - γβ) = 1 := by
        rw [← rpow_add (by positivity : 0 < 2 * r), show γα + γβ + (-γα - γβ) = 0 by ring,
          rpow_zero]
      calc (1 - δ) * (2 * r) ^ (γα + γβ) * ((1 - δ)⁻¹ * (2 * r) ^ (-γα - γβ))
          = ((1 - δ) * (1 - δ)⁻¹) * ((2 * r) ^ (γα + γβ) * (2 * r) ^ (-γα - γβ)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ h1δ_pos.ne', hrp, one_mul]
    rw [← mul_assoc ((1 - δ) * (2 * r) ^ (γα + γβ)), h_cancel, one_mul] at hmul_left
    exact hmul_left
  have h_ratio : (2 : ℝ) ^ n * ((2 : ℝ) ^ (Ndeg - 1))⁻¹ = 2 * ((2 : ℝ) ^ (a + b))⁻¹ := by
    have h2N : (2 : ℝ) ^ Ndeg = 2 * (2 : ℝ) ^ (Ndeg - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Ndeg ≠ 0)
      rw [hk]
      simp [pow_succ']
    have hN_split : (2 : ℝ) ^ Ndeg = (2 : ℝ) ^ n * (2 : ℝ) ^ (a + b) := by
      rw [show Ndeg = n + (a + b) by omega, pow_add]
    have hpow₁ : (2 : ℝ) ^ (Ndeg - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow₂ : (2 : ℝ) ^ (a + b) ≠ 0 := pow_ne_zero _ two_ne_zero
    calc (2 : ℝ) ^ n * ((2 : ℝ) ^ (Ndeg - 1))⁻¹
        = ((2 : ℝ) ^ n * (2 : ℝ) ^ (a + b) * ((2 : ℝ) ^ (Ndeg - 1))⁻¹) *
            ((2 : ℝ) ^ (a + b))⁻¹ := by field_simp
      _ = ((2 : ℝ) ^ Ndeg * ((2 : ℝ) ^ (Ndeg - 1))⁻¹) * ((2 : ℝ) ^ (a + b))⁻¹ := by
          rw [hN_split]
      _ = 2 * ((2 : ℝ) ^ (a + b))⁻¹ := by
          rw [h2N]
          field_simp [hpow₁, hpow₂]
  have h_pow_eq : (2 : ℝ) ^ (γα + γβ) * (2 * ((2 : ℝ) ^ (a + b))⁻¹) = L := by
    have h2_inv : ((2 : ℝ) ^ (a + b))⁻¹ = (2 : ℝ) ^ (-(a : ℝ) - (b : ℝ)) := by
      rw [← rpow_natCast, ← rpow_neg two_pos.le, Nat.cast_add, neg_add, sub_eq_add_neg]
    calc (2 : ℝ) ^ (γα + γβ) * (2 * ((2 : ℝ) ^ (a + b))⁻¹)
        = (2 : ℝ) ^ (γα + γβ) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) - (b : ℝ))) := by
          rw [h2_inv, rpow_one]
      _ = (2 : ℝ) ^ (γα + γβ) * (2 : ℝ) ^ (1 - (a : ℝ) - (b : ℝ)) := by
          rw [← rpow_add two_pos, show (1 : ℝ) + (-(a : ℝ) - (b : ℝ)) = 1 - a - b by ring]
      _ = L := by
          rw [← rpow_add two_pos, show γα + γβ + (1 - a - b) = 1 - ρα - ρβ by
            simp only [γα, γβ]; ring]
  have h_lower_L : (1 - δ) * r ^ (γα + γβ) * L ≤
      (2 : ℝ) ^ n * weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) P := by
    calc (1 - δ) * r ^ (γα + γβ) * L
        = (1 - δ) * r ^ (γα + γβ) * ((2 : ℝ) ^ (γα + γβ) * (2 * ((2 : ℝ) ^ (a + b))⁻¹)) := by
          rw [h_pow_eq]
      _ = (2 : ℝ) ^ n * ((1 - δ) * (2 * r) ^ (γα + γβ) * ((2 : ℝ) ^ (Ndeg - 1))⁻¹) := by
          rw [mul_rpow two_pos.le hr0.le, ← h_ratio]
          ring
      _ ≤ (2 : ℝ) ^ n * weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) P := by gcongr
  have h_eps : L - ε ≤ (1 - δ) * r ^ (γα + γβ) * L := by
    by_cases hε_big : 4 * L ≤ ε
    · have h_nonneg : 0 ≤ (1 - δ) * r ^ (γα + γβ) * L := by positivity
      linarith
    · have hδ_bd : 1 - ε / (4 * L) ≤ 1 - δ := by linarith [min_le_right (1 / 2) (ε / (4 * L))]
      have h_pos1 : 0 < 1 - ε / (4 * L) := by
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      have h_sq_le : (1 - ε / (4 * L)) * (1 - ε / (4 * L)) ≤ (1 - δ) * r ^ (γα + γβ) :=
        mul_le_mul hδ_bd hr_bound.le h_pos1.le h1δ_pos.le
      have h_expand :
          (1 - ε / (4 * L)) * (1 - ε / (4 * L)) * L = L - ε / 2 + ε ^ 2 / (16 * L) := by
        field_simp
        ring
      have h_sub_le : L - ε ≤ (1 - ε / (4 * L)) * (1 - ε / (4 * L)) * L := by
        rw [h_expand]
        linarith [div_nonneg (sq_nonneg ε) (by positivity : 0 ≤ 16 * L)]
      exact h_sub_le.trans (mul_le_mul_of_nonneg_right h_sq_le hL_pos.le)
  exact h_eps.trans h_lower_L

/-- **Bernstein's asymptotic theorem for Jacobi weights**: for all `ρα, ρβ ≥ 0`,
the degree-`n` weighted Chebyshev infimum scaled by `2 ^ n` converges to `2 ^ (1 - ρα - ρβ)`. -/
theorem tendsto_two_pow_mul_sInf_jacobiWeight {ρα ρβ : ℝ}
    (hα : 0 ≤ ρα) (hβ : 0 ≤ ρβ) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
        { P : ℝ[X] | P.Monic ∧ P.natDegree = n }))
      Filter.atTop (nhds ((2 : ℝ) ^ (1 - ρα - ρβ))) := by
  have hinf_eq : ∀ n : ℕ,
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
        { P : ℝ[X] | P.Monic ∧ P.natDegree = n }) =
        weightedChebyshevNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) n := fun n ↦ by
    simp only [weightedChebyshevNorm_def, weightedSupNorm_def, abs_mul]
  simp only [hinf_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    exists_monic_two_pow_mul_sSup_jacobiWeight_le hα hβ (half_pos hε)
  obtain ⟨N₂, hN₂⟩ :=
    le_two_pow_mul_sSup_jacobiWeight hα hβ (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨P, hPm, hPn, hP_bd⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hP_bd' : (2 : ℝ) ^ n * weightedSupNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) P ≤
      (2 : ℝ) ^ (1 - ρα - ρβ) + ε / 2 := by
    simpa only [weightedSupNorm_def, abs_mul] using hP_bd
  have h_up : (2 : ℝ) ^ n * weightedChebyshevNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) n ≤
      (2 : ℝ) ^ (1 - ρα - ρβ) + ε / 2 :=
    (mul_le_mul_of_nonneg_left (weightedChebyshevNorm_le hPm hPn) (by positivity)).trans hP_bd'
  have h_lo : (2 : ℝ) ^ (1 - ρα - ρβ) - ε / 2 ≤
      (2 : ℝ) ^ n * weightedChebyshevNorm (jacobiWeight ρα ρβ) (Set.Icc (-1 : ℝ) 1) n := by
    have hinf := le_weightedChebyshevNorm (w := jacobiWeight ρα ρβ) (K := Set.Icc (-1 : ℝ) 1)
      (n := n) (m := ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (1 - ρα - ρβ) - ε / 2)) fun Q hQm hQn ↦ by
      rw [inv_mul_le_iff₀ (by positivity)]
      simpa only [weightedSupNorm_def, abs_mul] using
        hN₂ n (le_trans (le_max_right _ _) hn) Q hQm hQn
    rwa [inv_mul_le_iff₀ (by positivity)] at hinf
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Szegő geometric-mean form of **Bernstein's asymptotic theorem for Jacobi weights**:
for all `ρα, ρβ ≥ 0`, the scaled degree-`n` weighted Chebyshev infimum converges to
`2 * exp ((1 / π) * ∫ x in (-1)..1, log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2))`. -/
theorem tendsto_two_pow_mul_sInf_jacobiWeight_eq_exp {ρα ρβ : ℝ}
    (hα : 0 ≤ ρα) (hβ : 0 ≤ ρβ) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |jacobiWeight ρα ρβ x| * |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) ''
        { P : ℝ[X] | P.Monic ∧ P.natDegree = n }))
      Filter.atTop
      (nhds (2 * exp ((1 / π) * ∫ x in (-1 : ℝ)..1,
        log (jacobiWeight ρα ρβ x) / √(1 - x ^ 2)))) := by
  have hexp := exp_integral_log_jacobiWeight_div_sqrt ρα ρβ
  have hpow : 2 * (2 : ℝ) ^ (-ρα - ρβ) = (2 : ℝ) ^ (1 - ρα - ρβ) := by
    rw [show (1 : ℝ) - ρα - ρβ = 1 + (-ρα - ρβ) by ring, rpow_add two_pos, rpow_one]
  rw [hexp, hpow]
  exact tendsto_two_pow_mul_sInf_jacobiWeight hα hβ

end MainTheorems

end PaperLib.Polynomial

end
