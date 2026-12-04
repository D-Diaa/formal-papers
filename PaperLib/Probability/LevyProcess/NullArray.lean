module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.Support

/-!
# Infinitesimal Triangular Arrays, High-Frequency Covariance Recovery, and Cross-Support Rigidity

This module develops limit theory for row-wise independent infinitesimal (null) triangular arrays
in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), together with high-frequency recovery of the
Gaussian covariance matrix and cross-support rigidity on $\mathbb{R}^2$, building on
`PaperLib.Probability.LevyProcess.LevyKhintchineDecomp`:

1. **Infinitesimal triangular arrays and Bavli–Khintchine–Gnedenko–Kolmogorov theorem**
   (Sato Theorem 9.3): `ProbabilityTheory.IsInfinitesimalArray`,
   `ProbabilityTheory.isInfinitelyDivisible_of_isInfinitesimalArray` (finite rows via accompanying
   centered compound Poisson laws), and
   `ProbabilityTheory.isInfinitelyDivisible_of_countable_nullArray` (countable rows via truncation
   and characteristic-function approximation).
2. **High-frequency Gaussian covariance recovery**:
   `ProbabilityTheory.tendsto_neg_two_mul_re_levyKhintchineExponent_div_sq` and
   `ProbabilityTheory.tendsto_neg_two_mul_re_logCharFun_div_sq`, recovering
   $v^{\mathsf{T}} Q v = \lim_{r \to \infty} -2\,\mathrm{Re}\,\psi(r v) / r^2$.
3. **Cross-support rigidity on $\mathbb{R}^2$**:
   `ProbabilityTheory.exists_sign_support_subset_diag_of_isInfinitelyDivisible` and
   `ProbabilityTheory.exists_sign_ae_eq_of_isInfinitelyDivisible_abs_eq`, showing that an infinitely
   divisible law supported on $\{(u, v) \in \mathbb{R}^2 : |u| = |v|\}$ concentrates on a single
   diagonal $v = \tau u$ ($\tau \in \{-1, 1\}$).
4. **Examples**: `ProbabilityTheory.isInfinitelyDivisible_diag_stdGaussian` and
   `ProbabilityTheory.not_isInfinitelyDivisible_cross_twoPoint`.

## Main declarations

* `ProbabilityTheory.IsInfinitesimalArray`, `ProbabilityTheory.isInfinitesimalArray_def`,
  `ProbabilityTheory.isInfinitesimalArray_iff`.
* `ProbabilityTheory.isInfinitelyDivisible_of_isInfinitesimalArray`,
  `ProbabilityTheory.isInfinitelyDivisible_of_countable_nullArray`.
* `ProbabilityTheory.tendsto_neg_two_mul_re_levyKhintchineExponent_div_sq`,
  `ProbabilityTheory.tendsto_neg_two_mul_re_logCharFun_div_sq`.
* `ProbabilityTheory.exists_sign_support_subset_diag_of_isInfinitelyDivisible`,
  `ProbabilityTheory.exists_sign_ae_eq_of_isInfinitelyDivisible_abs_eq`.
* `ProbabilityTheory.isInfinitelyDivisible_diag_stdGaussian`,
  `ProbabilityTheory.not_isInfinitelyDivisible_cross_twoPoint`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ComplexConjugate Pointwise

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Infinitesimal (null) triangular arrays -/

section NullArrayDef

/-- A triangular array `X n j` of $\mathbb{R}^d$-valued random vectors on probability spaces
`(Ω n, P n)` with row lengths `k n` is *infinitesimal* (a *null array*) if for every
$\varepsilon > 0$, $\max_{0 \le j < k_n} P_n(\{\|X_{n,j}\| > \varepsilon\}) \to 0$. -/
def IsInfinitesimalArray {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d)) (k : ℕ → ℕ)
    (P : (n : ℕ) → Measure (Ω n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
    fun j ↦ (P n).real {ω | ε < ‖X n j ω‖}) atTop (𝓝 0)

/-- Defining equation for `ProbabilityTheory.IsInfinitesimalArray`. -/
theorem isInfinitesimalArray_def {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d)) (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) :
    IsInfinitesimalArray X k P ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ (P n).real {ω | ε < ‖X n j ω‖}) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsInfinitesimalArray`. -/
theorem isInfinitesimalArray_iff {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d)) (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) :
    IsInfinitesimalArray X k P ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ (P n).real {ω | ε < ‖X n j ω‖}) atTop (𝓝 0) :=
  Iff.rfl

end NullArrayDef

/-! ### Shared elementary and measure helpers -/

section Helpers

private lemma cexp_mul_I_re (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at hsin; linarith

private lemma norm_cexp_mul_I_sub_one_le_two (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hsplit : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hsplit, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have h1 := one_sub_cos_le_half_sq θ; have hcs := Real.cos_sq_add_sin_sq θ
    rw [sq_abs]; nlinarith
  simpa only [abs_of_nonneg (norm_nonneg _), abs_abs] using sq_le_sq.mp hsq

private lemma norm_cexp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ : ‖(θ : ℂ) * Complex.I‖ ≤ 1)
    have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    rw [hsq] at h1; nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 2 + |θ| :=
      (norm_sub_le _ _).trans (add_le_add (norm_cexp_mul_I_sub_one_le_two θ)
        (by simp [Complex.norm_real, Real.norm_eq_abs]))
    nlinarith [sq_abs θ]

private lemma integrable_cexp_inner {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν] (u : Euc d) :
    Integrable (fun x : Euc d ↦ Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) ν :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])

private lemma integrable_cexp_sub_one {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν]
    (a u : Euc d) : Integrable (fun x : Euc d ↦ Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ν :=
  Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦ norm_cexp_mul_I_sub_one_le_two _)

private lemma integrable_min_one_norm_sq {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν]
    (a : Euc d) : Integrable (fun x : Euc d ↦ min (1 : ℝ) (‖x - a‖ ^ 2)) ν :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _)

private lemma charFun_sub_const_sub_one_eq {d : ℕ} (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (a u : Euc d) : charFun (ν.map fun x ↦ x - a) u - 1 =
      ∫ x, (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ∂ν := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_sub (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])) (integrable_const _)]
  simp

private lemma measureReal_closedBall_add_compl {d : ℕ} (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] (r : ℝ) :
    ν.real (Metric.closedBall 0 r) + ν.real (Metric.closedBall 0 r)ᶜ = 1 := by
  rw [← measureReal_union disjoint_compl_right Metric.isClosed_closedBall.measurableSet.compl,
    Set.union_compl_self, probReal_univ]

private lemma isFiniteMeasure_finsetSum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (h : ∀ i ∈ s, IsFiniteMeasure (μ i)) : IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have := h i (Finset.mem_insert_self _ _)
    have := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj); infer_instance

private lemma one_sub_sinc_eq_integral (x : ℝ) :
    1 - Real.sinc x = ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * x)) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_right (f := Real.cos) hx, integral_cos,
      Real.sinc_of_ne_zero hx]
    simp [div_eq_inv_mul]

private lemma lower_bound_one_sub_sinc (x : ℝ) :
    (1 / 64 : ℝ) * min (1 : ℝ) (x ^ 2) ≤ 1 - Real.sinc x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa only [neg_sq, Real.sinc_neg] using this (-x) (by linarith)
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  by_cases h2 : 2 ≤ x
  · have hinv : Real.sinc x ≤ x⁻¹ := by simpa [abs_of_pos hpos] using Real.sinc_le_inv_abs hpos.ne'
    have hxinv : x⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two h2
    rw [min_eq_left (by nlinarith), mul_one]; linarith
  · push Not at h2
    have hsub : (2 / (3 * Real.pi ^ 2)) * x ^ 2 ≤ ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * x)) := by
      rw [show (2 / (3 * Real.pi ^ 2)) * x ^ 2 =
          ∫ t in (0 : ℝ)..1, (2 * x ^ 2 / Real.pi ^ 2) * t ^ 2 by
        rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
      have hcos : 1 - Real.cos (t * x) = 2 * Real.sin (t * x / 2) ^ 2 := by
        have h := Real.cos_two_mul' (t * x / 2); rw [show 2 * (t * x / 2) = t * x by ring] at h
        nlinarith [Real.sin_sq_add_cos_sq (t * x / 2)]
      have hlow : t * x / Real.pi ≤ Real.sin (t * x / 2) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          Real.mul_le_sin (x := t * x / 2) (by nlinarith [ht.1])
            (by nlinarith [ht.2, Real.pi_gt_three])
      have hsq := pow_le_pow_left₀ (by have := ht.1; positivity) hlow 2
      rw [hcos]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc (2 * x ^ 2 / Real.pi ^ 2) * t ^ 2 = 2 * (t * x / Real.pi) ^ 2 := by field_simp [hpi]
        _ ≤ 2 * Real.sin (t * x / 2) ^ 2 := by linarith
    have hpi : 3 * Real.pi ^ 2 ≤ 128 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hfrac : (1 / 64 : ℝ) * x ^ 2 ≤ (2 / (3 * Real.pi ^ 2)) * x ^ 2 :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by linarith)) (sq_nonneg x)
    exact (mul_le_mul_of_nonneg_left (min_le_right 1 (x ^ 2)) (by positivity)).trans
      (hfrac.trans (hsub.trans_eq (one_sub_sinc_eq_integral x).symm))

private lemma lower_bound_avg_sinc {d : ℕ} (hd : 0 < d) (z : Euc d) :
    (1 / (64 * (d : ℝ) ^ 2)) * min (1 : ℝ) (‖z‖ ^ 2) ≤
      (1 / (d : ℝ)) * ∑ j : Fin d, (1 - Real.sinc (z j)) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hsum : (1 / 64 : ℝ) * ‖z‖ ^ 2 ≤ ∑ j : Fin d, (1 - Real.sinc (z j)) := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : (z j) ^ 2 ≤ 1 := by
        have h1 : ‖z j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖z i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        simp only [Real.norm_eq_abs, sq_abs] at h1; nlinarith [norm_nonneg z]
      simpa [min_eq_right hj, Real.norm_eq_abs, sq_abs] using lower_bound_one_sub_sinc (z j)
    have hcoef : (1 / (64 * (d : ℝ) ^ 2)) ≤ (1 / (d : ℝ)) * (1 / 64) :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith : 64 * (d : ℝ) ≤ 64 * (d : ℝ) ^ 2)
        ).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, (1 / (d : ℝ)) ≤ (z j₀) ^ 2 := by
      by_contra hall; push Not at hall
      have hlt : ‖z‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j _ ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using hall j).trans_eq (by simp [hdpos.ne'])
      nlinarith [not_le.mp hz]
    have ht1 : 1 / (64 * (d : ℝ)) ≤ (1 / 64 : ℝ) * min (1 : ℝ) ((z j₀) ^ 2) :=
      (mul_le_mul_of_nonneg_left (le_min (div_le_one_of_le₀ hd1 hdpos.le) hj₀)
        (by positivity)).trans_eq' (by ring)
    have hsum := Finset.single_le_sum (f := fun j : Fin d ↦ 1 - Real.sinc (z j))
      (fun _ _ ↦ sub_nonneg.mpr (Real.sinc_le_one _)) (Finset.mem_univ j₀)
    rw [show 1 / (64 * (d : ℝ) ^ 2) = (1 / (d : ℝ)) * (1 / (64 * (d : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left ((ht1.trans (lower_bound_one_sub_sinc (z j₀))).trans hsum)
      (by positivity)

end Helpers

/-! ### Bavli–Khintchine–Gnedenko–Kolmogorov null-array theorem -/

section NullArrayLimit

private lemma one_sub_norm_sq_charFun_eq {d : ℕ} (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (u : Euc d) : 1 - ‖charFun ν u‖ ^ 2 = ∫ x, ∫ y, (1 - Real.cos ⟪x - y, u⟫) ∂ν ∂ν := by
  have hconj : conj (charFun ν u) = ∫ y, Complex.exp (-((⟪y, u⟫ : ℂ) * Complex.I)) ∂ν := by
    rw [charFun_apply, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [← Complex.exp_conj])
  have hprod : ((‖charFun ν u‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, ∫ y, Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I) ∂ν ∂ν := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj, charFun_apply, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [← Complex.exp_add, inner_sub_left]; push_cast; ring_nf
  have hint_in : ∀ x : Euc d,
      Integrable (fun y : Euc d ↦ Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I)) ν := fun _ ↦
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
  have hint_out : Integrable (fun x : Euc d ↦
      ∫ y, Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I) ∂ν) ν :=
    Integrable.of_bound ((Continuous.stronglyMeasurable (by fun_prop) :
      StronglyMeasurable (fun p : Euc d × Euc d ↦
        Complex.exp ((⟪p.1 - p.2, u⟫ : ℂ) * Complex.I))).integral_prod_right').aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ (norm_integral_le_integral_norm _).trans_eq (by
        simp [Complex.norm_exp_ofReal_mul_I]))
  have hnorm_sq : ‖charFun ν u‖ ^ 2 = ∫ x, ∫ y, Real.cos ⟪x - y, u⟫ ∂ν ∂ν := by
    have hre := congrArg Complex.re hprod; simp only [Complex.ofReal_re] at hre
    rw [hre, show (∫ x, ∫ y, Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I) ∂ν ∂ν).re =
        ∫ x, (∫ y, Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I) ∂ν).re ∂ν by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_out).symm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [show (∫ y, Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I) ∂ν).re =
        ∫ y, (Complex.exp ((⟪x - y, u⟫ : ℂ) * Complex.I)).re ∂ν by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hint_in x)).symm]
    exact integral_congr_ae (ae_of_all _ fun y ↦ cexp_mul_I_re _)
  have hint_cos : Integrable (fun x : Euc d ↦ ∫ y, Real.cos ⟪x - y, u⟫ ∂ν) ν :=
    Integrable.of_bound ((Continuous.stronglyMeasurable (by fun_prop) :
      StronglyMeasurable (fun p : Euc d × Euc d ↦ Real.cos ⟪p.1 - p.2, u⟫)).integral_prod_right'
      ).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦
        (norm_integral_le_integral_norm _).trans <| (integral_mono
          (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
            simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _))
          (integrable_const _) (fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
        ).trans_eq (by simp))
  rw [hnorm_sq, show (1 : ℝ) - ∫ x, ∫ y, Real.cos ⟪x - y, u⟫ ∂ν ∂ν =
      ∫ x, ((1 : ℝ) - ∫ y, Real.cos ⟪x - y, u⟫ ∂ν) ∂ν by
    rw [integral_sub (integrable_const _) hint_cos, integral_const]; simp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hc : Integrable (fun y : Euc d ↦ Real.cos ⟪x - y, u⟫) ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const _) hc, integral_const]; simp

private lemma sum_one_sub_norm_sq_charFun_le {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → Euc d} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hind : ∀ n, iIndepFun (fun j : Fin (k n) ↦ X n j.1) (P n))
    (hXm : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    {R : ℝ} (hR : ∀ n, (P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      (Metric.closedBall 0 R)ᶜ ≤ 1 / 16)
    (hR1 : 1 ≤ R) (n : ℕ) {u : Euc d} (hu : ‖u‖ ≤ 1 / (8 * R)) :
    ∑ j ∈ Finset.range (k n), (1 - ‖charFun ((P n).map (X n j)) u‖ ^ 2) ≤ Real.log 2 := by
  let μn := (P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
  have hmS : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) (P n) :=
    Finset.aemeasurable_fun_sum _ fun j hj ↦ hXm n j (Finset.mem_range.mp hj)
  have : IsProbabilityMeasure μn := (Measure.isProbabilityMeasure_map_iff hmS).mpr inferInstance
  have hchar_sub : ‖charFun μn u - 1‖ ≤ 1 / 4 := by
    have hint_norm : Integrable (fun x : Euc d ↦ ‖Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1‖) μn :=
      ((integrable_cexp_sub_one μn 0 u).congr (ae_of_all _ fun _ ↦ by simp)).norm
    have hB : MeasurableSet (Metric.closedBall (0 : Euc d) R) :=
      Metric.isClosed_closedBall.measurableSet
    rw [charFun_apply, show (∫ x, Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) ∂μn) - 1 =
        ∫ x, (Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1) ∂μn by
      rw [integral_sub (integrable_cexp_inner μn u) (integrable_const _), integral_const]; simp]
    calc ‖∫ x, (Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1) ∂μn‖
        ≤ ∫ x, ‖Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1‖ ∂μn := norm_integral_le_integral_norm _
      _ = (∫ x in Metric.closedBall 0 R, ‖Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1‖ ∂μn) +
            ∫ x in (Metric.closedBall 0 R)ᶜ, ‖Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1‖ ∂μn :=
          (integral_add_compl hB hint_norm).symm
      _ ≤ (∫ _ in Metric.closedBall 0 R, (1 / 8 : ℝ) ∂μn) +
            ∫ _ in (Metric.closedBall 0 R)ᶜ, (2 : ℝ) ∂μn :=
          add_le_add (setIntegral_mono_on hint_norm.integrableOn integrableOn_const hB fun x hx ↦ by
            simp only [Metric.mem_closedBall, dist_zero_right] at hx
            calc ‖Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) - 1‖ ≤ |⟪x, u⟫| :=
                  norm_cexp_mul_I_sub_one_le _
              _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
              _ ≤ R * (1 / (8 * R)) := mul_le_mul hx hu (norm_nonneg _) (by positivity)
              _ = 1 / 8 := by field_simp [(by linarith : (0 : ℝ) < R).ne'])
            (setIntegral_mono_on hint_norm.integrableOn integrableOn_const hB.compl fun _ _ ↦
              norm_cexp_mul_I_sub_one_le_two _)
      _ = (1 / 8 : ℝ) * μn.real (Metric.closedBall 0 R) +
            2 * μn.real (Metric.closedBall 0 R)ᶜ := by simp [smul_eq_mul, mul_comm]
      _ ≤ (1 / 8 : ℝ) * 1 + 2 * (1 / 16 : ℝ) := by
          have hm1 : μn.real (Metric.closedBall 0 R) ≤ 1 := measureReal_le_one
          have hm2 : μn.real (Metric.closedBall 0 R)ᶜ ≤ 1 / 16 := by
            rw [measureReal_def]; simpa using ENNReal.toReal_mono (by norm_num) (hR n)
          linarith
      _ = 1 / 4 := by norm_num
  have hnorm_ge : (3 / 4 : ℝ) ≤ ‖charFun μn u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (charFun μn u)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hprod : charFun μn u = ∏ j ∈ Finset.range (k n), charFun ((P n).map (X n j)) u := by
    have hfin := (hind n).charFun_map_fun_sum_eq_prod (fun j : Fin (k n) ↦ hXm n j.1 j.2)
    have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) =
        (fun ω ↦ ∑ j : Fin (k n), X n j.1 ω) :=
      funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ X n j ω) (k n)).symm
    have hfin_u : charFun μn u = ∏ j : Fin (k n), charFun ((P n).map (X n j.1)) u := by
      rw [show μn = (P n).map (fun ω ↦ ∑ j : Fin (k n), X n j.1 ω) by rw [← hsum_eq]]
      simpa only [Finset.prod_apply] using congrFun hfin u
    exact hfin_u.trans (Fin.prod_univ_eq_prod_range (fun j ↦ charFun ((P n).map (X n j)) u) (k n))
  have hexp_le : (1 / 2 : ℝ) ≤
      Real.exp (-∑ j ∈ Finset.range (k n), (1 - ‖charFun ((P n).map (X n j)) u‖ ^ 2)) := by
    calc (1 / 2 : ℝ) ≤ ‖charFun μn u‖ ^ 2 := by nlinarith
      _ = ∏ j ∈ Finset.range (k n), ‖charFun ((P n).map (X n j)) u‖ ^ 2 := by
          rw [hprod, norm_prod, Finset.prod_pow]
      _ ≤ ∏ j ∈ Finset.range (k n), Real.exp (-(1 - ‖charFun ((P n).map (X n j)) u‖ ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
            (by ring : ‖charFun ((P n).map (X n j)) u‖ ^ 2 =
              -(1 - ‖charFun ((P n).map (X n j)) u‖ ^ 2) + 1).trans_le (Real.add_one_le_exp _)
      _ = Real.exp (-∑ j ∈ Finset.range (k n), (1 - ‖charFun ((P n).map (X n j)) u‖ ^ 2)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hlog := Real.log_le_log (by norm_num) hexp_le
  rw [Real.log_exp, one_div, Real.log_inv] at hlog; linarith

private lemma sum_integral_min_sq_sub_le {d : ℕ} (hd : 0 < d) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → Euc d} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hind : ∀ n, iIndepFun (fun j : Fin (k n) ↦ X n j.1) (P n))
    (hXm : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    {R : ℝ} (hR : ∀ n, (P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      (Metric.closedBall 0 R)ᶜ ≤ 1 / 16)
    (hR1 : 1 ≤ R) (n : ℕ) :
    ∑ j ∈ Finset.range (k n), ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2)
      ∂((P n).map (X n j)) ∂((P n).map (X n j)) ≤
      Real.log 2 * (64 * (d : ℝ) ^ 2 / (1 / (8 * R)) ^ 2) := by
  set r : ℝ := 1 / (8 * R)
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by rw [show r = 1 / (8 * R) from rfl, div_le_one (by positivity)]; linarith
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
  have hcoord : ∀ m : Fin d, ∑ j ∈ Finset.range (k n), ∫ p : Euc d × Euc d,
      (1 - Real.sinc (r * (p.1 m - p.2 m)))
      ∂(((P n).map (X n j)).prod ((P n).map (X n j))) ≤ Real.log 2 := fun m ↦ by
    have hsum_int : ∑ j ∈ Finset.range (k n), ∫ t in (0 : ℝ)..1,
        (1 - ‖charFun ((P n).map (X n j)) (t • EuclideanSpace.single m r)‖ ^ 2) ≤ Real.log 2 := by
      have hsf := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 1)
        (s := Finset.range (k n))
        (f := fun j t ↦
          1 - ‖charFun ((P n).map (X n j)) (t • EuclideanSpace.single m r)‖ ^ 2)
        fun j _ ↦ (continuous_const.sub ((continuous_charFun.comp
          (continuous_id.smul continuous_const)).norm.pow 2)).intervalIntegrable 0 1
      rw [← hsf]
      calc ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range (k n),
            (1 - ‖charFun ((P n).map (X n j)) (t • EuclideanSpace.single m r)‖ ^ 2)
          ≤ ∫ _ in (0 : ℝ)..1, Real.log 2 :=
            intervalIntegral.integral_mono_on zero_le_one
              (Continuous.intervalIntegrable (continuous_finsetSum _ fun j _ ↦
                continuous_const.sub ((continuous_charFun.comp
                  (continuous_id.smul continuous_const)).norm.pow 2)) _ _)
              intervalIntegrable_const
              fun t ht ↦ sum_one_sub_norm_sq_charFun_le hind hXm hR hR1 n <| by
                rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg ht.1, abs_of_pos hr_pos]
                exact mul_le_of_le_one_left hr_pos.le ht.2
        _ = Real.log 2 := by simp
    refine hsum_int.trans_eq' (Finset.sum_congr rfl fun j hj ↦ ?_)
    have : IsProbabilityMeasure ((P n).map (X n j)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm n j (Finset.mem_range.mp hj))).mpr inferInstance
    have hint_t : ∀ t : ℝ, Integrable (fun p : Euc d × Euc d ↦
        1 - Real.cos ⟪p.1 - p.2, t • EuclideanSpace.single m r⟫)
        (((P n).map (X n j)).prod ((P n).map (X n j))) := fun t ↦
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos ⟪p.1 - p.2, t • EuclideanSpace.single m r⟫])
    simp_rw [show ∀ t : ℝ, 1 - ‖charFun ((P n).map (X n j)) (t • EuclideanSpace.single m r)‖ ^ 2 =
        ∫ p : Euc d × Euc d, (1 - Real.cos ⟪p.1 - p.2, t • EuclideanSpace.single m r⟫)
          ∂(((P n).map (X n j)).prod ((P n).map (X n j))) from fun t ↦ by
      rw [one_sub_norm_sq_charFun_eq, integral_prod _ (hint_t t)]]
    have hswap : ∫ t in (0 : ℝ)..1, (∫ p : Euc d × Euc d,
        (1 - Real.cos ⟪p.1 - p.2, t • EuclideanSpace.single m r⟫)
          ∂(((P n).map (X n j)).prod ((P n).map (X n j)))) =
        ∫ p : Euc d × Euc d, (∫ t in (0 : ℝ)..1,
          (1 - Real.cos ⟪p.1 - p.2, t • EuclideanSpace.single m r⟫))
          ∂(((P n).map (X n j)).prod ((P n).map (X n j))) := by
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := ⟨by simp⟩
      exact intervalIntegral_integral_swap (Integrable.of_bound
        (by fun_prop : Continuous (fun q : ℝ × Euc d × Euc d ↦
          1 - Real.cos ⟪q.2.1 - q.2.2, q.1 • EuclideanSpace.single m r⟫)).aestronglyMeasurable 2
        (ae_of_all _ fun q ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos ⟪q.2.1 - q.2.2, q.1 • EuclideanSpace.single m r⟫]))
    rw [hswap]; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
    rw [one_sub_sinc_eq_integral]; congr 1; ext t
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
  have havg_le : ∑ j ∈ Finset.range (k n), ∫ p : Euc d × Euc d,
      ((1 / (d : ℝ)) * ∑ m : Fin d, (1 - Real.sinc (r * (p.1 m - p.2 m))))
      ∂(((P n).map (X n j)).prod ((P n).map (X n j))) ≤ Real.log 2 := by
    have hswap_m : ∀ j ∈ Finset.range (k n), ∫ p : Euc d × Euc d,
          ((1 / (d : ℝ)) * ∑ m : Fin d, (1 - Real.sinc (r * (p.1 m - p.2 m))))
          ∂(((P n).map (X n j)).prod ((P n).map (X n j))) =
        (1 / (d : ℝ)) * ∑ m : Fin d, ∫ p : Euc d × Euc d, (1 - Real.sinc (r * (p.1 m - p.2 m)))
          ∂(((P n).map (X n j)).prod ((P n).map (X n j))) := fun j hj ↦ by
      have : IsProbabilityMeasure ((P n).map (X n j)) :=
        (Measure.isProbabilityMeasure_map_iff (hXm n j (Finset.mem_range.mp hj))).mpr inferInstance
      rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
        Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one _))]
          linarith [Real.neg_one_le_sinc (r * (p.1 m - p.2 m))])]
    rw [Finset.sum_congr rfl hswap_m, ← Finset.mul_sum, Finset.sum_comm]
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    calc (1 / (d : ℝ)) * ∑ m : Fin d, ∑ j ∈ Finset.range (k n),
          ∫ p : Euc d × Euc d, (1 - Real.sinc (r * (p.1 m - p.2 m)))
            ∂(((P n).map (X n j)).prod ((P n).map (X n j)))
        ≤ (1 / (d : ℝ)) * ∑ _ : Fin d, Real.log 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hcoord m) (by positivity)
      _ = Real.log 2 := by simp [hdpos.ne']
  have hlow : (r ^ 2 / (64 * (d : ℝ) ^ 2)) * ∑ j ∈ Finset.range (k n),
      ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂((P n).map (X n j)) ∂((P n).map (X n j)) ≤
      ∑ j ∈ Finset.range (k n), ∫ p : Euc d × Euc d,
        ((1 / (d : ℝ)) * ∑ m : Fin d, (1 - Real.sinc (r * (p.1 m - p.2 m))))
        ∂(((P n).map (X n j)).prod ((P n).map (X n j))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have : IsProbabilityMeasure ((P n).map (X n j)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm n j (Finset.mem_range.mp hj))).mpr inferInstance
    have hint1 : Integrable (fun p : Euc d × Euc d ↦ min (1 : ℝ) (‖p.1 - p.2‖ ^ 2))
        (((P n).map (X n j)).prod ((P n).map (X n j))) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _)
    have hint2 : Integrable (fun p : Euc d × Euc d ↦
        (1 / (d : ℝ)) * ∑ m : Fin d, (1 - Real.sinc (r * (p.1 m - p.2 m))))
        (((P n).map (X n j)).prod ((P n).map (X n j))) :=
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.sinc_le_one _)))]
        calc _ ≤ (1 / (d : ℝ)) * ∑ _ : Fin d, (2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ by
                linarith [Real.neg_one_le_sinc (r * (p.1 m - p.2 m))]) (by positivity)
          _ = 2 := by simp [Nat.cast_ne_zero.mpr hd.ne'])
    rw [← integral_prod _ hint1, ← integral_const_mul]
    refine integral_mono (hint1.const_mul _) hint2 fun p ↦ ?_
    have hr_min : r ^ 2 * min (1 : ℝ) (‖p.1 - p.2‖ ^ 2) ≤ min (1 : ℝ) (‖r • (p.1 - p.2)‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
      by_cases h1 : ‖p.1 - p.2‖ ≤ 1
      · have hsq1 : ‖p.1 - p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.1 - p.2)]
        rw [min_eq_right hsq1]
        exact le_min (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r])
      · have hgt : 1 < ‖p.1 - p.2‖ := not_le.mp h1
        have hsq1 : 1 ≤ ‖p.1 - p.2‖ ^ 2 := by nlinarith
        rw [min_eq_left hsq1, mul_one]; exact le_min hr2_le1 (by nlinarith [sq_nonneg r])
    have havg := lower_bound_avg_sinc hd (r • (p.1 - p.2))
    simp_rw [PiLp.smul_apply, smul_eq_mul] at havg
    exact ((mul_le_mul_of_nonneg_left hr_min (by positivity)).trans_eq' (by ring)).trans havg
  have hc_pos : 0 < r ^ 2 / (64 * (d : ℝ) ^ 2) := by positivity
  exact ((le_div_iff₀' hc_pos).mpr (hlow.trans havg_le)).trans_eq (by
    field_simp [hc_pos.ne', hr_pos.ne', (Nat.cast_pos.mpr hd).ne'])

private lemma variance_trunc_id_eq {d : ℕ} (ν : Measure (Euc d)) [IsProbabilityMeasure ν] :
    let B : Set (Euc d) := Metric.closedBall 0 1
    let g : Euc d → Euc d := B.indicator id
    let a : Euc d := ∫ x in B, x ∂ν
    ∫ x, ∫ y, ‖g x - g y‖ ^ 2 ∂ν ∂ν = 2 * ∫ x, ‖g x - a‖ ^ 2 ∂ν := by
  intro B g a
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hgm : Measurable g := continuous_id.measurable.indicator hB
  have hg_bdd : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B
    · dsimp only [g, B] at hx ⊢; rw [Set.indicator_of_mem hx, id_eq]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    · simp [g, hx]
  have hint_g : Integrable g ν :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ hg_bdd)
  have hint_sub : Integrable (fun y ↦ g y - a) ν := hint_g.sub (integrable_const a)
  have hmean0 : ∫ y, (g y - a) ∂ν = 0 := by
    rw [integral_sub hint_g (integrable_const a), integral_const, integral_indicator hB]; simp [a]
  have hint_sq : Integrable (fun y ↦ ‖g y - a‖ ^ 2) ν :=
    Integrable.of_bound ((hgm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((1 + ‖a‖) ^ 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hg_bdd y) le_rfl)) 2)
  have hinner_eq :
      ∀ x, ∫ y, ‖g x - g y‖ ^ 2 ∂ν = ‖g x - a‖ ^ 2 + ∫ y, ‖g y - a‖ ^ 2 ∂ν := fun x ↦ by
    have hpt : ∀ y, ‖g x - g y‖ ^ 2 =
        ‖g x - a‖ ^ 2 - 2 * ⟪g x - a, g y - a⟫ + ‖g y - a‖ ^ 2 := fun y ↦ by
      rw [show g x - g y = (g x - a) - (g y - a) by abel, norm_sub_sq_real]
    have hint_c : Integrable (fun _ : Euc d ↦ ‖g x - a‖ ^ 2) ν := integrable_const _
    have hint_in : Integrable (fun y ↦ 2 * ⟪g x - a, g y - a⟫) ν :=
      ((innerSL ℝ (g x - a)).integrable_comp hint_sub).const_mul 2
    have hin0 : ∫ y, 2 * ⟪g x - a, g y - a⟫ ∂ν = 0 := by
      rw [integral_const_mul]; simp_rw [← innerSL_apply_apply (𝕜 := ℝ)]
      rw [(innerSL ℝ (g x - a)).integral_comp_comm hint_sub, innerSL_apply_apply, hmean0,
        inner_zero_right, mul_zero]
    have hsum := integral_add ((hint_c.sub hint_in :
      Integrable (fun y ↦ ‖g x - a‖ ^ 2 - 2 * ⟪g x - a, g y - a⟫) ν)) hint_sq
    have hsub := integral_sub hint_c hint_in
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsum hsub
    simp_rw [hpt]; rw [hsum, hsub, integral_const, hin0]; simp
  simp_rw [hinner_eq]; rw [integral_add hint_sq (integrable_const _), integral_const]; simp; ring

private lemma integral_min_sq_centered_le {d : ℕ} (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hquarter : 1 / 2 ≤ ν.real (Metric.closedBall 0 (1 / 4))) :
    let a : Euc d := ∫ x in Metric.closedBall 0 1, x ∂ν
    ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν ≤ 66 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν := by
  intro a
  have hint_in : ∀ x : Euc d, Integrable (fun y ↦ min (1 : ℝ) (‖x - y‖ ^ 2)) ν := fun x ↦
    (integrable_min_one_norm_sq ν x).congr (ae_of_all _ fun y ↦ by dsimp only; rw [norm_sub_rev])
  have hint_out : Integrable (fun x ↦ ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν) ν :=
    Integrable.of_bound ((Continuous.stronglyMeasurable (by fun_prop) :
      StronglyMeasurable (fun p : Euc d × Euc d ↦ min (1 : ℝ) (‖p.1 - p.2‖ ^ 2))
      ).integral_prod_right').aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _))]
      exact (integral_mono (hint_in x) (integrable_const _) fun _ ↦ min_le_left _ _).trans_eq
        (by simp))
  have hB4 : MeasurableSet (Metric.closedBall (0 : Euc d) (1 / 4)) :=
    Metric.isClosed_closedBall.measurableSet
  have hB2 : MeasurableSet (Metric.closedBall (0 : Euc d) (1 / 2)) :=
    Metric.isClosed_closedBall.measurableSet
  have hB1 : MeasurableSet (Metric.closedBall (0 : Euc d) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have htail_half : ν.real (Metric.closedBall 0 (1 / 2))ᶜ ≤
      32 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν := by
    have hpt_x : ∀ x ∈ (Metric.closedBall (0 : Euc d) (1 / 2))ᶜ,
        (1 / 32 : ℝ) ≤ ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν := fun x hx ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      calc (1 / 32 : ℝ) ≤ (1 / 16 : ℝ) * ν.real (Metric.closedBall 0 (1 / 4)) := by linarith
        _ = ∫ _ in Metric.closedBall 0 (1 / 4), (1 / 16 : ℝ) ∂ν := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.closedBall 0 (1 / 4), min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν :=
            setIntegral_mono_on integrableOn_const (hint_in x).integrableOn hB4 fun y hy ↦ by
              simp only [Metric.mem_closedBall, dist_zero_right] at hy
              have hxy : 1 / 4 < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
              exact le_min (by norm_num) (by nlinarith)
        _ ≤ ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν := setIntegral_le_integral (hint_in x)
            (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))
    have hlow : (1 / 32 : ℝ) * ν.real (Metric.closedBall 0 (1 / 2))ᶜ ≤
        ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν :=
      (by simp [smul_eq_mul, mul_comm] : (1 / 32 : ℝ) * ν.real (Metric.closedBall 0 (1 / 2))ᶜ =
        ∫ _ in (Metric.closedBall 0 (1 / 2))ᶜ, (1 / 32 : ℝ) ∂ν).trans_le <|
        (setIntegral_mono_on integrableOn_const hint_out.integrableOn hB2.compl hpt_x).trans
          (setIntegral_le_integral hint_out (ae_of_all _ fun _ ↦
            integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)))
    linarith
  have htail_one : ν.real (Metric.closedBall 0 1)ᶜ ≤
      32 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν :=
    (measureReal_mono (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall
      (by norm_num)))).trans htail_half
  let g : Euc d → Euc d := (Metric.closedBall 0 1).indicator id
  have hg_bdd : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) 1
    · dsimp only [g]; rw [Set.indicator_of_mem hx, id_eq]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    · simp [g, hx]
  have hgm : Measurable g := continuous_id.measurable.indicator hB1
  have hgxy_le : ∀ x y : Euc d, ‖g x - g y‖ ^ 2 ≤ 4 := fun x y ↦
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (g x) (g y)).trans
      (add_le_add (hg_bdd x) (hg_bdd y))) 2).trans (by norm_num)
  have hint_gxy : ∀ x, Integrable (fun y ↦ ‖g x - g y‖ ^ 2) ν := fun x ↦
    Integrable.of_bound ((measurable_const.sub hgm).norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgxy_le x y)
  let ind : Euc d → ℝ := (Metric.closedBall (0 : Euc d) 1)ᶜ.indicator fun _ ↦ (1 : ℝ)
  have hint_ind : Integrable ind ν := (integrable_const (1 : ℝ)).indicator hB1.compl
  have hvar_bound : ∫ x, ∫ y, ‖g x - g y‖ ^ 2 ∂ν ∂ν ≤
      68 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν := by
    have hpt : ∀ x y : Euc d, ‖g x - g y‖ ^ 2 ≤ 4 * min (1 : ℝ) (‖x - y‖ ^ 2) + ind x + ind y :=
      fun x y ↦ by
        have hnn0 : 0 ≤ 4 * min (1 : ℝ) (‖x - y‖ ^ 2) :=
          mul_nonneg (by norm_num) (le_min zero_le_one (sq_nonneg _))
        have hix : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hiy : 0 ≤ ind y := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        by_cases hx : x ∈ Metric.closedBall (0 : Euc d) 1 <;>
          by_cases hy : y ∈ Metric.closedBall (0 : Euc d) 1
        · have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by
            linarith [show ‖x‖ ≤ 1 by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
              show ‖y‖ ≤ 1 by simpa [Metric.mem_closedBall, dist_zero_right] using hy])
          have hm4 : ‖x - y‖ ^ 2 ≤ 4 * min (1 : ℝ) (‖x - y‖ ^ 2) := by
            rcases le_total ‖x - y‖ 1 with hle | hge
            · rw [min_eq_right (by nlinarith [norm_nonneg (x - y)])]; nlinarith [sq_nonneg ‖x - y‖]
            · rw [min_eq_left (by nlinarith)]; nlinarith
          dsimp only [g]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, id_eq, id_eq]
          linarith
        · have hy1 : ind y = 1 := Set.indicator_of_mem (Set.mem_compl hy) _
          dsimp only [g]
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, id_eq, sub_zero, hy1]
          have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          nlinarith [norm_nonneg x]
        · have hx1 : ind x = 1 := Set.indicator_of_mem (Set.mem_compl hx) _
          dsimp only [g]
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, id_eq, zero_sub, norm_neg, hx1]
          have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          nlinarith [norm_nonneg y]
        · dsimp only [g]
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, sub_self, norm_zero]
          linarith
    have hstep1 : ∀ x, ∫ y, ‖g x - g y‖ ^ 2 ∂ν ≤
        4 * (∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν) + ind x + ν.real (Metric.closedBall 0 1)ᶜ :=
      fun x ↦ by
        have ha1 := integral_add ((hint_in x).const_mul 4) (integrable_const (ind x))
        have ha2 := integral_add (((hint_in x).const_mul 4).add (integrable_const (ind x))) hint_ind
        dsimp only [Pi.add_apply] at ha1 ha2
        have hpt_eq : ∫ y, (4 * min (1 : ℝ) (‖x - y‖ ^ 2) + ind x + ind y) ∂ν =
            4 * (∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν) + ind x + ν.real (Metric.closedBall 0 1)ᶜ := by
          rw [ha2, ha1, integral_const_mul, integral_const, integral_indicator hB1.compl,
            setIntegral_const]
          simp [ind, smul_eq_mul]
        exact (integral_mono (hint_gxy x)
          ((((hint_in x).const_mul 4).add (integrable_const _)).add hint_ind) (hpt x)).trans_eq
          hpt_eq
    have hint_gxy_out : Integrable (fun x ↦ ∫ y, ‖g x - g y‖ ^ 2 ∂ν) ν :=
      Integrable.of_bound (((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).norm.pow_const
        2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 4
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (integral_mono (hint_gxy x) (integrable_const _) (hgxy_le x)).trans_eq (by simp))
    have hb1 := integral_add (hint_out.const_mul 4) hint_ind
    have hb2 := integral_add ((hint_out.const_mul 4).add hint_ind)
      (integrable_const (ν.real (Metric.closedBall 0 1)ᶜ))
    dsimp only [Pi.add_apply] at hb1 hb2
    calc ∫ x, ∫ y, ‖g x - g y‖ ^ 2 ∂ν ∂ν
        ≤ ∫ x, (4 * (∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν) + ind x +
            ν.real (Metric.closedBall 0 1)ᶜ) ∂ν :=
          integral_mono hint_gxy_out (((hint_out.const_mul 4).add hint_ind).add
            (integrable_const _)) hstep1
      _ = 4 * (∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν) +
            2 * ν.real (Metric.closedBall 0 1)ᶜ := by
          rw [hb2, hb1, integral_const_mul, integral_indicator hB1.compl, setIntegral_const,
            integral_const]
          simp [smul_eq_mul]; ring
      _ ≤ 68 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν := by linarith
  have hint_ga : Integrable (fun x ↦ ‖g x - a‖ ^ 2) ν :=
    Integrable.of_bound ((hgm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((1 + ‖a‖) ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hg_bdd x) le_rfl)) 2)
  have hB1_le : ∫ x in Metric.closedBall 0 1, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν ≤
      34 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν := by
    have h1 := setIntegral_mono_on (integrable_min_one_norm_sq ν a).integrableOn
      hint_ga.integrableOn hB1 fun x hx ↦ by
        rw [show g x = x from Set.indicator_of_mem hx _]; exact min_le_right _ _
    have h2 := setIntegral_le_integral (s := Metric.closedBall 0 1) hint_ga
      (ae_of_all _ fun _ ↦ sq_nonneg _)
    linarith [(variance_trunc_id_eq ν).symm.trans_le hvar_bound]
  have hB1c_le : ∫ x in (Metric.closedBall 0 1)ᶜ, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν ≤
      32 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂ν ∂ν :=
    (setIntegral_mono_on (integrable_min_one_norm_sq ν a).integrableOn integrableOn_const
      hB1.compl fun _ _ ↦ min_le_left _ _).trans_eq (by simp) |>.trans htail_one
  rw [← integral_add_compl hB1 (integrable_min_one_norm_sq ν a)]; linarith

private lemma norm_charFun_centered_sub_one_le {d : ℕ} (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] {a : Euc d} (ha_def : a = ∫ x in Metric.closedBall 0 1, x ∂ν)
    (ha : ‖a‖ ≤ 1 / 2) (u : Euc d) :
    ‖charFun (ν.map fun x ↦ x - a) u - 1‖ ≤
      (12 * ‖u‖ ^ 2 + 4 * ‖u‖ + 8) * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by
  have hB : MeasurableSet (Metric.closedBall (0 : Euc d) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hint_f := integrable_cexp_sub_one ν a u
  have hint_min := integrable_min_one_norm_sq ν a
  have htail : ν.real (Metric.closedBall 0 1)ᶜ ≤ 4 * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by
    calc ν.real (Metric.closedBall 0 1)ᶜ
        = 4 * ∫ _ in (Metric.closedBall 0 1)ᶜ, (1 / 4 : ℝ) ∂ν := by simp [smul_eq_mul]; ring
      _ ≤ 4 * ∫ x in (Metric.closedBall 0 1)ᶜ, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on integrableOn_const hint_min.integrableOn
            hB.compl fun x hx ↦ by
              simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
              have hxa : 1 / 2 < ‖x - a‖ := by linarith [norm_sub_norm_le x a]
              exact le_min (by norm_num) (by nlinarith)) (by norm_num)
      _ ≤ 4 * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_min
            (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))) (by norm_num)
  have hBc_norm : ‖∫ x in (Metric.closedBall 0 1)ᶜ,
      (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ∂ν‖ ≤
      8 * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hint_f.norm.integrableOn integrableOn_const hB.compl
        fun _ _ ↦ norm_cexp_mul_I_sub_one_le_two _).trans <| by
        simp only [setIntegral_const, smul_eq_mul]; linarith
  have hint_id_B : IntegrableOn (fun x : Euc d ↦ x) (Metric.closedBall 0 1) ν :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem hB fun x hx ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hlin_B : ∫ x in Metric.closedBall 0 1, (((⟪x - a, u⟫ : ℝ) : ℂ) * Complex.I) ∂ν =
      (((ν.real (Metric.closedBall 0 1)ᶜ * ⟪a, u⟫ : ℝ) : ℂ) * Complex.I) := by
    have hvec : ∫ x in Metric.closedBall 0 1, (x - a) ∂ν = ν.real (Metric.closedBall 0 1)ᶜ • a := by
      rw [integral_sub hint_id_B integrableOn_const, setIntegral_const, ← ha_def]
      have hprob := measureReal_closedBall_add_compl ν 1
      rw [show a - ν.real (Metric.closedBall 0 1) • a = (1 - ν.real (Metric.closedBall 0 1)) • a by
        rw [sub_smul, one_smul], show 1 - ν.real (Metric.closedBall 0 1) =
        ν.real (Metric.closedBall 0 1)ᶜ by linarith]
    have hL := (innerSL ℝ u).integral_comp_comm (hint_id_B.sub integrableOn_const)
    have hL' : ∫ x in Metric.closedBall 0 1, ⟪u, x - a⟫ ∂ν =
        ν.real (Metric.closedBall 0 1)ᶜ * ⟪u, a⟫ := by
      simpa only [Function.comp_def, innerSL_apply_apply, Pi.sub_apply, hvec,
        real_inner_smul_right] using hL
    have hinner_B : ∫ x in Metric.closedBall 0 1, ⟪x - a, u⟫ ∂ν =
        ν.real (Metric.closedBall 0 1)ᶜ * ⟪a, u⟫ := by
      rw [show (fun x ↦ ⟪x - a, u⟫) = fun x ↦ ⟪u, x - a⟫ from funext fun _ ↦ real_inner_comm _ _,
        hL', real_inner_comm a u]
    rw [integral_mul_const, integral_complex_ofReal, hinner_B]
  have hint_lin_B : IntegrableOn (fun x : Euc d ↦ (⟪x - a, u⟫ : ℂ) * Complex.I)
      (Metric.closedBall 0 1) ν :=
    Integrable.of_bound ((by fun_prop : Continuous fun x : Euc d ↦
        (⟪x - a, u⟫ : ℂ) * Complex.I).aestronglyMeasurable) ((1 + ‖a‖) * ‖u‖)
      (ae_restrict_of_forall_mem hB fun x hx ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right] at hx
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_sub_le x a).trans (by linarith)) (norm_nonneg u)))
  have hB_norm : ‖∫ x in Metric.closedBall 0 1,
      (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ∂ν‖ ≤
      (12 * ‖u‖ ^ 2 + 4 * ‖u‖) * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by
    have hsplit_B := integral_add (hint_f.integrableOn.sub hint_lin_B) hint_lin_B
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsplit_B
    have heq_B : ∫ x in Metric.closedBall 0 1, (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ∂ν =
        (∫ x in Metric.closedBall 0 1,
          (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1 - (⟪x - a, u⟫ : ℂ) * Complex.I) ∂ν) +
        ∫ x in Metric.closedBall 0 1, ((⟪x - a, u⟫ : ℂ) * Complex.I) ∂ν := by
      rw [← hsplit_B]; refine setIntegral_congr_fun hB fun x _ ↦ ?_; ring
    rw [heq_B, hlin_B]
    have hq_le : ‖∫ x in Metric.closedBall 0 1,
        (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1 - (⟪x - a, u⟫ : ℂ) * Complex.I) ∂ν‖ ≤
        12 * ‖u‖ ^ 2 * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by
      refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
        (hint_f.integrableOn.sub hint_lin_B).norm (hint_min.const_mul _).integrableOn hB
        fun x hx ↦ ?_).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_min (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _)))
          (by positivity)))
      simp only [Metric.mem_closedBall, dist_zero_right] at hx
      have hxa2 : ‖x - a‖ ≤ 2 := (norm_sub_le x a).trans (by linarith)
      have hm4 : ‖x - a‖ ^ 2 ≤ 4 * min (1 : ℝ) (‖x - a‖ ^ 2) := by
        rcases le_total ‖x - a‖ 1 with hle | hge
        · rw [min_eq_right (by nlinarith [norm_nonneg (x - a)])]; nlinarith [sq_nonneg ‖x - a‖]
        · rw [min_eq_left (by nlinarith)]; nlinarith
      have hcs : ⟪x - a, u⟫ ^ 2 ≤ ‖x - a‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      calc ‖Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1 - (⟪x - a, u⟫ : ℂ) * Complex.I‖
          ≤ 3 * ⟪x - a, u⟫ ^ 2 := norm_cexp_mul_I_sub_one_sub_le _
        _ ≤ 3 * ((4 * min (1 : ℝ) (‖x - a‖ ^ 2)) * ‖u‖ ^ 2) := by nlinarith [sq_nonneg ‖u‖]
        _ = (12 * ‖u‖ ^ 2) * min (1 : ℝ) (‖x - a‖ ^ 2) := by ring
    have hl_le : ‖(((ν.real (Metric.closedBall 0 1)ᶜ * ⟪a, u⟫ : ℝ) : ℂ) * Complex.I)‖ ≤
        4 * ‖u‖ * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg]
      calc ν.real (Metric.closedBall 0 1)ᶜ * |⟪a, u⟫|
          ≤ ν.real (Metric.closedBall 0 1)ᶜ * (‖a‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a u) measureReal_nonneg
        _ ≤ (4 * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν) * (1 * ‖u‖) := by gcongr; linarith
        _ = 4 * ‖u‖ * ∫ x, min (1 : ℝ) (‖x - a‖ ^ 2) ∂ν := by ring
    exact (norm_add_le _ _).trans ((add_le_add hq_le hl_le).trans_eq (by ring))
  rw [charFun_sub_const_sub_one_eq, ← integral_add_compl hB hint_f]
  exact (norm_add_le _ _).trans ((add_le_add hB_norm hBc_norm).trans_eq (by ring))

private lemma max_truncated_mean_tendsto_zero {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → Euc d} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hXm : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n)) (hnull : IsInfinitesimalArray X k P) :
    Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      fun j ↦ ‖∫ x in Metric.closedBall 0 1, x ∂((P n).map (X n j))‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
  filter_upwards [(hnull δ hδ).eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((Finset.fold_max_le _).mp le_rfl).1,
    Finset.fold_max_lt]
  refine ⟨hε, fun j hj ↦ ?_⟩
  have hjlt := Finset.mem_range.mp hj
  have : IsProbabilityMeasure ((P n).map (X n j)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm n j hjlt)).mpr inferInstance
  have hB1 : MeasurableSet (Metric.closedBall (0 : Euc d) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hBδ : MeasurableSet (Metric.closedBall (0 : Euc d) δ) :=
    Metric.isClosed_closedBall.measurableSet
  have hsub : Metric.closedBall (0 : Euc d) δ ⊆ Metric.closedBall 0 1 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hint1 : IntegrableOn (fun x : Euc d ↦ ‖x‖) (Metric.closedBall 0 1) ((P n).map (X n j)) :=
    Integrable.of_bound continuous_norm.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem hB1 fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
          using hx)
  have htail : ((P n).map (X n j)).real (Metric.closedBall 0 δ)ᶜ =
      (P n).real {ω | δ < ‖X n j ω‖} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply₀ (hXm n j hjlt) hBδ.compl.nullMeasurableSet]
    congr 2; ext ω; simp [Metric.mem_closedBall, dist_zero_right]
  have ha_le : ‖∫ x in Metric.closedBall 0 1, x ∂((P n).map (X n j))‖ ≤
      δ + (P n).real {ω | δ < ‖X n j ω‖} := by
    calc ‖∫ x in Metric.closedBall 0 1, x ∂((P n).map (X n j))‖
        ≤ ∫ x in Metric.closedBall 0 1, ‖x‖ ∂((P n).map (X n j)) := norm_integral_le_integral_norm _
      _ = (∫ x in Metric.closedBall 0 δ, ‖x‖ ∂((P n).map (X n j))) +
            ∫ x in Metric.closedBall 0 1 \ Metric.closedBall 0 δ, ‖x‖ ∂((P n).map (X n j)) := by
          rw [← setIntegral_union disjoint_sdiff_self_right (hB1.diff hBδ)
            (hint1.mono_set hsub) (hint1.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub]
      _ ≤ (∫ _ in Metric.closedBall 0 δ, δ ∂((P n).map (X n j))) +
            ∫ _ in Metric.closedBall 0 1 \ Metric.closedBall 0 δ, (1 : ℝ) ∂((P n).map (X n j)) :=
          add_le_add (setIntegral_mono_on (hint1.mono_set hsub) integrableOn_const hBδ fun x hx ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx)
            (setIntegral_mono_on (hint1.mono_set Set.sdiff_subset) integrableOn_const
              (hB1.diff hBδ) fun x hx ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      _ = ((P n).map (X n j)).real (Metric.closedBall 0 δ) * δ +
            ((P n).map (X n j)).real (Metric.closedBall 0 1 \ Metric.closedBall 0 δ) := by
          simp only [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ 1 * δ + ((P n).map (X n j)).real (Metric.closedBall 0 δ)ᶜ :=
          add_le_add (mul_le_mul_of_nonneg_right measureReal_le_one hδ.le)
            (measureReal_mono fun _ hx ↦ hx.2)
      _ = δ + (P n).real {ω | δ < ‖X n j ω‖} := by rw [one_mul, htail]
  have hfold_j : (P n).real {ω | δ < ‖X n j ω‖} < ε / 2 := ((Finset.fold_max_lt _).mp hn).2 j hj
  linarith [min_le_right (1 : ℝ) (ε / 2)]

private lemma max_centered_charFun_sub_one_tendsto_zero {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → Euc d} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hXm : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hnull : IsInfinitesimalArray X k P) (u : Euc d) :
    Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) fun j ↦
      ‖charFun (((P n).map (X n j)).map fun x ↦
        x - ∫ z in Metric.closedBall 0 1, z ∂((P n).map (X n j))) u - 1‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  set δ : ℝ := η / (4 * (‖u‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have ha_tend := max_truncated_mean_tendsto_zero hXm hnull
  filter_upwards [(hnull (δ / 2) (half_pos hδ_pos)).eventually (gt_mem_nhds (by positivity :
    0 < η / 4)), ha_tend.eventually (gt_mem_nhds (half_pos hδ_pos))] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((Finset.fold_max_le _).mp le_rfl).1,
    Finset.fold_max_lt]
  refine ⟨hη, fun j hj ↦ ?_⟩
  have hjlt := Finset.mem_range.mp hj
  let μij := (P n).map (X n j); let a := ∫ z in Metric.closedBall 0 1, z ∂μij
  have : IsProbabilityMeasure μij :=
    (Measure.isProbabilityMeasure_map_iff (hXm n j hjlt)).mpr inferInstance
  have haj : ‖a‖ < δ / 2 := ((Finset.fold_max_lt _).mp hn2).2 j hj
  have hBδ : MeasurableSet (Metric.closedBall (0 : Euc d) (δ / 2)) :=
    Metric.isClosed_closedBall.measurableSet
  have htailj : μij.real (Metric.closedBall 0 (δ / 2))ᶜ < η / 4 := by
    rw [measureReal_def, Measure.map_apply₀ (hXm n j hjlt) hBδ.compl.nullMeasurableSet]
    have heq : X n j ⁻¹' (Metric.closedBall 0 (δ / 2))ᶜ = {ω | δ / 2 < ‖X n j ω‖} := by
      ext ω; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq, ← measureReal_def]; exact ((Finset.fold_max_lt _).mp hn1).2 j hj
  have hint_norm := (integrable_cexp_sub_one μij a u).norm
  have hbound : ‖charFun (μij.map fun x ↦ x - a) u - 1‖ ≤
      (η / 4) * μij.real (Metric.closedBall 0 (δ / 2)) +
      2 * μij.real (Metric.closedBall 0 (δ / 2))ᶜ := by
    rw [charFun_sub_const_sub_one_eq]
    calc ‖∫ x, (Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1) ∂μij‖
        ≤ ∫ x, ‖Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1‖ ∂μij :=
          norm_integral_le_integral_norm _
      _ = (∫ x in Metric.closedBall 0 (δ / 2),
            ‖Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1‖ ∂μij)
          + ∫ x in (Metric.closedBall 0 (δ / 2))ᶜ,
              ‖Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1‖ ∂μij :=
          (integral_add_compl hBδ hint_norm).symm
      _ ≤ (∫ _ in Metric.closedBall 0 (δ / 2), (η / 4 : ℝ) ∂μij) +
          ∫ _ in (Metric.closedBall 0 (δ / 2))ᶜ, (2 : ℝ) ∂μij :=
          add_le_add
            (setIntegral_mono_on hint_norm.integrableOn integrableOn_const hBδ fun x hx ↦ by
              simp only [Metric.mem_closedBall, dist_zero_right] at hx
              calc ‖Complex.exp ((⟪x - a, u⟫ : ℂ) * Complex.I) - 1‖ ≤ |⟪x - a, u⟫| :=
                    norm_cexp_mul_I_sub_one_le _
                _ ≤ ‖x - a‖ * ‖u‖ := abs_real_inner_le_norm _ _
                _ ≤ (‖x‖ + ‖a‖) * ‖u‖ :=
                    mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
                _ ≤ δ * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
                _ ≤ δ * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
                _ = η / 4 := by dsimp only [δ]; field_simp [(by positivity : 0 < ‖u‖ + 1).ne'])
            (setIntegral_mono_on hint_norm.integrableOn integrableOn_const hBδ.compl fun _ _ ↦
              norm_cexp_mul_I_sub_one_le_two _)
      _ = (η / 4) * μij.real (Metric.closedBall 0 (δ / 2)) +
          2 * μij.real (Metric.closedBall 0 (δ / 2))ᶜ := by simp [smul_eq_mul, mul_comm]
  have hm1 : μij.real (Metric.closedBall 0 (δ / 2)) ≤ 1 := measureReal_le_one
  nlinarith

/-- **Bavli–Khintchine–Gnedenko–Kolmogorov null-array theorem** (finite rows): if row sums of a
row-wise independent infinitesimal triangular array converge in distribution to $S_0$, then the
limit law $P_0 \circ S_0^{-1}$ is infinitely divisible. -/
theorem isInfinitelyDivisible_of_isInfinitesimalArray {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hind : ∀ n, iIndepFun (fun j : Fin (k n) ↦ X n j.1) (P n))
    (hXm : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hnull : IsInfinitesimalArray X k P)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {S₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hS₀ : AEMeasurable S₀ P₀)
    (hdist : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      atTop S₀ P P₀) : IsInfinitelyDivisible (P₀.map S₀) := by
  have : IsProbabilityMeasure (P₀.map S₀) :=
    (Measure.isProbabilityMeasure_map_iff hS₀).mpr inferInstance
  by_cases hd : d = 0
  · subst hd
    exact (Measure.ext_of_charFun (funext fun u ↦ by
      rw [Subsingleton.elim u 0, charFun_zero, charFun_zero, probReal_univ, probReal_univ]) :
      P₀.map S₀ = Measure.dirac 0) ▸ isInfinitelyDivisible_dirac_zero
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let μ : ℕ → Measure (Euc d) := fun n ↦ (P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
  let μ₀ : Measure (Euc d) := P₀.map S₀
  let μij : (n : ℕ) → ℕ → Measure (Euc d) := fun n j ↦ (P n).map (X n j)
  have hprob_μ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (Finset.aemeasurable_fun_sum _ fun j hj ↦
      hXm n j (Finset.mem_range.mp hj))).mpr inferInstance
  have htend : ∀ u, Tendsto (fun n ↦ charFun (μ n) u) atTop (𝓝 (charFun μ₀ u)) :=
    fun u ↦ hdist.tendsto_charFun u
  obtain ⟨K, hKc, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt htend)
    (1 / 16 : ℝ≥0∞) (by norm_num)
  obtain ⟨R₀, hKR₀⟩ := hKc.isBounded.subset_closedBall (0 : Euc d)
  set R : ℝ := max R₀ 1
  have hR : ∀ n, μ n (Metric.closedBall 0 R)ᶜ ≤ 1 / 16 := fun n ↦
    (measure_mono (Set.compl_subset_compl.mpr (hKR₀.trans
      (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))))).trans (hKm _ ⟨n, rfl⟩)
  set C₀ : ℝ := Real.log 2 * (64 * (d : ℝ) ^ 2 / (1 / (8 * R)) ^ 2)
  have hC₀ : ∀ n, ∑ j ∈ Finset.range (k n), ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2)
      ∂(μij n j) ∂(μij n j) ≤ C₀ :=
    fun n ↦ sum_integral_min_sq_sub_le hdpos hind hXm hR (le_max_right _ _) n
  let a : ℕ → ℕ → Euc d := fun n j ↦ ∫ x in Metric.closedBall 0 1, x ∂(μij n j)
  have hprob_ij : ∀ n j, j < k n → IsProbabilityMeasure (μij n j) := fun n j hj ↦
    (Measure.isProbabilityMeasure_map_iff (hXm n j hj)).mpr inferInstance
  have hev_a : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k n), ‖a n j‖ ≤ 1 / 2 :=
    ((max_truncated_mean_tendsto_zero hXm hnull).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn j hj ↦
        ((Finset.fold_max_le _).mp hn.le).2 j hj
  have hev_q : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k n),
      1 / 2 ≤ (μij n j).real (Metric.closedBall 0 (1 / 4)) := by
    filter_upwards [(hnull (1 / 4) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn j hj
    have hjlt := Finset.mem_range.mp hj
    have : IsProbabilityMeasure (μij n j) := hprob_ij n j hjlt
    have hB : MeasurableSet (Metric.closedBall (0 : Euc d) (1 / 4)) :=
      Metric.isClosed_closedBall.measurableSet
    have htail : (μij n j).real (Metric.closedBall 0 (1 / 4))ᶜ ≤ 1 / 2 := by
      rw [measureReal_def, Measure.map_apply₀ (hXm n j hjlt) hB.compl.nullMeasurableSet]
      have heq : X n j ⁻¹' (Metric.closedBall 0 (1 / 4))ᶜ = {ω | 1 / 4 < ‖X n j ω‖} := by
        ext ω; simp [Metric.mem_closedBall, dist_zero_right]
      rw [heq, ← measureReal_def]; exact ((Finset.fold_max_le _).mp hn.le).2 j hj
    linarith [measureReal_closedBall_add_compl (μij n j) (1 / 4)]
  let νij : ℕ → ℕ → Measure (Euc d) := fun n j ↦ (μij n j).map fun x ↦ x - a n j
  let A : ℕ → Euc d := fun n ↦ ∑ j ∈ Finset.range (k n), a n j
  let νn : ℕ → Measure (Euc d) :=
    fun n ↦ (∑ j ∈ Finset.range (k n), νij n j).restrict {(0 : Euc d)}ᶜ
  let lam : ℕ → Measure (Euc d) :=
    fun n ↦ multivariateGaussian (A n) 0 ∗ compoundPoissonSemigroup (νn n) 1
  have hprob_ν : ∀ n j, j ∈ Finset.range (k n) → IsProbabilityMeasure (νij n j) := fun n j hj ↦
    have := hprob_ij n j (Finset.mem_range.mp hj)
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hlam_id : ∀ n, IsInfinitelyDivisible (lam n) := fun n ↦ by
    have := isFiniteMeasure_finsetSum (Finset.range (k n)) (νij n) fun j hj ↦
      have := hprob_ν n j hj; inferInstance
    have h0 : (νn n) {0} = 0 := by
      rw [Measure.restrict_apply isClosed_singleton.measurableSet, Set.inter_compl_self,
        measure_empty]
    exact (isInfinitelyDivisible_multivariateGaussian (A n) Matrix.PosSemidef.zero).conv
      (isPureJumpInfDiv_compoundPoisson (νn n) h0).isInfinitelyDivisible
  have hlam_char : ∀ n u, charFun (lam n) u = ∏ j ∈ Finset.range (k n),
      (Complex.exp ((⟪a n j, u⟫ : ℂ) * Complex.I) * Complex.exp (charFun (νij n j) u - 1)) :=
    fun n u ↦ by
      have := isFiniteMeasure_finsetSum (Finset.range (k n)) (νij n) fun j hj ↦
        have := hprob_ν n j hj; inferInstance
      have hexp_sum : ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂(νn n) =
          ∑ j ∈ Finset.range (k n), (charFun (νij n j) u - 1) := by
        have hint : Integrable (fun z : Euc d ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1)
            (∑ j ∈ Finset.range (k n), νij n j) := (integrable_cexp_sub_one _ 0 u).congr
          (ae_of_all _ fun _ ↦ by simp)
        have hc := integral_add_compl (s := {(0 : Euc d)}) isClosed_singleton.measurableSet hint
        rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]; simp, zero_add] at hc
        change ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂(νn n) = _
        rw [hc, integral_finsetSum_measure fun j hj ↦
          have := hprob_ν n j hj
          (integrable_cexp_sub_one _ 0 u).congr (ae_of_all _ fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := hprob_ν n j hj
        rw [charFun_apply, integral_sub (integrable_cexp_inner _ u) (integrable_const _)]; simp
      change charFun (multivariateGaussian (A n) 0 ∗ compoundPoissonSemigroup (νn n) 1) u = _
      rw [charFun_conv, charFun_multivariateGaussian Matrix.PosSemidef.zero,
        charFun_compoundPoissonSemigroup (νn n) 1 u, hexp_sum]
      simp only [Matrix.zero_mulVec, dotProduct_zero, NNReal.coe_one, Complex.ofReal_one, one_mul,
        Complex.ofReal_zero, zero_div, sub_zero]
      rw [real_inner_comm (A n) u, ← Complex.exp_add, Finset.prod_mul_distrib, ← Complex.exp_sum,
        ← Complex.exp_sum, ← Complex.exp_add]
      congr 1; simp only [A, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
  have hμ_char : ∀ n u, charFun (μ n) u = ∏ j ∈ Finset.range (k n),
      (Complex.exp ((⟪a n j, u⟫ : ℂ) * Complex.I) * charFun (νij n j) u) := fun n u ↦ by
    have hfin := (hind n).charFun_map_fun_sum_eq_prod (fun j : Fin (k n) ↦ hXm n j.1 j.2)
    have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) =
        (fun ω ↦ ∑ j : Fin (k n), X n j.1 ω) :=
      funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ X n j ω) (k n)).symm
    have hfin1 : charFun ((P n).map (fun ω ↦ ∑ j : Fin (k n), X n j.1 ω)) u =
        ∏ j : Fin (k n), charFun ((P n).map (X n j.1)) u := by
      simpa only [Finset.prod_apply] using congrFun hfin u
    have hfin_u : charFun (μ n) u = ∏ j ∈ Finset.range (k n), charFun (μij n j) u := by
      rw [show μ n = (P n).map (fun ω ↦ ∑ j : Fin (k n), X n j.1 ω) by rw [← hsum_eq]]
      exact hfin1.trans (Fin.prod_univ_eq_prod_range (fun j ↦ charFun (μij n j) u) (k n))
    rw [hfin_u]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hshift : charFun (νij n j) u =
        charFun (μij n j) u * Complex.exp (-((⟪a n j, u⟫ : ℂ) * Complex.I)) := by
      simpa [νij, sub_eq_add_neg, inner_neg_left] using charFun_map_add_const (-a n j) u
    rw [hshift, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hlam_tend : ∀ u, Tendsto (fun n ↦ charFun (lam n) u) atTop (𝓝 (charFun μ₀ u)) := fun u ↦ by
    suffices hdiff : Tendsto (fun n ↦ charFun (lam n) u - charFun (μ n) u) atTop (𝓝 0) by
      simpa using hdiff.add (htend u)
    set Cu : ℝ := 12 * ‖u‖ ^ 2 + 4 * ‖u‖ + 8
    have hCu_pos : 0 < Cu := by positivity
    have hC₀_nonneg : 0 ≤ C₀ := le_trans (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)) (hC₀ 0)
    rw [Metric.tendsto_nhds]; intro ε hε
    have hev_max := (max_centered_charFun_sub_one_tendsto_zero hXm hnull u).eventually
      (gt_mem_nhds (lt_min zero_lt_one (div_pos hε (by positivity : 0 < Cu * (66 * C₀) + 1))))
    filter_upwards [hev_a, hev_q, hev_max] with n hna hnq hnmax
    rw [dist_zero_right]
    have h_bdd_lam : ∀ j ∈ Finset.range (k n), ‖Complex.exp ((⟪a n j, u⟫ : ℂ) * Complex.I) *
        Complex.exp (charFun (νij n j) u - 1)‖ ≤ 1 := fun j hj ↦ by
      have := hprob_ν n j hj
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Real.exp_le_one_iff,
        Complex.sub_re, Complex.one_re, sub_nonpos, charFun_apply,
        show (∫ z, Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) ∂(νij n j)).re =
          ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)).re ∂(νij n j) by
          simpa only [Complex.reCLM_apply] using
            (Complex.reCLM.integral_comp_comm (integrable_cexp_inner _ u)).symm]
      calc ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)).re ∂(νij n j)
          ≤ ∫ _ : Euc d, (1 : ℝ) ∂(νij n j) :=
            integral_mono (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
              rw [cexp_mul_I_re, Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
              (integrable_const _) fun z ↦ (cexp_mul_I_re _).trans_le (Real.cos_le_one _)
        _ = 1 := by simp
    have h_bdd_μ : ∀ j ∈ Finset.range (k n), ‖Complex.exp ((⟪a n j, u⟫ : ℂ) * Complex.I) *
        charFun (νij n j) u‖ ≤ 1 := fun j hj ↦ by
      have := hprob_ν n j hj; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_charFun_le_one u
    have hprod_diff : ‖charFun (lam n) u - charFun (μ n) u‖ ≤
        ∑ j ∈ Finset.range (k n), ‖charFun (νij n j) u - 1‖ ^ 2 := by
      rw [hlam_char, hμ_char]
      refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub _ h_bdd_lam h_bdd_μ).trans
        (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        show Complex.exp (charFun (νij n j) u - 1) - charFun (νij n j) u =
          Complex.exp (charFun (νij n j) u - 1) - 1 - (charFun (νij n j) u - 1) by ring]
      exact Complex.norm_exp_sub_one_sub_id_le
        (((Finset.fold_max_le _).mp hnmax.le).2 j hj |>.trans (min_le_left _ _))
    have hsum_w : ∑ j ∈ Finset.range (k n), ‖charFun (νij n j) u - 1‖ ≤ Cu * (66 * C₀) := by
      calc ∑ j ∈ Finset.range (k n), ‖charFun (νij n j) u - 1‖
          ≤ ∑ j ∈ Finset.range (k n), Cu * ∫ x, min (1 : ℝ) (‖x - a n j‖ ^ 2) ∂(μij n j) :=
            Finset.sum_le_sum fun j hj ↦ by
              have := hprob_ij n j (Finset.mem_range.mp hj)
              exact norm_charFun_centered_sub_one_le (μij n j) rfl (hna j hj) u
        _ ≤ ∑ j ∈ Finset.range (k n),
              Cu * (66 * ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂(μij n j) ∂(μij n j)) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (by
              have := hprob_ij n j (Finset.mem_range.mp hj)
              exact integral_min_sq_centered_le (μij n j) (hnq j hj)) hCu_pos.le
        _ = Cu * (66 * ∑ j ∈ Finset.range (k n),
              ∫ x, ∫ y, min (1 : ℝ) (‖x - y‖ ^ 2) ∂(μij n j) ∂(μij n j)) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ Cu * (66 * C₀) := by gcongr; exact hC₀ n
    set M : ℝ := (Finset.range (k n)).fold max (0 : ℝ) fun j ↦ ‖charFun (νij n j) u - 1‖
    have hM_nonneg : 0 ≤ M := ((Finset.fold_max_le _).mp le_rfl).1
    have hM_lt : M < ε / (Cu * (66 * C₀) + 1) := lt_of_lt_of_le hnmax (min_le_right _ _)
    calc ‖charFun (lam n) u - charFun (μ n) u‖
        ≤ ∑ j ∈ Finset.range (k n), ‖charFun (νij n j) u - 1‖ ^ 2 := hprod_diff
      _ ≤ ∑ j ∈ Finset.range (k n), M * ‖charFun (νij n j) u - 1‖ :=
          Finset.sum_le_sum fun j hj ↦ by
            have hle : ‖charFun (νij n j) u - 1‖ ≤ M := ((Finset.fold_max_le M).mp le_rfl).2 j hj
            rw [sq]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = M * ∑ j ∈ Finset.range (k n), ‖charFun (νij n j) u - 1‖ := (Finset.mul_sum ..).symm
      _ ≤ M * (Cu * (66 * C₀) + 1) := mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      _ < (ε / (Cu * (66 * C₀) + 1)) * (Cu * (66 * C₀) + 1) :=
          mul_lt_mul_of_pos_right hM_lt (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  exact isInfinitelyDivisible_of_tendsto_charFun hlam_id hlam_tend

/-- **Bavli–Khintchine–Gnedenko–Kolmogorov null-array theorem** (countable rows): if each row $n$
consists of an independent sequence whose partial sums converge in probability to $S_n$, the array
satisfies uniform nullity $\sup_i P_n(\{\|X_{n,i}\| > \varepsilon\}) \to 0$, and $S_n \to S_0$ in
distribution, then $P_0 \circ S_0^{-1}$ is infinitely divisible. -/
theorem isInfinitelyDivisible_of_countable_nullArray {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
    {S : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (hind : ∀ n, iIndepFun (X n) (P n))
    (hXm : ∀ n i, AEMeasurable (X n i) (P n)) (hS : ∀ n, AEMeasurable (S n) (P n))
    (hconv : ∀ n, TendstoInMeasure (P n) (fun m ω ↦ ∑ i ∈ Finset.range m, X n i ω) atTop (S n))
    (hnull : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ⨆ i : ℕ, (P n).real {ω | ε < ‖X n i ω‖}) atTop (𝓝 0))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {S₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hS₀ : AEMeasurable S₀ P₀)
    (hdist : TendstoInDistribution S atTop S₀ P P₀) : IsInfinitelyDivisible (P₀.map S₀) := by
  have hk_ex : ∀ n : ℕ, ∃ m : ℕ, (P n).real {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤
      ‖(∑ i ∈ Finset.range m, X n i ω) - S n ω‖} ≤ (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    have htm := (tendstoInMeasure_iff_measureReal_norm.mp (hconv n))
      ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    exact ((htm.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < 1 / ((n : ℝ) + 1)))).mono fun _ hm ↦ hm.le).exists
  choose k hk using hk_ex
  have hind_k : ∀ n, iIndepFun (fun j : Fin (k n) ↦ X n j.1) (P n) := fun n ↦
    (hind n).precomp Fin.val_injective
  have hnull_k : IsInfinitesimalArray X k P := fun ε hε ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hnull ε hε)
      (fun n ↦ ((Finset.fold_max_le _).mp le_rfl).1) fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun i : ℕ ↦ (P n).real {ω | ε < ‖X n i ω‖}) :=
      ⟨1, by rintro - ⟨i, rfl⟩; exact measureReal_le_one⟩
    rw [Finset.fold_max_le]
    exact ⟨le_ciSup_of_le hbdd 0 measureReal_nonneg, fun j _ ↦ le_ciSup hbdd j⟩
  have hTm : ∀ n, AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hXm n j
  have hdist_k : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      atTop S₀ P P₀ := by
    refine TendstoInDistribution.of_tendsto_charFun hTm hS₀ fun u ↦ ?_
    suffices hdiff : Tendsto (fun n ↦
        charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) u -
          charFun ((P n).map (S n)) u) atTop (𝓝 0) by
      simpa using hdiff.add (hdist.tendsto_charFun u)
    have hbound : ∀ n, ‖charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) u -
        charFun ((P n).map (S n)) u‖ ≤ (1 / ((n : ℝ) + 1)) * (‖u‖ + 2) := fun n ↦ by
      rw [charFun_apply, charFun_apply, integral_map (hTm n) (by fun_prop),
        integral_map (hS n) (by fun_prop)]
      have hce_cont : Continuous fun x : Euc d ↦ Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) := by
        fun_prop
      have hint1 : Integrable (fun ω ↦
          Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I)) (P n) :=
        Integrable.of_bound (hce_cont.measurable.comp_aemeasurable (hTm n)).aestronglyMeasurable
          1 (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
      have hint2 : Integrable (fun ω ↦ Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)) (P n) :=
        Integrable.of_bound (hce_cont.measurable.comp_aemeasurable (hS n)).aestronglyMeasurable
          1 (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
      have hint_norm := (hint1.sub hint2).norm
      let E : Set (Ω n) :=
        {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖(∑ i ∈ Finset.range (k n), X n i ω) - S n ω‖}
      have hE : NullMeasurableSet E (P n) := nullMeasurableSet_le aemeasurable_const
        ((hTm n).sub (hS n)).norm
      have hsplit_norm : ∀ ω,
          ‖Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)‖ =
          ‖Complex.exp ((⟪(∑ j ∈ Finset.range (k n), X n j ω) - S n ω, u⟫ : ℂ) * Complex.I) - 1‖ :=
        fun ω ↦ by
          have hex : Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I) =
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I) *
                (Complex.exp ((⟪(∑ j ∈ Finset.range (k n), X n j ω) - S n ω, u⟫ : ℂ) *
                  Complex.I) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring_nf
          rw [hex, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← integral_sub hint1 hint2]
      calc ‖∫ ω, (Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)) ∂(P n)‖
          ≤ ∫ ω, ‖Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)‖ ∂(P n) := norm_integral_le_integral_norm _
        _ = (∫ ω in E, ‖Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)‖ ∂(P n)) +
            ∫ ω in Eᶜ, ‖Complex.exp ((⟪∑ j ∈ Finset.range (k n), X n j ω, u⟫ : ℂ) * Complex.I) -
              Complex.exp ((⟪S n ω, u⟫ : ℂ) * Complex.I)‖ ∂(P n) :=
            (integral_add_compl₀ hE hint_norm).symm
        _ ≤ (∫ _ in E, (2 : ℝ) ∂(P n)) + ∫ _ in Eᶜ, ((1 : ℝ) / ((n : ℝ) + 1) * ‖u‖) ∂(P n) :=
            add_le_add (setIntegral_mono_on₀ hint_norm.integrableOn integrableOn_const hE fun ω _ ↦
              by rw [hsplit_norm]; exact norm_cexp_mul_I_sub_one_le_two _)
              (setIntegral_mono_on₀ hint_norm.integrableOn integrableOn_const hE.compl fun ω hω ↦ by
                have hlt : ‖(∑ j ∈ Finset.range (k n), X n j ω) - S n ω‖ <
                    (1 : ℝ) / ((n : ℝ) + 1) := not_le.mp hω
                rw [hsplit_norm]
                exact (norm_cexp_mul_I_sub_one_le _).trans ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg u))))
        _ = 2 * (P n).real E + ((1 : ℝ) / ((n : ℝ) + 1) * ‖u‖) * (P n).real Eᶜ := by
            simp [smul_eq_mul, mul_comm]
        _ ≤ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) + ((1 : ℝ) / ((n : ℝ) + 1) * ‖u‖) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hk n) zero_le_two)
              (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity))
        _ = (1 / ((n : ℝ) + 1)) * (‖u‖ + 2) := by ring
    have hinv : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (‖u‖ + 2)) atTop (𝓝 0) := by
      simpa only [← one_div, zero_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x := ‖u‖ + 2))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [sub_zero] using hbound n) hinv
  exact isInfinitelyDivisible_of_isInfinitesimalArray hind_k (fun n j _ ↦ hXm n j) hnull_k
    hS₀ hdist_k

end NullArrayLimit

/-! ### High-frequency Gaussian covariance recovery -/

section HighFreqCovariance

/-- **High-frequency Gaussian covariance recovery** for a Lévy triplet $\tau = (b, Q, \nu)$:
$\lim_{r \to \infty} \frac{-2\,\mathrm{Re}\,\Psi_\tau(r v)}{r^2} = v^{\mathsf{T}} Q v$. -/
theorem tendsto_neg_two_mul_re_levyKhintchineExponent_div_sq {d : ℕ}
    (τ : LevyTriplet d) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ -2 * (levyKhintchineExponent τ (r • v)).re / r ^ 2)
      atTop (𝓝 (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp)) := by
  have hint_zero : Tendsto (fun r : ℝ ↦
      ∫ z, (2 * (1 - Real.cos (r * ⟪z, v⟫)) / r ^ 2) ∂τ.levyMeasure) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Euc d, (0 : ℝ) ∂τ.levyMeasure by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (4 + ‖v‖ ^ 2) * min (1 : ℝ) (‖z‖ ^ 2))
      (Eventually.of_forall fun r ↦ (by fun_prop : Continuous fun z : Euc d ↦
        2 * (1 - Real.cos (r * ⟪z, v⟫)) / r ^ 2).aestronglyMeasurable)
      ?_ (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul _) (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg zero_le_two
        (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg r))]
      by_cases hz : ‖z‖ ≤ 1
      · rw [min_eq_right (by nlinarith [norm_nonneg z])]
        have hcs : ⟪z, v⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z v) 2
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
        calc 2 * (1 - Real.cos (r * ⟪z, v⟫)) / r ^ 2
            ≤ 2 * ((r * ⟪z, v⟫) ^ 2 / 2) / r ^ 2 := by gcongr; exact one_sub_cos_le_half_sq _
          _ = ⟪z, v⟫ ^ 2 := by field_simp [hr2.ne']
          _ ≤ (4 + ‖v‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
      · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
        have hr2 : 1 ≤ r ^ 2 := by nlinarith
        have hnum : 2 * (1 - Real.cos (r * ⟪z, v⟫)) ≤ 4 := by
          linarith [Real.neg_one_le_cos (r * ⟪z, v⟫)]
        exact (div_le_div₀ (by positivity) hnum zero_lt_one hr2).trans
          (by nlinarith [sq_nonneg ‖v‖])
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
        (fun r ↦ div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
          (sq_nonneg r))
        (fun r ↦ div_le_div_of_nonneg_right
          (by linarith [Real.neg_one_le_cos (r * ⟪z, v⟫)] : 2 * (1 - Real.cos (r * ⟪z, v⟫)) ≤ 4)
          (sq_nonneg r))
  have hlim : Tendsto (fun r : ℝ ↦ v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp +
      ∫ z, (2 * (1 - Real.cos (r * ⟪z, v⟫)) / r ^ 2) ∂τ.levyMeasure) atTop
      (𝓝 (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp)).add hint_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := by linarith
  rw [levyKhintchineExponent_def]
  have hint_re : (∫ z, levyKhintchineKernel (r • v) z ∂τ.levyMeasure).re =
      ∫ z, (Real.cos (r * ⟪z, v⟫) - 1) ∂τ.levyMeasure := by
    rw [show (∫ z, levyKhintchineKernel (r • v) z ∂τ.levyMeasure).re =
        ∫ z, (levyKhintchineKernel (r • v) z).re ∂τ.levyMeasure by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm
        (integrable_levyKhintchineKernel τ.isLevyMeasure (r • v))).symm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [levyKhintchineKernel_def, Complex.sub_re, Complex.sub_re, cexp_mul_I_re, Complex.one_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero, real_inner_smul_right, mul_comm r]
  have hquad : (r • v).ofLp ⬝ᵥ τ.cov.mulVec (r • v).ofLp =
      r ^ 2 * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp) := by
    change (r • v.ofLp) ⬝ᵥ τ.cov.mulVec (r • v.ofLp) = _
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    Complex.ofReal_re, zero_sub, hint_re, hquad]
  have hint_eq : ∫ z, 2 * (1 - Real.cos (r * ⟪z, v⟫)) / r ^ 2 ∂τ.levyMeasure =
      (-2 / r ^ 2) * ∫ z, (Real.cos (r * ⟪z, v⟫) - 1) ∂τ.levyMeasure := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); ring
  rw [hint_eq]; field_simp [hr0]; ring

/-- **High-frequency Gaussian covariance recovery** for the continuous log-characteristic function
of any infinitely divisible probability measure $\mu$ on $\mathbb{R}^d$. -/
theorem tendsto_neg_two_mul_re_logCharFun_div_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ -2 * (hμ.logCharFun (r • v)).re / r ^ 2)
      atTop (𝓝 (v.ofLp ⬝ᵥ (LevyTriplet.ofInfinitelyDivisible hμ).cov.mulVec v.ofLp)) := by
  rw [← levyKhintchineExponent_ofInfinitelyDivisible hμ]
  exact tendsto_neg_two_mul_re_levyKhintchineExponent_div_sq _ v

end HighFreqCovariance

/-! ### Cross-support rigidity on ℝ² -/

section CrossRigidity

/-- **Cross-support rigidity on $\mathbb{R}^2$**: if an infinitely divisible probability measure
$\mu$ on $\mathbb{R}^2$ has support contained in $\Gamma = \{(u, v) : |u| = |v|\}$, then $\mu$ is
supported on a single diagonal $\{z : z_1 = \tau z_0\}$ for some $\tau \in \{-1, 1\}$. -/
theorem exists_sign_support_subset_diag_of_isInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : IsInfinitelyDivisible μ)
    (hsupp : μ.support ⊆ {z : EuclideanSpace ℝ (Fin 2) | |z 0| = |z 1|}) :
    ∃ τ : ℤˣ, μ.support ⊆ {z : EuclideanSpace ℝ (Fin 2) | z 1 = (τ : ℝ) * z 0} := by
  obtain ⟨ν, hνprob, hνpow⟩ := hμ.exists_root two_pos
  have hconv : ν ∗ ν = μ := by
    nth_rw 1 [← Measure.convolutionPower_one ν]
    rw [← Measure.convolutionPower_succ]; exact hνpow
  have hsupp_eq : μ.support = closure (ν.support + ν.support) := by
    rw [← hconv]; exact Measure.support_conv Measure.support_mem_ae Measure.support_mem_ae
  have hν_cross : ∀ x ∈ ν.support, |x 0| = |x 1| := fun x hx ↦ by
    have h2' := hsupp (hsupp_eq ▸ subset_closure (Set.add_mem_add hx hx))
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, ← two_mul, abs_mul,
      abs_of_pos (zero_lt_two (α := ℝ))] at h2'; linarith
  have hdiag_closed : ∀ c : ℝ, IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 1 = c * z 0} := fun c ↦
    isClosed_eq (PiLp.continuous_apply 2 _ 1) (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
  by_cases hall : ∀ x ∈ ν.support, x 1 = x 0
  · refine ⟨1, ?_⟩; rw [hsupp_eq]; refine closure_minimal ?_ (hdiag_closed ((1 : ℤˣ) : ℝ))
    rintro - ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Units.val_one, Int.cast_one, one_mul]
    linarith [hall x hx, hall y hy]
  · push Not at hall; obtain ⟨x, hx, hxne⟩ := hall
    have hxneg : x 1 = -x 0 := by
      rcases abs_eq_abs.mp (hν_cross x hx) with h | h
      · exact absurd h.symm hxne
      · linarith
    have hx0 : x 0 ≠ 0 := fun h ↦ hxne (by simp [hxneg, h])
    refine ⟨-1, ?_⟩; rw [hsupp_eq]; refine closure_minimal ?_ (hdiag_closed ((-1 : ℤˣ) : ℝ))
    rintro - ⟨y, hy, z, hz, rfl⟩
    have hdiag_neg : ∀ w ∈ ν.support, w 1 = -w 0 := fun w hw ↦ by
      have hw_cross := hν_cross w hw
      have hxw := hsupp (hsupp_eq ▸ subset_closure (Set.add_mem_add hx hw))
      simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hxw
      have hsq1 : (x 0 + w 0) ^ 2 = (x 1 + w 1) ^ 2 := by
        rw [← sq_abs (x 0 + w 0), ← sq_abs (x 1 + w 1), hxw]
      have hsq2 : w 1 ^ 2 = w 0 ^ 2 := by rw [← sq_abs (w 1), ← sq_abs (w 0), hw_cross]
      rw [hxneg] at hsq1
      rcases mul_eq_zero.mp (by linarith : 2 * x 0 * (w 0 + w 1) = 0) with h2x | hw0
      · exact absurd ((mul_eq_zero.mp h2x).resolve_left two_ne_zero) hx0
      · linarith
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul]
    linarith [hdiag_neg y hy, hdiag_neg z hz]

/-- **Almost-sure cross-support rigidity**: if $(R_1, R_2)$ has an infinitely divisible joint law
on $\mathbb{R}^2$ and $|R_1| = |R_2|$ almost surely, then $R_2 = \tau R_1$ almost surely for some
$\tau \in \{-1, 1\}$. -/
theorem exists_sign_ae_eq_of_isInfinitelyDivisible_abs_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {R₁ R₂ : Ω₀ → ℝ} (hR₁ : AEMeasurable R₁ P₀) (hR₂ : AEMeasurable R₂ P₀)
    (hμ : IsInfinitelyDivisible (P₀.map fun ω ↦ WithLp.toLp 2 ![R₁ ω, R₂ ω]))
    (habs : ∀ᵐ ω ∂P₀, |R₁ ω| = |R₂ ω|) :
    ∃ τ : ℤˣ, ∀ᵐ ω ∂P₀, R₂ ω = (τ : ℝ) * R₁ ω := by
  let f : Ω₀ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![R₁ ω, R₂ ω]
  have hf : AEMeasurable f P₀ :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ by fin_cases i <;> assumption)
  have hΓ_closed : IsClosed {z : EuclideanSpace ℝ (Fin 2) | |z 0| = |z 1|} :=
    isClosed_eq (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  have hΓ_ae : {z : EuclideanSpace ℝ (Fin 2) | |z 0| = |z 1|} ∈ ae (P₀.map f) := by
    rw [mem_ae_iff, Measure.map_apply₀ hf hΓ_closed.measurableSet.compl.nullMeasurableSet]
    rw [ae_iff] at habs; convert habs using 2; ext ω; simp [f]
  obtain ⟨τ, hτ⟩ := exists_sign_support_subset_diag_of_isInfinitelyDivisible hμ
    (Measure.support_subset_of_isClosed hΓ_closed hΓ_ae)
  refine ⟨τ, ?_⟩
  have hdiag_closed : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 1 = (τ : ℝ) * z 0} :=
    isClosed_eq (PiLp.continuous_apply 2 _ 1) (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
  have hpre := (ae_map_iff hf hdiag_closed.measurableSet).mp
    (Filter.mem_of_superset Measure.support_mem_ae hτ)
  simpa [f] using hpre

end CrossRigidity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: pushing the 1D standard Gaussian law forward along the diagonal embedding
$x \mapsto (x, x)$ yields an infinitely divisible law on $\mathbb{R}^2$. -/
theorem isInfinitelyDivisible_diag_stdGaussian :
    IsInfinitelyDivisible ((stdGaussian ℝ).map fun x : ℝ ↦ WithLp.toLp 2 ![x, x]) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hQpsd : Q.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [Q]) fun v ↦ by
      have hsq : star v ⬝ᵥ Q.mulVec v = (v 0 + v 1) ^ 2 := by
        simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hsq]; exact sq_nonneg _
  have hm : Measurable fun x : ℝ ↦ WithLp.toLp 2 ![x, x] :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_id)
  have : IsProbabilityMeasure ((stdGaussian ℝ).map fun x : ℝ ↦ WithLp.toLp 2 ![x, x]) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have heq : (stdGaussian ℝ).map (fun x : ℝ ↦ WithLp.toLp 2 ![x, x]) =
      multivariateGaussian 0 Q := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop),
      charFun_multivariateGaussian hQpsd]
    have hquad : u.ofLp ⬝ᵥ Q.mulVec u.ofLp = (u 0 + u 1) ^ 2 := by
      simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hinner : ∀ x : ℝ, ⟪WithLp.toLp 2 ![x, x], u⟫ = x * (u 0 + u 1) := fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_add]; ring
    simp_rw [hinner]
    rw [show (∫ x : ℝ, Complex.exp (((x * (u 0 + u 1) : ℝ) : ℂ) * Complex.I) ∂stdGaussian ℝ) =
        charFun (stdGaussian ℝ) (u 0 + u 1) by
      rw [charFun_apply]; congr 1; ext x; simp [mul_comm x]]
    rw [charFun_stdGaussian, hquad, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    simp [neg_div]
  exact heq ▸ isInfinitelyDivisible_multivariateGaussian 0 hQpsd

/-- Negative witness: the equal-weight two-point cross measure
$\frac{1}{2}\delta_{(1, 1)} + \frac{1}{2}\delta_{(1, -1)}$ on $\mathbb{R}^2$ is supported on
$\Gamma = \{|u| = |v|\}$, yet is not infinitely divisible. -/
theorem not_isInfinitelyDivisible_cross_twoPoint :
    ¬ IsInfinitelyDivisible
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), 1]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![(1 : ℝ), -1])) := by
  intro hμ
  set p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  set p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂
  have hsupp_eq : μ.support = {p₁, p₂} := by
    rw [Measure.support_add, Measure.support_smul_measure _ _ (by norm_num),
      Measure.support_smul_measure _ _ (by norm_num), Measure.support_dirac, Measure.support_dirac]
    ext z; simp [or_comm]
  have hcross : μ.support ⊆ {z : EuclideanSpace ℝ (Fin 2) | |z 0| = |z 1|} := by
    rw [hsupp_eq]; rintro z (rfl | rfl) <;> simp [p₁, p₂]
  obtain ⟨τ, hτ⟩ := exists_sign_support_subset_diag_of_isInfinitelyDivisible hμ hcross
  have hp₁ : p₁ 1 = (τ : ℝ) * p₁ 0 := hτ (hsupp_eq ▸ Set.mem_insert p₁ {p₂})
  have hp₂ : p₂ 1 = (τ : ℝ) * p₂ 0 :=
    hτ (hsupp_eq ▸ Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂))
  simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp₁ hp₂
  linarith

end Witnesses

end ProbabilityTheory
