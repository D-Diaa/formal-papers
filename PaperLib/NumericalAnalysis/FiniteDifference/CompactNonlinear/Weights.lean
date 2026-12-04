module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination

/-!
# Classical Jiang–Shu Nonlinear Weights and Stencil Blending

Reusable nonlinear weight and convex-blending infrastructure for classical Jiang–Shu weighted
essentially non-oscillatory (WENO-JS) and weighted compact nonlinear schemes (WCNS) directly on
canonical `Fin (m + 1) → ℝ` indexings and arbitrary real modules `[AddCommGroup E] [Module ℝ E]`:

1. **Definitions and basic evaluation API**: unnormalized weights
   `wenoJSAlpha p d β ε k = d k / (β k + ε) ^ p`, normalized simplex weights
   `wenoJSWeight p d β ε k = wenoJSAlpha p d β ε k / ∑ j, wenoJSAlpha p d β ε j`, and stencil
   blending `wenoJSBlend p d β ε v = ∑ k, wenoJSWeight p d β ε k • v k`, together with defining
   equations and `@[simp, grind =]` reduction lemmas.
2. **Positivity, simplex partition, scale invariance, and convexity**: strict positivity of
   `β k + ε` (`add_beta_pos`), nonnegativity and positivity of `wenoJSAlpha` and total weight sums
   (`wenoJSAlpha_nonneg`, `wenoJSAlpha_pos`, `sum_wenoJSAlpha_pos`), simplex bounds
   (`wenoJSWeight_nonneg`, `wenoJSWeight_pos`, `wenoJSWeight_le_one`, `wenoJSWeight_lt_one`,
   `wenoJSWeight_mem_Icc`, `wenoJSWeight_mem_Ioo`, `sum_wenoJSWeight_eq_one`), positive
   linear-weight scale invariance (`wenoJSWeight_scale_d`), constant reproduction
   (`wenoJSBlend_const`), linear-map commutation (`wenoJSBlend_map_linear`), and convex-set /
   closed-interval invariance (`wenoJSBlend_mem_convex`, `wenoJSBlend_mem_Icc`).
3. **Smooth recovery, perturbation bounds, and discontinuity suppression**: exact linear-weight
   recovery under constant smoothness indicators (`wenoJSWeight_of_const_beta`,
   `wenoJSBlend_of_const_beta`), exact centered deviation identity and normed error estimate
   (`wenoJSBlend_sub_linear`, `norm_wenoJSBlend_sub_linear_le`), exact weight ratio and
   discontinuity suppression bound (`wenoJSWeight_div_wenoJSWeight`, `wenoJSWeight_le_ratio`), and
   the sharp quadratic-exponent (`p = 2`) smooth-region perturbation bound
   `abs_wenoJSWeight_sub_linear_le`.
4. **Concrete three-stencil benchmark witnesses**: equal-indicator linear-weight recovery on
   `![1 / 16, 9 / 16, 3 / 8]` at `p = 2`, `ε = 10 ^ (-6 : ℤ)` (`wenoJSWeight_fin3_equal_witness`)
   and discontinuity suppression on `β = ![0, 1, 1]` at `ε = 1 / 1000`
   (`wenoJSWeight_fin3_jump_witness`).

## Main declarations

* `PaperLib.NumericalAnalysis.wenoJSAlpha`, `PaperLib.NumericalAnalysis.wenoJSWeight`,
  `PaperLib.NumericalAnalysis.wenoJSBlend`, `PaperLib.NumericalAnalysis.wenoJSAlpha_def`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_def`, `PaperLib.NumericalAnalysis.wenoJSBlend_def`,
  `PaperLib.NumericalAnalysis.wenoJSAlpha_zero_exp`,
  `PaperLib.NumericalAnalysis.wenoJSAlpha_zero_d`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_zero_d`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_zero_exp`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_zero`, `PaperLib.NumericalAnalysis.wenoJSBlend_zero_d`,
  `PaperLib.NumericalAnalysis.wenoJSAlpha_scale_d`, `PaperLib.NumericalAnalysis.wenoJSBlend_add`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_neg`, `PaperLib.NumericalAnalysis.wenoJSBlend_sub`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_smul`.
* `PaperLib.NumericalAnalysis.add_beta_pos`, `PaperLib.NumericalAnalysis.wenoJSAlpha_nonneg`,
  `PaperLib.NumericalAnalysis.wenoJSAlpha_pos`, `PaperLib.NumericalAnalysis.sum_wenoJSAlpha_pos`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_nonneg`, `PaperLib.NumericalAnalysis.wenoJSWeight_pos`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_le_one`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_lt_one`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_mem_Icc`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_mem_Ioo`,
  `PaperLib.NumericalAnalysis.sum_wenoJSWeight_eq_one`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_scale_d`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_const`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_map_linear`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_linear_conservation`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_mem_convex`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_mem_Icc`.
* `PaperLib.NumericalAnalysis.wenoJSWeight_of_const_beta`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_of_const_beta`,
  `PaperLib.NumericalAnalysis.wenoJSBlend_sub_linear`,
  `PaperLib.NumericalAnalysis.norm_wenoJSBlend_sub_linear_le`,
  `PaperLib.NumericalAnalysis.norm_wenoJSBlend_sub_linear_le_of_beta_le`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_div_wenoJSWeight`,
  `PaperLib.NumericalAnalysis.wenoJSWeight_le_ratio`,
  `PaperLib.NumericalAnalysis.abs_wenoJSWeight_sub_linear_le`.

## References

* Guang-Shan Jiang and Chi-Wang Shu, *Efficient Implementation of Weighted ENO Schemes*,
  J. Comput. Phys. (1996), doi:10.1006/jcph.1996.0130.
* Xiaogang Deng and Hanxin Zhang,
  *Developing High-Order Weighted Compact Nonlinear Schemes*,
  J. Comput. Phys. (2000), doi:10.1006/jcph.2000.6594.
* Randall J. LeVeque,
  *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA (2007), doi:10.1137/1.9780898717839.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Definitions and Basic Evaluation API -/

section Definitions

/-- Unnormalized classical Jiang–Shu weight
`α_k = d_k / (β_k + ε)^p` for exponent `p`, linear weights `d`, smoothness indicators `β`, and
regularization parameter `ε`. -/
noncomputable def wenoJSAlpha {m : ℕ} (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ)
    (k : Fin (m + 1)) : ℝ :=
  d k / (β k + ε) ^ p

/-- Normalized classical Jiang–Shu nonlinear weight
`ω_k = α_k / ∑ j, α_j` across `m + 1` candidate stencils. -/
noncomputable def wenoJSWeight {m : ℕ} (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ)
    (k : Fin (m + 1)) : ℝ :=
  wenoJSAlpha p d β ε k / ∑ j, wenoJSAlpha p d β ε j

/-- Nonlinear stencil blending `∑ k, ω_k • v_k` in a real module `E`. -/
noncomputable def wenoJSBlend {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (v : Fin (m + 1) → E) : E :=
  ∑ k, wenoJSWeight p d β ε k • v k

/-- Defining equation for `wenoJSAlpha`. -/
lemma wenoJSAlpha_def {m : ℕ} (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSAlpha p d β ε k = d k / (β k + ε) ^ p := by rfl

/-- Defining equation for `wenoJSWeight`. -/
lemma wenoJSWeight_def {m : ℕ} (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSWeight p d β ε k = wenoJSAlpha p d β ε k / ∑ j, wenoJSAlpha p d β ε j := by rfl

/-- Defining equation for `wenoJSBlend`. -/
lemma wenoJSBlend_def {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε v = ∑ k, wenoJSWeight p d β ε k • v k := by rfl

@[simp, grind =]
lemma wenoJSAlpha_zero_exp {m : ℕ} (d β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSAlpha 0 d β ε k = d k := by
  simp [wenoJSAlpha_def]

@[simp, grind =]
lemma wenoJSAlpha_zero_d {m : ℕ} (p : ℕ) (β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSAlpha p 0 β ε k = 0 := by
  simp [wenoJSAlpha_def]

@[simp, grind =]
lemma wenoJSWeight_zero_d {m : ℕ} (p : ℕ) (β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSWeight p 0 β ε k = 0 := by
  simp [wenoJSWeight_def]

@[simp, grind =]
lemma wenoJSBlend_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) :
    wenoJSBlend p d β ε (0 : Fin (m + 1) → E) = 0 := by
  simp [wenoJSBlend_def]

@[simp, grind =]
lemma wenoJSBlend_zero_d {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (β : Fin (m + 1) → ℝ) (ε : ℝ) (v : Fin (m + 1) → E) :
    wenoJSBlend p 0 β ε v = 0 := by
  simp [wenoJSBlend_def]

/-- When `p = 0` and `∑ j, d j = 1`, `wenoJSWeight 0 d β ε k` equals `d k`. -/
theorem wenoJSWeight_zero_exp {m : ℕ} {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hsum : ∑ j, d j = 1) (k : Fin (m + 1)) :
    wenoJSWeight 0 d β ε k = d k := by
  simp [wenoJSWeight_def, hsum]

/-- Scaling the linear weights `d` scales `wenoJSAlpha` linearly. -/
lemma wenoJSAlpha_scale_d {m : ℕ} (p : ℕ) (c : ℝ) (d β : Fin (m + 1) → ℝ) (ε : ℝ)
    (k : Fin (m + 1)) :
    wenoJSAlpha p (fun j ↦ c * d j) β ε k = c * wenoJSAlpha p d β ε k := by
  rw [wenoJSAlpha_def, wenoJSAlpha_def, mul_div_assoc]

/-- Stencil blending distributes over pointwise addition of candidate vectors. -/
lemma wenoJSBlend_add {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (u v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε (u + v) = wenoJSBlend p d β ε u + wenoJSBlend p d β ε v := by
  simp [wenoJSBlend_def, Finset.sum_add_distrib]

/-- Stencil blending commutes with pointwise negation of candidate vectors. -/
lemma wenoJSBlend_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε (-v) = -wenoJSBlend p d β ε v := by
  simp [wenoJSBlend_def, Finset.sum_neg_distrib]

/-- Stencil blending distributes over pointwise subtraction of candidate vectors. -/
lemma wenoJSBlend_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (u v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε (u - v) = wenoJSBlend p d β ε u - wenoJSBlend p d β ε v := by
  simp [wenoJSBlend_def, smul_sub, Finset.sum_sub_distrib]

/-- Stencil blending commutes with pointwise scalar multiplication of candidate vectors. -/
lemma wenoJSBlend_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε c : ℝ) (v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε (c • v) = c • wenoJSBlend p d β ε v := by
  rw [wenoJSBlend_def, wenoJSBlend_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_comm]

end Definitions

/-! ### 2. Positivity, Simplex Partition, Scale Invariance, and Convexity -/

section SimplexAndConvexity

/-- Regularized smoothness indicator `β k + ε` is strictly positive when `0 ≤ β k` and `0 < ε`. -/
theorem add_beta_pos {m : ℕ} {β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hβ : 0 ≤ β k) (hε : 0 < ε) : 0 < β k + ε :=
  add_pos_of_nonneg_of_pos hβ hε

/-- Unnormalized weight `wenoJSAlpha` is nonnegative under `0 ≤ d k`, `0 ≤ β k`, and `0 < ε`. -/
theorem wenoJSAlpha_nonneg {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hd : 0 ≤ d k) (hβ : 0 ≤ β k) (hε : 0 < ε) : 0 ≤ wenoJSAlpha p d β ε k :=
  div_nonneg hd (pow_nonneg (add_beta_pos hβ hε).le p)

/-- Unnormalized weight `wenoJSAlpha` is strictly positive when `0 < d k`, `0 ≤ β k`, and
`0 < ε`. -/
theorem wenoJSAlpha_pos {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hd : 0 < d k) (hβ : 0 ≤ β k) (hε : 0 < ε) : 0 < wenoJSAlpha p d β ε k :=
  div_pos hd (pow_pos (add_beta_pos hβ hε) p)

/-- Total unnormalized weight sum `∑ j, wenoJSAlpha p d β ε j` is strictly positive whenever `d`
is nonnegative with strictly positive sum, `β` is nonnegative, and `0 < ε`. -/
theorem sum_wenoJSAlpha_pos {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε) :
    0 < ∑ j, wenoJSAlpha p d β ε j := by
  have hex : ∃ k : Fin (m + 1), 0 < d k := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ j : Fin (m + 1), d j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hnone j
    linarith
  rcases hex with ⟨k, hdk⟩
  exact lt_of_lt_of_le (wenoJSAlpha_pos p hdk (hβ k) hε)
    (Finset.single_le_sum (fun j _ ↦ wenoJSAlpha_nonneg p (hd j) (hβ j) hε) (Finset.mem_univ k))

/-- Normalized weight `wenoJSWeight` is nonnegative when linear weights are nonnegative with
positive sum, smoothness indicators are nonnegative, and `0 < ε`. -/
theorem wenoJSWeight_nonneg {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    (k : Fin (m + 1)) : 0 ≤ wenoJSWeight p d β ε k :=
  div_nonneg (wenoJSAlpha_nonneg p (hd k) (hβ k) hε)
    (sum_wenoJSAlpha_pos p hd hsum hβ hε).le

/-- Normalized weight `wenoJSWeight` is strictly positive at index `k` whenever `d` is
nonnegative, `0 < d k`, `β` is nonnegative, and `0 < ε`. -/
theorem wenoJSWeight_pos {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hd : ∀ j, 0 ≤ d j) (hdk : 0 < d k) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε) :
    0 < wenoJSWeight p d β ε k := by
  have hsum : 0 < ∑ j, d j :=
    lt_of_lt_of_le hdk (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ k))
  exact div_pos (wenoJSAlpha_pos p hdk (hβ k) hε) (sum_wenoJSAlpha_pos p hd hsum hβ hε)

/-- Every normalized weight `wenoJSWeight` is bounded above by `1` under nonnegative linear weights
with positive sum, nonnegative smoothness indicators, and `0 < ε`. -/
theorem wenoJSWeight_le_one {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    (k : Fin (m + 1)) : wenoJSWeight p d β ε k ≤ 1 := by
  rw [wenoJSWeight_def, div_le_one (sum_wenoJSAlpha_pos p hd hsum hβ hε)]
  exact Finset.single_le_sum (fun j _ ↦ wenoJSAlpha_nonneg p (hd j) (hβ j) hε) (Finset.mem_univ k)

/-- Normalized weight `wenoJSWeight` at index `k` is strictly less than `1` when `d` is
nonnegative, some distinct stencil `j ≠ k` has `0 < d j`, `β` is nonnegative, and `0 < ε`. -/
theorem wenoJSWeight_lt_one {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hd : ∀ i, 0 ≤ d i) (hj : ∃ j, j ≠ k ∧ 0 < d j) (hβ : ∀ i, 0 ≤ β i) (hε : 0 < ε) :
    wenoJSWeight p d β ε k < 1 := by
  rcases hj with ⟨j, hne, hdj⟩
  have hsum : 0 < ∑ i, d i :=
    lt_of_lt_of_le hdj (Finset.single_le_sum (fun i _ ↦ hd i) (Finset.mem_univ j))
  have hS : 0 < ∑ i, wenoJSAlpha p d β ε i := sum_wenoJSAlpha_pos p hd hsum hβ hε
  have hpair : wenoJSAlpha p d β ε k + wenoJSAlpha p d β ε j ≤ ∑ i, wenoJSAlpha p d β ε i := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ wenoJSAlpha_nonneg p (hd i) (hβ i) hε
  have hlt : wenoJSAlpha p d β ε k < ∑ i, wenoJSAlpha p d β ε i :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (wenoJSAlpha_pos p hdj (hβ j) hε)) hpair
  exact (div_lt_one hS).mpr hlt

/-- Every normalized weight `wenoJSWeight` lies in `[0, 1]` under nonnegative linear weights with
positive sum, nonnegative smoothness indicators, and `0 < ε`. -/
theorem wenoJSWeight_mem_Icc {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    (k : Fin (m + 1)) : wenoJSWeight p d β ε k ∈ Set.Icc 0 1 :=
  ⟨wenoJSWeight_nonneg p hd hsum hβ hε k, wenoJSWeight_le_one p hd hsum hβ hε k⟩

/-- Normalized weight `wenoJSWeight` lies in `(0, 1)` when `d` is nonnegative, `0 < d k`, some
distinct stencil `j ≠ k` has `0 < d j`, `β` is nonnegative, and `0 < ε`. -/
theorem wenoJSWeight_mem_Ioo {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ} {k : Fin (m + 1)}
    (hd : ∀ i, 0 ≤ d i) (hdk : 0 < d k) (hj : ∃ j, j ≠ k ∧ 0 < d j)
    (hβ : ∀ i, 0 ≤ β i) (hε : 0 < ε) : wenoJSWeight p d β ε k ∈ Set.Ioo 0 1 :=
  ⟨wenoJSWeight_pos p hd hdk hβ hε, wenoJSWeight_lt_one p hd hj hβ hε⟩

/-- Partition of unity: normalized Jiang–Shu weights sum to `1` under nonnegative linear weights
with positive sum, nonnegative smoothness indicators, and `0 < ε`. -/
theorem sum_wenoJSWeight_eq_one {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε) :
    ∑ k, wenoJSWeight p d β ε k = 1 := by
  simp only [wenoJSWeight_def, ← Finset.sum_div]
  exact div_self (sum_wenoJSAlpha_pos p hd hsum hβ hε).ne'

/-- Positive scaling of the linear weights `d` leaves `wenoJSWeight` unchanged. -/
theorem wenoJSWeight_scale_d {m : ℕ} (p : ℕ) {c : ℝ} (hc : 0 < c)
    (d β : Fin (m + 1) → ℝ) (ε : ℝ) (k : Fin (m + 1)) :
    wenoJSWeight p (fun j ↦ c * d j) β ε k = wenoJSWeight p d β ε k := by
  rw [wenoJSWeight_def, wenoJSWeight_def]
  simp only [wenoJSAlpha_scale_d, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- Constant reproduction: blending a constant stencil family `fun _ ↦ x` reproduces `x` under
nonnegative linear weights with positive sum, nonnegative smoothness indicators, and `0 < ε`. -/
theorem wenoJSBlend_const {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε) (x : E) :
    wenoJSBlend p d β ε (fun _ ↦ x) = x := by
  rw [wenoJSBlend_def, ← Finset.sum_smul, sum_wenoJSWeight_eq_one p hd hsum hβ hε, one_smul]

/-- Any `ℝ`-linear map `L : E →ₗ[ℝ] F` commutes with `wenoJSBlend`. -/
theorem wenoJSBlend_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} (L : E →ₗ[ℝ] F)
    (p : ℕ) (d β : Fin (m + 1) → ℝ) (ε : ℝ) (v : Fin (m + 1) → E) :
    L (wenoJSBlend p d β ε v) = wenoJSBlend p d β ε (fun k ↦ L (v k)) := by
  simp [wenoJSBlend_def]

/-- Exact linear-functional conservation: if an `ℝ`-linear map `L : E →ₗ[ℝ] F` maps every
candidate stencil `v k` to a common value `c`, then under nonnegative linear weights with positive
sum, nonnegative smoothness indicators, and `0 < ε`, `L (wenoJSBlend p d β ε v) = c`. -/
theorem wenoJSBlend_linear_conservation {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} (L : E →ₗ[ℝ] F) (p : ℕ)
    {d β : Fin (m + 1) → ℝ} {ε : ℝ} (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j)
    (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε) {v : Fin (m + 1) → E} {c : F}
    (hL : ∀ k, L (v k) = c) :
    L (wenoJSBlend p d β ε v) = c := by
  rw [wenoJSBlend_map_linear]
  simp only [hL]
  exact wenoJSBlend_const p hd hsum hβ hε c

/-- Convex-hull invariance: if `s` is convex over `ℝ` and every candidate `v k` lies in `s`, then
`wenoJSBlend p d β ε v` also lies in `s`. -/
theorem wenoJSBlend_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {s : Set E} (hs : Convex ℝ s) (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    {v : Fin (m + 1) → E} (hv : ∀ k, v k ∈ s) :
    wenoJSBlend p d β ε v ∈ s := by
  rw [wenoJSBlend_def]
  exact hs.sum_mem (fun k _ ↦ wenoJSWeight_nonneg p hd hsum hβ hε k)
    (sum_wenoJSWeight_eq_one p hd hsum hβ hε) (fun k _ ↦ hv k)

/-- Discrete maximum principle on `ℝ`: if every candidate scalar `v k` lies in `Set.Icc a b`, then
the blended scalar `wenoJSBlend p d β ε v` also lies in `Set.Icc a b`. -/
theorem wenoJSBlend_mem_Icc {m : ℕ} {a b : ℝ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : 0 < ∑ j, d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    {v : Fin (m + 1) → ℝ} (hv : ∀ k, v k ∈ Set.Icc a b) :
    wenoJSBlend p d β ε v ∈ Set.Icc a b :=
  wenoJSBlend_mem_convex (convex_Icc a b) p hd hsum hβ hε hv

end SimplexAndConvexity

/-! ### 3. Smooth-Region Recovery, Perturbation Bounds, and Discontinuity Suppression -/

section SmoothAndSuppression

/-- Exact linear-weight recovery: if all smoothness indicators take a common value `b` with
`0 < b + ε` and `∑ j, d j = 1`, then `wenoJSWeight p d β ε k = d k`. -/
theorem wenoJSWeight_of_const_beta {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {b ε : ℝ}
    (hβ : ∀ k, β k = b) (hεb : 0 < b + ε) (hsum : ∑ j, d j = 1) (k : Fin (m + 1)) :
    wenoJSWeight p d β ε k = d k := by
  have hpow : (b + ε) ^ p ≠ 0 := (pow_pos hεb p).ne'
  rw [wenoJSWeight_def]
  simp only [wenoJSAlpha_def, hβ, ← Finset.sum_div, hsum, one_div]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ hpow]

/-- Exact linear stencil recovery: if all smoothness indicators equal `b` with `0 < b + ε` and
`∑ j, d j = 1`, then `wenoJSBlend p d β ε v` reduces to the linear combination `∑ k, d k • v k`. -/
theorem wenoJSBlend_of_const_beta {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) {d β : Fin (m + 1) → ℝ} {b ε : ℝ}
    (hβ : ∀ k, β k = b) (hεb : 0 < b + ε) (hsum : ∑ j, d j = 1) (v : Fin (m + 1) → E) :
    wenoJSBlend p d β ε v = ∑ k, d k • v k := by
  rw [wenoJSBlend_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wenoJSWeight_of_const_beta p hβ hεb hsum k]

/-- Centered perturbation identity: since both nonlinear and linear weights sum to `1`, the
blending discrepancy relative to an arbitrary reference vector `v₀` cancels the constant mode. -/
theorem wenoJSBlend_sub_linear {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hsum : ∑ j, d j = 1) (hd : ∀ j, 0 ≤ d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    (v : Fin (m + 1) → E) (v₀ : E) :
    wenoJSBlend p d β ε v - ∑ k, d k • v k =
      ∑ k, (wenoJSWeight p d β ε k - d k) • (v k - v₀) := by
  have hwsum : ∑ k, wenoJSWeight p d β ε k = 1 :=
    sum_wenoJSWeight_eq_one p hd (by linarith) hβ hε
  have hdiff_sum : ∑ k, (wenoJSWeight p d β ε k - d k) = 0 := by
    rw [Finset.sum_sub_distrib, hwsum, hsum, sub_self]
  rw [wenoJSBlend_def, ← Finset.sum_sub_distrib]
  calc
    ∑ k, (wenoJSWeight p d β ε k • v k - d k • v k)
        = ∑ k, (wenoJSWeight p d β ε k - d k) • v k :=
          Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
    _ = ∑ k, (wenoJSWeight p d β ε k - d k) • v k -
          (∑ k, (wenoJSWeight p d β ε k - d k)) • v₀ := by
          rw [hdiff_sum, zero_smul, sub_zero]
    _ = ∑ k, ((wenoJSWeight p d β ε k - d k) • v k -
          (wenoJSWeight p d β ε k - d k) • v₀) := by
          rw [Finset.sum_smul, Finset.sum_sub_distrib]
    _ = ∑ k, (wenoJSWeight p d β ε k - d k) • (v k - v₀) :=
          Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm

/-- Exact ratio between two normalized Jiang–Shu weights `k` and `j`. -/
theorem wenoJSWeight_div_wenoJSWeight {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    {j : Fin (m + 1)} (hd : ∀ i, 0 ≤ d i) (hdj : 0 < d j) (hβ : ∀ i, 0 ≤ β i) (hε : 0 < ε)
    (k : Fin (m + 1)) :
    wenoJSWeight p d β ε k / wenoJSWeight p d β ε j =
      (d k / d j) * ((β j + ε) / (β k + ε)) ^ p := by
  have hsum : 0 < ∑ i, d i :=
    lt_of_lt_of_le hdj (Finset.single_le_sum (fun i _ ↦ hd i) (Finset.mem_univ j))
  have hS : ∑ i, wenoJSAlpha p d β ε i ≠ 0 := (sum_wenoJSAlpha_pos p hd hsum hβ hε).ne'
  have hbk : 0 < β k + ε := add_beta_pos (hβ k) hε
  have hbj : 0 < β j + ε := add_beta_pos (hβ j) hε
  rw [wenoJSWeight_def, wenoJSWeight_def, div_div_div_cancel_right₀ hS,
    wenoJSAlpha_def, wenoJSAlpha_def, div_pow]
  field_simp [hdj.ne', hbk.ne', hbj.ne']

/-- Discontinuity weight suppression bound: `wenoJSWeight p d β ε k` is controlled relative to any
positive-weight smooth reference stencil `j` by `(d k / d j) * ((β j + ε) / (β k + ε)) ^ p`. -/
theorem wenoJSWeight_le_ratio {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    {j : Fin (m + 1)} (hd : ∀ i, 0 ≤ d i) (hdj : 0 < d j) (hβ : ∀ i, 0 ≤ β i) (hε : 0 < ε)
    (k : Fin (m + 1)) :
    wenoJSWeight p d β ε k ≤ (d k / d j) * ((β j + ε) / (β k + ε)) ^ p := by
  have hsum : 0 < ∑ i, d i :=
    lt_of_lt_of_le hdj (Finset.single_le_sum (fun i _ ↦ hd i) (Finset.mem_univ j))
  have hwk : 0 ≤ wenoJSWeight p d β ε k := wenoJSWeight_nonneg p hd hsum hβ hε k
  have hwj_pos : 0 < wenoJSWeight p d β ε j := wenoJSWeight_pos p hd hdj hβ hε
  have hwj_le : wenoJSWeight p d β ε j ≤ 1 := wenoJSWeight_le_one p hd hsum hβ hε j
  calc
    wenoJSWeight p d β ε k
        ≤ wenoJSWeight p d β ε k / wenoJSWeight p d β ε j :=
          (le_div_iff₀ hwj_pos).mpr (mul_le_of_le_one_right hwk hwj_le)
    _ = (d k / d j) * ((β j + ε) / (β k + ε)) ^ p :=
          wenoJSWeight_div_wenoJSWeight p hd hdj hβ hε k

/-- Sharp quantitative smooth-region perturbation bound for classical quadratic-exponent (`p = 2`)
Jiang–Shu weights: whenever `0 ≤ β i ≤ δ` for all stencils (`0 ≤ δ`, `0 < ε`) and `∑ i, d i = 1`
with `0 ≤ d i`, each nonlinear weight satisfies
`|wenoJSWeight 2 d β ε k - d k| ≤ d k * (δ * (δ + 2 * ε) / ε ^ 2)`. -/
theorem abs_wenoJSWeight_sub_linear_le {m : ℕ} {d β : Fin (m + 1) → ℝ} {δ ε : ℝ}
    (hsum : ∑ i, d i = 1) (hd : ∀ i, 0 ≤ d i) (hδ : 0 ≤ δ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ δ) (hε : 0 < ε) (k : Fin (m + 1)) :
    |wenoJSWeight 2 d β ε k - d k| ≤ d k * (δ * (δ + 2 * ε) / ε ^ 2) := by
  set S : ℝ := ∑ i, wenoJSAlpha 2 d β ε i
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hδε_pos : 0 < δ + ε := by linarith
  have hδε_sq : 0 < (δ + ε) ^ 2 := sq_pos_of_pos hδε_pos
  have hsq_bounds : ∀ i, ε ^ 2 ≤ (β i + ε) ^ 2 ∧ (β i + ε) ^ 2 ≤ (δ + ε) ^ 2 := by
    intro i
    have hbi := hβ i
    refine ⟨pow_le_pow_left₀ hε.le (by linarith) 2, pow_le_pow_left₀ (by linarith) (by linarith) 2⟩
  have hα_lower : ∀ i, d i / (δ + ε) ^ 2 ≤ wenoJSAlpha 2 d β ε i := fun i ↦ by
    rw [wenoJSAlpha_def]
    exact div_le_div_of_nonneg_left (hd i)
      (pow_pos (add_beta_pos (hβ i).1 hε) 2) (hsq_bounds i).2
  have hα_upper : ∀ i, wenoJSAlpha 2 d β ε i ≤ d i / ε ^ 2 := fun i ↦ by
    rw [wenoJSAlpha_def]
    exact div_le_div_of_nonneg_left (hd i) hε_sq (hsq_bounds i).1
  have hS_lower : 1 / (δ + ε) ^ 2 ≤ S := by
    calc
      1 / (δ + ε) ^ 2 = (∑ i, d i) / (δ + ε) ^ 2 := by rw [hsum]
      _ = ∑ i, d i / (δ + ε) ^ 2 := Finset.sum_div _ _ _
      _ ≤ S := Finset.sum_le_sum fun i _ ↦ hα_lower i
  have hS_upper : S ≤ 1 / ε ^ 2 := by
    calc
      S ≤ ∑ i, d i / ε ^ 2 := Finset.sum_le_sum fun i _ ↦ hα_upper i
      _ = (∑ i, d i) / ε ^ 2 := (Finset.sum_div _ _ _).symm
      _ = 1 / ε ^ 2 := by rw [hsum]
  have hS_pos : 0 < S := lt_of_lt_of_le (div_pos zero_lt_one hδε_sq) hS_lower
  have hw_upper : wenoJSWeight 2 d β ε k ≤ d k * ((δ + ε) ^ 2 / ε ^ 2) := by
    rw [wenoJSWeight_def]
    calc
      wenoJSAlpha 2 d β ε k / S
          ≤ (d k / ε ^ 2) / (1 / (δ + ε) ^ 2) :=
            div_le_div₀ (div_nonneg (hd k) hε_sq.le) (hα_upper k)
              (div_pos zero_lt_one hδε_sq) hS_lower
      _ = d k * ((δ + ε) ^ 2 / ε ^ 2) := by field_simp [hε_sq.ne', hδε_sq.ne']
  have hw_lower : d k * (ε ^ 2 / (δ + ε) ^ 2) ≤ wenoJSWeight 2 d β ε k := by
    rw [wenoJSWeight_def]
    calc
      d k * (ε ^ 2 / (δ + ε) ^ 2)
          = (d k / (δ + ε) ^ 2) / (1 / ε ^ 2) := by field_simp [hε_sq.ne', hδε_sq.ne']
      _ ≤ wenoJSAlpha 2 d β ε k / S :=
            div_le_div₀ (wenoJSAlpha_nonneg 2 (hd k) (hβ k).1 hε) (hα_lower k)
              hS_pos hS_upper
  have hratio_upper : (δ + ε) ^ 2 / ε ^ 2 - 1 = δ * (δ + 2 * ε) / ε ^ 2 := by
    field_simp [hε_sq.ne']
    ring
  have hratio_lower : 1 - ε ^ 2 / (δ + ε) ^ 2 ≤ δ * (δ + 2 * ε) / ε ^ 2 := by
    have heq : 1 - ε ^ 2 / (δ + ε) ^ 2 = δ * (δ + 2 * ε) / (δ + ε) ^ 2 := by
      field_simp [hδε_sq.ne']
      ring
    rw [heq]
    have hnum : 0 ≤ δ * (δ + 2 * ε) := mul_nonneg hδ (by linarith)
    exact div_le_div_of_nonneg_left hnum hε_sq (by nlinarith)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · calc
      wenoJSWeight 2 d β ε k - d k
          ≤ d k * ((δ + ε) ^ 2 / ε ^ 2) - d k := sub_le_sub_right hw_upper (d k)
      _ = d k * ((δ + ε) ^ 2 / ε ^ 2 - 1) := by ring
      _ = d k * (δ * (δ + 2 * ε) / ε ^ 2) := by rw [hratio_upper]
  · calc
      d k - wenoJSWeight 2 d β ε k
          ≤ d k - d k * (ε ^ 2 / (δ + ε) ^ 2) := sub_le_sub_left hw_lower (d k)
      _ = d k * (1 - ε ^ 2 / (δ + ε) ^ 2) := by ring
      _ ≤ d k * (δ * (δ + 2 * ε) / ε ^ 2) := mul_le_mul_of_nonneg_left hratio_lower (hd k)

end SmoothAndSuppression

section NormedBound

/-- Quantitative normed blending error bound relative to an arbitrary reference vector `v₀`:
`‖wenoJSBlend p d β ε v - ∑ k, d k • v k‖ ≤ ∑ k, |wenoJSWeight p d β ε k - d k| * ‖v k - v₀‖`. -/
theorem norm_wenoJSBlend_sub_linear_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : ℕ) {d β : Fin (m + 1) → ℝ} {ε : ℝ}
    (hsum : ∑ j, d j = 1) (hd : ∀ j, 0 ≤ d j) (hβ : ∀ j, 0 ≤ β j) (hε : 0 < ε)
    (v : Fin (m + 1) → E) (v₀ : E) :
    ‖wenoJSBlend p d β ε v - ∑ k, d k • v k‖ ≤
      ∑ k, |wenoJSWeight p d β ε k - d k| * ‖v k - v₀‖ := by
  rw [wenoJSBlend_sub_linear p hsum hd hβ hε v v₀]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- Smooth-region normed blending error bound at exponent `p = 2`: when `0 ≤ β i ≤ δ` for all
stencils (`0 ≤ δ`, `0 < ε`), the blended deviation from the linear combination is controlled by
`(δ * (δ + 2 * ε) / ε ^ 2) * ∑ k, d k * ‖v k - v₀‖`. -/
theorem norm_wenoJSBlend_sub_linear_le_of_beta_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {d β : Fin (m + 1) → ℝ} {δ ε : ℝ}
    (hsum : ∑ i, d i = 1) (hd : ∀ i, 0 ≤ d i) (hδ : 0 ≤ δ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ δ) (hε : 0 < ε) (v : Fin (m + 1) → E) (v₀ : E) :
    ‖wenoJSBlend 2 d β ε v - ∑ k, d k • v k‖ ≤
      (δ * (δ + 2 * ε) / ε ^ 2) * ∑ k, d k * ‖v k - v₀‖ := by
  have hβ0 : ∀ i, 0 ≤ β i := fun i ↦ (hβ i).1
  refine (norm_wenoJSBlend_sub_linear_le 2 hsum hd hβ0 hε v v₀).trans ?_
  calc
    ∑ k, |wenoJSWeight 2 d β ε k - d k| * ‖v k - v₀‖
        ≤ ∑ k, (d k * (δ * (δ + 2 * ε) / ε ^ 2)) * ‖v k - v₀‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (abs_wenoJSWeight_sub_linear_le hsum hd hδ hβ hε k) (norm_nonneg _)
    _ = (δ * (δ + 2 * ε) / ε ^ 2) * ∑ k, d k * ‖v k - v₀‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

end NormedBound

/-! ### 4. Concrete Three-Stencil Benchmark Witnesses -/

section Witnesses

/-- Equal-indicator benchmark witness on three stencils with classical compact Hermite linear
weights `![1 / 16, 9 / 16, 3 / 8]`, exponent `p = 2`, and `ε = 10 ^ (-6 : ℤ)`: equal nonnegative
smoothness indicators `fun _ ↦ b` recover the linear weights exactly. -/
private theorem wenoJSWeight_fin3_equal_witness {b : ℝ} (hb : 0 ≤ b) :
    let d : Fin 3 → ℝ := ![1 / 16, 9 / 16, 3 / 8]
    let β : Fin 3 → ℝ := fun _ ↦ b
    wenoJSWeight 2 d β ((10 : ℝ) ^ (-6 : ℤ)) = d := by
  dsimp only
  have hsum : ∑ j : Fin 3, (![1 / 16, 9 / 16, 3 / 8] : Fin 3 → ℝ) j = 1 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hεb : 0 < b + (10 : ℝ) ^ (-6 : ℤ) := by
    have hε : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ) := by norm_num
    linarith
  ext k
  exact wenoJSWeight_of_const_beta 2 (fun _ ↦ rfl) hεb hsum k

/-- Discontinuity suppression benchmark witness on three stencils with linear weights
`d = ![1 / 16, 9 / 16, 3 / 8]`, jump indicator `β = ![0, 1, 1]`, exponent `p = 2`, and
`ε = 1 / 1000`: the smooth stencil `0` captures more than `99 / 100` of the total weight while the
rough stencil `1` is suppressed below `1 / 1000`. -/
private theorem wenoJSWeight_fin3_jump_witness :
    let d : Fin 3 → ℝ := ![1 / 16, 9 / 16, 3 / 8]
    let β : Fin 3 → ℝ := ![0, 1, 1]
    (99 / 100 : ℝ) < wenoJSWeight 2 d β (1 / 1000) 0 ∧
      wenoJSWeight 2 d β (1 / 1000) 1 < 1 / 1000 := by
  dsimp only
  simp only [wenoJSWeight_def, wenoJSAlpha_def, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_zero]
  norm_num

end Witnesses

end PaperLib.NumericalAnalysis
