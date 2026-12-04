module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor

/-!
# Uniform Three-Node Polynomial Hermite Interpolation and Midpoint Reconstruction

Algebraic interpolation theory, optimal convex sub-stencil midpoint reconstruction, sharpness
witnesses, and quantitative Taylor truncation error bounds on uniform three-node stencils
$\{x_0 - h, x_0, x_0 + h\}$ in $\mathbb{R}[X]$:

1. **Value-reconstruction Hermite polynomials**: `hermiteQuadLeft`, `hermiteQuadRight`,
   `lagrangeQuadThree`, `hermiteQuarticFull`; `natDegree` bounds, nodal/derivative interpolation,
   uniqueness, degree-4 non-uniqueness without derivative data, midpoint values at $x_0 \pm h/2$,
   central Taylor identities, unique optimal weights $(1/16, 9/16, 3/8)$ (mirror
   $(9/16, 1/16, 3/8)$), and midpoint-derivative impossibility.
2. **First-derivative-reconstruction Hermite polynomials**: `hermiteCubicLeft`,
   `hermiteCubicRight`, `hermiteCubicCenter`, `hermiteQuinticFull`; `natDegree` bounds,
   nodal/derivative interpolation, uniqueness in degrees $\le 3, 5$, midpoint derivatives at
   $x_0 \pm h/2$, central Taylor identities, unique optimal weights $(1/112, 15/16, 3/56)$ (mirror
   $(15/16, 1/112, 3/56)$), and quintic exactness separation witnesses.
3. **Taylor truncation error bounds**: explicit $O(h^3)$ and $O(h^5)$ bounds under $C^3$–$C^6$.

## Main declarations

* Value interpolants: `PaperLib.NumericalAnalysis.hermiteQuadLeft`, `hermiteQuadRight`,
  `lagrangeQuadThree`, `hermiteQuarticFull`, `eq_hermiteQuadLeft_of_interp`,
  `eq_hermiteQuadRight_of_interp`, `eq_lagrangeQuadThree_of_interp`,
  `eq_hermiteQuarticFull_of_interp`, `exists_quartic_same_nodal_values_ne_midpoint`,
  `value_optimal_weights_sum`, `hermiteQuarticFull_eval_midpoint_right_eq_convex_comb`,
  `eq_value_optimal_weights_of_midpoint_right`, `not_exists_linear_comb_value_poly_deriv`.
* Derivative interpolants: `PaperLib.NumericalAnalysis.hermiteCubicLeft`, `hermiteCubicRight`,
  `hermiteCubicCenter`, `hermiteQuinticFull`, `eq_hermiteCubicLeft_of_interp`,
  `eq_hermiteCubicRight_of_interp`, `eq_hermiteCubicCenter_of_interp`,
  `eq_hermiteQuinticFull_of_interp`, `deriv_optimal_weights_sum`,
  `hermiteQuinticFull_derivative_eval_midpoint_right_eq_convex_comb`,
  `eq_deriv_optimal_weights_of_midpoint_right`, `hermiteQuarticFull_derivative_quintic_error`,
  `hermiteQuinticFull_derivative_quintic_error`, `value_weights_cubic_deriv_quintic_error`.
* Taylor error bounds: `PaperLib.NumericalAnalysis.abs_hermiteQuadLeft_eval_sub_le`,
  `abs_hermiteQuadRight_eval_sub_le`, `abs_lagrangeQuadThree_eval_sub_le`,
  `abs_hermiteQuarticFull_eval_sub_le`, `abs_hermiteQuarticFull_eval_left_sub_le`,
  `abs_hermiteCubicLeft_deriv_sub_le`, `abs_hermiteCubicRight_deriv_sub_le`,
  `abs_hermiteCubicCenter_deriv_sub_le`, `abs_hermiteQuinticFull_deriv_sub_le`,
  `abs_hermiteQuinticFull_deriv_left_sub_le`.

## References

* Xiaogang Deng and Hanxin Zhang, *Developing High-Order Weighted Compact Nonlinear Schemes*,
  J. Comput. Phys. (2000), `doi:10.1006/jcph.2000.6594`.
* Taku Nonomura and Kozo Fujii, *Effects of difference scheme type in high-order weighted compact
  nonlinear schemes*, J. Comput. Phys. (2009), `doi:10.1016/j.jcp.2009.02.018`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Normalized Affine Stencil Helpers -/

section NormalizedHelpers

private noncomputable def shiftNorm (x₀ h : ℝ) : Polynomial ℝ :=
  Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)
private noncomputable def shiftInv (x₀ h : ℝ) : Polynomial ℝ :=
  Polynomial.C x₀ + Polynomial.C h * Polynomial.X
private noncomputable def poly5 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : Polynomial ℝ :=
  Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₄ * Polynomial.X ^ 4 +
    Polynomial.C a₅ * Polynomial.X ^ 5
private lemma poly5_zero : poly5 0 0 0 0 0 0 = 0 := by simp [poly5]

private lemma natDegree_add_C_mul_X_pow_le {p : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n)
    (a : ℝ) (k : ℕ) (hk : k ≤ n) : (p + Polynomial.C a * Polynomial.X ^ k).natDegree ≤ n :=
  Polynomial.natDegree_add_le_of_degree_le hp ((Polynomial.natDegree_C_mul_X_pow_le a k).trans hk)
private lemma natDegree_comp_shiftNorm_le (p₀ : Polynomial ℝ) (x₀ h : ℝ) :
    (p₀.comp (shiftNorm x₀ h)).natDegree ≤ p₀.natDegree := by
  have hs : (shiftNorm x₀ h).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  simpa only [mul_one] using Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hs)
private lemma natDegree_poly2_le (a₀ a₁ a₂ : ℝ) : (poly5 a₀ a₁ a₂ 0 0 0).natDegree ≤ 2 := by
  simp only [poly5, Polynomial.C_0, zero_mul, add_zero]
  exact natDegree_add_C_mul_X_pow_le (Polynomial.natDegree_add_le_of_degree_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))) a₂ 2 le_rfl
private lemma natDegree_poly3_le (a₀ a₁ a₂ a₃ : ℝ) : (poly5 a₀ a₁ a₂ a₃ 0 0).natDegree ≤ 3 := by
  have h2 := (natDegree_poly2_le a₀ a₁ a₂).trans (Nat.le_succ 2)
  simp only [poly5, Polynomial.C_0, zero_mul, add_zero] at h2 ⊢
  exact natDegree_add_C_mul_X_pow_le h2 a₃ 3 le_rfl
private lemma natDegree_poly4_le (a₀ a₁ a₂ a₃ a₄ : ℝ) : (poly5 a₀ a₁ a₂ a₃ a₄ 0).natDegree ≤ 4 := by
  have h3 := (natDegree_poly3_le a₀ a₁ a₂ a₃).trans (Nat.le_succ 3)
  simp only [poly5, Polynomial.C_0, zero_mul, add_zero] at h3 ⊢
  exact natDegree_add_C_mul_X_pow_le h3 a₄ 4 le_rfl
private lemma natDegree_poly5_le (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (poly5 a₀ a₁ a₂ a₃ a₄ a₅).natDegree ≤ 5 := by
  have h4 := (natDegree_poly4_le a₀ a₁ a₂ a₃ a₄).trans (Nat.le_succ 4)
  simp only [poly5, Polynomial.C_0, zero_mul, add_zero] at h4
  exact natDegree_add_C_mul_X_pow_le h4 a₅ 5 le_rfl
private lemma eval_poly5 (a₀ a₁ a₂ a₃ a₄ a₅ t : ℝ) : (poly5 a₀ a₁ a₂ a₃ a₄ a₅).eval t =
    a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 := by simp [poly5]
private lemma deriv_eval_poly5 (a₀ a₁ a₂ a₃ a₄ a₅ t : ℝ) :
    (poly5 a₀ a₁ a₂ a₃ a₄ a₅).derivative.eval t =
      a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 + 5 * a₅ * t ^ 4 := by
  simp [poly5]; ring
private lemma derivative_comp_shiftNorm (p₀ : Polynomial ℝ) (x₀ h : ℝ) :
    (p₀.comp (shiftNorm x₀ h)).derivative =
      Polynomial.C h⁻¹ * (p₀.derivative.comp (shiftNorm x₀ h)) := by
  rw [Polynomial.derivative_comp, show (shiftNorm x₀ h).derivative = Polynomial.C h⁻¹ by
    simp [shiftNorm], mul_comm]
private lemma derivative_two_comp_shiftNorm (p₀ : Polynomial ℝ) (x₀ h : ℝ) :
    (p₀.comp (shiftNorm x₀ h)).derivative.derivative =
      Polynomial.C (h⁻¹ ^ 2) * (p₀.derivative.derivative.comp (shiftNorm x₀ h)) := by
  rw [derivative_comp_shiftNorm, Polynomial.derivative_C_mul, derivative_comp_shiftNorm,
    ← mul_assoc, ← Polynomial.C_mul, ← sq]
private lemma eval_poly5_center (a₀ a₁ a₂ a₃ a₄ a₅ x₀ h : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).eval x₀ = a₀ := by simp [shiftNorm, poly5]
private lemma eval_poly5_shift {x₀ h : ℝ} (hh : h ≠ 0) (a₀ a₁ a₂ a₃ a₄ a₅ t : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).eval (x₀ + t * h) =
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 := by
  rw [Polynomial.eval_comp]
  have hsn : (shiftNorm x₀ h).eval (x₀ + t * h) = t := by
    simp only [shiftNorm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, add_sub_cancel_left]; field_simp
  rw [hsn, eval_poly5]
private lemma deriv_poly5_center (a₀ a₁ a₂ a₃ a₄ a₅ x₀ h : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).derivative.eval x₀ = h⁻¹ * a₁ := by
  rw [derivative_comp_shiftNorm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    show (shiftNorm x₀ h).eval x₀ = 0 by simp [shiftNorm], deriv_eval_poly5]; simp
private lemma deriv_poly5_shift {x₀ h : ℝ} (hh : h ≠ 0) (a₀ a₁ a₂ a₃ a₄ a₅ t : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).derivative.eval (x₀ + t * h) =
      h⁻¹ * (a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 + 5 * a₅ * t ^ 4) := by
  rw [derivative_comp_shiftNorm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  have hsn : (shiftNorm x₀ h).eval (x₀ + t * h) = t := by
    simp only [shiftNorm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, add_sub_cancel_left]; field_simp
  rw [hsn, deriv_eval_poly5]
private lemma deriv2_poly5_center (a₀ a₁ a₂ a₃ a₄ a₅ x₀ h : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).derivative.derivative.eval x₀ =
      h⁻¹ ^ 2 * (2 * a₂) := by
  rw [derivative_two_comp_shiftNorm, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, show (shiftNorm x₀ h).eval x₀ = 0 by simp [shiftNorm]]
  simp [-mul_eq_mul_left_iff, poly5]; ring
private lemma deriv3_poly5_center (a₀ a₁ a₂ a₃ a₄ a₅ x₀ h : ℝ) :
    ((poly5 a₀ a₁ a₂ a₃ a₄ a₅).comp (shiftNorm x₀ h)).derivative.derivative.derivative.eval x₀ =
      h⁻¹ ^ 3 * (6 * a₃) := by
  rw [derivative_two_comp_shiftNorm, Polynomial.derivative_C_mul, derivative_comp_shiftNorm,
    ← mul_assoc, ← Polynomial.C_mul, show h⁻¹ ^ 2 * h⁻¹ = h⁻¹ ^ 3 by ring,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    show (shiftNorm x₀ h).eval x₀ = 0 by simp [shiftNorm]]
  simp [-mul_eq_mul_left_iff, poly5]; ring

private lemma eq_zero_of_comp_shiftInv_eq_zero {x₀ h : ℝ} (hh : h ≠ 0) {r : Polynomial ℝ}
    (hq : r.comp (shiftInv x₀ h) = 0) : r = 0 := by
  have hinv : (shiftInv x₀ h).comp (shiftNorm x₀ h) = Polynomial.X := by
    simp only [shiftInv, shiftNorm, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hh, Polynomial.C_1, one_mul]; ring
  have hcomp := congrArg (fun p ↦ p.comp (shiftNorm x₀ h)) hq
  rwa [Polynomial.comp_assoc, hinv, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
private lemma sub_comp_shiftInv_natDegree_le {p₁ p₂ : Polynomial ℝ} {d : ℕ}
    (h₁ : p₁.natDegree ≤ d) (h₂ : p₂.natDegree ≤ d) (x₀ h : ℝ) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).natDegree ≤ d := by
  have hr : (p₁ - p₂).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le_of_le h₁ h₂).trans (max_self d).le
  have hi : (shiftInv x₀ h).natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  simpa only [mul_one] using Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hr hi)
private lemma eq_poly5_of_natDegree_le {q : Polynomial ℝ} (hq : q.natDegree ≤ 5) :
    q = poly5 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (q.coeff 4) (q.coeff 5) := by
  simpa [poly5, Finset.sum_range_succ, add_assoc] using
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
private lemma eq_poly2_of_natDegree_le {q : Polynomial ℝ} (hq : q.natDegree ≤ 2) :
    q = poly5 (q.coeff 0) (q.coeff 1) (q.coeff 2) 0 0 0 := by
  simpa [poly5, Finset.sum_range_succ, add_assoc] using
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
private lemma eq_poly3_of_natDegree_le {q : Polynomial ℝ} (hq : q.natDegree ≤ 3) :
    q = poly5 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) 0 0 := by
  simpa [poly5, Finset.sum_range_succ, add_assoc] using
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
private lemma eq_poly4_of_natDegree_le {q : Polynomial ℝ} (hq : q.natDegree ≤ 4) :
    q = poly5 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (q.coeff 4) 0 := by
  simpa [poly5, Finset.sum_range_succ, add_assoc] using
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
private lemma eval_shiftInv_neg1 {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.eval (x₀ - h) = p₂.eval (x₀ - h)) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).eval (-1) = 0 := by
  simp only [shiftInv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub]
  rw [show x₀ + h * (-1) = x₀ - h by ring, hp, sub_self]
private lemma eval_shiftInv_zero {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.eval x₀ = p₂.eval x₀) : ((p₁ - p₂).comp (shiftInv x₀ h)).eval 0 = 0 := by
  simp [shiftInv, Polynomial.eval_comp, hp]
private lemma eval_shiftInv_one {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.eval (x₀ + h) = p₂.eval (x₀ + h)) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).eval 1 = 0 := by simp [shiftInv, Polynomial.eval_comp, hp]
private lemma deriv_shiftInv_neg1 {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.derivative.eval (x₀ - h) = p₂.derivative.eval (x₀ - h)) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).derivative.eval (-1) = 0 := by
  simp only [Polynomial.derivative_comp, shiftInv, Polynomial.derivative_add,
    Polynomial.derivative_C, zero_add, Polynomial.derivative_C_mul_X, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.derivative_sub, Polynomial.eval_sub]
  rw [show x₀ + h * (-1) = x₀ - h by ring, hp, sub_self, mul_zero]
private lemma deriv_shiftInv_zero {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.derivative.eval x₀ = p₂.derivative.eval x₀) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).derivative.eval 0 = 0 := by
  simp [Polynomial.derivative_comp, shiftInv, hp]
private lemma deriv_shiftInv_one {p₁ p₂ : Polynomial ℝ} {x₀ h : ℝ}
    (hp : p₁.derivative.eval (x₀ + h) = p₂.derivative.eval (x₀ + h)) :
    ((p₁ - p₂).comp (shiftInv x₀ h)).derivative.eval 1 = 0 := by
  simp [Polynomial.derivative_comp, shiftInv, hp]

private lemma eq_of_shift_deg2 (x₀ h : ℝ) (hh : h ≠ 0) {p₁ p₂ : Polynomial ℝ}
    (h₁ : p₁.natDegree ≤ 2) (h₂ : p₂.natDegree ≤ 2)
    (hs : let q := (p₁ - p₂).comp (shiftInv x₀ h)
      q.natDegree ≤ 2 → q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 = 0) : p₁ = p₂ := by
  have hqd := sub_comp_shiftInv_natDegree_le h₁ h₂ x₀ h; obtain ⟨c0, c1, c2⟩ := hs hqd
  exact sub_eq_zero.mp (eq_zero_of_comp_shiftInv_eq_zero hh
    (by rw [eq_poly2_of_natDegree_le hqd, c0, c1, c2, poly5_zero]))
private lemma eq_of_shift_deg3 (x₀ h : ℝ) (hh : h ≠ 0) {p₁ p₂ : Polynomial ℝ}
    (h₁ : p₁.natDegree ≤ 3) (h₂ : p₂.natDegree ≤ 3)
    (hs : let q := (p₁ - p₂).comp (shiftInv x₀ h)
      q.natDegree ≤ 3 → q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 3 = 0) :
    p₁ = p₂ := by
  have hqd := sub_comp_shiftInv_natDegree_le h₁ h₂ x₀ h; obtain ⟨c0, c1, c2, c3⟩ := hs hqd
  exact sub_eq_zero.mp (eq_zero_of_comp_shiftInv_eq_zero hh
    (by rw [eq_poly3_of_natDegree_le hqd, c0, c1, c2, c3, poly5_zero]))
private lemma eq_of_shift_deg4 (x₀ h : ℝ) (hh : h ≠ 0) {p₁ p₂ : Polynomial ℝ}
    (h₁ : p₁.natDegree ≤ 4) (h₂ : p₂.natDegree ≤ 4)
    (hs : let q := (p₁ - p₂).comp (shiftInv x₀ h)
      q.natDegree ≤ 4 →
        q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 3 = 0 ∧ q.coeff 4 = 0) :
    p₁ = p₂ := by
  have hqd := sub_comp_shiftInv_natDegree_le h₁ h₂ x₀ h; obtain ⟨c0, c1, c2, c3, c4⟩ := hs hqd
  exact sub_eq_zero.mp (eq_zero_of_comp_shiftInv_eq_zero hh
    (by rw [eq_poly4_of_natDegree_le hqd, c0, c1, c2, c3, c4, poly5_zero]))
private lemma eq_of_shift_deg5 (x₀ h : ℝ) (hh : h ≠ 0) {p₁ p₂ : Polynomial ℝ}
    (h₁ : p₁.natDegree ≤ 5) (h₂ : p₂.natDegree ≤ 5)
    (hs : let q := (p₁ - p₂).comp (shiftInv x₀ h)
      q.natDegree ≤ 5 → q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧
        q.coeff 3 = 0 ∧ q.coeff 4 = 0 ∧ q.coeff 5 = 0) : p₁ = p₂ := by
  have hqd := sub_comp_shiftInv_natDegree_le h₁ h₂ x₀ h; obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hs hqd
  exact sub_eq_zero.mp (eq_zero_of_comp_shiftInv_eq_zero hh
    (by rw [eq_poly5_of_natDegree_le hqd, c0, c1, c2, c3, c4, c5, poly5_zero]))

end NormalizedHelpers

/-! ### 2. Value-Reconstruction Hermite Polynomials -/

section ValueReconstruction

/-- Quadratic Hermite interpolant on `{x₀ - h, x₀}` matching values `uM`, `uC` and derivative
`gM` at `x₀ - h`. -/
noncomputable def hermiteQuadLeft (x₀ h uM uC gM : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (2 * uC - 2 * uM - h * gM) * Polynomial.X +
      Polynomial.C (uC - uM - h * gM) * Polynomial.X ^ 2).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Quadratic Hermite interpolant on `{x₀, x₀ + h}` matching values `uC`, `uP` and derivative
`gP` at `x₀ + h`. -/
noncomputable def hermiteQuadRight (x₀ h uC uP gP : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (-2 * uC + 2 * uP - h * gP) * Polynomial.X +
      Polynomial.C (uC - uP + h * gP) * Polynomial.X ^ 2).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Quadratic Lagrange interpolant on `{x₀ - h, x₀, x₀ + h}` matching values `uM`, `uC`, `uP`. -/
noncomputable def lagrangeQuadThree (x₀ h uM uC uP : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C ((-uM + uP) / 2) * Polynomial.X +
      Polynomial.C ((uM - 2 * uC + uP) / 2) * Polynomial.X ^ 2).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Quartic Hermite interpolant on `{x₀ - h, x₀, x₀ + h}` matching values `uM`, `uC`, `uP` and
derivatives `gM`, `gP` at `x₀ - h`, `x₀ + h`. -/
noncomputable def hermiteQuarticFull (x₀ h uM uC uP gM gP : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC +
      Polynomial.C ((-3 * uM + 3 * uP - h * gM - h * gP) / 4) * Polynomial.X +
      Polynomial.C ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4) * Polynomial.X ^ 2 +
      Polynomial.C ((uM - uP + h * gM + h * gP) / 4) * Polynomial.X ^ 3 +
      Polynomial.C ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4) * Polynomial.X ^ 4).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

lemma hermiteQuadLeft_def (x₀ h uM uC gM : ℝ) : hermiteQuadLeft x₀ h uM uC gM =
    (Polynomial.C uC + Polynomial.C (2 * uC - 2 * uM - h * gM) * Polynomial.X +
        Polynomial.C (uC - uM - h * gM) * Polynomial.X ^ 2).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma hermiteQuadRight_def (x₀ h uC uP gP : ℝ) : hermiteQuadRight x₀ h uC uP gP =
    (Polynomial.C uC + Polynomial.C (-2 * uC + 2 * uP - h * gP) * Polynomial.X +
        Polynomial.C (uC - uP + h * gP) * Polynomial.X ^ 2).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma lagrangeQuadThree_def (x₀ h uM uC uP : ℝ) : lagrangeQuadThree x₀ h uM uC uP =
    (Polynomial.C uC + Polynomial.C ((-uM + uP) / 2) * Polynomial.X +
        Polynomial.C ((uM - 2 * uC + uP) / 2) * Polynomial.X ^ 2).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma hermiteQuarticFull_def (x₀ h uM uC uP gM gP : ℝ) :
    hermiteQuarticFull x₀ h uM uC uP gM gP =
      (Polynomial.C uC + Polynomial.C ((-3 * uM + 3 * uP - h * gM - h * gP) / 4) * Polynomial.X +
          Polynomial.C ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4) * Polynomial.X ^ 2 +
          Polynomial.C ((uM - uP + h * gM + h * gP) / 4) * Polynomial.X ^ 3 +
          Polynomial.C ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4) *
            Polynomial.X ^ 4).comp (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl

private lemma hermiteQuadLeft_eq (x₀ h uM uC gM : ℝ) : hermiteQuadLeft x₀ h uM uC gM =
    (poly5 uC (2 * uC - 2 * uM - h * gM) (uC - uM - h * gM) 0 0 0).comp (shiftNorm x₀ h) := by
  simp [hermiteQuadLeft, poly5, shiftNorm]
private lemma hermiteQuadRight_eq (x₀ h uC uP gP : ℝ) : hermiteQuadRight x₀ h uC uP gP =
    (poly5 uC (-2 * uC + 2 * uP - h * gP) (uC - uP + h * gP) 0 0 0).comp
      (shiftNorm x₀ h) := by simp [hermiteQuadRight, poly5, shiftNorm]
private lemma lagrangeQuadThree_eq (x₀ h uM uC uP : ℝ) : lagrangeQuadThree x₀ h uM uC uP =
    (poly5 uC ((-uM + uP) / 2) ((uM - 2 * uC + uP) / 2) 0 0 0).comp (shiftNorm x₀ h) := by
  simp [lagrangeQuadThree, poly5, shiftNorm]
private lemma hermiteQuarticFull_eq (x₀ h uM uC uP gM gP : ℝ) :
    hermiteQuarticFull x₀ h uM uC uP gM gP =
      (poly5 uC ((-3 * uM + 3 * uP - h * gM - h * gP) / 4)
        ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4) ((uM - uP + h * gM + h * gP) / 4)
        ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4) 0).comp (shiftNorm x₀ h) := by
  simp [hermiteQuarticFull, poly5, shiftNorm]

@[simp, grind =] lemma hermiteQuadLeft_zero (x₀ h : ℝ) :
    hermiteQuadLeft x₀ h 0 0 0 = 0 := by simp [hermiteQuadLeft]
@[simp, grind =] lemma hermiteQuadRight_zero (x₀ h : ℝ) :
    hermiteQuadRight x₀ h 0 0 0 = 0 := by simp [hermiteQuadRight]
@[simp, grind =] lemma lagrangeQuadThree_zero (x₀ h : ℝ) :
    lagrangeQuadThree x₀ h 0 0 0 = 0 := by simp [lagrangeQuadThree]
@[simp, grind =] lemma hermiteQuarticFull_zero (x₀ h : ℝ) :
    hermiteQuarticFull x₀ h 0 0 0 0 0 = 0 := by simp [hermiteQuarticFull]

/-- `hermiteQuadLeft` has `natDegree ≤ 2`. -/
theorem natDegree_hermiteQuadLeft_le (x₀ h uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).natDegree ≤ 2 := by
  rw [hermiteQuadLeft_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly2_le _ _ _)
/-- `hermiteQuadRight` has `natDegree ≤ 2`. -/
theorem natDegree_hermiteQuadRight_le (x₀ h uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).natDegree ≤ 2 := by
  rw [hermiteQuadRight_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly2_le _ _ _)
/-- `lagrangeQuadThree` has `natDegree ≤ 2`. -/
theorem natDegree_lagrangeQuadThree_le (x₀ h uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).natDegree ≤ 2 := by
  rw [lagrangeQuadThree_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly2_le _ _ _)
/-- `hermiteQuarticFull` has `natDegree ≤ 4`. -/
theorem natDegree_hermiteQuarticFull_le (x₀ h uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).natDegree ≤ 4 := by
  rw [hermiteQuarticFull_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly4_le _ _ _ _ _)

/-- For `h ≠ 0`, `(hermiteQuadLeft ...).eval (x₀ - h) = uM`. -/
theorem hermiteQuadLeft_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuadLeft_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem hermiteQuadLeft_eval_center (x₀ h uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).eval x₀ = uC := by rw [hermiteQuadLeft_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteQuadLeft ...).derivative.eval (x₀ - h) = gM`. -/
theorem hermiteQuadLeft_derivative_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).derivative.eval (x₀ - h) = gM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuadLeft_eq, deriv_poly5_shift hh]; field_simp
  ring
@[simp, grind =] theorem hermiteQuadRight_eval_center (x₀ h uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).eval x₀ = uC := by rw [hermiteQuadRight_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteQuadRight ...).eval (x₀ + h) = uP`. -/
theorem hermiteQuadRight_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuadRight_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteQuadRight ...).derivative.eval (x₀ + h) = gP`. -/
theorem hermiteQuadRight_derivative_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).derivative.eval (x₀ + h) = gP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuadRight_eq, deriv_poly5_shift hh]; field_simp; ring
/-- For `h ≠ 0`, `(lagrangeQuadThree ...).eval (x₀ - h) = uM`. -/
theorem lagrangeQuadThree_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, lagrangeQuadThree_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem lagrangeQuadThree_eval_center (x₀ h uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval x₀ = uC := by
  rw [lagrangeQuadThree_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(lagrangeQuadThree ...).eval (x₀ + h) = uP`. -/
theorem lagrangeQuadThree_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, lagrangeQuadThree_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteQuarticFull ...).eval (x₀ - h) = uM`. -/
theorem hermiteQuarticFull_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuarticFull_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem hermiteQuarticFull_eval_center (x₀ h uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).eval x₀ = uC := by
  rw [hermiteQuarticFull_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteQuarticFull ...).eval (x₀ + h) = uP`. -/
theorem hermiteQuarticFull_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuarticFull_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteQuarticFull ...).derivative.eval (x₀ - h) = gM`. -/
theorem hermiteQuarticFull_derivative_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).derivative.eval (x₀ - h) = gM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuarticFull_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- For `h ≠ 0`, `(hermiteQuarticFull ...).derivative.eval (x₀ + h) = gP`. -/
theorem hermiteQuarticFull_derivative_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).derivative.eval (x₀ + h) = gP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuarticFull_eq, deriv_poly5_shift hh]
  field_simp; ring

/-- Uniqueness of `hermiteQuadLeft` (`h ≠ 0`, `natDegree ≤ 2`). -/
theorem eq_hermiteQuadLeft_of_interp {x₀ h uM uC gM : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 2) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hgL : p.derivative.eval (x₀ - h) = gM) : p = hermiteQuadLeft x₀ h uM uC gM := by
  refine eq_of_shift_deg2 x₀ h hh hp (natDegree_hermiteQuadLeft_le x₀ h uM uC gM) fun h2 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (hermiteQuadLeft_eval_left hh uM uC gM).symm)
  have eC := eval_shiftInv_zero (h := h) (hC.trans (hermiteQuadLeft_eval_center x₀ h uM uC gM).symm)
  have edM :=
    deriv_shiftInv_neg1 (hgL.trans (hermiteQuadLeft_derivative_eval_left hh uM uC gM).symm)
  rw [eq_poly2_of_natDegree_le h2, eval_poly5] at eM eC
  rw [eq_poly2_of_natDegree_le h2, deriv_eval_poly5] at edM
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Uniqueness of `hermiteQuadRight` (`h ≠ 0`, `natDegree ≤ 2`). -/
theorem eq_hermiteQuadRight_of_interp {x₀ h uC uP gP : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 2) (hC : p.eval x₀ = uC) (hR : p.eval (x₀ + h) = uP)
    (hgR : p.derivative.eval (x₀ + h) = gP) : p = hermiteQuadRight x₀ h uC uP gP := by
  refine eq_of_shift_deg2 x₀ h hh hp (natDegree_hermiteQuadRight_le x₀ h uC uP gP) fun h2 ↦ ?_
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteQuadRight_eval_center x₀ h uC uP gP).symm)
  have eP := eval_shiftInv_one (hR.trans (hermiteQuadRight_eval_right hh uC uP gP).symm)
  have edP :=
    deriv_shiftInv_one (hgR.trans (hermiteQuadRight_derivative_eval_right hh uC uP gP).symm)
  rw [eq_poly2_of_natDegree_le h2, eval_poly5] at eC eP
  rw [eq_poly2_of_natDegree_le h2, deriv_eval_poly5] at edP
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Uniqueness of `lagrangeQuadThree` (`h ≠ 0`, `natDegree ≤ 2`). -/
theorem eq_lagrangeQuadThree_of_interp {x₀ h uM uC uP : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 2) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hR : p.eval (x₀ + h) = uP) : p = lagrangeQuadThree x₀ h uM uC uP := by
  refine eq_of_shift_deg2 x₀ h hh hp (natDegree_lagrangeQuadThree_le x₀ h uM uC uP) fun h2 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (lagrangeQuadThree_eval_left hh uM uC uP).symm)
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (lagrangeQuadThree_eval_center x₀ h uM uC uP).symm)
  have eP := eval_shiftInv_one (hR.trans (lagrangeQuadThree_eval_right hh uM uC uP).symm)
  rw [eq_poly2_of_natDegree_le h2, eval_poly5] at eM eC eP
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Uniqueness of `hermiteQuarticFull` (`h ≠ 0`, `natDegree ≤ 4`). -/
theorem eq_hermiteQuarticFull_of_interp {x₀ h uM uC uP gM gP : ℝ} (hh : h ≠ 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hR : p.eval (x₀ + h) = uP) (hgL : p.derivative.eval (x₀ - h) = gM)
    (hgR : p.derivative.eval (x₀ + h) = gP) : p = hermiteQuarticFull x₀ h uM uC uP gM gP := by
  refine eq_of_shift_deg4 x₀ h hh hp (natDegree_hermiteQuarticFull_le x₀ h uM uC uP gM gP)
    fun h4 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (hermiteQuarticFull_eval_left hh uM uC uP gM gP).symm)
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteQuarticFull_eval_center x₀ h uM uC uP gM gP).symm)
  have eP := eval_shiftInv_one (hR.trans (hermiteQuarticFull_eval_right hh uM uC uP gM gP).symm)
  have edM :=
    deriv_shiftInv_neg1 (hgL.trans (hermiteQuarticFull_derivative_eval_left hh uM uC uP gM gP).symm)
  have edP :=
    deriv_shiftInv_one (hgR.trans (hermiteQuarticFull_derivative_eval_right hh uM uC uP gM gP).symm)
  rw [eq_poly4_of_natDegree_le h4, eval_poly5] at eM eC eP
  rw [eq_poly4_of_natDegree_le h4, deriv_eval_poly5] at edM edP
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Midpoint evaluation of `hermiteQuadLeft` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuadLeft_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ + h / 2) =
      -(5 / 4) * uM + (9 / 4) * uC - (3 * h / 4) * gM := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuadLeft_eq, eval_poly5_shift hh]; ring
/-- Midpoint evaluation of `hermiteQuadRight` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuadRight_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).eval (x₀ + h / 2) =
      (1 / 4) * uC + (3 / 4) * uP - (h / 4) * gP := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuadRight_eq, eval_poly5_shift hh]; ring
/-- Midpoint evaluation of `lagrangeQuadThree` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem lagrangeQuadThree_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ + h / 2) =
      -(1 / 8) * uM + (3 / 4) * uC + (3 / 8) * uP := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, lagrangeQuadThree_eq, eval_poly5_shift hh]; ring
/-- Midpoint evaluation of `hermiteQuarticFull` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuarticFull_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ + h / 2) =
      -(1 / 8) * uM + (9 / 16) * uC + (9 / 16) * uP - (3 * h / 64) * (gM + 3 * gP) := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuarticFull_eq, eval_poly5_shift hh]; ring
/-- Mirror midpoint evaluation of `hermiteQuadLeft` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteQuadLeft_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ - h / 2) =
      (3 / 4) * uM + (1 / 4) * uC + (h / 4) * gM := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteQuadLeft_eq, eval_poly5_shift hh]; ring
/-- Mirror midpoint evaluation of `hermiteQuadRight` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteQuadRight_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).eval (x₀ - h / 2) =
      (9 / 4) * uC - (5 / 4) * uP + (3 * h / 4) * gP := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteQuadRight_eq, eval_poly5_shift hh]; ring
/-- Mirror midpoint evaluation of `lagrangeQuadThree` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem lagrangeQuadThree_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ - h / 2) =
      (3 / 8) * uM + (3 / 4) * uC - (1 / 8) * uP := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, lagrangeQuadThree_eq, eval_poly5_shift hh]
  ring
/-- Mirror midpoint evaluation of `hermiteQuarticFull` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteQuarticFull_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ - h / 2) =
      (9 / 16) * uM + (9 / 16) * uC - (1 / 8) * uP + (3 * h / 64) * (3 * gM + gP) := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteQuarticFull_eq, eval_poly5_shift hh]
  ring

/-- Non-uniqueness without derivative data: for `h ≠ 0`, nodal values `(uM, uC, uP)` alone do
not determine `p.eval (x₀ + h / 2)` among polynomials of `natDegree ≤ 4`. -/
theorem exists_quartic_same_nodal_values_ne_midpoint {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    ∃ p q : Polynomial ℝ, p.natDegree ≤ 4 ∧ q.natDegree ≤ 4 ∧
      p.eval (x₀ - h) = uM ∧ p.eval x₀ = uC ∧ p.eval (x₀ + h) = uP ∧
      q.eval (x₀ - h) = uM ∧ q.eval x₀ = uC ∧ q.eval (x₀ + h) = uP ∧
      p.eval (x₀ + h / 2) ≠ q.eval (x₀ + h / 2) := by
  refine ⟨hermiteQuarticFull x₀ h uM uC uP 0 0, hermiteQuarticFull x₀ h uM uC uP 1 0,
    natDegree_hermiteQuarticFull_le _ _ _ _ _ _ _,
    natDegree_hermiteQuarticFull_le _ _ _ _ _ _ _,
    hermiteQuarticFull_eval_left hh _ _ _ _ _, hermiteQuarticFull_eval_center _ _ _ _ _ _ _,
    hermiteQuarticFull_eval_right hh _ _ _ _ _, hermiteQuarticFull_eval_left hh _ _ _ _ _,
    hermiteQuarticFull_eval_center _ _ _ _ _ _ _, hermiteQuarticFull_eval_right hh _ _ _ _ _, ?_⟩
  rw [hermiteQuarticFull_eval_midpoint_right hh, hermiteQuarticFull_eval_midpoint_right hh]
  intro heq; exact hh (by linarith)

/-- First derivative of `hermiteQuadLeft` at `x₀` when `h ≠ 0`. -/
theorem hermiteQuadLeft_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).derivative.eval x₀ = (-2 * uM + 2 * uC - h * gM) / h := by
  rw [hermiteQuadLeft_eq, deriv_poly5_center]; field_simp; ring
/-- Second derivative of `hermiteQuadLeft` at `x₀` when `h ≠ 0`. -/
theorem hermiteQuadLeft_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).derivative.derivative.eval x₀ =
      (-2 * uM + 2 * uC - 2 * h * gM) / h ^ 2 := by
  rw [hermiteQuadLeft_eq, deriv2_poly5_center]; field_simp; ring
/-- First derivative of `hermiteQuadRight` at `x₀` when `h ≠ 0`. -/
theorem hermiteQuadRight_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).derivative.eval x₀ = (-2 * uC + 2 * uP - h * gP) / h := by
  rw [hermiteQuadRight_eq, deriv_poly5_center]; field_simp
/-- Second derivative of `hermiteQuadRight` at `x₀` when `h ≠ 0`. -/
theorem hermiteQuadRight_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).derivative.derivative.eval x₀ =
      (2 * uC - 2 * uP + 2 * h * gP) / h ^ 2 := by
  rw [hermiteQuadRight_eq, deriv2_poly5_center]; field_simp
/-- First derivative of `lagrangeQuadThree` at `x₀` when `h ≠ 0`. -/
theorem lagrangeQuadThree_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).derivative.eval x₀ = (-uM + uP) / (2 * h) := by
  rw [lagrangeQuadThree_eq, deriv_poly5_center]; field_simp
/-- Second derivative of `lagrangeQuadThree` at `x₀` when `h ≠ 0`. -/
theorem lagrangeQuadThree_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).derivative.derivative.eval x₀ =
      (uM - 2 * uC + uP) / h ^ 2 := by
  rw [lagrangeQuadThree_eq, deriv2_poly5_center]; field_simp

/-- Taylor form at `x₀` for `hermiteQuadLeft` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuadLeft_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ + h / 2) =
      uC + (hermiteQuadLeft x₀ h uM uC gM).derivative.eval x₀ * (h / 2) +
        (hermiteQuadLeft x₀ h uM uC gM).derivative.derivative.eval x₀ * (h ^ 2 / 8) := by
  rw [hermiteQuadLeft_eval_midpoint_right hh, hermiteQuadLeft_derivative_eval_center hh,
    hermiteQuadLeft_derivative_two_eval_center hh]; field_simp; ring
/-- Taylor form at `x₀` for `hermiteQuadRight` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuadRight_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).eval (x₀ + h / 2) =
      uC + (hermiteQuadRight x₀ h uC uP gP).derivative.eval x₀ * (h / 2) +
        (hermiteQuadRight x₀ h uC uP gP).derivative.derivative.eval x₀ * (h ^ 2 / 8) := by
  rw [hermiteQuadRight_eval_midpoint_right hh, hermiteQuadRight_derivative_eval_center hh,
    hermiteQuadRight_derivative_two_eval_center hh]; field_simp; ring
/-- Taylor form at `x₀` for `lagrangeQuadThree` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem lagrangeQuadThree_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ + h / 2) =
      uC + (lagrangeQuadThree x₀ h uM uC uP).derivative.eval x₀ * (h / 2) +
        (lagrangeQuadThree x₀ h uM uC uP).derivative.derivative.eval x₀ * (h ^ 2 / 8) := by
  rw [lagrangeQuadThree_eval_midpoint_right hh, lagrangeQuadThree_derivative_eval_center hh,
    lagrangeQuadThree_derivative_two_eval_center hh]; field_simp; ring

/-- Optimal convex weights `(1 / 16, 9 / 16, 3 / 8)` for value reconstruction sum to `1`. -/
theorem value_optimal_weights_sum : (1 / 16 : ℝ) + 9 / 16 + 3 / 8 = 1 := by norm_num
/-- Convex-combination identity at `x₀ + h / 2` (`h ≠ 0`) with weights `(1 / 16, 9 / 16, 3 / 8)`.
-/
theorem hermiteQuarticFull_eval_midpoint_right_eq_convex_comb {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gP : ℝ) :
    (1 / 16 : ℝ) * (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ + h / 2) +
        (9 / 16 : ℝ) * (hermiteQuadRight x₀ h uC uP gP).eval (x₀ + h / 2) +
        (3 / 8 : ℝ) * (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ + h / 2) =
      (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ + h / 2) := by
  rw [hermiteQuadLeft_eval_midpoint_right hh, hermiteQuadRight_eval_midpoint_right hh,
    lagrangeQuadThree_eval_midpoint_right hh, hermiteQuarticFull_eval_midpoint_right hh]; ring
/-- Mirror convex-combination identity at `x₀ - h / 2` (`h ≠ 0`) with weights
`(9 / 16, 1 / 16, 3 / 8)`. -/
theorem hermiteQuarticFull_eval_midpoint_left_eq_convex_comb {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gP : ℝ) :
    (9 / 16 : ℝ) * (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ - h / 2) +
        (1 / 16 : ℝ) * (hermiteQuadRight x₀ h uC uP gP).eval (x₀ - h / 2) +
        (3 / 8 : ℝ) * (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ - h / 2) =
      (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ - h / 2) := by
  rw [hermiteQuadLeft_eval_midpoint_left hh, hermiteQuadRight_eval_midpoint_left hh,
    lagrangeQuadThree_eval_midpoint_left hh, hermiteQuarticFull_eval_midpoint_left hh]; ring
/-- Uniqueness of `(1 / 16, 9 / 16, 3 / 8)` among universal value-combination weights (`h ≠ 0`). -/
theorem eq_value_optimal_weights_of_midpoint_right {x₀ h d₁ d₂ d₃ : ℝ} (hh : h ≠ 0)
    (hd : ∀ uM uC uP gM gP : ℝ,
      d₁ * (hermiteQuadLeft x₀ h uM uC gM).eval (x₀ + h / 2) +
        d₂ * (hermiteQuadRight x₀ h uC uP gP).eval (x₀ + h / 2) +
        d₃ * (lagrangeQuadThree x₀ h uM uC uP).eval (x₀ + h / 2) =
      (hermiteQuarticFull x₀ h uM uC uP gM gP).eval (x₀ + h / 2)) :
    d₁ = 1 / 16 ∧ d₂ = 9 / 16 ∧ d₃ = 3 / 8 := by
  have hgM := hd 0 0 0 1 0; have hgP := hd 0 0 0 0 1; have huC := hd 0 1 0 0 0
  simp only [hermiteQuadLeft_eval_midpoint_right hh, hermiteQuadRight_eval_midpoint_right hh,
    lagrangeQuadThree_eval_midpoint_right hh, hermiteQuarticFull_eval_midpoint_right hh]
    at hgM hgP huC
  have hd1 : d₁ = 1 / 16 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (d₁ - 1 / 16) * h = 0)).resolve_right hh)
  have hd2 : d₂ = 9 / 16 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (d₂ - 9 / 16) * h = 0)).resolve_right hh)
  exact ⟨hd1, hd2, by linarith⟩
/-- Midpoint derivative of `hermiteQuarticFull` at `x₀ + h / 2` when `h ≠ 0`. -/
theorem hermiteQuarticFull_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gP : ℝ) :
    (hermiteQuarticFull x₀ h uM uC uP gM gP).derivative.eval (x₀ + h / 2) =
      (3 * uM - 24 * uC + 21 * uP + h * gM - 3 * h * gP) / (16 * h) := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuarticFull_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `hermiteQuadLeft` at `x₀ + h / 2` when `h ≠ 0`. -/
theorem hermiteQuadLeft_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM : ℝ) :
    (hermiteQuadLeft x₀ h uM uC gM).derivative.eval (x₀ + h / 2) =
      (-3 * uM + 3 * uC - 2 * h * gM) / h := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuadLeft_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `hermiteQuadRight` at `x₀ + h / 2` when `h ≠ 0`. -/
theorem hermiteQuadRight_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gP : ℝ) :
    (hermiteQuadRight x₀ h uC uP gP).derivative.eval (x₀ + h / 2) = (-uC + uP) / h := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuadRight_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `lagrangeQuadThree` at `x₀ + h / 2` when `h ≠ 0`. -/
theorem lagrangeQuadThree_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP : ℝ) :
    (lagrangeQuadThree x₀ h uM uC uP).derivative.eval (x₀ + h / 2) = (-uC + uP) / h := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, lagrangeQuadThree_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Impossibility of recovering `(hermiteQuarticFull ...).derivative.eval (x₀ + h / 2)` as a
linear combination of the midpoint derivatives of the three quadratic value sub-stencils (`h ≠ 0`).
-/
theorem not_exists_linear_comb_value_poly_deriv {x₀ h : ℝ} (hh : h ≠ 0) :
    ¬ ∃ c₁ c₂ c₃ : ℝ, ∀ uM uC uP gM gP : ℝ,
      c₁ * (hermiteQuadLeft x₀ h uM uC gM).derivative.eval (x₀ + h / 2) +
        c₂ * (hermiteQuadRight x₀ h uC uP gP).derivative.eval (x₀ + h / 2) +
        c₃ * (lagrangeQuadThree x₀ h uM uC uP).derivative.eval (x₀ + h / 2) =
      (hermiteQuarticFull x₀ h uM uC uP gM gP).derivative.eval (x₀ + h / 2) := by
  rintro ⟨c₁, c₂, c₃, hc⟩; have hgP := hc 0 0 0 0 1
  rw [hermiteQuadLeft_derivative_eval_midpoint_right hh,
    hermiteQuadRight_derivative_eval_midpoint_right hh,
    lagrangeQuadThree_derivative_eval_midpoint_right hh,
    hermiteQuarticFull_derivative_eval_midpoint_right hh] at hgP
  simp only [mul_zero, add_zero, zero_sub, sub_zero, neg_zero, zero_div, mul_one] at hgP
  have h16 : -(3 * h) / (16 * h) = -(3 / 16) := by field_simp
  rw [h16] at hgP; linarith

end ValueReconstruction

/-! ### 3. First-Derivative-Reconstruction Hermite Polynomials -/

section DerivativeReconstruction

/-- Cubic Hermite interpolant on `{x₀ - h, x₀}` matching values `uM`, `uC` and derivatives `gM`,
`gC` at `x₀ - h`, `x₀`. -/
noncomputable def hermiteCubicLeft (x₀ h uM uC gM gC : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
      Polynomial.C (3 * uM - 3 * uC + h * gM + 2 * h * gC) * Polynomial.X ^ 2 +
      Polynomial.C (2 * uM - 2 * uC + h * gM + h * gC) * Polynomial.X ^ 3).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Cubic Hermite interpolant on `{x₀, x₀ + h}` matching values `uC`, `uP` and derivatives `gC`,
`gP` at `x₀`, `x₀ + h`. -/
noncomputable def hermiteCubicRight (x₀ h uC uP gC gP : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
      Polynomial.C (-3 * uC + 3 * uP - 2 * h * gC - h * gP) * Polynomial.X ^ 2 +
      Polynomial.C (2 * uC - 2 * uP + h * gC + h * gP) * Polynomial.X ^ 3).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Cubic Hermite interpolant on `{x₀ - h, x₀, x₀ + h}` matching values `uM`, `uC`, `uP` and
central derivative `gC` at `x₀`. -/
noncomputable def hermiteCubicCenter (x₀ h uM uC uP gC : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
      Polynomial.C ((uM - 2 * uC + uP) / 2) * Polynomial.X ^ 2 +
      Polynomial.C ((-uM + uP - 2 * h * gC) / 2) * Polynomial.X ^ 3).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

/-- Quintic Hermite interpolant on `{x₀ - h, x₀, x₀ + h}` matching values `uM`, `uC`, `uP` and
derivatives `gM`, `gC`, `gP` at `x₀ - h`, `x₀`, `x₀ + h`. -/
noncomputable def hermiteQuinticFull (x₀ h uM uC uP gM gC gP : ℝ) : Polynomial ℝ :=
  (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
      Polynomial.C ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4) * Polynomial.X ^ 2 +
      Polynomial.C ((-5 * uM + 5 * uP - h * gM - 8 * h * gC - h * gP) / 4) * Polynomial.X ^ 3 +
      Polynomial.C ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4) * Polynomial.X ^ 4 +
      Polynomial.C ((3 * uM - 3 * uP + h * gM + 4 * h * gC + h * gP) / 4) *
        Polynomial.X ^ 5).comp
    (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))

lemma hermiteCubicLeft_def (x₀ h uM uC gM gC : ℝ) : hermiteCubicLeft x₀ h uM uC gM gC =
    (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
        Polynomial.C (3 * uM - 3 * uC + h * gM + 2 * h * gC) * Polynomial.X ^ 2 +
        Polynomial.C (2 * uM - 2 * uC + h * gM + h * gC) * Polynomial.X ^ 3).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma hermiteCubicRight_def (x₀ h uC uP gC gP : ℝ) : hermiteCubicRight x₀ h uC uP gC gP =
    (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
        Polynomial.C (-3 * uC + 3 * uP - 2 * h * gC - h * gP) * Polynomial.X ^ 2 +
        Polynomial.C (2 * uC - 2 * uP + h * gC + h * gP) * Polynomial.X ^ 3).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma hermiteCubicCenter_def (x₀ h uM uC uP gC : ℝ) : hermiteCubicCenter x₀ h uM uC uP gC =
    (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
        Polynomial.C ((uM - 2 * uC + uP) / 2) * Polynomial.X ^ 2 +
        Polynomial.C ((-uM + uP - 2 * h * gC) / 2) * Polynomial.X ^ 3).comp
      (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl
lemma hermiteQuinticFull_def (x₀ h uM uC uP gM gC gP : ℝ) :
    hermiteQuinticFull x₀ h uM uC uP gM gC gP =
      (Polynomial.C uC + Polynomial.C (h * gC) * Polynomial.X +
          Polynomial.C ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4) * Polynomial.X ^ 2 +
          Polynomial.C ((-5 * uM + 5 * uP - h * gM - 8 * h * gC - h * gP) / 4) *
            Polynomial.X ^ 3 +
          Polynomial.C ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4) *
            Polynomial.X ^ 4 +
          Polynomial.C ((3 * uM - 3 * uP + h * gM + 4 * h * gC + h * gP) / 4) *
            Polynomial.X ^ 5).comp (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)) := by rfl

private lemma hermiteCubicLeft_eq (x₀ h uM uC gM gC : ℝ) : hermiteCubicLeft x₀ h uM uC gM gC =
    (poly5 uC (h * gC) (3 * uM - 3 * uC + h * gM + 2 * h * gC)
      (2 * uM - 2 * uC + h * gM + h * gC) 0 0).comp (shiftNorm x₀ h) := by
  simp [hermiteCubicLeft, poly5, shiftNorm]
private lemma hermiteCubicRight_eq (x₀ h uC uP gC gP : ℝ) : hermiteCubicRight x₀ h uC uP gC gP =
    (poly5 uC (h * gC) (-3 * uC + 3 * uP - 2 * h * gC - h * gP)
      (2 * uC - 2 * uP + h * gC + h * gP) 0 0).comp (shiftNorm x₀ h) := by
  simp [hermiteCubicRight, poly5, shiftNorm]
private lemma hermiteCubicCenter_eq (x₀ h uM uC uP gC : ℝ) : hermiteCubicCenter x₀ h uM uC uP gC =
    (poly5 uC (h * gC) ((uM - 2 * uC + uP) / 2) ((-uM + uP - 2 * h * gC) / 2) 0 0).comp
      (shiftNorm x₀ h) := by simp [hermiteCubicCenter, poly5, shiftNorm]
private lemma hermiteQuinticFull_eq (x₀ h uM uC uP gM gC gP : ℝ) :
    hermiteQuinticFull x₀ h uM uC uP gM gC gP =
      (poly5 uC (h * gC) ((4 * uM - 8 * uC + 4 * uP + h * gM - h * gP) / 4)
        ((-5 * uM + 5 * uP - h * gM - 8 * h * gC - h * gP) / 4)
        ((-2 * uM + 4 * uC - 2 * uP - h * gM + h * gP) / 4)
        ((3 * uM - 3 * uP + h * gM + 4 * h * gC + h * gP) / 4)).comp (shiftNorm x₀ h) := rfl

@[simp, grind =] lemma hermiteCubicLeft_zero (x₀ h : ℝ) :
    hermiteCubicLeft x₀ h 0 0 0 0 = 0 := by simp [hermiteCubicLeft]
@[simp, grind =] lemma hermiteCubicRight_zero (x₀ h : ℝ) :
    hermiteCubicRight x₀ h 0 0 0 0 = 0 := by simp [hermiteCubicRight]
@[simp, grind =] lemma hermiteCubicCenter_zero (x₀ h : ℝ) :
    hermiteCubicCenter x₀ h 0 0 0 0 = 0 := by simp [hermiteCubicCenter]
@[simp, grind =] lemma hermiteQuinticFull_zero (x₀ h : ℝ) :
    hermiteQuinticFull x₀ h 0 0 0 0 0 0 = 0 := by simp [hermiteQuinticFull]

/-- `hermiteCubicLeft` has `natDegree ≤ 3`. -/
theorem natDegree_hermiteCubicLeft_le (x₀ h uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).natDegree ≤ 3 := by
  rw [hermiteCubicLeft_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly3_le _ _ _ _)
/-- `hermiteCubicRight` has `natDegree ≤ 3`. -/
theorem natDegree_hermiteCubicRight_le (x₀ h uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).natDegree ≤ 3 := by
  rw [hermiteCubicRight_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly3_le _ _ _ _)
/-- `hermiteCubicCenter` has `natDegree ≤ 3`. -/
theorem natDegree_hermiteCubicCenter_le (x₀ h uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).natDegree ≤ 3 := by
  rw [hermiteCubicCenter_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly3_le _ _ _ _)
/-- `hermiteQuinticFull` has `natDegree ≤ 5`. -/
theorem natDegree_hermiteQuinticFull_le (x₀ h uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).natDegree ≤ 5 := by
  rw [hermiteQuinticFull_eq]
  exact (natDegree_comp_shiftNorm_le _ x₀ h).trans (natDegree_poly5_le _ _ _ _ _ _)

/-- For `h ≠ 0`, `(hermiteCubicLeft ...).eval (x₀ - h) = uM`. -/
theorem hermiteCubicLeft_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteCubicLeft_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem hermiteCubicLeft_eval_center (x₀ h uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).eval x₀ = uC := by
  rw [hermiteCubicLeft_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteCubicLeft ...).derivative.eval (x₀ - h) = gM`. -/
theorem hermiteCubicLeft_derivative_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ - h) = gM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteCubicLeft_eq, deriv_poly5_shift hh]; field_simp
  ring
/-- For `h ≠ 0`, `(hermiteCubicLeft ...).derivative.eval x₀ = gC`. -/
theorem hermiteCubicLeft_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval x₀ = gC := by
  rw [hermiteCubicLeft_eq, deriv_poly5_center]; field_simp
@[simp, grind =] theorem hermiteCubicRight_eval_center (x₀ h uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).eval x₀ = uC := by
  rw [hermiteCubicRight_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteCubicRight ...).eval (x₀ + h) = uP`. -/
theorem hermiteCubicRight_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteCubicRight_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteCubicRight ...).derivative.eval x₀ = gC`. -/
theorem hermiteCubicRight_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval x₀ = gC := by
  rw [hermiteCubicRight_eq, deriv_poly5_center]; field_simp
/-- For `h ≠ 0`, `(hermiteCubicRight ...).derivative.eval (x₀ + h) = gP`. -/
theorem hermiteCubicRight_derivative_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ + h) = gP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteCubicRight_eq, deriv_poly5_shift hh]; field_simp
  ring
/-- For `h ≠ 0`, `(hermiteCubicCenter ...).eval (x₀ - h) = uM`. -/
theorem hermiteCubicCenter_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteCubicCenter_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem hermiteCubicCenter_eval_center (x₀ h uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).eval x₀ = uC := by
  rw [hermiteCubicCenter_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteCubicCenter ...).eval (x₀ + h) = uP`. -/
theorem hermiteCubicCenter_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteCubicCenter_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteCubicCenter ...).derivative.eval x₀ = gC`. -/
theorem hermiteCubicCenter_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval x₀ = gC := by
  rw [hermiteCubicCenter_eq, deriv_poly5_center]; field_simp
/-- For `h ≠ 0`, `(hermiteQuinticFull ...).eval (x₀ - h) = uM`. -/
theorem hermiteQuinticFull_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).eval (x₀ - h) = uM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuinticFull_eq, eval_poly5_shift hh]; ring
@[simp, grind =] theorem hermiteQuinticFull_eval_center (x₀ h uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).eval x₀ = uC := by
  rw [hermiteQuinticFull_eq, eval_poly5_center]
/-- For `h ≠ 0`, `(hermiteQuinticFull ...).eval (x₀ + h) = uP`. -/
theorem hermiteQuinticFull_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).eval (x₀ + h) = uP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuinticFull_eq, eval_poly5_shift hh]; ring
/-- For `h ≠ 0`, `(hermiteQuinticFull ...).derivative.eval (x₀ - h) = gM`. -/
theorem hermiteQuinticFull_derivative_eval_left {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ - h) = gM := by
  rw [show x₀ - h = x₀ + (-1) * h by ring, hermiteQuinticFull_eq, deriv_poly5_shift hh]; field_simp
  ring
/-- For `h ≠ 0`, `(hermiteQuinticFull ...).derivative.eval x₀ = gC`. -/
theorem hermiteQuinticFull_derivative_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval x₀ = gC := by
  rw [hermiteQuinticFull_eq, deriv_poly5_center]; field_simp
/-- For `h ≠ 0`, `(hermiteQuinticFull ...).derivative.eval (x₀ + h) = gP`. -/
theorem hermiteQuinticFull_derivative_eval_right {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ + h) = gP := by
  rw [show x₀ + h = x₀ + 1 * h by ring, hermiteQuinticFull_eq, deriv_poly5_shift hh]; field_simp
  ring

/-- Uniqueness of `hermiteCubicLeft` (`h ≠ 0`, `natDegree ≤ 3`). -/
theorem eq_hermiteCubicLeft_of_interp {x₀ h uM uC gM gC : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 3) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hgL : p.derivative.eval (x₀ - h) = gM) (hgC : p.derivative.eval x₀ = gC) :
    p = hermiteCubicLeft x₀ h uM uC gM gC := by
  refine eq_of_shift_deg3 x₀ h hh hp (natDegree_hermiteCubicLeft_le x₀ h uM uC gM gC) fun h3 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (hermiteCubicLeft_eval_left hh uM uC gM gC).symm)
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteCubicLeft_eval_center x₀ h uM uC gM gC).symm)
  have edM :=
    deriv_shiftInv_neg1 (hgL.trans (hermiteCubicLeft_derivative_eval_left hh uM uC gM gC).symm)
  have edC := deriv_shiftInv_zero (h := h)
    (hgC.trans (hermiteCubicLeft_derivative_eval_center hh uM uC gM gC).symm)
  rw [eq_poly3_of_natDegree_le h3, eval_poly5] at eM eC
  rw [eq_poly3_of_natDegree_le h3, deriv_eval_poly5] at edM edC
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Uniqueness of `hermiteCubicRight` (`h ≠ 0`, `natDegree ≤ 3`). -/
theorem eq_hermiteCubicRight_of_interp {x₀ h uC uP gC gP : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 3) (hC : p.eval x₀ = uC) (hR : p.eval (x₀ + h) = uP)
    (hgC : p.derivative.eval x₀ = gC) (hgR : p.derivative.eval (x₀ + h) = gP) :
    p = hermiteCubicRight x₀ h uC uP gC gP := by
  refine eq_of_shift_deg3 x₀ h hh hp (natDegree_hermiteCubicRight_le x₀ h uC uP gC gP) fun h3 ↦ ?_
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteCubicRight_eval_center x₀ h uC uP gC gP).symm)
  have eP := eval_shiftInv_one (hR.trans (hermiteCubicRight_eval_right hh uC uP gC gP).symm)
  have edC := deriv_shiftInv_zero (h := h)
    (hgC.trans (hermiteCubicRight_derivative_eval_center hh uC uP gC gP).symm)
  have edP :=
    deriv_shiftInv_one (hgR.trans (hermiteCubicRight_derivative_eval_right hh uC uP gC gP).symm)
  rw [eq_poly3_of_natDegree_le h3, eval_poly5] at eC eP
  rw [eq_poly3_of_natDegree_le h3, deriv_eval_poly5] at edC edP
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Uniqueness of `hermiteCubicCenter` (`h ≠ 0`, `natDegree ≤ 3`). -/
theorem eq_hermiteCubicCenter_of_interp {x₀ h uM uC uP gC : ℝ} (hh : h ≠ 0) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 3) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hR : p.eval (x₀ + h) = uP) (hgC : p.derivative.eval x₀ = gC) :
    p = hermiteCubicCenter x₀ h uM uC uP gC := by
  refine eq_of_shift_deg3 x₀ h hh hp (natDegree_hermiteCubicCenter_le x₀ h uM uC uP gC) fun h3 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (hermiteCubicCenter_eval_left hh uM uC uP gC).symm)
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteCubicCenter_eval_center x₀ h uM uC uP gC).symm)
  have eP := eval_shiftInv_one (hR.trans (hermiteCubicCenter_eval_right hh uM uC uP gC).symm)
  have edC := deriv_shiftInv_zero (h := h)
    (hgC.trans (hermiteCubicCenter_derivative_eval_center hh uM uC uP gC).symm)
  rw [eq_poly3_of_natDegree_le h3, eval_poly5] at eM eC eP
  rw [eq_poly3_of_natDegree_le h3, deriv_eval_poly5] at edC
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Uniqueness of `hermiteQuinticFull` (`h ≠ 0`, `natDegree ≤ 5`). -/
theorem eq_hermiteQuinticFull_of_interp {x₀ h uM uC uP gM gC gP : ℝ} (hh : h ≠ 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (hL : p.eval (x₀ - h) = uM) (hC : p.eval x₀ = uC)
    (hR : p.eval (x₀ + h) = uP) (hgL : p.derivative.eval (x₀ - h) = gM)
    (hgC : p.derivative.eval x₀ = gC) (hgR : p.derivative.eval (x₀ + h) = gP) :
    p = hermiteQuinticFull x₀ h uM uC uP gM gC gP := by
  refine eq_of_shift_deg5 x₀ h hh hp (natDegree_hermiteQuinticFull_le x₀ h uM uC uP gM gC gP)
    fun h5 ↦ ?_
  have eM := eval_shiftInv_neg1 (hL.trans (hermiteQuinticFull_eval_left hh uM uC uP gM gC gP).symm)
  have eC := eval_shiftInv_zero (h := h)
    (hC.trans (hermiteQuinticFull_eval_center x₀ h uM uC uP gM gC gP).symm)
  have eP := eval_shiftInv_one (hR.trans (hermiteQuinticFull_eval_right hh uM uC uP gM gC gP).symm)
  have edM := deriv_shiftInv_neg1
    (hgL.trans (hermiteQuinticFull_derivative_eval_left hh uM uC uP gM gC gP).symm)
  have edC := deriv_shiftInv_zero (h := h)
    (hgC.trans (hermiteQuinticFull_derivative_eval_center hh uM uC uP gM gC gP).symm)
  have edP := deriv_shiftInv_one
    (hgR.trans (hermiteQuinticFull_derivative_eval_right hh uM uC uP gM gC gP).symm)
  rw [eq_poly5_of_natDegree_le h5, eval_poly5] at eM eC eP
  rw [eq_poly5_of_natDegree_le h5, deriv_eval_poly5] at edM edC edP
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Midpoint derivative of `hermiteCubicLeft` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteCubicLeft_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ + h / 2) =
      (9 / (2 * h)) * (uM - uC) + (7 / 4) * gM + (15 / 4) * gC := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteCubicLeft_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `hermiteCubicRight` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteCubicRight_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0)
    (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ + h / 2) =
      (3 / (2 * h)) * (-uC + uP) - (1 / 4) * gC - (1 / 4) * gP := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteCubicRight_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `hermiteCubicCenter` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteCubicCenter_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ + h / 2) =
      (1 / (8 * h)) * (uM - 8 * uC + 7 * uP) + (1 / 4) * gC := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteCubicCenter_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Midpoint derivative of `hermiteQuinticFull` at `x₀ + h / 2` (`h ≠ 0`). -/
theorem hermiteQuinticFull_derivative_eval_midpoint_right {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ + h / 2) =
      ((3 / 64) * uM - (3 / 2) * uC + (93 / 64) * uP) / h + (gM - 12 * gC - 15 * gP) / 64 := by
  rw [show x₀ + h / 2 = x₀ + (1 / 2) * h by ring, hermiteQuinticFull_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Mirror midpoint derivative of `hermiteCubicLeft` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteCubicLeft_derivative_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ - h / 2) =
      (3 / (2 * h)) * (-uM + uC) - (1 / 4) * gM - (1 / 4) * gC := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteCubicLeft_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Mirror midpoint derivative of `hermiteCubicRight` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteCubicRight_derivative_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0)
    (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ - h / 2) =
      (9 / (2 * h)) * (uC - uP) + (15 / 4) * gC + (7 / 4) * gP := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteCubicRight_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Mirror midpoint derivative of `hermiteCubicCenter` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteCubicCenter_derivative_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ - h / 2) =
      (1 / (8 * h)) * (-7 * uM + 8 * uC - uP) + (1 / 4) * gC := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteCubicCenter_eq, deriv_poly5_shift hh]
  field_simp; ring
/-- Mirror midpoint derivative of `hermiteQuinticFull` at `x₀ - h / 2` (`h ≠ 0`). -/
theorem hermiteQuinticFull_derivative_eval_midpoint_left {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gC gP : ℝ) :
    (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ - h / 2) =
      (-(93 / 64) * uM + (3 / 2) * uC - (3 / 64) * uP) / h +
        (-15 * gM - 12 * gC + gP) / 64 := by
  rw [show x₀ - h / 2 = x₀ + (-(1 / 2)) * h by ring, hermiteQuinticFull_eq, deriv_poly5_shift hh]
  field_simp; ring

/-- Second derivative of `hermiteCubicLeft` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicLeft_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.derivative.eval x₀ =
      (6 * uM - 6 * uC + 2 * h * gM + 4 * h * gC) / h ^ 2 := by
  rw [hermiteCubicLeft_eq, deriv2_poly5_center]; field_simp; ring
/-- Third derivative of `hermiteCubicLeft` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicLeft_derivative_three_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.derivative.derivative.eval x₀ =
      (12 * uM - 12 * uC + 6 * h * gM + 6 * h * gC) / h ^ 3 := by
  rw [hermiteCubicLeft_eq, deriv3_poly5_center]; field_simp; ring
/-- Second derivative of `hermiteCubicRight` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicRight_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.derivative.eval x₀ =
      (-6 * uC + 6 * uP - 4 * h * gC - 2 * h * gP) / h ^ 2 := by
  rw [hermiteCubicRight_eq, deriv2_poly5_center]; field_simp; ring
/-- Third derivative of `hermiteCubicRight` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicRight_derivative_three_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.derivative.derivative.eval x₀ =
      (12 * uC - 12 * uP + 6 * h * gC + 6 * h * gP) / h ^ 3 := by
  rw [hermiteCubicRight_eq, deriv3_poly5_center]; field_simp; ring
/-- Second derivative of `hermiteCubicCenter` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicCenter_derivative_two_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.derivative.eval x₀ =
      (uM - 2 * uC + uP) / h ^ 2 := by rw [hermiteCubicCenter_eq, deriv2_poly5_center]; field_simp
/-- Third derivative of `hermiteCubicCenter` at `x₀` when `h ≠ 0`. -/
theorem hermiteCubicCenter_derivative_three_eval_center {x₀ h : ℝ} (hh : h ≠ 0) (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.derivative.derivative.eval x₀ =
      (-3 * uM + 3 * uP - 6 * h * gC) / h ^ 3 := by
  rw [hermiteCubicCenter_eq, deriv3_poly5_center]; field_simp; ring

/-- Taylor form at `x₀` for the midpoint derivative of `hermiteCubicLeft` (`h ≠ 0`). -/
theorem hermiteCubicLeft_derivative_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC gM gC : ℝ) :
    (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ + h / 2) =
      gC + (hermiteCubicLeft x₀ h uM uC gM gC).derivative.derivative.eval x₀ * (h / 2) +
        (hermiteCubicLeft x₀ h uM uC gM gC).derivative.derivative.derivative.eval x₀ *
          (h ^ 2 / 8) := by
  rw [hermiteCubicLeft_derivative_eval_midpoint_right hh,
    hermiteCubicLeft_derivative_two_eval_center hh,
    hermiteCubicLeft_derivative_three_eval_center hh]; field_simp; ring
/-- Taylor form at `x₀` for the midpoint derivative of `hermiteCubicRight` (`h ≠ 0`). -/
theorem hermiteCubicRight_derivative_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0)
    (uC uP gC gP : ℝ) :
    (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ + h / 2) =
      gC + (hermiteCubicRight x₀ h uC uP gC gP).derivative.derivative.eval x₀ * (h / 2) +
        (hermiteCubicRight x₀ h uC uP gC gP).derivative.derivative.derivative.eval x₀ *
          (h ^ 2 / 8) := by
  rw [hermiteCubicRight_derivative_eval_midpoint_right hh,
    hermiteCubicRight_derivative_two_eval_center hh,
    hermiteCubicRight_derivative_three_eval_center hh]; field_simp; ring
/-- Taylor form at `x₀` for the midpoint derivative of `hermiteCubicCenter` (`h ≠ 0`). -/
theorem hermiteCubicCenter_derivative_eval_midpoint_right_taylor {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gC : ℝ) :
    (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ + h / 2) =
      gC + (hermiteCubicCenter x₀ h uM uC uP gC).derivative.derivative.eval x₀ * (h / 2) +
        (hermiteCubicCenter x₀ h uM uC uP gC).derivative.derivative.derivative.eval x₀ *
          (h ^ 2 / 8) := by
  rw [hermiteCubicCenter_derivative_eval_midpoint_right hh,
    hermiteCubicCenter_derivative_two_eval_center hh,
    hermiteCubicCenter_derivative_three_eval_center hh]; field_simp; ring

/-- Optimal convex weights `(1 / 112, 15 / 16, 3 / 56)` for derivative reconstruction sum to `1`.
-/
theorem deriv_optimal_weights_sum : (1 / 112 : ℝ) + 15 / 16 + 3 / 56 = 1 := by norm_num
/-- Convex-combination identity at `x₀ + h / 2` (`h ≠ 0`) with weights `(1 / 112, 15 / 16, 3 / 56)`.
-/
theorem hermiteQuinticFull_derivative_eval_midpoint_right_eq_convex_comb {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gC gP : ℝ) :
    (1 / 112 : ℝ) * (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ + h / 2) +
        (15 / 16 : ℝ) * (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ + h / 2) +
        (3 / 56 : ℝ) * (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ + h / 2) =
      (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ + h / 2) := by
  rw [hermiteCubicLeft_derivative_eval_midpoint_right hh,
    hermiteCubicRight_derivative_eval_midpoint_right hh,
    hermiteCubicCenter_derivative_eval_midpoint_right hh,
    hermiteQuinticFull_derivative_eval_midpoint_right hh]; field_simp; ring
/-- Mirror convex-combination identity at `x₀ - h / 2` (`h ≠ 0`) with weights
`(15 / 16, 1 / 112, 3 / 56)`. -/
theorem hermiteQuinticFull_derivative_eval_midpoint_left_eq_convex_comb {x₀ h : ℝ} (hh : h ≠ 0)
    (uM uC uP gM gC gP : ℝ) :
    (15 / 16 : ℝ) * (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ - h / 2) +
        (1 / 112 : ℝ) * (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ - h / 2) +
        (3 / 56 : ℝ) * (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ - h / 2) =
      (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ - h / 2) := by
  rw [hermiteCubicLeft_derivative_eval_midpoint_left hh,
    hermiteCubicRight_derivative_eval_midpoint_left hh,
    hermiteCubicCenter_derivative_eval_midpoint_left hh,
    hermiteQuinticFull_derivative_eval_midpoint_left hh]; field_simp; ring
/-- Uniqueness of `(1 / 112, 15 / 16, 3 / 56)` among universal derivative-combination weights
(`h ≠ 0`). -/
theorem eq_deriv_optimal_weights_of_midpoint_right {x₀ h d₁ d₂ d₃ : ℝ} (hh : h ≠ 0)
    (hd : ∀ uM uC uP gM gC gP : ℝ,
      d₁ * (hermiteCubicLeft x₀ h uM uC gM gC).derivative.eval (x₀ + h / 2) +
        d₂ * (hermiteCubicRight x₀ h uC uP gC gP).derivative.eval (x₀ + h / 2) +
        d₃ * (hermiteCubicCenter x₀ h uM uC uP gC).derivative.eval (x₀ + h / 2) =
      (hermiteQuinticFull x₀ h uM uC uP gM gC gP).derivative.eval (x₀ + h / 2)) :
    d₁ = 1 / 112 ∧ d₂ = 15 / 16 ∧ d₃ = 3 / 56 := by
  have hgM := hd 0 0 0 1 0 0; have hgP := hd 0 0 0 0 0 1; have huP := hd 0 0 1 0 0 0
  simp only [hermiteCubicLeft_derivative_eval_midpoint_right hh,
    hermiteCubicRight_derivative_eval_midpoint_right hh,
    hermiteCubicCenter_derivative_eval_midpoint_right hh,
    hermiteQuinticFull_derivative_eval_midpoint_right hh, sub_self, neg_zero, mul_zero,
    zero_div, add_zero, zero_add, sub_zero, mul_one] at hgM hgP huP
  have hd1 : d₁ = 1 / 112 := by linarith
  have hd2 : d₂ = 15 / 16 := by linarith
  have huP' : d₂ * (3 / 2) + d₃ * (7 / 8) = 93 / 64 := by
    have hmul := congrArg (· * h) huP; field_simp at hmul; linarith
  exact ⟨hd1, hd2, by linarith⟩
/-- Quintic separation witness for differentiating `hermiteQuarticFull` (`h ≠ 0`): error is
`(3 / 16) * h ^ 4 ≠ 0` on `u(x) = (x - x₀)^5`. -/
theorem hermiteQuarticFull_derivative_quintic_error {x₀ h : ℝ} (hh : h ≠ 0) :
    (hermiteQuarticFull x₀ h (-h ^ 5) 0 (h ^ 5) (5 * h ^ 4) (5 * h ^ 4)).derivative.eval
        (x₀ + h / 2) - 5 * (h / 2) ^ 4 = (3 / 16) * h ^ 4 ∧ (3 / 16 : ℝ) * h ^ 4 ≠ 0 := by
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)⟩
  rw [hermiteQuarticFull_derivative_eval_midpoint_right hh]; field_simp; ring
/-- Quintic exactness of `hermiteQuinticFull` (`h ≠ 0`): zero error on `u(x) = (x - x₀)^5`. -/
theorem hermiteQuinticFull_derivative_quintic_error {x₀ h : ℝ} (hh : h ≠ 0) :
    (hermiteQuinticFull x₀ h (-h ^ 5) 0 (h ^ 5) (5 * h ^ 4) 0 (5 * h ^ 4)).derivative.eval
        (x₀ + h / 2) - 5 * (h / 2) ^ 4 = 0 := by
  rw [hermiteQuinticFull_derivative_eval_midpoint_right hh]; field_simp; ring
/-- Weight-separation witness on `u(x) = (x - x₀)^5` (`h ≠ 0`): combining the cubic midpoint
derivatives with `(1 / 16, 9 / 16, 3 / 8)` incurs nonzero error `(3 / 8) * h ^ 4`. -/
theorem value_weights_cubic_deriv_quintic_error {x₀ h : ℝ} (hh : h ≠ 0) :
    (1 / 16 : ℝ) * (hermiteCubicLeft x₀ h (-h ^ 5) 0 (5 * h ^ 4) 0).derivative.eval (x₀ + h / 2) +
        (9 / 16 : ℝ) *
          (hermiteCubicRight x₀ h 0 (h ^ 5) 0 (5 * h ^ 4)).derivative.eval (x₀ + h / 2) +
        (3 / 8 : ℝ) *
          (hermiteCubicCenter x₀ h (-h ^ 5) 0 (h ^ 5) 0).derivative.eval (x₀ + h / 2) -
        5 * (h / 2) ^ 4 = (3 / 8) * h ^ 4 ∧ (3 / 8 : ℝ) * h ^ 4 ≠ 0 := by
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)⟩
  rw [hermiteCubicLeft_derivative_eval_midpoint_right hh,
    hermiteCubicRight_derivative_eval_midpoint_right hh,
    hermiteCubicCenter_derivative_eval_midpoint_right hh]; field_simp; ring

end DerivativeReconstruction

/-! ### 4. Quantitative Taylor Truncation Error Bounds -/

section TaylorErrorBounds

private noncomputable def taylorPoly (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDeriv k u x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ k
private lemma natDegree_taylorPoly_le (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly u n x₀).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hpow : ((Polynomial.X - Polynomial.C x₀) ^ k).natDegree ≤
      k * (Polynomial.X - Polynomial.C x₀).natDegree := Polynomial.natDegree_pow_le
  have hlin : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le x₀
  have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact hpow.trans ((Nat.mul_le_mul_left k hlin).trans (by omega))
private lemma taylorPoly_eval_eq_taylorWithinEval (u : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s) (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    (taylorPoly u n x₀).eval x = taylorWithinEval u n s x₀ x := by
  rw [taylor_within_apply, taylorPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcd : ContDiffAt ℝ k u x₀ := (hu.of_le (by exact_mod_cast hk_le.trans n.le_succ)).contDiffAt
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd hx₀]; ring

private lemma derivative_taylorPoly (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly u (n + 1) x₀).derivative = taylorPoly (deriv u) n x₀ := by
  rw [taylorPoly, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero, taylorPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow_succ, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, ← mul_assoc,
    ← Polynomial.C_mul, iteratedDeriv_succ']
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  calc (((k + 1 : ℕ) : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * iteratedDeriv k (deriv u) x₀ * ((k : ℝ) + 1)
      = ((k.factorial : ℝ)⁻¹ * iteratedDeriv k (deriv u) x₀) *
          ((((k : ℝ) + 1)⁻¹) * ((k : ℝ) + 1)) := by push_cast; ring
    _ = (k.factorial : ℝ)⁻¹ * iteratedDeriv k (deriv u) x₀ := by rw [inv_mul_cancel₀ hne, mul_one]
private lemma taylorPoly_eval_self (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly u n x₀).eval x₀ = u x₀ := by
  rw [taylorPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero]
  · intro k _ hk0; simp [hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
private lemma taylorPoly_derivative_eval_self (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly u (n + 1) x₀).derivative.eval x₀ = deriv u x₀ := by
  rw [derivative_taylorPoly, taylorPoly_eval_self]
private lemma abs_sub_taylorPoly_eval_le {u : ℝ → ℝ} {n : ℕ} {x₀ h M x : ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M)
    (hx : x ∈ Set.Icc (x₀ - h) (x₀ + h)) :
    |u x - (taylorPoly u n x₀).eval x| ≤ M * |x - x₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp [taylorPoly_eval_self]
  · rw [taylorPoly_eval_eq_taylorWithinEval u n x₀ x (uniqueDiffOn_uIcc hne) Set.left_mem_uIcc hu]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hu.contDiffOn
    have hξ_Icc : ξ ∈ Set.Icc (x₀ - h) (x₀ + h) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx (Set.Ioo_subset_Icc_self hξ_mem)
    rw [hξ_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ hξ_Icc) (pow_nonneg (abs_nonneg _) _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).le
private lemma taylor_err_pt {u : ℝ → ℝ} {n : ℕ} {x₀ h M x r : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (x₀ - h) (x₀ + h)) (hr : |x - x₀| = r) (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M) :
    |u x - (taylorPoly u n x₀).eval x| ≤ M * r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [← hr]; exact abs_sub_taylorPoly_eval_le hh hu hM hx
private lemma taylor_derr_pt {u : ℝ → ℝ} {n : ℕ} {x₀ h M x r : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (x₀ - h) (x₀ + h)) (hr : |x - x₀| = r) (hu : ContDiff ℝ (n + 2 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 2) u y| ≤ M) :
    |deriv u x - (taylorPoly u (n + 1) x₀).derivative.eval x| ≤
      M * r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [derivative_taylorPoly]
  have hdu : ContDiff ℝ (n + 1 : ℕ) (deriv u) :=
    (contDiff_succ_iff_deriv (n := (n + 1 : ℕ))).mp hu |>.2.2
  refine taylor_err_pt hh hx hr hdu fun y hy ↦ ?_; rw [← iteratedDeriv_succ']; exact hM y hy
private lemma err_L {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M) :
    |u (x₀ - h) - (taylorPoly u n x₀).eval (x₀ - h)| ≤ M * h ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_err_pt hh ⟨le_rfl, by linarith⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh]) hu hM
private lemma err_R {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M) :
    |u (x₀ + h) - (taylorPoly u n x₀).eval (x₀ + h)| ≤ M * h ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_err_pt hh ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hh]) hu hM
private lemma err_MR {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M) :
    |u (x₀ + h / 2) - (taylorPoly u n x₀).eval (x₀ + h / 2)| ≤
      M * (h / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_err_pt hh ⟨by linarith, by linarith⟩
    (by rw [add_sub_cancel_left, abs_of_pos (half_pos hh)]) hu hM
private lemma err_ML {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 1) u y| ≤ M) :
    |u (x₀ - h / 2) - (taylorPoly u n x₀).eval (x₀ - h / 2)| ≤
      M * (h / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_err_pt hh ⟨by linarith, by linarith⟩
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hh)]) hu hM
private lemma derr_L {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 2 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 2) u y| ≤ M) :
    |deriv u (x₀ - h) - (taylorPoly u (n + 1) x₀).derivative.eval (x₀ - h)| ≤
      M * h ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_derr_pt hh ⟨le_rfl, by linarith⟩
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh]) hu hM
private lemma derr_R {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 2 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 2) u y| ≤ M) :
    |deriv u (x₀ + h) - (taylorPoly u (n + 1) x₀).derivative.eval (x₀ + h)| ≤
      M * h ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_derr_pt hh ⟨by linarith, le_rfl⟩ (by rw [add_sub_cancel_left, abs_of_pos hh]) hu hM
private lemma derr_MR {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 2 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 2) u y| ≤ M) :
    |deriv u (x₀ + h / 2) - (taylorPoly u (n + 1) x₀).derivative.eval (x₀ + h / 2)| ≤
      M * (h / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_derr_pt hh ⟨by linarith, by linarith⟩
    (by rw [add_sub_cancel_left, abs_of_pos (half_pos hh)]) hu hM
private lemma derr_ML {u : ℝ → ℝ} {n : ℕ} {x₀ h M : ℝ} (hh : 0 < h) (hu : ContDiff ℝ (n + 2 : ℕ) u)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv (n + 2) u y| ≤ M) :
    |deriv u (x₀ - h / 2) - (taylorPoly u (n + 1) x₀).derivative.eval (x₀ - h / 2)| ≤
      M * (h / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  taylor_derr_pt hh ⟨by linarith, by linarith⟩
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hh)]) hu hM
private lemma abs_combo3_le {c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h₁ : |a₁| ≤ b₁) (h₂ : |a₂| ≤ b₂) (h₃ : |a₃| ≤ b₃) :
    |c₁ * a₁ + c₂ * a₂ + c₃ * a₃| ≤ |c₁| * b₁ + |c₂| * b₂ + |c₃| * b₃ := by
  have t1 := abs_add_le (c₁ * a₁ + c₂ * a₂) (c₃ * a₃)
  have t2 := abs_add_le (c₁ * a₁) (c₂ * a₂); simp only [abs_mul] at t1 t2
  have := mul_le_mul_of_nonneg_left h₁ (abs_nonneg c₁)
  have := mul_le_mul_of_nonneg_left h₂ (abs_nonneg c₂)
  have := mul_le_mul_of_nonneg_left h₃ (abs_nonneg c₃); linarith
private lemma abs_combo5_le {c₁ c₂ c₃ c₄ c₅ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h₁ : |a₁| ≤ b₁) (h₂ : |a₂| ≤ b₂) (h₃ : |a₃| ≤ b₃) (h₄ : |a₄| ≤ b₄) (h₅ : |a₅| ≤ b₅) :
    |c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * a₄ + c₅ * a₅| ≤
      |c₁| * b₁ + |c₂| * b₂ + |c₃| * b₃ + |c₄| * b₄ + |c₅| * b₅ := by
  have t := abs_add_le (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) (c₄ * a₄ + c₅ * a₅)
  have t1 := abs_combo3_le (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) h₁ h₂ h₃
  have t2 := abs_add_le (c₄ * a₄) (c₅ * a₅); simp only [abs_mul] at t2
  have := mul_le_mul_of_nonneg_left h₄ (abs_nonneg c₄)
  have := mul_le_mul_of_nonneg_left h₅ (abs_nonneg c₅)
  rw [show c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * a₄ + c₅ * a₅ =
    (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) + (c₄ * a₄ + c₅ * a₅) by ring]; linarith
private lemma taylorPoly4_quartic_eq (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) :
    taylorPoly u 4 x₀ = hermiteQuarticFull x₀ h ((taylorPoly u 4 x₀).eval (x₀ - h))
      ((taylorPoly u 4 x₀).eval x₀) ((taylorPoly u 4 x₀).eval (x₀ + h))
      ((taylorPoly u 4 x₀).derivative.eval (x₀ - h))
      ((taylorPoly u 4 x₀).derivative.eval (x₀ + h)) :=
  eq_hermiteQuarticFull_of_interp hh _ (natDegree_taylorPoly_le u 4 x₀) rfl rfl rfl rfl rfl
private lemma taylorPoly5_quintic_eq (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) :
    taylorPoly u 5 x₀ = hermiteQuinticFull x₀ h ((taylorPoly u 5 x₀).eval (x₀ - h))
      ((taylorPoly u 5 x₀).eval x₀) ((taylorPoly u 5 x₀).eval (x₀ + h))
      ((taylorPoly u 5 x₀).derivative.eval (x₀ - h)) ((taylorPoly u 5 x₀).derivative.eval x₀)
      ((taylorPoly u 5 x₀).derivative.eval (x₀ + h)) :=
  eq_hermiteQuinticFull_of_interp hh _ (natDegree_taylorPoly_le u 5 x₀) rfl rfl rfl rfl rfl rfl

/-- $C^3$ truncation error bound for `hermiteQuadLeft` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteQuadLeft_eval_sub_le {x₀ h M₃ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 u x| ≤ M₃) :
    |(hermiteQuadLeft x₀ h (u (x₀ - h)) (u x₀) (deriv u (x₀ - h))).eval (x₀ + h / 2) -
        u (x₀ + h / 2)| ≤ (29 / 48) * M₃ * h ^ 3 := by
  let P := taylorPoly u 2 x₀
  have hP : P = hermiteQuadLeft x₀ h (P.eval (x₀ - h)) (P.eval x₀) (P.derivative.eval (x₀ - h)) :=
    eq_hermiteQuadLeft_of_interp hh.ne' P (natDegree_taylorPoly_le u 2 x₀) rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.eval (x₀ + h / 2)) hP.symm
  rw [hermiteQuadLeft_eval_midpoint_right hh.ne', taylorPoly_eval_self] at hex
  rw [hermiteQuadLeft_eval_midpoint_right hh.ne', show -(5 / 4) * u (x₀ - h) + (9 / 4) * u x₀ -
      (3 * h / 4) * deriv u (x₀ - h) - u (x₀ + h / 2) = -(5 / 4) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (-(3 * h / 4)) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (-1) * (u (x₀ + h / 2) - P.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_L hh hu hM₃) (derr_L (n := 1) hh hu hM₃)
    (err_MR hh hu hM₃)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]; ring
/-- $C^3$ truncation error bound for `hermiteQuadRight` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteQuadRight_eval_sub_le {x₀ h M₃ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 u x| ≤ M₃) :
    |(hermiteQuadRight x₀ h (u x₀) (u (x₀ + h)) (deriv u (x₀ + h))).eval (x₀ + h / 2) -
        u (x₀ + h / 2)| ≤ (13 / 48) * M₃ * h ^ 3 := by
  let P := taylorPoly u 2 x₀
  have hP : P = hermiteQuadRight x₀ h (P.eval x₀) (P.eval (x₀ + h)) (P.derivative.eval (x₀ + h)) :=
    eq_hermiteQuadRight_of_interp hh.ne' P (natDegree_taylorPoly_le u 2 x₀) rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.eval (x₀ + h / 2)) hP.symm
  rw [hermiteQuadRight_eval_midpoint_right hh.ne', taylorPoly_eval_self] at hex
  rw [hermiteQuadRight_eval_midpoint_right hh.ne', show (1 / 4) * u x₀ + (3 / 4) * u (x₀ + h) -
      (h / 4) * deriv u (x₀ + h) - u (x₀ + h / 2) = (3 / 4) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-(h / 4)) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (u (x₀ + h / 2) - P.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_R hh hu hM₃) (derr_R (n := 1) hh hu hM₃)
    (err_MR hh hu hM₃)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_of_pos hh]; norm_num [Nat.factorial]; ring
/-- $C^3$ truncation error bound for `lagrangeQuadThree` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_lagrangeQuadThree_eval_sub_le {x₀ h M₃ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 u x| ≤ M₃) :
    |(lagrangeQuadThree x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h))).eval (x₀ + h / 2) -
        u (x₀ + h / 2)| ≤ (5 / 48) * M₃ * h ^ 3 := by
  let P := taylorPoly u 2 x₀
  have hP : P = lagrangeQuadThree x₀ h (P.eval (x₀ - h)) (P.eval x₀) (P.eval (x₀ + h)) :=
    eq_lagrangeQuadThree_of_interp hh.ne' P (natDegree_taylorPoly_le u 2 x₀) rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.eval (x₀ + h / 2)) hP.symm
  rw [lagrangeQuadThree_eval_midpoint_right hh.ne', taylorPoly_eval_self] at hex
  rw [lagrangeQuadThree_eval_midpoint_right hh.ne', show -(1 / 8) * u (x₀ - h) + (3 / 4) * u x₀ +
      (3 / 8) * u (x₀ + h) - u (x₀ + h / 2) = -(1 / 8) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (3 / 8) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-1) * (u (x₀ + h / 2) - P.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_L hh hu hM₃) (err_R hh hu hM₃) (err_MR hh hu hM₃)).trans_eq ?_
  simp only [abs_neg, abs_one]; norm_num [Nat.factorial]; ring
/-- $C^5$ truncation error bound for `hermiteQuarticFull` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteQuarticFull_eval_sub_le {x₀ h M₅ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 5 u)
    (hM₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 u x| ≤ M₅) :
    |(hermiteQuarticFull x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h)) (deriv u (x₀ - h))
          (deriv u (x₀ + h))).eval (x₀ + h / 2) - u (x₀ + h / 2)| ≤
      (53 / 3840) * M₅ * h ^ 5 := by
  let P := taylorPoly u 4 x₀
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.eval (x₀ + h / 2))
    (taylorPoly4_quartic_eq x₀ hh.ne' u).symm
  rw [hermiteQuarticFull_eval_midpoint_right hh.ne', taylorPoly_eval_self] at hex
  rw [hermiteQuarticFull_eval_midpoint_right hh.ne', show -(1 / 8) * u (x₀ - h) +
      (9 / 16) * u x₀ + (9 / 16) * u (x₀ + h) -
      (3 * h / 64) * (deriv u (x₀ - h) + 3 * deriv u (x₀ + h)) - u (x₀ + h / 2) =
      -(1 / 8) * (u (x₀ - h) - P.eval (x₀ - h)) + (9 / 16) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-(3 * h / 64)) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (-(9 * h / 64)) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (u (x₀ + h / 2) - P.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo5_le (err_L hh hu hM₅) (err_R hh hu hM₅) (derr_L (n := 3) hh hu hM₅)
    (derr_R (n := 3) hh hu hM₅) (err_MR hh hu hM₅)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]; ring
/-- Mirror $C^5$ truncation error bound for `hermiteQuarticFull` at `x₀ - h / 2` (`0 < h`). -/
theorem abs_hermiteQuarticFull_eval_left_sub_le {x₀ h M₅ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 5 u)
    (hM₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 u x| ≤ M₅) :
    |(hermiteQuarticFull x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h)) (deriv u (x₀ - h))
          (deriv u (x₀ + h))).eval (x₀ - h / 2) - u (x₀ - h / 2)| ≤
      (53 / 3840) * M₅ * h ^ 5 := by
  let P := taylorPoly u 4 x₀
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.eval (x₀ - h / 2))
    (taylorPoly4_quartic_eq x₀ hh.ne' u).symm
  rw [hermiteQuarticFull_eval_midpoint_left hh.ne', taylorPoly_eval_self] at hex
  rw [hermiteQuarticFull_eval_midpoint_left hh.ne', show (9 / 16) * u (x₀ - h) +
      (9 / 16) * u x₀ - (1 / 8) * u (x₀ + h) +
      (3 * h / 64) * (3 * deriv u (x₀ - h) + deriv u (x₀ + h)) - u (x₀ - h / 2) =
      (9 / 16) * (u (x₀ - h) - P.eval (x₀ - h)) + (-(1 / 8)) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (9 * h / 64) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (3 * h / 64) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (u (x₀ - h / 2) - P.eval (x₀ - h / 2)) by linear_combination hex]
  refine (abs_combo5_le (err_L hh hu hM₅) (err_R hh hu hM₅) (derr_L (n := 3) hh hu hM₅)
    (derr_R (n := 3) hh hu hM₅) (err_ML hh hu hM₅)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]; ring
/-- $C^4$ derivative truncation error bound for `hermiteCubicLeft` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteCubicLeft_deriv_sub_le {x₀ h M₄ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 4 u x| ≤ M₄) :
    |(hermiteCubicLeft x₀ h (u (x₀ - h)) (u x₀) (deriv u (x₀ - h))
          (deriv u x₀)).derivative.eval (x₀ + h / 2) - deriv u (x₀ + h / 2)| ≤
      (1 / 2) * M₄ * h ^ 3 := by
  let P := taylorPoly u 3 x₀
  have hP : P = hermiteCubicLeft x₀ h (P.eval (x₀ - h)) (P.eval x₀) (P.derivative.eval (x₀ - h))
      (P.derivative.eval x₀) :=
    eq_hermiteCubicLeft_of_interp hh.ne' P (natDegree_taylorPoly_le u 3 x₀) rfl rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval (x₀ + h / 2)) hP.symm
  rw [hermiteCubicLeft_derivative_eval_midpoint_right hh.ne', taylorPoly_eval_self,
    taylorPoly_derivative_eval_self] at hex
  rw [hermiteCubicLeft_derivative_eval_midpoint_right hh.ne', show (9 / (2 * h)) *
      (u (x₀ - h) - u x₀) + (7 / 4) * deriv u (x₀ - h) + (15 / 4) * deriv u x₀ -
      deriv u (x₀ + h / 2) = (9 / (2 * h)) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (7 / 4) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (-1) * (deriv u (x₀ + h / 2) - P.derivative.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_L hh hu hM₄) (derr_L (n := 2) hh hu hM₄)
    (derr_MR (n := 2) hh hu hM₄)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]
  field_simp; ring
/-- $C^4$ derivative truncation error bound for `hermiteCubicRight` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteCubicRight_deriv_sub_le {x₀ h M₄ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 4 u x| ≤ M₄) :
    |(hermiteCubicRight x₀ h (u x₀) (u (x₀ + h)) (deriv u x₀)
          (deriv u (x₀ + h))).derivative.eval (x₀ + h / 2) - deriv u (x₀ + h / 2)| ≤
      (1 / 8) * M₄ * h ^ 3 := by
  let P := taylorPoly u 3 x₀
  have hP : P = hermiteCubicRight x₀ h (P.eval x₀) (P.eval (x₀ + h)) (P.derivative.eval x₀)
      (P.derivative.eval (x₀ + h)) :=
    eq_hermiteCubicRight_of_interp hh.ne' P (natDegree_taylorPoly_le u 3 x₀) rfl rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval (x₀ + h / 2)) hP.symm
  rw [hermiteCubicRight_derivative_eval_midpoint_right hh.ne', taylorPoly_eval_self,
    taylorPoly_derivative_eval_self] at hex
  rw [hermiteCubicRight_derivative_eval_midpoint_right hh.ne', show (3 / (2 * h)) *
      (-u x₀ + u (x₀ + h)) - (1 / 4) * deriv u x₀ - (1 / 4) * deriv u (x₀ + h) -
      deriv u (x₀ + h / 2) = (3 / (2 * h)) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-(1 / 4)) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (deriv u (x₀ + h / 2) - P.derivative.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_R hh hu hM₄) (derr_R (n := 2) hh hu hM₄)
    (derr_MR (n := 2) hh hu hM₄)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]
  field_simp; ring
/-- $C^4$ derivative truncation error bound for `hermiteCubicCenter` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteCubicCenter_deriv_sub_le {x₀ h M₄ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 4 u x| ≤ M₄) :
    |(hermiteCubicCenter x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h))
          (deriv u x₀)).derivative.eval (x₀ + h / 2) - deriv u (x₀ + h / 2)| ≤
      (1 / 16) * M₄ * h ^ 3 := by
  let P := taylorPoly u 3 x₀
  have hP : P = hermiteCubicCenter x₀ h (P.eval (x₀ - h)) (P.eval x₀) (P.eval (x₀ + h))
      (P.derivative.eval x₀) :=
    eq_hermiteCubicCenter_of_interp hh.ne' P (natDegree_taylorPoly_le u 3 x₀) rfl rfl rfl rfl
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval (x₀ + h / 2)) hP.symm
  rw [hermiteCubicCenter_derivative_eval_midpoint_right hh.ne', taylorPoly_eval_self,
    taylorPoly_derivative_eval_self] at hex
  rw [hermiteCubicCenter_derivative_eval_midpoint_right hh.ne', show (1 / (8 * h)) *
      (u (x₀ - h) - 8 * u x₀ + 7 * u (x₀ + h)) + (1 / 4) * deriv u x₀ - deriv u (x₀ + h / 2) =
      (1 / (8 * h)) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (7 / (8 * h)) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-1) * (deriv u (x₀ + h / 2) - P.derivative.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo3_le (err_L hh hu hM₄) (err_R hh hu hM₄)
    (derr_MR (n := 2) hh hu hM₄)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]
  field_simp; ring
/-- $C^6$ derivative truncation error bound for `hermiteQuinticFull` at `x₀ + h / 2` (`0 < h`). -/
theorem abs_hermiteQuinticFull_deriv_sub_le {x₀ h M₆ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 6 u)
    (hM₆ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 6 u x| ≤ M₆) :
    |(hermiteQuinticFull x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h)) (deriv u (x₀ - h)) (deriv u x₀)
          (deriv u (x₀ + h))).derivative.eval (x₀ + h / 2) - deriv u (x₀ + h / 2)| ≤
      (17 / 3840) * M₆ * h ^ 5 := by
  let P := taylorPoly u 5 x₀
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval (x₀ + h / 2))
    (taylorPoly5_quintic_eq x₀ hh.ne' u).symm
  rw [hermiteQuinticFull_derivative_eval_midpoint_right hh.ne', taylorPoly_eval_self,
    taylorPoly_derivative_eval_self] at hex
  rw [hermiteQuinticFull_derivative_eval_midpoint_right hh.ne', show ((3 / 64) * u (x₀ - h) -
      (3 / 2) * u x₀ + (93 / 64) * u (x₀ + h)) / h +
      (deriv u (x₀ - h) - 12 * deriv u x₀ - 15 * deriv u (x₀ + h)) / 64 - deriv u (x₀ + h / 2) =
      (3 / (64 * h)) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (93 / (64 * h)) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (1 / 64) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (-(15 / 64)) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (deriv u (x₀ + h / 2) - P.derivative.eval (x₀ + h / 2)) by linear_combination hex]
  refine (abs_combo5_le (err_L hh hu hM₆) (err_R hh hu hM₆) (derr_L (n := 4) hh hu hM₆)
    (derr_R (n := 4) hh hu hM₆) (derr_MR (n := 4) hh hu hM₆)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]
  field_simp; ring
/-- Mirror $C^6$ derivative truncation error bound for `hermiteQuinticFull` at `x₀ - h / 2`
(`0 < h`). -/
theorem abs_hermiteQuinticFull_deriv_left_sub_le {x₀ h M₆ : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 6 u)
    (hM₆ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 6 u x| ≤ M₆) :
    |(hermiteQuinticFull x₀ h (u (x₀ - h)) (u x₀) (u (x₀ + h)) (deriv u (x₀ - h)) (deriv u x₀)
          (deriv u (x₀ + h))).derivative.eval (x₀ - h / 2) - deriv u (x₀ - h / 2)| ≤
      (17 / 3840) * M₆ * h ^ 5 := by
  let P := taylorPoly u 5 x₀
  have hex := congrArg (fun p : Polynomial ℝ ↦ p.derivative.eval (x₀ - h / 2))
    (taylorPoly5_quintic_eq x₀ hh.ne' u).symm
  rw [hermiteQuinticFull_derivative_eval_midpoint_left hh.ne', taylorPoly_eval_self,
    taylorPoly_derivative_eval_self] at hex
  rw [hermiteQuinticFull_derivative_eval_midpoint_left hh.ne', show (-(93 / 64) * u (x₀ - h) +
      (3 / 2) * u x₀ - (3 / 64) * u (x₀ + h)) / h +
      (-15 * deriv u (x₀ - h) - 12 * deriv u x₀ + deriv u (x₀ + h)) / 64 - deriv u (x₀ - h / 2) =
      (-(93 / (64 * h))) * (u (x₀ - h) - P.eval (x₀ - h)) +
      (-(3 / (64 * h))) * (u (x₀ + h) - P.eval (x₀ + h)) +
      (-(15 / 64)) * (deriv u (x₀ - h) - P.derivative.eval (x₀ - h)) +
      (1 / 64) * (deriv u (x₀ + h) - P.derivative.eval (x₀ + h)) +
      (-1) * (deriv u (x₀ - h / 2) - P.derivative.eval (x₀ - h / 2)) by linear_combination hex]
  refine (abs_combo5_le (err_L hh hu hM₆) (err_R hh hu hM₆) (derr_L (n := 4) hh hu hM₆)
    (derr_R (n := 4) hh hu hM₆) (derr_ML (n := 4) hh hu hM₆)).trans_eq ?_
  simp only [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hh]; norm_num [Nat.factorial]
  field_simp; ring

end TaylorErrorBounds

end PaperLib.NumericalAnalysis
