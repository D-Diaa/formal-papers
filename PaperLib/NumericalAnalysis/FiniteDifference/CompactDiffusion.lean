module

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fourth-Order Central Differences and Compact Variable-Coefficient Diffusion Operators

This module develops fourth-order central differentiation operators, compact second- and
fourth-order variable-coefficient diffusion operators on 1D and 2D periodic grids, and sharp
structural witnesses distinguishing variable-coefficient 2nd-order and 4th-order compact
discretizations, proved under standard Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.centralDiff1Fourth`,
  `PaperLib.NumericalAnalysis.centralDiff2Fourth`,
  `PaperLib.NumericalAnalysis.centralMixedDiffFourth`: fourth-order central first, second, and
  mixed finite-difference operators on `ℝ`.
* `PaperLib.Matrix.compactDiff2Matrix`, `PaperLib.Matrix.compactDiff4Matrix`: the `3 × 3`
  second-order and `5 × 5` fourth-order compact variable-coefficient diffusion stencil matrices.
* `PaperLib.Matrix.compactDiff2Mat1D`, `PaperLib.Matrix.compactDiff4Mat1D`: 1D periodic
  second- and fourth-order compact variable-coefficient diffusion matrices on `ZMod N → ℝ`.
* `PaperLib.Matrix.varCoeffDiffusion2DSecond`, `PaperLib.Matrix.varCoeffDiffusion2DFourth`: 2D
  periodic second- and fourth-order compact variable-coefficient diffusion matrices on
  `(ZMod Ny × ZMod Nx) → ℝ`.

## Main results

* `PaperLib.NumericalAnalysis.centralMixedDiffFourth_comm`,
  `PaperLib.NumericalAnalysis.centralDiff1Fourth_poly4`,
  `PaperLib.NumericalAnalysis.centralDiff2Fourth_poly5`,
  `PaperLib.NumericalAnalysis.centralMixedDiffFourth_bilinear`,
  `PaperLib.NumericalAnalysis.centralMixedDiffFourth_mul_poly4`,
  `PaperLib.NumericalAnalysis.abs_centralDiff1Fourth_sub_deriv_le`,
  `PaperLib.NumericalAnalysis.abs_centralDiff2Fourth_sub_iteratedDeriv_le`: polynomial exactness
  and sharp fourth-order Lagrange-remainder bounds `(1 / 18) * B * dx ^ 4` and
  `(1 / 54) * B * dx ^ 4`.
* `PaperLib.Matrix.compactDiff4_1D_poly5_exact`: fifth-order polynomial exactness for
  `deg a + deg q ≤ 5`.
* `PaperLib.Matrix.compactDiff2Mat1D_mulVec`, `PaperLib.Matrix.compactDiff4Mat1D_mulVec`,
  `PaperLib.Matrix.neg_compactDiff2Mat1D_eq`, `PaperLib.Matrix.isSymm_neg_compactDiff2Mat1D`,
  `PaperLib.Matrix.posSemidef_neg_compactDiff2Mat1D`,
  `PaperLib.Matrix.posDef_shift_sub_compactDiff2Mat1D`,
  `PaperLib.Matrix.varCoeffDiffusion2DSecond_mulVec`,
  `PaperLib.Matrix.varCoeffDiffusion2DFourth_mulVec`,
  `PaperLib.Matrix.neg_varCoeffDiffusion2DSecond_eq`,
  `PaperLib.Matrix.isSymm_neg_varCoeffDiffusion2DSecond`,
  `PaperLib.Matrix.dotProduct_neg_varCoeffDiffusion2DSecond_mulVec`,
  `PaperLib.Matrix.posSemidef_neg_varCoeffDiffusion2DSecond`,
  `PaperLib.Matrix.neg_varCoeffDiffusion2DSecond_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.posDef_shift_sub_varCoeffDiffusion2DSecond`,
  `PaperLib.Matrix.sum_neg_varCoeffDiffusion2DSecond_mulVec`,
  `PaperLib.Matrix.bijective_neg_varCoeffDiffusion2DSecond_on_zeroMean`: exact discrete flux
  factorization, symmetry, positive semidefiniteness, exact constant kernel, shifted positive
  definiteness, and zero-mean bijectivity for `-PaperLib.Matrix.varCoeffDiffusion2DSecond`.
* `PaperLib.Matrix.neg_compactDiff4Mat1D_const`,
  `PaperLib.Matrix.neg_varCoeffDiffusion2DFourth_const_eq`,
  `PaperLib.Matrix.isSymm_neg_varCoeffDiffusion2DFourth_const`,
  `PaperLib.Matrix.posSemidef_neg_varCoeffDiffusion2DFourth_const`,
  `PaperLib.Matrix.neg_varCoeffDiffusion2DFourth_const_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.posDef_shift_sub_varCoeffDiffusion2DFourth_const`: constant-coefficient
  `L + (1 / 12) * L ^ 2` factorization, symmetry, positive semidefiniteness, exact constant
  kernel, and shifted positive definiteness of `-PaperLib.Matrix.varCoeffDiffusion2DFourth`.
* `PaperLib.Matrix.not_isSymm_one_sub_compactDiff4Mat1D_six`,
  `PaperLib.Matrix.dotProduct_one_sub_compactDiff4Mat1D_six_lt_zero`,
  `PaperLib.Matrix.not_posDef_one_sub_compactDiff4Mat1D_six`,
  `PaperLib.Matrix.posDef_one_sub_compactDiff2Mat1D_six`: explicit variable-coefficient
  non-symmetry and indefiniteness witnesses on `ZMod 6` contrasted with second-order positive
  definiteness.

## References

* Sanjiva K. Lele, *Compact finite difference schemes with spectral-like resolution*, Journal of
  Computational Physics 103 (1992), no. 1, 16–42, `doi:10.1016/0021-9991(92)90324-r`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, SIAM, 2007, `doi:10.1137/1.9780898717839`.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  `doi:10.1007/978-0-387-21738-3`.
-/

public section

open scoped BigOperators Kronecker

namespace PaperLib.NumericalAnalysis

/-! ### 1. Fourth-Order Central Derivatives and Taylor Error Bounds -/

section CentralDiff4th

/-- Fourth-order central first-derivative finite-difference operator
`(f (x - 2 * dx) - 8 * f (x - dx) + 8 * f (x + dx) - f (x + 2 * dx)) / (12 * dx)`. -/
noncomputable def centralDiff1Fourth (f : ℝ → ℝ) (dx x : ℝ) : ℝ :=
  (f (x - 2 * dx) - 8 * f (x - dx) + 8 * f (x + dx) - f (x + 2 * dx)) / (12 * dx)

theorem centralDiff1Fourth_def (f : ℝ → ℝ) (dx x : ℝ) :
    centralDiff1Fourth f dx x =
      (f (x - 2 * dx) - 8 * f (x - dx) + 8 * f (x + dx) - f (x + 2 * dx)) / (12 * dx) := by rfl

@[simp, grind =]
theorem centralDiff1Fourth_apply (f : ℝ → ℝ) (dx x : ℝ) :
    centralDiff1Fourth f dx x =
      (f (x - 2 * dx) - 8 * f (x - dx) + 8 * f (x + dx) - f (x + 2 * dx)) / (12 * dx) := by rfl

/-- Fourth-order central second-derivative finite-difference operator
`(-f (x - 2 * dx) + 16 * f (x - dx) - 30 * f x + 16 * f (x + dx) - f (x + 2 * dx)) /
(12 * dx ^ 2)`. -/
noncomputable def centralDiff2Fourth (f : ℝ → ℝ) (dx x : ℝ) : ℝ :=
  (-f (x - 2 * dx) + 16 * f (x - dx) - 30 * f x + 16 * f (x + dx) - f (x + 2 * dx)) /
    (12 * dx ^ 2)

theorem centralDiff2Fourth_def (f : ℝ → ℝ) (dx x : ℝ) :
    centralDiff2Fourth f dx x =
      (-f (x - 2 * dx) + 16 * f (x - dx) - 30 * f x + 16 * f (x + dx) - f (x + 2 * dx)) /
        (12 * dx ^ 2) := by rfl

@[simp, grind =]
theorem centralDiff2Fourth_apply (f : ℝ → ℝ) (dx x : ℝ) :
    centralDiff2Fourth f dx x =
      (-f (x - 2 * dx) + 16 * f (x - dx) - 30 * f x + 16 * f (x + dx) - f (x + 2 * dx)) /
        (12 * dx ^ 2) := by rfl

/-- Dimension-by-dimension fourth-order central mixed derivative operator
`centralDiff1Fourth (fun x' ↦ centralDiff1Fourth (fun y' ↦ f x' y') dy y) dx x`. -/
noncomputable def centralMixedDiffFourth (f : ℝ → ℝ → ℝ) (dx dy x y : ℝ) : ℝ :=
  centralDiff1Fourth (fun x' ↦ centralDiff1Fourth (fun y' ↦ f x' y') dy y) dx x

theorem centralMixedDiffFourth_def (f : ℝ → ℝ → ℝ) (dx dy x y : ℝ) :
    centralMixedDiffFourth f dx dy x y =
      centralDiff1Fourth (fun x' ↦ centralDiff1Fourth (fun y' ↦ f x' y') dy y) dx x := by rfl

@[simp, grind =]
theorem centralMixedDiffFourth_apply (f : ℝ → ℝ → ℝ) (dx dy x y : ℝ) :
    centralMixedDiffFourth f dx dy x y =
      centralDiff1Fourth (fun x' ↦ centralDiff1Fourth (fun y' ↦ f x' y') dy y) dx x := by rfl

/-- Commutativity of the dimension-by-dimension fourth-order central mixed derivative. -/
theorem centralMixedDiffFourth_comm (f : ℝ → ℝ → ℝ) (dx dy x y : ℝ) :
    centralMixedDiffFourth f dx dy x y =
      centralDiff1Fourth (fun y' ↦ centralDiff1Fourth (fun x' ↦ f x' y') dx x) dy y := by
  simp only [centralMixedDiffFourth_def, centralDiff1Fourth_apply, div_eq_mul_inv]
  ring

private lemma taylor_lagrange_expansion {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (x Δ : ℝ) :
    ∃ ξ : ℝ, f (x + Δ) =
      (∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ * Δ ^ j * iteratedDeriv j f x) +
        iteratedDeriv (n + 1) f ξ * Δ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · exact ⟨x, by simp [Finset.sum_range_succ']⟩
  · have hne : x ≠ x + Δ := fun h ↦ hΔ (by linarith)
    obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (f := f) (x₀ := x) (x := x + Δ) (n := n) hf.contDiffOn
    have htay : taylorWithinEval f n (Set.uIcc x (x + Δ)) x (x + Δ) =
        ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ * Δ ^ j * iteratedDeriv j f x := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcd : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ n))).contDiffAt
      have hiter : iteratedDerivWithin j f (Set.uIcc x (x + Δ)) x = iteratedDeriv j f x := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne) hcd Set.left_mem_uIcc]
      rw [hiter, add_sub_cancel_left, smul_eq_mul, mul_assoc]
    exact ⟨ξ, by rw [htay, add_sub_cancel_left] at hrem; linarith⟩

private lemma abs_four_linear_le {c₁ c₂ y₁ y₂ y₃ y₄ B : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h1 : |y₁| ≤ B) (h2 : |y₂| ≤ B) (h3 : |y₃| ≤ B) (h4 : |y₄| ≤ B) :
    |-c₁ * y₁ + c₂ * y₂ + c₂ * y₃ - c₁ * y₄| ≤ (2 * c₁ + 2 * c₂) * B := by
  calc |-c₁ * y₁ + c₂ * y₂ + c₂ * y₃ - c₁ * y₄|
      ≤ |-c₁ * y₁ + c₂ * y₂ + c₂ * y₃| + |c₁ * y₄| := abs_sub _ _
    _ ≤ |-c₁ * y₁ + c₂ * y₂| + |c₂ * y₃| + |c₁ * y₄| := by gcongr; exact abs_add_le _ _
    _ ≤ |-c₁ * y₁| + |c₂ * y₂| + |c₂ * y₃| + |c₁ * y₄| := by gcongr; exact abs_add_le _ _
    _ = c₁ * |y₁| + c₂ * |y₂| + c₂ * |y₃| + c₁ * |y₄| := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    _ ≤ c₁ * B + c₂ * B + c₂ * B + c₁ * B := by gcongr
    _ = (2 * c₁ + 2 * c₂) * B := by ring

/-- Sharp fourth-order Taylor error bound for `PaperLib.NumericalAnalysis.centralDiff1Fourth`:
for `dx ≠ 0`, `ContDiff ℝ 5 f`, and `|iteratedDeriv 5 f y| ≤ B`,
`|centralDiff1Fourth f dx x - deriv f x| ≤ (1 / 18) * B * dx ^ 4`. -/
theorem abs_centralDiff1Fourth_sub_deriv_le {f : ℝ → ℝ} {dx B : ℝ}
    (hdx : dx ≠ 0) (hf : ContDiff ℝ 5 f) (hB : ∀ y : ℝ, |iteratedDeriv 5 f y| ≤ B)
    (x : ℝ) :
    |centralDiff1Fourth f dx x - deriv f x| ≤ (1 / 18 : ℝ) * B * dx ^ 4 := by
  have hf5 : ContDiff ℝ (4 + 1 : ℕ) f := hf
  obtain ⟨ξ₁, h₁⟩ := taylor_lagrange_expansion hf5 x (-2 * dx)
  obtain ⟨ξ₂, h₂⟩ := taylor_lagrange_expansion hf5 x (-dx)
  obtain ⟨ξ₃, h₃⟩ := taylor_lagrange_expansion hf5 x dx
  obtain ⟨ξ₄, h₄⟩ := taylor_lagrange_expansion hf5 x (2 * dx)
  have hsum : ∀ Δ : ℝ,
      (∑ j ∈ Finset.range 5, (j.factorial : ℝ)⁻¹ * Δ ^ j * iteratedDeriv j f x) =
        f x + Δ * deriv f x + (2 : ℝ)⁻¹ * Δ ^ 2 * iteratedDeriv 2 f x +
          (6 : ℝ)⁻¹ * Δ ^ 3 * iteratedDeriv 3 f x +
          (24 : ℝ)⁻¹ * Δ ^ 4 * iteratedDeriv 4 f x := fun Δ ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]; norm_num
  rw [hsum, show x + (-2 * dx) = x - 2 * dx by ring] at h₁
  rw [hsum, show x + (-dx) = x - dx by ring] at h₂
  rw [hsum] at h₃ h₄
  have herr : centralDiff1Fourth f dx x - deriv f x =
      (-32 * iteratedDeriv 5 f ξ₁ + 8 * iteratedDeriv 5 f ξ₂ +
        8 * iteratedDeriv 5 f ξ₃ - 32 * iteratedDeriv 5 f ξ₄) * dx ^ 4 / 1440 := by
    rw [centralDiff1Fourth_apply, h₁, h₂, h₃, h₄]; simp only [Nat.factorial]; field_simp [hdx]; ring
  have hdx4 : 0 ≤ dx ^ 4 := by rw [show dx ^ 4 = (dx ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have htri := abs_four_linear_le (by norm_num : (0 : ℝ) ≤ 32) (by norm_num : (0 : ℝ) ≤ 8)
    (hB ξ₁) (hB ξ₂) (hB ξ₃) (hB ξ₄)
  rw [herr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1440), abs_mul, abs_of_nonneg hdx4]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htri hdx4) (by norm_num)).trans_eq
    (by ring)

/-- Sharp fourth-order Taylor error bound for `PaperLib.NumericalAnalysis.centralDiff2Fourth`:
for `dx ≠ 0`, `ContDiff ℝ 6 f`, and `|iteratedDeriv 6 f y| ≤ B`,
`|centralDiff2Fourth f dx x - iteratedDeriv 2 f x| ≤ (1 / 54) * B * dx ^ 4`. -/
theorem abs_centralDiff2Fourth_sub_iteratedDeriv_le {f : ℝ → ℝ} {dx B : ℝ}
    (hdx : dx ≠ 0) (hf : ContDiff ℝ 6 f) (hB : ∀ y : ℝ, |iteratedDeriv 6 f y| ≤ B)
    (x : ℝ) :
    |centralDiff2Fourth f dx x - iteratedDeriv 2 f x| ≤ (1 / 54 : ℝ) * B * dx ^ 4 := by
  have hf6 : ContDiff ℝ (5 + 1 : ℕ) f := hf
  obtain ⟨ξ₁, h₁⟩ := taylor_lagrange_expansion hf6 x (-2 * dx)
  obtain ⟨ξ₂, h₂⟩ := taylor_lagrange_expansion hf6 x (-dx)
  obtain ⟨ξ₃, h₃⟩ := taylor_lagrange_expansion hf6 x dx
  obtain ⟨ξ₄, h₄⟩ := taylor_lagrange_expansion hf6 x (2 * dx)
  have hsum : ∀ Δ : ℝ,
      (∑ j ∈ Finset.range 6, (j.factorial : ℝ)⁻¹ * Δ ^ j * iteratedDeriv j f x) =
        f x + Δ * iteratedDeriv 1 f x + (2 : ℝ)⁻¹ * Δ ^ 2 * iteratedDeriv 2 f x +
          (6 : ℝ)⁻¹ * Δ ^ 3 * iteratedDeriv 3 f x +
          (24 : ℝ)⁻¹ * Δ ^ 4 * iteratedDeriv 4 f x +
          (120 : ℝ)⁻¹ * Δ ^ 5 * iteratedDeriv 5 f x := fun Δ ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, Nat.factorial]; norm_num
  rw [hsum, show x + (-2 * dx) = x - 2 * dx by ring] at h₁
  rw [hsum, show x + (-dx) = x - dx by ring] at h₂
  rw [hsum] at h₃ h₄
  have herr : centralDiff2Fourth f dx x - iteratedDeriv 2 f x =
      (-64 * iteratedDeriv 6 f ξ₁ + 16 * iteratedDeriv 6 f ξ₂ +
        16 * iteratedDeriv 6 f ξ₃ - 64 * iteratedDeriv 6 f ξ₄) * dx ^ 4 / 8640 := by
    rw [centralDiff2Fourth_apply, h₁, h₂, h₃, h₄]; simp only [Nat.factorial]; field_simp [hdx]; ring
  have hdx4 : 0 ≤ dx ^ 4 := by rw [show dx ^ 4 = (dx ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have htri := abs_four_linear_le (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 16)
    (hB ξ₁) (hB ξ₂) (hB ξ₃) (hB ξ₄)
  rw [herr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8640), abs_mul, abs_of_nonneg hdx4]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htri hdx4) (by norm_num)).trans_eq
    (by ring)

private lemma contDiff_poly_eval (p : Polynomial ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t ↦ p.eval t) := by
  rw [show (fun t ↦ p.eval t) = fun t ↦ ∑ k ∈ p.support, p.coeff k * t ^ k from
    funext fun t ↦ p.eval_eq_sum]
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_id.pow _)

private lemma iteratedDeriv_poly_eval (p : Polynomial ℝ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) y = (Polynomial.derivative^[k] p).eval y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, funext ih, Polynomial.deriv, Function.iterate_succ_apply']

private lemma derivative_iterate_eq_zero_of_degree_lt :
    ∀ (k : ℕ) {p : Polynomial ℝ}, p.degree < (k : ℕ) → Polynomial.derivative^[k] p = 0
  | 0, p, hp => by
    have hbot : p.degree = ⊥ := by
      rcases eq_or_ne p.degree ⊥ with h | h
      · exact h
      · exfalso; rcases WithBot.ne_bot_iff_exists.mp h with ⟨d, hd⟩; simp [← hd] at hp
    simp [Polynomial.degree_eq_bot.mp hbot]
  | k + 1, p, hp => by
    rw [Function.iterate_succ_apply]
    by_cases hp0 : p = 0
    · subst hp0; exact derivative_iterate_eq_zero_of_degree_lt k (by simp)
    · have hp_le : p.degree ≤ (k : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp ⊢
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp))
      exact derivative_iterate_eq_zero_of_degree_lt k
        (lt_of_lt_of_le (Polynomial.degree_derivative_lt hp0) hp_le)

/-- Exactness of `PaperLib.NumericalAnalysis.centralDiff1Fourth` on polynomials of degree at most
`4` for `dx ≠ 0`. -/
theorem centralDiff1Fourth_poly4 (p : Polynomial ℝ) (hp : p.degree ≤ 4) {dx : ℝ}
    (hdx : dx ≠ 0) (x : ℝ) :
    centralDiff1Fourth (fun t ↦ p.eval t) dx x = p.derivative.eval x := by
  have hp5 : p.degree < ((5 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (by decide))
  have hzero : ∀ y : ℝ, |iteratedDeriv 5 (fun t ↦ p.eval t) y| ≤ 0 := fun y ↦ by
    rw [iteratedDeriv_poly_eval, derivative_iterate_eq_zero_of_degree_lt 5 hp5,
      Polynomial.eval_zero, abs_zero]
  have hle := abs_centralDiff1Fourth_sub_deriv_le hdx (contDiff_poly_eval p 5) hzero x
  rw [mul_zero, zero_mul] at hle
  simpa [Polynomial.deriv] using sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Exactness of `PaperLib.NumericalAnalysis.centralDiff2Fourth` on polynomials of degree at most
`5` for `dx ≠ 0`. -/
theorem centralDiff2Fourth_poly5 (p : Polynomial ℝ) (hp : p.degree ≤ 5) {dx : ℝ}
    (hdx : dx ≠ 0) (x : ℝ) :
    centralDiff2Fourth (fun t ↦ p.eval t) dx x = (Polynomial.derivative^[2] p).eval x := by
  have hp6 : p.degree < ((6 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (by decide))
  have hzero : ∀ y : ℝ, |iteratedDeriv 6 (fun t ↦ p.eval t) y| ≤ 0 := fun y ↦ by
    rw [iteratedDeriv_poly_eval, derivative_iterate_eq_zero_of_degree_lt 6 hp6,
      Polynomial.eval_zero, abs_zero]
  have hle := abs_centralDiff2Fourth_sub_iteratedDeriv_le hdx (contDiff_poly_eval p 6) hzero x
  rw [mul_zero, zero_mul] at hle
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  rwa [iteratedDeriv_poly_eval] at heq

/-- Exactness of `PaperLib.NumericalAnalysis.centralMixedDiffFourth` on bilinear functions
`(x, y) ↦ c₀₀ + c₁₀ * x + c₀₁ * y + c₁₁ * x * y` for `dx ≠ 0` and `dy ≠ 0`. -/
theorem centralMixedDiffFourth_bilinear (c₀₀ c₁₀ c₀₁ c₁₁ : ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    centralMixedDiffFourth (fun x' y' ↦ c₀₀ + c₁₀ * x' + c₀₁ * y' + c₁₁ * x' * y') dx dy x y =
      c₁₁ := by
  rw [centralMixedDiffFourth_def]; simp only [centralDiff1Fourth_apply]; field_simp [hdx, hdy]; ring

/-- Exactness of `PaperLib.NumericalAnalysis.centralMixedDiffFourth` on separated products
`p x * q y` of polynomials with `p.degree ≤ 4` and `q.degree ≤ 4` for `dx ≠ 0` and `dy ≠ 0`. -/
theorem centralMixedDiffFourth_mul_poly4 (p q : Polynomial ℝ) (hp : p.degree ≤ 4)
    (hq : q.degree ≤ 4) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    centralMixedDiffFourth (fun x' y' ↦ p.eval x' * q.eval y') dx dy x y =
      p.derivative.eval x * q.derivative.eval y := by
  have hinner : ∀ x' : ℝ,
      centralDiff1Fourth (fun y' ↦ p.eval x' * q.eval y') dy y =
        p.eval x' * q.derivative.eval y := fun x' ↦ by
    rw [show centralDiff1Fourth (fun y' ↦ p.eval x' * q.eval y') dy y =
        p.eval x' * centralDiff1Fourth (fun y' ↦ q.eval y') dy y by
      simp only [centralDiff1Fourth_apply]; ring, centralDiff1Fourth_poly4 q hq hdy y]
  rw [centralMixedDiffFourth_def]
  simp_rw [hinner]
  rw [show centralDiff1Fourth (fun x' ↦ p.eval x' * q.derivative.eval y) dx x =
      centralDiff1Fourth (fun x' ↦ p.eval x') dx x * q.derivative.eval y by
    simp only [centralDiff1Fourth_apply]; ring, centralDiff1Fourth_poly4 p hp hdx x]

end CentralDiff4th

end PaperLib.NumericalAnalysis

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 2. Compact Variable-Coefficient Diffusion Stencils and 1D/2D Periodic Operators -/

section StencilMatrices

/-- The `3 × 3` second-order compact variable-coefficient diffusion stencil matrix `M_2`. -/
noncomputable def compactDiff2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  _root_.Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 2 | 0, 1 => -1 / 2
    | 1, 0 => 1 / 2 | 1, 1 => -1 | 1, 2 => 1 / 2
    | 2, 1 => -1 / 2 | 2, 2 => 1 / 2
    | _, _ => 0

theorem compactDiff2Matrix_def :
    compactDiff2Matrix = _root_.Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / 2 | 0, 1 => -1 / 2 | 1, 0 => 1 / 2 | 1, 1 => -1 | 1, 2 => 1 / 2
      | 2, 1 => -1 / 2 | 2, 2 => 1 / 2 | _, _ => 0 := by rfl

@[simp, grind =]
theorem compactDiff2Matrix_apply (i j : Fin 3) :
    compactDiff2Matrix i j = match i.1, j.1 with
      | 0, 0 => 1 / 2 | 0, 1 => -1 / 2 | 1, 0 => 1 / 2 | 1, 1 => -1 | 1, 2 => 1 / 2
      | 2, 1 => -1 / 2 | 2, 2 => 1 / 2 | _, _ => 0 := by rfl

/-- The `5 × 5` fourth-order compact variable-coefficient diffusion stencil matrix `M_4`. -/
noncomputable def compactDiff4Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  _root_.Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -25 / 144 | 0, 1 => 1 / 3  | 0, 2 => -1 / 4 | 0, 3 => 1 / 9  | 0, 4 => -1 / 48
    | 1, 0 => 1 / 6     | 1, 1 => 5 / 9  | 1, 2 => -1     | 1, 3 => 1 / 3  | 1, 4 => -1 / 18
    | 3, 0 => -1 / 18   | 3, 1 => 1 / 3  | 3, 2 => -1     | 3, 3 => 5 / 9  | 3, 4 => 1 / 6
    | 4, 0 => -1 / 48   | 4, 1 => 1 / 9  | 4, 2 => -1 / 4 | 4, 3 => 1 / 3  | 4, 4 => -25 / 144
    | _, _ => 0

theorem compactDiff4Matrix_def :
    compactDiff4Matrix = _root_.Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => -25 / 144 | 0, 1 => 1 / 3  | 0, 2 => -1 / 4 | 0, 3 => 1 / 9  | 0, 4 => -1 / 48
      | 1, 0 => 1 / 6     | 1, 1 => 5 / 9  | 1, 2 => -1     | 1, 3 => 1 / 3  | 1, 4 => -1 / 18
      | 3, 0 => -1 / 18   | 3, 1 => 1 / 3  | 3, 2 => -1     | 3, 3 => 5 / 9  | 3, 4 => 1 / 6
      | 4, 0 => -1 / 48   | 4, 1 => 1 / 9  | 4, 2 => -1 / 4 | 4, 3 => 1 / 3  | 4, 4 => -25 / 144
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem compactDiff4Matrix_apply (i j : Fin 5) :
    compactDiff4Matrix i j = match i.1, j.1 with
      | 0, 0 => -25 / 144 | 0, 1 => 1 / 3  | 0, 2 => -1 / 4 | 0, 3 => 1 / 9  | 0, 4 => -1 / 48
      | 1, 0 => 1 / 6     | 1, 1 => 5 / 9  | 1, 2 => -1     | 1, 3 => 1 / 3  | 1, 4 => -1 / 18
      | 3, 0 => -1 / 18   | 3, 1 => 1 / 3  | 3, 2 => -1     | 3, 3 => 5 / 9  | 3, 4 => 1 / 6
      | 4, 0 => -1 / 48   | 4, 1 => 1 / 9  | 4, 2 => -1 / 4 | 4, 3 => 1 / 3  | 4, 4 => -25 / 144
      | _, _ => 0 := by rfl

private lemma m2_00 : compactDiff2Matrix 0 0 = 1 / 2 := rfl

private lemma m2_01 : compactDiff2Matrix 0 1 = -1 / 2 := rfl

private lemma m2_02 : compactDiff2Matrix 0 2 = 0 := rfl

private lemma m2_10 : compactDiff2Matrix 1 0 = 1 / 2 := rfl

private lemma m2_11 : compactDiff2Matrix 1 1 = -1 := rfl

private lemma m2_12 : compactDiff2Matrix 1 2 = 1 / 2 := rfl

private lemma m2_20 : compactDiff2Matrix 2 0 = 0 := rfl

private lemma m2_21 : compactDiff2Matrix 2 1 = -1 / 2 := rfl

private lemma m2_22 : compactDiff2Matrix 2 2 = 1 / 2 := rfl

private lemma m4_00 : compactDiff4Matrix 0 0 = -25 / 144 := rfl

private lemma m4_01 : compactDiff4Matrix 0 1 = 1 / 3 := rfl

private lemma m4_02 : compactDiff4Matrix 0 2 = -1 / 4 := rfl

private lemma m4_03 : compactDiff4Matrix 0 3 = 1 / 9 := rfl

private lemma m4_04 : compactDiff4Matrix 0 4 = -1 / 48 := rfl

private lemma m4_10 : compactDiff4Matrix 1 0 = 1 / 6 := rfl

private lemma m4_11 : compactDiff4Matrix 1 1 = 5 / 9 := rfl

private lemma m4_12 : compactDiff4Matrix 1 2 = -1 := rfl

private lemma m4_13 : compactDiff4Matrix 1 3 = 1 / 3 := rfl

private lemma m4_14 : compactDiff4Matrix 1 4 = -1 / 18 := rfl

private lemma m4_20 : compactDiff4Matrix 2 0 = 0 := rfl

private lemma m4_21 : compactDiff4Matrix 2 1 = 0 := rfl

private lemma m4_22 : compactDiff4Matrix 2 2 = 0 := rfl

private lemma m4_23 : compactDiff4Matrix 2 3 = 0 := rfl

private lemma m4_24 : compactDiff4Matrix 2 4 = 0 := rfl

private lemma m4_30 : compactDiff4Matrix 3 0 = -1 / 18 := rfl

private lemma m4_31 : compactDiff4Matrix 3 1 = 1 / 3 := rfl

private lemma m4_32 : compactDiff4Matrix 3 2 = -1 := rfl

private lemma m4_33 : compactDiff4Matrix 3 3 = 5 / 9 := rfl

private lemma m4_34 : compactDiff4Matrix 3 4 = 1 / 6 := rfl

private lemma m4_40 : compactDiff4Matrix 4 0 = -1 / 48 := rfl

private lemma m4_41 : compactDiff4Matrix 4 1 = 1 / 9 := rfl

private lemma m4_42 : compactDiff4Matrix 4 2 = -1 / 4 := rfl

private lemma m4_43 : compactDiff4Matrix 4 3 = 1 / 3 := rfl

private lemma m4_44 : compactDiff4Matrix 4 4 = -25 / 144 := rfl

private noncomputable def compactDiff4RowWeight (s : Fin 5) : ℝ :=
  if s = 0 then 1 / 12
  else if s = 1 then -8 / 12
  else if s = 3 then 8 / 12
  else if s = 4 then -1 / 12
  else 0

private noncomputable def compactDiff4ColWeight (t : Fin 5) : ℝ :=
  if t = 0 then -1 / 12
  else if t = 1 then 4 / 3
  else if t = 2 then -5 / 2
  else if t = 3 then 4 / 3
  else -1 / 12

private lemma compactDiff4Matrix_row_mul_monomial (s : Fin 5) {r : ℕ} (hr : r < 5) :
    ∑ t : Fin 5, compactDiff4Matrix s t * ((t.1 : ℝ) - 2) ^ r =
      compactDiff4RowWeight s *
        ((Polynomial.X ^ r : Polynomial ℝ).derivative).eval ((s.1 : ℝ) - 2) := by
  rw [Fin.sum_univ_five]
  fin_cases s <;> interval_cases r <;>
    simp [compactDiff4RowWeight, compactDiff4Matrix_apply] <;>
    norm_num

private lemma compactDiff4Matrix_row_mul_poly4 (s : Fin 5) (q : Polynomial ℝ)
    (hq : q.degree ≤ 4) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    ∑ t : Fin 5, compactDiff4Matrix s t * q.eval (x + ((t.1 : ℝ) - 2) * dx) =
      compactDiff4RowWeight s * (dx * q.derivative.eval (x + ((s.1 : ℝ) - 2) * dx)) := by
  let lin : Polynomial ℝ := Polynomial.C dx * Polynomial.X + Polynomial.C x
  let qHat : Polynomial ℝ := q.comp lin
  have hlin_deg : lin.natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hdx]
  have hq_nat : qHat.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
    exact Polynomial.natDegree_le_of_degree_le hq
  have hq_eval : ∀ u : ℝ, q.eval (x + u * dx) = qHat.eval u := fun u ↦ by
    simp only [qHat, Polynomial.eval_comp, lin, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; ring_nf
  have hq_deriv : ∀ u : ℝ, dx * q.derivative.eval (x + u * dx) = qHat.derivative.eval u := by
    intro u
    have hlin_d : lin.derivative = Polynomial.C dx := by simp [lin]
    rw [show qHat.derivative = Polynomial.C dx * (q.derivative.comp lin) by
        rw [Polynomial.derivative_comp, hlin_d, mul_comm],
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring_nf
  simp_rw [hq_eval, hq_deriv]
  rw [Polynomial.as_sum_range_C_mul_X_pow' qHat (n := 5) (by omega)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.derivative_sum, Polynomial.derivative_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hmon := compactDiff4Matrix_row_mul_monomial s (Finset.mem_range.mp hr)
  calc ∑ t : Fin 5, compactDiff4Matrix s t * (qHat.coeff r * ((t.1 : ℝ) - 2) ^ r)
      = qHat.coeff r * ∑ t : Fin 5, compactDiff4Matrix s t * ((t.1 : ℝ) - 2) ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = qHat.coeff r * (compactDiff4RowWeight s *
          ((Polynomial.X ^ r : Polynomial ℝ).derivative).eval ((s.1 : ℝ) - 2)) := by rw [hmon]
    _ = _ := by ring

private lemma compactDiff4Matrix_col_sum (t : Fin 5) :
    ∑ s : Fin 5, compactDiff4Matrix s t = compactDiff4ColWeight t := by
  rw [Fin.sum_univ_five]
  fin_cases t <;> simp [compactDiff4ColWeight, compactDiff4Matrix_apply] <;> norm_num

/-- **Fourth-order compact polynomial exactness**: on any uniform five-point stencil
`i ↦ x + ((i.1 : ℝ) - 2) * dx` with `dx ≠ 0`, the `compactDiff4Matrix` bilinear form evaluates
`(a * q')'(x)` identically for all polynomials `a, q : Polynomial ℝ` with `a.degree + q.degree ≤ 5`.
-/
theorem compactDiff4_1D_poly5_exact (a q : Polynomial ℝ)
    (hdeg : a.degree + q.degree ≤ 5) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    (1 / dx ^ 2) * ∑ s : Fin 5, ∑ t : Fin 5,
      a.eval (x + ((s.1 : ℝ) - 2) * dx) * compactDiff4Matrix s t *
        q.eval (x + ((t.1 : ℝ) - 2) * dx) =
      (a * q.derivative).derivative.eval x := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hnat : a.natDegree + q.natDegree ≤ 5 := by
    rw [Polynomial.degree_eq_natDegree ha0, Polynomial.degree_eq_natDegree hq0,
      ← Nat.cast_add] at hdeg
    exact WithBot.coe_le_coe.mp hdeg
  have h0 : x + (((0 : Fin 5).1 : ℝ) - 2) * dx = x - 2 * dx := by norm_num; ring
  have h1 : x + (((1 : Fin 5).1 : ℝ) - 2) * dx = x - dx := by norm_num; ring
  have h2 : x + (((2 : Fin 5).1 : ℝ) - 2) * dx = x := by norm_num
  have h3 : x + (((3 : Fin 5).1 : ℝ) - 2) * dx = x + dx := by
    rw [show (3 : Fin 5).1 = 3 from rfl]; norm_num
  have h4 : x + (((4 : Fin 5).1 : ℝ) - 2) * dx = x + 2 * dx := by
    rw [show (4 : Fin 5).1 = 4 from rfl]; norm_num
  by_cases hq4 : q.natDegree ≤ 4
  · have hq_deg : q.degree ≤ 4 := Polynomial.degree_le_of_natDegree_le hq4
    have hrow : ∀ s : Fin 5,
        ∑ t : Fin 5, a.eval (x + ((s.1 : ℝ) - 2) * dx) * compactDiff4Matrix s t *
          q.eval (x + ((t.1 : ℝ) - 2) * dx) =
          a.eval (x + ((s.1 : ℝ) - 2) * dx) *
            (compactDiff4RowWeight s * (dx * q.derivative.eval (x + ((s.1 : ℝ) - 2) * dx))) :=
      fun s ↦ by
        rw [← compactDiff4Matrix_row_mul_poly4 s q hq_deg hdx x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hrow, Fin.sum_univ_five]
    have haq_deg : (a * q.derivative).degree ≤ 4 := by
      rcases eq_or_ne q.natDegree 0 with hq0' | hqpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0', Polynomial.derivative_C, mul_zero,
          Polynomial.degree_zero]
        exact bot_le
      · have hqd : q.derivative.natDegree ≤ q.natDegree - 1 :=
          Polynomial.natDegree_derivative_le (p := q)
        have hsum4 : a.natDegree + q.derivative.natDegree ≤ 4 := by
          have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hqpos)
          omega
        exact Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_mul_le.trans hsum4)
    have hd := PaperLib.NumericalAnalysis.centralDiff1Fourth_poly4 (a * q.derivative) haq_deg hdx x
    rw [PaperLib.NumericalAnalysis.centralDiff1Fourth_apply] at hd
    rw [← hd, h0, h1, h2, h3, h4]
    simp only [compactDiff4RowWeight, Polynomial.eval_mul]
    norm_num
    field_simp [hdx]; ring
  · have ha_nat : a.natDegree = 0 := by omega
    have ha_c : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_nat
    set c : ℝ := a.coeff 0
    have hq_deg : q.degree ≤ 5 := Polynomial.degree_le_of_natDegree_le (n := 5) (by omega)
    rw [ha_c, Finset.sum_comm]
    have hcol : ∀ t : Fin 5,
        ∑ s : Fin 5, (Polynomial.C c).eval (x + ((s.1 : ℝ) - 2) * dx) *
          compactDiff4Matrix s t * q.eval (x + ((t.1 : ℝ) - 2) * dx) =
          c * q.eval (x + ((t.1 : ℝ) - 2) * dx) * compactDiff4ColWeight t := fun t ↦ by
      rw [← compactDiff4Matrix_col_sum t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by simp only [Polynomial.eval_C]; ring
    simp_rw [hcol, Fin.sum_univ_five]
    have hd2 := PaperLib.NumericalAnalysis.centralDiff2Fourth_poly5 q hq_deg hdx x
    rw [PaperLib.NumericalAnalysis.centralDiff2Fourth_apply] at hd2
    have hderiv_eq : (Polynomial.C c * q.derivative).derivative.eval x =
        c * (Polynomial.derivative^[2] q).eval x := by
      simp [Polynomial.C_mul', Function.iterate_succ_apply']
    rw [hderiv_eq, ← hd2, h0, h1, h2, h3, h4]
    simp only [compactDiff4ColWeight]
    norm_num
    field_simp [hdx]; ring

end StencilMatrices

/-! ### 3. 1D and 2D Periodic Compact Variable-Coefficient Diffusion Matrices -/

section PeriodicCompactDiffusion

private lemma periodicStencil1D_mulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (N : ℕ) [NeZero N]
    (off : ZMod N) (a : ZMod N → ℝ) (dx : ℝ) (q : ZMod N → ℝ) (i : ZMod N) :
    ((_root_.Matrix.of fun i' j' : ZMod N ↦ (1 / dx ^ 2) * ∑ s : Fin k, ∑ t : Fin k,
        if j' = i' + (t.1 : ZMod N) - off then a (i' + (s.1 : ZMod N) - off) * M s t else 0) *ᵥ
      q) i =
      (1 / dx ^ 2) * ∑ s : Fin k, ∑ t : Fin k,
        a (i + (s.1 : ZMod N) - off) * M s t * q (i + (t.1 : ZMod N) - off) := by
  simp only [mulVec, dotProduct, _root_.Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin k,
      (∑ j : ZMod N, ∑ t : Fin k, (1 / dx ^ 2) *
          (if j = i + (t.1 : ZMod N) - off then a (i + (s.1 : ZMod N) - off) * M s t else 0) *
          q j) =
        (1 / dx ^ 2) * ∑ t : Fin k,
          a (i + (s.1 : ZMod N) - off) * M s t * q (i + (t.1 : ZMod N) - off) := by
    intro s
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hite : ∀ j : ZMod N,
        (1 / dx ^ 2) * (if j = i + (t.1 : ZMod N) - off then
          a (i + (s.1 : ZMod N) - off) * M s t else 0) * q j =
          if j = i + (t.1 : ZMod N) - off then
            (1 / dx ^ 2) * (a (i + (s.1 : ZMod N) - off) * M s t * q j)
          else 0 := fun j ↦ by split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hterm, ← Finset.mul_sum]

/-- The 1D periodic second-order compact variable-coefficient diffusion matrix on `ZMod N`. -/
noncomputable def compactDiff2Mat1D (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  _root_.Matrix.of fun i j ↦ (1 / dx ^ 2) * ∑ s : Fin 3, ∑ t : Fin 3,
    if j = i + (t.1 : ZMod N) - 1 then
      a (i + (s.1 : ZMod N) - 1) * compactDiff2Matrix s t else 0

theorem compactDiff2Mat1D_def (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) :
    compactDiff2Mat1D N a dx = _root_.Matrix.of fun i j ↦ (1 / dx ^ 2) * ∑ s : Fin 3, ∑ t : Fin 3,
      if j = i + (t.1 : ZMod N) - 1 then
        a (i + (s.1 : ZMod N) - 1) * compactDiff2Matrix s t else 0 := by rfl

@[simp, grind =]
theorem compactDiff2Mat1D_apply (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) (i j : ZMod N) :
    compactDiff2Mat1D N a dx i j = (1 / dx ^ 2) * ∑ s : Fin 3, ∑ t : Fin 3,
      if j = i + (t.1 : ZMod N) - 1 then
        a (i + (s.1 : ZMod N) - 1) * compactDiff2Matrix s t else 0 := by rfl

/-- The 1D periodic fourth-order compact variable-coefficient diffusion matrix on `ZMod N`. -/
noncomputable def compactDiff4Mat1D (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  _root_.Matrix.of fun i j ↦ (1 / dx ^ 2) * ∑ s : Fin 5, ∑ t : Fin 5,
    if j = i + (t.1 : ZMod N) - 2 then
      a (i + (s.1 : ZMod N) - 2) * compactDiff4Matrix s t else 0

theorem compactDiff4Mat1D_def (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) :
    compactDiff4Mat1D N a dx = _root_.Matrix.of fun i j ↦ (1 / dx ^ 2) * ∑ s : Fin 5, ∑ t : Fin 5,
      if j = i + (t.1 : ZMod N) - 2 then
        a (i + (s.1 : ZMod N) - 2) * compactDiff4Matrix s t else 0 := by rfl

@[simp, grind =]
theorem compactDiff4Mat1D_apply (N : ℕ) (a : ZMod N → ℝ) (dx : ℝ) (i j : ZMod N) :
    compactDiff4Mat1D N a dx i j = (1 / dx ^ 2) * ∑ s : Fin 5, ∑ t : Fin 5,
      if j = i + (t.1 : ZMod N) - 2 then
        a (i + (s.1 : ZMod N) - 2) * compactDiff4Matrix s t else 0 := by rfl

/-- Matrix-vector action of `PaperLib.Matrix.compactDiff2Mat1D` as a conservative centered flux
difference. -/
theorem compactDiff2Mat1D_mulVec (N : ℕ) [NeZero N] (a : ZMod N → ℝ) (dx : ℝ)
    (q : ZMod N → ℝ) (i : ZMod N) :
    (compactDiff2Mat1D N a dx *ᵥ q) i =
      (((a i + a (i + 1)) / 2) * (q (i + 1) - q i) -
        ((a (i - 1) + a i) / 2) * (q i - q (i - 1))) / dx ^ 2 := by
  rw [compactDiff2Mat1D_def, periodicStencil1D_mulVec compactDiff2Matrix N 1 a dx q i]
  simp only [Fin.sum_univ_three, m2_00, m2_01, m2_02, m2_10, m2_11, m2_12, m2_20, m2_21, m2_22,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  rw [show i + (2 : ZMod N) - 1 = i + 1 by ring, show i + (1 : ZMod N) - 1 = i by ring]
  ring

/-- Matrix-vector action of `PaperLib.Matrix.compactDiff4Mat1D` in stencil-sum form. -/
theorem compactDiff4Mat1D_mulVec (N : ℕ) [NeZero N] (a : ZMod N → ℝ) (dx : ℝ)
    (q : ZMod N → ℝ) (i : ZMod N) :
    (compactDiff4Mat1D N a dx *ᵥ q) i =
      (1 / dx ^ 2) * ∑ s : Fin 5, ∑ t : Fin 5,
        a (i + (s.1 : ZMod N) - 2) * compactDiff4Matrix s t * q (i + (t.1 : ZMod N) - 2) :=
  periodicStencil1D_mulVec compactDiff4Matrix N 2 a dx q i

private lemma periodicDiffMatrix_transpose_mulVec' (N : ℕ) [NeZero N] (y : ZMod N → ℝ)
    (i : ZMod N) : ((periodicDiffMatrix N)ᵀ *ᵥ y) i = y (i - 1) - y i := by
  simp only [mulVec, dotProduct, transpose_apply, periodicDiffMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have hiff : ∀ x : ZMod N, (i = x + 1) ↔ (x = i - 1) := fun x ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff]; simp

/-- Exact 1D flux factorization of `-PaperLib.Matrix.compactDiff2Mat1D`:
`-compactDiff2Mat1D N a dx = D_Nᵀ * diagonal w * D_N`. -/
theorem neg_compactDiff2Mat1D_eq (N : ℕ) [NeZero N] (a : ZMod N → ℝ) (dx : ℝ) :
    -compactDiff2Mat1D N a dx =
      (periodicDiffMatrix N)ᵀ *
        diagonal (fun i : ZMod N ↦ (a i + a (i + 1)) / (2 * dx ^ 2)) *
        periodicDiffMatrix N := by
  let W := diagonal (fun i : ZMod N ↦ (a i + a (i + 1)) / (2 * dx ^ 2))
  have hmul : ∀ q : ZMod N → ℝ, (-compactDiff2Mat1D N a dx) *ᵥ q =
      ((periodicDiffMatrix N)ᵀ * W * periodicDiffMatrix N) *ᵥ q := fun q ↦ by
    ext i
    rw [neg_mulVec, Pi.neg_apply, compactDiff2Mat1D_mulVec, _root_.Matrix.mul_assoc,
      ← mulVec_mulVec,
      ← mulVec_mulVec, periodicDiffMatrix_transpose_mulVec', mulVec_diagonal, mulVec_diagonal,
      periodicDiffMatrix_mulVec, periodicDiffMatrix_mulVec, sub_add_cancel]
    change -(((a i + a (i + 1)) / 2 * (q (i + 1) - q i) -
      (a (i - 1) + a i) / 2 * (q i - q (i - 1))) / dx ^ 2) = _
    ring
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (hmul (Pi.single j 1)) i

/-- `-PaperLib.Matrix.compactDiff2Mat1D N a dx` is symmetric. -/
theorem isSymm_neg_compactDiff2Mat1D (N : ℕ) [NeZero N] (a : ZMod N → ℝ) (dx : ℝ) :
    (-compactDiff2Mat1D N a dx).IsSymm := by
  rw [IsSymm, neg_compactDiff2Mat1D_eq, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, _root_.Matrix.mul_assoc]

/-- `-PaperLib.Matrix.compactDiff2Mat1D N a dx` is positive semidefinite whenever `∀ i, 0 ≤ a i`. -/
theorem posSemidef_neg_compactDiff2Mat1D (N : ℕ) [NeZero N] {a : ZMod N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (dx : ℝ) : (-compactDiff2Mat1D N a dx).PosSemidef := by
  rw [neg_compactDiff2Mat1D_eq]
  have hW : (diagonal (fun i : ZMod N ↦ (a i + a (i + 1)) / (2 * dx ^ 2))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ div_nonneg (add_nonneg (ha i) (ha (i + 1))) (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hW.conjTranspose_mul_mul_same (periodicDiffMatrix N)

/-- For `ε ≠ 0`, `0 ≤ α`, and `∀ i, 0 ≤ a i`, `ε ^ 2 • 1 - α • compactDiff2Mat1D N a dx`
is symmetric positive definite. -/
theorem posDef_shift_sub_compactDiff2Mat1D (N : ℕ) [NeZero N] {a : ZMod N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (dx : ℝ) {ε α : ℝ} (hε : ε ≠ 0) (hα : 0 ≤ α) :
    (ε ^ 2 • (1 : Matrix (ZMod N) (ZMod N) ℝ) - α • compactDiff2Mat1D N a dx).PosDef := by
  rw [show ε ^ 2 • (1 : Matrix (ZMod N) (ZMod N) ℝ) - α • compactDiff2Mat1D N a dx =
      ε ^ 2 • (1 : Matrix (ZMod N) (ZMod N) ℝ) + α • (-compactDiff2Mat1D N a dx) by
    rw [smul_neg, sub_eq_add_neg]]
  exact (PosDef.one.smul (sq_pos_of_ne_zero hε)).add_posSemidef
    ((posSemidef_neg_compactDiff2Mat1D N ha dx).smul hα)

/-- The 2D periodic second-order compact variable-coefficient diffusion matrix on
`ZMod Ny × ZMod Nx`, acting along `x` with `1 / dx ^ 2` and along `y` with `1 / dy ^ 2`. -/
noncomputable def varCoeffDiffusion2DSecond (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ)
    (dx dy : ℝ) : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ :=
  _root_.Matrix.of fun p₁ p₂ ↦
    (if p₁.1 = p₂.1 then compactDiff2Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
    (if p₁.2 = p₂.2 then compactDiff2Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0)

theorem varCoeffDiffusion2DSecond_def (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) :
    varCoeffDiffusion2DSecond Nx Ny a dx dy = _root_.Matrix.of fun p₁ p₂ ↦
      (if p₁.1 = p₂.1 then compactDiff2Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
      (if p₁.2 = p₂.2 then compactDiff2Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0) := by rfl

@[simp, grind =]
theorem varCoeffDiffusion2DSecond_apply (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ)
    (p₁ p₂ : ZMod Ny × ZMod Nx) :
    varCoeffDiffusion2DSecond Nx Ny a dx dy p₁ p₂ =
      (if p₁.1 = p₂.1 then compactDiff2Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
      (if p₁.2 = p₂.2 then compactDiff2Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0) := by rfl

/-- The 2D periodic fourth-order compact variable-coefficient diffusion matrix on
`ZMod Ny × ZMod Nx`, acting along `x` with `1 / dx ^ 2` and along `y` with `1 / dy ^ 2`. -/
noncomputable def varCoeffDiffusion2DFourth (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ)
    (dx dy : ℝ) : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ :=
  _root_.Matrix.of fun p₁ p₂ ↦
    (if p₁.1 = p₂.1 then compactDiff4Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
    (if p₁.2 = p₂.2 then compactDiff4Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0)

theorem varCoeffDiffusion2DFourth_def (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) :
    varCoeffDiffusion2DFourth Nx Ny a dx dy = _root_.Matrix.of fun p₁ p₂ ↦
      (if p₁.1 = p₂.1 then compactDiff4Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
      (if p₁.2 = p₂.2 then compactDiff4Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0) := by rfl

@[simp, grind =]
theorem varCoeffDiffusion2DFourth_apply (Nx Ny : ℕ) (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ)
    (p₁ p₂ : ZMod Ny × ZMod Nx) :
    varCoeffDiffusion2DFourth Nx Ny a dx dy p₁ p₂ =
      (if p₁.1 = p₂.1 then compactDiff4Mat1D Nx (fun i ↦ a (p₁.1, i)) dx p₁.2 p₂.2 else 0) +
      (if p₁.2 = p₂.2 then compactDiff4Mat1D Ny (fun j ↦ a (j, p₁.2)) dy p₁.1 p₂.1 else 0) := by rfl

private lemma block2D_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (opX : ZMod Ny → Matrix (ZMod Nx) (ZMod Nx) ℝ)
    (opY : ZMod Nx → Matrix (ZMod Ny) (ZMod Ny) ℝ)
    (q : ZMod Ny × ZMod Nx → ℝ) (j : ZMod Ny) (i : ZMod Nx) :
    ((_root_.Matrix.of fun p₁ p₂ : ZMod Ny × ZMod Nx ↦
        (if p₁.1 = p₂.1 then opX p₁.1 p₁.2 p₂.2 else 0) +
        (if p₁.2 = p₂.2 then opY p₁.2 p₁.1 p₂.1 else 0)) *ᵥ q) (j, i) =
      (opX j *ᵥ (fun i' ↦ q (j, i'))) i + (opY i *ᵥ (fun j' ↦ q (j', i))) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, _root_.Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [ite_true]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [ite_true]

/-- Matrix-vector action of `PaperLib.Matrix.varCoeffDiffusion2DSecond` splits into 1D `x`- and
`y`-slice actions. -/
theorem varCoeffDiffusion2DSecond_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) (q : ZMod Ny × ZMod Nx → ℝ)
    (j : ZMod Ny) (i : ZMod Nx) :
    (varCoeffDiffusion2DSecond Nx Ny a dx dy *ᵥ q) (j, i) =
      (compactDiff2Mat1D Nx (fun i' ↦ a (j, i')) dx *ᵥ (fun i' ↦ q (j, i'))) i +
      (compactDiff2Mat1D Ny (fun j' ↦ a (j', i)) dy *ᵥ (fun j' ↦ q (j', i))) j :=
  block2D_mulVec Nx Ny (fun j' ↦ compactDiff2Mat1D Nx (fun i' ↦ a (j', i')) dx)
    (fun i' ↦ compactDiff2Mat1D Ny (fun j' ↦ a (j', i')) dy) q j i

/-- Matrix-vector action of `PaperLib.Matrix.varCoeffDiffusion2DFourth` splits into 1D `x`- and
`y`-slice actions. -/
theorem varCoeffDiffusion2DFourth_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) (q : ZMod Ny × ZMod Nx → ℝ)
    (j : ZMod Ny) (i : ZMod Nx) :
    (varCoeffDiffusion2DFourth Nx Ny a dx dy *ᵥ q) (j, i) =
      (compactDiff4Mat1D Nx (fun i' ↦ a (j, i')) dx *ᵥ (fun i' ↦ q (j, i'))) i +
      (compactDiff4Mat1D Ny (fun j' ↦ a (j', i)) dy *ᵥ (fun j' ↦ q (j', i))) j :=
  block2D_mulVec Nx Ny (fun j' ↦ compactDiff4Mat1D Nx (fun i' ↦ a (j', i')) dx)
    (fun i' ↦ compactDiff4Mat1D Ny (fun j' ↦ a (j', i')) dy) q j i

private lemma kronecker_periodicDiffX_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (q : ZMod Ny × ZMod Nx → ℝ) (j : ZMod Ny) (i : ZMod Nx) :
    (((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx) *ᵥ q) (j, i) =
      q (j, i + 1) - q (j, i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, _root_.Matrix.one_apply,
    ite_mul, one_mul, zero_mul, periodicDiffMatrix_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']

private lemma kronecker_periodicDiffY_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (q : ZMod Ny × ZMod Nx → ℝ) (j : ZMod Ny) (i : ZMod Nx) :
    ((periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)) *ᵥ q) (j, i) =
      q (j + 1, i) - q (j, i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, _root_.Matrix.one_apply,
    mul_ite, mul_one, mul_zero, periodicDiffMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq]
  ring

private lemma kronecker_periodicDiffX_transpose_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (v : ZMod Ny × ZMod Nx → ℝ) (j : ZMod Ny) (i : ZMod Nx) :
    (((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)ᵀ *ᵥ v) (j, i) =
      v (j, i - 1) - v (j, i) := by
  rw [show ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)ᵀ =
      (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ (periodicDiffMatrix Nx)ᵀ by
    rw [← kroneckerMap_transpose, transpose_one]]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, _root_.Matrix.one_apply,
    ite_mul, one_mul, zero_mul, transpose_apply, periodicDiffMatrix_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  have hiff : ∀ x : ZMod Nx, (i = x + 1) ↔ (x = i - 1) := fun x ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma kronecker_periodicDiffY_transpose_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (v : ZMod Ny × ZMod Nx → ℝ) (j : ZMod Ny) (i : ZMod Nx) :
    ((periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))ᵀ *ᵥ v) (j, i) =
      v (j - 1, i) - v (j, i) := by
  rw [show (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))ᵀ =
      (periodicDiffMatrix Ny)ᵀ ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) by
    rw [← kroneckerMap_transpose, transpose_one]]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, _root_.Matrix.one_apply,
    mul_ite, mul_one, mul_zero, transpose_apply, periodicDiffMatrix_apply, sub_mul,
    ite_mul, zero_mul]
  have hiff : ∀ y : ZMod Ny, (j = y + 1) ↔ (y = j - 1) := fun y ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_eq]
  ring

/-- Exact 2D flux factorization of `-PaperLib.Matrix.varCoeffDiffusion2DSecond`:
`-L^{(2)}_a = D_xᵀ * W_x * D_x + D_yᵀ * W_y * D_y`. -/
theorem neg_varCoeffDiffusion2DSecond_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) :
    -varCoeffDiffusion2DSecond Nx Ny a dx dy =
      ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)ᵀ *
        diagonal (fun p : ZMod Ny × ZMod Nx ↦ (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2)) *
        ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx) +
      (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))ᵀ *
        diagonal (fun p : ZMod Ny × ZMod Nx ↦ (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2)) *
        (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)) := by
  let Dx := (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx
  let Dy := periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)
  let Wx := diagonal (fun p : ZMod Ny × ZMod Nx ↦ (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2))
  let Wy := diagonal (fun p : ZMod Ny × ZMod Nx ↦ (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2))
  have hmul : ∀ q : ZMod Ny × ZMod Nx → ℝ,
      (-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q =
        (Dxᵀ * Wx * Dx + Dyᵀ * Wy * Dy) *ᵥ q := fun q ↦ by
    ext ⟨j, i⟩
    rw [neg_mulVec, Pi.neg_apply, varCoeffDiffusion2DSecond_mulVec, compactDiff2Mat1D_mulVec,
      compactDiff2Mat1D_mulVec, add_mulVec, Pi.add_apply, _root_.Matrix.mul_assoc,
        _root_.Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      kronecker_periodicDiffX_transpose_mulVec, kronecker_periodicDiffY_transpose_mulVec,
      mulVec_diagonal, mulVec_diagonal, mulVec_diagonal, mulVec_diagonal,
      kronecker_periodicDiffX_mulVec, kronecker_periodicDiffX_mulVec,
      kronecker_periodicDiffY_mulVec, kronecker_periodicDiffY_mulVec,
      sub_add_cancel, sub_add_cancel]
    change -((((a (j, i) + a (j, i + 1)) / 2 * (q (j, i + 1) - q (j, i)) -
      (a (j, i - 1) + a (j, i)) / 2 * (q (j, i) - q (j, i - 1))) / dx ^ 2) +
      (((a (j, i) + a (j + 1, i)) / 2 * (q (j + 1, i) - q (j, i)) -
      (a (j - 1, i) + a (j, i)) / 2 * (q (j, i) - q (j - 1, i))) / dy ^ 2)) = _
    ring
  ext p₁ p₂
  simpa only [mulVec_single_one, col_apply] using congrFun (hmul (Pi.single p₂ 1)) p₁

/-- `-PaperLib.Matrix.varCoeffDiffusion2DSecond Nx Ny a dx dy` is symmetric. -/
theorem isSymm_neg_varCoeffDiffusion2DSecond (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) :
    (-varCoeffDiffusion2DSecond Nx Ny a dx dy).IsSymm := by
  rw [IsSymm, neg_varCoeffDiffusion2DSecond_eq, transpose_add, transpose_mul, transpose_mul,
    transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose, transpose_transpose,
    transpose_transpose, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w q : ι → ℝ) :
    dotProduct q ((Mᵀ * diagonal w * M) *ᵥ q) = ∑ p : ι, w p * (M *ᵥ q) p ^ 2 := by
  rw [_root_.Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal, sq]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Exact periodic discrete Dirichlet energy identity for
`-PaperLib.Matrix.varCoeffDiffusion2DSecond`: `q ⬝ᵥ ((-L^{(2)}_a) *ᵥ q)` equals the weighted sum
of squared forward differences in `x` and `y`. -/
theorem dotProduct_neg_varCoeffDiffusion2DSecond_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) (q : ZMod Ny × ZMod Nx → ℝ) :
    dotProduct q ((-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q) =
      ∑ p : ZMod Ny × ZMod Nx,
        ((a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) * (q (p.1, p.2 + 1) - q p) ^ 2 +
         (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) * (q (p.1 + 1, p.2) - q p) ^ 2) := by
  rw [neg_varCoeffDiffusion2DSecond_eq, add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_diagonal_mulVec, dotProduct_transpose_mul_diagonal_mulVec,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ ?_
  rw [kronecker_periodicDiffX_mulVec, kronecker_periodicDiffY_mulVec]

/-- `-PaperLib.Matrix.varCoeffDiffusion2DSecond Nx Ny a dx dy` is positive semidefinite whenever
`∀ p, 0 ≤ a p`. -/
theorem posSemidef_neg_varCoeffDiffusion2DSecond (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {a : ZMod Ny × ZMod Nx → ℝ} (ha : ∀ p, 0 ≤ a p) (dx dy : ℝ) :
    (-varCoeffDiffusion2DSecond Nx Ny a dx dy).PosSemidef := by
  rw [neg_varCoeffDiffusion2DSecond_eq]
  have hWx : (diagonal (fun p : ZMod Ny × ZMod Nx ↦
      (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2))).PosSemidef :=
    PosSemidef.diagonal fun p ↦ div_nonneg (add_nonneg (ha p) (ha (p.1, p.2 + 1))) (by positivity)
  have hWy : (diagonal (fun p : ZMod Ny × ZMod Nx ↦
      (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2))).PosSemidef :=
    PosSemidef.diagonal fun p ↦ div_nonneg (add_nonneg (ha p) (ha (p.1 + 1, p.2))) (by positivity)
  have hx := hWx.conjTranspose_mul_mul_same
    ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)
  have hy := hWy.conjTranspose_mul_mul_same
    (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))
  simpa only [conjTranspose_eq_transpose_of_trivial] using hx.add hy

private lemma eq_of_forall_add_one_eq {N : ℕ} [NeZero N] {f : ZMod N → ℝ}
    (hstep : ∀ i : ZMod N, f (i + 1) = f i) (i j : ZMod N) : f i = f j := by
  have hnat : ∀ n : ℕ, f (i + (n : ZMod N)) = f i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hstep, ih]
  have hj : i + ((j - i).val : ZMod N) = j := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hj, hnat]

private lemma eq_const_of_diffXY_sq_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {q : ZMod Ny × ZMod Nx → ℝ}
    (hX : ∑ p : ZMod Ny × ZMod Nx, (q (p.1, p.2 + 1) - q p) ^ 2 = 0)
    (hY : ∑ p : ZMod Ny × ZMod Nx, (q (p.1 + 1, p.2) - q p) ^ 2 = 0) :
    ∀ p₁ p₂ : ZMod Ny × ZMod Nx, q p₁ = q p₂ := by
  have hstepX : ∀ j : ZMod Ny, ∀ i : ZMod Nx, q (j, i + 1) = q (j, i) := fun j i ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hX (j, i)
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hstepY : ∀ j : ZMod Ny, ∀ i : ZMod Nx, q (j + 1, i) = q (j, i) := fun j i ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hY (j, i)
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  exact (eq_of_forall_add_one_eq (f := fun i ↦ q (j₁, i)) (hstepX j₁) i₁ i₂).trans
    (eq_of_forall_add_one_eq (f := fun j ↦ q (j, i₂)) (fun j ↦ hstepY j i₂) j₁ j₂)

/-- Exact constant kernel characterization of `-PaperLib.Matrix.varCoeffDiffusion2DSecond`:
for `0 < dx`, `0 < dy`, and `∀ p, 0 < a p`, `(-L^{(2)}_a) *ᵥ q = 0` iff `q` is constant. -/
theorem neg_varCoeffDiffusion2DSecond_mulVec_eq_zero_iff (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {a : ZMod Ny × ZMod Nx → ℝ} (ha : ∀ p, 0 < a p) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (q : ZMod Ny × ZMod Nx → ℝ) :
    (-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q = 0 ↔
      ∀ p₁ p₂ : ZMod Ny × ZMod Nx, q p₁ = q p₂ := by
  constructor
  · intro h0
    have henergy :
        ∑ p : ZMod Ny × ZMod Nx,
          ((a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) * (q (p.1, p.2 + 1) - q p) ^ 2 +
           (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) * (q (p.1 + 1, p.2) - q p) ^ 2) = 0 := by
      rw [← dotProduct_neg_varCoeffDiffusion2DSecond_mulVec, h0, dotProduct_zero]
    have hnonneg : ∀ p : ZMod Ny × ZMod Nx,
        0 ≤ (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) * (q (p.1, p.2 + 1) - q p) ^ 2 +
          (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) * (q (p.1 + 1, p.2) - q p) ^ 2 := fun p ↦
      add_nonneg (mul_nonneg (div_nonneg (add_pos (ha p) (ha _)).le (by positivity)) (sq_nonneg _))
        (mul_nonneg (div_nonneg (add_pos (ha p) (ha _)).le (by positivity)) (sq_nonneg _))
    have hterm : ∀ p : ZMod Ny × ZMod Nx,
        (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) * (q (p.1, p.2 + 1) - q p) ^ 2 +
          (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) * (q (p.1 + 1, p.2) - q p) ^ 2 = 0 :=
      fun p ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp
        henergy p (Finset.mem_univ p)
    have hX : ∑ p : ZMod Ny × ZMod Nx, (q (p.1, p.2 + 1) - q p) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hwx : 0 < (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) :=
          div_pos (add_pos (ha p) (ha _)) (by positivity)
        have hwy_nn : 0 ≤ (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) *
            (q (p.1 + 1, p.2) - q p) ^ 2 :=
          mul_nonneg (div_nonneg (add_pos (ha p) (ha _)).le (by positivity)) (sq_nonneg _)
        nlinarith [hterm p]
    have hY : ∑ p : ZMod Ny × ZMod Nx, (q (p.1 + 1, p.2) - q p) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hwy : 0 < (a p + a (p.1 + 1, p.2)) / (2 * dy ^ 2) :=
          div_pos (add_pos (ha p) (ha _)) (by positivity)
        have hwx_nn : 0 ≤ (a p + a (p.1, p.2 + 1)) / (2 * dx ^ 2) *
            (q (p.1, p.2 + 1) - q p) ^ 2 :=
          mul_nonneg (div_nonneg (add_pos (ha p) (ha _)).le (by positivity)) (sq_nonneg _)
        nlinarith [hterm p]
    exact eq_const_of_diffXY_sq_zero hX hY
  · intro hconst
    ext ⟨j, i⟩
    rw [neg_mulVec, Pi.neg_apply, Pi.zero_apply, varCoeffDiffusion2DSecond_mulVec,
      compactDiff2Mat1D_mulVec, compactDiff2Mat1D_mulVec, hconst (j, i + 1) (j, i),
      hconst (j, i - 1) (j, i), hconst (j + 1, i) (j, i), hconst (j - 1, i) (j, i)]
    ring

/-- For `ε ≠ 0`, `0 ≤ α`, and `∀ p, 0 ≤ a p`, the shifted 2D second-order compact operator
`ε ^ 2 • 1 - α • varCoeffDiffusion2DSecond Nx Ny a dx dy` is symmetric positive definite. -/
theorem posDef_shift_sub_varCoeffDiffusion2DSecond (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {a : ZMod Ny × ZMod Nx → ℝ} (ha : ∀ p, 0 ≤ a p) (dx dy : ℝ) {ε α : ℝ}
    (hε : ε ≠ 0) (hα : 0 ≤ α) :
    (ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) -
      α • varCoeffDiffusion2DSecond Nx Ny a dx dy).PosDef := by
  rw [show ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) -
        α • varCoeffDiffusion2DSecond Nx Ny a dx dy =
      ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) +
        α • (-varCoeffDiffusion2DSecond Nx Ny a dx dy) by rw [smul_neg, sub_eq_add_neg]]
  exact (PosDef.one.smul (sq_pos_of_ne_zero hε)).add_posSemidef
    ((posSemidef_neg_varCoeffDiffusion2DSecond Nx Ny ha dx dy).smul hα)

/-- Discrete conservation law: the entries of `(-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q`
sum to `0`. -/
theorem sum_neg_varCoeffDiffusion2DSecond_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (a : ZMod Ny × ZMod Nx → ℝ) (dx dy : ℝ) (q : ZMod Ny × ZMod Nx → ℝ) :
    ∑ p : ZMod Ny × ZMod Nx, ((-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q) p = 0 := by
  have h1 : (-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext ⟨j, i⟩
    rw [neg_mulVec, Pi.neg_apply, Pi.zero_apply, varCoeffDiffusion2DSecond_mulVec,
      compactDiff2Mat1D_mulVec, compactDiff2Mat1D_mulVec]; ring
  have hsum : ∑ p : ZMod Ny × ZMod Nx, ((-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q) p =
      dotProduct (fun _ ↦ (1 : ℝ)) ((-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q) := by
    simp [dotProduct]
  rw [hsum, (isSymm_neg_varCoeffDiffusion2DSecond Nx Ny a dx dy).dotProduct_mulVec_comm, h1,
    dotProduct_zero]

/-- **Zero-mean bijectivity of `-PaperLib.Matrix.varCoeffDiffusion2DSecond`**:
for `0 < dx`, `0 < dy`, and `∀ p, 0 < a p`, `-varCoeffDiffusion2DSecond Nx Ny a dx dy` restricts
to a bijection on `{q : ZMod Ny × ZMod Nx → ℝ // ∑ p, q p = 0}`. -/
theorem bijective_neg_varCoeffDiffusion2DSecond_on_zeroMean (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {a : ZMod Ny × ZMod Nx → ℝ} (ha : ∀ p, 0 < a p) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    Function.Bijective
      (fun q : {q : ZMod Ny × ZMod Nx → ℝ // ∑ p, q p = 0} ↦
        (⟨(-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q.1,
          sum_neg_varCoeffDiffusion2DSecond_mulVec Nx Ny a dx dy q.1⟩ :
          {q : ZMod Ny × ZMod Nx → ℝ // ∑ p, q p = 0})) := by
  let S : Submodule ℝ (ZMod Ny × ZMod Nx → ℝ) :=
    { carrier := {q | ∑ p, q p = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        change ∑ p, (u p + v p) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
      smul_mem' := fun c {u} hu ↦ by
        change ∑ p, c * u p = 0; rw [← Finset.mul_sum, hu, mul_zero] }
  let T : S →ₗ[ℝ] S :=
    { toFun := fun q ↦ ⟨(-varCoeffDiffusion2DSecond Nx Ny a dx dy) *ᵥ q.1,
        sum_neg_varCoeffDiffusion2DSecond_mulVec Nx Ny a dx dy q.1⟩
      map_add' := fun u v ↦ by ext p; simp [mulVec_add]
      map_smul' := fun c u ↦ by ext p; simp [mulVec_smul] }
  have hinj : Function.Injective T := by
    intro q₁ q₂ hq
    have hconst := (neg_varCoeffDiffusion2DSecond_mulVec_eq_zero_iff Nx Ny ha hdx hdy
      (q₁.1 - q₂.1)).mp (by rw [mulVec_sub, sub_eq_zero]; exact congrArg Subtype.val hq)
    have hq1 : ∑ p : ZMod Ny × ZMod Nx, q₁.1 p = 0 := q₁.2
    have hq2 : ∑ p : ZMod Ny × ZMod Nx, q₂.1 p = 0 := q₂.2
    have hmean : ∑ p : ZMod Ny × ZMod Nx, (q₁.1 - q₂.1) p = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hq1, hq2, sub_self]
    have hzero : q₁.1 - q₂.1 = 0 := by
      ext p
      have hsum : ∑ r : ZMod Ny × ZMod Nx, (q₁.1 - q₂.1) r =
          (Fintype.card (ZMod Ny × ZMod Nx) : ℝ) * (q₁.1 - q₂.1) p := by
        calc ∑ r : ZMod Ny × ZMod Nx, (q₁.1 - q₂.1) r
            = ∑ _r : ZMod Ny × ZMod Nx, (q₁.1 - q₂.1) p :=
              Finset.sum_congr rfl fun r _ ↦ hconst r p
          _ = (Fintype.card (ZMod Ny × ZMod Nx) : ℝ) * (q₁.1 - q₂.1) p := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hmean] at hsum
      exact (mul_eq_zero.mp hsum.symm).resolve_left
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  exact ⟨hinj, T.surjective_of_injective hinj⟩

/-- Exact constant-coefficient 1D factorization via `L + (1 / 12) * L ^ 2`:
for `a ≡ c`, `-compactDiff4Mat1D N (fun _ ↦ c) dx = (c / dx ^ 2) • (L_N + (1 / 12) • L_N ^ 2)`.
-/
theorem neg_compactDiff4Mat1D_const (N : ℕ) [NeZero N] (c dx : ℝ) :
    -compactDiff4Mat1D N (fun _ ↦ c) dx =
      (c / dx ^ 2) • (periodicLaplacian N + (1 / 12 : ℝ) • periodicLaplacian N ^ 2) := by
  have hmul : ∀ q : ZMod N → ℝ,
      (-compactDiff4Mat1D N (fun _ ↦ c) dx) *ᵥ q =
        ((c / dx ^ 2) • (periodicLaplacian N + (1 / 12 : ℝ) • periodicLaplacian N ^ 2)) *ᵥ q :=
    fun q ↦ by
      ext i
      rw [neg_mulVec, Pi.neg_apply, compactDiff4Mat1D_mulVec, smul_mulVec, Pi.smul_apply,
        smul_eq_mul, add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul,
        sq (periodicLaplacian N), ← mulVec_mulVec]
      simp_rw [periodicLaplacian_mulVec]
      simp only [Fin.sum_univ_five, m4_00, m4_01, m4_02, m4_03, m4_04, m4_10, m4_11, m4_12, m4_13,
        m4_14, m4_20, m4_21, m4_22, m4_23, m4_24, m4_30, m4_31, m4_32, m4_33, m4_34,
        m4_40, m4_41, m4_42, m4_43, m4_44, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
      rw [show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
      simp only [Nat.cast_ofNat]
      rw [show i + (1 : ZMod N) - 2 = i - 1 by ring, show i + (2 : ZMod N) - 2 = i by ring,
        show i + (3 : ZMod N) - 2 = i + 1 by ring, show i + (4 : ZMod N) - 2 = i + 2 by ring,
        show (i + 1) + 1 = i + 2 by ring, show (i + 1) - 1 = i by ring,
        show (i - 1) + 1 = i by ring, show (i - 1) - 1 = i - 2 by ring]
      ring
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (hmul (Pi.single j 1)) i

private lemma kronecker_one_mul_self (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicLaplacian Nx) =
      ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)ᵀ *
        ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx) := by
  have ht : ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)ᵀ =
      (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ (periodicDiffMatrix Nx)ᵀ := by
    rw [← kroneckerMap_transpose, transpose_one]
  rw [ht, ← mul_kronecker_mul, _root_.Matrix.one_mul, periodicLaplacian_def]

private lemma kronecker_mul_one_self (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    (periodicLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)) =
      (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))ᵀ *
        (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)) := by
  have ht : (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))ᵀ =
      (periodicDiffMatrix Ny)ᵀ ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) := by
    rw [← kroneckerMap_transpose, transpose_one]
  rw [ht, ← mul_kronecker_mul, _root_.Matrix.one_mul, periodicLaplacian_def]

/-- Exact 2D constant-coefficient factorization of `-PaperLib.Matrix.varCoeffDiffusion2DFourth` via
`L + (1 / 12) * L ^ 2` along each axis. -/
theorem neg_varCoeffDiffusion2DFourth_const_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (c dx dy : ℝ) :
    let Lx := (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicLaplacian Nx;
    let Ly := periodicLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ);
    -varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy =
      (c / dx ^ 2) • (Lx + (1 / 12 : ℝ) • Lx ^ 2) +
      (c / dy ^ 2) • (Ly + (1 / 12 : ℝ) • Ly ^ 2) := by
  intro Lx Ly
  have hLx_sq : Lx ^ 2 = (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ (periodicLaplacian Nx ^ 2) := by
    dsimp only [Lx]; rw [sq, sq, ← mul_kronecker_mul, _root_.Matrix.one_mul]
  have hLy_sq : Ly ^ 2 = (periodicLaplacian Ny ^ 2) ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) := by
    dsimp only [Ly]; rw [sq, sq, ← mul_kronecker_mul, _root_.Matrix.one_mul]
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  have hx := congrArg (fun M : Matrix (ZMod Nx) (ZMod Nx) ℝ ↦ M i₁ i₂)
    (neg_compactDiff4Mat1D_const Nx c dx)
  have hy := congrArg (fun M : Matrix (ZMod Ny) (ZMod Ny) ℝ ↦ M j₁ j₂)
    (neg_compactDiff4Mat1D_const Ny c dy)
  simp only [_root_.Matrix.neg_apply, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
    smul_eq_mul] at hx hy
  rw [_root_.Matrix.neg_apply, varCoeffDiffusion2DFourth_apply, _root_.Matrix.add_apply,
    _root_.Matrix.smul_apply,
    _root_.Matrix.smul_apply, _root_.Matrix.add_apply, _root_.Matrix.add_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hLx_sq, hLy_sq]
  dsimp only [Lx, Ly]
  simp only [kronecker_apply, _root_.Matrix.one_apply]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂
  · subst hj hi; simp only [ite_true, one_mul, mul_one]; linarith [hx, hy]
  · subst hj; simp only [ite_true, hi, ite_false, one_mul, mul_zero, add_zero]
    linarith [hx]
  · subst hi; simp only [hj, ite_false, ite_true, zero_mul, mul_one, zero_add]
    linarith [hy]
  · simp [hj, hi]

/-- When `a ≡ c`, `-PaperLib.Matrix.varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy` is
symmetric. -/
theorem isSymm_neg_varCoeffDiffusion2DFourth_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (c dx dy : ℝ) : (-varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy).IsSymm := by
  rw [neg_varCoeffDiffusion2DFourth_const_eq]
  have hLx_sym : ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicLaplacian Nx).IsSymm := by
    rw [IsSymm, ← kroneckerMap_transpose, transpose_one, (isSymm_periodicLaplacian Nx).eq]
  have hLy_sym : (periodicLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)).IsSymm := by
    rw [IsSymm, ← kroneckerMap_transpose, transpose_one, (isSymm_periodicLaplacian Ny).eq]
  rw [IsSymm, transpose_add, transpose_smul, transpose_smul, transpose_add, transpose_add,
    transpose_smul, transpose_smul]
  simp_rw [sq, transpose_mul]
  rw [hLx_sym.eq, hLy_sym.eq]

/-- When `a ≡ c` with `0 ≤ c`, `-PaperLib.Matrix.varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy`
is positive semidefinite via its `L + (1 / 12) * L ^ 2` factorization. -/
theorem posSemidef_neg_varCoeffDiffusion2DFourth_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {c : ℝ} (hc : 0 ≤ c) (dx dy : ℝ) :
    (-varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy).PosSemidef := by
  rw [neg_varCoeffDiffusion2DFourth_const_eq]
  have hLx_psd : ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicLaplacian Nx).PosSemidef := by
    rw [kronecker_one_mul_self]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self
        ((1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx)
  have hLy_psd : (periodicLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)).PosSemidef := by
    rw [kronecker_mul_one_self]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self
        (periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ))
  exact ((hLx_psd.add ((hLx_psd.pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 12))).smul
    (div_nonneg hc (sq_nonneg dx))).add
    ((hLy_psd.add ((hLy_psd.pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 12))).smul
      (div_nonneg hc (sq_nonneg dy)))

/-- Exact constant kernel characterization of constant-coefficient
`-PaperLib.Matrix.varCoeffDiffusion2DFourth`: for `0 < c`, `dx ≠ 0`, `dy ≠ 0`,
`(-L^{(4)}_{c}) *ᵥ q = 0` iff `q` is constant. -/
theorem neg_varCoeffDiffusion2DFourth_const_mulVec_eq_zero_iff (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {c : ℝ} (hc : 0 < c) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (q : ZMod Ny × ZMod Nx → ℝ) :
    (-varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy) *ᵥ q = 0 ↔
      ∀ p₁ p₂ : ZMod Ny × ZMod Nx, q p₁ = q p₂ := by
  let Dx := (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicDiffMatrix Nx
  let Dy := periodicDiffMatrix Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)
  let Lx := (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) ⊗ₖ periodicLaplacian Nx
  let Ly := periodicLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ)
  have hLx_eq : Lx = Dxᵀ * Dx := kronecker_one_mul_self Nx Ny
  have hLy_eq : Ly = Dyᵀ * Dy := kronecker_mul_one_self Nx Ny
  have hLx_sym : Lx.IsSymm := by rw [IsSymm, hLx_eq, transpose_mul, transpose_transpose]
  have hLy_sym : Ly.IsSymm := by rw [IsSymm, hLy_eq, transpose_mul, transpose_transpose]
  have hdot_sq : ∀ {M : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ}, M.IsSymm →
      dotProduct q ((M ^ 2) *ᵥ q) = ∑ p : ZMod Ny × ZMod Nx, (M *ᵥ q) p ^ 2 := fun hM ↦ by
    rw [sq, ← mulVec_mulVec, dotProduct_mulVec]
    nth_rw 1 [← hM.eq]
    rw [vecMul_transpose]
    simp only [dotProduct, sq]
  have hdot_Lx : dotProduct q (Lx *ᵥ q) = ∑ p : ZMod Ny × ZMod Nx, (Dx *ᵥ q) p ^ 2 := by
    rw [hLx_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; simp only [dotProduct, sq]
  have hdot_Ly : dotProduct q (Ly *ᵥ q) = ∑ p : ZMod Ny × ZMod Nx, (Dy *ᵥ q) p ^ 2 := by
    rw [hLy_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; simp only [dotProduct, sq]
  constructor
  · intro h0
    have hq0 : dotProduct q ((-varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy) *ᵥ q) = 0 := by
      rw [h0, dotProduct_zero]
    rw [neg_varCoeffDiffusion2DFourth_const_eq, add_mulVec, smul_mulVec, smul_mulVec,
      add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdot_Lx, hdot_Ly, hdot_sq hLx_sym,
      hdot_sq hLy_sym] at hq0
    have hcx : 0 < c / dx ^ 2 := div_pos hc (sq_pos_of_ne_zero hdx)
    have hcy : 0 < c / dy ^ 2 := div_pos hc (sq_pos_of_ne_zero hdy)
    have hnn : ∀ f : ZMod Ny × ZMod Nx → ℝ, 0 ≤ ∑ p, f p ^ 2 := fun f ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hDx0 : ∑ p : ZMod Ny × ZMod Nx, (Dx *ᵥ q) p ^ 2 = 0 := by
      nlinarith [hnn (Dx *ᵥ q), hnn (Lx *ᵥ q), hnn (Dy *ᵥ q), hnn (Ly *ᵥ q)]
    have hDy0 : ∑ p : ZMod Ny × ZMod Nx, (Dy *ᵥ q) p ^ 2 = 0 := by
      nlinarith [hnn (Dx *ᵥ q), hnn (Lx *ᵥ q), hnn (Dy *ᵥ q), hnn (Ly *ᵥ q)]
    have hX : ∑ p : ZMod Ny × ZMod Nx, (q (p.1, p.2 + 1) - q p) ^ 2 = 0 := by
      rw [← hDx0]
      exact Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ by rw [kronecker_periodicDiffX_mulVec]
    have hY : ∑ p : ZMod Ny × ZMod Nx, (q (p.1 + 1, p.2) - q p) ^ 2 = 0 := by
      rw [← hDy0]
      exact Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ by rw [kronecker_periodicDiffY_mulVec]
    exact eq_const_of_diffXY_sq_zero hX hY
  · intro hconst
    have hDx0 : Dx *ᵥ q = 0 := by
      ext ⟨j, i⟩; rw [kronecker_periodicDiffX_mulVec, Pi.zero_apply, hconst (j, i + 1) (j, i),
        sub_self]
    have hDy0 : Dy *ᵥ q = 0 := by
      ext ⟨j, i⟩; rw [kronecker_periodicDiffY_mulVec, Pi.zero_apply, hconst (j + 1, i) (j, i),
        sub_self]
    have hLx0 : Lx *ᵥ q = 0 := by rw [hLx_eq, ← mulVec_mulVec, hDx0, mulVec_zero]
    have hLy0 : Ly *ᵥ q = 0 := by rw [hLy_eq, ← mulVec_mulVec, hDy0, mulVec_zero]
    dsimp only [Lx, Ly] at hLx0 hLy0
    rw [neg_varCoeffDiffusion2DFourth_const_eq, add_mulVec, smul_mulVec, smul_mulVec,
      add_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
    simp_rw [sq, ← mulVec_mulVec]
    simp only [hLx0, hLy0, mulVec_zero, smul_zero, add_zero]

/-- For `ε ≠ 0`, `0 ≤ α`, and `0 ≤ c`, the constant-coefficient shifted 2D fourth-order compact
operator `ε ^ 2 • 1 - α • varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy` is symmetric positive
definite. -/
theorem posDef_shift_sub_varCoeffDiffusion2DFourth_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {c : ℝ} (hc : 0 ≤ c) (dx dy : ℝ) {ε α : ℝ} (hε : ε ≠ 0) (hα : 0 ≤ α) :
    (ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) -
      α • varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy).PosDef := by
  rw [show ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) -
        α • varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy =
      ε ^ 2 • (1 : Matrix (ZMod Ny × ZMod Nx) (ZMod Ny × ZMod Nx) ℝ) +
        α • (-varCoeffDiffusion2DFourth Nx Ny (fun _ ↦ c) dx dy) by rw [smul_neg, sub_eq_add_neg]]
  exact (PosDef.one.smul (sq_pos_of_ne_zero hε)).add_posSemidef
    ((posSemidef_neg_varCoeffDiffusion2DFourth_const Nx Ny hc dx dy).smul hα)

end PeriodicCompactDiffusion

/-! ### 4. Variable-Coefficient Non-Symmetry and Indefiniteness Witnesses on `ZMod 6` -/

section Witnesses

private lemma compactDiff4Mat1D_mulVec_one (N : ℕ) [NeZero N] (a q : ZMod N → ℝ) (i : ZMod N) :
    (compactDiff4Mat1D N a 1 *ᵥ q) i =
      a (i - 2) * (-25 / 144 * q (i - 2) + 1 / 3 * q (i - 1) - 1 / 4 * q i +
        1 / 9 * q (i + 1) - 1 / 48 * q (i + 2)) +
      a (i - 1) * (1 / 6 * q (i - 2) + 5 / 9 * q (i - 1) - q i +
        1 / 3 * q (i + 1) - 1 / 18 * q (i + 2)) +
      a (i + 1) * (-1 / 18 * q (i - 2) + 1 / 3 * q (i - 1) - q i +
        5 / 9 * q (i + 1) + 1 / 6 * q (i + 2)) +
      a (i + 2) * (-1 / 48 * q (i - 2) + 1 / 9 * q (i - 1) - 1 / 4 * q i +
        1 / 3 * q (i + 1) - 25 / 144 * q (i + 2)) := by
  rw [compactDiff4Mat1D_mulVec]
  simp only [Fin.sum_univ_five, m4_00, m4_01, m4_02, m4_03, m4_04, m4_10, m4_11, m4_12, m4_13,
    m4_14, m4_20, m4_21, m4_22, m4_23, m4_24, m4_30, m4_31, m4_32, m4_33, m4_34,
    m4_40, m4_41, m4_42, m4_43, m4_44, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  rw [show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  simp only [Nat.cast_ofNat]
  rw [show i + (1 : ZMod N) - 2 = i - 1 by ring, show i + (2 : ZMod N) - 2 = i by ring,
    show i + (3 : ZMod N) - 2 = i + 1 by ring, show i + (4 : ZMod N) - 2 = i + 2 by ring]
  ring

private lemma sum_zmod_six (f : ZMod 6 → ℝ) :
    ∑ i : ZMod 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Non-symmetry witness on `ZMod 6`: with `dx = 1` and strictly positive diffusivity
`a = ![1, 100, 1, 1, 1, 1]`, `1 - compactDiff4Mat1D 6 a 1` is NOT symmetric. -/
theorem not_isSymm_one_sub_compactDiff4Mat1D_six :
    let a : ZMod 6 → ℝ := ![1, 100, 1, 1, 1, 1]
    ¬ (1 - compactDiff4Mat1D 6 a 1).IsSymm := by
  intro a hsym
  have h01 := congrFun (congrFun hsym.eq 1) 0
  rw [transpose_apply] at h01
  have hv01 : (1 - compactDiff4Mat1D 6 a 1) 0 1 = -169 / 3 := by
    rw [_root_.Matrix.sub_apply, _root_.Matrix.one_apply,
      ite_eq_right_iff.mpr (fun h ↦ ((by decide : (0 : ZMod 6) ≠ 1) h).elim),
      zero_sub, show compactDiff4Mat1D 6 a 1 0 1 = (compactDiff4Mat1D 6 a 1 *ᵥ Pi.single 1 1) 0 by
        rw [mulVec_single_one, col_apply], compactDiff4Mat1D_mulVec_one,
      show (0 : ZMod 6) - 2 = 4 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
      show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) + 2 = 2 by decide]
    have ha : a 4 = 1 ∧ a 5 = 1 ∧ a 1 = 100 ∧ a 2 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
    simp only [Pi.single_apply, ite_true, show (4 : ZMod 6) ≠ 1 by decide,
      show (5 : ZMod 6) ≠ 1 by decide, show (0 : ZMod 6) ≠ 1 by decide,
      show (2 : ZMod 6) ≠ 1 by decide, ite_false]
    norm_num
  have hv10 : (1 - compactDiff4Mat1D 6 a 1) 1 0 = -4 / 3 := by
    rw [_root_.Matrix.sub_apply, _root_.Matrix.one_apply,
      ite_eq_right_iff.mpr (fun h ↦ ((by decide : (1 : ZMod 6) ≠ 0) h).elim),
      zero_sub, show compactDiff4Mat1D 6 a 1 1 0 = (compactDiff4Mat1D 6 a 1 *ᵥ Pi.single 0 1) 1 by
        rw [mulVec_single_one, col_apply], compactDiff4Mat1D_mulVec_one,
      show (1 : ZMod 6) - 2 = 5 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
      show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide]
    have ha : a 5 = 1 ∧ a 0 = 1 ∧ a 2 = 1 ∧ a 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
    simp only [Pi.single_apply, ite_true, show (5 : ZMod 6) ≠ 0 by decide,
      show (1 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 0 by decide,
      show (3 : ZMod 6) ≠ 0 by decide, ite_false]
    norm_num
  rw [hv01, hv10] at h01
  norm_num at h01

/-- Explicit Rayleigh-quotient negativity witness on `ZMod 6`: with `dx = 1`,
`a = ![1, 100, 1, 1, 1, 1]`, and `q = ![1, 3, 1, -1, 0, 1]`,
`q ⬝ᵥ (1 - compactDiff4Mat1D 6 a 1) *ᵥ q = -721 / 8 < 0`. -/
theorem dotProduct_one_sub_compactDiff4Mat1D_six_lt_zero :
    let a : ZMod 6 → ℝ := ![1, 100, 1, 1, 1, 1]
    let q : ZMod 6 → ℝ := ![1, 3, 1, -1, 0, 1]
    dotProduct q ((1 - compactDiff4Mat1D 6 a 1) *ᵥ q) = -721 / 8 ∧
      dotProduct q ((1 - compactDiff4Mat1D 6 a 1) *ᵥ q) < 0 := by
  intro a q
  have ha : a 0 = 1 ∧ a 1 = 100 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hq : q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 1 ∧ q 3 = -1 ∧ q 4 = 0 ∧ q 5 = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdot : dotProduct q ((1 - compactDiff4Mat1D 6 a 1) *ᵥ q) = -721 / 8 := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct, dotProduct, sum_zmod_six, sum_zmod_six]
    simp_rw [compactDiff4Mat1D_mulVec_one]
    rw [show (0 : ZMod 6) - 2 = 4 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
      show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) + 2 = 2 by decide,
      show (1 : ZMod 6) - 2 = 5 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
      show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide,
      show (2 : ZMod 6) - 2 = 0 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
      show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) + 2 = 4 by decide,
      show (3 : ZMod 6) - 2 = 1 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
      show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide,
      show (4 : ZMod 6) - 2 = 2 by decide, show (4 : ZMod 6) - 1 = 3 by decide,
      show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 2 = 0 by decide,
      show (5 : ZMod 6) - 2 = 3 by decide, show (5 : ZMod 6) - 1 = 4 by decide,
      show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) + 2 = 1 by decide]
    rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]
    norm_num
  exact ⟨hdot, by linarith⟩

/-- Indefiniteness witness on `ZMod 6`: with `dx = 1` and `a = ![1, 100, 1, 1, 1, 1]`,
`1 - compactDiff4Mat1D 6 a 1` is NOT positive definite. -/
theorem not_posDef_one_sub_compactDiff4Mat1D_six :
    let a : ZMod 6 → ℝ := ![1, 100, 1, 1, 1, 1]
    ¬ (1 - compactDiff4Mat1D 6 a 1).PosDef := by
  intro a hpd
  exact not_isSymm_one_sub_compactDiff4Mat1D_six hpd.isHermitian

/-- Positive definiteness contrast witness on `ZMod 6`: with `dx = 1` and
`a = ![1, 100, 1, 1, 1, 1]`, the second-order compact operator `1 - compactDiff2Mat1D 6 a 1`
IS symmetric positive definite. -/
theorem posDef_one_sub_compactDiff2Mat1D_six :
    let a : ZMod 6 → ℝ := ![1, 100, 1, 1, 1, 1]
    (1 - compactDiff2Mat1D 6 a 1).PosDef := by
  intro a
  have ha : ∀ i : ZMod 6, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  simpa using posDef_shift_sub_compactDiff2Mat1D 6 ha 1 (ε := 1) (α := 1) one_ne_zero zero_le_one

end Witnesses

end PaperLib.Matrix
