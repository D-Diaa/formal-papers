module

public import PaperLib.Analysis.Fourier.ReciprocalSineSum
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multivariate Uniform-Grid Discrete Fourier Smoothness

This module establishes quantitative forward and inverse smoothness estimates for the multivariate
uniform-grid Discrete Fourier Transform (DFT) on $(\mathbb{Z}/N\mathbb{Z})^d$:

1. **Multivariate uniform-grid DFT and inverse DFT**:
   * `Fourier.dftGrid` and `Fourier.dftGridInv` with linearity and exact grid-point inversion
     `Fourier.dftGridInv_dftGrid_gridPoint`.
2. **Coordinate differences, partial derivatives, and smoothness bounds**:
   * Coordinate forward differences `Fourier.coordFwdDiff`, iterated coordinate differences
     `Fourier.iteratedCoordFwdDiff`, divided differences `Fourier.iteratedCoordDividedDiff`,
     and mixed coordinate partial derivatives `Fourier.iteratedCoordPartial`.
   * `Fourier.norm_dftGrid_le_of_iteratedPartial`: forward spectral decay of order $M$ along each
     axis for $2\pi$-periodic $C^{Md}$ functions.
   * `Fourier.norm_iteratedDividedDiff_dftGridInv_le`: inverse divided-difference smoothness bound
     $\|\delta_h^{(M-2,\dots,M-2)} \mathcal{F}_N^{-1}[c](x)\| \le (\pi^2 / 3)^d (1 - N^{-2})^d C$
     for $M \ge 3$, deduced from `Complex.sum_norm_exp_sub_one_inv_sq`.
3. **Concrete sharpness witness**:
   * `Fourier.norm_iteratedDividedDiff_dftGridInv_eq_sharp_one` showing equality at $d = 1$,
     $N = 2$, $M = 3$, $x = 0$.

## Main declarations

* `Fourier.dftGrid`, `Fourier.dftGridInv`, `Fourier.dftGridInv_gridPoint`,
  `Fourier.dftGridInv_dftGrid_gridPoint`: uniform-grid multivariate DFT and inverse DFT.
* `Fourier.coordFwdDiff`, `Fourier.iteratedCoordFwdDiff`, `Fourier.iteratedCoordDividedDiff`,
  `Fourier.coordPartial`, `Fourier.iteratedCoordPartial`: coordinate difference and partial
  derivative operators.
* `Fourier.norm_dftGrid_le_of_iteratedPartial`: forward DFT decay estimate from bounded mixed
  partial derivatives.
* `Fourier.norm_iteratedDividedDiff_dftGridInv_le`: inverse DFT divided-difference bound.
* `Fourier.norm_iteratedDividedDiff_dftGridInv_eq_sharp_one`: sharpness witness.
-/

open scoped BigOperators

namespace Fourier

private theorem sum_exp_two_pi_mul_I_sub_eq_ite {N : ℕ} (hN : 1 ≤ N) (a b : Fin N) :
    (∑ r : Fin N, Complex.exp
      (2 * Real.pi * Complex.I * ((r : ℕ) : ℝ) * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))) =
      if a = b then (N : ℂ) else 0 := by
  let z : ℂ := Complex.exp
    (2 * Real.pi * Complex.I * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))
  have hpow : ∀ r : Fin N,
      Complex.exp
        (2 * Real.pi * Complex.I * ((r : ℕ) : ℝ) * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ)) =
        z ^ (r : ℕ) := by
    intro r; dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hab : a = b
  · subst hab; simp [z]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hzN : z ^ N = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hzne : z ≠ 1 := by
      intro hz1
      have hnorm0 : ‖z - 1‖ ^ 2 = 0 := by rw [hz1]; simp
      have harg : 2 * Real.pi * Complex.I * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ) =
          2 * Real.pi * (((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hsq : ‖z - 1‖ ^ 2 =
          4 * Real.sin (Real.pi * ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))) ^ 2 := by
        dsimp only [z]; rw [harg, Complex.norm_exp_two_pi_mul_I_sub_one_sq]
      rw [hsq] at hnorm0
      have hsin0 : Real.sin (Real.pi * ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))) = 0 := by
        nlinarith [sq_nonneg (Real.sin (Real.pi * ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))))]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have haLt : ((a : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr a.isLt
      have hbLt : ((b : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr b.isLt
      have hdiffNe : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) ≠ 0 := by
        intro h0
        exact hab (Fin.ext (by exact_mod_cast sub_eq_zero.mp h0))
      rcases lt_or_gt_of_ne hdiffNe with hlt | hgt
      · have hneg : Real.sin (Real.pi * ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))) < 0 := by
          refine Real.sin_neg_of_neg_of_neg_pi_lt
            (mul_neg_of_pos_of_neg Real.pi_pos (div_neg_of_neg_of_pos hlt hNpos)) ?_
          have : -1 < (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ) := by
            rw [lt_div_iff₀ hNpos]; linarith
          nlinarith [Real.pi_pos]
        linarith
      · have hpos' : 0 < Real.sin (Real.pi * ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ))) := by
          refine Real.sin_pos_of_pos_of_lt_pi
            (mul_pos Real.pi_pos (div_pos hgt hNpos)) ?_
          have : (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / (N : ℝ) < 1 := by
            rw [div_lt_iff₀ hNpos]; linarith
          nlinarith [Real.pi_pos]
        linarith
    have hgeom : (∑ r : Fin N, z ^ (r : ℕ)) * (z - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, hzN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)

end Fourier

public section

namespace Fourier

/-! ### 1. Multivariate Uniform-Grid Discrete Fourier Transform -/

section GridDFT

/-- Multivariate uniform-grid Discrete Fourier Transform on `(Fin d → Fin N) → ℂ`. -/
noncomputable def dftGrid (d N : ℕ) (u : (Fin d → Fin N) → ℂ) (k : Fin d → Fin N) : ℂ :=
  ∑ n : Fin d → Fin N,
    u n * Complex.exp
      (-2 * Real.pi * Complex.I *
        (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ))

/-- Function-level definitional formula for `Fourier.dftGrid`. -/
theorem dftGrid_def (d N : ℕ) :
    dftGrid d N = fun u k ↦ ∑ n : Fin d → Fin N,
      u n * Complex.exp
        (-2 * Real.pi * Complex.I *
          (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) := by
  rfl

/-- Pointwise evaluation of `Fourier.dftGrid`. -/
@[simp]
theorem dftGrid_apply (d N : ℕ) (u : (Fin d → Fin N) → ℂ) (k : Fin d → Fin N) :
    dftGrid d N u k = ∑ n : Fin d → Fin N,
      u n * Complex.exp
        (-2 * Real.pi * Complex.I *
          (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) := by
  rfl

/-- `Fourier.dftGrid` maps the zero grid function to zero. -/
@[simp]
theorem dftGrid_zero (d N : ℕ) : dftGrid d N 0 = 0 := by
  ext k; simp

/-- Additivity of `Fourier.dftGrid`. -/
@[simp]
theorem dftGrid_add (d N : ℕ) (u v : (Fin d → Fin N) → ℂ) :
    dftGrid d N (u + v) = dftGrid d N u + dftGrid d N v := by
  ext k; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Fourier.dftGrid`. -/
@[simp]
theorem dftGrid_smul (d N : ℕ) (a : ℂ) (u : (Fin d → Fin N) → ℂ) :
    dftGrid d N (a • u) = a • dftGrid d N u := by
  ext k; simp [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Trigonometric polynomial interpolation / inverse uniform-grid DFT on `Fin d → ℝ`. -/
noncomputable def dftGridInv (d N : ℕ) (c : (Fin d → Fin N) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ *
    ∑ k : Fin d → Fin N,
      c k * Complex.exp (Complex.I * (∑ j : Fin d, ((k j : ℕ) : ℝ) * x j))

/-- Function-level definitional formula for `Fourier.dftGridInv`. -/
theorem dftGridInv_def (d N : ℕ) :
    dftGridInv d N = fun c x ↦ ((N : ℂ) ^ d)⁻¹ *
      ∑ k : Fin d → Fin N,
        c k * Complex.exp (Complex.I * (∑ j : Fin d, ((k j : ℕ) : ℝ) * x j)) := by
  rfl

/-- Pointwise evaluation of `Fourier.dftGridInv`. -/
@[simp]
theorem dftGridInv_apply (d N : ℕ) (c : (Fin d → Fin N) → ℂ) (x : Fin d → ℝ) :
    dftGridInv d N c x = ((N : ℂ) ^ d)⁻¹ *
      ∑ k : Fin d → Fin N,
        c k * Complex.exp (Complex.I * (∑ j : Fin d, ((k j : ℕ) : ℝ) * x j)) := by
  rfl

/-- `Fourier.dftGridInv` maps zero coefficients to the zero function. -/
@[simp]
theorem dftGridInv_zero (d N : ℕ) : dftGridInv d N 0 = 0 := by
  ext x; simp

/-- Additivity of `Fourier.dftGridInv`. -/
@[simp]
theorem dftGridInv_add (d N : ℕ) (c₁ c₂ : (Fin d → Fin N) → ℂ) :
    dftGridInv d N (c₁ + c₂) = dftGridInv d N c₁ + dftGridInv d N c₂ := by
  ext x; simp [add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `Fourier.dftGridInv`. -/
@[simp]
theorem dftGridInv_smul (d N : ℕ) (a : ℂ) (c : (Fin d → Fin N) → ℂ) :
    dftGridInv d N (a • c) = a • dftGridInv d N c := by
  ext x
  simp only [dftGridInv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Evaluation of `Fourier.dftGridInv` at the uniform grid point `2π n / N`. -/
theorem dftGridInv_gridPoint (d N : ℕ) (c : (Fin d → Fin N) → ℂ) (n : Fin d → Fin N) :
    dftGridInv d N c (fun j ↦ 2 * Real.pi * ((n j : ℕ) : ℝ) / (N : ℝ)) =
      ((N : ℂ) ^ d)⁻¹ *
        ∑ k : Fin d → Fin N,
          c k * Complex.exp
            (2 * Real.pi * Complex.I *
              (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) := by
  simp only [dftGridInv_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  push_cast
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (j : Fin d) _ ↦ ?_
  ring

/-- Exact inversion of `Fourier.dftGrid` via `Fourier.dftGridInv` on uniform grid points. -/
theorem dftGridInv_dftGrid_gridPoint (d N : ℕ) (hN : 1 ≤ N)
    (u : (Fin d → Fin N) → ℂ) (n : Fin d → Fin N) :
    dftGridInv d N (dftGrid d N u) (fun j ↦ 2 * Real.pi * ((n j : ℕ) : ℝ) / (N : ℝ)) = u n := by
  rw [dftGridInv_gridPoint]
  simp only [dftGrid_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin d → Fin N,
      (∑ k : Fin d → Fin N,
        u m *
          Complex.exp
            (-2 * Real.pi * Complex.I *
              (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((m j : ℕ) : ℝ)) / (N : ℝ)) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ))) =
      if m = n then u n * (N : ℂ) ^ d else 0 := by
    intro m
    have hterm : ∀ k : Fin d → Fin N,
        u m *
          Complex.exp
            (-2 * Real.pi * Complex.I *
              (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((m j : ℕ) : ℝ)) / (N : ℝ)) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) =
        u m * ∏ j : Fin d, Complex.exp
          (2 * Real.pi * Complex.I * ((k j : ℕ) : ℝ) *
            (((n j : ℕ) : ℝ) - ((m j : ℕ) : ℝ)) / (N : ℝ)) := by
      intro k
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_sum]
      congr 2
      have hargEq :
          (-2 * (Real.pi : ℂ) * Complex.I *
              ((∑ j : Fin d, ((k j : ℕ) : ℝ) * ((m j : ℕ) : ℝ) : ℝ) : ℂ) / (N : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ) : ℝ) : ℂ) / (N : ℂ)) =
          ∑ j : Fin d, (2 * (Real.pi : ℂ) * Complex.I *
            (((k j : ℕ) : ℝ) : ℂ) * ((((n j : ℕ) : ℝ) : ℂ) - (((m j : ℕ) : ℝ) : ℂ)) / (N : ℂ)) := by
        push_cast
        simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      exact hargEq
    simp_rw [hterm]
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun j (r : Fin N) ↦ Complex.exp
        (2 * Real.pi * Complex.I * ((r : ℕ) : ℝ) *
          (((n j : ℕ) : ℝ) - ((m j : ℕ) : ℝ)) / (N : ℝ)))]
    simp_rw [sum_exp_two_pi_mul_I_sub_eq_ite hN]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      have hex : ∃ j : Fin d, n j ≠ m j := by
        by_contra hall; push Not at hall; exact hmn (funext fun j ↦ (hall j).symm)
      rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀), mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ n]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0)]

end GridDFT

/-! ### 2. Coordinate Differences, Partial Derivatives, and Smoothness Bounds -/

section SmoothnessBounds

/-- Forward finite difference of step `h` along coordinate `j : Fin d`. -/
def coordFwdDiff (d : ℕ) (j : Fin d) (h : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  f (Function.update x j (x j + h)) - f x

/-- Function-level definitional formula for `Fourier.coordFwdDiff`. -/
theorem coordFwdDiff_def (d : ℕ) (j : Fin d) (h : ℝ) :
    coordFwdDiff d j h = fun f x ↦ f (Function.update x j (x j + h)) - f x := by
  rfl

/-- Pointwise evaluation of `Fourier.coordFwdDiff`. -/
@[simp]
theorem coordFwdDiff_apply (d : ℕ) (j : Fin d) (h : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordFwdDiff d j h f x = f (Function.update x j (x j + h)) - f x := by
  rfl

/-- Iterated tensor-product coordinate forward difference applying `(coordFwdDiff d j h)^[m]`
across all coordinates `j : Fin d`. -/
def iteratedCoordFwdDiff (d m : ℕ) (h : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) f x

/-- Function-level definitional formula for `Fourier.iteratedCoordFwdDiff`. -/
theorem iteratedCoordFwdDiff_def (d m : ℕ) (h : ℝ) :
    iteratedCoordFwdDiff d m h = fun f x ↦
      (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) f x := by
  rfl

/-- Pointwise evaluation of `Fourier.iteratedCoordFwdDiff`. -/
theorem iteratedCoordFwdDiff_apply (d m : ℕ) (h : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    iteratedCoordFwdDiff d m h f x =
      (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) f x := by
  rfl

/-- Iterated coordinate divided-difference quotient of order `m` per axis (`m * d` total). -/
noncomputable def iteratedCoordDividedDiff (d m : ℕ) (h : ℝ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ((h : ℂ) ^ (m * d))⁻¹ * iteratedCoordFwdDiff d m h f x

/-- Function-level definitional formula for `Fourier.iteratedCoordDividedDiff`. -/
theorem iteratedCoordDividedDiff_def (d m : ℕ) (h : ℝ) :
    iteratedCoordDividedDiff d m h = fun f x ↦
      ((h : ℂ) ^ (m * d))⁻¹ * iteratedCoordFwdDiff d m h f x := by
  rfl

/-- Pointwise evaluation of `Fourier.iteratedCoordDividedDiff`. -/
@[simp]
theorem iteratedCoordDividedDiff_apply (d m : ℕ) (h : ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    iteratedCoordDividedDiff d m h f x =
      ((h : ℂ) ^ (m * d))⁻¹ * iteratedCoordFwdDiff d m h f x := by
  rfl

/-- First-order coordinate partial derivative along coordinate `j : Fin d`. -/
noncomputable def coordPartial (d : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ f (Function.update x j t)) (x j)

/-- Function-level definitional formula for `Fourier.coordPartial`. -/
theorem coordPartial_def (d : ℕ) (j : Fin d) :
    coordPartial d j = fun f x ↦ deriv (fun t : ℝ ↦ f (Function.update x j t)) (x j) := by
  rfl

/-- Pointwise evaluation of `Fourier.coordPartial`. -/
@[simp]
theorem coordPartial_apply (d : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordPartial d j f x = deriv (fun t : ℝ ↦ f (Function.update x j t)) (x j) := by
  rfl

/-- Iterated mixed coordinate partial derivative applying `(coordPartial d j)^[m]` across all
coordinates `j : Fin d`. -/
noncomputable def iteratedCoordPartial (d m : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (List.finRange d).foldr (fun j g ↦ (coordPartial d j)^[m] g) f x

/-- Function-level definitional formula for `Fourier.iteratedCoordPartial`. -/
theorem iteratedCoordPartial_def (d m : ℕ) :
    iteratedCoordPartial d m = fun f x ↦
      (List.finRange d).foldr (fun j g ↦ (coordPartial d j)^[m] g) f x := by
  rfl

/-- Pointwise evaluation of `Fourier.iteratedCoordPartial`. -/
theorem iteratedCoordPartial_apply (d m : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    iteratedCoordPartial d m f x =
      (List.finRange d).foldr (fun j g ↦ (coordPartial d j)^[m] g) f x := by
  rfl

end SmoothnessBounds

end Fourier

end

namespace Fourier

private theorem norm_exp_neg_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp (-x * Complex.I) - 1‖ = ‖Complex.exp (x * Complex.I) - 1‖ := by
  have hconj : Complex.exp ((-x : ℝ) * Complex.I) - 1 =
      star (Complex.exp ((x : ℝ) * Complex.I) - 1) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      star_one]
    ring
  have hcast : (-x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hcast, hconj, norm_star]

private theorem sin_pi_mul_div_pos {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    0 < Real.sin (Real.pi * (r : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : Real.pi * (r : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hrN
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hrpos) hNpos) hlt

private theorem norm_exp_two_pi_div_sub_one_pos {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    0 < ‖Complex.exp (2 * Real.pi * (r : ℝ) / (N : ℝ) * Complex.I) - 1‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro h1
  have hsq : ‖Complex.exp (2 * Real.pi * (r : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2 = 0 := by
    rw [h1]; simp
  have harg : (2 * (Real.pi : ℂ) * (r : ℝ) / (N : ℝ) * Complex.I) =
      2 * Real.pi * (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_two_pi_mul_I_sub_one_sq] at hsq
  have hsin := sin_pi_mul_div_pos (N := N) hr1 hrN
  rw [show Real.pi * ((r : ℝ) / (N : ℝ)) = Real.pi * (r : ℝ) / (N : ℝ) by ring] at hsq
  nlinarith [sq_pos_of_pos hsin]

private theorem prod_map_finRange {α : Type*} [CommMonoid α] (d : ℕ) (f : Fin d → α) :
    ((List.finRange d).map f).prod = ∏ j : Fin d, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.map_map]
    congr 1

private theorem update_eq_add_smul {d : ℕ} (j : Fin d) (x : Fin d → ℝ) (t : ℝ) :
    Function.update x j t = x + (t - x j) • Pi.single j 1 := by
  ext i; by_cases hij : i = j <;> simp [hij]

private theorem hasDerivAt_comp_update {d : ℕ} {j : Fin d} {f : (Fin d → ℝ) → ℂ}
    (hf : Differentiable ℝ f) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x j s))
      (fderiv ℝ f (Function.update x j t) (Pi.single j 1)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j 1) t := by
    have h1 : (fun s : ℝ ↦ Function.update x j s) = fun s : ℝ ↦ x + (s - x j) • Pi.single j 1 :=
      funext (update_eq_add_smul j x)
    rw [h1]
    simpa using (((hasDerivAt_id t).sub_const (x j)).smul_const (Pi.single j 1)).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f (Function.update x j t)) (Function.update x j t) :=
    (hf (Function.update x j t)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt t hfd hd

private theorem coordPartial_eq_fderiv {d : ℕ} {j : Fin d} {f : (Fin d → ℝ) → ℂ}
    (hf : Differentiable ℝ f) (x : Fin d → ℝ) :
    coordPartial d j f x = fderiv ℝ f x (Pi.single j 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ f (Function.update x j s))
      (fderiv ℝ f (Function.update x j (x j)) (Pi.single j 1)) (x j) :=
    hasDerivAt_comp_update hf x (x j)
  rw [Function.update_eq_self] at hd
  exact hd.deriv

private theorem contDiff_coordFwdDiff {d k : ℕ} {j : Fin d} {h : ℝ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (coordFwdDiff d j h f) := by
  have h1 : coordFwdDiff d j h f = fun x : Fin d → ℝ ↦ f (x + h • Pi.single j 1) - f x := by
    ext x; rw [coordFwdDiff_apply, update_eq_add_smul, add_sub_cancel_left]
  rw [h1]
  have hid : ContDiff ℝ k (fun x : Fin d → ℝ ↦ x + h • Pi.single j 1) :=
    ContDiff.add contDiff_id contDiff_const
  exact ContDiff.sub (ContDiff.comp hf hid) hf

private theorem contDiff_iterate_coordFwdDiff {d k m : ℕ} {j : Fin d} {h : ℝ}
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k ((coordFwdDiff d j h)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_coordFwdDiff ih

private theorem contDiff_coordPartial {d k : ℕ} {j : Fin d} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (k + 1) f) : ContDiff ℝ k (coordPartial d j f) := by
  have heq : coordPartial d j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) :=
    funext (coordPartial_eq_fderiv (hf.differentiable (by positivity)))
  rw [heq]
  have happ : ContDiff ℝ k
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ)) : ((Fin d → ℝ) →L[ℝ] ℂ) → ℂ) :=
    ContinuousLinearMap.contDiff _
  exact ContDiff.comp happ (ContDiff.fderiv_right hf le_rfl)

private theorem contDiff_iterate_coordPartial {d k m : ℕ} {j : Fin d} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (k + m) f) : ContDiff ℝ k ((coordPartial d j)^[m] f) := by
  induction m generalizing k with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ContDiff ℝ (k + 1) ((coordPartial d j)^[m] f) := by
      have hf' : ContDiff ℝ ((k + 1) + m : ℕ) f := by
        have heq : ((k + 1) + m : ℕ) = k + (m + 1) := by omega
        rw [heq]; exact hf
      exact ih hf'
    exact contDiff_coordPartial hstep

private theorem coordFwdDiff_comm (d : ℕ) (i j : Fin d) (h : ℝ) (f : (Fin d → ℝ) → ℂ) :
    coordFwdDiff d i h (coordFwdDiff d j h f) = coordFwdDiff d j h (coordFwdDiff d i h f) := by
  ext x
  simp only [coordFwdDiff_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Function.update_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hij),
      Function.update_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij),
      Function.update_comm hij]
    ring

private theorem coordPartial_coordFwdDiff_comm {d : ℕ} (i j : Fin d) (h : ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : Differentiable ℝ f) :
    coordPartial d i (coordFwdDiff d j h f) = coordFwdDiff d j h (coordPartial d i f) := by
  have hshift : (fun x : Fin d → ℝ ↦ Function.update x j (x j + h)) =
      fun x : Fin d → ℝ ↦ x + h • Pi.single j 1 := by
    ext x; rw [update_eq_add_smul, add_sub_cancel_left]
  have hfShift : Differentiable ℝ (fun x : Fin d → ℝ ↦ f (x + h • Pi.single j 1)) :=
    hf.comp (differentiable_id.add (differentiable_const _))
  ext x
  have h1 : coordFwdDiff d j h f =
      (fun z : Fin d → ℝ ↦ f (z + h • Pi.single j 1)) - f := by
    ext z; rw [Pi.sub_apply, coordFwdDiff_apply, congr_fun hshift z]
  rw [h1, coordPartial_eq_fderiv (hfShift.sub hf), fderiv_sub (hfShift x) (hf x),
    sub_apply, fderiv_comp_add_right, coordFwdDiff_apply,
    coordPartial_eq_fderiv hf, coordPartial_eq_fderiv hf, congr_fun hshift x]

private theorem iterate_coordPartial_iterate_coordFwdDiff_comm {d m : ℕ} (i j : Fin d) (h : ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f) :
    (coordPartial d i)^[m] ((coordFwdDiff d j h)^[m] f) =
      (coordFwdDiff d j h)^[m] ((coordPartial d i)^[m] f) := by
  suffices hgen : ∀ r s : ℕ, ContDiff ℝ r f →
      (coordPartial d i)^[r] ((coordFwdDiff d j h)^[s] f) =
        (coordFwdDiff d j h)^[s] ((coordPartial d i)^[r] f) from hgen m m hf
  intro r
  induction r with
  | zero => intro s _; rfl
  | succ r ihr =>
    intro s hfr
    have hfr' : ContDiff ℝ r f := hfr.of_le (by exact_mod_cast Nat.le_succ r)
    rw [Function.iterate_succ_apply', ihr s hfr']
    have hcd : ContDiff ℝ (1 : ℕ) ((coordPartial d i)^[r] f) := by
      have h1r : ContDiff ℝ (1 + r : ℕ) f := by
        have heq : (1 + r : ℕ) = r + 1 := Nat.add_comm 1 r
        rw [heq]; exact hfr
      exact contDiff_iterate_coordPartial h1r
    have hcomm1 : ∀ t : ℕ,
        coordPartial d i ((coordFwdDiff d j h)^[t] ((coordPartial d i)^[r] f)) =
          (coordFwdDiff d j h)^[t] (coordPartial d i ((coordPartial d i)^[r] f)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [Function.iterate_succ_apply' (f := coordFwdDiff d j h),
          coordPartial_coordFwdDiff_comm i j h
            ((contDiff_iterate_coordFwdDiff hcd).differentiable (by decide)),
          iht]
        symm
        exact Function.iterate_succ_apply' (coordFwdDiff d j h) t _
    rw [hcomm1 s]
    exact congrArg ((coordFwdDiff d j h)^[s])
      (Function.iterate_succ_apply' (coordPartial d i) r f).symm

private theorem norm_iterate_coordFwdDiff_le {d M : ℕ} {j : Fin d} {h B : ℝ}
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ M f) (_hB : 0 ≤ B)
    (hBound : ∀ x, ‖((coordPartial d j)^[M] f) x‖ ≤ B) (x : Fin d → ℝ) :
    ‖((coordFwdDiff d j h)^[M] f) x‖ ≤ |h| ^ M * B := by
  induction M generalizing f x with
  | zero => simpa using hBound x
  | succ M ih =>
    have hf1 : ContDiff ℝ (1 : ℕ) f := hf.of_le (by exact_mod_cast Nat.succ_pos M)
    have hBound' : ∀ y, ‖((coordPartial d j)^[M] (coordPartial d j f)) y‖ ≤ B := fun y ↦ by
      rw [← Function.iterate_succ_apply (f := coordPartial d j)]; exact hBound y
    have hIH : ∀ y, ‖((coordFwdDiff d j h)^[M] (coordPartial d j f)) y‖ ≤ |h| ^ M * B :=
      fun y ↦ ih (contDiff_coordPartial hf) hBound' y
    let F : (Fin d → ℝ) → ℂ := (coordFwdDiff d j h)^[M] f
    have hFdiff : Differentiable ℝ F :=
      (contDiff_iterate_coordFwdDiff hf1).differentiable (by decide)
    have hFderiv : ∀ y, ‖coordPartial d j F y‖ ≤ |h| ^ M * B := by
      intro y
      have hcomm : coordPartial d j ((coordFwdDiff d j h)^[M] f) =
          (coordFwdDiff d j h)^[M] (coordPartial d j f) := by
        clear F hFdiff hBound hBound' hIH ih hf
        induction M with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply' (f := coordFwdDiff d j h),
            coordPartial_coordFwdDiff_comm j j h
              ((contDiff_iterate_coordFwdDiff hf1).differentiable (by decide)),
            ihk]
          symm
          exact Function.iterate_succ_apply' (coordFwdDiff d j h) k _
      change ‖coordPartial d j ((coordFwdDiff d j h)^[M] f) y‖ ≤ |h| ^ M * B
      rw [hcomm]; exact hIH y
    rw [Function.iterate_succ_apply' (f := coordFwdDiff d j h)]
    change ‖F (Function.update x j (x j + h)) - F x‖ ≤ |h| ^ (M + 1) * B
    have hφ : ∀ t : ℝ, HasDerivAt (fun s ↦ F (Function.update x j s))
        (coordPartial d j F (Function.update x j t)) t := fun t ↦ by
      have hd := hasDerivAt_comp_update (j := j) hFdiff x t
      rw [coordPartial_eq_fderiv hFdiff]
      exact hd
    have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
    rcases le_or_gt 0 h with hh | hh
    · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := x j) (b := x j + h)
        (fun t _ ↦ (hφ t).hasDerivWithinAt) (fun t _ ↦ hFderiv (Function.update x j t))
        (x j + h) (Set.right_mem_Icc.mpr (by linarith))
      rw [hupd] at hmvt
      calc
        ‖F (Function.update x j (x j + h)) - F x‖
            ≤ |h| ^ M * B * (x j + h - x j) := hmvt
        _ = |h| ^ (M + 1) * B := by rw [abs_of_nonneg hh]; ring
    · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := x j + h) (b := x j)
        (fun t _ ↦ (hφ t).hasDerivWithinAt) (fun t _ ↦ hFderiv (Function.update x j t))
        (x j) (Set.right_mem_Icc.mpr (by linarith))
      rw [hupd] at hmvt
      calc
        ‖F (Function.update x j (x j + h)) - F x‖
            = ‖F x - F (Function.update x j (x j + h))‖ := norm_sub_rev _ _
        _ ≤ |h| ^ M * B * (x j - (x j + h)) := hmvt
        _ = |h| ^ (M + 1) * B := by rw [abs_of_neg hh]; ring

private theorem norm_foldr_coordFwdDiff_le (d M : ℕ) (L : List (Fin d)) {h B : ℝ}
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ (M * L.length) f) (hB : 0 ≤ B)
    (hBound : ∀ x, ‖L.foldr (fun j g ↦ (coordPartial d j)^[M] g) f x‖ ≤ B)
    (x : Fin d → ℝ) :
    ‖L.foldr (fun j g ↦ (coordFwdDiff d j h)^[M] g) f x‖ ≤ |h| ^ (M * L.length) * B := by
  induction L generalizing f B x with
  | nil => simpa using hBound x
  | cons j L ih =>
    simp only [List.foldr_cons, List.length_cons] at hf hBound ⊢
    have hMulNat : M * (L.length + 1) = M * L.length + M := Nat.mul_succ M L.length
    have hMul : ((M : WithTop ℕ∞) * ((L.length + 1 : ℕ) : WithTop ℕ∞)) =
        ((M * L.length + M : ℕ) : WithTop ℕ∞) := by push_cast; ring
    have hf' : ContDiff ℝ (M * L.length + M : ℕ) f := by
      rw [hMul] at hf; exact hf
    have hcdFold : ∀ (L' : List (Fin d)) (k : ℕ) (g : (Fin d → ℝ) → ℂ),
        ContDiff ℝ (M * L'.length + k : ℕ) g →
        ContDiff ℝ k (L'.foldr (fun i φ ↦ (coordPartial d i)^[M] φ) g) := by
      intro L'
      induction L' with
      | nil => intro k g hg; simpa using hg
      | cons i L'' ihL =>
        intro k g hg
        simp only [List.foldr_cons, List.length_cons] at hg ⊢
        have hg' : ContDiff ℝ (M * L''.length + (k + M) : ℕ) g := by
          have heq : M * L''.length + (k + M) = M * (L''.length + 1) + k := by ring
          rw [heq]; exact hg
        exact contDiff_iterate_coordPartial (ihL (k + M) g hg')
    have hStep1 := norm_iterate_coordFwdDiff_le (h := h) (hcdFold L M f hf') hB hBound
    have hCommL :
        (coordFwdDiff d j h)^[M] (L.foldr (fun i g ↦ (coordPartial d i)^[M] g) f) =
          L.foldr (fun i g ↦ (coordPartial d i)^[M] g) ((coordFwdDiff d j h)^[M] f) := by
      clear hf hMulNat hMul hBound hStep1 ih
      induction L with
      | nil => rfl
      | cons r L' ihL =>
        simp only [List.foldr_cons, List.length_cons] at hf' ⊢
        have hfSub : ContDiff ℝ (M * L'.length + M : ℕ) f :=
          hf'.of_le (by
            have hle : M * L'.length + M ≤ M * (L'.length + 1) + M := by
              have : L'.length ≤ L'.length + 1 := Nat.le_succ _
              nlinarith
            exact_mod_cast hle)
        have hcd' := hcdFold L' M f hfSub
        rw [← ihL hfSub, iterate_coordPartial_iterate_coordFwdDiff_comm r j h hcd']
    have hCommD :
        (coordFwdDiff d j h)^[M] (L.foldr (fun i g ↦ (coordFwdDiff d i h)^[M] g) f) =
          L.foldr (fun i g ↦ (coordFwdDiff d i h)^[M] g) ((coordFwdDiff d j h)^[M] f) := by
      clear hf hf' hMulNat hMul hBound hStep1 hCommL ih
      induction L with
      | nil => rfl
      | cons r L' ihL =>
        simp only [List.foldr_cons]
        rw [← ihL, Function.Commute.iterate_iterate (coordFwdDiff_comm d j r h) M M
          (L'.foldr (fun i g ↦ (coordFwdDiff d i h)^[M] g) f)]
    rw [hCommD]
    have hStep2 := ih (contDiff_iterate_coordFwdDiff
        (hf'.of_le (by exact_mod_cast Nat.le_add_right _ _)))
      (mul_nonneg (pow_nonneg (abs_nonneg h) M) hB)
      (fun y ↦ by rw [← hCommL]; exact hStep1 y) x
    calc
      ‖L.foldr (fun i g ↦ (coordFwdDiff d i h)^[M] g) ((coordFwdDiff d j h)^[M] f) x‖
          ≤ |h| ^ (M * L.length) * (|h| ^ M * B) := hStep2
      _ = |h| ^ (M * (L.length + 1)) * B := by rw [hMulNat, pow_add]; ring

private noncomputable def gridPt {d : ℕ} (N : ℕ) (n : Fin d → Fin N) : Fin d → ℝ :=
  fun i ↦ 2 * Real.pi * ((n i : ℕ) : ℝ) / (N : ℝ)

private def shiftCoord {d N : ℕ} (hN : 1 ≤ N) (j : Fin d) (n : Fin d → Fin N) :
    Fin d → Fin N :=
  Function.update n j ⟨((n j : ℕ) + 1) % N, Nat.mod_lt _ (by omega)⟩

private def unshiftCoord {d N : ℕ} (hN : 1 ≤ N) (j : Fin d) (n : Fin d → Fin N) :
    Fin d → Fin N :=
  Function.update n j ⟨((n j : ℕ) + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩

private theorem unshiftCoord_shiftCoord {d N : ℕ} (hN : 1 ≤ N) (j : Fin d) (n : Fin d → Fin N) :
    unshiftCoord hN j (shiftCoord hN j n) = n := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [unshiftCoord, shiftCoord, Function.update_self]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (n i : ℕ) + 1 + (N - 1) = (n i : ℕ) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (n i).isLt]
  · simp [unshiftCoord, shiftCoord, hij]

private theorem shiftCoord_unshiftCoord {d N : ℕ} (hN : 1 ≤ N) (j : Fin d) (n : Fin d → Fin N) :
    shiftCoord hN j (unshiftCoord hN j n) = n := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [unshiftCoord, shiftCoord, Function.update_self]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (n i : ℕ) + (N - 1) + 1 = (n i : ℕ) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (n i).isLt]
  · simp [unshiftCoord, shiftCoord, hij]

private theorem periodic_coordFwdDiff {d : ℕ} {j : Fin d} {h : ℝ} {g : (Fin d → ℝ) → ℂ}
    (hg : ∀ i x, g (Function.update x i (x i + 2 * Real.pi)) = g x) :
    ∀ i x, coordFwdDiff d j h g (Function.update x i (x i + 2 * Real.pi)) =
      coordFwdDiff d j h g x := by
  intro i x
  simp only [coordFwdDiff_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : Function.update (Function.update x i (x i + 2 * Real.pi)) i
          (Function.update x i (x i + 2 * Real.pi) i + h) =
        Function.update (Function.update x i (x i + h)) i (x i + h + 2 * Real.pi) := by
      rw [Function.update_self, Function.update_idem, Function.update_idem]
      ring_nf
    have h2 : Function.update (Function.update x i (x i + h)) i (x i + h + 2 * Real.pi) =
        Function.update (Function.update x i (x i + h)) i
          ((Function.update x i (x i + h)) i + 2 * Real.pi) := by
      rw [Function.update_self]
    rw [h1, h2, hg i (Function.update x i (x i + h)), hg i x]
  · have hcomm :
        Function.update (Function.update x i (x i + 2 * Real.pi)) j
          (Function.update x i (x i + 2 * Real.pi) j + h) =
        Function.update (Function.update x j (x j + h)) i
          ((Function.update x j (x j + h)) i + 2 * Real.pi) := by
      rw [Function.update_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hij),
        Function.update_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij),
        Function.update_comm hij]
    rw [hcomm, hg i (Function.update x j (x j + h)), hg i x]

private theorem periodic_iterate_coordFwdDiff {d m : ℕ} {j : Fin d} {h : ℝ}
    {g : (Fin d → ℝ) → ℂ} (hg : ∀ i x, g (Function.update x i (x i + 2 * Real.pi)) = g x) :
    ∀ i x, (coordFwdDiff d j h)^[m] g (Function.update x i (x i + 2 * Real.pi)) =
      (coordFwdDiff d j h)^[m] g x := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    intro i x
    rw [Function.iterate_succ_apply' (f := coordFwdDiff d j h)]
    exact periodic_coordFwdDiff (j := j) (h := h) ih i x

private theorem norm_dftGrid_coordFwdDiff {d N : ℕ} (hN : 1 ≤ N) (j : Fin d)
    {g : (Fin d → ℝ) → ℂ} (hg : ∀ i x, g (Function.update x i (x i + 2 * Real.pi)) = g x)
    (k : Fin d → Fin N) :
    ‖dftGrid d N (fun n ↦ coordFwdDiff d j (2 * Real.pi / (N : ℝ)) g (gridPt N n)) k‖ =
      ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ *
        ‖dftGrid d N (fun n ↦ g (gridPt N n)) k‖ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshiftVal : ∀ n : Fin d → Fin N,
      g (Function.update (gridPt N n) j (gridPt N n j + 2 * Real.pi / (N : ℝ))) =
        g (gridPt N (shiftCoord hN j n)) := by
    intro n
    by_cases hwrap : (n j : ℕ) + 1 < N
    · congr 1; ext i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, gridPt, shiftCoord, Nat.mod_eq_of_lt hwrap]
        push_cast; ring
      · simp [hij, gridPt, shiftCoord]
    · have heqN : (n j : ℕ) + 1 = N := by omega
      have hmod0 : ((n j : ℕ) + 1) % N = 0 := by rw [heqN, Nat.mod_self]
      have hpt : Function.update (gridPt N n) j (gridPt N n j + 2 * Real.pi / (N : ℝ)) =
          Function.update (gridPt N (shiftCoord hN j n)) j
            (gridPt N (shiftCoord hN j n) j + 2 * Real.pi) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, gridPt, shiftCoord, hmod0]
          have hcast : ((n i : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heqN
          calc
            2 * Real.pi * ((n i : ℕ) : ℝ) / (N : ℝ) + 2 * Real.pi / (N : ℝ)
                = 2 * Real.pi * (((n i : ℕ) : ℝ) + 1) / (N : ℝ) := by ring
            _ = 2 * Real.pi * (N : ℝ) / (N : ℝ) := by rw [hcast]
            _ = 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) + 2 * Real.pi := by
                field_simp [hNne]; ring
        · simp [hij, gridPt, shiftCoord]
      rw [hpt, hg j]
  have hexpShift : ∀ n : Fin d → Fin N,
      Complex.exp
        (-2 * Real.pi * Complex.I *
          (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) / (N : ℝ)) =
      Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) *
        Complex.exp
          (-2 * Real.pi * Complex.I *
            (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ)) / (N : ℝ)) := by
    intro n
    rw [← Complex.exp_add]
    have hsumDiff :
        (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ)) -
          (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) =
        ((k j : ℕ) : ℝ) * ((((n j : ℕ) + 1) % N : ℕ) : ℝ) -
          ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [shiftCoord]
      · intro i _ hij; simp [shiftCoord, hij]
      · intro hj0; exact False.elim (hj0 (Finset.mem_univ j))
    by_cases hwrap : (n j : ℕ) + 1 < N
    · congr 1
      rw [Nat.mod_eq_of_lt hwrap] at hsumDiff
      push_cast at hsumDiff
      have hsumEq :
          ((∑ i : Fin d, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ) : ℝ) : ℂ) =
            ((∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ) : ℝ) : ℂ) +
              (((k j : ℕ) : ℝ) : ℂ) := by
        exact_mod_cast (show ∑ i, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ) =
          (∑ i, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) + ((k j : ℕ) : ℝ) by linarith)
      rw [hsumEq]; field_simp [hNneC]; ring
    · have heqN : (n j : ℕ) + 1 = N := by omega
      have hmod0 : ((n j : ℕ) + 1) % N = 0 := by rw [heqN, Nat.mod_self]
      rw [hmod0] at hsumDiff
      have hnCast : ((n j : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : ((n j : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heqN
        linarith
      have hsumEq :
          ((∑ i : Fin d, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ) : ℝ) : ℂ) =
            ((∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ) : ℝ) : ℂ) -
              (((k j : ℕ) : ℝ) : ℂ) * ((N : ℝ) - 1) := by
        have hr : ∑ i, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ) =
            (∑ i, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) - ((k j : ℕ) : ℝ) * ((N : ℝ) - 1) := by
          simp only [Nat.cast_zero, mul_zero, zero_sub] at hsumDiff
          rw [hnCast] at hsumDiff
          linarith
        exact_mod_cast hr
      have hdiffExp :
          (-2 * Real.pi * Complex.I *
            (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) / (N : ℝ)) =
          (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I +
            -2 * Real.pi * Complex.I *
              (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((shiftCoord hN j n i : ℕ) : ℝ)) / (N : ℝ)) +
            ((-((k j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hsumEq]; push_cast; field_simp [hNneC]; ring
      rw [hdiffExp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdftEq :
      dftGrid d N (fun n ↦ coordFwdDiff d j (2 * Real.pi / (N : ℝ)) g (gridPt N n)) k =
        (Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1) *
          dftGrid d N (fun n ↦ g (gridPt N n)) k := by
    simp only [dftGrid_apply, coordFwdDiff_apply, sub_mul, Finset.sum_sub_distrib]
    have hshiftSum :
        (∑ n : Fin d → Fin N,
          g (Function.update (gridPt N n) j (gridPt N n j + 2 * Real.pi / (N : ℝ))) *
            Complex.exp
              (-2 * Real.pi * Complex.I *
                (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) / (N : ℝ))) =
        Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) *
          ∑ n : Fin d → Fin N,
            g (gridPt N n) *
              Complex.exp
                (-2 * Real.pi * Complex.I *
                  (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) / (N : ℝ)) := by
      have h1 :
          (∑ n : Fin d → Fin N,
            g (Function.update (gridPt N n) j (gridPt N n j + 2 * Real.pi / (N : ℝ))) *
              Complex.exp
                (-2 * Real.pi * Complex.I *
                  (∑ i : Fin d, ((k i : ℕ) : ℝ) * ((n i : ℕ) : ℝ)) / (N : ℝ))) =
          Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) *
            ∑ n : Fin d → Fin N,
              g (gridPt N (shiftCoord hN j n)) *
                Complex.exp
                  (-2 * Real.pi * Complex.I *
                    (∑ i : Fin d, ((k i : ℕ) : ℝ) *
                      ((shiftCoord hN j n i : ℕ) : ℝ)) / (N : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hshiftVal n, hexpShift n]; ring
      rw [h1]
      congr 1
      refine Finset.sum_nbij' (shiftCoord hN j) (unshiftCoord hN j)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun n _ ↦ unshiftCoord_shiftCoord hN j n)
        (fun n _ ↦ shiftCoord_unshiftCoord hN j n) (fun _ _ ↦ rfl)
    rw [hshiftSum]; ring
  rw [hdftEq, norm_mul]
  congr 1
  have h1 : (-2 * (Real.pi : ℂ) * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
      -(2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
      (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
  rw [h1, h2, norm_exp_neg_mul_I_sub_one]

private theorem norm_dftGrid_foldr_coordFwdDiff (d N M : ℕ) (hN : 1 ≤ N) (L : List (Fin d))
    {g : (Fin d → ℝ) → ℂ} (hg : ∀ i x, g (Function.update x i (x i + 2 * Real.pi)) = g x)
    (k : Fin d → Fin N) :
    ‖dftGrid d N (fun n ↦
        L.foldr (fun j φ ↦ (coordFwdDiff d j (2 * Real.pi / (N : ℝ)))^[M] φ) g (gridPt N n)) k‖ =
      (L.map fun j ↦
        ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M).prod *
        ‖dftGrid d N (fun n ↦ g (gridPt N n)) k‖ := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have hperL : ∀ i x,
        (L.foldr (fun r φ ↦ (coordFwdDiff d r (2 * Real.pi / (N : ℝ)))^[M] φ) g)
          (Function.update x i (x i + 2 * Real.pi)) =
        (L.foldr (fun r φ ↦ (coordFwdDiff d r (2 * Real.pi / (N : ℝ)))^[M] φ) g) x := by
      clear ih
      induction L with
      | nil => exact hg
      | cons r L' ihL => simp only [List.foldr_cons]; exact periodic_iterate_coordFwdDiff ihL
    have hiter : ∀ (t : ℕ) (ψ : (Fin d → ℝ) → ℂ),
        (∀ i x, ψ (Function.update x i (x i + 2 * Real.pi)) = ψ x) →
        ‖dftGrid d N (fun n ↦
            (coordFwdDiff d j (2 * Real.pi / (N : ℝ)))^[t] ψ (gridPt N n)) k‖ =
          ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ t *
            ‖dftGrid d N (fun n ↦ ψ (gridPt N n)) k‖ := by
      intro t
      induction t with
      | zero => intro ψ _; simp
      | succ t iht =>
        intro ψ hψ
        rw [Function.iterate_succ_apply',
          norm_dftGrid_coordFwdDiff hN j (periodic_iterate_coordFwdDiff hψ) k,
          iht ψ hψ, pow_succ']
        ring
    rw [hiter M _ hperL, ih]
    ring

end Fourier

public section

namespace Fourier

section SmoothnessBounds

/-- Forward spectral decay estimate for the multivariate uniform-grid DFT of a `2π`-periodic
`C^{M d}` function with bounded mixed coordinate partial derivatives. -/
theorem norm_dftGrid_le_of_iteratedPartial {d N M : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℂ}
    (hper : ∀ j x, f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (hcd : ContDiff ℝ (M * d) f)
    {B : ℝ} (hBound : ∀ x, ‖iteratedCoordPartial d M f x‖ ≤ B)
    (k : Fin d → Fin N) (hk : ∀ j, (k j : ℕ) ≠ 0) :
    ‖dftGrid d N (fun n ↦ f (fun j ↦ 2 * Real.pi * ((n j : ℕ) : ℝ) / (N : ℝ))) k‖ ≤
      (N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * B *
        ∏ j : Fin d,
          (‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M)⁻¹ := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hBound 0)
  have hdiffBound : ∀ x, ‖iteratedCoordFwdDiff d M (2 * Real.pi / (N : ℝ)) f x‖ ≤
      (2 * Real.pi / (N : ℝ)) ^ (M * d) * B := by
    intro x
    have hcd' : ContDiff ℝ (M * (List.finRange d).length : ℕ) f := by
      simpa [List.length_finRange] using hcd
    have h1 := norm_foldr_coordFwdDiff_le d M (List.finRange d)
      (h := 2 * Real.pi / (N : ℝ)) hcd' hB hBound x
    have hhpos : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity [Real.pi_pos]
    rwa [List.length_finRange, abs_of_nonneg hhpos] at h1
  have htriv :
      ‖dftGrid d N (fun n ↦ iteratedCoordFwdDiff d M (2 * Real.pi / (N : ℝ)) f (gridPt N n)) k‖ ≤
        (N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * B := by
    rw [dftGrid_apply]
    calc
      ‖∑ n : Fin d → Fin N,
          iteratedCoordFwdDiff d M (2 * Real.pi / (N : ℝ)) f (gridPt N n) *
            Complex.exp
              (-2 * Real.pi * Complex.I *
                (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ))‖
        ≤ ∑ n : Fin d → Fin N,
            ‖iteratedCoordFwdDiff d M (2 * Real.pi / (N : ℝ)) f (gridPt N n) *
              Complex.exp
                (-2 * Real.pi * Complex.I *
                  (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin d → Fin N, (2 * Real.pi / (N : ℝ)) ^ (M * d) * B := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul]
          have hexp1 :
              ‖Complex.exp
                (-2 * Real.pi * Complex.I *
                  (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ))‖ = 1 := by
            have harg :
                (-2 * (Real.pi : ℂ) * Complex.I *
                  (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) =
                (((-2 * Real.pi *
                  (∑ j : Fin d, ((k j : ℕ) : ℝ) * ((n j : ℕ) : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
                  Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, mul_one]
          exact hdiffBound (gridPt N n)
      _ = (N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * B := by
          simp [Fintype.card_pi, mul_assoc]
  have hprodId := norm_dftGrid_foldr_coordFwdDiff d N M hN (List.finRange d) hper k
  rw [prod_map_finRange] at hprodId
  change ‖dftGrid d N (fun n ↦ iteratedCoordFwdDiff d M (2 * Real.pi / (N : ℝ)) f (gridPt N n)) k‖ =
      (∏ j : Fin d, ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M) *
        ‖dftGrid d N (fun n ↦ f (gridPt N n)) k‖ at hprodId
  rw [hprodId] at htriv
  have hfacPos : ∀ j : Fin d,
      0 < ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ := by
    intro j
    have h1 : (-2 * (Real.pi : ℂ) * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
        -(2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
        (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
    rw [h1, norm_exp_neg_mul_I_sub_one, ← h2]
    exact norm_exp_two_pi_div_sub_one_pos (Nat.pos_of_ne_zero (hk j)) (k j).isLt
  have hprodPos :
      0 < ∏ j : Fin d,
        ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M :=
    Finset.prod_pos fun j _ ↦ pow_pos (hfacPos j) M
  let P : ℝ :=
    ∏ j : Fin d, ‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M
  have hPpos : 0 < P := hprodPos
  calc
    ‖dftGrid d N (fun n ↦ f (fun j ↦ 2 * Real.pi * ((n j : ℕ) : ℝ) / (N : ℝ))) k‖
      = P⁻¹ * (P * ‖dftGrid d N (fun n ↦ f (gridPt N n)) k‖) := by
          rw [inv_mul_cancel_left₀ hPpos.ne']; rfl
    _ ≤ P⁻¹ * ((N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * B) :=
        mul_le_mul_of_nonneg_left htriv (inv_nonneg.mpr hPpos.le)
    _ = (N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * B *
          ∏ j : Fin d,
            (‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M)⁻¹ := by
        dsimp only [P]
        rw [Finset.prod_inv_distrib]
        ring

private noncomputable def fourierMode (d : ℕ) (k : Fin d → ℕ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℝ) * x j)

private theorem coordFwdDiff_fourierMode (d : ℕ) (j : Fin d) (h : ℝ) (k : Fin d → ℕ)
    (x : Fin d → ℝ) :
    coordFwdDiff d j h (fourierMode d k) x =
      (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) * fourierMode d k x := by
  simp only [coordFwdDiff_apply, fourierMode]
  have hsum :
      (∑ i : Fin d, (k i : ℝ) * Function.update x j (x j + h) i) =
        (∑ i : Fin d, (k i : ℝ) * x i) + (k j : ℝ) * h := by
    have hdiff :
        (∑ i : Fin d, (k i : ℝ) * Function.update x j (x j + h) i) -
          (∑ i : Fin d, (k i : ℝ) * x i) = (k j : ℝ) * h := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp only [Function.update_self]; ring
      · intro i _ hij; simp [hij]
      · intro hj0; exact False.elim (hj0 (Finset.mem_univ j))
    linarith
  have hcast :
      (Complex.I * ((∑ i : Fin d, (k i : ℝ) * Function.update x j (x j + h) i : ℝ) : ℂ)) =
        (Complex.I * ((∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ)) +
          Complex.I * ((k j : ℝ) : ℂ) * (h : ℂ) := by
    rw [hsum]
    push_cast
    ring
  rw [hcast, Complex.exp_add]
  ring

private theorem foldr_coordFwdDiff_fourierMode (d m : ℕ) (h : ℝ) (L : List (Fin d))
    (k : Fin d → ℕ) (x : Fin d → ℝ) :
    L.foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) (fourierMode d k) x =
      (L.map fun j ↦ (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ m).prod *
        fourierMode d k x := by
  have hlin : ∀ (j : Fin d) (a : ℂ) (t : ℕ) (g : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ),
      ((coordFwdDiff d j h)^[t] (fun z ↦ a * g z)) y = a * ((coordFwdDiff d j h)^[t] g) y := by
    intro j a t
    induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro g y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        coordFwdDiff_apply, coordFwdDiff_apply, iht g, iht g]; ring
  have hiter1 : ∀ (j : Fin d) (t : ℕ) (y : Fin d → ℝ),
      ((coordFwdDiff d j h)^[t] (fourierMode d k)) y =
        (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t * fourierMode d k y := by
    intro j t
    induction t with
    | zero => intro y; simp
    | succ t iht =>
      intro y
      rw [Function.iterate_succ_apply']
      have hfun : (coordFwdDiff d j h)^[t] (fourierMode d k) = fun z ↦
          (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t * fourierMode d k z := funext iht
      rw [hfun, coordFwdDiff_apply]
      have hdiff := coordFwdDiff_fourierMode d j h k y
      rw [coordFwdDiff_apply] at hdiff
      calc
        ((Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t *
            fourierMode d k (Function.update y j (y j + h)) -
          (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t * fourierMode d k y)
          = (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t *
              (fourierMode d k (Function.update y j (y j + h)) - fourierMode d k y) := by ring
        _ = (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ t *
              ((Complex.exp (Complex.I * (k j : ℝ) * h) - 1) * fourierMode d k y) := by rw [hdiff]
        _ = (Complex.exp (Complex.I * (k j : ℝ) * h) - 1) ^ (t + 1) * fourierMode d k y := by
              rw [pow_succ']; ring
  induction L generalizing x with
  | nil => simp
  | cons j L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have hfun : L.foldr (fun i g ↦ (coordFwdDiff d i h)^[m] g) (fourierMode d k) =
        fun y ↦ (L.map fun i ↦ (Complex.exp (Complex.I * (k i : ℝ) * h) - 1) ^ m).prod *
          fourierMode d k y := funext ih
    rw [hfun, hlin, hiter1]; ring

private theorem iteratedCoordFwdDiff_dftGridInv (d N m : ℕ) (h : ℝ) (c : (Fin d → Fin N) → ℂ)
    (x : Fin d → ℝ) :
    iteratedCoordFwdDiff d m h (dftGridInv d N c) x =
      ((N : ℂ) ^ d)⁻¹ *
        ∑ k : Fin d → Fin N,
          c k *
            (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ m) *
            fourierMode d (fun j ↦ (k j : ℕ)) x := by
  have hlin1 : ∀ (j : Fin d) (t : ℕ) (φ₁ φ₂ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ),
      ((coordFwdDiff d j h)^[t] (fun z ↦ φ₁ z + φ₂ z)) y =
        ((coordFwdDiff d j h)^[t] φ₁) y + ((coordFwdDiff d j h)^[t] φ₂) y := by
    intro j t
    induction t with
    | zero => intro _ _ _; rfl
    | succ t iht =>
      intro φ₁ φ₂ y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        coordFwdDiff_apply, coordFwdDiff_apply, coordFwdDiff_apply, iht φ₁ φ₂, iht φ₁ φ₂]; ring
  have hsmul1 : ∀ (j : Fin d) (t : ℕ) (a : ℂ) (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ),
      ((coordFwdDiff d j h)^[t] (fun z ↦ a * φ z)) y = a * ((coordFwdDiff d j h)^[t] φ) y := by
    intro j t a
    induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro φ y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        coordFwdDiff_apply, coordFwdDiff_apply, iht φ, iht φ]; ring
  have hlin : ∀ (L : List (Fin d)) (g₁ g₂ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ),
      L.foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) (fun z ↦ g₁ z + g₂ z) y =
        L.foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) g₁ y +
        L.foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) g₂ y := by
    intro L
    induction L with
    | nil => intro _ _ _; rfl
    | cons j L ihL =>
      intro g₁ g₂ y; simp only [List.foldr_cons]
      rw [show L.foldr (fun i g ↦ (coordFwdDiff d i h)^[m] g) (fun z ↦ g₁ z + g₂ z) =
        fun z ↦ L.foldr (fun i g ↦ (coordFwdDiff d i h)^[m] g) g₁ z +
          L.foldr (fun i g ↦ (coordFwdDiff d i h)^[m] g) g₂ z from funext (ihL g₁ g₂), hlin1]
  have hsmul : ∀ (L : List (Fin d)) (a : ℂ) (g : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ),
      L.foldr (fun j φ ↦ (coordFwdDiff d j h)^[m] φ) (fun z ↦ a * g z) y =
        a * L.foldr (fun j φ ↦ (coordFwdDiff d j h)^[m] φ) g y := by
    intro L a
    induction L with
    | nil => intro _ _; rfl
    | cons j L ihL =>
      intro g y; simp only [List.foldr_cons]
      rw [show L.foldr (fun i φ ↦ (coordFwdDiff d i h)^[m] φ) (fun z ↦ a * g z) =
        fun z ↦ a * L.foldr (fun i φ ↦ (coordFwdDiff d i h)^[m] φ) g z from funext (ihL g),
        hsmul1]
  have hsum : ∀ (S : Finset (Fin d → Fin N)) (F : (Fin d → Fin N) → (Fin d → ℝ) → ℂ)
      (y : Fin d → ℝ),
      (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g)
          (fun z ↦ ∑ k ∈ S, F k z) y =
        ∑ k ∈ S, (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g) (F k) y := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro F y; simp only [Finset.sum_empty]
      simpa using hsmul (List.finRange d) 0 (fun _ ↦ (0 : ℂ)) y
    | @insert k S hk ihS =>
      intro F y
      rw [show (fun z ↦ ∑ r ∈ insert k S, F r z) = fun z ↦ F k z + ∑ r ∈ S, F r z from
        funext fun _ ↦ Finset.sum_insert hk, hlin, ihS, Finset.sum_insert hk]
  rw [iteratedCoordFwdDiff_apply]
  change (List.finRange d).foldr (fun j g ↦ (coordFwdDiff d j h)^[m] g)
      (fun z ↦ ((N : ℂ) ^ d)⁻¹ *
        ∑ k : Fin d → Fin N, c k * fourierMode d (fun j ↦ (k j : ℕ)) z) x = _
  rw [hsmul, hsum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmul, foldr_coordFwdDiff_fourierMode, prod_map_finRange]
  ring

/-- Inverse smoothness bound for the multivariate uniform-grid DFT: if the Fourier coefficients
`c k` decay at rate `O(∏_j ‖exp(-2πik_j/N) - 1‖^{-M})` with `M ≥ 3`, then the order-`(M - 2)`
iterated coordinate divided difference of `dftGridInv d N c` is uniformly bounded by
`(π^2 / 3)^d (1 - N^{-2})^d C`. -/
theorem norm_iteratedDividedDiff_dftGridInv_le {d N M : ℕ} (hN : 1 ≤ N) (hM : 3 ≤ M)
    {C : ℝ} {c : (Fin d → Fin N) → ℂ}
    (hc : ∀ k : Fin d → Fin N, (∀ j, (k j : ℕ) ≠ 0) →
      ‖c k‖ ≤ (N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ (M * d) * C *
        ∏ j : Fin d,
          (‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M)⁻¹)
    (x : Fin d → ℝ) :
    ‖iteratedCoordDividedDiff d (M - 2) (2 * Real.pi / (N : ℝ)) (dftGridInv d N c) x‖ ≤
      (Real.pi ^ 2 / 3) ^ d * (1 - 1 / (N : ℝ) ^ 2) ^ d * C := by
  classical
  let h : ℝ := 2 * Real.pi / (N : ℝ)
  have hhpos : 0 < h := by
    dsimp only [h]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity [Real.pi_pos]
  rw [iteratedCoordDividedDiff_apply, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hhpos, iteratedCoordFwdDiff_dftGridInv, norm_mul, norm_inv,
    norm_pow, Complex.norm_natCast]
  let S : Finset (Fin d → Fin N) := Finset.univ.filter (fun k ↦ ∀ j, (k j : ℕ) ≠ 0)
  have hM2 : M - 2 ≠ 0 := by omega
  have hsumFilter :
      (∑ k : Fin d → Fin N,
        c k *
          (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
          fourierMode d (fun j ↦ (k j : ℕ)) x) =
      ∑ k ∈ S,
        c k *
          (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
          fourierMode d (fun j ↦ (k j : ℕ)) x := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS ↦ ?_).symm
    rw [Finset.mem_filter, not_and_or] at hkS
    rcases hkS with h1 | hnot
    · exact absurd (Finset.mem_univ k) h1
    · push Not at hnot
      rcases hnot with ⟨j₀, hj₀⟩
      have hprod0 :
          (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, zero_pow hM2])
      rw [hprod0, mul_zero, zero_mul]
  rw [hsumFilter]
  have hnormEq : ∀ (a : Fin N),
      ‖Complex.exp (Complex.I * ((a : ℕ) : ℝ) * h) - 1‖ =
        ‖Complex.exp (2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ := by
    intro a
    congr 2
    dsimp only [h]; push_cast; ring_nf
  have hnormNeg : ∀ (a : Fin N),
      ‖Complex.exp (-2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ =
        ‖Complex.exp (2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ := by
    intro a
    have h1 : (-2 * (Real.pi : ℂ) * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
        -(2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) =
        (2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I := by push_cast; ring
    rw [h1, h2, norm_exp_neg_mul_I_sub_one]
  have htermBound : ∀ k ∈ S,
      ‖c k *
          (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
          fourierMode d (fun j ↦ (k j : ℕ)) x‖ ≤
        (N : ℝ) ^ d * h ^ (M * d) * C *
          ∏ j : Fin d,
            (‖Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ := by
    intro k hkS
    rw [Finset.mem_filter] at hkS
    rw [norm_mul, norm_mul, norm_prod]
    have hmode : ‖fourierMode d (fun j ↦ (k j : ℕ)) x‖ = 1 := by
      dsimp only [fourierMode]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hmode, mul_one]
    have hprodNonneg : 0 ≤ ∏ j : Fin d,
        ‖Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1‖ ^ (M - 2) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _
    calc
      ‖c k‖ * ∏ j : Fin d, ‖(Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)‖
        = ‖c k‖ * ∏ j : Fin d, ‖Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1‖ ^ (M - 2) := by
          simp_rw [norm_pow]
      _ ≤ ((N : ℝ) ^ d * h ^ (M * d) * C *
            ∏ j : Fin d,
              (‖Complex.exp (-2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ M)⁻¹) *
          ∏ j : Fin d, ‖Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1‖ ^ (M - 2) :=
          mul_le_mul_of_nonneg_right (hc k hkS.2) hprodNonneg
      _ = (N : ℝ) ^ d * h ^ (M * d) * C *
            ∏ j : Fin d,
              (‖Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hnormNeg (k j), hnormEq (k j)]
          set r := ‖Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖
          have hr0 : r ≠ 0 :=
            (norm_exp_two_pi_div_sub_one_pos (Nat.pos_of_ne_zero (hkS.2 j)) (k j).isLt).ne'
          have hMsplit : r ^ M = r ^ (M - 2) * r ^ 2 := by
            rw [← pow_add]; congr 1; omega
          rw [hMsplit, mul_inv, mul_assoc, mul_left_comm (r ^ (M - 2))⁻¹ (r ^ 2)⁻¹ _,
            inv_mul_cancel₀ (pow_ne_zero _ hr0), mul_one]
  have hsumBound :
      ‖∑ k ∈ S,
          c k *
            (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
            fourierMode d (fun j ↦ (k j : ℕ)) x‖ ≤
        (N : ℝ) ^ d * h ^ (M * d) * C * (((N : ℝ) ^ 2 - 1) / 12) ^ d := by
    calc
      ‖∑ k ∈ S,
          c k *
            (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
            fourierMode d (fun j ↦ (k j : ℕ)) x‖
        ≤ ∑ k ∈ S,
            ‖c k *
              (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
              fourierMode d (fun j ↦ (k j : ℕ)) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ S, (N : ℝ) ^ d * h ^ (M * d) * C *
            ∏ j : Fin d,
              (‖Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ :=
          Finset.sum_le_sum htermBound
      _ = (N : ℝ) ^ d * h ^ (M * d) * C *
            ∑ k ∈ S, ∏ j : Fin d,
              (‖Complex.exp (2 * Real.pi * ((k j : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ = (N : ℝ) ^ d * h ^ (M * d) * C * (((N : ℝ) ^ 2 - 1) / 12) ^ d := by
          congr 1
          let A : Finset (Fin N) := Finset.univ.filter (fun a ↦ (a : ℕ) ≠ 0)
          let g : Fin N → ℝ := fun a ↦
            (‖Complex.exp (2 * Real.pi * ((a : ℕ) : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹
          have hSpi : S = Fintype.piFinset (fun _ : Fin d ↦ A) := by
            ext k; simp [S, A, Fintype.mem_piFinset]
          have hProdSum :
              (∏ _j : Fin d, ∑ a ∈ A, g a) =
                ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ A), ∏ j, g (k j) :=
            Finset.prod_univ_sum (fun _ : Fin d ↦ A) (fun _ a ↦ g a)
          change (∑ k ∈ S, ∏ j : Fin d, g (k j)) = (((N : ℝ) ^ 2 - 1) / 12) ^ d
          rw [hSpi, ← hProdSum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          have hSumEq : (∑ a ∈ A, g a) =
              ∑ r ∈ Finset.Icc 1 (N - 1),
                (‖Complex.exp (2 * Real.pi * (r : ℝ) / (N : ℝ) * Complex.I) - 1‖ ^ 2)⁻¹ := by
            refine Finset.sum_nbij' (fun a ↦ (a : ℕ))
              (fun r ↦ ⟨min r (N - 1),
                Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩)
              (fun a ha ↦ ?_) (fun r hr ↦ ?_)
              (fun a _ ↦ Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt a.isLt)))
              (fun r hr ↦ Nat.min_eq_left (Finset.mem_Icc.mp hr).2)
              (fun _ _ ↦ rfl)
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              rw [Finset.mem_Icc]
              exact ⟨Nat.pos_of_ne_zero ha, Nat.le_sub_one_of_lt a.isLt⟩
            · rw [Finset.mem_Icc] at hr
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Nat.min_eq_left hr.2]
              omega
          rw [hSumEq]
          exact Complex.sum_norm_exp_sub_one_inv_sq N hN
  have hpreNonneg : 0 ≤ (h ^ ((M - 2) * d))⁻¹ * ((N : ℝ) ^ d)⁻¹ := by positivity
  calc
    (h ^ ((M - 2) * d))⁻¹ *
        (((N : ℝ) ^ d)⁻¹ *
          ‖∑ k ∈ S,
              c k *
                (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
                fourierMode d (fun j ↦ (k j : ℕ)) x‖)
      = ((h ^ ((M - 2) * d))⁻¹ * ((N : ℝ) ^ d)⁻¹) *
          ‖∑ k ∈ S,
              c k *
                (∏ j : Fin d, (Complex.exp (Complex.I * ((k j : ℕ) : ℝ) * h) - 1) ^ (M - 2)) *
                fourierMode d (fun j ↦ (k j : ℕ)) x‖ := by ring
    _ ≤ ((h ^ ((M - 2) * d))⁻¹ * ((N : ℝ) ^ d)⁻¹) *
          ((N : ℝ) ^ d * h ^ (M * d) * C * (((N : ℝ) ^ 2 - 1) / 12) ^ d) :=
        mul_le_mul_of_nonneg_left hsumBound hpreNonneg
    _ = (Real.pi ^ 2 / 3) ^ d * (1 - 1 / (N : ℝ) ^ 2) ^ d * C := by
        have hMexp : M * d = (M - 2) * d + 2 * d := by rw [← Nat.add_mul]; congr 1; omega
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hhne : h ^ ((M - 2) * d) ≠ 0 := pow_ne_zero _ hhpos.ne'
        have hNdne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ hNne
        rw [hMexp, pow_add, show h ^ (2 * d) = (h ^ 2) ^ d by rw [pow_mul]]
        have hcancel : ((h ^ ((M - 2) * d))⁻¹ * ((N : ℝ) ^ d)⁻¹) *
            ((N : ℝ) ^ d * (h ^ ((M - 2) * d) * (h ^ 2) ^ d) * C * (((N : ℝ) ^ 2 - 1) / 12) ^ d) =
            (h ^ 2 * (((N : ℝ) ^ 2 - 1) / 12)) ^ d * C := by
          rw [mul_pow]; field_simp [hhne, hNdne]
        rw [hcancel, ← mul_pow]
        congr 2
        dsimp only [h]; field_simp [hNne]; ring

end SmoothnessBounds

/-! ### 5. Sharpness Witness -/

section Witnesses

/-- Sharpness witness for `Fourier.norm_iteratedDividedDiff_dftGridInv_le` at `d = 1`, `N = 2`,
`M = 3`, and `x = 0` with `c 0 = 0` and `c 1 = 2 π^3 2^{-3} C` (`C ≥ 0`). -/
theorem norm_iteratedDividedDiff_dftGridInv_eq_sharp_one {C : ℝ} (hC : 0 ≤ C) :
    let c : (Fin 1 → Fin 2) → ℂ := fun k ↦
      if (k 0 : ℕ) = 0 then 0
      else ((2 * Real.pi ^ 3 * (2 : ℝ)⁻¹ ^ 3 * C : ℝ) : ℂ)
    ‖iteratedCoordDividedDiff 1 (3 - 2) (2 * Real.pi / (2 : ℝ)) (dftGridInv 1 2 c) 0‖ =
      (Real.pi ^ 2 / 3) ^ 1 * (1 - 1 / (2 : ℝ) ^ 2) ^ 1 * C := by
  intro c
  have hdiff : iteratedCoordFwdDiff 1 1 (2 * Real.pi / (2 : ℝ)) (dftGridInv 1 2 c) 0 =
      -((2 * Real.pi ^ 3 * (2 : ℝ)⁻¹ ^ 3 * C : ℝ) : ℂ) := by
    simp only [iteratedCoordFwdDiff_apply, List.finRange_succ, List.finRange_zero,
      List.map_nil, List.foldr_cons, List.foldr_nil, Function.iterate_one, coordFwdDiff_apply,
      dftGridInv_apply]
    have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hklt := (k 0).isLt
      by_cases h0 : (k 0 : ℕ) = 0
      · left
        have h0' : k 0 = 0 := Fin.ext h0
        ext i; rw [Fin.eq_zero i, h0']
      · have h1 : (k 0 : ℕ) = 1 := by omega
        have h1' : k 0 = 1 := Fin.ext h1
        right; ext i; rw [Fin.eq_zero i, h1']
    have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) := fun h ↦
      absurd (congr_fun h 0) (by decide)
    rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne]
    have hc0 : c (fun _ ↦ 0) = 0 := by simp [c]
    have hc1 : c (fun _ ↦ 1) = ((2 * Real.pi ^ 3 * (2 : ℝ)⁻¹ ^ 3 * C : ℝ) : ℂ) := by simp [c]
    rw [hc0, hc1]
    simp only [zero_mul, zero_add, Fin.val_one, Nat.cast_one, one_mul, Pi.zero_apply,
      Function.update_self, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      mul_zero]
    have harg : Complex.I * (((2 * Real.pi / 2 : ℝ) : ℂ)) =
        ((Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hexp0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [harg, Complex.exp_pi_mul_I, hexp0]
    push_cast; ring
  rw [iteratedCoordDividedDiff_apply]
  change ‖(((2 * Real.pi / (2 : ℝ) : ℝ) : ℂ) ^ (1 * 1))⁻¹ *
      iteratedCoordFwdDiff 1 1 (2 * Real.pi / (2 : ℝ)) (dftGridInv 1 2 c) 0‖ = _
  rw [hdiff]
  have hscalar :
      (((2 * Real.pi / (2 : ℝ) : ℝ) : ℂ) ^ (1 * 1))⁻¹ *
        (-((2 * Real.pi ^ 3 * (2 : ℝ)⁻¹ ^ 3 * C : ℝ) : ℂ)) =
      ((-(Real.pi ^ 2 / 4 * C) : ℝ) : ℂ) := by
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  rw [hscalar, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  ring

end Witnesses

end Fourier

end
