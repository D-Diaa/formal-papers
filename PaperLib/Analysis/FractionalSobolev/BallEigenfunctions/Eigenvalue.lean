module

public import PaperLib.Analysis.FractionalSobolev.BallEigenfunctions.Fourier
public import PaperLib.Analysis.FractionalSobolev.BallEigenfunctions.Orthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiIdentities
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spectral Eigenvalue Theorems for Fractional-Laplacian Ball and Interval Eigenfunctions

Establishes the spectral fractional-Laplacian pairing identities for both the $n$-dimensional
radial unit-ball eigenfunctions `TauCeti.RealFracSobolev.fracBallEigenfun` ($n \ge 1$) of
Dyda–Kuznetsov–Kwaśnicki and the one-dimensional interval eigenfunctions
`TauCeti.RealFracSobolev.oneDJacobiEigenfun` of Mao–Chen–Shen under the unitary Fourier
multiplier $(2\pi \|\xi\|)^s$.

## Main declarations

* `Polynomial.jacobiPoly_mul_X_comp_two_mul_X_sq_sub_one_ode`,
  `Polynomial.jacobiPoly_two_mul_add_one_eq_X_mul_comp`,
  `Polynomial.eval_jacobiPoly_two_mul_add_one_div_eval_one`: odd-degree quadratic transformation
  relating `jacobiPoly K α α (2 * m + 1)` to `X * (jacobiPoly K α (1 / 2) m).comp (2 * X ^ 2 - 1)`.
* `Real.gamma_two_mul_add_two_div_factorial`: odd-index Legendre duplication identity for
  `Γ(2 * m + s + 2) / (2 * m + 1)!`.
* `TauCeti.RealFracSobolev.integrable_rpow_norm_mul_fourier_fracBallEigenfun`,
  `TauCeti.RealFracSobolev.fourier_pairing_fracBallEigenfun_eq`,
  `TauCeti.RealFracSobolev.fourier_pairing_fracBallEigenfun_eq_zero`,
  `TauCeti.RealFracSobolev.fourier_pairing_fracBallEigenfun_sq`: $n$-dimensional spectral
  orthogonality and eigenvalue pairing for `fracBallEigenfun n m s`.
* `TauCeti.RealFracSobolev.oneDJacobiEigenfun_two_mul_eq`,
  `TauCeti.RealFracSobolev.oneDJacobiEigenfun_two_mul_add_one_eq`,
  `TauCeti.RealFracSobolev.fourier_oneDJacobiEigenfun`,
  `TauCeti.RealFracSobolev.integrable_rpow_abs_mul_fourier_oneDJacobiEigenfun`,
  `TauCeti.RealFracSobolev.fourier_pairing_oneDJacobiEigenfun_eq`,
  `TauCeti.RealFracSobolev.fourier_pairing_oneDJacobiEigenfun_eq_zero`,
  `TauCeti.RealFracSobolev.fourier_pairing_oneDJacobiEigenfun_sq`: parity reduction, exact 1D
  Fourier transform, and spectral eigenvalue pairing for `oneDJacobiEigenfun k s`.
-/

public section

noncomputable section

open scoped Nat

/-! ### 1. Odd-Degree Quadratic Transformation and Legendre Duplication -/

namespace Polynomial

section OddQuadraticTransformation

/-- **Odd quadratic transformation ODE**: over any characteristic-zero field `K`,
`Q(X) = X * P_m^{(α, 1/2)}(2 X^2 - 1)` solves the `(α, α)` Jacobi ODE of degree `2 * m + 1`. -/
theorem jacobiPoly_mul_X_comp_two_mul_X_sq_sub_one_ode (K : Type*) [Field K] [CharZero K]
    (α : K) (m : ℕ) :
    let Q : K[X] := X * (jacobiPoly K α (1 / 2 : K) m).comp (2 * X ^ 2 - 1)
    (1 - X ^ 2) * Q.derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * Q.derivative +
      C (((2 * m + 1 : ℕ) : K) * (((2 * m + 1 : ℕ) : K) + α + α + 1)) * Q = 0 := by
  intro Q
  set Y : K[X] := 2 * X ^ 2 - 1
  set P : K[X] := jacobiPoly K α (1 / 2 : K) m
  have hY' : Y.derivative = C 4 * X := by
    dsimp only [Y]
    rw [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X_pow,
      derivative_one, sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    simp only [Nat.cast_ofNat, C_ofNat]
    ring
  have hQ' : Q.derivative = P.comp Y + C 4 * X ^ 2 * P.derivative.comp Y := by
    rw [show Q = X * P.comp Y from rfl, derivative_mul, derivative_X, one_mul,
      derivative_comp, hY']
    ring
  have hQ'' : Q.derivative.derivative =
      C 12 * X * P.derivative.comp Y + C 16 * X ^ 3 * P.derivative.derivative.comp Y := by
    rw [hQ', derivative_add, derivative_comp, hY', derivative_mul, derivative_C_mul,
      derivative_X_pow, derivative_comp, hY']
    simp only [Nat.cast_ofNat, C_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    have h12 : (4 : K[X]) + 4 * 2 = 12 := by norm_num
    have h16 : (4 : K[X]) * 4 = 16 := by norm_num
    linear_combination X * P.derivative.comp Y * h12 +
      X ^ 3 * P.derivative.derivative.comp Y * h16
  have hode := congrArg (fun q : K[X] ↦ q.comp Y) (jacobiPoly_ode K α (1 / 2 : K) m)
  simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp, pow_comp, zero_comp] at hode
  have h1Y2 : (1 - Y ^ 2 : K[X]) = C 4 * X ^ 2 * (1 - X ^ 2) := by
    dsimp only [Y]; simp only [C_ofNat]; ring
  have hlin_c : C ((1 / 2 : K) - α) - C (α + (1 / 2 : K) + 2) * Y =
      C 3 - C (2 * α + 5) * X ^ 2 := by
    dsimp only [Y]
    have ha : (1 / 2 : K) - α + (α + (1 / 2 : K) + 2) = 3 := by ring
    have hb : (α + (1 / 2 : K) + 2) * 2 = 2 * α + 5 := by ring
    have hc1 : C ((1 / 2 : K) - α) + C (α + (1 / 2 : K) + 2) = C (3 : K) := by
      rw [← map_add, ha]
    have hc2 : C (α + (1 / 2 : K) + 2) * (2 : K[X]) = C (2 * α + 5) := by
      rw [← C_ofNat, ← map_mul, hb]
    calc C ((1 / 2 : K) - α) - C (α + (1 / 2 : K) + 2) * (2 * X ^ 2 - 1)
        = (C ((1 / 2 : K) - α) + C (α + (1 / 2 : K) + 2)) -
            (C (α + (1 / 2 : K) + 2) * 2) * X ^ 2 := by ring
      _ = C 3 - C (2 * α + 5) * X ^ 2 := by rw [hc1, hc2]
  have h1 : (1 - X ^ 2) * Q.derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * Q.derivative +
      C (((2 * m + 1 : ℕ) : K) * (((2 * m + 1 : ℕ) : K) + α + α + 1)) * Q =
      (C 4 * X) * ((1 - Y ^ 2) * P.derivative.derivative.comp Y +
        (C ((1 / 2 : K) - α) - C (α + (1 / 2 : K) + 2) * Y) * P.derivative.comp Y +
        C ((m : K) * ((m : K) + α + (1 / 2 : K) + 1)) * P.comp Y) := by
    rw [hQ'', hQ', h1Y2, hlin_c]
    have hc1 : C (4 : K) * C ((m : K) * ((m : K) + α + (1 / 2 : K) + 1)) =
        C (((2 * m + 1 : ℕ) : K) * (((2 * m + 1 : ℕ) : K) + α + α + 1)) - C (α + α + 2) := by
      rw [← map_mul, ← map_sub]; congr 1; push_cast; ring
    have hc2 : C (4 : K) * C (2 * α + 5) = C (4 * (α + α + 2) + 12) := by
      rw [← map_mul]; congr 1; ring
    have hc3 : C (4 * (α + α + 2) + 12) = C 4 * C (α + α + 2) + C 12 := by
      rw [map_add, map_mul]
    have h412 : C (4 : K) * C (3 : K) = C 12 := by rw [← map_mul]; norm_num
    have h416 : C (4 : K) * C (4 : K) = C 16 := by rw [← map_mul]; norm_num
    simp only [sub_self, map_zero, zero_sub, show Q = X * P.comp Y from rfl]
    linear_combination
      -(1 - X ^ 2) * X ^ 3 * P.derivative.derivative.comp Y * h416 -
      X * P.derivative.comp Y * h412 +
      X ^ 3 * P.derivative.comp Y * (hc2.trans hc3) -
      X * P.comp Y * hc1
  rw [h1, hode, mul_zero]

/-- **Odd quadratic transformation**, cleared polynomial form over any characteristic-zero field
`K` avoiding `∀ k < 2 * m + 1, (k : K) + (2 * m + 1) + 2 * α + 1 ≠ 0`:
`P_m^{(α, 1/2)}(1) * P_{2m+1}^{(α, α)}(X) =`
`P_{2m+1}^{(α, α)}(1) * X * P_m^{(α, 1/2)}(2 X^2 - 1)`. -/
theorem jacobiPoly_two_mul_add_one_eq_X_mul_comp (K : Type*) [Field K] [CharZero K]
    (α : K) (m : ℕ) (hreg : ∀ k < 2 * m + 1, (k : K) + (2 * m + 1) + 2 * α + 1 ≠ 0) :
    C ((jacobiPoly K α (1 / 2 : K) m).eval 1) * jacobiPoly K α α (2 * m + 1) =
      C ((jacobiPoly K α α (2 * m + 1)).eval 1) *
        (X * (jacobiPoly K α (1 / 2 : K) m).comp (2 * X ^ 2 - 1)) := by
  let Q : K[X] := X * (jacobiPoly K α (1 / 2 : K) m).comp (2 * X ^ 2 - 1)
  have hQdeg : Q.natDegree ≤ 2 * m + 1 := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X]
    have hcomp : ((jacobiPoly K α (1 / 2 : K) m).comp (2 * X ^ 2 - 1)).natDegree ≤ 2 * m := by
      refine (natDegree_comp_le).trans ?_
      have h1 : (jacobiPoly K α (1 / 2 : K) m).natDegree ≤ m :=
        natDegree_jacobiPoly_le K α (1 / 2 : K) m
      have h2 : (2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_one]
        have hmul : (2 * X ^ 2 : K[X]).natDegree ≤ 2 := by
          refine (natDegree_mul_le).trans ?_; simp
        exact max_le hmul (Nat.zero_le 2)
      calc (jacobiPoly K α (1 / 2 : K) m).natDegree * (2 * X ^ 2 - 1 : K[X]).natDegree
          ≤ m * 2 := Nat.mul_le_mul h1 h2
        _ = 2 * m := Nat.mul_comm m 2
    omega
  have hode := jacobiPoly_mul_X_comp_two_mul_X_sq_sub_one_ode K α m
  have hreg' : ∀ k < 2 * m + 1, (k : K) + ((2 * m + 1 : ℕ) : K) + α + α + 1 ≠ 0 := fun k hk ↦ by
    push_cast
    intro hz
    exact hreg k hk (by linear_combination hz)
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := K) α α (2 * m + 1) hreg' hQdeg hode
  set c : K := Q.coeff (2 * m + 1) / (jacobiPoly K α α (2 * m + 1)).coeff (2 * m + 1)
  have hev : (X * (jacobiPoly K α (1 / 2 : K) m).comp (2 * X ^ 2 - 1)).eval 1 =
      (C c * jacobiPoly K α α (2 * m + 1)).eval 1 :=
    congrArg (eval (1 : K)) huniq
  simp only [eval_mul, eval_X, one_mul, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_one,
    eval_C] at hev
  rw [show (2 : K) * 1 ^ 2 - 1 = 1 by norm_num] at hev
  calc C ((jacobiPoly K α (1 / 2 : K) m).eval 1) * jacobiPoly K α α (2 * m + 1)
      = C (c * (jacobiPoly K α α (2 * m + 1)).eval 1) * jacobiPoly K α α (2 * m + 1) := by
          rw [hev, mul_comm c]
    _ = C ((jacobiPoly K α α (2 * m + 1)).eval 1) * (C c * jacobiPoly K α α (2 * m + 1)) := by
          rw [map_mul]; ring
    _ = C ((jacobiPoly K α α (2 * m + 1)).eval 1) * Q := by rw [← huniq]

/-- Real normalized evaluation form of the odd quadratic transformation for `-1 < α`, `m : ℕ`,
and `t : ℝ`:
`P_{2m+1}^{(α, α)}(t) / P_{2m+1}^{(α, α)}(1) =`
`t * P_m^{(α, 1/2)}(2 t^2 - 1) / P_m^{(α, 1/2)}(1)`. -/
theorem eval_jacobiPoly_two_mul_add_one_div_eval_one {α : ℝ} (hα : -1 < α) (m : ℕ) (t : ℝ) :
    (jacobiPoly ℝ α α (2 * m + 1)).eval t / (jacobiPoly ℝ α α (2 * m + 1)).eval 1 =
      t * (jacobiPoly ℝ α (1 / 2) m).eval (2 * t ^ 2 - 1) /
        (jacobiPoly ℝ α (1 / 2) m).eval 1 := by
  have hreg : ∀ k < 2 * m + 1, (k : ℝ) + (2 * m + 1) + 2 * α + 1 ≠ 0 := by
    intro k _
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hpoly := jacobiPoly_two_mul_add_one_eq_X_mul_comp ℝ α m hreg
  have hev := congrArg (eval t) hpoly
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_X, eval_one] at hev
  have h1 : (jacobiPoly ℝ α α (2 * m + 1)).eval 1 ≠ 0 :=
    (eval_one_jacobiPoly_pos hα α (2 * m + 1)).ne'
  have h2 : (jacobiPoly ℝ α (1 / 2) m).eval 1 ≠ 0 :=
    (eval_one_jacobiPoly_pos hα (1 / 2 : ℝ) m).ne'
  rw [div_eq_div_iff h1 h2]
  linear_combination -hev.symm

end OddQuadraticTransformation

end Polynomial

namespace Real

/-- **Odd-index Legendre duplication identity**: for `-1 < s` and `m : ℕ`,
`Γ(2m + s + 2) / (2m + 1)! =`
`2^s * Γ(s/2 + m + 1) * Γ((s + 1)/2 + m + 1) / (m! * Γ(1/2 + m + 1))`. -/
theorem gamma_two_mul_add_two_div_factorial {s : ℝ} (hs : -1 < s) (m : ℕ) :
    Real.Gamma (2 * (m : ℝ) + s + 2) / (((2 * m + 1)! : ℕ) : ℝ) =
      (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ) + 1) /
        ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1)) := by
  have _ : 0 < 2 * (m : ℝ) + s + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup1 := Real.Gamma_mul_Gamma_add_half (s / 2 + (m : ℝ) + 1)
  rw [show s / 2 + (m : ℝ) + 1 + 1 / 2 = (s + 1) / 2 + (m : ℝ) + 1 by ring,
    show 2 * (s / 2 + (m : ℝ) + 1) = 2 * (m : ℝ) + s + 2 by ring,
    show 1 - (2 * (m : ℝ) + s + 2) = -(2 * (m : ℝ) + s + 1) by ring] at hdup1
  have hdup2 := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1)
  rw [show (m : ℝ) + 1 + 1 / 2 = 1 / 2 + (m : ℝ) + 1 by ring,
    show 2 * ((m : ℝ) + 1) = (((2 * m + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
    show 1 - (((2 * m + 1 : ℕ) : ℝ) + 1) = -(2 * (m : ℝ) + 1) by push_cast; ring] at hdup2
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at hdup2
  have hpow1 : (2 : ℝ) ^ (-(2 * (m : ℝ) + s + 1)) =
      ((2 : ℝ) ^ (2 * (m : ℝ) + 1))⁻¹ * ((2 : ℝ) ^ s)⁻¹ := by
    rw [Real.rpow_neg two_pos.le,
      show 2 * (m : ℝ) + s + 1 = (2 * (m : ℝ) + 1) + s by ring,
      Real.rpow_add two_pos, mul_inv]
  have hpow2 : (2 : ℝ) ^ (-(2 * (m : ℝ) + 1)) = ((2 : ℝ) ^ (2 * (m : ℝ) + 1))⁻¹ :=
    Real.rpow_neg two_pos.le (2 * (m : ℝ) + 1)
  have h2m_ne : (2 : ℝ) ^ (2 * (m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2mf_ne : (((2 * m + 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * m + 1).factorial_ne_zero
  have hmf_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hGhalf_ne : Real.Gamma (1 / 2 + (m : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  rw [hpow1] at hdup1
  rw [hpow2] at hdup2
  have hprod1 : Real.Gamma (2 * (m : ℝ) + s + 2) * Real.sqrt Real.pi =
      (2 : ℝ) ^ (2 * (m : ℝ) + 1) * (2 : ℝ) ^ s *
        (Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ) + 1)) := by
    calc Real.Gamma (2 * (m : ℝ) + s + 2) * Real.sqrt Real.pi
        = (2 : ℝ) ^ (2 * (m : ℝ) + 1) * (2 : ℝ) ^ s *
            (Real.Gamma (2 * (m : ℝ) + s + 2) *
              (((2 : ℝ) ^ (2 * (m : ℝ) + 1))⁻¹ * ((2 : ℝ) ^ s)⁻¹) * Real.sqrt Real.pi) := by
            field_simp [h2m_ne, h2s_ne]
      _ = _ := by rw [← hdup1]
  have hprod2 : (((2 * m + 1)! : ℕ) : ℝ) * Real.sqrt Real.pi =
      (2 : ℝ) ^ (2 * (m : ℝ) + 1) * ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1)) := by
    calc (((2 * m + 1)! : ℕ) : ℝ) * Real.sqrt Real.pi
        = (2 : ℝ) ^ (2 * (m : ℝ) + 1) *
            ((((2 * m + 1)! : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (m : ℝ) + 1))⁻¹ * Real.sqrt Real.pi) := by
            field_simp [h2m_ne]
      _ = _ := by rw [← hdup2]
  rw [div_eq_div_iff h2mf_ne (mul_ne_zero hmf_ne hGhalf_ne)]
  apply mul_right_cancel₀ hpi_ne
  calc Real.Gamma (2 * (m : ℝ) + s + 2) * ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1)) *
        Real.sqrt Real.pi
      = (Real.Gamma (2 * (m : ℝ) + s + 2) * Real.sqrt Real.pi) *
          ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1)) := by ring
    _ = ((2 : ℝ) ^ (2 * (m : ℝ) + 1) * (2 : ℝ) ^ s *
          (Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ) + 1))) *
          ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1)) := by rw [hprod1]
    _ = (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ) + 1) *
          ((2 : ℝ) ^ (2 * (m : ℝ) + 1) * ((m ! : ℝ) * Real.Gamma (1 / 2 + (m : ℝ) + 1))) := by ring
    _ = (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + 1) / 2 + (m : ℝ) + 1) *
          (((2 * m + 1)! : ℕ) : ℝ) * Real.sqrt Real.pi := by rw [← hprod2]; ring

end Real

/-! ### 2. High-Dimensional Radial Ball Eigenfunction Spectral Theorem -/

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Nat Real

section Helpers

private lemma measurable_besselJ (μ : ℝ) : Measurable (Real.besselJ μ) := by
  have heq : Real.besselJ μ = fun x : ℝ ↦
      ∑' j : ℕ, (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + μ) /
        ((j ! : ℝ) * Real.Gamma ((j : ℝ) + μ + 1)) :=
    funext fun x ↦ (Real.hasSum_besselJ μ x).tsum_eq.symm
  rw [heq]
  refine Measurable.tsum fun j ↦ ?_
  exact (measurable_const.mul ((measurable_id.div_const 2).pow_const _)).div_const _

private lemma nontrivial_euclideanFin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

private lemma compl_zero_ae_eq_univ_real : ({0}ᶜ : Set ℝ) =ᵐ[volume] univ := by
  rw [ae_eq_univ, compl_compl]
  exact measure_singleton (0 : ℝ)

private lemma integrableOn_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun r : ℝ ↦ f (c * r)) (Ioi 0) volume := by
  let psi : ℝ → ℝ := fun r ↦ c * r
  have himg : psi '' Ioi (0 : ℝ) = Ioi 0 := by
    ext w
    simp only [mem_image, mem_Ioi, psi]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr,
      fun hw ↦ ⟨w / c, div_pos hw hc, mul_div_cancel₀ w hc.ne'⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt psi c (Ioi 0) r := fun r _ ↦
    (((hasDerivAt_id r).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : InjOn psi (Ioi (0 : ℝ)) := fun r₁ _ r₂ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj f
  rw [himg] at hiff
  refine IntegrableOn.congr_fun ((hiff.mp hf).const_mul c⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only [psi]
  rw [smul_eq_mul, abs_of_pos hc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private lemma setIntegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), c * f (c * r) = ∫ w in Ioi (0 : ℝ), f w := by
  let psi : ℝ → ℝ := fun r ↦ c * r
  have himg : psi '' Ioi (0 : ℝ) = Ioi 0 := by
    ext w
    simp only [mem_image, mem_Ioi, psi]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr,
      fun hw ↦ ⟨w / c, div_pos hw hc, mul_div_cancel₀ w hc.ne'⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt psi c (Ioi 0) r := fun r _ ↦
    (((hasDerivAt_id r).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : InjOn psi (Ioi (0 : ℝ)) := fun r₁ _ r₂ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f
  rw [himg] at hcov
  calc ∫ r in Ioi (0 : ℝ), c * f (c * r)
      = ∫ r in Ioi (0 : ℝ), |c| • f (psi r) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [smul_eq_mul, abs_of_pos hc]
    _ = ∫ w in Ioi (0 : ℝ), f w := hcov.symm

private noncomputable def equivFinOne : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.toMeasurableEquiv.symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_equivFinOne : MeasurePreserving equivFinOne volume volume := by
  have h_lp : MeasurePreserving
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.toMeasurableEquiv volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp h_lp.symm

private lemma equivFinOne_apply (x : EuclideanSpace ℝ (Fin 1)) : equivFinOne x = x 0 := by
  simp [equivFinOne]

private lemma integrable_ofReal_radial_of_Ioi {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi 0) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (g ‖x‖ : ℂ)) volume := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hg_pos : IntegrableOn g (Ioi 0) volume := by simpa using hg_int
    have hg_neg : IntegrableOn (fun t : ℝ ↦ g (-t)) (Iio 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext t; simp
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hg_pos
    have h_abs_pos : IntegrableOn (fun t : ℝ ↦ g |t|) (Ioi 0) volume :=
      hg_pos.congr_fun (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
    have h_abs_neg : IntegrableOn (fun t : ℝ ↦ g |t|) (Iio 0) volume :=
      hg_neg.congr_fun (fun t ht ↦ by simp [abs_of_neg (mem_Iio.mp ht)]) measurableSet_Iio
    have h_compl : IntegrableOn (fun t : ℝ ↦ g |t|) ({0}ᶜ : Set ℝ) volume := by
      rw [← Set.Iio_union_Ioi]
      exact h_abs_neg.union h_abs_pos
    have h_real1 : Integrable (fun t : ℝ ↦ g |t|) volume := by
      rw [← integrableOn_univ, ← integrableOn_congr_set_ae compl_zero_ae_eq_univ_real]
      exact h_compl
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (g ‖x‖ : ℂ)) =
        (fun t : ℝ ↦ (g |t| : ℂ)) ∘ equivFinOne := by
      ext x
      have hnorm : ‖x‖ = |x 0| := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
      simp [Function.comp_apply, equivFinOne_apply, hnorm]
    rw [heq]
    exact (measurePreserving_equivFinOne.integrable_comp_emb
      equivFinOne.measurableEmbedding).mpr h_real1.ofReal
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
    have hmeas_c : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (g ‖x‖ : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hg_meas.comp continuous_norm.measurable)
    refine ⟨hmeas_c.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
      (f := fun x ↦ ‖(g ‖x‖ : ℂ)‖ₑ) hmeas_c.eNorm]
    have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
            ‖(g ‖r • (u : EuclideanSpace ℝ (Fin n))‖ : ℂ)‖ₑ) =
        ∫⁻ r in Ioi (0 : ℝ), ‖r ^ (n - 1) * g r‖ₑ := by
      intro u
      rw [finrank_euclideanSpace_fin]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      rw [hnorm, ← Real.eNorm_eq_ofReal (pow_nonneg hr0.le _),
        show ‖((g r : ℝ) : ℂ)‖ₑ = ‖g r‖ₑ by rw [← ofReal_norm, Complex.norm_real, ofReal_norm],
        ← eNorm_mul]
    simp_rw [hray, lintegral_const]
    have hΓ_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top hg_int.hasFiniteIntegral ENNReal.ofReal_lt_top

private lemma integral_ofReal_radial_eq_Ioi {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi 0) volume) :
    ∫ x : EuclideanSpace ℝ (Fin n), (g ‖x‖ : ℂ) =
      (((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g r : ℝ) : ℂ) := by
  have hint_c := integrable_ofReal_radial_of_Ioi hn hg_meas hg_int
  have hint_r : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume := by
    simpa [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hint_c
  have hofreal : ∫ x : EuclideanSpace ℝ (Fin n), ((g ‖x‖ : ℝ) : ℂ) =
      ((∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ : ℝ) : ℂ) := integral_ofReal
  rw [hofreal]
  congr 1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hconst1 : 2 * Real.pi ^ ((1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]
    rw [Nat.cast_one, hconst1, Nat.sub_self]
    simp only [pow_zero, one_mul]
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g ‖x‖) = (fun t : ℝ ↦ g |t|) ∘ equivFinOne := by
      ext x
      have hnorm : ‖x‖ = |x 0| := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
      simp [Function.comp_apply, equivFinOne_apply, hnorm]
    have hcomp_int : ∫ x : EuclideanSpace ℝ (Fin 1), g ‖x‖ = ∫ t : ℝ, g |t| := by
      rw [heq]
      exact measurePreserving_equivFinOne.integral_comp' (g := fun t : ℝ ↦ g |t|)
    rw [hcomp_int]
    rw [← setIntegral_univ, Measure.restrict_congr_set compl_zero_ae_eq_univ_real.symm,
      ← Set.Iio_union_Ioi,
      setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 ↦
          lt_asymm (mem_Iio.mp ht1) (mem_Ioi.mp ht2)) measurableSet_Ioi
        (by
          have hg_pos : IntegrableOn g (Ioi 0) volume := by simpa using hg_int
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext t; simp
          have hg_neg : IntegrableOn (fun t : ℝ ↦ g (-t)) (Iio 0) volume := by
            rw [← hpre]
            exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hg_pos
          exact hg_neg.congr_fun
            (fun t ht ↦ by simp [abs_of_neg (mem_Iio.mp ht)]) measurableSet_Iio)
        (by
          have hg_pos : IntegrableOn g (Ioi 0) volume := by simpa using hg_int
          exact hg_pos.congr_fun
            (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi)]
    have h_neg_eq : ∫ t in Iio (0 : ℝ), g |t| = ∫ r in Ioi (0 : ℝ), g r := by
      have h1 : ∫ t in Iio (0 : ℝ), g |t| = ∫ t in Iio (0 : ℝ), g (-t) :=
        setIntegral_congr_fun measurableSet_Iio fun t ht ↦ by simp [abs_of_neg (mem_Iio.mp ht)]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext t; simp
      rw [h1, ← hpre]
      exact hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding g (Ioi 0)
    have h_pos_eq : ∫ t in Ioi (0 : ℝ), g |t| = ∫ r in Ioi (0 : ℝ), g r :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]
    rw [h_neg_eq, h_pos_eq]; ring
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
    have hΓ_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_r, finrank_euclideanSpace_fin]
    have hsphere : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (n - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere =
        (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (r ^ (n - 1) * g r) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = g r := fun u ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      simp_rw [hconst, integral_const, measureReal_def, TauCeti.toSphere_volume_apply_univ,
        finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg Real.pi_pos.le _)) hΓ_pos.le), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsphere, integral_const_mul]

private lemma rpow_sub_one_mul_neg_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) :
    r ^ (n - 1) * r ^ (-(n : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one]
  calc r ^ ((n : ℝ) - 1 + -(n : ℝ))
      = r ^ (-1 : ℝ) := by congr 1; ring
    _ = r⁻¹ := Real.rpow_neg_one r

private lemma fourier_radial_profile_integrable {n : ℕ} (hn : 1 ≤ n) (m q : ℕ) {s : ℝ}
    (hs : 0 < s) :
    let ν : ℝ := ((n : ℝ) + s) / 2
    let C : ℝ := (-1 : ℝ) ^ (m + q) * (2 : ℝ) ^ s *
      (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) * (Real.Gamma (s / 2 + q + 1) / (q ! : ℝ))
    let g : ℝ → ℝ := fun r ↦ C * r ^ (-(n : ℝ)) *
      Real.besselJ (ν + 2 * m) (2 * Real.pi * r) * Real.besselJ (ν + 2 * q) (2 * Real.pi * r)
    Measurable g ∧ IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi 0) volume := by
  intro ν C g
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 < ν := by dsimp [ν]; linarith
  refine ⟨?_, ?_⟩
  · dsimp only [g]
    exact ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_besselJ _).comp (measurable_const.mul measurable_id))).mul
      ((measurable_besselJ _).comp (measurable_const.mul measurable_id))
  · have hws := (integral_besselJ_mul_div_self hν m q).1
    have hcomp := integrableOn_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi) hws
    refine IntegrableOn.congr_fun (hcomp.const_mul (C * (2 * Real.pi)))
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow := rpow_sub_one_mul_neg_rpow hn hr0
    dsimp only [g]
    calc C * (2 * Real.pi) *
          (Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
            Real.besselJ (ν + 2 * q) (2 * Real.pi * r) / (2 * Real.pi * r))
        = C * r⁻¹ * Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
            Real.besselJ (ν + 2 * q) (2 * Real.pi * r) := by
          field_simp [Real.pi_ne_zero, hr0.ne']
      _ = _ := by rw [← hpow]; ring

private lemma fourier_radial_profile_ae_eq {n : ℕ} (hn : 1 ≤ n) (m q : ℕ) {s : ℝ} (hs : 0 < s) :
    let ν : ℝ := ((n : ℝ) + s) / 2
    let C : ℝ := (-1 : ℝ) ^ (m + q) * (2 : ℝ) ^ s *
      (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) * (Real.Gamma (s / 2 + q + 1) / (q ! : ℝ))
    let g : ℝ → ℝ := fun r ↦ C * r ^ (-(n : ℝ)) *
      Real.besselJ (ν + 2 * m) (2 * Real.pi * r) * Real.besselJ (ν + 2 * q) (2 * Real.pi * r)
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
        (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ *
          star (𝓕 (fun x ↦ (fracBallEigenfun n q s x : ℂ)) ξ)) = (g ‖ξ‖ : ℂ) := by
  intro ν C g
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
  have hcompl : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ∈ ({0}ᶜ : Set _) :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
  filter_upwards [hcompl] with ξ hξ0
  have hξ : ξ ≠ 0 := mem_compl_singleton_iff.mp hξ0
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [fourier_fracBallEigenfun hn m hs hξ, fourier_fracBallEigenfun hn q hs hξ,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h2pi : (2 * Real.pi * ‖ξ‖) ^ s = (2 : ℝ) ^ s * Real.pi ^ s * ‖ξ‖ ^ s := by
    rw [Real.mul_rpow (by positivity) hξ_pos.le, Real.mul_rpow two_pos.le Real.pi_pos.le]
  have hpi_pow : Real.pi ^ s * (Real.pi ^ (-s / 2) * Real.pi ^ (-s / 2)) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos,
      show s + (-s / 2 + -s / 2) = 0 by ring, Real.rpow_zero]
  have hxi_pow : ‖ξ‖ ^ s * (‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) * ‖ξ‖ ^ (-(((n : ℝ) + s) / 2))) =
      ‖ξ‖ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_add hξ_pos, ← Real.rpow_add hξ_pos]
    congr 1; ring
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (m + q) := (pow_add (-1) m q).symm
  dsimp only [g, C, ν]
  calc (2 * Real.pi * ‖ξ‖) ^ s *
        (((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) *
          Real.pi ^ (-s / 2) * ‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) *
          Real.besselJ (((n : ℝ) + s) / 2 + 2 * m) (2 * Real.pi * ‖ξ‖)) *
        ((-1 : ℝ) ^ q * (Real.Gamma (s / 2 + q + 1) / (q ! : ℝ)) *
          Real.pi ^ (-s / 2) * ‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) *
          Real.besselJ (((n : ℝ) + s) / 2 + 2 * q) (2 * Real.pi * ‖ξ‖)))
      = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ q) * (2 : ℝ) ^ s *
          (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) * (Real.Gamma (s / 2 + q + 1) / (q ! : ℝ))) *
          (Real.pi ^ s * (Real.pi ^ (-s / 2) * Real.pi ^ (-s / 2))) *
          (‖ξ‖ ^ s * (‖ξ‖ ^ (-(((n : ℝ) + s) / 2)) * ‖ξ‖ ^ (-(((n : ℝ) + s) / 2)))) *
          Real.besselJ (((n : ℝ) + s) / 2 + 2 * m) (2 * Real.pi * ‖ξ‖) *
          Real.besselJ (((n : ℝ) + s) / 2 + 2 * q) (2 * Real.pi * ‖ξ‖) := by
        rw [h2pi]; ring
    _ = _ := by rw [hsign, hpi_pow, hxi_pow]; ring

end Helpers

section HighDimSpectral

/-- **Integrability of the fractional Sobolev Fourier pairing** for radial ball eigenfunctions
`fracBallEigenfun n m s` and `fracBallEigenfun n q s` (`1 ≤ n`, `0 < s`). -/
theorem integrable_rpow_norm_mul_fourier_fracBallEigenfun {n : ℕ} (hn : 1 ≤ n)
    (m q : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
        (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ *
          star (𝓕 (fun x ↦ (fracBallEigenfun n q s x : ℂ)) ξ))) volume := by
  obtain ⟨hg_meas, hg_int⟩ := fourier_radial_profile_integrable hn m q hs
  exact (integrable_ofReal_radial_of_Ioi hn hg_meas hg_int).congr
    (Filter.EventuallyEq.symm (fourier_radial_profile_ae_eq hn m q hs))

/-- **Dyda–Kuznetsov–Kwaśnicki spectral orthogonality** for distinct radial degrees `m ≠ q`
(`1 ≤ n`, `0 < s`):
`∫ ξ, (2π ‖ξ‖)^s * 𝓕 φ_{n,m}^{(s)}(ξ) * star (𝓕 φ_{n,q}^{(s)}(ξ)) = 0`. -/
theorem fourier_pairing_fracBallEigenfun_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {m q : ℕ} (hmq : m ≠ q) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
          (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ *
            star (𝓕 (fun x ↦ (fracBallEigenfun n q s x : ℂ)) ξ)) = 0 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 < ((n : ℝ) + s) / 2 := by linarith
  obtain ⟨hg_meas, hg_int⟩ := fourier_radial_profile_integrable hn m q hs
  rw [integral_congr_ae (fourier_radial_profile_ae_eq hn m q hs),
    integral_ofReal_radial_eq_Ioi hn hg_meas hg_int]
  set ν : ℝ := ((n : ℝ) + s) / 2
  set C : ℝ := (-1 : ℝ) ^ (m + q) * (2 : ℝ) ^ s *
    (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) * (Real.Gamma (s / 2 + q + 1) / (q ! : ℝ))
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
      (C * r ^ (-(n : ℝ)) * Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
        Real.besselJ (ν + 2 * q) (2 * Real.pi * r)) =
      C * ∫ w in Ioi (0 : ℝ),
        Real.besselJ (ν + 2 * m) w * Real.besselJ (ν + 2 * q) w / w := by
    rw [← setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
      (f := fun w : ℝ ↦ Real.besselJ (ν + 2 * m) w * Real.besselJ (ν + 2 * q) w / w),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow := rpow_sub_one_mul_neg_rpow hn hr0
    calc r ^ (n - 1) * (C * r ^ (-(n : ℝ)) *
          Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
          Real.besselJ (ν + 2 * q) (2 * Real.pi * r))
        = C * (r ^ (n - 1) * r ^ (-(n : ℝ))) *
            Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
            Real.besselJ (ν + 2 * q) (2 * Real.pi * r) := by ring
      _ = C * (2 * Real.pi *
            (Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
              Real.besselJ (ν + 2 * q) (2 * Real.pi * r) / (2 * Real.pi * r))) := by
          rw [hpow]; field_simp [Real.pi_ne_zero, hr0.ne']
  rw [hrad, (integral_besselJ_mul_div_self hν m q).2, ite_eq_right hmq]
  simp

/-- **Dyda–Kuznetsov–Kwaśnicki closed-form diagonal spectral norm** (`m = q`, `1 ≤ n`, `0 < s`):
`∫ ξ, (2π ‖ξ‖)^s * |𝓕 φ_{n,m}^{(s)}(ξ)|^2` equals
`(2^s π^{n/2} / (Γ(n/2) (2m + (n + s)/2))) * (Γ(s/2 + m + 1) / m!)^2`. -/
theorem fourier_pairing_fracBallEigenfun_sq {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
          (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ *
            star (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ)) =
      (((2 : ℝ) ^ s * Real.pi ^ ((n : ℝ) / 2) /
        (Real.Gamma ((n : ℝ) / 2) * (2 * (m : ℝ) + ((n : ℝ) + s) / 2)) *
        (Real.Gamma (s / 2 + (m : ℝ) + 1) / (m ! : ℝ)) ^ 2 : ℝ) : ℂ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 < ((n : ℝ) + s) / 2 := by linarith
  obtain ⟨hg_meas, hg_int⟩ := fourier_radial_profile_integrable hn m m hs
  rw [integral_congr_ae (fourier_radial_profile_ae_eq hn m m hs),
    integral_ofReal_radial_eq_Ioi hn hg_meas hg_int]
  congr 1
  set ν : ℝ := ((n : ℝ) + s) / 2
  set C : ℝ := (-1 : ℝ) ^ (m + m) * (2 : ℝ) ^ s *
    (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ)) * (Real.Gamma (s / 2 + m + 1) / (m ! : ℝ))
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
      (C * r ^ (-(n : ℝ)) * Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
        Real.besselJ (ν + 2 * m) (2 * Real.pi * r)) =
      C * ∫ w in Ioi (0 : ℝ),
        Real.besselJ (ν + 2 * m) w * Real.besselJ (ν + 2 * m) w / w := by
    rw [← setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
      (f := fun w : ℝ ↦ Real.besselJ (ν + 2 * m) w * Real.besselJ (ν + 2 * m) w / w),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow := rpow_sub_one_mul_neg_rpow hn hr0
    calc r ^ (n - 1) * (C * r ^ (-(n : ℝ)) *
          Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
          Real.besselJ (ν + 2 * m) (2 * Real.pi * r))
        = C * (r ^ (n - 1) * r ^ (-(n : ℝ))) *
            Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
            Real.besselJ (ν + 2 * m) (2 * Real.pi * r) := by ring
      _ = C * (2 * Real.pi *
            (Real.besselJ (ν + 2 * m) (2 * Real.pi * r) *
              Real.besselJ (ν + 2 * m) (2 * Real.pi * r) / (2 * Real.pi * r))) := by
          rw [hpow]; field_simp [Real.pi_ne_zero, hr0.ne']
  rw [hrad, (integral_besselJ_mul_div_self hν m m).2, ite_eq_left rfl]
  have hsign : (-1 : ℝ) ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hΓ_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hden_ne : (2 : ℝ) * (m : ℝ) + ((n : ℝ) + s) / 2 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2ν : 2 * (ν + 2 * (m : ℝ)) = 2 * (2 * (m : ℝ) + ((n : ℝ) + s) / 2) := by
    dsimp [ν]; ring
  dsimp only [C]
  rw [hsign, one_mul, h2ν]
  field_simp [hΓ_ne, hden_ne]
  dsimp [ν]
  ring

/-- **Dyda–Kuznetsov–Kwaśnicki spectral eigenvalue pairing** (`1 ≤ n`, `0 < s`, `m, q : ℕ`):
`∫ ξ, (2π ‖ξ‖)^s * 𝓕 φ_{n,m}^{(s)}(ξ) * star (𝓕 φ_{n,q}^{(s)}(ξ))` equals
`μ_{n,m}^{(s)} * ∫ x in ball 0 1, φ_{n,q}^{(s)}(x) * P_m^{(s/2, n/2 - 1)}(2‖x‖^2 - 1)`. -/
theorem fourier_pairing_fracBallEigenfun_eq {n : ℕ} (hn : 1 ≤ n)
    (m q : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) *
          (𝓕 (fun x ↦ (fracBallEigenfun n m s x : ℂ)) ξ *
            star (𝓕 (fun x ↦ (fracBallEigenfun n q s x : ℂ)) ξ)) =
      ((fracBallEigenvalue n m s *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          fracBallEigenfun n q s x *
            (Polynomial.jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval
              (2 * ‖x‖ ^ 2 - 1) : ℝ) : ℂ) := by
  rcases eq_or_ne m q with rfl | hmq
  · rw [fourier_pairing_fracBallEigenfun_sq hn m hs]
    congr 1
    rw [fracBallEigenvalue_def, integral_fracBallEigenfun_mul_jacobiPoly_sq hn m (by linarith)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2_ne : (2 : ℝ) ^ (((n : ℝ) + s) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓn_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓnm_ne : Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hΓsnm_ne : Real.Gamma ((s + (n : ℝ)) / 2 + (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hden_ne : (2 : ℝ) * (m : ℝ) + ((n : ℝ) + s) / 2 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [show (s + (n : ℝ)) / 2 = ((n : ℝ) + s) / 2 by ring,
      show (m : ℝ) + s / 2 + 1 = s / 2 + (m : ℝ) + 1 by ring,
      show (m : ℝ) + (n : ℝ) / 2 = (n : ℝ) / 2 + (m : ℝ) by ring,
      show (m : ℝ) + ((n : ℝ) + s) / 2 = ((n : ℝ) + s) / 2 + (m : ℝ) by ring]
    field_simp [h2_ne, hΓn_ne, hΓnm_ne, hΓsnm_ne, hden_ne, hfac_ne]
  · rw [fourier_pairing_fracBallEigenfun_eq_zero hn hmq hs,
      integral_fracBallEigenfun_mul_jacobiPoly_eq_zero hn hmq.symm (by linarith),
      mul_zero, Complex.ofReal_zero]

end HighDimSpectral

/-! ### 3. One-Dimensional Mao–Chen–Shen Parity Reduction and Spectral Theorem -/

section OneDimSpectral

private lemma eval_one_jacobiPoly_div_eval_one {α β₁ β₂ : ℝ} (hα : -1 < α) (k₁ k₂ : ℕ) :
    (jacobiPoly ℝ α β₁ k₁).eval 1 / (jacobiPoly ℝ α β₂ k₂).eval 1 =
      ((k₂ ! : ℝ) * Real.Gamma (α + (k₁ : ℝ) + 1)) /
        ((k₁ ! : ℝ) * Real.Gamma (α + (k₂ : ℝ) + 1)) := by
  have hrel : ∀ (β : ℝ) (k : ℕ),
      (jacobiPoly ℝ α β k).eval 1 * Real.Gamma (α + 1) =
        Real.Gamma (α + (k : ℝ) + 1) / (k ! : ℝ) := by
    intro β k
    rw [eval_one_jacobiPoly]
    have hpoch : (k ! : ℝ) * Ring.choose (α + (k : ℝ)) k = (ascPochhammer ℝ k).eval (α + 1) := by
      have h1 : (k ! : ℝ) * Ring.multichoose (α + 1) k = (ascPochhammer ℕ k).smeval (α + 1) := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) k
      rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
        show α + 1 + (k : ℝ) - 1 = α + (k : ℝ) by ring] at h1
      exact h1
    have hgam := Real.Gamma_add_nat_div_Gamma_eq (α + 1)
      (fun j hj ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (n := k)
    rw [show α + 1 + (k : ℝ) = α + (k : ℝ) + 1 by ring] at hgam
    have hΓ0 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [← hpoch] at hgam
    field_simp [hΓ0, hfac] at hgam ⊢
    linear_combination -hgam
  have h1 := hrel β₁ k₁
  have h2 := hrel β₂ k₂
  have hΓ0 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2 : Real.Gamma (α + (k₂ : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k₂])).ne'
  have hev2 : (jacobiPoly ℝ α β₂ k₂).eval 1 ≠ 0 := (eval_one_jacobiPoly_pos hα β₂ k₂).ne'
  have hf1 : (k₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₁.factorial_ne_zero
  have hf2 : (k₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₂.factorial_ne_zero
  rw [div_eq_div_iff hev2 (mul_ne_zero hf1 hΓ2)]
  apply mul_right_cancel₀ hΓ0
  calc (jacobiPoly ℝ α β₁ k₁).eval 1 * ((k₁ ! : ℝ) * Real.Gamma (α + (k₂ : ℝ) + 1)) *
        Real.Gamma (α + 1)
      = ((jacobiPoly ℝ α β₁ k₁).eval 1 * Real.Gamma (α + 1)) *
          ((k₁ ! : ℝ) * Real.Gamma (α + (k₂ : ℝ) + 1)) := by ring
    _ = (Real.Gamma (α + (k₁ : ℝ) + 1) / (k₁ ! : ℝ)) *
          ((k₁ ! : ℝ) * Real.Gamma (α + (k₂ : ℝ) + 1)) := by rw [h1]
    _ = Real.Gamma (α + (k₁ : ℝ) + 1) * Real.Gamma (α + (k₂ : ℝ) + 1) := by
          field_simp [hf1]
    _ = ((k₂ ! : ℝ) * Real.Gamma (α + (k₁ : ℝ) + 1)) *
          (Real.Gamma (α + (k₂ : ℝ) + 1) / (k₂ ! : ℝ)) := by
          field_simp [hf2]
    _ = ((k₂ ! : ℝ) * Real.Gamma (α + (k₁ : ℝ) + 1)) *
          ((jacobiPoly ℝ α β₂ k₂).eval 1 * Real.Gamma (α + 1)) := by rw [← h2]
    _ = _ := by ring

/-- **Even-index parity reduction** of the 1D Mao–Chen–Shen eigenfunction `oneDJacobiEigenfun`:
for `-1 < s`, `m : ℕ`, and `t : ℝ`,
`J_{2m}^{s/2}(t) = (m! Γ(s/2 + 2m + 1) / ((2m)! Γ(s/2 + m + 1))) * φ_{1,m}^{(s)}(t)`. -/
theorem oneDJacobiEigenfun_two_mul_eq (m : ℕ) {s : ℝ} (hs : -1 < s) (t : ℝ) :
    oneDJacobiEigenfun (2 * m) s t =
      ((m ! : ℝ) * Real.Gamma (s / 2 + 2 * (m : ℝ) + 1) /
        ((((2 * m)! : ℕ) : ℝ) * Real.Gamma (s / 2 + (m : ℝ) + 1))) *
        fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hnorm : ‖x‖ = |t| := by
    rw [PiLp.norm_eq_of_L2]; simp [x, Real.sqrt_sq_eq_abs]
  by_cases ht : |t| < 1
  · rw [oneDJacobiEigenfun_apply_of_abs_lt ht,
      fracBallEigenfun_apply_of_norm_lt (by rw [hnorm]; exact ht)]
    have hnsq : ‖x‖ ^ 2 = t ^ 2 := by rw [hnorm, sq_abs]
    rw [hnsq, Nat.cast_one, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
    have hquad := Polynomial.eval_jacobiPoly_two_mul_div_eval_one (α := s / 2) (by linarith) m t
    have h1_ne : (jacobiPoly ℝ (s / 2) (s / 2) (2 * m)).eval 1 ≠ 0 :=
      (eval_one_jacobiPoly_pos (by linarith) (s / 2) (2 * m)).ne'
    have h2_ne : (jacobiPoly ℝ (s / 2) (-(1 / 2)) m).eval 1 ≠ 0 :=
      (eval_one_jacobiPoly_pos (by linarith) (-(1 / 2 : ℝ)) m).ne'
    have hpoly : (jacobiPoly ℝ (s / 2) (s / 2) (2 * m)).eval t =
        ((jacobiPoly ℝ (s / 2) (s / 2) (2 * m)).eval 1 /
          (jacobiPoly ℝ (s / 2) (-(1 / 2)) m).eval 1) *
          (jacobiPoly ℝ (s / 2) (-(1 / 2)) m).eval (2 * t ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff h2_ne]
      have hcr := (div_eq_div_iff h1_ne h2_ne).mp hquad
      rw [hcr, mul_comm]
    rw [hpoly, eval_one_jacobiPoly_div_eval_one (by linarith) (2 * m) m]
    push_cast
    ring
  · rw [oneDJacobiEigenfun_apply_of_one_le_abs (not_lt.mp ht),
      fracBallEigenfun_apply_of_one_le_norm (by rw [hnorm]; exact not_lt.mp ht), mul_zero]

/-- **Odd-index parity reduction** of the 1D Mao–Chen–Shen eigenfunction `oneDJacobiEigenfun`:
for `-1 < s`, `m : ℕ`, and `t : ℝ`,
`J_{2m+1}^{s/2}(t) = (m! Γ(s/2 + 2m + 2) / ((2m + 1)! Γ(s/2 + m + 1))) * ψ_m^{(s)}(t)`. -/
theorem oneDJacobiEigenfun_two_mul_add_one_eq (m : ℕ) {s : ℝ} (hs : -1 < s) (t : ℝ) :
    oneDJacobiEigenfun (2 * m + 1) s t =
      ((m ! : ℝ) * Real.Gamma (s / 2 + 2 * (m : ℝ) + 2) /
        ((((2 * m + 1)! : ℕ) : ℝ) * Real.Gamma (s / 2 + (m : ℝ) + 1))) *
        oneDJacobiOddFun m s t := by
  by_cases ht : |t| < 1
  · rw [oneDJacobiEigenfun_apply_of_abs_lt ht, oneDJacobiOddFun_apply_of_abs_lt ht]
    have hquad := Polynomial.eval_jacobiPoly_two_mul_add_one_div_eval_one
      (α := s / 2) (by linarith) m t
    have h1_ne : (jacobiPoly ℝ (s / 2) (s / 2) (2 * m + 1)).eval 1 ≠ 0 :=
      (eval_one_jacobiPoly_pos (by linarith) (s / 2) (2 * m + 1)).ne'
    have h2_ne : (jacobiPoly ℝ (s / 2) (1 / 2) m).eval 1 ≠ 0 :=
      (eval_one_jacobiPoly_pos (by linarith) (1 / 2 : ℝ) m).ne'
    have hpoly : (jacobiPoly ℝ (s / 2) (s / 2) (2 * m + 1)).eval t =
        ((jacobiPoly ℝ (s / 2) (s / 2) (2 * m + 1)).eval 1 /
          (jacobiPoly ℝ (s / 2) (1 / 2) m).eval 1) *
          (t * (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1)) := by
      rw [div_mul_eq_mul_div, eq_div_iff h2_ne]
      have hcr := (div_eq_div_iff h1_ne h2_ne).mp hquad
      rw [hcr, mul_comm]
    rw [hpoly, eval_one_jacobiPoly_div_eval_one (by linarith) (2 * m + 1) m]
    have hcast : s / 2 + (((2 * m + 1 : ℕ) : ℝ)) + 1 = s / 2 + 2 * (m : ℝ) + 2 := by
      push_cast; ring
    rw [hcast]
    ring
  · rw [oneDJacobiEigenfun_apply_of_one_le_abs (not_lt.mp ht),
      oneDJacobiOddFun_apply_of_one_le_abs (not_lt.mp ht), mul_zero]

/-- **Exact 1D Fourier transform of `oneDJacobiEigenfun k s`** for all `k : ℕ`, `0 < s`, and
`ξ ≠ 0`:
`𝓕 (fun t ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ` equals
`(-I * sgn(ξ))^k * (Γ(s/2 + k + 1) / k!) * π^(-s/2) * |ξ|^(-(1 + s)/2) *`
`J_{(1 + s)/2 + k}(2π |ξ|)`. -/
theorem fourier_oneDJacobiEigenfun (k : ℕ) {s : ℝ} (hs : 0 < s) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ =
      (-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ k *
        (((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
          Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
          Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    set c : ℝ := (m ! : ℝ) * Real.Gamma (s / 2 + 2 * (m : ℝ) + 1) /
      ((((2 * m)! : ℕ) : ℝ) * Real.Gamma (s / 2 + (m : ℝ) + 1))
    have hfun : (fun t : ℝ ↦ (oneDJacobiEigenfun (2 * m) s t : ℂ)) =
        fun t : ℝ ↦ (c : ℂ) *
          (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ) := by
      ext t
      rw [oneDJacobiEigenfun_two_mul_eq m (by linarith) t, Complex.ofReal_mul]
    let ξ1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ)
    have hξ1_ne : ξ1 ≠ 0 := by
      intro h0
      exact hξ (by simpa [ξ1] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)
    have hξ1_norm : ‖ξ1‖ = |ξ| := by
      rw [PiLp.norm_eq_of_L2]; simp [ξ1, Real.sqrt_sq_eq_abs]
    have hf_eq_1d :
        𝓕 (fun t : ℝ ↦ (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ)) ξ =
        𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (fracBallEigenfun 1 m s x : ℂ)) ξ1 := by
      have hξ_inner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, ξ1⟫_ℝ = ξ * x 0 := fun x ↦ by
        rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, conj_trivial]
      rw [Real.fourier_eq', Real.fourier_eq']
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          Complex.exp (((-2 * Real.pi * ⟪x, ξ1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            (fracBallEigenfun 1 m s x : ℂ)) =
          (fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I) *
            (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ)) ∘ equivFinOne := by
        ext x
        have hx_lp : WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0) = x := by
          ext i; fin_cases i; rfl
        change Complex.exp (((-2 * Real.pi * ⟪x, ξ1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            (fracBallEigenfun 1 m s x : ℂ) =
          Complex.exp (((-2 * Real.pi * (ξ * equivFinOne x) : ℝ) : ℂ) * Complex.I) *
            (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ equivFinOne x)) : ℂ)
        rw [equivFinOne_apply, hξ_inner x, hx_lp]
      rw [hcomp]
      exact (measurePreserving_equivFinOne.integral_comp' (g := fun t : ℝ ↦
        Complex.exp (((-2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I) *
          (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ))).symm
    have hpull : 𝓕 (fun v : ℝ ↦ (c : ℂ) *
          (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ v)) : ℂ)) ξ =
        (c : ℂ) *
          𝓕 (fun v : ℝ ↦ (fracBallEigenfun 1 m s (WithLp.toLp 2 (fun _ : Fin 1 ↦ v)) : ℂ)) ξ := by
      rw [Real.fourier_eq', Real.fourier_eq']
      simp only [smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v ↦ by ring)
    rw [hfun, hpull, hf_eq_1d, fourier_fracBallEigenfun (by norm_num : 1 ≤ 1) m hs hξ1_ne,
      hξ1_norm, Nat.cast_one]
    have hphase : (-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ (2 * m) =
        (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      have hsq : (-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ 2 = -1 := by
        split_ifs
        · calc (-Complex.I * 1) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
        · calc (-Complex.I * -1) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
      rw [pow_mul, hsq]
      push_cast; rfl
    rw [hphase, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hmf_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hΓm_ne : Real.Gamma (s / 2 + (m : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    dsimp only [c]
    push_cast
    field_simp [hmf_ne, hΓm_ne]
  · set c : ℝ := (m ! : ℝ) * Real.Gamma (s / 2 + 2 * (m : ℝ) + 2) /
      ((((2 * m + 1)! : ℕ) : ℝ) * Real.Gamma (s / 2 + (m : ℝ) + 1))
    have hfun : (fun t : ℝ ↦ (oneDJacobiEigenfun (2 * m + 1) s t : ℂ)) =
        fun t : ℝ ↦ (c : ℂ) * (oneDJacobiOddFun m s t : ℂ) := by
      ext t
      rw [oneDJacobiEigenfun_two_mul_add_one_eq m (by linarith) t, Complex.ofReal_mul]
    have hpull : 𝓕 (fun v : ℝ ↦ (c : ℂ) * (oneDJacobiOddFun m s v : ℂ)) ξ =
        (c : ℂ) * 𝓕 (fun v : ℝ ↦ (oneDJacobiOddFun m s v : ℂ)) ξ := by
      rw [Real.fourier_eq', Real.fourier_eq']
      simp only [smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v ↦ by ring)
    rw [hfun, hpull, fourier_oneDJacobiOddFun m hs hξ]
    have hphase : (-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ (2 * m + 1) =
        -Complex.I * (((if 0 < ξ then (1 : ℝ) else -1 : ℝ) : ℂ)) *
          (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      have hsq : (-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ 2 = -1 := by
        split_ifs
        · calc (-Complex.I * 1) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
        · calc (-Complex.I * -1) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
      have hsgn : (if 0 < ξ then (1 : ℂ) else -1) =
          (((if 0 < ξ then (1 : ℝ) else -1 : ℝ) : ℂ)) := by
        split_ifs <;> simp
      rw [pow_succ, pow_mul, hsq, hsgn]
      push_cast; ring
    have hcast1 : s / 2 + (((2 * m + 1 : ℕ) : ℝ)) + 1 = s / 2 + 2 * (m : ℝ) + 2 := by
      push_cast; ring
    have hcast2 : (1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ)) = (1 + s) / 2 + 2 * (m : ℝ) + 1 := by
      push_cast; ring
    rw [hphase, hcast1, hcast2]
    have hmf_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hΓm_ne : Real.Gamma (s / 2 + (m : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hval : c * (((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + (m : ℝ) + 1) / (m ! : ℝ)) *
          Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
          Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ) + 1) (2 * Real.pi * |ξ|))) =
        ((-1 : ℝ) ^ m) * ((Real.Gamma (s / 2 + 2 * (m : ℝ) + 2) /
          (((2 * m + 1)! : ℕ) : ℝ)) *
          Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
          Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ) + 1) (2 * Real.pi * |ξ|)) := by
      dsimp only [c]
      field_simp [hmf_ne, hΓm_ne]
    calc (c : ℂ) * (-Complex.I * (((if 0 < ξ then (1 : ℝ) else -1 : ℝ) : ℂ)) *
          (((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + (m : ℝ) + 1) / (m ! : ℝ)) *
            Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
            Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ) + 1) (2 * Real.pi * |ξ|) : ℝ) : ℂ))
        = -Complex.I * (((if 0 < ξ then (1 : ℝ) else -1 : ℝ) : ℂ)) *
            ((c * ((-1 : ℝ) ^ m * (Real.Gamma (s / 2 + (m : ℝ) + 1) / (m ! : ℝ)) *
              Real.pi ^ (-s / 2) * |ξ| ^ (-((1 + s) / 2)) *
              Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ) + 1) (2 * Real.pi * |ξ|)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = _ := by rw [hval]; push_cast; ring

private lemma integrableOn_besselJ_sq_div_self (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun w : ℝ ↦ Real.besselJ ((1 + s) / 2 + (k : ℝ)) w ^ 2 / w)
      (Ioi 0) volume := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hws := (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2) m m).1
    refine hws.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    rw [Nat.cast_add, ← two_mul, sq]
  · have hws := (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2 + 1) m m).1
    refine hws.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    have hord : (1 + s) / 2 + 1 + 2 * (m : ℝ) = (1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hord]; ring

private lemma rpow_mul_fourier_coeff_prod {s r : ℝ} (hr : 0 < r) (k l : ℕ) :
    (2 * Real.pi * r) ^ s *
      ((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
        r ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r)) *
      ((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) * Real.pi ^ (-s / 2) *
        r ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r)) =
    (2 : ℝ) ^ s * (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
      (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
      (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
        Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) / r) := by
  have h2pi : (2 * Real.pi * r) ^ s = (2 : ℝ) ^ s * Real.pi ^ s * r ^ s := by
    rw [Real.mul_rpow (by positivity) hr.le, Real.mul_rpow two_pos.le Real.pi_pos.le]
  have hpi_pow : Real.pi ^ s * (Real.pi ^ (-s / 2) * Real.pi ^ (-s / 2)) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos,
      show s + (-s / 2 + -s / 2) = 0 by ring, Real.rpow_zero]
  have hxi_pow : r ^ s * (r ^ (-((1 + s) / 2)) * r ^ (-((1 + s) / 2))) = r⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr,
      show s + (-((1 + s) / 2) + -((1 + s) / 2)) = -1 by ring, Real.rpow_neg_one]
  calc (2 * Real.pi * r) ^ s *
        ((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
          r ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r)) *
        ((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) * Real.pi ^ (-s / 2) *
          r ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r))
      = (2 : ℝ) ^ s * (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
          (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
          (Real.pi ^ s * (Real.pi ^ (-s / 2) * Real.pi ^ (-s / 2))) *
          (r ^ s * (r ^ (-((1 + s) / 2)) * r ^ (-((1 + s) / 2)))) *
          Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) := by
        rw [h2pi]; ring
    _ = _ := by rw [hpi_pow, hxi_pow, div_eq_mul_inv]; ring

/-- **Integrability of the 1D fractional Sobolev Fourier pairing** for `oneDJacobiEigenfun k s`
and `oneDJacobiEigenfun l s` (`0 < s`, `k, l : ℕ`). -/
theorem integrable_rpow_abs_mul_fourier_oneDJacobiEigenfun (k l : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ξ : ℝ ↦
      (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ))) volume := by
  let C : ℝ := (2 : ℝ) ^ s * (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
    (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ))
  let dom_r : ℝ → ℝ := fun r ↦ |C| * (2⁻¹ *
    (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) ^ 2 / r +
      Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) ^ 2 / r))
  have hdom_pos : IntegrableOn dom_r (Ioi 0) volume := by
    have hk := integrableOn_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
      (integrableOn_besselJ_sq_div_self k hs)
    have hl := integrableOn_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
      (integrableOn_besselJ_sq_div_self l hs)
    have hsum := ((hk.add hl).const_mul (|C| * 2⁻¹ * (2 * Real.pi)))
    refine IntegrableOn.congr_fun hsum (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only [dom_r, Pi.add_apply]
    field_simp [Real.pi_ne_zero, hr0.ne']
  have hdom_all : Integrable (fun ξ : ℝ ↦ dom_r |ξ|) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ ↦ dom_r |ξ|) (Ioi 0) volume :=
      hdom_pos.congr_fun (fun ξ hξ ↦ by simp [abs_of_pos (mem_Ioi.mp hξ)]) measurableSet_Ioi
    have h2 : IntegrableOn (fun ξ : ℝ ↦ dom_r |ξ|) (Iio 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext ξ; simp
      have hneg : IntegrableOn (fun ξ : ℝ ↦ dom_r (-ξ)) (Iio 0) volume := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hdom_pos
      exact hneg.congr_fun (fun ξ hξ ↦ by simp [abs_of_neg (mem_Iio.mp hξ)]) measurableSet_Iio
    have hcompl : IntegrableOn (fun ξ : ℝ ↦ dom_r |ξ|) ({0}ᶜ : Set ℝ) volume := by
      rw [← Set.Iio_union_Ioi]; exact h2.union h1
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae compl_zero_ae_eq_univ_real]
    exact hcompl
  have hmeas_int : AEStronglyMeasurable (fun ξ : ℝ ↦
      (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ))) volume := by
    have hf_cont : ∀ j : ℕ, Continuous (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun j s t : ℂ))) := by
      intro j
      have hcont_j := continuous_oneDJacobiEigenfun j hs
      have hcomp : HasCompactSupport (fun t : ℝ ↦ (oneDJacobiEigenfun j s t : ℂ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
          fun t ht ↦ ?_
        rw [Function.mem_support, Complex.ofReal_ne_zero] at ht
        rw [mem_Icc]
        by_contra hnot
        rw [not_and_or, not_le, not_le] at hnot
        have h1t : 1 ≤ |t| := by
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        exact ht (oneDJacobiEigenfun_apply_of_one_le_abs h1t)
      have hint_j : Integrable (fun t : ℝ ↦ (oneDJacobiEigenfun j s t : ℂ)) volume :=
        (Complex.continuous_ofReal.comp hcont_j).integrable_of_hasCompactSupport hcomp
      have heq_f : 𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun j s t : ℂ)) = fun ξ : ℝ ↦
          ∫ t : ℝ, Complex.exp (((-2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I) *
            (oneDJacobiEigenfun j s t : ℂ) := by
        ext ξ; rw [Real.fourier_eq']; simp [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [heq_f]
      refine continuous_of_dominated (bound := fun t : ℝ ↦ ‖(oneDJacobiEigenfun j s t : ℂ)‖)
        (fun ξ ↦ by fun_prop) (fun ξ ↦ .of_forall fun t ↦ ?_) hint_j.norm
        (.of_forall fun t ↦ by fun_prop)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr hs.le)).mul
      ((hf_cont k).mul (continuous_star.comp (hf_cont l)))).aestronglyMeasurable
  refine hdom_all.mono' hmeas_int ?_
  have hcompl : ∀ᵐ ξ : ℝ ∂volume, ξ ∈ ({0}ᶜ : Set ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hcompl] with ξ hξ0
  have hξ : ξ ≠ 0 := mem_compl_singleton_iff.mp hξ0
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  rw [fourier_oneDJacobiEigenfun k hs hξ, fourier_oneDJacobiEigenfun l hs hξ]
  have hn_sgn : ∀ j : ℕ, ‖(-Complex.I * (if 0 < ξ then (1 : ℂ) else -1)) ^ j‖ = 1 := fun j ↦ by
    rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
    split_ifs <;> simp
  rw [norm_mul, norm_mul, star_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (by positivity) _), hn_sgn k, norm_star, norm_star, hn_sgn l,
    one_mul, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpos_C : 0 ≤ C := by
    dsimp only [C]
    have hGk := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hGl := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])
    positivity
  have hprod : (2 * Real.pi * |ξ|) ^ s *
      |Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ) * Real.pi ^ (-s / 2) *
        |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)| *
      |Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ) * Real.pi ^ (-s / 2) *
        |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|)| =
      |C| * (|Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)| *
        |Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|)| / |ξ|) := by
    have habs_pos_terms :
        |Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)| =
        Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * |Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)| ∧
        |Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|)| =
        Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * |Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|)| := by
      refine ⟨?_, ?_⟩
      · rw [abs_mul, abs_mul, abs_mul, abs_div,
          abs_of_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])),
          abs_of_pos (Nat.cast_pos.mpr k.factorial_pos),
          abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
      · rw [abs_mul, abs_mul, abs_mul, abs_div,
          abs_of_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])),
          abs_of_pos (Nat.cast_pos.mpr l.factorial_pos),
          abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
    rw [abs_of_nonneg hpos_C, habs_pos_terms.1, habs_pos_terms.2]
    have hcoeff_abs : |(2 * Real.pi * |ξ|) ^ s *
        ((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)) *
        ((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) * Real.pi ^ (-s / 2) *
          |ξ| ^ (-((1 + s) / 2)) * Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|))| =
      |C * (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|) *
        Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|) / |ξ|)| :=
      congrArg abs (rpow_mul_fourier_coeff_prod (s := s) hξ_pos k l)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      habs_pos_terms.1, habs_pos_terms.2, abs_mul, abs_of_nonneg hpos_C, abs_div, abs_mul,
      abs_of_pos hξ_pos] at hcoeff_abs
    exact hcoeff_abs
  rw [← mul_assoc, hprod]
  dsimp only [dom_r]
  gcongr
  have ham := two_mul_le_add_sq
    |Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|)|
    |Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|)|
  rw [sq_abs, sq_abs] at ham
  rw [show 2⁻¹ * (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|) ^ 2 / |ξ| +
      Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|) ^ 2 / |ξ|) =
    2⁻¹ * (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * |ξ|) ^ 2 +
      Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * |ξ|) ^ 2) / |ξ| by ring]
  exact div_le_div_of_nonneg_right (by linarith) hξ_pos.le

private lemma fourier_pairing_oneDJacobiEigenfun_eq_Ioi (k l : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : ℝ, (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ)) =
      (1 + ((-1 : ℝ) ^ (k + l) : ℂ)) *
        ((-Complex.I) ^ k * Complex.I ^ l *
          (((2 : ℝ) ^ s * (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
            (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
            ∫ r in Ioi (0 : ℝ),
              Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
                Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) / r : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun ξ ↦ (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
    (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
      star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ))
  have hint := integrable_rpow_abs_mul_fourier_oneDJacobiEigenfun k l hs
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm (mem_Iio.mp hx1) (mem_Ioi.mp hx2)
  rw [← setIntegral_univ, Measure.restrict_congr_set compl_zero_ae_eq_univ_real.symm,
    ← Set.Iio_union_Ioi,
    setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  let G_pos : ℝ → ℝ := fun r ↦ (2 : ℝ) ^ s *
    (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
    (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
    (Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
      Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) / r)
  have hIoi : ∫ ξ in Ioi (0 : ℝ), F ξ =
      (-Complex.I) ^ k * Complex.I ^ l * ((∫ r in Ioi (0 : ℝ), G_pos r : ℝ) : ℂ) := by
    have hcongr : ∀ ξ ∈ Ioi (0 : ℝ), F ξ = (-Complex.I) ^ k * Complex.I ^ l * (G_pos ξ : ℂ) := by
      intro ξ hξ
      have hξ0 : 0 < ξ := mem_Ioi.mp hξ
      dsimp only [F]
      rw [fourier_oneDJacobiEigenfun k hs hξ0.ne', fourier_oneDJacobiEigenfun l hs hξ0.ne',
        ite_eq_left hξ0, abs_of_pos hξ0]
      have hst : star ((-Complex.I * 1) ^ l *
          (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
            Real.pi ^ (-s / 2) * ξ ^ (-((1 + s) / 2)) *
            Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * ξ) : ℝ) : ℂ)) =
          Complex.I ^ l * (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
            Real.pi ^ (-s / 2) * ξ ^ (-((1 + s) / 2)) *
            Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * ξ) : ℝ) : ℂ) := by
        rw [star_mul, star_pow, mul_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
          Complex.conj_ofReal, mul_comm]
      rw [hst]
      calc (((2 * Real.pi * ξ) ^ s : ℝ) : ℂ) * ((-Complex.I * 1) ^ k *
            (((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
              ξ ^ (-((1 + s) / 2)) *
              Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * ξ) : ℝ) : ℂ) *
            (Complex.I ^ l * (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
              Real.pi ^ (-s / 2) * ξ ^ (-((1 + s) / 2)) *
              Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * ξ) : ℝ) : ℂ)))
          = (-Complex.I) ^ k * Complex.I ^ l *
              (((2 * Real.pi * ξ) ^ s *
                ((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
                  ξ ^ (-((1 + s) / 2)) *
                  Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * ξ)) *
                ((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) * Real.pi ^ (-s / 2) *
                  ξ ^ (-((1 + s) / 2)) *
                  Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * ξ)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = _ := by rw [rpow_mul_fourier_coeff_prod hξ0 k l]
    have hofreal : ∫ a in Ioi (0 : ℝ), ((G_pos a : ℝ) : ℂ) =
        ((∫ r in Ioi (0 : ℝ), G_pos r : ℝ) : ℂ) := integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hofreal]
  have hIio : ∫ ξ in Iio (0 : ℝ), F ξ =
      ((-1 : ℝ) ^ (k + l) : ℂ) * ((-Complex.I) ^ k * Complex.I ^ l *
        ((∫ r in Ioi (0 : ℝ), G_pos r : ℝ) : ℂ)) := by
    have hcongr : ∀ ξ ∈ Iio (0 : ℝ), F ξ =
        ((-1 : ℝ) ^ (k + l) : ℂ) * ((-Complex.I) ^ k * Complex.I ^ l * (G_pos (-ξ) : ℂ)) := by
      intro ξ hξ
      have hξ0 : ξ < 0 := mem_Iio.mp hξ
      have hneg0 : 0 < -ξ := neg_pos.mpr hξ0
      dsimp only [F]
      rw [fourier_oneDJacobiEigenfun k hs hξ0.ne, fourier_oneDJacobiEigenfun l hs hξ0.ne,
        ite_eq_right (not_lt.mpr hξ0.le), abs_of_neg hξ0]
      have hst : star ((-Complex.I * -1) ^ l *
          (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
            Real.pi ^ (-s / 2) * (-ξ) ^ (-((1 + s) / 2)) *
            Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * (-ξ)) : ℝ) : ℂ)) =
          (-Complex.I) ^ l * (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
            Real.pi ^ (-s / 2) * (-ξ) ^ (-((1 + s) / 2)) *
            Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * (-ξ)) : ℝ) : ℂ) := by
        rw [star_mul, star_pow, show -Complex.I * -1 = Complex.I by ring, Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal, mul_comm]
      rw [hst]
      have hphase : Complex.I ^ k * (-Complex.I) ^ l =
          ((-1 : ℝ) ^ (k + l) : ℂ) * ((-Complex.I) ^ k * Complex.I ^ l) := by
        rw [show Complex.I = (-1 : ℂ) * (-Complex.I) by ring, mul_pow, pow_add]
        push_cast; ring
      rw [show -Complex.I * -1 = Complex.I by ring]
      calc (((2 * Real.pi * (-ξ)) ^ s : ℝ) : ℂ) * (Complex.I ^ k *
            (((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
              (-ξ) ^ (-((1 + s) / 2)) *
              Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * (-ξ)) : ℝ) : ℂ) *
            ((-Complex.I) ^ l * (((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
              Real.pi ^ (-s / 2) * (-ξ) ^ (-((1 + s) / 2)) *
              Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * (-ξ)) : ℝ) : ℂ)))
          = (Complex.I ^ k * (-Complex.I) ^ l) *
              (((2 * Real.pi * (-ξ)) ^ s *
                ((Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) * Real.pi ^ (-s / 2) *
                  (-ξ) ^ (-((1 + s) / 2)) *
                  Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * (-ξ))) *
                ((Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) * Real.pi ^ (-s / 2) *
                  (-ξ) ^ (-((1 + s) / 2)) *
                  Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * (-ξ))) : ℝ) : ℂ) := by
            push_cast; ring
        _ = _ := by rw [hphase, rpow_mul_fourier_coeff_prod hneg0 k l]; ring
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext ξ; simp
    have hofreal : ∫ a in Ioi (0 : ℝ), ((G_pos a : ℝ) : ℂ) =
        ((∫ r in Ioi (0 : ℝ), G_pos r : ℝ) : ℂ) := integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Iio hcongr]
    simp_rw [integral_const_mul]
    congr 2
    rw [← hpre, hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun r : ℝ ↦ (G_pos r : ℂ)) (Ioi 0), hofreal]
  rw [hIio, hIoi]
  have hG_int : ∫ r in Ioi (0 : ℝ), G_pos r =
      (2 : ℝ) ^ s * (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) *
        (Real.Gamma (s / 2 + (l : ℝ) + 1) / (l ! : ℝ)) *
        ∫ r in Ioi (0 : ℝ),
          Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
            Real.besselJ ((1 + s) / 2 + (l : ℝ)) (2 * Real.pi * r) / r := by
    dsimp only [G_pos]; rw [integral_const_mul]
  rw [hG_int]
  ring

/-- **One-dimensional Mao–Chen–Shen spectral orthogonality** for distinct degrees `k ≠ l`
(`0 < s`):
`∫ ξ, (2π |ξ|)^s * 𝓕 J_k^{s/2}(ξ) * star (𝓕 J_l^{s/2}(ξ)) = 0`. -/
theorem fourier_pairing_oneDJacobiEigenfun_eq_zero {k l : ℕ} (hkl : k ≠ l) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : ℝ, (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ)) = 0 := by
  rw [fourier_pairing_oneDJacobiEigenfun_eq_Ioi k l hs]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases Nat.even_or_odd l with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmq : m ≠ q := fun h ↦ hkl (by subst h; rfl)
    have hrew : ∀ r ∈ Ioi (0 : ℝ),
        Real.besselJ ((1 + s) / 2 + (((m + m : ℕ) : ℝ))) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + (((q + q : ℕ) : ℝ))) (2 * Real.pi * r) / r =
        (2 * Real.pi) * (Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + 2 * (q : ℝ)) (2 * Real.pi * r) / (2 * Real.pi * r)) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      push_cast
      have hm2 : (1 + s) / 2 + ((m : ℝ) + (m : ℝ)) = (1 + s) / 2 + 2 * (m : ℝ) := by ring
      have hq2 : (1 + s) / 2 + ((q : ℝ) + (q : ℝ)) = (1 + s) / 2 + 2 * (q : ℝ) := by ring
      rw [hm2, hq2]; field_simp [Real.pi_ne_zero, hr0.ne']
    have hzero : ∫ r in Ioi (0 : ℝ),
        Real.besselJ ((1 + s) / 2 + (((m + m : ℕ) : ℝ))) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + (((q + q : ℕ) : ℝ))) (2 * Real.pi * r) / r = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
          (fun w : ℝ ↦ Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) w *
            Real.besselJ ((1 + s) / 2 + 2 * (q : ℝ)) w / w),
        (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2) m q).2,
        ite_eq_right hmq]
    rw [hzero]; simp
  · have hodd : (-1 : ℝ) ^ ((m + m) + (2 * q + 1)) = -1 := by
      rw [show (m + m) + (2 * q + 1) = 2 * (m + q) + 1 by omega, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [← Complex.ofReal_pow, hodd]; push_cast; ring
  · have hodd : (-1 : ℝ) ^ ((2 * m + 1) + (q + q)) = -1 := by
      rw [show (2 * m + 1) + (q + q) = 2 * (m + q) + 1 by omega, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [← Complex.ofReal_pow, hodd]; push_cast; ring
  · have hmq : m ≠ q := fun h ↦ hkl (by subst h; rfl)
    have hrew : ∀ r ∈ Ioi (0 : ℝ),
        Real.besselJ ((1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ))) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + (((2 * q + 1 : ℕ) : ℝ))) (2 * Real.pi * r) / r =
        (2 * Real.pi) * (Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + 1 + 2 * (q : ℝ)) (2 * Real.pi * r) /
          (2 * Real.pi * r)) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hm2 : (1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ)) = (1 + s) / 2 + 1 + 2 * (m : ℝ) := by
        push_cast; ring
      have hq2 : (1 + s) / 2 + (((2 * q + 1 : ℕ) : ℝ)) = (1 + s) / 2 + 1 + 2 * (q : ℝ) := by
        push_cast; ring
      rw [hm2, hq2]; field_simp [Real.pi_ne_zero, hr0.ne']
    have hzero : ∫ r in Ioi (0 : ℝ),
        Real.besselJ ((1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ))) (2 * Real.pi * r) *
          Real.besselJ ((1 + s) / 2 + (((2 * q + 1 : ℕ) : ℝ))) (2 * Real.pi * r) / r = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
          (fun w : ℝ ↦ Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) w *
            Real.besselJ ((1 + s) / 2 + 1 + 2 * (q : ℝ)) w / w),
        (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2 + 1) m q).2,
        ite_eq_right hmq]
    rw [hzero]; simp

/-- **One-dimensional Mao–Chen–Shen closed-form diagonal spectral norm** (`k = l`, `0 < s`):
`∫ ξ, (2π |ξ|)^s * |𝓕 J_k^{s/2}(ξ)|^2 = (2^{s + 1} / (2k + s + 1)) * (Γ(s/2 + k + 1) / k!)^2`. -/
theorem fourier_pairing_oneDJacobiEigenfun_sq (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : ℝ, (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ)) =
      (((2 : ℝ) ^ (s + 1) / (2 * (k : ℝ) + s + 1) *
        (Real.Gamma (s / 2 + (k : ℝ) + 1) / (k ! : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [fourier_pairing_oneDJacobiEigenfun_eq_Ioi k k hs]
  have heven : (-1 : ℝ) ^ (k + k) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hphase : (-Complex.I) ^ k * Complex.I ^ k = 1 := by
    rw [← mul_pow,
      show -Complex.I * Complex.I = 1 by
        calc -Complex.I * Complex.I = -(Complex.I ^ 2) := by ring
          _ = -(-1) := by rw [Complex.I_sq]
          _ = 1 := by norm_num, one_pow]
  rw [← Complex.ofReal_pow, heven, hphase, one_mul,
    show (1 + ((1 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
  congr 1
  have hval : ∫ r in Ioi (0 : ℝ),
      Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) *
        Real.besselJ ((1 + s) / 2 + (k : ℝ)) (2 * Real.pi * r) / r =
      (2 * (k : ℝ) + s + 1)⁻¹ := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hrew : ∀ r ∈ Ioi (0 : ℝ),
          Real.besselJ ((1 + s) / 2 + (((m + m : ℕ) : ℝ))) (2 * Real.pi * r) *
            Real.besselJ ((1 + s) / 2 + (((m + m : ℕ) : ℝ))) (2 * Real.pi * r) / r =
          (2 * Real.pi) * (Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) (2 * Real.pi * r) *
            Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) (2 * Real.pi * r) / (2 * Real.pi * r)) := by
        intro r hr
        have hr0 : 0 < r := mem_Ioi.mp hr
        push_cast
        have hm2 : (1 + s) / 2 + ((m : ℝ) + (m : ℝ)) = (1 + s) / 2 + 2 * (m : ℝ) := by ring
        rw [hm2]; field_simp [Real.pi_ne_zero, hr0.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
          (fun w : ℝ ↦ Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) w *
            Real.besselJ ((1 + s) / 2 + 2 * (m : ℝ)) w / w),
        (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2) m m).2,
        ite_eq_left rfl]
      congr 1; push_cast; ring
    · have hrew : ∀ r ∈ Ioi (0 : ℝ),
          Real.besselJ ((1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ))) (2 * Real.pi * r) *
            Real.besselJ ((1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ))) (2 * Real.pi * r) / r =
          (2 * Real.pi) * (Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) (2 * Real.pi * r) *
            Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) (2 * Real.pi * r) /
            (2 * Real.pi * r)) := by
        intro r hr
        have hr0 : 0 < r := mem_Ioi.mp hr
        have hm2 : (1 + s) / 2 + (((2 * m + 1 : ℕ) : ℝ)) = (1 + s) / 2 + 1 + 2 * (m : ℝ) := by
          push_cast; ring
        rw [hm2]; field_simp [Real.pi_ne_zero, hr0.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        setIntegral_Ioi_comp_mul_left (by positivity : 0 < 2 * Real.pi)
          (fun w : ℝ ↦ Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) w *
            Real.besselJ ((1 + s) / 2 + 1 + 2 * (m : ℝ)) w / w),
        (integral_besselJ_mul_div_self (by linarith : 0 < (1 + s) / 2 + 1) m m).2,
        ite_eq_left rfl]
      congr 1; push_cast; ring
  rw [hval, Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- **One-dimensional Mao–Chen–Shen spectral eigenvalue pairing** (`0 < s`, `k, l : ℕ`):
`∫ ξ, (2π |ξ|)^s * 𝓕 J_k^{s/2}(ξ) * star (𝓕 J_l^{s/2}(ξ))` equals
`λ_k^{(s)} * ∫ t in (-1)..1, J_l^{s/2}(t) * P_k^{(s/2, s/2)}(t)`. -/
theorem fourier_pairing_oneDJacobiEigenfun_eq (k l : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ξ : ℝ, (((2 * Real.pi * |ξ|) ^ s : ℝ) : ℂ) *
        (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun k s t : ℂ)) ξ *
          star (𝓕 (fun t : ℝ ↦ (oneDJacobiEigenfun l s t : ℂ)) ξ)) =
      ((oneDJacobiEigenvalue k s *
        ∫ t in (-1 : ℝ)..1,
          oneDJacobiEigenfun l s t *
            (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t : ℝ) : ℂ) := by
  have hint_eq : ∫ t in (-1 : ℝ)..1,
      oneDJacobiEigenfun l s t * (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t =
      ∫ t in (-1 : ℝ)..1, (1 - t) ^ (s / 2) * (1 + t) ^ (s / 2) *
        (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) l).eval t *
        (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := mem_Ioo.mp ht
    have habs : |t| < 1 := abs_lt.mpr ⟨ht1, ht2⟩
    have h1t : 0 ≤ 1 - t := by linarith
    have h1pt : 0 ≤ 1 + t := by linarith
    rw [oneDJacobiEigenfun_apply_of_abs_lt habs,
      show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1t h1pt]
  rcases eq_or_ne k l with rfl | hkl
  · rw [fourier_pairing_oneDJacobiEigenfun_sq k hs]
    congr 1
    rw [oneDJacobiEigenvalue_def, hint_eq]
    have heq : (fun t : ℝ ↦ (1 - t) ^ (s / 2) * (1 + t) ^ (s / 2) *
        (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t *
        (Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t) =
        fun t : ℝ ↦ (1 - t) ^ (s / 2) * (1 + t) ^ (s / 2) *
          ((Polynomial.jacobiPoly ℝ (s / 2) (s / 2) k).eval t) ^ 2 := by
      ext t; ring
    rw [heq, integral_jacobiPoly_sq (α := s / 2) (β := s / 2) (by linarith) (by linarith) k
      (Or.inr (by linarith))]
    have hΓk_ne : Real.Gamma ((k : ℝ) + s + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hden_ne : (2 : ℝ) * (k : ℝ) + s + 1 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [show s / 2 + s / 2 + 1 = s + 1 by ring,
      show 2 * (k : ℝ) + s / 2 + s / 2 + 1 = 2 * (k : ℝ) + s + 1 by ring,
      show (k : ℝ) + s / 2 + 1 = s / 2 + (k : ℝ) + 1 by ring,
      show (k : ℝ) + s / 2 + s / 2 + 1 = (k : ℝ) + s + 1 by ring]
    field_simp [hΓk_ne, hden_ne, hfac_ne]
  · rw [fourier_pairing_oneDJacobiEigenfun_eq_zero hkl hs, hint_eq,
      integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hkl.symm,
      mul_zero, Complex.ofReal_zero]

end OneDimSpectral

end TauCeti.RealFracSobolev

end
