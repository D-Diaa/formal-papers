module

public import PaperLib.Analysis.ODE.HopfBifurcation
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.SpectralInstabilityExt
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cubic Routh–Hurwitz Instability and Liu's Cubic Hopf Bifurcation Criterion

This module proves the complementary instability half of the cubic Routh–Hurwitz criterion and
**Liu's (1994) algebraic cubic Hopf bifurcation criterion** under standard Lean axioms, without
solving for complex eigenvalues explicitly:

1. **Cubic Routh–Hurwitz instability**: whenever `a₁ * a₂ < a₃`, the real monic cubic
   `X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` possesses a complex root with strictly positive real
   part (`Polynomial.exists_re_pos_of_cubic_routh_neg`,
   `Matrix.exists_re_pos_of_charpoly_cubic_routh_neg`), immediately obstructing Lyapunov and local
   asymptotic stability for `C¹` three-dimensional systems
   (`ODE.not_isLyapunovStable_of_contDiffAt_matrix_cubic_routh_neg`,
   `ODE.not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_cubic_routh_neg`).
2. **Cubic Hopf algebraic identities**: at the Routh–Hurwitz boundary `a₁ * a₂ - a₃ = 0` with
   `a₁ > 0` and `a₂ > 0`, the cubic factors as `(X + C a₁) * (X ^ 2 + C a₂)`, making `i √a₂` a
   simple, integer-non-resonant characteristic root whose real-part crossing speed along a
   differentiable coefficient curve `(c₁, c₂, c₃)` satisfies
   `Re(λ'(μ₀)) = -(c₁ c₂ - c₃)'(μ₀) / (2 * (c₁(μ₀)² + c₂(μ₀)))`
   (`Polynomial.cubic_hopf_factor`, `Polynomial.aeval_cubic_hopf_root`,
   `Polynomial.aeval_derivative_cubic_hopf_ne_zero`, `Polynomial.aeval_cubic_hopf_nonresonant`,
   `ODE.cubic_hopf_crossing_speed_re`).
3. **Liu's (1994) cubic Hopf bifurcation criterion**: both for higher-dimensional systems whose
   Jacobian characteristic polynomial factors into a cubic times a continuous Hurwitz-stable
   cofactor `(B μ).charpoly` (`ODE.exists_hopf_periodicOrbit_branch_cubic_mul_hurwitz`) and directly
   for three-dimensional systems (`ODE.exists_hopf_periodicOrbit_branch_cubic`).
4. **Non-vacuity and sharpness witnesses**: a companion-form cubic oscillator exhibiting a `C^∞`
   periodic-orbit branch with limit period `2π` (`ODE.cubicHopfCompanionField`,
   `ODE.exists_hopf_periodicOrbit_branch_cubicHopfCompanion`), and a non-transverse 3D dissipative
   oscillator satisfying `c₁ = c₂ = c₃ = 1 > 0` and `Δ = 0` while failing only `Δ'(0) ≠ 0` and
   admitting no nonzero periodic orbits (`ODE.cubicHopfNonTransverseField`,
   `ODE.cubicHopfNonTransverseField_sharpness`).

## Main declarations

- `Polynomial.exists_re_pos_of_cubic_routh_neg`,
  `Matrix.exists_re_pos_of_charpoly_cubic_routh_neg`,
  `ODE.not_isLyapunovStable_of_contDiffAt_matrix_cubic_routh_neg`,
  `ODE.not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_cubic_routh_neg`.
- `Polynomial.cubic_hopf_factor`, `Polynomial.aeval_cubic_hopf_root`,
  `Polynomial.aeval_derivative_cubic_hopf_ne_zero`, `Polynomial.aeval_cubic_hopf_nonresonant`,
  `ODE.cubic_hopf_crossing_speed_re`.
- `ODE.exists_hopf_periodicOrbit_branch_cubic_mul_hurwitz`,
  `ODE.exists_hopf_periodicOrbit_branch_cubic`.
- `ODE.cubicHopfCompanionField`, `ODE.cubicHopfCompanionField_def`,
  `ODE.cubicHopfCompanionField_zero_coord`, `ODE.cubicHopfCompanionField_one_coord`,
  `ODE.cubicHopfCompanionField_two_coord`,
  `ODE.exists_hopf_periodicOrbit_branch_cubicHopfCompanion`,
  `ODE.cubicHopfNonTransverseField`, `ODE.cubicHopfNonTransverseField_def`,
  `ODE.cubicHopfNonTransverseField_zero_coord`, `ODE.cubicHopfNonTransverseField_one_coord`,
  `ODE.cubicHopfNonTransverseField_two_coord`, `ODE.cubicHopfNonTransverseField_sharpness`.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Cubic Routh–Hurwitz Instability -/

section CubicRouthInstability

private lemma aeval_cubic_eq (a₁ a₂ a₃ : ℝ) (z : ℂ) :
    aeval z (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) =
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) := by
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl

private lemma exists_quadratic_root_re_pos_of_neg_const {p q : ℝ} (hq : q < 0) :
    ∃ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ∧ 0 < z.re := by
  set d : ℝ := p ^ 2 - 4 * q
  have hd : 0 < d := by nlinarith [sq_nonneg p]
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  set x : ℝ := (-p + Real.sqrt d) / 2
  have hx_pos : 0 < x := by
    have hlt : p < Real.sqrt d := by
      by_contra h
      push Not at h
      nlinarith [Real.sqrt_nonneg d, hsq]
    dsimp [x]; linarith
  have hx_root : x ^ 2 + p * x + q = 0 := by
    dsimp [x]; linear_combination hsq / 4
  refine ⟨(x : ℂ), ?_, by simpa only [Complex.ofReal_re] using hx_pos⟩
  exact_mod_cast hx_root

private lemma exists_quadratic_root_re_pos_of_neg_linear {p q : ℝ} (hp : p < 0) :
    ∃ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ∧ 0 < z.re := by
  set d : ℝ := p ^ 2 - 4 * q
  by_cases hd : 0 ≤ d
  · have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    set x : ℝ := (-p + Real.sqrt d) / 2
    have hx_pos : 0 < x := by dsimp [x]; linarith [Real.sqrt_nonneg d]
    have hx_root : x ^ 2 + p * x + q = 0 := by
      dsimp [x]; linear_combination hsq / 4
    refine ⟨(x : ℂ), ?_, by simpa only [Complex.ofReal_re] using hx_pos⟩
    exact_mod_cast hx_root
  · push Not at hd
    have hpos : 0 < 4 * q - p ^ 2 := by dsimp [d] at hd; linarith
    have hsq : Real.sqrt (4 * q - p ^ 2) ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt hpos.le
    set y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
    let z : ℂ := ⟨-p / 2, y⟩
    refine ⟨z, ?_, by change 0 < -p / 2; linarith⟩
    apply Complex.ext
    · simp only [z, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      dsimp [y]
      linear_combination -hsq / 4
    · simp only [z, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      ring

namespace Polynomial

/-- **Cubic Routh–Hurwitz instability**: if `a₁ * a₂ < a₃`, then the real monic cubic
`X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` has a complex root with strictly positive real part. -/
theorem exists_re_pos_of_cubic_routh_neg {a₁ a₂ a₃ : ℝ} (hrouth : a₁ * a₂ < a₃) :
    ∃ z : ℂ, aeval z (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) = 0 ∧ 0 < z.re := by
  obtain ⟨r, hr⟩ := exists_real_root_of_cubic a₁ a₂ a₃
  have hrC : (r : ℂ) ^ 3 + (a₁ : ℂ) * (r : ℂ) ^ 2 + (a₂ : ℂ) * (r : ℂ) + (a₃ : ℂ) = 0 := by
    exact_mod_cast hr
  by_cases hr_pos : 0 < r
  · exact ⟨(r : ℂ), by rw [aeval_cubic_eq]; exact hrC, by simpa only [Complex.ofReal_re]⟩
  · push Not at hr_pos
    set s : ℝ := -r
    set p : ℝ := a₁ + r
    set q : ℝ := a₂ + r * (a₁ + r)
    have hs : 0 ≤ s := neg_nonneg.mpr hr_pos
    have hfac (z : ℂ) :
        aeval z (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) =
          (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
      rw [aeval_cubic_eq]
      simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using cubic_factor_of_root hrC z
    have ha₁_eq : a₁ = s + p := by dsimp [s, p]; ring
    have ha₂_eq : a₂ = q + s * p := by dsimp [s, p, q]; ring
    have ha₃_eq : a₃ = s * q := by dsimp [s, q]; linear_combination hr
    have hrouth_eq : a₁ * a₂ - a₃ = p * (s ^ 2 + a₂) := by
      rw [ha₁_eq, ha₂_eq, ha₃_eq]; ring
    by_cases hq : q < 0
    · obtain ⟨z, hz, hre⟩ := exists_quadratic_root_re_pos_of_neg_const hq
      exact ⟨z, by rw [hfac z, hz, mul_zero], hre⟩
    · push Not at hq
      by_cases hp : p < 0
      · obtain ⟨z, hz, hre⟩ := exists_quadratic_root_re_pos_of_neg_linear hp
        exact ⟨z, by rw [hfac z, hz, mul_zero], hre⟩
      · push Not at hp
        have ha₂_nonneg : 0 ≤ a₂ := by rw [ha₂_eq]; nlinarith
        have hnonneg : 0 ≤ a₁ * a₂ - a₃ := by
          rw [hrouth_eq]; nlinarith [sq_nonneg s]
        linarith

end Polynomial

namespace Matrix

/-- If a `3 × 3` real matrix `M` has characteristic polynomial
`X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` with `a₁ * a₂ < a₃`, then `M` has a complex eigenvalue
with strictly positive real part. -/
theorem exists_re_pos_of_charpoly_cubic_routh_neg {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ a₃ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) (hrouth : a₁ * a₂ < a₃) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re := by
  rw [hchar]
  exact Polynomial.exists_re_pos_of_cubic_routh_neg hrouth

end Matrix

namespace ODE

/-- **Cubic Routh–Hurwitz nonlinear Lyapunov instability**: a `C¹` equilibrium in `Fin 3 → ℝ` whose
Jacobian characteristic polynomial `X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` satisfies
`a₁ * a₂ < a₃` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_cubic_routh_neg
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ a₂ a₃ : ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hchar : J.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) (hrouth : a₁ * a₂ < a₃) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_contDiffAt_matrix_re_pos hf0 hf_c1 hf'
    (Matrix.exists_re_pos_of_charpoly_cubic_routh_neg hchar hrouth)

/-- **Cubic Routh–Hurwitz obstruction to local asymptotic stability**: a `C¹` equilibrium in
`Fin 3 → ℝ` whose Jacobian characteristic polynomial satisfies `a₁ * a₂ < a₃` is not locally
asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_cubic_routh_neg
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ a₂ a₃ : ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hchar : J.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) (hrouth : a₁ * a₂ < a₃) :
    ¬ IsLocallyAsymptoticallyStable f x₀ :=
  not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_exists_re_pos hf0 hf_c1 hf'
    (Matrix.exists_re_pos_of_charpoly_cubic_routh_neg hchar hrouth)

end ODE

end CubicRouthInstability

/-! ### 2. Cubic Hopf Algebraic Identities -/

section CubicHopfAlgebra

namespace Polynomial

/-- **Cubic Hopf factorization**: at the Routh–Hurwitz boundary `a₁ * a₂ - a₃ = 0`,
`X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` factors as `(X + C a₁) * (X ^ 2 + C a₂)`. -/
theorem cubic_hopf_factor {a₁ a₂ a₃ : ℝ} (hhopf : a₁ * a₂ - a₃ = 0) :
    X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ = (X + C a₁) * (X ^ 2 + C a₂) := by
  have ha₃ : a₃ = a₁ * a₂ := by linarith
  rw [ha₃, map_mul]
  ring

/-- At the cubic Hopf boundary `a₁ * a₂ - a₃ = 0` with `0 ≤ a₂`, `i √a₂` is a root of
`X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃`. -/
theorem aeval_cubic_hopf_root {a₁ a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) (hhopf : a₁ * a₂ - a₃ = 0) :
    aeval (Complex.I * Real.sqrt a₂) (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) = 0 := by
  rw [cubic_hopf_factor hhopf, map_mul]
  have hsq : aeval (Complex.I * Real.sqrt a₂) (X ^ 2 + C a₂) = 0 := by
    simp only [map_add, map_pow, aeval_X, aeval_C, mul_pow, Complex.I_sq]
    change -1 * ((Real.sqrt a₂ : ℂ) ^ 2) + (a₂ : ℂ) = 0
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha₂]
    ring
  rw [hsq, mul_zero]

private lemma aeval_derivative_cubic_eq {a₁ a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) :
    aeval (Complex.I * Real.sqrt a₂)
      (derivative (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃)) =
      ((-2 * a₂ : ℝ) : ℂ) + Complex.I * ((2 * a₁ * Real.sqrt a₂ : ℝ) : ℂ) := by
  have hderiv : derivative (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) =
      3 * X ^ 2 + 2 * C a₁ * X + C a₂ := by
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, derivative_X, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  rw [hderiv]
  simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, mul_pow, Complex.I_sq]
  change (3 : ℂ) * (-1 * ((Real.sqrt a₂ : ℂ) ^ 2)) +
    2 * (a₁ : ℂ) * (Complex.I * (Real.sqrt a₂ : ℂ)) + (a₂ : ℂ) = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt ha₂]
  push_cast
  ring

/-- Whenever `0 < a₂`, the derivative of `X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` does not vanish
at `i √a₂` (its real part is `-2 * a₂ < 0`). -/
theorem aeval_derivative_cubic_hopf_ne_zero {a₁ a₂ a₃ : ℝ} (ha₂ : 0 < a₂) :
    aeval (Complex.I * Real.sqrt a₂)
      (derivative (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃)) ≠ 0 := by
  intro h0
  rw [aeval_derivative_cubic_eq ha₂.le] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
  linarith

/-- **Cubic Hopf non-resonance**: if `0 < a₁`, `0 < a₂`, and `a₁ * a₂ - a₃ = 0`, then
`i m √a₂` is not a root of `X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃` for any integer
`m ∉ {1, -1}`. -/
theorem aeval_cubic_hopf_nonresonant {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hhopf : a₁ * a₂ - a₃ = 0) {m : ℤ} (hm1 : m ≠ 1) (hm_1 : m ≠ -1) :
    aeval (Complex.I * (m : ℂ) * Real.sqrt a₂)
      (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) ≠ 0 := by
  rw [cubic_hopf_factor hhopf, map_mul]
  refine mul_ne_zero ?_ ?_
  · intro h0
    have hre := congrArg Complex.re h0
    have hlin : (aeval (Complex.I * (m : ℂ) * Real.sqrt a₂) (X + C a₁)).re = a₁ := by
      have hcast : Complex.I * (m : ℂ) * (Real.sqrt a₂ : ℂ) =
          Complex.I * (((m : ℝ) * Real.sqrt a₂ : ℝ) : ℂ) := by push_cast; ring
      simp only [map_add, aeval_X, aeval_C]
      change (Complex.I * (m : ℂ) * (Real.sqrt a₂ : ℂ) + (a₁ : ℂ)).re = a₁
      rw [hcast]
      simp
    rw [hlin, Complex.zero_re] at hre
    linarith
  · intro h0
    have hquad : aeval (Complex.I * (m : ℂ) * Real.sqrt a₂) (X ^ 2 + C a₂) =
        (((1 - (m : ℝ) ^ 2) * a₂ : ℝ) : ℂ) := by
      simp only [map_add, map_pow, aeval_X, aeval_C, mul_pow, Complex.I_sq]
      change (-1) * (m : ℂ) ^ 2 * ((Real.sqrt a₂ : ℂ) ^ 2) + (a₂ : ℂ) = _
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha₂.le]
      push_cast
      ring
    rw [hquad] at h0
    have hreal : (1 - (m : ℝ) ^ 2) * a₂ = 0 := Complex.ofReal_eq_zero.mp h0
    have hsqR : (m : ℝ) ^ 2 = 1 := by
      have h1 := (mul_eq_zero.mp hreal).resolve_right ha₂.ne'
      linarith
    have hsqZ : m ^ 2 = 1 := by exact_mod_cast hsqR
    rcases sq_eq_one_iff.mp hsqZ with rfl | rfl <;> contradiction

end Polynomial

namespace ODE

/-- **Cubic Hopf crossing-speed formula**: along a differentiable coefficient curve `(c₁, c₂, c₃)`
with `c₁ μ₀ > 0`, `c₃ μ₀ > 0`, and `c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0`, the real part of the
characteristic-polynomial crossing speed at `i √(c₂ μ₀)` equals
`-(deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀) / (2 * (c₁ μ₀ ^ 2 + c₂ μ₀))`. -/
theorem cubic_hopf_crossing_speed_re {c₁ c₂ c₃ : ℝ → ℝ} {μ₀ : ℝ}
    (hc₁ : DifferentiableAt ℝ c₁ μ₀) (hc₂ : DifferentiableAt ℝ c₂ μ₀)
    (hc₃ : DifferentiableAt ℝ c₃ μ₀) (hpos₁ : 0 < c₁ μ₀) (hpos₃ : 0 < c₃ μ₀)
    (hhopf : c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0) :
    (-(deriv (fun μ ↦ Polynomial.aeval (Complex.I * Real.sqrt (c₂ μ₀))
        (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ))) μ₀) /
      Polynomial.aeval (Complex.I * Real.sqrt (c₂ μ₀))
        (Polynomial.derivative
          (X ^ 3 + C (c₁ μ₀) * X ^ 2 + C (c₂ μ₀) * X + C (c₃ μ₀)))).re =
      -(deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀) / (2 * (c₁ μ₀ ^ 2 + c₂ μ₀)) := by
  set a₁ : ℝ := c₁ μ₀
  set a₂ : ℝ := c₂ μ₀
  set a₃ : ℝ := c₃ μ₀
  set d₁ : ℝ := deriv c₁ μ₀
  set d₂ : ℝ := deriv c₂ μ₀
  set d₃ : ℝ := deriv c₃ μ₀
  set ω₀ : ℝ := Real.sqrt a₂
  have ha₂ : 0 < a₂ := by nlinarith
  have hω_sq : ω₀ ^ 2 = a₂ := Real.sq_sqrt ha₂.le
  have hωC_sq : (ω₀ : ℂ) ^ 2 = (a₂ : ℂ) := by exact_mod_cast hω_sq
  have hfun : (fun μ ↦ Polynomial.aeval (Complex.I * ω₀)
      (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ))) =
      fun μ ↦ (-(Complex.I * (ω₀ : ℂ) ^ 3)) + (-(a₂ : ℂ)) * (c₁ μ : ℂ) +
        (Complex.I * (ω₀ : ℂ)) * (c₂ μ : ℂ) + (c₃ μ : ℂ) := by
    ext μ
    rw [aeval_cubic_eq]
    have hI2 : (Complex.I * (ω₀ : ℂ)) ^ 2 = -(a₂ : ℂ) := by
      rw [mul_pow, Complex.I_sq, hωC_sq]; ring
    have hI3 : (Complex.I * (ω₀ : ℂ)) ^ 3 = -(Complex.I * (ω₀ : ℂ) ^ 3) := by
      rw [mul_pow, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring
    rw [hI3, hI2]; ring
  have hd1 : HasDerivAt (fun μ ↦ (c₁ μ : ℂ)) (d₁ : ℂ) μ₀ := hc₁.hasDerivAt.ofReal_comp
  have hd2 : HasDerivAt (fun μ ↦ (c₂ μ : ℂ)) (d₂ : ℂ) μ₀ := hc₂.hasDerivAt.ofReal_comp
  have hd3 : HasDerivAt (fun μ ↦ (c₃ μ : ℂ)) (d₃ : ℂ) μ₀ := hc₃.hasDerivAt.ofReal_comp
  have hd_num : HasDerivAt
      (fun μ ↦ Polynomial.aeval (Complex.I * ω₀)
        (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ)))
      ((-(a₂ : ℂ)) * (d₁ : ℂ) + (Complex.I * (ω₀ : ℂ)) * (d₂ : ℂ) + (d₃ : ℂ)) μ₀ := by
    rw [hfun]
    have h0 := hasDerivAt_const μ₀ (-(Complex.I * (ω₀ : ℂ) ^ 3))
    exact (((h0.add (hd1.const_mul (-(a₂ : ℂ)))).add
      (hd2.const_mul (Complex.I * (ω₀ : ℂ)))).add hd3).congr_deriv (by ring)
  have hden : Polynomial.aeval (Complex.I * ω₀)
      (Polynomial.derivative (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃)) =
      ((-2 * a₂ : ℝ) : ℂ) + Complex.I * ((2 * a₁ * ω₀ : ℝ) : ℂ) :=
    Polynomial.aeval_derivative_cubic_eq ha₂.le
  have hd_routh : HasDerivAt (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) (d₁ * a₂ + a₁ * d₂ - d₃) μ₀ :=
    (hc₁.hasDerivAt.mul hc₂.hasDerivAt).sub hc₃.hasDerivAt
  rw [hd_num.deriv, hden, hd_routh.deriv, Complex.div_re, Complex.normSq_apply]
  have hnum_re :
      (-((-(a₂ : ℂ)) * (d₁ : ℂ) + (Complex.I * (ω₀ : ℂ)) * (d₂ : ℂ) + (d₃ : ℂ))).re =
        a₂ * d₁ - d₃ := by
    simp; ring
  have hnum_im :
      (-((-(a₂ : ℂ)) * (d₁ : ℂ) + (Complex.I * (ω₀ : ℂ)) * (d₂ : ℂ) + (d₃ : ℂ))).im =
        -(ω₀ * d₂) := by
    simp
  have hden_re : (((-2 * a₂ : ℝ) : ℂ) + Complex.I * ((2 * a₁ * ω₀ : ℝ) : ℂ)).re = -2 * a₂ := by
    simp
  have hden_im : (((-2 * a₂ : ℝ) : ℂ) + Complex.I * ((2 * a₁ * ω₀ : ℝ) : ℂ)).im =
      2 * a₁ * ω₀ := by
    simp
  rw [hnum_re, hnum_im, hden_re, hden_im, ← add_div]
  have htop : (a₂ * d₁ - d₃) * (-2 * a₂) + -(ω₀ * d₂) * (2 * a₁ * ω₀) =
      -2 * a₂ * (d₁ * a₂ + a₁ * d₂ - d₃) := by
    linear_combination -2 * a₁ * d₂ * hω_sq
  have hbot : (-2 * a₂) * (-2 * a₂) + 2 * a₁ * ω₀ * (2 * a₁ * ω₀) = 4 * a₂ * (a₁ ^ 2 + a₂) := by
    linear_combination 4 * a₁ ^ 2 * hω_sq
  rw [htop, hbot]
  have hdenom_pos : 0 < 2 * (a₁ ^ 2 + a₂) := by positivity
  have hbot_pos : 0 < 4 * a₂ * (a₁ ^ 2 + a₂) := by positivity
  rw [div_eq_div_iff hbot_pos.ne' hdenom_pos.ne']
  ring

end ODE

end CubicHopfAlgebra

/-! ### 3. Liu's (1994) Cubic Hopf Bifurcation Criterion -/

section LiuCubicHopf

namespace ODE

private lemma hasDerivAt_mul_of_eq_zero_of_continuousAt {p q : ℝ → ℂ} {p' : ℂ} {μ₀ : ℝ}
    (hp : HasDerivAt p p' μ₀) (hp0 : p μ₀ = 0) (hq : ContinuousAt q μ₀) :
    HasDerivAt (fun μ ↦ p μ * q μ) (p' * q μ₀) μ₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hp_sl : Tendsto (slope p μ₀) (𝓝[≠] μ₀) (𝓝 p') := hasDerivAt_iff_tendsto_slope.mp hp
  have hq_nhds : Tendsto q (𝓝[≠] μ₀) (𝓝 (q μ₀)) := hq.tendsto.mono_left nhdsWithin_le_nhds
  refine (hp_sl.mul hq_nhds).congr' (Eventually.of_forall fun μ ↦ ?_)
  simp only [slope_def_module, hp0, sub_zero, zero_mul, smul_mul_assoc]

private lemma continuousAt_finset_sum' {α : Type*} (s : Finset α)
    {F : α → ℝ → ℂ} {μ₀ : ℝ} (hF : ∀ a ∈ s, ContinuousAt (F a) μ₀) :
    ContinuousAt (fun μ ↦ ∑ a ∈ s, F a μ) μ₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hfun : (fun μ ↦ ∑ x ∈ insert a s, F x μ) = fun μ ↦ F a μ + ∑ x ∈ s, F x μ :=
      funext fun μ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

private lemma continuousAt_finset_prod' {α : Type*} (s : Finset α)
    {F : α → ℝ → ℂ} {μ₀ : ℝ} (hF : ∀ a ∈ s, ContinuousAt (F a) μ₀) :
    ContinuousAt (fun μ ↦ ∏ a ∈ s, F a μ) μ₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hfun : (fun μ ↦ ∏ x ∈ insert a s, F x μ) = fun μ ↦ F a μ * ∏ x ∈ s, F x μ :=
      funext fun μ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

private lemma continuousAt_aeval_charpoly {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : ℝ → Matrix κ κ ℝ} {μ₀ : ℝ} (hB : ContinuousAt B μ₀) (z : ℂ) :
    ContinuousAt (fun μ ↦ Polynomial.aeval z (B μ).charpoly) μ₀ := by
  have hfun : (fun μ ↦ Polynomial.aeval z (B μ).charpoly) =
      fun μ ↦ ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : κ, ((if σ i = i then z else 0) - ((B μ (σ i) i : ℝ) : ℂ)) := by
    ext μ
    rw [Matrix.charpoly, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : σ i = i
    · simp only [h, ↓reduceIte, Matrix.charmatrix_apply_eq, map_sub, aeval_X, aeval_C]; rfl
    · simp only [h, ↓reduceIte, Matrix.charmatrix_apply_ne _ _ _ h, map_neg, aeval_C, zero_sub]
      rfl
  rw [hfun]
  refine continuousAt_finset_sum' Finset.univ fun σ _ ↦
    continuousAt_const.mul (continuousAt_finset_prod' Finset.univ fun i _ ↦ ?_)
  have hproj : Continuous (fun M : Matrix κ κ ℝ ↦ M (σ i) i) :=
    (continuous_apply i).comp (continuous_apply (σ i) : Continuous fun M : Matrix κ κ ℝ ↦ M (σ i))
  have hentry : ContinuousAt (fun μ ↦ B μ (σ i) i) μ₀ := hproj.continuousAt.comp hB
  exact continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp hentry)

private lemma differentiableAt_aeval_cubic {c₁ c₂ c₃ : ℝ → ℝ} {μ₀ : ℝ}
    (hc₁ : DifferentiableAt ℝ c₁ μ₀) (hc₂ : DifferentiableAt ℝ c₂ μ₀)
    (hc₃ : DifferentiableAt ℝ c₃ μ₀) (z : ℂ) :
    DifferentiableAt ℝ
      (fun μ ↦ Polynomial.aeval z (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ))) μ₀ := by
  have hfun : (fun μ ↦ Polynomial.aeval z (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ))) =
      fun μ ↦ z ^ 3 + (c₁ μ : ℂ) * z ^ 2 + (c₂ μ : ℂ) * z + (c₃ μ : ℂ) :=
    funext fun μ ↦ aeval_cubic_eq (c₁ μ) (c₂ μ) (c₃ μ) z
  rw [hfun]
  exact (((differentiableAt_const (z ^ 3)).add
    ((Complex.ofRealCLM.differentiableAt.comp μ₀ hc₁).mul_const (z ^ 2))).add
    ((Complex.ofRealCLM.differentiableAt.comp μ₀ hc₂).mul_const z)).add
    (Complex.ofRealCLM.differentiableAt.comp μ₀ hc₃)

/-- **Liu's (1994) cubic Hopf bifurcation criterion with a Hurwitz-stable cofactor.**
If the spatial Jacobian `J μ` along a `C^(k+1)` equilibrium curve `xStar` has characteristic
polynomial factoring on `U` as `(X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ)) *
(B μ).charpoly`, where `c₁, c₂, c₃` are differentiable at `μ₀`, `B` is continuous at `μ₀` with
`B μ₀` Hurwitz stable, `c₁ μ₀ > 0`, `c₃ μ₀ > 0`, `c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0`, and
`deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀ ≠ 0`, then a `C^k` branch of genuinely non-constant
periodic orbits bifurcates from `(μ₀, xStar μ₀)` with limit period `2π / √(c₂ μ₀)`. -/
theorem exists_hopf_periodicOrbit_branch_cubic_mul_hurwitz
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Set ℝ} {Ω : Set (ι → ℝ)} {f : ℝ → (ι → ℝ) → (ι → ℝ)} {xStar : ℝ → ι → ℝ}
    {J : ℝ → Matrix ι ι ℝ} {c₁ c₂ c₃ : ℝ → ℝ} {B : ℝ → Matrix κ κ ℝ} {μ₀ : ℝ} {k : ℕ∞}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U) (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hJ : ∀ μ ∈ U, HasFDerivAt (f μ) (LinearMap.toContinuousLinearMap (J μ).mulVecLin) (xStar μ))
    (hchar : ∀ μ ∈ U, (J μ).charpoly =
      (X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ)) * (B μ).charpoly)
    (hc₁ : DifferentiableAt ℝ c₁ μ₀) (hc₂ : DifferentiableAt ℝ c₂ μ₀)
    (hc₃ : DifferentiableAt ℝ c₃ μ₀) (hB_cont : ContinuousAt B μ₀)
    (hB_hurw : (B μ₀).IsHurwitzStable) (hpos₁ : 0 < c₁ μ₀) (hpos₃ : 0 < c₃ μ₀)
    (hhopf : c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0)
    (htrans : deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (u₀ : ι → ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → ι → ℝ)
        (orb : ℝ → ℝ → ι → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / Real.sqrt (c₂ μ₀) ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  have hpos₂ : 0 < c₂ μ₀ := by nlinarith
  have hω₀ : 0 < Real.sqrt (c₂ μ₀) := Real.sqrt_pos.mpr hpos₂
  let P : ℝ → ℝ[X] := fun μ ↦ X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ)
  let z₀ : ℂ := Complex.I * Real.sqrt (c₂ μ₀)
  have hB_imag_ne (m : ℤ) :
      Polynomial.aeval (Complex.I * (m : ℂ) * Real.sqrt (c₂ μ₀)) (B μ₀).charpoly ≠ 0 := by
    intro h0
    have hlt := Matrix.isHurwitzStable_iff.mp hB_hurw _ h0
    have hre0 : (Complex.I * (m : ℂ) * (Real.sqrt (c₂ μ₀) : ℂ)).re = 0 := by
      have hcast : Complex.I * (m : ℂ) * (Real.sqrt (c₂ μ₀) : ℂ) =
          Complex.I * (((m : ℝ) * Real.sqrt (c₂ μ₀) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]; simp
    linarith
  have hB0 : Polynomial.aeval z₀ (B μ₀).charpoly ≠ 0 := by
    simpa [z₀] using hB_imag_ne 1
  have hP0 : Polynomial.aeval z₀ (P μ₀) = 0 :=
    Polynomial.aeval_cubic_hopf_root hpos₂.le hhopf
  have hroot : Polynomial.aeval z₀ (J μ₀).charpoly = 0 := by
    rw [hchar μ₀ hμ₀, map_mul, hP0, zero_mul]
  have hderiv_eq : Polynomial.aeval z₀ (Polynomial.derivative (J μ₀).charpoly) =
      Polynomial.aeval z₀ (Polynomial.derivative (P μ₀)) *
        Polynomial.aeval z₀ (B μ₀).charpoly := by
    rw [hchar μ₀ hμ₀, Polynomial.derivative_mul, map_add, map_mul, map_mul, hP0, zero_mul, add_zero]
  have hsimple : Polynomial.aeval z₀ (Polynomial.derivative (J μ₀).charpoly) ≠ 0 := by
    rw [hderiv_eq]
    exact mul_ne_zero (Polynomial.aeval_derivative_cubic_hopf_ne_zero hpos₂) hB0
  have hnonres (m : ℤ) (hm1 : m ≠ 1) (hm_1 : m ≠ -1) :
      Polynomial.aeval (Complex.I * (m : ℂ) * Real.sqrt (c₂ μ₀)) (J μ₀).charpoly ≠ 0 := by
    rw [hchar μ₀ hμ₀, map_mul]
    exact mul_ne_zero
      (Polynomial.aeval_cubic_hopf_nonresonant hpos₁ hpos₂ hhopf hm1 hm_1) (hB_imag_ne m)
  have htrans_mat :
      (-(deriv (fun μ ↦ Polynomial.aeval z₀ (J μ).charpoly) μ₀) /
        Polynomial.aeval z₀ (Polynomial.derivative (J μ₀).charpoly)).re ≠ 0 := by
    have hP_diff : DifferentiableAt ℝ (fun μ ↦ Polynomial.aeval z₀ (P μ)) μ₀ :=
      differentiableAt_aeval_cubic hc₁ hc₂ hc₃ z₀
    have hprod_hd : HasDerivAt
        (fun μ ↦ Polynomial.aeval z₀ (P μ) * Polynomial.aeval z₀ (B μ).charpoly)
        (deriv (fun μ ↦ Polynomial.aeval z₀ (P μ)) μ₀ *
          Polynomial.aeval z₀ (B μ₀).charpoly) μ₀ :=
      hasDerivAt_mul_of_eq_zero_of_continuousAt hP_diff.hasDerivAt hP0
        (continuousAt_aeval_charpoly hB_cont z₀)
    have hev : (fun μ ↦ Polynomial.aeval z₀ (J μ).charpoly) =ᶠ[𝓝 μ₀]
        fun μ ↦ Polynomial.aeval z₀ (P μ) * Polynomial.aeval z₀ (B μ).charpoly := by
      filter_upwards [hU.mem_nhds hμ₀] with μ hμ
      rw [hchar μ hμ, map_mul]
    have hJ_deriv : deriv (fun μ ↦ Polynomial.aeval z₀ (J μ).charpoly) μ₀ =
        deriv (fun μ ↦ Polynomial.aeval z₀ (P μ)) μ₀ * Polynomial.aeval z₀ (B μ₀).charpoly :=
      (hprod_hd.congr_of_eventuallyEq hev).deriv
    rw [hJ_deriv, hderiv_eq, ← neg_mul, mul_div_mul_right _ _ hB0,
      cubic_hopf_crossing_speed_re hc₁ hc₂ hc₃ hpos₁ hpos₃ hhopf]
    exact div_ne_zero (neg_ne_zero.mpr htrans) (by positivity)
  exact exists_hopf_periodicOrbit_branch_matrix hU hΩ hμ₀ hx₀ hk hω₀ hf hxStar hf_eq hJ
    hroot hsimple hnonres htrans_mat

/-- **Liu's (1994) three-dimensional cubic Hopf bifurcation criterion.**
For a `C^(k+1)` (`1 ≤ k`) family `f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)` whose spatial Jacobian `J μ`
along a `C^(k+1)` equilibrium curve `xStar` has characteristic polynomial
`X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ)` on `U`, if `c₁, c₂, c₃` are differentiable
at `μ₀`, `c₁ μ₀ > 0`, `c₃ μ₀ > 0`, `c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0`, and
`deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀ ≠ 0`, then a `C^k` branch of genuinely non-constant
periodic orbits bifurcates from `(μ₀, xStar μ₀)` with limit period `2π / √(c₂ μ₀)`. -/
theorem exists_hopf_periodicOrbit_branch_cubic
    {U : Set ℝ} {Ω : Set (Fin 3 → ℝ)} {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {xStar : ℝ → Fin 3 → ℝ} {J : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {c₁ c₂ c₃ : ℝ → ℝ} {μ₀ : ℝ} {k : ℕ∞}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U) (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hJ : ∀ μ ∈ U, HasFDerivAt (f μ) (LinearMap.toContinuousLinearMap (J μ).mulVecLin) (xStar μ))
    (hchar : ∀ μ ∈ U, (J μ).charpoly = X ^ 3 + C (c₁ μ) * X ^ 2 + C (c₂ μ) * X + C (c₃ μ))
    (hc₁ : DifferentiableAt ℝ c₁ μ₀) (hc₂ : DifferentiableAt ℝ c₂ μ₀)
    (hc₃ : DifferentiableAt ℝ c₃ μ₀) (hpos₁ : 0 < c₁ μ₀) (hpos₃ : 0 < c₃ μ₀)
    (hhopf : c₁ μ₀ * c₂ μ₀ - c₃ μ₀ = 0)
    (htrans : deriv (fun μ ↦ c₁ μ * c₂ μ - c₃ μ) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (u₀ : Fin 3 → ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → Fin 3 → ℝ)
        (orb : ℝ → ℝ → Fin 3 → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / Real.sqrt (c₂ μ₀) ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  let B : ℝ → Matrix (Fin 0) (Fin 0) ℝ := fun _ ↦ 0
  have hB_hurw : (B μ₀).IsHurwitzStable := Matrix.isHurwitzStable_iff.mpr fun z hz ↦ by
    rw [Matrix.charpoly_isEmpty, map_one] at hz
    exact absurd hz one_ne_zero
  exact exists_hopf_periodicOrbit_branch_cubic_mul_hurwitz hU hΩ hμ₀ hx₀ hk hf hxStar hf_eq hJ
    (fun μ hμ ↦ by rw [hchar μ hμ, Matrix.charpoly_isEmpty, mul_one])
    hc₁ hc₂ hc₃ continuousAt_const hB_hurw hpos₁ hpos₃ hhopf htrans

end ODE

end LiuCubicHopf

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace ODE

/-- Companion-form cubic Hopf vector field on `Fin 3 → ℝ`:
`(x₀, x₁, x₂) ↦ (x₁, x₂, -(1 - μ) x₀ - x₁ - x₂ - x₀³)`. -/
def cubicHopfCompanionField (μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, -(1 - μ) * x 0 - x 1 - x 2 - x 0 ^ 3]

/-- Definitional unfolding of `ODE.cubicHopfCompanionField`. -/
theorem cubicHopfCompanionField_def (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfCompanionField μ x = ![x 1, x 2, -(1 - μ) * x 0 - x 1 - x 2 - x 0 ^ 3] := by
  rw [cubicHopfCompanionField]

/-- Zeroth coordinate of `ODE.cubicHopfCompanionField`. -/
@[simp, grind =]
theorem cubicHopfCompanionField_zero_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfCompanionField μ x 0 = x 1 := by
  simp [cubicHopfCompanionField]

/-- First coordinate of `ODE.cubicHopfCompanionField`. -/
@[simp, grind =]
theorem cubicHopfCompanionField_one_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfCompanionField μ x 1 = x 2 := by
  simp [cubicHopfCompanionField]

/-- Second coordinate of `ODE.cubicHopfCompanionField`. -/
@[simp, grind =]
theorem cubicHopfCompanionField_two_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfCompanionField μ x 2 = -(1 - μ) * x 0 - x 1 - x 2 - x 0 ^ 3 := by
  simp [cubicHopfCompanionField]

private lemma hasFDerivAt_cubicHopfCompanionField_zero (μ : ℝ) :
    HasFDerivAt (cubicHopfCompanionField μ)
      (LinearMap.toContinuousLinearMap
        (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-(1 - μ), -1, -1]]).mulVecLin) 0 := by
  let e₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let e₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hcube : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 ^ 3) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h2 := (e₀.hasFDerivAt (x := 0)).fun_mul (e₀.hasFDerivAt (x := 0))
    have h3 := h2.fun_mul (e₀.hasFDerivAt (x := 0))
    exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [e₀]; ring)).congr_fderiv
      (by ext y; simp [e₀])
  let φ' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![e₁, e₂, (-(1 - μ)) • e₀ - e₁ - e₂]
  have hpi : HasFDerivAt (cubicHopfCompanionField μ) (ContinuousLinearMap.pi φ') 0 :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (e₁.hasFDerivAt (x := 0))
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfCompanionField, e₁])
          |>.congr_fderiv (by ext y; simp [φ', e₁])
      · exact (e₂.hasFDerivAt (x := 0))
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfCompanionField, e₂])
          |>.congr_fderiv (by ext y; simp [φ', e₂])
      · exact (((((e₀.hasFDerivAt (x := 0)).const_mul (-(1 - μ))).sub
            (e₁.hasFDerivAt (x := 0))).sub (e₂.hasFDerivAt (x := 0))).sub hcube)
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfCompanionField, e₀, e₁, e₂])
          |>.congr_fderiv (by ext y; simp [φ', e₀, e₁, e₂])
  exact hpi.congr_fderiv (by
    ext y i
    fin_cases i <;>
      simp [φ', e₀, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)

/-- Positive non-vacuity witness: `ODE.cubicHopfCompanionField` satisfies Liu's three-dimensional
cubic Hopf criterion at `μ₀ = 0` (`c₁ = 1`, `c₂ = 1`, `c₃(μ) = 1 - μ`) and admits a `C^∞` branch
of genuinely non-constant periodic orbits bifurcating from `0` with limit period `2π`. -/
theorem exists_hopf_periodicOrbit_branch_cubicHopfCompanion :
    ∃ (ε₀ : ℝ) (u₀ : Fin 3 → ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → Fin 3 → ℝ)
        (orb : ℝ → ℝ → Fin 3 → ℝ),
      0 < ε₀ ∧ u₀ ≠ 0 ∧ ContDiffOn ℝ ∞ μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ ∞ TBranch (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ ∞ wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = 0 ∧ TBranch 0 = 2 * Real.pi ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀, 0 < TBranch ε ∧ Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = ε • (u₀ + wBranch ε) ∧
        (∀ t : ℝ, HasDerivAt (orb ε) (cubicHopfCompanionField (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ 0 ∧ cubicHopfCompanionField (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  let J : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun μ ↦ Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-(1 - μ), -1, -1]]
  have hf_cd : ContDiff ℝ (∞ + 1) (Function.uncurry cubicHopfCompanionField) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> dsimp [Function.uncurry, cubicHopfCompanionField] <;> fun_prop
  have hchar (μ : ℝ) :
      (J μ).charpoly = X ^ 3 + C (1 : ℝ) * X ^ 2 + C (1 : ℝ) * X + C (1 - μ) := by
    have htr : (J μ).trace = -1 := by rw [Matrix.trace_fin_three]; simp [J]
    have hm2 : (J μ).principalMinorSum 2 = 1 := by
      rw [Matrix.principalMinorSum_two_fin_three]; simp [J]
    have hdet : (J μ).det = -(1 - μ) := by rw [Matrix.det_fin_three]; simp [J]
    rw [Matrix.charpoly_fin_three, htr, hm2, hdet, map_neg, map_neg, map_one]
    ring
  have htrans : deriv (fun μ : ℝ ↦ (1 : ℝ) * 1 - (1 - μ)) 0 ≠ 0 := by
    have hfun : (fun μ : ℝ ↦ (1 : ℝ) * 1 - (1 - μ)) = fun μ ↦ μ := by ext μ; ring
    rw [hfun, deriv_id'']
    exact one_ne_zero
  obtain ⟨ε₀, u₀, μB, TB, wB, orb, hε₀, hu₀, hμ_cd, hT_cd, hw_cd, hμ0, hT0, hw0, horb⟩ :=
    exists_hopf_periodicOrbit_branch_cubic (U := Set.univ) (Ω := Set.univ) (xStar := fun _ ↦ 0)
      (J := J) (c₁ := fun _ ↦ 1) (c₂ := fun _ ↦ 1) (c₃ := fun μ ↦ 1 - μ) (μ₀ := 0) (k := ⊤)
      isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) le_top hf_cd.contDiffOn
      contDiff_const.contDiffOn
      (fun μ _ ↦ by ext i; fin_cases i <;> simp [cubicHopfCompanionField])
      (fun μ _ ↦ hasFDerivAt_cubicHopfCompanionField_zero μ)
      (fun μ _ ↦ hchar μ)
      (differentiableAt_const 1) (differentiableAt_const 1)
      ((differentiableAt_const 1).sub differentiableAt_id)
      zero_lt_one (by norm_num) (by norm_num) htrans
  refine ⟨ε₀, u₀, μB, TB, wB, orb, hε₀, hu₀, hμ_cd, hT_cd, hw_cd, hμ0, by simpa using hT0, hw0,
    fun ε hε ↦ ?_⟩
  obtain ⟨-, hTp, hper, horb0, hode, hne⟩ := horb ε hε
  exact ⟨hTp, hper, by simpa using horb0, fun t ↦ (hode t).2, fun hε0 ↦ by simpa using hne hε0⟩

/-- Non-transverse three-dimensional dissipative cubic oscillator
`(x₀, x₁, x₂) ↦ (-x₁ - x₀(x₀² + x₁²), x₀ - x₁(x₀² + x₁²), -x₂)` with parameter-independent
linearization having eigenvalues `-1, ±i`. -/
def cubicHopfNonTransverseField (_μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2), -x 2]

/-- Definitional unfolding of `ODE.cubicHopfNonTransverseField`. -/
theorem cubicHopfNonTransverseField_def (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfNonTransverseField μ x =
      ![-x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2), -x 2] := by
  rw [cubicHopfNonTransverseField]

/-- Zeroth coordinate of `ODE.cubicHopfNonTransverseField`. -/
@[simp, grind =]
theorem cubicHopfNonTransverseField_zero_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfNonTransverseField μ x 0 = -x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [cubicHopfNonTransverseField]

/-- First coordinate of `ODE.cubicHopfNonTransverseField`. -/
@[simp, grind =]
theorem cubicHopfNonTransverseField_one_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfNonTransverseField μ x 1 = x 0 - x 1 * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [cubicHopfNonTransverseField]

/-- Second coordinate of `ODE.cubicHopfNonTransverseField`. -/
@[simp, grind =]
theorem cubicHopfNonTransverseField_two_coord (μ : ℝ) (x : Fin 3 → ℝ) :
    cubicHopfNonTransverseField μ x 2 = -x 2 := by
  simp [cubicHopfNonTransverseField]

private lemma hasFDerivAt_cubicHopfNonTransverseField_zero (μ : ℝ) :
    HasFDerivAt (cubicHopfNonTransverseField μ)
      (LinearMap.toContinuousLinearMap
        (Matrix.of ![![0, (-1 : ℝ), 0], ![1, 0, 0], ![0, 0, -1]]).mulVecLin) 0 := by
  let e₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let e₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hr2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h0 := (e₀.hasFDerivAt (x := 0)).fun_mul (e₀.hasFDerivAt (x := 0))
    have h1 := (e₁.hasFDerivAt (x := 0)).fun_mul (e₁.hasFDerivAt (x := 0))
    refine ((h0.add h1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [e₀, e₁, sq])).congr_fderiv (by ext y; simp [e₀, e₁])
  have hc0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 * (x 0 ^ 2 + x 1 ^ 2)) 0 0 :=
    ((e₀.hasFDerivAt (x := 0)).fun_mul hr2).congr_fderiv (by ext y; simp [e₀])
  have hc1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1 * (x 0 ^ 2 + x 1 ^ 2)) 0 0 :=
    ((e₁.hasFDerivAt (x := 0)).fun_mul hr2).congr_fderiv (by ext y; simp [e₁])
  let φ' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![-e₁, e₀, -e₂]
  have hpi : HasFDerivAt (cubicHopfNonTransverseField μ) (ContinuousLinearMap.pi φ') 0 :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact ((e₁.hasFDerivAt (x := 0)).neg.sub hc0)
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfNonTransverseField, e₁])
          |>.congr_fderiv (by ext y; simp [φ', e₁])
      · exact ((e₀.hasFDerivAt (x := 0)).sub hc1)
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfNonTransverseField, e₀])
          |>.congr_fderiv (by ext y; simp [φ', e₀])
      · exact (e₂.hasFDerivAt (x := 0)).neg
          |>.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [cubicHopfNonTransverseField, e₂])
          |>.congr_fderiv (by ext y; simp [φ', e₂])
  exact hpi.congr_fderiv (by
    ext y i
    fin_cases i <;>
      simp [φ', e₀, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- Sharpness witness for transversality in Liu's cubic Hopf criterion:
`ODE.cubicHopfNonTransverseField` has equilibrium `0` with Jacobian `J₀` satisfying
`c₁ = -J₀.trace = 1 > 0`, `c₂ = J₀.principalMinorSum 2 = 1 > 0`, `c₃ = -J₀.det = 1 > 0`,
`Δ = c₁ * c₂ - c₃ = 0`, failing only transversality (`Δ'(0) = 0`), yet admitting no nonzero
periodic orbit for any parameter `μ : ℝ` and positive period `T > 0`. -/
theorem cubicHopfNonTransverseField_sharpness :
    let J₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]]
    (∀ μ : ℝ, HasFDerivAt (cubicHopfNonTransverseField μ)
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) 0) ∧
    J₀.charpoly = X ^ 3 + C (1 : ℝ) * X ^ 2 + C (1 : ℝ) * X + C (1 : ℝ) ∧
    -J₀.trace = 1 ∧ J₀.principalMinorSum 2 = 1 ∧ -J₀.det = 1 ∧
    (-J₀.trace) * J₀.principalMinorSum 2 - (-J₀.det) = 0 ∧
    deriv (fun _ : ℝ ↦ (-J₀.trace) * J₀.principalMinorSum 2 - (-J₀.det)) 0 = 0 ∧
    ¬ ∃ (μ T : ℝ) (orb : ℝ → Fin 3 → ℝ), 0 < T ∧ Function.Periodic orb T ∧
      (∀ t : ℝ, HasDerivAt orb (cubicHopfNonTransverseField μ (orb t)) t) ∧ orb 0 ≠ 0 := by
  dsimp only
  set J₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]]
  have htr : -J₀.trace = 1 := by rw [Matrix.trace_fin_three]; norm_num [J₀]
  have hm2 : J₀.principalMinorSum 2 = 1 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num [J₀]
  have hdet : -J₀.det = 1 := by rw [Matrix.det_fin_three]; norm_num [J₀]
  have hcp : J₀.charpoly = X ^ 3 + C (1 : ℝ) * X ^ 2 + C (1 : ℝ) * X + C (1 : ℝ) := by
    rw [Matrix.charpoly_fin_three, show J₀.trace = -1 by linarith, hm2,
      show J₀.det = -1 by linarith, map_neg, map_one]
    ring
  refine ⟨hasFDerivAt_cubicHopfNonTransverseField_zero, hcp, htr, hm2, hdet,
    by rw [htr, hm2, hdet]; norm_num, by simp, ?_⟩
  rintro ⟨μ, T, orb, hT, hper, hode, hne⟩
  let V : ℝ → ℝ := fun t ↦ (orb t 0) ^ 2 + (orb t 1) ^ 2 + (orb t 2) ^ 2
  have hV_hd (t : ℝ) :
      HasDerivAt V (-2 * ((orb t 0) ^ 2 + (orb t 1) ^ 2) ^ 2 - 2 * (orb t 2) ^ 2) t := by
    have h0 := ((hasDerivAt_pi.mp (hode t)) 0).pow 2
    have h1 := ((hasDerivAt_pi.mp (hode t)) 1).pow 2
    have h2 := ((hasDerivAt_pi.mp (hode t)) 2).pow 2
    exact ((h0.add h1).add h2).congr_deriv (by simp [cubicHopfNonTransverseField]; ring)
  have hanti : Antitone V := antitone_of_deriv_nonpos (fun t ↦ (hV_hd t).differentiableAt)
    (fun t ↦ by
      rw [(hV_hd t).deriv]
      nlinarith [sq_nonneg ((orb t 0) ^ 2 + (orb t 1) ^ 2), sq_nonneg (orb t 2)])
  have hVT : V T = V 0 := by have hp := hper 0; rw [zero_add] at hp; simp [V, hp]
  have hconst_Icc : ∀ t ∈ Icc 0 T, V t = V 0 := fun t ht ↦
    le_antisymm (hanti ht.1) (hVT ▸ hanti ht.2)
  have hd_mid : HasDerivAt V 0 (T / 2) :=
    (hasDerivAt_const (T / 2) (V 0)).congr_of_eventuallyEq <| by
      filter_upwards [Icc_mem_nhds (half_pos hT) (half_lt_self hT)] with t ht
      exact hconst_Icc t ht
  have hzero_mid :
      -2 * ((orb (T / 2) 0) ^ 2 + (orb (T / 2) 1) ^ 2) ^ 2 - 2 * (orb (T / 2) 2) ^ 2 = 0 :=
    (hV_hd (T / 2)).unique hd_mid
  have h01 : ((orb (T / 2) 0) ^ 2 + (orb (T / 2) 1) ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((orb (T / 2) 0) ^ 2 + (orb (T / 2) 1) ^ 2), sq_nonneg (orb (T / 2) 2)]
  have h2 : (orb (T / 2) 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((orb (T / 2) 0) ^ 2 + (orb (T / 2) 1) ^ 2), sq_nonneg (orb (T / 2) 2)]
  have hV_mid : V (T / 2) = 0 := by
    dsimp [V]
    rw [sq_eq_zero_iff.mp h01, h2, add_zero]
  have hV0 : V 0 = 0 :=
    (hconst_Icc (T / 2) ⟨(half_pos hT).le, (half_lt_self hT).le⟩).symm.trans hV_mid
  exact hne (funext fun i ↦ by
    fin_cases i
    · change orb 0 0 = 0
      nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), sq_nonneg (orb 0 2), hV0]
    · change orb 0 1 = 0
      nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), sq_nonneg (orb 0 2), hV0]
    · change orb 0 2 = 0
      nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), sq_nonneg (orb 0 2), hV0])

end ODE

end Witnesses
