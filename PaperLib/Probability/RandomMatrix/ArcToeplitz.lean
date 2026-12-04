/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Probability.RandomMatrix.CircularMorris
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Stride Toeplitz Factorization, Unit-Circle Heine–Weyl Transfer, and Single-Arc Positivity

Foundational algebraic, measure-theoretic, and analytic infrastructure for single-arc and
multi-arc Toeplitz determinants on the unit circle, proved under standard Lean axioms:

1. Stride-`m` Toeplitz sequence `PaperLib.ProbabilityTheory.strideToeplitzSeq` and determinant
   factorization over any commutative ring (`PaperLib.ProbabilityTheory.det_strideToeplitz`,
   `PaperLib.ProbabilityTheory.det_principalToeplitz_strideToeplitzSeq`).
2. Unit-circle Fourier coefficients `PaperLib.ProbabilityTheory.circleFourierCoeff`, Toeplitz
   determinants `PaperLib.ProbabilityTheory.circleToeplitzDet`, rotation invariance, the
   Heine–Andréief unit-circle identity (Weyl measure and `[-π, π]^N` box forms), and Haar-to-Weyl
   sublevel transfer.
3. Single-arc set `PaperLib.ProbabilityTheory.arcCircleSet`, sinc Toeplitz matrix
   `arcToeplitzMatrix`, determinant `arcToeplitzDet`, box integral representation, strict
   positivity on `(0, 1]`, monotonicity, upper bound `≤ 1`, and small-dimension / boundary
   formulas.
4. Negativity of $\mathrm{Re}\,\zeta'(-1)$ and vanishing of $\mathrm{Im}\,\zeta'(-1)$.

## Main declarations

* `PaperLib.ProbabilityTheory.strideToeplitzSeq`, `PaperLib.ProbabilityTheory.det_strideToeplitz`,
  `PaperLib.ProbabilityTheory.det_principalToeplitz_strideToeplitzSeq`.
* `PaperLib.ProbabilityTheory.circleFourierCoeff`,
  `PaperLib.ProbabilityTheory.circleFourierCoeff_rotate`,
  `PaperLib.ProbabilityTheory.circleToeplitzDet`,
  `PaperLib.ProbabilityTheory.circleToeplitzDet_rotate`,
  `PaperLib.ProbabilityTheory.circleToeplitzDet_eq_integral_unitaryWeylMeasure`,
  `PaperLib.ProbabilityTheory.circleToeplitzDet_eq_integral_Icc_neg_pi_pi`,
  `PaperLib.ProbabilityTheory.measureReal_haarProb_unitaryGroup_le_eq_unitaryWeylMeasure`.
* `PaperLib.ProbabilityTheory.arcCircleSet`,
  `PaperLib.ProbabilityTheory.circleExp_mem_arcCircleSet_iff`,
  `PaperLib.ProbabilityTheory.arcToeplitzMatrix`, `PaperLib.ProbabilityTheory.arcToeplitzDet`,
  `PaperLib.ProbabilityTheory.circleFourierCoeff_indicator_arcCircleSet`,
  `PaperLib.ProbabilityTheory.ofReal_arcToeplitzDet_eq_circleToeplitzDet`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_eq_integral`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_pos`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_mono`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_le_one`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_zero`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_one`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_two`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_eps_zero`,
  `PaperLib.ProbabilityTheory.arcToeplitzDet_eps_one`.
* `PaperLib.ProbabilityTheory.im_deriv_riemannZeta_neg_one`,
  `PaperLib.ProbabilityTheory.re_deriv_riemannZeta_neg_one_lt_zero`,
  `PaperLib.ProbabilityTheory.deriv_riemannZeta_neg_one_ne_zero`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal LSeries.notation Matrix Topology

/-! ### Part 1: Stride-`m` Toeplitz Sequence and Determinant Factorization -/

namespace PaperLib.ProbabilityTheory

section StrideSeq

variable {R : Type*} [Zero R]

/-- The stride-`m` dilation of a two-sided sequence `b : ℤ → R`, sending multiples of `m` to
`b (k / m)` and all non-multiples of `m` to `0`. -/
def strideToeplitzSeq (m : ℕ) (b : ℤ → R) (k : ℤ) : R :=
  if (m : ℤ) ∣ k then b (k / (m : ℤ)) else 0

/-- Defining piecewise formula for `PaperLib.ProbabilityTheory.strideToeplitzSeq`. -/
theorem strideToeplitzSeq_def (m : ℕ) (b : ℤ → R) (k : ℤ) :
    strideToeplitzSeq m b k = if (m : ℤ) ∣ k then b (k / (m : ℤ)) else 0 := by
  rw [strideToeplitzSeq]

@[simp, grind =] theorem strideToeplitzSeq_zero (m : ℕ) (b : ℤ → R) :
    strideToeplitzSeq m b 0 = b 0 := by simp [strideToeplitzSeq_def]

@[simp, grind =] theorem strideToeplitzSeq_mul_right {m : ℕ} (hm : 1 ≤ m) (b : ℤ → R) (k : ℤ) :
    strideToeplitzSeq m b (k * (m : ℤ)) = b k := by
  rw [strideToeplitzSeq_def, ite_eq_left (dvd_mul_left (m : ℤ) k),
    Int.mul_ediv_cancel k (by omega)]

@[simp, grind =] theorem strideToeplitzSeq_mul_left {m : ℕ} (hm : 1 ≤ m) (b : ℤ → R) (k : ℤ) :
    strideToeplitzSeq m b ((m : ℤ) * k) = b k := by rw [mul_comm, strideToeplitzSeq_mul_right hm]

@[simp, grind =] theorem strideToeplitzSeq_of_not_dvd {m : ℕ} {b : ℤ → R} {k : ℤ}
    (hk : ¬ (m : ℤ) ∣ k) : strideToeplitzSeq m b k = 0 := by
  rw [strideToeplitzSeq_def, ite_eq_right hk]

@[simp] theorem strideToeplitzSeq_one (b : ℤ → R) (k : ℤ) :
    strideToeplitzSeq 1 b k = b k := by simp [strideToeplitzSeq_def]

end StrideSeq

section StrideDet

private def strideSplitEquiv {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Fin N ≃ (Fin (N / m) × Fin (m - N % m)) ⊕ (Fin (N / m + 1) × Fin (N % m)) where
  toFun p :=
    if h : p.1 % m < N % m then
      Sum.inr (⟨p.1 / m, by
        by_contra hge; push Not at hge
        have hmul := Nat.mul_le_mul_left m hge; rw [mul_add, mul_one] at hmul
        have := Nat.div_add_mod p.1 m; have := Nat.div_add_mod N m
        have := p.2; have := Nat.mod_lt N (show 0 < m from hm); omega⟩, ⟨p.1 % m, h⟩)
    else
      Sum.inl (⟨p.1 / m, by
        by_contra hge; push Not at hge
        have hmul := Nat.mul_le_mul_left m hge
        have := Nat.div_add_mod p.1 m; have := Nat.div_add_mod N m; have := p.2; omega⟩,
        ⟨p.1 % m - N % m, by have := Nat.mod_lt p.1 (show 0 < m from hm); omega⟩)
  invFun
    | Sum.inl (q, r) => ⟨q.1 * m + (r.1 + N % m), by
        have hmul := Nat.mul_le_mul_right m (show q.1 + 1 ≤ N / m from q.2)
        rw [add_mul, one_mul] at hmul
        have := Nat.div_add_mod' N m; have := r.2; have := Nat.mod_lt N (show 0 < m from hm)
        omega⟩
    | Sum.inr (q, r) => ⟨q.1 * m + r.1, by
        have hmul := Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp q.2)
        have := Nat.div_add_mod' N m; have := r.2; omega⟩
  left_inv p := by
    dsimp only; split_ifs with h
    · exact Fin.ext (Nat.div_add_mod' p.1 m)
    · refine Fin.ext ?_; dsimp only
      rw [show p.1 % m - N % m + N % m = p.1 % m by omega, Nat.div_add_mod' p.1 m]
  right_inv x := by
    have hm0 : 0 < m := hm
    have hrm : N % m < m := Nat.mod_lt N hm0
    have hmod_div : ∀ q a, a < m → (q * m + a) % m = a ∧ (q * m + a) / m = q := fun q a ha ↦
      ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha],
       by rw [add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt ha, zero_add]⟩
    rcases x with ⟨q, r⟩ | ⟨q, r⟩
    · obtain ⟨hmod, hdiv⟩ := hmod_div q.1 (r.1 + N % m) (by omega)
      simp only [dite_eq_right (show ¬ (q.1 * m + (r.1 + N % m)) % m < N % m by omega)]
      exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Fin.ext (by dsimp only; omega)))
    · obtain ⟨hmod, hdiv⟩ := hmod_div q.1 r.1 (lt_trans r.2 hrm)
      simp only [dite_eq_left (show (q.1 * m + r.1) % m < N % m by omega)]
      exact congrArg Sum.inr (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))

private lemma strideToeplitzSeq_block_entry {R : Type*} [Zero R] {m : ℕ} (hm : 1 ≤ m)
    (b : ℤ → R) {q₁ q₂ a₁ a₂ : ℕ} (ha₁ : a₁ < m) (ha₂ : a₂ < m) :
    strideToeplitzSeq m b (((q₁ * m + a₁ : ℕ) : ℤ) - ((q₂ * m + a₂ : ℕ) : ℤ)) =
      if a₁ = a₂ then b ((q₁ : ℤ) - (q₂ : ℤ)) else 0 := by
  rw [show (((q₁ * m + a₁ : ℕ) : ℤ) - ((q₂ * m + a₂ : ℕ) : ℤ)) =
      ((q₁ : ℤ) - (q₂ : ℤ)) * (m : ℤ) + ((a₁ : ℤ) - (a₂ : ℤ)) by push_cast; ring]
  by_cases ha : a₁ = a₂
  · subst ha; simp [strideToeplitzSeq_mul_right hm]
  · rw [ite_eq_right ha]
    refine strideToeplitzSeq_of_not_dvd fun ⟨k, hk⟩ ↦ ?_
    have hdiff : (a₁ : ℤ) - (a₂ : ℤ) = (m : ℤ) * (k - ((q₁ : ℤ) - (q₂ : ℤ))) := by linarith
    have hne : k - ((q₁ : ℤ) - (q₂ : ℤ)) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdiff; omega
    rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith

/-- **Stride-`m` Toeplitz determinant factorization** over any commutative ring `R`: for every
stride `m ≥ 1`, size `N`, and sequence `b : ℤ → R`, the `N × N` Toeplitz matrix with symbol
`PaperLib.ProbabilityTheory.strideToeplitzSeq m b` has determinant equal to the product of
`m - N % m` copies of the
`(N / m) × (N / m)` Toeplitz determinant and `N % m` copies of the `(N / m + 1) × (N / m + 1)`
Toeplitz determinant. -/
theorem det_strideToeplitz {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (b : ℤ → R) :
    (Matrix.of fun p q : Fin N ↦ strideToeplitzSeq m b ((p : ℤ) - (q : ℤ))).det =
      (Matrix.of fun p q : Fin (N / m) ↦ b ((p : ℤ) - (q : ℤ))).det ^ (m - N % m) *
        (Matrix.of fun p q : Fin (N / m + 1) ↦ b ((p : ℤ) - (q : ℤ))).det ^ (N % m) := by
  let M : Matrix (Fin N) (Fin N) R :=
    Matrix.of fun p q : Fin N ↦ strideToeplitzSeq m b ((p : ℤ) - (q : ℤ))
  let T0 : Matrix (Fin (N / m)) (Fin (N / m)) R :=
    Matrix.of fun p q : Fin (N / m) ↦ b ((p : ℤ) - (q : ℤ))
  let T1 : Matrix (Fin (N / m + 1)) (Fin (N / m + 1)) R :=
    Matrix.of fun p q : Fin (N / m + 1) ↦ b ((p : ℤ) - (q : ℤ))
  let e := strideSplitEquiv hm N
  have hrm : N % m < m := Nat.mod_lt N (show 0 < m from hm)
  have hreindex :
      Matrix.reindex e e M =
        Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin (m - N % m) ↦ T0) 0 0
          (Matrix.blockDiagonal fun _ : Fin (N % m) ↦ T1) := by
    ext i j
    rcases i with ⟨q₁, r₁⟩ | ⟨q₁, r₁⟩ <;> rcases j with ⟨q₂, r₂⟩ | ⟨q₂, r₂⟩ <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply, Matrix.zero_apply, T0, T1]
    · change strideToeplitzSeq m b
          (((q₁.1 * m + (r₁.1 + N % m) : ℕ) : ℤ) - ((q₂.1 * m + (r₂.1 + N % m) : ℕ) : ℤ)) = _
      rw [strideToeplitzSeq_block_entry hm b (by omega) (by omega)]
      by_cases hr : r₁ = r₂ <;> simp [hr, Fin.val_ne_of_ne]
    · change strideToeplitzSeq m b
          (((q₁.1 * m + (r₁.1 + N % m) : ℕ) : ℤ) - ((q₂.1 * m + r₂.1 : ℕ) : ℤ)) = 0
      rw [strideToeplitzSeq_block_entry hm b (by omega) (by omega), ite_eq_right (by omega)]
    · change strideToeplitzSeq m b
          (((q₁.1 * m + r₁.1 : ℕ) : ℤ) - ((q₂.1 * m + (r₂.1 + N % m) : ℕ) : ℤ)) = 0
      rw [strideToeplitzSeq_block_entry hm b (by omega) (by omega), ite_eq_right (by omega)]
    · change strideToeplitzSeq m b
          (((q₁.1 * m + r₁.1 : ℕ) : ℤ) - ((q₂.1 * m + r₂.1 : ℕ) : ℤ)) = _
      rw [strideToeplitzSeq_block_entry hm b (by omega) (by omega)]
      by_cases hr : r₁ = r₂ <;> simp [hr, Fin.val_ne_of_ne]
  rw [← Matrix.det_reindex_self e M, hreindex, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_blockDiagonal, Matrix.det_blockDiagonal, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Specialization of `PaperLib.ProbabilityTheory.det_strideToeplitz` to complex principal Toeplitz
matrices `TauCeti.principalToeplitz`. -/
theorem det_principalToeplitz_strideToeplitzSeq {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (b : ℤ → ℂ) :
    (TauCeti.principalToeplitz (strideToeplitzSeq m b) N).det =
      (TauCeti.principalToeplitz b (N / m)).det ^ (m - N % m) *
        (TauCeti.principalToeplitz b (N / m + 1)).det ^ (N % m) := by
  simp only [TauCeti.principalToeplitz_def]; exact det_strideToeplitz hm N b

end StrideDet

/-! ### Part 2: Unit-Circle Fourier Coefficients, Toeplitz Determinants, and Heine–Weyl Transfer -/

section CircleToeplitz

/-- The `k`-th Fourier coefficient of a complex function `f` on `Circle`,
$\widehat{f}_k = \frac{1}{2\pi} \int_0^{2\pi} f(e^{i\theta}) e^{-ik\theta}\,d\theta$. -/
noncomputable def circleFourierCoeff (f : Circle → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))

/-- Defining integral formula for `PaperLib.ProbabilityTheory.circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [circleFourierCoeff]

private lemma periodic_circle_mul_neg_exp (f : Circle → ℂ) (k : ℤ) :
    Function.Periodic
      (fun θ : ℝ ↦ f (Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
      (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [Circle.exp_add_two_pi, Complex.ofReal_add, mul_add, Complex.exp_add,
    show -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (-k : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma circleFourierCoeff_eq_integral_zeroTwoPiProbMeasure (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      ∫ θ, f (Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
        ∂zeroTwoPiProbMeasure := by
  rw [circleFourierCoeff_def, integral_zeroTwoPiProbMeasure]

/-- Expresses `PaperLib.ProbabilityTheory.circleFourierCoeff` as an integral over `[-π, π]`. -/
theorem circleFourierCoeff_eq_intervalIntegral_neg_pi_pi (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          f (Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [circleFourierCoeff_eq_integral_zeroTwoPiProbMeasure,
    integral_zeroTwoPiProbMeasure_eq_negPiPiProbMeasure (periodic_circle_mul_neg_exp f k),
    integral_negPiPiProbMeasure]

/-- Rotating a function on `Circle` by `Circle.exp α` multiplies its `k`-th Fourier coefficient by
`exp (i k α)`. -/
theorem circleFourierCoeff_rotate (f : Circle → ℂ) (α : ℝ) (k : ℤ) :
    circleFourierCoeff (fun z ↦ f (Circle.exp α * z)) k =
      Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * circleFourierCoeff f k := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def]
  have hpt : ∀ θ : ℝ,
      f (Circle.exp α * Circle.exp θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
          (f (Circle.exp (θ + α)) *
            Complex.exp (-Complex.I * (k : ℂ) * ((θ + α : ℝ) : ℂ))) := fun θ ↦ by
    rw [← Circle.exp_add, add_comm α θ, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hcan : Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (k : ℂ) * (α : ℂ) +
        -Complex.I * (k : ℂ) * (α : ℂ) = 0 by ring, Complex.exp_zero]
    linear_combination
      -(f (Circle.exp (θ + α)) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) * hcan
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  let g : ℝ → ℂ := fun u ↦ f (Circle.exp u) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (2 * Real.pi) α] using
      (periodic_circle_mul_neg_exp f k).intervalIntegral_add_eq α 0
  calc (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α))
      = Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), g u) := by rw [hshift]; ring

/-- The `N × N` Toeplitz determinant of a complex symbol `f : Circle → ℂ`,
$D_N(f) = \det\bigl[\widehat{f}_{j-k}\bigr]_{0 \le j, k < N}$. -/
noncomputable def circleToeplitzDet (f : Circle → ℂ) (N : ℕ) : ℂ :=
  (TauCeti.principalToeplitz (circleFourierCoeff f) N).det

/-- Defining determinant formula for `PaperLib.ProbabilityTheory.circleToeplitzDet`. -/
theorem circleToeplitzDet_def (f : Circle → ℂ) (N : ℕ) :
    circleToeplitzDet f N = (TauCeti.principalToeplitz (circleFourierCoeff f) N).det := by
  rw [circleToeplitzDet]

@[simp] theorem circleToeplitzDet_zero (f : Circle → ℂ) : circleToeplitzDet f 0 = 1 := by
  rw [circleToeplitzDet_def, Matrix.det_fin_zero]

@[simp] theorem circleToeplitzDet_one (f : Circle → ℂ) :
    circleToeplitzDet f 1 = circleFourierCoeff f 0 := by
  rw [circleToeplitzDet_def, Matrix.det_fin_one, TauCeti.principalToeplitz_apply, sub_self]

/-- Rotation invariance of unit-circle Toeplitz determinants:
$D_N(z \mapsto f(e^{i\alpha} z)) = D_N(f)$ for all $\alpha \in \mathbb{R}$ and
$N \in \mathbb{N}$. -/
theorem circleToeplitzDet_rotate (f : Circle → ℂ) (α : ℝ) (N : ℕ) :
    circleToeplitzDet (fun z ↦ f (Circle.exp α * z)) N = circleToeplitzDet f N := by
  rw [circleToeplitzDet_def, circleToeplitzDet_def]
  let A : Matrix (Fin N) (Fin N) ℂ := TauCeti.principalToeplitz (circleFourierCoeff f) N
  have hmat :
      TauCeti.principalToeplitz (circleFourierCoeff fun z ↦ f (Circle.exp α * z)) N =
        Matrix.of fun j k : Fin N ↦
          Complex.exp (Complex.I * (j.1 : ℂ) * (α : ℂ)) *
            ((Matrix.of fun j k : Fin N ↦
              Complex.exp (-Complex.I * (k.1 : ℂ) * (α : ℂ)) * A j k) j k) := by
    ext j k
    simp only [TauCeti.principalToeplitz_apply, Matrix.of_apply, A, circleFourierCoeff_rotate]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun j _ ↦ by
      rw [← Complex.exp_add, show Complex.I * (j.1 : ℂ) * (α : ℂ) +
        -Complex.I * (j.1 : ℂ) * (α : ℂ) = 0 by ring, Complex.exp_zero]),
    one_mul]

/-- **Heine–Andréief unit-circle identity (Weyl measure form)**: for any `f : Circle → ℂ` with
`θ ↦ f (Circle.exp θ)` integrable on `(0, 2π]`, the `N × N` Toeplitz determinant equals the
expectation of `∏ k, f (Circle.exp (θ k))` under `TauCeti.unitaryWeylMeasure N`. -/
theorem circleToeplitzDet_eq_integral_unitaryWeylMeasure {f : Circle → ℂ} (N : ℕ)
    (hf : IntegrableOn (fun θ ↦ f (Circle.exp θ)) (Set.Ioc 0 (2 * Real.pi)) volume) :
    circleToeplitzDet f N =
      ∫ θ : Fin N → ℝ, (∏ k : Fin N, f (Circle.exp (θ k))) ∂(TauCeti.unitaryWeylMeasure N) := by
  have hw : Integrable (fun θ : ℝ ↦ f (Circle.exp θ)) zeroTwoPiProbMeasure := by
    rw [integrable_zeroTwoPiProbMeasure_iff,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hf
  have hmat :
      (TauCeti.principalToeplitz (circleFourierCoeff f) N)ᵀ =
        Matrix.of fun j k : Fin N ↦
          ∫ t, f (Circle.exp t) *
            Complex.exp (Complex.I * (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (t : ℂ))
            ∂zeroTwoPiProbMeasure := by
    ext j k
    simp only [Matrix.transpose_apply, TauCeti.principalToeplitz_apply, Matrix.of_apply,
      circleFourierCoeff_eq_integral_zeroTwoPiProbMeasure]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  rw [circleToeplitzDet_def, ← Matrix.det_transpose, hmat, ← andreief_vandermonde_unitCircle hw,
    TauCeti.integral_unitaryWeylMeasure_eq_torus, TauCeti.unitaryTorusMeasure_def,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [← zeroTwoPiProbMeasure_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [Complex.real_smul, TauCeti.unitaryWeylWeight_eq_prod_filter, mul_comm]

private lemma pi_smul_const {N : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Measure.pi (fun _ : Fin N ↦ c • μ) = (c ^ N) • Measure.pi (fun _ : Fin N ↦ μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Heine–Andréief unit-circle identity (box integral form on `[-π, π]^N`)**: for any
`f : Circle → ℂ` with `θ ↦ f (Circle.exp θ)` integrable on `(0, 2π]`, the `N × N` Toeplitz
determinant equals the normalized `N`-fold Vandermonde integral over `[-π, π]^N`. -/
theorem circleToeplitzDet_eq_integral_Icc_neg_pi_pi {f : Circle → ℂ} (N : ℕ)
    (hf : IntegrableOn (fun θ ↦ f (Circle.exp θ)) (Set.Ioc 0 (2 * Real.pi)) volume) :
    circleToeplitzDet f N =
      ((2 * Real.pi) ^ N * (N.factorial : ℝ) : ℂ)⁻¹ *
        ∫ θ in Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi),
          (∏ k : Fin N, f (Circle.exp (θ k))) *
            ((∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
              ‖Complex.exp (Complex.I * (θ p : ℂ)) -
                Complex.exp (Complex.I * (θ q : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [circleToeplitzDet_eq_integral_unitaryWeylMeasure N hf,
    TauCeti.integral_unitaryWeylMeasure_eq_torus]
  have hper : ∀ (θ : Fin N → ℝ) (j : Fin N),
      TauCeti.unitaryWeylWeight N (Function.update θ j (θ j + 2 * Real.pi)) •
          (∏ k : Fin N, f (Circle.exp (Function.update θ j (θ j + 2 * Real.pi) k))) =
        TauCeti.unitaryWeylWeight N θ • (∏ k : Fin N, f (Circle.exp (θ k))) := fun θ j ↦ by
    rw [TauCeti.unitaryWeylWeight_update_add_two_pi]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [TauCeti.integral_unitaryTorusMeasure_eq_Ioc_neg_pi_pi hper]
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hpi :
      (Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) •
        volume.restrict (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi)) := by
    simp_rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [pi_smul_const (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'),
      ← Measure.restrict_pi_pi]; rfl
  rw [hpi, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul, Complex.real_smul, ← mul_assoc,
    show (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) =
      ((2 * Real.pi) ^ N * (N.factorial : ℝ) : ℂ)⁻¹ by
      push_cast; rw [inv_pow, mul_inv, mul_comm]]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [Complex.real_smul, TauCeti.unitaryWeylWeight_eq_prod_Ioi, mul_comm]

/-- **Haar-to-Weyl sublevel probability transfer**: for every continuous conjugation-invariant
real-valued function `G` on `U(N)` and every threshold `c : ℝ`, the Haar probability of
`{U | G U ≤ c}` equals the Weyl probability of `{θ | G (unitaryTorusDiag N θ) ≤ c}`. -/
theorem measureReal_haarProb_unitaryGroup_le_eq_unitaryWeylMeasure {N : ℕ}
    {G : Matrix.unitaryGroup (Fin N) ℂ → ℝ} (hG_cont : Continuous G)
    (hG_conj : ∀ V U : Matrix.unitaryGroup (Fin N) ℂ, G (V * U * V⁻¹) = G U) (c : ℝ) :
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)).real {U | G U ≤ c} =
      (TauCeti.unitaryWeylMeasure N).real {θ | G (TauCeti.unitaryTorusDiag N θ) ≤ c} := by
  let φ : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 (1 - ((n : ℝ) + 1) * (x - c)))
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦ by dsimp only [φ]; fun_prop
  have hφ_tend : ∀ x : ℝ,
      Tendsto (fun n ↦ φ n x) atTop (nhds ((Set.Iic c).indicator (1 : ℝ → ℝ) x)) := fun x ↦ by
    by_cases hx : x ≤ c
    · rw [Set.indicator_of_mem hx, Pi.one_apply,
        show (fun n ↦ φ n x) = fun _ ↦ 1 from funext fun n ↦ by
          simp [φ, min_eq_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
            1 ≤ 1 - ((n : ℝ) + 1) * (x - c))]]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨M, hM⟩ := exists_nat_gt (x - c)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with n hn
      have hmul : 1 ≤ ((n : ℝ) + 1) * (x - c) :=
        ((inv_lt_iff_one_lt_mul₀ (sub_pos.mpr (lt_of_not_ge hx))).mp
          (lt_of_lt_of_le hM (le_trans (Nat.cast_le.mpr hn) (by linarith)))).le
      exact (max_eq_left ((min_le_right 1 _).trans (by linarith))).symm
  have heq : ∀ n : ℕ,
      ∫ U, φ n (G U) ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
        ∫ θ, φ n (G (TauCeti.unitaryTorusDiag N θ)) ∂(TauCeti.unitaryWeylMeasure N) := fun n ↦
    TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real
      ((hφ_cont n).comp hG_cont)
      (TauCeti.isClassFunction_iff.mpr fun U V ↦ congrArg (φ n) (hG_conj V U))
  have htend_sub : ∀ {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
      (μ : Measure α) [IsProbabilityMeasure μ] (H : α → ℝ), Continuous H →
      Tendsto (fun n ↦ ∫ x, φ n (H x) ∂μ) atTop
        (nhds (∫ x, ({x : α | H x ≤ c}).indicator (1 : α → ℝ) x ∂μ)) := fun μ _ H hH ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((hφ_cont n).comp hH).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left _ _))
      (Eventually.of_forall fun x ↦ ?_)
    convert hφ_tend (H x) using 1
    by_cases hx : H x ≤ c
    · simp only [Set.indicator_of_mem (show x ∈ {x | H x ≤ c} from hx),
        Set.indicator_of_mem (show H x ∈ Set.Iic c from hx), Pi.one_apply]
    · simp only [Set.indicator_of_notMem (show x ∉ {x | H x ≤ c} from hx),
        Set.indicator_of_notMem (show H x ∉ Set.Iic c from hx)]
  have htend_weyl := htend_sub (TauCeti.unitaryWeylMeasure N)
    (fun θ ↦ G (TauCeti.unitaryTorusDiag N θ))
    (hG_cont.comp (TauCeti.continuous_unitaryTorusDiag N))
  have hint_eq := tendsto_nhds_unique
    (htend_sub (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) G hG_cont)
    (by simpa only [heq] using htend_weyl)
  have hm1 : MeasurableSet {U : Matrix.unitaryGroup (Fin N) ℂ | G U ≤ c} :=
    (isClosed_Iic.preimage hG_cont).measurableSet
  have hm2 : MeasurableSet {θ : Fin N → ℝ | G (TauCeti.unitaryTorusDiag N θ) ≤ c} :=
    (isClosed_Iic.preimage (hG_cont.comp (TauCeti.continuous_unitaryTorusDiag N))).measurableSet
  rwa [integral_indicator_one hm1, integral_indicator_one hm2] at hint_eq

end CircleToeplitz

/-! ### Part 3: Single-Arc Toeplitz Determinant and Strict Positivity -/

section SingleArc

/-- The closed symmetric arc of normalized length `ε` on `Circle`,
$A_\varepsilon = \{e^{i\theta} : \theta \in [-\pi\varepsilon, \pi\varepsilon]\}$. -/
noncomputable def arcCircleSet (ε : ℝ) : Set Circle :=
  Circle.exp '' Set.Icc (-Real.pi * ε) (Real.pi * ε)

/-- Defining image formula for `PaperLib.ProbabilityTheory.arcCircleSet`. -/
theorem arcCircleSet_def (ε : ℝ) :
    arcCircleSet ε = Circle.exp '' Set.Icc (-Real.pi * ε) (Real.pi * ε) := by rw [arcCircleSet]

@[grind =]
theorem mem_arcCircleSet_iff (ε : ℝ) (z : Circle) :
    z ∈ arcCircleSet ε ↔ ∃ θ ∈ Set.Icc (-Real.pi * ε) (Real.pi * ε), Circle.exp θ = z := by
  rw [arcCircleSet_def, Set.mem_image]

/-- For `0 ≤ ε ≤ 1` and `θ ∈ [-π, π]`, `Circle.exp θ` lies in
`PaperLib.ProbabilityTheory.arcCircleSet ε` if and only if `θ ∈ [-πε, πε]`. -/
theorem circleExp_mem_arcCircleSet_iff {ε θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Circle.exp θ ∈ arcCircleSet ε ↔ θ ∈ Set.Icc (-Real.pi * ε) (Real.pi * ε) := by
  refine ⟨?_, fun h ↦ (mem_arcCircleSet_iff ε _).mpr ⟨θ, h, rfl⟩⟩
  rw [mem_arcCircleSet_iff]; rintro ⟨t, ht, hteq⟩
  rcases eq_or_lt_of_le hε1 with rfl | hεlt
  · simpa using hθ
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hteq
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm_zero : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [ht.1, ht.2, hθ.1, hθ.2]
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
        nlinarith [ht.1, ht.2, hθ.1, hθ.2]
    subst hm_zero; simp only [Int.cast_zero, zero_mul, add_zero] at hm; rwa [← hm]

/-- The real `n × n` single-arc sinc Toeplitz matrix with `(p, q)`-entry
$\varepsilon\,\mathrm{sinc}(\pi \varepsilon (p - q))$. -/
noncomputable def arcToeplitzMatrix (n : ℕ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q : Fin n ↦ ε * Real.sinc (Real.pi * ε * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ))

/-- Defining matrix formula for `PaperLib.ProbabilityTheory.arcToeplitzMatrix`. -/
theorem arcToeplitzMatrix_def (n : ℕ) (ε : ℝ) :
    arcToeplitzMatrix n ε =
      Matrix.of fun p q : Fin n ↦
        ε * Real.sinc (Real.pi * ε * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ)) := by
  rw [arcToeplitzMatrix]

@[simp, grind =]
theorem arcToeplitzMatrix_apply (n : ℕ) (ε : ℝ) (p q : Fin n) :
    arcToeplitzMatrix n ε p q =
      ε * Real.sinc (Real.pi * ε * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ)) := by
  rw [arcToeplitzMatrix_def, Matrix.of_apply]

/-- The determinant of the `n × n` single-arc sinc Toeplitz matrix
`PaperLib.ProbabilityTheory.arcToeplitzMatrix n ε`. -/
noncomputable def arcToeplitzDet (n : ℕ) (ε : ℝ) : ℝ := (arcToeplitzMatrix n ε).det

/-- Defining determinant formula for `PaperLib.ProbabilityTheory.arcToeplitzDet`. -/
theorem arcToeplitzDet_def (n : ℕ) (ε : ℝ) :
    arcToeplitzDet n ε = (arcToeplitzMatrix n ε).det := by rw [arcToeplitzDet]

/-- Exact Fourier coefficients of the indicator of `PaperLib.ProbabilityTheory.arcCircleSet ε` for
`0 ≤ ε ≤ 1`:
$\widehat{\mathbf{1}_{A_\varepsilon}}_k = \varepsilon\,\mathrm{sinc}(\pi \varepsilon k)$. -/
theorem circleFourierCoeff_indicator_arcCircleSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℤ) :
    circleFourierCoeff (Set.indicator (arcCircleSet ε) 1) k =
      ((ε * Real.sinc (Real.pi * ε * (k : ℝ)) : ℝ) : ℂ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [circleFourierCoeff_eq_intervalIntegral_neg_pi_pi]
  have hcongr :
      ∫ θ in (-Real.pi)..Real.pi,
          (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp θ) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        ∫ θ in (-Real.pi * ε)..(Real.pi * ε),
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_of_le (by nlinarith : -Real.pi * ε ≤ Real.pi * ε),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hfun : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp θ) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
          (Set.Icc (-Real.pi * ε) (Real.pi * ε)).indicator
            (fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))) θ := fun θ hθ ↦ by
      by_cases hmem : θ ∈ Set.Icc (-Real.pi * ε) (Real.pi * ε)
      · simp only [Set.indicator_of_mem hmem,
          Set.indicator_of_mem ((circleExp_mem_arcCircleSet_iff hε0 hε1 hθ).mpr hmem),
          Pi.one_apply, one_mul]
      · simp only [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (mt (circleExp_mem_arcCircleSet_iff hε0 hε1 hθ).mp hmem),
          zero_mul]
    rw [setIntegral_congr_fun measurableSet_Icc hfun, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by nlinarith) (by nlinarith))]
  rw [hcongr]
  by_cases hεz : ε = 0
  · subst hεz; simp
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero]
      push_cast; field_simp [(by exact_mod_cast Real.two_pi_pos.ne' : (2 * (Real.pi : ℂ)) ≠ 0)]
      ring
    · have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      let F : ℝ → ℂ := fun θ ↦
        (-Complex.I * (k : ℂ))⁻¹ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
      have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi * ε) (Real.pi * ε),
          HasDerivAt F (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * (k : ℂ) * (u : ℂ))
            (-Complex.I * (k : ℂ)) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I * (k : ℂ))
        exact ((hlin.cexp).const_mul (-Complex.I * (k : ℂ))⁻¹).congr_deriv
          (by field_simp [Complex.I_ne_zero, hkC])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
        Real.sinc_of_ne_zero
          (mul_ne_zero (mul_ne_zero hpi.ne' hεpos.ne') (Int.cast_ne_zero.mpr hk))]
      push_cast; simp only [F, Complex.ofReal_mul, Complex.ofReal_neg, Complex.sin]
      rw [show -Complex.I * (k : ℂ) * ((Real.pi : ℂ) * (ε : ℂ)) =
          -((Real.pi : ℂ) * (ε : ℂ) * (k : ℂ)) * Complex.I by ring,
        show -Complex.I * (k : ℂ) * (-(Real.pi : ℂ) * (ε : ℂ)) =
          ((Real.pi : ℂ) * (ε : ℂ) * (k : ℂ)) * Complex.I by ring]
      field_simp [Complex.ofReal_ne_zero.mpr hpi.ne', Complex.ofReal_ne_zero.mpr hεpos.ne',
        hkC, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring

/-- For `0 ≤ ε ≤ 1`, the complex coercion of `PaperLib.ProbabilityTheory.arcToeplitzDet n ε` equals
the unit-circle Toeplitz determinant of the indicator of
`PaperLib.ProbabilityTheory.arcCircleSet ε`. -/
theorem ofReal_arcToeplitzDet_eq_circleToeplitzDet {ε : ℝ} (n : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (arcToeplitzDet n ε : ℂ) = circleToeplitzDet (Set.indicator (arcCircleSet ε) 1) n := by
  rw [arcToeplitzDet_def, circleToeplitzDet_def, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1; ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    arcToeplitzMatrix_apply, TauCeti.principalToeplitz_apply,
    circleFourierCoeff_indicator_arcCircleSet hε0 hε1]

private lemma integrableOn_indicator_arcCircleSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IntegrableOn
      (fun θ : ℝ ↦ (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp θ))
      (Set.Ioc 0 (2 * Real.pi)) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← integrable_zeroTwoPiProbMeasure_iff,
    integrable_zeroTwoPiProbMeasure_iff_negPiPiProbMeasure (fun θ ↦ by simp),
    integrable_negPiPiProbMeasure_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  have hcongr : Set.EqOn
      (fun θ : ℝ ↦ (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp θ))
      ((Set.Icc (-Real.pi * ε) (Real.pi * ε)).indicator (1 : ℝ → ℂ))
      (Set.Ioc (-Real.pi) Real.pi) := fun θ hθ ↦ by
    have hθ' := Set.Ioc_subset_Icc_self hθ
    by_cases hmem : θ ∈ Set.Icc (-Real.pi * ε) (Real.pi * ε)
    · simp only [Set.indicator_of_mem hmem,
        Set.indicator_of_mem ((circleExp_mem_arcCircleSet_iff hε0 hε1 hθ').mpr hmem), Pi.one_apply]
    · simp only [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (mt (circleExp_mem_arcCircleSet_iff hε0 hε1 hθ').mp hmem)]
  exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc).congr_fun
    hcongr.symm measurableSet_Ioc

private lemma continuous_vandermondeWeight (n : ℕ) :
    Continuous fun θ : Fin n → ℝ ↦
      ∏ p : Fin n, ∏ q ∈ Finset.Ioi p,
        ‖Complex.exp (Complex.I * (θ p : ℂ)) - Complex.exp (Complex.I * (θ q : ℂ))‖ ^ 2 := by
  fun_prop

/-- **Heine–Andréief box integral representation for `PaperLib.ProbabilityTheory.arcToeplitzDet`**:
for
`0 ≤ ε ≤ 1`, `arcToeplitzDet n ε` equals the normalized `n`-fold Vandermonde integral over
`[-πε, πε]^n`. -/
theorem arcToeplitzDet_eq_integral {ε : ℝ} (n : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    arcToeplitzDet n ε =
      ((2 * Real.pi) ^ n * (n.factorial : ℝ))⁻¹ *
        ∫ θ in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-Real.pi * ε) (Real.pi * ε)),
          ∏ p : Fin n, ∏ q ∈ Finset.Ioi p,
            ‖Complex.exp (Complex.I * (θ p : ℂ)) -
              Complex.exp (Complex.I * (θ q : ℂ))‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_arcToeplitzDet_eq_circleToeplitzDet n hε0 hε1,
    circleToeplitzDet_eq_integral_Icc_neg_pi_pi n (integrableOn_indicator_arcCircleSet hε0 hε1)]
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-Real.pi) Real.pi
  let Bε : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-Real.pi * ε) (Real.pi * ε)
  let W : (Fin n → ℝ) → ℝ := fun θ ↦
    ∏ p : Fin n, ∏ q ∈ Finset.Ioi p,
      ‖Complex.exp (Complex.I * (θ p : ℂ)) - Complex.exp (Complex.I * (θ q : ℂ))‖ ^ 2
  have hBε_sub : Bε ⊆ B := fun θ hθ k _ ↦
    ⟨by nlinarith [(hθ k trivial).1, Real.pi_pos], by nlinarith [(hθ k trivial).2, Real.pi_pos]⟩
  have hfun : ∀ θ ∈ B,
      (∏ k : Fin n, (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp (θ k))) *
          (W θ : ℂ) =
        Bε.indicator (fun φ ↦ (W φ : ℂ)) θ := fun θ hθ ↦ by
    by_cases hmem : θ ∈ Bε
    · rw [Set.indicator_of_mem hmem, Finset.prod_eq_one fun k _ ↦ by
        simp [(circleExp_mem_arcCircleSet_iff hε0 hε1 (hθ k trivial)).mpr (hmem k trivial)],
        one_mul]
    · rw [Set.indicator_of_notMem hmem]
      have ⟨k₀, hk₀⟩ : ∃ k : Fin n, θ k ∉ Set.Icc (-Real.pi * ε) (Real.pi * ε) := by
        by_contra hall; push Not at hall; exact hmem fun k _ ↦ hall k
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by
        simp [mt (circleExp_mem_arcCircleSet_iff hε0 hε1 (hθ k₀ trivial)).mp hk₀]), zero_mul]
  change ((2 * Real.pi) ^ n * (n.factorial : ℝ) : ℂ)⁻¹ *
      ∫ θ in B, (∏ k : Fin n, (arcCircleSet ε).indicator (1 : Circle → ℂ) (Circle.exp (θ k))) *
        (W θ : ℂ) = _
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hfun,
    setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    Set.inter_eq_right.mpr hBε_sub,
    show (∫ θ in Bε, (W θ : ℂ)) = ((∫ θ in Bε, W θ : ℝ) : ℂ) from
      integral_ofReal (𝕜 := ℂ) (f := W)]
  push_cast; rfl

/-- **Strict positivity of single-arc Toeplitz determinants**: for every `n : ℕ` and
`0 < ε ≤ 1`, `0 < PaperLib.ProbabilityTheory.arcToeplitzDet n ε`. -/
theorem arcToeplitzDet_pos {ε : ℝ} (n : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < arcToeplitzDet n ε := by
  rw [arcToeplitzDet_eq_integral n hε0.le hε1]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine mul_pos (by positivity) ?_
  let Bε : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-Real.pi * ε) (Real.pi * ε)
  let Uε : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-Real.pi * ε) (Real.pi * ε)
  let W : (Fin n → ℝ) → ℝ := fun θ ↦
    ∏ p : Fin n, ∏ q ∈ Finset.Ioi p,
      ‖Complex.exp (Complex.I * (θ p : ℂ)) - Complex.exp (Complex.I * (θ q : ℂ))‖ ^ 2
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    ((continuous_vandermondeWeight n).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))]
  let θ₀ : Fin n → ℝ := fun k ↦ Real.pi * ε * ((k.1 : ℝ) / ((n : ℝ) + 1))
  have hpe : 0 < Real.pi * ε := mul_pos hpi hε0
  have hθ₀_U : θ₀ ∈ Uε := fun k _ ↦ by
    have h0 : 0 ≤ (k.1 : ℝ) / ((n : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have h1 : (k.1 : ℝ) / ((n : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_of_lt k.2)
    exact ⟨by nlinarith, by nlinarith⟩
  have hW_θ₀ : 0 < W θ₀ := by
    refine Finset.prod_pos fun p _ ↦ Finset.prod_pos fun q hq ↦ sq_pos_of_pos ?_
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Subtype.ext (by
      simpa only [Circle.coe_exp, mul_comm Complex.I] using heq) :
      Circle.exp (θ₀ p) = Circle.exp (θ₀ q))
    have hdiv : (p.1 : ℝ) / ((n : ℝ) + 1) < (q.1 : ℝ) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hq)))
        (by positivity)
    have hdiff_pos : 0 < θ₀ q - θ₀ p := by dsimp only [θ₀]; nlinarith
    have hdiff_lt : θ₀ q - θ₀ p < 2 * Real.pi := by
      nlinarith [(hθ₀_U q trivial).2, (hθ₀_U p trivial).1]
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · simp only [Int.cast_zero, zero_mul, add_zero] at hm; linarith
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
      nlinarith
  have hV_open : IsOpen ({θ | 0 < W θ} ∩ Uε) :=
    (isOpen_lt continuous_const (continuous_vandermondeWeight n)).inter
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  exact lt_of_lt_of_le (hV_open.measure_pos volume ⟨θ₀, hW_θ₀, hθ₀_U⟩)
    (measure_mono fun θ ⟨hpos, hU⟩ ↦ ⟨hpos.ne', fun k _ ↦ Set.Ioo_subset_Icc_self (hU k trivial)⟩)

/-- Base formula at `n = 0`: `arcToeplitzDet 0 ε = 1`. -/
@[simp] theorem arcToeplitzDet_zero (ε : ℝ) : arcToeplitzDet 0 ε = 1 := by
  rw [arcToeplitzDet_def, Matrix.det_fin_zero]

/-- Base formula at `n = 1`: `arcToeplitzDet 1 ε = ε`. -/
@[simp] theorem arcToeplitzDet_one (ε : ℝ) : arcToeplitzDet 1 ε = ε := by
  rw [arcToeplitzDet_def, Matrix.det_fin_one, arcToeplitzMatrix_apply]; simp

/-- Explicit `2 × 2` formula:
`arcToeplitzDet 2 ε = ε ^ 2 - (Real.sin (Real.pi * ε) / Real.pi) ^ 2`. -/
theorem arcToeplitzDet_two (ε : ℝ) :
    arcToeplitzDet 2 ε = ε ^ 2 - (Real.sin (Real.pi * ε) / Real.pi) ^ 2 := by
  rw [arcToeplitzDet_def, Matrix.det_fin_two]
  simp only [arcToeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    sub_self, Int.cast_zero, mul_zero, Real.sinc_zero, mul_one, zero_sub, Int.cast_neg,
    Int.cast_one, mul_neg, Real.sinc_neg, sub_zero]
  by_cases hε : ε = 0
  · subst hε; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hε)]; field_simp [Real.pi_ne_zero, hε]

/-- Boundary formula at `ε = 0`: for every `n ≥ 1`, `arcToeplitzDet n 0 = 0`. -/
theorem arcToeplitzDet_eps_zero {n : ℕ} (hn : 1 ≤ n) : arcToeplitzDet n 0 = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [arcToeplitzDet_def, show arcToeplitzMatrix n 0 = 0 by ext p q; simp [arcToeplitzMatrix_apply],
    Matrix.det_zero]

/-- Boundary formula at `ε = 1`: for every `n : ℕ`, `arcToeplitzDet n 1 = 1`. -/
@[simp] theorem arcToeplitzDet_eps_one (n : ℕ) : arcToeplitzDet n 1 = 1 := by
  have hmat : arcToeplitzMatrix n 1 = 1 := by
    ext p q; simp only [arcToeplitzMatrix_apply, one_mul, mul_one, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right hpq, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero
          (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hpq)))),
        mul_comm Real.pi, Real.sin_int_mul_pi, zero_div]
  rw [arcToeplitzDet_def, hmat, Matrix.det_one]

/-- Monotonicity of `PaperLib.ProbabilityTheory.arcToeplitzDet n ε` in `ε ∈ [0, 1]`. -/
theorem arcToeplitzDet_mono {ε₁ ε₂ : ℝ} (n : ℕ) (h0 : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) (h1 : ε₂ ≤ 1) :
    arcToeplitzDet n ε₁ ≤ arcToeplitzDet n ε₂ := by
  rw [arcToeplitzDet_eq_integral n h0 (hle.trans h1),
    arcToeplitzDet_eq_integral n (h0.trans hle) h1]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set
    ((continuous_vandermondeWeight n).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    (Eventually.of_forall fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Eventually.of_forall fun θ hθ k _ ↦
      ⟨by nlinarith [(hθ k trivial).1], by nlinarith [(hθ k trivial).2]⟩)

/-- Upper bound `PaperLib.ProbabilityTheory.arcToeplitzDet n ε ≤ 1` for all `n : ℕ` and
`0 ≤ ε ≤ 1`. -/
theorem arcToeplitzDet_le_one {ε : ℝ} (n : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    arcToeplitzDet n ε ≤ 1 :=
  (arcToeplitzDet_mono n hε0 hε1 le_rfl).trans_eq (arcToeplitzDet_eps_one n)

end SingleArc

/-! ### Part 4: Negativity of $\mathrm{Re}\,\zeta'(-1)$ -/

section ZetaDerivNegOne

private lemma vonMangoldt_term_two_eq (n : ℕ) :
    LSeries.term ↗ArithmeticFunction.vonMangoldt 2 n =
      if n = 0 then 0 else ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn]
    have hpow : ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
    rw [hpow, ← Complex.ofReal_div]

private lemma twelve_mul_deriv_riemannZeta_neg_one :
    12 * deriv riemannZeta (-1 : ℂ) =
      -(Real.log (2 * Real.pi) : ℂ) + ((1 - Real.eulerMascheroniConstant : ℝ) : ℂ) -
        L ↗ArithmeticFunction.vonMangoldt 2 := by
  have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h2_re : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have h2_ne_neg : ∀ m : ℕ, (2 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.re_ofNat, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfe :
      (riemannZeta ∘ (1 - ·)) =ᶠ[𝓝 (2 : ℂ)]
        fun z ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
          Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2_re] with z hz
    exact riemannZeta_one_sub
      (fun m h ↦ by
        have hre := congrArg Complex.re h; simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, show (1 : ℝ) < z.re from hz])
      (fun h ↦ by
        have hre := congrArg Complex.re h; simp only [Complex.one_re] at hre
        linarith [show (1 : ℝ) < z.re from hz])
  have hld := (logDeriv_congr_nhds hfe).eq_of_nhds
  have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-(2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ h2piC h.1
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) 2 :=
    (hasDerivAt_neg' (2 : ℂ)).differentiableAt.const_cpow (Or.inl h2piC)
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * 2 / 2) ≠ 0 := by
    rw [mul_div_cancel_right₀ _ two_ne_zero, Complex.cos_pi]; norm_num
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hgamma2_ne : Complex.Gamma 2 ≠ 0 := Complex.Gamma_ne_zero h2_ne_neg
  have hcos_deriv : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) 2 := by
    simpa using ((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2
  rw [logDeriv_comp, logDeriv_fun_mul, logDeriv_fun_mul, logDeriv_fun_mul,
    logDeriv_fun_mul] at hld
  · have hlhs : logDeriv riemannZeta (1 - 2) * deriv (fun z : ℂ ↦ 1 - z) 2 =
        12 * deriv riemannZeta (-1) := by
      have hzm1 : riemannZeta (-1) = -1 / 12 := by
        have h := riemannZeta_neg_nat_eq_bernoulli 1
        simp only [Nat.cast_one, pow_one, neg_mul, one_mul, Nat.reduceAdd, bernoulli_two] at h
        rw [h]; push_cast; norm_num
      rw [show (1 : ℂ) - 2 = -1 by norm_num, ((hasDerivAt_id' (2 : ℂ)).const_sub 1).deriv,
        logDeriv_apply, hzm1]; ring
    have hpow_ld : logDeriv (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) 2 =
        -(Real.log (2 * Real.pi) : ℂ) := by
      rw [logDeriv_apply, ((hasDerivAt_neg' (2 : ℂ)).const_cpow (Or.inl h2piC)).deriv,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log Real.two_pi_pos.le]
      field_simp [hpow_ne]
    have hcos_ld : logDeriv (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) 2 = 0 := by
      rw [logDeriv_apply, hcos_deriv.ccos.deriv, mul_div_cancel_right₀ _ two_ne_zero,
        Complex.sin_pi]; simp
    have hgamma_ld : logDeriv Complex.Gamma 2 = ((1 - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
      rw [← Complex.digamma_def, show (2 : ℂ) = (1 : ℕ) + 1 by norm_num,
        Complex.digamma_nat_add_one 1]; simp [harmonic]
    have hzeta_ld : logDeriv riemannZeta 2 = -L ↗ArithmeticFunction.vonMangoldt 2 := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2_re, logDeriv_apply]
      ring
    rw [logDeriv_const, Pi.zero_apply, hlhs, hpow_ld, hcos_ld, hgamma_ld, hzeta_ld] at hld
    linear_combination hld
  all_goals first
    | exact two_ne_zero | exact hpow_ne | exact hgamma2_ne | exact hcos_ne | exact hzeta2_ne
    | exact hpow_diff | exact Complex.differentiableAt_Gamma 2 h2_ne_neg
    | exact hcos_deriv.ccos.differentiableAt | exact differentiableAt_riemannZeta (by norm_num)
    | exact mul_ne_zero two_ne_zero hpow_ne
    | exact mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hgamma2_ne
    | exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hgamma2_ne) hcos_ne
    | fun_prop

/-- The imaginary part of $\zeta'(-1)$ vanishes. -/
theorem im_deriv_riemannZeta_neg_one : (deriv riemannZeta (-1 : ℂ)).im = 0 := by
  have him := congrArg Complex.im twelve_mul_deriv_riemannZeta_neg_one
  have hL_im : (L ↗ArithmeticFunction.vonMangoldt 2).im = 0 := by
    rw [LSeries, Complex.im_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)),
      show (fun n ↦ (LSeries.term ↗ArithmeticFunction.vonMangoldt 2 n).im) = fun _ ↦ 0 from
        funext fun n ↦ by
          rw [vonMangoldt_term_two_eq]; split_ifs
          · exact Complex.zero_im
          · exact Complex.ofReal_im _,
      tsum_zero]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, hL_im,
    sub_self] at him
  linarith

/-- **Strict negativity of $\mathrm{Re}\,\zeta'(-1)$**: differentiating the functional equation
of the Riemann zeta function at `s = 2` yields
$12\,\mathrm{Re}\,\zeta'(-1) = 1 - \gamma - \log(2\pi) -
\mathrm{Re}\sum_{n \ge 1} \Lambda(n) n^{-2} < 0$. -/
theorem re_deriv_riemannZeta_neg_one_lt_zero : (deriv riemannZeta (-1 : ℂ)).re < 0 := by
  have hre := congrArg Complex.re twelve_mul_deriv_riemannZeta_neg_one
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
  have hL_nonneg : 0 ≤ (L ↗ArithmeticFunction.vonMangoldt 2).re := by
    rw [LSeries, Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))]
    refine tsum_nonneg fun n ↦ ?_
    rw [vonMangoldt_term_two_eq]; split_ifs
    · exact le_rfl
    · rw [Complex.ofReal_re]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hlog_gt : 1 < Real.log (2 * Real.pi) := (Real.lt_log_iff_exp_lt Real.two_pi_pos).mpr
    (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- Nonvanishing of $\zeta'(-1)$: `deriv riemannZeta (-1 : ℂ) ≠ 0`. -/
theorem deriv_riemannZeta_neg_one_ne_zero : deriv riemannZeta (-1 : ℂ) ≠ 0 := fun h ↦ by
  have hlt := re_deriv_riemannZeta_neg_one_lt_zero
  rw [h, Complex.zero_re] at hlt; exact lt_irrefl 0 hlt

end ZetaDerivNegOne

end PaperLib.ProbabilityTheory
