/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ChebyshevFourierAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Evaluation Functional, Tail Decay, Multiplication Tail Identity, and Witnesses

This module builds on `PaperLib.Analysis.Fourier.ChebyshevFourierAlgebra` to define the
pointwise evaluation functional `evalAt` on $(\mathbb{R}/2\pi\mathbb{Z}) \times [0, 1]$ (and
`evalZero` at $t = 0$) for `FourierChebyshevAlgebra ν` ($\nu \ge 1$).

It proves uniform boundedness `‖evalAt t Ω a‖ ≤ ‖a‖`, shift/reflection/conjugation equivariance,
multiplicativity `evalAtAlgHom` on the Chebyshev-symmetric subalgebra
`chebyshevSymmetricSubalgebra ν`, the $\nu^{-(2K+1)}$ tail evaluation bound
`norm_evalZero_tailFourier_le`, the multiplication-operator tail identity
`truncFourier_mul_tailFourier_two_mul` and its norm bound, and explicit non-vacuity and sharpness
witnesses at $\nu = 11 / 10$.

## Main declarations

* `DiscreteConvolution.chebyshevEval`, `DiscreteConvolution.evalAt`,
  `DiscreteConvolution.evalZero`, `DiscreteConvolution.evalAtCLM`,
  `DiscreteConvolution.evalAtAlgHom`: pointwise evaluation on
  $\mathbb{R}/2\pi\mathbb{Z} \times [0, 1]$, operator norm bound, equivariance, and
  multiplicativity on `chebyshevSymmetricSubalgebra ν`.
* `DiscreteConvolution.norm_evalAt_tailFourier_le`,
  `DiscreteConvolution.norm_evalZero_tailFourier_le`: $\nu^{-(M+1)}$ and $\nu^{-(2K+1)}$ tail
  evaluation bounds.
* `DiscreteConvolution.truncFourier_mul_tailFourier_two_mul`,
  `DiscreteConvolution.norm_truncFourier_mul_tailFourier_two_mul_le`: multiplication-operator tail
  identity and norm estimate.
* `DiscreteConvolution.witness_fourierChebyshevWeight_eleven_tenths`,
  `DiscreteConvolution.witness_opNorm_id_sub_shiftFourier_eleven_tenths`,
  `DiscreteConvolution.witness_tailInt_sharp_eleven_tenths`,
  `DiscreteConvolution.witness_evalZero_tailFourier_sharp_eleven_tenths`,
  `DiscreteConvolution.witness_symmetricChebyshev_and_evalAt_sharp`: non-vacuity and sharpness
  witnesses for $\nu = 11 / 10$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal ComplexConjugate

namespace DiscreteConvolution

open WeightedAddLpOneAlgebra

/-! ### Evaluation functional, tail evaluation bound, and multiplication-operator tail identity -/

section EvaluationAndTail

/-- Real evaluation of the `n`-th Chebyshev polynomial of the first kind at `2 * Ω - 1`. -/
def chebyshevEval (n : ℕ) (Ω : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ n).eval (2 * Ω - 1)

/-- Pointwise evaluation functional on $\mathbb{R}/2\pi\mathbb{Z} \times [0, 1]$:
`evalAt t Ω a = ∑' (n, k), a.coeff (n, k) * exp (-I * k * t) * T_{|n|}(2Ω - 1)`. -/
def evalAt {ν : ℝ} (t Ω : ℝ) (a : FourierChebyshevAlgebra ν) : ℂ :=
  ∑' p : ℤ × ℤ, a.coeff p * Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
    (chebyshevEval p.1.natAbs Ω : ℂ)

/-- Evaluation at `t = 0` as a function of `Ω ∈ [0, 1]`. -/
def evalZero {ν : ℝ} (Ω : ℝ) (a : FourierChebyshevAlgebra ν) : ℂ := evalAt 0 Ω a

/-- Definitional equation `evalZero Ω a = evalAt 0 Ω a`. -/
theorem evalZero_def {ν : ℝ} (Ω : ℝ) (a : FourierChebyshevAlgebra ν) :
    evalZero Ω a = evalAt 0 Ω a := (rfl)

private theorem abs_chebyshevEval_le_one {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    |chebyshevEval n Ω| ≤ 1 := by
  have hx1 : -1 ≤ 2 * Ω - 1 := by linarith [hΩ.1]
  have hx2 : 2 * Ω - 1 ≤ 1 := by linarith [hΩ.2]
  rw [chebyshevEval, ← Real.cos_arccos hx1 hx2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- For `1 ≤ ν` and `Ω ∈ [0, 1]`, the evaluation series for `evalAt t Ω a` is absolutely
summable. -/
theorem summable_norm_evalAt_term {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) (a : FourierChebyshevAlgebra ν) :
    Summable fun p : ℤ × ℤ ↦
      ‖a.coeff p * Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
        (chebyshevEval p.1.natAbs Ω : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    a.summable_norm_mul_weight
  have h1 : ‖Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (p.2 : ℂ) * (t : ℂ) = ((-(p.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(chebyshevEval p.1.natAbs Ω : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chebyshevEval_le_one hΩ p.1.natAbs
  rw [norm_mul, norm_mul, h1, mul_one]
  calc ‖a.coeff p‖ * ‖(chebyshevEval p.1.natAbs Ω : ℂ)‖
      ≤ ‖a.coeff p‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖a.coeff p‖ := mul_one _
    _ ≤ ‖a.coeff p‖ * fourierChebyshevWeight ν p :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p)

/-- For `1 ≤ ν` and `Ω ∈ [0, 1]`, the evaluation series for `evalAt t Ω a` is summable. -/
theorem summable_evalAt_term {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) (a : FourierChebyshevAlgebra ν) :
    Summable fun p : ℤ × ℤ ↦
      a.coeff p * Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
        (chebyshevEval p.1.natAbs Ω : ℂ) :=
  (summable_norm_evalAt_term t hΩ a).of_norm

/-- Uniform pointwise bound `‖evalAt t Ω a‖ ≤ ‖a‖` for `Ω ∈ [0, 1]` and `1 ≤ ν`. -/
theorem norm_evalAt_le {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1)
    (a : FourierChebyshevAlgebra ν) : ‖evalAt t Ω a‖ ≤ ‖a‖ := by
  refine (norm_tsum_le_tsum_norm (summable_norm_evalAt_term t hΩ a)).trans ?_
  rw [← tsum_norm_mul_weight]
  refine (summable_norm_evalAt_term t hΩ a).tsum_le_tsum (fun p ↦ ?_) a.summable_norm_mul_weight
  have h1 : ‖Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (p.2 : ℂ) * (t : ℂ) = ((-(p.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(chebyshevEval p.1.natAbs Ω : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chebyshevEval_le_one hΩ p.1.natAbs
  rw [norm_mul, norm_mul, h1, mul_one]
  calc ‖a.coeff p‖ * ‖(chebyshevEval p.1.natAbs Ω : ℂ)‖
      ≤ ‖a.coeff p‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖a.coeff p‖ := mul_one _
    _ ≤ ‖a.coeff p‖ * fourierChebyshevWeight ν p :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p)

/-- Evaluation `evalAt t Ω` as a bounded `ℂ`-linear functional on `FourierChebyshevAlgebra ν`. -/
def evalAtCLM (ν : ℝ) [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) :
    FourierChebyshevAlgebra ν →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := evalAt t Ω
      map_add' := fun a b ↦ by
        simp only [evalAt, coeff_add, add_mul]
        exact (summable_evalAt_term t hΩ a).tsum_add (summable_evalAt_term t hΩ b)
      map_smul' := fun c a ↦ by
        simp only [evalAt, coeff_smul, RingHom.id_apply, smul_eq_mul]
        refine (tsum_congr fun p ↦ ?_).trans
          (Summable.tsum_mul_left c (summable_evalAt_term t hΩ a))
        ring }
    1 (fun a ↦ by simpa using norm_evalAt_le t hΩ a)

/-- Operator norm bound `‖evalAtCLM ν t hΩ‖ ≤ 1`. -/
theorem opNorm_evalAtCLM_le (ν : ℝ) [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) : ‖evalAtCLM ν t hΩ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation of a single mode `single (n, k) c`. -/
@[simp] theorem evalAt_single {ν : ℝ} [Fact (1 ≤ ν)] (t Ω : ℝ) (n k : ℤ) (c : ℂ) :
    evalAt t Ω (single (ω := fourierChebyshevWeight ν) (n, k) c) =
      c * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * (chebyshevEval n.natAbs Ω : ℂ) := by
  rw [evalAt, tsum_eq_single (n, k)]
  · simp
  · intro p hp; simp [coeff_single_of_ne c hp]

/-- Evaluation of `1` is `1`. -/
@[simp] theorem evalAt_one {ν : ℝ} [Fact (1 ≤ ν)] (t Ω : ℝ) :
    evalAt t Ω (1 : FourierChebyshevAlgebra ν) = 1 := by
  rw [one_def, evalAt_single]
  simp [chebyshevEval, Polynomial.Chebyshev.T_zero]

/-- Linearity of `evalAt t Ω` with respect to addition. -/
@[simp] theorem evalAt_add {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1)
    (a b : FourierChebyshevAlgebra ν) :
    evalAt t Ω (a + b) = evalAt t Ω a + evalAt t Ω b := by
  change evalAtCLM ν t hΩ (a + b) = evalAtCLM ν t hΩ a + evalAtCLM ν t hΩ b
  exact (evalAtCLM ν t hΩ).map_add a b

/-- Linearity of `evalAt t Ω` with respect to complex scalar multiplication. -/
@[simp] theorem evalAt_smul {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1)
    (c : ℂ) (a : FourierChebyshevAlgebra ν) :
    evalAt t Ω (c • a) = c * evalAt t Ω a := by
  change evalAtCLM ν t hΩ (c • a) = c • evalAtCLM ν t hΩ a
  exact (evalAtCLM ν t hΩ).map_smul c a

/-- Time-shift equivariance: `evalAt t Ω (shiftFourier ν θ a) = evalAt (t + θ) Ω a`. -/
theorem evalAt_shiftFourier {ν : ℝ} (t θ Ω : ℝ)
    (a : FourierChebyshevAlgebra ν) :
    evalAt t Ω (shiftFourier ν θ a) = evalAt (t + θ) Ω a := by
  refine tsum_congr fun ⟨n, k⟩ ↦ ?_
  rw [coeff_shiftFourier]
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * ((t + θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * a.coeff (n, k) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * (chebyshevEval n.natAbs Ω : ℂ)
      = a.coeff (n, k) * (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * (chebyshevEval n.natAbs Ω : ℂ) := by
        ring
    _ = a.coeff (n, k) * Complex.exp (-Complex.I * (k : ℂ) * ((t + θ : ℝ) : ℂ)) *
          (chebyshevEval n.natAbs Ω : ℂ) := by rw [hexp]

/-- Time-reversal equivariance: `evalAt t Ω (reflectFourier ν a) = evalAt (-t) Ω a`. -/
theorem evalAt_reflectFourier {ν : ℝ} (t Ω : ℝ)
    (a : FourierChebyshevAlgebra ν) :
    evalAt t Ω (reflectFourier ν a) = evalAt (-t) Ω a := by
  refine (reflectEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨n, k⟩ ↦ ?_)
  simp only [reflectEquiv_apply, coeff_reflectFourier, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * ((-t : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]

/-- Complex conjugation equivariance: `evalAt t Ω (conjFourier ν a) = star (evalAt t Ω a)`. -/
theorem evalAt_conjFourier {ν : ℝ} (t Ω : ℝ)
    (a : FourierChebyshevAlgebra ν) :
    evalAt t Ω (conjFourier ν a) = star (evalAt t Ω a) := by
  have hstar : star (evalAt t Ω a) = ∑' p : ℤ × ℤ,
      star (a.coeff p * Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
        (chebyshevEval p.1.natAbs Ω : ℂ)) :=
    Complex.conjCLE.map_tsum
  rw [hstar]
  refine (reflectEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨n, k⟩ ↦ ?_)
  simp only [reflectEquiv_apply, coeff_conjFourier, neg_neg, star_mul]
  have hre : star (chebyshevEval n.natAbs Ω : ℂ) = (chebyshevEval n.natAbs Ω : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hexp : star (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
  rw [hre, hexp]; ring

private theorem evalAt_eq_tsum_exp_of_mem {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) {a : FourierChebyshevAlgebra ν}
    (ha : a ∈ chebyshevSymmetricSubalgebra ν) :
    evalAt t Ω a = ∑' p : ℤ × ℤ, a.coeff p *
      Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ) +
        Complex.I * (p.1 : ℂ) * (Real.arccos (2 * Ω - 1) : ℂ)) := by
  let φ : ℝ := Real.arccos (2 * Ω - 1)
  have hx1 : -1 ≤ 2 * Ω - 1 := by linarith [hΩ.1]
  have hx2 : 2 * Ω - 1 ≤ 1 := by linarith [hΩ.2]
  have hcos : Real.cos φ = 2 * Ω - 1 := Real.cos_arccos hx1 hx2
  let χpos : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ) + Complex.I * (p.1 : ℂ) * (φ : ℂ))
  let χneg : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ) - Complex.I * (p.1 : ℂ) * (φ : ℂ))
  have hnorm_pos (p : ℤ × ℤ) : ‖χpos p‖ = 1 := by
    dsimp only [χpos]
    rw [show -Complex.I * (p.2 : ℂ) * (t : ℂ) + Complex.I * (p.1 : ℂ) * (φ : ℂ) =
        (((p.1 : ℝ) * φ - (p.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_neg (p : ℤ × ℤ) : ‖χneg p‖ = 1 := by
    dsimp only [χneg]
    rw [show -Complex.I * (p.2 : ℂ) * (t : ℂ) - Complex.I * (p.1 : ℂ) * (φ : ℂ) =
        ((-(p.1 : ℝ) * φ - (p.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hs_pos : Summable fun p : ℤ × ℤ ↦ a.coeff p * χpos p :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by
        rw [norm_mul, hnorm_pos p, mul_one]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p))
      a.summable_norm_mul_weight
  have hs_neg : Summable fun p : ℤ × ℤ ↦ a.coeff p * χneg p :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by
        rw [norm_mul, hnorm_neg p, mul_one]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p))
      a.summable_norm_mul_weight
  have hhalf : (∑' p : ℤ × ℤ, a.coeff p * χneg p) = ∑' p : ℤ × ℤ, a.coeff p * χpos p := by
    refine (chebyshevFlipEquiv.tsum_eq _).symm.trans (tsum_congr fun ⟨n, k⟩ ↦ ?_)
    change a.coeff (-n, k) * χneg (-n, k) = a.coeff (n, k) * χpos (n, k)
    rw [ha n k]; congr 1
    simp only [χneg, χpos]; congr 1; push_cast; ring
  have hterm (p : ℤ × ℤ) :
      a.coeff p * Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
        (chebyshevEval p.1.natAbs Ω : ℂ) =
      (2 : ℂ)⁻¹ * (a.coeff p * χpos p + a.coeff p * χneg p) := by
    have hT : (chebyshevEval p.1.natAbs Ω : ℂ) =
        (Complex.exp (Complex.I * (p.1 : ℂ) * (φ : ℂ)) +
          Complex.exp (-Complex.I * (p.1 : ℂ) * (φ : ℂ))) / 2 := by
      rw [chebyshevEval, ← hcos, Polynomial.Chebyshev.T_natAbs,
        Polynomial.Chebyshev.T_real_cos, Complex.ofReal_cos, Complex.cos]
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hT]; simp only [χpos, χneg, sub_eq_add_neg, Complex.exp_add, ← neg_mul]; ring
  calc evalAt t Ω a
      = ∑' p : ℤ × ℤ, (2 : ℂ)⁻¹ * (a.coeff p * χpos p + a.coeff p * χneg p) :=
        tsum_congr hterm
    _ = (2 : ℂ)⁻¹ * ∑' p : ℤ × ℤ, (a.coeff p * χpos p + a.coeff p * χneg p) :=
        tsum_mul_left
    _ = (2 : ℂ)⁻¹ * ((∑' p : ℤ × ℤ, a.coeff p * χpos p) + ∑' p : ℤ × ℤ, a.coeff p * χneg p) := by
        rw [hs_pos.tsum_add hs_neg]
    _ = ∑' p : ℤ × ℤ, a.coeff p * χpos p := by rw [hhalf]; ring

/-- On the Chebyshev-symmetric subalgebra `chebyshevSymmetricSubalgebra ν`, `evalAt t Ω` is
multiplicative (`evalAt t Ω (a * b) = evalAt t Ω a * evalAt t Ω b`). -/
theorem evalAt_mul_of_mem {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) {a b : FourierChebyshevAlgebra ν}
    (ha : a ∈ chebyshevSymmetricSubalgebra ν) (hb : b ∈ chebyshevSymmetricSubalgebra ν) :
    evalAt t Ω (a * b) = evalAt t Ω a * evalAt t Ω b := by
  let φ : ℝ := Real.arccos (2 * Ω - 1)
  let χ : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ) + Complex.I * (p.1 : ℂ) * (φ : ℂ))
  have hnorm (p : ℤ × ℤ) : ‖χ p‖ = 1 := by
    dsimp only [χ]
    rw [show -Complex.I * (p.2 : ℂ) * (t : ℂ) + Complex.I * (p.1 : ℂ) * (φ : ℂ) =
        (((p.1 : ℝ) * φ - (p.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmul (p q : ℤ × ℤ) : χ (p + q) = χ p * χ q := by
    simp only [χ, Prod.fst_add, Prod.snd_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hsa : Summable fun p : ℤ × ℤ ↦ ‖a.coeff p * χ p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by
        rw [norm_mul, hnorm p, mul_one]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p))
      a.summable_norm_mul_weight
  have hsb : Summable fun p : ℤ × ℤ ↦ ‖b.coeff p * χ p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by
        rw [norm_mul, hnorm p, mul_one]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_fourierChebyshevWeight Fact.out p))
      b.summable_norm_mul_weight
  have hF : Summable fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ (a.coeff q.1 * χ q.1) * (b.coeff q.2 * χ q.2) :=
    Summable.of_norm <| (hsa.mul_of_nonneg hsb (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun q ↦ (norm_mul _ _).symm
  let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun q ↦ (q.2 + q.1, q.1), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have he : (∑' q : (ℤ × ℤ) × (ℤ × ℤ), (a.coeff (e q).1 * χ (e q).1) *
      (b.coeff (e q).2 * χ (e q).2)) =
      ∑' q : (ℤ × ℤ) × (ℤ × ℤ), (a.coeff q.1 * χ q.1) * (b.coeff q.2 * χ q.2) :=
    e.tsum_eq fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ (a.coeff q.1 * χ q.1) * (b.coeff q.2 * χ q.2)
  have he_prod : (∑' q : (ℤ × ℤ) × (ℤ × ℤ), (a.coeff (e q).1 * χ (e q).1) *
      (b.coeff (e q).2 * χ (e q).2)) =
      ∑' p : ℤ × ℤ, ∑' q : ℤ × ℤ, (a.coeff q * χ q) * (b.coeff (p - q) * χ (p - q)) :=
    (e.summable_iff.2 hF).tsum_prod
  have hab_mem : a * b ∈ chebyshevSymmetricSubalgebra ν :=
    (chebyshevSymmetricSubalgebra ν).mul_mem ha hb
  rw [evalAt_eq_tsum_exp_of_mem t hΩ hab_mem, evalAt_eq_tsum_exp_of_mem t hΩ ha,
    evalAt_eq_tsum_exp_of_mem t hΩ hb]
  change (∑' p : ℤ × ℤ, (a * b).coeff p * χ p) =
    (∑' p : ℤ × ℤ, a.coeff p * χ p) * ∑' p : ℤ × ℤ, b.coeff p * χ p
  rw [tsum_mul_tsum_of_summable_norm hsa hsb, ← he, he_prod]
  refine tsum_congr fun p ↦ ?_
  rw [coeff_mul_apply]
  refine ((summable_coeff_mul_sub a b p).tsum_mul_right (χ p)).symm.trans (tsum_congr fun q ↦ ?_)
  have hp : χ p = χ q * χ (p - q) := by
    simpa only [add_sub_cancel] using hmul q (p - q)
  rw [hp]; ring

/-- Evaluation `evalAt t Ω` as a unital `ℂ`-algebra homomorphism from
`chebyshevSymmetricSubalgebra ν` into `ℂ`. -/
def evalAtAlgHom (ν : ℝ) [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) :
    chebyshevSymmetricSubalgebra ν →ₐ[ℂ] ℂ where
  toFun a := evalAt t Ω a.1
  map_one' := evalAt_one t Ω
  map_mul' a b := evalAt_mul_of_mem t hΩ a.2 b.2
  map_zero' := by
    change evalAtCLM ν t hΩ 0 = 0
    exact (evalAtCLM ν t hΩ).map_zero
  map_add' a b := evalAt_add t hΩ a.1 b.1
  commutes' c := by
    change evalAt t Ω (algebraMap ℂ (FourierChebyshevAlgebra ν) c) = c
    rw [algebraMap_eq_single, evalAt_single]
    simp [chebyshevEval, Polynomial.Chebyshev.T_zero]

/-- Tail evaluation decay bound: for any `t : ℝ`, `Ω ∈ [0, 1]`, `M : ℕ`, and `1 ≤ ν`,
`‖evalAt t Ω (tailFourier ν M a)‖ ≤ ‖a‖ / ν ^ (M + 1)`. -/
theorem norm_evalAt_tailFourier_le {ν : ℝ} [Fact (1 ≤ ν)] (t : ℝ) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖evalAt t Ω (tailFourier ν M a)‖ ≤ ‖a‖ / ν ^ (M + 1) := by
  have hν : 1 ≤ ν := Fact.out
  have hνpos : 0 < ν ^ (M + 1) := pow_pos (lt_of_lt_of_le zero_lt_one hν) _
  rw [le_div_iff₀ hνpos]
  calc ‖evalAt t Ω (tailFourier ν M a)‖ * ν ^ (M + 1)
      ≤ (∑' p : ℤ × ℤ, ‖(tailFourier ν M a).coeff p *
          Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
          (chebyshevEval p.1.natAbs Ω : ℂ)‖) * ν ^ (M + 1) :=
        mul_le_mul_of_nonneg_right
          (norm_tsum_le_tsum_norm (summable_norm_evalAt_term t hΩ (tailFourier ν M a))) hνpos.le
    _ = ∑' p : ℤ × ℤ, ‖(tailFourier ν M a).coeff p *
          Complex.exp (-Complex.I * (p.2 : ℂ) * (t : ℂ)) *
          (chebyshevEval p.1.natAbs Ω : ℂ)‖ * ν ^ (M + 1) :=
        tsum_mul_right.symm
    _ ≤ ∑' p : ℤ × ℤ, ‖a.coeff p‖ * fourierChebyshevWeight ν p := by
        refine ((summable_norm_evalAt_term t hΩ (tailFourier ν M a)).mul_right _).tsum_le_tsum
          (fun p ↦ ?_) a.summable_norm_mul_weight
        rcases p with ⟨n, k⟩
        by_cases hk : M < k.natAbs
        · have h1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
            rw [show -Complex.I * (k : ℂ) * (t : ℂ) = ((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖(chebyshevEval n.natAbs Ω : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chebyshevEval_le_one hΩ n.natAbs
          have hpow : ν ^ (M + 1) ≤ fourierChebyshevWeight ν (n, k) :=
            pow_le_pow_right₀ hν hk
          rw [coeff_tailFourier]; simp only [hk, ↓reduceIte, norm_mul, h1, mul_one]
          calc ‖a.coeff (n, k)‖ * ‖(chebyshevEval n.natAbs Ω : ℂ)‖ * ν ^ (M + 1)
              ≤ (‖a.coeff (n, k)‖ * 1) * ν ^ (M + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                  hνpos.le
            _ = ‖a.coeff (n, k)‖ * ν ^ (M + 1) := by rw [mul_one]
            _ ≤ ‖a.coeff (n, k)‖ * fourierChebyshevWeight ν (n, k) :=
                mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        · simp [coeff_tailFourier, hk, mul_nonneg (norm_nonneg _)
            (IsSubmultiplicativeWeight.nonneg (fourierChebyshevWeight ν) _)]
    _ = ‖a‖ := tsum_norm_mul_weight a

/-- Tail evaluation bound at `t = 0`:
`‖evalZero Ω (tailFourier ν (2 * K) a)‖ ≤ ‖a‖ / ν ^ (2 * K + 1)`. -/
theorem norm_evalZero_tailFourier_le {ν : ℝ} [Fact (1 ≤ ν)] {Ω : ℝ}
    (hΩ : Ω ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) (a : FourierChebyshevAlgebra ν) :
    ‖evalZero Ω (tailFourier ν (2 * K) a)‖ ≤ ‖a‖ / ν ^ (2 * K + 1) :=
  norm_evalAt_tailFourier_le 0 hΩ (2 * K) a

/-- Multiplication-operator tail identity:
`truncFourier ν K (φ * tailFourier ν (2 * K) ψ) =`
`truncFourier ν K (tailFourier ν K φ * tailFourier ν (2 * K) ψ)`. -/
theorem truncFourier_mul_tailFourier_two_mul {ν : ℝ} [Fact (1 ≤ ν)] (K : ℕ)
    (φ ψ : FourierChebyshevAlgebra ν) :
    truncFourier ν K (φ * tailFourier ν (2 * K) ψ) =
      truncFourier ν K (tailFourier ν K φ * tailFourier ν (2 * K) ψ) := by
  apply ext_coeff; rintro ⟨n, k⟩
  simp only [coeff_truncFourier]
  split_ifs with hk
  · simp only [coeff_mul_apply]
    refine tsum_congr fun ⟨m, j⟩ ↦ ?_
    by_cases hj : K < j.natAbs
    · simp [coeff_tailFourier, hj]
    · have hkj : (k - j).natAbs ≤ 2 * K := by
        have hjle : j.natAbs ≤ K := Nat.not_lt.1 hj
        exact (Int.natAbs_sub_le k j).trans (by omega)
      simp [coeff_tailFourier, hj, Nat.not_lt.2 hkj]
  · rfl

/-- Norm bound for the truncated product with a `2K`-tail:
`‖truncFourier ν K (φ * tailFourier ν (2 * K) ψ)‖ ≤ ‖tailFourier ν K φ‖ * ‖ψ‖`. -/
theorem norm_truncFourier_mul_tailFourier_two_mul_le {ν : ℝ} [Fact (1 ≤ ν)] (K : ℕ)
    (φ ψ : FourierChebyshevAlgebra ν) :
    ‖truncFourier ν K (φ * tailFourier ν (2 * K) ψ)‖ ≤ ‖tailFourier ν K φ‖ * ‖ψ‖ := by
  rw [truncFourier_mul_tailFourier_two_mul]
  calc ‖truncFourier ν K (tailFourier ν K φ * tailFourier ν (2 * K) ψ)‖
      ≤ ‖tailFourier ν K φ * tailFourier ν (2 * K) ψ‖ := norm_truncFourier_le ν K _
    _ ≤ ‖tailFourier ν K φ‖ * ‖tailFourier ν (2 * K) ψ‖ :=
        WeightedAddLpOneAlgebra.norm_mul_le _ _
    _ ≤ ‖tailFourier ν K φ‖ * ‖ψ‖ :=
        mul_le_mul_of_nonneg_left (norm_tailFourier_le ν (2 * K) ψ) (norm_nonneg _)

end EvaluationAndTail

/-! ### Non-vacuity and sharpness witnesses for `ν = 11 / 10` -/

section Witnesses

/-- Non-vacuity and strict submultiplicativity witness at `ν = 11 / 10`:
`single (0, 1) 1 * single (0, -1) 1 = 1` has norm `1 < 121 / 100 = ‖a‖ * ‖b‖`. -/
theorem witness_fourierChebyshevWeight_eleven_tenths :
    let _ : Fact (1 ≤ (11 / 10 : ℝ)) := ⟨by norm_num⟩
    let a : FourierChebyshevAlgebra (11 / 10) := single (0, 1) 1
    let b : FourierChebyshevAlgebra (11 / 10) := single (0, -1) 1
    IsSubmultiplicativeWeight (fourierChebyshevWeight (11 / 10)) ∧
      a * b = 1 ∧ ‖a * b‖ = 1 ∧ ‖a‖ * ‖b‖ = 121 / 100 ∧ ‖a * b‖ < ‖a‖ * ‖b‖ := by
  intro _ a b
  have ha : ‖a‖ = 11 / 10 := by simp [a, fourierChebyshevWeight_def]
  have hb : ‖b‖ = 11 / 10 := by simp [b, fourierChebyshevWeight_def]
  have hmul : a * b = 1 := by
    simp [a, b, single_mul_single, one_def]
    rfl
  refine ⟨instIsSubmultiplicativeWeightFourierChebyshev (11 / 10), hmul, ?_, ?_, ?_⟩
  · rw [hmul, norm_one]
  · rw [ha, hb]; norm_num
  · rw [hmul, norm_one, ha, hb]; norm_num

/-- Sharpness witness for `I - shiftFourier` at `ν = 11 / 10` with angles `4π/3` and `8π/3`. -/
theorem witness_opNorm_id_sub_shiftFourier_eleven_tenths :
    let _ : Fact (1 ≤ (11 / 10 : ℝ)) := ⟨by norm_num⟩
    ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra (11 / 10)) -
        shiftFourier (11 / 10) (4 * Real.pi / 3)‖ = Real.sqrt 3 ∧
      ‖ContinuousLinearMap.id ℂ (FourierChebyshevAlgebra (11 / 10)) -
        shiftFourier (11 / 10) (8 * Real.pi / 3)‖ = Real.sqrt 3 := by
  intro _
  exact ⟨opNorm_id_sub_shiftFourier_four_pi_div_three (11 / 10),
    opNorm_id_sub_shiftFourier_eight_pi_div_three (11 / 10)⟩

/-- Sharpness witness for `tailInt` at `ν = 11 / 10` and `K = 70`:
`‖tailInt (11 / 10) 70‖ = 1 / 71`, attained on `single (0, 71) 1`. -/
theorem witness_tailInt_sharp_eleven_tenths :
    let _ : Fact (1 ≤ (11 / 10 : ℝ)) := ⟨by norm_num⟩
    let a : FourierChebyshevAlgebra (11 / 10) := single (0, 71) 1
    ‖tailInt (11 / 10) 70 a‖ = (1 / 71 : ℝ) * ‖a‖ ∧
      ‖tailInt (11 / 10) 70‖ = (1 / 71 : ℝ) := by
  intro _ a
  have ha_pos : 0 < ‖a‖ := by simp [a, fourierChebyshevWeight_def]
  have hact : tailInt (11 / 10) 70 a = single (0, 71) ((Complex.I * (71 : ℂ))⁻¹) := by
    apply ext_coeff; rintro ⟨n, k⟩
    by_cases hp : (n, k) = (0, 71)
    · rw [hp, coeff_tailInt_of_gt (hk := by decide), coeff_single_self, coeff_single_self,
        one_div]
      rfl
    · by_cases hk : 70 < k.natAbs
      · rw [coeff_tailInt_of_gt (hk := hk), coeff_single_of_ne _ hp, coeff_single_of_ne _ hp,
          zero_div]
      · rw [coeff_tailInt_of_le (hk := Nat.not_lt.1 hk), coeff_single_of_ne _ hp]
  have hnorm : ‖tailInt (11 / 10) 70 a‖ = (1 / 71 : ℝ) * ‖a‖ := by
    rw [hact, norm_single, norm_inv, norm_mul, Complex.norm_I, one_mul,
      show (71 : ℂ) = ((71 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    simp [a, one_div]
  refine ⟨hnorm, le_antisymm ?_ ?_⟩
  · have h := opNorm_tailInt_le (11 / 10) 70
    norm_num at h; exact h
  · have hratio := (tailInt (11 / 10) 70).ratio_le_opNorm a
    rwa [hnorm, mul_div_cancel_right₀ _ ha_pos.ne'] at hratio

/-- Sharpness witness for the tail evaluation bound at `ν = 11 / 10` and `Ω = 1`:
`a = single (0, 2 * K + 1) 1` achieves `‖evalZero 1 (tailFourier (11 / 10) (2 * K) a)‖ = 1`
and `‖a‖ / (11 / 10) ^ (2 * K + 1) = 1`. -/
theorem witness_evalZero_tailFourier_sharp_eleven_tenths (K : ℕ) :
    let _ : Fact (1 ≤ (11 / 10 : ℝ)) := ⟨by norm_num⟩
    let a : FourierChebyshevAlgebra (11 / 10) := single ((0 : ℤ), (2 * (K : ℤ) + 1)) 1
    evalZero 1 (tailFourier (11 / 10) (2 * K) a) = 1 ∧
      ‖evalZero 1 (tailFourier (11 / 10) (2 * K) a)‖ = ‖a‖ / (11 / 10 : ℝ) ^ (2 * K + 1) := by
  intro _ a
  have htail : tailFourier (11 / 10) (2 * K) a = a := by
    apply ext_coeff; rintro ⟨n, k⟩
    by_cases hp : (n, k) = ((0 : ℤ), (2 * (K : ℤ) + 1))
    · have hk : 2 * K < (2 * (K : ℤ) + 1).natAbs := by omega
      rw [hp]; simp [a, hk]
    · simp [a, coeff_single_of_ne _ hp]
  have heval : evalZero 1 (tailFourier (11 / 10) (2 * K) a) = 1 := by
    rw [htail, evalZero_def, evalAt_single]
    simp [chebyshevEval, Polynomial.Chebyshev.T_zero]
  have ha_norm : ‖a‖ = (11 / 10 : ℝ) ^ (2 * K + 1) := by
    simp only [a, norm_single, norm_one, one_mul, fourierChebyshevWeight_def]
    congr 1
  refine ⟨heval, ?_⟩
  rw [heval, norm_one, ha_norm, div_self (pow_ne_zero _ (by norm_num))]

/-- Non-vacuity and sharpness witnesses for `SymmetricChebyshev (11 / 10)` and `evalAt`
multiplicativity:
1. `single (1, 0) 1 + single (-1, 0) 1 ∈ SymmetricChebyshev (11 / 10)`,
2. `single (0, 1) 1 ∉ SymmetricChebyshev (11 / 10)` (nonzero Fourier mode `k = 1`),
3. `single (1, 0) 1 ∉ chebyshevSymmetricSubalgebra (11 / 10)` (not even in `n`),
4. `c = single (1, 0) 1 - single (-1, 0) 1` fails `evalAt 0 (3 / 4)` multiplicativity:
   `evalAt 0 (3 / 4) (c * c) = -3 ≠ 0 = evalAt 0 (3 / 4) c * evalAt 0 (3 / 4) c`. -/
theorem witness_symmetricChebyshev_and_evalAt_sharp :
    let _ : Fact (1 ≤ (11 / 10 : ℝ)) := ⟨by norm_num⟩
    let s : FourierChebyshevAlgebra (11 / 10) := single (1, 0) 1 + single (-1, 0) 1
    let u : FourierChebyshevAlgebra (11 / 10) := single (0, 1) 1
    let v : FourierChebyshevAlgebra (11 / 10) := single (1, 0) 1
    let c : FourierChebyshevAlgebra (11 / 10) := single (1, 0) 1 - single (-1, 0) 1
    s ∈ SymmetricChebyshev (11 / 10) ∧
      u ∉ SymmetricChebyshev (11 / 10) ∧
      v ∉ chebyshevSymmetricSubalgebra (11 / 10) ∧
      evalAt 0 (3 / 4) (c * c) ≠ evalAt 0 (3 / 4) c * evalAt 0 (3 / 4) c := by
  intro _ s u v c
  have hne1 : ((-1 : ℤ), (0 : ℤ)) ≠ (1, 0) := by decide
  have hne2 : ((1 : ℤ), (0 : ℤ)) ≠ (-1, 0) := by decide
  refine ⟨⟨fun n k ↦ ?_, fun n k hk ↦ ?_⟩, ?_, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0
      by_cases hn1 : n = 1
      · subst hn1; simp [s, coeff_single_of_ne _ hne1, coeff_single_of_ne _ hne2]
      · by_cases hnm1 : n = -1
        · subst hnm1; simp [s, coeff_single_of_ne _ hne1, coeff_single_of_ne _ hne2]
        · have h1 : (-n, (0 : ℤ)) ≠ (1, 0) := fun h ↦ hnm1 (by
            have := congrArg Prod.fst h; omega)
          have h2 : (-n, (0 : ℤ)) ≠ (-1, 0) := fun h ↦ hn1 (by
            have := congrArg Prod.fst h; omega)
          have h3 : (n, (0 : ℤ)) ≠ (1, 0) := fun h ↦ hn1 (congrArg Prod.fst h)
          have h4 : (n, (0 : ℤ)) ≠ (-1, 0) := fun h ↦ hnm1 (congrArg Prod.fst h)
          simp only [s, coeff_add, coeff_single_of_ne _ h1, coeff_single_of_ne _ h2,
            coeff_single_of_ne _ h3, coeff_single_of_ne _ h4]
    · have h1 : (-n, k) ≠ (1, 0) := fun h ↦ hk0 (congrArg Prod.snd h)
      have h2 : (-n, k) ≠ (-1, 0) := fun h ↦ hk0 (congrArg Prod.snd h)
      have h3 : (n, k) ≠ (1, 0) := fun h ↦ hk0 (congrArg Prod.snd h)
      have h4 : (n, k) ≠ (-1, 0) := fun h ↦ hk0 (congrArg Prod.snd h)
      simp only [s, coeff_add, coeff_single_of_ne _ h1, coeff_single_of_ne _ h2,
        coeff_single_of_ne _ h3, coeff_single_of_ne _ h4]
  · have h3 : (n, k) ≠ (1, 0) := fun h ↦ hk (congrArg Prod.snd h)
    have h4 : (n, k) ≠ (-1, 0) := fun h ↦ hk (congrArg Prod.snd h)
    simp only [s, coeff_add, coeff_single_of_ne _ h3, coeff_single_of_ne _ h4, add_zero]
  · intro hu
    have h0 := hu.2 0 1 one_ne_zero
    simp [u] at h0
  · intro hv
    have h0 := hv 1 0
    simp [v, coeff_single_of_ne _ hne1] at h0
  · have hcc : c * c = single (2, 0) 1 + (-2 : ℂ) • single (0, 0) 1 + single (-2, 0) 1 := by
      simp only [c, sub_mul, mul_sub, single_mul_single, one_mul]
      rw [show ((1 : ℤ), (0 : ℤ)) + (1, 0) = (2, 0) by decide,
        show ((-1 : ℤ), (0 : ℤ)) + (1, 0) = (0, 0) by decide,
        show ((1 : ℤ), (0 : ℤ)) + (-1, 0) = (0, 0) by decide,
        show ((-1 : ℤ), (0 : ℤ)) + (-1, 0) = (-2, 0) by decide]
      rw [show (-2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
      abel
    have hec : evalAt 0 (3 / 4) c = 0 := by
      have hΩ : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      simp only [c, sub_eq_add_neg, ← single_neg]
      rw [evalAt_add 0 hΩ, evalAt_single, evalAt_single]
      simp [chebyshevEval, Polynomial.Chebyshev.T_one]
    have hecc : evalAt 0 (3 / 4) (c * c) = -3 := by
      have hΩ : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      rw [hcc, evalAt_add 0 hΩ, evalAt_add 0 hΩ, evalAt_smul 0 hΩ, evalAt_single, evalAt_single,
        evalAt_single]
      simp [chebyshevEval, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_zero]
      norm_num
    rw [hecc, hec, mul_zero]
    norm_num

end Witnesses

end DiscreteConvolution
