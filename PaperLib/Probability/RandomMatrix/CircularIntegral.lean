module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.RandomMatrix.CircularBesselCongruence
import PaperLib.Probability.RandomMatrix.DysonCircularExp
import PaperLib.Probability.RandomMatrix.LaguerreSelbergBeta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Laguerre--Selberg and Circular Dyson--Bessel Integrals

Unconditional proofs under standard Lean axioms, corollaries, dimension-one specializations, and
hypothesis-sharpness counterexamples for Laguerre--Selberg beta integrals and circular random matrix
integrals across the three Dyson symmetry classes $\beta \in \{1, 2, 4\}$:

1. **Multivariate Laguerre--Selberg and circular Dyson--Bessel theorems**:
   * `ProbabilityTheory.laguerreSelberg_integral`: multivariate Laguerre--Selberg beta integral
     over $(0, \infty)^d$ (via `LaguerreSelbergBeta`).
   * `ProbabilityTheory.dysonCircular_exp_integral`: circular Dyson--Selberg trigonometric
     exponential integral over $[0, 2\pi]^d$ (via `DysonCircularExp`).
   * `ProbabilityTheory.circular_matrixBessel_congruence_of_ne_zero`: circular congruence
     invariance of the dual matrix Bessel integral for nonvanishing parameters $q_n \neq 0$ (via
     `CircularBesselCongruence`).
2. **Full-space extension and signed unit-circle Vandermonde evaluation**:
   * `ProbabilityTheory.circular_matrixBessel_congruence`: circular matrix Bessel congruence
     invariance for all $q : \mathrm{Fin}\,d \to \mathbb{C}$.
   * `ProbabilityTheory.circular_signedVandermonde_exp_integral`: closed-form evaluation of the
     signed unit-circle Vandermonde exponential integral for $c \le a$.
3. **Dimension-one specializations and sharpness counterexamples**:
   * `ProbabilityTheory.laguerreSelberg_integral_dim_one`,
     `ProbabilityTheory.dysonCircular_exp_integral_dim_one`,
     `ProbabilityTheory.circular_matrixBessel_congruence_dim_one`, and
     `ProbabilityTheory.laguerreSelberg_not_integrable_of_xi_neg_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Multivariate Laguerre--Selberg and Circular Dyson--Bessel Integrals -/

/-- **Laguerre--Selberg beta integral** (Selberg 1944, *Norsk Mat. Tidsskr.* 26, 71--78; Mehta,
*Random Matrices*, 3rd ed., Academic Press 2004, Ch. 17, Eq. (17.6.5)): for $d \in \mathbb{N}$,
$\gamma_1 > 0$, $\mathrm{Re}\,\tilde{\beta} > 0$, and $\mathrm{Re}\,\xi > -1$, the multivariate
Laguerre--Selberg integral over $(0, \infty)^d$ evaluates in closed form as a ratio of Gamma
products. Proved unconditionally under standard Lean axioms. -/
theorem laguerreSelberg_integral
    (d : ℕ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {βtilde ξ : ℂ}
    (hβ : 0 < βtilde.re) (hξ : -1 < ξ.re) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
      (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
        ∏ n : Fin d, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ) =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2) *
          Complex.Gamma (1 + βtilde / 2)) :=
  laguerreSelberg_beta_integral d hγ₁ hβ hξ

/-- **Circular Dyson--Selberg exponential integral** (Dyson 1962, *J. Math. Phys.* 3, 140--156;
Mehta, *Random Matrices*, 3rd ed., Academic Press 2004, Ch. 10 & Ch. 17;
Littelmann--Sommers--Zirnbauer 2008, *Commun. Math. Phys.* 283, 343--395, Section 4.3): for all
$d, m \in \mathbb{N}$ and $z, \tilde{\beta} \in \mathbb{C}$ with $\mathrm{Re}\,\tilde{\beta} > 0$,
integrating $\prod_{n < k} |2 \sin((\varphi_n - \varphi_k)/2)|^{\tilde{\beta}}$ against
$\prod_n \exp(z e^{i\varphi_n}) e^{-i m \varphi_n}$ over $[0, 2\pi]^d$ evaluates to $z^{m d}$
times a product of Gamma ratios. Proved unconditionally under standard Lean axioms. -/
theorem dysonCircular_exp_integral
    (d m : ℕ) (z : ℂ) {βtilde : ℂ} (hβ : 0 < βtilde.re) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
        ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde) *
        (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))) /
        ((2 * Real.pi : ℂ) ^ d) =
      z ^ (m * d) *
        ∏ n ∈ Finset.Icc (1 : ℕ) d,
          Complex.Gamma (1 + (n : ℂ) * βtilde / 2) /
            (Complex.Gamma (1 + βtilde / 2) *
              Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * βtilde / 2)) :=
  dysonCircular_exp_beta_integral d m z hβ

/-- **Circular matrix Bessel congruence invariance** (Dyson 1962, *J. Math. Phys.* 3, 140--156;
Mehta, *Random Matrices*, 3rd ed., Academic Press 2004, Ch. 10; Kieburg--Gronqvist--Guhr 2009,
*J. Phys. A: Math. Theor.* 42, 275205): for $c \le a$ and nonvanishing diagonal entries
$q_n \neq 0$, integrating the dual matrix Bessel kernel against `signedUnitCircleVandermonde` and
the superbosonization character over $[0, 2\pi]^d$ factors out $(\prod_n q_n)^{a - c}$.
Proved unconditionally under standard Lean axioms. -/
theorem circular_matrixBessel_congruence_of_ne_zero
    (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a)
    (q : Fin d → ℂ) (_hq : ∀ n : Fin d, q n ≠ 0) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) q *
        signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    (∏ n : Fin d, q n) ^ (a - c) *
      ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (fun _ ↦ 1) *
          signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) :=
  circular_matrixBessel_congruence_beta β hca q

/-! ### Section 2: Full-Space Circular Congruence and Signed Vandermonde Exponential Integral -/

/-- Circular congruence invariance of the matrix Bessel integral for all parameter vectors
`q : Fin d → ℂ`, proved unconditionally under standard Lean axioms. -/
theorem circular_matrixBessel_congruence
    (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a) (q : Fin d → ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) q *
        signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    (∏ n : Fin d, q n) ^ (a - c) *
      ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (fun _ ↦ 1) *
          signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) :=
  circular_matrixBessel_congruence_beta β hca q

/-- Closed-form evaluation of the signed unit-circle Vandermonde exponential integral over
$[0, 2\pi]^d$ for $c \le a$, combining `signedUnitCircleVandermonde_eq_of_mem_Icc` with
`dysonCircular_exp_integral`. -/
theorem circular_signedVandermonde_exp_integral
    (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a) (z : ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) * z ^ ((a - c) * d) *
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + 2 * (n : ℂ) / (β : ℂ)) /
          (Complex.Gamma (1 + 2 / (β : ℂ)) *
            Complex.Gamma (((a - c : ℕ) : ℂ) + 1 + 2 * ((n : ℂ) - 1) / (β : ℂ))) := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hβ_cast : ((4 / (β : ℕ) : ℕ) : ℂ) = 4 / (β : ℂ) := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num
  have hβ_re : 0 < (4 / (β : ℂ)).re := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num
  have hkap : (1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) =
      -((a - c : ℕ) : ℝ) - 2 * ((d : ℝ) - 1) / (β : ℝ) := by
    rw [gamma1_mul_superbosonizationKappa, Nat.cast_sub hca]; ring
  have hcongr :
      ∫ φ in S,
        signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (Complex.I *
              ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
              (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
      ∫ φ in S,
        Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
          ((∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
            ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℂ))) *
            (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
              Complex.exp (-Complex.I * ((a - c : ℕ) : ℂ) * (φ n : ℂ))) /
            ((2 * Real.pi : ℂ) ^ d)) := by
    refine setIntegral_congr_fun hS_meas fun φ hφ ↦ ?_
    have hmem : ∀ n : Fin d, φ n ∈ Set.Icc 0 (2 * Real.pi) := fun n ↦ hφ n (Set.mem_univ n)
    rw [signedUnitCircleVandermonde_eq_of_mem_Icc β d φ hmem]
    have hsin_pow :
        (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℕ))) =
        ∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℂ)) := by
      refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← hβ_cast, Complex.cpow_natCast]
    have hphase :
        Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
          (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (Complex.I *
              ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) * (φ n : ℂ))) =
        ∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (-Complex.I * ((a - c : ℕ) : ℂ) * (φ n : ℂ)) := by
      rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, hkap]
      congr 2; push_cast; ring
    rw [hsin_pow]
    calc Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
          Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
          (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
            ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℂ))) *
          (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (Complex.I *
              ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) * (φ n : ℂ))) /
          ((2 * Real.pi : ℂ) ^ d)
        = Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
          ((∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
            ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℂ))) *
            (Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
              (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
                Complex.exp (Complex.I *
                  ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
                  (φ n : ℂ)))) /
            ((2 * Real.pi : ℂ) ^ d)) := by ring
      _ = _ := by rw [hphase]
  rw [show Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) = S from rfl,
    hcongr, integral_const_mul, dysonCircular_exp_integral d (a - c) z hβ_re, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have h1 : (n : ℂ) * (4 / (β : ℂ)) / 2 = 2 * (n : ℂ) / (β : ℂ) := by ring
  have h2 : (4 / (β : ℂ)) / 2 = 2 / (β : ℂ) := by ring
  have h3 : ((n : ℂ) - 1) * (4 / (β : ℂ)) / 2 = 2 * ((n : ℂ) - 1) / (β : ℂ) := by ring
  rw [h1, h2, h3]

/-! ### Section 3: Unmarked Dimension-One Base Cases and Sharpness Counterexamples -/

/-- Unconditional dimension-one specialization ($d = 1$) of `laguerreSelberg_integral`, proved
from Euler's Gamma integral `Complex.Gamma_eq_integral` under standard Lean axioms. -/
theorem laguerreSelberg_integral_dim_one
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {βtilde ξ : ℂ}
    (hβ : 0 < βtilde.re) (hξ : -1 < ξ.re) :
    ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)),
      (∏ n : Fin 1, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
        ∏ n : Fin 1, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ) =
      ∏ n ∈ Finset.Icc (1 : ℕ) 1,
        Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((1 : ℂ) - 1) / 2) *
          Complex.Gamma (1 + βtilde / 2)) := by
  have hGne : Complex.Gamma (1 + βtilde / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    rw [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re]; norm_num; linarith
  have hRHS :
      (∏ n ∈ Finset.Icc (1 : ℕ) 1,
        Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((1 : ℂ) - 1) / 2) *
          Complex.Gamma (1 + βtilde / 2))) =
      Complex.Gamma (ξ + 1) / (γ₁ : ℂ) ^ (ξ + 1) := by
    rw [Finset.Icc_self, Finset.prod_singleton]
    simp only [Nat.cast_one, one_mul, sub_self, zero_mul, mul_zero, zero_div, add_zero]
    rw [mul_comm (Complex.Gamma (1 + βtilde / 2)), mul_div_mul_right _ _ hGne]
  rw [hRHS]
  have hpi : (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ))) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x; simp [MeasurableEquiv.funUnique]
  let g0 : ℝ → ℂ := fun u ↦ Complex.exp (-(γ₁ : ℂ) * (u : ℂ)) * ((u : ℂ) ^ ξ)
  have hfun_int : (fun x : Fin 1 → ℝ ↦
        (∏ n : Fin 1, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
          ∏ n : Fin 1, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ)) =
      fun x ↦ g0 (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
    ext x; simp [g0, MeasurableEquiv.funUnique]
  rw [hpi, hfun_int]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  rw [hmp.setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g0 (Set.Ioi (0 : ℝ))]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ), g0 u) =
      ∫ u in Set.Ioi (0 : ℝ), (γ₁ : ℂ) ^ (-ξ) *
        ((((-(γ₁ * u)).exp : ℝ) : ℂ) * (((γ₁ * u : ℝ) : ℂ) ^ ((ξ + 1) - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hprod : (((γ₁ * u : ℝ) : ℂ) ^ ((ξ + 1) - 1)) = (γ₁ : ℂ) ^ ξ * (u : ℂ) ^ ξ := by
      rw [add_sub_cancel_right, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hγ₁.le hu0]
    have hexp : (((-(γ₁ * u)).exp : ℝ) : ℂ) = Complex.exp (-(γ₁ : ℂ) * (u : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
    dsimp only [g0]
    rw [hprod, hexp, mul_left_comm ((γ₁ : ℂ) ^ (-ξ)) (Complex.exp _),
      ← mul_assoc ((γ₁ : ℂ) ^ (-ξ)),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hγ₁.ne'),
      neg_add_cancel, Complex.cpow_zero, one_mul]
  rw [hcongr, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ ((((-y).exp : ℝ) : ℂ) * ((y : ℂ) ^ ((ξ + 1) - 1)))) 0 hγ₁, mul_zero]
  have hGamma :
      (∫ y in Set.Ioi (0 : ℝ), ((((-y).exp : ℝ) : ℂ) * ((y : ℂ) ^ ((ξ + 1) - 1)))) =
        Complex.Gamma (ξ + 1) := by
    rw [Complex.Gamma_eq_integral (by simp only [Complex.add_re, Complex.one_re]; linarith)]; rfl
  rw [hGamma, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
  have hpow : (γ₁ : ℂ) ^ (-ξ) * (γ₁ : ℂ)⁻¹ = ((γ₁ : ℂ) ^ (ξ + 1))⁻¹ := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hγ₁.ne'),
      show -ξ + (-1 : ℂ) = -(ξ + 1) by ring, Complex.cpow_neg]
  rw [hpow, inv_mul_eq_div]

private lemma intervalIntegral_exp_circle_fourier (w : ℂ) (m : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (w * Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-((m : ℂ) * Complex.I * (t : ℂ)))) =
    (2 * Real.pi : ℂ) * (w ^ m / (m.factorial : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let term : ℕ → ℝ → ℂ := fun n t ↦
    (w ^ n / (n.factorial : ℂ)) *
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
  have hsum_pt : ∀ t : ℝ,
      Complex.exp (w * Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-((m : ℂ) * Complex.I * (t : ℂ))) = ∑' n : ℕ, term n t := by
    intro t
    have hexp := (NormedSpace.expSeries_div_hasSum_exp
      (w * Complex.exp (Complex.I * (t : ℂ)))).tsum_eq
    rw [← Complex.exp_eq_exp_ℂ] at hexp; rw [← hexp, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_; dsimp only [term]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_right_comm, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (term n) μ := fun n ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hnorm_sum : ∑' n : ℕ, ∫⁻ t : ℝ, ‖term n t‖ₑ ∂μ ≠ ⊤ := by
    have hterm_norm : ∀ n : ℕ, (∫⁻ t : ℝ, ‖term n t‖ₑ ∂μ) =
          ENNReal.ofReal (‖w‖ ^ n / (n.factorial : ℝ)) * ENNReal.ofReal (2 * Real.pi) := by
      intro n
      have hpt : ∀ t : ℝ, ‖term n t‖ₑ = ENNReal.ofReal (‖w‖ ^ n / (n.factorial : ℝ)) := by
        intro t; dsimp only [term]
        rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_pow,
          Complex.norm_natCast]
        have hexp1 : ‖Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            Complex.I * (t : ℂ))‖ = 1 := by
          rw [mul_assoc, mul_comm Complex.I (t : ℂ), ← mul_assoc,
            show ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
              (((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) by push_cast; rfl,
            mul_comm _ Complex.I]
          exact Complex.norm_exp_I_mul_ofReal _
        rw [hexp1, mul_one]
      simp_rw [hpt, lintegral_const]
      have hμ : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by simp [μ, Real.volume_Ioc]
      rw [hμ]
    simp_rw [hterm_norm, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (Real.summable_pow_div_factorial ‖w‖).tsum_ofReal_ne_top
      ENNReal.ofReal_ne_top
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have htsum_eq := MeasureTheory.integral_tsum hmeas hnorm_sum
  have hcongr_tsum :
      (∫ t in Set.Ioc 0 (2 * Real.pi),
        Complex.exp (w * Complex.exp (Complex.I * (t : ℂ))) *
          Complex.exp (-((m : ℂ) * Complex.I * (t : ℂ)))) =
      ∫ t : ℝ, (∑' n : ℕ, term n t) ∂μ := integral_congr_ae (Eventually.of_forall hsum_pt)
  rw [hcongr_tsum, htsum_eq]
  have hterm_int : ∀ n : ℕ, (∫ t : ℝ, term n t ∂μ) =
      if n = m then (2 * Real.pi : ℂ) * (w ^ m / (m.factorial : ℂ)) else 0 := by
    intro n
    have hint_eq : (∫ t : ℝ, term n t ∂μ) = ∫ t in (0 : ℝ)..(2 * Real.pi), term n t := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [hint_eq]; dsimp only [term]; rw [intervalIntegral.integral_const_mul]
    by_cases hnm : n = m
    · subst hnm; simp [sub_self, mul_comm (w ^ n / (n.factorial : ℂ))]
    · simp only [hnm, ↓reduceIte]
      set k : ℤ := (n : ℤ) - (m : ℤ)
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (by exact_mod_cast hnm)
      have hkI_ne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero hk_ne Complex.I_ne_zero
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (s : ℂ)) /
              ((k : ℂ) * Complex.I))
            (Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) t := fun t _ ↦ by
        have hd := (hasDerivAt_id t).ofReal_comp.const_mul ((k : ℂ) * Complex.I)
        simpa [mul_div_cancel_right₀ _ hkI_ne] using hd.cexp.div_const ((k : ℂ) * Complex.I)
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) volume 0 (2 * Real.pi) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have h2pi : Complex.exp ((k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
        rw [show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      simp [h2pi]
  simp_rw [hterm_int]
  rw [tsum_eq_single m (fun n hn ↦ by simp [hn]), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Unconditional dimension-one specialization ($d = 1$) of `dysonCircular_exp_integral`, proved
by power-series Fourier mode extraction under standard Lean axioms. -/
theorem dysonCircular_exp_integral_dim_one
    (m : ℕ) (z : ℂ) {βtilde : ℂ} (hβ : 0 < βtilde.re) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      (∏ n : Fin 1, ∏ k ∈ Finset.Ioi n,
        ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde) *
        (∏ n : Fin 1, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))) /
        ((2 * Real.pi : ℂ) ^ 1) =
      z ^ (m * 1) *
        ∏ n ∈ Finset.Icc (1 : ℕ) 1,
          Complex.Gamma (1 + (n : ℂ) * βtilde / 2) /
            (Complex.Gamma (1 + βtilde / 2) *
              Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * βtilde / 2)) := by
  have hGne : Complex.Gamma (1 + βtilde / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    rw [Complex.add_re, Complex.one_re, div_eq_mul_inv, Complex.mul_re]; norm_num; linarith
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hpi :
      (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) =
        (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext φ; simp [MeasurableEquiv.funUnique, Pi.le_def, Fin.forall_fin_one]
  let g1 : ℝ → ℂ := fun t ↦
    (Complex.exp (z * Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (-((m : ℂ) * Complex.I * (t : ℂ)))) / (2 * Real.pi : ℂ)
  have hfun :
      (fun φ : Fin 1 → ℝ ↦
        (∏ n : Fin 1, ∏ k ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde) *
          (∏ n : Fin 1, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))) /
          ((2 * Real.pi : ℂ) ^ 1)) =
      fun φ ↦ g1 (MeasurableEquiv.funUnique (Fin 1) ℝ φ) := by
    ext φ
    have hIoi0 : Finset.Ioi (0 : Fin 1) = ∅ := by ext k; simp [Fin.eq_zero k]
    simp only [g1, MeasurableEquiv.funUnique_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, hIoi0, Finset.prod_empty, one_mul, pow_one]
    congr 1; congr 1; congr 1; ring
  rw [hpi, hfun]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  rw [hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g1 (Set.Icc 0 (2 * Real.pi)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_div, intervalIntegral_exp_circle_fourier z m,
    mul_div_cancel_left₀ _ hpi_ne, Finset.Icc_self, Finset.prod_singleton]
  simp only [Nat.cast_one, one_mul, sub_self, zero_mul, zero_div, add_zero, mul_one]
  have hGamma_nat : Complex.Gamma ((m : ℂ) + 1) = (m.factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial m
  rw [hGamma_nat, div_mul_eq_div_div, div_self hGne, one_div, div_eq_mul_inv]

/-- Unconditional dimension-one specialization ($d = 1$) of `circular_matrixBessel_congruence`,
proved via power-series integration of the complex exponential under standard Lean axioms. -/
theorem circular_matrixBessel_congruence_dim_one
    (β : DysonIndex) {a c : ℕ} (hca : c ≤ a) (q : Fin 1 → ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      matrixBessel β.dual 1 (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) q *
        signedUnitCircleVandermonde β 1 φ *
        (∏ n : Fin 1, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ 1) =
    (∏ n : Fin 1, q n) ^ (a - c) *
      ∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        matrixBessel β.dual 1 (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (fun _ ↦ 1) *
          signedUnitCircleVandermonde β 1 φ *
          (∏ n : Fin 1, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ 1) := by
  have hkap : (1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) =
      -((a - c : ℕ) : ℝ) := by
    rw [gamma1_mul_superbosonizationKappa, Nat.cast_sub hca]; simp
  have hreduce : ∀ s : Fin 1 → ℂ,
      (∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        matrixBessel β.dual 1 (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) s *
          signedUnitCircleVandermonde β 1 φ *
          (∏ n : Fin 1, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ 1)) =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((Complex.I * (β.gamma1 : ℂ) * s 0) * Complex.exp (Complex.I * (t : ℂ))) *
          Complex.exp (-(((a - c : ℕ) : ℂ) * Complex.I * (t : ℂ)))) / (2 * Real.pi : ℂ) := by
    intro s
    have hpi :
        (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) =
          (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      ext φ; simp [MeasurableEquiv.funUnique, Pi.le_def, Fin.forall_fin_one]
    let g1 : ℝ → ℂ := fun t ↦
      (Complex.exp ((Complex.I * (β.gamma1 : ℂ) * s 0) * Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-(((a - c : ℕ) : ℂ) * Complex.I * (t : ℂ)))) / (2 * Real.pi : ℂ)
    have hfun :
        (fun φ : Fin 1 → ℝ ↦
          matrixBessel β.dual 1 (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) s *
            signedUnitCircleVandermonde β 1 φ *
            (∏ n : Fin 1, Complex.exp (Complex.I *
              ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) : ℂ) *
              (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ 1)) =
        fun φ ↦ g1 (MeasurableEquiv.funUnique (Fin 1) ℝ φ) := by
      ext φ
      simp only [g1, MeasurableEquiv.funUnique_apply, matrixBessel_dim_one, β.gamma2_dual,
        signedUnitCircleVandermonde_one, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.prod_singleton, pow_one, hkap]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; push_cast; ring
    rw [hpi, hfun]
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    rw [hmp.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g1 (Set.Icc 0 (2 * Real.pi)),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_div]
  rw [hreduce q, hreduce (fun _ ↦ 1), intervalIntegral_exp_circle_fourier _ (a - c),
    intervalIntegral_exp_circle_fourier _ (a - c)]
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [mul_div_cancel_left₀ _ hpi_ne, mul_div_cancel_left₀ _ hpi_ne]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  rw [mul_one, mul_pow, mul_pow, mul_div_assoc]; ring

/-- Sharpness of the condition $-1 < \mathrm{Re}\,\xi$ in `laguerreSelberg_integral`: at
$\xi = -1$, $x \mapsto e^{-x} x^{-1}$ is not Lebesgue integrable on $(0, \infty)$. -/
theorem laguerreSelberg_not_integrable_of_xi_neg_one :
    ¬ IntegrableOn (fun x : ℝ ↦ Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-1 : ℂ)) (Set.Ioi 0) := by
  intro h
  have hnorm : IntegrableOn (fun x : ℝ ↦ ‖Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-1 : ℂ)‖)
      (Set.Ioi 0) := h.norm
  have hcongr : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x⁻¹) (Set.Ioi 0) := by
    refine hnorm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [norm_mul, Complex.cpow_neg_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x⁻¹) (Set.Ioc 0 1) :=
    hcongr.mono_set Set.Ioc_subset_Ioi_self
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Set.Ioc 0 1) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ hx.1.ne')
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Set.Ioc 0 1) := by
    refine hIoc.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hx.1.le))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (inv_nonneg.mpr hx.1.le)
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) := by
    have hmul := hdom.const_mul (Real.exp 1)
    have hfun : (fun x : ℝ ↦ Real.exp 1 * (Real.exp (-1) * x⁻¹)) = fun x : ℝ ↦ x⁻¹ := by
      ext x; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hfun] at hmul
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hint
  rcases hint with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

end ProbabilityTheory

end
