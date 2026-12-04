module

public import PaperLib.Probability.Malliavin.HermiteIBP
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Linearization and Triple-Product Integrals for Multivariate Hermite Polynomials

This module develops one-dimensional and multivariate product linearization identities for the
probabilists' Hermite polynomials `Polynomial.hermite` and the orthonormal Gaussian Hermite basis
`TauCeti.gaussianHermitePiBasis` of `L²(γ[ι])` (`γ[ι] = Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`):

1. **One-dimensional triple-product Gaussian Hermite integrals**:
   `ProbabilityTheory.integral_hermite_mul_hermite_mul_hermite_gaussianReal` evaluates
   `∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)` in closed factorial form via induction on `k`
   and Gaussian integration by parts (`TauCeti.integral_aeval_mul_hermite_succ`), and
   `ProbabilityTheory.hermiteTripleCoeff` normalizes this triple integral by
   `(m! * n! * k!)⁻¹ᐟ²` to give `√(a.choose b * (b + r).choose r * (a - b + r).choose r)`.
2. **Multivariate product integrals and Cameron–Martin linearization**:
   `ProbabilityTheory.integral_hermitePiFun_mul_mul` and
   `ProbabilityTheory.inner_gaussianHermitePiBasis_mul` factor multivariate triple products
   coordinatewise via `MeasureTheory.integral_fintype_prod_eq_prod`, and
   `ProbabilityTheory.cameronMartinProdCoeff` gives the Cameron–Martin product expansion formula
   `ProbabilityTheory.gaussianHermitePiBasis_repr_mul_of_memLp` for products in `L²(γ[ι])`.

## Main declarations

* `ProbabilityTheory.integral_hermite_mul_hermite_mul_hermite_gaussianReal`: closed-form 1D Gaussian
  triple-product integral `∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)`.
* `ProbabilityTheory.hermiteTripleCoeff`, `ProbabilityTheory.hermiteTripleCoeff_def`,
  `ProbabilityTheory.hermiteTripleCoeff_apply`, `ProbabilityTheory.hermiteTripleCoeff_symm_left`,
  `ProbabilityTheory.hermiteTripleCoeff_symm_right`,
  `ProbabilityTheory.hermiteTripleCoeff_eq_sqrt_choose`,
  `ProbabilityTheory.eq_sub_add_of_hermiteTripleCoeff_ne_zero`: normalized 1D Hermite triple
  product coefficients, symmetry, binomial formula, and support characterization.
* `ProbabilityTheory.integral_hermitePiFun_mul_mul`,
  `ProbabilityTheory.inner_gaussianHermitePiBasis_mul`: multivariate triple-product integrals for
  `hermitePiFun` and `TauCeti.gaussianHermitePiBasis`.
* `ProbabilityTheory.cameronMartinProdCoeff`, `ProbabilityTheory.cameronMartinProdCoeff_def`,
  `ProbabilityTheory.cameronMartinProdCoeff_apply`,
  `ProbabilityTheory.cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_mul_basis`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_mul_of_memLp`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_mul_of_memLp_right`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_mul_of_mem_wienerChaosSubmodule`: multivariate
  Cameron–Martin product coefficients and Wiener–Itô chaos multiplication formulas.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. One-Dimensional Triple-Product Gaussian Hermite Integrals -/

section OneDimTriple

private lemma integral_aeval_mul_hermite_succ_gaussianReal (p : ℤ[X]) (k : ℕ) :
    (∫ x : ℝ, aeval x p * aeval x (hermite (k + 1)) ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, aeval x (derivative p) * aeval x (hermite k) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hlhs : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (aeval x p * aeval x (hermite (k + 1)))) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (aeval x p * aeval x (hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  have hrhs :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (aeval x (derivative p) * aeval x (hermite k))) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          (aeval x (derivative p) * aeval x (hermite k) * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul,
    TauCeti.integral_aeval_mul_hermite_succ]

private lemma integrable_hermite_triple_gaussianReal (m n k : ℕ) :
    Integrable
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k))
      (gaussianReal 0 1) := by
  have heq :
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)) =
        fun x : ℝ ↦ ((hermite m * hermite n * hermite k).map (algebraMap ℤ ℝ)).eval x := by
    ext x
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (TauCeti.memLp_two_eval_gaussianReal 0 1 _).integrable one_le_two

private lemma integral_hermite_triple_step (m n k : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite (k + 1))
      ∂(gaussianReal 0 1)) =
      (m : ℝ) * (∫ x : ℝ, aeval x (hermite (m - 1)) * aeval x (hermite n) * aeval x (hermite k)
        ∂(gaussianReal 0 1)) +
      (n : ℝ) * (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite (n - 1)) * aeval x (hermite k)
        ∂(gaussianReal 0 1)) := by
  have hrew :
      (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite (k + 1))) =
        fun x : ℝ ↦ aeval x (hermite m * hermite n) * aeval x (hermite (k + 1)) := by
    ext x; rw [map_mul]
  rw [hrew, integral_aeval_mul_hermite_succ_gaussianReal]
  have hder : (fun x : ℝ ↦ aeval x (derivative (hermite m * hermite n)) * aeval x (hermite k)) =
      fun x : ℝ ↦
        (m : ℝ) * (aeval x (hermite (m - 1)) * aeval x (hermite n) * aeval x (hermite k)) +
        (n : ℝ) * (aeval x (hermite m) * aeval x (hermite (n - 1)) * aeval x (hermite k)) := by
    ext x
    rw [derivative_mul, Polynomial.derivative_hermite, Polynomial.derivative_hermite]
    simp only [map_add, map_mul, nsmul_eq_mul, map_natCast]
    ring
  rw [hder,
    integral_add ((integrable_hermite_triple_gaussianReal (m - 1) n k).const_mul _)
      ((integrable_hermite_triple_gaussianReal m (n - 1) k).const_mul _),
    integral_const_mul, integral_const_mul]

private def hermiteTripleFormula (m n k : ℕ) : ℝ :=
  let r := (m + n - k) / 2
  if k ≤ m + n ∧ m + n - k = 2 * r ∧ r ≤ m ∧ r ≤ n then
    (m.factorial * n.factorial * k.factorial : ℝ) /
      (r.factorial * (m - r).factorial * (n - r).factorial : ℝ)
  else 0

private lemma hermiteTripleFormula_zero (m n : ℕ) :
    hermiteTripleFormula m n 0 = if m = n then (n.factorial : ℝ) else 0 := by
  dsimp only [hermiteTripleFormula]
  split_ifs with h hmn hmn
  · subst hmn
    have hmm : (m + m - 0) / 2 = m := by omega
    rw [hmm, Nat.sub_self, Nat.factorial_zero]
    simp only [Nat.cast_one, mul_one]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · exfalso; omega
  · subst hmn; exfalso; omega
  · rfl

private lemma hermiteTripleFormula_succ (m n k : ℕ) :
    hermiteTripleFormula m n (k + 1) =
      (m : ℝ) * hermiteTripleFormula (m - 1) n k +
        (n : ℝ) * hermiteTripleFormula m (n - 1) k := by
  dsimp only [hermiteTripleFormula]
  split_ifs with h0 h1 h2 h2 h1 h2 h2
  · have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0; omega
    have hn_ne : n ≠ 0 := by
      intro hn0; subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0; omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    simp only [Nat.succ_sub_one] at h1 h2 ⊢
    have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
    have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
    rw [hd1, hd2]
    set r := (m'.succ + n'.succ - (k + 1)) / 2
    have hmr_sum : (m'.succ - r) + (n'.succ - r) = k + 1 := by omega
    have hmr_eq : m'.succ - r = (m' - r) + 1 := by omega
    have hnr_eq : n'.succ - r = (n' - r) + 1 := by omega
    have hden : (r.factorial : ℝ) * ((m' - r).factorial : ℝ) * ((n' - r).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hden0 :
        (r.factorial : ℝ) * ((m'.succ - r).factorial : ℝ) * ((n'.succ - r).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hmr_eq, hnr_eq]
    simp only [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
    have hsum_cast : (((m' - r : ℕ) : ℝ) + 1) + (((n' - r : ℕ) : ℝ) + 1) = (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (m' - r + 1) + (n' - r + 1) = k + 1)
    field_simp
    rw [← hsum_cast]
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0
      have hm_eq : m = k + 1 := by omega
      subst hm_eq
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      simp only [Nat.zero_div, Nat.sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0 h2; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2 ⊢
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd2] at h2
        rw [hd1] at h1 ⊢
        have hr : (m'.succ + n'.succ - (k + 1)) / 2 = n'.succ := by
          by_cases hle : (m'.succ + n'.succ - (k + 1)) / 2 ≤ n'
          · exact absurd ⟨by omega, h0.2.1, h0.2.2.1, hle⟩ h2
          · omega
        rw [hr]
        have hmr_eq : m'.succ - n'.succ = (m' - n'.succ) + 1 := by omega
        have hden : (n'.succ.factorial : ℝ) * ((m' - n'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hden0 : (n'.succ.factorial : ℝ) * ((m'.succ - n'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [hmr_eq]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
          Nat.cast_add, mul_zero, add_zero, mul_one]
        have hk_eq : ((m' - n'.succ : ℕ) : ℝ) + 1 = (k : ℝ) + 1 := by
          exact_mod_cast (by omega : m' - n'.succ + 1 = k + 1)
        field_simp
        rw [hk_eq]
        push_cast
        ring
  · by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0
      have hn_eq : n = k + 1 := by omega
      subst hn_eq
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      simp only [Nat.zero_div, Nat.sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0 h1; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2 ⊢
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd1] at h1
        rw [hd2] at h2 ⊢
        have hr : (m'.succ + n'.succ - (k + 1)) / 2 = m'.succ := by
          by_cases hle : (m'.succ + n'.succ - (k + 1)) / 2 ≤ m'
          · exact absurd ⟨by omega, h0.2.1, hle, h0.2.2.2⟩ h1
          · omega
        rw [hr]
        have hnr_eq : n'.succ - m'.succ = (n' - m'.succ) + 1 := by omega
        have hden : (m'.succ.factorial : ℝ) * ((n' - m'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hden0 : (m'.succ.factorial : ℝ) * ((n'.succ - m'.succ).factorial : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [hnr_eq]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
          Nat.cast_add, mul_zero, mul_one]
        have hk_eq : ((n' - m'.succ : ℕ) : ℝ) + 1 = (k : ℝ) + 1 := by
          exact_mod_cast (by omega : n' - m'.succ + 1 = k + 1)
        field_simp
        rw [hk_eq]
        push_cast
        ring
  · exfalso
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.zero_add, nonpos_iff_eq_zero] at h0 h2; omega
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.add_zero, nonpos_iff_eq_zero] at h0 h1; omega
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2
        have hd1 : m' + n'.succ - k = m'.succ + n'.succ - (k + 1) := by omega
        have hd2 : m'.succ + n' - k = m'.succ + n'.succ - (k + 1) := by omega
        rw [hd1] at h1; rw [hd2] at h2
        rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
        have hk_le : k ≤ m' + n' + 1 := by omega
        by_cases hrm : (m'.succ + n'.succ - (k + 1)) / 2 ≤ m'
        · exact absurd ⟨by omega, h0b, hrm, h0d⟩ h1
        · have hrn : (m'.succ + n'.succ - (k + 1)) / 2 ≤ n' := by omega
          exact absurd ⟨by omega, h0b, h0c, hrn⟩ h2
  · by_cases hm0 : m = 0
    · subst hm0
      by_cases hn0 : n = 0
      · subst hn0; simp
      · exfalso
        simp only [Nat.zero_add, nonpos_iff_eq_zero] at h2
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
    · exfalso
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.add_zero, nonpos_iff_eq_zero] at h1
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one] at h1 h2
        rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
        rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h0
  · have hm0 : m = 0 := by omega
    subst hm0; simp
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  · ring

/-- **One-dimensional triple-product Gaussian Hermite integral**: under `gaussianReal 0 1`,
`∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)` equals
`(m! * n! * k!) / (r! * (m - r)! * (n - r)!)` when `m + n - k = 2 * r` with `k ≤ m + n`, `r ≤ m`,
and `r ≤ n` (where `r = (m + n - k) / 2`), and `0` otherwise. -/
theorem integral_hermite_mul_hermite_mul_hermite_gaussianReal (m n k : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
      ∂(gaussianReal 0 1)) =
      let r := (m + n - k) / 2
      if k ≤ m + n ∧ m + n - k = 2 * r ∧ r ≤ m ∧ r ≤ n then
        (m.factorial * n.factorial * k.factorial : ℝ) /
          (r.factorial * (m - r).factorial * (n - r).factorial : ℝ)
      else 0 := by
  change (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
    ∂(gaussianReal 0 1)) = hermiteTripleFormula m n k
  induction k generalizing m n with
  | zero =>
    simp only [hermite_zero, map_one, mul_one,
      TauCeti.integral_hermite_mul_hermite_gaussianReal, hermiteTripleFormula_zero]
  | succ k ih =>
    rw [integral_hermite_triple_step, ih (m - 1) n, ih m (n - 1), hermiteTripleFormula_succ]

/-- Normalized one-dimensional probabilists' Hermite triple-product coefficient
`c(m, n, k) = (m! * n! * k!)⁻¹ᐟ² * ∫ x, H_m(x) * H_n(x) * H_k(x) ∂(gaussianReal 0 1)`. -/
def hermiteTripleCoeff (m n k : ℕ) : ℝ :=
  (1 / Real.sqrt (m.factorial * n.factorial * k.factorial : ℝ)) *
    ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
      ∂(gaussianReal 0 1)

/-- Definitional expansion of `hermiteTripleCoeff`. -/
lemma hermiteTripleCoeff_def (m n k : ℕ) :
    hermiteTripleCoeff m n k =
      (1 / Real.sqrt (m.factorial * n.factorial * k.factorial : ℝ)) *
        ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
          ∂(gaussianReal 0 1) := rfl

/-- Pointwise evaluation of `hermiteTripleCoeff`. -/
@[simp, grind =]
lemma hermiteTripleCoeff_apply (m n k : ℕ) :
    hermiteTripleCoeff m n k =
      (1 / Real.sqrt (m.factorial * n.factorial * k.factorial : ℝ)) *
        ∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * aeval x (hermite k)
          ∂(gaussianReal 0 1) := rfl

/-- Symmetry of `hermiteTripleCoeff` in its first two arguments. -/
theorem hermiteTripleCoeff_symm_left (m n k : ℕ) :
    hermiteTripleCoeff m n k = hermiteTripleCoeff n m k := by
  simp only [hermiteTripleCoeff_apply]
  congr 1
  · congr 2; ring
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring

/-- Symmetry of `hermiteTripleCoeff` in its last two arguments. -/
theorem hermiteTripleCoeff_symm_right (m n k : ℕ) :
    hermiteTripleCoeff m n k = hermiteTripleCoeff m k n := by
  simp only [hermiteTripleCoeff_apply]
  congr 1
  · congr 2; ring
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); ring

/-- **Binomial closed form for normalized 1D Hermite triple coefficients**: for `b ≤ a` and `r : ℕ`,
`hermiteTripleCoeff (a - b + r) (b + r) a` equals
`√(a.choose b * (b + r).choose r * (a - b + r).choose r)`. -/
theorem hermiteTripleCoeff_eq_sqrt_choose {a b r : ℕ} (hb : b ≤ a) :
    hermiteTripleCoeff (a - b + r) (b + r) a =
      Real.sqrt ((a.choose b : ℝ) * ((b + r).choose r : ℝ) * ((a - b + r).choose r : ℝ)) := by
  rw [hermiteTripleCoeff_apply, integral_hermite_mul_hermite_mul_hermite_gaussianReal]
  dsimp only
  set r0 := ((a - b + r) + (b + r) - a) / 2
  have hr : r0 = r := by omega
  rw [hr]
  have hcond : a ≤ (a - b + r) + (b + r) ∧ (a - b + r) + (b + r) - a = 2 * r ∧
      r ≤ a - b + r ∧ r ≤ b + r := by omega
  simp only [hcond, and_self, ↓reduceIte]
  have hsub1 : (a - b + r) - r = a - b := by omega
  have hsub2 : (b + r) - r = b := by omega
  rw [hsub1, hsub2]
  set M : ℝ :=
    ((a - b + r).factorial : ℝ) * ((b + r).factorial : ℝ) * (a.factorial : ℝ)
  set D : ℝ :=
    (r.factorial : ℝ) * ((a - b).factorial : ℝ) * (b.factorial : ℝ)
  set C : ℝ :=
    (a.choose b : ℝ) * ((b + r).choose r : ℝ) * ((a - b + r).choose r : ℝ)
  have hM_pos : 0 < M :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hc1 :
      (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) = (a.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have hc2 :
      ((b + r).choose r : ℝ) * (r.factorial : ℝ) * (b.factorial : ℝ) = ((b + r).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r b)
    rw [hsub2] at h; exact_mod_cast h
  have hc3 : ((a - b + r).choose r : ℝ) * (r.factorial : ℝ) * ((a - b).factorial : ℝ) =
      ((a - b + r).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r (a - b))
    rw [hsub1] at h; exact_mod_cast h
  have hM_eq : M = C * D ^ 2 := by
    dsimp only [M, C, D]
    calc ((a - b + r).factorial : ℝ) * ((b + r).factorial : ℝ) * (a.factorial : ℝ)
        = (((a - b + r).choose r : ℝ) * (r.factorial : ℝ) * ((a - b).factorial : ℝ)) *
            (((b + r).choose r : ℝ) * (r.factorial : ℝ) * (b.factorial : ℝ)) *
            ((a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
          rw [hc1, hc2, hc3]
      _ = ((a.choose b : ℝ) * ((b + r).choose r : ℝ) * ((a - b + r).choose r : ℝ)) *
            ((r.factorial : ℝ) * ((a - b).factorial : ℝ) * (b.factorial : ℝ)) ^ 2 := by ring
  rw [hM_eq, Real.sqrt_mul hC_nonneg (D ^ 2), Real.sqrt_sq hD_pos.le]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  by_cases hC0 : C = 0
  · simp [hC0]
  · have hsqrtC_ne : Real.sqrt C ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne hC_nonneg (Ne.symm hC0))).ne'
    calc 1 / (Real.sqrt C * D) * (C * D ^ 2 / D)
        = C / Real.sqrt C := by field_simp
      _ = Real.sqrt C := Real.div_sqrt

/-- If `hermiteTripleCoeff m n a ≠ 0`, then for `r = (m + n - a) / 2` and `b = n - r`, we have
`b ≤ a`, `m = a - b + r`, and `n = b + r`. -/
theorem eq_sub_add_of_hermiteTripleCoeff_ne_zero {m n a : ℕ}
    (h : hermiteTripleCoeff m n a ≠ 0) :
    let r := (m + n - a) / 2
    let b := n - r
    b ≤ a ∧ m = a - b + r ∧ n = b + r := by
  rw [hermiteTripleCoeff_apply, integral_hermite_mul_hermite_mul_hermite_gaussianReal] at h
  dsimp only at h ⊢
  split_ifs at h with hcond
  · omega
  · simp at h

end OneDimTriple

/-! ### 2. Multivariate Product Integrals and Cameron–Martin Linearization -/

section MultivariateProduct

variable {ι : Type*} [Fintype ι]

/-- **Multivariate triple-product Gaussian Hermite integral**: on `(ι → ℝ, γ[ι])`, the product
of three normalized multivariate Hermite functions integrates to the coordinatewise product of
1D triple coefficients:
`∫ x, hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x ∂γ[ι]` equals
`∏ i, hermiteTripleCoeff (α i) (β i) (γ i)`. -/
theorem integral_hermitePiFun_mul_mul (α β γ : ι → ℕ) :
    (∫ x : ι → ℝ, hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x ∂γ[ι]) =
      ∏ i : ι, hermiteTripleCoeff (α i) (β i) (γ i) := by
  let f : ι → ℝ → ℝ := fun i y ↦
    (1 / Real.sqrt ((α i).factorial * (β i).factorial * (γ i).factorial : ℝ)) *
      (aeval y (hermite (α i)) * aeval y (hermite (β i)) * aeval y (hermite (γ i)))
  have hpt :
      (fun x : ι → ℝ ↦ hermitePiFun α x * hermitePiFun β x * hermitePiFun γ x) =
        fun x : ι → ℝ ↦ ∏ i : ι, f i (x i) := by
    ext x
    simp only [f, hermitePiFun_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsqrt :
        Real.sqrt (((α i).factorial : ℝ) * ((β i).factorial : ℝ) * ((γ i).factorial : ℝ)) =
          Real.sqrt ((α i).factorial : ℝ) * Real.sqrt ((β i).factorial : ℝ) *
            Real.sqrt ((γ i).factorial : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [hsqrt]
    ring
  rw [hpt, MeasureTheory.integral_fintype_prod_eq_prod f]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [integral_const_mul, hermiteTripleCoeff_apply]

/-- **Triple inner-product formula for `TauCeti.gaussianHermitePiBasis`**: on `(ι → ℝ, γ[ι])`,
`∫ x, Ψ_a(x) * Ψ_b(x) * Ψ_γ(x) ∂γ[ι] = ∏ i, hermiteTripleCoeff (a i) (b i) (γ i)`. -/
theorem inner_gaussianHermitePiBasis_mul (a b γ : ι → ℕ) :
    (∫ x : ι → ℝ,
      (TauCeti.gaussianHermitePiBasis ℝ ι a : (ι → ℝ) → ℝ) x *
        (TauCeti.gaussianHermitePiBasis ℝ ι b : (ι → ℝ) → ℝ) x *
        (TauCeti.gaussianHermitePiBasis ℝ ι γ : (ι → ℝ) → ℝ) x ∂γ[ι]) =
      ∏ i : ι, hermiteTripleCoeff (a i) (b i) (γ i) := by
  rw [← integral_hermitePiFun_mul_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianHermitePiBasis_eq_hermitePiFun a,
    coeFn_gaussianHermitePiBasis_eq_hermitePiFun b,
    coeFn_gaussianHermitePiBasis_eq_hermitePiFun γ] with x ha hb hc
  rw [ha, hb, hc]

/-- Multivariate Cameron–Martin linearization coefficient for multi-indices `a, b, r : ι → ℕ`:
`√(∏ i, (a i).choose (b i) * (b i + r i).choose (r i) * (a i - b i + r i).choose (r i))`. -/
def cameronMartinProdCoeff (a b r : ι → ℕ) : ℝ :=
  Real.sqrt (∏ i : ι,
    ((a i).choose (b i) : ℝ) * (((b i) + (r i)).choose (r i) : ℝ) *
      (((a i) - (b i) + (r i)).choose (r i) : ℝ))

/-- Definitional expansion of `cameronMartinProdCoeff`. -/
lemma cameronMartinProdCoeff_def (a b r : ι → ℕ) :
    cameronMartinProdCoeff a b r =
      Real.sqrt (∏ i : ι,
        ((a i).choose (b i) : ℝ) * (((b i) + (r i)).choose (r i) : ℝ) *
          (((a i) - (b i) + (r i)).choose (r i) : ℝ)) := rfl

/-- Pointwise evaluation of `cameronMartinProdCoeff`. -/
@[simp, grind =]
lemma cameronMartinProdCoeff_apply (a b r : ι → ℕ) :
    cameronMartinProdCoeff a b r =
      Real.sqrt (∏ i : ι,
        ((a i).choose (b i) : ℝ) * (((b i) + (r i)).choose (r i) : ℝ) *
          (((a i) - (b i) + (r i)).choose (r i) : ℝ)) := rfl

/-- For `b ≤ a`, `cameronMartinProdCoeff a b r` factors as the coordinatewise product of
normalized 1D triple coefficients `hermiteTripleCoeff (a i - b i + r i) (b i + r i) (a i)`. -/
theorem cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff {a b : ι → ℕ} (hb : b ≤ a)
    (r : ι → ℕ) :
    cameronMartinProdCoeff a b r =
      ∏ i : ι, hermiteTripleCoeff (a i - b i + r i) (b i + r i) (a i) := by
  rw [cameronMartinProdCoeff_apply,
    Real.sqrt_prod _ fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)]
  exact Finset.prod_congr rfl fun i _ ↦ (hermiteTripleCoeff_eq_sqrt_choose (hb i)).symm

/-- **Hermite coordinates of a product of two basis vectors**: if `FG : Lp ℝ 2 γ[ι]` agrees
`γ[ι]`-a.e. with `Ψ_m * Ψ_n`, then its `a`-th coordinate equals
`∏ i, hermiteTripleCoeff (m i) (n i) (a i)`. -/
theorem gaussianHermitePiBasis_repr_mul_basis (m n a : ι → ℕ) {FG : Lp ℝ 2 γ[ι]}
    (hFG : (⇑FG : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦
      (TauCeti.gaussianHermitePiBasis ℝ ι m : (ι → ℝ) → ℝ) x *
        (TauCeti.gaussianHermitePiBasis ℝ ι n : (ι → ℝ) → ℝ) x) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr FG a =
      ∏ i : ι, hermiteTripleCoeff (m i) (n i) (a i) := by
  rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, ← integral_hermitePiFun_mul_mul]
  refine integral_congr_ae ?_
  filter_upwards [hFG, coeFn_gaussianHermitePiBasis_eq_hermitePiFun m,
    coeFn_gaussianHermitePiBasis_eq_hermitePiFun n] with x hx hm hn
  rw [hx, hm, hn]
  ring

private lemma memLp_hermitePiFun_mul (a m : ι → ℕ) :
    MemLp (fun x : ι → ℝ ↦ hermitePiFun a x * hermitePiFun m x) 2 γ[ι] := by
  have ha := isAdmissibleObservable_hermitePiFun a
  have hm := isAdmissibleObservable_hermitePiFun m
  exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
    (ha.contDiff.continuous.mul hm.contDiff.continuous)
    (ha.hasPolynomialGrowth.mul hm.hasPolynomialGrowth)

private lemma coeFn_sum_smul_gaussianHermitePiBasis (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (⇑(∑ m ∈ s, c m • TauCeti.gaussianHermitePiBasis ℝ ι m) : (ι → ℝ) → ℝ) =ᵐ[γ[ι]]
      fun x ↦ ∑ m ∈ s, c m * hermitePiFun m x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 γ[ι]] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (c k • TauCeti.gaussianHermitePiBasis ℝ ι k)
      (∑ m ∈ s, c m • TauCeti.gaussianHermitePiBasis ℝ ι m),
      Lp.coeFn_smul (c k) (TauCeti.gaussianHermitePiBasis ℝ ι k),
      coeFn_gaussianHermitePiBasis_eq_hermitePiFun k, ih] with x hadd hsmul hk_eq hs_eq
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hk_eq, hs_eq,
      Finset.sum_insert hk]

private lemma integral_hermitePiFun_mul_hermitePiFun_mul_eq_sum [DecidableEq ι] (a m : ι → ℕ)
    (G : Lp ℝ 2 γ[ι]) :
    (∫ x : ι → ℝ, (hermitePiFun a x * hermitePiFun m x) * G x ∂γ[ι]) =
      ∑ n ∈ Fintype.piFinset fun i : ι ↦ Finset.Iic (a i + m i),
        (∏ i : ι, hermiteTripleCoeff (m i) (n i) (a i)) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr G n := by
  let sN : Finset (ι → ℕ) := Fintype.piFinset fun i : ι ↦ Finset.Iic (a i + m i)
  let H_am : Lp ℝ 2 γ[ι] :=
    (memLp_hermitePiFun_mul a m).toLp (fun x : ι → ℝ ↦ hermitePiFun a x * hermitePiFun m x)
  have hH_ae : (⇑H_am : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ hermitePiFun a x * hermitePiFun m x :=
    (memLp_hermitePiFun_mul a m).coeFn_toLp
  have hrepr_H : ∀ n : ι → ℕ,
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr H_am n =
        ∏ i : ι, hermiteTripleCoeff (m i) (n i) (a i) := fun n ↦ by
    rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, ← integral_hermitePiFun_mul_mul]
    refine integral_congr_ae ?_
    filter_upwards [hH_ae] with x hx
    rw [hx]; ring
  have hH_expand : H_am =
      ∑ n ∈ sN, (∏ i : ι, hermiteTripleCoeff (m i) (n i) (a i)) •
        TauCeti.gaussianHermitePiBasis ℝ ι n := by
    have hsum := (TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_repr H_am
    have hfin : HasSum
        (fun n : ι → ℕ ↦ (TauCeti.gaussianHermitePiBasis ℝ ι).repr H_am n •
          TauCeti.gaussianHermitePiBasis ℝ ι n)
        (∑ n ∈ sN, (TauCeti.gaussianHermitePiBasis ℝ ι).repr H_am n •
          TauCeti.gaussianHermitePiBasis ℝ ι n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [hrepr_H]
      have hex : ∃ i : ι, ¬ (n i ≤ a i + m i) := by
        by_contra hall
        push Not at hall
        exact hn (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hall i))
      rcases hex with ⟨i, hi⟩
      have h0 : hermiteTripleCoeff (m i) (n i) (a i) = 0 := by
        by_contra hne
        have hrel := eq_sub_add_of_hermiteTripleCoeff_ne_zero hne
        omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_smul]
    rw [hsum.unique hfin]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hrepr_H]
  have hinner :
      inner ℝ H_am G = ∫ x : ι → ℝ, (hermitePiFun a x * hermitePiFun m x) * G x ∂γ[ι] := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hH_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hinner, hH_expand, sum_inner]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [real_inner_smul_left, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply]

/-- **Cameron–Martin product expansion formula**: for `F, G, FG ∈ L²(γ[ι])` with
`FG =ᵐ[γ[ι]] F * G`, if `F` has finite Hermite support, then the `a`-th multivariate Hermite
coordinate of `FG` is the sum over `b ≤ a` and `r : ι → ℕ` of
`cameronMartinProdCoeff a b r * repr F (a - b + r) * repr G (b + r)`. -/
theorem gaussianHermitePiBasis_repr_mul_of_memLp {F G FG : Lp ℝ 2 γ[ι]}
    (hFG : (⇑FG : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ F x * G x)
    (hF : (Function.support ((TauCeti.gaussianHermitePiBasis ℝ ι).repr F)).Finite)
    (a : ι → ℕ) :
    HasSum
      (fun p : {b : ι → ℕ // b ≤ a} × (ι → ℕ) ↦
        cameronMartinProdCoeff a p.1.1 p.2 *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - p.1.1 + p.2) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr G (p.1.1 + p.2))
      ((TauCeti.gaussianHermitePiBasis ℝ ι).repr FG a) := by
  classical
  let sF : Finset (ι → ℕ) := hF.toFinset
  let sB : Finset (ι → ℕ) := Fintype.piFinset fun i : ι ↦ Finset.Iic (a i)
  have hsB : ∀ b : ι → ℕ, b ∈ sB ↔ b ≤ a := fun b ↦ by
    simp only [sB, Fintype.mem_piFinset, Finset.mem_Iic, Pi.le_def]
  let S : Finset ({b : ι → ℕ // b ≤ a} × (ι → ℕ)) :=
    ((sB.attach ×ˢ sF).filter fun q ↦ ∀ i : ι, a i ≤ q.2 i + q.1.1 i).image fun q ↦
      (⟨q.1.1, (hsB q.1.1).mp q.1.2⟩, fun i ↦ q.2 i + q.1.1 i - a i)
  have hfinSum :
      HasSum
        (fun p : {b : ι → ℕ // b ≤ a} × (ι → ℕ) ↦
          cameronMartinProdCoeff a p.1.1 p.2 *
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - p.1.1 + p.2) *
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr G (p.1.1 + p.2))
        (∑ p ∈ S,
          cameronMartinProdCoeff a p.1.1 p.2 *
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - p.1.1 + p.2) *
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr G (p.1.1 + p.2)) := by
    refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
    by_cases hm : a - p.1.1 + p.2 ∈ sF
    · exfalso
      apply hp
      refine Finset.mem_image.mpr
        ⟨(⟨p.1.1, (hsB p.1.1).mpr p.1.2⟩, a - p.1.1 + p.2),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hm⟩, fun i ↦ ?_⟩,
          ?_⟩
      · have hbi : p.1.1 i ≤ a i := p.1.2 i
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      · ext i
        · rfl
        · have hbi : p.1.1 i ≤ a i := p.1.2 i
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
    · have h0 : (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - p.1.1 + p.2) = 0 := by
        simpa [sF] using hm
      rw [h0, mul_zero, zero_mul]
  convert hfinSum using 1
  have hF_expand : F =
      ∑ m ∈ sF, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m •
        TauCeti.gaussianHermitePiBasis ℝ ι m := by
    have hsum := (TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_repr F
    have hfin : HasSum
        (fun m : ι → ℕ ↦ (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m •
          TauCeti.gaussianHermitePiBasis ℝ ι m)
        (∑ m ∈ sF, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m •
          TauCeti.gaussianHermitePiBasis ℝ ι m) := by
      refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
      have h0 : (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m = 0 := by
        simpa [sF] using hm
      rw [h0, zero_smul]
    exact hsum.unique hfin
  have hF_ae : (⇑F : (ι → ℝ) → ℝ) =ᵐ[γ[ι]]
      fun x ↦ ∑ m ∈ sF, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m * hermitePiFun m x := by
    filter_upwards [coeFn_sum_smul_gaussianHermitePiBasis sF
      ((TauCeti.gaussianHermitePiBasis ℝ ι).repr F)] with x hx
    conv_lhs => rw [hF_expand]
    exact hx
  have hrepr_FG : (TauCeti.gaussianHermitePiBasis ℝ ι).repr FG a =
      ∑ m ∈ sF, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
        ∫ x : ι → ℝ, (hermitePiFun a x * hermitePiFun m x) * G x ∂γ[ι] := by
    rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
    have hint_eq : (∫ x : ι → ℝ, hermitePiFun a x * FG x ∂γ[ι]) =
        ∫ x : ι → ℝ, ∑ m ∈ sF,
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
            ((hermitePiFun a x * hermitePiFun m x) * G x) ∂γ[ι] := by
      refine integral_congr_ae ?_
      filter_upwards [hFG, hF_ae] with x hfg hf
      rw [hfg, hf, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hint_eq]
    have hsum_int : ∀ s : Finset (ι → ℕ),
        Integrable (fun x : ι → ℝ ↦ ∑ m ∈ s,
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
            ((hermitePiFun a x * hermitePiFun m x) * G x)) γ[ι] ∧
        (∫ x : ι → ℝ, ∑ m ∈ s,
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
            ((hermitePiFun a x * hermitePiFun m x) * G x) ∂γ[ι]) =
        ∑ m ∈ s, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
          ∫ x : ι → ℝ, (hermitePiFun a x * hermitePiFun m x) * G x ∂γ[ι] := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨?_, ?_⟩
        · simp
        · simp
      | @insert m s hm ih =>
        have hterm : Integrable (fun x : ι → ℝ ↦
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
              ((hermitePiFun a x * hermitePiFun m x) * G x)) γ[ι] :=
          ((memLp_hermitePiFun_mul a m).integrable_mul (Lp.memLp G)).const_mul _
        refine ⟨?_, ?_⟩
        · have hfn : (fun x : ι → ℝ ↦ ∑ m' ∈ insert m s,
              (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m' *
                ((hermitePiFun a x * hermitePiFun m' x) * G x)) =
              fun x ↦
                (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
                  ((hermitePiFun a x * hermitePiFun m x) * G x) +
                ∑ m' ∈ s, (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m' *
                  ((hermitePiFun a x * hermitePiFun m' x) * G x) := by
            ext x; exact Finset.sum_insert hm
          rw [hfn]
          exact hterm.add ih.1
        · simp only [Finset.sum_insert hm]
          rw [integral_add hterm ih.1, integral_const_mul, ih.2]
    exact (hsum_int sF).2
  rw [hrepr_FG]
  simp_rw [integral_hermitePiFun_mul_hermitePiFun_mul_eq_sum a _ G, Finset.mul_sum]
  let sN (m : ι → ℕ) : Finset (ι → ℕ) :=
    Fintype.piFinset fun i : ι ↦ Finset.Iic (a i + m i)
  have hrewrite_double :
      (∑ m ∈ sF, ∑ n ∈ sN m,
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F m *
          ((∏ i : ι, hermiteTripleCoeff (m i) (n i) (a i)) *
            (TauCeti.gaussianHermitePiBasis ℝ ι).repr G n)) =
      ∑ q ∈ sF.sigma sN,
        (∏ i : ι, hermiteTripleCoeff (q.fst i) (q.snd i) (a i)) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F q.fst *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr G q.snd := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hrewrite_double]
  refine (Finset.sum_bij_ne_zero
    (fun p _ _ ↦ (⟨a - p.1.1 + p.2, p.1.1 + p.2⟩ : Sigma (fun _ : ι → ℕ ↦ (ι → ℕ))))
    ?_ ?_ ?_ ?_).symm
  · intro p hp _
    rcases Finset.mem_image.mp hp with ⟨⟨⟨b, hb_mem⟩, m⟩, hbm_mem, rfl⟩
    rcases Finset.mem_filter.mp hbm_mem with ⟨hbm_prod, ha_le⟩
    rcases Finset.mem_product.mp hbm_prod with ⟨_, hm_mem⟩
    have hb : b ≤ a := (hsB b).mp hb_mem
    have hm_eq : a - b + (fun i ↦ m i + b i - a i) = m := by
      funext i
      have hbi : b i ≤ a i := hb i
      have hai : a i ≤ m i + b i := ha_le i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    refine Finset.mem_sigma.mpr ⟨by rwa [hm_eq], ?_⟩
    rw [hm_eq]
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr ?_
    have hbi : b i ≤ a i := hb i
    simp only [Pi.add_apply]
    omega
  · intro p₁ _ _ p₂ _ _ hq
    have h1 : a - p₁.1.1 + p₁.2 = a - p₂.1.1 + p₂.2 := congrArg Sigma.fst hq
    have h2 : p₁.1.1 + p₁.2 = p₂.1.1 + p₂.2 := congrArg Sigma.snd hq
    have hr : p₁.2 = p₂.2 := by
      funext i
      have h1i := congrFun h1 i; have h2i := congrFun h2 i
      have hb1 := p₁.1.2 i; have hb2 := p₂.1.2 i
      simp only [Pi.add_apply, Pi.sub_apply] at h1i h2i
      omega
    have hb : p₁.1 = p₂.1 := by
      ext i
      have h2i := congrFun h2 i; have hri := congrFun hr i
      simp only [Pi.add_apply] at h2i
      omega
    exact Prod.ext hb hr
  · intro q hq hq_ne
    rcases Finset.mem_sigma.mp hq with ⟨hm_mem, _⟩
    have hcoeff_ne : (∏ i : ι, hermiteTripleCoeff (q.fst i) (q.snd i) (a i)) ≠ 0 := by
      intro h0; apply hq_ne; rw [h0, zero_mul, zero_mul]
    have hcoord : ∀ i : ι,
        let r := (q.fst i + q.snd i - a i) / 2
        let b := q.snd i - r
        b ≤ a i ∧ q.fst i = a i - b + r ∧ q.snd i = b + r := fun i ↦
      eq_sub_add_of_hermiteTripleCoeff_ne_zero fun h0 ↦
        hcoeff_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    let r : ι → ℕ := fun i ↦ (q.fst i + q.snd i - a i) / 2
    let b : ι → ℕ := fun i ↦ q.snd i - r i
    have hb : b ≤ a := fun i ↦ (hcoord i).1
    have hm_eq : q.fst = a - b + r := funext fun i ↦ (hcoord i).2.1
    have hn_eq : q.snd = b + r := funext fun i ↦ (hcoord i).2.2
    have hr_eq : r = fun i ↦ q.fst i + b i - a i := by
      funext i
      have hbi : b i ≤ a i := (hcoord i).1
      have hmi : q.fst i = a i - b i + r i := (hcoord i).2.1
      omega
    refine ⟨(⟨b, hb⟩, r), ?_, ?_, ?_⟩
    · refine Finset.mem_image.mpr
        ⟨(⟨b, (hsB b).mpr hb⟩, q.fst),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hm_mem⟩, fun i ↦ ?_⟩,
          ?_⟩
      · have hbi : b i ≤ a i := (hcoord i).1
        have hmi : q.fst i = a i - b i + r i := (hcoord i).2.1
        dsimp only
        omega
      · exact Prod.ext rfl hr_eq.symm
    · intro h0; apply hq_ne
      dsimp only at h0
      rw [cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff hb r] at h0
      rw [hm_eq, hn_eq]
      exact h0
    · exact Sigma.ext hm_eq.symm (heq_of_eq hn_eq.symm)
  · intro p _ _
    rw [cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff p.1.2 p.2]
    rfl

/-- Symmetric **Cameron–Martin product expansion formula** when the right factor `G` has finite
Hermite support and `F ∈ L²(γ[ι])` is arbitrary. -/
theorem gaussianHermitePiBasis_repr_mul_of_memLp_right {F G FG : Lp ℝ 2 γ[ι]}
    (hFG : (⇑FG : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ F x * G x)
    (hG : (Function.support ((TauCeti.gaussianHermitePiBasis ℝ ι).repr G)).Finite)
    (a : ι → ℕ) :
    HasSum
      (fun p : {b : ι → ℕ // b ≤ a} × (ι → ℕ) ↦
        cameronMartinProdCoeff a p.1.1 p.2 *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - p.1.1 + p.2) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr G (p.1.1 + p.2))
      ((TauCeti.gaussianHermitePiBasis ℝ ι).repr FG a) := by
  have hFG_comm : (⇑FG : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ G x * F x :=
    hFG.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, mul_comm]
  have hleft := gaussianHermitePiBasis_repr_mul_of_memLp hFG_comm hG a
  let e : ({b : ι → ℕ // b ≤ a} × (ι → ℕ)) ≃ ({b : ι → ℕ // b ≤ a} × (ι → ℕ)) :=
    { toFun := fun p ↦ (⟨a - p.1.1, fun i ↦ Nat.sub_le (a i) (p.1.1 i)⟩, p.2)
      invFun := fun p ↦ (⟨a - p.1.1, fun i ↦ Nat.sub_le (a i) (p.1.1 i)⟩, p.2)
      left_inv := fun p ↦ by
        ext i
        · have hpi : p.1.1 i ≤ a i := p.1.2 i
          simp only [Pi.sub_apply]
          omega
        · rfl
      right_inv := fun p ↦ by
        ext i
        · have hpi : p.1.1 i ≤ a i := p.1.2 i
          simp only [Pi.sub_apply]
          omega
        · rfl }
  refine (e.hasSum_iff.mpr hleft).congr_fun fun p ↦ ?_
  have hsub : a - (a - p.1.1) = p.1.1 := by
    funext i
    have hpi : p.1.1 i ≤ a i := p.1.2 i
    simp only [Pi.sub_apply]
    omega
  have hb_sub : a - p.1.1 ≤ a := fun i ↦ Nat.sub_le (a i) (p.1.1 i)
  have hcoeff : cameronMartinProdCoeff a (a - p.1.1) p.2 = cameronMartinProdCoeff a p.1.1 p.2 := by
    rw [cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff hb_sub,
      cameronMartinProdCoeff_eq_prod_hermiteTripleCoeff p.1.2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    have hsub_i : a i - (a i - p.1.1 i) = p.1.1 i := congrFun hsub i
    rw [hsub_i]
    exact hermiteTripleCoeff_symm_left _ _ _
  dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [hcoeff, hsub]
  ring

/-- **Cameron–Martin product expansion formula** for `F ∈ wienerChaosSubmodule ι p` and any
`G ∈ L²(γ[ι])` with `FG =ᵐ[γ[ι]] F * G`. -/
theorem gaussianHermitePiBasis_repr_mul_of_mem_wienerChaosSubmodule {p : ℕ}
    {F G FG : Lp ℝ 2 γ[ι]}
    (hFG : (⇑FG : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ F x * G x)
    (hF : F ∈ wienerChaosSubmodule ι p) (a : ι → ℕ) :
    HasSum
      (fun q : {b : ι → ℕ // b ≤ a} × (ι → ℕ) ↦
        cameronMartinProdCoeff a q.1.1 q.2 *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (a - q.1.1 + q.2) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr G (q.1.1 + q.2))
      ((TauCeti.gaussianHermitePiBasis ℝ ι).repr FG a) := by
  refine gaussianHermitePiBasis_repr_mul_of_memLp hFG ?_ a
  refine (multiIndexFiber ι p).finite_toSet.subset fun m hm ↦ ?_
  by_contra hnot
  have hproj := gaussianHermitePiBasis_repr_wienerChaosProj p F m
  rw [wienerChaosProj_eq_self_of_mem hF] at hproj
  split_ifs at hproj with hmem
  · exact absurd hmem hnot
  · exact hm hproj

end MultivariateProduct

end ProbabilityTheory
