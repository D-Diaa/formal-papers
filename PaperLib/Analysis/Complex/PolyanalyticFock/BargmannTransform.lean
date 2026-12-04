module

public import PaperLib.Analysis.Gabor.Euclidean
public import PaperLib.Analysis.Complex.PolyanalyticFock.TruePolyanalyticSpace
public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# True Polyanalytic Bargmann Transforms and Polynomial-Gaussian Windows

This module constructs the univariate (`PaperLib.Gabor.truePolyanalyticBargmann`) and multivariate
(`PaperLib.Gabor.Euclidean.multiTruePolyanalyticBargmann`) true polyanalytic Bargmann transforms as
unitary linear isometric equivalences between $L^2(\mathbb{R}^d, \mathbb{C})$ and the true
polyanalytic Bargmann--Fock spaces $\mathcal{F}^2_{(q)}(\mathbb{C}^d)$, proves their exact
short-time Fourier transform evaluation identities with $2\pi$-adapted Hermite windows
(`twoPiHermitePi`, `twoPiHermitePiLp`, `twoPiHermitePiHilbertBasis`), verifies compatibility at
$q = 0$ with `Gabor.bargmannTransformPi`, and establishes the finite Hermite and true-polyanalytic
Bargmann expansions of polynomial-Gaussian windows (`polyGaussianWindow`, `polyGaussianWindowLp`).

## Main definitions

- `PaperLib.Gabor.truePolyanalyticBargmann`: univariate true polyanalytic Bargmann transform.
- `PaperLib.Gabor.Euclidean.twoPiHermitePi`, `PaperLib.Gabor.Euclidean.twoPiHermitePiLp`,
  `PaperLib.Gabor.Euclidean.twoPiHermitePiHilbertBasis`: multivariate $2\pi$-adapted Hermite basis.
- `PaperLib.Gabor.Euclidean.multiTruePolyanalyticBargmann`: multivariate true polyanalytic Bargmann
  transform.
- `PaperLib.Gabor.Euclidean.polyGaussianWindow`, `PaperLib.Gabor.Euclidean.polyGaussianWindowLp`:
  polynomial-Gaussian windows on $\mathbb{R}^d$.

## Main results

- `PaperLib.Gabor.truePolyanalyticBargmann_twoPiHermiteFunctionLp`,
  `PaperLib.Gabor.truePolyanalyticBargmann_apply`,
  `PaperLib.Gabor.truePolyanalyticZeroEquivBargmannFock_truePolyanalyticBargmann_zero`
- `PaperLib.Gabor.Euclidean.multiTruePolyanalyticBargmann_twoPiHermitePiLp`,
  `PaperLib.Gabor.Euclidean.multiTruePolyanalyticBargmann_apply`
- `PaperLib.Gabor.Euclidean.polyGaussianWindowLp_ne_zero_iff`,
  `PaperLib.Gabor.Euclidean.polyGaussianWindowLp_eq_sum`,
  `PaperLib.Gabor.Euclidean.exp_mul_stft_polyGaussianWindowLp`

## References

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: 10.1007/978-1-4612-0003-1.
- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989.
  DOI: 10.1515/9781400882427.
- L. D. Abreu, *Sampling and interpolation in Bargmann–Fock spaces of polyanalytic functions*,
  Appl. Comput. Harmon. Anal. 29 (2010), no. 3, 287–302. DOI: 10.1016/j.acha.2009.11.004.
- N. L. Vasilevski, *On the structure of Bergman and poly-Bergman spaces*, Integral Equations
  Operator Theory 33 (1999), no. 4, 471–488. DOI: 10.1007/bf01291838.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set Finset Topology
open scoped Real ENNReal ComplexConjugate InnerProductSpace

/-! ### 1. Univariate True Polyanalytic Bargmann Transform -/

namespace PaperLib.Gabor

open _root_.Gabor

private lemma aeval_add_hermite_pair {R : Type*} [CommRing R] (x y : R) :
    ∀ n : ℕ,
      (Polynomial.aeval (x + y) (Polynomial.hermite n) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * y ^ (n - k) * Polynomial.aeval x (Polynomial.hermite k)) ∧
      (Polynomial.aeval (x + y) (Polynomial.hermite (n + 1)) =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : R) * y ^ (n + 1 - k) *
            Polynomial.aeval x (Polynomial.hermite k))
  | 0 => by
    constructor
    · simp [Polynomial.hermite_zero]
    · simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
        Polynomial.hermite_zero, Polynomial.hermite_one, map_one, Polynomial.aeval_X]
      ring
  | n + 1 => by
    have ih := aeval_add_hermite_pair x y n
    refine ⟨ih.2, ?_⟩
    have hx_mul : ∀ k : ℕ, x * Polynomial.aeval x (Polynomial.hermite k) =
        Polynomial.aeval x (Polynomial.hermite (k + 1)) +
          (k : R) * Polynomial.aeval x (Polynomial.hermite (k - 1)) := fun k ↦ by
      rw [Polynomial.hermite_succ, Polynomial.derivative_hermite]
      simp only [map_sub, map_nsmul]
      simp only [map_mul, nsmul_eq_mul, Polynomial.aeval_X]
      ring
    have hrec := congrArg (Polynomial.aeval (x + y)) (Polynomial.hermite_add_two n)
    simp only [map_sub, map_nsmul] at hrec
    simp only [map_mul, nsmul_eq_mul, Polynomial.aeval_X, Nat.cast_add, Nat.cast_one] at hrec
    rw [hrec, ih.2, ih.1]
    have hxsum : ∑ k ∈ Finset.range (n + 2), x * (((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite k)) =
        (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite (k + 1))) +
        ∑ k ∈ Finset.range (n + 2), (k : R) * ((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite (k - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination ((n + 1).choose k : R) * y ^ (n + 1 - k) * hx_mul k
    have hysum : ∑ k ∈ Finset.range (n + 2), y * (((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite k)) =
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 2 - k) *
          Polynomial.aeval x (Polynomial.hermite k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [show n + 2 - k = n + 1 - k + 1 by omega, pow_succ]
      ring
    have hcancel : (∑ k ∈ Finset.range (n + 2), (k : R) * ((n + 1).choose k : R) *
          y ^ (n + 1 - k) * Polynomial.aeval x (Polynomial.hermite (k - 1))) =
        ((n : R) + 1) * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * y ^ (n - k) *
          Polynomial.aeval x (Polynomial.hermite k) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : ((k : R) + 1) * ((n + 1).choose (k + 1) : R) =
          ((n : R) + 1) * (n.choose k : R) := by
        simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R)
          (show (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k by
            rw [mul_comm, ← Nat.add_one_mul_choose_eq])
      rw [show n + 1 - (k + 1) = n - k by omega]
      calc ((k + 1 : ℕ) : R) * ((n + 1).choose (k + 1) : R) * y ^ (n - k) *
              Polynomial.aeval x (Polynomial.hermite k)
          = (((k : R) + 1) * ((n + 1).choose (k + 1) : R)) * y ^ (n - k) *
              Polynomial.aeval x (Polynomial.hermite k) := by push_cast; ring
        _ = ((n : R) + 1) * ((n.choose k : R) * y ^ (n - k) *
              Polynomial.aeval x (Polynomial.hermite k)) := by rw [hch]; ring
    have h0 : ((∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 1 - k) *
              Polynomial.aeval x (Polynomial.hermite (k + 1))) +
            ((n : R) + 1) * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * y ^ (n - k) *
              Polynomial.aeval x (Polynomial.hermite k)) +
          (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 2 - k) *
            Polynomial.aeval x (Polynomial.hermite k)) -
          ((n : R) + 1) * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * y ^ (n - k) *
            Polynomial.aeval x (Polynomial.hermite k) =
        (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite (k + 1))) +
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * y ^ (n + 2 - k) *
          Polynomial.aeval x (Polynomial.hermite k) := by ring
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, hxsum, hysum, hcancel, h0,
      Finset.sum_range_succ (fun k ↦ ((n + 1).choose k : R) * y ^ (n + 1 - k) *
        Polynomial.aeval x (Polynomial.hermite (k + 1))) (n + 1),
      Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : R) * y ^ (n + 2 - k) *
        Polynomial.aeval x (Polynomial.hermite k)) (n + 1),
      Finset.sum_range_succ (fun k ↦ ((n + 2).choose k : R) * y ^ (n + 2 - k) *
        Polynomial.aeval x (Polynomial.hermite k)) (n + 2),
      Finset.sum_range_succ' (fun k ↦ ((n + 2).choose k : R) * y ^ (n + 2 - k) *
        Polynomial.aeval x (Polynomial.hermite k)) (n + 1)]
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.sub_zero]
    have hmid : (∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : R) * y ^ (n + 1 - k) *
          Polynomial.aeval x (Polynomial.hermite (k + 1))) +
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : R) * y ^ (n + 2 - (k + 1)) *
          Polynomial.aeval x (Polynomial.hermite (k + 1)) =
        ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : R) * y ^ (n + 2 - (k + 1)) *
          Polynomial.aeval x (Polynomial.hermite (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : ((n + 2).choose (k + 1) : R) =
          ((n + 1).choose k : R) + ((n + 1).choose (k + 1) : R) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → R)
          (by rw [Nat.choose_succ_succ, add_comm] :
            (n + 2).choose (k + 1) = (n + 1).choose k + (n + 1).choose (k + 1))
      rw [show n + 2 - (k + 1) = n + 1 - k by omega, hch]; ring
    linear_combination hmid

private lemma aeval_add_hermite {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.hermite n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * y ^ (n - k) * Polynomial.aeval x (Polynomial.hermite k) :=
  (aeval_add_hermite_pair x y n).1

private lemma integrable_abs_add_pow_mul_exp_neg_mul_sq {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (k : ℕ) :
    Integrable (fun t : ℝ ↦ (|t| + R) ^ k * Real.exp (-b * t ^ 2)) (volume : Measure ℝ) := by
  have hcont : Continuous fun t : ℝ ↦ (|t| + R) ^ k * Real.exp (-b * t ^ 2) := by fun_prop
  have h1 : ∀ t : ℝ, |t| ≤ (b / 2) * t ^ 2 + 1 / (2 * b) := fun t ↦ by
    have hsq : 0 ≤ (b * |t| - 1) ^ 2 := sq_nonneg _
    have h0 : 0 ≤ (b * |t| - 1) ^ 2 / (2 * b) := div_nonneg hsq (by positivity)
    have hsub : (b / 2) * t ^ 2 + 1 / (2 * b) - |t| = (b * |t| - 1) ^ 2 / (2 * b) := by
      have hts : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [hts]
      field_simp [hb.ne']
      ring
    linarith
  have hpow : ∀ t : ℝ, (|t| + R) ^ k ≤ (k.factorial : ℝ) * Real.exp (|t| + R) := fun t ↦ by
    have hp := Real.pow_div_factorial_le_exp (|t| + R) (by positivity) k
    have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀' hk).mp hp
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul
    ((k.factorial : ℝ) * Real.exp (R + 1 / (2 * b)))).mono' hcont.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)]
  calc (|t| + R) ^ k * Real.exp (-b * t ^ 2)
      ≤ ((k.factorial : ℝ) * Real.exp (|t| + R)) * Real.exp (-b * t ^ 2) := by
        gcongr; exact hpow t
    _ ≤ ((k.factorial : ℝ) * Real.exp ((b / 2) * t ^ 2 + 1 / (2 * b) + R)) *
          Real.exp (-b * t ^ 2) := by
        gcongr; exact h1 t
    _ = (k.factorial : ℝ) * Real.exp (R + 1 / (2 * b)) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [mul_assoc (k.factorial : ℝ), ← Real.exp_add]
        have hexp : (b / 2) * t ^ 2 + 1 / (2 * b) + R + -b * t ^ 2 =
            (R + 1 / (2 * b)) + -(b / 2) * t ^ 2 := by ring
        rw [hexp, Real.exp_add]
        ring

private lemma norm_cexp_neg_two_pi_sub_sq_le {c : ℂ} {R : ℝ} (hc : ‖c‖ ≤ R) (t : ℝ) :
    ‖Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)‖ ≤
      Real.exp (4 * Real.pi * R ^ 2) * Real.exp (-Real.pi * t ^ 2) := by
  have hre : (-2 * (Real.pi : ℂ) * ((t : ℂ) - c) ^ 2).re =
      -2 * Real.pi * (t - c.re) ^ 2 + 2 * Real.pi * c.im ^ 2 := by
    have hsq : ((t : ℂ) - c) ^ 2 =
        (((t - c.re) ^ 2 - c.im ^ 2 : ℝ) : ℂ) +
          (((-2 * (t - c.re) * c.im : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im c]
      push_cast
      linear_combination (c.im : ℂ) ^ 2 * Complex.I_sq
    have hmul : -2 * (Real.pi : ℂ) * ((t : ℂ) - c) ^ 2 =
        (((-2 * Real.pi * (t - c.re) ^ 2 + 2 * Real.pi * c.im ^ 2 : ℝ) : ℂ)) +
          (((4 * Real.pi * (t - c.re) * c.im : ℝ) : ℂ) * Complex.I) := by
      rw [hsq]
      push_cast
      ring
    rw [hmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_sq : c.re ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg ((norm_nonneg c).trans hc)]
      exact (Complex.abs_re_le_norm c).trans hc)
  have him_sq : c.im ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg ((norm_nonneg c).trans hc)]
      exact (Complex.abs_im_le_norm c).trans hc)
  have hquad : -2 * (t - c.re) ^ 2 ≤ -t ^ 2 + 2 * c.re ^ 2 := by
    nlinarith [sq_nonneg (t - 2 * c.re)]
  rw [Complex.norm_exp, hre, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [Real.pi_pos]

private lemma integrable_poly_sub_mul_cexp (P : Polynomial ℂ) (c : ℂ) :
    Integrable
      (fun t : ℝ ↦ P.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2))
      (volume : Measure ℝ) := by
  have hcont : Continuous fun t : ℝ ↦
      P.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2) :=
    (P.continuous.comp (Complex.continuous_ofReal.sub continuous_const)).mul (by fun_prop)
  let R : ℝ := ‖c‖
  have hR : 0 ≤ R := norm_nonneg c
  let B : ℝ → ℝ := fun t ↦ Real.exp (4 * Real.pi * R ^ 2) *
    ∑ i ∈ Finset.range (P.natDegree + 1),
      ‖P.coeff i‖ * ((|t| + R) ^ i * Real.exp (-Real.pi * t ^ 2))
  have hB : Integrable B (volume : Measure ℝ) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_abs_add_pow_mul_exp_neg_mul_sq Real.pi_pos hR i).const_mul _
  refine hB.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hP : ‖P.eval ((t : ℂ) - c)‖ ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (|t| + R) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    gcongr
    calc ‖(t : ℂ) - c‖ ≤ ‖(t : ℂ)‖ + ‖c‖ := norm_sub_le _ _
      _ = |t| + R := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hexp := norm_cexp_neg_two_pi_sub_sq_le (le_refl R) t
  rw [norm_mul]
  calc ‖P.eval ((t : ℂ) - c)‖ * ‖Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)‖
      ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (|t| + R) ^ i) *
          (Real.exp (4 * Real.pi * R ^ 2) * Real.exp (-Real.pi * t ^ 2)) :=
        mul_le_mul hP hexp (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = B t := by
        dsimp only [B]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private lemma differentiable_integral_poly_sub_mul_cexp (P : Polynomial ℂ) :
    Differentiable ℂ (fun c : ℂ ↦
      ∫ t : ℝ, P.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)) := by
  intro c₀
  let Q : Polynomial ℂ :=
    -Polynomial.derivative P + Polynomial.C (4 * Real.pi : ℂ) * Polynomial.X * P
  let R : ℝ := ‖c₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let bound : ℝ → ℝ := fun t ↦ Real.exp (4 * Real.pi * R ^ 2) *
    ∑ i ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff i‖ * ((|t| + R) ^ i * Real.exp (-Real.pi * t ^ 2))
  have hbound : Integrable bound (volume : Measure ℝ) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_abs_add_pow_mul_exp_neg_mul_sq Real.pi_pos hR i).const_mul _
  have hdiff : ∀ (t : ℝ) (c : ℂ),
      HasDerivAt
        (fun w : ℂ ↦ P.eval ((t : ℂ) - w) * Complex.exp (-2 * Real.pi * ((t : ℂ) - w) ^ 2))
        (Q.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)) c :=
    fun t c ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ (t : ℂ) - w) (-1 : ℂ) c := by
      simpa using (hasDerivAt_id c).const_sub (t : ℂ)
    have hP : HasDerivAt (fun w : ℂ ↦ P.eval ((t : ℂ) - w))
        ((Polynomial.derivative P).eval ((t : ℂ) - c) * (-1 : ℂ)) c :=
      (P.hasDerivAt ((t : ℂ) - c)).comp c hsub
    have hexp_in : HasDerivAt (fun w : ℂ ↦ -2 * (Real.pi : ℂ) * ((t : ℂ) - w) ^ 2)
        (-2 * (Real.pi : ℂ) * (2 * ((t : ℂ) - c) ^ 1 * (-1 : ℂ))) c :=
      (hsub.pow 2).const_mul (-2 * (Real.pi : ℂ))
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * Real.pi * ((t : ℂ) - w) ^ 2))
        (Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2) *
          (4 * (Real.pi : ℂ) * ((t : ℂ) - c))) c := by
      refine hexp_in.cexp.congr_deriv ?_
      simp only [pow_one]
      ring
    refine (hP.mul hexp).congr_deriv ?_
    simp only [Q, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hle : ∀ (t : ℝ) (c : ℂ), c ∈ Metric.ball c₀ 1 →
      ‖Q.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)‖ ≤ bound t :=
    fun t c hc ↦ by
    have hcR : ‖c‖ ≤ R := by
      have hdist : ‖c - c₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hc
      linarith [norm_le_insert' c c₀]
    have hQ : ‖Q.eval ((t : ℂ) - c)‖ ≤
        ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ * (|t| + R) ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_pow]
      gcongr
      calc ‖(t : ℂ) - c‖ ≤ ‖(t : ℂ)‖ + ‖c‖ := norm_sub_le _ _
        _ = |t| + ‖c‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |t| + R := by gcongr
    have hexp := norm_cexp_neg_two_pi_sub_sq_le hcR t
    rw [norm_mul]
    calc ‖Q.eval ((t : ℂ) - c)‖ * ‖Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)‖
        ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ * (|t| + R) ^ i) *
            (Real.exp (4 * Real.pi * R ^ 2) * Real.exp (-Real.pi * t ^ 2)) :=
          mul_le_mul hQ hexp (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = bound t := by
          dsimp only [bound]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hasd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds c₀ zero_lt_one)
    (.of_forall fun c ↦ (integrable_poly_sub_mul_cexp P c).aestronglyMeasurable)
    (integrable_poly_sub_mul_cexp P c₀)
    (integrable_poly_sub_mul_cexp Q c₀).aestronglyMeasurable
    (.of_forall hle) hbound (.of_forall fun t c _ ↦ hdiff t c)).2
  exact hasd.differentiableAt

private lemma integral_eval_sub_mul_cexp_neg_two_pi_sq (P : Polynomial ℂ) (c : ℂ) :
    (∫ t : ℝ, P.eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)) =
      ∫ t : ℝ, P.eval (t : ℂ) * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2) := by
  let F : ℂ → ℂ := fun w ↦
    ∫ t : ℝ, P.eval ((t : ℂ) - w) * Complex.exp (-2 * Real.pi * ((t : ℂ) - w) ^ 2)
  let G : ℂ → ℂ := fun w ↦ F w - F 0
  have hF_diff : Differentiable ℂ F := differentiable_integral_poly_sub_mul_cexp P
  have hG_an : AnalyticOnNhd ℂ G Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (hF_diff.sub_const (F 0))
  have hreal : ∀ r : ℝ, G (r : ℂ) = 0 := fun r ↦ by
    dsimp only [G, F]
    rw [sub_eq_zero, ← integral_add_right_eq_self _ r]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [sub_zero, Complex.ofReal_add, add_sub_cancel_right]
  have h_emb : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_ne_zero.mpr hx)
  have h_fw : ∃ᶠ w in 𝓝[≠] (0 : ℂ), G w = 0 :=
    h_emb.frequently (Eventually.of_forall fun r ↦ hreal r).frequently
  have hzero := hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 0) h_fw (Set.mem_univ c)
  simpa [G, F, sub_eq_zero] using hzero

private lemma twoPiHermiteNormalization_eq (m : ℕ) :
    TauCeti.twoPiHermiteNormalization m =
      (m.factorial : ℝ) * (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)) := by
  have h1 : ∀ x : ℝ, TauCeti.twoPiHermiteNormalization m *
        (TauCeti.twoPiHermiteFunction m x * TauCeti.twoPiHermiteFunction m x) =
      ((TauCeti.twoPiHermiteDilated m).eval x * Real.exp (-(Real.pi * x ^ 2))) ^ 2 := fun x ↦ by
    rw [TauCeti.twoPiHermiteFunction_eq_eval_mul_exp, div_mul_div_comm, ← sq, ← sq,
      Real.sq_sqrt (TauCeti.twoPiHermiteNormalization_pos m).le,
      mul_div_cancel₀ _ (TauCeti.twoPiHermiteNormalization_pos m).ne']
  have h2 : ∀ x : ℝ, ((m.factorial : ℝ) * (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi))) *
        (TauCeti.twoPiHermiteFunction m x * TauCeti.twoPiHermiteFunction m x) =
      ((TauCeti.twoPiHermiteDilated m).eval x * Real.exp (-(Real.pi * x ^ 2))) ^ 2 := fun x ↦ by
    rw [TauCeti.twoPiHermiteFunction_def, TauCeti.hermiteFunction_def,
      TauCeti.eval_twoPiHermiteDilated, TauCeti.eval_hermiteDilated]
    have hsq1 : Real.sqrt (Real.sqrt (2 * Real.pi)) ^ 2 = Real.sqrt (2 * Real.pi) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) ^ 2 =
        (m.factorial : ℝ) * Real.sqrt Real.pi :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    have hexp : -((Real.sqrt (2 * Real.pi) * x) ^ 2 / 2) = -(Real.pi * x ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hne_d : Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Real.sqrt_pos.mpr Real.pi_pos))).ne'
    rw [hexp]
    field_simp
    rw [hsq1, hsq2]
    ring
  have hint :
      (∫ x : ℝ, TauCeti.twoPiHermiteNormalization m *
          (TauCeti.twoPiHermiteFunction m x * TauCeti.twoPiHermiteFunction m x)) =
        ∫ x : ℝ, ((m.factorial : ℝ) * (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi))) *
          (TauCeti.twoPiHermiteFunction m x * TauCeti.twoPiHermiteFunction m x) :=
    integral_congr_ae (.of_forall fun x ↦ (h1 x).trans (h2 x).symm)
  rw [integral_const_mul, integral_const_mul,
    TauCeti.integral_twoPiHermiteFunction_mul_twoPiHermiteFunction m m] at hint
  simpa using hint

/-- The univariate true polyanalytic Bargmann transform
`B_{(q)} : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] TruePolyanalyticFockSpace q`, sending the `n`-th Fourier-adapted
Hermite function `TauCeti.twoPiHermiteFunctionLp ℂ n` to
`(-1 : ℂ) ^ q • Complex.complexHermiteTruePolyanalytic q n`. -/
def truePolyanalyticBargmann (q : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Complex.TruePolyanalyticFockSpace q where
  toFun f := (-1 : ℂ) ^ q •
    ((Complex.complexHermiteBasis q).repr.symm ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f))
  invFun u := (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.symm
    ((Complex.complexHermiteBasis q).repr ((-1 : ℂ) ^ q • u))
  left_inv f := by
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, smul_smul, ← pow_add]
    rw [show q + q = 2 * q by omega, pow_mul]; simp
  right_inv u := by
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul]
    rw [smul_smul, ← pow_add, show q + q = 2 * q by omega, pow_mul]; simp
  map_add' f g := by simp [smul_add]
  map_smul' c f := by simp [smul_comm c ((-1 : ℂ) ^ q)]
  norm_map' f := by simp [norm_smul]

/-- Definitional unfolding of `Gabor.truePolyanalyticBargmann`. -/
theorem truePolyanalyticBargmann_def (q : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    truePolyanalyticBargmann q f =
      (-1 : ℂ) ^ q •
        (Complex.complexHermiteBasis q).repr.symm
          ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f) := by
  rfl

/-- Action of `Gabor.truePolyanalyticBargmann` on the `n`-th Fourier-adapted Hermite basis
vector. -/
@[simp]
theorem truePolyanalyticBargmann_twoPiHermiteFunctionLp (q n : ℕ) :
    truePolyanalyticBargmann q (TauCeti.twoPiHermiteFunctionLp ℂ n) =
      (-1 : ℂ) ^ q • Complex.complexHermiteTruePolyanalytic q n := by
  rw [truePolyanalyticBargmann_def, ← TauCeti.coe_twoPiHermiteHilbertBasis ℂ,
    HilbertBasis.repr_self, HilbertBasis.repr_symm_single, Complex.coe_complexHermiteBasis]

private lemma truePolyanalyticBargmann_apply_basis (q n : ℕ) (x ω : ℝ) :
    (truePolyanalyticBargmann q (TauCeti.twoPiHermiteFunctionLp ℂ n)).eval
        (Real.sqrt Real.pi * ((x : ℂ) - Complex.I * (ω : ℂ))) =
      Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
          Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        stft (TauCeti.twoPiHermiteFunctionLp ℂ q) (TauCeti.twoPiHermiteFunctionLp ℂ n) x ω := by
  let z : ℂ := (Real.sqrt Real.pi : ℂ) * ((x : ℂ) - Complex.I * (ω : ℂ))
  let c : ℂ := ((x : ℂ) - Complex.I * (ω : ℂ)) / 2
  rw [truePolyanalyticBargmann_twoPiHermiteFunctionLp,
    Complex.TruePolyanalyticFockSpace.eval_smul,
    Complex.TruePolyanalyticFockSpace.eval_complexHermiteTruePolyanalytic,
    stft_eq_integral, ← integral_const_mul]
  have hcoe_q : (fun t : ℝ ↦
      star ((TauCeti.twoPiHermiteFunctionLp ℂ q : ℝ → ℂ) (t - x))) =ᵐ[volume]
      fun t : ℝ ↦ (TauCeti.twoPiHermiteFunction q (t - x) : ℂ) := by
    have hsub :=
      (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
        (TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) q)
    filter_upwards [hsub] with t ht
    dsimp only [Function.comp_apply] at ht
    rw [ht]; simp [Complex.coe_algebraMap]
  have hae_ofReal : ∀ (m : ℕ) (u : ℝ),
      ((Polynomial.aeval (u * Real.sqrt 2) (Polynomial.hermite m) : ℝ) : ℂ) =
        Polynomial.aeval ((u : ℂ) * (Real.sqrt 2 : ℂ)) (Polynomial.hermite m) := fun m u ↦ by
    rw [← Complex.ofReal_mul]
    exact (Polynomial.aeval_algHom_apply
      (Complex.ofRealAm.restrictScalars ℤ) (u * Real.sqrt 2) (Polynomial.hermite m)).symm
  have hsqrt2 : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt 2 : ℂ) =
      2 * (Real.sqrt Real.pi : ℂ) := by
    norm_cast
    rw [Real.sqrt_mul zero_le_two]
    calc Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by ring
      _ = 2 * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
  have hae_2pi : ∀ (m : ℕ) (u : ℝ),
      ((Polynomial.aeval (Real.sqrt (2 * Real.pi) * u * Real.sqrt 2)
          (Polynomial.hermite m) : ℝ) : ℂ) =
        Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * (u : ℂ)) (Polynomial.hermite m) :=
    fun m u ↦ by rw [hae_ofReal, Complex.ofReal_mul, mul_right_comm, hsqrt2]
  have hstft_eq :
      (∫ t : ℝ, Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
          Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        ((TauCeti.twoPiHermiteFunctionLp ℂ n : ℝ → ℂ) t *
          star ((TauCeti.twoPiHermiteFunctionLp ℂ q : ℝ → ℂ) (t - x)) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)))) =
      (Real.sqrt (TauCeti.twoPiHermiteNormalization n) *
        Real.sqrt (TauCeti.twoPiHermiteNormalization q) : ℂ)⁻¹ *
      ∫ t : ℝ,
        Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * (t : ℂ)) (Polynomial.hermite n) *
          Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * ((t - x : ℝ) : ℂ))
            (Polynomial.hermite q) *
          Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n, hcoe_q] with t hn hq
    rw [hn, hq]
    simp only [Complex.coe_algebraMap, TauCeti.twoPiHermiteFunction_eq_eval_mul_exp,
      TauCeti.eval_twoPiHermiteDilated, TauCeti.eval_hermiteDilated,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow]
    have hexp_alg :
        ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
            Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) +
          (-(Real.pi * (t : ℂ) ^ 2) + -(Real.pi * ((t - x : ℝ) : ℂ) ^ 2) +
            -2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) =
        -2 * Real.pi * ((t : ℂ) - c) ^ 2 := by
      dsimp only [c]; push_cast
      linear_combination (Real.pi / 2 : ℂ) * (ω : ℂ) ^ 2 * Complex.I_sq
    rw [hae_2pi n t, hae_2pi q (t - x)]
    have hcexp_eq :
        Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
            Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
          (Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) *
            Complex.exp (-(Real.pi * ((t - x : ℝ) : ℂ) ^ 2)) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) =
        Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hexp_alg]
    rw [← hcexp_eq]
    ring
  rw [hstft_eq]
  let P : ℕ → Polynomial ℂ := fun m ↦
    ((Polynomial.hermite m).map (algebraMap ℤ ℂ)).comp
      (Polynomial.C (2 * (Real.sqrt Real.pi : ℂ)) * Polynomial.X)
  have hP_eval : ∀ (m : ℕ) (w : ℂ),
      (P m).eval w = Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * w) (Polynomial.hermite m) :=
    fun m w ↦ by
    simp only [P, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_map, Polynomial.aeval_def]
  have harg1 : ∀ t : ℝ,
      2 * (Real.sqrt Real.pi : ℂ) * (t : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) * ((t : ℂ) - c) + z :=
    fun t ↦ by dsimp only [z, c]; ring
  have harg2 : ∀ t : ℝ, 2 * (Real.sqrt Real.pi : ℂ) * ((t - x : ℝ) : ℂ) =
      2 * (Real.sqrt Real.pi : ℂ) * ((t : ℂ) - c) + (-star z) := fun t ↦ by
    dsimp only [z, c]
    have hstar : star ((Real.sqrt Real.pi : ℂ) * ((x : ℂ) - Complex.I * (ω : ℂ))) =
        (Real.sqrt Real.pi : ℂ) * ((x : ℂ) + Complex.I * (ω : ℂ)) := by
      simp only [map_mul, map_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hstar]; push_cast; ring
  have hexpand : ∀ t : ℝ,
      Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * (t : ℂ)) (Polynomial.hermite n) *
        Polynomial.aeval (2 * (Real.sqrt Real.pi : ℂ) * ((t - x : ℝ) : ℂ))
          (Polynomial.hermite q) *
        Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (q + 1),
        ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
          ((P j * P k).eval ((t : ℂ) - c) * Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2)) :=
    fun t ↦ by
    rw [harg1 t, harg2 t, aeval_add_hermite n _ z, aeval_add_hermite q _ (-star z),
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, hP_eval j ((t : ℂ) - c), hP_eval k ((t : ℂ) - c)]; ring
  simp_rw [hexpand]
  have hint_jk : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (q + 1),
      Integrable (fun t : ℝ ↦
        ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
          ((P j * P k).eval ((t : ℂ) - c) *
            Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2))) (volume : Measure ℝ) :=
    fun j _ k _ ↦ (integrable_poly_sub_mul_cexp (P j * P k) c).const_mul _
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint_jk j hj k hk]
  have hterm_int :
      (∑ j ∈ Finset.range (n + 1),
        ∫ t : ℝ, ∑ k ∈ Finset.range (q + 1),
          ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
            ((P j * P k).eval ((t : ℂ) - c) *
              Complex.exp (-2 * Real.pi * ((t : ℂ) - c) ^ 2))) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (q + 1),
        ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
          (if j = k then (TauCeti.twoPiHermiteNormalization k : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k hk ↦ hint_jk j hj k hk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_eval_sub_mul_cexp_neg_two_pi_sq (P j * P k) c]
    have horth :
        (∫ t : ℝ, (P j * P k).eval (t : ℂ) * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2)) =
        (((∫ t : ℝ, (TauCeti.twoPiHermiteDilated j).eval t *
            (TauCeti.twoPiHermiteDilated k).eval t *
            Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ)) := by
      have hof :
          (∫ t : ℝ, (((TauCeti.twoPiHermiteDilated j).eval t *
              (TauCeti.twoPiHermiteDilated k).eval t *
              Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ)) =
            (((∫ t : ℝ, (TauCeti.twoPiHermiteDilated j).eval t *
              (TauCeti.twoPiHermiteDilated k).eval t *
              Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ)) :=
        integral_ofReal
      rw [← hof]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [Polynomial.eval_mul, hP_eval, TauCeti.eval_twoPiHermiteDilated,
        TauCeti.eval_hermiteDilated, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [hae_2pi j t, hae_2pi k t]
      congr 2; push_cast; ring
    rw [horth,
      TauCeti.integral_twoPiHermiteDilated_mul_twoPiHermiteDilated_mul_gaussianWeight j k]
    by_cases hjk : j = k <;> simp [hjk]
  rw [hterm_int]
  have hdiag :
      (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (q + 1),
        ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
          (if j = k then (TauCeti.twoPiHermiteNormalization k : ℂ) else 0)) =
      ∑ r ∈ Finset.range (min n q + 1),
        ((n.choose r : ℂ) * (q.choose r : ℂ) * z ^ (n - r) * (-star z) ^ (q - r)) *
          (TauCeti.twoPiHermiteNormalization r : ℂ) := by
    have hinner_eq : ∀ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (q + 1),
          ((n.choose j : ℂ) * (q.choose k : ℂ) * z ^ (n - j) * (-star z) ^ (q - k)) *
            (if j = k then (TauCeti.twoPiHermiteNormalization k : ℂ) else 0)) =
        if j ∈ Finset.range (q + 1) then
          ((n.choose j : ℂ) * (q.choose j : ℂ) * z ^ (n - j) * (-star z) ^ (q - j)) *
            (TauCeti.twoPiHermiteNormalization j : ℂ)
        else 0 := fun j _ ↦ by
      by_cases hjq : j ∈ Finset.range (q + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjq h), Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hjq hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjq)]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j ≠ k := fun h ↦ hjq (h ▸ hk)
        simp [hjk]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.sum_filter]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
  rw [hdiag, Complex.fockHermitePoly_apply]
  set α : ℝ := Real.sqrt Real.pi / Real.sqrt (2 * Real.pi)
  have hα_pos : 0 < α := by positivity
  have hnorm_eq : ∀ m : ℕ, TauCeti.twoPiHermiteNormalization m = (m.factorial : ℝ) * α :=
    fun m ↦ twoPiHermiteNormalization_eq m
  have hden : (Real.sqrt (TauCeti.twoPiHermiteNormalization n) : ℂ) *
        (Real.sqrt (TauCeti.twoPiHermiteNormalization q) : ℂ) =
      (Real.sqrt ((n.factorial : ℝ) * (q.factorial : ℝ)) : ℂ) * (α : ℂ) := by
    rw [hnorm_eq n, hnorm_eq q, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _)]
    calc Real.sqrt (n.factorial : ℝ) * Real.sqrt α *
            (Real.sqrt (q.factorial : ℝ) * Real.sqrt α)
        = (Real.sqrt (n.factorial : ℝ) * Real.sqrt (q.factorial : ℝ)) *
            (Real.sqrt α * Real.sqrt α) := by ring
      _ = Real.sqrt (n.factorial : ℝ) * Real.sqrt (q.factorial : ℝ) * α := by
          rw [Real.mul_self_sqrt hα_pos.le]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  rw [hden]
  have hsum_eq :
      ∑ r ∈ Finset.range (min n q + 1),
        ((Real.sqrt ((n.factorial : ℝ) * (q.factorial : ℝ)) : ℂ) * (α : ℂ))⁻¹ *
          (((n.choose r : ℂ) * (q.choose r : ℂ) * z ^ (n - r) * (-star z) ^ (q - r)) *
            (TauCeti.twoPiHermiteNormalization r : ℂ)) =
      (-1 : ℂ) ^ q *
        ((Real.sqrt ((n.factorial : ℝ) * (q.factorial : ℝ)) : ℂ)⁻¹ *
          ∑ r ∈ Finset.range (min n q + 1),
            (-1 : ℂ) ^ r * (r.factorial : ℂ) * (n.choose r : ℂ) * (q.choose r : ℂ) *
              z ^ (n - r) * (star z) ^ (q - r)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hr
    rw [hnorm_eq r, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv,
      show (-star z) ^ (q - r) = (-1 : ℂ) ^ (q - r) * (star z) ^ (q - r) by
        rw [neg_eq_neg_one_mul, mul_pow]]
    have hsign : (-1 : ℂ) ^ (q - r) = (-1 : ℂ) ^ q * (-1 : ℂ) ^ r := by
      have hp : (-1 : ℂ) ^ (q - r) * (-1 : ℂ) ^ (2 * r) = (-1 : ℂ) ^ q * (-1 : ℂ) ^ r := by
        rw [← pow_add, show q - r + 2 * r = q + r by omega, pow_add]
      rwa [pow_mul, neg_one_sq, one_pow, mul_one] at hp
    rw [hsign]
    have hmul_cancel : ((α : ℂ)⁻¹ * (α : ℂ)) = 1 := inv_mul_cancel₀ hα_ne
    linear_combination (hmul_cancel * ((-1 : ℂ) ^ q *
      ((Real.sqrt ((n.factorial : ℝ) * (q.factorial : ℝ)) : ℂ)⁻¹ *
        ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (n.choose r : ℂ) * (q.choose r : ℂ) *
          z ^ (n - r) * (star z) ^ (q - r)))))
  conv_rhs => rw [Finset.mul_sum]
  exact hsum_eq.symm

/-- Pointwise STFT evaluation formula for `Gabor.truePolyanalyticBargmann`:
for every `q : ℕ`, `f : L²(ℝ, ℂ)`, and `x, ω : ℝ`,
`(truePolyanalyticBargmann q f).eval (√π * (x - i ω))` equals
`exp ((π/2)(x² + ω²) + π i x ω) * stft (twoPiHermiteFunctionLp ℂ q) f x ω`. -/
theorem truePolyanalyticBargmann_apply (q : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    (truePolyanalyticBargmann q f).eval (Real.sqrt Real.pi * ((x : ℂ) - Complex.I * (ω : ℂ))) =
      Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
          Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        stft (TauCeti.twoPiHermiteFunctionLp ℂ q) f x ω := by
  let z : ℂ := Real.sqrt Real.pi * ((x : ℂ) - Complex.I * (ω : ℂ))
  obtain ⟨C, _, hC⟩ := Complex.TruePolyanalyticFockSpace.norm_eval_le q
  let ev : Complex.TruePolyanalyticFockSpace q →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ u.eval z
        map_add' := fun u v ↦ Complex.TruePolyanalyticFockSpace.eval_add u v z
        map_smul' := fun c u ↦ Complex.TruePolyanalyticFockSpace.eval_smul c u z }
      (C * (1 + ‖z‖ ^ 2) ^ ((q : ℝ) / 2) * Real.exp (‖z‖ ^ 2 / 2))
      (fun u ↦ hC u z)
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
    ev.comp (truePolyanalyticBargmann q).toContinuousLinearEquiv.toContinuousLinearMap
  let e : ℂ := Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
    Real.pi * Complex.I * (x : ℂ) * (ω : ℂ))
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ e * stft (TauCeti.twoPiHermiteFunctionLp ℂ q) g x ω
        map_add' := fun g₁ g₂ ↦ by rw [stft_add_right, mul_add]
        map_smul' := fun c g ↦ by
          rw [stft_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
      (‖e‖ * ‖TauCeti.twoPiHermiteFunctionLp ℂ q‖)
      (fun g ↦ by
        have hstft : ‖stft (TauCeti.twoPiHermiteFunctionLp ℂ q) g x ω‖ ≤
            ‖TauCeti.twoPiHermiteFunctionLp ℂ q‖ * ‖g‖ :=
          norm_stft_le (TauCeti.twoPiHermiteFunctionLp ℂ q) g x ω
        calc ‖e * stft (TauCeti.twoPiHermiteFunctionLp ℂ q) g x ω‖
            = ‖e‖ * ‖stft (TauCeti.twoPiHermiteFunctionLp ℂ q) g x ω‖ := norm_mul _ _
          _ ≤ ‖e‖ * (‖TauCeti.twoPiHermiteFunctionLp ℂ q‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left hstft (norm_nonneg e)
          _ = ‖e‖ * ‖TauCeti.twoPiHermiteFunctionLp ℂ q‖ * ‖g‖ := (mul_assoc _ _ _).symm)
  have hrep := (TauCeti.twoPiHermiteHilbertBasis ℂ).hasSum_repr f
  have h1 := L₁.hasSum hrep
  have h2 := L₂.hasSum hrep
  have hbasis : ∀ n : ℕ, L₁ (TauCeti.twoPiHermiteHilbertBasis ℂ n) =
      L₂ (TauCeti.twoPiHermiteHilbertBasis ℂ n) := fun n ↦ by
    simp only [L₁, L₂, ev, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, TauCeti.coe_twoPiHermiteHilbertBasis]
    exact truePolyanalyticBargmann_apply_basis q n x ω
  exact show L₁ f = L₂ f from h1.unique (by simpa only [map_smul, hbasis] using h2)

private lemma twoPiHermiteFunctionLp_zero_eq_gaussianWindowLp :
    TauCeti.twoPiHermiteFunctionLp ℂ 0 = gaussianWindowLp := by
  apply Lp.ext
  filter_upwards [TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) 0,
    coeFn_gaussianWindowLp] with t h1 h2
  rw [h1, h2, Complex.coe_algebraMap, TauCeti.twoPiHermiteFunction_zero, gaussianWindow_apply]
  have hconst : (Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) =
      (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Real.sqrt_nonneg 2),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne',
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
    norm_num
  rw [Complex.ofReal_mul, hconst, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Compatibility at level `q = 0`: `Complex.truePolyanalyticZeroEquivBargmannFock` carries
`truePolyanalyticBargmann 0 f` to the `π`-scaled Bargmann transform `bargmannTransformPi f`
evaluated at `z / √π`. -/
theorem truePolyanalyticZeroEquivBargmannFock_truePolyanalyticBargmann_zero
    (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Complex.truePolyanalyticZeroEquivBargmannFock (truePolyanalyticBargmann 0 f) z =
      bargmannTransformPi f (z / Real.sqrt Real.pi) := by
  let w : ℂ := z / (Real.sqrt Real.pi : ℂ)
  let x : ℝ := w.re
  let ω : ℝ := -w.im
  have hz : z = (Real.sqrt Real.pi : ℂ) * ((x : ℂ) - Complex.I * (ω : ℂ)) := by
    have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hw : (x : ℂ) - Complex.I * (ω : ℂ) = w := by
      dsimp only [x, ω]
      have hreim := Complex.re_add_im w
      push_cast; linear_combination hreim
    rw [hw]
    dsimp only [w]
    exact (mul_div_cancel₀ z hs_ne).symm
  rw [Complex.truePolyanalyticZeroEquivBargmannFock_apply,
    Complex.TruePolyanalyticFockSpace.coe_eq_eval]
  conv_lhs => rw [hz]
  rw [truePolyanalyticBargmann_apply, twoPiHermiteFunctionLp_zero_eq_gaussianWindowLp]
  have hnorm : ‖w‖ ^ 2 = x ^ 2 + ω ^ 2 := by
    dsimp only [x, ω]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have heta : Complex.exp ((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
        Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) = bargmannEta w := by
    rw [bargmannEta_apply, show (‖w‖ : ℂ) ^ 2 = ((x ^ 2 + ω ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow, hnorm]]
    dsimp only [x, ω]; push_cast; ring_nf
  rw [heta, mul_comm (bargmannEta w)]
  exact stft_gaussianWindowLp_mul_bargmannEta f w

end PaperLib.Gabor

/-! ### 2. Multivariate 2π-Hermite Basis and True Polyanalytic Bargmann Transform -/

namespace PaperLib.Gabor.Euclidean

open _root_.Gabor.Euclidean

section MultiHermiteBasis

/-- Product of `2π`-adapted Hermite functions on `EuclideanSpace ℝ (Fin d)`:
`twoPiHermitePi q x = ∏ i, (TauCeti.twoPiHermiteFunction (q i) (x i) : ℂ)`. -/
def twoPiHermitePi {d : ℕ} (q : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, (TauCeti.twoPiHermiteFunction (q i) (x i) : ℂ)

/-- Definitional unfolding of `Gabor.Euclidean.twoPiHermitePi`. -/
theorem twoPiHermitePi_def {d : ℕ} (q : Fin d → ℕ) :
    twoPiHermitePi q = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, (TauCeti.twoPiHermiteFunction (q i) (x i) : ℂ) := by
  rfl

/-- Pointwise evaluation of `Gabor.Euclidean.twoPiHermitePi`. -/
@[simp, grind =]
theorem twoPiHermitePi_apply {d : ℕ} (q : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    twoPiHermitePi q x = ∏ i : Fin d, (TauCeti.twoPiHermiteFunction (q i) (x i) : ℂ) := by
  rfl

/-- Continuity of `Gabor.Euclidean.twoPiHermitePi q` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_twoPiHermitePi {d : ℕ} (q : Fin d → ℕ) :
    Continuous (twoPiHermitePi q) := by
  rw [twoPiHermitePi_def]
  fun_prop

/-- Square-integrability of `Gabor.Euclidean.twoPiHermitePi q` with respect to Lebesgue volume on
`EuclideanSpace ℝ (Fin d)`. -/
theorem memLp_two_twoPiHermitePi {d : ℕ} (q : Fin d → ℕ) :
    MemLp (twoPiHermitePi q) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hpi : MemLp (fun y : Fin d → ℝ ↦
      ∏ i : Fin d, (TauCeti.twoPiHermiteFunction (q i) (y i) : ℂ))
      2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    TauCeti.memLp_pi_prod fun i ↦ by
      simpa only [Complex.coe_algebraMap] using
        TauCeti.memLp_two_algebraMap_twoPiHermiteFunction (𝕜 := ℂ) (q i)
  exact (hpi.comp_measurePreserving
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))).ae_eq (.of_forall
      fun _ ↦ rfl)

/-- `L²(EuclideanSpace ℝ (Fin d), ℂ)` class of `twoPiHermitePi q`. -/
def twoPiHermitePiLp {d : ℕ} (q : Fin d → ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_twoPiHermitePi q).toLp (twoPiHermitePi q)

/-- Definitional unfolding of `Gabor.Euclidean.twoPiHermitePiLp`. -/
theorem twoPiHermitePiLp_def {d : ℕ} (q : Fin d → ℕ) :
    twoPiHermitePiLp q = (memLp_two_twoPiHermitePi q).toLp (twoPiHermitePi q) := by rfl

/-- Almost-everywhere representative of `Gabor.Euclidean.twoPiHermitePiLp q`. -/
theorem coeFn_twoPiHermitePiLp {d : ℕ} (q : Fin d → ℕ) :
    (⇑(twoPiHermitePiLp q) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] twoPiHermitePi q :=
  (memLp_two_twoPiHermitePi q).coeFn_toLp

/-- Orthonormal Hilbert basis of `L²(EuclideanSpace ℝ (Fin d), ℂ)` formed by the multivariate
`2π`-adapted Hermite functions `twoPiHermitePiLp`. -/
def twoPiHermitePiHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (TauCeti.piHilbertBasis fun _ : Fin d ↦ TauCeti.twoPiHermiteHilbertBasis ℂ).mapₗᵢ
    (MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
      (.of_eq (funext fun x ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm_apply_apply x)))

/-- Coercion of `Gabor.Euclidean.twoPiHermitePiHilbertBasis d` agrees with `twoPiHermitePiLp`. -/
@[simp]
theorem coe_twoPiHermitePiHilbertBasis (d : ℕ) :
    ⇑(twoPiHermitePiHilbertBasis d) = twoPiHermitePiLp := by
  funext q
  rw [twoPiHermitePiHilbertBasis, HilbertBasis.coe_mapₗᵢ, Function.comp_apply]
  apply Lp.ext
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    (.of_eq (funext fun x ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm_apply_apply x))
    (TauCeti.piHilbertBasis (fun _ : Fin d ↦ TauCeti.twoPiHermiteHilbertBasis ℂ) q)
  have hpi := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).quasiMeasurePreserving.ae_eq_comp
    (TauCeti.coeFn_piHilbertBasis (fun _ : Fin d ↦ TauCeti.twoPiHermiteHilbertBasis ℂ) q)
  have hcoord : ∀ i : Fin d, ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      TauCeti.twoPiHermiteHilbertBasis ℂ (q i) (x i) =
        (TauCeti.twoPiHermiteFunction (q i) (x i) : ℂ) := fun i ↦ by
    have h1 : ⇑(TauCeti.twoPiHermiteHilbertBasis ℂ (q i)) =ᵐ[volume]
        fun t : ℝ ↦ (TauCeti.twoPiHermiteFunction (q i) t : ℂ) := by
      rw [TauCeti.coe_twoPiHermiteHilbertBasis]
      filter_upwards [TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) (q i)] with t ht
      rw [ht, Complex.coe_algebraMap]
    have hpi_i : ∀ᵐ y : Fin d → ℝ ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)),
        TauCeti.twoPiHermiteHilbertBasis ℂ (q i) (y i) =
          (TauCeti.twoPiHermiteFunction (q i) (y i) : ℂ) :=
      (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (i := i)).eventually h1
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin d)).quasiMeasurePreserving.ae_eq_comp hpi_i
  filter_upwards [hcomp, hpi, ae_all_iff.mpr hcoord, coeFn_twoPiHermitePiLp q] with
    x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx1 hx2
  rw [hx1, hx2, hx4, twoPiHermitePi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ hx3 i

/-- Orthonormality of `twoPiHermitePiLp` in `L²(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem orthonormal_twoPiHermitePiLp (d : ℕ) :
    Orthonormal ℂ (twoPiHermitePiLp (d := d)) := by
  simpa only [coe_twoPiHermitePiHilbertBasis] using (twoPiHermitePiHilbertBasis d).orthonormal

/-- Inner product of two `twoPiHermitePiLp` basis elements. -/
theorem inner_twoPiHermitePiLp {d : ℕ} (q₁ q₂ : Fin d → ℕ) :
    ⟪twoPiHermitePiLp q₁, twoPiHermitePiLp q₂⟫_ℂ = if q₁ = q₂ then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp (orthonormal_twoPiHermitePiLp d) q₁ q₂
  by_cases h : q₁ = q₂ <;> simpa [h] using ho

end MultiHermiteBasis

section MultiBargmann

/-- Multivariate true polyanalytic Bargmann transform
`B_{(q)} : L²(EuclideanSpace ℝ (Fin d), ℂ) ≃ₗᵢ[ℂ] MultiTruePolyanalyticFockSpace q`, mapping
`twoPiHermitePiLp n` to `(-1 : ℂ) ^ (∑ i, q i) • Complex.multiHermiteTruePolyanalytic q n`. -/
def multiTruePolyanalyticBargmann {d : ℕ} (q : Fin d → ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Complex.MultiTruePolyanalyticFockSpace q where
  toFun f := (-1 : ℂ) ^ (∑ i : Fin d, q i) •
    ((Complex.multiHermiteBasis q).repr.symm ((twoPiHermitePiHilbertBasis d).repr f))
  invFun u := (twoPiHermitePiHilbertBasis d).repr.symm
    ((Complex.multiHermiteBasis q).repr ((-1 : ℂ) ^ (∑ i : Fin d, q i) • u))
  left_inv f := by
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, smul_smul, ← pow_add]
    rw [show (∑ i, q i) + ∑ i, q i = 2 * ∑ i, q i by omega, pow_mul]; simp
  right_inv u := by
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul]
    rw [smul_smul, ← pow_add, show (∑ i, q i) + ∑ i, q i = 2 * ∑ i, q i by omega, pow_mul]; simp
  map_add' f g := by simp [smul_add]
  map_smul' c f := by simp [smul_comm c ((-1 : ℂ) ^ (∑ i : Fin d, q i))]
  norm_map' f := by simp [norm_smul]

/-- Definitional unfolding of `Gabor.Euclidean.multiTruePolyanalyticBargmann`. -/
theorem multiTruePolyanalyticBargmann_def {d : ℕ} (q : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    multiTruePolyanalyticBargmann q f =
      (-1 : ℂ) ^ (∑ i : Fin d, q i) •
        (Complex.multiHermiteBasis q).repr.symm ((twoPiHermitePiHilbertBasis d).repr f) := by rfl

/-- Action of `Gabor.Euclidean.multiTruePolyanalyticBargmann` on the multivariate `2π`-Hermite
basis vector `twoPiHermitePiLp n`. -/
@[simp]
theorem multiTruePolyanalyticBargmann_twoPiHermitePiLp {d : ℕ} (q n : Fin d → ℕ) :
    multiTruePolyanalyticBargmann q (twoPiHermitePiLp n) =
      (-1 : ℂ) ^ (∑ i : Fin d, q i) • Complex.multiHermiteTruePolyanalytic q n := by
  rw [multiTruePolyanalyticBargmann_def, ← coe_twoPiHermitePiHilbertBasis d,
    HilbertBasis.repr_self, HilbertBasis.repr_symm_single, Complex.coe_multiHermiteBasis]

private lemma multiTruePolyanalyticBargmann_apply_basis {d : ℕ} (q n : Fin d → ℕ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    (multiTruePolyanalyticBargmann q (twoPiHermitePiLp n)).eval
        (fun i ↦ (Real.sqrt Real.pi : ℂ) * ((x i : ℂ) - Complex.I * (ω i : ℂ))) =
      Complex.exp (((Real.pi / 2 : ℝ) * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ) +
          Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        stft (twoPiHermitePiLp q) (twoPiHermitePiLp n) x ω := by
  rw [multiTruePolyanalyticBargmann_twoPiHermitePiLp,
    Complex.MultiTruePolyanalyticFockSpace.eval_smul,
    Complex.MultiTruePolyanalyticFockSpace.eval_multiHermiteTruePolyanalytic,
    Complex.multiHermitePoly_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hstft_prod :
      stft (twoPiHermitePiLp q) (twoPiHermitePiLp n) x ω =
      ∏ i : Fin d, Gabor.stft (TauCeti.twoPiHermiteFunctionLp ℂ (q i))
        (TauCeti.twoPiHermiteFunctionLp ℂ (n i)) (x i) (ω i) := by
    rw [twoPiHermitePiLp_def, twoPiHermitePiLp_def,
      stft_toLp_eq_stftFun (memLp_two_twoPiHermitePi q) (memLp_two_twoPiHermitePi n),
      stftFun_apply]
    let φ : Fin d → ℝ → ℂ := fun i u ↦
      (TauCeti.twoPiHermiteFunction (n i) u : ℂ) *
        star ((TauCeti.twoPiHermiteFunction (q i) (u - x i) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (ω i : ℂ))
    have hfactor : (fun t : EuclideanSpace ℝ (Fin d) ↦
        twoPiHermitePi n t * star (twoPiHermitePi q (t - x)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))) =
        fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, φ i (t i) := by
      ext t
      rw [twoPiHermitePi_apply, twoPiHermitePi_apply, PiLp.inner_apply]
      simp only [φ, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, star_prod,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2; ring
    have hmp : (∫ t : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, φ i (t i)) =
        ∫ y : Fin d → ℝ, ∏ i : Fin d, φ i (y i)
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
        (g := fun y : Fin d → ℝ ↦ ∏ i : Fin d, φ i (y i))
    rw [hfactor, hmp, integral_fintype_prod_eq_prod φ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    symm
    rw [Gabor.stft_eq_integral]
    have hsub :=
      (measurePreserving_sub_right (volume : Measure ℝ) (x i)).quasiMeasurePreserving.ae_eq_comp
        (TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) (q i))
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) (n i), hsub] with u hu1 hu2
    dsimp only [φ, Function.comp_apply] at hu2 ⊢
    rw [hu1, hu2, Complex.coe_algebraMap]
  have hexp_prod :
      Complex.exp (((Real.pi / 2 : ℝ) * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ) +
          Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) =
      ∏ i : Fin d, Complex.exp ((Real.pi / 2 : ℂ) * ((x i : ℂ) ^ 2 + (ω i : ℂ) ^ 2) +
          Real.pi * Complex.I * (x i : ℂ) * (ω i : ℂ)) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
      ← Finset.sum_add_distrib, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, ← Complex.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hstft_prod, hexp_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1d := Gabor.truePolyanalyticBargmann_apply (q i)
    (TauCeti.twoPiHermiteFunctionLp ℂ (n i)) (x i) (ω i)
  rw [Gabor.truePolyanalyticBargmann_twoPiHermiteFunctionLp,
    Complex.TruePolyanalyticFockSpace.eval_smul,
    Complex.TruePolyanalyticFockSpace.eval_complexHermiteTruePolyanalytic] at h1d
  exact h1d

/-- Multidimensional STFT evaluation formula for `Gabor.Euclidean.multiTruePolyanalyticBargmann`:
for every `q : Fin d → ℕ`, `f : L²(EuclideanSpace ℝ (Fin d), ℂ)`, and `x, ω`,
`(multiTruePolyanalyticBargmann q f).eval (fun i ↦ √π * (x i - i ω i))` equals
`exp ((π/2)(‖x‖² + ‖ω‖²) + π i ⟪x, ω⟫) * stft (twoPiHermitePiLp q) f x ω`. -/
theorem multiTruePolyanalyticBargmann_apply {d : ℕ} (q : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    (multiTruePolyanalyticBargmann q f).eval
        (fun i ↦ (Real.sqrt Real.pi : ℂ) * ((x i : ℂ) - Complex.I * (ω i : ℂ))) =
      Complex.exp (((Real.pi / 2 : ℝ) * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ) +
          Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        stft (twoPiHermitePiLp q) f x ω := by
  let z : Fin d → ℂ := fun i ↦ (Real.sqrt Real.pi : ℂ) * ((x i : ℂ) - Complex.I * (ω i : ℂ))
  obtain ⟨C, _, hC⟩ := Complex.MultiTruePolyanalyticFockSpace.norm_eval_le q
  let ev : Complex.MultiTruePolyanalyticFockSpace q →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ u.eval z
        map_add' := fun u v ↦ Complex.MultiTruePolyanalyticFockSpace.eval_add u v z
        map_smul' := fun c u ↦ Complex.MultiTruePolyanalyticFockSpace.eval_smul c u z }
      (C * ∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ ((q i : ℝ) / 2) * Real.exp (‖z i‖ ^ 2 / 2))
      (fun u ↦ hC u z)
  let L₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ :=
    ev.comp (multiTruePolyanalyticBargmann q).toContinuousLinearEquiv.toContinuousLinearMap
  let e : ℂ := Complex.exp (((Real.pi / 2 : ℝ) * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ) +
    Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))
  let L₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ e * stft (twoPiHermitePiLp q) g x ω
        map_add' := fun g₁ g₂ ↦ by rw [stft_add_right, mul_add]
        map_smul' := fun c g ↦ by
          rw [stft_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
      (‖e‖ * ‖twoPiHermitePiLp q‖)
      (fun g ↦ by
        have hstft : ‖stft (twoPiHermitePiLp q) g x ω‖ ≤ ‖twoPiHermitePiLp q‖ * ‖g‖ :=
          norm_stft_le (twoPiHermitePiLp q) g x ω
        calc ‖e * stft (twoPiHermitePiLp q) g x ω‖
            = ‖e‖ * ‖stft (twoPiHermitePiLp q) g x ω‖ := norm_mul _ _
          _ ≤ ‖e‖ * (‖twoPiHermitePiLp q‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left hstft (norm_nonneg e)
          _ = ‖e‖ * ‖twoPiHermitePiLp q‖ * ‖g‖ := (mul_assoc _ _ _).symm)
  have hrep := (twoPiHermitePiHilbertBasis d).hasSum_repr f
  have h1 := L₁.hasSum hrep
  have h2 := L₂.hasSum hrep
  have hbasis : ∀ n : Fin d → ℕ, L₁ (twoPiHermitePiHilbertBasis d n) =
      L₂ (twoPiHermitePiHilbertBasis d n) := fun n ↦ by
    simp only [L₁, L₂, ev, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, coe_twoPiHermitePiHilbertBasis]
    exact multiTruePolyanalyticBargmann_apply_basis q n x ω
  exact show L₁ f = L₂ f from h1.unique (by simpa only [map_smul, hbasis] using h2)

end MultiBargmann

/-! ### 3. Polynomial-Gaussian Windows and Finite Hermite Expansion -/

section PolyGaussianWindow

/-- Polynomial-Gaussian window `x ↦ exp (-π ‖x‖²) * h(x)` on `EuclideanSpace ℝ (Fin d)`
for a multivariate complex polynomial `h : MvPolynomial (Fin d) ℂ`. -/
def polyGaussianWindow {d : ℕ} (h : MvPolynomial (Fin d) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) h

/-- Definitional unfolding of `Gabor.Euclidean.polyGaussianWindow`. -/
theorem polyGaussianWindow_def {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    polyGaussianWindow h = fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) h := by rfl

/-- Pointwise evaluation of `Gabor.Euclidean.polyGaussianWindow`. -/
@[simp, grind =]
theorem polyGaussianWindow_apply {d : ℕ} (h : MvPolynomial (Fin d) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyGaussianWindow h x =
      Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) h := by rfl

/-- Continuity of `Gabor.Euclidean.polyGaussianWindow h` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_polyGaussianWindow {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    Continuous (polyGaussianWindow h) := by
  rw [polyGaussianWindow_def]
  refine Continuous.mul (by fun_prop) ?_
  rw [MvPolynomial.as_sum h]
  simp only [map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  fun_prop

private lemma exists_poly_eq_sum_twoPiHermiteDilated :
    ∀ n : ℕ, ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∃ c : ℕ → ℝ,
        P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * TauCeti.twoPiHermiteDilated k
  | 0, P, hP => by
    have h0 : TauCeti.twoPiHermiteDilated 0 ≠ 0 :=
      Polynomial.degree_ne_bot.mp
        (by rw [TauCeti.degree_twoPiHermiteDilated]; exact WithBot.coe_ne_bot)
    have hnat0 : (TauCeti.twoPiHermiteDilated 0).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_twoPiHermiteDilated 0)
    have hlc : (TauCeti.twoPiHermiteDilated 0).coeff 0 ≠ 0 := by
      have h1 : (TauCeti.twoPiHermiteDilated 0).coeff 0 =
          (TauCeti.twoPiHermiteDilated 0).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hnat0]
      rw [h1]
      exact Polynomial.leadingCoeff_ne_zero.mpr h0
    have hconst_d : TauCeti.twoPiHermiteDilated 0 =
        Polynomial.C ((TauCeti.twoPiHermiteDilated 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hnat0
    refine ⟨fun _ ↦ P.coeff 0 / (TauCeti.twoPiHermiteDilated 0).coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton]
    nth_rw 2 [hconst_d]
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ hlc]
    exact Polynomial.eq_C_of_natDegree_le_zero hP
  | n + 1, P, hP => by
    let b : ℝ := (TauCeti.twoPiHermiteDilated (n + 1)).leadingCoeff
    have hdeg_b : (TauCeti.twoPiHermiteDilated (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) :=
      TauCeti.degree_twoPiHermiteDilated (n + 1)
    have hnat_b : (TauCeti.twoPiHermiteDilated (n + 1)).natDegree = n + 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg_b
    have hne_b : TauCeti.twoPiHermiteDilated (n + 1) ≠ 0 :=
      Polynomial.degree_ne_bot.mp (by rw [hdeg_b]; exact WithBot.coe_ne_bot)
    have hb_ne : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne_b
    have hcoeff_b : (TauCeti.twoPiHermiteDilated (n + 1)).coeff (n + 1) = b := by
      dsimp only [b]; rw [← Polynomial.coeff_natDegree, hnat_b]
    let a : ℝ := P.coeff (n + 1) / b
    let Q : Polynomial ℝ := P - Polynomial.C a * TauCeti.twoPiHermiteDilated (n + 1)
    have hQ : Q.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkn : k = n + 1
      · subst hkn; rw [hcoeff_b]; dsimp only [a]; rw [div_mul_cancel₀ _ hb_ne, sub_self]
      · have hgt : n + 1 < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hnat_b.symm ▸ hgt), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_poly_eq_sum_twoPiHermiteDilated n Q hQ
    refine ⟨fun k ↦ if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (if k = n + 1 then a else c k) * TauCeti.twoPiHermiteDilated k =
          ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * TauCeti.twoPiHermiteDilated k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [hsum_eq, ← hc]
    dsimp only [Q]; ring

private lemma exists_pow_mul_exp_eq_sum_twoPiHermiteFunction (n : ℕ) :
    ∃ α : ℕ → ℂ, ∀ x : ℝ,
      (x : ℂ) ^ n * Complex.exp (-(Real.pi * (x ^ 2 : ℝ))) =
        ∑ k ∈ Finset.range (n + 1), α k * (TauCeti.twoPiHermiteFunction k x : ℂ) := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_twoPiHermiteDilated n (Polynomial.X ^ n) (by simp)
  refine ⟨fun k ↦ ((c k * Real.sqrt (TauCeti.twoPiHermiteNormalization k) : ℝ) : ℂ), fun x ↦ ?_⟩
  have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hc
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at hev
  have hreal : x ^ n * Real.exp (-(Real.pi * x ^ 2)) =
      ∑ k ∈ Finset.range (n + 1),
        (c k * Real.sqrt (TauCeti.twoPiHermiteNormalization k)) *
          TauCeti.twoPiHermiteFunction k x := by
    rw [hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.twoPiHermiteFunction_eq_eval_mul_exp]
    field_simp [(Real.sqrt_pos.mpr (TauCeti.twoPiHermiteNormalization_pos k)).ne']
  dsimp only
  exact_mod_cast hreal

private lemma exists_polyGaussianWindow_eq_sum {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    ∃ coeff : (Fin d → ℕ) → ℂ, ∀ x : EuclideanSpace ℝ (Fin d),
      polyGaussianWindow h x =
        ∑ q ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
            (fun q ↦ ∑ i, q i ≤ h.totalDegree),
          coeff q * twoPiHermitePi q x := by
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
      (fun q ↦ ∑ i, q i ≤ h.totalDegree)
  choose α hα using exists_pow_mul_exp_eq_sum_twoPiHermiteFunction
  have hmon : ∀ m : Fin d →₀ ℕ, m ∈ h.support →
      ∃ coeff_m : (Fin d → ℕ) → ℂ, ∀ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
            ((h.coeff m) * ∏ i : Fin d, (x i : ℂ) ^ (m i)) =
          ∑ q ∈ S, coeff_m q * twoPiHermitePi q x := fun m hm ↦ by
    have hm_deg : ∑ i : Fin d, m i ≤ h.totalDegree := by
      have htot := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    let T_m : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ Finset.range (m i + 1)
    have hT_sub : T_m ⊆ S := fun q hq ↦ by
      simp only [T_m, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hq
      have hsum_le : ∑ i : Fin d, q i ≤ h.totalDegree :=
        (Finset.sum_le_sum fun i _ ↦ hq i).trans hm_deg
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun i ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum_le,
        hsum_le⟩
    let coeff_m : (Fin d → ℕ) → ℂ := fun q ↦
      if q ∈ T_m then h.coeff m * ∏ i : Fin d, α (m i) (q i) else 0
    refine ⟨coeff_m, fun x ↦ ?_⟩
    have hexp_prod : Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) =
        ∏ i : Fin d, Complex.exp (-(Real.pi * (x i ^ 2 : ℝ))) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_pow]
      rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    have hprod_eq : Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
          (h.coeff m * ∏ i : Fin d, (x i : ℂ) ^ (m i)) =
        h.coeff m * ∏ i : Fin d, ∑ k ∈ Finset.range (m i + 1),
          α (m i) k * (TauCeti.twoPiHermiteFunction k (x i) : ℂ) := by
      rw [hexp_prod, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm (Complex.exp _), hα (m i) (x i)]
    rw [hprod_eq, Finset.prod_univ_sum (fun i : Fin d ↦ Finset.range (m i + 1))
        (fun i k ↦ α (m i) k * (TauCeti.twoPiHermiteFunction k (x i) : ℂ)), Finset.mul_sum]
    rw [← Finset.sum_subset hT_sub]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      dsimp only [coeff_m]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h), Finset.prod_mul_distrib,
        twoPiHermitePi_apply]
      ring
    · intro q _ hq_not
      dsimp only [coeff_m]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_not), zero_mul]
  choose coeff_m hcoeff_m using fun m : {m // m ∈ h.support} ↦ hmon m.1 m.2
  refine ⟨fun q ↦ ∑ m : {m // m ∈ h.support}, coeff_m m q, fun x ↦ ?_⟩
  rw [polyGaussianWindow_apply]
  conv_lhs => rw [MvPolynomial.as_sum h]
  simp only [map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  have hsum_eq : Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
        ∑ m ∈ h.support, h.coeff m * (m.prod fun i e ↦ (x i : ℂ) ^ e) =
      ∑ m : {m // m ∈ h.support}, Complex.exp (-(Real.pi * (‖x‖ ^ 2 : ℝ))) *
        (h.coeff m.1 * ∏ i : Fin d, (x i : ℂ) ^ (m.1 i)) := by
    rw [Finset.mul_sum, ← Finset.sum_attach h.support, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hsum_eq]
  simp_rw [hcoeff_m, Finset.sum_mul]
  exact Finset.sum_comm

private lemma memLp_two_finset_sum {d : ℕ} (S : Finset (Fin d → ℕ))
    (f : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ q ∈ S, MemLp (f q) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x ↦ ∑ q ∈ S, f q x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert q T hq ih =>
    have hT : ∀ q' ∈ T, MemLp (f q') 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun q' hq' ↦ hf q' (Finset.mem_insert_of_mem hq')
    simp only [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q T)).add (ih hT)

/-- Square-integrability of `Gabor.Euclidean.polyGaussianWindow h` in
`L²(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem memLp_two_polyGaussianWindow {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    MemLp (polyGaussianWindow h) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨coeff, hcoeff⟩ := exists_polyGaussianWindow_eq_sum h
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
      (fun q ↦ ∑ i, q i ≤ h.totalDegree)
  have hmem_sum : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ q ∈ S, coeff q * twoPiHermitePi q x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    memLp_two_finset_sum S (fun q x ↦ coeff q * twoPiHermitePi q x)
      fun q _ ↦ (memLp_two_twoPiHermitePi q).const_mul (coeff q)
  exact hmem_sum.ae_eq (.of_forall fun x ↦ (hcoeff x).symm)

/-- `L²(EuclideanSpace ℝ (Fin d), ℂ)` class of the polynomial-Gaussian window
`polyGaussianWindow h`. -/
def polyGaussianWindowLp {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_polyGaussianWindow h).toLp (polyGaussianWindow h)

/-- Definitional unfolding of `Gabor.Euclidean.polyGaussianWindowLp`. -/
theorem polyGaussianWindowLp_def {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    polyGaussianWindowLp h =
      (memLp_two_polyGaussianWindow h).toLp (polyGaussianWindow h) := by rfl

/-- Almost-everywhere representative of `Gabor.Euclidean.polyGaussianWindowLp h`. -/
theorem coeFn_polyGaussianWindowLp {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    (⇑(polyGaussianWindowLp h) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      polyGaussianWindow h :=
  (memLp_two_polyGaussianWindow h).coeFn_toLp

/-- Nonvanishing criterion: `polyGaussianWindowLp h ≠ 0 ↔ h ≠ 0`. -/
theorem polyGaussianWindowLp_ne_zero_iff {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    polyGaussianWindowLp h ≠ 0 ↔ h ≠ 0 := by
  rw [not_iff_not]
  constructor
  · intro hzero
    have hae : polyGaussianWindow h =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
      filter_upwards [coeFn_polyGaussianWindowLp h, Lp.coeFn_zero ℂ 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2
      rw [← hx1, hzero, hx2]
    have hpt := Measure.eq_of_ae_eq hae (continuous_polyGaussianWindow h) continuous_zero
    have hreal : ∀ y : Fin d → ℝ, MvPolynomial.eval (fun i ↦ (y i : ℂ)) h = 0 := fun y ↦ by
      have hxy := congrFun hpt (WithLp.toLp 2 y)
      rw [polyGaussianWindow_apply, Pi.zero_apply, mul_eq_zero] at hxy
      rcases hxy with hexp | hev
      · exact absurd hexp (Complex.exp_ne_zero _)
      · simpa only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using
          hev
    have hset : ∀ x ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.range (Complex.ofReal : ℝ → ℂ)),
        MvPolynomial.eval x h = 0 := fun x hx ↦ by
      choose y hy using fun i : Fin d ↦ hx i (Set.mem_univ i)
      rw [show x = fun i ↦ (y i : ℂ) from funext fun i ↦ (hy i).symm]
      exact hreal y
    have hinf : (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    exact MvPolynomial.funext_set (fun _ ↦ Set.range (Complex.ofReal : ℝ → ℂ)) (fun _ ↦ hinf) hset
  · intro hh; subst hh; apply Lp.ext
    filter_upwards [coeFn_polyGaussianWindowLp (0 : MvPolynomial (Fin d) ℂ),
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx1 hx2
    rw [hx1, hx2, polyGaussianWindow_apply, map_zero, mul_zero, Pi.zero_apply]

/-- Finite `2π`-Hermite expansion of `polyGaussianWindowLp h` over multi-indices `q` with
`∑ i, q i ≤ h.totalDegree`. -/
theorem polyGaussianWindowLp_eq_sum {d : ℕ} (h : MvPolynomial (Fin d) ℂ) :
    polyGaussianWindowLp h =
      ∑ q ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
          (fun q ↦ ∑ i, q i ≤ h.totalDegree),
        ⟪twoPiHermitePiLp q, polyGaussianWindowLp h⟫_ℂ • twoPiHermitePiLp q := by
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
      (fun q ↦ ∑ i, q i ≤ h.totalDegree)
  obtain ⟨coeff, hcoeff⟩ := exists_polyGaussianWindow_eq_sum h
  have hsum_lp : polyGaussianWindowLp h = ∑ q ∈ S, coeff q • twoPiHermitePiLp q := by
    apply Lp.ext
    have hae_sum :
        (⇑(∑ q ∈ S, coeff q • twoPiHermitePiLp q) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun x ↦ ∑ q ∈ S, coeff q * twoPiHermitePi q x := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
      | @insert q₀ T hq₀ ih =>
        simp only [Finset.sum_insert hq₀]
        filter_upwards [Lp.coeFn_add (coeff q₀ • twoPiHermitePiLp q₀)
            (∑ q ∈ T, coeff q • twoPiHermitePiLp q),
          Lp.coeFn_smul (coeff q₀) (twoPiHermitePiLp q₀),
          coeFn_twoPiHermitePiLp q₀, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    filter_upwards [coeFn_polyGaussianWindowLp h, hae_sum] with x hx1 hx2
    rw [hx1, hx2, hcoeff x]
  rw [hsum_lp]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hinner : ⟪twoPiHermitePiLp q, ∑ q' ∈ S, coeff q' • twoPiHermitePiLp q'⟫_ℂ = coeff q := by
    rw [inner_sum]; simp_rw [inner_smul_right, inner_twoPiHermitePiLp]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hq hnot
  rw [hinner]

/-- Exact finite true-polyanalytic Bargmann expansion of the multidimensional STFT with a
polynomial-Gaussian window `polyGaussianWindowLp h`. -/
theorem exp_mul_stft_polyGaussianWindowLp {d : ℕ} (h : MvPolynomial (Fin d) ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (((Real.pi / 2 : ℝ) * (‖x‖ ^ 2 + ‖ω‖ ^ 2) : ℝ) +
          Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) *
        stft (polyGaussianWindowLp h) f x ω =
      ∑ q ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
          (fun q ↦ ∑ i, q i ≤ h.totalDegree),
        star ⟪twoPiHermitePiLp q, polyGaussianWindowLp h⟫_ℂ *
          (multiTruePolyanalyticBargmann q f).eval
            (fun i ↦ (Real.sqrt Real.pi : ℂ) * ((x i : ℂ) - Complex.I * (ω i : ℂ))) := by
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (h.totalDegree + 1)).filter
      (fun q ↦ ∑ i, q i ≤ h.totalDegree)
  have hstft_sum :
      stft (∑ q ∈ S, ⟪twoPiHermitePiLp q, polyGaussianWindowLp h⟫_ℂ • twoPiHermitePiLp q) f x ω =
      ∑ q ∈ S, star ⟪twoPiHermitePiLp q, polyGaussianWindowLp h⟫_ℂ *
        stft (twoPiHermitePiLp q) f x ω := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q₀ T hq₀ ih =>
      rw [Finset.sum_insert hq₀, stft_add_left, stft_smul_left, Finset.sum_insert hq₀, ih]
  conv_lhs => rw [polyGaussianWindowLp_eq_sum h, hstft_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_left_comm, multiTruePolyanalyticBargmann_apply]

end PolyGaussianWindow

end PaperLib.Gabor.Euclidean
