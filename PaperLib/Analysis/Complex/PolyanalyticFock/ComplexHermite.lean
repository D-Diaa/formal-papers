module

public import PaperLib.Analysis.FockSpace.ProductFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Complex Hermite Polynomials and Gaussian Orthonormality

This module develops the univariate and multivariate complex Hermite polynomials on $\mathbb{C}$
and $\mathbb{C}^d$ (`Fin d → ℂ`) normalized for the standard planar and product Gaussian
probability measures `Complex.gaussianPlanarMeasure 1` and `Complex.gaussianPiMeasure 1 d`:

1. **Univariate complex Hermite polynomials (`PaperLib.Complex.fockHermitePoly`)**:
   explicit formula, evaluation at the origin, complex conjugation symmetry
   `star (fockHermitePoly m n z) = fockHermitePoly n m z`, unitary phase equivariance under
   rotations `u * z` with `‖u‖ = 1`, bridges to `Complex.fockMonomial 1`, and square-integrability
   against `gaussianPlanarMeasure 1`.
2. **`L²` orthonormality**
   (`PaperLib.Complex.integral_conj_fockHermitePoly_mul_gaussianPlanarMeasure`):
   exact inner-product orthogonality and unit norm of `fockHermitePoly m n` in
   `L²(ℂ, gaussianPlanarMeasure 1)` proved via planar Gaussian monomial moments and alternating
   binomial summation.
3. **Rodrigues identity and Cauchy estimate (`PaperLib.Complex.norm_fockHermitePoly_ofReal_le`)**:
   representation of `fockHermitePoly m q z` as the `q`-th complex derivative of
   `w ↦ exp (-w * star z) * w ^ m` and the resulting Cauchy circle estimate on real arguments
   `0 < x ≤ √m`.
4. **Row-sum growth bound (`PaperLib.Complex.tsum_norm_sq_fockHermitePoly_le`)**:
   summability and uniform Gaussian-polynomial upper bound for
   `∑' m, ‖fockHermitePoly m q z‖ ^ 2`.
5. **Multivariate complex Hermite polynomials (`PaperLib.Complex.multiHermitePoly`)**:
   tensor products `∏ i, fockHermitePoly (n i) (q i) (z i)` on `Fin d → ℂ`, conjugation and
   torus rotation symmetries, `L²` orthonormality under `gaussianPiMeasure 1 d`, and evaluation on
   a single real coordinate axis `(x : ℝ) • Pi.single 0 (1 : ℂ)`.

## Main definitions

- `PaperLib.Complex.fockHermitePoly`: univariate complex Hermite polynomial normalized in
  $L^2(\mathbb{C}, \mu_1)$.
- `PaperLib.Complex.multiHermitePoly`: multivariate tensor-product complex Hermite polynomial on
  `Fin d → ℂ`.

## Main results

- `PaperLib.Complex.integral_conj_fockHermitePoly_mul_gaussianPlanarMeasure`
- `PaperLib.Complex.iteratedDeriv_exp_neg_mul_pow`,
  `PaperLib.Complex.iteratedDeriv_exp_neg_mul_star_pow`,
  `PaperLib.Complex.norm_fockHermitePoly_ofReal_le`
- `PaperLib.Complex.summable_norm_sq_fockHermitePoly`,
  `PaperLib.Complex.tsum_norm_sq_fockHermitePoly_le`
- `PaperLib.Complex.integral_conj_multiHermitePoly_mul_gaussianPiMeasure`,
  `PaperLib.Complex.multiHermitePoly_piSingle`,
  `PaperLib.Complex.multiHermitePoly_zero_right_eq_multiFockMonomial`

## References

- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
- G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 1939.
  DOI: 10.1090/coll/023.
- M. E. H. Ismail, *Analytic properties of complex Hermite polynomials*, Trans. Amer. Math. Soc.
  (2015). DOI: 10.1090/tran/6358.
- A. Ghanmi, *A class of generalized complex Hermite polynomials*, J. Math. Anal. Appl. (2007).
  DOI: 10.1016/j.jmaa.2007.10.001.
- M. E. H. Ismail and P. Simeonov, *Complex Hermite polynomials: Their combinatorics and integral
  operators*, Proc. Amer. Math. Soc. 143 (2014), no. 4, 1397–1410.
  DOI: 10.1090/s0002-9939-2014-12362-8.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set Finset
open scoped Real Nat ComplexConjugate

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Univariate Complex Hermite Polynomials -/

/-- Univariate complex Hermite polynomial (Itô / analytic-anti-analytic Hermite function)
$\phi_{m, n}(z) = (m! n!)^{-1/2} \sum_{r=0}^{\min(m, n)} (-1)^r r! \binom{m}{r} \binom{n}{r}
z^{m-r} \overline{z}^{n-r}$ normalized in $L^2(\mathbb{C}, \mu_1)$. -/
def fockHermitePoly (m n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
    ∑ r ∈ Finset.range (min m n + 1),
      (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
        z ^ (m - r) * (star z) ^ (n - r)

/-- Definitional expansion of `PaperLib.Complex.fockHermitePoly`. -/
theorem fockHermitePoly_def (m n : ℕ) :
    fockHermitePoly m n = fun z : ℂ ↦
      (Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
        ∑ r ∈ Finset.range (min m n + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
            z ^ (m - r) * (star z) ^ (n - r) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.fockHermitePoly`. -/
@[simp, grind =] theorem fockHermitePoly_apply (m n : ℕ) (z : ℂ) :
    fockHermitePoly m n z =
      (Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
        ∑ r ∈ Finset.range (min m n + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
            z ^ (m - r) * (star z) ^ (n - r) := by rfl

/-- Every univariate complex Hermite polynomial `fockHermitePoly m n` is continuous on `ℂ`. -/
@[fun_prop] theorem continuous_fockHermitePoly (m n : ℕ) :
    Continuous (fockHermitePoly m n) := by
  rw [fockHermitePoly_def]
  fun_prop

/-- Evaluation at the origin: `fockHermitePoly m n 0 = (-1) ^ n` if `m = n`, and `0`
otherwise. -/
theorem fockHermitePoly_zero (m n : ℕ) :
    fockHermitePoly m n 0 = if m = n then (-1 : ℂ) ^ n else 0 := by
  rw [fockHermitePoly_apply]
  by_cases hmn : m = n
  · subst hmn
    simp only [min_self, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsq : Real.sqrt ((m ! : ℝ) * (m ! : ℝ)) = (m ! : ℝ) :=
        Real.sqrt_mul_self (Nat.cast_nonneg _)
      simp only [Nat.sub_self, pow_zero, star_zero, mul_one, Nat.choose_self, Nat.cast_one,
        hsq, Complex.ofReal_natCast]
      field_simp [hm_ne]
    · intro r hr hrm
      rw [Finset.mem_range] at hr
      have hsub : m - r ≠ 0 := by omega
      simp [zero_pow hsub]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  · rw [ite_eq_right hmn]
    have hsum0 : ∑ r ∈ Finset.range (min m n + 1),
        (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
          (0 : ℂ) ^ (m - r) * (star (0 : ℂ)) ^ (n - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      by_cases hm : m - r = 0
      · have hn : n - r ≠ 0 := by omega
        simp [zero_pow hn]
      · simp [zero_pow hm]
    rw [hsum0, mul_zero]

/-- Conjugation symmetry: `star (fockHermitePoly m n z) = fockHermitePoly n m z`. -/
theorem fockHermitePoly_conj (m n : ℕ) (z : ℂ) :
    star (fockHermitePoly m n z) = fockHermitePoly n m z := by
  simp only [fockHermitePoly_apply, map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal,
    map_sum, map_pow, map_neg, map_one, Complex.conj_natCast, RCLike.conj_conj]
  rw [mul_comm (m ! : ℝ) (n ! : ℝ), min_comm m n]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma fockHermitePoly_rot_of_mul_star {u : ℂ} (hu : u * star u = 1) (m n : ℕ)
    (z : ℂ) :
    fockHermitePoly m n (u * z) =
      u ^ m * (star u) ^ n * fockHermitePoly m n z := by
  simp only [fockHermitePoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hr
  have hpow : u ^ m * (star u) ^ n = u ^ (m - r) * (star u) ^ (n - r) := by
    calc u ^ m * (star u) ^ n
        = u ^ (m - r + r) * (star u) ^ (n - r + r) := by
            rw [Nat.sub_add_cancel hr.1, Nat.sub_add_cancel hr.2]
      _ = u ^ (m - r) * (star u) ^ (n - r) * (u * star u) ^ r := by
            rw [pow_add, pow_add, mul_pow]; ring
      _ = u ^ (m - r) * (star u) ^ (n - r) := by rw [hu, one_pow, mul_one]
  rw [star_mul, mul_pow, mul_pow]
  calc (Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
          ((-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
            (u ^ (m - r) * z ^ (m - r)) * ((star z) ^ (n - r) * (star u) ^ (n - r)))
      = (u ^ (m - r) * (star u) ^ (n - r)) *
          ((Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
            ((-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
              z ^ (m - r) * (star z) ^ (n - r))) := by ring
    _ = u ^ m * (star u) ^ n *
          ((Real.sqrt ((m ! : ℝ) * (n ! : ℝ)) : ℂ)⁻¹ *
            ((-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
              z ^ (m - r) * (star z) ^ (n - r))) := by rw [hpow]

/-- Unitary phase equivariance: for `‖u‖ = 1`,
`fockHermitePoly m n (u * z) = u ^ m * (star u) ^ n * fockHermitePoly m n z`. -/
theorem fockHermitePoly_rot {u : ℂ} (hu : ‖u‖ = 1) (m n : ℕ) (z : ℂ) :
    fockHermitePoly m n (u * z) =
      u ^ m * (star u) ^ n * fockHermitePoly m n z := by
  refine fockHermitePoly_rot_of_mul_star ?_ m n z
  change u * conj u = 1
  rw [Complex.mul_conj', hu]
  norm_num

/-- Pure holomorphic case `n = 0`:
`fockHermitePoly m 0 z = (Real.sqrt (m ! : ℝ) : ℂ)⁻¹ * z ^ m`. -/
theorem fockHermitePoly_zero_right (m : ℕ) (z : ℂ) :
    fockHermitePoly m 0 z = (Real.sqrt (m ! : ℝ) : ℂ)⁻¹ * z ^ m := by
  simp [fockHermitePoly_apply]

/-- Pure anti-holomorphic case `m = 0`:
`fockHermitePoly 0 n z = (Real.sqrt (n ! : ℝ) : ℂ)⁻¹ * (star z) ^ n`. -/
theorem fockHermitePoly_zero_left (n : ℕ) (z : ℂ) :
    fockHermitePoly 0 n z = (Real.sqrt (n ! : ℝ) : ℂ)⁻¹ * (star z) ^ n := by
  simp [fockHermitePoly_apply]

/-- Normalization at degree `(0, 0)`: `fockHermitePoly 0 0 z = 1`. -/
theorem fockHermitePoly_zero_zero (z : ℂ) : fockHermitePoly 0 0 z = 1 := by
  simp

/-- Explicit degree-`(1, 1)` polynomial: `fockHermitePoly 1 1 z = z * star z - 1`. -/
theorem fockHermitePoly_one_one (z : ℂ) : fockHermitePoly 1 1 z = z * star z - 1 := by
  rw [fockHermitePoly_apply, min_self, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.factorial_zero, Nat.factorial_one]; ring

/-- Identification of `fockHermitePoly m 0` with the standard Bargmann–Fock monomial
`fockMonomial 1 m`. -/
theorem fockHermitePoly_zero_right_eq_fockMonomial (m : ℕ) (z : ℂ) :
    fockHermitePoly m 0 z = @fockMonomial 1 ⟨zero_lt_one⟩ m z := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [fockHermitePoly_zero_right, fockMonomial_apply, one_pow, one_div,
    Real.sqrt_inv, Complex.ofReal_inv]

/-- Every univariate complex Hermite polynomial belongs to `L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem memLp_fockHermitePoly_gaussianPlanarMeasure (m n : ℕ) :
    MemLp (fockHermitePoly m n) 2 (gaussianPlanarMeasure 1) := by
  rw [fockHermitePoly_def]
  refine MemLp.const_mul ?_ _
  have hsum_mem : ∀ s : Finset ℕ, MemLp (fun z : ℂ ↦ ∑ r ∈ s,
      (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
        z ^ (m - r) * (star z) ^ (n - r)) 2 (gaussianPlanarMeasure 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | @insert r s hr ih =>
      have hterm : MemLp (fun z : ℂ ↦ z ^ (m - r) * (star z) ^ (n - r)) 2
          (gaussianPlanarMeasure 1) := by
        rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
        have hnorm : (fun z : ℂ ↦ ‖z ^ (m - r) * (star z) ^ (n - r)‖ ^ 2) =
            fun z : ℂ ↦ ‖z‖ ^ (2 * ((m - r) + (n - r))) := by
          ext z
          simp only [norm_mul, norm_pow, norm_star, ← pow_add, ← pow_mul, mul_comm _ 2]
        rw [hnorm]
        exact integrable_norm_pow_gaussianPlanarMeasure zero_lt_one _
      have hconst : MemLp (fun z : ℂ ↦
          (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
            z ^ (m - r) * (star z) ^ (n - r)) 2 (gaussianPlanarMeasure 1) := by
        have hc : (fun z : ℂ ↦ (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ) *
            z ^ (m - r) * (star z) ^ (n - r)) =
            ((-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (n.choose r : ℂ)) •
              fun z : ℂ ↦ z ^ (m - r) * (star z) ^ (n - r) := by
          ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hc]
        exact hterm.const_smul _
      have hadd := hconst.add ih
      convert hadd using 1
      ext z
      simp only [Finset.sum_insert hr, Pi.add_apply]
  exact hsum_mem _

/-! ### 2. Planar Gaussian Orthonormality -/

private lemma sum_neg_one_pow_choose_mul_choose (a d b : ℕ) :
    ∑ r ∈ Finset.range (a + 1),
      (-1 : ℤ) ^ r * ((a + d).choose r : ℤ) * ((a + b + d - r).choose (b + d) : ℤ) =
      if a ≤ b then (b.choose a : ℤ) else 0 := by
  have hpoly :
      ((Polynomial.X + 1 : Polynomial ℤ) ^ b * (Polynomial.X : Polynomial ℤ) ^ (a + d)) =
        ∑ r ∈ Finset.range (a + d + 1),
          Polynomial.C ((-1 : ℤ) ^ r * ((a + d).choose r : ℤ)) *
            (Polynomial.X + 1) ^ (a + b + d - r) := by
    have hx : ((Polynomial.X : Polynomial ℤ) ^ (a + d)) =
        ∑ r ∈ Finset.range (a + d + 1),
          (Polynomial.X + 1 : Polynomial ℤ) ^ (a + d - r) * (-1 : Polynomial ℤ) ^ r *
            ((a + d).choose r : Polynomial ℤ) := by
      conv_lhs => rw [show (Polynomial.X : Polynomial ℤ) = (-1) + (Polynomial.X + 1) by ring]
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have hexp : b + (a + d - r) = a + b + d - r := by omega
    calc (Polynomial.X + 1 : Polynomial ℤ) ^ b *
            ((Polynomial.X + 1) ^ (a + d - r) * (-1) ^ r * ↑((a + d).choose r))
        = Polynomial.C ((-1 : ℤ) ^ r * ((a + d).choose r : ℤ)) *
            ((Polynomial.X + 1) ^ b * (Polynomial.X + 1) ^ (a + d - r)) := by
          simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
          ring
      _ = Polynomial.C ((-1 : ℤ) ^ r * ((a + d).choose r : ℤ)) *
            (Polynomial.X + 1) ^ (a + b + d - r) := by rw [← pow_add, hexp]
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (b + d)) hpoly
  rw [Polynomial.coeff_mul_X_pow', Polynomial.finsetSum_coeff] at hcoeff
  have hlhs : (if a + d ≤ b + d then ((Polynomial.X + 1 : Polynomial ℤ) ^ b).coeff (b + d - (a + d))
      else 0) = if a ≤ b then (b.choose a : ℤ) else 0 := by
    by_cases hab : a ≤ b
    · rw [ite_eq_left (by omega : a + d ≤ b + d), ite_eq_left hab,
        show b + d - (a + d) = b - a by omega, Polynomial.coeff_X_add_one_pow,
        Nat.choose_symm hab]
    · rw [ite_eq_right (by omega : ¬ a + d ≤ b + d), ite_eq_right hab]
  have hterm : ∀ r : ℕ,
      (Polynomial.C ((-1 : ℤ) ^ r * ((a + d).choose r : ℤ)) *
        (Polynomial.X + 1 : Polynomial ℤ) ^ (a + b + d - r)).coeff (b + d) =
      (-1 : ℤ) ^ r * ((a + d).choose r : ℤ) * ((a + b + d - r).choose (b + d) : ℤ) := fun r ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]
  simp_rw [hterm] at hcoeff
  have hsub : Finset.range (a + 1) ⊆ Finset.range (a + d + 1) :=
    Finset.range_mono (by omega)
  have hsum_eq : ∑ r ∈ Finset.range (a + d + 1),
        (-1 : ℤ) ^ r * ((a + d).choose r : ℤ) * ((a + b + d - r).choose (b + d) : ℤ) =
      ∑ r ∈ Finset.range (a + 1),
        (-1 : ℤ) ^ r * ((a + d).choose r : ℤ) * ((a + b + d - r).choose (b + d) : ℤ) := by
    symm
    refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
    rw [Finset.mem_range] at hr hnot
    have hlt : a + b + d - r < b + d := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [← hsum_eq, ← hcoeff, hlhs]

private lemma factorial_mul_choose_mul_factorial_add {a r K : ℕ} (hr : r ≤ a) :
    r ! * a.choose r * (a - r + K)! = a ! * K ! * (a - r + K).choose K := by
  have h1 : a.choose r * r ! * (a - r)! = a ! := by
    rw [mul_assoc, mul_comm (r !), ← mul_assoc]
    calc a.choose r * (a - r)! * r ! = a.choose r * r ! * (a - r)! := by ring
      _ = a ! := Nat.choose_mul_factorial_mul_factorial hr
  have h2 : (a - r + K).choose K * K ! * (a - r)! = (a - r + K)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show K ≤ a - r + K by omega)
    rwa [show a - r + K - K = a - r by omega] at this
  have hpos : 0 < (a - r)! := Nat.factorial_pos _
  refine Nat.mul_right_cancel hpos ?_
  calc (r ! * a.choose r * (a - r + K)!) * (a - r)!
      = (a.choose r * r ! * (a - r)!) * (a - r + K)! := by ring
    _ = a ! * (a - r + K)! := by rw [h1]
    _ = a ! * ((a - r + K).choose K * K ! * (a - r)!) := by rw [h2]
    _ = (a ! * K ! * (a - r + K).choose K) * (a - r)! := by ring

private lemma choose_mul_choose_sub {n₁ n₂ s : ℕ} (hs : s ≤ n₂) (hn : n₁ ≤ n₂ - s) :
    n₂.choose s * (n₂ - s).choose n₁ = n₂.choose n₁ * (n₂ - n₁).choose s := by
  have h1 : n₂.choose s * s ! * (n₂ - s)! = (n₂ !) := Nat.choose_mul_factorial_mul_factorial hs
  have h2 : (n₂ - s).choose n₁ * (n₁ !) * (n₂ - s - n₁)! = (n₂ - s)! :=
    Nat.choose_mul_factorial_mul_factorial hn
  have h3 : n₂.choose n₁ * (n₁ !) * (n₂ - n₁)! = (n₂ !) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : (n₂ - n₁).choose s * s ! * (n₂ - n₁ - s)! = (n₂ - n₁)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hpos : 0 < s ! * (n₁ !) * (n₂ - s - n₁)! := by positivity
  refine Nat.mul_right_cancel hpos ?_
  have hsub : n₂ - s - n₁ = n₂ - n₁ - s := by omega
  calc (n₂.choose s * (n₂ - s).choose n₁) * (s ! * (n₁ !) * (n₂ - s - n₁)!)
      = n₂.choose s * s ! * ((n₂ - s).choose n₁ * (n₁ !) * (n₂ - s - n₁)!) := by ring
    _ = n₂.choose s * s ! * (n₂ - s)! := by rw [h2]
    _ = (n₂ !) := h1
    _ = n₂.choose n₁ * (n₁ !) * (n₂ - n₁)! := h3.symm
    _ = n₂.choose n₁ * (n₁ !) * ((n₂ - n₁).choose s * s ! * (n₂ - n₁ - s)!) := by rw [h4]
    _ = (n₂.choose n₁ * (n₂ - n₁).choose s) * (s ! * (n₁ !) * (n₂ - s - n₁)!) := by
        rw [hsub]; ring

private lemma sum_complexHermite_inner_core {n₁ n₂ d : ℕ} :
    ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
      (-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
        ((n₁ + d).choose r : ℂ) * (n₁.choose r : ℂ) *
        ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
        ((n₁ + n₂ + d - r - s)! : ℂ) =
      if n₁ = n₂ then (((n₁ + d)! : ℂ) * (n₁ ! : ℂ)) else 0 := by
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range (n₂ + 1),
      (∑ r ∈ Finset.range (n₁ + 1),
        (-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
          ((n₁ + d).choose r : ℂ) * (n₁.choose r : ℂ) *
          ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
          ((n₁ + n₂ + d - r - s)! : ℂ)) =
      (-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
        ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ) *
          if n₁ ≤ n₂ - s then ((n₂ - s).choose n₁ : ℂ) else 0) := fun s hs ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hs
    have hfactor : ∀ r ∈ Finset.range (n₁ + 1),
        (-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
          ((n₁ + d).choose r : ℂ) * (n₁.choose r : ℂ) *
          ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
          ((n₁ + n₂ + d - r - s)! : ℂ) =
        ((-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
            ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ))) *
          ((-1 : ℂ) ^ r * ((n₁ + d).choose r : ℂ) *
            ((n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) : ℂ)) := fun r hr ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      have hnat := factorial_mul_choose_mul_factorial_add (a := n₁) (r := r) (K := n₂ - s + d) hr
      have hsub1 : n₁ - r + (n₂ - s + d) = n₁ + n₂ + d - r - s := by omega
      have hsub2 : n₁ - r + (n₂ - s + d) = n₁ + (n₂ - s) + d - r := by omega
      have hnat' : r ! * n₁.choose r * (n₁ + n₂ + d - r - s)! =
          n₁ ! * (n₂ - s + d)! * (n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) := by
        rw [← hsub1, ← hsub2]
        exact hnat
      have hC : (r ! : ℂ) * (n₁.choose r : ℂ) * ((n₁ + n₂ + d - r - s)! : ℂ) =
          (n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ) *
            ((n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) : ℂ) := by
        exact_mod_cast hnat'
      rw [pow_add]
      calc (-1 : ℂ) ^ r * (-1 : ℂ) ^ s * (r ! : ℂ) * (s ! : ℂ) * ((n₁ + d).choose r : ℂ) *
              (n₁.choose r : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
              ((n₁ + n₂ + d - r - s)! : ℂ)
          = (-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
              ((-1 : ℂ) ^ r * ((n₁ + d).choose r : ℂ) *
                ((r ! : ℂ) * (n₁.choose r : ℂ) * ((n₁ + n₂ + d - r - s)! : ℂ))) := by ring
        _ = (-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
              ((-1 : ℂ) ^ r * ((n₁ + d).choose r : ℂ) *
                ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ) *
                  ((n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) : ℂ))) := by rw [hC]
        _ = ((-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
                ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ))) *
              ((-1 : ℂ) ^ r * ((n₁ + d).choose r : ℂ) *
                ((n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) : ℂ)) := by ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hcomb : (∑ r ∈ Finset.range (n₁ + 1),
          (-1 : ℂ) ^ r * ((n₁ + d).choose r : ℂ) *
            ((n₁ + (n₂ - s) + d - r).choose (n₂ - s + d) : ℂ)) =
        if n₁ ≤ n₂ - s then ((n₂ - s).choose n₁ : ℂ) else 0 := by
      have hz := congrArg (Int.cast (R := ℂ))
        (sum_neg_one_pow_choose_mul_choose n₁ d (n₂ - s))
      push_cast at hz
      simpa only [apply_ite (Int.cast (R := ℂ)), Int.cast_natCast, Int.cast_zero] using hz
    rw [hcomb]
    ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hn : n₁ ≤ n₂
  · have hsub : Finset.range (n₂ - n₁ + 1) ⊆ Finset.range (n₂ + 1) := Finset.range_mono (by omega)
    have hcut :
        ∑ s ∈ Finset.range (n₂ + 1),
          (-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
            ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ) *
              if n₁ ≤ n₂ - s then ((n₂ - s).choose n₁ : ℂ) else 0) =
        ∑ s ∈ Finset.range (n₂ - n₁ + 1),
          ((n₂ + d)! : ℂ) * (n₁ ! : ℂ) * (n₂.choose n₁ : ℂ) *
            ((-1 : ℂ) ^ s * ((n₂ - n₁).choose s : ℂ)) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hs
        have hsn : n₁ ≤ n₂ - s := by omega
        have hs2 : s ≤ n₂ := by omega
        rw [ite_eq_left hsn]
        have hf1 : (n₂ + d).choose s * s ! * (n₂ - s + d)! = (n₂ + d)! := by
          have := Nat.choose_mul_factorial_mul_factorial (show s ≤ n₂ + d by omega)
          rwa [show n₂ + d - s = n₂ - s + d by omega] at this
        have hf1C : ((n₂ + d).choose s : ℂ) * (s ! : ℂ) * ((n₂ - s + d)! : ℂ) =
            ((n₂ + d)! : ℂ) := by exact_mod_cast hf1
        have hf2C : (n₂.choose s : ℂ) * ((n₂ - s).choose n₁ : ℂ) =
            (n₂.choose n₁ : ℂ) * ((n₂ - n₁).choose s : ℂ) := by
          exact_mod_cast choose_mul_choose_sub hs2 hsn
        calc (-1 : ℂ) ^ s * (s ! : ℂ) * ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
                ((n₁ ! : ℂ) * ((n₂ - s + d)! : ℂ) * ((n₂ - s).choose n₁ : ℂ))
            = (((n₂ + d).choose s : ℂ) * (s ! : ℂ) * ((n₂ - s + d)! : ℂ)) *
                ((n₂.choose s : ℂ) * ((n₂ - s).choose n₁ : ℂ)) *
                ((-1 : ℂ) ^ s * (n₁ ! : ℂ)) := by ring
          _ = ((n₂ + d)! : ℂ) * ((n₂.choose n₁ : ℂ) * ((n₂ - n₁).choose s : ℂ)) *
                ((-1 : ℂ) ^ s * (n₁ ! : ℂ)) := by rw [hf1C, hf2C]
          _ = ((n₂ + d)! : ℂ) * (n₁ ! : ℂ) * (n₂.choose n₁ : ℂ) *
                ((-1 : ℂ) ^ s * ((n₂ - n₁).choose s : ℂ)) := by ring
      · intro s hs hnot
        rw [Finset.mem_range] at hs hnot
        have hnot_le : ¬ n₁ ≤ n₂ - s := by omega
        simp [hnot_le]
    rw [hcut, ← Finset.mul_sum]
    have halt : ∑ s ∈ Finset.range (n₂ - n₁ + 1),
        (-1 : ℂ) ^ s * ((n₂ - n₁).choose s : ℂ) = if n₂ - n₁ = 0 then 1 else 0 := by
      have hp := (add_pow (-1 : ℂ) 1 (n₂ - n₁)).symm
      simp only [neg_add_cancel, one_pow, mul_one] at hp
      rw [hp]
      cases hdiff : n₂ - n₁ <;> simp
    rw [halt]
    by_cases heq : n₁ = n₂
    · subst heq; simp
    · have hne0 : n₂ - n₁ ≠ 0 := by omega
      simp [heq, hne0]
  · have hne : n₁ ≠ n₂ := by omega
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hnot : ¬ n₁ ≤ n₂ - s := by omega
    simp [hnot]

private lemma integral_conj_fockHermitePoly_mul_of_le {m₁ n₁ m₂ n₂ : ℕ} (hmn : n₁ ≤ m₁) :
    (∫ z : ℂ, star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z
      ∂gaussianPlanarMeasure 1) =
      if m₁ = m₂ ∧ n₁ = n₂ then 1 else 0 := by
  have hstar : ∀ z : ℂ, star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z =
      fockHermitePoly n₁ m₁ z * fockHermitePoly m₂ n₂ z := fun z ↦ by
    rw [fockHermitePoly_conj]
  simp_rw [hstar, fockHermitePoly_apply]
  have heq : (fun z : ℂ ↦
      ((Real.sqrt ((n₁ ! : ℝ) * (m₁ ! : ℝ)) : ℂ)⁻¹ *
        ∑ r ∈ Finset.range (min n₁ m₁ + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
            z ^ (n₁ - r) * (star z) ^ (m₁ - r)) *
      ((Real.sqrt ((m₂ ! : ℝ) * (n₂ ! : ℝ)) : ℂ)⁻¹ *
        ∑ s ∈ Finset.range (min m₂ n₂ + 1),
          (-1 : ℂ) ^ s * (s ! : ℂ) * (m₂.choose s : ℂ) * (n₂.choose s : ℂ) *
            z ^ (m₂ - s) * (star z) ^ (n₂ - s))) =
      fun z : ℂ ↦
        ((Real.sqrt ((n₁ ! : ℝ) * (m₁ ! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt ((m₂ ! : ℝ) * (n₂ ! : ℝ)) : ℂ)⁻¹) *
        ∑ r ∈ Finset.range (min n₁ m₁ + 1), ∑ s ∈ Finset.range (min m₂ n₂ + 1),
          ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
            (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
            (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
            (conj z ^ (m₁ - r + (n₂ - s)) * z ^ (n₁ - r + (m₂ - s))) := by
    ext z
    have hmul :
        (∑ r ∈ Finset.range (min n₁ m₁ + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
            z ^ (n₁ - r) * (star z) ^ (m₁ - r)) *
        (∑ s ∈ Finset.range (min m₂ n₂ + 1),
          (-1 : ℂ) ^ s * (s ! : ℂ) * (m₂.choose s : ℂ) * (n₂.choose s : ℂ) *
            z ^ (m₂ - s) * (star z) ^ (n₂ - s)) =
        ∑ r ∈ Finset.range (min n₁ m₁ + 1), ∑ s ∈ Finset.range (min m₂ n₂ + 1),
          ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
            (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
            (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
            (conj z ^ (m₁ - r + (n₂ - s)) * z ^ (n₁ - r + (m₂ - s))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change ((-1 : ℂ) ^ r * (r ! : ℂ) * (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
          z ^ (n₁ - r) * conj z ^ (m₁ - r)) *
        ((-1 : ℂ) ^ s * (s ! : ℂ) * (m₂.choose s : ℂ) * (n₂.choose s : ℂ) *
          z ^ (m₂ - s) * conj z ^ (n₂ - s)) = _
      rw [pow_add, pow_add, pow_add]
      ring
    calc ((Real.sqrt ((n₁ ! : ℝ) * (m₁ ! : ℝ)) : ℂ)⁻¹ *
            ∑ r ∈ Finset.range (min n₁ m₁ + 1),
              (-1 : ℂ) ^ r * (r ! : ℂ) * (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
                z ^ (n₁ - r) * (star z) ^ (m₁ - r)) *
          ((Real.sqrt ((m₂ ! : ℝ) * (n₂ ! : ℝ)) : ℂ)⁻¹ *
            ∑ s ∈ Finset.range (min m₂ n₂ + 1),
              (-1 : ℂ) ^ s * (s ! : ℂ) * (m₂.choose s : ℂ) * (n₂.choose s : ℂ) *
                z ^ (m₂ - s) * (star z) ^ (n₂ - s))
        = ((Real.sqrt ((n₁ ! : ℝ) * (m₁ ! : ℝ)) : ℂ)⁻¹ *
            (Real.sqrt ((m₂ ! : ℝ) * (n₂ ! : ℝ)) : ℂ)⁻¹) *
            ((∑ r ∈ Finset.range (min n₁ m₁ + 1),
                (-1 : ℂ) ^ r * (r ! : ℂ) * (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
                  z ^ (n₁ - r) * (star z) ^ (m₁ - r)) *
              (∑ s ∈ Finset.range (min m₂ n₂ + 1),
                (-1 : ℂ) ^ s * (s ! : ℂ) * (m₂.choose s : ℂ) * (n₂.choose s : ℂ) *
                  z ^ (m₂ - s) * (star z) ^ (n₂ - s))) := by ring
      _ = _ := by rw [hmul]
  rw [heq, integral_const_mul]
  have hint : ∀ r ∈ Finset.range (min n₁ m₁ + 1), ∀ s ∈ Finset.range (min m₂ n₂ + 1),
      Integrable (fun z : ℂ ↦
        ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
          (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
          (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
          (conj z ^ (m₁ - r + (n₂ - s)) * z ^ (n₁ - r + (m₂ - s))))
        (gaussianPlanarMeasure 1) := fun r _ s _ ↦ by
    refine Integrable.const_mul ?_ _
    refine (integrable_norm_pow_gaussianPlanarMeasure zero_lt_one
      ((m₁ - r + (n₂ - s)) + (n₁ - r + (m₂ - s)))).mono' (by fun_prop) ?_
    refine ae_of_all _ fun z ↦ ?_
    simp [norm_pow, pow_add]
  rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun s hs ↦ hint r hr s hs]
  have hsum_int :
      (∑ r ∈ Finset.range (min n₁ m₁ + 1),
        ∫ z : ℂ, ∑ s ∈ Finset.range (min m₂ n₂ + 1),
          ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
            (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
            (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
            (conj z ^ (m₁ - r + (n₂ - s)) * z ^ (n₁ - r + (m₂ - s)))
          ∂gaussianPlanarMeasure 1) =
      ∑ r ∈ Finset.range (min n₁ m₁ + 1), ∑ s ∈ Finset.range (min m₂ n₂ + 1),
        ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
          (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
          (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
          (if m₁ - r + (n₂ - s) = n₁ - r + (m₂ - s) then
            ((n₁ - r + (m₂ - s))! : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun s hs ↦ hint r hr s hs]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, integral_conj_pow_mul_pow_gaussianPlanarMeasure zero_lt_one]
    simp
  rw [hsum_int]
  by_cases hbal : m₁ + n₂ = n₁ + m₂
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hm₂ : m₂ = n₂ + d := by omega
    subst hm₂
    have hmin1 : min n₁ (d + n₁) = n₁ := min_eq_left (by omega)
    have hmin2 : min (n₂ + d) n₂ = n₂ := min_eq_right (by omega)
    rw [hmin1, hmin2]
    have hsimp : ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
          ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
            (n₁.choose r : ℂ) * ((d + n₁).choose r : ℂ) *
            ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ)) *
            (if d + n₁ - r + (n₂ - s) = n₁ - r + (n₂ + d - s) then
              ((n₁ - r + (n₂ + d - s))! : ℂ) else 0) =
        ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
          (-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
            ((n₁ + d).choose r : ℂ) * (n₁.choose r : ℂ) *
            ((n₂ + d).choose s : ℂ) * (n₂.choose s : ℂ) *
            ((n₁ + n₂ + d - r - s)! : ℂ) := by
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr hs
      have hcond : d + n₁ - r + (n₂ - s) = n₁ - r + (n₂ + d - s) := by omega
      have hexp : n₁ - r + (n₂ + d - s) = n₁ + n₂ + d - r - s := by omega
      rw [ite_eq_left hcond, hexp, add_comm d n₁]; ring
    rw [hsimp, sum_complexHermite_inner_core]
    by_cases hn : n₁ = n₂
    · subst hn
      simp only [↓reduceIte]
      have hsqrt : (Real.sqrt ((n₁ ! : ℝ) * ((d + n₁)! : ℝ)) : ℂ) *
          (Real.sqrt (((n₁ + d)! : ℝ) * (n₁ ! : ℝ)) : ℂ) =
          (((n₁ + d)! : ℂ) * (n₁ ! : ℂ)) := by
        rw [add_comm d n₁, mul_comm ((n₁ + d)! : ℝ), ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
        push_cast; ring
      have hne : (((n₁ + d)! : ℂ) * (n₁ ! : ℂ)) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < ((n₁ + d)! : ℝ) * (n₁ ! : ℝ) by positivity).ne'
      rw [← mul_inv, hsqrt, add_comm d n₁, inv_mul_cancel₀ hne]
      simp
    · have hneq : ¬ (d + n₁ = n₂ + d ∧ n₁ = n₂) := fun h ↦ hn h.2
      rw [ite_eq_right hn, ite_eq_right hneq, mul_zero]
  · have hneq : ¬ (m₁ = m₂ ∧ n₁ = n₂) := fun ⟨h1, h2⟩ ↦ hbal (by rw [h1, h2, add_comm])
    rw [ite_eq_right hneq]
    have hzero : ∑ r ∈ Finset.range (min n₁ m₁ + 1), ∑ s ∈ Finset.range (min m₂ n₂ + 1),
        ((-1 : ℂ) ^ (r + s) * (r ! : ℂ) * (s ! : ℂ) *
          (n₁.choose r : ℂ) * (m₁.choose r : ℂ) *
          (m₂.choose s : ℂ) * (n₂.choose s : ℂ)) *
          (if m₁ - r + (n₂ - s) = n₁ - r + (m₂ - s) then
            ((n₁ - r + (m₂ - s))! : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hr hs
      have hnot : m₁ - r + (n₂ - s) ≠ n₁ - r + (m₂ - s) := by omega
      rw [ite_eq_right hnot, mul_zero]
    rw [hzero, mul_zero]

/-- $L^2(\mathbb{C}, \mu_1)$-orthonormality of the univariate complex Hermite polynomials:
`∫ z, star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z ∂gaussianPlanarMeasure 1`
equals `1` when `m₁ = m₂ ∧ n₁ = n₂` and `0` otherwise. -/
theorem integral_conj_fockHermitePoly_mul_gaussianPlanarMeasure (m₁ n₁ m₂ n₂ : ℕ) :
    (∫ z : ℂ, star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z
      ∂gaussianPlanarMeasure 1) =
      if m₁ = m₂ ∧ n₁ = n₂ then 1 else 0 := by
  by_cases hmn : n₁ ≤ m₁
  · exact integral_conj_fockHermitePoly_mul_of_le hmn
  · have hm : m₁ ≤ n₁ := by omega
    have hbase := integral_conj_fockHermitePoly_mul_of_le (m₂ := n₂) (n₂ := m₂) hm
    have hconj :
        (∫ z : ℂ, star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z
          ∂gaussianPlanarMeasure 1) =
        star (∫ z : ℂ, star (fockHermitePoly n₁ m₁ z) * fockHermitePoly n₂ m₂ z
          ∂gaussianPlanarMeasure 1) := by
      change _ = conj (∫ z : ℂ, star (fockHermitePoly n₁ m₁ z) * fockHermitePoly n₂ m₂ z
        ∂gaussianPlanarMeasure 1)
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change star (fockHermitePoly m₁ n₁ z) * fockHermitePoly m₂ n₂ z =
        star (star (fockHermitePoly n₁ m₁ z) * fockHermitePoly n₂ m₂ z)
      rw [star_mul, star_star, fockHermitePoly_conj, fockHermitePoly_conj, mul_comm]
    rw [hconj, hbase]
    by_cases heq : m₁ = m₂ ∧ n₁ = n₂
    · simp [heq]
    · have heq' : ¬ (n₁ = n₂ ∧ m₁ = m₂) := fun ⟨h1, h2⟩ ↦ heq ⟨h2, h1⟩
      simp [heq, heq']

/-! ### 3. Rodrigues Differentiation Identity and Cauchy Estimate -/

private lemma iteratedDeriv_exp_mul (c : ℂ) (k : ℕ) (w : ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ Complex.exp (c * t)) w = c ^ k * Complex.exp (c * w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun t : ℂ ↦ Complex.exp (c * t)) = fun t ↦ c * Complex.exp (c * t) := by
      ext t
      have h : HasDerivAt (fun y : ℂ ↦ Complex.exp (c * y)) (Complex.exp (c * t) * c) t :=
        ((Complex.hasDerivAt_exp (c * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul c))
      rw [h.deriv, mul_comm]
    rw [iteratedDeriv_succ', hd]
    simp only [iteratedDeriv_const_mul_field, ih]
    ring

/-- Complex Rodrigues / Leibniz identity for `q`-fold differentiation of `t ↦ exp (-t * ζ) * t ^ m`
evaluated at `w : ℂ`. -/
theorem iteratedDeriv_exp_neg_mul_pow (m q : ℕ) (ζ w : ℂ) :
    iteratedDeriv q (fun t : ℂ ↦ Complex.exp (-t * ζ) * t ^ m) w =
      (-1 : ℂ) ^ q * Complex.exp (-w * ζ) *
        ∑ r ∈ Finset.range (min m q + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (q.choose r : ℂ) *
            w ^ (m - r) * ζ ^ (q - r) := by
  let e : ℂ → ℂ := fun t ↦ Complex.exp ((-ζ) * t)
  let p : ℂ → ℂ := fun t ↦ t ^ m
  have heq : (fun t : ℂ ↦ Complex.exp (-t * ζ) * t ^ m) = e * p := by
    ext t; simp [e, p, mul_comm t ζ]
  have hmul_deriv := iteratedDeriv_mul (n := q) (x := w) (f := e) (g := p)
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-ζ))).contDiff.contDiffAt)
    ((differentiable_pow m).contDiff.contDiffAt)
  rw [heq, hmul_deriv]
  have hterm : ∀ i ∈ Finset.range (q + 1),
      (q.choose i : ℂ) * iteratedDeriv i e w * iteratedDeriv (q - i) p w =
      Complex.exp (-w * ζ) *
        ((-1 : ℂ) ^ i * (q.choose i : ℂ) * (m.descFactorial (q - i) : ℂ) *
          w ^ (m - (q - i)) * ζ ^ i) := fun i _ ↦ by
    dsimp only [e, p]
    rw [iteratedDeriv_exp_mul, iteratedDeriv_pow, mul_comm (-ζ) w, neg_mul]
    rw [show (-ζ) ^ i = (-1 : ℂ) ^ i * ζ ^ i by rw [neg_eq_neg_one_mul, mul_pow]]
    ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have href : (∑ i ∈ Finset.range (q + 1),
        (-1 : ℂ) ^ i * (q.choose i : ℂ) * (m.descFactorial (q - i) : ℂ) *
          w ^ (m - (q - i)) * ζ ^ i) =
      ∑ r ∈ Finset.range (q + 1),
        (-1 : ℂ) ^ (q - r) * (q.choose (q - r) : ℂ) * (m.descFactorial r : ℂ) *
          w ^ (m - r) * ζ ^ (q - r) := by
    let g : ℕ → ℂ := fun r ↦
      (-1 : ℂ) ^ (q - r) * (q.choose (q - r) : ℂ) * (m.descFactorial r : ℂ) *
        w ^ (m - r) * ζ ^ (q - r)
    change _ = ∑ r ∈ Finset.range (q + 1), g r
    rw [← Finset.sum_range_reflect g (q + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    dsimp only [g]
    rw [show q + 1 - 1 - i = q - i by omega, show q - (q - i) = i by omega]
  have hcut :
      ∑ r ∈ Finset.range (q + 1),
        (-1 : ℂ) ^ (q - r) * (q.choose (q - r) : ℂ) * (m.descFactorial r : ℂ) *
          w ^ (m - r) * ζ ^ (q - r) =
      (-1 : ℂ) ^ q *
        ∑ r ∈ Finset.range (min m q + 1),
          (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (q.choose r : ℂ) *
            w ^ (m - r) * ζ ^ (q - r) := by
    rw [Finset.mul_sum]
    have hsub : Finset.range (min m q + 1) ⊆ Finset.range (q + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hr
      have hsign : (-1 : ℂ) ^ (q - r) = (-1 : ℂ) ^ q * (-1 : ℂ) ^ r := by
        have hqadd : q + r = (q - r) + 2 * r := by omega
        have hp : (-1 : ℂ) ^ (q - r) * (-1 : ℂ) ^ (2 * r) =
            (-1 : ℂ) ^ q * (-1 : ℂ) ^ r := by
          rw [← pow_add, ← hqadd, pow_add]
        have hsq : (-1 : ℂ) ^ (2 * r) = 1 := by
          rw [pow_mul, neg_one_sq, one_pow]
        rwa [hsq, mul_one] at hp
      rw [Nat.choose_symm hr.2, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hsign]
      ring
    · intro r hr hnot
      rw [Finset.mem_range] at hr hnot
      have hm_lt : m < r := by omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm_lt]
  rw [href, hcut]; ring

/-- Complex Rodrigues identity connecting `iteratedDeriv q (w ↦ exp (-w * star z) * w ^ m) z`
with `fockHermitePoly m q z`. -/
theorem iteratedDeriv_exp_neg_mul_star_pow (m q : ℕ) (z : ℂ) :
    iteratedDeriv q (fun w : ℂ ↦ Complex.exp (-w * star z) * w ^ m) z =
      (-1 : ℂ) ^ q * (Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) : ℂ) *
        Complex.exp (-z * star z) * fockHermitePoly m q z := by
  rw [iteratedDeriv_exp_neg_mul_pow m q (star z) z, fockHermitePoly_apply]
  have hpos : (0 : ℝ) < (m ! : ℝ) * (q ! : ℝ) := by positivity
  have hne : (Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  set S : ℂ := ∑ r ∈ Finset.range (min m q + 1),
    (-1 : ℂ) ^ r * (r ! : ℂ) * (m.choose r : ℂ) * (q.choose r : ℂ) *
      z ^ (m - r) * (star z) ^ (q - r)
  set K : ℂ := (Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) : ℂ)
  calc (-1 : ℂ) ^ q * Complex.exp (-z * star z) * S
      = (-1 : ℂ) ^ q * Complex.exp (-z * star z) * (K * (K⁻¹ * S)) := by
          rw [← mul_assoc K K⁻¹ S, mul_inv_cancel₀ hne, one_mul]
    _ = (-1 : ℂ) ^ q * K * Complex.exp (-z * star z) * (K⁻¹ * S) := by ring

/-- Cauchy circle estimate for real arguments `0 < x ≤ √m`: for `1 ≤ m` and `q ≤ L`,
`‖fockHermitePoly m q (x : ℂ)‖ ≤ Real.exp 3 * Real.sqrt (L !) * ((m : ℝ) / x) ^ L *
  (x ^ m / Real.sqrt (m !))`. -/
theorem norm_fockHermitePoly_ofReal_le {m q L : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hq : q ≤ L) (hx0 : 0 < x) (hxm : x ≤ Real.sqrt m) :
    ‖fockHermitePoly m q (x : ℂ)‖ ≤
      Real.exp 3 * Real.sqrt (L ! : ℝ) * ((m : ℝ) / x) ^ L *
        (x ^ m / Real.sqrt (m ! : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hR_pos : 0 < x / (m : ℝ) := div_pos hx0 hm_pos
  let R : ℝ := x / (m : ℝ)
  let f : ℂ → ℂ := fun w ↦ Complex.exp (-w * (x : ℂ)) * w ^ m
  have hf_diff : DiffContOnCl ℂ f (ball (x : ℂ) R) :=
    ((Complex.differentiable_exp.comp (differentiable_id.neg.mul_const (x : ℂ))).mul
      (differentiable_pow m)).differentiableOn.diffContOnCl
  have hxm_sq : x ^ 2 ≤ (m : ℝ) := by
    calc x ^ 2 ≤ (Real.sqrt m) ^ 2 := pow_le_pow_left₀ hx0.le hxm 2
      _ = m := Real.sq_sqrt hm_pos.le
  have hsphere : ∀ w ∈ sphere (x : ℂ) R,
      ‖f w‖ ≤ Real.exp 2 * Real.exp (-x ^ 2) * x ^ m := fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw
    have hre_diff : |(w - (x : ℂ)).re| ≤ R :=
      (Complex.abs_re_le_norm (w - (x : ℂ))).trans hw.le
    have hre_sub : x - R ≤ w.re := by
      have h := (abs_le.mp hre_diff).1
      simp only [Complex.sub_re, Complex.ofReal_re] at h
      linarith
    have hre_exp : (-w * (x : ℂ)).re ≤ 1 - x ^ 2 := by
      have hmx : (-w * (x : ℂ)).re = -x * w.re := by
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]; ring
      have hxm_div : x ^ 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hxm_sq
      rw [hmx]
      calc -x * w.re ≤ -x * (x - R) := by nlinarith
        _ = x ^ 2 / (m : ℝ) - x ^ 2 := by dsimp only [R]; field_simp [hm_pos.ne']; ring
        _ ≤ 1 - x ^ 2 := by linarith
    have hexp_bound : ‖Complex.exp (-w * (x : ℂ))‖ ≤ Real.exp 1 * Real.exp (-x ^ 2) := by
      rw [Complex.norm_exp]
      calc Real.exp ((-w * (x : ℂ)).re) ≤ Real.exp (1 + -x ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (-x ^ 2) := Real.exp_add 1 (-x ^ 2)
    have hnorm_w : ‖w‖ ≤ x * (1 + 1 / (m : ℝ)) := by
      calc ‖w‖ = ‖(x : ℂ) + (w - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖(x : ℂ)‖ + ‖w - (x : ℂ)‖ := norm_add_le _ _
        _ = x + R := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le, hw]
        _ = x * (1 + 1 / (m : ℝ)) := by dsimp only [R]; field_simp [hm_pos.ne']
    have hone_div_exp : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have hle := Real.add_one_le_exp (1 / (m : ℝ))
      rw [add_comm] at hle
      calc (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) hle m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul (1 / (m : ℝ)) m).symm
        _ = Real.exp 1 := by congr 1; field_simp [hm_pos.ne']
    have hpow_bound : ‖w ^ m‖ ≤ x ^ m * Real.exp 1 := by
      rw [norm_pow]
      calc ‖w‖ ^ m ≤ (x * (1 + 1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (norm_nonneg _) hnorm_w m
        _ = x ^ m * (1 + 1 / (m : ℝ)) ^ m := mul_pow _ _ _
        _ ≤ x ^ m * Real.exp 1 := mul_le_mul_of_nonneg_left hone_div_exp (by positivity)
    calc ‖f w‖ = ‖Complex.exp (-w * (x : ℂ))‖ * ‖w ^ m‖ := norm_mul _ _
      _ ≤ (Real.exp 1 * Real.exp (-x ^ 2)) * (x ^ m * Real.exp 1) :=
          mul_le_mul hexp_bound hpow_bound (norm_nonneg _) (by positivity)
      _ = (Real.exp 1 * Real.exp 1) * Real.exp (-x ^ 2) * x ^ m := by ring
      _ = Real.exp 2 * Real.exp (-x ^ 2) * x ^ m := by
          rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hR_pos
    hf_diff hsphere
  have hrod := iteratedDeriv_exp_neg_mul_star_pow m q (x : ℂ)
  have hstar_x : star (x : ℂ) = (x : ℂ) := by
    change conj (x : ℂ) = (x : ℂ); exact Complex.conj_ofReal x
  rw [hstar_x] at hrod
  have hnorm_rod : ‖iteratedDeriv q f (x : ℂ)‖ =
      Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) * Real.exp (-x ^ 2) *
        ‖fockHermitePoly m q (x : ℂ)‖ := by
    change ‖iteratedDeriv q (fun w : ℂ ↦ Complex.exp (-w * (x : ℂ)) * w ^ m) (x : ℂ)‖ = _
    rw [hrod, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show -(x : ℂ) * (x : ℂ) = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hm_fac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hq_fac_pos : (0 : ℝ) < (q ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hdenom_pos : 0 < Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) * Real.exp (-x ^ 2) := by positivity
  rw [hnorm_rod] at hcauchy
  have hdiv : ‖fockHermitePoly m q (x : ℂ)‖ ≤
      (q ! : ℝ) * (Real.exp 2 * Real.exp (-x ^ 2) * x ^ m) / R ^ q /
        (Real.sqrt ((m ! : ℝ) * (q ! : ℝ)) * Real.exp (-x ^ 2)) :=
    (le_div_iff₀' hdenom_pos).mpr hcauchy
  have hq_bound : ‖fockHermitePoly m q (x : ℂ)‖ ≤
      Real.exp 2 * Real.sqrt (q ! : ℝ) * ((m : ℝ) / x) ^ q * (x ^ m / Real.sqrt (m ! : ℝ)) := by
    refine hdiv.trans_eq ?_
    rw [Real.sqrt_mul hm_fac_pos.le]
    have hqm : Real.sqrt (q ! : ℝ) * Real.sqrt (q ! : ℝ) = (q ! : ℝ) :=
      Real.mul_self_sqrt hq_fac_pos.le
    have hsm : Real.sqrt (m ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_fac_pos).ne'
    have hsq : Real.sqrt (q ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_fac_pos).ne'
    have hexp_ne : Real.exp (-x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [R]
    rw [div_pow, div_pow]
    calc (q ! : ℝ) * (Real.exp 2 * Real.exp (-x ^ 2) * x ^ m) / (x ^ q / (m : ℝ) ^ q) /
            (Real.sqrt (m ! : ℝ) * Real.sqrt (q ! : ℝ) * Real.exp (-x ^ 2))
        = (Real.sqrt (q ! : ℝ) * Real.sqrt (q ! : ℝ)) *
            (Real.exp 2 * Real.exp (-x ^ 2) * x ^ m) / (x ^ q / (m : ℝ) ^ q) /
            (Real.sqrt (m ! : ℝ) * Real.sqrt (q ! : ℝ) * Real.exp (-x ^ 2)) := by rw [hqm]
      _ = Real.exp 2 * Real.sqrt (q ! : ℝ) * ((m : ℝ) ^ q / x ^ q) *
            (x ^ m / Real.sqrt (m ! : ℝ)) := by
          field_simp [hx0.ne', hm_pos.ne', hsm, hsq, hexp_ne]
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
    (Real.sqrt_le_sqrt hm_le_sq).trans_eq (Real.sqrt_sq hm_pos.le)
  have hratio_ge : 1 ≤ (m : ℝ) / x := (one_le_div hx0).mpr (hxm.trans hsqrt_le)
  have hpow_le : ((m : ℝ) / x) ^ q ≤ ((m : ℝ) / x) ^ L := pow_le_pow_right₀ hratio_ge hq
  have hfac_le : Real.sqrt (q ! : ℝ) ≤ Real.sqrt (L ! : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le hq)
  have hexp_le : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  calc ‖fockHermitePoly m q (x : ℂ)‖
      ≤ Real.exp 2 * Real.sqrt (q ! : ℝ) * ((m : ℝ) / x) ^ q *
          (x ^ m / Real.sqrt (m ! : ℝ)) := hq_bound
    _ ≤ Real.exp 3 * Real.sqrt (L ! : ℝ) * ((m : ℝ) / x) ^ L *
          (x ^ m / Real.sqrt (m ! : ℝ)) := by gcongr

/-! ### 4. Row-Sum Series Bound -/

private lemma hasSum_exp_div_factorial (t : ℝ) :
    HasSum (fun k : ℕ ↦ t ^ k / (k ! : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t

private lemma hasSum_descFactorial_mul_pow_div_factorial (j : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial j : ℝ) * t ^ k / (k ! : ℝ))
      (t ^ j * Real.exp t) := by
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j, (i.descFactorial j : ℝ) * t ^ i / (i ! : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  refine ((hasSum_exp_div_factorial t).mul_left (t ^ j)).congr_fun fun k ↦ ?_
  have hnat : (k + j).descFactorial j * k ! = (k + j)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (show j ≤ k + j by omega)
    rw [show k + j - j = k by omega] at hch
    calc (j ! * (k + j).choose j) * k ! = (k + j).choose j * j ! * k ! := by ring
      _ = (k + j)! := hch
  have hcast : ((k + j).descFactorial j : ℝ) * (k ! : ℝ) = ((k + j)! : ℝ) := by
    exact_mod_cast hnat
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkj_ne : ((k + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_add, add_comm k j]
  field_simp [hk_ne, hkj_ne]
  calc ((j + k).descFactorial j : ℝ) * t ^ k * t ^ j * (k ! : ℝ)
      = t ^ k * t ^ j * (((k + j).descFactorial j : ℝ) * (k ! : ℝ)) := by
          rw [add_comm j k]; ring
    _ = t ^ k * t ^ j * ((j + k)! : ℝ) := by rw [hcast, add_comm k j]

private lemma row_term_hasSum (q r : ℕ) (z : ℂ) :
    HasSum
      (fun m : ℕ ↦
        if r ≤ m then
          ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
            (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
        else 0)
      ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2))) := by
  rw [← hasSum_nat_add_iff' r]
  have h0 : ∑ i ∈ Finset.range r,
      (if r ≤ i then
        ((r ! : ℝ) * (i.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 / ((i ! : ℝ) * (q ! : ℝ)) *
          (‖z‖ ^ 2) ^ (i - r) * (‖z‖ ^ 2) ^ (q - r)
      else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))]
  rw [h0, sub_zero]
  let t : ℝ := ‖z‖ ^ 2
  have hsum_j : HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (r + 1),
        ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((k.descFactorial j : ℝ) * t ^ k / (k ! : ℝ)))
      (∑ j ∈ Finset.range (r + 1),
        ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * (t ^ j * Real.exp t)) :=
    hasSum_sum fun j _ ↦ (hasSum_descFactorial_mul_pow_div_factorial j t).mul_left _
  refine (hsum_j.mul_left
    ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * t ^ (q - r))).congr_fun fun k ↦ ?_
  rw [ite_eq_left (by omega : r ≤ k + r), show k + r - r = k by omega]
  have hvand : ((k + r).choose r : ℝ) =
      ∑ j ∈ Finset.range (r + 1), (k.choose j : ℝ) * (r.choose (r - j) : ℝ) := by
    have hnat : (k + r).choose r =
        ∑ j ∈ Finset.range (r + 1), k.choose j * r.choose (r - j) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact_mod_cast hnat
  have hchoose_sum : ∑ j ∈ Finset.range (r + 1),
        ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((k.descFactorial j : ℝ) * t ^ k / (k ! : ℝ)) =
      ((k + r).choose r : ℝ) * t ^ k / (k ! : ℝ) := by
    have hterm : ∀ j ∈ Finset.range (r + 1),
        ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((k.descFactorial j : ℝ) * t ^ k / (k ! : ℝ)) =
        ((k.choose j : ℝ) * (r.choose (r - j) : ℝ)) * (t ^ k / (k ! : ℝ)) := fun j _ ↦ by
      have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp [hj_ne, hk_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← hvand, mul_div_assoc']
  rw [hchoose_sum]
  have hfac_nat : (k + r).choose r * r ! * k ! = (k + r)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show r ≤ k + r by omega)
    rwa [show k + r - r = k by omega] at this
  have hfac_real : ((k + r).choose r : ℝ) * (r ! : ℝ) * (k ! : ℝ) = ((k + r)! : ℝ) := by
    exact_mod_cast hfac_nat
  have hkr_ne : ((k + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq_ne : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [t]
  field_simp [hkr_ne, hk_ne, hq_ne]
  calc (r ! : ℝ) * ((k + r).choose r : ℝ) ^ 2 * (q.choose r : ℝ) ^ 2 *
          (‖z‖ ^ 2) ^ k * (‖z‖ ^ 2) ^ (q - r) * (k ! : ℝ)
      = (q.choose r : ℝ) ^ 2 * (‖z‖ ^ 2) ^ k * (‖z‖ ^ 2) ^ (q - r) *
          ((k + r).choose r : ℝ) * (((k + r).choose r : ℝ) * (r ! : ℝ) * (k ! : ℝ)) := by ring
    _ = ((k + r).choose r : ℝ) * (q.choose r : ℝ) ^ 2 * ((k + r)! : ℝ) *
          (‖z‖ ^ 2) ^ k * (‖z‖ ^ 2) ^ (q - r) := by rw [hfac_real]; ring

private lemma norm_sq_fockHermitePoly_le_sum (m q : ℕ) (z : ℂ) :
    ‖fockHermitePoly m q z‖ ^ 2 ≤
      ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
        if r ≤ m then
          ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
            (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
        else 0 := by
  have hnorm : ‖fockHermitePoly m q z‖ ≤
      (Real.sqrt ((m ! : ℝ) * (q ! : ℝ)))⁻¹ *
        ∑ r ∈ Finset.range (min m q + 1),
          (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
            ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r) := by
    rw [fockHermitePoly_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_star]
  have hsq : ‖fockHermitePoly m q z‖ ^ 2 ≤
      ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
        (∑ r ∈ Finset.range (min m q + 1),
          (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
            ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2 := by
    calc ‖fockHermitePoly m q z‖ ^ 2
        ≤ ((Real.sqrt ((m ! : ℝ) * (q ! : ℝ)))⁻¹ *
            ∑ r ∈ Finset.range (min m q + 1),
              (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
                ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
            (∑ r ∈ Finset.range (min m q + 1),
              (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
                ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (min m q + 1))
    (f := fun r ↦ (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
      ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r))
  rw [Finset.card_range] at hcs
  have hcard : ((min m q + 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (min_le_right m q)
  have hsub : Finset.range (min m q + 1) ⊆ Finset.range (q + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right m q))
  have hsum_ext :
      ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
        ∑ r ∈ Finset.range (min m q + 1),
          ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
            ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2 ≤
      ∑ r ∈ Finset.range (q + 1),
        if r ≤ m then
          ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
            (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
        else 0 := by
    rw [Finset.mul_sum]
    have heq_sub :
        (∑ r ∈ Finset.range (min m q + 1),
          ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
            ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
              ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2) =
        ∑ r ∈ Finset.range (min m q + 1),
          if r ≤ m then
            ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
                ((m ! : ℝ) * (q ! : ℝ)) *
              (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
          else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hr
      rw [ite_eq_left hr.1]
      have hz1 : (‖z‖ ^ (m - r)) ^ 2 = (‖z‖ ^ 2) ^ (m - r) := by
        rw [← pow_mul, mul_comm (m - r) 2, pow_mul]
      have hz2 : (‖z‖ ^ (q - r)) ^ 2 = (‖z‖ ^ 2) ^ (q - r) := by
        rw [← pow_mul, mul_comm (q - r) 2, pow_mul]
      calc ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
              ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
                ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2
          = ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
              (‖z‖ ^ (m - r)) ^ 2 * (‖z‖ ^ (q - r)) ^ 2 := by
            rw [mul_pow, mul_pow, div_eq_inv_mul]; ring
        _ = ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
              (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r) := by rw [hz1, hz2]
    rw [heq_sub]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by split_ifs <;> positivity
  calc ‖fockHermitePoly m q z‖ ^ 2
      ≤ ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
          (∑ r ∈ Finset.range (min m q + 1),
            (r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
              ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2 := hsq
    _ ≤ ((m ! : ℝ) * (q ! : ℝ))⁻¹ *
          (((q : ℝ) + 1) * ∑ r ∈ Finset.range (min m q + 1),
            ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
              ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2) := by
          gcongr
          exact hcs.trans
            (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = ((q : ℝ) + 1) * (((m ! : ℝ) * (q ! : ℝ))⁻¹ *
          ∑ r ∈ Finset.range (min m q + 1),
            ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ) *
              ‖z‖ ^ (m - r) * ‖z‖ ^ (q - r)) ^ 2) := by ring
    _ ≤ ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
          if r ≤ m then
            ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
                ((m ! : ℝ) * (q ! : ℝ)) *
              (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
          else 0 := mul_le_mul_of_nonneg_left hsum_ext (by positivity)

/-- Summability of the row series `m ↦ ‖fockHermitePoly m q z‖ ^ 2` for every `q : ℕ` and
`z : ℂ`. -/
theorem summable_norm_sq_fockHermitePoly (q : ℕ) (z : ℂ) :
    Summable (fun m : ℕ ↦ ‖fockHermitePoly m q z‖ ^ 2) := by
  have hsum : Summable (fun m : ℕ ↦
      ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
        if r ≤ m then
          ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 /
              ((m ! : ℝ) * (q ! : ℝ)) *
            (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
        else 0) :=
    (summable_sum fun r _ ↦ (row_term_hasSum q r z).summable).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun m ↦ norm_sq_fockHermitePoly_le_sum m q z) hsum

/-- Uniform Gaussian-polynomial row-sum bound: for every `q : ℕ`, there exists `C > 0` such that
`∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2 ≤ C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)` for all
`z : ℂ`. -/
theorem tsum_norm_sq_fockHermitePoly_le (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2 ≤
        C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2) := by
  let C : ℝ := ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
    (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
      ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)
  have hC_pos : 0 < C := by
    have hsum_pos : 0 < ∑ r ∈ Finset.range (q + 1),
        (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
          ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ) := by
      refine Finset.sum_pos' (fun r _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos q),
        ?_⟩
      have hq_pos : (0 : ℝ) < (q ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      simp [hq_pos]
    exact mul_pos (by positivity) hsum_pos
  refine ⟨C, hC_pos, fun z ↦ ?_⟩
  let f : ℕ → ℕ → ℝ := fun r m ↦
    if r ≤ m then
      ((r ! : ℝ) * (m.choose r : ℝ) * (q.choose r : ℝ)) ^ 2 / ((m ! : ℝ) * (q ! : ℝ)) *
        (‖z‖ ^ 2) ^ (m - r) * (‖z‖ ^ 2) ^ (q - r)
    else 0
  have hmaj_sum : HasSum (fun m : ℕ ↦ ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1), f r m)
      (((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
        (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
          ∑ j ∈ Finset.range (r + 1),
            ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2))) := by
    have hs := hasSum_sum (s := Finset.range (q + 1)) fun r _ ↦ row_term_hasSum q r z
    simpa only [Finset.sum_apply] using hs.mul_left ((q : ℝ) + 1)
  have hle_tsum : ∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2 ≤
      ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
        (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
          ∑ j ∈ Finset.range (r + 1),
            ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2)) := by
    rw [← hmaj_sum.tsum_eq]
    exact (summable_norm_sq_fockHermitePoly q z).tsum_le_tsum
      (fun m ↦ norm_sq_fockHermitePoly_le_sum m q z) hmaj_sum.summable
  have hpoly_le : ∀ r ∈ Finset.range (q + 1),
      (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
          ∑ j ∈ Finset.range (r + 1),
            ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2)) ≤
      ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
        ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
        ((1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) := fun r hr ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have hpow_j : ∀ j ∈ Finset.range (r + 1),
        (‖z‖ ^ 2) ^ j ≤ (1 + ‖z‖ ^ 2) ^ r := fun j hj ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      calc (‖z‖ ^ 2) ^ j ≤ (1 + ‖z‖ ^ 2) ^ j :=
            pow_le_pow_left₀ (sq_nonneg _) (by linarith) j
        _ ≤ (1 + ‖z‖ ^ 2) ^ r := pow_le_pow_right₀ h1z hj
    have hsum_j : ∑ j ∈ Finset.range (r + 1),
          ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2)) ≤
        (∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
          ((1 + ‖z‖ ^ 2) ^ r * Real.exp (‖z‖ ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hpow_j j hj) (Real.exp_pos _).le) (by positivity)
    have hqr : (‖z‖ ^ 2) ^ (q - r) * (1 + ‖z‖ ^ 2) ^ r ≤ (1 + ‖z‖ ^ 2) ^ q := by
      calc (‖z‖ ^ 2) ^ (q - r) * (1 + ‖z‖ ^ 2) ^ r
          ≤ (1 + ‖z‖ ^ 2) ^ (q - r) * (1 + ‖z‖ ^ 2) ^ r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (by linarith) _)
              (by positivity)
        _ = (1 + ‖z‖ ^ 2) ^ (q - r + r) := (pow_add _ _ _).symm
        _ = (1 + ‖z‖ ^ 2) ^ q := by rw [Nat.sub_add_cancel hr]
    calc (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
            ∑ j ∈ Finset.range (r + 1),
              ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2))
        ≤ (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
            ((∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
              ((1 + ‖z‖ ^ 2) ^ r * Real.exp (‖z‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
            ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
            (((‖z‖ ^ 2) ^ (q - r) * (1 + ‖z‖ ^ 2) ^ r) * Real.exp (‖z‖ ^ 2)) := by ring
      _ ≤ ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
            ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
            ((1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) := by
          gcongr
  calc ∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2
      ≤ ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
          (q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) * (‖z‖ ^ 2) ^ (q - r) *
            ∑ j ∈ Finset.range (r + 1),
              ((r.choose (r - j) : ℝ) / (j ! : ℝ)) * ((‖z‖ ^ 2) ^ j * Real.exp (‖z‖ ^ 2)) :=
        hle_tsum
    _ ≤ ((q : ℝ) + 1) * ∑ r ∈ Finset.range (q + 1),
          ((q.choose r : ℝ) ^ 2 / (q ! : ℝ) * (r ! : ℝ) *
            ∑ j ∈ Finset.range (r + 1), (r.choose (r - j) : ℝ) / (j ! : ℝ)) *
            ((1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoly_le) (by positivity)
    _ = C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2) := by
        rw [← Finset.sum_mul]; dsimp only [C]; ring

/-! ### 5. Multivariate Complex Hermite Polynomials -/

/-- Multivariate complex Hermite polynomial on `Fin d → ℂ`:
$\Phi_{n, q}(z) = \prod_{i=0}^{d-1} \phi_{n_i, q_i}(z_i)$. -/
def multiHermitePoly {d : ℕ} (n q : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ i : Fin d, fockHermitePoly (n i) (q i) (z i)

/-- Definitional expansion of `PaperLib.Complex.multiHermitePoly`. -/
theorem multiHermitePoly_def {d : ℕ} (n q : Fin d → ℕ) :
    multiHermitePoly n q = fun z : Fin d → ℂ ↦ ∏ i : Fin d, fockHermitePoly (n i) (q i) (z i) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.multiHermitePoly`. -/
@[simp, grind =] theorem multiHermitePoly_apply {d : ℕ} (n q : Fin d → ℕ) (z : Fin d → ℂ) :
    multiHermitePoly n q z = ∏ i : Fin d, fockHermitePoly (n i) (q i) (z i) := by rfl

/-- Every multivariate complex Hermite polynomial `multiHermitePoly n q` is continuous on
`Fin d → ℂ`. -/
@[fun_prop] theorem continuous_multiHermitePoly {d : ℕ} (n q : Fin d → ℕ) :
    Continuous (multiHermitePoly n q) := by
  rw [multiHermitePoly_def]
  fun_prop

/-- Conjugation symmetry: `star (multiHermitePoly n q z) = multiHermitePoly q n z`. -/
theorem multiHermitePoly_conj {d : ℕ} (n q : Fin d → ℕ) (z : Fin d → ℂ) :
    star (multiHermitePoly n q z) = multiHermitePoly q n z := by
  simp only [multiHermitePoly_apply]
  change conj (∏ i : Fin d, fockHermitePoly (n i) (q i) (z i)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ fockHermitePoly_conj (n i) (q i) (z i)

/-- Polytorus phase equivariance for `multiHermitePoly`: if `‖u i‖ = 1` for every `i : Fin d`,
then `multiHermitePoly n q (fun i ↦ u i * z i) =
  (∏ i, u i ^ n i * (star (u i)) ^ q i) * multiHermitePoly n q z`. -/
theorem multiHermitePoly_rot {d : ℕ} {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (n q : Fin d → ℕ) (z : Fin d → ℂ) :
    multiHermitePoly n q (fun i ↦ u i * z i) =
      (∏ i : Fin d, u i ^ n i * (star (u i)) ^ q i) * multiHermitePoly n q z := by
  simp only [multiHermitePoly_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ fockHermitePoly_rot (hu i) (n i) (q i) (z i)

/-- Every multivariate complex Hermite polynomial belongs to
`L²(Fin d → ℂ, gaussianPiMeasure 1 d)`. -/
theorem memLp_multiHermitePoly_gaussianPiMeasure {d : ℕ} (n q : Fin d → ℕ) :
    MemLp (multiHermitePoly n q) 2 (gaussianPiMeasure 1 d) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [memLp_two_iff_integrable_sq_norm (continuous_multiHermitePoly n q).aestronglyMeasurable]
  have heq : (fun z : Fin d → ℂ ↦ ‖multiHermitePoly n q z‖ ^ 2) =
      fun z : Fin d → ℂ ↦ ∏ i : Fin d, ‖fockHermitePoly (n i) (q i) (z i)‖ ^ 2 := by
    ext z; simp [multiHermitePoly_apply, norm_prod, Finset.prod_pow]
  rw [heq, gaussianPiMeasure_def]
  exact Integrable.fintype_prod
    (f := fun i (w : ℂ) ↦ ‖fockHermitePoly (n i) (q i) w‖ ^ 2)
    fun i ↦ (memLp_two_iff_integrable_sq_norm
      (continuous_fockHermitePoly (n i) (q i)).aestronglyMeasurable).mp
        (memLp_fockHermitePoly_gaussianPlanarMeasure (n i) (q i))

/-- $L^2(\mathbb{C}^d, \mu_{1, d})$-orthonormality of the multivariate complex Hermite
polynomials:
`∫ z, star (multiHermitePoly n₁ q₁ z) * multiHermitePoly n₂ q₂ z ∂gaussianPiMeasure 1 d` equals
`1` when `n₁ = n₂ ∧ q₁ = q₂` and `0` otherwise. -/
theorem integral_conj_multiHermitePoly_mul_gaussianPiMeasure {d : ℕ}
    (n₁ q₁ n₂ q₂ : Fin d → ℕ) :
    (∫ z : Fin d → ℂ, star (multiHermitePoly n₁ q₁ z) * multiHermitePoly n₂ q₂ z
      ∂gaussianPiMeasure 1 d) =
      if n₁ = n₂ ∧ q₁ = q₂ then 1 else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have heq : (fun z : Fin d → ℂ ↦ star (multiHermitePoly n₁ q₁ z) * multiHermitePoly n₂ q₂ z) =
      fun z : Fin d → ℂ ↦
        ∏ i : Fin d,
          star (fockHermitePoly (n₁ i) (q₁ i) (z i)) *
            fockHermitePoly (n₂ i) (q₂ i) (z i) := by
    ext z
    simp only [multiHermitePoly_apply]
    change conj (∏ i : Fin d, fockHermitePoly (n₁ i) (q₁ i) (z i)) * _ = _
    rw [map_prod, Finset.prod_mul_distrib]
    rfl
  rw [heq, gaussianPiMeasure_def,
    integral_fintype_prod_eq_prod (f := fun i (w : ℂ) ↦
      star (fockHermitePoly (n₁ i) (q₁ i) w) * fockHermitePoly (n₂ i) (q₂ i) w)]
  simp_rw [integral_conj_fockHermitePoly_mul_gaussianPlanarMeasure]
  by_cases hnq : n₁ = n₂ ∧ q₁ = q₂
  · rcases hnq with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right hnq]
    obtain ⟨i, hi⟩ : ∃ i : Fin d, ¬ (n₁ i = n₂ i ∧ q₁ i = q₂ i) := by
      by_contra h
      push Not at h
      exact hnq ⟨funext fun i ↦ (h i).1, funext fun i ↦ (h i).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Evaluation of `multiHermitePoly n q` on a coordinate axis vector `Pi.single i₀ w`. -/
theorem multiHermitePoly_piSingle {d : ℕ} (n q : Fin d → ℕ) (i₀ : Fin d) (w : ℂ) :
    multiHermitePoly n q (Pi.single i₀ w) =
      fockHermitePoly (n i₀) (q i₀) w *
        ∏ i ∈ Finset.univ.erase i₀, if n i = q i then (-1 : ℂ) ^ q i else 0 := by
  rw [multiHermitePoly_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    Pi.single_eq_same]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), fockHermitePoly_zero]

/-- Evaluation of `multiHermitePoly n q` on the real first-axis vector
`(x : ℝ) • Pi.single 0 (1 : ℂ)`. -/
theorem multiHermitePoly_zero_eq {d : ℕ} [NeZero d] (n q : Fin d → ℕ) (x : ℝ) :
    multiHermitePoly n q ((x : ℝ) • (Pi.single 0 (1 : ℂ) : Fin d → ℂ)) =
      fockHermitePoly (n 0) (q 0) (x : ℂ) *
        ∏ i ∈ Finset.univ.erase (0 : Fin d), if n i = q i then (-1 : ℂ) ^ q i else 0 := by
  have hpi : ((x : ℝ) • (Pi.single 0 (1 : ℂ) : Fin d → ℂ)) = Pi.single 0 (x : ℂ) := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [Complex.real_smul]
    · simp [hi]
  rw [hpi, multiHermitePoly_piSingle]

/-- Identification of `multiHermitePoly n 0` with the multivariate Bargmann–Fock monomial
`multiFockMonomial 1 d n`. -/
theorem multiHermitePoly_zero_right_eq_multiFockMonomial {d : ℕ} (n : Fin d → ℕ)
    (z : Fin d → ℂ) :
    multiHermitePoly n 0 z = @multiFockMonomial 1 ⟨zero_lt_one⟩ d n z := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [multiHermitePoly_apply, multiFockMonomial_apply, one_pow, one_div, Real.sqrt_inv,
    Complex.ofReal_inv]
  have hsqrt : (Real.sqrt (∏ j : Fin d, ((n j)! : ℝ)) : ℂ)⁻¹ =
      ∏ j : Fin d, (Real.sqrt ((n j)! : ℝ) : ℂ)⁻¹ := by
    have hs : Real.sqrt (∏ j : Fin d, ((n j)! : ℝ)) = ∏ j : Fin d, Real.sqrt ((n j)! : ℝ) := by
      clear z
      induction d with
      | zero => simp
      | succ d ih =>
        simp only [Fin.prod_univ_succ]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), ih (fun j ↦ n j.succ)]
    rw [hs, Complex.ofReal_prod, Finset.prod_inv_distrib]
  simp_rw [Pi.zero_apply, fockHermitePoly_zero_right, Finset.prod_mul_distrib, ← hsqrt]

end PaperLib.Complex
