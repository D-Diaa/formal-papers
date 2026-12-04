module

public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Spherical Gaussian Mixture Likelihoods, Laplace Asymptotics, and Mahalanobis Geometry

This module develops the special-function and multivariate Gaussian linear-algebra machinery
underlying spherical mixture likelihood ratios and direction-invariant multivariate change-point
statistics:

1. **Spherical Gaussian mixture Bessel-hypergeometric series (`sphericalMixtureSeries`)**:
   $$G(a, y) = \sum_{i = 0}^{\infty} \frac{\Gamma(a)\, y^i}{\Gamma(a + i)\, i!},$$
   with summability (`summable_sphericalMixtureTerm`), basic positivity and normalization
   identities, and exact hyperbolic closed forms at $a = 1/2$ (`Real.cosh (2 * √y)`) and
   $a = 3/2$ (`Real.sinh (2 * √y) / (2 * √y)`).
2. **Poisson/Kummer integral representations and Laplace-method asymptotics**:
   for $a > 1/2$ and $z \in \mathbb{R}$,
   $$G\left(a, \frac{z^2}{4}\right)
     = \frac{\Gamma(a)}{\sqrt{\pi}\,\Gamma(a - 1/2)} \int_{-1}^{1} e^{z t} (1 - t^2)^{a - 3/2}\,dt
     = \frac{\Gamma(2a - 1)}{\Gamma(a - 1/2)^2} e^z
       \int_0^1 e^{-2 z u} u^{a - 3/2} (1 - u)^{a - 3/2}\,du,$$
   leading via dominated convergence to the exact large-argument asymptotic
   $G(a, z^2/4)\, e^{-z} (2z)^{a - 1/2} \to \Gamma(2a - 1) / \Gamma(a - 1/2)$ as $z \to \infty$,
   its logarithmic expansion, and the specialization to $a = N / 2$ for $N \ge 2$.
3. **Mahalanobis norm, direction maximization, and Gaussian whitening invariance**:
   the quadratic form `mahalanobisNormSq` and norm `mahalanobisNorm`, their factorization through
   the symmetric inverse square root `Matrix.posDefInvSqrt`, exact direction maximization of
   $\gamma^\top \Sigma^{-1/2} y$ over unit vectors $\gamma$, multivariate Gaussian log-likelihood
   ratio identities, and pushforward whitening of `multivariateGaussian 0 Σ` to
   `multivariateGaussian 0 1`.

## Main declarations

* `PaperLib.ProbabilityTheory.sphericalMixtureTerm`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries`,
  `PaperLib.ProbabilityTheory.summable_sphericalMixtureTerm`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_def`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_zero`,
  `PaperLib.ProbabilityTheory.one_le_sphericalMixtureSeries`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_pos`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_half`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_three_halves`.
* `PaperLib.ProbabilityTheory.sphericalMixtureSeries_sq_div_four_eq_integral`,
  `PaperLib.ProbabilityTheory.sphericalMixtureSeries_sq_div_four_eq_kummer_integral`,
  `PaperLib.ProbabilityTheory.tendsto_sphericalMixtureSeries_mul_exp_neg_mul_rpow`,
  `PaperLib.ProbabilityTheory.tendsto_log_sphericalMixtureSeries_sub`,
  `PaperLib.ProbabilityTheory.tendsto_log_sphericalMixtureSeries_half_natCast_sub`.
* `PaperLib.ProbabilityTheory.mahalanobisNormSq`,
  `PaperLib.ProbabilityTheory.mahalanobisNorm`,
  `PaperLib.ProbabilityTheory.mahalanobisNormSq_eq_dotProduct_posDefInvSqrt`,
  `PaperLib.ProbabilityTheory.mahalanobisNormSq_nonneg`,
  `PaperLib.ProbabilityTheory.mahalanobisNormSq_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.mahalanobisNorm_nonneg`,
  `PaperLib.ProbabilityTheory.mahalanobisNorm_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.dotProduct_posDefInvSqrt_le_mahalanobisNorm`,
  `PaperLib.ProbabilityTheory.dotProduct_mahalanobisDirection_self`,
  `PaperLib.ProbabilityTheory.dotProduct_mahalanobisDirection_posDefInvSqrt`,
  `PaperLib.ProbabilityTheory.gaussianLogLikelihoodRatio_eq`,
  `PaperLib.ProbabilityTheory.gaussianLogLikelihoodRatio_smul_covSqrt_eq`,
  `PaperLib.ProbabilityTheory.map_posDefInvSqrt_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.hasLaw_posDefInvSqrt_multivariateGaussian_zero`.

## References

* D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer, 1985,
  ISBN 978-0-387-96134-7.
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed.,
  John Wiley & Sons, 2003, ISBN 978-0-471-36091-9.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  DOI 10.1017/cbo9780511802256.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN 0-07-100276-6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Spherical Gaussian Mixture Bessel-Hypergeometric Series -/

section SphericalMixtureSeries

/-- The `i`-th term `Γ(a) * y ^ i / (Γ(a + i) * i!)` of the spherical Gaussian mixture
Bessel-hypergeometric series `G(a, y)`. -/
def sphericalMixtureTerm (a y : ℝ) (i : ℕ) : ℝ :=
  Real.Gamma a * y ^ i / (Real.Gamma (a + i) * (i ! : ℝ))

/-- Unfolding lemma for `sphericalMixtureTerm`. -/
theorem sphericalMixtureTerm_def (a y : ℝ) (i : ℕ) :
    sphericalMixtureTerm a y i = Real.Gamma a * y ^ i / (Real.Gamma (a + i) * (i ! : ℝ)) := by
  rfl

/-- At index `0`, the spherical mixture term equals `1` whenever `0 < a`. -/
@[simp, grind =]
theorem sphericalMixtureTerm_zero {a : ℝ} (ha : 0 < a) (y : ℝ) :
    sphericalMixtureTerm a y 0 = 1 := by
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  simp [sphericalMixtureTerm, hΓ]

/-- The spherical Gaussian mixture Bessel-hypergeometric series
`G(a, y) = ∑' i : ℕ, Γ(a) * y ^ i / (Γ(a + i) * i!)`. -/
def sphericalMixtureSeries (a y : ℝ) : ℝ :=
  ∑' i : ℕ, sphericalMixtureTerm a y i

/-- Unfolding lemma for `sphericalMixtureSeries`. -/
theorem sphericalMixtureSeries_def (a y : ℝ) :
    sphericalMixtureSeries a y =
      ∑' i : ℕ, Real.Gamma a * y ^ i / (Real.Gamma (a + i) * (i ! : ℝ)) := by
  rfl

/-- For any `a y : ℝ`, the spherical mixture series summand is summable. -/
theorem summable_sphericalMixtureTerm (a y : ℝ) :
    Summable (sphericalMixtureTerm a y) := by
  have h0 := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re a y).summable.mul_left
    (Real.Gamma a)
  refine h0.congr fun i ↦ ?_
  simp only [sphericalMixtureTerm]
  ring

/-- For `0 < a`, the spherical mixture series at `y = 0` equals `1`. -/
@[simp, grind =]
theorem sphericalMixtureSeries_zero {a : ℝ} (ha : 0 < a) :
    sphericalMixtureSeries a 0 = 1 := by
  rw [sphericalMixtureSeries]
  have hsingle : ∀ i : ℕ, i ≠ 0 → sphericalMixtureTerm a 0 i = 0 := by
    intro i hi
    simp [sphericalMixtureTerm, zero_pow hi]
  rw [tsum_eq_single 0 hsingle, sphericalMixtureTerm_zero ha]

/-- For `0 < a` and `0 ≤ y`, every term of the spherical mixture series is nonnegative. -/
theorem sphericalMixtureTerm_nonneg {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (i : ℕ) :
    0 ≤ sphericalMixtureTerm a y i := by
  rw [sphericalMixtureTerm]
  exact div_nonneg
    (mul_nonneg (Real.Gamma_pos_of_pos ha).le (pow_nonneg hy i))
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith [i.cast_nonneg (α := ℝ)])).le
      (Nat.cast_nonneg _))

/-- For `0 < a` and `0 ≤ y`, `1 ≤ G(a, y)`. -/
theorem one_le_sphericalMixtureSeries {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    1 ≤ sphericalMixtureSeries a y := by
  rw [sphericalMixtureSeries, ← sphericalMixtureTerm_zero ha y]
  exact Summable.le_tsum (summable_sphericalMixtureTerm a y) 0
    fun i _ ↦ sphericalMixtureTerm_nonneg ha hy i

/-- For `0 < a` and `0 ≤ y`, `0 < G(a, y)`. -/
theorem sphericalMixtureSeries_pos {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    0 < sphericalMixtureSeries a y :=
  zero_lt_one.trans_le (one_le_sphericalMixtureSeries ha hy)

/-- Closed-form ratio `Γ(1/2 + i) * i! / Γ(1/2) = (2 * i)! / 4 ^ i`. -/
private lemma gamma_half_add_mul_factorial (i : ℕ) :
    Real.Gamma (1 / 2 + i) * (i ! : ℝ) = Real.Gamma (1 / 2) * ((2 * i)! : ℝ) / (4 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have h1 : (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) = (1 / 2 + k) + 1 := by push_cast; ring
    have hpos : (1 / 2 : ℝ) + k ≠ 0 := by positivity
    rw [h1, Real.Gamma_add_one hpos, Nat.factorial_succ]
    have hfac2 : (2 * (k + 1))! = (2 * k + 2) * ((2 * k + 1) * (2 * k)!) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac2]
    push_cast
    calc ((1 / 2 + (k : ℝ)) * Real.Gamma (1 / 2 + k)) * (((k : ℝ) + 1) * (k ! : ℝ))
      _ = (1 / 2 + k) * (k + 1) * (Real.Gamma (1 / 2 + k) * (k ! : ℝ)) := by ring
      _ = (1 / 2 + k) * (k + 1) * (Real.Gamma (1 / 2) * ((2 * k)! : ℝ) / 4 ^ k) := by rw [ih]
      _ = Real.Gamma (1 / 2) * ((2 * k + 2) * ((2 * k + 1) * ((2 * k)! : ℝ))) / 4 ^ (k + 1) := by
        rw [pow_succ]; ring

/-- Closed-form ratio `Γ(3/2 + i) * i! / Γ(3/2) = (2 * i + 1)! / 4 ^ i`. -/
private lemma gamma_three_halves_add_mul_factorial (i : ℕ) :
    Real.Gamma (3 / 2 + i) * (i ! : ℝ) =
      Real.Gamma (3 / 2) * ((2 * i + 1)! : ℝ) / (4 : ℝ) ^ i := by
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hshift : (3 / 2 : ℝ) + i = (1 / 2 + i) + 1 := by ring
  have hpos : (1 / 2 : ℝ) + i ≠ 0 := by positivity
  rw [hshift, Real.Gamma_add_one hpos, h32, Nat.factorial_succ]
  push_cast
  calc ((1 / 2 + (i : ℝ)) * Real.Gamma (1 / 2 + i)) * (i ! : ℝ)
    _ = (1 / 2 + i) * (Real.Gamma (1 / 2 + i) * (i ! : ℝ)) := by ring
    _ = (1 / 2 + i) * (Real.Gamma (1 / 2) * ((2 * i)! : ℝ) / 4 ^ i) := by
      rw [gamma_half_add_mul_factorial i]
    _ = 1 / 2 * Real.Gamma (1 / 2) * ((2 * (i : ℝ) + 1) * ((2 * i)! : ℝ)) / 4 ^ i := by ring

/-- Exact closed form at `a = 1 / 2`: for `0 ≤ y`,
`sphericalMixtureSeries (1 / 2) y = Real.cosh (2 * Real.sqrt y)`. -/
theorem sphericalMixtureSeries_half {y : ℝ} (hy : 0 ≤ y) :
    sphericalMixtureSeries (1 / 2) y = Real.cosh (2 * Real.sqrt y) := by
  rw [sphericalMixtureSeries, Real.cosh_eq_tsum]
  congr 1
  ext i
  rw [sphericalMixtureTerm, gamma_half_add_mul_factorial i]
  have hΓ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq : (2 * Real.sqrt y) ^ (2 * i) = (4 : ℝ) ^ i * y ^ i := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hy]
    norm_num
    rw [mul_pow]
  rw [hsq]
  field_simp [hΓ]

/-- Exact closed form at `a = 3 / 2`: for `0 < y`,
`sphericalMixtureSeries (3 / 2) y = Real.sinh (2 * Real.sqrt y) / (2 * Real.sqrt y)`. -/
theorem sphericalMixtureSeries_three_halves {y : ℝ} (hy : 0 < y) :
    sphericalMixtureSeries (3 / 2) y = Real.sinh (2 * Real.sqrt y) / (2 * Real.sqrt y) := by
  rw [sphericalMixtureSeries, Real.sinh_eq_tsum, ← tsum_div_const]
  congr 1
  ext i
  rw [sphericalMixtureTerm, gamma_three_halves_add_mul_factorial i]
  have hΓ : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs : 2 * Real.sqrt y ≠ 0 := by positivity
  have hpow : (2 * Real.sqrt y) ^ (2 * i + 1) = (4 : ℝ) ^ i * y ^ i * (2 * Real.sqrt y) := by
    calc (2 * Real.sqrt y) ^ (2 * i + 1)
      _ = ((2 * Real.sqrt y) ^ 2) ^ i * (2 * Real.sqrt y) := by rw [pow_succ, pow_mul]
      _ = (4 * y) ^ i * (2 * Real.sqrt y) := by rw [mul_pow, Real.sq_sqrt hy.le]; norm_num
      _ = (4 : ℝ) ^ i * y ^ i * (2 * Real.sqrt y) := by rw [mul_pow]
  rw [hpow]
  field_simp [hΓ, hs]

end SphericalMixtureSeries

/-! ### 2. Poisson/Kummer Integral Representations and Laplace-Method Asymptotics -/

section IntegralAndAsymptotics

/-- Even power moments of `(1 - t ^ 2) ^ (a - 3 / 2)` over `(-1, 1)`. -/
private lemma integral_Ioo_pow_two_mul_one_sub_sq_rpow {a : ℝ} (ha : 1 / 2 < a) (k : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2) =
      beta (k + 1 / 2) (a - 1 / 2) := by
  have ha' : 0 < a - 1 / 2 := by linarith
  have hk' : 0 < (k : ℝ) + 1 / 2 := by positivity
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2)) volume 0 1 := by
    have hbase : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (a - 3 / 2)) volume 0 1 := by
      have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow
        (p := (2 : ℝ)) (b := a - 1 / 2) (by norm_num) ha'
      refine h.congr_uIoo fun t _ ↦ ?_
      dsimp only
      rw [Real.rpow_two, show a - 1 / 2 - 1 = a - 3 / 2 by ring]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * k)) (uIcc 0 1) := by fun_prop
    simpa [mul_comm] using hbase.mul_continuousOn hcont
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2)) volume (-1) 0 := by
    have h := (hint_pos.comp_sub_left 0).symm
    simp only [zero_sub, sub_zero] at h
    refine h.congr_uIoo fun t _ ↦ ?_
    simp [pow_mul]
  have hsym : (∫ t in (-1 : ℝ)..0, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2)) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2))).symm
    simpa [neg_zero, pow_mul] using h
  have hfull : (∫ t in Ioo (-1 : ℝ) 1, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hsym]
    ring
  rw [hfull]
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (f := fun t : ℝ ↦ t ^ (2 : ℝ)) (f' := fun t : ℝ ↦ 2 * t ^ ((2 : ℝ) - 1))
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0)).mono fun _ ht ↦ ht.1.le)
    (fun u : ℝ ↦ u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ (a - 1 / 2 - 1))
  have himg : (fun t : ℝ ↦ t ^ (2 : ℝ)) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      rw [Real.rpow_two]
      exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' zero_lt_one]; linarith
      · dsimp only
        rw [Real.rpow_two, Real.sq_sqrt hu0.le]
  rw [himg] at hsub
  have hlhs : ∫ u in Ioo (0 : ℝ) 1, u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ (a - 1 / 2 - 1) =
      beta (k + 1 / 2) (a - 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow hk' ha'
  rw [hlhs] at hsub
  rw [hsub, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have habs : |2 * t ^ ((2 : ℝ) - 1)| = 2 * t := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_of_pos (by positivity)]
  rw [smul_eq_mul, habs, Real.rpow_two, show a - 1 / 2 - 1 = a - 3 / 2 by ring]
  have hpow : t * (t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) = t ^ (2 * k) := by
    have : (t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) = t ^ (2 * (k : ℝ) - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
      congr 1; ring
    rw [this, mul_comm, ← Real.rpow_add_one ht0.ne', sub_add_cancel,
      show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  calc 2 * (t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2))
    _ = 2 * ((t * (t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1)) * (1 - t ^ 2) ^ (a - 3 / 2)) := by rw [hpow]
    _ = 2 * t * ((t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (a - 3 / 2)) := by ring

/-- Odd power moments of `(1 - t ^ 2) ^ (a - 3 / 2)` over `(-1, 1)` vanish. -/
private lemma integral_Ioo_pow_two_mul_add_one_one_sub_sq_rpow (a : ℝ) (k : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, t ^ (2 * k + 1) * (1 - t ^ 2) ^ (a - 3 / 2) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ (2 * k + 1) * (1 - t ^ 2) ^ (a - 3 / 2))
  simp only [neg_neg] at hneg
  have hodd : (∫ t in (-1 : ℝ)..1, (-t) ^ (2 * k + 1) * (1 - (-t) ^ 2) ^ (a - 3 / 2)) =
      -(∫ t in (-1 : ℝ)..1, t ^ (2 * k + 1) * (1 - t ^ 2) ^ (a - 3 / 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [pow_succ, pow_mul, neg_sq]
    ring
  rw [hodd] at hneg
  linarith

/-- Coefficient ratio relating the `2k`-th moment of the symmetric Beta density on `(-1, 1)` to
the `k`-th term of `G(a, z ^ 2 / 4)`. -/
private lemma sphericalMixture_moment_coeff {a : ℝ} (ha : 1 / 2 < a) (z : ℝ) (k : ℕ) :
    Real.Gamma a / (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) *
      (z ^ (2 * k) / ((2 * k)! : ℝ) * beta (k + 1 / 2) (a - 1 / 2)) =
      sphericalMixtureTerm a (z ^ 2 / 4) k := by
  have hΓam_pos : 0 < Real.Gamma (a - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓak_pos : 0 < Real.Gamma (a + k) :=
    Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hbeta : beta ((k : ℝ) + 1 / 2) (a - 1 / 2) =
      Real.Gamma (1 / 2 + k) * Real.Gamma (a - 1 / 2) / Real.Gamma (a + k) := by
    rw [_root_.ProbabilityTheory.beta, add_comm (k : ℝ) (1 / 2)]
    congr 2
    ring
  rw [hbeta, sphericalMixtureTerm]
  have hhalf := gamma_half_add_mul_factorial k
  rw [Real.Gamma_one_half_eq] at hhalf
  have hkfac : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2kfac : (((2 * k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hΓhalf : Real.Gamma (1 / 2 + k) =
      Real.sqrt Real.pi * ((2 * k)! : ℝ) / ((4 : ℝ) ^ k * (k ! : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    calc Real.Gamma (1 / 2 + k) * (4 ^ k * (k ! : ℝ))
      _ = 4 ^ k * (Real.Gamma (1 / 2 + k) * (k ! : ℝ)) := by ring
      _ = 4 ^ k * (Real.sqrt Real.pi * ((2 * k)! : ℝ) / 4 ^ k) := by rw [hhalf]
      _ = Real.sqrt Real.pi * ((2 * k)! : ℝ) := by field_simp
  rw [hΓhalf, div_pow, ← pow_mul]
  have hΓam2 : Real.Gamma ((a * 2 - 1) / 2) ≠ 0 := by
    rw [show (a * 2 - 1) / 2 = a - 1 / 2 by ring]
    exact hΓam_pos.ne'
  field_simp [hspi, hΓam_pos.ne', hΓam2, hΓak_pos.ne', hkfac, h2kfac]

/-- **Poisson integral representation** of the spherical Gaussian mixture series: for `1 / 2 < a`
and every `z : ℝ`,
$$G(a, z^2 / 4) = \frac{\Gamma(a)}{\sqrt{\pi}\,\Gamma(a - 1/2)}
  \int_{-1}^{1} e^{z t} (1 - t^2)^{a - 3/2}\,dt.$$ -/
theorem sphericalMixtureSeries_sq_div_four_eq_integral {a : ℝ} (ha : 1 / 2 < a) (z : ℝ) :
    sphericalMixtureSeries a (z ^ 2 / 4) =
      Real.Gamma a / (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, Real.exp (z * t) * (1 - t ^ 2) ^ (a - 3 / 2) := by
  have ha' : 0 < a - 1 / 2 := by linarith
  have hker_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (a - 3 / 2)) (Ioo (-1) 1) := by
    simpa only [show a - 1 / 2 - 1 = a - 3 / 2 by ring] using
      TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha'
  have hker_nn : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ (1 - t ^ 2) ^ (a - 3 / 2) := fun t ht ↦
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  let F : ℕ → ℝ → ℝ := fun n t ↦ ((z * t) ^ n / (n ! : ℝ)) * (1 - t ^ 2) ^ (a - 3 / 2)
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖F n t‖ ≤ (|z| ^ n / (n ! : ℝ)) * (1 - t ^ 2) ^ (a - 3 / 2) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hnn := hker_nn t ht
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, Nat.abs_cast, abs_of_nonneg hnn]
    have hpow : (|z| * |t|) ^ n ≤ |z| ^ n := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) n)
        (pow_le_one₀ (abs_nonneg t) htabs)
    gcongr
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    intro n
    have hpoly : Measurable (fun t : ℝ ↦ (z * t) ^ n / (n ! : ℝ)) := by fun_prop
    exact hpoly.aestronglyMeasurable.mul hker_int.aestronglyMeasurable
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo (-1) 1) := fun n ↦
    (hker_int.const_mul (|z| ^ n / (n ! : ℝ))).mono' (hF_meas n) (hF_bound n)
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t in Ioo (-1 : ℝ) 1, ‖F n t‖ := by
    have hdom : Summable fun n : ℕ ↦
        (|z| ^ n / (n ! : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (a - 3 / 2) :=
      (Real.summable_pow_div_factorial |z|).mul_right _
    refine Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    calc ∫ t in Ioo (-1 : ℝ) 1, ‖F n t‖
      _ ≤ ∫ t in Ioo (-1 : ℝ) 1, (|z| ^ n / (n ! : ℝ)) * (1 - t ^ 2) ^ (a - 3 / 2) :=
        integral_mono_ae (hF_int n).norm (hker_int.const_mul _) (hF_bound n)
      _ = (|z| ^ n / (n ! : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (a - 3 / 2) :=
        integral_const_mul _ _
  have htsum_eq : ∫ t in Ioo (-1 : ℝ) 1, Real.exp (z * t) * (1 - t ^ 2) ^ (a - 3 / 2) =
      ∑' n : ℕ, ∫ t in Ioo (-1 : ℝ) 1, F n t := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    htsum_eq]
  have hterm_eval : ∀ n : ℕ, ∫ t in Ioo (-1 : ℝ) 1, F n t =
      (z ^ n / (n ! : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, t ^ n * (1 - t ^ 2) ^ (a - 3 / 2) := by
    intro n
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [F, mul_pow]
    ring
  simp_rw [hterm_eval]
  -- Drop odd indices (whose integrals vanish) and reindex even indices `n = 2 * k`.
  have hsumm : Summable fun n : ℕ ↦
      (z ^ n / (n ! : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, t ^ n * (1 - t ^ 2) ^ (a - 3 / 2) := by
    have h := (hasSum_integral_of_summable_integral_norm hF_int hsum_norm).summable
    simpa only [hterm_eval] using h
  have hodd : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      (z ^ n / (n ! : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, t ^ n * (1 - t ^ 2) ^ (a - 3 / 2) = 0 := by
    intro n hn
    have hmod : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exfalso
        exact hn ⟨n / 2, by dsimp only; omega⟩
      · exact h1
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    rw [hn_eq, integral_Ioo_pow_two_mul_add_one_one_sub_sq_rpow, mul_zero]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  have hreindex : (∑' n : ℕ, (z ^ n / (n ! : ℝ)) *
      ∫ t in Ioo (-1 : ℝ) 1, t ^ n * (1 - t ^ 2) ^ (a - 3 / 2)) =
      ∑' k : ℕ, (z ^ (2 * k) / ((2 * k)! : ℝ)) *
        ∫ t in Ioo (-1 : ℝ) 1, t ^ (2 * k) * (1 - t ^ 2) ^ (a - 3 / 2) := by
    exact ((hinj.hasSum_iff hodd).mpr hsumm.hasSum).tsum_eq.symm
  rw [hreindex, ← tsum_mul_left, sphericalMixtureSeries]
  congr 1
  ext k
  rw [integral_Ioo_pow_two_mul_one_sub_sq_rpow ha k]
  exact (sphericalMixture_moment_coeff ha z k).symm

/-- **Kummer shifted integral representation** of `G(a, z ^ 2 / 4)`: substituting `u = (1 - t) / 2`
and applying Legendre's duplication formula yields for `1 / 2 < a` and `z : ℝ`:
$$G\left(a, \frac{z^2}{4}\right) = \frac{\Gamma(2a - 1)}{\Gamma(a - 1/2)^2}\, e^z
  \int_0^1 e^{-2 z u}\, u^{a - 3/2}\, (1 - u)^{a - 3/2}\, du.$$ -/
theorem sphericalMixtureSeries_sq_div_four_eq_kummer_integral {a : ℝ} (ha : 1 / 2 < a) (z : ℝ) :
    sphericalMixtureSeries a (z ^ 2 / 4) =
      Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 * Real.exp z *
        ∫ u in (0 : ℝ)..1,
          Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
  rw [sphericalMixtureSeries_sq_div_four_eq_integral ha z]
  -- Substitute `t = 1 - 2 * u`, so `u ∈ (0, 1)` maps onto `t ∈ (-1, 1)` with `|dt/du| = 2`.
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (f := fun u : ℝ ↦ 1 - 2 * u) (f' := fun _ : ℝ ↦ (-2 : ℝ))
    (fun u _ ↦
      ((hasDerivAt_id u).const_mul 2 |>.const_sub 1 |>.congr_deriv (by ring)).hasDerivWithinAt)
    (fun u₁ _ u₂ _ h ↦ by linarith)
    (fun t : ℝ ↦ Real.exp (z * t) * (1 - t ^ 2) ^ (a - 3 / 2))
  have himg : (fun u : ℝ ↦ 1 - 2 * u) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨ht0, ht1⟩; exact ⟨(1 - t) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg] at hsub
  have hint_eq : (∫ t in (-1 : ℝ)..1, Real.exp (z * t) * (1 - t ^ 2) ^ (a - 3 / 2)) =
      (2 : ℝ) ^ (2 * a - 2) * Real.exp z *
        ∫ u in (0 : ℝ)..1, Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      hsub, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    have h1u : 0 < 1 - u := by linarith
    have hquad : 1 - (1 - 2 * u) ^ 2 = 4 * (u * (1 - u)) := by ring
    have h4 : (4 : ℝ) ^ (a - 3 / 2) = (2 : ℝ) ^ (2 * a - 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 * a - 3) = (2 : ℝ) ^ (2 * a - 2) := by
      rw [mul_comm, ← Real.rpow_add_one two_ne_zero]
      congr 1; ring
    rw [smul_eq_mul, show |(-2 : ℝ)| = 2 by norm_num, hquad,
      Real.mul_rpow (by positivity) (mul_nonneg hu0.le h1u.le),
      Real.mul_rpow hu0.le h1u.le, h4,
      show z * (1 - 2 * u) = z + -(2 * z * u) by ring, Real.exp_add]
    calc 2 * (Real.exp z * Real.exp (-(2 * z * u)) *
          ((2 : ℝ) ^ (2 * a - 3) * (u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2))))
      _ = (2 * (2 : ℝ) ^ (2 * a - 3)) * Real.exp z *
            (Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * a - 2) * Real.exp z *
            (Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2)) := by rw [h2pow]
  rw [hint_eq]
  -- Apply Legendre duplication formula at `s = a - 1 / 2`:
  -- `Γ(a - 1/2) * Γ(a) = Γ(2a - 1) * 2 ^ (2 - 2a) * √π`.
  have hdup := Real.Gamma_mul_Gamma_add_half (a - 1 / 2)
  have h1 : a - 1 / 2 + 1 / 2 = a := by ring
  have h2 : 2 * (a - 1 / 2) = 2 * a - 1 := by ring
  have h3 : 1 - (2 * a - 1) = -(2 * a - 2) := by ring
  rw [h1, h2, h3, Real.rpow_neg zero_le_two] at hdup
  have hΓam : Real.Gamma (a - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2p : (2 : ℝ) ^ (2 * a - 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hconst : Real.Gamma a / (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) *
      (2 : ℝ) ^ (2 * a - 2) = Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hspi hΓam) (pow_ne_zero 2 hΓam)]
    calc Real.Gamma a * (2 : ℝ) ^ (2 * a - 2) * (Real.Gamma (a - 1 / 2)) ^ 2
      _ = (Real.Gamma (a - 1 / 2) * Real.Gamma a) * (2 : ℝ) ^ (2 * a - 2) *
            Real.Gamma (a - 1 / 2) := by ring
      _ = (Real.Gamma (2 * a - 1) * ((2 : ℝ) ^ (2 * a - 2))⁻¹ * Real.sqrt Real.pi) *
            (2 : ℝ) ^ (2 * a - 2) * Real.Gamma (a - 1 / 2) := by rw [hdup]
      _ = Real.Gamma (2 * a - 1) * (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) := by
        field_simp [h2p]
  calc Real.Gamma a / (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) *
        ((2 : ℝ) ^ (2 * a - 2) * Real.exp z *
          ∫ u in (0 : ℝ)..1, Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2))
    _ = (Real.Gamma a / (Real.sqrt Real.pi * Real.Gamma (a - 1 / 2)) * (2 : ℝ) ^ (2 * a - 2)) *
          Real.exp z *
          ∫ u in (0 : ℝ)..1, Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
      ring
    _ = Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 * Real.exp z *
          ∫ u in (0 : ℝ)..1, Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
      rw [hconst]

/-- Laplace-method convergence for the rescaled Kummer integral: for `0 < s`,
`(λ ^ s) * ∫ u in 0..1, exp (-λ * u) * u ^ (s - 1) * (1 - u) ^ (s - 1) → Γ(s)` as `λ → ∞`. -/
private lemma tendsto_rpow_mul_kummer_integral {s : ℝ} (hs : 0 < s) :
    Tendsto (fun lam : ℝ ↦
      lam ^ s * ∫ u in (0 : ℝ)..1, Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1))
      atTop (𝓝 (Real.Gamma s)) := by
  -- Split `(0, 1)` into `(0, 1/2)` and `(1/2, 1)`.
  -- Step 1: On `(0, 1/2)`, substitute `v = lam * u` and apply dominated convergence to get `Γ(s)`.
  have hmain : Tendsto (fun lam : ℝ ↦
      lam ^ s * ∫ u in Ioo (0 : ℝ) (1 / 2),
        Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1))
      atTop (𝓝 (Real.Gamma s)) := by
    let F : ℝ → ℝ → ℝ := fun lam v ↦
      (Ioo (0 : ℝ) (lam / 2)).indicator
        (fun v ↦ Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1)) v
    have hlim_int : Tendsto (fun lam : ℝ ↦ ∫ v in Ioi (0 : ℝ), F lam v) atTop
        (𝓝 (∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (s - 1))) := by
      let C : ℝ := max 1 ((2 : ℝ) ^ (1 - s))
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hbound_int : IntegrableOn (fun v : ℝ ↦ C * (Real.exp (-v) * v ^ (s - 1))) (Ioi 0) :=
        (Real.GammaIntegral_convergent hs).const_mul C
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v : ℝ ↦ C * (Real.exp (-v) * v ^ (s - 1))) ?_ ?_ hbound_int ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
        refine Measurable.aestronglyMeasurable ?_
        refine Measurable.indicator ?_ measurableSet_Ioo
        fun_prop
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv0 : 0 < v := hv
        by_cases hmem : v ∈ Ioo (0 : ℝ) (lam / 2)
        · dsimp only [F]
          rw [Real.norm_eq_abs, Set.indicator_of_mem hmem]
          have hvlam : 1 / 2 < 1 - v / lam := by
            have : v / lam < 1 / 2 := (div_lt_iff₀ hlam).mpr (by linarith [hmem.2])
            linarith
          have h1u_pos : 0 < 1 - v / lam := by linarith
          have h1u_le1 : 1 - v / lam ≤ 1 := by
            have : 0 ≤ v / lam := div_nonneg hv0.le hlam.le
            linarith
          have hfac_le : (1 - v / lam) ^ (s - 1) ≤ C := by
            by_cases hs1 : 0 ≤ s - 1
            · exact (Real.rpow_le_one h1u_pos.le h1u_le1 hs1).trans (le_max_left _ _)
            · push Not at hs1
              have h1 : (1 - v / lam) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hvlam.le hs1.le
              have h2 : (1 / 2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (1 - s) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
              exact h1.trans (h2 ▸ le_max_right _ _)
          have hnn : 0 ≤ Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv0.le _))
              (Real.rpow_nonneg h1u_pos.le _)
          rw [abs_of_nonneg hnn]
          calc Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1)
            _ ≤ Real.exp (-v) * v ^ (s - 1) * C :=
              mul_le_mul_of_nonneg_left hfac_le
                (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv0.le _))
            _ = C * (Real.exp (-v) * v ^ (s - 1)) := by ring
        · dsimp only [F]
          rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg hC_pos.le
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv0.le _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv0 : 0 < v := hv
        have hbase : Tendsto (fun lam : ℝ ↦
            Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1)) atTop
            (𝓝 (Real.exp (-v) * v ^ (s - 1))) := by
          have hdiv : Tendsto (fun lam : ℝ ↦ 1 - v / lam) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
          rw [sub_zero] at hdiv
          have hrpow : Tendsto (fun lam : ℝ ↦ (1 - v / lam) ^ (s - 1)) atTop
              (𝓝 ((1 : ℝ) ^ (s - 1))) :=
            (Real.continuousAt_rpow_const 1 (s - 1) (Or.inl one_ne_zero)).tendsto.comp hdiv
          rw [Real.one_rpow] at hrpow
          simpa only [mul_one] using hrpow.const_mul (Real.exp (-v) * v ^ (s - 1))
        refine hbase.congr' ?_
        filter_upwards [eventually_gt_atTop (2 * v)] with lam hlam
        have hmem : v ∈ Ioo (0 : ℝ) (lam / 2) := ⟨hv0, by linarith⟩
        dsimp only [F]
        rw [Set.indicator_of_mem hmem]
    rw [← Real.Gamma_eq_integral hs] at hlim_int
    refine hlim_int.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    -- Substitute `v = lam * u` on `Ioo 0 (1 / 2)` → `Ioo 0 (lam / 2)`.
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) (1 / 2))
      measurableSet_Ioo (f := fun u : ℝ ↦ lam * u) (f' := fun _ : ℝ ↦ lam)
      (fun u _ ↦ ((hasDerivAt_id u).const_mul lam |>.congr_deriv (by ring)).hasDerivWithinAt)
      (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ hlam.ne' h)
      (fun v : ℝ ↦ Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1))
    have himg : (fun u : ℝ ↦ lam * u) '' Ioo (0 : ℝ) (1 / 2) = Ioo (0 : ℝ) (lam / 2) := by
      ext v
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨mul_pos hlam hu0, by linarith [mul_lt_mul_of_pos_left hu1 hlam]⟩
      · rintro ⟨hv0, hv1⟩
        refine ⟨v / lam, ⟨div_pos hv0 hlam, (div_lt_iff₀ hlam).mpr (by linarith)⟩,
          mul_div_cancel₀ v hlam.ne'⟩
    rw [himg] at hsub
    have hind : ∫ v in Ioi (0 : ℝ), F lam v =
        ∫ v in Ioo (0 : ℝ) (lam / 2),
          Real.exp (-v) * v ^ (s - 1) * (1 - v / lam) ^ (s - 1) := by
      dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioo]
      have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) (lam / 2) = Ioo (0 : ℝ) (lam / 2) :=
        inter_eq_right.mpr (fun _ hv ↦ hv.1)
      rw [hinter]
    rw [hind, hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, _⟩ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hlam, mul_div_cancel_left₀ u hlam.ne',
      Real.mul_rpow hlam.le hu0.le]
    have hlam_pow : lam * lam ^ (s - 1) = lam ^ s := by
      rw [mul_comm, ← Real.rpow_add_one hlam.ne', sub_add_cancel]
    calc lam * (Real.exp (-(lam * u)) * (lam ^ (s - 1) * u ^ (s - 1)) * (1 - u) ^ (s - 1))
      _ = (lam * lam ^ (s - 1)) * (Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)) := by
        ring
      _ = lam ^ s * (Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)) := by rw [hlam_pow]
  -- Step 2: The tail on `(1/2, 1)` is bounded by `lam ^ s * exp (-lam / 2) * beta s s → 0`.
  have htail : Tendsto (fun lam : ℝ ↦
      lam ^ s * ∫ u in Ioo (1 / 2 : ℝ) 1,
        Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1))
      atTop (𝓝 0) := by
    have hbeta_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * (1 - u) ^ (s - 1)) (Ioo (1 / 2) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hs, hs⟩).mono_set
        (Ioo_subset_Ioo (by norm_num) le_rfl)
    have hupper : Tendsto (fun lam : ℝ ↦
        (lam ^ s * Real.exp (-(1 / 2 : ℝ) * lam)) *
          ∫ u in Ioo (1 / 2 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (s - 1))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / 2) (by norm_num)).mul_const _
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      refine mul_nonneg (Real.rpow_nonneg hlam.le _) ?_
      refine setIntegral_nonneg measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpoint : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
          Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1) ≤
            Real.exp (-(1 / 2 : ℝ) * lam) * (u ^ (s - 1) * (1 - u) ^ (s - 1)) := by
        intro u ⟨hu0, hu1⟩
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hint_lhs : IntegrableOn
          (fun u : ℝ ↦ Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1))
          (Ioo (1 / 2) 1) := by
        refine (hbeta_int.const_mul (Real.exp (-(1 / 2 : ℝ) * lam))).mono' ?_ ?_
        · exact (Measurable.aestronglyMeasurable (by fun_prop))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact hpoint u hu
          · exact mul_nonneg
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hu.1]) _))
              (Real.rpow_nonneg (by linarith [hu.2]) _)
      have hle : ∫ u in Ioo (1 / 2 : ℝ) 1,
            Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1) ≤
          Real.exp (-(1 / 2 : ℝ) * lam) *
            ∫ u in Ioo (1 / 2 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (s - 1) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_lhs (hbeta_int.const_mul _) measurableSet_Ioo hpoint
      calc lam ^ s * ∫ u in Ioo (1 / 2 : ℝ) 1,
            Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)
        _ ≤ lam ^ s * (Real.exp (-(1 / 2 : ℝ) * lam) *
              ∫ u in Ioo (1 / 2 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hlam.le _)
        _ = (lam ^ s * Real.exp (-(1 / 2 : ℝ) * lam)) *
              ∫ u in Ioo (1 / 2 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (s - 1) := by ring
  -- Step 3: Recombine `(0, 1/2)` and `(1/2, 1)`.
  have hsum := hmain.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  have hbeta_full : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)) volume 0 1 := by
    have hbase := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hs hs
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hexp : ContinuousOn (fun u : ℝ ↦ Real.exp (-(lam * u))) (uIcc 0 1) := by fun_prop
    have h := hbase.mul_continuousOn hexp
    refine h.congr_uIoo fun u _ ↦ ?_
    ring
  have h1 : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)) volume 0 (1 / 2) :=
    hbeta_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; norm_num))
  have h2 : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(lam * u)) * u ^ (s - 1) * (1 - u) ^ (s - 1)) volume (1 / 2) 1 :=
    hbeta_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; norm_num) right_mem_uIcc)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hsplit
  rw [hsplit, mul_add]

/-- **Large-argument asymptotic for `G(a, z^2 / 4)`**: for every `1 / 2 < a`,
$$G\left(a, \frac{z^2}{4}\right) e^{-z} (2 z)^{a - 1/2}
  \longrightarrow \frac{\Gamma(2a - 1)}{\Gamma(a - 1/2)} \qquad (z \to \infty).$$ -/
theorem tendsto_sphericalMixtureSeries_mul_exp_neg_mul_rpow {a : ℝ} (ha : 1 / 2 < a) :
    Tendsto (fun z : ℝ ↦ sphericalMixtureSeries a (z ^ 2 / 4) * Real.exp (-z) *
        (2 * z) ^ (a - 1 / 2))
      atTop (𝓝 (Real.Gamma (2 * a - 1) / Real.Gamma (a - 1 / 2))) := by
  have ha' : 0 < a - 1 / 2 := by linarith
  have h2z : Tendsto (fun z : ℝ ↦ 2 * z) atTop atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id
  have hbase := ((tendsto_rpow_mul_kummer_integral ha').comp h2z).const_mul
    (Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2)
  have hΓam : Real.Gamma (a - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
  have hlim : Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 * Real.Gamma (a - 1 / 2) =
      Real.Gamma (2 * a - 1) / Real.Gamma (a - 1 / 2) := by
    field_simp [hΓam]
  rw [hlim] at hbase
  refine hbase.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sphericalMixtureSeries_sq_div_four_eq_kummer_integral ha z]
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_arg : (fun u : ℝ ↦ Real.exp (-(2 * z * u)) * u ^ (a - 1 / 2 - 1) *
      (1 - u) ^ (a - 1 / 2 - 1)) =
      fun u : ℝ ↦ Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
    ext u; rw [show a - 1 / 2 - 1 = a - 3 / 2 by ring]
  rw [hexp_arg]
  calc Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 *
        ((2 * z) ^ (a - 1 / 2) *
          ∫ u in (0 : ℝ)..1,
            Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2))
    _ = Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 * (Real.exp z * Real.exp (-z)) *
        (2 * z) ^ (a - 1 / 2) *
        ∫ u in (0 : ℝ)..1,
          Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2) := by
      rw [hexp, mul_one]; ring
    _ = Real.Gamma (2 * a - 1) / (Real.Gamma (a - 1 / 2)) ^ 2 * Real.exp z *
        (∫ u in (0 : ℝ)..1,
          Real.exp (-(2 * z * u)) * u ^ (a - 3 / 2) * (1 - u) ^ (a - 3 / 2)) *
        Real.exp (-z) * (2 * z) ^ (a - 1 / 2) := by ring

/-- **Logarithmic large-argument asymptotic for `G(a, z^2 / 4)`**: for every `1 / 2 < a`,
$$\log G\left(a, \frac{z^2}{4}\right) - \left(z - \left(a - \frac{1}{2}\right) \log(2 z)
  + \log\frac{\Gamma(2a - 1)}{\Gamma(a - 1/2)}\right) \longrightarrow 0 \qquad (z \to \infty).$$ -/
theorem tendsto_log_sphericalMixtureSeries_sub {a : ℝ} (ha : 1 / 2 < a) :
    Tendsto (fun z : ℝ ↦ Real.log (sphericalMixtureSeries a (z ^ 2 / 4)) -
        (z - (a - 1 / 2) * Real.log (2 * z) +
          Real.log (Real.Gamma (2 * a - 1) / Real.Gamma (a - 1 / 2))))
      atTop (𝓝 0) := by
  have hLpos : 0 < Real.Gamma (2 * a - 1) / Real.Gamma (a - 1 / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hlog := (Real.continuousAt_log hLpos.ne').tendsto.comp
    (tendsto_sphericalMixtureSeries_mul_exp_neg_mul_rpow ha)
  have hsub := hlog.sub_const (Real.log (Real.Gamma (2 * a - 1) / Real.Gamma (a - 1 / 2)))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  dsimp only [Function.comp_apply]
  have hGpos : 0 < sphericalMixtureSeries a (z ^ 2 / 4) :=
    sphericalMixtureSeries_pos (by linarith) (by positivity)
  have h2z : 0 < 2 * z := by positivity
  have hrpow_pos : 0 < (2 * z) ^ (a - 1 / 2) := Real.rpow_pos_of_pos h2z _
  rw [Real.log_mul (mul_pos hGpos (Real.exp_pos _)).ne' hrpow_pos.ne',
    Real.log_mul hGpos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_rpow h2z]
  ring

/-- **Specialization to `a = N / 2` (`2 ≤ N`)**: the exact logarithmic asymptotic for the
`N`-dimensional spherical Gaussian mixture likelihood ratio,
$$\log G\left(\frac{N}{2}, \frac{z^2}{4}\right)
  - \left(z - \frac{N - 1}{2}\log(2 z)
  + \log\frac{\Gamma(N - 1)}{\Gamma((N - 1) / 2)}\right) \longrightarrow 0
  \qquad (z \to \infty).$$ -/
theorem tendsto_log_sphericalMixtureSeries_half_natCast_sub {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun z : ℝ ↦ Real.log (sphericalMixtureSeries ((N : ℝ) / 2) (z ^ 2 / 4)) -
        (z - ((N : ℝ) - 1) / 2 * Real.log (2 * z) +
          Real.log (Real.Gamma ((N : ℝ) - 1) / Real.Gamma (((N : ℝ) - 1) / 2))))
      atTop (𝓝 0) := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : (1 / 2 : ℝ) < (N : ℝ) / 2 := by linarith
  have h := tendsto_log_sphericalMixtureSeries_sub ha
  have h1 : (N : ℝ) / 2 - 1 / 2 = ((N : ℝ) - 1) / 2 := by ring
  have h2 : 2 * ((N : ℝ) / 2) - 1 = (N : ℝ) - 1 := by ring
  simpa only [h1, h2] using h

end IntegralAndAsymptotics

/-! ### 3. Mahalanobis Norm, Direction Maximization, and Gaussian Whitening Invariance -/

section MahalanobisAndWhitening

variable {N : ℕ}

/-- The squared Mahalanobis norm `x ⬝ᵥ (S⁻¹ *ᵥ x)` of a coordinate vector `x : Fin N → ℝ` with
respect to a covariance matrix `S : Matrix (Fin N) (Fin N) ℝ`. -/
def mahalanobisNormSq (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  dotProduct x (S⁻¹ *ᵥ x)

/-- Unfolding lemma for `mahalanobisNormSq`. -/
theorem mahalanobisNormSq_def (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    mahalanobisNormSq S x = dotProduct x (S⁻¹ *ᵥ x) := by
  rfl

/-- The squared Mahalanobis norm at `0` vanishes. -/
@[simp, grind =]
theorem mahalanobisNormSq_zero (S : Matrix (Fin N) (Fin N) ℝ) :
    mahalanobisNormSq S 0 = 0 := by
  simp [mahalanobisNormSq]

/-- The squared Mahalanobis norm under the identity covariance matrix is the squared Euclidean
dot product `x ⬝ᵥ x`. -/
@[simp, grind =]
theorem mahalanobisNormSq_one (x : Fin N → ℝ) :
    mahalanobisNormSq (1 : Matrix (Fin N) (Fin N) ℝ) x = dotProduct x x := by
  simp [mahalanobisNormSq]

/-- The Mahalanobis norm `√(x ⬝ᵥ (S⁻¹ *ᵥ x))` of a coordinate vector `x : Fin N → ℝ`. -/
def mahalanobisNorm (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (mahalanobisNormSq S x)

/-- Unfolding lemma for `mahalanobisNorm`. -/
theorem mahalanobisNorm_def (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    mahalanobisNorm S x = Real.sqrt (mahalanobisNormSq S x) := by
  rfl

/-- The Mahalanobis norm at `0` vanishes. -/
@[simp, grind =]
theorem mahalanobisNorm_zero (S : Matrix (Fin N) (Fin N) ℝ) :
    mahalanobisNorm S 0 = 0 := by
  simp [mahalanobisNorm]

/-- The Mahalanobis norm is always nonnegative. -/
theorem mahalanobisNorm_nonneg (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    0 ≤ mahalanobisNorm S x :=
  Real.sqrt_nonneg _

/-- Factorization of the squared Mahalanobis norm through the symmetric inverse square root
`S.posDefInvSqrt`: for positive-definite `S`,
`x ⬝ᵥ (S⁻¹ *ᵥ x) = (S.posDefInvSqrt *ᵥ x) ⬝ᵥ (S.posDefInvSqrt *ᵥ x)`. -/
theorem mahalanobisNormSq_eq_dotProduct_posDefInvSqrt {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) (x : Fin N → ℝ) :
    mahalanobisNormSq S x = dotProduct (S.posDefInvSqrt *ᵥ x) (S.posDefInvSqrt *ᵥ x) := by
  rw [mahalanobisNormSq, ← hS.posDefInvSqrt_mul_self, ← Matrix.mulVec_mulVec]
  have hsym : S.posDefInvSqrtᵀ = S.posDefInvSqrt := hS.isSymm_posDefInvSqrt
  calc dotProduct x (S.posDefInvSqrt *ᵥ (S.posDefInvSqrt *ᵥ x))
    _ = dotProduct (x ᵥ* S.posDefInvSqrt) (S.posDefInvSqrt *ᵥ x) :=
      Matrix.dotProduct_mulVec x S.posDefInvSqrt (S.posDefInvSqrt *ᵥ x)
    _ = dotProduct (S.posDefInvSqrtᵀ *ᵥ x) (S.posDefInvSqrt *ᵥ x) := by
      rw [Matrix.mulVec_transpose]
    _ = dotProduct (S.posDefInvSqrt *ᵥ x) (S.posDefInvSqrt *ᵥ x) := by rw [hsym]

/-- For positive-definite `S`, the squared Mahalanobis norm is nonnegative. -/
theorem mahalanobisNormSq_nonneg {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (x : Fin N → ℝ) : 0 ≤ mahalanobisNormSq S x := by
  rw [mahalanobisNormSq_eq_dotProduct_posDefInvSqrt hS]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- For positive-definite `S`, `(mahalanobisNorm S x) ^ 2 = mahalanobisNormSq S x`. -/
@[simp, grind =]
theorem sq_mahalanobisNorm {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) (x : Fin N → ℝ) :
    (mahalanobisNorm S x) ^ 2 = mahalanobisNormSq S x :=
  Real.sq_sqrt (mahalanobisNormSq_nonneg hS x)

/-- For positive-definite `S`, `mahalanobisNormSq S x = 0 ↔ x = 0`. -/
theorem mahalanobisNormSq_eq_zero_iff {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (x : Fin N → ℝ) : mahalanobisNormSq S x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos : 0 < star x ⬝ᵥ S⁻¹ *ᵥ x := hS.inv.dotProduct_mulVec_pos hx
    simp only [star_trivial] at hpos
    rw [mahalanobisNormSq] at h
    linarith
  · rintro rfl
    exact mahalanobisNormSq_zero S

/-- For positive-definite `S`, `mahalanobisNorm S x = 0 ↔ x = 0`. -/
theorem mahalanobisNorm_eq_zero_iff {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (x : Fin N → ℝ) : mahalanobisNorm S x = 0 ↔ x = 0 := by
  rw [mahalanobisNorm, Real.sqrt_eq_zero (mahalanobisNormSq_nonneg hS x),
    mahalanobisNormSq_eq_zero_iff hS]

/-- **Direction maximization upper bound**: for positive-definite `S`, every unit direction
`γ : Fin N → ℝ` (`γ ⬝ᵥ γ = 1`) and every vector `y : Fin N → ℝ` satisfy
`γ ⬝ᵥ (S.posDefInvSqrt *ᵥ y) ≤ mahalanobisNorm S y`. -/
theorem dotProduct_posDefInvSqrt_le_mahalanobisNorm {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) {γ : Fin N → ℝ} (hγ : dotProduct γ γ = 1) (y : Fin N → ℝ) :
    dotProduct γ (S.posDefInvSqrt *ᵥ y) ≤ mahalanobisNorm S y := by
  let u : Fin N → ℝ := S.posDefInvSqrt *ᵥ y
  have hcs : (dotProduct γ u) ^ 2 ≤ (dotProduct γ γ) * (dotProduct u u) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) γ u
  rw [hγ, one_mul, ← mahalanobisNormSq_eq_dotProduct_posDefInvSqrt hS y] at hcs
  calc dotProduct γ u
    _ ≤ Real.sqrt ((dotProduct γ u) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ Real.sqrt (mahalanobisNormSq S y) := Real.sqrt_le_sqrt hcs
    _ = mahalanobisNorm S y := rfl

/-- The maximizing unit direction `(mahalanobisNorm S y)⁻¹ • (S.posDefInvSqrt *ᵥ y)` associated
to a nonzero vector `y` under covariance `S`. -/
def mahalanobisDirection (S : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  (mahalanobisNorm S y)⁻¹ • (S.posDefInvSqrt *ᵥ y)

/-- Unfolding lemma for `mahalanobisDirection`. -/
theorem mahalanobisDirection_def (S : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    mahalanobisDirection S y = (mahalanobisNorm S y)⁻¹ • (S.posDefInvSqrt *ᵥ y) := by
  rfl

/-- For positive-definite `S` and nonzero `y`, the maximizing direction
`γ₀ = mahalanobisDirection S y` has unit Euclidean norm (`γ₀ ⬝ᵥ γ₀ = 1`). -/
theorem dotProduct_mahalanobisDirection_self {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    dotProduct (mahalanobisDirection S y) (mahalanobisDirection S y) = 1 := by
  have hnorm : mahalanobisNorm S y ≠ 0 := mt (mahalanobisNorm_eq_zero_iff hS y).mp hy
  rw [mahalanobisDirection, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mahalanobisNormSq_eq_dotProduct_posDefInvSqrt hS y, ← sq_mahalanobisNorm hS y]
  field_simp [hnorm]

/-- **Exact direction maximization attainment**: for positive-definite `S` and nonzero `y`,
`γ₀ = (mahalanobisNorm S y)⁻¹ • (S.posDefInvSqrt *ᵥ y)` achieves
`γ₀ ⬝ᵥ (S.posDefInvSqrt *ᵥ y) = mahalanobisNorm S y`. -/
theorem dotProduct_mahalanobisDirection_posDefInvSqrt {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) {y : Fin N → ℝ} (hy : y ≠ 0) :
    dotProduct (mahalanobisDirection S y) (S.posDefInvSqrt *ᵥ y) = mahalanobisNorm S y := by
  have hnorm : mahalanobisNorm S y ≠ 0 := mt (mahalanobisNorm_eq_zero_iff hS y).mp hy
  rw [mahalanobisDirection, smul_dotProduct, smul_eq_mul,
    ← mahalanobisNormSq_eq_dotProduct_posDefInvSqrt hS y, ← sq_mahalanobisNorm hS y]
  field_simp [hnorm]

/-- **Multivariate Gaussian log-likelihood ratio expansion**: for positive-definite `S` and any
`μ x : Fin N → ℝ`,
`-(1 / 2) * mahalanobisNormSq S (x - μ) + (1 / 2) * mahalanobisNormSq S x =
  dotProduct μ (S⁻¹ *ᵥ x) - (1 / 2) * mahalanobisNormSq S μ`. -/
theorem gaussianLogLikelihoodRatio_eq {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    (μ x : Fin N → ℝ) :
    -(1 / 2 : ℝ) * mahalanobisNormSq S (x - μ) + (1 / 2 : ℝ) * mahalanobisNormSq S x =
      dotProduct μ (S⁻¹ *ᵥ x) - (1 / 2 : ℝ) * mahalanobisNormSq S μ := by
  have hsym : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian
  have hcross : dotProduct x (S⁻¹ *ᵥ μ) = dotProduct μ (S⁻¹ *ᵥ x) := by
    calc dotProduct x (S⁻¹ *ᵥ μ)
      _ = dotProduct (x ᵥ* S⁻¹) μ := Matrix.dotProduct_mulVec x S⁻¹ μ
      _ = dotProduct ((S⁻¹)ᵀ *ᵥ x) μ := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (S⁻¹ *ᵥ x) μ := by rw [hsym]
      _ = dotProduct μ (S⁻¹ *ᵥ x) := dotProduct_comm _ _
  simp only [mahalanobisNormSq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
  ring

/-- **Signal-direction form of the Gaussian log-likelihood ratio**: for positive-definite `S`,
a unit direction `γ` (`γ ⬝ᵥ γ = 1`), signal strength `d : ℝ`, and `μ = d • (S.covSqrt *ᵥ γ)`,
`-(1 / 2) * mahalanobisNormSq S (x - μ) + (1 / 2) * mahalanobisNormSq S x =
  d * (dotProduct γ (S.posDefInvSqrt *ᵥ x) - d / 2)`. -/
theorem gaussianLogLikelihoodRatio_smul_covSqrt_eq {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) {γ : Fin N → ℝ} (hγ : dotProduct γ γ = 1) (d : ℝ) (x : Fin N → ℝ) :
    -(1 / 2 : ℝ) * mahalanobisNormSq S (x - d • (S.covSqrt *ᵥ γ)) +
        (1 / 2 : ℝ) * mahalanobisNormSq S x =
      d * (dotProduct γ (S.posDefInvSqrt *ᵥ x) - d / 2) := by
  rw [gaussianLogLikelihoodRatio_eq hS]
  have hcov_sym : S.covSqrtᵀ = S.covSqrt := Matrix.isSymm_covSqrt S
  have hprod : S.covSqrt * S⁻¹ = S.posDefInvSqrt := by
    calc S.covSqrt * S⁻¹
      _ = S.covSqrt * (S.posDefInvSqrt * S.posDefInvSqrt) := by
        rw [hS.posDefInvSqrt_mul_self]
      _ = (S.covSqrt * S.posDefInvSqrt) * S.posDefInvSqrt := by rw [Matrix.mul_assoc]
      _ = S.posDefInvSqrt := by rw [hS.covSqrt_mul_posDefInvSqrt, one_mul]
  have hlin : dotProduct (d • (S.covSqrt *ᵥ γ)) (S⁻¹ *ᵥ x) =
      d * dotProduct γ (S.posDefInvSqrt *ᵥ x) := by
    rw [smul_dotProduct, smul_eq_mul]
    congr 1
    calc dotProduct (S.covSqrt *ᵥ γ) (S⁻¹ *ᵥ x)
      _ = dotProduct (S.covSqrtᵀ *ᵥ γ) (S⁻¹ *ᵥ x) := by rw [hcov_sym]
      _ = dotProduct (γ ᵥ* S.covSqrt) (S⁻¹ *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct γ (S.covSqrt *ᵥ (S⁻¹ *ᵥ x)) := (Matrix.dotProduct_mulVec γ S.covSqrt _).symm
      _ = dotProduct γ ((S.covSqrt * S⁻¹) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct γ (S.posDefInvSqrt *ᵥ x) := by rw [hprod]
  have hnorm : mahalanobisNormSq S (d • (S.covSqrt *ᵥ γ)) = d ^ 2 := by
    rw [mahalanobisNormSq_eq_dotProduct_posDefInvSqrt hS, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hγ]
    ring
  rw [hlin, hnorm]
  ring

/-- **Whitening invariance of a centred multivariate Gaussian law**: for positive-definite `S`,
the whitening map `(WithLp.equiv 2 (Fin N → ℝ)).symm ∘ (S.posDefInvSqrt *ᵥ ·) ∘ WithLp.equiv 2 _`
pushes forward `multivariateGaussian 0 S` to `multivariateGaussian 0 1`. -/
theorem map_posDefInvSqrt_multivariateGaussian_zero {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S).map
      ((WithLp.equiv 2 (Fin N → ℝ)).symm ∘ (S.posDefInvSqrt *ᵥ ·) ∘
        (WithLp.equiv 2 (Fin N → ℝ))) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hmap_eq : ((WithLp.equiv 2 (Fin N → ℝ)).symm ∘ (S.posDefInvSqrt *ᵥ ·) ∘
      (WithLp.equiv 2 (Fin N → ℝ))) =
      fun x : EuclideanSpace ℝ (Fin N) ↦ S.posDefInvSqrt.toEuclideanLin x + 0 := by
    funext x
    rw [add_zero]
    ext i
    simp [Function.comp_apply, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin]
  rw [hmap_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS.posSemidef
    S.posDefInvSqrt 0]
  have hcov : S.posDefInvSqrt * S * S.posDefInvSqrtᵀ = 1 := by
    have hsym : S.posDefInvSqrtᵀ = S.posDefInvSqrt := hS.isSymm_posDefInvSqrt
    have hW : Matrix.IsWhiteningMatrix S S.posDefInvSqrt :=
      (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mpr
        (by rw [hsym, hS.posDefInvSqrt_mul_self])
    exact hW
  simp [hcov]

/-- Random-variable (`HasLaw`) form of whitening invariance for a centred multivariate Gaussian
vector: if `Z` has law `multivariateGaussian 0 S` with `S.PosDef`, then the whitened vector
`(WithLp.equiv 2 _).symm (S.posDefInvSqrt *ᵥ (WithLp.equiv 2 _ (Z ω)))` has standard Gaussian law
`multivariateGaussian 0 1`. -/
theorem hasLaw_posDefInvSqrt_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef)
    {Z : Ω → EuclideanSpace ℝ (Fin N)}
    (hZ : HasLaw Z (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) S) P) :
    HasLaw (fun ω ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm
        (S.posDefInvSqrt *ᵥ (WithLp.equiv 2 (Fin N → ℝ) (Z ω))))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ)) P := by
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm ∘ (S.posDefInvSqrt *ᵥ ·) ∘ (WithLp.equiv 2 (Fin N → ℝ))
  have hmeas : Measurable f := by
    have hmap_eq : f = fun x ↦ S.posDefInvSqrt.toEuclideanLin x := by
      funext x
      ext i
      simp [f, Function.comp_apply, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin]
    rw [hmap_eq]
    exact S.posDefInvSqrt.toEuclideanLin.continuous_of_finiteDimensional.measurable
  change HasLaw (f ∘ Z) _ P
  exact HasLaw.comp ⟨hmeas.aemeasurable, map_posDefInvSqrt_multivariateGaussian_zero hS⟩ hZ

end MahalanobisAndWhitening

end PaperLib.ProbabilityTheory
