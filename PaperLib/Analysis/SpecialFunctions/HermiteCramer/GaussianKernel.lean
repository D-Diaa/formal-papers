module

public import PaperLib.Analysis.SpecialFunctions.HermiteCramer.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Scaled Gaussian Kernel Mercer Diagonalization on `ℝ` and `ℝ^d`

Building on Cramér's Hermite bound (`PaperLib.Analysis.SpecialFunctions.HermiteCramer.Basic`)
and Mehler's bilinear formula, this module develops the explicit Mercer diagonalization of the
Gaussian kernel `exp (-ξ * (x - y) ^ 2)` on `ℝ` and `ℝ^d` under the scaled Gaussian probability
measure `dP_c(x) = √(2 * c / π) exp (-2 * c * x ^ 2) dx`:

1. **1D scaled Gaussian Mercer diagonalization**: for `c, ξ > 0` and `γ = √(c ^ 2 + 2 * c * ξ)`,
   setting `A = c + ξ + γ`, `λ_k = √(2 * c / A) * (ξ / A) ^ k`, and
   `φ_k(x) = (π * γ / c) ^ (1 / 4) * exp (c * x ^ 2) * ψ_k(√(2 * γ) * x)`, we prove that `dP_c`
   is a Borel probability measure on `ℝ`, `(φ_k)` forms an orthonormal Hilbert basis of
   `Lp ℝ 2 P_c` with uniform local bound `(2 * γ / c) ^ (1 / 4) * exp (c * x ^ 2)`,
   `∑' k, λ_k * φ_k(x) * φ_k(y) = exp (-ξ * (x - y) ^ 2)`, and `(φ_k, λ_k)` diagonalize the
   Gaussian integral operator with trace `∑' k, λ_k = 1`.
2. **Multidimensional tensor Gaussian Mercer expansion**: on `Fin d → ℝ`, the product measure
   `P_c^⊗d`, tensor eigenvalues `∏ i, λ_{α i}`, and tensor eigenfunctions `∏ i, φ_{α i}(x_i)` form
   a Hilbert basis of `Lp ℝ 2 P_c^⊗d` diagonalizing `exp (-ξ * ∑ i, (x_i - y_i) ^ 2)`.

## Main declarations

* `Real.gaussianMeasureDensity`, `Real.gaussianProbMeasure`,
  `Real.isProbabilityMeasure_gaussianProbMeasure`: scaled Gaussian probability measure `dP_c`.
* `Real.gaussianSpectralParam`, `Real.gaussianEigenvalue`, `Real.gaussianEigenfunction`,
  `Real.gaussianEigenfunctionLp`, `Real.gaussianPiMeasure`, `Real.gaussianPiEigenvalue`,
  `Real.gaussianPiEigenfunction`: 1D and `d`-dimensional Gaussian eigenvalues, eigenfunctions, and
  product probability measure.
* `Real.tsum_gaussianEigenvalue_eq_one`, `Real.hasSum_gaussianKernel_eq`,
  `Real.abs_gaussianEigenfunction_le`, `Real.abs_gaussianEigenfunction_le_of_abs_le`,
  `Real.gaussianHilbertBasis`, `Real.integral_gaussianKernel_mul_gaussianEigenfunction`:
  1D Mercer expansion, Cramér–Hermite envelope bound, `L²(dP_c)` Hilbert basis, and integral
  eigenfunction equation.
* `Real.gaussianPiHilbertBasis`, `Real.summable_and_tsum_gaussianPiEigenvalue`,
  `Real.hasSum_gaussianPiKernel_eq`, `Real.integral_gaussianPiKernel_mul_gaussianPiEigenfunction`:
  `d`-dimensional tensor Gaussian Mercer diagonalization.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Real

/-! ### 1. Scaled Gaussian Probability Measure and 1D Mercer Diagonalization -/

section GaussianOneDim

/-- Density of the scaled Gaussian probability measure
`dP_c(x) = √(2 * c / π) exp (-2 * c * x ^ 2)`. -/
@[expose]
def gaussianMeasureDensity (c x : ℝ) : ℝ :=
  Real.sqrt (2 * c / Real.pi) * Real.exp (-2 * c * x ^ 2)

/-- Unfolding formula for `Real.gaussianMeasureDensity`. -/
theorem gaussianMeasureDensity_def (c x : ℝ) :
    gaussianMeasureDensity c x = Real.sqrt (2 * c / Real.pi) * Real.exp (-2 * c * x ^ 2) := rfl

@[simp, grind =]
theorem gaussianMeasureDensity_zero_left (x : ℝ) : gaussianMeasureDensity 0 x = 0 := by
  simp [gaussianMeasureDensity_def]

@[simp, grind =]
theorem gaussianMeasureDensity_zero_right (c : ℝ) :
    gaussianMeasureDensity c 0 = Real.sqrt (2 * c / Real.pi) := by
  simp [gaussianMeasureDensity_def]

/-- The scaled Gaussian Borel probability measure `dP_c` on `ℝ` (`c > 0`). -/
@[expose]
def gaussianProbMeasure (c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianMeasureDensity c x))

/-- Unfolding formula for `Real.gaussianProbMeasure`. -/
theorem gaussianProbMeasure_def (c : ℝ) :
    gaussianProbMeasure c =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianMeasureDensity c x)) := rfl

private lemma continuous_gaussianMeasureDensity (c : ℝ) :
    Continuous (gaussianMeasureDensity c) := by
  unfold gaussianMeasureDensity; fun_prop

private lemma gaussianMeasureDensity_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < gaussianMeasureDensity c x :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)

/-- Total integral `∫ x, gaussianMeasureDensity c x = 1` for `c > 0`. -/
theorem integral_gaussianMeasureDensity {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, gaussianMeasureDensity c x = 1 := by
  simp_rw [gaussianMeasureDensity_def, integral_const_mul]
  have hgauss : ∫ x : ℝ, Real.exp (-2 * c * x ^ 2) = Real.sqrt (Real.pi / (2 * c)) := by
    simpa [neg_mul] using integral_gaussian (2 * c)
  rw [hgauss, ← Real.sqrt_mul (by positivity)]
  have h1 : (2 * c / Real.pi) * (Real.pi / (2 * c)) = 1 := by
    field_simp [hc.ne', Real.pi_ne_zero]
  rw [h1, Real.sqrt_one]

/-- For `c > 0`, `Real.gaussianProbMeasure c` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussianProbMeasure {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (gaussianProbMeasure c) := by
  refine ⟨?_⟩
  rw [gaussianProbMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (gaussianMeasureDensity c) volume := by
    unfold gaussianMeasureDensity
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c)).congr
      (.of_forall fun x ↦ by dsimp only; rw [show -(2 * c) * x ^ 2 = -2 * c * x ^ 2 by ring]))
        |>.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ (gaussianMeasureDensity_pos hc x).le),
    integral_gaussianMeasureDensity hc, ENNReal.ofReal_one]

/-- Spectral parameter `γ = √(c ^ 2 + 2 * c * ξ)` for the Gaussian kernel `exp (-ξ * (x - y) ^ 2)`
under `dP_c`. -/
@[expose]
def gaussianSpectralParam (c ξ : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + 2 * c * ξ)

/-- Unfolding formula for `Real.gaussianSpectralParam`. -/
theorem gaussianSpectralParam_def (c ξ : ℝ) :
    gaussianSpectralParam c ξ = Real.sqrt (c ^ 2 + 2 * c * ξ) := rfl

@[simp, grind =]
theorem gaussianSpectralParam_zero_left (ξ : ℝ) : gaussianSpectralParam 0 ξ = 0 := by
  simp [gaussianSpectralParam_def]

/-- The `k`-th eigenvalue (`k : ℕ`, 0-indexed) of the Gaussian kernel operator on `L²(ℝ, dP_c)`:
`λ_k = √(2 * c / (c + ξ + γ)) * (ξ / (c + ξ + γ)) ^ k`. -/
@[expose]
def gaussianEigenvalue (c ξ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * c / (c + ξ + gaussianSpectralParam c ξ)) *
    (ξ / (c + ξ + gaussianSpectralParam c ξ)) ^ k

/-- Unfolding formula for `Real.gaussianEigenvalue`. -/
theorem gaussianEigenvalue_def (c ξ : ℝ) (k : ℕ) :
    gaussianEigenvalue c ξ k =
      Real.sqrt (2 * c / (c + ξ + gaussianSpectralParam c ξ)) *
        (ξ / (c + ξ + gaussianSpectralParam c ξ)) ^ k := rfl

@[simp, grind =]
theorem gaussianEigenvalue_zero (c ξ : ℝ) :
    gaussianEigenvalue c ξ 0 = Real.sqrt (2 * c / (c + ξ + gaussianSpectralParam c ξ)) := by
  simp [gaussianEigenvalue_def]

/-- The `k`-th normalized eigenfunction (`k : ℕ`, 0-indexed) of the Gaussian kernel operator on
`L²(ℝ, dP_c)`: `φ_k(x) = (π * γ / c) ^ (1 / 4) * exp (c * x ^ 2) * ψ_k(√(2 * γ) * x)`. -/
@[expose]
def gaussianEigenfunction (c ξ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
    TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)

/-- Unfolding formula for `Real.gaussianEigenfunction`. -/
theorem gaussianEigenfunction_def (c ξ : ℝ) (k : ℕ) (x : ℝ) :
    gaussianEigenfunction c ξ k x =
      (Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
        TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) := rfl

/-- Positivity of `Real.gaussianSpectralParam c ξ` for `c, ξ > 0`. -/
lemma gaussianSpectralParam_pos {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    0 < gaussianSpectralParam c ξ :=
  Real.sqrt_pos.2 (by positivity)

private lemma gaussianSpectralParam_gt {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    c < gaussianSpectralParam c ξ := by
  dsimp only [gaussianSpectralParam]
  exact Real.lt_sqrt_of_sq_lt (by linarith [mul_pos hc hξ])

private lemma gaussianSpectralParam_sq {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    gaussianSpectralParam c ξ ^ 2 = c ^ 2 + 2 * c * ξ :=
  Real.sq_sqrt (by positivity)

private lemma gaussian_algebraic_bridge {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    let γ := gaussianSpectralParam c ξ
    let A := c + ξ + γ
    (c + γ) ^ 2 = 2 * c * A ∧ (γ - c) / (γ + c) = ξ / A ∧
      0 < (γ - c) / (γ + c) ∧ (γ - c) / (γ + c) < 1 := by
  intro γ A
  have hγ : 0 < γ := gaussianSpectralParam_pos hc hξ
  have hcγ : c < γ := gaussianSpectralParam_gt hc hξ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hsq : γ ^ 2 = c ^ 2 + 2 * c * ξ := gaussianSpectralParam_sq hc hξ
  have hquad : (c + γ) ^ 2 = 2 * c * A := by
    dsimp only [A]
    rw [show (c + γ) ^ 2 = c ^ 2 + 2 * c * γ + γ ^ 2 by ring, hsq]
    ring
  have hw_eq : (γ - c) / (γ + c) = ξ / A := by
    have h1 : (γ - c) * A = ξ * (γ + c) := by
      have h2 : (γ - c) * (γ + c) = 2 * c * ξ := by linear_combination hsq
      have h3 : (γ + c) * ((γ - c) * A - ξ * (γ + c)) = 0 := by
        calc (γ + c) * ((γ - c) * A - ξ * (γ + c))
            = ((γ - c) * (γ + c)) * A - ξ * (c + γ) ^ 2 := by ring
          _ = (2 * c * ξ) * A - ξ * (2 * c * A) := by rw [h2, hquad]
          _ = 0 := by ring
      exact eq_of_sub_eq_zero ((mul_eq_zero.1 h3).resolve_left (by positivity))
    exact (div_eq_div_iff (by positivity) hA.ne').2 h1
  refine ⟨hquad, hw_eq, div_pos (sub_pos.2 hcγ) (by positivity), ?_⟩
  rw [div_lt_one (by positivity)]; linarith

/-- Positivity of `Real.gaussianEigenvalue c ξ k` for `c, ξ > 0`. -/
theorem gaussianEigenvalue_pos {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) :
    0 < gaussianEigenvalue c ξ k := by
  have hγ := gaussianSpectralParam_pos hc hξ
  unfold gaussianEigenvalue; positivity

/-- Antitonicity (geometric decay) of `Real.gaussianEigenvalue c ξ` for `c, ξ > 0`. -/
theorem antitone_gaussianEigenvalue {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    Antitone (gaussianEigenvalue c ξ) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  have hr_nn : 0 ≤ ξ / (c + ξ + gaussianSpectralParam c ξ) := by positivity
  have hr_le : ξ / (c + ξ + gaussianSpectralParam c ξ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  refine antitone_nat_of_succ_le fun k ↦ ?_
  unfold gaussianEigenvalue
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_nn k) hr_le

/-- Closed-form exponential decay identity
`gaussianEigenvalue c ξ k = √(2 * c / A) * exp (-k * log (A / ξ))`. -/
theorem gaussianEigenvalue_eq_exp {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) :
    gaussianEigenvalue c ξ k =
      Real.sqrt (2 * c / (c + ξ + gaussianSpectralParam c ξ)) *
        Real.exp (-(k : ℝ) * Real.log ((c + ξ + gaussianSpectralParam c ξ) / ξ)) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  set A := c + ξ + gaussianSpectralParam c ξ
  have hA : 0 < A := by positivity
  rw [gaussianEigenvalue]
  congr 1
  rw [show -(k : ℝ) * Real.log (A / ξ) = (k : ℕ) * (-Real.log (A / ξ)) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (div_pos hA hξ), inv_div]

/-- Summability of `Real.gaussianEigenvalue c ξ` for `c, ξ > 0`. -/
theorem summable_gaussianEigenvalue {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    Summable (gaussianEigenvalue c ξ) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  set A := c + ξ + gaussianSpectralParam c ξ
  have hr1 : ξ / A < 1 := (div_lt_one (by positivity)).2 (by dsimp only [A]; linarith)
  exact (summable_geometric_of_lt_one (by positivity) hr1).mul_left _

/-- Trace-one identity `∑' k, gaussianEigenvalue c ξ k = 1` for `c, ξ > 0`. -/
theorem tsum_gaussianEigenvalue_eq_one {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∑' k : ℕ, gaussianEigenvalue c ξ k = 1 := by
  have hγ := gaussianSpectralParam_pos hc hξ
  set A := c + ξ + gaussianSpectralParam c ξ
  have hA : 0 < A := by positivity
  have hr1 : ξ / A < 1 := (div_lt_one hA).2 (by dsimp only [A]; linarith)
  have hquad : (c + gaussianSpectralParam c ξ) ^ 2 = 2 * c * A :=
    (gaussian_algebraic_bridge hc hξ).1
  change ∑' k : ℕ, Real.sqrt (2 * c / A) * (ξ / A) ^ k = 1
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr1]
  have h1r : 1 - ξ / A = (c + gaussianSpectralParam c ξ) / A := by
    dsimp only [A]; field_simp [hA.ne']; ring
  rw [h1r, inv_div, Real.sqrt_div (by positivity)]
  have hnum : A * Real.sqrt (2 * c) = Real.sqrt A * (c + gaussianSpectralParam c ξ) := by
    have hsq :
        (A * Real.sqrt (2 * c)) ^ 2 = (Real.sqrt A * (c + gaussianSpectralParam c ξ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA.le, hquad]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  rw [div_mul_div_comm, mul_comm (Real.sqrt (2 * c)) A, hnum]
  exact div_self (by positivity)

/-- **Gaussian Mercer kernel expansion**: for `c, ξ > 0` and all `x, y : ℝ`,
`∑' k, gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x * gaussianEigenfunction c ξ k y`
converges unconditionally to `exp (-ξ * (x - y) ^ 2)`. -/
theorem hasSum_gaussianKernel_eq {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (x y : ℝ) :
    HasSum (fun k : ℕ ↦
        gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x * gaussianEigenfunction c ξ k y)
      (Real.exp (-ξ * (x - y) ^ 2)) := by
  set γ := gaussianSpectralParam c ξ
  set A := c + ξ + γ
  set w := (γ - c) / (γ + c)
  obtain ⟨hquad, hw_eq, _, hw1⟩ := gaussian_algebraic_bridge hc hξ
  have hγ : 0 < γ := gaussianSpectralParam_pos hc hξ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hγ_sq : γ ^ 2 = c ^ 2 + 2 * c * ξ := gaussianSpectralParam_sq hc hξ
  have hw_abs : |w| < 1 := abs_lt.2 ⟨by linarith [gaussianSpectralParam_gt hc hξ], hw1⟩
  have hmehler := Real.hasSum_hermiteFunction_bilinear hw_abs (Real.sqrt (2 * γ) * x)
    (Real.sqrt (2 * γ) * y)
  let pref : ℝ :=
    Real.sqrt (2 * c / A) * ((Real.pi * γ / c) ^ ((1 : ℝ) / 4)) ^ 2 *
      Real.exp (c * (x ^ 2 + y ^ 2))
  have hscale := hmehler.mul_left pref
  have hterm (k : ℕ) :
      gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x *
          gaussianEigenfunction c ξ k y =
        pref * (w ^ k * TauCeti.hermiteFunction k (Real.sqrt (2 * γ) * x) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * γ) * y)) := by
    unfold gaussianEigenvalue gaussianEigenfunction
    dsimp only [pref]
    rw [← hw_eq, show c * (x ^ 2 + y ^ 2) = c * x ^ 2 + c * y ^ 2 by ring, Real.exp_add]
    change Real.sqrt (2 * c / A) * w ^ k *
        ((Real.pi * γ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * γ) * x)) *
        ((Real.pi * γ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * y ^ 2) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * γ) * y)) = _
    ring
  have hrhs : pref * Real.mehlerKernel w (Real.sqrt (2 * γ) * x) (Real.sqrt (2 * γ) * y) =
      Real.exp (-ξ * (x - y) ^ 2) := by
    rw [Real.mehlerKernel_def]
    have h1w2 : 1 - w ^ 2 = 4 * c * γ / (γ + c) ^ 2 := by
      dsimp only [w]; field_simp [(by positivity : γ + c ≠ 0)]; ring
    have hpref_rpow : ((Real.pi * γ / c) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (Real.pi * γ / c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
    have hsqrt_prod :
        Real.sqrt (2 * c / A) * Real.sqrt (Real.pi * γ / c) *
          (1 / Real.sqrt (Real.pi * (1 - w ^ 2))) = 1 := by
      rw [h1w2, one_div, ← Real.sqrt_inv (Real.pi * (4 * c * γ / (γ + c) ^ 2)),
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have harg : (2 * c / A) * (Real.pi * γ / c) * (Real.pi * (4 * c * γ / (γ + c) ^ 2))⁻¹ =
          1 := by
        have hid : 2 * c * A = (γ + c) ^ 2 := by linarith [hquad]
        field_simp [hc.ne', hγ.ne', hA.ne', Real.pi_ne_zero, (by positivity : γ + c ≠ 0)]
        rw [← hid]; ring
      rw [harg, Real.sqrt_one]
    have hexp_eq :
        c * (x ^ 2 + y ^ 2) +
          -(((1 + w ^ 2) * ((Real.sqrt (2 * γ) * x) ^ 2 + (Real.sqrt (2 * γ) * y) ^ 2) -
            4 * w * (Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y)) / (2 * (1 - w ^ 2))) =
          -ξ * (x - y) ^ 2 := by
      have hs2γ : Real.sqrt (2 * γ) ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
      have hsq_xy : (Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y) = (2 * γ) * x * y := by
        calc (Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y)
            = Real.sqrt (2 * γ) ^ 2 * (x * y) := by ring
          _ = 2 * γ * (x * y) := by rw [hs2γ]
          _ = (2 * γ) * x * y := by ring
      rw [mul_pow, mul_pow, hs2γ,
        show 4 * w * (Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y) =
          4 * w * ((Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y)) by ring,
        hsq_xy]
      have hw_add_sq : 1 + w ^ 2 = 2 * (γ ^ 2 + c ^ 2) / (γ + c) ^ 2 := by
        dsimp only [w]; field_simp [(by positivity : γ + c ≠ 0)]; ring
      have hw_diff : w = (γ ^ 2 - c ^ 2) / (γ + c) ^ 2 := by
        dsimp only [w]; field_simp [(by positivity : γ + c ≠ 0)]; ring
      have hfrac : ((1 + w ^ 2) * (2 * γ * x ^ 2 + 2 * γ * y ^ 2) - 4 * w * (2 * γ * x * y)) /
            (2 * (1 - w ^ 2)) =
          ((γ ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2) - 2 * (γ ^ 2 - c ^ 2) * x * y) / (2 * c) := by
        rw [h1w2, hw_add_sq, hw_diff]
        field_simp [hc.ne', hγ.ne', (by positivity : γ + c ≠ 0)]; ring
      rw [hfrac]
      field_simp [hc.ne']
      rw [hγ_sq]
      ring
    calc
      pref * (1 / Real.sqrt (Real.pi * (1 - w ^ 2)) *
          Real.exp (-(((1 + w ^ 2) * ((Real.sqrt (2 * γ) * x) ^ 2 +
            (Real.sqrt (2 * γ) * y) ^ 2) - 4 * w * (Real.sqrt (2 * γ) * x) *
            (Real.sqrt (2 * γ) * y)) / (2 * (1 - w ^ 2)))))
        = (Real.sqrt (2 * c / A) * Real.sqrt (Real.pi * γ / c) *
            (1 / Real.sqrt (Real.pi * (1 - w ^ 2)))) *
            (Real.exp (c * (x ^ 2 + y ^ 2)) * Real.exp
              (-(((1 + w ^ 2) * ((Real.sqrt (2 * γ) * x) ^ 2 + (Real.sqrt (2 * γ) * y) ^ 2) -
                4 * w * (Real.sqrt (2 * γ) * x) * (Real.sqrt (2 * γ) * y)) /
                (2 * (1 - w ^ 2))))) := by
            dsimp only [pref]; rw [hpref_rpow]; ring
      _ = 1 * Real.exp (-ξ * (x - y) ^ 2) := by rw [hsqrt_prod, ← Real.exp_add, hexp_eq]
      _ = Real.exp (-ξ * (x - y) ^ 2) := one_mul _
  rw [hrhs] at hscale
  exact hscale.congr_fun hterm

lemma continuous_gaussianEigenfunction (c ξ : ℝ) (k : ℕ) :
    Continuous (gaussianEigenfunction c ξ k) := by
  unfold gaussianEigenfunction
  exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
    |>.mul ((TauCeti.continuous_hermiteFunction k).comp (continuous_const.mul continuous_id))

/-- **Cramér–Hermite pointwise bound for Gaussian eigenfunctions**: for `c, ξ > 0`, every `k : ℕ`,
and `x : ℝ`,
`|gaussianEigenfunction c ξ k x| ≤ (2 * γ / c) ^ (1 / 4) * exp (c * x ^ 2)`. -/
theorem abs_gaussianEigenfunction_le {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) (x : ℝ) :
    |gaussianEigenfunction c ξ k x| ≤
      (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  unfold gaussianEigenfunction
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_pos (Real.exp_pos _)]
  have hcr := Real.abs_hermiteFunction_le k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)
  calc (Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
        |TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)|
      ≤ (Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
          (2 / Real.pi) ^ ((1 : ℝ) / 4) := by gcongr
    _ = ((Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) *
          (2 / Real.pi) ^ ((1 : ℝ) / 4)) * Real.exp (c * x ^ 2) := by ring
    _ = (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; field_simp [Real.pi_ne_zero]

/-- Uniform bound on compact symmetric intervals `[-R, R]` (`|x| ≤ R`):
`|gaussianEigenfunction c ξ k x| ≤ (2 * γ / c) ^ (1 / 4) * exp (c * R ^ 2)`. -/
theorem abs_gaussianEigenfunction_le_of_abs_le {c ξ R : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (k : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    |gaussianEigenfunction c ξ k x| ≤
      (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * R ^ 2) := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hγ := gaussianSpectralParam_pos hc hξ
  calc
    |gaussianEigenfunction c ξ k x|
      ≤ (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) :=
        abs_gaussianEigenfunction_le hc hξ k x
    _ ≤ (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * R ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx2 hc.le))
          (Real.rpow_nonneg (by positivity) _)

private lemma sqrt_gaussianMeasureDensity {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.sqrt (gaussianMeasureDensity c x) =
      (2 * c / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-c * x ^ 2) := by
  have hsq : Real.sqrt (gaussianMeasureDensity c x) ^ 2 =
      ((2 * c / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-c * x ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (gaussianMeasureDensity_pos hc x).le, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.exp_nat_mul]
    dsimp only [gaussianMeasureDensity]; congr 2; ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq

private lemma gaussianEigenfunction_mul_sqrt_density {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (k : ℕ) (x : ℝ) :
    gaussianEigenfunction c ξ k x * Real.sqrt (gaussianMeasureDensity c x) =
      Real.sqrt (Real.sqrt (2 * gaussianSpectralParam c ξ)) *
        TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  rw [sqrt_gaussianMeasureDensity hc x]
  unfold gaussianEigenfunction
  have hpre : (Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) *
      (2 * c / Real.pi) ^ ((1 : ℝ) / 4) =
      Real.sqrt (Real.sqrt (2 * gaussianSpectralParam c ξ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (Real.pi * gaussianSpectralParam c ξ / c) * (2 * c / Real.pi) =
        2 * gaussianSpectralParam c ξ by field_simp [hc.ne', Real.pi_ne_zero],
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  have hexp : Real.exp (c * x ^ 2) * Real.exp (-c * x ^ 2) = 1 := by
    rw [← Real.exp_add, show c * x ^ 2 + -c * x ^ 2 = 0 by ring, Real.exp_zero]
  calc ((Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)) *
        ((2 * c / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-c * x ^ 2))
      = ((Real.pi * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) *
          (2 * c / Real.pi) ^ ((1 : ℝ) / 4)) * (Real.exp (c * x ^ 2) * Real.exp (-c * x ^ 2)) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) := by ring
    _ = Real.sqrt (Real.sqrt (2 * gaussianSpectralParam c ξ)) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) := by
        rw [hpre, hexp, mul_one]

private lemma prod_gaussianEigenfunction_mul_density {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (m k : ℕ) (x : ℝ) :
    gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x * gaussianMeasureDensity c x =
      Real.sqrt (2 * gaussianSpectralParam c ξ) *
        (TauCeti.hermiteFunction m (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) *
          TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)) := by
  have h1 := gaussianEigenfunction_mul_sqrt_density hc hξ m x
  have h2 := gaussianEigenfunction_mul_sqrt_density hc hξ k x
  have hγ := gaussianSpectralParam_pos hc hξ
  calc gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x * gaussianMeasureDensity c x
      = (gaussianEigenfunction c ξ m x * Real.sqrt (gaussianMeasureDensity c x)) *
          (gaussianEigenfunction c ξ k x * Real.sqrt (gaussianMeasureDensity c x)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (gaussianMeasureDensity_pos hc x).le]
    _ = (Real.sqrt (Real.sqrt (2 * gaussianSpectralParam c ξ)) *
          Real.sqrt (Real.sqrt (2 * gaussianSpectralParam c ξ))) *
          (TauCeti.hermiteFunction m (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) *
            TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)) := by
        rw [h1, h2]; ring
    _ = Real.sqrt (2 * gaussianSpectralParam c ξ) *
          (TauCeti.hermiteFunction m (Real.sqrt (2 * gaussianSpectralParam c ξ) * x) *
            TauCeti.hermiteFunction k (Real.sqrt (2 * gaussianSpectralParam c ξ) * x)) := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]

private lemma integrable_gaussianEigenfunction_mul {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (m k : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x)
      (gaussianProbMeasure c) := by
  have hγ := gaussianSpectralParam_pos hc hξ
  set s := Real.sqrt (2 * gaussianSpectralParam c ξ)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hint_vol : Integrable (fun u : ℝ ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction k u)
      volume := by
    have hmem := (Lp.memLp (TauCeti.hermiteHilbertBasis ℝ m)).integrable_mul
      (Lp.memLp (TauCeti.hermiteHilbertBasis ℝ k))
    refine hmem.congr ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) m,
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) k] with u hu₁ hu₂
    simp only [TauCeti.coe_hermiteHilbertBasis, Pi.mul_apply, hu₁, hu₂, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hint_sc : Integrable
      (fun x : ℝ ↦ s * (TauCeti.hermiteFunction m (s * x) * TauCeti.hermiteFunction k (s * x)))
      volume :=
    (hint_vol.comp_mul_left' hs).const_mul s
  rw [gaussianProbMeasure_def, integrable_withDensity_iff
    (continuous_gaussianMeasureDensity c).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hint_sc.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianMeasureDensity_pos hc x).le,
    prod_gaussianEigenfunction_mul_density hc hξ m k x]

lemma integral_gaussianEigenfunction_mul {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (m k : ℕ) :
    ∫ x : ℝ, gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x
      ∂(gaussianProbMeasure c) = if m = k then 1 else 0 := by
  have hγ := gaussianSpectralParam_pos hc hξ
  set s := Real.sqrt (2 * gaussianSpectralParam c ξ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  rw [gaussianProbMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (continuous_gaussianMeasureDensity c).measurable.ennreal_ofReal
    (.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun x : ℝ ↦
      (ENNReal.ofReal (gaussianMeasureDensity c x)).toReal •
        (gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x)) =
      fun x ↦ s * (TauCeti.hermiteFunction m (s * x) * TauCeti.hermiteFunction k (s * x)) := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianMeasureDensity_pos hc x).le, mul_comm,
      prod_gaussianEigenfunction_mul_density hc hξ m k x]
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction k u) s,
    smul_eq_mul, abs_inv, abs_of_pos hs_pos, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hinner : ∫ u : ℝ, TauCeti.hermiteFunction m u * TauCeti.hermiteFunction k u =
      inner ℝ (TauCeti.hermiteFunctionLp ℝ m) (TauCeti.hermiteFunctionLp ℝ k) := by
    rw [L2.inner_def]
    symm; refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) m,
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) k] with u hu₁ hu₂
    rw [hu₁, hu₂]; simp [mul_comm]
  rw [hinner, TauCeti.inner_hermiteFunctionLp]

/-- `Real.gaussianEigenfunction c ξ k` as an `L²(dP_c)` vector (`c, ξ > 0`). -/
def gaussianEigenfunctionLp {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) :
    Lp ℝ 2 (gaussianProbMeasure c) :=
  MemLp.toLp (gaussianEigenfunction c ξ k) <| by
    rw [memLp_two_iff_integrable_sq
      (continuous_gaussianEigenfunction c ξ k).aestronglyMeasurable]
    simpa only [sq] using integrable_gaussianEigenfunction_mul hc hξ k k

lemma coeFn_gaussianEigenfunctionLp {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) :
    ⇑(gaussianEigenfunctionLp hc hξ k) =ᵐ[gaussianProbMeasure c] gaussianEigenfunction c ξ k :=
  MemLp.coeFn_toLp _

/-- **Orthonormal Hilbert basis of scaled Gaussian eigenfunctions on `L²(ℝ, dP_c)`**
(`c, ξ > 0`). -/
def gaussianHilbertBasis {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianProbMeasure c)) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := gaussianEigenfunctionLp hc hξ)
    (by
      rw [orthonormal_iff_ite]
      intro m k
      rw [L2.inner_def]
      have hcongr : ∫ x, ⟪(gaussianEigenfunctionLp hc hξ m) x,
          (gaussianEigenfunctionLp hc hξ k) x⟫_ℝ ∂(gaussianProbMeasure c) =
          ∫ x, gaussianEigenfunction c ξ m x * gaussianEigenfunction c ξ k x
            ∂(gaussianProbMeasure c) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_gaussianEigenfunctionLp hc hξ m,
          coeFn_gaussianEigenfunctionLp hc hξ k] with x hm hk
        rw [hm, hk, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hcongr, integral_gaussianEigenfunction_mul hc hξ m k])
    (by
      refine (Submodule.eq_bot_iff _).2 fun g hg ↦ ?_
      rw [Submodule.mem_orthogonal] at hg
      have hγ := gaussianSpectralParam_pos hc hξ
      set s := Real.sqrt (2 * gaussianSpectralParam c ξ)
      have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
      let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable g).aemeasurable.mk g
      have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).aemeasurable.measurable_mk
      have hg₀_ae : g =ᵐ[gaussianProbMeasure c] g₀ :=
        (Lp.aestronglyMeasurable g).aemeasurable.ae_eq_mk
      let w : ℝ → ℝ := fun u ↦
        (Real.sqrt s)⁻¹ * (g₀ (u / s) * Real.sqrt (gaussianMeasureDensity c (u / s)))
      have hw_meas : Measurable w :=
        measurable_const.mul ((hg₀_meas.comp (measurable_id.div_const s)).mul
          ((continuous_gaussianMeasureDensity c).sqrt.measurable.comp
            (measurable_id.div_const s)))
      have hw_mem : MemLp w 2 volume := by
        have hg_sq : Integrable (fun x : ℝ ↦ g x ^ 2) (gaussianProbMeasure c) := by
          simpa only [sq] using (Lp.memLp g).integrable_sq
        have hg₀_sq : Integrable (fun x : ℝ ↦ g₀ x ^ 2) (gaussianProbMeasure c) :=
          hg_sq.congr (hg₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
        rw [gaussianProbMeasure_def, integrable_withDensity_iff
          (continuous_gaussianMeasureDensity c).measurable.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg₀_sq
        have hg_vol : Integrable (fun x : ℝ ↦ g₀ x ^ 2 * gaussianMeasureDensity c x) volume :=
          hg₀_sq.congr (.of_forall fun x ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (gaussianMeasureDensity_pos hc x).le])
        rw [memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable]
        have hcomp := hg_vol.comp_mul_left' (inv_ne_zero hs_pos.ne')
        refine (hcomp.const_mul s⁻¹).congr (.of_forall fun u ↦ ?_)
        dsimp only [w]
        rw [div_eq_inv_mul, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs_pos.le,
          Real.sq_sqrt (gaussianMeasureDensity_pos hc _).le]
      let h : Lp ℝ 2 volume := hw_mem.toLp w
      have hcoord (k : ℕ) : inner ℝ (TauCeti.hermiteHilbertBasis ℝ k) h = 0 := by
        rw [L2.inner_def, TauCeti.coe_hermiteHilbertBasis]
        have hprod_int : ∫ u : ℝ, ⟪(TauCeti.hermiteFunctionLp ℝ k) u, h u⟫_ℝ =
            ∫ u : ℝ, TauCeti.hermiteFunction k u * w u := by
          refine integral_congr_ae ?_
          filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) k, hw_mem.coeFn_toLp] with
            u hψ hh
          rw [hψ, hh, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
        have hcomp_s :=
          Measure.integral_comp_mul_left (fun u ↦ TauCeti.hermiteFunction k u * w u) s
        simp only [smul_eq_mul, abs_inv, abs_of_pos hs_pos] at hcomp_s
        have hmul_s : ∫ u : ℝ, TauCeti.hermiteFunction k u * w u =
            ∫ x : ℝ, s * (TauCeti.hermiteFunction k (s * x) * w (s * x)) := by
          rw [integral_const_mul, hcomp_s, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
        rw [hprod_int, hmul_s]
        have hx_eq : (fun x : ℝ ↦ s * (TauCeti.hermiteFunction k (s * x) * w (s * x))) =
            fun x ↦ gaussianEigenfunction c ξ k x * g₀ x * gaussianMeasureDensity c x := by
          ext x; dsimp only [w]
          rw [mul_div_cancel_left₀ x hs_pos.ne']
          have hs_sq : s * (Real.sqrt s)⁻¹ = Real.sqrt s := by
            have h1 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
            calc s * (Real.sqrt s)⁻¹ = (Real.sqrt s * Real.sqrt s) * (Real.sqrt s)⁻¹ := by
                  rw [h1]
              _ = Real.sqrt s * (Real.sqrt s * (Real.sqrt s)⁻¹) := mul_assoc _ _ _
              _ = Real.sqrt s := by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hs_pos).ne', mul_one]
          have hdens_sq : Real.sqrt (gaussianMeasureDensity c x) *
              Real.sqrt (gaussianMeasureDensity c x) = gaussianMeasureDensity c x :=
            Real.mul_self_sqrt (gaussianMeasureDensity_pos hc x).le
          calc s * (TauCeti.hermiteFunction k (s * x) *
                ((Real.sqrt s)⁻¹ * (g₀ x * Real.sqrt (gaussianMeasureDensity c x))))
              = ((s * (Real.sqrt s)⁻¹) * TauCeti.hermiteFunction k (s * x)) *
                  g₀ x * Real.sqrt (gaussianMeasureDensity c x) := by ring
            _ = (gaussianEigenfunction c ξ k x * Real.sqrt (gaussianMeasureDensity c x)) *
                  g₀ x * Real.sqrt (gaussianMeasureDensity c x) := by
                rw [hs_sq, ← gaussianEigenfunction_mul_sqrt_density hc hξ k x]
            _ = gaussianEigenfunction c ξ k x * g₀ x *
                  (Real.sqrt (gaussianMeasureDensity c x) *
                    Real.sqrt (gaussianMeasureDensity c x)) := by ring
            _ = gaussianEigenfunction c ξ k x * g₀ x * gaussianMeasureDensity c x := by
                rw [hdens_sq]
        have hg_orth := hg _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [L2.inner_def] at hg_orth
        have hg_orth0 :
            ∫ x, gaussianEigenfunction c ξ k x * g₀ x ∂(gaussianProbMeasure c) = 0 := by
          rw [← hg_orth]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_gaussianEigenfunctionLp hc hξ k, hg₀_ae] with x hφ hgx
          rw [RCLike.inner_apply, conj_trivial, hφ, hgx, mul_comm]
        rw [gaussianProbMeasure_def, integral_withDensity_eq_integral_toReal_smul
          (continuous_gaussianMeasureDensity c).measurable.ennreal_ofReal
          (.of_forall fun x ↦ ENNReal.ofReal_lt_top)] at hg_orth0
        have hg_congr :
            ∫ x, (ENNReal.ofReal (gaussianMeasureDensity c x)).toReal •
              (gaussianEigenfunction c ξ k x * g₀ x) =
            ∫ x, gaussianEigenfunction c ξ k x * g₀ x * gaussianMeasureDensity c x := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianMeasureDensity_pos hc x).le]
          ring
        rw [hx_eq, ← hg_congr]; exact hg_orth0
      have hh0 : h = 0 := (TauCeti.hermiteHilbertBasis ℝ).repr.injective <| by
        rw [map_zero]; ext k; rw [(TauCeti.hermiteHilbertBasis ℝ).repr_apply_apply]
        simpa using hcoord k
      have hw0 : w =ᵐ[volume] 0 := by
        filter_upwards [hw_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with u hu hz
        have := congrArg (fun fn : Lp ℝ 2 volume ↦ fn u) hh0
        rw [hu, hz, Pi.zero_apply] at this; exact this
      have hg₀_zero : g₀ =ᵐ[volume] 0 := by
        have hqmp_s : QuasiMeasurePreserving (fun x : ℝ ↦ s * x) volume volume :=
          ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun S hS_meas hS ↦ by
            rw [Measure.map_apply (by fun_prop) hS_meas, Real.volume_preimage_mul_left hs_pos.ne',
              hS, mul_zero]⟩
        have hw_sx := hqmp_s.tendsto_ae.eventually hw0
        filter_upwards [hw_sx] with x hwx
        dsimp only [w, Pi.zero_apply] at hwx
        rw [mul_div_cancel_left₀ x hs_pos.ne'] at hwx
        have h1 : (Real.sqrt s)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hs_pos).ne'
        have h2 : Real.sqrt (gaussianMeasureDensity c x) ≠ 0 :=
          (Real.sqrt_pos.2 (gaussianMeasureDensity_pos hc x)).ne'
        exact ((mul_eq_zero.1 ((mul_eq_zero.1 hwx).resolve_left h1)).resolve_right h2)
      refine Lp.ext ?_
      filter_upwards [hg₀_ae, withDensity_absolutelyContinuous volume _ hg₀_zero,
        Lp.coeFn_zero ℝ 2 (gaussianProbMeasure c)] with x hx1 hx2 hz
      rw [hx1, hx2, hz])

@[simp, grind =]
lemma coe_gaussianHilbertBasis {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (k : ℕ) :
    gaussianHilbertBasis hc hξ k = gaussianEigenfunctionLp hc hξ k := by
  simp [gaussianHilbertBasis]

/-- **Eigenfunction integral equation for the 1D scaled Gaussian kernel**: for `c, ξ > 0`, `k : ℕ`,
and `x : ℝ`,
`∫ y, exp (-ξ * (x - y) ^ 2) * φ_k(y) dP_c(y) = λ_k * φ_k(x)`. -/
theorem integral_gaussianKernel_mul_gaussianEigenfunction {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (k : ℕ) (x : ℝ) :
    ∫ y : ℝ, Real.exp (-ξ * (x - y) ^ 2) * gaussianEigenfunction c ξ k y
      ∂(gaussianProbMeasure c) =
      gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x := by
  let term : ℕ → ℝ → ℝ := fun m y ↦
    (gaussianEigenvalue c ξ m * gaussianEigenfunction c ξ m x) *
      (gaussianEigenfunction c ξ m y * gaussianEigenfunction c ξ k y)
  have hterm_int (m : ℕ) : Integrable (term m) (gaussianProbMeasure c) :=
    (integrable_gaussianEigenfunction_mul hc hξ m k).const_mul _
  let C : ℝ :=
    (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x ^ 2)
  have hnorm_le (m : ℕ) :
      ∫ y : ℝ, ‖term m y‖ ∂(gaussianProbMeasure c) ≤ C * gaussianEigenvalue c ξ m := by
    have hpt (y : ℝ) : ‖term m y‖ =
        (gaussianEigenvalue c ξ m * |gaussianEigenfunction c ξ m x|) *
          (|gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y|) := by
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (gaussianEigenvalue_pos hc hξ m)]
    have ham (y : ℝ) :
        |gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y| ≤
          (gaussianEigenfunction c ξ m y ^ 2 + gaussianEigenfunction c ξ k y ^ 2) / 2 := by
      rw [← sq_abs (gaussianEigenfunction c ξ m y), ← sq_abs (gaussianEigenfunction c ξ k y)]
      nlinarith [sq_nonneg (|gaussianEigenfunction c ξ m y| - |gaussianEigenfunction c ξ k y|)]
    have hint_m := integrable_gaussianEigenfunction_mul hc hξ m m
    have hint_k := integrable_gaussianEigenfunction_mul hc hξ k k
    have hint_abs : Integrable
        (fun y : ℝ ↦ |gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y|)
        (gaussianProbMeasure c) := by
      simpa only [← abs_mul] using (integrable_gaussianEigenfunction_mul hc hξ m k).abs
    have hint_half : Integrable
        (fun y : ℝ ↦ (gaussianEigenfunction c ξ m y ^ 2 + gaussianEigenfunction c ξ k y ^ 2) / 2)
        (gaussianProbMeasure c) :=
      ((hint_m.congr (.of_forall fun y ↦ (sq _).symm)).add
        (hint_k.congr (.of_forall fun y ↦ (sq _).symm))).div_const 2
    have hint_prod_le :
        ∫ y : ℝ, |gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y|
          ∂(gaussianProbMeasure c) ≤ 1 := by
      calc ∫ y : ℝ, |gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y|
              ∂(gaussianProbMeasure c)
          ≤ ∫ y : ℝ, (gaussianEigenfunction c ξ m y ^ 2 + gaussianEigenfunction c ξ k y ^ 2) / 2
              ∂(gaussianProbMeasure c) := integral_mono hint_abs hint_half ham
        _ = (∫ y : ℝ, gaussianEigenfunction c ξ m y ^ 2 ∂(gaussianProbMeasure c) +
              ∫ y : ℝ, gaussianEigenfunction c ξ k y ^ 2 ∂(gaussianProbMeasure c)) / 2 := by
            rw [integral_div, integral_add (hint_m.congr (.of_forall fun y ↦ (sq _).symm))
              (hint_k.congr (.of_forall fun y ↦ (sq _).symm))]
        _ = (1 + 1) / 2 := by
            simp_rw [sq]
            rw [integral_gaussianEigenfunction_mul hc hξ m m,
              integral_gaussianEigenfunction_mul hc hξ k k]
            simp
        _ = 1 := by norm_num
    simp_rw [hpt, integral_const_mul]
    calc (gaussianEigenvalue c ξ m * |gaussianEigenfunction c ξ m x|) *
          ∫ y : ℝ, |gaussianEigenfunction c ξ m y| * |gaussianEigenfunction c ξ k y|
            ∂(gaussianProbMeasure c)
        ≤ (gaussianEigenvalue c ξ m * |gaussianEigenfunction c ξ m x|) * 1 :=
          mul_le_mul_of_nonneg_left hint_prod_le
            (mul_nonneg (gaussianEigenvalue_pos hc hξ m).le (abs_nonneg _))
      _ = gaussianEigenvalue c ξ m * |gaussianEigenfunction c ξ m x| := mul_one _
      _ ≤ gaussianEigenvalue c ξ m * C :=
          mul_le_mul_of_nonneg_left (abs_gaussianEigenfunction_le hc hξ m x)
            (gaussianEigenvalue_pos hc hξ m).le
      _ = C * gaussianEigenvalue c ξ m := mul_comm _ _
  have hnorm_sum : Summable fun m : ℕ ↦ ∫ y : ℝ, ‖term m y‖ ∂(gaussianProbMeasure c) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      ((summable_gaussianEigenvalue hc hξ).mul_left C)
  have hhas := hasSum_integral_of_summable_integral_norm hterm_int hnorm_sum
  have hpt_sum (y : ℝ) :
      Real.exp (-ξ * (x - y) ^ 2) * gaussianEigenfunction c ξ k y = ∑' m : ℕ, term m y := by
    have hs := ((hasSum_gaussianKernel_eq hc hξ x y).mul_right
      (gaussianEigenfunction c ξ k y)).tsum_eq
    rw [← hs]
    refine tsum_congr fun m ↦ ?_
    dsimp only [term]; ring
  simp_rw [hpt_sum]
  have heach (m : ℕ) : ∫ y : ℝ, term m y ∂(gaussianProbMeasure c) =
      if m = k then gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x else 0 := by
    dsimp only [term]
    rw [integral_const_mul, integral_gaussianEigenfunction_mul hc hξ m k]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]
  have hhas_ite : HasSum (fun m : ℕ ↦ ∫ y : ℝ, term m y ∂(gaussianProbMeasure c))
      (gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x) :=
    (hasSum_ite_eq k (gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k x)).congr_fun
      fun m ↦ (heach m).trans (by simp [eq_comm])
  exact hhas.unique hhas_ite

end GaussianOneDim

/-! ### 2. Multidimensional Tensor Gaussian Diagonalization on `ℝ^d` -/

section GaussianMultiDim

/-- Product scaled Gaussian probability measure `P_c^⊗d` on `Fin d → ℝ`. -/
@[expose]
def gaussianPiMeasure (c : ℝ) (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianProbMeasure c

/-- Unfolding formula for `Real.gaussianPiMeasure`. -/
theorem gaussianPiMeasure_def (c : ℝ) (d : ℕ) :
    gaussianPiMeasure c d = Measure.pi fun _ : Fin d ↦ gaussianProbMeasure c := rfl

/-- For `c > 0`, `Real.gaussianPiMeasure c d` is a Borel probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_gaussianPiMeasure {c : ℝ} (hc : 0 < c) (d : ℕ) :
    IsProbabilityMeasure (gaussianPiMeasure c d) := by
  have : IsProbabilityMeasure (gaussianProbMeasure c) := isProbabilityMeasure_gaussianProbMeasure hc
  dsimp only [gaussianPiMeasure]; infer_instance

/-- Multi-index eigenvalue `∏ i, λ_{α i}` of the `d`-dimensional Gaussian kernel on
`L²(ℝ^d, P_c^⊗d)`. -/
@[expose]
def gaussianPiEigenvalue (c ξ : ℝ) {d : ℕ} (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, gaussianEigenvalue c ξ (α i)

/-- Unfolding formula for `Real.gaussianPiEigenvalue`. -/
theorem gaussianPiEigenvalue_def (c ξ : ℝ) {d : ℕ} (α : Fin d → ℕ) :
    gaussianPiEigenvalue c ξ α = ∏ i : Fin d, gaussianEigenvalue c ξ (α i) := rfl

@[simp, grind =]
theorem gaussianPiEigenvalue_fin_zero (c ξ : ℝ) (α : Fin 0 → ℕ) :
    gaussianPiEigenvalue c ξ α = 1 := by
  simp [gaussianPiEigenvalue_def]

/-- Multi-index eigenfunction `x ↦ ∏ i, φ_{α i}(x i)` of the `d`-dimensional Gaussian kernel on
`L²(ℝ^d, P_c^⊗d)`. -/
@[expose]
def gaussianPiEigenfunction (c ξ : ℝ) {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussianEigenfunction c ξ (α i) (x i)

/-- Unfolding formula for `Real.gaussianPiEigenfunction`. -/
theorem gaussianPiEigenfunction_def (c ξ : ℝ) {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    gaussianPiEigenfunction c ξ α x = ∏ i : Fin d, gaussianEigenfunction c ξ (α i) (x i) := rfl

@[simp, grind =]
theorem gaussianPiEigenfunction_fin_zero (c ξ : ℝ) (α : Fin 0 → ℕ) (x : Fin 0 → ℝ) :
    gaussianPiEigenfunction c ξ α x = 1 := by
  simp [gaussianPiEigenfunction_def]

/-- **Orthonormal Hilbert basis of tensor Gaussian eigenfunctions on `L²(ℝ^d, P_c^⊗d)`**
(`c, ξ > 0`). -/
def gaussianPiHilbertBasis {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (gaussianPiMeasure c d)) :=
  have : IsProbabilityMeasure (gaussianProbMeasure c) :=
    isProbabilityMeasure_gaussianProbMeasure hc
  TauCeti.piHilbertBasis fun _ : Fin d ↦ gaussianHilbertBasis hc hξ

lemma coeFn_gaussianPiHilbertBasis {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) {d : ℕ}
    (α : Fin d → ℕ) :
    ⇑(gaussianPiHilbertBasis hc hξ d α) =ᵐ[gaussianPiMeasure c d]
      gaussianPiEigenfunction c ξ α := by
  have : IsProbabilityMeasure (gaussianProbMeasure c) :=
    isProbabilityMeasure_gaussianProbMeasure hc
  have hcoord (i : Fin d) :
      ∀ᵐ x : Fin d → ℝ ∂(gaussianPiMeasure c d),
        gaussianHilbertBasis hc hξ (α i) (x i) = gaussianEigenfunction c ξ (α i) (x i) := by
    have h1 : ⇑(gaussianHilbertBasis hc hξ (α i)) =ᵐ[gaussianProbMeasure c]
        gaussianEigenfunction c ξ (α i) := by
      rw [coe_gaussianHilbertBasis hc hξ (α i)]
      exact coeFn_gaussianEigenfunctionLp hc hξ (α i)
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin d ↦ gaussianProbMeasure c) (i := i)).eventually h1
  have hpi :
      ⇑(gaussianPiHilbertBasis hc hξ d α) =ᵐ[gaussianPiMeasure c d]
        fun x ↦ ∏ i : Fin d, (gaussianHilbertBasis hc hξ (α i)) (x i) :=
    TauCeti.coeFn_piHilbertBasis (fun _ : Fin d ↦ gaussianHilbertBasis hc hξ) α
  filter_upwards [hpi, ae_all_iff.2 hcoord] with x hx hall
  rw [hx]; exact Finset.prod_congr rfl fun i _ ↦ hall i

private lemma summable_norm_and_tsum_prod_fin {d : ℕ} (f : Fin d → ℕ → ℝ)
    (hf : ∀ i : Fin d, Summable fun n : ℕ ↦ ‖f i n‖) :
    Summable (fun α : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (α i)‖) ∧
      ∑' α : Fin d → ℕ, (∏ i : Fin d, f i (α i)) = ∏ i : Fin d, ∑' n : ℕ, f i n := by
  induction d with
  | zero =>
    refine ⟨(hasSum_unique _).summable, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (hasSum_unique _).tsum_eq
  | succ d ih =>
    let eqv : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun α ↦ (α 0, fun i ↦ α i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun α ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
    have heqv_fst (α : Fin (d + 1) → ℕ) : (eqv α).1 = α 0 := rfl
    have heqv_snd (α : Fin (d + 1) → ℕ) (i : Fin d) : (eqv α).2 i = α i.succ := rfl
    have hih := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hnorm_prod :
        Summable fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)‖ := by
      have hsm := summable_mul_of_summable_norm ((hf 0).norm) hih.1.norm
      refine hsm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      simpa only [norm_norm] using norm_mul_le (f 0 p.1) (∏ i, f i.succ (p.2 i))
    have hrew_norm :
        (fun α : Fin (d + 1) → ℕ ↦ ‖∏ i : Fin (d + 1), f i (α i)‖) =
          (fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)‖) ∘ eqv := by
      ext α; simp only [Function.comp_apply, Fin.prod_univ_succ, heqv_fst, heqv_snd]
    refine ⟨?_, ?_⟩
    · rw [hrew_norm, eqv.summable_iff]; exact hnorm_prod
    · have htsum_eq :
          (∑' α : Fin (d + 1) → ℕ, ∏ i : Fin (d + 1), f i (α i)) =
            ∑' p : ℕ × (Fin d → ℕ), (f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) := by
        rw [← eqv.tsum_eq]
        exact tsum_congr fun α ↦ by simp only [Fin.prod_univ_succ, heqv_fst, heqv_snd]
      rw [htsum_eq, ← tsum_mul_tsum_of_summable_norm (hf 0) hih.1, hih.2, Fin.prod_univ_succ]

/-- Summability and trace-one identity for the `d`-dimensional Gaussian eigenvalue family. -/
theorem summable_and_tsum_gaussianPiEigenvalue {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (d : ℕ) :
    Summable (gaussianPiEigenvalue c ξ (d := d)) ∧
      ∑' α : Fin d → ℕ, gaussianPiEigenvalue c ξ α = 1 := by
  have h1 (i : Fin d) : Summable fun k : ℕ ↦ ‖gaussianEigenvalue c ξ k‖ :=
    (summable_gaussianEigenvalue hc hξ).norm
  have hpair := summable_norm_and_tsum_prod_fin (fun _ : Fin d ↦ gaussianEigenvalue c ξ) h1
  refine ⟨hpair.1.of_norm, ?_⟩
  change ∑' α : Fin d → ℕ, (∏ i : Fin d, gaussianEigenvalue c ξ (α i)) = 1
  rw [hpair.2, Finset.prod_eq_one fun i _ ↦ tsum_gaussianEigenvalue_eq_one hc hξ]

/-- **Multidimensional Gaussian Mercer kernel expansion**: for `c, ξ > 0`, `d : ℕ`, and
`x, y : Fin d → ℝ`, the tensor series
`∑' α, gaussianPiEigenvalue c ξ α * gaussianPiEigenfunction c ξ α x *
  gaussianPiEigenfunction c ξ α y`
converges unconditionally to `exp (-ξ * ∑ i, (x i - y i) ^ 2)`. -/
theorem hasSum_gaussianPiKernel_eq {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) {d : ℕ}
    (x y : Fin d → ℝ) :
    HasSum (fun α : Fin d → ℕ ↦
        gaussianPiEigenvalue c ξ α * gaussianPiEigenfunction c ξ α x *
          gaussianPiEigenfunction c ξ α y)
      (Real.exp (-ξ * ∑ i : Fin d, (x i - y i) ^ 2)) := by
  let f : Fin d → ℕ → ℝ := fun i k ↦
    gaussianEigenvalue c ξ k * gaussianEigenfunction c ξ k (x i) *
      gaussianEigenfunction c ξ k (y i)
  have hf_norm (i : Fin d) : Summable fun k : ℕ ↦ ‖f i k‖ := by
    let Cx := (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * x i ^ 2)
    let Cy := (2 * gaussianSpectralParam c ξ / c) ^ ((1 : ℝ) / 4) * Real.exp (c * y i ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_gaussianEigenvalue hc hξ).mul_left (Cx * Cy))
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussianEigenvalue_pos hc hξ k)]
    have hx := abs_gaussianEigenfunction_le hc hξ k (x i)
    have hy := abs_gaussianEigenfunction_le hc hξ k (y i)
    have hγ := gaussianSpectralParam_pos hc hξ
    have hlam := (gaussianEigenvalue_pos hc hξ k).le
    have hCx : 0 ≤ Cx := by positivity
    calc gaussianEigenvalue c ξ k * |gaussianEigenfunction c ξ k (x i)| *
          |gaussianEigenfunction c ξ k (y i)|
        ≤ gaussianEigenvalue c ξ k * Cx * Cy := by gcongr
      _ = (Cx * Cy) * gaussianEigenvalue c ξ k := by ring
  have hpair := summable_norm_and_tsum_prod_fin f hf_norm
  have hprod_eq (α : Fin d → ℕ) :
      gaussianPiEigenvalue c ξ α * gaussianPiEigenfunction c ξ α x *
        gaussianPiEigenfunction c ξ α y = ∏ i : Fin d, f i (α i) := by
    unfold gaussianPiEigenvalue gaussianPiEigenfunction
    dsimp only [f]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have htsum_val : ∑' α : Fin d → ℕ, (∏ i : Fin d, f i (α i)) =
      Real.exp (-ξ * ∑ i : Fin d, (x i - y i) ^ 2) := by
    rw [hpair.2]
    have hcoord (i : Fin d) : ∑' k : ℕ, f i k = Real.exp (-ξ * (x i - y i) ^ 2) :=
      (hasSum_gaussianKernel_eq hc hξ (x i) (y i)).tsum_eq
    simp_rw [hcoord]
    rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [hprod_eq]
  exact hpair.1.of_norm.hasSum_iff.2 htsum_val

/-- **Eigenfunction integral equation for the `d`-dimensional scaled Gaussian kernel**: for
`c, ξ > 0`, `α : Fin d → ℕ`, and `x : Fin d → ℝ`,
`∫ y, exp (-ξ * ∑ i, (x i - y i) ^ 2) * Φ_α(y) dP_c^⊗d(y) = Λ_α * Φ_α(x)`. -/
theorem integral_gaussianPiKernel_mul_gaussianPiEigenfunction {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    ∫ y : Fin d → ℝ,
        Real.exp (-ξ * ∑ i : Fin d, (x i - y i) ^ 2) * gaussianPiEigenfunction c ξ α y
      ∂(gaussianPiMeasure c d) =
      gaussianPiEigenvalue c ξ α * gaussianPiEigenfunction c ξ α x := by
  have : IsProbabilityMeasure (gaussianProbMeasure c) :=
    isProbabilityMeasure_gaussianProbMeasure hc
  have hsplit (y : Fin d → ℝ) :
      Real.exp (-ξ * ∑ i : Fin d, (x i - y i) ^ 2) * gaussianPiEigenfunction c ξ α y =
        ∏ i : Fin d, Real.exp (-ξ * (x i - y i) ^ 2) * gaussianEigenfunction c ξ (α i) (y i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    unfold gaussianPiEigenfunction
    rw [Finset.prod_mul_distrib]
  simp_rw [hsplit]
  unfold gaussianPiMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ gaussianProbMeasure c)
    (fun i u ↦ Real.exp (-ξ * (x i - u) ^ 2) * gaussianEigenfunction c ξ (α i) u)]
  simp_rw [integral_gaussianKernel_mul_gaussianEigenfunction hc hξ]
  unfold gaussianPiEigenvalue gaussianPiEigenfunction
  rw [Finset.prod_mul_distrib]

end GaussianMultiDim

end Real
