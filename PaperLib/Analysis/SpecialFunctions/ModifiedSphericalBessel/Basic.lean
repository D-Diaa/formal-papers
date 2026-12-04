module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Modified Spherical Bessel Functions of the First and Second Kinds

Real analytic theory of the modified spherical Bessel functions of the first kind `i_n`
(`Real.modSphericalBesselI`), their regularized smooth factors `\tilde{i}_n`
(`Real.modSphericalBesselIReg`), the smooth power-quotient extensions
`x^{n - k} \tilde{i}_n(x)` (`Real.modSphericalBesselIDivPow`, together with the three-index
compatibility wrapper `Real.modSphericalBesselIScaledDivPow`), and Macdonald's modified spherical
Bessel functions of the second kind `k_n` (`Real.modSphericalBesselK`).

## Main declarations

* `Real.modSphericalBesselIRegTerm`, `Real.modSphericalBesselIReg`,
  `Real.summable_norm_modSphericalBesselIRegTerm`, `Real.summable_modSphericalBesselIRegTerm`,
  `Real.hasSum_modSphericalBesselIReg`, `Real.contDiff_modSphericalBesselIReg`,
  `Real.modSphericalBesselIReg_zero`, `Real.modSphericalBesselIReg_pos`,
  `Real.modSphericalBesselIReg_neg`, `Real.deriv_modSphericalBesselIReg_zero`:
  regularized even power-series factor `\tilde{i}_n(x)`, global `C^∞` smoothness, strict
  positivity, evenness, and vanishing derivative at the origin.
* `Real.modSphericalBesselI`, `Real.hasSum_modSphericalBesselI`,
  `Real.contDiff_modSphericalBesselI`, `Real.modSphericalBesselI_zero_left_zero`,
  `Real.modSphericalBesselI_succ_zero`, `Real.modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI`,
  `Real.modSphericalBesselI_pos`, `Real.modSphericalBesselI_zero_left_pos`,
  `Real.modSphericalBesselI_zero_eq`, `Real.modSphericalBesselI_one_eq`,
  `Real.modSphericalBesselI_sub_add_two`, `Real.hasDerivAt_modSphericalBesselI_zero`,
  `Real.hasDerivAt_modSphericalBesselI_succ`, `Real.hasDerivAt_modSphericalBesselI_add`,
  `Real.sq_mul_deriv_deriv_modSphericalBesselI_sub`:
  modified spherical Bessel function of the first kind `i_n(x)`, power series, bridge to
  `Real.besselI (n + 1 / 2)`, low-order closed forms, contiguous recurrence, differentiation
  ladders, and the modified spherical Bessel differential equation on `ℝ`.
* `Real.modSphericalBesselIDivPow`, `Real.modSphericalBesselIDivPow_eq_div`,
  `Real.contDiff_modSphericalBesselIDivPow`, `Real.hasDerivAt_modSphericalBesselIDivPow_zero`:
  canonical smooth extension `x^{n - k} \tilde{i}_n(x)` of `i_n(x) / x^k` for `k ≤ n`, global
  `C^∞` smoothness, and derivative at zero; plus the legacy three-index specialization
  `Real.modSphericalBesselIScaledDivPow` and `Real.add_sub_two_mul_eq_one_iff`.
* `Real.modSphericalBesselK`, `Real.modSphericalBesselK_pos`, `Real.modSphericalBesselK_zero_eq`,
  `Real.modSphericalBesselK_one_eq`, `Real.contDiffOn_modSphericalBesselK_Ioi`,
  `Real.modSphericalBesselK_add_two_sub`, `Real.hasDerivAt_modSphericalBesselK_zero`,
  `Real.hasDerivAt_modSphericalBesselK`, `Real.sq_mul_deriv_deriv_modSphericalBesselK_sub`,
  `Real.wronskian_modSphericalBesselI_modSphericalBesselK`,
  `Real.deriv_div_modSphericalBesselI_sub_deriv_div_modSphericalBesselK_eq`,
  `Real.deriv_div_modSphericalBesselI_sub_deriv_div_modSphericalBesselK_pos`:
  modified spherical Bessel function of the second kind `k_n(x)` on `(0, ∞)`, low-order closed
  forms, smoothness, recurrence, derivatives, modified spherical Bessel ODE, Wronskian, and strict
  positivity of the logarithmic-derivative jump `i_n'(r)/i_n(r) - k_n'(r)/k_n(r)`.
-/

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Real

/-! ### Regularized modified spherical Bessel factor `Real.modSphericalBesselIReg` -/

/-- The `k`-th power-series summand `x^(2*k) / (2^k * k! * (2*(n+k)+1)!!)` of the regularized
modified spherical Bessel factor `\tilde{i}_n(x)`. -/
@[expose]
public def modSphericalBesselIRegTerm (n k : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ)

/-- Unfolds `Real.modSphericalBesselIRegTerm` to its defining ratio. -/
public theorem modSphericalBesselIRegTerm_def (n k : ℕ) (x : ℝ) :
    modSphericalBesselIRegTerm n k x =
      x ^ (2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := rfl

@[simp, grind =]
public theorem modSphericalBesselIRegTerm_zero_right (n : ℕ) (x : ℝ) :
    modSphericalBesselIRegTerm n 0 x = ((2 * n + 1)‼ : ℝ)⁻¹ := by
  simp [modSphericalBesselIRegTerm_def]

@[simp, grind =]
public theorem modSphericalBesselIRegTerm_succ_zero_arg (n k : ℕ) :
    modSphericalBesselIRegTerm n (k + 1) 0 = 0 := by
  simp [modSphericalBesselIRegTerm_def, zero_pow (by omega : 2 * (k + 1) ≠ 0)]

@[simp, grind =]
public theorem modSphericalBesselIRegTerm_neg (n k : ℕ) (x : ℝ) :
    modSphericalBesselIRegTerm n k (-x) = modSphericalBesselIRegTerm n k x := by
  simp [modSphericalBesselIRegTerm_def, pow_mul]

/-- Every term of the regularized modified spherical Bessel series is nonnegative. -/
public theorem modSphericalBesselIRegTerm_nonneg (n k : ℕ) (x : ℝ) :
    0 ≤ modSphericalBesselIRegTerm n k x := by
  rw [modSphericalBesselIRegTerm_def, pow_mul]
  positivity

private lemma factorial_le_modSphericalDenom (n k : ℕ) :
    (k.factorial : ℝ) ≤ ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  exact_mod_cast (calc k.factorial = 1 * k.factorial * 1 := by ring
    _ ≤ 2 ^ k * k.factorial * (2 * (n + k) + 1)‼ :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow k 2 (by omega)))
        (Nat.doubleFactorial_pos _))

private lemma norm_modSphericalBesselIRegTerm_le_exp (n k : ℕ) (x : ℝ) :
    ‖modSphericalBesselIRegTerm n k x‖ ≤ (‖x‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  rw [modSphericalBesselIRegTerm_def, norm_div, norm_pow, norm_natCast, pow_mul]
  exact div_le_div₀ (by positivity) le_rfl (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (factorial_le_modSphericalDenom n k)

/-- Absolute summability of the series defining `Real.modSphericalBesselIReg n x`. -/
public theorem summable_norm_modSphericalBesselIRegTerm (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖modSphericalBesselIRegTerm n k x‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_modSphericalBesselIRegTerm_le_exp n · x)
    (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (‖x‖ ^ 2))

/-- Summability of the series defining `Real.modSphericalBesselIReg n x`. -/
public theorem summable_modSphericalBesselIRegTerm (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ modSphericalBesselIRegTerm n k x :=
  (summable_norm_modSphericalBesselIRegTerm n x).of_norm

/-- The regularized modified spherical Bessel factor `\tilde{i}_n(x)`, defined everywhere on `ℝ`
by its even power series so that `i_n(x) = x^n * \tilde{i}_n(x)`. -/
@[expose]
public def modSphericalBesselIReg (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, modSphericalBesselIRegTerm n k x

/-- Unfolds `Real.modSphericalBesselIReg` to its defining infinite series. -/
public theorem modSphericalBesselIReg_def (n : ℕ) (x : ℝ) :
    modSphericalBesselIReg n x = ∑' k : ℕ, modSphericalBesselIRegTerm n k x := rfl

/-- The series `modSphericalBesselIRegTerm n · x` sums to `modSphericalBesselIReg n x`. -/
public theorem hasSum_modSphericalBesselIReg (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ modSphericalBesselIRegTerm n k x) (modSphericalBesselIReg n x) :=
  (summable_modSphericalBesselIRegTerm n x).hasSum

private lemma gamma_nat_add_three_halves (m : ℕ) :
    Gamma ((m : ℝ) + 3 / 2) =
      ((2 * m + 1)‼ : ℝ) * √π / 2 ^ (m + 1) := by
  have hm : (m : ℝ) + 3 / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have hfac : (2 * (m + 1)).factorial =
      2 ^ (m + 1) * (m + 1).factorial * (2 * m + 1)‼ := by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul]
  have hfour : (4 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [hm, Gamma_nat_add_half_eq_factorial (m + 1), hfac, hfour]
  have hf1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast; field_simp [hf1, h2]

/-- Expression of the regularized modified spherical Bessel factor `\tilde{i}_n(x)` in terms of
`Complex.regularizedHGFun 0 {n + 3 / 2} (x^2 / 4)`. -/
public theorem modSphericalBesselIReg_eq_regularizedHGFun (n : ℕ) (x : ℝ) :
    modSphericalBesselIReg n x = (√π / 2 ^ (n + 1)) *
      (Complex.regularizedHGFun 0 {(((n : ℝ) + 3 / 2 : ℝ) : ℂ)} (x ^ 2 / 4 : ℝ)).re := by
  have hF := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 3 / 2)
    (x ^ 2 / 4)).mul_left (√π / 2 ^ (n + 1))
  refine (hasSum_modSphericalBesselIReg n x).unique (hF.congr_fun fun k ↦ ?_)
  have hadd : (n : ℝ) + 3 / 2 + k = ((n + k : ℕ) : ℝ) + 3 / 2 := by push_cast; ring
  rw [hadd, gamma_nat_add_three_halves (n + k), modSphericalBesselIRegTerm_def]
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have h2nk : (2 : ℝ) ^ (n + k + 1) = 2 ^ (n + 1) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpow : (x ^ 2 / 4) ^ k = x ^ (2 * k) / 4 ^ k := by rw [div_pow, ← pow_mul]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hdf : ((2 * (n + k) + 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
  rw [hpow, h4, h2nk]
  push_cast
  field_simp [hpi, hdf, hfac, h2k, h2n]

/-- `Real.modSphericalBesselIReg n` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
public theorem contDiff_modSphericalBesselIReg (n : ℕ) :
    ContDiff ℝ ∞ (modSphericalBesselIReg n) := by
  let g : ℂ → ℂ := fun z ↦
    Complex.regularizedHGFun 0 {(((n : ℝ) + 3 / 2 : ℝ) : ℂ)} ((z / 2) ^ 2)
  have hg_an : AnalyticOnNhd ℂ g univ := fun z _ ↦ by
    dsimp only [g]
    fun_prop
  have hg_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.reCLM (g (Complex.ofRealCLM x))) :=
    Complex.reCLM.contDiff.comp
      ((hg_an.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  have heq : modSphericalBesselIReg n =
      fun x : ℝ ↦ (√π / 2 ^ (n + 1)) * Complex.reCLM (g (Complex.ofRealCLM x)) := by
    ext x
    rw [modSphericalBesselIReg_eq_regularizedHGFun]
    dsimp only [g, Complex.reCLM_apply, Complex.ofRealCLM_apply]
    have hsq : ((x : ℂ) / 2) ^ 2 = ((x ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq]
  rw [heq]
  exact contDiff_const.mul hg_cd

@[simp, grind =]
public theorem modSphericalBesselIReg_zero (n : ℕ) :
    modSphericalBesselIReg n 0 = ((2 * n + 1)‼ : ℝ)⁻¹ := by
  rw [modSphericalBesselIReg_def, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp

/-- Lower bound `((2 * n + 1)‼ : ℝ)⁻¹ ≤ modSphericalBesselIReg n x` for every `x : ℝ`. -/
public theorem inv_doubleFactorial_le_modSphericalBesselIReg (n : ℕ) (x : ℝ) :
    ((2 * n + 1)‼ : ℝ)⁻¹ ≤ modSphericalBesselIReg n x := by
  rw [modSphericalBesselIReg_def]
  simpa using (hasSum_modSphericalBesselIReg n x).summable.le_tsum 0 fun k _ ↦
    modSphericalBesselIRegTerm_nonneg n k x

/-- Strict positivity `0 < modSphericalBesselIReg n x` for every `n : ℕ` and every `x : ℝ`. -/
public theorem modSphericalBesselIReg_pos (n : ℕ) (x : ℝ) : 0 < modSphericalBesselIReg n x :=
  lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
    (inv_doubleFactorial_le_modSphericalBesselIReg n x)

@[simp, grind =]
public theorem modSphericalBesselIReg_neg (n : ℕ) (x : ℝ) :
    modSphericalBesselIReg n (-x) = modSphericalBesselIReg n x := by
  simp only [modSphericalBesselIReg_def, modSphericalBesselIRegTerm_neg]

@[simp, grind =]
public theorem deriv_modSphericalBesselIReg_zero (n : ℕ) :
    deriv (modSphericalBesselIReg n) 0 = 0 := by
  have heven : (fun x : ℝ ↦ modSphericalBesselIReg n (-x)) = modSphericalBesselIReg n :=
    funext (modSphericalBesselIReg_neg n)
  have hcomp := deriv_comp_neg (modSphericalBesselIReg n) 0
  rw [heven, neg_zero] at hcomp
  linarith

/-! ### Modified spherical Bessel function of the first kind `Real.modSphericalBesselI` -/

/-- The modified spherical Bessel function of the first kind `i_n(x) = x^n \tilde{i}_n(x)`,
extending `√(π / (2 * x)) * I_{n + 1/2}(x)` to all `x : ℝ` as a `C^∞` function. -/
@[expose, pp_nodot]
public def modSphericalBesselI (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * modSphericalBesselIReg n x

/-- Unfolds `Real.modSphericalBesselI` to `x ^ n * modSphericalBesselIReg n x`. -/
public theorem modSphericalBesselI_def (n : ℕ) (x : ℝ) :
    modSphericalBesselI n x = x ^ n * modSphericalBesselIReg n x := rfl

/-- Power-series representation of `Real.modSphericalBesselI n x` for every `x : ℝ`. -/
public theorem hasSum_modSphericalBesselI (n : ℕ) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦ x ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ))
      (modSphericalBesselI n x) := by
  rw [modSphericalBesselI_def]
  refine ((hasSum_modSphericalBesselIReg n x).mul_left (x ^ n)).congr_fun fun k ↦ ?_
  rw [modSphericalBesselIRegTerm_def, pow_add]; ring

/-- `Real.modSphericalBesselI n` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
public theorem contDiff_modSphericalBesselI (n : ℕ) : ContDiff ℝ ∞ (modSphericalBesselI n) := by
  have heq : modSphericalBesselI n = fun x ↦ x ^ n * modSphericalBesselIReg n x :=
    funext (modSphericalBesselI_def n)
  rw [heq]
  exact (contDiff_id.pow n).mul (contDiff_modSphericalBesselIReg n)

@[simp, grind =]
public theorem modSphericalBesselI_zero_left_zero : modSphericalBesselI 0 0 = 1 := by
  simp [modSphericalBesselI_def, Nat.doubleFactorial]

@[simp, grind =]
public theorem modSphericalBesselI_succ_zero (n : ℕ) : modSphericalBesselI (n + 1) 0 = 0 := by
  simp [modSphericalBesselI_def]

@[simp, grind =]
public theorem modSphericalBesselI_neg (n : ℕ) (x : ℝ) :
    modSphericalBesselI n (-x) = (-1) ^ n * modSphericalBesselI n x := by
  rw [modSphericalBesselI_def, modSphericalBesselI_def, neg_pow, modSphericalBesselIReg_neg]
  ring

/-- Exact bridge between `Real.modSphericalBesselI` and `Real.besselI` on `(0, ∞)`:
`i_n(x) = √(π / (2 * x)) * I_{n + 1/2}(x)` for `0 < x`. -/
public theorem modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphericalBesselI n x = sqrt (π / (2 * x)) * besselI (n + 1 / 2) x := by
  have hI := (hasSum_besselI ((n : ℝ) + 1 / 2) x).mul_left (sqrt (π / (2 * x)))
  refine (hasSum_modSphericalBesselI n x).unique (hI.congr_fun fun k ↦ ?_)
  have hx2 : 0 < x / 2 := half_pos hx
  have hsqrt_pow : sqrt (π / (2 * x)) * (x / 2) ^ (1 / 2 : ℝ) = √π / 2 := by
    rw [← sqrt_eq_rpow, ← sqrt_mul (by positivity : 0 ≤ π / (2 * x)),
      show π / (2 * x) * (x / 2) = π / 4 by field_simp [hx.ne']; ring,
      sqrt_div pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hpow : (x / 2) ^ (2 * (k : ℝ) + ((n : ℝ) + 1 / 2)) =
      (x / 2) ^ (1 / 2 : ℝ) * (x ^ (n + 2 * k) / 2 ^ (n + 2 * k)) := by
    rw [show 2 * (k : ℝ) + ((n : ℝ) + 1 / 2) = (1 / 2 : ℝ) + ((n + 2 * k : ℕ) : ℝ) by
        push_cast; ring,
      rpow_add hx2, rpow_natCast, div_pow]
  have hgam : (k : ℝ) + ((n : ℝ) + 1 / 2) + 1 = ((n + k : ℕ) : ℝ) + 3 / 2 := by
    push_cast; ring
  rw [hpow, hgam, gamma_nat_add_three_halves (n + k)]
  have h2pow : (2 : ℝ) ^ (n + 2 * k) = 2 ^ (n + k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have h2n1 : (2 : ℝ) ^ (n + k + 1) = 2 * 2 ^ (n + k) := by rw [pow_succ']
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hdf : ((2 * (n + k) + 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2nk : (2 : ℝ) ^ (n + k) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [← mul_div_assoc (sqrt (π / (2 * x))), ← mul_assoc (sqrt (π / (2 * x))),
    hsqrt_pow, h2pow, h2n1]
  push_cast
  field_simp [hpi, hdf, hfac, h2k, h2nk]

/-- Strict positivity `0 < modSphericalBesselI n x` for `0 < x`. -/
public theorem modSphericalBesselI_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < modSphericalBesselI n x := by
  rw [modSphericalBesselI_def]
  exact mul_pos (pow_pos hx n) (modSphericalBesselIReg_pos n x)

/-- Strict positivity `0 < modSphericalBesselI 0 x` for every `x : ℝ`. -/
public theorem modSphericalBesselI_zero_left_pos (x : ℝ) : 0 < modSphericalBesselI 0 x := by
  rw [modSphericalBesselI_def, pow_zero, one_mul]
  exact modSphericalBesselIReg_pos 0 x

private lemma odd_factorial_eq_pow_mul_doubleFactorial (k : ℕ) :
    (2 * k + 1).factorial = 2 ^ k * k.factorial * (2 * k + 1)‼ := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_comm]

private lemma mul_modSphericalBesselI_zero_eq_sinh (x : ℝ) :
    x * modSphericalBesselI 0 x = sinh x :=
  ((hasSum_modSphericalBesselI 0 x).mul_left x).unique
    ((Real.hasSum_sinh x).congr_fun fun k ↦ by
      simp only [zero_add, odd_factorial_eq_pow_mul_doubleFactorial k, pow_succ']; ring)

/-- Closed form `i_0(x) = sinh x / x` for `x ≠ 0`. -/
public theorem modSphericalBesselI_zero_eq {x : ℝ} (hx : x ≠ 0) :
    modSphericalBesselI 0 x = sinh x / x := by
  rw [eq_div_iff hx, mul_comm, mul_modSphericalBesselI_zero_eq_sinh]

private lemma sq_mul_modSphericalBesselI_one_eq (x : ℝ) :
    x ^ 2 * modSphericalBesselI 1 x = x * cosh x - sinh x := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (((Real.hasSum_cosh x).mul_left x).sub (Real.hasSum_sinh x))
  simp only [Finset.sum_range_one, pow_zero, pow_one, Nat.mul_zero, zero_add, Nat.factorial_one,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, sub_self, sub_zero] at hshift
  refine ((hasSum_modSphericalBesselI 1 x).mul_left (x ^ 2)).unique (hshift.congr_fun fun k ↦ ?_)
  have hfac1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
  have hfac2 : (2 * (k + 1) + 1).factorial =
      (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
    rw [Nat.factorial_succ (2 * (k + 1)), hfac1, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      mul_assoc]
  have hdf : (2 * (1 + k) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
    rw [show 2 * (1 + k) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two]
  have hexp1 : x ^ (1 + 2 * k) * x ^ 2 = x ^ (2 * (k + 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  have hexp2 : x * (x ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) =
      x ^ (2 * (k + 1) + 1) / ((2 * (k + 1)).factorial : ℝ) := by
    rw [← mul_div_assoc, ← pow_succ']
  have hd0 : ((2 ^ k * k.factorial * (2 * k + 1)‼ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (pow_ne_zero k (by omega)) (Nat.factorial_ne_zero k))
      (Nat.doubleFactorial_pos _).ne'
  have hd2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hd3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  rw [← mul_div_assoc, mul_comm (x ^ 2), hexp1, hexp2, hfac2, hfac1,
    odd_factorial_eq_pow_mul_doubleFactorial k, hdf]
  push_cast at hd0 ⊢
  field_simp [hd0, hd2, hd3]
  ring

/-- Closed form `i_1(x) = cosh x / x - sinh x / x ^ 2` for `x ≠ 0`. -/
public theorem modSphericalBesselI_one_eq {x : ℝ} (hx : x ≠ 0) :
    modSphericalBesselI 1 x = cosh x / x - sinh x / x ^ 2 :=
  mul_left_cancel₀ (pow_ne_zero 2 hx) (by rw [sq_mul_modSphericalBesselI_one_eq]; field_simp [hx])

/-- Contiguous three-term recurrence `i_n(x) - i_{n+2}(x) = (2n + 3) / x * i_{n+1}(x)` for
`x ≠ 0`. -/
public theorem modSphericalBesselI_sub_add_two (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modSphericalBesselI n x - modSphericalBesselI (n + 2) x =
      (2 * (n : ℝ) + 3) / x * modSphericalBesselI (n + 1) x := by
  wlog hpos : 0 < x
  · have hx_neg : 0 < -x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact neg_pos.mpr hlt
      · exact absurd hgt hpos
    have h := this n hx_neg.ne' hx_neg
    simp only [modSphericalBesselI_neg] at h
    rw [show (-1 : ℝ) ^ (n + 2) = (-1) ^ n by rw [pow_add]; norm_num, pow_succ (-1 : ℝ) n] at h
    refine mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) ?_
    calc (-1 : ℝ) ^ n * (modSphericalBesselI n x - modSphericalBesselI (n + 2) x)
        = (-1 : ℝ) ^ n * modSphericalBesselI n x - (-1 : ℝ) ^ n * modSphericalBesselI (n + 2) x :=
          by ring
      _ = (2 * (n : ℝ) + 3) / -x * ((-1 : ℝ) ^ n * -1 * modSphericalBesselI (n + 1) x) := h
      _ = (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 3) / x * modSphericalBesselI (n + 1) x) := by
          field_simp [hx]
  rw [modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI n hpos,
    modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI (n + 1) hpos,
    modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI (n + 2) hpos]
  have hrec := besselI_sub_besselI ((n : ℝ) + 3 / 2) hx
  rw [show (n : ℝ) + 3 / 2 - 1 = (n : ℝ) + 1 / 2 by ring,
    show (n : ℝ) + 3 / 2 + 1 = ((n + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show 2 * ((n : ℝ) + 3 / 2) = 2 * (n : ℝ) + 3 by ring] at hrec
  rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 by push_cast; ring]
  linear_combination sqrt (π / (2 * x)) * hrec

private lemma rpow_neg_one_half_eq_inv_sqrt {y : ℝ} (hy : 0 < y) :
    y ^ (-1 / 2 : ℝ) = (√y)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg hy.le, ← sqrt_eq_rpow]

/-- Order-raising derivative formula `HasDerivAt (modSphericalBesselI n) ... x` for `x ≠ 0`:
`i_n'(x) = i_{n+1}(x) + (n / x) * i_n(x)`. -/
public theorem hasDerivAt_modSphericalBesselI_add (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (modSphericalBesselI n)
      (modSphericalBesselI (n + 1) x + (n : ℝ) / x * modSphericalBesselI n x) x := by
  wlog hpos : 0 < x
  · have hx_neg : 0 < -x := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact neg_pos.mpr hlt
      · exact absurd hgt hpos
    have h := this n hx_neg.ne' hx_neg
    have hcomp := (h.comp x (hasDerivAt_neg x)).const_mul ((-1 : ℝ) ^ n)
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have heq : (fun y : ℝ ↦ (-1 : ℝ) ^ n * (modSphericalBesselI n ∘ Neg.neg) y) =
        modSphericalBesselI n := by
      ext y
      dsimp only [Function.comp_apply]
      rw [modSphericalBesselI_neg, ← mul_assoc, hsign, one_mul]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    calc (-1 : ℝ) ^ n * ((modSphericalBesselI (n + 1) (-x) +
            (n : ℝ) / -x * modSphericalBesselI n (-x)) * -1)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (modSphericalBesselI (n + 1) x + (n : ℝ) / x * modSphericalBesselI n x) := by
          simp only [modSphericalBesselI_neg, pow_succ (-1 : ℝ) n]
          field_simp [hx]
          ring
      _ = modSphericalBesselI (n + 1) x + (n : ℝ) / x * modSphericalBesselI n x := by
          rw [hsign, one_mul]
  have hev : modSphericalBesselI n =ᶠ[𝓝 x]
      fun y ↦ √(π / 2) * ((fun w : ℝ ↦ w ^ (-1 / 2 : ℝ)) *
        besselI ((n : ℝ) + 1 / 2)) y := by
    filter_upwards [eventually_gt_nhds hpos] with y (hy : 0 < y)
    dsimp only [Pi.mul_apply]
    rw [modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI n hy,
      show π / (2 * y) = (π / 2) * y⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
      rpow_neg_one_half_eq_inv_sqrt hy]
    ring
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * x ^ (-3 / 2 : ℝ)) x := by
    simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring] using
      (hasDerivAt_id' x).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hx)
  have hd :=
    ((hpow.mul (hasDerivAt_besselI ((n : ℝ) + 1 / 2) hx)).const_mul √(π / 2)).congr_of_eventuallyEq
      hev
  refine hd.congr_deriv ?_
  have hsqrt_x : √(π / (2 * x)) = √(π / 2) * x ^ (-1 / 2 : ℝ) := by
    rw [show π / (2 * x) = (π / 2) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
      rpow_neg_one_half_eq_inv_sqrt hpos]
  have hrpow3 : x ^ (-3 / 2 : ℝ) = x⁻¹ * x ^ (-1 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -1 + (-1 / 2) by ring, rpow_add hpos, rpow_neg_one]
  rw [modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI (n + 1) hpos,
    modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI n hpos,
    show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2 + 1 by push_cast; ring, hsqrt_x, hrpow3]
  field_simp [hx]
  ring

/-- Derivative formula `deriv (modSphericalBesselI n) x = i_{n+1}(x) + (n / x) * i_n(x)` for
`x ≠ 0`. -/
public theorem deriv_modSphericalBesselI_add (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (modSphericalBesselI n) x =
      modSphericalBesselI (n + 1) x + (n : ℝ) / x * modSphericalBesselI n x :=
  (hasDerivAt_modSphericalBesselI_add n hx).deriv

/-- Order-zero derivative `HasDerivAt (modSphericalBesselI 0) (modSphericalBesselI 1 x) x` valid
at every `x : ℝ` (including `x = 0`). -/
public theorem hasDerivAt_modSphericalBesselI_zero (x : ℝ) :
    HasDerivAt (modSphericalBesselI 0) (modSphericalBesselI 1 x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hdiff : DifferentiableAt ℝ (modSphericalBesselI 0) 0 :=
      (contDiff_modSphericalBesselI 0).differentiable (by norm_num) 0
    have heq : modSphericalBesselI 0 = modSphericalBesselIReg 0 := by
      ext y; simp [modSphericalBesselI_def]
    simpa [heq, deriv_modSphericalBesselIReg_zero] using hdiff.hasDerivAt
  · simpa using hasDerivAt_modSphericalBesselI_add 0 hx

/-- Derivative formula `deriv (modSphericalBesselI 0) x = modSphericalBesselI 1 x` for all
`x : ℝ`. -/
public theorem deriv_modSphericalBesselI_zero (x : ℝ) :
    deriv (modSphericalBesselI 0) x = modSphericalBesselI 1 x :=
  (hasDerivAt_modSphericalBesselI_zero x).deriv

/-- Order-lowering derivative formula
`i_{n+1}'(x) = i_n(x) - ((n + 2) / x) * i_{n+1}(x)` for `x ≠ 0`. -/
public theorem hasDerivAt_modSphericalBesselI_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (modSphericalBesselI (n + 1))
      (modSphericalBesselI n x - ((n : ℝ) + 2) / x * modSphericalBesselI (n + 1) x) x := by
  refine (hasDerivAt_modSphericalBesselI_add (n + 1) hx).congr_deriv ?_
  have hrec := modSphericalBesselI_sub_add_two n hx
  push_cast at hrec ⊢
  field_simp [hx] at hrec ⊢
  linarith

/-- Derivative formula `deriv (modSphericalBesselI (n + 1)) x = i_n(x) - (n + 2) / x * i_{n+1}(x)`
for `x ≠ 0`. -/
public theorem deriv_modSphericalBesselI_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (modSphericalBesselI (n + 1)) x =
      modSphericalBesselI n x - ((n : ℝ) + 2) / x * modSphericalBesselI (n + 1) x :=
  (hasDerivAt_modSphericalBesselI_succ n hx).deriv

/-- **Modified spherical Bessel differential equation** for `Real.modSphericalBesselI n` at every
`x : ℝ` (including `x = 0`):
`x^2 i_n''(x) + 2 x i_n'(x) - (x^2 + n(n+1)) i_n(x) = 0`. -/
public theorem sq_mul_deriv_deriv_modSphericalBesselI_sub (n : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (modSphericalBesselI n)) x + 2 * x * deriv (modSphericalBesselI n) x -
      (x ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * modSphericalBesselI n x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases n with _ | m <;> simp
  have hev : deriv (modSphericalBesselI n) =ᶠ[𝓝 x]
      fun y ↦ modSphericalBesselI (n + 1) y + (n : ℝ) / y * modSphericalBesselI n y := by
    filter_upwards [eventually_ne_nhds hx] with y hy using deriv_modSphericalBesselI_add n hy
  have hdiv : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-(n : ℝ) / x ^ 2) x := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_inv hx).const_mul (n : ℝ)).congr_deriv (by ring)
  have hd2 := ((hasDerivAt_modSphericalBesselI_succ n hx).add
    (hdiv.mul (hasDerivAt_modSphericalBesselI_add n hx))).congr_of_eventuallyEq hev
  rw [hd2.deriv, deriv_modSphericalBesselI_add n hx]
  field_simp [hx]
  ring

/-! ### Smooth power-quotient extensions `Real.modSphericalBesselIDivPow` -/

/-- Canonical smooth extension `x^{n - k} * \tilde{i}_n(x)` of the quotient `i_n(x) / x^k` across
`x = 0` for `k ≤ n`. -/
@[expose]
public def modSphericalBesselIDivPow (n k : ℕ) (x : ℝ) : ℝ :=
  x ^ (n - k) * modSphericalBesselIReg n x

/-- Unfolds `Real.modSphericalBesselIDivPow` to `x ^ (n - k) * modSphericalBesselIReg n x`. -/
public theorem modSphericalBesselIDivPow_def (n k : ℕ) (x : ℝ) :
    modSphericalBesselIDivPow n k x = x ^ (n - k) * modSphericalBesselIReg n x := rfl

@[simp, grind =]
public theorem modSphericalBesselIDivPow_zero_right (n : ℕ) (x : ℝ) :
    modSphericalBesselIDivPow n 0 x = modSphericalBesselI n x := by
  simp [modSphericalBesselIDivPow_def, modSphericalBesselI_def]

@[simp, grind =]
public theorem modSphericalBesselIDivPow_self (n : ℕ) (x : ℝ) :
    modSphericalBesselIDivPow n n x = modSphericalBesselIReg n x := by
  simp [modSphericalBesselIDivPow_def]

/-- Off `x = 0`, when `k ≤ n`, `modSphericalBesselIDivPow n k x = i_n(x) / x^k`. -/
public theorem modSphericalBesselIDivPow_eq_div {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ≠ 0) :
    modSphericalBesselIDivPow n k x = modSphericalBesselI n x / x ^ k := by
  rw [modSphericalBesselIDivPow_def, modSphericalBesselI_def]
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
  rw [eq_div_iff hpow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]

/-- `Real.modSphericalBesselIDivPow n k` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
public theorem contDiff_modSphericalBesselIDivPow (n k : ℕ) :
    ContDiff ℝ ∞ (modSphericalBesselIDivPow n k) := by
  have heq : modSphericalBesselIDivPow n k = fun x ↦ x ^ (n - k) * modSphericalBesselIReg n x :=
    funext (modSphericalBesselIDivPow_def n k)
  rw [heq]
  exact (contDiff_id.pow _).mul (contDiff_modSphericalBesselIReg n)

/-- Derivative of `Real.modSphericalBesselIDivPow n k` at `x = 0`: it equals
`((2 * n + 1)‼ : ℝ)⁻¹` when `n - k = 1` (equivalently `n = k + 1`), and `0` otherwise. -/
public theorem hasDerivAt_modSphericalBesselIDivPow_zero (n k : ℕ) :
    HasDerivAt (modSphericalBesselIDivPow n k)
      (if n - k = 1 then ((2 * n + 1)‼ : ℝ)⁻¹ else 0) 0 := by
  have heq : modSphericalBesselIDivPow n k = fun x ↦ x ^ (n - k) * modSphericalBesselIReg n x :=
    funext (modSphericalBesselIDivPow_def n k)
  rw [heq]
  have hreg : HasDerivAt (modSphericalBesselIReg n) 0 0 := by
    have hd : DifferentiableAt ℝ (modSphericalBesselIReg n) 0 :=
      (contDiff_modSphericalBesselIReg n).differentiable (by norm_num) 0
    simpa [deriv_modSphericalBesselIReg_zero] using hd.hasDerivAt
  have hprod := (hasDerivAt_pow (n - k) (0 : ℝ)).mul hreg
  refine hprod.congr_deriv ?_
  split_ifs with h1
  · rw [h1]
    simp
  · rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
    · simp [h0]
    · simp [zero_pow hpos.ne', zero_pow (by omega : n - k - 1 ≠ 0)]

/-- Three-index specialization `ρ^{ℓ₁ + ℓ₂ - 2k} * \tilde{i}_{ℓ₁ + ℓ₂ - k}(ρ)` of
`Real.modSphericalBesselIDivPow (ℓ₁ + ℓ₂ - k) k`, extending `i_{ℓ₁ + ℓ₂ - k}(ρ) / ρ^k` smoothly
across `ρ = 0` when `k ≤ min ℓ₁ ℓ₂`. Kept for API compatibility. -/
@[expose]
public def modSphericalBesselIScaledDivPow (ℓ₁ ℓ₂ k : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ (ℓ₁ + ℓ₂ - 2 * k) * modSphericalBesselIReg (ℓ₁ + ℓ₂ - k) ρ

/-- Unfolds `Real.modSphericalBesselIScaledDivPow` to its defining product. -/
public theorem modSphericalBesselIScaledDivPow_def (ℓ₁ ℓ₂ k : ℕ) (ρ : ℝ) :
    modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k ρ =
      ρ ^ (ℓ₁ + ℓ₂ - 2 * k) * modSphericalBesselIReg (ℓ₁ + ℓ₂ - k) ρ := rfl

/-- `Real.modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k` is the specialization of
`Real.modSphericalBesselIDivPow` at order `n = ℓ₁ + ℓ₂ - k`. -/
public theorem modSphericalBesselIScaledDivPow_eq_modSphericalBesselIDivPow
    (ℓ₁ ℓ₂ k : ℕ) (ρ : ℝ) :
    modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k ρ =
      modSphericalBesselIDivPow (ℓ₁ + ℓ₂ - k) k ρ := by
  rw [modSphericalBesselIScaledDivPow_def, modSphericalBesselIDivPow_def,
    show ℓ₁ + ℓ₂ - k - k = ℓ₁ + ℓ₂ - 2 * k by omega]

/-- Off `ρ = 0`, when `k ≤ ℓ₁` and `k ≤ ℓ₂`,
`modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k ρ = i_{ℓ₁ + ℓ₂ - k}(ρ) / ρ^k`. -/
public theorem modSphericalBesselIScaledDivPow_eq_div {ℓ₁ ℓ₂ k : ℕ} (hk₁ : k ≤ ℓ₁) (hk₂ : k ≤ ℓ₂)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k ρ =
      modSphericalBesselI (ℓ₁ + ℓ₂ - k) ρ / ρ ^ k := by
  rw [modSphericalBesselIScaledDivPow_eq_modSphericalBesselIDivPow]
  exact modSphericalBesselIDivPow_eq_div (by omega) hρ

/-- `Real.modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
public theorem contDiff_modSphericalBesselIScaledDivPow (ℓ₁ ℓ₂ k : ℕ) :
    ContDiff ℝ ∞ (modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k) := by
  have heq : modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k =
      modSphericalBesselIDivPow (ℓ₁ + ℓ₂ - k) k :=
    funext (modSphericalBesselIScaledDivPow_eq_modSphericalBesselIDivPow ℓ₁ ℓ₂ k)
  rw [heq]
  exact contDiff_modSphericalBesselIDivPow (ℓ₁ + ℓ₂ - k) k

/-- Derivative of `Real.modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k` at `ρ = 0`: it equals
`((2 * k + 3)‼ : ℝ)⁻¹` when `ℓ₁ + ℓ₂ - 2 * k = 1`, and `0` otherwise. In particular, when
`k ≤ ℓ₁` and `k ≤ ℓ₂`, this gives the derivative of `ρ ↦ i_{ℓ₁ + ℓ₂ - k}(ρ) / ρ^k` at zero. -/
public theorem hasDerivAt_modSphericalBesselIScaledDivPow_zero (ℓ₁ ℓ₂ k : ℕ) :
    HasDerivAt (modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k)
      (if ℓ₁ + ℓ₂ - 2 * k = 1 then ((2 * k + 3)‼ : ℝ)⁻¹ else 0) 0 := by
  have heq : modSphericalBesselIScaledDivPow ℓ₁ ℓ₂ k =
      modSphericalBesselIDivPow (ℓ₁ + ℓ₂ - k) k :=
    funext (modSphericalBesselIScaledDivPow_eq_modSphericalBesselIDivPow ℓ₁ ℓ₂ k)
  rw [heq]
  refine (hasDerivAt_modSphericalBesselIDivPow_zero (ℓ₁ + ℓ₂ - k) k).congr_deriv ?_
  rw [show ℓ₁ + ℓ₂ - k - k = ℓ₁ + ℓ₂ - 2 * k by omega]
  split_ifs with h1
  · rw [show ℓ₁ + ℓ₂ - k = k + 1 by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  · rfl

/-- Compatibility arithmetic helper for `Real.modSphericalBesselIScaledDivPow`: under
`k ≤ min ℓ₁ ℓ₂`, the residual exponent `ℓ₁ + ℓ₂ - 2 * k` equals `1` if and only if `ℓ₁` and `ℓ₂`
differ by `1` and `k` is their minimum. -/
public theorem add_sub_two_mul_eq_one_iff {ℓ₁ ℓ₂ k : ℕ} (hk : k ≤ min ℓ₁ ℓ₂) :
    ℓ₁ + ℓ₂ - 2 * k = 1 ↔ (ℓ₂ = ℓ₁ + 1 ∧ k = ℓ₁) ∨ (ℓ₁ = ℓ₂ + 1 ∧ k = ℓ₂) := by
  omega

/-! ### Modified spherical Bessel function of the second kind `Real.modSphericalBesselK` -/

/-- Macdonald's modified spherical Bessel function of the second kind
`k_n(x) = √(2 / (π * x)) * K_{n + 1/2}(x)` for `0 < x`, totalized by `0` on `x ≤ 0`. -/
@[expose, pp_nodot]
public def modSphericalBesselK (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then sqrt (2 / (π * x)) * besselK (n + 1 / 2) x else 0

/-- Unfolds `Real.modSphericalBesselK` to its piecewise definition. -/
public theorem modSphericalBesselK_def (n : ℕ) (x : ℝ) :
    modSphericalBesselK n x =
      if 0 < x then sqrt (2 / (π * x)) * besselK (n + 1 / 2) x else 0 := rfl

@[simp, grind =]
public theorem modSphericalBesselK_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphericalBesselK n x = sqrt (2 / (π * x)) * besselK (n + 1 / 2) x :=
  ite_eq_left hx

@[simp, grind =]
public theorem modSphericalBesselK_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    modSphericalBesselK n x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Strict positivity `0 < modSphericalBesselK n x` for `0 < x`. -/
public theorem modSphericalBesselK_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < modSphericalBesselK n x := by
  rw [modSphericalBesselK_of_pos n hx]
  exact mul_pos (sqrt_pos.mpr (by positivity)) (besselK_pos _ hx)

/-- Closed form `k_0(x) = exp (-x) / x` for `0 < x`. -/
public theorem modSphericalBesselK_zero_eq {x : ℝ} (hx : 0 < x) :
    modSphericalBesselK 0 x = exp (-x) / x := by
  rw [modSphericalBesselK_of_pos 0 hx, Nat.cast_zero, zero_add, besselK_one_half hx,
    ← mul_assoc, ← sqrt_mul (by positivity : 0 ≤ 2 / (π * x)),
    show 2 / (π * x) * (π / (2 * x)) = (x⁻¹) ^ 2 by field_simp [pi_ne_zero, hx.ne'],
    sqrt_sq (inv_nonneg.mpr hx.le), inv_mul_eq_div]

/-- Closed form `k_1(x) = exp (-x) / x * (1 + 1 / x)` for `0 < x`. -/
public theorem modSphericalBesselK_one_eq {x : ℝ} (hx : 0 < x) :
    modSphericalBesselK 1 x = exp (-x) / x * (1 + 1 / x) := by
  rw [modSphericalBesselK_of_pos 1 hx, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    besselK_three_halves hx, ← mul_assoc, ← mul_assoc,
    ← sqrt_mul (by positivity : 0 ≤ 2 / (π * x)),
    show 2 / (π * x) * (π / (2 * x)) = (x⁻¹) ^ 2 by field_simp [pi_ne_zero, hx.ne'],
    sqrt_sq (inv_nonneg.mpr hx.le)]
  ring

/-- `Real.modSphericalBesselK n` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
public theorem contDiffOn_modSphericalBesselK_Ioi (n : ℕ) :
    ContDiffOn ℝ ∞ (modSphericalBesselK n) (Ioi 0) := by
  have hfac : ContDiffOn ℝ ∞ (fun x : ℝ ↦ √(2 / π) * x ^ (-1 / 2 : ℝ)) (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ (hx : 0 < _) ↦ hx.ne')
  refine (hfac.mul (contDiffOn_besselK_Ioi ((n : ℝ) + 1 / 2))).congr fun x (hx : 0 < x) ↦ ?_
  rw [modSphericalBesselK_of_pos n hx, show 2 / (π * x) = (2 / π) * x⁻¹ by ring,
    sqrt_mul (by positivity), sqrt_inv, rpow_neg_one_half_eq_inv_sqrt hx]

/-- Contiguous three-term recurrence `k_{n+2}(x) - k_n(x) = (2n + 3) / x * k_{n+1}(x)` for
`0 < x`. -/
public theorem modSphericalBesselK_add_two_sub (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphericalBesselK (n + 2) x - modSphericalBesselK n x =
      (2 * (n : ℝ) + 3) / x * modSphericalBesselK (n + 1) x := by
  rw [modSphericalBesselK_of_pos (n + 2) hx, modSphericalBesselK_of_pos n hx,
    modSphericalBesselK_of_pos (n + 1) hx]
  have hrec := besselK_add_one_sub_besselK_sub_one ((n : ℝ) + 3 / 2) hx
  rw [show (n : ℝ) + 3 / 2 + 1 = ((n + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show (n : ℝ) + 3 / 2 - 1 = (n : ℝ) + 1 / 2 by ring,
    show 2 * ((n : ℝ) + 3 / 2) = 2 * (n : ℝ) + 3 by ring] at hrec
  rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 by push_cast; ring]
  linear_combination sqrt (2 / (π * x)) * hrec

/-- Derivative `k_n'(x) = (n / x) * k_n(x) - k_{n+1}(x)` for `0 < x`. -/
public theorem hasDerivAt_modSphericalBesselK (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (modSphericalBesselK n)
      ((n : ℝ) / x * modSphericalBesselK n x - modSphericalBesselK (n + 1) x) x := by
  have hev : modSphericalBesselK n =ᶠ[𝓝 x]
      fun y ↦ √(2 / π) * ((fun w : ℝ ↦ w ^ (-1 / 2 : ℝ)) *
        besselK ((n : ℝ) + 1 / 2)) y := by
    filter_upwards [eventually_gt_nhds hx] with y (hy : 0 < y)
    dsimp only [Pi.mul_apply]
    rw [modSphericalBesselK_of_pos n hy, show 2 / (π * y) = (2 / π) * y⁻¹ by ring,
      sqrt_mul (by positivity), sqrt_inv, rpow_neg_one_half_eq_inv_sqrt hy]
    ring
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * x ^ (-3 / 2 : ℝ)) x := by
    simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring] using
      (hasDerivAt_id' x).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hx.ne')
  have hdK : HasDerivAt (besselK ((n : ℝ) + 1 / 2))
      (((n : ℝ) + 1 / 2) / x * besselK ((n : ℝ) + 1 / 2) x -
        besselK ((n : ℝ) + 1 / 2 + 1) x) x := by
    refine (hasDerivAt_besselK ((n : ℝ) + 1 / 2) hx).congr_deriv ?_
    rw [← deriv_besselK_eq_neg_add_div ((n : ℝ) + 1 / 2) hx,
      deriv_besselK ((n : ℝ) + 1 / 2) hx]
  have hd := ((hpow.mul hdK).const_mul √(2 / π)).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hsqrt_x : √(2 / (π * x)) = √(2 / π) * x ^ (-1 / 2 : ℝ) := by
    rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
      rpow_neg_one_half_eq_inv_sqrt hx]
  have hrpow3 : x ^ (-3 / 2 : ℝ) = x⁻¹ * x ^ (-1 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -1 + (-1 / 2) by ring, rpow_add hx, rpow_neg_one]
  rw [modSphericalBesselK_of_pos n hx, modSphericalBesselK_of_pos (n + 1) hx,
    show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2 + 1 by push_cast; ring, hsqrt_x, hrpow3]
  field_simp [hx.ne']
  ring

/-- Derivative formula `deriv (modSphericalBesselK n) x = (n / x) * k_n(x) - k_{n+1}(x)` for
`0 < x`. -/
public theorem deriv_modSphericalBesselK (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (modSphericalBesselK n) x =
      (n : ℝ) / x * modSphericalBesselK n x - modSphericalBesselK (n + 1) x :=
  (hasDerivAt_modSphericalBesselK n hx).deriv

/-- Order-zero derivative `HasDerivAt (modSphericalBesselK 0) (-modSphericalBesselK 1 x) x` for
`0 < x`. -/
public theorem hasDerivAt_modSphericalBesselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (modSphericalBesselK 0) (-modSphericalBesselK 1 x) x := by
  simpa using hasDerivAt_modSphericalBesselK 0 hx

/-- Derivative formula `deriv (modSphericalBesselK 0) x = -modSphericalBesselK 1 x` for `0 < x`. -/
public theorem deriv_modSphericalBesselK_zero {x : ℝ} (hx : 0 < x) :
    deriv (modSphericalBesselK 0) x = -modSphericalBesselK 1 x :=
  (hasDerivAt_modSphericalBesselK_zero hx).deriv

/-- Order-lowering derivative `k_{n+1}'(x) = -k_n(x) - ((n + 2) / x) * k_{n+1}(x)` for `0 < x`. -/
public theorem hasDerivAt_modSphericalBesselK_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (modSphericalBesselK (n + 1))
      (-modSphericalBesselK n x - ((n : ℝ) + 2) / x * modSphericalBesselK (n + 1) x) x := by
  refine (hasDerivAt_modSphericalBesselK (n + 1) hx).congr_deriv ?_
  have hrec := modSphericalBesselK_add_two_sub n hx
  push_cast at hrec ⊢
  field_simp [hx.ne'] at hrec ⊢
  linarith

/-- **Modified spherical Bessel differential equation** for `Real.modSphericalBesselK n` on
`(0, ∞)`: `x^2 k_n''(x) + 2 x k_n'(x) - (x^2 + n(n+1)) k_n(x) = 0`. -/
public theorem sq_mul_deriv_deriv_modSphericalBesselK_sub (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (modSphericalBesselK n)) x + 2 * x * deriv (modSphericalBesselK n) x -
      (x ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * modSphericalBesselK n x = 0 := by
  have hev : deriv (modSphericalBesselK n) =ᶠ[𝓝 x]
      fun y ↦ (n : ℝ) / y * modSphericalBesselK n y - modSphericalBesselK (n + 1) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_modSphericalBesselK n hy
  have hdiv : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-(n : ℝ) / x ^ 2) x := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_inv hx.ne').const_mul (n : ℝ)).congr_deriv (by ring)
  have hd2 := ((hdiv.mul (hasDerivAt_modSphericalBesselK n hx)).sub
    (hasDerivAt_modSphericalBesselK_succ n hx)).congr_of_eventuallyEq hev
  rw [hd2.deriv, deriv_modSphericalBesselK n hx]
  field_simp [hx.ne']
  ring

/-- Lommel cross-product identity `i_n(x) * k_{n+1}(x) + i_{n+1}(x) * k_n(x) = 1 / x^2` for
`0 < x`. -/
public theorem modSphericalBesselI_mul_modSphericalBesselK_add_one_add (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    modSphericalBesselI n x * modSphericalBesselK (n + 1) x +
      modSphericalBesselI (n + 1) x * modSphericalBesselK n x = 1 / x ^ 2 := by
  rw [modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI n hx,
    modSphericalBesselI_eq_sqrt_pi_div_two_mul_besselI (n + 1) hx,
    modSphericalBesselK_of_pos n hx, modSphericalBesselK_of_pos (n + 1) hx]
  have hlom := besselI_mul_besselK_add_one_add ((n : ℝ) + 1 / 2) hx
  rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at hlom
  have hsqrt : √(π / (2 * x)) * √(2 / (π * x)) = 1 / x := by
    rw [← sqrt_mul (by positivity : 0 ≤ π / (2 * x)),
      show π / (2 * x) * (2 / (π * x)) = (1 / x) ^ 2 by field_simp [pi_ne_zero, hx.ne'],
      sqrt_sq (by positivity)]
  calc √(π / (2 * x)) * besselI (↑n + 1 / 2) x *
          (√(2 / (π * x)) * besselK (↑(n + 1) + 1 / 2) x) +
        √(π / (2 * x)) * besselI (↑(n + 1) + 1 / 2) x *
          (√(2 / (π * x)) * besselK (↑n + 1 / 2) x)
      = (√(π / (2 * x)) * √(2 / (π * x))) *
          (besselI (↑n + 1 / 2) x * besselK (↑(n + 1) + 1 / 2) x +
            besselI (↑(n + 1) + 1 / 2) x * besselK (↑n + 1 / 2) x) := by ring
    _ = (1 / x) * (1 / x) := by rw [hsqrt, hlom]
    _ = 1 / x ^ 2 := by ring

/-- **Wronskian of `i_n` and `k_n`**: for `0 < x`,
`i_n(x) * k_n'(x) - i_n'(x) * k_n(x) = -(1 / x^2)`. -/
public theorem wronskian_modSphericalBesselI_modSphericalBesselK (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphericalBesselI n x * deriv (modSphericalBesselK n) x -
      deriv (modSphericalBesselI n) x * modSphericalBesselK n x = -(1 / x ^ 2) := by
  rw [deriv_modSphericalBesselK n hx, deriv_modSphericalBesselI_add n hx.ne']
  linear_combination -(modSphericalBesselI_mul_modSphericalBesselK_add_one_add n hx)

/-- Exact formula for the logarithmic-derivative jump between `i_n` and `k_n`: for `0 < r`,
`i_n'(r) / i_n(r) - k_n'(r) / k_n(r) = 1 / (r^2 * i_n(r) * k_n(r))`. -/
public theorem deriv_div_modSphericalBesselI_sub_deriv_div_modSphericalBesselK_eq (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    deriv (modSphericalBesselI n) r / modSphericalBesselI n r -
        deriv (modSphericalBesselK n) r / modSphericalBesselK n r =
      1 / (r ^ 2 * modSphericalBesselI n r * modSphericalBesselK n r) := by
  have hi : modSphericalBesselI n r ≠ 0 := (modSphericalBesselI_pos n hr).ne'
  have hk : modSphericalBesselK n r ≠ 0 := (modSphericalBesselK_pos n hr).ne'
  have hw := wronskian_modSphericalBesselI_modSphericalBesselK n hr
  field_simp [hr.ne', hi, hk] at hw ⊢
  linarith

/-- Strict positivity of the logarithmic-derivative jump
`0 < i_n'(r) / i_n(r) - k_n'(r) / k_n(r)` for all `n : ℕ` and `0 < r`. -/
public theorem deriv_div_modSphericalBesselI_sub_deriv_div_modSphericalBesselK_pos (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    0 < deriv (modSphericalBesselI n) r / modSphericalBesselI n r -
      deriv (modSphericalBesselK n) r / modSphericalBesselK n r := by
  rw [deriv_div_modSphericalBesselI_sub_deriv_div_modSphericalBesselK_eq n hr]
  have hi := modSphericalBesselI_pos n hr
  have hk := modSphericalBesselK_pos n hr
  positivity

end Real

end
