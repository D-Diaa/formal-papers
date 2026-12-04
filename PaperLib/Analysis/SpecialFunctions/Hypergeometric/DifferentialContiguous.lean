module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Differential Contiguous Relations for Gauss and Regularized Hypergeometric Functions

Unit-disk and entire terminating-polynomial calculus, ODEs, differential contiguous relations, and
prefactor `HasDerivAt` identities for `ordinaryHypergeometric` (`₂F₁`) and
`Complex.regularizedGaussHGFun` (`₂F̃₁`), including `Complex` and `Real` specializations
(`Complex.deriv_ordinaryHypergeometric_contiguous_pred`,
`Complex.deriv_ordinaryHypergeometric_contiguous_pred_div`,
`Complex.deriv_ordinaryHypergeometric_contiguous_succ`,
`Real.deriv_ordinaryHypergeometric_contiguous_pred`,
`Real.deriv_ordinaryHypergeometric_contiguous_pred_div`,
`Real.deriv_ordinaryHypergeometric_contiguous_succ`, `Real.ordinaryHypergeometric_neg_natCast_ode`,
`Real.deriv_ordinaryHypergeometric_neg_natCast_contiguous_pred`,
`Real.deriv_ordinaryHypergeometric_neg_natCast_contiguous_succ`).
-/

public section
noncomputable section
open Filter Finset Polynomial
open scoped Nat Topology

section Helpers

private lemma inv_fac_eq_mul_succ_complex (k : ℕ) :
    ((k ! : ℂ))⁻¹ = ((k + 1 : ℕ) : ℂ) * (((k + 1)! : ℂ))⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

private lemma add_mul_poch {R : Type*} [CommRing R] (m : ℕ) (a : R) :
    ((m : R) + a) * (ascPochhammer R m).eval a = a * (ascPochhammer R m).eval (a + 1) := by
  rw [add_comm (m : R) a, mul_comm, ← ascPochhammer_succ_eval,
    Hypergeometric.ascPochhammer_eval_succ_left]

private lemma poch_eval_ne_zero_le {𝕂 : Type*} [RCLike 𝕂] {c : 𝕂} {n m : ℕ}
    (hc : ∀ k ≤ n, c + k ≠ 0) (hm : m ≤ n) : (ascPochhammer 𝕂 (m + 1)).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hjc⟩
  exact hc j (by omega) (by linear_combination hjc)

private lemma hasSum_mul_pow_shift {𝕂 : Type*} [RCLike 𝕂] (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]; simp only [range_one, sum_singleton, ↓reduceIte, sub_zero,
    Nat.add_one_ne_zero, Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasSum_mul_pow_deriv {𝕂 : Type*} [RCLike 𝕂] {d : ℕ → 𝕂} {z f' : 𝕂}
    (hf1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * d (n + 1) * z ^ n) f') :
    HasSum (fun n : ℕ ↦ (n : 𝕂) * d n * z ^ n) (z * f') :=
  (hasSum_mul_pow_shift (fun m ↦ ((m : 𝕂) + 1) * d (m + 1)) z f' hf1).congr_fun fun n ↦ by
    cases n with | zero => simp | succ m => simp

private lemma hasSum_contiguous_pred_core {𝕂 : Type*} [RCLike 𝕂] {f f' fShift : 𝕂}
    {d d' : ℕ → 𝕂} {b c α z : 𝕂} (hf : HasSum (fun n : ℕ ↦ d n * z ^ n) f)
    (hf1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * d (n + 1) * z ^ n) f')
    (hg : HasSum (fun n : ℕ ↦ d' n * z ^ n) fShift) (h0 : (c - 1) * d 0 = α * d' 0)
    (hstep : ∀ m : ℕ, (c + m) * d (m + 1) - ((m : 𝕂) + b) * d m = α * d' (m + 1)) :
    z * (1 - z) * f' = (b * z - (c - 1)) * f + α * fShift := by
  have hzf' := hasSum_mul_pow_deriv hf1
  have hL1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + (c - 1)) * d n * z ^ n) (z * f' + (c - 1) * f) :=
    (hzf'.add (hf.mul_left (c - 1))).congr_fun fun n ↦ by ring
  have hL2 := hasSum_mul_pow_shift (fun m ↦ ((m : 𝕂) + b) * d m) z (z * f' + b * f)
    ((hzf'.add (hf.mul_left b)).congr_fun fun m ↦ by ring)
  linear_combination (hL1.sub hL2).unique ((hg.mul_left α).congr_fun fun n ↦ by
    cases n with
    | zero => simp [h0]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
      linear_combination z ^ (m + 1) * hstep m)

private lemma hasSum_contiguous_succ_core {𝕂 : Type*} [RCLike 𝕂] {f f' fShift : 𝕂}
    {d d' : ℕ → 𝕂} {a β z : 𝕂} (hf : HasSum (fun n : ℕ ↦ d n * z ^ n) f)
    (hf1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * d (n + 1) * z ^ n) f')
    (hg : HasSum (fun n : ℕ ↦ d' n * z ^ n) fShift)
    (hstep : ∀ m : ℕ, ((m : 𝕂) + a) * d m - ((m : 𝕂) + 1) * d (m + 1) = β * d' m) :
    (z - 1) * f' = -a * f + β * fShift := by
  have hL : HasSum (fun m : ℕ ↦ (((m : 𝕂) + a) * d m - ((m : 𝕂) + 1) * d (m + 1)) * z ^ m)
      ((z - 1) * f' + a * f) := by
    rw [show (z - 1) * f' + a * f = z * f' + a * f - f' by ring]
    exact (((hasSum_mul_pow_deriv hf1).add (hf.mul_left a)).sub hf1).congr_fun fun m ↦ by ring
  linear_combination hL.unique ((hg.mul_left β).congr_fun fun m ↦ by rw [hstep m]; ring)

private lemma hasSum_ode_core {𝕂 : Type*} [RCLike 𝕂] {f f' f'' : 𝕂} {d : ℕ → 𝕂}
    {a b c z : 𝕂} (hf0 : HasSum (fun n : ℕ ↦ d n * z ^ n) f)
    (hf1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * d (n + 1) * z ^ n) f')
    (hf2 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 2) * ((n : 𝕂) + 1) * d (n + 2) * z ^ n) f'')
    (hode : ∀ n : ℕ, (c + n) * (((n : 𝕂) + 1) * d (n + 1)) = (a + n) * (b + n) * d n) :
    z * (1 - z) * f'' + (c - (a + b + 1) * z) * f' - a * b * f = 0 := by
  have hzf2 : HasSum (fun n : ℕ ↦ (n : 𝕂) * ((n : 𝕂) + 1) * d (n + 1) * z ^ n) (z * f'') :=
    (hasSum_mul_pow_shift _ z f'' hf2).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]; ring
  have hz2f2 : HasSum (fun n : ℕ ↦ (n : 𝕂) * ((n : 𝕂) - 1) * d n * z ^ n) (z ^ 2 * f'') := by
    have h := hasSum_mul_pow_shift _ z _ hzf2; rw [← mul_assoc, ← sq] at h
    exact h.congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]; ring
  have hcomb := (hzf2.add (hf1.mul_left c)).sub
    ((hz2f2.add ((hasSum_mul_pow_deriv hf1).mul_left (a + b + 1))).add (hf0.mul_left (a * b)))
  linear_combination hcomb.unique ((hasSum_zero (α := 𝕂)).congr_fun fun n ↦ by
    have hn := hode n; linear_combination z ^ n * hn)

private lemma mul_succ_hgCoeff {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂} (hc : c ≠ 0) (n : ℕ) :
    ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, Hypergeometric.ascPochhammer_eval_succ_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv, mul_inv]; field_simp [hc, Nat.cast_add_one_ne_zero n]

private lemma gauss_coeff_recurrence_local {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) (n : ℕ)
    (hc : (ascPochhammer 𝕂 (n + 1)).eval c ≠ 0) :
    (c + n) * (((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  have hcn : c + (n : 𝕂) ≠ 0 := right_ne_zero_of_mul (ascPochhammer_succ_eval n c ▸ hc)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv, mul_inv]; field_simp [Nat.cast_add_one_ne_zero n, hcn]

private lemma hgCoeff_contiguous_pred {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂} (hc1 : c ≠ 1)
    (m : ℕ) (hcm1 : (ascPochhammer 𝕂 (m + 1)).eval c ≠ 0) :
    (c + m) * ordinaryHypergeometricCoefficient a b c (m + 1) -
        ((m : 𝕂) + b) * ordinaryHypergeometricCoefficient a b c m =
      (c - 1) * ordinaryHypergeometricCoefficient (a - 1) b (c - 1) (m + 1) := by
  have hcm := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ m) hcm1
  have hcn : c + (m : 𝕂) ≠ 0 := right_ne_zero_of_mul (ascPochhammer_succ_eval m c ▸ hcm1)
  simp only [ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_succ_eval m a, Hypergeometric.ascPochhammer_eval_succ_left m (a - 1),
    sub_add_cancel, ascPochhammer_succ_eval m b, ascPochhammer_succ_eval m c,
    Hypergeometric.ascPochhammer_eval_succ_left m (c - 1), sub_add_cancel, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hcm, hcn, sub_ne_zero.mpr hc1, Nat.cast_add_one_ne_zero m,
    Nat.cast_ne_zero.mpr m.factorial_ne_zero]; ring

private lemma hgCoeff_contiguous_succ {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂} (hc0 : c ≠ 0)
    (m : ℕ) (hcm1 : (ascPochhammer 𝕂 (m + 1)).eval c ≠ 0) :
    ((m : 𝕂) + a) * ordinaryHypergeometricCoefficient a b c m -
        ((m : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1) =
      a * (c - b) / c * ordinaryHypergeometricCoefficient (a + 1) b (c + 1) m := by
  have hc1m : (ascPochhammer 𝕂 m).eval (c + 1) ≠ 0 :=
    right_ne_zero_of_mul (Hypergeometric.ascPochhammer_eval_succ_left m c ▸ hcm1)
  have hcn : c + (m : 𝕂) ≠ 0 := right_ne_zero_of_mul (ascPochhammer_succ_eval m c ▸ hcm1)
  have hcm : (ascPochhammer 𝕂 m).eval c = c * (ascPochhammer 𝕂 m).eval (c + 1) / (c + m) := by
    rw [eq_div_iff hcn, ← ascPochhammer_succ_eval m c,
      Hypergeometric.ascPochhammer_eval_succ_left m c]
  have ha := add_mul_poch m a
  simp only [ordinaryHypergeometricCoefficient]
  rw [show ((m : 𝕂) + a) * ((m ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 m).eval a *
      (ascPochhammer 𝕂 m).eval b * ((ascPochhammer 𝕂 m).eval c)⁻¹) = (m ! : 𝕂)⁻¹ *
      (a * (ascPochhammer 𝕂 m).eval (a + 1)) * (ascPochhammer 𝕂 m).eval b *
      (c * (ascPochhammer 𝕂 m).eval (c + 1) / (c + m))⁻¹ by rw [← hcm, ← ha]; ring]
  rw [Hypergeometric.ascPochhammer_eval_succ_left m a, ascPochhammer_succ_eval m b,
    Hypergeometric.ascPochhammer_eval_succ_left m c, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_add_one_ne_zero m, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    hc0, hc1m, hcn]; ring

private lemma poch_eval_ofReal (k : ℕ) (r : ℝ) :
    (ascPochhammer ℂ k).eval (r : ℂ) = (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom ((ascPochhammer ℝ k).eval r)
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]; rfl

private lemma hg_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by
    simp only [smul_eq_mul]; push_cast; rw [poch_eval_ofReal, poch_eval_ofReal, poch_eval_ofReal]

end Helpers

/-! ### 1. Unit-Disk and Entire Calculus for `Complex.regularizedGaussHGFun` -/

namespace Complex

private lemma coeff_reg_deriv (a b c : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (k + 1) =
      a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [Hypergeometric.ascPochhammer_eval_succ_left k a,
    Hypergeometric.ascPochhammer_eval_succ_left k b, inv_fac_eq_mul_succ_complex k,
    show c + (1 : ℂ) + (k : ℂ) = c + ((k + 1 : ℕ) : ℂ) by push_cast; ring]; push_cast; ring

private lemma coeff_reg_ode (a b c : ℂ) (k : ℕ) :
    (c + k) * (((k : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (k + 1)) =
      (a + k) * (b + k) * (regularizedGaussHGFunSeries a b c).coeff k := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv, ascPochhammer_succ_eval]
  rw [show c + ((k + 1 : ℕ) : ℂ) = c + (k : ℂ) + 1 by push_cast; ring,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + (k : ℂ)), inv_fac_eq_mul_succ_complex k]
  push_cast; ring

private lemma coeff_reg_contiguous_pred (a b c : ℂ) (m : ℕ) :
    (c + m) * (regularizedGaussHGFunSeries a b c).coeff (m + 1) -
        ((m : ℂ) + b) * (regularizedGaussHGFunSeries a b c).coeff m =
      (regularizedGaussHGFunSeries (a - 1) b (c - 1)).coeff (m + 1) := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [ascPochhammer_succ_eval m a, Hypergeometric.ascPochhammer_eval_succ_left m (a - 1),
    sub_add_cancel, ascPochhammer_succ_eval m b,
    show c - 1 + ((m + 1 : ℕ) : ℂ) = c + (m : ℂ) by push_cast; ring,
    show c + ((m + 1 : ℕ) : ℂ) = c + (m : ℂ) + 1 by push_cast; ring,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + (m : ℂ)), inv_fac_eq_mul_succ_complex m]
  push_cast; ring

private lemma coeff_reg_contiguous_succ (a b c : ℂ) (m : ℕ) :
    ((m : ℂ) + a) * (regularizedGaussHGFunSeries a b c).coeff m -
        ((m : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (m + 1) =
      a * (c - b) * (regularizedGaussHGFunSeries (a + 1) b (c + 1)).coeff m := by
  have ha := add_mul_poch m a
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  rw [show ((m : ℂ) + a) * ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b *
      ((m ! : ℂ)⁻¹ * (Gamma (c + m))⁻¹)) = a * (ascPochhammer ℂ m).eval (a + 1) *
      (ascPochhammer ℂ m).eval b * ((m ! : ℂ)⁻¹ * (Gamma (c + m))⁻¹) by rw [← ha]; ring,
    Hypergeometric.ascPochhammer_eval_succ_left m a, ascPochhammer_succ_eval m b,
    show c + 1 + (m : ℂ) = c + (m : ℂ) + 1 by ring,
    show c + ((m + 1 : ℕ) : ℂ) = c + (m : ℂ) + 1 by push_cast; ring,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + (m : ℂ)), inv_fac_eq_mul_succ_complex m]
  push_cast; ring

/-- On `‖z‖ < 1`, `Complex.regularizedGaussHGFunSeries a b c` sums to `regularizedGaussHGFun`. -/
theorem hasSum_regularizedGaussHGFunSeries (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (regularizedGaussHGFun a b c z) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  exact ((regularizedGaussHGFunSeries a b c).hasSum hmem).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]; simp [mul_comm]

/-- For all `a b c : ℂ`, `Complex.regularizedGaussHGFun a b c` is analytic on `Metric.eball 0 1`. -/
theorem analyticOnNhd_regularizedGaussHGFun (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.eball 0 1) :=
  (regularizedGaussHGFunSeries a b c).analyticOnNhd.mono
    (Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c))

/-- When `a = -(n : ℂ)`, `Complex.regularizedGaussHGFun (-(n : ℂ)) b c` is entire on `ℂ`. -/
theorem analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left (n : ℕ) (b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun (-(n : ℂ)) b c) Set.univ := by
  have h := (regularizedGaussHGFunSeries (-(n : ℂ)) b c).analyticOnNhd
  rwa [radius_regularizedGaussHGFunSeries_eq_top_of_left, Metric.eball_top] at h

/-- When `b = -(n : ℂ)`, `Complex.regularizedGaussHGFun a (-(n : ℂ)) c` is entire on `ℂ`. -/
theorem analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_right (a : ℂ) (n : ℕ) (c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun a (-(n : ℂ)) c) Set.univ := by
  rw [regularizedGaussHGFun_symm]
  exact analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left n a c

/-- Finite-sum evaluation of `Complex.regularizedGaussHGFun (-(n : ℂ)) b c z` on `ℂ`. -/
theorem regularizedGaussHGFun_neg_natCast_eq_sum (n : ℕ) (b c z : ℂ) :
    regularizedGaussHGFun (-(n : ℂ)) b c z =
      ∑ k ∈ range (n + 1), (regularizedGaussHGFunSeries (-(n : ℂ)) b c).coeff k * z ^ k := by
  have hsum : HasSum (fun k : ℕ ↦ (regularizedGaussHGFunSeries (-(n : ℂ)) b c).coeff k * z ^ k)
      (regularizedGaussHGFun (-(n : ℂ)) b c z) :=
    ((regularizedGaussHGFunSeries (-(n : ℂ)) b c).hasSum (by
      rw [radius_regularizedGaussHGFunSeries_eq_top_of_left, Metric.eball_top]; trivial)).congr_fun
      fun k ↦ by rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]; simp [mul_comm]
  rw [← hsum.tsum_eq, tsum_eq_sum (s := range (n + 1))]
  exact fun k hk ↦ by
    simp [coeff_regularizedGaussHGFunSeries,
      ascPochhammer_eval_neg_natCast_of_lt (show n < k by rw [mem_range, not_lt] at hk; omega)]

private lemma summable_norm_reg (a b c : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * r ^ n) := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0]; exact ENNReal.ofReal_lt_one.mpr hr1)
  exact ((regularizedGaussHGFunSeries a b c).summable_norm_apply hmem).congr fun n ↦ by
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_comm]

/-- Unconditional derivative shift for `Complex.regularizedGaussHGFun` on `‖z‖ < 1`. -/
theorem hasDerivAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  let g : ℕ → ℂ → ℂ := fun m w ↦ (regularizedGaussHGFunSeries a b c).coeff m * w ^ m
  let g' : ℕ → ℂ → ℂ := fun m w ↦
    (m : ℂ) * (regularizedGaussHGFunSeries a b c).coeff m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | n + 1 => ‖a * b‖ * (‖(regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n‖ * R ^ n)
  have hu : Summable u := (summable_nat_add_iff 1).mp
    ((summable_norm_reg (a + 1) (b + 1) (c + 1) hR0.le hR1).mul_left _)
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul _).congr_deriv (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → ‖g' m w‖ ≤ u m := fun m w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]; rw [Nat.add_sub_cancel, Nat.cast_succ, coeff_reg_deriv a b c n,
        norm_mul, norm_mul, norm_pow, mul_assoc]; gcongr
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) (hasSum_regularizedGaussHGFunSeries a b c (z :=
      0) (by simp)).summable hzR
  have hfun : regularizedGaussHGFun a b c =ᶠ[𝓝 z] fun w : ℂ ↦ ∑' m, g m w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    exact (hasSum_regularizedGaussHGFunSeries a b c
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)).tsum_eq.symm
  refine (hd.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hsum_rhs : HasSum (fun m : ℕ ↦ g' m z)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) := by
    rw [← hasSum_nat_add_iff' 1, show ∑ i ∈ range 1, g' i z = 0 by simp [g'], sub_zero]
    exact ((hasSum_regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b)).congr_fun fun n ↦ by
        dsimp only [g']; rw [Nat.add_sub_cancel, Nat.cast_succ, coeff_reg_deriv a b c n, mul_assoc]
  exact hsum_rhs.tsum_eq

/-- Unconditional `deriv` formula for `Complex.regularizedGaussHGFun` on `‖z‖ < 1`. -/
theorem deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (regularizedGaussHGFun a b c) z =
      a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z :=
  (hasDerivAt_regularizedGaussHGFun a b c hz).deriv

private lemma hasSum_deriv_reg (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) * z ^ n)
      (deriv (regularizedGaussHGFun a b c) z) := by
  rw [deriv_regularizedGaussHGFun a b c hz]
  exact ((hasSum_regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1) hz).mul_left
    (a * b)).congr_fun fun n ↦ by linear_combination z ^ n * coeff_reg_deriv a b c n

/-- Gauss's hypergeometric ODE for `Complex.regularizedGaussHGFun` on `‖z‖ < 1`. -/
theorem regularizedGaussHGFun_ode (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (regularizedGaussHGFun a b c)) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFun a b c) z -
      a * b * regularizedGaussHGFun a b c z = 0 := by
  have hd_nhd : deriv (regularizedGaussHGFun a b c) =ᶠ[𝓝 z]
      fun w ↦ a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    exact deriv_regularizedGaussHGFun a b c (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hf2 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 2) * ((m : ℂ) + 1) *
      (regularizedGaussHGFunSeries a b c).coeff (m + 2) * z ^ m)
      (deriv (deriv (regularizedGaussHGFun a b c)) z) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz).const_mul (a * b)).deriv]
    refine (((hasSum_regularizedGaussHGFunSeries (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) hz).mul_left
      ((a + 1) * (b + 1))).mul_left (a * b)).congr_fun fun m ↦ ?_
    have h1 := coeff_reg_deriv a b c (m + 1); have h2 := coeff_reg_deriv (a + 1) (b + 1) (c + 1) m
    push_cast at h1 ⊢; linear_combination ((m : ℂ) + 1) * z ^ m * h1 + (a * b) * z ^ m * h2
  exact hasSum_ode_core (hasSum_regularizedGaussHGFunSeries a b c hz) (hasSum_deriv_reg a b c hz)
    hf2 (coeff_reg_ode a b c)

private lemma eq_of_analyticOnNhd_univ_ball {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (hball : ∀ w : ℂ, ‖w‖ < 1 → f w = g w) (z : ℂ) :
    f z = g z :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ 0)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun w hw ↦
      hball w (by simpa [Metric.mem_ball, dist_zero_right] using hw)) (Set.mem_univ z)

/-- Entire hypergeometric ODE for `Complex.regularizedGaussHGFun (-(n : ℂ)) b c` on `ℂ`. -/
theorem regularizedGaussHGFun_neg_natCast_ode (n : ℕ) (b c z : ℂ) :
    z * (1 - z) * deriv (deriv (regularizedGaussHGFun (-(n : ℂ)) b c)) z +
      (c - (-(n : ℂ) + b + 1) * z) * deriv (regularizedGaussHGFun (-(n : ℂ)) b c) z -
      -(n : ℂ) * b * regularizedGaussHGFun (-(n : ℂ)) b c z = 0 :=
  have hf := analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left n b c
  eq_of_analyticOnNhd_univ_ball
    ((((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul hf.deriv.deriv).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul hf.deriv)).sub
      (analyticOnNhd_const.mul hf))
    analyticOnNhd_const (fun _ hw ↦ regularizedGaussHGFun_ode (-(n : ℂ)) b c hw) z

private lemma coeff_reg_ofReal (a b c : ℝ) (n : ℕ) :
    (regularizedGaussHGFunSeries (a : ℂ) (b : ℂ) (c : ℂ)).coeff n =
      ((((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) /
        ((n ! : ℝ) * Real.Gamma (c + n)) : ℝ) : ℂ) := by
  rw [coeff_regularizedGaussHGFunSeries, poch_eval_ofReal, poch_eval_ofReal,
    show (c : ℂ) + (n : ℂ) = ((c + (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal]
  push_cast; rfl

/-- On `|x| < 1`, `Complex.regularizedGaussHGFun a b c x` has zero imaginary part. -/
theorem regularizedGaussHGFun_ofReal_im (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    (regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).im = 0 := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_eq_abs] using hx
  refine (hasSum_im (hasSum_regularizedGaussHGFunSeries (a : ℂ) (b : ℂ) (c : ℂ) hx_norm)).unique ?_
  simpa only [show ∀ n : ℕ, ((regularizedGaussHGFunSeries (a : ℂ) (b : ℂ) (c : ℂ)).coeff n *
    (x : ℂ) ^ n).im = 0 from fun n ↦ by rw [coeff_reg_ofReal]; norm_cast] using hasSum_zero

/-- Real-series `HasSum` specialization of `Complex.regularizedGaussHGFun` for `a, b, c : ℝ`. -/
theorem hasSum_regularizedGaussHGFun_ofReal_re (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) /
        ((n ! : ℝ) * Real.Gamma (c + n)) * x ^ n)
      (regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_eq_abs] using hx
  exact (hasSum_re (hasSum_regularizedGaussHGFunSeries (a : ℂ) (b : ℂ) (c : ℂ) hx_norm)).congr_fun
    fun n ↦ by rw [coeff_reg_ofReal]; norm_cast

/-- Real-parameter finite-sum evaluation of `Complex.regularizedGaussHGFun (-n) b c x` on `ℝ`. -/
theorem regularizedGaussHGFun_ofReal_neg_natCast_eq_sum (n : ℕ) (b c x : ℝ) :
    regularizedGaussHGFun (-(n : ℂ)) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((∑ k ∈ range (n + 1), ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval b) /
          ((k ! : ℝ) * Real.Gamma (c + k)) * x ^ k : ℝ) : ℂ) := by
  rw [regularizedGaussHGFun_neg_natCast_eq_sum, ofReal_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [show (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; rfl, coeff_reg_ofReal]; push_cast; rfl

/-- Real `HasDerivAt` for `t ↦ (Complex.regularizedGaussHGFun a b c t).re` on `|x| < 1`. -/
theorem hasDerivAt_regularizedGaussHGFun_ofReal_re (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ (regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (t : ℂ)).re)
      (a * b * (regularizedGaussHGFun ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) ((c + 1 : ℝ) : ℂ)
        (x : ℂ)).re) x := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_eq_abs] using hx
  refine (reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) hx_norm).comp_ofReal).congr_deriv ?_
  change (((a : ℂ) * (b : ℂ)) * _).re = _
  rw [show (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) by push_cast; rfl, mul_re]
  simp [ofReal_add, ofReal_one]

end Complex

namespace Real

/-- Bridge between real `ordinaryHypergeometric a b c x / Real.Gamma c` and
`Complex.regularizedGaussHGFun` whenever `c + k ≠ 0` (`∀ k : ℕ`). -/
theorem ordinaryHypergeometric_div_Gamma_eq (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0) (x : ℝ) :
    ((ordinaryHypergeometric a b c x / Real.Gamma c : ℝ) : ℂ) =
      Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hcC : ∀ k : ℕ, (c : ℂ) ≠ -(k : ℂ) := fun k hk ↦
    hc k (Complex.ofReal_injective (by simpa using (by linear_combination hk : (c : ℂ) + k = 0)))
  rw [Complex.ofReal_div, ← hg_ofReal, ← Complex.Gamma_ofReal,
    Complex.ordinaryHypergeometric_div_Gamma_eq hcC]

end Real

/-! ### 2. Differential Contiguous Relations for `ordinaryHypergeometric` -/

namespace Hypergeometric

section UnitBallContiguous
variable {𝕂 : Type*} [RCLike 𝕂]

private lemma hasSum_deriv_hg (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n)
      (deriv (ordinaryHypergeometric a b c) z) := by
  rw [deriv_ordinaryHypergeometric a b hc hz]
  exact ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
    (a * b / c)).congr_fun fun m ↦ by
      linear_combination z ^ m * mul_succ_hgCoeff a b (by simpa using hc 0) m

/-- Polynomial-cleared `_pred` differential contiguous relation on `‖z‖ < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_pred (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (ordinaryHypergeometric a b c) z =
      (b * z - (c - 1)) * ordinaryHypergeometric a b c z +
        (c - 1) * ordinaryHypergeometric (a - 1) b (c - 1) z :=
  hasSum_contiguous_pred_core (hasSum_ordinaryHypergeometric a b c hz)
    (hasSum_deriv_hg a b hc hz) (hasSum_ordinaryHypergeometric (a - 1) b (c - 1) hz)
    (by simp [ordinaryHypergeometricCoefficient])
    fun m ↦ hgCoeff_contiguous_pred a b hc1 m (poch_eval_ne_zero_le (fun k _ ↦ hc k) (le_refl m))

/-- Division form of `_pred` differential contiguous relation (`z ≠ 0`, `‖z‖ < 1`). -/
theorem deriv_ordinaryHypergeometric_contiguous_pred_div (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    (1 - z) * deriv (ordinaryHypergeometric a b c) z =
      (b - (c - 1) / z) * ordinaryHypergeometric a b c z +
        ((c - 1) / z) * ordinaryHypergeometric (a - 1) b (c - 1) z := by
  have h := deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 hz
  field_simp [hz0]; linear_combination h

/-- `HasDerivAt` form of `_pred` differential contiguous relation (`z ≠ 0`, `‖z‖ < 1`). -/
theorem hasDerivAt_ordinaryHypergeometric_contiguous_pred (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (((b * z - (c - 1)) * ordinaryHypergeometric a b c z +
          (c - 1) * ordinaryHypergeometric (a - 1) b (c - 1) z) / (z * (1 - z))) z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
  refine (hasDerivAt_ordinaryHypergeometric a b hc hz).congr_deriv ?_
  rw [← deriv_ordinaryHypergeometric a b hc hz,
    ← deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 hz]; field_simp [hz0, h1z]

/-- Polynomial-cleared `_succ` differential contiguous relation on `‖z‖ < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_succ (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    (z - 1) * deriv (ordinaryHypergeometric a b c) z =
      -a * ordinaryHypergeometric a b c z +
        (a * (c - b) / c) * ordinaryHypergeometric (a + 1) b (c + 1) z :=
  hasSum_contiguous_succ_core (hasSum_ordinaryHypergeometric a b c hz)
    (hasSum_deriv_hg a b hc hz) (hasSum_ordinaryHypergeometric (a + 1) b (c + 1) hz)
    fun m ↦ hgCoeff_contiguous_succ a b (by simpa using hc 0) m
      (poch_eval_ne_zero_le (fun k _ ↦ hc k) (le_refl m))

/-- `HasDerivAt` form of `_succ` differential contiguous relation (`‖z‖ < 1`). -/
theorem hasDerivAt_ordinaryHypergeometric_contiguous_succ (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      ((-a * ordinaryHypergeometric a b c z +
          (a * (c - b) / c) * ordinaryHypergeometric (a + 1) b (c + 1) z) / (z - 1)) z := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
  refine (hasDerivAt_ordinaryHypergeometric a b hc hz).congr_deriv ?_
  rw [← deriv_ordinaryHypergeometric a b hc hz,
    ← deriv_ordinaryHypergeometric_contiguous_succ a b hc hz]; field_simp [hz1]

end UnitBallContiguous

section TerminatingContiguous

/-- Finite-sum evaluation of terminating `₂F₁(a, -n; c; z)`. -/
theorem ordinaryHypergeometric_neg_natCast_right_eq_sum {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (a : K) (n : ℕ) (c z : K) :
    ordinaryHypergeometric a (-(n : K)) c z =
      ∑ k ∈ range (n + 1), ordinaryHypergeometricCoefficient a (-(n : K)) c k * z ^ k := by
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_neg_natCast_eq_sum]
  exact sum_congr rfl fun k _ ↦ by simp only [ordinaryHypergeometricCoefficient]; ring

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma hasDerivAt_sum_range_pow (n : ℕ) (d : ℕ → 𝕂) (z : 𝕂) :
    HasDerivAt (fun w : 𝕂 ↦ ∑ k ∈ range (n + 1), d k * w ^ k)
      (∑ k ∈ range n, ((k : 𝕂) + 1) * d (k + 1) * z ^ k) z := by
  refine (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k z).const_mul (d k)).congr_deriv ?_
  rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel, Nat.cast_succ]; ring

private lemma hasSum_of_vanish_gt {d : ℕ → 𝕂} {N : ℕ} (hd : ∀ k : ℕ, N < k → d k = 0) (z : 𝕂) :
    HasSum (fun k : ℕ ↦ d k * z ^ k) (∑ k ∈ range (N + 1), d k * z ^ k) :=
  hasSum_sum_of_ne_finset_zero (s := range (N + 1)) fun k hk ↦ by
    rw [mem_range, not_lt] at hk; rw [hd k hk, zero_mul]

private lemma hasSum_deriv_of_vanish_gt {f : 𝕂 → 𝕂} {d : ℕ → 𝕂} {N : ℕ}
    (hf : ∀ w, f w = ∑ k ∈ range (N + 1), d k * w ^ k) (hd : ∀ k : ℕ, N < k → d k = 0) (z : 𝕂) :
    HasSum (fun k : ℕ ↦ ((k : 𝕂) + 1) * d (k + 1) * z ^ k) (deriv f z) := by
  rw [show deriv f z = ∑ k ∈ range N, ((k : 𝕂) + 1) * d (k + 1) * z ^ k from
    funext hf ▸ (hasDerivAt_sum_range_pow N d z).deriv]
  exact hasSum_sum_of_ne_finset_zero (s := range N) fun k hk ↦ by
    rw [mem_range, not_lt] at hk; rw [hd (k + 1) (Nat.lt_succ_of_le hk), mul_zero, zero_mul]

private lemma hasSum_deriv2_of_vanish_gt {f : 𝕂 → 𝕂} {d : ℕ → 𝕂} {N : ℕ}
    (hf : ∀ w, f w = ∑ k ∈ range (N + 1), d k * w ^ k) (hd : ∀ k : ℕ, N < k → d k = 0) (z : 𝕂) :
    HasSum (fun k : ℕ ↦ ((k : 𝕂) + 2) * ((k : 𝕂) + 1) * d (k + 2) * z ^ k) (deriv (deriv f) z) := by
  rw [show deriv f = fun w ↦ ∑ k ∈ range N, ((k : 𝕂) + 1) * d (k + 1) * w ^ k from
    funext fun w ↦ funext hf ▸ (hasDerivAt_sum_range_pow N d w).deriv]
  cases N with
  | zero =>
    simp only [range_zero, sum_empty, deriv_const']
    exact hasSum_zero.congr_fun fun k ↦ by rw [hd (k + 2) (by omega), mul_zero, zero_mul]
  | succ m =>
    rw [(hasDerivAt_sum_range_pow m (fun k ↦ ((k : 𝕂) + 1) * d (k + 1)) z).deriv]
    refine (hasSum_sum_of_ne_finset_zero (s := range m) fun k hk ↦ ?_).congr_fun fun k ↦ by
      push_cast; ring
    rw [mem_range, not_lt] at hk; rw [hd (k + 2) (by omega), mul_zero, mul_zero, zero_mul]

private lemma hgCoeff_neg_natCast_left_vanish (n : ℕ) (b c : 𝕂) (k : ℕ) (hk : n < k) :
    ordinaryHypergeometricCoefficient (-(n : 𝕂)) b c k = 0 := by
  simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hk]

private lemma hgCoeff_neg_natCast_right_vanish (a : 𝕂) (n : ℕ) (c : 𝕂) (k : ℕ) (hk : n < k) :
    ordinaryHypergeometricCoefficient a (-(n : 𝕂)) c k = 0 := by
  simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hk]

/-- Entire `HasDerivAt` formula for terminating `₂F₁(-n, b; c; z)` on `𝕂` (`c ≠ 0`). -/
theorem hasDerivAt_ordinaryHypergeometric_neg_natCast_left (n : ℕ) (b : 𝕂) {c : 𝕂}
    (hc0 : c ≠ 0) (z : 𝕂) :
    HasDerivAt (ordinaryHypergeometric (-(n : 𝕂)) b c)
      (-(n : 𝕂) * b / c * ordinaryHypergeometric (-(n : 𝕂) + 1) (b + 1) (c + 1) z) z := by
  rw [show (ordinaryHypergeometric (-(n : 𝕂)) b c : 𝕂 → 𝕂) =
    fun w ↦ ∑ k ∈ range (n + 1), ordinaryHypergeometricCoefficient (-(n : 𝕂)) b c k * w ^ k from
    funext (ordinaryHypergeometric_neg_natCast_eq_sum n b c)]
  refine (hasDerivAt_sum_range_pow n _ z).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    have hrew : -((m + 1 : ℕ) : 𝕂) + 1 = -(m : 𝕂) := by push_cast; ring
    rw [hrew, ordinaryHypergeometric_neg_natCast_eq_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have h := mul_succ_hgCoeff (-((m + 1 : ℕ) : 𝕂)) b hc0 k; rw [hrew] at h
    linear_combination z ^ k * h

/-- Entire `deriv` formula for terminating `₂F₁(-n, b; c; z)` on `𝕂` (`c ≠ 0`). -/
theorem deriv_ordinaryHypergeometric_neg_natCast_left (n : ℕ) (b : 𝕂) {c : 𝕂}
    (hc0 : c ≠ 0) (z : 𝕂) :
    deriv (ordinaryHypergeometric (-(n : 𝕂)) b c) z =
      -(n : 𝕂) * b / c * ordinaryHypergeometric (-(n : 𝕂) + 1) (b + 1) (c + 1) z :=
  (hasDerivAt_ordinaryHypergeometric_neg_natCast_left n b hc0 z).deriv

/-- Entire hypergeometric ODE for terminating `₂F₁(-n, b; c; z)` on `𝕂`. -/
theorem ordinaryHypergeometric_neg_natCast_ode (n : ℕ) (b : 𝕂) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (z : 𝕂) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric (-(n : 𝕂)) b c)) z +
      (c - (-(n : 𝕂) + b + 1) * z) * deriv (ordinaryHypergeometric (-(n : 𝕂)) b c) z -
      -(n : 𝕂) * b * ordinaryHypergeometric (-(n : 𝕂)) b c z = 0 := by
  have hf := ordinaryHypergeometric_neg_natCast_eq_sum n b c
  have hd := hgCoeff_neg_natCast_left_vanish (𝕂 := 𝕂) n b c
  refine hasSum_ode_core (hf z ▸ hasSum_of_vanish_gt hd z) (hasSum_deriv_of_vanish_gt hf hd z)
    (hasSum_deriv2_of_vanish_gt hf hd z) fun k ↦ ?_
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · exact gauss_coeff_recurrence_local _ b c k (poch_eval_ne_zero_le hc hlt.le)
  · simp [hd (k + 1) (Nat.lt_succ_self k)]
  · simp [hd (k + 1) (by omega), hd k hgt]

/-- Entire hypergeometric ODE for terminating `₂F₁(a, -n; c; z)` on `𝕂`. -/
theorem ordinaryHypergeometric_neg_natCast_right_ode (a : 𝕂) (n : ℕ) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (z : 𝕂) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric a (-(n : 𝕂)) c)) z +
      (c - (a + -(n : 𝕂) + 1) * z) * deriv (ordinaryHypergeometric a (-(n : 𝕂)) c) z -
      a * -(n : 𝕂) * ordinaryHypergeometric a (-(n : 𝕂)) c z = 0 := by
  rw [show (ordinaryHypergeometric a (-(n : 𝕂)) c : 𝕂 → 𝕂) =
    ordinaryHypergeometric (-(n : 𝕂)) a c from funext (ordinaryHypergeometric_symm a _ c),
    add_comm a (-(n : 𝕂)), mul_comm a (-(n : 𝕂))]
  exact ordinaryHypergeometric_neg_natCast_ode n a hc z

/-- Entire terminating `_pred` differential contiguous relation for `₂F₁(-n, b; c; z)`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_contiguous_pred (n : ℕ) (b : 𝕂) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (hc1 : c ≠ 1) (z : 𝕂) :
    z * (1 - z) * deriv (ordinaryHypergeometric (-(n : 𝕂)) b c) z =
      (b * z - (c - 1)) * ordinaryHypergeometric (-(n : 𝕂)) b c z +
        (c - 1) * ordinaryHypergeometric (-(n : 𝕂) - 1) b (c - 1) z := by
  have hf := ordinaryHypergeometric_neg_natCast_eq_sum n b c
  have hd := hgCoeff_neg_natCast_left_vanish (𝕂 := 𝕂) n b c
  have hrew : -(n : 𝕂) - 1 = -((n + 1 : ℕ) : 𝕂) := by push_cast; ring
  have hg : HasSum (fun k : ℕ ↦
      ordinaryHypergeometricCoefficient (-(n : 𝕂) - 1) b (c - 1) k * z ^ k)
      (ordinaryHypergeometric (-(n : 𝕂) - 1) b (c - 1) z) := by
    rw [hrew, ordinaryHypergeometric_neg_natCast_eq_sum (n + 1) b (c - 1) z]
    exact hasSum_of_vanish_gt (hgCoeff_neg_natCast_left_vanish (n + 1) b (c - 1)) z
  refine hasSum_contiguous_pred_core (hf z ▸ hasSum_of_vanish_gt hd z)
    (hasSum_deriv_of_vanish_gt hf hd z) hg (by simp [ordinaryHypergeometricCoefficient]) fun m ↦ ?_
  by_cases hmn : m ≤ n
  · exact hgCoeff_contiguous_pred (-(n : 𝕂)) b hc1 m (poch_eval_ne_zero_le hc hmn)
  · rw [hd m (Nat.lt_of_not_le hmn), hd (m + 1) (by omega),
      show ordinaryHypergeometricCoefficient (-(n : 𝕂) - 1) b (c - 1) (m + 1) = 0 from
        hrew ▸ hgCoeff_neg_natCast_left_vanish (n + 1) b (c - 1) (m + 1) (by omega)]; ring

/-- Entire terminating `_succ` differential contiguous relation for `₂F₁(-n, b; c; z)`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_contiguous_succ (n : ℕ) (b : 𝕂) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (z : 𝕂) :
    (z - 1) * deriv (ordinaryHypergeometric (-(n : 𝕂)) b c) z =
      -(-(n : 𝕂)) * ordinaryHypergeometric (-(n : 𝕂)) b c z +
        (-(n : 𝕂) * (c - b) / c) * ordinaryHypergeometric (-(n : 𝕂) + 1) b (c + 1) z := by
  cases n with
  | zero =>
    have hfun : (ordinaryHypergeometric (0 : 𝕂) b c : 𝕂 → 𝕂) = fun _ ↦ 1 := funext fun w ↦ by
      rw [show (0 : 𝕂) = -((0 : ℕ) : 𝕂) by simp, ordinaryHypergeometric_neg_natCast_eq_sum]
      simp [ordinaryHypergeometricCoefficient]
    simp [hfun]
  | succ m =>
    have hrew : -((m + 1 : ℕ) : 𝕂) + 1 = -(m : 𝕂) := by push_cast; ring
    have hf := ordinaryHypergeometric_neg_natCast_eq_sum (m + 1) b c
    have hd := hgCoeff_neg_natCast_left_vanish (𝕂 := 𝕂) (m + 1) b c
    have hg : HasSum (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (-((m + 1 : ℕ) : 𝕂) + 1) b (c + 1) k * z ^ k)
        (ordinaryHypergeometric (-((m + 1 : ℕ) : 𝕂) + 1) b (c + 1) z) := by
      rw [hrew, ordinaryHypergeometric_neg_natCast_eq_sum m b (c + 1) z]
      exact hasSum_of_vanish_gt (hgCoeff_neg_natCast_left_vanish m b (c + 1)) z
    refine hasSum_contiguous_succ_core (hf z ▸ hasSum_of_vanish_gt hd z)
      (hasSum_deriv_of_vanish_gt hf hd z) hg fun k ↦ ?_
    have hd' : ∀ j, m < j →
        ordinaryHypergeometricCoefficient (-((m + 1 : ℕ) : 𝕂) + 1) b (c + 1) j = 0 :=
      fun j hj ↦ hrew ▸ hgCoeff_neg_natCast_left_vanish m b (c + 1) j hj
    rcases lt_trichotomy k (m + 1) with hlt | rfl | hgt
    · exact hgCoeff_contiguous_succ _ b (by simpa using hc 0 (Nat.zero_le _)) k
        (poch_eval_ne_zero_le hc (by omega))
    · rw [hd (m + 2) (Nat.lt_succ_self (m + 1)), hd' (m + 1) (Nat.lt_succ_self m)]; push_cast; ring
    · rw [hd k hgt, hd (k + 1) (by omega), hd' k (by omega)]; ring

/-- Entire terminating `_pred` differential contiguous relation when `b = -(n : 𝕂)`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_right_contiguous_pred (a : 𝕂) (n : ℕ) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (hc1 : c ≠ 1) (z : 𝕂) :
    z * (1 - z) * deriv (ordinaryHypergeometric a (-(n : 𝕂)) c) z =
      (-(n : 𝕂) * z - (c - 1)) * ordinaryHypergeometric a (-(n : 𝕂)) c z +
        (c - 1) * ordinaryHypergeometric (a - 1) (-(n : 𝕂)) (c - 1) z := by
  have hf := ordinaryHypergeometric_neg_natCast_right_eq_sum a n c
  have hd := hgCoeff_neg_natCast_right_vanish (𝕂 := 𝕂) a n c
  have hd' := hgCoeff_neg_natCast_right_vanish (𝕂 := 𝕂) (a - 1) n (c - 1)
  refine hasSum_contiguous_pred_core (hf z ▸ hasSum_of_vanish_gt hd z)
    (hasSum_deriv_of_vanish_gt hf hd z)
    (ordinaryHypergeometric_neg_natCast_right_eq_sum (a - 1) n (c - 1) z ▸
      hasSum_of_vanish_gt hd' z) (by simp [ordinaryHypergeometricCoefficient]) fun m ↦ ?_
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hgCoeff_contiguous_pred a (-(n : 𝕂)) hc1 m (poch_eval_ne_zero_le hc hlt.le)
  · rw [hd (m + 1) (Nat.lt_succ_self m), hd' (m + 1) (Nat.lt_succ_self m)]; ring
  · rw [hd m hgt, hd (m + 1) (by omega), hd' (m + 1) (by omega)]; ring

/-- Entire terminating `_succ` differential contiguous relation when `b = -(n : 𝕂)`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_right_contiguous_succ (a : 𝕂) (n : ℕ) {c : 𝕂}
    (hc : ∀ k ≤ n, c + k ≠ 0) (z : 𝕂) :
    (z - 1) * deriv (ordinaryHypergeometric a (-(n : 𝕂)) c) z =
      -a * ordinaryHypergeometric a (-(n : 𝕂)) c z +
        (a * (c - -(n : 𝕂)) / c) * ordinaryHypergeometric (a + 1) (-(n : 𝕂)) (c + 1) z := by
  have hf := ordinaryHypergeometric_neg_natCast_right_eq_sum a n c
  have hd := hgCoeff_neg_natCast_right_vanish (𝕂 := 𝕂) a n c
  have hd' := hgCoeff_neg_natCast_right_vanish (𝕂 := 𝕂) (a + 1) n (c + 1)
  refine hasSum_contiguous_succ_core (hf z ▸ hasSum_of_vanish_gt hd z)
    (hasSum_deriv_of_vanish_gt hf hd z)
    (ordinaryHypergeometric_neg_natCast_right_eq_sum (a + 1) n (c + 1) z ▸
      hasSum_of_vanish_gt hd' z) fun k ↦ ?_
  by_cases hkn : k ≤ n
  · exact hgCoeff_contiguous_succ a (-(n : 𝕂)) (by simpa using hc 0 (Nat.zero_le _)) k
      (poch_eval_ne_zero_le hc hkn)
  · rw [hd k (Nat.lt_of_not_le hkn), hd (k + 1) (by omega), hd' k (Nat.lt_of_not_le hkn)]; ring

end TerminatingContiguous
end Hypergeometric

namespace Complex

/-- Complex `_pred` differential contiguous relation for `ordinaryHypergeometric` on `‖z‖ < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_pred (a b : ℂ) {c z : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (ordinaryHypergeometric a b c) z =
      (b * z - (c - 1)) * ordinaryHypergeometric a b c z +
        (c - 1) * ordinaryHypergeometric (a - 1) b (c - 1) z :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 hz

/-- Complex division form of `_pred` differential contiguous relation (`z ≠ 0`, `‖z‖ < 1`). -/
theorem deriv_ordinaryHypergeometric_contiguous_pred_div (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    (1 - z) * deriv (ordinaryHypergeometric a b c) z =
      (b - (c - 1) / z) * ordinaryHypergeometric a b c z +
        ((c - 1) / z) * ordinaryHypergeometric (a - 1) b (c - 1) z :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_pred_div a b hc hc1 hz0 hz

/-- Complex `_succ` differential contiguous relation for `ordinaryHypergeometric` on `‖z‖ < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_succ (a b : ℂ) {c z : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hz : ‖z‖ < 1) :
    (z - 1) * deriv (ordinaryHypergeometric a b c) z =
      -a * ordinaryHypergeometric a b c z +
        (a * (c - b) / c) * ordinaryHypergeometric (a + 1) b (c + 1) z :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_succ a b hc hz

end Complex

namespace Real

/-- Real `_pred` differential contiguous relation for `ordinaryHypergeometric` on `|x| < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_pred (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hc1 : c ≠ 1) (hx : |x| < 1) :
    x * (1 - x) * deriv (ordinaryHypergeometric a b c) x =
      (b * x - (c - 1)) * ordinaryHypergeometric a b c x +
        (c - 1) * ordinaryHypergeometric (a - 1) b (c - 1) x :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 (by simpa using hx)

/-- Real division form of `_pred` differential contiguous relation (`x ≠ 0`, `|x| < 1`). -/
theorem deriv_ordinaryHypergeometric_contiguous_pred_div (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hx0 : x ≠ 0) (hx : |x| < 1) :
    (1 - x) * deriv (ordinaryHypergeometric a b c) x =
      (b - (c - 1) / x) * ordinaryHypergeometric a b c x +
        ((c - 1) / x) * ordinaryHypergeometric (a - 1) b (c - 1) x :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_pred_div a b hc hc1 hx0 (by simpa using hx)

/-- Real `_succ` differential contiguous relation for `ordinaryHypergeometric` on `|x| < 1`. -/
theorem deriv_ordinaryHypergeometric_contiguous_succ (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : |x| < 1) :
    (x - 1) * deriv (ordinaryHypergeometric a b c) x =
      -a * ordinaryHypergeometric a b c x +
        (a * (c - b) / c) * ordinaryHypergeometric (a + 1) b (c + 1) x :=
  Hypergeometric.deriv_ordinaryHypergeometric_contiguous_succ a b hc (by simpa using hx)

/-- Real entire terminating hypergeometric ODE for `₂F₁(-n, b; c; x)` on `ℝ`. -/
theorem ordinaryHypergeometric_neg_natCast_ode (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k ≤ n, c + k ≠ 0) (x : ℝ) :
    x * (1 - x) * deriv (deriv (ordinaryHypergeometric (-(n : ℝ)) b c)) x +
      (c - (-(n : ℝ) + b + 1) * x) * deriv (ordinaryHypergeometric (-(n : ℝ)) b c) x -
      -(n : ℝ) * b * ordinaryHypergeometric (-(n : ℝ)) b c x = 0 :=
  Hypergeometric.ordinaryHypergeometric_neg_natCast_ode n b hc x

/-- Real entire terminating `_pred` differential contiguous relation on `ℝ`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_contiguous_pred (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k ≤ n, c + k ≠ 0) (hc1 : c ≠ 1) (x : ℝ) :
    x * (1 - x) * deriv (ordinaryHypergeometric (-(n : ℝ)) b c) x =
      (b * x - (c - 1)) * ordinaryHypergeometric (-(n : ℝ)) b c x +
        (c - 1) * ordinaryHypergeometric (-(n : ℝ) - 1) b (c - 1) x :=
  Hypergeometric.deriv_ordinaryHypergeometric_neg_natCast_contiguous_pred n b hc hc1 x

/-- Real entire terminating `_succ` differential contiguous relation on `ℝ`. -/
theorem deriv_ordinaryHypergeometric_neg_natCast_contiguous_succ (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k ≤ n, c + k ≠ 0) (x : ℝ) :
    (x - 1) * deriv (ordinaryHypergeometric (-(n : ℝ)) b c) x =
      -(-(n : ℝ)) * ordinaryHypergeometric (-(n : ℝ)) b c x +
        (-(n : ℝ) * (c - b) / c) * ordinaryHypergeometric (-(n : ℝ) + 1) b (c + 1) x :=
  Hypergeometric.deriv_ordinaryHypergeometric_neg_natCast_contiguous_succ n b hc x

end Real

/-! ### 3. Differential Contiguous Relations for `Complex.regularizedGaussHGFun` -/

namespace Complex

/-- Unconditional `_pred` relation for `Complex.regularizedGaussHGFun` on `‖z‖ < 1`. -/
theorem deriv_regularizedGaussHGFun_contiguous_pred (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (regularizedGaussHGFun a b c) z =
      (b * z - (c - 1)) * regularizedGaussHGFun a b c z +
        regularizedGaussHGFun (a - 1) b (c - 1) z := by
  have h0 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - 1); rw [sub_add_cancel] at h0
  simpa only [one_mul] using hasSum_contiguous_pred_core (α := (1 : ℂ))
    (hasSum_regularizedGaussHGFunSeries a b c hz) (hasSum_deriv_reg a b c hz)
    (hasSum_regularizedGaussHGFunSeries (a - 1) b (c - 1) hz)
    (by simpa only [coeff_regularizedGaussHGFunSeries, Nat.cast_zero, add_zero, ascPochhammer_zero,
      eval_one, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, one_div] using h0.symm)
    (fun m ↦ by simpa only [one_mul] using coeff_reg_contiguous_pred a b c m)

/-- Division form of `Complex.deriv_regularizedGaussHGFun_contiguous_pred` (`z ≠ 0`, `‖z‖ < 1`). -/
theorem deriv_regularizedGaussHGFun_contiguous_pred_div (a b c : ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) :
    (1 - z) * deriv (regularizedGaussHGFun a b c) z =
      (b - (c - 1) / z) * regularizedGaussHGFun a b c z +
        z⁻¹ * regularizedGaussHGFun (a - 1) b (c - 1) z := by
  have h := deriv_regularizedGaussHGFun_contiguous_pred a b c hz
  field_simp [hz0]; linear_combination h

/-- Unconditional `_succ` relation for `Complex.regularizedGaussHGFun` on `‖z‖ < 1`. -/
theorem deriv_regularizedGaussHGFun_contiguous_succ (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (z - 1) * deriv (regularizedGaussHGFun a b c) z =
      -a * regularizedGaussHGFun a b c z +
        a * (c - b) * regularizedGaussHGFun (a + 1) b (c + 1) z :=
  hasSum_contiguous_succ_core (hasSum_regularizedGaussHGFunSeries a b c hz)
    (hasSum_deriv_reg a b c hz)
    (hasSum_regularizedGaussHGFunSeries (a + 1) b (c + 1) hz) (coeff_reg_contiguous_succ a b c)

/-- Entire terminating `_pred` relation for `Complex.regularizedGaussHGFun (-(n : ℂ)) b c`. -/
theorem deriv_regularizedGaussHGFun_neg_natCast_contiguous_pred (n : ℕ) (b c z : ℂ) :
    z * (1 - z) * deriv (regularizedGaussHGFun (-(n : ℂ)) b c) z =
      (b * z - (c - 1)) * regularizedGaussHGFun (-(n : ℂ)) b c z +
        regularizedGaussHGFun (-(n : ℂ) - 1) b (c - 1) z := by
  have hf := analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left n b c
  refine eq_of_analyticOnNhd_univ_ball
    ((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul hf.deriv)
    (((analyticOnNhd_const.mul analyticOnNhd_id |>.sub analyticOnNhd_const).mul hf).add ?_)
    (fun _ hw ↦ deriv_regularizedGaussHGFun_contiguous_pred (-(n : ℂ)) b c hw) z
  rw [show -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) by push_cast; ring]
  exact analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left (n + 1) b (c - 1)

/-- Entire terminating `_succ` relation for `Complex.regularizedGaussHGFun (-(n : ℂ)) b c`. -/
theorem deriv_regularizedGaussHGFun_neg_natCast_contiguous_succ (n : ℕ) (b c z : ℂ) :
    (z - 1) * deriv (regularizedGaussHGFun (-(n : ℂ)) b c) z =
      -(-(n : ℂ)) * regularizedGaussHGFun (-(n : ℂ)) b c z +
        -(n : ℂ) * (c - b) * regularizedGaussHGFun (-(n : ℂ) + 1) b (c + 1) z := by
  have hf := analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left n b c
  refine eq_of_analyticOnNhd_univ_ball ((analyticOnNhd_id.sub analyticOnNhd_const).mul hf.deriv)
    ((analyticOnNhd_const.mul hf).add ?_)
    (fun _ hw ↦ deriv_regularizedGaussHGFun_contiguous_succ (-(n : ℂ)) b c hw) z
  cases n with
  | zero => simpa using analyticOnNhd_const (v := (0 : ℂ))
  | succ m =>
    rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring]
    exact analyticOnNhd_const.mul
      (analyticOnNhd_regularizedGaussHGFun_of_neg_natCast_left m b (c + 1))

end Complex

namespace Real

/-- Real `_pred` differential relation for `Complex.regularizedGaussHGFun` on `|x| < 1`. -/
theorem deriv_regularizedGaussHGFun_ofReal_re_contiguous_pred (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    x * (1 - x) * deriv
        (fun t : ℝ ↦ (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (t : ℂ)).re) x =
      (b * x - (c - 1)) * (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re +
        (Complex.regularizedGaussHGFun ((a - 1 : ℝ) : ℂ) (b : ℂ) ((c - 1 : ℝ) : ℂ)
          (x : ℂ)).re := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := congrArg Complex.re
    (Complex.deriv_regularizedGaussHGFun_contiguous_pred (a : ℂ) (b : ℂ) (c : ℂ) hx_norm)
  rw [Complex.deriv_regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) hx_norm] at hC
  rw [(Complex.hasDerivAt_regularizedGaussHGFun_ofReal_re a b c hx).deriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one] at hC ⊢
  simpa [Complex.mul_re] using hC

/-- Real `_succ` differential relation for `Complex.regularizedGaussHGFun` on `|x| < 1`. -/
theorem deriv_regularizedGaussHGFun_ofReal_re_contiguous_succ (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    (x - 1) * deriv
        (fun t : ℝ ↦ (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (t : ℂ)).re) x =
      -a * (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re +
        a * (c - b) *
          (Complex.regularizedGaussHGFun ((a + 1 : ℝ) : ℂ) (b : ℂ) ((c + 1 : ℝ) : ℂ)
            (x : ℂ)).re := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := congrArg Complex.re
    (Complex.deriv_regularizedGaussHGFun_contiguous_succ (a : ℂ) (b : ℂ) (c : ℂ) hx_norm)
  rw [Complex.deriv_regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) hx_norm] at hC
  rw [(Complex.hasDerivAt_regularizedGaussHGFun_ofReal_re a b c hx).deriv]
  simp only [Complex.ofReal_add, Complex.ofReal_one] at hC ⊢; simpa [Complex.mul_re] using hC

end Real

/-! ### 4. Prefactor Derivative Identities -/

namespace Complex

private lemma hasDerivAt_cpow_mul_one_sub_mul_core {f : ℂ → ℂ} {f' fShift b c α z : ℂ}
    (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) (hf : HasDerivAt f f' z)
    (hpred : z * (1 - z) * f' = (b * z - (c - 1)) * f z + α * fShift) :
    HasDerivAt (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (b - c + 1) * f w)
      (α * z ^ (c - 2) * (1 - z) ^ (b - c) * fShift) z := by
  have h1z := slitPlane_one_sub_of_norm_lt_one hz
  have hp1 : HasDerivAt (fun w : ℂ ↦ w ^ (c - 1)) ((c - 1) * z ^ (c - 2)) z := by
    simpa only [show (c - 1) - 1 = c - 2 by ring] using
      (hasStrictDerivAt_cpow_const (x := z) (c := c - 1) hz_slit).hasDerivAt
  have hp2 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (b - c + 1))
      (-(b - c + 1) * (1 - z) ^ (b - c)) z :=
    ((hasStrictDerivAt_cpow_const (x := 1 - z) (c := b - c + 1) h1z).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id z).const_sub (1 : ℂ))).congr_deriv
      (by rw [show (b - c + 1) - 1 = b - c by ring]; ring)
  have hz1 : z * z ^ (c - 2) = z ^ (c - 1) := by
    nth_rw 1 [← cpow_one z]
    rw [← cpow_add 1 (c - 2) (slitPlane_ne_zero hz_slit), show (1 : ℂ) + (c - 2) = c - 1 by ring]
  have h1z1 : (1 - z) * (1 - z) ^ (b - c) = (1 - z) ^ (b - c + 1) := by
    nth_rw 1 [← cpow_one (1 - z)]
    rw [← cpow_add 1 (b - c) (slitPlane_ne_zero h1z), show (1 : ℂ) + (b - c) = b - c + 1 by ring]
  refine ((hp1.mul hp2).mul hf).congr_deriv ?_; simp only [Pi.mul_apply]
  calc _ = z ^ (c - 2) * (1 - z) ^ (b - c) *
          (((c - 1) * (1 - z) - (b - c + 1) * z) * f z + z * (1 - z) * f') := by
          rw [← hz1, ← h1z1]; ring
    _ = _ := by rw [hpred]; ring

private lemma hasDerivAt_one_sub_cpow_mul_core {f : ℂ → ℂ} {f' fShift a β z : ℂ}
    (hz : ‖z‖ < 1) (hf : HasDerivAt f f' z) (hsucc : (z - 1) * f' = -a * f z + β * fShift) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ a * f w) (-β * (1 - z) ^ (a - 1) * fShift) z := by
  have h1z := slitPlane_one_sub_of_norm_lt_one hz
  have hp : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ a) (-a * (1 - z) ^ (a - 1)) z :=
    ((hasStrictDerivAt_cpow_const (x := 1 - z) (c := a) h1z).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id z).const_sub (1 : ℂ))).congr_deriv (by ring)
  have h1z1 : (1 - z) * (1 - z) ^ (a - 1) = (1 - z) ^ a := by
    nth_rw 1 [← cpow_one (1 - z)]
    rw [← cpow_add 1 (a - 1) (slitPlane_ne_zero h1z), show (1 : ℂ) + (a - 1) = a by ring]
  refine (hp.mul hf).congr_deriv ?_
  calc _ = (1 - z) ^ (a - 1) * (-a * f z - (z - 1) * f') := by rw [← h1z1]; ring
    _ = _ := by rw [hsucc]; ring

/-- Complex prefactor derivative for `_pred` on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem hasDerivAt_cpow_mul_one_sub_mul_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (b - c + 1) * ordinaryHypergeometric a b c w)
      ((c - 1) * z ^ (c - 2) * (1 - z) ^ (b - c) *
        ordinaryHypergeometric (a - 1) b (c - 1) z) z :=
  have hf := hasDerivAt_ordinaryHypergeometric a b hc hz
  hasDerivAt_cpow_mul_one_sub_mul_core hz_slit hz hf
    (hf.deriv ▸ deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 hz)

/-- Complex prefactor derivative for `_succ` on `‖z‖ < 1`. -/
theorem hasDerivAt_one_sub_cpow_mul_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ a * ordinaryHypergeometric a b c w)
      (-(a * (c - b) / c) * (1 - z) ^ (a - 1) *
        ordinaryHypergeometric (a + 1) b (c + 1) z) z := by
  have hf := hasDerivAt_ordinaryHypergeometric a b hc hz
  simpa only [neg_mul] using hasDerivAt_one_sub_cpow_mul_core hz hf
    (hf.deriv ▸ deriv_ordinaryHypergeometric_contiguous_succ a b hc hz)

/-- Unconditional regularized prefactor derivative for `_pred` on `slitPlane ∩ ball 0 1`. -/
theorem hasDerivAt_cpow_mul_one_sub_mul_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w ^ (c - 1) * (1 - w) ^ (b - c + 1) * regularizedGaussHGFun a b c w)
      (z ^ (c - 2) * (1 - z) ^ (b - c) * regularizedGaussHGFun (a - 1) b (c - 1) z) z := by
  have hf := hasDerivAt_regularizedGaussHGFun a b c hz
  simpa only [one_mul] using hasDerivAt_cpow_mul_one_sub_mul_core (α := 1) hz_slit hz hf
    (by simpa only [one_mul] using hf.deriv ▸ deriv_regularizedGaussHGFun_contiguous_pred a b c hz)

/-- Unconditional regularized prefactor derivative for `_succ` on `‖z‖ < 1`. -/
theorem hasDerivAt_one_sub_cpow_mul_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ a * regularizedGaussHGFun a b c w)
      (-a * (c - b) * (1 - z) ^ (a - 1) * regularizedGaussHGFun (a + 1) b (c + 1) z) z := by
  have hf := hasDerivAt_regularizedGaussHGFun a b c hz
  simpa only [neg_mul] using hasDerivAt_one_sub_cpow_mul_core hz hf
    (hf.deriv ▸ deriv_regularizedGaussHGFun_contiguous_succ a b c hz)

end Complex

namespace Real

private lemma hasDerivAt_rpow_mul_one_sub_mul_core {f : ℝ → ℝ} {f' fShift b c α x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hf : HasDerivAt f f' x)
    (hpred : x * (1 - x) * f' = (b * x - (c - 1)) * f x + α * fShift) :
    HasDerivAt (fun t : ℝ ↦ t ^ (c - 1) * (1 - t) ^ (b - c + 1) * f t)
      (α * x ^ (c - 2) * (1 - x) ^ (b - c) * fShift) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ (c - 1)) ((c - 1) * x ^ (c - 2)) x := by
    simpa only [show (c - 1) - 1 = c - 2 by ring] using
      hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 1)
  have hp2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (b - c + 1))
      (-(b - c + 1) * (1 - x) ^ (b - c)) x :=
    ((hasDerivAt_rpow_const (Or.inl h1x.ne') (p := b - c + 1)).comp x
      (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ))).congr_deriv
      (by rw [show (b - c + 1) - 1 = b - c by ring]; ring)
  have hx1 : x * x ^ (c - 2) = x ^ (c - 1) := by
    rw [mul_comm, ← rpow_add_one hx.1.ne', show c - 2 + 1 = c - 1 by ring]
  have h1x1 : (1 - x) * (1 - x) ^ (b - c) = (1 - x) ^ (b - c + 1) := by
    rw [mul_comm, ← rpow_add_one h1x.ne']
  refine ((hp1.mul hp2).mul hf).congr_deriv ?_; simp only [Pi.mul_apply]
  calc _ = x ^ (c - 2) * (1 - x) ^ (b - c) *
          (((c - 1) * (1 - x) - (b - c + 1) * x) * f x + x * (1 - x) * f') := by
          rw [← hx1, ← h1x1]; ring
    _ = _ := by rw [hpred]; ring

private lemma hasDerivAt_one_sub_rpow_mul_core {f : ℝ → ℝ} {f' fShift a β x : ℝ}
    (hx : |x| < 1) (hf : HasDerivAt f f' x) (hsucc : (x - 1) * f' = -a * f x + β * fShift) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ a * f t) (-β * (1 - x) ^ (a - 1) * fShift) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ a) (-a * (1 - x) ^ (a - 1)) x :=
    ((hasDerivAt_rpow_const (Or.inl h1x.ne') (p := a)).comp x
      (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ))).congr_deriv (by ring)
  have h1x1 : (1 - x) * (1 - x) ^ (a - 1) = (1 - x) ^ a := by
    rw [mul_comm, ← rpow_add_one h1x.ne', show a - 1 + 1 = a by ring]
  refine (hp.mul hf).congr_deriv ?_
  calc _ = (1 - x) ^ (a - 1) * (-a * f x - (x - 1) * f') := by rw [← h1x1]; ring
    _ = _ := by rw [hsucc]; ring

/-- Real prefactor derivative for `_pred` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_rpow_mul_one_sub_mul_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc1 : c ≠ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ (c - 1) * (1 - t) ^ (b - c + 1) * ordinaryHypergeometric a b c t)
      ((c - 1) * x ^ (c - 2) * (1 - x) ^ (b - c) *
        ordinaryHypergeometric (a - 1) b (c - 1) x) x :=
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hf := hasDerivAt_ordinaryHypergeometric a b hc (by simpa [Real.norm_eq_abs] using hx_abs)
  hasDerivAt_rpow_mul_one_sub_mul_core hx hf
    (hf.deriv ▸ deriv_ordinaryHypergeometric_contiguous_pred a b hc hc1 hx_abs)

/-- Real prefactor derivative for `_succ` on `|x| < 1`. -/
theorem hasDerivAt_one_sub_rpow_mul_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ a * ordinaryHypergeometric a b c t)
      (-(a * (c - b) / c) * (1 - x) ^ (a - 1) *
        ordinaryHypergeometric (a + 1) b (c + 1) x) x := by
  have hf := hasDerivAt_ordinaryHypergeometric a b hc (by simpa [Real.norm_eq_abs] using hx)
  simpa only [neg_mul] using hasDerivAt_one_sub_rpow_mul_core hx hf
    (hf.deriv ▸ deriv_ordinaryHypergeometric_contiguous_succ a b hc hx)

/-- Real regularized prefactor derivative for `_pred` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_rpow_mul_one_sub_mul_regularizedGaussHGFun_re (a b c : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ t ^ (c - 1) * (1 - t) ^ (b - c + 1) *
        (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (t : ℂ)).re)
      (x ^ (c - 2) * (1 - x) ^ (b - c) *
        (Complex.regularizedGaussHGFun ((a - 1 : ℝ) : ℂ) (b : ℂ) ((c - 1 : ℝ) : ℂ)
          (x : ℂ)).re) x := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hf := Complex.hasDerivAt_regularizedGaussHGFun_ofReal_re a b c hx_abs
  simpa only [one_mul] using hasDerivAt_rpow_mul_one_sub_mul_core (α := 1) hx hf
    (by simpa only [one_mul] using
      hf.deriv ▸ deriv_regularizedGaussHGFun_ofReal_re_contiguous_pred a b c hx_abs)

/-- Real regularized prefactor derivative for `_succ` on `|x| < 1`. -/
theorem hasDerivAt_one_sub_rpow_mul_regularizedGaussHGFun_re (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt
      (fun t : ℝ ↦ (1 - t) ^ a *
        (Complex.regularizedGaussHGFun (a : ℂ) (b : ℂ) (c : ℂ) (t : ℂ)).re)
      (-a * (c - b) * (1 - x) ^ (a - 1) *
        (Complex.regularizedGaussHGFun ((a + 1 : ℝ) : ℂ) (b : ℂ) ((c + 1 : ℝ) : ℂ)
          (x : ℂ)).re) x := by
  have hf := Complex.hasDerivAt_regularizedGaussHGFun_ofReal_re a b c hx
  simpa only [neg_mul] using hasDerivAt_one_sub_rpow_mul_core hx hf
    (hf.deriv ▸ deriv_regularizedGaussHGFun_ofReal_re_contiguous_succ a b c hx)

end Real

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Hypergeometric

/-- Positive witness for `Hypergeometric.deriv_ordinaryHypergeometric_contiguous_pred`. -/
theorem ordinaryHypergeometric_contiguous_pred_witness :
    (1 / 2 : ℝ) * (1 - 1 / 2) * deriv (ordinaryHypergeometric (1 : ℝ) 1 2) (1 / 2 : ℝ) =
      ((1 : ℝ) * (1 / 2) - (2 - 1)) * ordinaryHypergeometric (1 : ℝ) 1 2 (1 / 2 : ℝ) +
        (2 - 1) * (1 : ℝ) ∧
      ordinaryHypergeometric (0 : ℝ) 1 1 (1 / 2 : ℝ) = 1 := by
  have h1 := Real.deriv_ordinaryHypergeometric_contiguous_pred 1 1 (c := 2) (x := 1 / 2)
    (fun _ ↦ ne_of_gt (by positivity)) (by norm_num) (by norm_num)
  have h0 : ordinaryHypergeometric (0 : ℝ) 1 1 (1 / 2 : ℝ) = 1 := by
    rw [show (0 : ℝ) = -((0 : ℕ) : ℝ) by simp, ordinaryHypergeometric_neg_natCast_eq_sum]
    simp [ordinaryHypergeometricCoefficient]
  have harg : ordinaryHypergeometric (1 - 1 : ℝ) 1 (2 - 1) (1 / 2 : ℝ) = 1 := by
    rw [sub_self, show (2 : ℝ) - 1 = 1 by norm_num]; exact h0
  exact ⟨by rw [harg] at h1; exact h1, h0⟩

/-- Positive witness at `z = 1` for terminating contiguous relations and the ODE. -/
theorem ordinaryHypergeometric_neg_natCast_contiguous_witness_at_one :
    ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3 (1 : ℝ) = 2 / 3 ∧
      deriv (ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3) (1 : ℝ) = -1 / 3 ∧
      ((1 : ℝ) * (1 - 1) * deriv (ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3) 1 =
        (1 * 1 - (3 - 1)) * ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3 1 +
          (3 - 1) * ordinaryHypergeometric (-((1 : ℕ) : ℝ) - 1) 1 (3 - 1) 1) ∧
      (((1 : ℝ) - 1) * deriv (ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3) 1 =
        -(-((1 : ℕ) : ℝ)) * ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3 1 +
          (-((1 : ℕ) : ℝ) * (3 - 1) / 3) *
            ordinaryHypergeometric (-((1 : ℕ) : ℝ) + 1) 1 (3 + 1) 1) ∧
      ((1 : ℝ) * (1 - 1) * deriv (deriv (ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3)) 1 +
        (3 - (-((1 : ℕ) : ℝ) + 1 + 1) * 1) *
          deriv (ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3) 1 -
        -((1 : ℕ) : ℝ) * 1 * ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 3 1 = 0) :=
  have hc : ∀ k : ℕ, k ≤ 1 → (3 : ℝ) + k ≠ 0 := fun _ _ ↦ ne_of_gt (by positivity)
  ⟨by rw [ordinaryHypergeometric_neg_natCast_eq_sum 1 1 3 1, sum_range_succ, sum_range_one]
      simp [ordinaryHypergeometricCoefficient]; norm_num,
   by rw [deriv_ordinaryHypergeometric_neg_natCast_left 1 1 (by norm_num) 1,
        show -((1 : ℕ) : ℝ) + 1 = -((0 : ℕ) : ℝ) by simp, ordinaryHypergeometric_neg_natCast_eq_sum]
      simp [ordinaryHypergeometricCoefficient],
   Real.deriv_ordinaryHypergeometric_neg_natCast_contiguous_pred 1 1 (c := 3) hc (by norm_num) 1,
   Real.deriv_ordinaryHypergeometric_neg_natCast_contiguous_succ 1 1 (c := 3) hc 1,
   Real.ordinaryHypergeometric_neg_natCast_ode 1 1 (c := 3) hc 1⟩

private lemma hasDerivAt_one_sub_inv {𝕂 : Type*} [RCLike 𝕂] {z : 𝕂} (h1z : 1 - z ≠ 0) :
    HasDerivAt (fun w : 𝕂 ↦ (1 - w)⁻¹) ((1 - z)⁻¹ ^ 2) z :=
  ((by simpa using (hasDerivAt_id z).const_sub (1 : 𝕂) :
    HasDerivAt (fun w : 𝕂 ↦ 1 - w) (-1 : 𝕂) z).inv h1z).congr_deriv (by rw [inv_pow]; ring)

private lemma hg_two_one_one_eq_inv_sq {𝕂 : Type*} [RCLike 𝕂] {z : 𝕂} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric (2 : 𝕂) 1 1 z = (1 - z)⁻¹ ^ 2 := by
  have hc1 : ∀ n : ℕ, (1 : 𝕂) + n ≠ 0 := fun n ↦ by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)
  have h111 : deriv (ordinaryHypergeometric (1 : 𝕂) 1 1) z =
      ordinaryHypergeometric (2 : 𝕂) 1 1 z := by
    rw [deriv_ordinaryHypergeometric 1 1 hc1 hz, one_mul, div_one, one_mul,
      show (1 : 𝕂) + 1 = 2 by norm_num]
    refine (hasSum_ordinaryHypergeometric 2 2 2 hz).unique
      ((hasSum_ordinaryHypergeometric 2 1 1 hz).congr_fun fun n ↦ ?_)
    have h2_ne : (ascPochhammer 𝕂 n).eval (2 : 𝕂) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact (by rw [← Nat.cast_ofNat, ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega) :
        (2 : 𝕂) + j ≠ 0) (by linear_combination hj)
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, h2_ne]
  have hnhd : ordinaryHypergeometric (1 : 𝕂) 1 1 =ᶠ[𝓝 z] fun w : 𝕂 ↦ (1 - w)⁻¹ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : 𝕂) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    exact (hasSum_ordinaryHypergeometric 1 1 1
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)).unique
      ((hasSum_geometric_of_norm_lt_one
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)).congr_fun fun n ↦ by
          simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
            Nat.cast_ne_zero.mpr n.factorial_ne_zero])
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
  rw [← h111, Filter.EventuallyEq.deriv_eq hnhd, (hasDerivAt_one_sub_inv h1z).deriv]

private lemma deriv_inv_sq_at_half {𝕂 : Type*} [RCLike 𝕂] {f : 𝕂 → 𝕂}
    (hf : ∀ w : 𝕂, ‖w‖ < 1 → f w = (1 - w)⁻¹ ^ 2) : deriv f (1 / 2 : 𝕂) = 16 := by
  have hnhd : f =ᶠ[𝓝 (1 / 2 : 𝕂)] fun w : 𝕂 ↦ (1 - w)⁻¹ ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show (1 / 2 : 𝕂) ∈ Metric.ball (0 : 𝕂) 1 by
      simp [Metric.mem_ball]; norm_num)] with w hw
    exact hf w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  rw [Filter.EventuallyEq.deriv_eq hnhd, ((hasDerivAt_one_sub_inv (by norm_num :
    (1 : 𝕂) - 1 / 2 ≠ 0)).fun_pow 2).deriv]; norm_num

/-- Sharpness counterexample (`c = 1` failure for unregularized `_pred` at `(2, 1, 1, 1 / 2)`). -/
theorem ordinaryHypergeometric_contiguous_pred_c_eq_one_counterexample :
    (∀ n : ℕ, (1 : ℝ) + n ≠ 0) ∧ |(1 / 2 : ℝ)| < 1 ∧
      ordinaryHypergeometric (2 : ℝ) 1 1 (1 / 2 : ℝ) = 4 ∧
      deriv (ordinaryHypergeometric (2 : ℝ) 1 1) (1 / 2 : ℝ) = 16 ∧
      (1 / 2 : ℝ) * (1 - 1 / 2) * deriv (ordinaryHypergeometric (2 : ℝ) 1 1) (1 / 2 : ℝ) ≠
        ((1 : ℝ) * (1 / 2) - (1 - 1)) * ordinaryHypergeometric (2 : ℝ) 1 1 (1 / 2 : ℝ) +
          (1 - 1) * ordinaryHypergeometric (2 - 1 : ℝ) 1 (1 - 1) (1 / 2 : ℝ) := by
  have hval : ordinaryHypergeometric (2 : ℝ) 1 1 (1 / 2 : ℝ) = 4 := by
    rw [hg_two_one_one_eq_inv_sq (by norm_num)]; norm_num
  have hderiv : deriv (ordinaryHypergeometric (2 : ℝ) 1 1) (1 / 2 : ℝ) = 16 :=
    deriv_inv_sq_at_half (fun _ hw ↦ hg_two_one_one_eq_inv_sq hw)
  refine ⟨fun _ ↦ ne_of_gt (by positivity), by norm_num, hval, hderiv, ?_⟩
  rw [hval, hderiv]; norm_num

end Hypergeometric

namespace Complex

/-- Unconditional regularized witness at `c = 0` and `c = 1` (`(2, 1, 1, 1/2)` and
`(1, 1, 0, 1/2)`). -/
theorem regularizedGaussHGFun_contiguous_c_eq_zero_and_one_witness :
    regularizedGaussHGFun (2 : ℂ) 1 1 (1 / 2 : ℂ) = 4 ∧
      deriv (regularizedGaussHGFun (2 : ℂ) 1 1) (1 / 2 : ℂ) = 16 ∧
      regularizedGaussHGFun (1 : ℂ) 1 0 (1 / 2 : ℂ) = 2 ∧
      ((1 / 2 : ℂ) * (1 - 1 / 2) * deriv (regularizedGaussHGFun (2 : ℂ) 1 1) (1 / 2 : ℂ) =
        ((1 : ℂ) * (1 / 2) - (1 - 1)) * regularizedGaussHGFun (2 : ℂ) 1 1 (1 / 2 : ℂ) +
          regularizedGaussHGFun (2 - 1 : ℂ) 1 (1 - 1) (1 / 2 : ℂ)) ∧
      ((1 / 2 : ℂ) * (1 - 1 / 2) * deriv (regularizedGaussHGFun (1 : ℂ) 1 0) (1 / 2 : ℂ) =
        ((1 : ℂ) * (1 / 2) - (0 - 1)) * regularizedGaussHGFun (1 : ℂ) 1 0 (1 / 2 : ℂ) +
          regularizedGaussHGFun (1 - 1 : ℂ) 1 (0 - 1) (1 / 2 : ℂ)) ∧
      (((1 / 2 : ℂ) - 1) * deriv (regularizedGaussHGFun (1 : ℂ) 1 0) (1 / 2 : ℂ) =
        -(1 : ℂ) * regularizedGaussHGFun (1 : ℂ) 1 0 (1 / 2 : ℂ) +
          (1 : ℂ) * (0 - 1) * regularizedGaussHGFun (1 + 1 : ℂ) 1 (0 + 1) (1 / 2 : ℂ)) := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hc1 : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k hk ↦
    Nat.cast_ne_zero.mpr (by omega) (show ((1 + k : ℕ) : ℂ) = 0 by push_cast; linear_combination hk)
  have hfun1 : regularizedGaussHGFun (2 : ℂ) 1 1 = ordinaryHypergeometric (2 : ℂ) 1 1 :=
    funext fun w ↦ by rw [← ordinaryHypergeometric_div_Gamma_eq hc1, Gamma_one, div_one]
  have hval : regularizedGaussHGFun (2 : ℂ) 1 1 (1 / 2 : ℂ) = 4 := by
    rw [hfun1, Hypergeometric.hg_two_one_one_eq_inv_sq hz]; norm_num
  have hderiv : deriv (regularizedGaussHGFun (2 : ℂ) 1 1) (1 / 2 : ℂ) = 16 :=
    Hypergeometric.deriv_inv_sq_at_half fun _ hw ↦ by
      rw [hfun1, Hypergeometric.hg_two_one_one_eq_inv_sq hw]
  have hpred1 := deriv_regularizedGaussHGFun_contiguous_pred 2 1 1 hz
  have h0_val : regularizedGaussHGFun (1 : ℂ) 1 0 (1 / 2 : ℂ) = 2 := by
    have h1 := hpred1; rw [hval, hderiv] at h1; norm_num at h1; linear_combination -h1
  exact ⟨hval, hderiv, h0_val, hpred1, deriv_regularizedGaussHGFun_contiguous_pred 1 1 0 hz,
    deriv_regularizedGaussHGFun_contiguous_succ 1 1 0 hz⟩

end Complex
end
