/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.BesselZero

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Taylor
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian

/-!
# Implicit Function Perturbation of Bessel Zeros

Lommel-Wronskian nonvanishing of `Y_n` and `J_n'` at positive zeros of `J_n` for arbitrary
`n : ℤ`, Implicit Function Theorem perturbation `PaperLib.Real.besselRobinRoot` of the Robin
eigenvalue equation `J_n(k) + β Y_n(k) = 0` near `k₀ = Real.besselJNatZero n m` (`n : ℕ`,
`m ≥ 1`) with its exact derivative and quadratic Taylor remainder, and general filter asymptotic
bounds as `β → 0`. All results hold under standard Lean axioms.

## Main declarations

* `PaperLib.Real.besselYInt_ne_zero_of_besselJ_zero`,
  `PaperLib.Real.deriv_besselJ_int_ne_zero_of_eq_zero`,
  `PaperLib.Real.neg_besselYInt_div_deriv_besselJ_eq`,
  `PaperLib.Real.neg_besselYInt_div_deriv_besselJ_pos`,
  `PaperLib.Real.besselYInt_besselJNatZero_ne_zero`: Lommel-Wronskian nonvanishing `Y_n(k₀) ≠ 0`,
  simplicity `J_n'(k₀) ≠ 0`, and positivity `-Y_n(k₀) / J_n'(k₀) = 2 / (π k₀ J_n'(k₀)²) > 0` at
  every positive root `k₀` of `J_n` (`n : ℤ`).
* `PaperLib.Real.besselRobinRoot`, `PaperLib.Real.besselRobinRoot_zero`,
  `PaperLib.Real.contDiffAt_besselRobinRoot_zero`, `PaperLib.Real.besselRobinRoot_pos`,
  `PaperLib.Real.besselJ_add_mul_besselYInt_besselRobinRoot`,
  `PaperLib.Real.besselRobinRoot_unique`, `PaperLib.Real.hasDerivAt_besselRobinRoot_zero`,
  `PaperLib.Real.deriv_besselRobinRoot_zero`, `PaperLib.Real.besselRobinRoot_taylor_bound`:
  Implicit Function Theorem local branch solving `J_n(k) + β Y_n(k) = 0` near `(j_{n, m}, 0)`
  (`n : ℕ`, `m ≥ 1`), with `C^∞` smoothness, local uniqueness, first derivative, and quadratic
  Taylor remainder.
* `PaperLib.Real.isBigO_besselRobinRoot_sub`,
  `PaperLib.Real.isBigO_besselRobinRoot_linear_remainder`,
  `PaperLib.Real.isBigO_besselRobinRoot_sub_of_isBigO`,
  `PaperLib.Real.isBigO_besselRobinRoot_linear_remainder_of_isBigO`,
  `PaperLib.Real.besselRobinRoot_bound_of_tendsto`,
  `PaperLib.Real.besselRobinRoot_linear_sq_bound_of_tendsto`: general filter big-`O` and
  quantitative asymptotic perturbation bounds.

## References

* E. K. Ifantis and P. D. Siafarikas, *A differential equation for the zeros of Bessel functions*,
  Applicable Analysis (1985), `doi:10.1080/00036818508839574`.
* M. E. H. Ismail and M. E. Muldoon, *Monotonicity of the zeros of a cross-product of Bessel
  functions*, SIAM J. Math. Anal. (1978), `doi:10.1137/0509055`.
* F. Gesztesy and M. Mitrea, *Nonlocal Robin Laplacians and some remarks on a paper by Filonov on
  eigenvalue inequalities*, J. Differential Equations (2009), `doi:10.1016/j.jde.2009.07.007`.
* P. Hartman, *Ordinary Differential Equations*, SIAM, 2002, `doi:10.1137/1.9780898719222`.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Wiley, 1989,
  `doi:10.1002/9783527617210`.

## Tags

Bessel function, Lommel Wronskian, Implicit Function Theorem, Robin eigenvalue, Taylor remainder
-/

noncomputable section

open Asymptotics Filter Real Set Topology
open scoped ContDiff Topology

namespace PaperLib.Real

/-! ### 1. Lommel Wronskian Nonvanishing and Derivative Ratio at Zeros of `J_n` -/

section WronskianNonvanishing

/-- At any positive root `k₀ > 0` of `J_n` (`n : ℤ`), Neumann's function `Y_n(k₀)` is
nonzero. -/
public theorem besselYInt_ne_zero_of_besselJ_zero (n : ℤ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hz : besselJ n k₀ = 0) : besselYInt n k₀ ≠ 0 := by
  have hw := wronskian_besselJ_besselYInt n hk₀
  rw [hz, zero_mul, zero_sub] at hw
  intro hy
  rw [hy, mul_zero, neg_zero] at hw
  exact (div_pos zero_lt_two (mul_pos Real.pi_pos hk₀)).ne hw

/-- At any positive root `k₀ > 0` of `J_n` (`n : ℤ`), `J_n'(k₀) ≠ 0`. -/
public theorem deriv_besselJ_int_ne_zero_of_eq_zero (n : ℤ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hz : besselJ n k₀ = 0) : deriv (besselJ (n : ℝ)) k₀ ≠ 0 := by
  have hw := wronskian_besselJ_besselYInt n hk₀
  rw [hz, zero_mul, zero_sub] at hw
  intro hd
  rw [hd, zero_mul, neg_zero] at hw
  exact (div_pos zero_lt_two (mul_pos Real.pi_pos hk₀)).ne hw

/-- At any positive root `k₀ > 0` of `J_n` (`n : ℤ`),
`-Y_n(k₀) / J_n'(k₀) = 2 / (π k₀ J_n'(k₀)²)`. -/
public theorem neg_besselYInt_div_deriv_besselJ_eq (n : ℤ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hz : besselJ n k₀ = 0) :
    -besselYInt n k₀ / deriv (besselJ (n : ℝ)) k₀ =
      2 / (Real.pi * k₀ * deriv (besselJ (n : ℝ)) k₀ ^ 2) := by
  have hw := wronskian_besselJ_besselYInt n hk₀
  rw [hz, zero_mul, zero_sub] at hw
  have hd_ne : deriv (besselJ (n : ℝ)) k₀ ≠ 0 :=
    deriv_besselJ_int_ne_zero_of_eq_zero n hk₀ hz
  have hden : Real.pi * k₀ * deriv (besselJ (n : ℝ)) k₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero hk₀.ne') (pow_ne_zero 2 hd_ne)
  rw [div_eq_div_iff hd_ne hden]
  have hw' : -deriv (besselJ (n : ℝ)) k₀ * besselYInt n k₀ * (Real.pi * k₀) = 2 := by
    calc -deriv (besselJ (n : ℝ)) k₀ * besselYInt n k₀ * (Real.pi * k₀)
        = -(deriv (besselJ (n : ℝ)) k₀ * besselYInt n k₀) * (Real.pi * k₀) := by ring
      _ = (2 / (Real.pi * k₀)) * (Real.pi * k₀) := by rw [hw]
      _ = 2 := div_mul_cancel₀ _ (mul_ne_zero Real.pi_ne_zero hk₀.ne')
  linear_combination (deriv (besselJ (n : ℝ)) k₀) * hw'

/-- At any positive root `k₀ > 0` of `J_n` (`n : ℤ`), `-Y_n(k₀) / J_n'(k₀) > 0`. -/
public theorem neg_besselYInt_div_deriv_besselJ_pos (n : ℤ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hz : besselJ n k₀ = 0) :
    0 < -besselYInt n k₀ / deriv (besselJ (n : ℝ)) k₀ := by
  rw [neg_besselYInt_div_deriv_besselJ_eq n hk₀ hz]
  have hd_ne : deriv (besselJ (n : ℝ)) k₀ ≠ 0 :=
    deriv_besselJ_int_ne_zero_of_eq_zero n hk₀ hz
  exact div_pos zero_lt_two (mul_pos (mul_pos Real.pi_pos hk₀) (sq_pos_of_ne_zero hd_ne))

/-- At every positive zero `besselJNatZero n m` (`n : ℕ`, `m ≥ 1`), `Y_n(j_{n, m}) ≠ 0`. -/
public theorem besselYInt_besselJNatZero_ne_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselYInt n (besselJNatZero n m) ≠ 0 :=
  besselYInt_ne_zero_of_besselJ_zero n (besselJNatZero_pos n hm)
    (by simpa using besselJ_besselJNatZero n hm)

end WronskianNonvanishing

/-! ### 2. Implicit Function Theorem Perturbation `PaperLib.Real.besselRobinRoot` -/

section RobinIFT

private def robinRatio (n : ℕ) (k : ℝ) : ℝ := -besselJ (n : ℝ) k / besselYInt n k

private lemma robinRatio_at_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    robinRatio n (besselJNatZero n m) = 0 := by
  simp [robinRatio, besselJ_besselJNatZero n hm]

private lemma contDiffAt_robinRatio (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ContDiffAt ℝ ∞ (robinRatio n) (besselJNatZero n m) := by
  have hJ_cd : ContDiffAt ℝ ∞ (fun k : ℝ ↦ -besselJ (n : ℝ) k) (besselJNatZero n m) :=
    (contDiff_besselJ_natCast n).contDiffAt.neg
  exact hJ_cd.div (contDiffAt_besselYInt n (besselJNatZero_pos n hm))
    (besselYInt_besselJNatZero_ne_zero n hm)

private lemma hasDerivAt_robinRatio (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (robinRatio n)
      (-deriv (besselJ (n : ℝ)) (besselJNatZero n m) / besselYInt n (besselJNatZero n m))
      (besselJNatZero n m) := by
  set k₀ := besselJNatZero n m
  have hk₀_pos : 0 < k₀ := besselJNatZero_pos n hm
  have hy₀_ne : besselYInt n k₀ ≠ 0 := besselYInt_besselJNatZero_ne_zero n hm
  have hz : besselJ (n : ℝ) k₀ = 0 := besselJ_besselJNatZero n hm
  have hdJn : HasDerivAt (fun k : ℝ ↦ besselJ (n : ℝ) k)
      (deriv (besselJ (n : ℝ)) k₀) k₀ :=
    ((contDiff_besselJ_natCast n).contDiffAt (x := k₀).differentiableAt
      (by norm_num)).hasDerivAt
  have hdJ : HasDerivAt (fun k ↦ -besselJ (n : ℝ) k) (-deriv (besselJ (n : ℝ)) k₀) k₀ := hdJn.neg
  have hdY : HasDerivAt (besselYInt n) (deriv (besselYInt n) k₀) k₀ :=
    ((contDiffAt_besselYInt n hk₀_pos).differentiableAt (by norm_num)).hasDerivAt
  refine (hdJ.div hdY hy₀_ne).congr_deriv ?_
  have hnum : -deriv (besselJ (n : ℝ)) k₀ * besselYInt n k₀ -
      -besselJ (n : ℝ) k₀ * deriv (besselYInt n) k₀ =
      -deriv (besselJ (n : ℝ)) k₀ * besselYInt n k₀ := by
    rw [hz]
    ring
  rw [hnum, sq, mul_div_mul_right _ _ hy₀_ne]

private lemma deriv_robinRatio_ne_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    -deriv (besselJ (n : ℝ)) (besselJNatZero n m) / besselYInt n (besselJNatZero n m) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (deriv_besselJ_besselJNatZero_ne_zero n hm))
    (besselYInt_besselJNatZero_ne_zero n hm)

private def robinRatioDerivEquiv (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (-deriv (besselJ (n : ℝ)) (besselJNatZero n m) /
        besselYInt n (besselJNatZero n m))
      (deriv_robinRatio_ne_zero n hm))

private lemma hasFDerivAt_robinRatio (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasFDerivAt (robinRatio n) (robinRatioDerivEquiv n hm : ℝ →L[ℝ] ℝ)
      (besselJNatZero n m) := by
  refine (hasDerivAt_robinRatio n hm).hasFDerivAt.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by
    simp [robinRatioDerivEquiv, ContinuousLinearEquiv.unitsEquivAut_apply]

private lemma hasStrictFDerivAt_robinRatio (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasStrictFDerivAt (robinRatio n) (robinRatioDerivEquiv n hm : ℝ →L[ℝ] ℝ)
      (besselJNatZero n m) :=
  (contDiffAt_robinRatio n hm).hasStrictFDerivAt (hasFDerivAt_robinRatio n hm) (by simp)

private def robinRatioLocalInv (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : ℝ → ℝ :=
  (hasStrictFDerivAt_robinRatio n hm).localInverse (robinRatio n) (robinRatioDerivEquiv n hm)
    (besselJNatZero n m)

/-- Local smooth branch `k = besselRobinRoot n m β` solving the Robin eigenvalue equation
`J_n(k) + β Y_n(k) = 0` near `(j_{n, m}, 0)` for `n : ℕ` and `m ≥ 1` (returning `0` when
`m = 0`). -/
public def besselRobinRoot (n m : ℕ) (β : ℝ) : ℝ :=
  if hm : 1 ≤ m then robinRatioLocalInv n hm β else 0

private lemma besselRobinRoot_eq_localInverse (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselRobinRoot n m =
      (hasStrictFDerivAt_robinRatio n hm).localInverse (robinRatio n) (robinRatioDerivEquiv n hm)
        (besselJNatZero n m) := by
  ext β
  simp only [besselRobinRoot, hm, ↓reduceDIte, robinRatioLocalInv]

/-- At `β = 0`, `PaperLib.Real.besselRobinRoot n m 0 = Real.besselJNatZero n m` for every
`n m : ℕ`. -/
@[simp, grind =] public theorem besselRobinRoot_zero (n m : ℕ) :
    besselRobinRoot n m 0 = besselJNatZero n m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [besselRobinRoot]
  · rw [besselRobinRoot_eq_localInverse n hm, ← robinRatio_at_zero n hm]
    exact (hasStrictFDerivAt_robinRatio n hm).localInverse_apply_image

/-- For `n : ℕ` and `m ≥ 1`, `PaperLib.Real.besselRobinRoot n m` is `C^∞` at `β = 0`. -/
public theorem contDiffAt_besselRobinRoot_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ContDiffAt ℝ ∞ (besselRobinRoot n m) 0 := by
  have hfun : besselRobinRoot n m =
      (contDiffAt_robinRatio n hm).localInverse (hasFDerivAt_robinRatio n hm) (by simp) := by
    ext β
    simp only [besselRobinRoot, hm, ↓reduceDIte, robinRatioLocalInv]
    rfl
  rw [hfun, ← robinRatio_at_zero n hm]
  exact (contDiffAt_robinRatio n hm).to_localInverse (hasFDerivAt_robinRatio n hm) (by simp)

/-- For `n : ℕ` and `m ≥ 1`, `PaperLib.Real.besselRobinRoot n m β > 0` for all sufficiently small
`|β|`. -/
public theorem besselRobinRoot_pos (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r₀ > 0, ∀ β : ℝ, |β| < r₀ → 0 < besselRobinRoot n m β := by
  have hcont : ContinuousAt (besselRobinRoot n m) 0 :=
    (contDiffAt_besselRobinRoot_zero n hm).continuousAt
  have hev : ∀ᶠ β in 𝓝 (0 : ℝ), 0 < besselRobinRoot n m β := by
    refine hcont.eventually (Ioi_mem_nhds ?_)
    rw [besselRobinRoot_zero]
    exact besselJNatZero_pos n hm
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨r₀, hr₀, fun β hβ ↦ hball (by simpa [Real.dist_eq] using hβ)⟩

/-- **Implicit Function Theorem root equation**: for `n : ℕ` and `m ≥ 1`, there exists `r₀ > 0`
such that `J_n(besselRobinRoot n m β) + β Y_n(besselRobinRoot n m β) = 0` for all `|β| < r₀`. -/
public theorem besselJ_add_mul_besselYInt_besselRobinRoot (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r₀ > 0, ∀ β : ℝ, |β| < r₀ →
      besselJ (n : ℝ) (besselRobinRoot n m β) + β * besselYInt n (besselRobinRoot n m β) = 0 := by
  have hright : ∀ᶠ β in 𝓝 (0 : ℝ), robinRatio n (besselRobinRoot n m β) = β := by
    rw [← robinRatio_at_zero n hm, besselRobinRoot_eq_localInverse n hm]
    exact (hasStrictFDerivAt_robinRatio n hm).eventually_right_inverse
  have hcont : ContinuousAt (besselRobinRoot n m) 0 :=
    (contDiffAt_besselRobinRoot_zero n hm).continuousAt
  have hy_ne : ∀ᶠ β in 𝓝 (0 : ℝ), besselYInt n (besselRobinRoot n m β) ≠ 0 := by
    have h0 : besselRobinRoot n m 0 = besselJNatZero n m := besselRobinRoot_zero n m
    have hy0 : ContinuousAt (besselYInt n) (besselRobinRoot n m 0) := by
      rw [h0]
      exact (contDiffAt_besselYInt n (besselJNatZero_pos n hm)).continuousAt
    have hy0_ne : besselYInt n (besselRobinRoot n m 0) ≠ 0 := by
      rw [h0]
      exact besselYInt_besselJNatZero_ne_zero n hm
    exact (hy0.comp hcont).eventually_ne hy0_ne
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hright.and hy_ne)
  refine ⟨r₀, hr₀, fun β hβ ↦ ?_⟩
  obtain ⟨hinv, hy⟩ := hball (by simpa [Real.dist_eq] using hβ)
  have hmul : β * besselYInt n (besselRobinRoot n m β) =
      -besselJ (n : ℝ) (besselRobinRoot n m β) :=
    (eq_div_iff hy).mp hinv.symm
  linarith

/-- **Implicit Function Theorem local uniqueness**: for `n : ℕ` and `m ≥ 1`, there exists `δ > 0`
such that any `(k, β)` with `|k - j_{n, m}| < δ` and `J_n(k) + β Y_n(k) = 0` satisfies
`k = besselRobinRoot n m β`. -/
public theorem besselRobinRoot_unique (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ > 0, ∀ k β : ℝ, |k - besselJNatZero n m| < δ →
      besselJ (n : ℝ) k + β * besselYInt n k = 0 → k = besselRobinRoot n m β := by
  have hleft : ∀ᶠ k in 𝓝 (besselJNatZero n m), besselRobinRoot n m (robinRatio n k) = k := by
    rw [besselRobinRoot_eq_localInverse n hm]
    exact (hasStrictFDerivAt_robinRatio n hm).eventually_left_inverse
  have hy_ne : ∀ᶠ k in 𝓝 (besselJNatZero n m), besselYInt n k ≠ 0 :=
    (contDiffAt_besselYInt n (besselJNatZero_pos n hm)).continuousAt.eventually_ne
      (besselYInt_besselJNatZero_ne_zero n hm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hleft.and hy_ne)
  refine ⟨δ, hδ, fun k β hk heq ↦ ?_⟩
  obtain ⟨hinv, hy⟩ := hball (by simpa [Real.dist_eq] using hk)
  have hβ : β = robinRatio n k := by
    dsimp only [robinRatio]
    rw [eq_div_iff hy]
    linarith
  rw [hβ, hinv]

/-- **Exact derivative at `β = 0`**:
`HasDerivAt (besselRobinRoot n m) (-Y_n(j_{n, m}) / J_n'(j_{n, m})) 0` for `n : ℕ`, `m ≥ 1`. -/
public theorem hasDerivAt_besselRobinRoot_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (besselRobinRoot n m)
      (-besselYInt n (besselJNatZero n m) / deriv (besselJ (n : ℝ)) (besselJNatZero n m)) 0 := by
  have hstrict : HasStrictFDerivAt (besselRobinRoot n m)
      ((robinRatioDerivEquiv n hm).symm : ℝ →L[ℝ] ℝ) 0 := by
    rw [besselRobinRoot_eq_localInverse n hm, ← robinRatio_at_zero n hm]
    exact (hasStrictFDerivAt_robinRatio n hm).to_localInverse
  refine hstrict.hasFDerivAt.hasDerivAt.congr_deriv ?_
  set c := -deriv (besselJ (n : ℝ)) (besselJNatZero n m) / besselYInt n (besselJNatZero n m)
  have happ : (robinRatioDerivEquiv n hm) ((robinRatioDerivEquiv n hm).symm 1) = 1 :=
    (robinRatioDerivEquiv n hm).apply_symm_apply 1
  have hmul_c : ((robinRatioDerivEquiv n hm).symm 1) * c = 1 := by
    simpa [c, robinRatioDerivEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul] using
      happ
  have h2 : (robinRatioDerivEquiv n hm).symm 1 = c⁻¹ := eq_inv_of_mul_eq_one_left hmul_c
  change (robinRatioDerivEquiv n hm).symm 1 = _
  rw [h2]
  dsimp only [c]
  field_simp

/-- Pointwise derivative `deriv (besselRobinRoot n m) 0 = -Y_n(j_{n, m}) / J_n'(j_{n, m})`
(`n : ℕ`, `m ≥ 1`). -/
public theorem deriv_besselRobinRoot_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    deriv (besselRobinRoot n m) 0 =
      -besselYInt n (besselJNatZero n m) / deriv (besselJ (n : ℝ)) (besselJNatZero n m) :=
  (hasDerivAt_besselRobinRoot_zero n hm).deriv

/-- **Quadratic Taylor remainder bound** for `PaperLib.Real.besselRobinRoot n m` near `β = 0`
(`n : ℕ`, `m ≥ 1`). -/
public theorem besselRobinRoot_taylor_bound (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r > 0, ∃ C ≥ 0, ∀ β : ℝ, |β| < r →
      |besselRobinRoot n m β -
        (besselJNatZero n m -
          (besselYInt n (besselJNatZero n m) /
            deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β)| ≤
        C * β ^ 2 := by
  have hcd2 : ContDiffAt ℝ 2 (besselRobinRoot n m) 0 :=
    (contDiffAt_besselRobinRoot_zero n hm).of_le (by norm_num)
  obtain ⟨s, hs_nhds, hs_cd⟩ := hcd2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hsub_pos : Icc 0 r ⊆ s := fun β hβ ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hβ.1]
    dsimp only [r] at hβ
    linarith [hβ.2])
  have hsub_neg : Icc (-r) 0 ⊆ s := fun β hβ ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hβ.2]
    dsimp only [r] at hβ
    linarith [hβ.1])
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (n := 1) (hs_cd.mono hsub_pos)
  let g : ℝ → ℝ := fun t ↦ besselRobinRoot n m (-t)
  have hg_cd : ContDiffOn ℝ 2 g (Icc 0 r) :=
    hs_cd.comp contDiff_neg.contDiffOn fun t ht ↦ hsub_neg ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound (n := 1) hg_cd
  have hd_f0_within : derivWithin (besselRobinRoot n m) (Icc 0 r) 0 =
      -besselYInt n (besselJNatZero n m) / deriv (besselJ (n : ℝ)) (besselJNatZero n m) :=
    (hasDerivAt_besselRobinRoot_zero n hm).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le))
  have hd_g0 : HasDerivAt g
      (-(-besselYInt n (besselJNatZero n m) /
        deriv (besselJ (n : ℝ)) (besselJNatZero n m))) 0 := by
    have hneg0 : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := hasDerivAt_neg (0 : ℝ)
    have h0 : HasDerivAt (besselRobinRoot n m)
        (-besselYInt n (besselJNatZero n m) / deriv (besselJ (n : ℝ)) (besselJNatZero n m))
        (-(0 : ℝ)) := by
      simpa using hasDerivAt_besselRobinRoot_zero n hm
    have hcomp := h0.comp (0 : ℝ) hneg0
    convert hcomp using 1
    · rfl
    · ring
  have hd_g0_within : derivWithin g (Icc 0 r) 0 =
      -(-besselYInt n (besselJNatZero n m) /
        deriv (besselJ (n : ℝ)) (besselJNatZero n m)) :=
    hd_g0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le))
  refine ⟨r, hr, max (max C₁ C₂) 0, le_max_right _ 0, fun β hβ ↦ ?_⟩
  rcases le_total 0 β with hβ_nn | hβ_np
  · have hrem := hC₁ β ⟨hβ_nn, (abs_lt.mp hβ).2.le⟩
    have htay : taylorWithinEval (besselRobinRoot n m) 1 (Icc 0 r) 0 β =
        besselJNatZero n m -
          (besselYInt n (besselJNatZero n m) /
            deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, besselRobinRoot_zero,
        iteratedDerivWithin_one, hd_f0_within]
      simp only [Nat.cast_one, Nat.factorial_zero, Nat.cast_zero, zero_add, mul_one, inv_one,
        sub_zero, one_mul, smul_eq_mul]
      ring
    rw [htay, Real.norm_eq_abs, sub_zero] at hrem
    exact hrem.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ 0)) (sq_nonneg β))
  · have hrem := hC₂ (-β) ⟨by linarith, by linarith [(abs_lt.mp hβ).1]⟩
    have htay : taylorWithinEval g 1 (Icc 0 r) 0 (-β) =
        besselJNatZero n m -
          (besselYInt n (besselJNatZero n m) /
            deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd_g0_within]
      simp only [g, neg_zero, besselRobinRoot_zero, Nat.cast_one, Nat.factorial_zero, Nat.cast_zero,
        zero_add, mul_one, inv_one, sub_zero, one_mul, smul_eq_mul]
      ring
    simp only [g, neg_neg, sub_zero, Real.norm_eq_abs] at hrem
    rw [htay, neg_sq] at hrem
    exact hrem.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ 0)) (sq_nonneg β))

/-- First-order big-`O` perturbation bound `besselRobinRoot n m (β x) - j_{n, m} = O(β x)` when
`β → 0` along a filter `l` (`n : ℕ`, `m ≥ 1`). -/
public theorem isBigO_besselRobinRoot_sub {α : Type*} {l : Filter α} {n m : ℕ} (hm : 1 ≤ m)
    {β : α → ℝ} (hβ : Tendsto β l (𝓝 0)) :
    (fun x ↦ besselRobinRoot n m (β x) - besselJNatZero n m) =O[l] β := by
  obtain ⟨r, hr, C, _, htay⟩ := besselRobinRoot_taylor_bound n hm
  set k₀ := besselJNatZero n m
  set α₀ := besselYInt n k₀ / deriv (besselJ (n : ℝ)) k₀
  have hβ_lt_r : ∀ᶠ x in l, |β x| < r := by
    filter_upwards [hβ.eventually (Metric.ball_mem_nhds 0 hr)] with x hx
    simpa [Real.dist_eq] using hx
  have hβ_le_one : ∀ᶠ x in l, |β x| ≤ 1 := by
    filter_upwards [hβ.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
    exact (by simpa [Real.dist_eq] using hx : |β x| < 1).le
  refine IsBigO.of_bound (C + |α₀|) ?_
  filter_upwards [hβ_lt_r, hβ_le_one] with x hxr hx1
  have hrem := htay (β x) hxr
  have htri : |besselRobinRoot n m (β x) - k₀| ≤
      |besselRobinRoot n m (β x) - (k₀ - α₀ * β x)| + |α₀ * β x| := by
    have hid : besselRobinRoot n m (β x) - k₀ =
        (besselRobinRoot n m (β x) - (k₀ - α₀ * β x)) + (-α₀ * β x) := by ring
    rw [hid]
    simpa [abs_neg] using abs_add_le (besselRobinRoot n m (β x) - (k₀ - α₀ * β x)) (-α₀ * β x)
  have hsq_le : β x ^ 2 ≤ |β x| := by
    calc β x ^ 2 = |β x| * |β x| := by rw [← sq_abs, sq]
      _ ≤ 1 * |β x| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
      _ = |β x| := one_mul _
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |besselRobinRoot n m (β x) - k₀|
      ≤ |besselRobinRoot n m (β x) - (k₀ - α₀ * β x)| + |α₀ * β x| := htri
    _ ≤ C * β x ^ 2 + |α₀| * |β x| := by rw [abs_mul]; exact add_le_add hrem le_rfl
    _ ≤ C * |β x| + |α₀| * |β x| := by gcongr
    _ = (C + |α₀|) * |β x| := by ring

/-- Second-order big-`O` remainder around the linear approximation
`j_{n, m} - (Y_n(j_{n, m}) / J_n'(j_{n, m})) * β(x)` when `β → 0` along a filter `l`
(`n : ℕ`, `m ≥ 1`). -/
public theorem isBigO_besselRobinRoot_linear_remainder {α : Type*} {l : Filter α} {n m : ℕ}
    (hm : 1 ≤ m) {β : α → ℝ} (hβ : Tendsto β l (𝓝 0)) :
    (fun x ↦ besselRobinRoot n m (β x) -
      (besselJNatZero n m -
        (besselYInt n (besselJNatZero n m) /
          deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β x)) =O[l]
      (fun x ↦ β x ^ 2) := by
  obtain ⟨r, hr, C, _, htay⟩ := besselRobinRoot_taylor_bound n hm
  have hβ_lt_r : ∀ᶠ x in l, |β x| < r := by
    filter_upwards [hβ.eventually (Metric.ball_mem_nhds 0 hr)] with x hx
    simpa [Real.dist_eq] using hx
  refine IsBigO.of_bound C ?_
  filter_upwards [hβ_lt_r] with x hxr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (β x))]
  exact htay (β x) hxr

/-- First-order big-`O` perturbation bound `besselRobinRoot n m (β x) - j_{n, m} = O(g x)` when
`β =O[l] g` and `g → 0` along `l` (`n : ℕ`, `m ≥ 1`). -/
public theorem isBigO_besselRobinRoot_sub_of_isBigO {α : Type*} {l : Filter α} {n m : ℕ}
    (hm : 1 ≤ m) {β g : α → ℝ} (hβg : β =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x ↦ besselRobinRoot n m (β x) - besselJNatZero n m) =O[l] g :=
  (isBigO_besselRobinRoot_sub hm (hβg.trans_tendsto hg)).trans hβg

/-- Second-order big-`O` linear remainder bound in `g(x)^2` when `β =O[l] g` and `g → 0` along
`l` (`n : ℕ`, `m ≥ 1`). -/
public theorem isBigO_besselRobinRoot_linear_remainder_of_isBigO {α : Type*} {l : Filter α}
    {n m : ℕ} (hm : 1 ≤ m) {β g : α → ℝ} (hβg : β =O[l] g) (hg : Tendsto g l (𝓝 0)) :
    (fun x ↦ besselRobinRoot n m (β x) -
      (besselJNatZero n m -
        (besselYInt n (besselJNatZero n m) /
          deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β x)) =O[l]
      (fun x ↦ g x ^ 2) :=
  (isBigO_besselRobinRoot_linear_remainder hm (hβg.trans_tendsto hg)).trans (hβg.pow 2)

private lemma isBigO_of_abs_le_eventually {α : Type*} {l : Filter α} {β g : α → ℝ} {C₁ : ℝ}
    (hg_nn : ∀ᶠ x in l, 0 ≤ g x) (hβ : ∀ᶠ x in l, |β x| ≤ C₁ * g x) : β =O[l] g := by
  refine IsBigO.of_bound (max C₁ 0) ?_
  filter_upwards [hg_nn, hβ] with x hgx hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgx]
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hgx)

/-- Quantitative first-order asymptotic bound: if `g → 0`, `0 ≤ g`, and `|β| ≤ C₁ * g` eventually
along `l`, then `|besselRobinRoot n m (β x) - j_{n, m}| ≤ C₂ * g x` eventually along `l` for some
`C₂ ≥ 0` (`n : ℕ`, `m ≥ 1`). -/
public theorem besselRobinRoot_bound_of_tendsto {α : Type*} {l : Filter α} {n m : ℕ}
    (hm : 1 ≤ m) {β g : α → ℝ} {C₁ : ℝ} (hg : Tendsto g l (𝓝 0))
    (hg_nn : ∀ᶠ x in l, 0 ≤ g x) (hβ : ∀ᶠ x in l, |β x| ≤ C₁ * g x) :
    ∃ C₂ ≥ 0, ∀ᶠ x in l, |besselRobinRoot n m (β x) - besselJNatZero n m| ≤ C₂ * g x := by
  obtain ⟨K, hK⟩ := (isBigO_besselRobinRoot_sub_of_isBigO hm
    (isBigO_of_abs_le_eventually hg_nn hβ) hg).bound
  refine ⟨max K 0, le_max_right K 0, ?_⟩
  filter_upwards [hg_nn, hK] with x hgx hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgx] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hgx)

/-- Quantitative second-order asymptotic bound: if `g → 0`, `0 ≤ g`, and `|β| ≤ C₁ * g` eventually
along `l`, then `|besselRobinRoot n m (β x) - (j_{n, m} - (Y_n(j_{n, m}) / J_n'(j_{n, m})) * β x)|
≤ C₂ * g x ^ 2` eventually along `l` for some `C₂ ≥ 0` (`n : ℕ`, `m ≥ 1`). -/
public theorem besselRobinRoot_linear_sq_bound_of_tendsto {α : Type*} {l : Filter α} {n m : ℕ}
    (hm : 1 ≤ m) {β g : α → ℝ} {C₁ : ℝ} (hg : Tendsto g l (𝓝 0))
    (hg_nn : ∀ᶠ x in l, 0 ≤ g x) (hβ : ∀ᶠ x in l, |β x| ≤ C₁ * g x) :
    ∃ C₂ ≥ 0, ∀ᶠ x in l,
      |besselRobinRoot n m (β x) -
        (besselJNatZero n m -
          (besselYInt n (besselJNatZero n m) /
            deriv (besselJ (n : ℝ)) (besselJNatZero n m)) * β x)| ≤
        C₂ * g x ^ 2 := by
  obtain ⟨K, hK⟩ := (isBigO_besselRobinRoot_linear_remainder_of_isBigO hm
    (isBigO_of_abs_le_eventually hg_nn hβ) hg).bound
  refine ⟨max K 0, le_max_right K 0, ?_⟩
  filter_upwards [hK] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg (g x)))

end RobinIFT

/-! ### 3. Joint Non-Vacuity Example -/

example :
    let k₀ := besselJNatZero 1 1
    0 < k₀ ∧
    besselJ ((1 : ℕ) : ℝ) k₀ = 0 ∧
    besselYInt (1 : ℕ) k₀ ≠ 0 ∧
    0 < -besselYInt (1 : ℕ) k₀ / deriv (besselJ ((1 : ℕ) : ℝ)) k₀ ∧
    besselRobinRoot 1 1 0 = k₀ ∧
    HasDerivAt (besselRobinRoot 1 1)
      (-besselYInt (1 : ℕ) k₀ / deriv (besselJ ((1 : ℕ) : ℝ)) k₀) 0 := by
  intro k₀
  have hk₀_pos : 0 < k₀ := besselJNatZero_pos 1 le_rfl
  have hk₀_zero : besselJ ((1 : ℕ) : ℝ) k₀ = 0 := besselJ_besselJNatZero 1 le_rfl
  exact ⟨hk₀_pos, hk₀_zero, besselYInt_besselJNatZero_ne_zero 1 le_rfl,
    neg_besselYInt_div_deriv_besselJ_pos 1 hk₀_pos (by simpa using hk₀_zero),
    besselRobinRoot_zero 1 1, hasDerivAt_besselRobinRoot_zero 1 le_rfl⟩

end PaperLib.Real
