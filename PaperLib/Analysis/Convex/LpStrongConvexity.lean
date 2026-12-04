/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Strong Convexity and Approximate Bregman Symmetry of $\ell_r$ Norms

This module establishes the scalar and finite-dimensional $\ell_r$ ($1 < r \le 2$) strong
convexity and Bregman divergence inequalities used across optimization, information geometry,
and Banach space local theory:

1. **Scalar $\ell_r$ power potential and Kindermann approximate Bregman symmetry**:
   $\varphi_r(x) = |x|^r / r$, its continuous odd derivative $\varphi_r'$, its Bregman divergence
   $D_{\varphi_r}(a, b)$, and Kindermann's bound
   $D_{\varphi_r}(b, a) \le \frac{2}{r - 1} D_{\varphi_r}(a, b)$ (`Convex.lpPowerBregman_symm_le`).
2. **Ball–Carlen–Lieb 2-point inequality**:
   both the scalar inequality (`Convex.ballCarlenLieb_real`) and its finite-dimensional $\ell_r$
   and `PiLp` extensions (`Convex.ballCarlenLieb_lp`, `Convex.ballCarlenLieb_piLp`).
3. **Differentiability and strong convexity of $G_r(v) = \|v\|_r^2 / 2$**:
   Fr\'echet differentiability of `lpVecNorm r` away from zero and of `lpHalfNormSq r` everywhere,
   dual-norm pairing characterizations, the quadratic Bregman lower bound
   `Convex.lpHalfNormSq_bregman_ge` via smooth $\varepsilon$-regularization, and Mathlib
   `StrongConvexOn` on `PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)` and `(ι → ℝ)`.
4. **Separable $\ell_r$ Bregman symmetry and witnesses**:
   coordinate-sum Bregman divergence `Convex.lpPowerSumBregman`, its symmetry bound
   `Convex.lpPowerSum_bregman_symm_le`, and non-degenerate `Fin 2` witnesses at `r = 3 / 2`.

## References

* K. Ball, E. A. Carlen, and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities
  for trace norms*, Invent. Math. 115 (1994), 463–482.
* S. M. Kakade, S. Shalev-Shwartz, and A. Tewari, *Regularization techniques for learning with
  matrices*, J. Mach. Learn. Res. 13 (2012), 1865–1890.
* S. Kindermann, *Convex Tikhonov regularization in Banach spaces: New results on convergence
  rates*, J. Inverse Ill-Posed Probl. 27 (2019), no. 2, 193–211.
-/

public section

noncomputable section

open Filter Finset Real Set Topology
open scoped BigOperators ENNReal

namespace Convex

/-! ### Scalar $\ell_r$ power potential -/

section ScalarPower

/-- The scalar $\ell_r$ power potential `φ_r(x) = |x| ^ r / r`. -/
def lpPower (r x : ℝ) : ℝ := |x| ^ r / r

/-- Function-level unfolding of `Convex.lpPower`. -/
theorem lpPower_def (r : ℝ) : lpPower r = fun x ↦ |x| ^ r / r := by rfl

/-- Pointwise defining formula of `Convex.lpPower`. -/
theorem lpPower_apply (r x : ℝ) : lpPower r x = |x| ^ r / r := by rfl

@[simp, grind =]
theorem lpPower_zero (r : ℝ) : lpPower r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [lpPower_apply, hr]

/-- Evenness of `Convex.lpPower`: `lpPower r (-x) = lpPower r x`. -/
theorem lpPower_neg (r x : ℝ) : lpPower r (-x) = lpPower r x := by
  simp [lpPower_apply, abs_neg]

/-- Nonnegativity of `Convex.lpPower` for `0 ≤ r`. -/
theorem lpPower_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ lpPower r x :=
  div_nonneg (rpow_nonneg (abs_nonneg x) r) hr

/-- Positive homogeneity of order `r` for `Convex.lpPower`. -/
theorem lpPower_smul (r c x : ℝ) : lpPower r (c * x) = |c| ^ r * lpPower r x := by
  rw [lpPower_apply, lpPower_apply, abs_mul, mul_rpow (abs_nonneg c) (abs_nonneg x),
    mul_div_assoc]

/-- The derivative of `lpPower r` for `1 < r`, written as an odd branch expression avoiding
`0 ^ (r - 1)` ambiguities. -/
def lpPowerDeriv (r x : ℝ) : ℝ :=
  if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1))

/-- Function-level unfolding of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_def (r : ℝ) :
    lpPowerDeriv r =
      fun x ↦ if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1)) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_apply (r x : ℝ) :
    lpPowerDeriv r x =
      if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1)) := by rfl

@[simp, grind =]
theorem lpPowerDeriv_zero (r : ℝ) : lpPowerDeriv r 0 = 0 := by
  simp [lpPowerDeriv_apply]

/-- Value of `Convex.lpPowerDeriv` at positive inputs. -/
theorem lpPowerDeriv_of_pos {r x : ℝ} (hx : 0 < x) : lpPowerDeriv r x = x ^ (r - 1) := by
  simp [lpPowerDeriv_apply, hx.ne', hx]

/-- Value of `Convex.lpPowerDeriv` at negative inputs. -/
theorem lpPowerDeriv_of_neg {r x : ℝ} (hx : x < 0) :
    lpPowerDeriv r x = -((-x) ^ (r - 1)) := by
  simp [lpPowerDeriv_apply, hx.ne, hx.not_gt]

/-- `Convex.lpPowerDeriv r x` equals `Real.sign x * |x| ^ (r - 1)`. -/
theorem lpPowerDeriv_eq_sign_mul (r x : ℝ) :
    lpPowerDeriv r x = Real.sign x * |x| ^ (r - 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
  · simp
  · rw [lpPowerDeriv_of_pos hx, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- Oddness of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_neg (r x : ℝ) : lpPowerDeriv r (-x) = -lpPowerDeriv r x := by
  rw [lpPowerDeriv_eq_sign_mul, lpPowerDeriv_eq_sign_mul, Real.sign_neg, abs_neg, neg_mul]

/-- Euler homogeneity identity `lpPowerDeriv r x * x = |x| ^ r` for `r ≠ 0`. -/
theorem lpPowerDeriv_mul_self {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    lpPowerDeriv r x * x = |x| ^ r := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx, abs_of_neg hx,
      show -((-x) ^ (r - 1)) * x = (-x) ^ (r - 1) * (-x) by ring,
      ← rpow_add_one (neg_pos.mpr hx).ne', sub_add_cancel]
  · simp [hr]
  · rw [lpPowerDeriv_of_pos hx, abs_of_pos hx, ← rpow_add_one hx.ne', sub_add_cancel]

private theorem sign_mul_eq (c x : ℝ) : Real.sign (c * x) = Real.sign c * Real.sign x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hc, Real.sign_of_neg hx,
      Real.sign_of_pos (mul_pos_of_neg_of_neg hc hx)]; ring
  · simp
  · rw [Real.sign_of_neg hc, Real.sign_of_pos hx,
      Real.sign_of_neg (mul_neg_of_neg_of_pos hc hx), neg_one_mul]
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hc, Real.sign_of_neg hx,
      Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), one_mul]
  · simp
  · rw [Real.sign_of_pos hc, Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx), one_mul]

/-- Scaling identity `lpPowerDeriv r (c * x) * c = |c| ^ r * lpPowerDeriv r x` for `r ≠ 0`. -/
theorem lpPowerDeriv_smul_mul {r : ℝ} (hr : r ≠ 0) (c x : ℝ) :
    lpPowerDeriv r (c * x) * c = |c| ^ r * lpPowerDeriv r x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hr]
  have hsc : Real.sign c * c = |c| := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  rw [lpPowerDeriv_eq_sign_mul, lpPowerDeriv_eq_sign_mul, sign_mul_eq, abs_mul,
    mul_rpow (abs_nonneg c) (abs_nonneg x)]
  calc Real.sign c * Real.sign x * (|c| ^ (r - 1) * |x| ^ (r - 1)) * c
      = (|c| ^ (r - 1) * (Real.sign c * c)) * (Real.sign x * |x| ^ (r - 1)) := by ring
    _ = (|c| ^ (r - 1) * |c|) * (Real.sign x * |x| ^ (r - 1)) := by rw [hsc]
    _ = |c| ^ r * (Real.sign x * |x| ^ (r - 1)) := by
        rw [← rpow_add_one (abs_pos.mpr hc).ne', sub_add_cancel]

/-- For `1 < r`, `lpPower r` is differentiable everywhere on `ℝ` with derivative
`lpPowerDeriv r x`. -/
theorem hasDerivAt_lpPower {r : ℝ} (hr : 1 < r) (x : ℝ) :
    HasDerivAt (lpPower r) (lpPowerDeriv r x) x := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx]
    have hev : lpPower r =ᶠ[𝓝 x] fun y : ℝ ↦ (-y) ^ r / r := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [lpPower_apply, abs_of_neg hy]
    have hpow : HasDerivAt (fun y : ℝ ↦ (-y) ^ r) ((-1) * r * (-x) ^ (r - 1)) x :=
      (hasDerivAt_neg x).rpow_const (Or.inl (neg_pos.mpr hx).ne')
    have hdiv : HasDerivAt (fun y : ℝ ↦ (-y) ^ r / r) (-((-x) ^ (r - 1))) x := by
      convert hpow.div_const r using 1
      field_simp [hr0]
    exact hdiv.congr_of_eventuallyEq hev
  · rw [lpPowerDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun y : ℝ ↦ |y| ^ (r - 1) / r) 0 :=
      (continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hr).le)).div_const r
    have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (r - 1) / r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
      simpa only [abs_zero, zero_rpow (sub_pos.mpr hr).ne', zero_div] using ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [zero_add, lpPower_zero, sub_zero, smul_eq_mul, lpPower_apply, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg y) r),
      abs_of_pos (zero_lt_one.trans hr), rpow_sub_one (abs_pos.mpr hy).ne']
    field_simp [(abs_pos.mpr hy).ne', hr0]
  · rw [lpPowerDeriv_of_pos hx]
    have hev : lpPower r =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ r / r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [lpPower_apply, abs_of_pos hy]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ r) (1 * r * x ^ (r - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    have hdiv : HasDerivAt (fun y : ℝ ↦ y ^ r / r) (x ^ (r - 1)) x := by
      convert hpow.div_const r using 1
      field_simp [hr0]
    exact hdiv.congr_of_eventuallyEq hev

/-- Differentiability of `Convex.lpPower r` on `ℝ` for `1 < r`. -/
theorem differentiable_lpPower {r : ℝ} (hr : 1 < r) : Differentiable ℝ (lpPower r) :=
  fun x ↦ (hasDerivAt_lpPower hr x).differentiableAt

/-- Value of `deriv (lpPower r)` for `1 < r`. -/
theorem deriv_lpPower {r : ℝ} (hr : 1 < r) (x : ℝ) : deriv (lpPower r) x = lpPowerDeriv r x :=
  (hasDerivAt_lpPower hr x).deriv

/-- Continuity of `Convex.lpPowerDeriv r` for `1 < r`. -/
theorem continuous_lpPowerDeriv {r : ℝ} (hr : 1 < r) : Continuous (lpPowerDeriv r) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((continuousAt_id.neg.rpow_const
      (Or.inr (sub_pos.mpr hr).le)).neg).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [lpPowerDeriv_of_neg hy]; rfl
  · change Tendsto (lpPowerDeriv r) (𝓝 0) (𝓝 (lpPowerDeriv r 0))
    rw [lpPowerDeriv_zero]
    have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (r - 1)) (𝓝 0) (𝓝 0) := by
      have ht := ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const
        (Or.inr (sub_pos.mpr hr).le)).tendsto
      simpa only [id_eq, abs_zero, zero_rpow (sub_pos.mpr hr).ne'] using ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr fun y ↦ ?_)
    rw [Real.norm_eq_abs, lpPowerDeriv_eq_sign_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg (abs_nonneg y) _)]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy, abs_neg, abs_one, one_mul]
    · simp [(sub_pos.mpr hr).ne']
    · rw [Real.sign_of_pos hy, abs_one, one_mul]
  · refine (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hr).le)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [lpPowerDeriv_of_pos hy]; rfl

/-- Strict monotonicity of `Convex.lpPowerDeriv r` on `ℝ` for `1 < r`. -/
theorem strictMono_lpPowerDeriv {r : ℝ} (hr : 1 < r) : StrictMono (lpPowerDeriv r) := by
  intro a b hab
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_of_neg hb, neg_lt_neg_iff]
      exact rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hr1
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_zero, neg_lt_zero]
      exact rpow_pos_of_pos (neg_pos.mpr ha) _
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_of_pos hb]
      exact (neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr ha) _)).trans
        (rpow_pos_of_pos hb _)
  · rw [lpPowerDeriv_zero, lpPowerDeriv_of_pos hab]
    exact rpow_pos_of_pos hab _
  · rw [lpPowerDeriv_of_pos ha, lpPowerDeriv_of_pos (ha.trans hab)]
    exact rpow_lt_rpow ha.le hab hr1

/-- The scalar $\ell_r$ Bregman divergence
`lpPowerBregman r a b = lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b)`. -/
def lpPowerBregman (r a b : ℝ) : ℝ :=
  lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b)

/-- Function-level unfolding of `Convex.lpPowerBregman`. -/
theorem lpPowerBregman_def (r : ℝ) :
    lpPowerBregman r = fun a b ↦ lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b) := by
  rfl

/-- Pointwise defining formula of `Convex.lpPowerBregman`. -/
theorem lpPowerBregman_apply (r a b : ℝ) :
    lpPowerBregman r a b = lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b) := by rfl

@[simp, grind =]
theorem lpPowerBregman_self (r a : ℝ) : lpPowerBregman r a a = 0 := by
  simp [lpPowerBregman_apply]

/-- Bregman divergence to `0`: `lpPowerBregman r a 0 = lpPower r a`. -/
theorem lpPowerBregman_zero_right (r a : ℝ) : lpPowerBregman r a 0 = lpPower r a := by
  simp [lpPowerBregman_apply]

/-- Bregman divergence from `0`: `lpPowerBregman r 0 b = (r - 1) / r * |b| ^ r` for `r ≠ 0`. -/
theorem lpPowerBregman_zero_left {r : ℝ} (hr : r ≠ 0) (b : ℝ) :
    lpPowerBregman r 0 b = (r - 1) / r * |b| ^ r := by
  rw [lpPowerBregman_apply, lpPower_zero, lpPower_apply, zero_sub, zero_sub, mul_neg,
    sub_neg_eq_add, lpPowerDeriv_mul_self hr b]
  field_simp [hr]
  ring

private theorem lpPower_sub_ge_slope {r : ℝ} (hr : 1 < r) {a b : ℝ} (hab : a < b) :
    lpPowerDeriv r a * (b - a) ≤ lpPower r b - lpPower r a ∧
      lpPower r b - lpPower r a ≤ lpPowerDeriv r b * (b - a) := by
  have hcont : ContinuousOn (lpPower r) (Icc a b) :=
    (differentiable_lpPower hr).continuous.continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (lpPower r) (lpPowerDeriv r) hab hcont
    fun x _ ↦ hasDerivAt_lpPower hr x
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : lpPower r b - lpPower r a = lpPowerDeriv r c * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ hba.ne']
  rw [h1]
  exact ⟨mul_le_mul_of_nonneg_right ((strictMono_lpPowerDeriv hr).monotone hc.1.le) hba.le,
    mul_le_mul_of_nonneg_right ((strictMono_lpPowerDeriv hr).monotone hc.2.le) hba.le⟩

/-- Nonnegativity of `Convex.lpPowerBregman` for `1 < r`. -/
theorem lpPowerBregman_nonneg {r : ℝ} (hr : 1 < r) (a b : ℝ) :
    0 ≤ lpPowerBregman r a b := by
  rw [lpPowerBregman_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · linarith [(lpPower_sub_ge_slope hr hab).2]
  · simp
  · linarith [(lpPower_sub_ge_slope hr hab).1]

/-- Scaling homogeneity of `Convex.lpPowerBregman` for `r ≠ 0`. -/
theorem lpPowerBregman_smul {r : ℝ} (hr : r ≠ 0) (c a b : ℝ) :
    lpPowerBregman r (c * a) (c * b) = |c| ^ r * lpPowerBregman r a b := by
  rw [lpPowerBregman_apply, lpPowerBregman_apply, lpPower_smul, lpPower_smul, ← mul_sub c a b,
    ← mul_assoc, lpPowerDeriv_smul_mul hr c b, mul_assoc]
  ring

private theorem lpPowerBregman_one_symm_nonneg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x : ℝ}
    (hx : 0 ≤ x) :
    (r - 1) * lpPowerBregman r 1 x ≤ lpPowerBregman r x 1 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [lpPowerBregman_zero_left hr0 1, lpPowerBregman_zero_right, lpPower_apply]
    simp only [abs_one, one_rpow]
    ring_nf
    rfl
  · have hgm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr2) (sub_nonneg.mpr hr1.le)
      hx zero_le_one (by ring : (2 - r) + (r - 1) = 1)
    rw [one_rpow, mul_one, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_right hgm (rpow_nonneg hx (r - 1))
    have hpow1 : x ^ (2 - r) * x ^ (r - 1) = x := by
      rw [← rpow_add hxpos, show (2 - r) + (r - 1) = 1 by ring, rpow_one]
    have hpow2 : x ^ (r - 1) * x = x ^ r := by rw [← rpow_add_one hxpos.ne', sub_add_cancel]
    rw [hpow1, add_mul, mul_assoc, mul_comm x (x ^ (r - 1)), hpow2] at hmul
    have hb1 : lpPowerBregman r 1 x = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ r := by
      rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos hxpos,
        abs_one, one_rpow, abs_of_pos hxpos]
      calc 1 / r - x ^ r / r - x ^ (r - 1) * (1 - x)
          = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ (r - 1) * x := by ring
        _ = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ r := by rw [hpow2]
    have hb2 : lpPowerBregman r x 1 = x ^ r / r - 1 / r - (x - 1) := by
      rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos one_pos,
        one_rpow, abs_of_pos hxpos, abs_one, one_rpow, one_mul]
    rw [hb1, hb2]
    have hid : (r - 1) * (1 / r - x ^ r / r - x ^ (r - 1) + x ^ r) -
        (x ^ r / r - 1 / r - (x - 1)) = x - ((2 - r) * x ^ r + (r - 1) * x ^ (r - 1)) := by
      field_simp [hr0]; ring
    linarith

private theorem lpPowerBregman_one_symm_neg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x : ℝ}
    (hx : x < 0) :
    (r - 1) * lpPowerBregman r 1 x ≤ 2 * lpPowerBregman r x 1 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  set t : ℝ := -x
  have ht : 0 < t := neg_pos.mpr hx
  have hgm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hr2)
    ht.le zero_le_one (by ring : (r - 1) + (2 - r) = 1)
  rw [one_rpow, mul_one, mul_one] at hgm
  have hpow : t ^ (r - 1) * t = t ^ r := by rw [← rpow_add_one ht.ne', sub_add_cancel]
  have hb1 : lpPowerBregman r 1 x = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ r := by
    rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_neg hx,
      abs_one, one_rpow, abs_of_neg hx]
    change 1 / r - t ^ r / r - -(t ^ (r - 1)) * (1 - x) = _
    rw [show 1 - x = 1 + t by simp [t]; ring]
    calc 1 / r - t ^ r / r - -(t ^ (r - 1)) * (1 + t)
        = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ (r - 1) * t := by ring
      _ = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ r := by rw [hpow]
  have hb2 : lpPowerBregman r x 1 = t ^ r / r - 1 / r + t + 1 := by
    rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos one_pos,
      one_rpow, abs_of_neg hx, abs_one, one_rpow, one_mul]
    change t ^ r / r - 1 / r - (x - 1) = _
    simp [t]; ring
  rw [hb1, hb2]
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr1_le : r - 1 ≤ 1 := sub_le_iff_le_add.mpr (by linarith)
  have hsq : (r - 1) ^ 2 ≤ 2 := by nlinarith
  have h1 : 0 ≤ (2 - (r - 1) ^ 2) / r * t ^ r :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hsq) (hrpos_le hr1)) (rpow_nonneg ht.le r)
  have h2 : 0 ≤ (2 - (r - 1) ^ 2) * t := mul_nonneg (sub_nonneg.mpr hsq) ht.le
  have h3 : 0 ≤ (r - 1) ^ 3 / r := div_nonneg (pow_nonneg hr1_pos.le 3) (hrpos_le hr1)
  have hbound : (r - 1) * (1 / r - t ^ r / r + t ^ (r - 1) + t ^ r) ≤
      (r - 1) * (1 / r - t ^ r / r + ((r - 1) * t + (2 - r)) + t ^ r) := by gcongr
  have hdiff : 2 * (t ^ r / r - 1 / r + t + 1) -
      (r - 1) * (1 / r - t ^ r / r + ((r - 1) * t + (2 - r)) + t ^ r) =
      (2 - (r - 1) ^ 2) / r * t ^ r + (2 - (r - 1) ^ 2) * t + (r - 1) ^ 3 / r := by
    field_simp [hr0]; ring
  linarith
where
  hrpos_le {r : ℝ} (hr1 : 1 < r) : 0 ≤ r := (zero_lt_one.trans hr1).le

/-- **Kindermann scalar approximate Bregman symmetry** (2019): for `1 < r ≤ 2` and `a, b : ℝ`,
`lpPowerBregman r b a ≤ (2 / (r - 1)) * lpPowerBregman r a b`. -/
theorem lpPowerBregman_symm_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    lpPowerBregman r b a ≤ (2 / (r - 1)) * lpPowerBregman r a b := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  rw [← mul_le_mul_iff_left₀ hr1_pos, mul_right_comm, div_mul_cancel₀ _ hr1_pos.ne',
    mul_comm _ (r - 1)]
  by_cases hb : b = 0
  · subst hb
    rw [lpPowerBregman_zero_left hr0 a, lpPowerBregman_zero_right, lpPower_apply]
    have hsq : (r - 1) ^ 2 ≤ 2 := by nlinarith
    have ha : 0 ≤ |a| ^ r / r :=
      div_nonneg (rpow_nonneg (abs_nonneg a) r) (zero_lt_one.trans hr1).le
    calc (r - 1) * ((r - 1) / r * |a| ^ r) = (r - 1) ^ 2 * (|a| ^ r / r) := by ring
      _ ≤ 2 * (|a| ^ r / r) := mul_le_mul_of_nonneg_right hsq ha
  · have hlhs : lpPowerBregman r b a = |b| ^ r * lpPowerBregman r 1 (a / b) := by
      rw [show lpPowerBregman r b a = lpPowerBregman r (b * 1) (b * (a / b)) by
        congr 1 <;> field_simp [hb]]
      exact lpPowerBregman_smul hr0 b 1 (a / b)
    have hrhs : lpPowerBregman r a b = |b| ^ r * lpPowerBregman r (a / b) 1 := by
      rw [show lpPowerBregman r a b = lpPowerBregman r (b * (a / b)) (b * 1) by
        congr 1 <;> field_simp [hb]]
      exact lpPowerBregman_smul hr0 b (a / b) 1
    rw [hlhs, hrhs]
    have hbase : (r - 1) * lpPowerBregman r 1 (a / b) ≤ 2 * lpPowerBregman r (a / b) 1 := by
      rcases le_or_gt 0 (a / b) with h | h
      · exact (lpPowerBregman_one_symm_nonneg hr1 hr2 h).trans
          (le_mul_of_one_le_left (lpPowerBregman_nonneg hr1 _ _) one_le_two)
      · exact lpPowerBregman_one_symm_neg hr1 hr2 h
    calc (r - 1) * (|b| ^ r * lpPowerBregman r 1 (a / b))
        = |b| ^ r * ((r - 1) * lpPowerBregman r 1 (a / b)) := by ring
      _ ≤ |b| ^ r * (2 * lpPowerBregman r (a / b) 1) :=
          mul_le_mul_of_nonneg_left hbase (rpow_nonneg (abs_nonneg b) r)
      _ = 2 * (|b| ^ r * lpPowerBregman r (a / b) 1) := by ring

end ScalarPower

/-! ### Finite-dimensional $\ell_r$ norm, gradients, and squared-half potential -/

section VectorLpNorm

variable {ι : Type*} [Fintype ι]

/-- The finite-dimensional $\ell_r$ norm `‖v‖_r = (∑ i, |v i| ^ r) ^ (1 / r)` on `ι → ℝ`. -/
def lpVecNorm (r : ℝ) (v : ι → ℝ) : ℝ := (∑ i : ι, |v i| ^ r) ^ (1 / r)

/-- Function-level unfolding of `Convex.lpVecNorm`. -/
theorem lpVecNorm_def (r : ℝ) :
    lpVecNorm (ι := ι) r = fun v ↦ (∑ i : ι, |v i| ^ r) ^ (1 / r) := by rfl

/-- Pointwise defining formula of `Convex.lpVecNorm`. -/
theorem lpVecNorm_apply (r : ℝ) (v : ι → ℝ) :
    lpVecNorm r v = (∑ i : ι, |v i| ^ r) ^ (1 / r) := by rfl

@[simp]
theorem lpVecNorm_zero {r : ℝ} (hr : r ≠ 0) : lpVecNorm r (0 : ι → ℝ) = 0 := by
  simp [lpVecNorm_apply, hr]

/-- Nonnegativity of `Convex.lpVecNorm`. -/
theorem lpVecNorm_nonneg (r : ℝ) (v : ι → ℝ) : 0 ≤ lpVecNorm r v :=
  rpow_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r) _

/-- `r`-th power of `Convex.lpVecNorm`: `lpVecNorm r v ^ r = ∑ i, |v i| ^ r` for `r ≠ 0`. -/
theorem lpVecNorm_rpow {r : ℝ} (hr : r ≠ 0) (v : ι → ℝ) :
    lpVecNorm r v ^ r = ∑ i : ι, |v i| ^ r := by
  rw [lpVecNorm_apply, ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r),
    one_div_mul_cancel hr, rpow_one]

/-- Definiteness of `Convex.lpVecNorm` for `0 < r`: `lpVecNorm r v = 0 ↔ v = 0`. -/
theorem lpVecNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    lpVecNorm r v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, by rintro rfl; exact lpVecNorm_zero hr.ne'⟩
  have hsum : ∑ i : ι, |v i| ^ r = 0 := by rw [← lpVecNorm_rpow hr.ne' v, hv, zero_rpow hr.ne']
  ext i
  exact abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg (v i)) hr.ne').mp
    ((sum_eq_zero_iff_of_nonneg fun j _ ↦ rpow_nonneg (abs_nonneg (v j)) r).mp hsum i
      (mem_univ i)))

/-- Positivity of `Convex.lpVecNorm` for `0 < r`: `0 < lpVecNorm r v ↔ v ≠ 0`. -/
theorem lpVecNorm_pos_iff {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    0 < lpVecNorm r v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lpVecNorm_nonneg r v), ne_comm]
  simp only [ne_eq, lpVecNorm_eq_zero_iff hr v]

/-- Evenness of `Convex.lpVecNorm`. -/
theorem lpVecNorm_neg (r : ℝ) (v : ι → ℝ) : lpVecNorm r (-v) = lpVecNorm r v := by
  simp [lpVecNorm_apply, abs_neg]

/-- Positive homogeneity of `Convex.lpVecNorm` for `0 < r`. -/
theorem lpVecNorm_smul {r : ℝ} (hr : 0 < r) (c : ℝ) (v : ι → ℝ) :
    lpVecNorm r (c • v) = |c| * lpVecNorm r v := by
  rw [lpVecNorm_apply, lpVecNorm_apply]
  have hsum : ∑ i : ι, |(c • v) i| ^ r = |c| ^ r * ∑ i : ι, |v i| ^ r := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_rpow (abs_nonneg c) (abs_nonneg (v i))]
  rw [hsum, mul_rpow (rpow_nonneg (abs_nonneg c) r)
    (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r),
    ← rpow_mul (abs_nonneg c), mul_one_div_cancel hr.ne', rpow_one]

/-- Coordinatewise bound `|v i| ≤ lpVecNorm r v` for `0 < r`. -/
theorem abs_le_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (i : ι) :
    |v i| ≤ lpVecNorm r v := by
  have h := rpow_le_rpow (rpow_nonneg (abs_nonneg (v i)) r)
    (single_le_sum (fun j _ ↦ rpow_nonneg (abs_nonneg (v j)) r) (mem_univ i))
    (one_div_nonneg.mpr hr.le)
  rwa [← rpow_mul (abs_nonneg (v i)), mul_one_div_cancel hr.ne', rpow_one] at h

/-- Sup-norm bound `‖v‖ ≤ lpVecNorm r v` on `ι → ℝ` for `0 < r`. -/
theorem norm_le_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) : ‖v‖ ≤ lpVecNorm r v :=
  (pi_norm_le_iff_of_nonneg (lpVecNorm_nonneg r v)).mpr fun i ↦ abs_le_lpVecNorm hr v i

/-- Triangle inequality (Minkowski) for `Convex.lpVecNorm` when `1 ≤ r`. -/
theorem lpVecNorm_add_le {r : ℝ} (hr : 1 ≤ r) (u v : ι → ℝ) :
    lpVecNorm r (u + v) ≤ lpVecNorm r u + lpVecNorm r v := by
  simpa [lpVecNorm_apply] using Real.Lp_add_le (univ : Finset ι) u v hr

/-- Canonical bridge between `Convex.lpVecNorm` and `PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)`:
`lpVecNorm r (WithLp.ofLp v) = ‖v‖` for `0 < r`. -/
theorem lpVecNorm_ofLp_eq_norm {r : ℝ} (hr : 0 < r)
    (v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    lpVecNorm r (WithLp.ofLp v) = ‖v‖ := by
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hr), lpVecNorm_apply]
  simp [htoReal, Real.norm_eq_abs]

/-- Canonical bridge from `PiLp` to `Convex.lpVecNorm`:
`‖WithLp.toLp (ENNReal.ofReal r) v‖ = lpVecNorm r v` for `0 < r`. -/
theorem norm_toLp_eq_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) v‖ = lpVecNorm r v := by
  rw [← lpVecNorm_ofLp_eq_norm hr (WithLp.toLp (ENNReal.ofReal r) v)]

/-- `i`-th coordinate of the gradient of `lpVecNorm r`, equal to
`lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1)`. At `v = 0` this vanishes identically. -/
def lpVecNormGrad (r : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1)

/-- Function-level unfolding of `Convex.lpVecNormGrad`. -/
theorem lpVecNormGrad_def (r : ℝ) :
    lpVecNormGrad (ι := ι) r = fun v i ↦ lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1) := by rfl

/-- Pointwise defining formula of `Convex.lpVecNormGrad`. -/
theorem lpVecNormGrad_apply (r : ℝ) (v : ι → ℝ) (i : ι) :
    lpVecNormGrad r v i = lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1) := by rfl

@[simp]
theorem lpVecNormGrad_zero (r : ℝ) (i : ι) : lpVecNormGrad r (0 : ι → ℝ) i = 0 := by
  simp [lpVecNormGrad_apply]

/-- Fr\'echet differentiability of `Convex.lpVecNorm r` away from `0` for `1 < r`. -/
theorem hasFDerivAt_lpVecNorm {r : ℝ} (hr : 1 < r) {v : ι → ℝ} (hv : v ≠ 0) :
    HasFDerivAt (lpVecNorm r)
      (∑ i : ι, lpVecNormGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hcoord : ∀ i : ι, HasFDerivAt (fun w : ι → ℝ ↦ |w i| ^ r)
      ((r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := fun i ↦ by
    have hpow := ((hasDerivAt_lpPower hr (v i)).comp_hasFDerivAt v
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt).const_mul r
    convert hpow using 1
    · ext w; rw [Function.comp_apply, lpPower_apply, mul_div_cancel₀ _ hr0]; rfl
    · rw [smul_smul]
  have hsum : HasFDerivAt (fun w : ι → ℝ ↦ ∑ i : ι, |w i| ^ r)
      (∑ i : ι, (r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
    simpa only [Finset.sum_apply] using HasFDerivAt.fun_sum (u := univ) fun i _ ↦ hcoord i
  have hnorm_pos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff (zero_lt_one.trans hr) v).mpr hv
  have hS_pos : 0 < ∑ i : ι, |v i| ^ r := by
    rw [← lpVecNorm_rpow hr0 v]; exact rpow_pos_of_pos hnorm_pos r
  have hrpow := hsum.rpow_const (p := 1 / r) (Or.inl hS_pos.ne')
  have hcoeff : ((1 / r) * (∑ i : ι, |v i| ^ r) ^ (1 / r - 1)) * r =
      (lpVecNorm r v ^ (r - 1))⁻¹ := by
    rw [← lpVecNorm_rpow hr0 v, ← rpow_mul hnorm_pos.le, ← rpow_neg hnorm_pos.le]
    have hexp : r * (1 / r - 1) = -(r - 1) := by field_simp [hr0]; ring
    rw [hexp]
    field_simp [hr0]
  have hderiv_eq : ((1 / r) * (∑ i : ι, |v i| ^ r) ^ (1 / r - 1)) •
      ∑ i : ι, (r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i =
      ∑ i : ι, lpVecNormGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, show (1 / r * (∑ j : ι, |v j| ^ r) ^ (1 / r - 1)) * (r * lpPowerDeriv r (v i)) =
        ((1 / r * (∑ j : ι, |v j| ^ r) ^ (1 / r - 1)) * r) * lpPowerDeriv r (v i) by ring,
      hcoeff, lpVecNormGrad_apply, div_eq_mul_inv, mul_comm]
  rw [hderiv_eq] at hrpow
  rw [lpVecNorm_def]
  exact hrpow

/-- Norming-functional pairing identity `∑ i, lpVecNormGrad r v i * v i = lpVecNorm r v`
for `0 < r`. -/
theorem inner_lpVecNormGrad_self {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ∑ i : ι, lpVecNormGrad r v i * v i = lpVecNorm r v := by
  by_cases hv : v = 0
  · subst hv; simp [hr.ne']
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  calc ∑ i : ι, lpVecNormGrad r v i * v i
      = (∑ i : ι, lpPowerDeriv r (v i) * v i) / lpVecNorm r v ^ (r - 1) := by
          simp_rw [lpVecNormGrad_apply, div_mul_eq_mul_div, ← sum_div]
    _ = (∑ i : ι, |v i| ^ r) / lpVecNorm r v ^ (r - 1) := by
          congr 1; exact sum_congr rfl fun i _ ↦ lpPowerDeriv_mul_self hr.ne' (v i)
    _ = lpVecNorm r v ^ r / lpVecNorm r v ^ (r - 1) := by rw [lpVecNorm_rpow hr.ne' v]
    _ = lpVecNorm r v := by
          rw [rpow_sub_one hpos.ne', div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (rpow_pos_of_pos hpos r).ne']

/-- Unit dual norm of `lpVecNormGrad r v` in $\ell_s$ when `r.HolderConjugate s` and `v ≠ 0`. -/
theorem lpVecNorm_lpVecNormGrad_eq_one {r s : ℝ} (hrs : r.HolderConjugate s) {v : ι → ℝ}
    (hv : v ≠ 0) :
    lpVecNorm s (lpVecNormGrad r v) = 1 := by
  have hr : 0 < r := hrs.pos
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  have hden_pos : 0 < lpVecNorm r v ^ (r - 1) := rpow_pos_of_pos hpos _
  have hexp : (r - 1) * s = r := by
    have h := hrs.inv_add_inv_eq_one
    have hr0 : r ≠ 0 := hr.ne'
    have hs0 : s ≠ 0 := hrs.symm.pos.ne'
    field_simp [hr0, hs0] at h ⊢
    linarith
  have hsum : ∑ i : ι, |lpVecNormGrad r v i| ^ s = 1 := by
    calc ∑ i : ι, |lpVecNormGrad r v i| ^ s
        = ∑ i : ι, (|v i| ^ (r - 1) / lpVecNorm r v ^ (r - 1)) ^ s := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [lpVecNormGrad_apply, abs_div, abs_of_pos hden_pos, lpPowerDeriv_eq_sign_mul,
              abs_mul,
              abs_of_nonneg (rpow_nonneg (abs_nonneg (v i)) _)]
            rcases lt_trichotomy (v i) 0 with hlt | h0 | hgt
            · rw [Real.sign_of_neg hlt, abs_neg, abs_one, one_mul]
            · simp [h0, hrs.sub_one_pos.ne']
            · rw [Real.sign_of_pos hgt, abs_one, one_mul]
      _ = (∑ i : ι, |v i| ^ r) / lpVecNorm r v ^ r := by
            simp_rw [div_rpow (rpow_nonneg (abs_nonneg _) _) hden_pos.le,
              ← rpow_mul (abs_nonneg _), ← rpow_mul hpos.le, hexp, ← sum_div]
      _ = 1 := by rw [← lpVecNorm_rpow hr.ne' v, div_self (rpow_pos_of_pos hpos r).ne']
  rw [lpVecNorm_apply, hsum, one_rpow]

/-- Hölder inequality in `Convex.lpVecNorm` form. -/
theorem sum_mul_le_lpVecNorm_mul_lpVecNorm {r s : ℝ} (hrs : r.HolderConjugate s) (w v : ι → ℝ) :
    ∑ i : ι, w i * v i ≤ lpVecNorm s w * lpVecNorm r v := by
  simpa only [lpVecNorm_apply] using Real.inner_le_Lp_mul_Lq (univ : Finset ι) w v hrs.symm

/-- Dual-norm characterization of `Convex.lpVecNorm r v` for `r.HolderConjugate s`. -/
theorem lpVecNorm_eq_dual {r s : ℝ} (hrs : r.HolderConjugate s) (v : ι → ℝ) :
    IsGreatest ((fun w : ι → ℝ ↦ ∑ i : ι, w i * v i) '' {w | lpVecNorm s w ≤ 1})
      (lpVecNorm r v) := by
  refine ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [lpVecNorm_zero hrs.symm.ne_zero]
      · simp [hv, lpVecNorm_zero hrs.pos.ne']
    · refine ⟨lpVecNormGrad r v, ?_, inner_lpVecNormGrad_self hrs.pos v⟩
      simp [lpVecNorm_lpVecNormGrad_eq_one hrs hv]
  · rintro _ ⟨w, hw, rfl⟩
    exact (sum_mul_le_lpVecNorm_mul_lpVecNorm hrs w v).trans
      (by simpa using mul_le_mul_of_nonneg_right hw (lpVecNorm_nonneg r v))

/-- Squared-half $\ell_r$ potential `G_r(v) = ‖v‖_r ^ 2 / 2`. -/
def lpHalfNormSq (r : ℝ) (v : ι → ℝ) : ℝ := lpVecNorm r v ^ 2 / 2

/-- Function-level unfolding of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_def (r : ℝ) :
    lpHalfNormSq (ι := ι) r = fun v ↦ lpVecNorm r v ^ 2 / 2 := by rfl

/-- Pointwise defining formula of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_apply (r : ℝ) (v : ι → ℝ) :
    lpHalfNormSq r v = lpVecNorm r v ^ 2 / 2 := by rfl

@[simp]
theorem lpHalfNormSq_zero {r : ℝ} (hr : r ≠ 0) : lpHalfNormSq r (0 : ι → ℝ) = 0 := by
  simp [lpHalfNormSq_apply, lpVecNorm_zero hr]

/-- Nonnegativity of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_nonneg (r : ℝ) (v : ι → ℝ) : 0 ≤ lpHalfNormSq r v := by
  rw [lpHalfNormSq_apply]; positivity

/-- Canonical `PiLp` bridge: `lpHalfNormSq r (WithLp.ofLp v) = ‖v‖ ^ 2 / 2` for `0 < r`. -/
theorem lpHalfNormSq_ofLp_eq {r : ℝ} (hr : 0 < r)
    (v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    lpHalfNormSq r (WithLp.ofLp v) = ‖v‖ ^ 2 / 2 := by
  rw [lpHalfNormSq_apply, lpVecNorm_ofLp_eq_norm hr]

/-- `i`-th coordinate of the gradient of `lpHalfNormSq r`: `lpVecNorm r v * lpVecNormGrad r v i`. -/
def lpHalfNormSqGrad (r : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  lpVecNorm r v * lpVecNormGrad r v i

/-- Function-level unfolding of `Convex.lpHalfNormSqGrad`. -/
theorem lpHalfNormSqGrad_def (r : ℝ) :
    lpHalfNormSqGrad (ι := ι) r = fun v i ↦ lpVecNorm r v * lpVecNormGrad r v i := by rfl

/-- Pointwise defining formula of `Convex.lpHalfNormSqGrad`. -/
theorem lpHalfNormSqGrad_apply (r : ℝ) (v : ι → ℝ) (i : ι) :
    lpHalfNormSqGrad r v i = lpVecNorm r v * lpVecNormGrad r v i := by rfl

@[simp]
theorem lpHalfNormSqGrad_zero (r : ℝ) (i : ι) :
    lpHalfNormSqGrad r (0 : ι → ℝ) i = 0 := by
  simp [lpHalfNormSqGrad_apply]

/-- Branch-free representation
`lpHalfNormSqGrad r v i = lpVecNorm r v ^ (2 - r) * lpPowerDeriv r (v i)` for `0 < r`. -/
theorem lpHalfNormSqGrad_eq_rpow_mul {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (i : ι) :
    lpHalfNormSqGrad r v i = lpVecNorm r v ^ (2 - r) * lpPowerDeriv r (v i) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  have hpow : lpVecNorm r v / lpVecNorm r v ^ (r - 1) = lpVecNorm r v ^ (2 - r) := by
    rw [div_eq_mul_inv, ← rpow_neg hpos.le, mul_comm, ← rpow_add_one hpos.ne']
    congr 1; ring
  rw [lpHalfNormSqGrad_apply, lpVecNormGrad_apply, ← mul_div_assoc, mul_comm (lpVecNorm r v),
    mul_div_assoc, hpow, mul_comm]

/-- Euler identity `∑ i, lpHalfNormSqGrad r v i * v i = lpVecNorm r v ^ 2` for `0 < r`. -/
theorem inner_lpHalfNormSqGrad_self {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ∑ i : ι, lpHalfNormSqGrad r v i * v i = lpVecNorm r v ^ 2 := by
  calc ∑ i : ι, lpHalfNormSqGrad r v i * v i
      = lpVecNorm r v * ∑ i : ι, lpVecNormGrad r v i * v i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [lpHalfNormSqGrad_apply, mul_assoc]
    _ = lpVecNorm r v ^ 2 := by rw [inner_lpVecNormGrad_self hr v, sq]

/-- Global Fr\'echet differentiability of `Convex.lpHalfNormSq r` on `ι → ℝ` for `1 < r`. -/
theorem hasFDerivAt_lpHalfNormSq {r : ℝ} (hr : 1 < r) (v : ι → ℝ) :
    HasFDerivAt (lpHalfNormSq r)
      (∑ i : ι, lpHalfNormSqGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  by_cases hv : v = 0
  · subst hv
    simp only [lpHalfNormSqGrad_zero, zero_smul, sum_const_zero]
    have hbound : ∀ w : ι → ℝ, ‖lpHalfNormSq r w‖ ≤
        ((Fintype.card ι : ℝ) ^ (2 / r) / 2) * ‖w‖ ^ 2 := fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lpHalfNormSq_nonneg r w), lpHalfNormSq_apply,
        lpVecNorm_apply, ← rpow_natCast, Nat.cast_ofNat,
        ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r)]
      have hsum : ∑ i : ι, |w i| ^ r ≤ (Fintype.card ι : ℝ) * ‖w‖ ^ r :=
        (sum_le_sum fun i _ ↦
          rpow_le_rpow (abs_nonneg _) (norm_le_pi_norm w i) hrpos.le).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      have hpow := rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r) hsum
        (div_nonneg zero_le_two hrpos.le)
      rw [mul_rpow (Nat.cast_nonneg _) (rpow_nonneg (norm_nonneg w) r),
        ← rpow_mul (norm_nonneg w), mul_div_assoc', mul_div_cancel_left₀ _ hrpos.ne',
        rpow_two] at hpow
      rw [show 1 / r * (2 : ℝ) = 2 / r by ring]
      linarith
    have ho : lpHalfNormSq r =O[𝓝 (0 : ι → ℝ)] fun w : ι → ℝ ↦ ‖w - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound ((Fintype.card ι : ℝ) ^ (2 / r) / 2) ?_
      filter_upwards with w
      rw [sub_zero]
      conv_rhs => rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound w
    simpa [lpHalfNormSq_zero hrpos.ne'] using ho.hasFDerivAt (by norm_num : (1 : ℕ) < 2)
  · have hsq := ((hasFDerivAt_lpVecNorm hr hv).pow 2).const_mul (1 / 2 : ℝ)
    have heq : (fun w : ι → ℝ ↦ (1 / 2 : ℝ) * lpVecNorm r w ^ 2) = lpHalfNormSq r := by
      ext w
      rw [lpHalfNormSq_apply, one_div_mul_eq_div]
    have hderiv_eq : (1 / 2 : ℝ) • (((2 : ℕ) • lpVecNorm r v ^ (2 - 1)) •
        ∑ i : ι, lpVecNormGrad r v i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
        ∑ i : ι, lpHalfNormSqGrad r v i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
      rw [nsmul_eq_mul, Nat.cast_ofNat, smul_smul, smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, lpHalfNormSqGrad_apply]
      congr 1
      simp only [Nat.reduceSub, pow_one]
      ring
    rwa [heq, hderiv_eq] at hsq

/-- Global Fr\'echet differentiability of `Convex.lpHalfNormSq r` on `ι → ℝ` for `1 < r`. -/
theorem differentiable_lpHalfNormSq {r : ℝ} (hr : 1 < r) :
    Differentiable ℝ (lpHalfNormSq (ι := ι) r) :=
  fun v ↦ (hasFDerivAt_lpHalfNormSq hr v).differentiableAt

end VectorLpNorm

/-! ### Strong convexity and Ball–Carlen–Lieb inequalities -/

section StrongConvexity

variable {ι : Type*} [Fintype ι]

private theorem holder_eps_lower_bound {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (u z : ι → ℝ) :
    lpVecNorm r z ^ 2 ≤
      (∑ i : ι, (u i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
        ∑ i : ι, (u i ^ 2 + ε) ^ (r / 2 - 1) * z i ^ 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have ha_pos : ∀ i : ι, 0 < u i ^ 2 + ε := fun i ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  rcases hr2.eq_or_lt with rfl | hrlt
  · simp only [div_self (two_ne_zero : (2 : ℝ) ≠ 0), sub_self, rpow_zero, one_mul]
    rw [lpVecNorm_apply, ← rpow_natCast, Nat.cast_ofNat,
      ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) 2)]
    simp only [one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), rpow_one]
    exact sum_le_sum fun i _ ↦ by rw [rpow_two, sq_abs]
  · set p : ℝ := 2 / r
    set q : ℝ := 2 / (2 - r)
    have hp1 : 1 < p := (one_lt_div hrpos).mpr hrlt
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      simp only [p, q, inv_div]
      field_simp
      ring
    set A : ι → ℝ := fun i ↦ (z i ^ 2 * (u i ^ 2 + ε) ^ (r / 2 - 1)) ^ (r / 2)
    set B : ι → ℝ := fun i ↦ ((u i ^ 2 + ε) ^ (r / 2)) ^ ((2 - r) / 2)
    have hAB : ∀ i : ι, A i * B i = |z i| ^ r := fun i ↦ by
      have ha := ha_pos i
      dsimp [A, B]
      rw [mul_rpow (sq_nonneg _) (rpow_nonneg ha.le _), ← rpow_mul ha.le, ← rpow_mul ha.le,
        mul_assoc, ← rpow_add ha,
        show (r / 2 - 1) * (r / 2) + r / 2 * ((2 - r) / 2) = 0 by ring, rpow_zero, mul_one,
        ← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
    have hAp : ∀ i : ι, A i ^ p = z i ^ 2 * (u i ^ 2 + ε) ^ (r / 2 - 1) := fun i ↦ by
      rw [← rpow_mul (mul_nonneg (sq_nonneg _) (rpow_nonneg (ha_pos i).le _)),
        show r / 2 * p = 1 by dsimp [p]; field_simp [hrpos.ne'], rpow_one]
    have hBq : ∀ i : ι, B i ^ q = (u i ^ 2 + ε) ^ (r / 2) := fun i ↦ by
      rw [← rpow_mul (rpow_nonneg (ha_pos i).le _),
        show (2 - r) / 2 * q = 1 by dsimp [q]; field_simp [sub_ne_zero.mpr hrlt.ne'], rpow_one]
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset ι) hpq
      (fun i _ ↦ show 0 ≤ A i from
        rpow_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg (ha_pos i).le _)) _)
      (fun i _ ↦ show 0 ≤ B i from rpow_nonneg (rpow_nonneg (ha_pos i).le _) _)
    simp_rw [hAB, hAp, hBq] at hhold
    have hpow := rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r) hhold
      (div_nonneg zero_le_two hrpos.le)
    have hS_nn : 0 ≤ ∑ i : ι, (u i ^ 2 + ε) ^ (r / 2) :=
      sum_nonneg fun i _ ↦ rpow_nonneg (ha_pos i).le _
    have hZ_nn : 0 ≤ ∑ i : ι, z i ^ 2 * (u i ^ 2 + ε) ^ (r / 2 - 1) :=
      sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (rpow_nonneg (ha_pos i).le _)
    rw [mul_rpow (rpow_nonneg hZ_nn _) (rpow_nonneg hS_nn _), ← rpow_mul hZ_nn, ← rpow_mul hS_nn,
      show 1 / p * (2 / r) = 1 by dsimp [p]; field_simp [hrpos.ne'],
      show 1 / q * (2 / r) = 2 / r - 1 by
        dsimp [q]; field_simp [hrpos.ne', sub_ne_zero.mpr hrlt.ne'],
      rpow_one] at hpow
    have hlhs : lpVecNorm r z ^ 2 = (∑ i : ι, |z i| ^ r) ^ (2 / r) := by
      rw [lpVecNorm_apply, ← rpow_natCast, Nat.cast_ofNat,
        ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r)]
      congr 1; ring
    rw [hlhs]
    refine hpow.trans_eq ?_
    rw [mul_comm]; congr 1; exact sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem eps_bregman_ge [Nonempty ι] {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (v v' : ι → ℝ) :
    ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
      (∑ i : ι, (v' i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 -
        (∑ i : ι, (v i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 -
        (∑ i : ι, (v i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
          ∑ i : ι, (v i ^ 2 + ε) ^ (r / 2 - 1) * v i * (v' i - v i) := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hr0 : r ≠ 0 := hrpos.ne'
  set z : ι → ℝ := v' - v
  let u : ℝ → ι → ℝ := fun t i ↦ v i + t * z i
  let a : ℝ → ι → ℝ := fun t i ↦ u t i ^ 2 + ε
  let S : ℝ → ℝ := fun t ↦ ∑ i : ι, a t i ^ (r / 2)
  let g : ℝ → ℝ := fun t ↦ S t ^ (2 / r) / 2
  let D : ℝ → ℝ := fun t ↦ ∑ i : ι, a t i ^ (r / 2 - 1) * u t i * z i
  let g₁ : ℝ → ℝ := fun t ↦ S t ^ (2 / r - 1) * D t
  let g₂ : ℝ → ℝ := fun t ↦
    (2 - r) * S t ^ (2 / r - 2) * D t ^ 2 +
      S t ^ (2 / r - 1) * ∑ i : ι, a t i ^ (r / 2 - 2) * ((r - 1) * u t i ^ 2 + ε) * z i ^ 2
  have ha_pos : ∀ t i, 0 < a t i := fun t i ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hS_pos : ∀ t, 0 < S t := fun t ↦
    sum_pos (fun i _ ↦ rpow_pos_of_pos (ha_pos t i) _) univ_nonempty
  have hu_deriv : ∀ t i, HasDerivAt (fun s ↦ u s i) (z i) t := fun t i ↦ by
    simpa only [zero_add] using (hasDerivAt_const t (v i)).fun_add (hasDerivAt_mul_const (z i))
  have ha_deriv : ∀ t i, HasDerivAt (fun s ↦ a s i) (2 * u t i * z i) t := fun t i ↦ by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, add_zero, mul_assoc] using
      ((hu_deriv t i).fun_pow 2).fun_add (hasDerivAt_const t ε)
  have hS_deriv : ∀ t, HasDerivAt S (r * D t) t := fun t ↦ by
    have hterm : ∀ i : ι, HasDerivAt (fun s ↦ a s i ^ (r / 2))
        (r * (a t i ^ (r / 2 - 1) * u t i * z i)) t := fun i ↦ by
      convert (ha_deriv t i).rpow_const (p := r / 2) (Or.inl (ha_pos t i).ne') using 1; ring
    simpa only [S, D, mul_sum] using HasDerivAt.fun_sum (u := univ) fun i _ ↦ hterm i
  have hg_deriv : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ by
    convert ((hS_deriv t).rpow_const (p := 2 / r) (Or.inl (hS_pos t).ne')).div_const 2 using 1
    dsimp [g₁]; field_simp [hr0]
  have hD_deriv : ∀ t,
      HasDerivAt D (∑ i : ι, a t i ^ (r / 2 - 2) * ((r - 1) * u t i ^ 2 + ε) * z i ^ 2) t :=
    fun t ↦ by
      have hterm : ∀ i : ι, HasDerivAt (fun s ↦ a s i ^ (r / 2 - 1) * u s i * z i)
          (a t i ^ (r / 2 - 2) * ((r - 1) * u t i ^ 2 + ε) * z i ^ 2) t := fun i ↦ by
        have hp := (ha_deriv t i).rpow_const (p := r / 2 - 1) (Or.inl (ha_pos t i).ne')
        convert (hp.fun_mul (hu_deriv t i)).mul_const (z i) using 1
        have ha1 : a t i ^ (r / 2 - 1) = a t i ^ (r / 2 - 2) * a t i := by
          rw [← rpow_add_one (ha_pos t i).ne']; congr 1; ring
        rw [show (r / 2 - 1 - 1 : ℝ) = r / 2 - 2 by ring, ha1]
        dsimp [a]; ring
      simpa only [D] using HasDerivAt.fun_sum (u := univ) fun i _ ↦ hterm i
  have hg₁_deriv : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hp := (hS_deriv t).rpow_const (p := 2 / r - 1) (Or.inl (hS_pos t).ne')
    convert hp.fun_mul (hD_deriv t) using 1
    dsimp [g₂]
    rw [show (2 / r - 1 - 1 : ℝ) = 2 / r - 2 by ring,
      show r * D t * (2 / r - 1) = (2 - r) * D t by field_simp [hr0]]
    ring
  set c : ℝ := (r - 1) * lpVecNorm r z ^ 2
  have hg₂_ge : ∀ t, c ≤ g₂ t := fun t ↦ by
    have ht1 : 0 ≤ (2 - r) * S t ^ (2 / r - 2) * D t ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hr2) (rpow_nonneg (hS_pos t).le _)) (sq_nonneg _)
    have ht2 : (r - 1) * ∑ i : ι, a t i ^ (r / 2 - 1) * z i ^ 2 ≤
        ∑ i : ι, a t i ^ (r / 2 - 2) * ((r - 1) * u t i ^ 2 + ε) * z i ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have ha1 : a t i ^ (r / 2 - 1) = a t i ^ (r / 2 - 2) * a t i := by
        rw [← rpow_add_one (ha_pos t i).ne']; congr 1; ring
      have hineq : (r - 1) * a t i ≤ (r - 1) * u t i ^ 2 + ε := by
        dsimp [a]; nlinarith [hε, sub_le_iff_le_add.mpr (by linarith : r ≤ 1 + 1)]
      calc (r - 1) * (a t i ^ (r / 2 - 1) * z i ^ 2)
          = a t i ^ (r / 2 - 2) * ((r - 1) * a t i) * z i ^ 2 := by rw [ha1]; ring
        _ ≤ a t i ^ (r / 2 - 2) * ((r - 1) * u t i ^ 2 + ε) * z i ^ 2 := by gcongr
    have hhold := holder_eps_lower_bound hr1 hr2 hε (u t) z
    have hmul := mul_le_mul_of_nonneg_left ht2 (rpow_nonneg (hS_pos t).le (2 / r - 1))
    have hcomb : c ≤ S t ^ (2 / r - 1) * ((r - 1) * ∑ i : ι, a t i ^ (r / 2 - 1) * z i ^ 2) := by
      calc c = (r - 1) * lpVecNorm r z ^ 2 := rfl
        _ ≤ (r - 1) * (S t ^ (2 / r - 1) * ∑ i : ι, a t i ^ (r / 2 - 1) * z i ^ 2) :=
            mul_le_mul_of_nonneg_left hhold (sub_pos.mpr hr1).le
        _ = _ := by ring
    exact hcomb.trans (hmul.trans (le_add_of_nonneg_left ht1))
  let h₁ : ℝ → ℝ := fun t ↦ g₁ t - g₁ 0 - c * t
  have hh₁_deriv : ∀ t, HasDerivAt h₁ (g₂ t - c) t := fun t ↦ by
    simpa only [sub_zero] using ((hg₁_deriv t).sub_const (g₁ 0)).fun_sub (hasDerivAt_const_mul c)
  have hh₁_mono : Monotone h₁ := monotone_of_deriv_nonneg
    (fun t ↦ (hh₁_deriv t).differentiableAt)
    fun t ↦ by rw [(hh₁_deriv t).deriv]; exact sub_nonneg.mpr (hg₂_ge t)
  let h₀ : ℝ → ℝ := fun t ↦ g t - g 0 - g₁ 0 * t - (c / 2) * t ^ 2
  have hh₀_deriv : ∀ t, HasDerivAt h₀ (h₁ t) t := fun t ↦ by
    have hd := (((hg_deriv t).sub_const (g 0)).fun_sub (hasDerivAt_const_mul (g₁ 0))).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (c / 2))
    convert hd using 1
    dsimp [h₁]; ring
  have hh₀_mono : MonotoneOn h₀ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t _ ↦ (hh₀_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh₀_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hh₀_deriv t).deriv, show (0 : ℝ) = h₁ 0 by simp [h₁]]
        exact hh₁_mono (interior_subset ht).1
  have h1 := hh₀_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hu0 : ∀ i, u 0 i = v i := fun i ↦ by simp [u]
  have hu1 : ∀ i, u 1 i = v' i := fun i ↦ by simp [u, z]
  have hz : ∀ i, z i = v' i - v i := fun _ ↦ rfl
  dsimp [h₀, g, g₁, S, D, a, c] at h1
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one,
    one_pow, hu0, hu1, hz] at h1
  linarith

private theorem tendsto_eps_pow {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ (x ^ 2 + ε) ^ (r / 2)) (𝓝[>] 0) (𝓝 (|x| ^ r)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (x ^ 2 + ε) ^ (r / 2)) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inr (div_nonneg hr.le zero_le_two))
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h0 : (x ^ 2 + (0 : ℝ)) ^ (r / 2) = |x| ^ r := by
    rw [add_zero, ← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  rwa [h0] at ht

private theorem tendsto_eps_half_norm_sq {r : ℝ} (hr : 0 < r) (w : ι → ℝ) :
    Tendsto (fun ε : ℝ ↦ (∑ i : ι, (w i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2)
      (𝓝[>] 0) (𝓝 (lpHalfNormSq r w)) := by
  have hsum := tendsto_finsetSum (univ : Finset ι) fun i _ ↦ tendsto_eps_pow hr (w i)
  have houter : ContinuousAt (fun s : ℝ ↦ s ^ (2 / r) / 2) (∑ i : ι, |w i| ^ r) :=
    (continuousAt_id.rpow_const (Or.inr (div_nonneg zero_le_two hr.le))).div_const 2
  have hpow := houter.tendsto.comp hsum
  have heq : (∑ i : ι, |w i| ^ r) ^ (2 / r) / 2 = lpHalfNormSq r w := by
    rw [lpHalfNormSq_apply, lpVecNorm_apply, ← rpow_natCast, Nat.cast_ofNat,
      ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r)]
    congr 2; ring
  rwa [heq] at hpow

private theorem tendsto_eps_grad_pairing {r : ℝ} (hr : 1 < r) (v v' : ι → ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (∑ i : ι, (v i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
        ∑ i : ι, (v i ^ 2 + ε) ^ (r / 2 - 1) * v i * (v' i - v i))
      (𝓝[>] 0) (𝓝 (∑ i : ι, lpHalfNormSqGrad r v i * (v' i - v i))) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  by_cases hv : v = 0
  · subst hv
    simp only [lpHalfNormSqGrad_zero, zero_mul, sum_const_zero, Pi.zero_apply, mul_zero]
    exact tendsto_const_nhds
  · have hS0_pos : 0 < ∑ i : ι, |v i| ^ r := by
      rw [← lpVecNorm_rpow hrpos.ne' v]
      exact rpow_pos_of_pos ((lpVecNorm_pos_iff hrpos v).mpr hv) r
    have hsum := tendsto_finsetSum (univ : Finset ι) fun i _ ↦ tendsto_eps_pow hrpos (v i)
    have hS : Tendsto (fun ε : ℝ ↦ (∑ i : ι, (v i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1)) (𝓝[>] 0)
        (𝓝 (lpVecNorm r v ^ (2 - r))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ s ^ (2 / r - 1)) (∑ i : ι, |v i| ^ r) :=
        continuousAt_id.rpow_const (Or.inl hS0_pos.ne')
      have hcomp := hc.tendsto.comp hsum
      have heq : (∑ i : ι, |v i| ^ r) ^ (2 / r - 1) = lpVecNorm r v ^ (2 - r) := by
        rw [← lpVecNorm_rpow hrpos.ne' v, ← rpow_mul (lpVecNorm_nonneg r v)]
        congr 1; field_simp [hrpos.ne']
      rwa [heq] at hcomp
    have hDterm : ∀ i : ι,
        Tendsto (fun ε : ℝ ↦ (v i ^ 2 + ε) ^ (r / 2 - 1) * v i * (v' i - v i)) (𝓝[>] 0)
          (𝓝 (lpPowerDeriv r (v i) * (v' i - v i))) := fun i ↦ by
      by_cases hvi : v i = 0
      · simp only [hvi, mul_zero, zero_mul, lpPowerDeriv_zero]
        exact tendsto_const_nhds
      · have hc : ContinuousAt (fun ε : ℝ ↦ (v i ^ 2 + ε) ^ (r / 2 - 1) * v i * (v' i - v i))
            0 := (((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by change v i ^ 2 + 0 ≠ 0; rw [add_zero]; exact pow_ne_zero 2 hvi))).mul_const
            _).mul_const _
        have h0 : (v i ^ 2 + (0 : ℝ)) ^ (r / 2 - 1) * v i = lpPowerDeriv r (v i) := by
          rw [add_zero, ← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _),
            show (2 : ℝ) * (r / 2 - 1) = (r - 1) - 1 by ring]
          rcases lt_or_gt_of_ne hvi with hlt | hgt
          · rw [lpPowerDeriv_of_neg hlt, abs_of_neg hlt,
              show (-v i) ^ ((r - 1) - 1) * v i = -((-v i) ^ ((r - 1) - 1) * (-v i)) by ring,
              ← rpow_add_one (neg_pos.mpr hlt).ne', sub_add_cancel]
          · rw [lpPowerDeriv_of_pos hgt, abs_of_pos hgt, ← rpow_add_one hgt.ne', sub_add_cancel]
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa only [h0] using ht
    have hprod := hS.mul (tendsto_finsetSum (univ : Finset ι) fun i _ ↦ hDterm i)
    have heq : lpVecNorm r v ^ (2 - r) * ∑ i : ι, lpPowerDeriv r (v i) * (v' i - v i) =
        ∑ i : ι, lpHalfNormSqGrad r v i * (v' i - v i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [lpHalfNormSqGrad_eq_rpow_mul hrpos, mul_assoc]
    rwa [heq] at hprod

/-- **Strong convexity Bregman lower bound for `G_r(v) = ‖v‖_r ^ 2 / 2`** ($1 < r \le 2$):
`((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i, lpHalfNormSqGrad r v i * (v' i - v i)`. -/
theorem lpHalfNormSq_bregman_ge {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (v v' : ι → ℝ) :
    ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
      lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i : ι, lpHalfNormSqGrad r v i * (v' i - v i) := by
  by_cases hι : Nonempty ι
  · have hrpos : 0 < r := zero_lt_one.trans hr1
    have hlim := ((tendsto_eps_half_norm_sq hrpos v').sub (tendsto_eps_half_norm_sq hrpos v)).sub
      (tendsto_eps_grad_pairing hr1 v v')
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact eps_bregman_ge hr1 hr2 hε v v'
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hv : v' = v := funext fun i ↦ IsEmpty.elim ‹_› i
    subst hv
    simp [lpVecNorm_zero (zero_lt_one.trans hr1).ne']

/-- Convex-combination strong convexity inequality for `Convex.lpHalfNormSq r` on `ι → ℝ`
($1 < r \le 2$). -/
theorem lpHalfNormSq_strongConvex_ineq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ι → ℝ) :
    lpHalfNormSq r (a • u + b • v) ≤
      a * lpHalfNormSq r u + b * lpHalfNormSq r v -
        a * b * ((r - 1) / 2) * lpVecNorm r (u - v) ^ 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  set w : ι → ℝ := a • u + b • v
  have hw : ∀ i, w i = a * u i + b * v i := fun _ ↦ rfl
  have hwu : u - w = b • (u - v) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw]
    calc u i - (a * u i + b * v i) = (a + b) * u i - (a * u i + b * v i) := by rw [hab, one_mul]
      _ = b * (u i - v i) := by ring
  have hwv : v - w = (-a) • (u - v) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw]
    calc v i - (a * u i + b * v i) = (a + b) * v i - (a * u i + b * v i) := by rw [hab, one_mul]
      _ = -a * (u i - v i) := by ring
  have h1 := mul_le_mul_of_nonneg_left (lpHalfNormSq_bregman_ge hr1 hr2 w u) ha
  have h2 := mul_le_mul_of_nonneg_left (lpHalfNormSq_bregman_ge hr1 hr2 w v) hb
  rw [hwu, lpVecNorm_smul hrpos, abs_of_nonneg hb, mul_pow] at h1
  rw [hwv, lpVecNorm_smul hrpos, abs_neg, abs_of_nonneg ha, mul_pow] at h2
  have hlin : a * (∑ i : ι, lpHalfNormSqGrad r w i * (u i - w i)) +
      b * (∑ i : ι, lpHalfNormSqGrad r w i * (v i - w i)) = 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i _ ↦ ?_
    have hcoord : a * (u i - w i) + b * (v i - w i) = 0 := by
      rw [hw]
      calc a * (u i - (a * u i + b * v i)) + b * (v i - (a * u i + b * v i))
          = (1 - (a + b)) * (a * u i + b * v i) := by ring
        _ = 0 := by rw [hab, sub_self, zero_mul]
    calc a * (lpHalfNormSqGrad r w i * (u i - w i)) +
          b * (lpHalfNormSqGrad r w i * (v i - w i))
        = lpHalfNormSqGrad r w i * (a * (u i - w i) + b * (v i - w i)) := by ring
      _ = 0 := by rw [hcoord, mul_zero]
  have hsum := add_le_add h1 h2
  have hlhs : a * (((r - 1) / 2) * (b ^ 2 * lpVecNorm r (u - v) ^ 2)) +
      b * (((r - 1) / 2) * (a ^ 2 * lpVecNorm r (u - v) ^ 2)) =
      a * b * ((r - 1) / 2) * lpVecNorm r (u - v) ^ 2 := by
    calc _ = (a + b) * (a * b * ((r - 1) / 2) * lpVecNorm r (u - v) ^ 2) := by ring
      _ = _ := by rw [hab, one_mul]
  have hrhs : a * (lpHalfNormSq r u - lpHalfNormSq r w -
        ∑ i : ι, lpHalfNormSqGrad r w i * (u i - w i)) +
      b * (lpHalfNormSq r v - lpHalfNormSq r w -
        ∑ i : ι, lpHalfNormSqGrad r w i * (v i - w i)) =
      a * lpHalfNormSq r u + b * lpHalfNormSq r v - lpHalfNormSq r w := by
    calc _ = a * lpHalfNormSq r u + b * lpHalfNormSq r v - (a + b) * lpHalfNormSq r w -
        (a * (∑ i : ι, lpHalfNormSqGrad r w i * (u i - w i)) +
          b * (∑ i : ι, lpHalfNormSqGrad r w i * (v i - w i))) := by ring
      _ = _ := by rw [hab, one_mul, hlin, sub_zero]
  rw [hlhs, hrhs] at hsum
  linarith

/-- `Convex.lpHalfNormSq r` is `(r - 1)`-strongly convex on `ι → ℝ` (with respect to the
canonical sup norm) for `1 < r ≤ 2`. -/
theorem strongConvexOn_lpHalfNormSq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    StrongConvexOn Set.univ (r - 1) (lpHalfNormSq (ι := ι) r) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hineq := lpHalfNormSq_strongConvex_ineq hr1 hr2 ha hb hab u v
  have hnorm : ‖u - v‖ ^ 2 ≤ lpVecNorm r (u - v) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_lpVecNorm (zero_lt_one.trans hr1) (u - v)) 2
  have hm := mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (mul_nonneg ha hb) (div_nonneg (sub_pos.mpr hr1).le zero_le_two))
  simp only [smul_eq_mul]
  linarith

/-- **Strong convexity of $v \mapsto \|v\|_r^2 / 2$ on `PiLp (ENNReal.ofReal r)`**
for `1 < r ≤ 2`. -/
theorem strongConvexOn_piLp_half_norm_sq {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr1 : 1 < r) (hr2 : r ≤ 2) :
    StrongConvexOn Set.univ (r - 1)
      (fun v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hineq := lpHalfNormSq_strongConvex_ineq hr1 hr2 ha hb hab (WithLp.ofLp u) (WithLp.ofLp v)
  have hcomb : WithLp.ofLp (a • u + b • v) = a • WithLp.ofLp u + b • WithLp.ofLp v := rfl
  have hsub : WithLp.ofLp (u - v) = WithLp.ofLp u - WithLp.ofLp v := rfl
  rw [← hcomb, lpHalfNormSq_ofLp_eq hrpos, lpHalfNormSq_ofLp_eq hrpos,
    lpHalfNormSq_ofLp_eq hrpos, ← hsub, lpVecNorm_ofLp_eq_norm hrpos] at hineq
  simpa only [smul_eq_mul, mul_assoc] using hineq

/-- `ENNReal`-indexed version of `Convex.strongConvexOn_piLp_half_norm_sq` for `1 < p ≤ 2`. -/
theorem strongConvexOn_piLp_half_norm_sq_of_ennreal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    StrongConvexOn Set.univ (p.toReal - 1)
      (fun v : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have haux : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = ENNReal.ofReal p.toReal →
      StrongConvexOn Set.univ (p.toReal - 1)
        (fun v : PiLp q (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
    rintro q hq rfl
    exact strongConvexOn_piLp_half_norm_sq hr1 hr2
  exact haux p hp_ofReal.symm

/-- **Scalar Ball–Carlen–Lieb 2-point inequality** (1994): for `1 < r ≤ 2` and `a, b : ℝ`,
`(((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤ (|a| ^ r + |b| ^ r) / 2`. -/
theorem ballCarlenLieb_real {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤
      (|a| ^ r + |b| ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  set u : Fin 2 → ℝ := ![a, b]
  set v : Fin 2 → ℝ := ![b, a]
  have hineq := lpHalfNormSq_strongConvex_ineq hr1 hr2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) u v
  have hpair : ∀ x y : ℝ, lpVecNorm r ![x, y] ^ 2 = (|x| ^ r + |y| ^ r) ^ (2 / r) := fun x y ↦ by
    rw [lpVecNorm_apply, Fin.sum_univ_two, ← rpow_natCast, Nat.cast_ofNat,
      ← rpow_mul (by positivity), show (1 / r) * (2 : ℝ) = 2 / r by ring]
    simp
  have hsame : ∀ x : ℝ, lpVecNorm r ![x, x] ^ 2 = (2 : ℝ) ^ (2 / r) * x ^ 2 := fun x ↦ by
    rw [hpair, show |x| ^ r + |x| ^ r = 2 * |x| ^ r by ring,
      mul_rpow zero_le_two (rpow_nonneg (abs_nonneg _) r), ← rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hrpos.ne', rpow_two, sq_abs]
  have hw : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = ![(a + b) / 2, (a + b) / 2] := by
    ext i; fin_cases i <;> simp [u, v] <;> ring
  have hsub : u - v = ![a - b, -(a - b)] := by
    ext i; fin_cases i <;> simp [u, v]
  rw [lpHalfNormSq_apply, lpHalfNormSq_apply, lpHalfNormSq_apply, hw, hsame, hpair,
    show v = ![b, a] from rfl, hpair, add_comm (|b| ^ r), hsub, hpair, abs_neg,
    show |a - b| ^ r + |a - b| ^ r = 2 * |a - b| ^ r by ring,
    mul_rpow zero_le_two (rpow_nonneg (abs_nonneg _) r), ← rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hrpos.ne', rpow_two, sq_abs] at hineq
  have hquad : (2 : ℝ) ^ (2 / r) * (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ≤
      (|a| ^ r + |b| ^ r) ^ (2 / r) := by linarith
  have hpow := rpow_le_rpow (mul_nonneg (rpow_nonneg zero_le_two _) (by positivity)) hquad
    (div_nonneg hrpos.le zero_le_two)
  rw [mul_rpow (rpow_nonneg zero_le_two _) (by positivity), ← rpow_mul zero_le_two,
    ← rpow_mul (by positivity), show (2 / r) * (r / 2) = 1 by field_simp [hrpos.ne'],
    rpow_one, rpow_one] at hpow
  linarith

/-- **Finite-dimensional $\ell_r$ Ball–Carlen–Lieb 2-point inequality** ($1 < r \le 2$). -/
theorem ballCarlenLieb_lp {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (u v : ι → ℝ) :
    (lpVecNorm r ((1 / 2 : ℝ) • (u + v)) ^ 2 +
        (r - 1) * lpVecNorm r ((1 / 2 : ℝ) • (u - v)) ^ 2) ^ (r / 2) ≤
      (lpVecNorm r u ^ r + lpVecNorm r v ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  set q : ℝ := r / 2
  have hq0 : 0 < q := div_pos hrpos zero_lt_two
  have hq1 : q ≤ 1 := div_le_one_of_le₀ hr2 zero_le_two
  set x : ι → ℝ := fun i ↦ ((u i + v i) / 2) ^ 2
  set y : ι → ℝ := fun i ↦ (r - 1) * ((u i - v i) / 2) ^ 2
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ sq_nonneg _
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ mul_nonneg (sub_pos.mpr hr1).le (sq_nonneg _)
  set X : ℝ := lpVecNorm r ((1 / 2 : ℝ) • (u + v)) ^ 2
  set Y : ℝ := (r - 1) * lpVecNorm r ((1 / 2 : ℝ) • (u - v)) ^ 2
  have hXq : X ^ q = ∑ i : ι, x i ^ q := by
    dsimp [X, q]
    rw [← rpow_natCast, Nat.cast_ofNat, ← rpow_mul (lpVecNorm_nonneg _ _),
      show (2 : ℝ) * (r / 2) = r by ring, lpVecNorm_rpow hrpos.ne']
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [x]
    rw [← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), show (2 : ℝ) * q = r by dsimp [q]; ring]
    simp [div_eq_inv_mul]
  have hYq : Y ^ q = ∑ i : ι, y i ^ q := by
    dsimp [Y, q]
    rw [mul_rpow (sub_pos.mpr hr1).le (sq_nonneg _), ← rpow_natCast, Nat.cast_ofNat,
      ← rpow_mul (lpVecNorm_nonneg _ _), show (2 : ℝ) * (r / 2) = r by ring,
      lpVecNorm_rpow hrpos.ne',
      mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [y]
    rw [mul_rpow (sub_pos.mpr hr1).le (sq_nonneg _), ← sq_abs, ← rpow_two,
      ← rpow_mul (abs_nonneg _), show (2 : ℝ) * q = r by dsimp [q]; ring]
    simp [div_eq_inv_mul]
  have hrev : (X + Y) ^ q ≤ ∑ i : ι, (x i + y i) ^ q := by
    by_cases hX : X = 0
    · rw [hX, zero_add, hYq]
      exact sum_le_sum fun i _ ↦ rpow_le_rpow (hy_nn i) (le_add_of_nonneg_left (hx_nn i)) hq0.le
    by_cases hY : Y = 0
    · rw [hY, add_zero, hXq]
      exact sum_le_sum fun i _ ↦ rpow_le_rpow (hx_nn i) (le_add_of_nonneg_right (hy_nn i)) hq0.le
    have hXpos : 0 < X := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hX)
    have hYpos : 0 < Y :=
      lt_of_le_of_ne (mul_nonneg (sub_pos.mpr hr1).le (sq_nonneg _)) (Ne.symm hY)
    have hXYpos : 0 < X + Y := add_pos hXpos hYpos
    have hconc := Real.concaveOn_rpow hq0.le hq1
    have hsum_le : ∀ i : ι, X / (X + Y) * (x i / X) ^ q + Y / (X + Y) * (y i / Y) ^ q ≤
        ((x i + y i) / (X + Y)) ^ q := fun i ↦ by
      have hcomb := hconc.2 (mem_Ici.mpr (div_nonneg (hx_nn i) hXpos.le))
        (mem_Ici.mpr (div_nonneg (hy_nn i) hYpos.le))
        (div_nonneg hXpos.le hXYpos.le) (div_nonneg hYpos.le hXYpos.le)
        (by field_simp [hXYpos.ne'])
      have hid : X / (X + Y) * (x i / X) + Y / (X + Y) * (y i / Y) = (x i + y i) / (X + Y) := by
        field_simp [hXpos.ne', hYpos.ne', hXYpos.ne']
      simpa only [smul_eq_mul, hid] using hcomb
    have hsum_all := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ hsum_le i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,
      show (∑ i : ι, (x i / X) ^ q) = 1 by
        simp_rw [div_rpow (hx_nn _) hXpos.le, ← sum_div, ← hXq,
          div_self (rpow_pos_of_pos hXpos q).ne'],
      show (∑ i : ι, (y i / Y) ^ q) = 1 by
        simp_rw [div_rpow (hy_nn _) hYpos.le, ← sum_div, ← hYq,
          div_self (rpow_pos_of_pos hYpos q).ne'],
      mul_one, mul_one, ← add_div, div_self hXYpos.ne'] at hsum_all
    simp_rw [div_rpow (add_nonneg (hx_nn _) (hy_nn _)) hXYpos.le, ← sum_div] at hsum_all
    rwa [one_le_div (rpow_pos_of_pos hXYpos q)] at hsum_all
  have hpoint : ∑ i : ι, (x i + y i) ^ q ≤ (lpVecNorm r u ^ r + lpVecNorm r v ^ r) / 2 := by
    rw [lpVecNorm_rpow hrpos.ne' u, lpVecNorm_rpow hrpos.ne' v, ← sum_add_distrib, sum_div]
    exact sum_le_sum fun i _ ↦ ballCarlenLieb_real hr1 hr2 (u i) (v i)
  exact hrev.trans hpoint

/-- **`PiLp` Ball–Carlen–Lieb 2-point inequality** ($1 < r \le 2$). -/
theorem ballCarlenLieb_piLp {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (u v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    (‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 + (r - 1) * ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2) ^ (r / 2) ≤
      (‖u‖ ^ r + ‖v‖ ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hb := ballCarlenLieb_lp hr1 hr2 (WithLp.ofLp u) (WithLp.ofLp v)
  have hadd : WithLp.ofLp ((1 / 2 : ℝ) • (u + v)) =
      (1 / 2 : ℝ) • (WithLp.ofLp u + WithLp.ofLp v) := rfl
  have hsub : WithLp.ofLp ((1 / 2 : ℝ) • (u - v)) =
      (1 / 2 : ℝ) • (WithLp.ofLp u - WithLp.ofLp v) := rfl
  rwa [← hadd, ← hsub, lpVecNorm_ofLp_eq_norm hrpos, lpVecNorm_ofLp_eq_norm hrpos,
    lpVecNorm_ofLp_eq_norm hrpos, lpVecNorm_ofLp_eq_norm hrpos] at hb

end StrongConvexity

/-! ### Separable $\ell_r$ Bregman divergence and witnesses -/

section SeparableBregman

variable {ι : Type*} [Fintype ι]

/-- Separable $\ell_r$ power potential `P_r(v) = ∑ i, lpPower r (v i)`. -/
def lpPowerSum (r : ℝ) (v : ι → ℝ) : ℝ := ∑ i : ι, lpPower r (v i)

/-- Function-level unfolding of `Convex.lpPowerSum`. -/
theorem lpPowerSum_def (r : ℝ) :
    lpPowerSum (ι := ι) r = fun v ↦ ∑ i : ι, lpPower r (v i) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerSum`. -/
theorem lpPowerSum_apply (r : ℝ) (v : ι → ℝ) :
    lpPowerSum r v = ∑ i : ι, lpPower r (v i) := by rfl

@[simp]
theorem lpPowerSum_zero (r : ℝ) : lpPowerSum r (0 : ι → ℝ) = 0 := by
  simp [lpPowerSum_apply]

/-- Separable $\ell_r$ Bregman divergence `∑ i, lpPowerBregman r (u i) (v i)`. -/
def lpPowerSumBregman (r : ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, lpPowerBregman r (u i) (v i)

/-- Function-level unfolding of `Convex.lpPowerSumBregman`. -/
theorem lpPowerSumBregman_def (r : ℝ) :
    lpPowerSumBregman (ι := ι) r = fun u v ↦ ∑ i : ι, lpPowerBregman r (u i) (v i) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerSumBregman`. -/
theorem lpPowerSumBregman_apply (r : ℝ) (u v : ι → ℝ) :
    lpPowerSumBregman r u v = ∑ i : ι, lpPowerBregman r (u i) (v i) := by rfl

@[simp, grind =]
theorem lpPowerSumBregman_self (r : ℝ) (v : ι → ℝ) : lpPowerSumBregman r v v = 0 := by
  simp [lpPowerSumBregman_apply]

/-- Expansion of `Convex.lpPowerSumBregman` as `P_r(u) - P_r(v) - ∑ i, φ_r'(v_i)(u_i - v_i)`. -/
theorem lpPowerSumBregman_eq_sub (r : ℝ) (u v : ι → ℝ) :
    lpPowerSumBregman r u v =
      lpPowerSum r u - lpPowerSum r v - ∑ i : ι, lpPowerDeriv r (v i) * (u i - v i) := by
  simp only [lpPowerSumBregman_apply, lpPowerBregman_apply, lpPowerSum_apply, sum_sub_distrib]

/-- Nonnegativity of `Convex.lpPowerSumBregman` for `1 < r`. -/
theorem lpPowerSumBregman_nonneg {r : ℝ} (hr : 1 < r) (u v : ι → ℝ) :
    0 ≤ lpPowerSumBregman r u v :=
  sum_nonneg fun i _ ↦ lpPowerBregman_nonneg hr (u i) (v i)

/-- **Kindermann separable $\ell_r$ approximate Bregman symmetry** (2019): for `1 < r ≤ 2`
and `u, v : ι → ℝ`, `lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v`. -/
theorem lpPowerSum_bregman_symm_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (u v : ι → ℝ) :
    lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v := by
  rw [lpPowerSumBregman_apply, lpPowerSumBregman_apply, mul_sum]
  exact sum_le_sum fun i _ ↦ lpPowerBregman_symm_le hr1 hr2 (u i) (v i)

end SeparableBregman

section Witnesses

private theorem four_rpow_three_halves : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← rpow_natCast (2 : ℝ) 2, Nat.cast_ofNat,
    ← rpow_mul zero_le_two]
  norm_num

private theorem sixteen_rpow_three_halves : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← rpow_natCast (4 : ℝ) 2, Nat.cast_ofNat,
    ← rpow_mul zero_le_four]
  norm_num

/-- Non-degenerate scalar Ball–Carlen–Lieb witness at `r = 3 / 2`, `a = 16`, `b = 4`,
verifying strict inequality `118 ^ (3 / 4) < 36`. -/
theorem ballCarlenLieb_real_witness :
    let r : ℝ := 3 / 2
    let a : ℝ := 16
    let b : ℝ := 4
    (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤
      (|a| ^ r + |b| ^ r) / 2 ∧
      (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) <
        (|a| ^ r + |b| ^ r) / 2 := by
  refine ⟨ballCarlenLieb_real (by norm_num) (by norm_num) 16 4, ?_⟩
  have hlhs : (((16 + 4 : ℝ) / 2) ^ 2 + (3 / 2 - 1) * ((16 - 4) / 2) ^ 2) ^ ((3 / 2 : ℝ) / 2) =
      (118 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  have hrhs : (|(16 : ℝ)| ^ (3 / 2 : ℝ) + |(4 : ℝ)| ^ (3 / 2 : ℝ)) / 2 = 36 := by
    norm_num [sixteen_rpow_three_halves, four_rpow_three_halves]
  rw [hlhs, hrhs]
  have hpow4 : ((118 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (36 : ℝ) ^ (4 : ℕ) := by
    rw [← rpow_natCast ((118 : ℝ) ^ ((3 : ℝ) / 4)) 4, Nat.cast_ofNat, ← rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4

/-- Non-degenerate `Fin 2` witness for `Convex.lpHalfNormSq_bregman_ge` at `r = 3 / 2`,
`v = ![4, 0]`, `v' = ![0, 4]`. -/
theorem lpHalfNormSq_bregman_ge_witness :
    let r : ℝ := 3 / 2
    let v : Fin 2 → ℝ := ![4, 0]
    let v' : Fin 2 → ℝ := ![0, 4]
    ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
      lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i : Fin 2, lpHalfNormSqGrad r v i * (v' i - v i) ∧
      ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 < 16 := by
  refine ⟨lpHalfNormSq_bregman_ge (by norm_num) (by norm_num) ![4, 0] ![0, 4], ?_⟩
  have hsub :
      lpVecNorm (3 / 2 : ℝ) ((![0, 4] : Fin 2 → ℝ) - ![4, 0]) = (16 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [lpVecNorm_apply, Fin.sum_univ_two]
    simp [four_rpow_three_halves]
    norm_num
  rw [hsub, ← rpow_natCast ((16 : ℝ) ^ ((2 : ℝ) / 3)) 2, Nat.cast_ofNat,
    ← rpow_mul (by norm_num)]
  have h4 := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 16)
    (by norm_num : (2 : ℝ) / 3 * 2 < 3 / 2)
  linarith [h4, sixteen_rpow_three_halves]

/-- Non-degenerate asymmetric `Fin 2` witness for `Convex.lpPowerSum_bregman_symm_le` at
`r = 3 / 2`, `u = ![0, 0]`, `v = ![1, 4]`, showing `D(v, u) = 6 > 3 = D(u, v)` while
`D(v, u) ≤ 4 * D(u, v) = 12`. -/
theorem lpPowerSum_bregman_symm_le_witness :
    let r : ℝ := 3 / 2
    let u : Fin 2 → ℝ := ![0, 0]
    let v : Fin 2 → ℝ := ![1, 4]
    lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v ∧
      lpPowerSumBregman r v u = 6 ∧ lpPowerSumBregman r u v = 3 := by
  refine ⟨lpPowerSum_bregman_symm_le (by norm_num) (by norm_num) ![0, 0] ![1, 4], ?_, ?_⟩
  · rw [lpPowerSumBregman_apply, Fin.sum_univ_two]
    simp [lpPowerBregman_zero_right, lpPower_apply, four_rpow_three_halves]
    norm_num
  · rw [lpPowerSumBregman_apply, Fin.sum_univ_two]
    simp [lpPowerBregman_zero_left (by norm_num : (3 / 2 : ℝ) ≠ 0), four_rpow_three_halves]
    norm_num

end Witnesses

end Convex
