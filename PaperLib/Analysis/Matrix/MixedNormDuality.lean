/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Mixed $\\ell^p$ Duality Maps and Critical-Point Optimality

This module develops the real finite-dimensional $\\ell^p$ norm `Matrix.lpNormReal`, the normalized
$\\ell^p$ duality map `Matrix.lpDualityMap`, the nonlinear power iteration operator
`Matrix.gthPowerStep`, Fréchet differentiability and critical-point equivalence for the mixed
Rayleigh quotient, and the Gautier–Tudisco–Hein (2019, Theorem 3.2) global optimality theorem for
positive critical points (`1 < q ≤ p`).

## Main declarations

- `Matrix.lpNormReal`, `Matrix.lpNormReal_def`, `Matrix.lpNormReal_nonneg`,
  `Matrix.lpNormReal_eq_zero_iff`, `Matrix.lpNormReal_pos`, `Matrix.lpNormReal_smul`,
  `Matrix.lpNormReal_abs`, `Matrix.lpNormReal_mono_of_nonneg`, `Matrix.lpNormReal_rpow_eq_sum`,
  `Matrix.continuous_lpNormReal`, `Matrix.hasFDerivAt_lpNormReal`.
- `Matrix.lpDualityMap`, `Matrix.lpDualityMap_def`, `Matrix.lpDualityMap_apply`,
  `Matrix.lpDualityMap_pos_apply`, `Matrix.lpNormReal_lpDualityMap`,
  `Matrix.dotProduct_lpDualityMap`, `Matrix.lpDualityMap_smul`,
  `Matrix.lpDualityMap_dual_lpDualityMap`.
- `Matrix.gthPowerStep`, `Matrix.gthPowerStep_def`, `Matrix.gthPowerStep_smul`,
  `Matrix.gthPowerStep_pos_of_pos`, `Matrix.hasFDerivAt_mixedNormRatio`,
  `Matrix.hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep`.
- `Matrix.gth_nonneg_mixedNorm_critical_isMax`: every entrywise positive critical point of
  $f_A(x) = \\|A x\\|_q / \\|x\\|_p$ ($1 < q \\le p$) is a global maximizer.
-/

public section

open Filter Finset Set Topology
open scoped Matrix

namespace Matrix

section LpNormAndDuality

variable {ι : Type*} [Fintype ι]

/-- The real $\ell^p$ norm `‖x‖_p = (∑ i, |x i| ^ p) ^ (1 / p)` on `ι → ℝ`. -/
noncomputable def lpNormReal (p : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, |x i| ^ p) ^ (1 / p)

/-- Definitional expansion of `Matrix.lpNormReal`. -/
theorem lpNormReal_def (p : ℝ) (x : ι → ℝ) :
    lpNormReal p x = (∑ i : ι, |x i| ^ p) ^ (1 / p) := by
  unfold lpNormReal; rfl

private lemma sum_abs_rpow_nonneg (p : ℝ) (x : ι → ℝ) : 0 ≤ ∑ i : ι, |x i| ^ p :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p

/-- `Matrix.lpNormReal` is always nonnegative. -/
theorem lpNormReal_nonneg (p : ℝ) (x : ι → ℝ) : 0 ≤ lpNormReal p x :=
  Real.rpow_nonneg (sum_abs_rpow_nonneg p x) _

/-- `Matrix.lpNormReal p x = 0 ↔ x = 0` for `0 < p`. -/
@[simp]
theorem lpNormReal_eq_zero_iff {p : ℝ} (hp : 0 < p) {x : ι → ℝ} :
    lpNormReal p x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · rw [lpNormReal_def] at h
    have hsum : ∑ i : ι, |x i| ^ p = 0 :=
      (Real.rpow_eq_zero (sum_abs_rpow_nonneg p x) (one_div_pos.mpr hp).ne').mp h
    ext i
    have hi : |x i| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p).mp hsum i
        (Finset.mem_univ i)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (x i)) hp.ne').mp hi)
  · subst hx
    rw [lpNormReal_def]
    simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- Positive homogeneity of `Matrix.lpNormReal`: `lpNormReal p (c • x) = |c| * lpNormReal p x`. -/
theorem lpNormReal_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : ι → ℝ) :
    lpNormReal p (c • x) = |c| * lpNormReal p x := by
  rw [lpNormReal_def, lpNormReal_def]
  have hsum : ∑ i : ι, |(c • x) i| ^ p = |c| ^ p * ∑ i : ι, |x i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (sum_abs_rpow_nonneg p x),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Entrywise absolute value preserves `Matrix.lpNormReal`. -/
@[simp]
theorem lpNormReal_abs (p : ℝ) (x : ι → ℝ) :
    lpNormReal p (fun i ↦ |x i|) = lpNormReal p x := by
  simp only [lpNormReal_def, abs_abs]

/-- Entrywise monotonicity of `Matrix.lpNormReal` for nonnegative vectors when `0 < p`. -/
theorem lpNormReal_mono_of_nonneg {p : ℝ} (hp : 0 < p) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    lpNormReal p x ≤ lpNormReal p y := by
  rw [lpNormReal_def, lpNormReal_def]
  refine Real.rpow_le_rpow (sum_abs_rpow_nonneg p x) (Finset.sum_le_sum fun i _ ↦ ?_)
    (one_div_pos.mpr hp).le
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  rw [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))]
  exact hxy i

/-- Power identity `lpNormReal p x ^ p = ∑ i, |x i| ^ p` for `0 < p`. -/
theorem lpNormReal_rpow_eq_sum {p : ℝ} (hp : 0 < p) (x : ι → ℝ) :
    lpNormReal p x ^ p = ∑ i : ι, |x i| ^ p := by
  rw [lpNormReal_def, ← Real.rpow_mul (sum_abs_rpow_nonneg p x), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Continuity of `Matrix.lpNormReal p` when `0 < p`. -/
theorem continuous_lpNormReal {p : ℝ} (hp : 0 < p) : Continuous (lpNormReal (ι := ι) p) := by
  unfold lpNormReal
  refine Continuous.rpow_const (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    (fun _ ↦ Or.inr (one_div_pos.mpr hp).le)
  exact ((continuous_apply i).abs).rpow_const (fun _ ↦ Or.inr hp.le)

private lemma realSign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma realSign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha,
      Real.sign_of_neg hb]; ring
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha,
      Real.sign_of_pos hb]; ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha,
      Real.sign_of_neg hb]; ring
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb, one_mul]

/-- Normalized $\ell^p$ duality map `J_p(x)`: equals `0` at `x = 0`, and otherwise has `i`-th entry
`(|x i| ^ (p - 1) * Real.sign (x i)) / lpNormReal p x ^ (p - 1)`. -/
noncomputable def lpDualityMap (p : ℝ) (x : ι → ℝ) : ι → ℝ :=
  let _ := Classical.propDecidable (x = 0)
  if x = 0 then 0 else
    fun i ↦ abs (x i) ^ (p - 1) * Real.sign (x i) / (lpNormReal p x) ^ (p - 1)

/-- Definitional expansion of `Matrix.lpDualityMap`. -/
theorem lpDualityMap_def (p : ℝ) (x : ι → ℝ) :
    lpDualityMap p x = (let _ := Classical.propDecidable (x = 0)
      if x = 0 then 0 else
        fun i ↦ abs (x i) ^ (p - 1) * Real.sign (x i) / (lpNormReal p x) ^ (p - 1)) := by
  unfold lpDualityMap; rfl

/-- Coordinate formula for `Matrix.lpDualityMap` at a nonzero vector `x`. -/
theorem lpDualityMap_apply {p : ℝ} {x : ι → ℝ} (hx : x ≠ 0) (i : ι) :
    lpDualityMap p x i = |x i| ^ (p - 1) * Real.sign (x i) / (lpNormReal p x) ^ (p - 1) := by
  rw [lpDualityMap_def, ite_eq_right hx]

/-- Coordinate formula for `Matrix.lpDualityMap` on a nonzero nonnegative vector when `1 < p`. -/
theorem lpDualityMap_pos_apply {p : ℝ} (hp : 1 < p) {x : ι → ℝ} (hx0 : x ≠ 0)
    (hx : ∀ i, 0 ≤ x i) (i : ι) :
    lpDualityMap p x i = x i ^ (p - 1) / (lpNormReal p x) ^ (p - 1) := by
  rw [lpDualityMap_apply hx0 i]
  rcases eq_or_lt_of_le (hx i) with h0 | hpos
  · simp [← h0, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_one]

/-- Strict positivity of `Matrix.lpNormReal p x` for `0 < p` and `x ≠ 0`. -/
theorem lpNormReal_pos {p : ℝ} (hp : 0 < p) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < lpNormReal p x :=
  lt_of_le_of_ne (lpNormReal_nonneg p x) (Ne.symm ((lpNormReal_eq_zero_iff hp).not.mpr hx))

private lemma dualExp_sub_one {p : ℝ} (hp : 1 < p) : p / (p - 1) - 1 = 1 / (p - 1) := by
  have h : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp; ring

private lemma dualExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

private lemma dualExp_conj {p : ℝ} (hp : 1 < p) :
    (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have h : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp; ring

/-- The normalized duality map `J_p(x)` has unit `p*`-norm when `x ≠ 0` and `1 < p`. -/
theorem lpNormReal_lpDualityMap {p : ℝ} (hp : 1 < p) {x : ι → ℝ} (hx : x ≠ 0) :
    lpNormReal (p / (p - 1)) (lpDualityMap p x) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hnorm_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx
  rw [lpNormReal_def]
  have hsum : ∑ i : ι, |lpDualityMap p x i| ^ (p / (p - 1)) = 1 := by
    have hterm (i : ι) :
        |lpDualityMap p x i| ^ (p / (p - 1)) = |x i| ^ p / lpNormReal p x ^ p := by
      rw [lpDualityMap_apply hx i, abs_div, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos (Real.rpow_pos_of_pos hnorm_pos _)]
      rcases eq_or_ne (x i) 0 with h0 | hne
      · simp [h0, Real.zero_rpow hp1.ne', Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
      · have habs : |Real.sign (x i)| = 1 := by
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · simp [Real.sign_of_neg hneg]
          · simp [Real.sign_of_pos hpos]
        rw [habs, mul_one, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_pos_of_pos hnorm_pos _).le, ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_mul hnorm_pos.le, mul_div_cancel₀ _ hp1.ne']
    simp_rw [hterm, ← Finset.sum_div, ← lpNormReal_rpow_eq_sum hp0,
      div_self (Real.rpow_pos_of_pos hnorm_pos p).ne']
  rw [hsum, Real.one_rpow]

/-- Exact duality pairing `x ⬝ᵥ J_p(x) = lpNormReal p x` for `1 < p`. -/
theorem dotProduct_lpDualityMap {p : ℝ} (hp : 1 < p) (x : ι → ℝ) :
    x ⬝ᵥ lpDualityMap p x = lpNormReal p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hx : x = 0
  · subst hx
    rw [zero_dotProduct, (lpNormReal_eq_zero_iff hp0).mpr rfl]
  have hnorm_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx
  calc x ⬝ᵥ lpDualityMap p x
      = ∑ i : ι, x i * (|x i| ^ (p - 1) * Real.sign (x i) / lpNormReal p x ^ (p - 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lpDualityMap_apply hx i]
    _ = ∑ i : ι, |x i| ^ p / lpNormReal p x ^ (p - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmul : x i * (|x i| ^ (p - 1) * Real.sign (x i)) = |x i| ^ p := by
            rcases eq_or_ne (x i) 0 with h0 | hne
            · simp [h0, Real.zero_rpow hp0.ne']
            · calc x i * (|x i| ^ (p - 1) * Real.sign (x i))
                  = (Real.sign (x i) * |x i|) * (|x i| ^ (p - 1) * Real.sign (x i)) := by
                      rw [realSign_mul_abs]
                _ = (Real.sign (x i) * Real.sign (x i)) * (|x i| * |x i| ^ (p - 1)) := by ring
                _ = 1 * |x i| ^ p := by
                      have hsq : Real.sign (x i) * Real.sign (x i) = 1 := by
                        rcases lt_or_gt_of_ne hne with hneg | hpos
                        · rw [Real.sign_of_neg hneg]; ring
                        · rw [Real.sign_of_pos hpos]; ring
                      rw [hsq, ← Real.rpow_one_add' (abs_nonneg (x i)) (by linarith),
                        show 1 + (p - 1) = p by ring]
                _ = |x i| ^ p := one_mul _
          rw [mul_div_assoc', hmul]
    _ = (∑ i : ι, |x i| ^ p) / lpNormReal p x ^ (p - 1) := (Finset.sum_div _ _ _).symm
    _ = lpNormReal p x ^ p / lpNormReal p x ^ (p - 1) := by rw [lpNormReal_rpow_eq_sum hp0]
    _ = lpNormReal p x := by
          rw [← Real.rpow_sub hnorm_pos, show p - (p - 1) = 1 by ring, Real.rpow_one]

/-- Positive `0`-homogeneity of `Matrix.lpDualityMap`: for `0 < c`, `J_p(c • x) = J_p(x)`. -/
theorem lpDualityMap_smul {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    lpDualityMap p (c • x) = lpDualityMap p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hx : x = 0
  · subst hx; simp only [smul_zero]
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  ext i
  rw [lpDualityMap_apply hcx i, lpDualityMap_apply hx i, lpNormReal_smul hp0 c x,
    abs_of_pos hc, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg (x i)), Real.mul_rpow hc.le (lpNormReal_nonneg p x),
    realSign_mul, Real.sign_of_pos hc, one_mul]
  have hc_pow : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [mul_assoc, mul_div_mul_left _ _ hc_pow]

/-- Involution identity: `J_{p*}(J_p(x)) = (lpNormReal p x)⁻¹ • x` for `x ≠ 0` and `1 < p`. -/
theorem lpDualityMap_dual_lpDualityMap {p : ℝ} (hp : 1 < p) {x : ι → ℝ} (hx : x ≠ 0) :
    lpDualityMap (p / (p - 1)) (lpDualityMap p x) = (lpNormReal p x)⁻¹ • x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnorm_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx
  have hj_ne : lpDualityMap p x ≠ 0 := fun h0 ↦ by
    have h := dotProduct_lpDualityMap hp x
    rw [h0, dotProduct_zero] at h
    exact hnorm_pos.ne' h.symm
  have hj_norm : lpNormReal (p / (p - 1)) (lpDualityMap p x) = 1 :=
    lpNormReal_lpDualityMap hp hx
  ext i
  rw [lpDualityMap_apply hj_ne i, hj_norm, Real.one_rpow, div_one, dualExp_sub_one hp,
    lpDualityMap_apply hx i, abs_div, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_pos (Real.rpow_pos_of_pos hnorm_pos _), Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rcases lt_trichotomy (x i) 0 with hneg | h0 | hpos
  · have hsig : Real.sign (x i) = -1 := Real.sign_of_neg hneg
    have hnum_neg : |x i| ^ (p - 1) * (-1) / lpNormReal p x ^ (p - 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _) (by norm_num))
        (Real.rpow_pos_of_pos hnorm_pos _)
    have hnum_neg' : -|x i| ^ (p - 1) / lpNormReal p x ^ (p - 1) < 0 := by
      simpa only [mul_neg_one] using hnum_neg
    simp only [hsig, abs_neg, abs_one, mul_one, mul_neg_one, Real.sign_of_neg hnum_neg']
    rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos hnorm_pos _).le,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hp1.ne',
      Real.rpow_one, Real.rpow_one, abs_of_neg hneg]; ring
  · simp [h0, Real.zero_rpow hp1.ne']
  · have hsig : Real.sign (x i) = 1 := Real.sign_of_pos hpos
    have hnum_pos : 0 < |x i| ^ (p - 1) / lpNormReal p x ^ (p - 1) :=
      div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _) (Real.rpow_pos_of_pos hnorm_pos _)
    simp only [hsig, abs_one, mul_one, Real.sign_of_pos hnum_pos]
    rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos hnorm_pos _).le,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hp1.ne',
      Real.rpow_one, Real.rpow_one, abs_of_pos hpos]

/-- Fréchet derivative of `Matrix.lpNormReal p` at `x ≠ 0` for `1 < p`:
`D(lpNormReal p)(x)(h) = lpDualityMap p x ⬝ᵥ h`. -/
theorem hasFDerivAt_lpNormReal {p : ℝ} (hp : 1 < p) {x : ι → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (lpNormReal p)
      (∑ i : ι, (lpDualityMap p x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnorm_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx
  have hsum_pos : 0 < ∑ i : ι, |x i| ^ p := by
    rw [← lpNormReal_rpow_eq_sum hp0]; exact Real.rpow_pos_of_pos hnorm_pos p
  have hterm (i : ι) :
      HasFDerivAt (fun y : ι → ℝ ↦ |y i| ^ p)
        ((p * |x i| ^ (p - 1) * Real.sign (x i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x := by
    have hd := (hasDerivAt_abs_rpow (x i) hp).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rcases lt_trichotomy (x i) 0 with hneg | h0 | hpos
    · have hpow : |x i| ^ (p - 2) * (-x i) = |x i| ^ (p - 1) := by
        rw [abs_of_neg hneg, ← Real.rpow_add_one (neg_pos.mpr hneg).ne']; ring_nf
      rw [Real.sign_of_neg hneg]
      calc (p * |x i| ^ (p - 2) * x i) * h i
          = (-(p * (|x i| ^ (p - 2) * (-x i)))) * h i := by ring
        _ = (p * |x i| ^ (p - 1) * (-1)) * h i := by rw [hpow]; ring
    · simp [h0]
    · have hpow : |x i| ^ (p - 2) * x i = |x i| ^ (p - 1) := by
        rw [abs_of_pos hpos, ← Real.rpow_add_one hpos.ne']; ring_nf
      rw [Real.sign_of_pos hpos, mul_one, ← hpow]
      ring
  have hsum :
      HasFDerivAt (fun y : ι → ℝ ↦ ∑ i : ι, |y i| ^ p)
        (∑ i : ι, (p * |x i| ^ (p - 1) * Real.sign (x i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hpow := hsum.rpow_const (p := 1 / p) (Or.inl hsum_pos.ne')
  refine hpow.congr_fderiv ?_
  ext h
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, lpDualityMap_apply hx]
  have hbase : (∑ i : ι, |x i| ^ p) ^ (1 / p - 1) = (lpNormReal p x ^ (p - 1))⁻¹ := by
    rw [← lpNormReal_rpow_eq_sum hp0, ← Real.rpow_mul (lpNormReal_nonneg p x),
      ← Real.rpow_neg (lpNormReal_nonneg p x)]
    congr 1; field_simp [hp0.ne']; ring
  rw [hbase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]
  field_simp [hp0.ne']

end LpNormAndDuality

section PowerIterationStep

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Gautier–Tudisco–Hein nonlinear power step
`T(x) = J_{p*}(Aᵀ (J_q(A x)))` for mixed `ℓ^p → ℓ^q` norms. -/
noncomputable def gthPowerStep (A : Matrix m n ℝ) (p q : ℝ) (x : n → ℝ) : n → ℝ :=
  lpDualityMap (p / (p - 1)) (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x))

/-- Definitional expansion of `Matrix.gthPowerStep`. -/
theorem gthPowerStep_def (A : Matrix m n ℝ) (p q : ℝ) (x : n → ℝ) :
    gthPowerStep A p q x = lpDualityMap (p / (p - 1)) (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) := by
  unfold gthPowerStep; rfl

omit [Fintype n] in
private lemma exists_entry_pos_of_mulVec_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k) (j : n) :
    ∃ i : m, 0 < A i j := by
  obtain ⟨k, hjk⟩ := hATA j
  have hsum : 0 < ∑ i : m, A i j * A i k := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hjk
  obtain ⟨i, _, hi⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ ↦ mul_nonneg (hA i j) (hA i k)).mp hsum
  have hAi : 0 < A i j := lt_of_le_of_ne (hA i j) fun h0 ↦ by simp [← h0] at hi
  exact ⟨i, hAi⟩

omit [Fintype n] in
private lemma diag_ATA_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k) (j : n) :
    0 < (Aᵀ * A) j j := by
  obtain ⟨i, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j
  have hle : A i j * A i j ≤ ∑ r : m, A r j * A r j :=
    Finset.single_le_sum (fun r _ ↦ mul_nonneg (hA r j) (hA r j)) (Finset.mem_univ i)
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using (mul_pos hAi hAi).trans_le hle

omit [Fintype m] in
private lemma mulVec_pos_nonneg {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : m) : 0 ≤ (A *ᵥ x) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

private lemma mulVec_ne_zero_of_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {x : n → ℝ} (hx : ∀ j, 0 < x j) : A *ᵥ x ≠ 0 := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨i₀, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j₀
  have hpos : 0 < (A *ᵥ x) i₀ := by
    have hle : A i₀ j₀ * x j₀ ≤ ∑ j : n, A i₀ j * x j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i₀ j) (hx j).le) (Finset.mem_univ j₀)
    exact (mul_pos hAi (hx j₀)).trans_le hle
  exact fun h0 ↦ hpos.ne' (congrFun h0 i₀)

private lemma transpose_mulVec_duality_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {q : ℝ} (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) (j : n) :
    0 < (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hAx_ne : A *ᵥ x ≠ 0 := mulVec_ne_zero_of_pos hA hATA hx
  have hAx_nn : ∀ i, 0 ≤ (A *ᵥ x) i := fun i ↦ mulVec_pos_nonneg hA (fun l ↦ (hx l).le) i
  have hAx_norm : 0 < lpNormReal q (A *ᵥ x) := lpNormReal_pos hq0 hAx_ne
  obtain ⟨i₀, hAi⟩ := exists_entry_pos_of_mulVec_pos hA hATA j
  have hAxi₀ : 0 < (A *ᵥ x) i₀ := by
    have hle : A i₀ j * x j ≤ ∑ l : n, A i₀ l * x l :=
      Finset.single_le_sum (fun l _ ↦ mul_nonneg (hA i₀ l) (hx l).le) (Finset.mem_univ j)
    exact (mul_pos hAi (hx j)).trans_le hle
  have hJ_pos : 0 < lpDualityMap q (A *ᵥ x) i₀ := by
    rw [lpDualityMap_pos_apply hq hAx_ne hAx_nn i₀]
    exact div_pos (Real.rpow_pos_of_pos hAxi₀ _) (Real.rpow_pos_of_pos hAx_norm _)
  have hJ_nn : ∀ i, 0 ≤ lpDualityMap q (A *ᵥ x) i := fun i ↦ by
    rw [lpDualityMap_pos_apply hq hAx_ne hAx_nn i]
    exact div_nonneg (Real.rpow_nonneg (hAx_nn i) _) (Real.rpow_nonneg (lpNormReal_nonneg _ _) _)
  have hle : A i₀ j * lpDualityMap q (A *ᵥ x) i₀ ≤
      ∑ i : m, Aᵀ j i * lpDualityMap q (A *ᵥ x) i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hA i j) (hJ_nn i)) (Finset.mem_univ i₀)
  exact (mul_pos hAi hJ_pos).trans_le hle

/-- Positive `0`-homogeneity of `Matrix.gthPowerStep`: for `0 < c`, `T(c • x) = T(x)`. -/
theorem gthPowerStep_smul (A : Matrix m n ℝ) {p q : ℝ} (hq : 1 < q)
    {c : ℝ} (hc : 0 < c) (x : n → ℝ) :
    gthPowerStep A p q (c • x) = gthPowerStep A p q x := by
  rw [gthPowerStep_def, gthPowerStep_def, mulVec_smul, lpDualityMap_smul hq hc]

/-- When `A ≥ 0` and every row of `Aᵀ * A` has a positive entry, `gthPowerStep` maps positive
vectors into entrywise positive unit `ℓ^p`-sphere vectors. -/
theorem gthPowerStep_pos_of_pos [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    (∀ j, 0 < gthPowerStep A p q x j) ∧ lpNormReal p (gthPowerStep A p q x) = 1 := by
  have hv_pos := transpose_mulVec_duality_pos hA hATA hq hx
  have hv_ne : Aᵀ *ᵥ lpDualityMap q (A *ᵥ x) ≠ 0 := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact fun h0 ↦ (hv_pos j₀).ne' (congrFun h0 j₀)
  have hp_dual : 1 < p / (p - 1) := dualExp_gt_one hp
  have hv_norm : 0 < lpNormReal (p / (p - 1)) (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) :=
    lpNormReal_pos (zero_lt_one.trans hp_dual) hv_ne
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [gthPowerStep_def, lpDualityMap_pos_apply hp_dual hv_ne (fun l ↦ (hv_pos l).le) j]
    exact div_pos (Real.rpow_pos_of_pos (hv_pos j) _) (Real.rpow_pos_of_pos hv_norm _)
  · simpa only [gthPowerStep_def, dualExp_conj hp] using lpNormReal_lpDualityMap hp_dual hv_ne

/-- Fréchet derivative of the mixed quotient `y ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y`
at an entrywise positive vector `x`. -/
theorem hasFDerivAt_mixedNormRatio [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
      ((lpNormReal p x)⁻¹ • (∑ j : n, (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) -
       (lpNormReal q (A *ᵥ x) / lpNormReal p x ^ 2) •
        (∑ j : n, (lpDualityMap p x j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
  have hAx_ne : A *ᵥ x ≠ 0 := mulVec_ne_zero_of_pos hA hATA hx
  have hxp_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx_ne
  let Aclm : (n → ℝ) →L[ℝ] (m → ℝ) := A.mulVecLin.toContinuousLinearMap
  let dnum : (n → ℝ) →L[ℝ] ℝ :=
    ∑ j : n, (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hnum : HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y)) dnum x := by
    have hcomp := (hasFDerivAt_lpNormReal hq hAx_ne).comp x Aclm.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [dnum, FunLike.coe_sum, ContinuousLinearMap.comp_apply, smul_apply,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Aclm]
    change (∑ i : m, lpDualityMap q (A *ᵥ x) i * ∑ j : n, A i j * h j) =
      ∑ j : n, (∑ i : m, Aᵀ j i * lpDualityMap q (A *ᵥ x) i) * h j
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply]; ring
  have hden := hasFDerivAt_lpNormReal hp hx_ne
  have hinv := (hasDerivAt_inv hxp_pos.ne').comp_hasFDerivAt x hden
  have hmul :
      HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y) _ x :=
    (hnum.fun_mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
  refine hmul.congr_fderiv ?_
  ext h
  simp only [dnum, Function.comp_apply, sub_apply, add_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

/-- Critical-point characterization: at an entrywise positive vector `x`, the mixed quotient
`f_A(y) = lpNormReal q (A *ᵥ y) / lpNormReal p y` has zero Fréchet derivative if and only if
`gthPowerStep A p q x = (lpNormReal p x)⁻¹ • x`. -/
theorem hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
        (0 : (n → ℝ) →L[ℝ] ℝ) x ↔
      gthPowerStep A p q x = (lpNormReal p x)⁻¹ • x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
  have hAx_ne : A *ᵥ x ≠ 0 := mulVec_ne_zero_of_pos hA hATA hx
  have hxp_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx_ne
  have hAxq_pos : 0 < lpNormReal q (A *ᵥ x) := lpNormReal_pos hq0 hAx_ne
  have hdiv := hasFDerivAt_mixedNormRatio hA hATA hp hq hx
  constructor
  · intro hf0
    have heq := hf0.unique hdiv
    have hgrad : ∀ j : n,
        lpNormReal p x * (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j =
          lpNormReal q (A *ᵥ x) * lpDualityMap p x j := fun j ↦ by
      classical
      let e : n → ℝ := fun k ↦ if k = j then 1 else 0
      have happ := congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L e) heq
      simp only [zero_apply, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
      have hsq : lpNormReal p x ^ 2 ≠ 0 := pow_ne_zero 2 hxp_pos.ne'
      have hlin := congrArg (· * lpNormReal p x ^ 2) happ
      simp only [zero_mul, sub_mul, mul_assoc] at hlin
      have h1 : (lpNormReal p x)⁻¹ * ((Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j * lpNormReal p x ^ 2) =
          lpNormReal p x * (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)) j := by
        field_simp [hxp_pos.ne']
      have h2 : lpNormReal q (A *ᵥ x) / lpNormReal p x ^ 2 *
          (lpDualityMap p x j * lpNormReal p x ^ 2) =
          lpNormReal q (A *ᵥ x) * lpDualityMap p x j := by
        field_simp [hsq]
      linarith
    have hv_eq : Aᵀ *ᵥ lpDualityMap q (A *ᵥ x) =
        (lpNormReal q (A *ᵥ x) / lpNormReal p x) • lpDualityMap p x := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hxp_pos.ne', mul_comm,
        hgrad j, mul_comm]
    rw [gthPowerStep_def, hv_eq, lpDualityMap_smul (dualExp_gt_one hp)
      (div_pos hAxq_pos hxp_pos), lpDualityMap_dual_lpDualityMap hp hx_ne]
  · intro hfix
    let v := Aᵀ *ᵥ lpDualityMap q (A *ᵥ x)
    have hv_pos := transpose_mulVec_duality_pos hA hATA hq hx
    have hv_ne : v ≠ 0 := fun h0 ↦ (hv_pos j₀).ne' (congrFun h0 j₀)
    have hp_dual : 1 < p / (p - 1) := dualExp_gt_one hp
    have hv_norm : 0 < lpNormReal (p / (p - 1)) v :=
      lpNormReal_pos (zero_lt_one.trans hp_dual) hv_ne
    let μ : ℝ := lpNormReal (p / (p - 1)) v
    have hv_smul : ∀ j : n, v j = μ * lpDualityMap p x j := fun j ↦ by
      have hj := congrFun hfix j
      rw [gthPowerStep_def, lpDualityMap_pos_apply hp_dual hv_ne (fun l ↦ (hv_pos l).le) j,
        Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, dualExp_sub_one hp] at hj
      have hj_rpow := congrArg (fun t : ℝ ↦ t ^ (p - 1)) hj
      rw [Real.div_rpow (Real.rpow_nonneg (hv_pos j).le _)
          (Real.rpow_nonneg (lpNormReal_nonneg _ _) _),
        ← Real.rpow_mul (hv_pos j).le, ← Real.rpow_mul (lpNormReal_nonneg _ _),
        one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one, Real.rpow_one,
        Real.div_rpow (hx j).le hxp_pos.le, div_eq_iff hv_norm.ne'] at hj_rpow
      rw [lpDualityMap_pos_apply hp hx_ne (fun l ↦ (hx l).le) j]
      calc v j = x j ^ (p - 1) / lpNormReal p x ^ (p - 1) * lpNormReal (p / (p - 1)) v := hj_rpow
        _ = μ * (x j ^ (p - 1) / lpNormReal p x ^ (p - 1)) := by ring
    have hdot_v : x ⬝ᵥ v = lpNormReal q (A *ᵥ x) := by
      calc x ⬝ᵥ (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x))
          = (A *ᵥ x) ⬝ᵥ lpDualityMap q (A *ᵥ x) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.transpose_apply]; ring
        _ = lpNormReal q (A *ᵥ x) := dotProduct_lpDualityMap hq (A *ᵥ x)
    have hdot_rhs : x ⬝ᵥ (fun j ↦ μ * lpDualityMap p x j) = μ * lpNormReal p x := by
      calc x ⬝ᵥ (fun j ↦ μ * lpDualityMap p x j)
          = μ * (x ⬝ᵥ lpDualityMap p x) := by
              simp only [dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = μ * lpNormReal p x := by rw [dotProduct_lpDualityMap hp x]
    have hμ_eq : μ = lpNormReal q (A *ᵥ x) / lpNormReal p x := by
      have : μ * lpNormReal p x = lpNormReal q (A *ᵥ x) := by
        rw [← hdot_rhs, ← hdot_v]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hv_smul j]
      exact (eq_div_iff hxp_pos.ne').mpr this
    refine hdiv.congr_fderiv ?_
    ext h
    simp only [zero_apply, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      change (lpNormReal p x)⁻¹ * (v j * h j) -
        lpNormReal q (A *ᵥ x) / lpNormReal p x ^ 2 * (lpDualityMap p x j * h j) = 0
      rw [hv_smul j, hμ_eq]
      field_simp [hxp_pos.ne']
      ring

end PowerIterationStep

section CriticalIsGlobalMax

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma sum_rpow_superadditive {p : ℝ} (hp : 1 ≤ p) (w : n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u v : n → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    (∑ j : n, w j * u j) ^ p + (∑ j : n, w j * v j) ^ p ≤
      (∑ j : n, w j * (u j ^ p + v j ^ p) ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S_u := ∑ j : n, w j * u j
  set S_v := ∑ j : n, w j * v j
  set a : n → ℝ := fun j ↦ (u j ^ p + v j ^ p) ^ (1 / p)
  set S := ∑ j : n, w j * a j
  have hsum_nn (j : n) : 0 ≤ u j ^ p + v j ^ p :=
    add_nonneg (Real.rpow_nonneg (hu j) p) (Real.rpow_nonneg (hv j) p)
  have ha_nn (j : n) : 0 ≤ a j := Real.rpow_nonneg (hsum_nn j) _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (ha_nn j)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hu_le (j : n) : u j ≤ a j := by
      rw [← Real.rpow_rpow_inv (hu j) hp0.ne', ← one_div]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (hu j) p)
        (le_add_of_nonneg_right (Real.rpow_nonneg (hv j) p)) (one_div_pos.mpr hp0).le
    have hv_le (j : n) : v j ≤ a j := by
      rw [← Real.rpow_rpow_inv (hv j) hp0.ne', ← one_div]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (hv j) p)
        (le_add_of_nonneg_left (Real.rpow_nonneg (hu j) p)) (one_div_pos.mpr hp0).le
    have hSu_le : S_u ≤ S := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu_le j) (hw j)
    have hSv_le : S_v ≤ S := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv_le j) (hw j)
    have hSu0 : S_u = 0 :=
      le_antisymm (hSu_le.trans_eq hS0.symm) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hu j))
    have hSv0 : S_v = 0 :=
      le_antisymm (hSv_le.trans_eq hS0.symm) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hv j))
    rw [hSu0, hSv0, ← hS0, Real.zero_rpow hp0.ne', add_zero]
  · let μ : n → ℝ := fun j ↦ w j * a j / S
    let c : n → ℝ := fun j ↦ if a j = 0 then 0 else u j / a j
    let s : n → ℝ := fun j ↦ if a j = 0 then 0 else v j / a j
    have hμ_nn (j : n) : 0 ≤ μ j := div_nonneg (mul_nonneg (hw j) (ha_nn j)) hS_pos.le
    have hμ_sum : ∑ j : n, μ j = 1 := by
      simp only [μ, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    have hc_nn (j : n) : 0 ≤ c j := by
      dsimp only [c]; split_ifs with ha0
      · exact le_rfl
      · exact div_nonneg (hu j) (ha_nn j)
    have hs_nn (j : n) : 0 ≤ s j := by
      dsimp only [s]; split_ifs with ha0
      · exact le_rfl
      · exact div_nonneg (hv j) (ha_nn j)
    have ha_zero (j : n) (ha0 : a j = 0) : u j = 0 ∧ v j = 0 := by
      have hpow0 : u j ^ p + v j ^ p = 0 :=
        (Real.rpow_eq_zero (hsum_nn j) (one_div_pos.mpr hp0).ne').mp ha0
      have hu0 : u j ^ p = 0 :=
        le_antisymm (by linarith [Real.rpow_nonneg (hv j) p]) (Real.rpow_nonneg (hu j) p)
      have hv0 : v j ^ p = 0 :=
        le_antisymm (by linarith [Real.rpow_nonneg (hu j) p]) (Real.rpow_nonneg (hv j) p)
      exact ⟨(Real.rpow_eq_zero (hu j) hp0.ne').mp hu0, (Real.rpow_eq_zero (hv j) hp0.ne').mp hv0⟩
    have hcs_sum (j : n) : c j ^ p + s j ^ p ≤ 1 := by
      dsimp only [c, s]; split_ifs with ha0
      · simp [Real.zero_rpow hp0.ne']
      · have hap : a j ^ p = u j ^ p + v j ^ p := by
          dsimp [a]
          rw [← Real.rpow_mul (hsum_nn j), one_div_mul_cancel hp0.ne', Real.rpow_one]
        have hap_pos : 0 < a j ^ p :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne (ha_nn j) (Ne.symm ha0)) p
        rw [Real.div_rpow (hu j) (ha_nn j), Real.div_rpow (hv j) (ha_nn j), ← add_div, ← hap,
          div_self hap_pos.ne']
    have hSu_div : S_u / S = ∑ j : n, μ j * c j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [μ, c]; split_ifs with ha0
      · simp [(ha_zero j ha0).1, ha0]
      · field_simp [ha0, hS_pos.ne']
    have hSv_div : S_v / S = ∑ j : n, μ j * s j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [μ, s]; split_ifs with ha0
      · simp [(ha_zero j ha0).2, ha0]
      · field_simp [ha0, hS_pos.ne']
    have hconv := convexOn_rpow hp
    have hj_c := hconv.map_sum_le (fun j _ ↦ hμ_nn j) hμ_sum (fun j _ ↦ hc_nn j)
    have hj_s := hconv.map_sum_le (fun j _ ↦ hμ_nn j) hμ_sum (fun j _ ↦ hs_nn j)
    have hdiv_le : (S_u / S) ^ p + (S_v / S) ^ p ≤ 1 := by
      rw [hSu_div, hSv_div]
      calc (∑ j : n, μ j • c j) ^ p + (∑ j : n, μ j • s j) ^ p
          ≤ (∑ j : n, μ j • c j ^ p) + (∑ j : n, μ j • s j ^ p) := add_le_add hj_c hj_s
        _ = ∑ j : n, μ j * (c j ^ p + s j ^ p) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring
        _ ≤ ∑ j : n, μ j * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcs_sum j) (hμ_nn j)
        _ = 1 := by simp [hμ_sum]
    rw [Real.div_rpow (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hu j)) hS_pos.le,
      Real.div_rpow (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hv j)) hS_pos.le,
      ← add_div, div_le_one (Real.rpow_pos_of_pos hS_pos p)] at hdiv_le
    exact hdiv_le

private lemma concaveOn_rowPower {p q : ℝ} (hp : 1 ≤ p) (hq0 : 0 < q) (hqp : q ≤ p)
    (row : n → ℝ) (hrow : ∀ j, 0 ≤ row j) :
    ConcaveOn ℝ {w : n → ℝ | ∀ j, 0 ≤ w j}
      (fun w ↦ (∑ j : n, row j * w j ^ (1 / p)) ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv : Convex ℝ {w : n → ℝ | ∀ j, 0 ≤ w j} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hw₁ j)) (mul_nonneg hb (hw₂ j))
  let G : (n → ℝ) → ℝ := fun w ↦ (∑ j : n, row j * w j ^ (1 / p)) ^ p
  have hG_conc : ConcaveOn ℝ {w : n → ℝ | ∀ j, 0 ≤ w j} G := by
    refine ⟨hconv, fun w₁ hw₁ w₂ hw₂ a b ha hb _ ↦ ?_⟩
    have hsup := sum_rpow_superadditive hp row hrow (fun j ↦ (a * w₁ j) ^ (1 / p))
      (fun j ↦ (b * w₂ j) ^ (1 / p)) (fun j ↦ Real.rpow_nonneg (mul_nonneg ha (hw₁ j)) _)
      (fun j ↦ Real.rpow_nonneg (mul_nonneg hb (hw₂ j)) _)
    have hleft1 : (∑ j : n, row j * (a * w₁ j) ^ (1 / p)) ^ p = a * G w₁ := by
      have hterm (j : n) :
          row j * (a * w₁ j) ^ (1 / p) = a ^ (1 / p) * (row j * w₁ j ^ (1 / p)) := by
        rw [Real.mul_rpow ha (hw₁ j)]; ring
      simp_rw [hterm, ← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg ha _) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hrow j) (Real.rpow_nonneg (hw₁ j) _)),
        ← Real.rpow_mul ha, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rfl
    have hleft2 : (∑ j : n, row j * (b * w₂ j) ^ (1 / p)) ^ p = b * G w₂ := by
      have hterm (j : n) :
          row j * (b * w₂ j) ^ (1 / p) = b ^ (1 / p) * (row j * w₂ j ^ (1 / p)) := by
        rw [Real.mul_rpow hb (hw₂ j)]; ring
      simp_rw [hterm, ← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg hb _) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hrow j) (Real.rpow_nonneg (hw₂ j) _)),
        ← Real.rpow_mul hb, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rfl
    have hright : (∑ j : n, row j * (((a * w₁ j) ^ (1 / p)) ^ p +
        ((b * w₂ j) ^ (1 / p)) ^ p) ^ (1 / p)) ^ p = G (a • w₁ + b • w₂) := by
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (mul_nonneg ha (hw₁ j)), ← Real.rpow_mul (mul_nonneg hb (hw₂ j)),
        one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
      rfl
    simpa only [smul_eq_mul, hleft1, hleft2, hright] using hsup
  refine ⟨hconv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  have hG1 : 0 ≤ G w₁ := Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hrow j) (Real.rpow_nonneg (hw₁ j) _)) _
  have hG2 : 0 ≤ G w₂ := Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hrow j) (Real.rpow_nonneg (hw₂ j) _)) _
  have hr_conc := Real.concaveOn_rpow (div_nonneg hq0.le hp0.le) ((div_le_one hp0).mpr hqp)
  have hstep := (hr_conc.2 hG1 hG2 ha hb hab).trans
    (Real.rpow_le_rpow (add_nonneg (mul_nonneg ha hG1) (mul_nonneg hb hG2))
      (hG_conc.2 hw₁ hw₂ ha hb hab) (div_nonneg hq0.le hp0.le))
  have hconv_id (w : n → ℝ) (hw : ∀ j, 0 ≤ w j) :
      (G w) ^ (q / p) = (∑ j : n, row j * w j ^ (1 / p)) ^ q := by
    have hs : 0 ≤ ∑ j : n, row j * w j ^ (1 / p) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrow j) (Real.rpow_nonneg (hw j) _)
    rw [← Real.rpow_mul hs, mul_div_cancel₀ _ hp0.ne']
  simpa only [smul_eq_mul, hconv_id w₁ hw₁, hconv_id w₂ hw₂,
    hconv_id (a • w₁ + b • w₂) (hconv hw₁ hw₂ ha hb hab)] using hstep

private lemma concaveOn_gthSum {p q : ℝ} (hp : 1 ≤ p) (hq0 : 0 < q) (hqp : q ≤ p)
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ConcaveOn ℝ {w : n → ℝ | ∀ j, 0 ≤ w j}
      (fun w ↦ ∑ i : m, (∑ j : n, A i j * w j ^ (1 / p)) ^ q) := by
  have hconv : Convex ℝ {w : n → ℝ | ∀ j, 0 ≤ w j} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hw₁ j)) (mul_nonneg hb (hw₂ j))
  refine ⟨hconv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (concaveOn_rowPower hp hq0 hqp (A i) (hA i)).2 hw₁ hw₂ ha hb hab

/-- **Gautier–Tudisco–Hein (2019, Theorem 3.2)**: For a nonnegative matrix `A` whose Gram matrix
`Aᵀ * A` has at least one positive entry per row, and exponents `1 < q ≤ p`, every entrywise
positive critical point `x` of `f_A(y) = lpNormReal q (A *ᵥ y) / lpNormReal p y` is a global
maximizer of `f_A` over `y ≠ 0`. -/
theorem gth_nonneg_mixedNorm_critical_isMax [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hATA : ∀ j, ∃ k, 0 < (Aᵀ * A) j k)
    {p q : ℝ} (hq : 1 < q) (hpq : q ≤ p) {x : n → ℝ} (hx : ∀ j, 0 < x j)
    (hcrit : HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y)
      (0 : (n → ℝ) →L[ℝ] ℝ) x) :
    ∀ y : n → ℝ, y ≠ 0 →
      lpNormReal q (A *ᵥ y) / lpNormReal p y ≤ lpNormReal q (A *ᵥ x) / lpNormReal p x := by
  have hp : 1 < p := hq.trans_le hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
  have hxp_pos : 0 < lpNormReal p x := lpNormReal_pos hp0 hx_ne
  let x' : n → ℝ := (lpNormReal p x)⁻¹ • x
  have hx'_pos : ∀ j, 0 < x' j := fun j ↦ mul_pos (inv_pos.mpr hxp_pos) (hx j)
  have hx'_norm : lpNormReal p x' = 1 := by
    rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hxp_pos), inv_mul_cancel₀ hxp_pos.ne']
  have hstep_x := (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA hp hq hx).mp hcrit
  have hstep_x' : gthPowerStep A p q x' = x' := by
    rw [gthPowerStep_smul A hq (inv_pos.mpr hxp_pos), hstep_x]
  have hcrit' : HasFDerivAt (fun y : n → ℝ ↦ lpNormReal q (A *ᵥ y) / lpNormReal p y) 0 x' :=
    (hasFDerivAt_mixedNormRatio_zero_iff_gthPowerStep hA hATA hp hq hx'_pos).mpr
      (by rwa [hx'_norm, inv_one, one_smul])
  have hratio_eq : lpNormReal q (A *ᵥ x') / lpNormReal p x' =
      lpNormReal q (A *ᵥ x) / lpNormReal p x := by
    rw [mulVec_smul, lpNormReal_smul hq0, lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hxp_pos),
      mul_div_mul_left _ _ (inv_pos.mpr hxp_pos).ne']
  rw [← hratio_eq]
  intro y hy
  let abs_y : n → ℝ := fun j ↦ |y j|
  have habs_y_ne : abs_y ≠ 0 := fun h0 ↦ hy (funext fun j ↦ abs_eq_zero.mp (congrFun h0 j))
  have hy_norm_pos : 0 < lpNormReal p y := lpNormReal_pos hp0 hy
  have habs_le : lpNormReal q (A *ᵥ y) / lpNormReal p y ≤
      lpNormReal q (A *ᵥ abs_y) / lpNormReal p abs_y := by
    rw [lpNormReal_abs]
    refine div_le_div_of_nonneg_right ?_ (lpNormReal_nonneg p y)
    rw [lpNormReal_def, lpNormReal_def]
    refine Real.rpow_le_rpow (sum_abs_rpow_nonneg q _) (Finset.sum_le_sum fun i _ ↦ ?_)
      (one_div_pos.mpr hq0).le
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    calc |(A *ᵥ y) i| = |∑ j : n, A i j * y j| := rfl
      _ ≤ ∑ j : n, |A i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = |(A *ᵥ abs_y) i| := by
          rw [abs_of_nonneg (mulVec_pos_nonneg hA (fun j ↦ abs_nonneg (y j)) i)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hA i j)]
  refine habs_le.trans ?_
  let z : n → ℝ := (lpNormReal p y)⁻¹ • abs_y
  have hz_nn : ∀ j, 0 ≤ z j := fun j ↦ mul_nonneg (inv_pos.mpr hy_norm_pos).le (abs_nonneg (y j))
  have hz_norm : lpNormReal p z = 1 := by
    rw [lpNormReal_smul hp0, abs_of_pos (inv_pos.mpr hy_norm_pos), lpNormReal_abs,
      inv_mul_cancel₀ hy_norm_pos.ne']
  have hz_eq : lpNormReal q (A *ᵥ z) / lpNormReal p z =
      lpNormReal q (A *ᵥ abs_y) / lpNormReal p abs_y := by
    rw [mulVec_smul, lpNormReal_smul hq0, lpNormReal_smul hp0,
      abs_of_pos (inv_pos.mpr hy_norm_pos), mul_div_mul_left _ _ (inv_pos.mpr hy_norm_pos).ne']
  rw [← hz_eq, hz_norm, hx'_norm, div_one, div_one]
  let u : n → ℝ := fun j ↦ x' j ^ p
  let v : n → ℝ := fun j ↦ z j ^ p
  have hu_pos : ∀ j, 0 < u j := fun j ↦ Real.rpow_pos_of_pos (hx'_pos j) p
  have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ Real.rpow_nonneg (hz_nn j) p
  have hu_sum : ∑ j : n, u j = 1 := by
    have := lpNormReal_rpow_eq_sum hp0 x'
    rw [hx'_norm, Real.one_rpow] at this
    simpa only [u, abs_of_pos (hx'_pos _)] using this.symm
  have hv_sum : ∑ j : n, v j = 1 := by
    have := lpNormReal_rpow_eq_sum hp0 z
    rw [hz_norm, Real.one_rpow] at this
    simpa only [v, abs_of_nonneg (hz_nn _)] using this.symm
  let g : (n → ℝ) → ℝ := fun w ↦ ∑ i : m, (∑ j : n, A i j * w j ^ (1 / p)) ^ q
  have hgu : g u = lpNormReal q (A *ᵥ x') ^ q := by
    rw [lpNormReal_rpow_eq_sum hq0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (mulVec_pos_nonneg hA (fun j ↦ (hx'_pos j).le) i)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (hx'_pos j).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hgv : g v = lpNormReal q (A *ᵥ z) ^ q := by
    rw [lpNormReal_rpow_eq_sum hq0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (mulVec_pos_nonneg hA hz_nn i)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (hz_nn j), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hconc := concaveOn_gthSum hp.le hq0 hpq hA
  have hslope (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      g v - g u ≤ (g (u + t • (v - u)) - g u) / t := by
    have hmem := hconc.2 (fun j ↦ (hu_pos j).le) hv_nn (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hvec : (1 - t) • u + t • v = u + t • (v - u) := by module
    rw [hvec, smul_eq_mul, smul_eq_mul] at hmem
    exact (le_div_iff₀ ht0).mpr (by linarith)
  have hcrit_eq : ∀ j : n,
      (Aᵀ *ᵥ (fun i ↦ (A *ᵥ x') i ^ (q - 1))) j = g u * x' j ^ (p - 1) := by
    have hAx'_ne := mulVec_ne_zero_of_pos hA hATA hx'_pos
    have hAx'_nn (i : m) : 0 ≤ (A *ᵥ x') i := mulVec_pos_nonneg hA (fun l ↦ (hx'_pos l).le) i
    have hAx'_norm := lpNormReal_pos hq0 hAx'_ne
    have hx'_ne : x' ≠ 0 := fun h0 ↦ (hx'_pos j₀).ne' (congrFun h0 j₀)
    have hdiv := hasFDerivAt_mixedNormRatio hA hATA hp hq hx'_pos
    have h0 := hcrit'.unique hdiv
    intro j
    classical
    let e : n → ℝ := fun k ↦ if k = j then 1 else 0
    have happ := congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L e) h0
    simp only [zero_apply, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, e, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx'_norm, inv_one, one_pow, div_one,
      one_mul] at happ
    have hj : (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x')) j =
        lpNormReal q (A *ᵥ x') * lpDualityMap p x' j := by linarith
    rw [lpDualityMap_pos_apply hp hx'_ne (fun l ↦ (hx'_pos l).le) j, hx'_norm, Real.one_rpow,
      div_one] at hj
    have hleft : (Aᵀ *ᵥ lpDualityMap q (A *ᵥ x')) j =
        (Aᵀ *ᵥ (fun i ↦ (A *ᵥ x') i ^ (q - 1))) j / lpNormReal q (A *ᵥ x') ^ (q - 1) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Aᵀ j i * lpDualityMap q (A *ᵥ x') i =
        Aᵀ j i * (A *ᵥ x') i ^ (q - 1) / lpNormReal q (A *ᵥ x') ^ (q - 1)
      rw [lpDualityMap_pos_apply hq hAx'_ne hAx'_nn i, mul_div_assoc']
    rw [hleft, div_eq_iff (Real.rpow_pos_of_pos hAx'_norm _).ne'] at hj
    rw [hj, hgu, mul_assoc, mul_comm (x' j ^ (p - 1)), ← mul_assoc,
      ← Real.rpow_one_add' (lpNormReal_nonneg _ _) (by linarith)]
    congr 2; ring
  have hderiv_g : HasDerivAt (fun t : ℝ ↦ g (u + t • (v - u))) 0 0 := by
    have hcoord (j : n) : HasDerivAt (fun t : ℝ ↦ (u j + t * (v j - u j)) ^ (1 / p))
        ((1 / p) * u j ^ (1 / p - 1) * (v j - u j)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ u j + t * (v j - u j)) (v j - u j) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (v j - u j)).const_add (u j)
      have hr := Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl (hu_pos j).ne')
      have h0 : u j + 0 * (v j - u j) = u j := by ring
      rw [← h0] at hr
      have hd := hr.comp 0 hlin
      rw [h0] at hd
      exact hd.congr_deriv (by ring)
    have hrow (i : m) :
        HasDerivAt (fun t : ℝ ↦ (∑ j : n, A i j * (u j + t * (v j - u j)) ^ (1 / p)) ^ q)
          (q * (A *ᵥ x') i ^ (q - 1) *
            ∑ j : n, A i j * ((1 / p) * u j ^ (1 / p - 1) * (v j - u j))) 0 := by
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : n, A i j * (u j + t * (v j - u j)) ^ (1 / p))
          (∑ j : n, A i j * ((1 / p) * u j ^ (1 / p - 1) * (v j - u j))) 0 :=
        HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (A i j)
      have hval : ∑ j : n, A i j * (u j + 0 * (v j - u j)) ^ (1 / p) = (A *ᵥ x') i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zero_mul, add_zero, ← Real.rpow_mul (hx'_pos j).le, mul_one_div_cancel hp0.ne',
          Real.rpow_one]
      have hrq := Real.hasDerivAt_rpow_const (x := (A *ᵥ x') i) (p := q) (Or.inr hq.le)
      rw [← hval] at hrq
      simpa only [Function.comp_def, hval] using hrq.comp 0 hsum
    have htotal := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    have hsum_zero : ∑ i : m, q * (A *ᵥ x') i ^ (q - 1) *
          ∑ j : n, A i j * ((1 / p) * u j ^ (1 / p - 1) * (v j - u j)) = 0 := by
      calc ∑ i : m, q * (A *ᵥ x') i ^ (q - 1) *
            ∑ j : n, A i j * ((1 / p) * u j ^ (1 / p - 1) * (v j - u j))
          = (q / p) * ∑ j : n, ((Aᵀ *ᵥ (fun i ↦ (A *ᵥ x') i ^ (q - 1))) j *
              u j ^ (1 / p - 1) * (v j - u j)) := by
              have hl : ∀ i : m, q * (A *ᵥ x') i ^ (q - 1) *
                  ∑ j : n, A i j * ((1 / p) * u j ^ (1 / p - 1) * (v j - u j)) =
                  ∑ j : n, (q / p) * (Aᵀ j i * (A *ᵥ x') i ^ (q - 1) *
                    u j ^ (1 / p - 1) * (v j - u j)) := fun i ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Matrix.transpose_apply]; ring
              simp_rw [hl]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        _ = (q / p) * (g u * ∑ j : n, (v j - u j)) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcrit_eq j]
              have hpow : x' j ^ (p - 1) * u j ^ (1 / p - 1) = 1 := by
                dsimp [u]
                rw [← Real.rpow_mul (hx'_pos j).le, ← Real.rpow_add (hx'_pos j)]
                have : p - 1 + p * (1 / p - 1) = 0 := by
                  rw [mul_sub, mul_one_div_cancel hp0.ne']; ring
                rw [this, Real.rpow_zero]
              calc g u * x' j ^ (p - 1) * u j ^ (1 / p - 1) * (v j - u j)
                  = g u * (x' j ^ (p - 1) * u j ^ (1 / p - 1)) * (v j - u j) := by ring
                _ = g u * (v j - u j) := by rw [hpow, mul_one]
        _ = 0 := by rw [Finset.sum_sub_distrib, hv_sum, hu_sum, sub_self, mul_zero, mul_zero]
    rw [hsum_zero] at htotal
    refine htotal.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have htend : Tendsto (fun t : ℝ ↦ (g (u + t • (v - u)) - g u) / t) (𝓝[>] 0) (𝓝 0) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_g
    refine (hs.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht))).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (_ : 0 < t) ↦ ?_))
    simp [smul_eq_mul, div_eq_inv_mul]
  have hgv_le : g v ≤ g u := by
    have hle : g v - g u ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hslope t ht.1 ht.2.le)
    linarith
  rw [hgu, hgv] at hgv_le
  have h1 : lpNormReal q (A *ᵥ z) = (lpNormReal q (A *ᵥ z) ^ q) ^ (1 / q) := by
    rw [← Real.rpow_mul (lpNormReal_nonneg _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have h2 : lpNormReal q (A *ᵥ x') = (lpNormReal q (A *ᵥ x') ^ q) ^ (1 / q) := by
    rw [← Real.rpow_mul (lpNormReal_nonneg _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  rw [h1, h2]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (lpNormReal_nonneg _ _) _) hgv_le
    (one_div_pos.mpr hq0).le

end CriticalIsGlobalMax

end Matrix
