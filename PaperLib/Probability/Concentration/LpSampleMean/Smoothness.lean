module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Function.Sign

/-!
# Smoothness of Half-Squared Finite `Lᵖ` Norms and Norm Comparisons

This module establishes the coordinatewise gradient formula, dual-norm identity, homogeneity,
continuity, and `(p - 1)`-smoothness inequality for the half-squared `Lᵖ` norm on finite product
spaces `PiLp p (fun _ : ι ↦ ℝ)` for `2 ≤ p < ∞`, together with `Lᵖ`–`L^∞` norm comparisons and
the logarithmic embedding exponent `logEmbedExp d` used for finite-dimensional `L^∞` sample-mean
bounds.

## Main definitions

- `PaperLib.PiLp.lpSqHalfGrad`: coordinatewise gradient of `x ↦ (1 / 2) * ‖x‖ ^ 2` on
  `PiLp p (fun _ : ι ↦ ℝ)`.
- `PaperLib.PiLp.logEmbedExp`: the logarithmic embedding exponent `max 2 (log (2 * d))`
  (`2` at `d = 0`).

## Main results

- `PaperLib.Real.hasDerivAt_abs_rpow`: derivative of `s ↦ |s| ^ p` on `ℝ` for `2 ≤ p`, valid at
  all points including `0`.
- `PaperLib.Real.hasDerivAt_sign_mul_abs_rpow`: derivative of `s ↦ Real.sign s * |s| ^ (p - 1)`
  on `ℝ` for `2 ≤ p`, valid at all points including `0`.
- `PaperLib.PiLp.lpSqHalfGrad_def`, `PaperLib.PiLp.lpSqHalfGrad_zero`,
  `PaperLib.PiLp.lpSqHalfGrad_of_ne_zero`, `PaperLib.PiLp.lpSqHalfGrad_two`,
  `PaperLib.PiLp.lpSqHalfGrad_smul`, `PaperLib.PiLp.abs_lpSqHalfGrad_le_norm`,
  `PaperLib.PiLp.norm_toLp_conjExponent_lpSqHalfGrad`, `PaperLib.PiLp.lpSqHalfGrad_smul_self`,
  `PaperLib.PiLp.lpSqHalfGrad_self`, `PaperLib.PiLp.continuous_lpSqHalfGrad`,
  `PaperLib.PiLp.continuous_toLp_lpSqHalfGrad`, `PaperLib.PiLp.measurable_lpSqHalfGrad`: norm,
  homogeneity, continuity, measurability, and radial pairing API for `lpSqHalfGrad`.
- `PaperLib.PiLp.half_norm_add_sq_le`, `PaperLib.PiLp.norm_add_sq_le`: `(p - 1)`-smoothness of
  `x ↦ (1 / 2) * ‖x‖ ^ 2` and `‖x‖ ^ 2` on `PiLp p (fun _ : ι ↦ ℝ)` for `2 ≤ p < ∞`.
- `PaperLib.PiLp.norm_toLp_top_le_norm_toLp`,
  `PaperLib.PiLp.norm_toLp_le_card_rpow_mul_norm_toLp_top`,
  `PaperLib.PiLp.norm_toLp_logEmbedExp_le_exp_mul`: comparison inequalities between `L^∞` and
  `Lʳ` norms on finite products.
- `PaperLib.PiLp.logEmbedExp_def`, `PaperLib.PiLp.logEmbedExp_zero`,
  `PaperLib.PiLp.logEmbedExp_of_pos`, `PaperLib.PiLp.toReal_logEmbedExp`,
  `PaperLib.PiLp.two_le_logEmbedExp`, `PaperLib.PiLp.logEmbedExp_ne_top`,
  `PaperLib.PiLp.card_rpow_inv_logEmbedExp_le_exp`, `PaperLib.PiLp.logEmbedExp_sub_one_le`:
  dimensional estimates for the logarithmic embedding exponent.

## References

- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  DOI `10.1007/978-3-642-20212-4`.
- Iosif Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
  The Annals of Probability **22** (1994), no. 4, 1679–1706, DOI `10.1214/aop/1176988477`.
- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, DOI `10.1017/9781108231596`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PaperLib.Real

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma sign_mul_abs_self (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp only [Real.sign, mul_zero, zero_mul, lt_self_iff_false, ↓reduceIte]
  all_goals split_ifs <;> nlinarith

private lemma tendsto_abs_rpow_nhds_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ ↦ |h| ^ r) (𝓝 0) (𝓝 0) := by
  have h_cont : Continuous (fun h : ℝ ↦ |h| ^ r) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
  simpa [hr.ne'] using (h_cont.continuousAt (x := 0)).tendsto

private lemma abs_rpow_eq_abs_mul_sub_one {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    |h| ^ r = |h| * |h| ^ (r - 1) := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp [hr]
  · conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]

/-- The real function `s ↦ |s| ^ p` is differentiable everywhere on `ℝ` for `2 ≤ p`, with
derivative `p * (Real.sign t * |t| ^ (p - 1))`, including at `t = 0`. -/
theorem hasDerivAt_abs_rpow {p t : ℝ} (hp : 2 ≤ p) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * (Real.sign t * |t| ^ (p - 1))) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    rw [Real.sign_of_neg ht, abs_of_neg ht]
    convert ((hasDerivAt_neg t).rpow_const
      (Or.inl (neg_pos.mpr ht).ne')).congr_of_eventuallyEq h_ev using 1
    ring
  · have hp0 : p ≠ 0 := by linarith
    rw [Real.sign_zero, zero_mul, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(tendsto_abs_rpow_nhds_zero (by linarith : 0 < p - 1)) (Iic_mem_nhds hc)]
      with h hh
    simp only [zero_add, abs_zero, Real.zero_rpow hp0, sub_zero, smul_zero, Real.norm_eq_abs,
      abs_abs, Real.abs_rpow_of_nonneg (abs_nonneg h)]
    rw [abs_rpow_eq_abs_mul_sub_one hp0 h, mul_comm c |h|]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg h)
  · have h_ev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    simpa using ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq h_ev

/-- The real function `s ↦ Real.sign s * |s| ^ (p - 1)` is differentiable everywhere on `ℝ` for
`2 ≤ p`, with derivative `(p - 1) * |t| ^ (p - 2)`, including at `t = 0`. When `p = 2`, this
reduces to `HasDerivAt id 1 t`. -/
theorem hasDerivAt_sign_mul_abs_rpow {p t : ℝ} (hp : 2 ≤ p) :
    HasDerivAt (fun s : ℝ ↦ Real.sign s * |s| ^ (p - 1)) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h_fun : (fun s : ℝ ↦ Real.sign s * |s| ^ ((2 : ℝ) - 1)) = id := by
      ext s; simp [show (2 : ℝ) - 1 = 1 by norm_num, sign_mul_abs_self]
    rw [h_fun, show ((2 : ℝ) - 1) * |t| ^ ((2 : ℝ) - 2) = 1 by norm_num]
    exact hasDerivAt_id t
  · have hp2_pos : 0 < p - 2 := by linarith
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h_ev :
          (fun s : ℝ ↦ Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ (p - 1)) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
          dsimp only; rw [Real.sign_of_neg hs, abs_of_neg hs, neg_one_mul]
      rw [abs_of_neg ht]
      convert (((hasDerivAt_neg t).rpow_const
        (Or.inl (neg_pos.mpr ht).ne')).neg).congr_of_eventuallyEq h_ev using 1
      ring_nf
    · rw [abs_zero, Real.zero_rpow hp2_pos.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
        Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [(tendsto_abs_rpow_nhds_zero hp2_pos) (Iic_mem_nhds hc)] with h hh
      simp only [zero_add, Real.sign_zero, abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0),
        mul_zero, sub_zero, smul_zero, Real.norm_eq_abs, abs_mul]
      have h_sign_le : |Real.sign h| ≤ 1 := by
        rcases Real.sign_apply_eq h with hs | hs | hs <;> simp [hs]
      have h_eq : |h| ^ (p - 1) = |h| * |h| ^ (p - 2) := by
        simpa [sub_sub, one_add_one_eq_two] using
          abs_rpow_eq_abs_mul_sub_one (by linarith : p - 1 ≠ 0) h
      calc
        |Real.sign h| * |(|h| ^ (p - 1))|
            ≤ 1 * (|h| ^ (p - 1)) := by
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
              exact mul_le_mul_of_nonneg_right h_sign_le (Real.rpow_nonneg (abs_nonneg h) _)
        _ = |h| * |h| ^ (p - 2) := by rw [one_mul, h_eq]
        _ ≤ |h| * c := mul_le_mul_of_nonneg_left hh (abs_nonneg h)
        _ = c * |h| := mul_comm _ _
    · have h_ev :
          (fun s : ℝ ↦ Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (p - 1) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
          dsimp only; rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]
      rw [abs_of_pos ht]
      convert ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq h_ev using 1
      simp [sub_sub, one_add_one_eq_two]

end PaperLib.Real

namespace PaperLib.PiLp

section Gradient

/-- Coordinatewise gradient of `x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2` on `PiLp p (fun _ : ι ↦ ℝ)`, set to
`0` at `x = 0` and `‖x‖ ^ (2 - p.toReal) * (Real.sign (x j) * |x j| ^ (p.toReal - 1))`
elsewhere. -/
noncomputable def lpSqHalfGrad {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    (x : PiLp p (fun _ : ι ↦ ℝ)) (j : ι) : ℝ :=
  if x = 0 then 0 else ‖x‖ ^ (2 - p.toReal) * (Real.sign (x j) * |x j| ^ (p.toReal - 1))

/-- Defining formula for `PaperLib.PiLp.lpSqHalfGrad`. -/
theorem lpSqHalfGrad_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    (x : PiLp p (fun _ : ι ↦ ℝ)) (j : ι) :
    lpSqHalfGrad p x j =
      if x = 0 then 0 else ‖x‖ ^ (2 - p.toReal) * (Real.sign (x j) * |x j| ^ (p.toReal - 1)) := by
  rfl

@[simp, grind =]
theorem lpSqHalfGrad_zero {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (j : ι) :
    lpSqHalfGrad p (0 : PiLp p (fun _ : ι ↦ ℝ)) j = 0 := by
  simp [lpSqHalfGrad_def]

/-- Evaluation of `PaperLib.PiLp.lpSqHalfGrad` at a nonzero vector. -/
theorem lpSqHalfGrad_of_ne_zero {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {x : PiLp p (fun _ : ι ↦ ℝ)} (hx : x ≠ 0) (j : ι) :
    lpSqHalfGrad p x j = ‖x‖ ^ (2 - p.toReal) * (Real.sign (x j) * |x j| ^ (p.toReal - 1)) := by
  simp [lpSqHalfGrad_def, hx]

/-- At `p = 2`, `PaperLib.PiLp.lpSqHalfGrad 2 x` coincides coordinatewise with `x`. -/
@[simp, grind =]
theorem lpSqHalfGrad_two {ι : Type*} [Fintype ι] (x : PiLp 2 (fun _ : ι ↦ ℝ)) (j : ι) :
    lpSqHalfGrad 2 x j = x j := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [lpSqHalfGrad_of_ne_zero hx]
    simp only [ENNReal.toReal_ofNat, sub_self, Real.rpow_zero, one_mul,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact PaperLib.Real.sign_mul_abs_self (x j)

/-- Each coordinate of `PaperLib.PiLp.lpSqHalfGrad p x` has absolute value at most `‖x‖` when
`1 ≤ p < ∞`. -/
theorem abs_lpSqHalfGrad_le_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (x : PiLp p (fun _ : ι ↦ ℝ)) (j : ι) :
    |lpSqHalfGrad p x j| ≤ ‖x‖ := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  by_cases hx : x = 0
  · rw [hx, lpSqHalfGrad_zero, abs_zero]; exact norm_nonneg 0
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    have h_sign : |Real.sign (x j)| ≤ 1 := by
      rcases Real.sign_apply_eq (x j) with h | h | h <;> simp [h]
    have h_rpow : |x j| ^ (p.toReal - 1) ≤ ‖x‖ ^ (p.toReal - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le x j) (sub_nonneg.mpr hp1_real)
    rw [lpSqHalfGrad_of_ne_zero hx, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      ‖x‖ ^ (2 - p.toReal) * (|Real.sign (x j)| * |x j| ^ (p.toReal - 1))
          ≤ ‖x‖ ^ (2 - p.toReal) * (1 * ‖x‖ ^ (p.toReal - 1)) := by gcongr
      _ = ‖x‖ := by
          rw [one_mul, ← Real.rpow_add hx_pos, show (2 - p.toReal) + (p.toReal - 1) = 1 by ring,
            Real.rpow_one]

private lemma sum_abs_rpow_eq_norm_rpow {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp_pos : 0 < p.toReal) (y : PiLp p (fun _ : ι ↦ ℝ)) :
    ∑ j : ι, |y j| ^ p.toReal = ‖y‖ ^ p.toReal := by
  have hsum_nonneg : 0 ≤ ∑ j : ι, |y j| ^ p.toReal :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [PiLp.norm_eq_sum hp_pos y]
  simpa [Real.norm_eq_abs, one_div] using (Real.rpow_inv_rpow hsum_nonneg hp_pos.ne').symm

/-- Dual-norm identity: for `1 < p < ∞`, the conjugate `L^{p^*}` norm of
`PaperLib.PiLp.lpSqHalfGrad p x` equals `‖x‖`. -/
theorem norm_toLp_conjExponent_lpSqHalfGrad {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖WithLp.toLp p.conjExponent (lpSqHalfGrad p x)‖ = ‖x‖ := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1_real
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  have hreal_conj : p.toReal.HolderConjugate p.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal hp1_real
  have hq_pos : 0 < p.conjExponent.toReal := hreal_conj.symm.pos
  have : Fact (1 ≤ p.conjExponent) := ⟨hconj.symm.one_le⟩
  by_cases hx : x = 0
  · subst hx
    have hzero : WithLp.toLp p.conjExponent (lpSqHalfGrad p (0 : PiLp p (fun _ : ι ↦ ℝ))) = 0 := by
      ext j; simp
    rw [hzero, norm_zero, norm_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [PiLp.norm_eq_sum hq_pos]
    have h_term : ∀ j : ι,
        ‖(WithLp.toLp p.conjExponent (lpSqHalfGrad p x)) j‖ ^ p.conjExponent.toReal =
          ‖x‖ ^ ((2 - p.toReal) * p.conjExponent.toReal) * |x j| ^ p.toReal := fun j ↦ by
      change |lpSqHalfGrad p x j| ^ p.conjExponent.toReal = _
      rw [lpSqHalfGrad_of_ne_zero hx, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow (Real.rpow_nonneg hx_pos.le _)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)),
        ← Real.rpow_mul hx_pos.le]
      congr 1
      rcases eq_or_ne (x j) 0 with hj0 | hj0
      · simp [hj0, hq_pos.ne', hp_pos.ne']
      · have hsign : |Real.sign (x j)| = 1 := by
          rcases lt_or_gt_of_ne hj0 with h | h
          · simp [Real.sign_of_neg h]
          · simp [Real.sign_of_pos h]
        rw [hsign, one_mul, ← Real.rpow_mul (abs_nonneg _), hreal_conj.sub_one_mul_conj]
    have hexp_sum : (2 - p.toReal) * p.conjExponent.toReal + p.toReal = p.conjExponent.toReal := by
      have hm := hreal_conj.sub_one_mul_conj
      linarith
    calc
      (∑ j : ι, ‖(WithLp.toLp p.conjExponent (lpSqHalfGrad p x)) j‖ ^ p.conjExponent.toReal) ^
          (1 / p.conjExponent.toReal)
          = (‖x‖ ^ ((2 - p.toReal) * p.conjExponent.toReal) * ∑ j : ι, |x j| ^ p.toReal) ^
              (1 / p.conjExponent.toReal) := by
            rw [Finset.sum_congr rfl fun j _ ↦ h_term j, ← Finset.mul_sum]
      _ = (‖x‖ ^ p.conjExponent.toReal) ^ (1 / p.conjExponent.toReal) := by
            rw [sum_abs_rpow_eq_norm_rpow hp_pos x, ← Real.rpow_add hx_pos, hexp_sum]
      _ = ‖x‖ := by
            rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Homogeneity of `PaperLib.PiLp.lpSqHalfGrad`:
`lpSqHalfGrad p (c • y) j = c * lpSqHalfGrad p y j` for all `1 ≤ p`, `c : ℝ`,
`y : PiLp p (fun _ : ι ↦ ℝ)`, and `j : ι`. -/
theorem lpSqHalfGrad_smul {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (c : ℝ) (y : PiLp p (fun _ : ι ↦ ℝ)) (j : ι) :
    lpSqHalfGrad p (c • y) j = c * lpSqHalfGrad p y j := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hcy : c • y ≠ 0 := smul_ne_zero hc hy
  rw [lpSqHalfGrad_of_ne_zero hcy, lpSqHalfGrad_of_ne_zero hy, PiLp.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg y),
    PaperLib.Real.sign_mul_eq, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (y j))]
  have h_c_coeff : Real.sign c * |c| ^ (p.toReal - 1) * |c| ^ (2 - p.toReal) = c := by
    rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hc),
      show (p.toReal - 1) + (2 - p.toReal) = 1 by ring, Real.rpow_one,
      PaperLib.Real.sign_mul_abs_self]
  calc
    |c| ^ (2 - p.toReal) * ‖y‖ ^ (2 - p.toReal) *
        (Real.sign c * Real.sign (y j) * (|c| ^ (p.toReal - 1) * |y j| ^ (p.toReal - 1)))
        = (Real.sign c * |c| ^ (p.toReal - 1) * |c| ^ (2 - p.toReal)) *
            (‖y‖ ^ (2 - p.toReal) * (Real.sign (y j) * |y j| ^ (p.toReal - 1))) := by ring
    _ = c * (‖y‖ ^ (2 - p.toReal) * (Real.sign (y j) * |y j| ^ (p.toReal - 1))) := by
        rw [h_c_coeff]

private lemma continuous_sign_mul_abs_rpow {q : ℝ} (hq : 0 < q) :
    Continuous (fun s : ℝ ↦ Real.sign s * |s| ^ q) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ ↦ Real.sign s * |s| ^ q) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ q) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [Real.sign_of_neg hs, abs_of_neg hs, neg_one_mul]
    exact (((continuous_neg.rpow_const
      fun _ ↦ Or.inr hq.le).neg).continuousAt).congr_of_eventuallyEq h_ev
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have h_lim : Tendsto (fun s : ℝ ↦ |s| ^ q) (𝓝 0) (𝓝 0) := by
      simpa [hq.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le).continuousAt (x := 0) |>.tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp h_lim ε hε
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have h_sign : |Real.sign s| ≤ 1 := by
      rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
    have h_lt := hδ hs
    simp only [Real.dist_eq, sub_zero, Real.sign_zero, zero_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)] at h_lt ⊢
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg s) q) h_sign).trans_lt h_lt
  · have h_ev : (fun s : ℝ ↦ Real.sign s * |s| ^ q) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ q :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hq.le).continuousAt).congr_of_eventuallyEq h_ev

/-- Each coordinate map `x ↦ lpSqHalfGrad p x j` is continuous on `PiLp p (fun _ : ι ↦ ℝ)` for
every `1 < p < ∞`. -/
@[continuity, fun_prop]
theorem continuous_lpSqHalfGrad {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (j : ι) :
    Continuous (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ lpSqHalfGrad p x j) := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [lpSqHalfGrad_zero, Real.dist_eq, sub_zero]
    rw [dist_zero_right] at hy
    exact (abs_lpSqHalfGrad_le_norm hp1.le hp_top y j).trans_lt hy
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h_ev : (fun y : PiLp p (fun _ : ι ↦ ℝ) ↦ lpSqHalfGrad p y j) =ᶠ[𝓝 x]
        fun y ↦ ‖y‖ ^ (2 - p.toReal) * (Real.sign (y j) * |y j| ^ (p.toReal - 1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact lpSqHalfGrad_of_ne_zero hy j
    have h_cont_at : ContinuousAt
        (fun y : PiLp p (fun _ : ι ↦ ℝ) ↦
          ‖y‖ ^ (2 - p.toReal) * (Real.sign (y j) * |y j| ^ (p.toReal - 1))) x :=
      ((continuous_norm.continuousAt.rpow_const (Or.inl hx_pos.ne')).mul
        (((continuous_sign_mul_abs_rpow (sub_pos.mpr hp1_real)).comp
          (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j)).continuousAt))
    exact h_cont_at.congr_of_eventuallyEq h_ev

/-- The vector-valued gradient map `x ↦ WithLp.toLp q (lpSqHalfGrad p x)` is continuous from
`PiLp p (fun _ : ι ↦ ℝ)` to `PiLp q (fun _ : ι ↦ ℝ)` for every `1 < p < ∞`. -/
@[continuity, fun_prop]
theorem continuous_toLp_lpSqHalfGrad {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (q : ℝ≥0∞) :
    Continuous (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp q (lpSqHalfGrad p x)) :=
  (PiLp.continuous_toLp q (fun _ : ι ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_lpSqHalfGrad hp1 hp_top j)

/-- Each coordinate map `x ↦ lpSqHalfGrad p x j` is Borel measurable on `PiLp p (fun _ : ι ↦ ℝ)`
for every exponent `p : ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_lpSqHalfGrad {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (j : ι) :
    Measurable (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ lpSqHalfGrad p x j) := by
  have h_coord : ∀ i : ι, Measurable (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ x i) := fun i ↦
    (PiLp.continuous_apply p (fun _ : ι ↦ ℝ) i).measurable
  have h_zero_set : MeasurableSet {x : PiLp p (fun _ : ι ↦ ℝ) | x = 0} := by
    rw [show {x : PiLp p (fun _ : ι ↦ ℝ) | x = 0} =
        ⋂ i : ι, (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ x i) ⁻¹' {0} by ext x; simp [PiLp.ext_iff]]
    exact MeasurableSet.iInter fun i ↦ (h_coord i) (measurableSet_singleton 0)
  have h_norm : Measurable (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖x‖) := by
    rcases p.trichotomy with rfl | rfl | hp
    · have h_card : ∀ x : PiLp 0 (fun _ : ι ↦ ℝ),
          ‖x‖ = ∑ i : ι, if x i = 0 then (0 : ℝ) else 1 := fun x ↦ by
        rw [PiLp.norm_eq_card, show {i : ι | ‖x i‖ ≠ 0}.toFinite.toFinset =
          Finset.univ.filter (fun i ↦ x i ≠ 0) by ext i; simp, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x i = 0 <;> simp [hi]
      simp_rw [h_card]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite ((h_coord i) (measurableSet_singleton 0)) measurable_const measurable_const
    · have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
      exact continuous_norm.measurable
    · rw [show (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖x‖) =
          fun x ↦ (∑ i : ι, |x i| ^ p.toReal) ^ (1 / p.toReal) from
        funext fun x ↦ PiLp.norm_eq_sum hp x]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_abs.measurable.comp (h_coord i)).pow_const _).pow_const _
  have h_body : Measurable (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      ‖x‖ ^ (2 - p.toReal) * (Real.sign (x j) * |x j| ^ (p.toReal - 1))) :=
    (h_norm.pow_const _).mul ((TauCeti.measurable_real_sign.comp (h_coord j)).mul
      ((continuous_abs.measurable.comp (h_coord j)).pow_const _))
  simp_rw [lpSqHalfGrad_def]
  exact Measurable.ite h_zero_set measurable_const h_body

/-- Self-pairing identity: for `1 ≤ p < ∞`, `⟨lpSqHalfGrad p x, x⟩ = ‖x‖ ^ 2`. -/
theorem lpSqHalfGrad_self {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ∑ j : ι, lpSqHalfGrad p x j * x j = ‖x‖ ^ 2 := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have h_term : ∀ j : ι, lpSqHalfGrad p x j * x j = ‖x‖ ^ (2 - p.toReal) * |x j| ^ p.toReal :=
    fun j ↦ by
      rw [lpSqHalfGrad_of_ne_zero hx]
      rcases eq_or_ne (x j) 0 with hj0 | hj0
      · simp [hj0, hp_pos.ne']
      · rw [mul_assoc, mul_right_comm (Real.sign (x j)), PaperLib.Real.sign_mul_self,
          mul_comm |x j|]
        congr 1
        conv_rhs =>
          rw [show p.toReal = (p.toReal - 1) + 1 by ring, Real.rpow_add (abs_pos.mpr hj0),
            Real.rpow_one]
  calc
    ∑ j : ι, lpSqHalfGrad p x j * x j
        = ‖x‖ ^ (2 - p.toReal) * ∑ j : ι, |x j| ^ p.toReal := by
          rw [Finset.sum_congr rfl fun j _ ↦ h_term j, ← Finset.mul_sum]
    _ = ‖x‖ ^ 2 := by
          rw [sum_abs_rpow_eq_norm_rpow hp_pos x, ← Real.rpow_add hx_pos,
            show (2 - p.toReal) + p.toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Along any ray `c • y`, pairing `lpSqHalfGrad p (c • y)` with `y` equals `c * ‖y‖ ^ 2` for
`1 ≤ p < ∞`. -/
theorem lpSqHalfGrad_smul_self {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (c : ℝ) (y : PiLp p (fun _ : ι ↦ ℝ)) :
    ∑ j : ι, lpSqHalfGrad p (c • y) j * y j = c * ‖y‖ ^ 2 := by
  simp_rw [lpSqHalfGrad_smul hp1, mul_assoc, ← Finset.mul_sum, lpSqHalfGrad_self hp1 hp_top]

end Gradient

section Smoothness

private lemma hasDerivAt_coord_add_smul (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
  simpa using ((hasDerivAt_id t).mul_const b).const_add a

private lemma half_norm_add_sq_le_second_deriv_bound {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) {x y : PiLp p (fun _ : ι ↦ ℝ)} (hne : ∀ t : ℝ, x + t • y ≠ 0)
    (t : ℝ) :
    -(p.toReal - 2) * (∑ j : ι, |x j + t * y j| ^ p.toReal) ^ (2 / p.toReal - 2) *
        (∑ j : ι, Real.sign (x j + t * y j) * |x j + t * y j| ^ (p.toReal - 1) * y j) ^ 2 +
      (∑ j : ι, |x j + t * y j| ^ p.toReal) ^ (2 / p.toReal - 1) *
        ((p.toReal - 1) * ∑ j : ι, |x j + t * y j| ^ (p.toReal - 2) * y j ^ 2) ≤
      (p.toReal - 1) * ‖y‖ ^ 2 := by
  let q : ℝ := p.toReal
  let S : ℝ → ℝ := fun s ↦ ∑ j : ι, |x j + s * y j| ^ q
  let G : ℝ → ℝ := fun s ↦ ∑ j : ι, Real.sign (x j + s * y j) * |x j + s * y j| ^ (q - 1) * y j
  let G' : ℝ → ℝ := fun s ↦ (q - 1) * ∑ j : ι, |x j + s * y j| ^ (q - 2) * y j ^ 2
  change -(q - 2) * (S t) ^ (2 / q - 2) * G t ^ 2 + (S t) ^ (2 / q - 1) * G' t ≤ (q - 1) * ‖y‖ ^ 2
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  have hq2 : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp2
  have hq_pos : 0 < q := by linarith
  have hS_pos : 0 < S t := by
    have hSt : S t = ‖x + t • y‖ ^ q := by
      simpa [S, q] using sum_abs_rpow_eq_norm_rpow hq_pos (x + t • y)
    rw [hSt]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t)) _
  have h_first_nonpos : -(q - 2) * (S t) ^ (2 / q - 2) * G t ^ 2 ≤ 0 := by
    have h1 : 0 ≤ (q - 2) * (S t) ^ (2 / q - 2) * G t ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq2) (Real.rpow_nonneg hS_pos.le _)) (sq_nonneg _)
    linarith
  have hnorm_q : ‖y‖ ^ q = ∑ j : ι, |y j| ^ q := (sum_abs_rpow_eq_norm_rpow hq_pos y).symm
  have h_second_le : (S t) ^ (2 / q - 1) * G' t ≤ (q - 1) * ‖y‖ ^ 2 := by
    rcases eq_or_lt_of_le hq2 with hq_eq | hq_lt
    · have hy_sq : ∑ j : ι, y j ^ 2 = ‖y‖ ^ 2 := by simpa [← hq_eq] using hnorm_q.symm
      have hG'_eq : G' t = (q - 1) * ‖y‖ ^ 2 := by dsimp only [G']; rw [← hq_eq]; simp [hy_sq]
      simp [← hq_eq, hG'_eq]
    · have : 0 < q - 2 := sub_pos.mpr hq_lt
      let α : ℝ := q / (q - 2)
      let β : ℝ := q / 2
      have hαβ : α.HolderConjugate β :=
        ⟨by dsimp only [α, β]; field_simp; ring, by positivity, by positivity⟩
      have h_holder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset ι))
        (f := fun j ↦ |x j + t * y j| ^ (q - 2)) (g := fun j ↦ y j ^ 2) hαβ
        (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun j _ ↦ sq_nonneg _)
      have h_left :
          (∑ j : ι, (|x j + t * y j| ^ (q - 2)) ^ α) ^ (1 / α) = (S t) ^ (1 - 2 / q) := by
        rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [← Real.rpow_mul (abs_nonneg _), (by dsimp only [α]; field_simp : (q - 2) * α = q)]]
        congr 1; dsimp only [α]; field_simp
      have h_right : (∑ j : ι, (y j ^ 2) ^ β) ^ (1 / β) = ‖y‖ ^ 2 := by
        have h_in : ∑ j : ι, (y j ^ 2) ^ β = ‖y‖ ^ q := by
          rw [hnorm_q]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sq_abs (y j), ← Real.rpow_natCast |y j| 2, ← Real.rpow_mul (abs_nonneg _),
            (by dsimp only [β]; norm_num; ring : ((2 : ℕ) : ℝ) * β = q)]
        rw [h_in, ← Real.rpow_mul (norm_nonneg y),
          (by dsimp only [β]; field_simp; norm_num : q * (1 / β) = ((2 : ℕ) : ℝ)),
          Real.rpow_natCast]
      rw [h_left, h_right] at h_holder
      have h_pow_one : (S t) ^ (2 / q - 1) * (S t) ^ (1 - 2 / q) = 1 := by
        rw [← Real.rpow_add hS_pos, show (2 / q - 1) + (1 - 2 / q) = 0 by ring, Real.rpow_zero]
      calc
        (S t) ^ (2 / q - 1) * G' t
            = (q - 1) * (S t) ^ (2 / q - 1) * ∑ j : ι, |x j + t * y j| ^ (q - 2) * y j ^ 2 := by
              dsimp only [G']; ring
        _ ≤ (q - 1) * (S t) ^ (2 / q - 1) * ((S t) ^ (1 - 2 / q) * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h_holder
                (mul_nonneg (by linarith) (Real.rpow_nonneg hS_pos.le _))
        _ = (q - 1) * ‖y‖ ^ 2 := by
              rw [mul_assoc, ← mul_assoc ((S t) ^ (2 / q - 1)), h_pow_one, one_mul]
  linarith

private lemma half_norm_add_sq_le_of_forall_add_smul_ne_zero {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) {x y : PiLp p (fun _ : ι ↦ ℝ)}
    (hne : ∀ t : ℝ, x + t • y ≠ 0) :
    (1 / 2 : ℝ) * ‖x + y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ∑ j : ι, lpSqHalfGrad p x j * y j +
        ((p.toReal - 1) / 2) * ‖y‖ ^ 2 := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let q : ℝ := p.toReal
  have hq2 : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp2
  have hq_pos : 0 < q := by linarith
  let S : ℝ → ℝ := fun t ↦ ∑ j : ι, |x j + t * y j| ^ q
  have hS_norm : ∀ t : ℝ, S t = ‖x + t • y‖ ^ q := fun t ↦ by
    simpa [S, q] using sum_abs_rpow_eq_norm_rpow hq_pos (x + t • y)
  have hS_pos : ∀ t : ℝ, 0 < S t := fun t ↦ by
    rw [hS_norm t]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t)) _
  let G : ℝ → ℝ := fun t ↦ ∑ j : ι, Real.sign (x j + t * y j) * |x j + t * y j| ^ (q - 1) * y j
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (q * G t) t := fun t ↦ by
    have h_term : ∀ j ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s : ℝ ↦ |x j + s * y j| ^ q)
          (q * (Real.sign (x j + t * y j) * |x j + t * y j| ^ (q - 1)) * y j) t :=
      fun j _ ↦
        (PaperLib.Real.hasDerivAt_abs_rpow hq2).comp t (hasDerivAt_coord_add_smul (x j) (y j) t)
    convert HasDerivAt.fun_sum h_term using 1
    dsimp only [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let h : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (S t) ^ (2 / q)
  have h_eq_norm : ∀ t : ℝ, h t = (1 / 2 : ℝ) * ‖x + t • y‖ ^ 2 := fun t ↦ by
    dsimp only [h]
    rw [hS_norm t, ← Real.rpow_mul (norm_nonneg _),
      (by field_simp; norm_num : q * (2 / q) = ((2 : ℕ) : ℝ)), Real.rpow_natCast]
  let h' : ℝ → ℝ := fun t ↦ (S t) ^ (2 / q - 1) * G t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    convert ((hS_deriv t).rpow_const (p := 2 / q) (Or.inl (hS_pos t).ne')).const_mul (1 / 2 : ℝ)
      using 1
    dsimp only [h']; field_simp
  have hh'_zero : h' 0 = ∑ j : ι, lpSqHalfGrad p x j * y j := by
    have hx_ne : x ≠ 0 := by simpa using hne 0
    have hS0 : (S 0) ^ (2 / q - 1) = ‖x‖ ^ (2 - q) := by
      have hx0 : S 0 = ‖x‖ ^ q := by simpa using hS_norm 0
      rw [hx0, ← Real.rpow_mul (norm_nonneg x), show q * (2 / q - 1) = 2 - q by field_simp]
    dsimp only [h', G]; rw [hS0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lpSqHalfGrad_of_ne_zero hx_ne, zero_mul, add_zero]; ring
  let G' : ℝ → ℝ := fun t ↦ (q - 1) * ∑ j : ι, |x j + t * y j| ^ (q - 2) * y j ^ 2
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
    have h_term : ∀ j ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s : ℝ ↦ Real.sign (x j + s * y j) * |x j + s * y j| ^ (q - 1) * y j)
          ((q - 1) * (|x j + t * y j| ^ (q - 2) * y j ^ 2)) t := fun j _ ↦ by
      simpa [mul_assoc, sq] using ((PaperLib.Real.hasDerivAt_sign_mul_abs_rpow hq2).comp t
        (hasDerivAt_coord_add_smul (x j) (y j) t)).mul_const (y j)
    convert HasDerivAt.fun_sum h_term using 1
    dsimp only [G']; rw [Finset.mul_sum]
  let h'' : ℝ → ℝ := fun t ↦ -(q - 2) * (S t) ^ (2 / q - 2) * G t ^ 2 + (S t) ^ (2 / q - 1) * G' t
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t ↦ by
    convert ((hS_deriv t).rpow_const (Or.inl (hS_pos t).ne') (p := 2 / q - 1)).mul (hG_deriv t)
      using 1
    dsimp only [h'']
    rw [show 2 / q - 1 - 1 = 2 / q - 2 by ring,
      ← (by field_simp; ring : q * (2 / q - 1) = -(q - 2))]
    ring
  let M : ℝ := (q - 1) * ‖y‖ ^ 2
  let φ₁ : ℝ → ℝ := fun t ↦ h' t - M * t
  have hφ₁_deriv : ∀ t : ℝ, HasDerivAt φ₁ (h'' t - M) t := fun t ↦
    (hh'_deriv t).fun_sub (by simpa using (hasDerivAt_id t).const_mul M)
  have hφ₁_anti : AntitoneOn φ₁ (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ₁_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ₁_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hφ₁_deriv t).deriv]
        exact sub_nonpos.mpr (half_norm_add_sq_le_second_deriv_bound hp2 hp_top hne t)
  let φ₂ : ℝ → ℝ := fun t ↦ h t - h 0 - h' 0 * t - (M / 2) * t ^ 2
  have hφ₂_deriv : ∀ t : ℝ, HasDerivAt φ₂ (h' t - h' 0 - M * t) t := fun t ↦ by
    have h_sq : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2) (M * t) t := by
      convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (M / 2) using 1
      · ext s; simp [sq]
      · simp; ring
    convert (((hh_deriv t).fun_sub (hasDerivAt_const t (h 0))).fun_sub
      ((hasDerivAt_id t).const_mul (h' 0))).fun_sub h_sq using 1
    · ext s; dsimp only [φ₂]; simp
    · simp
  have hφ₂_anti : AntitoneOn φ₂ (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ₂_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ₂_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hφ₂_deriv t).deriv]
        have h_le := hφ₁_anti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1.le
        dsimp only [φ₁] at h_le; linarith
  have h_end := hφ₂_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [φ₂] at h_end
  rw [show h 0 = (1 / 2 : ℝ) * ‖x‖ ^ 2 by simpa using h_eq_norm 0,
    show h 1 = (1 / 2 : ℝ) * ‖x + y‖ ^ 2 by simpa using h_eq_norm 1, hh'_zero] at h_end
  dsimp only [M, q] at h_end
  linarith

/-- `(p - 1)`-smoothness of the half-squared `Lᵖ` norm on `PiLp p (fun _ : ι ↦ ℝ)` for
`2 ≤ p < ∞`: `(1 / 2) * ‖x + y‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 + ⟨lpSqHalfGrad p x, y⟩ +
((p.toReal - 1) / 2) * ‖y‖ ^ 2`. -/
theorem half_norm_add_sq_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    (1 / 2 : ℝ) * ‖x + y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ∑ j : ι, lpSqHalfGrad p x j * y j +
        ((p.toReal - 1) / 2) * ‖y‖ ^ 2 := by
  by_cases hne : ∀ t : ℝ, x + t • y ≠ 0
  · exact half_norm_add_sq_le_of_forall_add_smul_ne_zero hp2 hp_top hne
  · push Not at hne
    obtain ⟨t, ht⟩ := hne
    have hxy : x = (-t) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ht
    have hadd : x + y = (-t + 1) • y := by rw [hxy, add_smul, one_smul]
    have : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
    have hp2_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
    rw [hadd, hxy, lpSqHalfGrad_smul_self (one_le_two.trans hp2) hp_top (-t) y,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [sq_nonneg ‖y‖]

/-- `(p - 1)`-smoothness of the squared `Lᵖ` norm on `PiLp p (fun _ : ι ↦ ℝ)` for `2 ≤ p < ∞`:
`‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ⟨lpSqHalfGrad p x, y⟩ + (p.toReal - 1) * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x + y‖ ^ 2 ≤
      ‖x‖ ^ 2 + 2 * ∑ j : ι, lpSqHalfGrad p x j * y j + (p.toReal - 1) * ‖y‖ ^ 2 := by
  linarith [half_norm_add_sq_le hp2 hp_top x y]

end Smoothness

section NormComparisons

/-- On finite product spaces, the `L^∞` norm is bounded above by the `Lʳ` norm for `1 ≤ r < ∞`.
-/
theorem norm_toLp_top_le_norm_toLp {ι : Type*} [Fintype ι] {r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤) (x : ι → ℝ) :
    ‖WithLp.toLp ⊤ x‖ ≤ ‖WithLp.toLp r x‖ := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_sum hr_pos]
  refine Real.iSup_le (fun i ↦ ?_) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) _)
  have hi : ‖(WithLp.toLp r x) i‖ ^ r.toReal ≤ ∑ j : ι, ‖(WithLp.toLp r x) j‖ ^ r.toReal :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  have hi_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hi
    (one_div_nonneg.mpr hr_pos.le)
  rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hr_pos.ne'] at hi_rpow
  simpa [PiLp.toLp_apply, one_div] using hi_rpow

/-- On finite product spaces, the `Lʳ` norm is at most `(card ι) ^ (1 / r.toReal)` times the
`L^∞` norm for `0 < r.toReal` and `r ≠ ⊤`. -/
theorem norm_toLp_le_card_rpow_mul_norm_toLp_top {ι : Type*} [Fintype ι] {r : ℝ≥0∞}
    (hr_pos : 0 < r.toReal) (hr_top : r ≠ ⊤) (x : ι → ℝ) :
    ‖WithLp.toLp r x‖ ≤ (Fintype.card ι : ℝ) ^ (1 / r.toReal) * ‖WithLp.toLp ⊤ x‖ := by
  have hr_pos' : 0 < r.toReal :=
    ENNReal.toReal_pos (ENNReal.toReal_pos_iff.mp hr_pos).1.ne' hr_top
  rw [PiLp.norm_eq_sum hr_pos', PiLp.norm_eq_ciSup]
  have h_top_nonneg : 0 ≤ ⨆ j : ι, ‖(WithLp.toLp ⊤ x) j‖ := Real.iSup_nonneg fun j ↦ norm_nonneg _
  have h_sum_le : ∑ i : ι, ‖(WithLp.toLp r x) i‖ ^ r.toReal ≤
      (Fintype.card ι : ℝ) * (⨆ j : ι, ‖(WithLp.toLp ⊤ x) j‖) ^ r.toReal := by
    have h1 : ∑ i : ι, ‖(WithLp.toLp r x) i‖ ^ r.toReal ≤
        ∑ _i : ι, (⨆ j : ι, ‖(WithLp.toLp ⊤ x) j‖) ^ r.toReal :=
      Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
        (le_ciSup (f := fun j : ι ↦ ‖(WithLp.toLp ⊤ x) j‖)
          (Set.Finite.bddAbove (Set.finite_range _)) i) hr_pos'.le
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have h_rpow_le := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h_sum_le
    (one_div_nonneg.mpr hr_pos'.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg h_top_nonneg _), one_div,
    Real.rpow_rpow_inv h_top_nonneg hr_pos'.ne', ← one_div] at h_rpow_le
  exact h_rpow_le

/-- Logarithmic embedding exponent `max 2 (log (2 * d))` for `1 ≤ d` (`2` at `d = 0`), used
to embed `ℓ^∞_d` into `ℓ^r_d` with constant-factor distortion. -/
noncomputable def logEmbedExp (d : ℕ) : ℝ≥0∞ :=
  if d = 0 then 2 else ENNReal.ofReal (max 2 (Real.log (2 * d)))

/-- Defining formula for `PaperLib.PiLp.logEmbedExp`. -/
theorem logEmbedExp_def (d : ℕ) :
    logEmbedExp d = if d = 0 then 2 else ENNReal.ofReal (max 2 (Real.log (2 * d))) := by rfl

@[simp, grind =]
theorem logEmbedExp_zero : logEmbedExp 0 = 2 := by
  simp [logEmbedExp_def]

/-- Formula for `PaperLib.PiLp.logEmbedExp d` when `1 ≤ d`. -/
theorem logEmbedExp_of_pos {d : ℕ} (hd : 1 ≤ d) :
    logEmbedExp d = ENNReal.ofReal (max 2 (Real.log (2 * d))) := by
  simp [logEmbedExp_def, Nat.ne_of_gt hd]

/-- Real value of `PaperLib.PiLp.logEmbedExp d` for `1 ≤ d`. -/
theorem toReal_logEmbedExp {d : ℕ} (hd : 1 ≤ d) :
    (logEmbedExp d).toReal = max 2 (Real.log (2 * d)) := by
  rw [logEmbedExp_of_pos hd]
  exact ENNReal.toReal_ofReal (le_trans (by norm_num) (le_max_left 2 _))

/-- The logarithmic embedding exponent is at least `2`. -/
theorem two_le_logEmbedExp (d : ℕ) : 2 ≤ logEmbedExp d := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [logEmbedExp_of_pos (Nat.pos_of_ne_zero hd),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (le_max_left 2 _)

/-- The logarithmic embedding exponent is finite. -/
theorem logEmbedExp_ne_top (d : ℕ) : logEmbedExp d ≠ ⊤ := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [logEmbedExp_of_pos (Nat.pos_of_ne_zero hd)]
    exact ENNReal.ofReal_ne_top

/-- For `1 ≤ d`, the distortion factor `d ^ (1 / (logEmbedExp d).toReal)` is at most `exp 1`. -/
theorem card_rpow_inv_logEmbedExp_le_exp {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (1 / (logEmbedExp d).toReal) ≤ Real.exp 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  rw [Real.rpow_def_of_pos hd_pos, toReal_logEmbedExp hd, mul_one_div]
  refine Real.exp_le_exp.mpr ((div_le_one (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))).mpr ?_)
  exact (Real.log_le_log hd_pos (by linarith)).trans (le_max_right 2 _)

/-- For `1 ≤ d` and `r = logEmbedExp d`, the `Lʳ` norm on `ℝᵈ` is at most `Real.exp 1` times the
`L^∞` norm. -/
theorem norm_toLp_logEmbedExp_le_exp_mul {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    ‖WithLp.toLp (logEmbedExp d) x‖ ≤ Real.exp 1 * ‖WithLp.toLp ⊤ x‖ := by
  have hr1 : 1 ≤ logEmbedExp d := one_le_two.trans (two_le_logEmbedExp d)
  have hr_pos : 0 < (logEmbedExp d).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' (logEmbedExp_ne_top d)
  have hcard := norm_toLp_le_card_rpow_mul_norm_toLp_top hr_pos (logEmbedExp_ne_top d) x
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (mul_le_mul_of_nonneg_right (card_rpow_inv_logEmbedExp_le_exp hd)
    (norm_nonneg _))

/-- For `1 ≤ d`, `(logEmbedExp d).toReal - 1 ≤ 2 * Real.log (2 * d)`. -/
theorem logEmbedExp_sub_one_le {d : ℕ} (hd : 1 ≤ d) :
    (logEmbedExp d).toReal - 1 ≤ 2 * Real.log (2 * d) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_half : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h_half_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _)
      (by simpa using (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mp hexp_half)
  have h_one_le_two_log : 1 ≤ 2 * Real.log (2 * d) := by
    linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * d)]
  rw [toReal_logEmbedExp hd]
  rcases le_total (Real.log (2 * d)) 2 with h_le | h_ge
  · rw [max_eq_left h_le]; linarith
  · rw [max_eq_right h_ge]; linarith

end NormComparisons

end PaperLib.PiLp
