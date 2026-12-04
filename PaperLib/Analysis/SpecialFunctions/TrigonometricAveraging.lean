module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Trigonometric Rational Averaging and Cosine Quotient Integrals

Uniform bilinear lower bounds, exact single-period integrals, high-frequency oscillatory averaging
limits, squared-sine cosine quotient integrals, and non-vacuity / sharpness witnesses for
trigonometric rational integrands $|a(q)\sin(Nq) + b(q)\cos(Nq)|^{-2}$.

## Main declarations

* `Complex.norm_sq_mul_sin_add_mul_cos_ge`: uniform bilinear lower bound
  $|\mathrm{Im}(a\overline{b})|^2 \le (|a|^2 + |b|^2)|a\sin\theta + b\cos\theta|^2$.
* `Complex.integral_inv_norm_sq_mul_sin_add_mul_cos_period`: exact single-period integral
  $\int_c^{c+\pi} |a\sin t + b\cos t|^{-2}\,\mathrm{d}t = \pi / |\mathrm{Im}(a\overline{b})|$
  whenever $\mathrm{Im}(a\overline{b}) \neq 0$.
* `Complex.tendsto_integral_div_norm_sq_sin_cos`: high-frequency averaging limit for
  $\int_u^v h(q)\,|a(q)\sin(Nq) + b(q)\cos(Nq)|^{-2}\,\mathrm{d}q$ on continuous nondegenerate
  data over $[u, v]$.
* `Real.integral_sin_sq_div_sub_cos`, `Real.integral_sin_sq_div_one_sub_cos`: closed-form
  evaluations of $\int_0^\pi \sin^2 q / (a - \cos q)\,\mathrm{d}q$ for $a > 1$ and at $a = 1$.
* `Complex.tendsto_integral_inv_norm_sq_one_add_I_sin_add_cos`,
  `Complex.degenerate_one_one_pole_mem_Ioo`, `Complex.tendsto_inv_norm_sq_sin_add_cos_atTop`:
  non-vacuity witness at $(a, b, h) = (1 + i, 1, 1)$ on $[0, \pi]$ and degeneracy sharpness witness
  at $a = b = 1$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Uniform bilinear lower bound and single-period integral -/

/-- Uniform bilinear lower bound for real-angle complex linear combinations: for all `a b : ℂ` and
`θ : ℝ`,
`|(a * starRingEnd ℂ b).im| ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2`. -/
theorem norm_sq_mul_sin_add_mul_cos_ge (a b : ℂ) (θ : ℝ) :
    |(a * starRingEnd ℂ b).im| ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 := by
  set z : ℂ := a * Real.sin θ + b * Real.cos θ
  set w : ℂ := a * Real.cos θ - b * Real.sin θ
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp only [z, w, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * Real.sin_sq_add_cos_sq θ
  have hw_le : ‖w‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    linarith [sq_nonneg ‖z‖]
  have him : (z * starRingEnd ℂ w).im = -(a * starRingEnd ℂ b).im := by
    simp only [z, w, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linear_combination -(a.im * b.re - a.re * b.im) * Real.sin_sq_add_cos_sq θ
  have him_norm : (z * starRingEnd ℂ w).im ^ 2 ≤ ‖z * starRingEnd ℂ w‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have him_le : |(a * starRingEnd ℂ b).im| ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [sq_abs, ← neg_sq (a * starRingEnd ℂ b).im, ← him]
    calc
      (z * starRingEnd ℂ w).im ^ 2 ≤ ‖z * starRingEnd ℂ w‖ ^ 2 := him_norm
      _ = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
  calc
    |(a * starRingEnd ℂ b).im| ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := him_le
    _ ≤ ‖z‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
    _ = (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖z‖ ^ 2 := mul_comm _ _

private lemma norm_sq_mul_sin_add_mul_cos_pos {a b : ℂ} (hab : (a * starRingEnd ℂ b).im ≠ 0)
    (θ : ℝ) : 0 < ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have hzero : ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  have hge := norm_sq_mul_sin_add_mul_cos_ge a b θ
  rw [hzero, mul_zero] at hge
  have hsq : |(a * starRingEnd ℂ b).im| ^ 2 ≤ 0 := hge
  exact hab (abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private lemma norm_sq_mul_sin_add_mul_cos_eq (a b : ℂ) (t : ℝ) :
    ‖a * Real.sin t + b * Real.cos t‖ ^ 2 =
      ‖a‖ ^ 2 * Real.sin t ^ 2 + 2 * (a * starRingEnd ℂ b).re * Real.sin t * Real.cos t +
        ‖b‖ ^ 2 * Real.cos t ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

private lemma norm_sq_mul_norm_sq_sub_re_sq (a b : ℂ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 - (a * starRingEnd ℂ b).re ^ 2 = |(a * starRingEnd ℂ b).im| ^ 2 := by
  have hnorm : ‖a‖ ^ 2 * ‖b‖ ^ 2 = ‖a * starRingEnd ℂ b‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, mul_pow]
  have hdecomp : ‖a * starRingEnd ℂ b‖ ^ 2 =
      (a * starRingEnd ℂ b).re ^ 2 + (a * starRingEnd ℂ b).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm, hdecomp, sq_abs]; ring

private lemma periodic_inv_norm_sq_mul_sin_add_mul_cos (a b : ℂ) :
    Function.Periodic (fun t : ℝ ↦ (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹) Real.pi := by
  intro t
  simp only [Real.sin_add_pi, Real.cos_add_pi, Complex.ofReal_neg, mul_neg, ← neg_add, norm_neg]

private lemma hasDerivAt_inv_norm_sq_antideriv {a b : ℂ} (hab : (a * starRingEnd ℂ b).im ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt
      (fun x : ℝ ↦ |(a * starRingEnd ℂ b).im|⁻¹ *
        Real.arctan ((‖a‖ ^ 2 * Real.tan x + (a * starRingEnd ℂ b).re) /
          |(a * starRingEnd ℂ b).im|))
      (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹ t := by
  set A : ℝ := ‖a‖ ^ 2
  set B : ℝ := (a * starRingEnd ℂ b).re
  set C : ℝ := ‖b‖ ^ 2
  set D : ℝ := |(a * starRingEnd ℂ b).im|
  have hDpos : 0 < D := abs_pos.mpr hab
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hab
  have hApos : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  have hcos : Real.cos t ≠ 0 := hcos_pos.ne'
  have htan : HasDerivAt (fun x : ℝ ↦ (A * Real.tan x + B) / D)
      ((A * (1 / Real.cos t ^ 2)) / D) t := by
    simpa [zero_mul, add_zero] using
      (((Real.hasDerivAt_tan hcos).const_mul A).add_const B).div_const D
  refine (htan.arctan.const_mul D⁻¹).congr_deriv ?_
  have hdisc : D ^ 2 = A * C - B ^ 2 := (norm_sq_mul_norm_sq_sub_re_sq a b).symm
  have hexp := norm_sq_mul_sin_add_mul_cos_eq a b t
  have hdenom_eq : D ^ 2 * Real.cos t ^ 2 + (A * Real.sin t + B * Real.cos t) ^ 2 =
      A * ‖a * Real.sin t + b * Real.cos t‖ ^ 2 := by
    rw [hexp]
    dsimp only [A, B, C, D] at hdisc ⊢
    linear_combination (Real.cos t ^ 2) * hdisc
  have htan_eq :
      D⁻¹ * (1 / (1 + ((A * Real.tan t + B) / D) ^ 2) * (A * (1 / Real.cos t ^ 2) / D)) =
        A / (D ^ 2 * Real.cos t ^ 2 + (A * Real.sin t + B * Real.cos t) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + ((A * (Real.sin t / Real.cos t) + B) / D) ^ 2 ≠ 0 := by positivity
    have h2 : D ^ 2 * Real.cos t ^ 2 + (A * Real.sin t + B * Real.cos t) ^ 2 ≠ 0 := by
      have hpos1 : 0 < D ^ 2 * Real.cos t ^ 2 :=
        mul_pos (sq_pos_of_pos hDpos) (sq_pos_of_pos hcos_pos)
      positivity
    field_simp [hDpos.ne', hcos, h1, h2]
  rw [htan_eq, hdenom_eq, div_eq_inv_mul, mul_inv, mul_comm A⁻¹, mul_assoc,
    inv_mul_cancel₀ hApos.ne', mul_one]

/-- Exact single-period evaluation of `(‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹`: for any
`a b : ℂ` with `(a * starRingEnd ℂ b).im ≠ 0` and any `c : ℝ`,
`∫ t in c..(c + Real.pi), (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹ =`
`Real.pi / |(a * starRingEnd ℂ b).im|`. -/
theorem integral_inv_norm_sq_mul_sin_add_mul_cos_period {a b : ℂ}
    (hab : (a * starRingEnd ℂ b).im ≠ 0) (c : ℝ) :
    ∫ t in c..(c + Real.pi), (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹ =
      Real.pi / |(a * starRingEnd ℂ b).im| := by
  rw [(periodic_inv_norm_sq_mul_sin_add_mul_cos a b).intervalIntegral_add_eq c (-(Real.pi / 2)),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
  set A : ℝ := ‖a‖ ^ 2
  set B : ℝ := (a * starRingEnd ℂ b).re
  set D : ℝ := |(a * starRingEnd ℂ b).im|
  have hDpos : 0 < D := abs_pos.mpr hab
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hab
  have hApos : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  let F : ℝ → ℝ := fun x ↦ D⁻¹ * Real.arctan ((A * Real.tan x + B) / D)
  have hcont : Continuous (fun t : ℝ ↦ (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹) := by
    refine Continuous.inv₀ ?_ fun t ↦ (norm_sq_mul_sin_add_mul_cos_pos hab t).ne'
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).norm.pow 2
  have hF_right : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (D⁻¹ * (Real.pi / 2))) := by
    have hinner : Tendsto (fun x : ℝ ↦ (A * Real.tan x + B) / D) (𝓝[<] (Real.pi / 2)) atTop :=
      (tendsto_atTop_add_const_right _ B
        (Real.tendsto_tan_pi_div_two.const_mul_atTop hApos)).atTop_mul_const
        (inv_pos.mpr hDpos)
    exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hinner).const_mul D⁻¹
  have hF_left : Tendsto F (𝓝[>] (-(Real.pi / 2))) (𝓝 (D⁻¹ * (-(Real.pi / 2)))) := by
    have hinner :
        Tendsto (fun x : ℝ ↦ (A * Real.tan x + B) / D) (𝓝[>] (-(Real.pi / 2))) atBot := by
      have h1 : Tendsto (fun x : ℝ ↦ A * Real.tan x + B) (𝓝[>] (-(Real.pi / 2))) atBot := by
        simpa [add_comm] using
          tendsto_atBot_add_const_left _ B (Real.tendsto_tan_neg_pi_div_two.const_mul_atBot hApos)
      simpa only [div_eq_mul_inv] using h1.atBot_mul_const (inv_pos.mpr hDpos)
    exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hinner).const_mul D⁻¹
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)
    (fun t ht ↦ hasDerivAt_inv_norm_sq_antideriv hab ht)
    (hcont.intervalIntegrable _ _) hF_left hF_right
  rw [hint]
  ring

/-! ### High-frequency trigonometric rational averaging -/

private lemma tendsto_integral_const_div_norm_sq_sin_cos {a b : ℂ}
    (hab : (a * starRingEnd ℂ b).im ≠ 0) (h : ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    Tendsto
      (fun N : ℕ ↦
        ∫ q in p₁..p₂, h / ‖a * Real.sin ((N : ℝ) * q) + b * Real.cos ((N : ℝ) * q)‖ ^ 2)
      atTop (𝓝 (h * (p₂ - p₁) / |(a * starRingEnd ℂ b).im|)) := by
  let φ : ℝ → ℝ := fun t ↦ (‖a * Real.sin t + b * Real.cos t‖ ^ 2)⁻¹
  have hcont : Continuous φ := by
    refine Continuous.inv₀ ?_ fun t ↦ (norm_sq_mul_sin_add_mul_cos_pos hab t).ne'
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))).norm.pow 2
  set D : ℝ := |(a * starRingEnd ℂ b).im|
  have hDpos : 0 < D := abs_pos.mpr hab
  have hMpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have hge := norm_sq_mul_sin_add_mul_cos_ge a b 0
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hDpos
    have hpos0 : 0 ≤ ‖a * Real.sin 0 + b * Real.cos 0‖ ^ 2 := sq_nonneg _
    nlinarith
  set m₀ : ℝ := D ^ 2 / (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hm₀ : 0 < m₀ := div_pos (sq_pos_of_pos hDpos) hMpos
  have hφ_bound : ∀ t : ℝ, ‖φ t‖ ≤ m₀⁻¹ := fun t ↦ by
    have hge := norm_sq_mul_sin_add_mul_cos_ge a b t
    have hm_le : m₀ ≤ ‖a * Real.sin t + b * Real.cos t‖ ^ 2 := (div_le_iff₀' hMpos).mpr hge
    have hpos_t : 0 < ‖a * Real.sin t + b * Real.cos t‖ ^ 2 :=
      norm_sq_mul_sin_add_mul_cos_pos hab t
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos_t.le)]
    exact inv_anti₀ hm₀ hm_le
  have hmain : Tendsto (fun N : ℕ ↦ ∫ q in p₁..p₂, φ ((N : ℝ) * q)) atTop (𝓝 ((p₂ - p₁) / D)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := Real.pi / D + m₀⁻¹ * Real.pi)).div_atTop
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [norm_norm]
    have hsub := intervalIntegral.integral_comp_mul_left (a := p₁) (b := p₂) φ hNpos.ne'
    simp only [smul_eq_mul] at hsub
    rw [hsub]
    set L : ℝ := (N : ℝ) * (p₂ - p₁)
    have hL0 : 0 ≤ L := mul_nonneg hNpos.le (sub_nonneg.mpr hp)
    set M : ℕ := ⌊L / Real.pi⌋₊
    set T₀ : ℝ := (N : ℝ) * p₁
    set T₁ : ℝ := T₀ + (M : ℝ) * Real.pi
    set T₂ : ℝ := (N : ℝ) * p₂
    have hT₂ : T₂ = T₀ + L := by dsimp [T₀, T₂, L]; ring
    have hM_le : (M : ℝ) * Real.pi ≤ L :=
      (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity))
    have hL_lt : L < ((M : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (L / Real.pi))
    have hT_split : ∫ t in T₀..T₂, φ t = (∫ t in T₀..T₁, φ t) + ∫ t in T₁..T₂, φ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable T₀ T₁) (hcont.intervalIntegrable T₁ T₂)).symm
    have hT₀T₁ : ∫ t in T₀..T₁, φ t = (M : ℝ) * (Real.pi / D) := by
      let pts : ℕ → ℝ := fun k ↦ T₀ + (k : ℝ) * Real.pi
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := φ)
        (a := pts) (n := M) (fun k _ ↦ hcont.intervalIntegrable (pts k) (pts (k + 1)))
      have hpts0 : pts 0 = T₀ := by simp [pts]
      have hptsM : pts M = T₁ := by dsimp [pts, T₁]
      rw [hpts0, hptsM] at hsum
      rw [← hsum]
      have hterm : ∀ k ∈ Finset.range M, ∫ t in pts k..pts (k + 1), φ t = Real.pi / D := by
        intro k _
        have hstep : pts (k + 1) = pts k + Real.pi := by dsimp [pts]; push_cast; ring
        rw [hstep]
        exact integral_inv_norm_sq_mul_sin_add_mul_cos_period hab (pts k)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrem : ‖∫ t in T₁..T₂, φ t‖ ≤ m₀⁻¹ * Real.pi := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ hφ_bound t)).trans ?_
      have hlen : |T₂ - T₁| ≤ Real.pi := by
        rw [hT₂, show T₀ + L - (T₀ + (M : ℝ) * Real.pi) = L - (M : ℝ) * Real.pi by ring,
          abs_of_nonneg (by linarith)]
        linarith
      exact mul_le_mul_of_nonneg_left hlen (inv_nonneg.mpr hm₀.le)
    have hdiff : ((N : ℝ)⁻¹ * ∫ t in T₀..T₂, φ t) - (p₂ - p₁) / D =
        ((M : ℝ) * Real.pi - L) / ((N : ℝ) * D) + (N : ℝ)⁻¹ * ∫ t in T₁..T₂, φ t := by
      rw [hT_split, hT₀T₁]
      dsimp [L]
      field_simp [hNpos.ne', hDpos.ne']
      ring
    rw [hdiff]
    have hterm1 : ‖((M : ℝ) * Real.pi - L) / ((N : ℝ) * D)‖ ≤ (Real.pi / D) / (N : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hNpos hDpos)]
      have hnum : |(M : ℝ) * Real.pi - L| ≤ Real.pi := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      calc
        |(M : ℝ) * Real.pi - L| / ((N : ℝ) * D) ≤ Real.pi / ((N : ℝ) * D) :=
          div_le_div_of_nonneg_right hnum (mul_pos hNpos hDpos).le
        _ = (Real.pi / D) / (N : ℝ) := by ring
    have hterm2 : ‖(N : ℝ)⁻¹ * ∫ t in T₁..T₂, φ t‖ ≤ (m₀⁻¹ * Real.pi) / (N : ℝ) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hrem hNpos.le
    calc
      ‖((M : ℝ) * Real.pi - L) / ((N : ℝ) * D) + (N : ℝ)⁻¹ * ∫ t in T₁..T₂, φ t‖
          ≤ ‖((M : ℝ) * Real.pi - L) / ((N : ℝ) * D)‖ + ‖(N : ℝ)⁻¹ * ∫ t in T₁..T₂, φ t‖ :=
        norm_add_le _ _
      _ ≤ (Real.pi / D) / (N : ℝ) + (m₀⁻¹ * Real.pi) / (N : ℝ) := add_le_add hterm1 hterm2
      _ = (Real.pi / D + m₀⁻¹ * Real.pi) / (N : ℝ) := by ring
  simpa only [div_eq_mul_inv, intervalIntegral.integral_const_mul, mul_assoc] using
    hmain.const_mul h

private lemma integrand_diff_bound {a₁ a₂ b₁ b₂ : ℂ} {h₁ h₂ m₀ H B : ℝ}
    (hm₀ : 0 < m₀) (hB : 0 ≤ B)
    (hD₁ : ∀ θ : ℝ, m₀ ≤ ‖a₁ * Real.sin θ + b₁ * Real.cos θ‖ ^ 2)
    (hD₂ : ∀ θ : ℝ, m₀ ≤ ‖a₂ * Real.sin θ + b₂ * Real.cos θ‖ ^ 2)
    (hP₁ : ∀ θ : ℝ, ‖a₁ * Real.sin θ + b₁ * Real.cos θ‖ ≤ B)
    (hP₂ : ∀ θ : ℝ, ‖a₂ * Real.sin θ + b₂ * Real.cos θ‖ ≤ B)
    (hh₂ : |h₂| ≤ H) (θ : ℝ) :
    |h₁ / ‖a₁ * Real.sin θ + b₁ * Real.cos θ‖ ^ 2 -
        h₂ / ‖a₂ * Real.sin θ + b₂ * Real.cos θ‖ ^ 2| ≤
      |h₁ - h₂| / m₀ + (2 * H * B / m₀ ^ 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := by
  set P₁ : ℂ := a₁ * Real.sin θ + b₁ * Real.cos θ
  set P₂ : ℂ := a₂ * Real.sin θ + b₂ * Real.cos θ
  set D₁ : ℝ := ‖P₁‖ ^ 2
  set D₂ : ℝ := ‖P₂‖ ^ 2
  have hD₁pos : 0 < D₁ := hm₀.trans_le (hD₁ θ)
  have hD₂pos : 0 < D₂ := hm₀.trans_le (hD₂ θ)
  have hsplit : h₁ / D₁ - h₂ / D₂ = (h₁ - h₂) / D₁ + h₂ * (D₂ - D₁) / (D₁ * D₂) := by
    field_simp [hD₁pos.ne', hD₂pos.ne']
    ring
  have hP_diff : ‖P₁ - P₂‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
    have heq : P₁ - P₂ = (a₁ - a₂) * Real.sin θ + (b₁ - b₂) * Real.cos θ := by
      dsimp [P₁, P₂]; ring
    rw [heq]
    calc
      ‖(a₁ - a₂) * Real.sin θ + (b₁ - b₂) * Real.cos θ‖
          ≤ ‖(a₁ - a₂) * Real.sin θ‖ + ‖(b₁ - b₂) * Real.cos θ‖ := norm_add_le _ _
      _ = ‖a₁ - a₂‖ * |Real.sin θ| + ‖b₁ - b₂‖ * |Real.cos θ| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a₁ - a₂‖ * 1 + ‖b₁ - b₂‖ * 1 := by
        gcongr
        · exact Real.abs_sin_le_one θ
        · exact Real.abs_cos_le_one θ
      _ = ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by ring
  have hD_diff : |D₂ - D₁| ≤ 2 * B * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := by
    have hsq : D₂ - D₁ = (‖P₂‖ - ‖P₁‖) * (‖P₂‖ + ‖P₁‖) := by
      dsimp [D₁, D₂]; ring
    rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have htri : |‖P₂‖ - ‖P₁‖| ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le P₁ P₂).trans hP_diff
    have hsum_le : ‖P₂‖ + ‖P₁‖ ≤ 2 * B := by linarith [hP₁ θ, hP₂ θ]
    calc
      |‖P₂‖ - ‖P₁‖| * (‖P₂‖ + ‖P₁‖) ≤ (‖a₁ - a₂‖ + ‖b₁ - b₂‖) * (2 * B) :=
        mul_le_mul htri hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 * B * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := mul_comm _ _
  have hterm1 : |h₁ - h₂| / D₁ ≤ |h₁ - h₂| / m₀ :=
    div_le_div_of_nonneg_left (abs_nonneg _) hm₀ (hD₁ θ)
  have hterm2 :
      |h₂| * |D₂ - D₁| / (D₁ * D₂) ≤ (2 * H * B / m₀ ^ 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := by
    have hnum_le : |h₂| * |D₂ - D₁| ≤ H * (2 * B * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) :=
      mul_le_mul hh₂ hD_diff (abs_nonneg _) (le_trans (abs_nonneg _) hh₂)
    have hden_le : m₀ * m₀ ≤ D₁ * D₂ :=
      mul_le_mul (hD₁ θ) (hD₂ θ) hm₀.le hD₁pos.le
    calc
      |h₂| * |D₂ - D₁| / (D₁ * D₂)
          ≤ H * (2 * B * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) / (m₀ * m₀) :=
            div_le_div₀ (mul_nonneg (le_trans (abs_nonneg _) hh₂) (by positivity))
              hnum_le (mul_pos hm₀ hm₀) hden_le
      _ = (2 * H * B / m₀ ^ 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := by ring
  rw [hsplit]
  calc
    |(h₁ - h₂) / D₁ + h₂ * (D₂ - D₁) / (D₁ * D₂)|
        ≤ |(h₁ - h₂) / D₁| + |h₂ * (D₂ - D₁) / (D₁ * D₂)| := abs_add_le _ _
    _ = |h₁ - h₂| / D₁ + |h₂| * |D₂ - D₁| / (D₁ * D₂) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hD₁pos, abs_of_pos (mul_pos hD₁pos hD₂pos)]
    _ ≤ |h₁ - h₂| / m₀ + (2 * H * B / m₀ ^ 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := add_le_add hterm1 hterm2

private lemma exists_uniform_bounds_on_Icc {u v : ℝ} (huv : u ≤ v)
    {a b : ℝ → ℂ} {h : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc u v)) (hb : ContinuousOn b (Set.Icc u v))
    (hh : ContinuousOn h (Set.Icc u v))
    (hab : ∀ q ∈ Set.Icc u v, (a q * starRingEnd ℂ (b q)).im ≠ 0) :
    ∃ c₀ B m₀ H : ℝ, 0 < c₀ ∧ 0 < B ∧ 0 < m₀ ∧ 0 < H ∧
      (∀ q ∈ Set.Icc u v, c₀ ≤ |(a q * starRingEnd ℂ (b q)).im|) ∧
      (∀ q ∈ Set.Icc u v, ∀ θ : ℝ, ‖a q * Real.sin θ + b q * Real.cos θ‖ ≤ B) ∧
      (∀ q ∈ Set.Icc u v, ∀ θ : ℝ, m₀ ≤ ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2) ∧
      (∀ q ∈ Set.Icc u v, |h q| ≤ H) := by
  let I : Set ℝ := Set.Icc u v
  have hne : I.Nonempty := ⟨u, left_mem_Icc.mpr huv⟩
  have hcomp : IsCompact I := isCompact_Icc
  let Dfun : ℝ → ℝ := fun q ↦ |(a q * starRingEnd ℂ (b q)).im|
  have hD_cont : ContinuousOn Dfun I :=
    (Complex.continuous_im.comp_continuousOn
      (ha.mul (Complex.continuous_conj.comp_continuousOn hb))).abs
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hcomp.exists_isMinOn hne hD_cont
  set c₀ : ℝ := Dfun q₀
  have hc₀ : 0 < c₀ := abs_pos.mpr (hab q₀ hq₀_mem)
  have hc₀_le : ∀ q ∈ I, c₀ ≤ Dfun q := fun q hq ↦ hq₀_min hq
  obtain ⟨q₁, _, hq₁_max⟩ := hcomp.exists_isMaxOn hne (ha.norm.add hb.norm)
  set B : ℝ := ‖a q₁‖ + ‖b q₁‖
  have hBpos : 0 < B := by
    have h0 : 0 < ‖a q₀‖ ^ 2 + ‖b q₀‖ ^ 2 := by
      have hge := norm_sq_mul_sin_add_mul_cos_ge (a q₀) (b q₀) 0
      nlinarith [sq_pos_of_pos hc₀, sq_nonneg ‖a q₀ * Real.sin 0 + b q₀ * Real.cos 0‖]
    have hq₀_le : ‖a q₀‖ + ‖b q₀‖ ≤ B := hq₁_max hq₀_mem
    have hsum_pos : 0 < ‖a q₀‖ + ‖b q₀‖ := by
      nlinarith [norm_nonneg (a q₀), norm_nonneg (b q₀)]
    exact hsum_pos.trans_le hq₀_le
  have hP_le : ∀ q ∈ I, ∀ θ : ℝ, ‖a q * Real.sin θ + b q * Real.cos θ‖ ≤ B := fun q hq θ ↦ by
    calc
      ‖a q * Real.sin θ + b q * Real.cos θ‖
          ≤ ‖a q * Real.sin θ‖ + ‖b q * Real.cos θ‖ := norm_add_le _ _
      _ = ‖a q‖ * |Real.sin θ| + ‖b q‖ * |Real.cos θ| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a q‖ * 1 + ‖b q‖ * 1 := by
        gcongr
        · exact Real.abs_sin_le_one θ
        · exact Real.abs_cos_le_one θ
      _ = ‖a q‖ + ‖b q‖ := by ring
      _ ≤ B := hq₁_max hq
  have hM_le : ∀ q ∈ I, ‖a q‖ ^ 2 + ‖b q‖ ^ 2 ≤ B ^ 2 := fun q hq ↦ by
    have hq_le : ‖a q‖ + ‖b q‖ ≤ B := hq₁_max hq
    nlinarith [norm_nonneg (a q), norm_nonneg (b q)]
  set m₀ : ℝ := c₀ ^ 2 / B ^ 2
  have hm₀ : 0 < m₀ := div_pos (sq_pos_of_pos hc₀) (sq_pos_of_pos hBpos)
  have hm₀_le : ∀ q ∈ I, ∀ θ : ℝ, m₀ ≤ ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2 :=
    fun q hq θ ↦ by
      rw [div_le_iff₀ (sq_pos_of_pos hBpos)]
      calc
        c₀ ^ 2 ≤ Dfun q ^ 2 := pow_le_pow_left₀ hc₀.le (hc₀_le q hq) 2
        _ ≤ (‖a q‖ ^ 2 + ‖b q‖ ^ 2) * ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2 :=
          norm_sq_mul_sin_add_mul_cos_ge (a q) (b q) θ
        _ ≤ B ^ 2 * ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM_le q hq) (sq_nonneg _)
        _ = ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2 * B ^ 2 := mul_comm _ _
  obtain ⟨q₂, _, hq₂_max⟩ := hcomp.exists_isMaxOn hne hh.abs
  set H : ℝ := max |h q₂| 1
  exact ⟨c₀, B, m₀, H, hc₀, hBpos, hm₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hc₀_le, hP_le, hm₀_le, fun q hq ↦ (hq₂_max hq).trans (le_max_left _ _)⟩

private lemma subinterval_osc_integral_sub_le {u v p₀ p₁ m₀ H B η η₀ : ℝ}
    {a b : ℝ → ℂ} {h : ℝ → ℝ} {N : ℕ}
    (hp : p₀ ≤ p₁) (hp₀ : p₀ ∈ Set.Icc u v) (hsub : Set.Icc p₀ p₁ ⊆ Set.Icc u v)
    (hm₀ : 0 < m₀) (hB : 0 ≤ B)
    (hm₀_le : ∀ q ∈ Set.Icc u v, ∀ θ : ℝ, m₀ ≤ ‖a q * Real.sin θ + b q * Real.cos θ‖ ^ 2)
    (hP_le : ∀ q ∈ Set.Icc u v, ∀ θ : ℝ, ‖a q * Real.sin θ + b q * Real.cos θ‖ ≤ B)
    (hH_le : ∀ q ∈ Set.Icc u v, |h q| ≤ H)
    (hab_p₀ : (a p₀ * starRingEnd ℂ (b p₀)).im ≠ 0)
    (hF_cont : ContinuousOn
      (fun q : ℝ ↦ h q / ‖a q * Real.sin ((N : ℝ) * q) + b q * Real.cos ((N : ℝ) * q)‖ ^ 2)
      (Set.Icc u v))
    (huc : ∀ x ∈ Set.Icc p₀ p₁,
      ‖a x - a p₀‖ < η ∧ ‖b x - b p₀‖ < η ∧ |h x - h p₀| < η)
    (hη_bd : η / m₀ + (2 * H * B / m₀ ^ 2) * (2 * η) ≤ η₀) :
    ‖(∫ x in p₀..p₁, h x / ‖a x * Real.sin ((N : ℝ) * x) + b x * Real.cos ((N : ℝ) * x)‖ ^ 2) -
        ∫ x in p₀..p₁,
          h p₀ / ‖a p₀ * Real.sin ((N : ℝ) * x) + b p₀ * Real.cos ((N : ℝ) * x)‖ ^ 2‖ ≤
      η₀ * (p₁ - p₀) := by
  have hFj_cont : Continuous
      (fun x : ℝ ↦ h p₀ / ‖a p₀ * Real.sin ((N : ℝ) * x) + b p₀ * Real.cos ((N : ℝ) * x)‖ ^ 2) := by
    refine continuous_const.div ?_ fun x ↦
      (norm_sq_mul_sin_add_mul_cos_pos hab_p₀ ((N : ℝ) * x)).ne'
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).norm.pow 2
  have hInt1 : IntervalIntegrable
      (fun q : ℝ ↦ h q / ‖a q * Real.sin ((N : ℝ) * q) + b q * Real.cos ((N : ℝ) * q)‖ ^ 2)
      volume p₀ p₁ :=
    (hF_cont.mono (by simpa [Set.uIcc_of_le hp] using hsub)).intervalIntegrable
  have hInt2 : IntervalIntegrable _ volume p₀ p₁ := hFj_cont.intervalIntegrable p₀ p₁
  rw [← intervalIntegral.integral_sub hInt1 hInt2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η₀) fun x hx ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hp] at hx
    have hx_sub : x ∈ Set.Icc p₀ p₁ := Set.Ioc_subset_Icc_self hx
    have hx_mem : x ∈ Set.Icc u v := hsub hx_sub
    obtain ⟨ha_lt, hb_lt, hh_lt⟩ := huc x hx_sub
    have hbd := integrand_diff_bound (h₁ := h x) hm₀ hB
      (fun θ ↦ hm₀_le x hx_mem θ) (fun θ ↦ hm₀_le p₀ hp₀ θ)
      (fun θ ↦ hP_le x hx_mem θ) (fun θ ↦ hP_le p₀ hp₀ θ)
      (hH_le p₀ hp₀) ((N : ℝ) * x)
    have h1 : |h x - h p₀| / m₀ ≤ η / m₀ := div_le_div_of_nonneg_right hh_lt.le hm₀.le
    have h3 : (2 * H * B / m₀ ^ 2) * (‖a x - a p₀‖ + ‖b x - b p₀‖) ≤
        (2 * H * B / m₀ ^ 2) * (2 * η) := by
      have hHB : 0 ≤ 2 * H * B / m₀ ^ 2 := by
        have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH_le p₀ hp₀)
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hHB
    rw [Real.norm_eq_abs]
    exact hbd.trans (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hp)]

private lemma subinterval_const_integral_sub_le {u v p₀ p₁ η₀ : ℝ} {G : ℝ → ℝ}
    (hp : p₀ ≤ p₁) (hsub : Set.Icc p₀ p₁ ⊆ Set.Icc u v)
    (hG_cont : ContinuousOn G (Set.Icc u v))
    (huc : ∀ x ∈ Set.Icc p₀ p₁, dist (G p₀) (G x) < η₀) :
    ‖G p₀ * (p₁ - p₀) - ∫ x in p₀..p₁, G x‖ ≤ η₀ * (p₁ - p₀) := by
  have hL_eq : G p₀ * (p₁ - p₀) = ∫ _ in p₀..p₁, G p₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hIntG : IntervalIntegrable G volume p₀ p₁ :=
    (hG_cont.mono (by simpa [Set.uIcc_of_le hp] using hsub)).intervalIntegrable
  rw [hL_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hIntG]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η₀) fun x hx ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hp] at hx
    exact (huc x (Set.Ioc_subset_Icc_self hx)).le
  · rw [abs_of_nonneg (sub_nonneg.mpr hp)]

/-- High-frequency trigonometric rational averaging: if `u ≤ v`, `a b : ℝ → ℂ` and `h : ℝ → ℝ`
are continuous on `Set.Icc u v`, and `(a q * starRingEnd ℂ (b q)).im ≠ 0` for all
`q ∈ Set.Icc u v`, then
`∫ q in u..v, h q / ‖a q * Real.sin ((N : ℝ) * q) + b q * Real.cos ((N : ℝ) * q)‖ ^ 2`
converges as `N → ∞` to `∫ q in u..v, h q / |(a q * starRingEnd ℂ (b q)).im|`. -/
theorem tendsto_integral_div_norm_sq_sin_cos {u v : ℝ} (huv : u ≤ v)
    {a b : ℝ → ℂ} {h : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc u v)) (hb : ContinuousOn b (Set.Icc u v))
    (hh : ContinuousOn h (Set.Icc u v))
    (hab : ∀ q ∈ Set.Icc u v, (a q * starRingEnd ℂ (b q)).im ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        ∫ q in u..v, h q / ‖a q * Real.sin ((N : ℝ) * q) + b q * Real.cos ((N : ℝ) * q)‖ ^ 2)
      atTop (𝓝 (∫ q in u..v, h q / |(a q * starRingEnd ℂ (b q)).im|)) := by
  rcases huv.eq_or_lt with rfl | huv_lt
  · simp [intervalIntegral.integral_same]
  obtain ⟨c₀, B, m₀, H, hc₀, hBpos, hm₀, hHpos, hc₀_le, hP_le, hm₀_le, hH_le⟩ :=
    exists_uniform_bounds_on_Icc huv ha hb hh hab
  let I : Set ℝ := Set.Icc u v
  let Dfun : ℝ → ℝ := fun q ↦ |(a q * starRingEnd ℂ (b q)).im|
  have hD_cont : ContinuousOn Dfun I :=
    (Complex.continuous_im.comp_continuousOn
      (ha.mul (Complex.continuous_conj.comp_continuousOn hb))).abs
  let G : ℝ → ℝ := fun q ↦ h q / Dfun q
  have hG_cont : ContinuousOn G I := hh.div hD_cont fun q hq ↦ (hc₀.trans_le (hc₀_le q hq)).ne'
  let F : ℕ → ℝ → ℝ :=
    fun N q ↦ h q / ‖a q * Real.sin ((N : ℝ) * q) + b q * Real.cos ((N : ℝ) * q)‖ ^ 2
  have hF_cont : ∀ N : ℕ, ContinuousOn (F N) I := fun N ↦ by
    refine hh.div ?_ fun q hq ↦ (hm₀.trans_le (hm₀_le q hq ((N : ℝ) * q))).ne'
    have hsin : ContinuousOn (fun q : ℝ ↦ ((Real.sin ((N : ℝ) * q) : ℝ) : ℂ)) I :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    have hcos : ContinuousOn (fun q : ℝ ↦ ((Real.cos ((N : ℝ) * q) : ℝ) : ℂ)) I :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
    exact ((ha.mul hsin).add (hb.mul hcos)).norm.pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hvu_pos : 0 < v - u := sub_pos.mpr huv_lt
  set η₀ : ℝ := ε / (4 * (v - u))
  have hη₀ : 0 < η₀ := by positivity
  set η : ℝ := min (η₀ * m₀ / 2) (η₀ * m₀ ^ 2 / (8 * H * B))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hcomp : IsCompact I := isCompact_Icc
  obtain ⟨δ₁, hδ₁, ha_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous ha) η hη
  obtain ⟨δ₂, hδ₂, hb_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hb) η hη
  obtain ⟨δ₃, hδ₃, hh_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hh) η hη
  obtain ⟨δ₄, hδ₄, hG_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hG_cont) η₀ hη₀
  set δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((v - u) / δ)
  set K : ℕ := K₀ + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₀)
  set Δ : ℝ := (v - u) / (K : ℝ)
  have hΔpos : 0 < Δ := div_pos hvu_pos hKpos
  have hΔ_lt : Δ < δ := by
    have hKgt : (v - u) / δ < (K : ℝ) :=
      hK₀.trans (by exact_mod_cast Nat.lt_succ_self K₀)
    rw [div_lt_iff₀ hδ] at hKgt
    exact (div_lt_iff₀ hKpos).mpr (by linarith)
  let q : ℕ → ℝ := fun j ↦ u + (j : ℝ) * Δ
  have hq0 : q 0 = u := by simp [q]
  have hqK : q K = v := by dsimp [q, Δ]; field_simp [hKpos.ne']; ring
  have hq_mono : ∀ j ≤ K, q j ∈ I := fun j hj ↦ by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast hj
    refine ⟨by dsimp [q]; nlinarith, ?_⟩
    calc
      q j = u + (j : ℝ) * Δ := rfl
      _ ≤ u + (K : ℝ) * Δ := by gcongr
      _ = v := hqK
  have hq_le_succ : ∀ j : ℕ, q j ≤ q (j + 1) := fun j ↦ by
    dsimp [q]; push_cast; linarith
  have hstep : ∀ j : ℕ, q (j + 1) - q j = Δ := fun j ↦ by
    dsimp [q]; push_cast; ring
  have hsub_mem : ∀ j < K, Set.Icc (q j) (q (j + 1)) ⊆ I := fun j hj x hx ↦
    ⟨(hq_mono j hj.le).1.trans hx.1, hx.2.trans (hq_mono (j + 1) hj).2⟩
  have hF_split : ∀ N : ℕ, ∫ x in u..v, F N x =
      ∑ j ∈ Finset.range K, ∫ x in (q j)..(q (j + 1)), F N x := fun N ↦ by
    rw [← hq0, ← hqK]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
    exact ((hF_cont N).mono
      (by simpa [Set.uIcc_of_le (hq_le_succ j)] using hsub_mem j hj)).intervalIntegrable
  have hG_split : ∫ x in u..v, G x =
      ∑ j ∈ Finset.range K, ∫ x in (q j)..(q (j + 1)), G x := by
    rw [← hq0, ← hqK]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
    exact (hG_cont.mono
      (by simpa [Set.uIcc_of_le (hq_le_succ j)] using hsub_mem j hj)).intervalIntegrable
  let J_frozen : ℕ → ℕ → ℝ := fun j N ↦
    ∫ x in (q j)..(q (j + 1)),
      h (q j) / ‖a (q j) * Real.sin ((N : ℝ) * x) + b (q j) * Real.cos ((N : ℝ) * x)‖ ^ 2
  let L_frozen : ℕ → ℝ := fun j ↦ h (q j) * Δ / Dfun (q j)
  have hJ_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range K, J_frozen j N) atTop
      (𝓝 (∑ j ∈ Finset.range K, L_frozen j)) := by
    refine tendsto_finsetSum (Finset.range K) fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    simpa only [J_frozen, L_frozen, Dfun, hstep j] using
      tendsto_integral_const_div_norm_sq_sin_cos (hab (q j) (hq_mono j hjK.le)) (h (q j))
        (hq_le_succ j)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hJ_lim (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hη_bd : η / m₀ + (2 * H * B / m₀ ^ 2) * (2 * η) ≤ η₀ := by
    have h1 : η / m₀ ≤ η₀ / 2 := by
      rw [div_le_iff₀ hm₀]
      linarith [min_le_left (η₀ * m₀ / 2) (η₀ * m₀ ^ 2 / (8 * H * B))]
    have h2 : (2 * H * B / m₀ ^ 2) * (2 * η) ≤ η₀ / 2 := by
      have hη_le : η ≤ η₀ * m₀ ^ 2 / (8 * H * B) := min_le_right _ _
      calc
        (2 * H * B / m₀ ^ 2) * (2 * η)
            ≤ (2 * H * B / m₀ ^ 2) * (2 * (η₀ * m₀ ^ 2 / (8 * H * B))) := by gcongr
        _ = η₀ / 2 := by field_simp [hm₀.ne', hHpos.ne', hBpos.ne']; ring
    linarith
  have hdist_F : ∀ j < K, ‖(∫ x in (q j)..(q (j + 1)), F N x) - J_frozen j N‖ ≤ η₀ * Δ := by
    intro j hj
    rw [← hstep j]
    refine subinterval_osc_integral_sub_le (hq_le_succ j) (hq_mono j hj.le) (hsub_mem j hj)
      hm₀ hBpos.le hm₀_le hP_le hH_le (hab (q j) (hq_mono j hj.le)) (hF_cont N) ?_ hη_bd
    intro x hx
    have hx_mem : x ∈ I := hsub_mem j hj hx
    have hqj_mem : q j ∈ I := hq_mono j hj.le
    have hdist_lt : dist x (q j) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2, hstep j]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Complex.dist_eq] using ha_uc x hx_mem (q j) hqj_mem
        (hdist_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · simpa [Complex.dist_eq] using hb_uc x hx_mem (q j) hqj_mem
        (hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    · simpa [Real.dist_eq] using hh_uc x hx_mem (q j) hqj_mem
        (hdist_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_G : ∀ j < K, ‖L_frozen j - ∫ x in (q j)..(q (j + 1)), G x‖ ≤ η₀ * Δ := by
    intro j hj
    have hL_eq : L_frozen j = G (q j) * (q (j + 1) - q j) := by
      dsimp [L_frozen, G]; rw [hstep j]; ring
    rw [hL_eq, ← hstep j]
    refine subinterval_const_integral_sub_le (hq_le_succ j) (hsub_mem j hj) hG_cont fun x hx ↦ ?_
    have hdist_lt : dist (q j) x < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2, hstep j]
    exact hG_uc (q j) (hq_mono j hj.le) x (hsub_mem j hj hx)
      (hdist_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsum_bd : ∀ X Y : ℕ → ℝ, (∀ j < K, ‖X j - Y j‖ ≤ η₀ * Δ) →
      ‖(∑ j ∈ Finset.range K, X j) - ∑ j ∈ Finset.range K, Y j‖ ≤ ε / 4 := fun X Y hXY ↦ by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ j ∈ Finset.range K, (X j - Y j)‖ ≤ ∑ j ∈ Finset.range K, ‖X j - Y j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range K, η₀ * Δ :=
        Finset.sum_le_sum fun j hj ↦ hXY j (Finset.mem_range.mp hj)
      _ = (K : ℝ) * (η₀ * Δ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 4 := by dsimp [η₀, Δ]; field_simp [hKpos.ne', hvu_pos.ne']
  have hsum1 := (hF_split N).symm ▸ hsum_bd _ (fun j ↦ J_frozen j N) hdist_F
  have hsum2 := hG_split.symm ▸ hsum_bd L_frozen _ hdist_G
  have hsum_mid :
      dist (∑ j ∈ Finset.range K, J_frozen j N) (∑ j ∈ Finset.range K, L_frozen j) < ε / 2 :=
    hN₀ N hN
  rw [← dist_eq_norm] at hsum1 hsum2
  have htri1 := dist_triangle (∫ x in u..v, F N x)
    (∑ j ∈ Finset.range K, J_frozen j N) (∫ x in u..v, G x)
  have htri2 := dist_triangle (∑ j ∈ Finset.range K, J_frozen j N)
    (∑ j ∈ Finset.range K, L_frozen j) (∫ x in u..v, G x)
  linarith

end Complex

namespace Real

/-! ### Squared-sine cosine quotient integrals -/

/-- Exact evaluation of the squared-sine cosine quotient integral for `1 < a`:
`∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 / (a - Real.cos q) =`
`Real.pi * (a - Real.sqrt (a ^ 2 - 1))`. -/
theorem integral_sin_sq_div_sub_cos {a : ℝ} (ha : 1 < a) :
    ∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 / (a - Real.cos q) =
      Real.pi * (a - Real.sqrt (a ^ 2 - 1)) := by
  have ha0 : 0 < a := by linarith
  have hab : |(-1 : ℝ)| < a := by simpa using ha
  have hsub_pos (q : ℝ) : 0 < a - Real.cos q := by linarith [Real.cos_le_one q]
  have hpt (q : ℝ) : Real.sin q ^ 2 / (a - Real.cos q) =
      (a + Real.cos q) - (a ^ 2 - 1) * (a + (-1) * Real.cos q)⁻¹ := by
    rw [Real.sin_sq, neg_one_mul, ← sub_eq_add_neg]
    field_simp [(hsub_pos q).ne']
    ring
  have hint1 : IntervalIntegrable (fun q : ℝ ↦ a + Real.cos q) volume 0 Real.pi :=
    (continuous_const.add Real.continuous_cos).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun q : ℝ ↦ (a ^ 2 - 1) * (a + (-1) * Real.cos q)⁻¹) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).inv₀ fun q hq ↦ ?_)
    simp only [Pi.add_apply, Pi.mul_apply] at hq
    linarith [hsub_pos q]
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_cos,
    Real.sin_pi, Real.sin_zero, sub_self, add_zero,
    intervalIntegral.integral_const_mul, Real.integral_inv_add_mul_cos_pi ha0 hab]
  have hsq : 0 < a ^ 2 - 1 := by nlinarith
  have hrt : (a ^ 2 - 1) / Real.sqrt (a ^ 2 - (-1 : ℝ) ^ 2) = Real.sqrt (a ^ 2 - 1) := by
    rw [neg_sq, one_pow, div_eq_iff (Real.sqrt_ne_zero'.mpr hsq), Real.mul_self_sqrt hsq.le]
  calc
    Real.pi * a - (a ^ 2 - 1) * (Real.pi / Real.sqrt (a ^ 2 - (-1 : ℝ) ^ 2))
        = Real.pi * a - Real.pi * ((a ^ 2 - 1) / Real.sqrt (a ^ 2 - (-1 : ℝ) ^ 2)) := by ring
    _ = Real.pi * a - Real.pi * Real.sqrt (a ^ 2 - 1) := by rw [hrt]
    _ = Real.pi * (a - Real.sqrt (a ^ 2 - 1)) := by ring

/-- Boundary evaluation of the squared-sine cosine quotient integral at `a = 1`:
`∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 / (1 - Real.cos q) = Real.pi`. -/
theorem integral_sin_sq_div_one_sub_cos :
    ∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 / (1 - Real.cos q) = Real.pi := by
  have hEq : Set.EqOn (fun q : ℝ ↦ Real.sin q ^ 2 / (1 - Real.cos q))
      (fun q : ℝ ↦ 1 + Real.cos q) (Set.Ioo 0 Real.pi) := by
    intro q hq
    dsimp only
    have hcos_lt : Real.cos q < 1 := by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
    have hne : 1 - Real.cos q ≠ 0 := by linarith
    rw [Real.sin_sq]
    field_simp [hne]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le hEq,
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_cos,
    Real.sin_pi, Real.sin_zero, sub_self, add_zero]

end Real

namespace Complex

/-! ### Non-vacuity and degeneracy sharpness witnesses -/

/-- Non-vacuity witness for `Complex.tendsto_integral_div_norm_sq_sin_cos`: taking constant
`a q = 1 + Complex.I`, `b q = 1`, and `h q = 1` on `[0, Real.pi]` satisfies
`(a q * starRingEnd ℂ (b q)).im = 1 ≠ 0`, and the oscillatory integrals converge to
`Real.pi`. -/
theorem tendsto_integral_inv_norm_sq_one_add_I_sin_add_cos :
    Tendsto
      (fun N : ℕ ↦
        ∫ q in (0 : ℝ)..Real.pi,
          (1 : ℝ) / ‖(1 + Complex.I) * Real.sin ((N : ℝ) * q) +
            (1 : ℂ) * Real.cos ((N : ℝ) * q)‖ ^ 2)
      atTop (𝓝 Real.pi) := by
  have hlim := tendsto_integral_div_norm_sq_sin_cos Real.pi_pos.le
    (a := fun _ ↦ 1 + Complex.I) (b := fun _ ↦ 1) (h := fun _ ↦ 1)
    continuousOn_const continuousOn_const continuousOn_const fun _ _ ↦ by simp
  simpa using hlim

/-- Degenerate pole witness at `a = 1`, `b = 1`: `(1 * starRingEnd ℂ 1).im = 0`, and for every
`N > 0`, `3 * Real.pi / (4 * (N : ℝ))` lies in `Set.Ioo 0 Real.pi` and annihilates
`(1 : ℂ) * Real.sin ((N : ℝ) * q) + (1 : ℂ) * Real.cos ((N : ℝ) * q)`. -/
theorem degenerate_one_one_pole_mem_Ioo {N : ℕ} (hN : 0 < N) :
    ((1 : ℂ) * starRingEnd ℂ (1 : ℂ)).im = 0 ∧
      3 * Real.pi / (4 * (N : ℝ)) ∈ Set.Ioo (0 : ℝ) Real.pi ∧
        (1 : ℂ) * Real.sin ((N : ℝ) * (3 * Real.pi / (4 * (N : ℝ)))) +
          (1 : ℂ) * Real.cos ((N : ℝ) * (3 * Real.pi / (4 * (N : ℝ)))) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨by simp, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · have harg : (N : ℝ) * (3 * Real.pi / (4 * (N : ℝ))) = 3 * Real.pi / 4 := by
      field_simp [hNpos.ne']
    rw [harg, one_mul, one_mul, ← Complex.ofReal_add,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp

/-- Sharpness witness for the nondegeneracy hypothesis: when `a = 1` and `b = 1` (so
`(a * starRingEnd ℂ b).im = 0`), for every `N > 0` the integrand
`(‖(1 : ℂ) * Real.sin ((N : ℝ) * q) + (1 : ℂ) * Real.cos ((N : ℝ) * q)‖ ^ 2)⁻¹`
diverges to `+∞` along `𝓝[≠] (3 * Real.pi / (4 * (N : ℝ)))`. -/
theorem tendsto_inv_norm_sq_sin_add_cos_atTop {N : ℕ} (hN : 0 < N) :
    Tendsto
      (fun q : ℝ ↦
        (‖(1 : ℂ) * Real.sin ((N : ℝ) * q) + (1 : ℂ) * Real.cos ((N : ℝ) * q)‖ ^ 2)⁻¹)
      (𝓝[≠] (3 * Real.pi / (4 * (N : ℝ)))) atTop := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set q₀ : ℝ := 3 * Real.pi / (4 * (N : ℝ))
  let g : ℝ → ℝ := fun q ↦ Real.sin ((N : ℝ) * q) + Real.cos ((N : ℝ) * q)
  have heq (q : ℝ) :
      ‖(1 : ℂ) * Real.sin ((N : ℝ) * q) + (1 : ℂ) * Real.cos ((N : ℝ) * q)‖ ^ 2 = g q ^ 2 := by
    rw [one_mul, one_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have harg : (N : ℝ) * q₀ = 3 * Real.pi / 4 := by
    dsimp [q₀]; field_simp [hNpos.ne']
  have hg₀ : g q₀ = 0 := by
    dsimp [g]
    rw [harg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hderiv : HasDerivAt g (-(N : ℝ) * Real.sqrt 2) q₀ := by
    have hs := (Real.hasDerivAt_sin ((N : ℝ) * q₀)).comp q₀
      (by simpa using (hasDerivAt_id q₀).const_mul (N : ℝ))
    have hc := (Real.hasDerivAt_cos ((N : ℝ) * q₀)).comp q₀
      (by simpa using (hasDerivAt_id q₀).const_mul (N : ℝ))
    refine (hs.add hc).congr_deriv ?_
    rw [harg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hd_ne : -(N : ℝ) * Real.sqrt 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hNpos.ne') (Real.sqrt_ne_zero'.mpr two_pos)
  have hslope : Tendsto (fun q : ℝ ↦ g q / (q - q₀)) (𝓝[≠] q₀) (𝓝 (-(N : ℝ) * Real.sqrt 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun q ↦ by
      simp [slope_def_field, hg₀]
  have hne : ∀ᶠ q in 𝓝[≠] q₀, g q ≠ 0 := by
    filter_upwards [hslope.eventually_ne hd_ne] with q hq hgq
    exact hq (by simp [hgq])
  have hg_cont : Continuous (fun q : ℝ ↦ g q ^ 2) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2
  have hg_nhds : Tendsto (fun q : ℝ ↦ g q ^ 2) (𝓝[≠] q₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [hg₀]),
        by filter_upwards [hne] with q hq; exact sq_pos_of_ne_zero hq⟩
  exact (tendsto_inv_nhdsGT_zero.comp hg_nhds).congr fun q ↦ by
    dsimp only [Function.comp_apply]
    rw [heq]

end Complex
