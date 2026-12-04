/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Divergence

/-!
# Weak Triangle Inequality for Rényi Divergence and Max-Divergence Triangle Inequality

This module establishes Mironov's weak triangle inequality for supercritical Hellinger integrals and
Rényi divergences, the exact triangle inequality for max-divergence at order $\alpha = \infty$, and
concrete `Bool` counterexample and strict-slack theorems showing failure of the ordinary triangle
inequality for $D_2$, all proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.hellingerIntegral_le_rpow_mul_rpow_weakTriangle`: weak triangle
  inequality $H_\alpha(P \Vert Q) \le
  H_{p\alpha}(P \Vert R)^{1/p} H_{q(\alpha - 1/p)}(R \Vert Q)^{1/q}$
  for probability measures $P, Q, R$, $\alpha > 1$, and Hölder conjugates $p, q > 1$ with
  $p^{-1} + q^{-1} = 1$.
* `PaperLib.InformationTheory.renyiDiv_le_weakTriangle`: Mironov's weak triangle inequality
  $D_\alpha(P \Vert Q) \le \frac{\alpha - 1/p}{\alpha - 1} D_{p\alpha}(P \Vert R) +
  D_{q(\alpha - 1/p)}(R \Vert Q)$.
* `PaperLib.InformationTheory.renyiDiv_le_weakTriangle_of_lt`: conjugate-order weak triangle
  inequality $D_\alpha(P \Vert Q) \le \frac{\alpha - 1/p}{\alpha - 1} D_{p\alpha}(P \Vert R) +
  D_{(p\alpha - 1)/(p - 1)}(R \Vert Q)$ depending only on $p > 1$.
* `PaperLib.InformationTheory.maxDiv_triangle`: triangle inequality
  $D_\infty(P \Vert Q) \le D_\infty(P \Vert R) + D_\infty(R \Vert Q)$ for $\sigma$-finite measures.
* `PaperLib.InformationTheory.exists_bool_renyiDiv_two_add_lt`: concrete `Bool` theorem showing
  $D_2(P \Vert R) + D_2(R \Vert Q) < D_2(P \Vert Q)$, refuting the ordinary triangle inequality
  for finite Rényi divergences.
* `PaperLib.InformationTheory.exists_bool_renyiDiv_weakTriangle_strict`: concrete non-vacuity and
  strict slack theorem on `Bool` for `renyiDiv_le_weakTriangle`.

## References

* Ilya Mironov, "Rényi Differential Privacy", *2017 IEEE 30th Computer Security Foundations
  Symposium (CSF)*, 2017, pp. 263–275, doi:10.1109/CSF.2017.11, arXiv:1702.07476. (Proposition 11)
* Tim van Erven and Peter Harremoës, "Rényi Divergence and Kullback-Leibler Divergence",
  *IEEE Transactions on Information Theory*, vol. 60, no. 7, 2014, pp. 3797–3820,
  doi:10.1109/TIT.2014.2320500, arXiv:1206.2459.

## Tags

Rényi divergence, Hellinger integral, max-divergence, weak triangle inequality, Hölder inequality
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Weak triangle inequality for Hellinger integrals and Rényi divergence -/

section WeakTriangle

private lemma weakTriangle_order_right_gt_one {α p q : ℝ} (hα : 1 < α)
    (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) : 1 < q * (α - p⁻¹) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1p : 1 - p⁻¹ = q⁻¹ := by linarith
  have hqq : q * (1 - p⁻¹) = 1 := by rw [h1p, mul_inv_cancel₀ hq0.ne']
  nlinarith

private lemma weakTriangle_alpha_sub_inv_pos {α p : ℝ} (hα : 1 < α) (hp : 1 < p) :
    0 < α - p⁻¹ := by
  have hp_inv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  linarith

private lemma weakTriangle_coeff_left_eq {α p : ℝ} (hα : 1 < α) (hp : 1 < p) :
    (α - 1)⁻¹ * p⁻¹ = (α - p⁻¹) / (α - 1) * (p * α - 1)⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpα : p * α - 1 ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
  have hsub : α - p⁻¹ = (p * α - 1) * p⁻¹ := by
    calc
      α - p⁻¹ = p * α * p⁻¹ - p⁻¹ := by rw [mul_comm p α, mul_inv_cancel_right₀ hp0]
      _ = (p * α - 1) * p⁻¹ := by ring
  rw [hsub, div_eq_mul_inv]
  have hre : (p * α - 1) * p⁻¹ * (α - 1)⁻¹ * (p * α - 1)⁻¹ =
      ((p * α - 1) * (p * α - 1)⁻¹) * ((α - 1)⁻¹ * p⁻¹) := by ring
  rw [hre, mul_inv_cancel₀ hpα, one_mul]

private lemma weakTriangle_coeff_right_eq {α p q : ℝ} (hα : 1 < α) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    (α - 1)⁻¹ * q⁻¹ = (q * (α - p⁻¹) - 1)⁻¹ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h1p : 1 - p⁻¹ = q⁻¹ := by linarith
  have hsub : q * (α - p⁻¹) - 1 = q * (α - 1) := by
    calc
      q * (α - p⁻¹) - 1 = q * (α - p⁻¹) - q * q⁻¹ := by rw [mul_inv_cancel₀ hq0]
      _ = q * (α - p⁻¹) - q * (1 - p⁻¹) := by rw [h1p]
      _ = q * (α - 1) := by ring
  rw [hsub]
  field_simp [hq0, hα1]

/-- **Weak triangle inequality for supercritical Hellinger integrals**: for probability measures
$P, Q, R$, real order $\alpha > 1$, and Hölder conjugates $p, q > 1$ with $p^{-1} + q^{-1} = 1$,
$$H_\alpha(P \Vert Q) \le
  H_{p\alpha}(P \Vert R)^{1/p} \, H_{q(\alpha - 1/p)}(R \Vert Q)^{1/q}.$$ -/
theorem hellingerIntegral_le_rpow_mul_rpow_weakTriangle {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {α p q : ℝ} (hα : 1 < α) (hp : 1 < p) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    hellingerIntegral α P Q ≤
      hellingerIntegral (p * α) P R ^ p⁻¹ *
        hellingerIntegral (q * (α - p⁻¹)) R Q ^ q⁻¹ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_inv : 0 < p⁻¹ := inv_pos.mpr hp0
  have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq0
  have hpα : 1 < p * α := by nlinarith
  have hq_ord : 1 < q * (α - p⁻¹) := weakTriangle_order_right_gt_one hα hq hpq
  have hα_sub : 0 < α - p⁻¹ := weakTriangle_alpha_sub_inv_pos hα hp
  -- Step 1: Handle non-absolute-continuity cases where the right-hand side is `∞`.
  have hPR_ge1 : (1 : ℝ≥0∞) ≤ hellingerIntegral (p * α) P R ^ p⁻¹ := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow (one_le_hellingerIntegral (μ := P) (ν := R) hpα) hp_inv.le
  have hRQ_ge1 : (1 : ℝ≥0∞) ≤ hellingerIntegral (q * (α - p⁻¹)) R Q ^ q⁻¹ := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow (one_le_hellingerIntegral (μ := R) (ν := Q) hq_ord) hq_inv.le
  by_cases hPR : P ≪ R
  swap
  · rw [hellingerIntegral_of_one_lt_of_not_ac hpα hPR, ENNReal.top_rpow_of_pos hp_inv,
      ENNReal.top_mul (zero_lt_one.trans_le hRQ_ge1).ne']
    exact le_top
  by_cases hRQ : R ≪ Q
  swap
  · rw [hellingerIntegral_of_one_lt_of_not_ac hq_ord hRQ, ENNReal.top_rpow_of_pos hq_inv,
      ENNReal.mul_top (zero_lt_one.trans_le hPR_ge1).ne']
    exact le_top
  -- Step 2: Factor `(dP/dQ)^α` via `dP/dR` and `dR/dQ`, then apply Hölder against `Q`.
  have hPQ : P ≪ Q := hPR.trans hRQ
  rw [hellingerIntegral_of_one_lt_of_ac hα hPQ, hellingerIntegral_of_one_lt_of_ac hpα hPR,
    hellingerIntegral_of_one_lt_of_ac hq_ord hRQ]
  let F : X → ℝ≥0∞ := fun x ↦ P.rnDeriv R x ^ (p * α) * R.rnDeriv Q x
  let G : X → ℝ≥0∞ := fun x ↦ R.rnDeriv Q x ^ (q * (α - p⁻¹))
  have hF_meas : Measurable F :=
    ((Measure.measurable_rnDeriv P R).pow_const (p * α)).mul (Measure.measurable_rnDeriv R Q)
  have hG_meas : Measurable G := (Measure.measurable_rnDeriv R Q).pow_const (q * (α - p⁻¹))
  have hae : (fun x ↦ P.rnDeriv Q x ^ α) =ᵐ[Q] fun x ↦ F x ^ p⁻¹ * G x ^ q⁻¹ := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hPR, Measure.rnDeriv_ne_top R Q] with
      x hx_mul hx_top
    dsimp only [F, G]
    rw [← hx_mul, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hp_inv.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p * α * p⁻¹ = α by field_simp [hp0.ne'],
      show q * (α - p⁻¹) * q⁻¹ = α - p⁻¹ by field_simp [hq0.ne']]
    rcases eq_or_ne (R.rnDeriv Q x) 0 with h0 | h0
    · simp [h0, ENNReal.zero_rpow_of_pos hα₀, ENNReal.zero_rpow_of_pos hp_inv,
        ENNReal.zero_rpow_of_pos hα_sub]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc,
        ← ENNReal.rpow_add _ _ h0 hx_top, add_sub_cancel]
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := Q)
    hF_meas.aemeasurable hG_meas.aemeasurable hp_inv.le hq_inv.le hpq
  have hF_int : ∫⁻ x, F x ∂Q = ∫⁻ x, P.rnDeriv R x ^ (p * α) ∂R := by
    have hcomm : ∫⁻ x, F x ∂Q = ∫⁻ x, R.rnDeriv Q x * P.rnDeriv R x ^ (p * α) ∂Q :=
      lintegral_congr fun x ↦ mul_comm _ _
    rw [hcomm]
    exact MeasureTheory.lintegral_rnDeriv_mul hRQ
      ((Measure.measurable_rnDeriv P R).pow_const (p * α)).aemeasurable
  calc
    ∫⁻ x, P.rnDeriv Q x ^ α ∂Q = ∫⁻ x, F x ^ p⁻¹ * G x ^ q⁻¹ ∂Q := lintegral_congr_ae hae
    _ ≤ (∫⁻ x, F x ∂Q) ^ p⁻¹ * (∫⁻ x, G x ∂Q) ^ q⁻¹ := hholder
    _ = (∫⁻ x, P.rnDeriv R x ^ (p * α) ∂R) ^ p⁻¹ * (∫⁻ x, G x ∂Q) ^ q⁻¹ := by rw [hF_int]

/-- **Weak triangle inequality for Rényi divergence** (Mironov 2017, Proposition 11): for
probability measures $P, Q, R$, real order $\alpha > 1$, and Hölder conjugates $p, q > 1$ with
$p^{-1} + q^{-1} = 1$,
$$D_\alpha(P \Vert Q) \le \frac{\alpha - 1/p}{\alpha - 1}\, D_{p\alpha}(P \Vert R) +
  D_{q(\alpha - 1/p)}(R \Vert Q).$$ -/
theorem renyiDiv_le_weakTriangle {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {α p q : ℝ} (hα : 1 < α) (hp : 1 < p) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal ((α - p⁻¹) / (α - 1)) * renyiDiv (ENNReal.ofReal (p * α)) P R +
        renyiDiv (ENNReal.ofReal (q * (α - p⁻¹))) R Q := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_inv : 0 < p⁻¹ := inv_pos.mpr hp0
  have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq0
  have hpα : 1 < p * α := by nlinarith
  have hq_ord : 1 < q * (α - p⁻¹) := weakTriangle_order_right_gt_one hα hq hpq
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα_sub : 0 < α - p⁻¹ := weakTriangle_alpha_sub_inv_pos hα hp
  have hcoeff_nn : 0 ≤ (α - p⁻¹) / (α - 1) := div_nonneg hα_sub.le hα1.le
  -- Step 1: Take `ENNReal.log` of the Hellinger weak triangle inequality and scale by `(α - 1)⁻¹`.
  have hlog_le : ENNReal.log (hellingerIntegral α P Q) ≤
      ((p⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (p * α) P R) +
        ((q⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (q * (α - p⁻¹)) R Q) := by
    have hm := ENNReal.log_monotone
      (hellingerIntegral_le_rpow_mul_rpow_weakTriangle P Q R hα hp hq hpq)
    rwa [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow] at hm
  have hL1 : 0 ≤ ((p⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (p * α) P R) :=
    mul_nonneg (EReal.coe_nonneg.mpr hp_inv.le)
      (ENNReal.zero_le_log_iff.mpr (one_le_hellingerIntegral hpα))
  have hL2 : 0 ≤ ((q⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (q * (α - p⁻¹)) R Q) :=
    mul_nonneg (EReal.coe_nonneg.mpr hq_inv.le)
      (ENNReal.zero_le_log_iff.mpr (one_le_hellingerIntegral hq_ord))
  have hmul_le : (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α P Q) ≤
      (((α - 1)⁻¹ * p⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (p * α) P R) +
        (((α - 1)⁻¹ * q⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral (q * (α - p⁻¹)) R Q) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr (inv_nonneg.mpr hα1.le))
    rwa [EReal.left_distrib_of_nonneg hL1 hL2, ← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
      ← EReal.coe_mul] at h1
  -- Step 2: Convert `EReal` nonnegativity into `ℝ≥0∞` via `toENNReal` and match Rényi orders.
  have htoENN := EReal.toENNReal_le_toENNReal hmul_le
  have hterm1_nn : 0 ≤ (((α - 1)⁻¹ * p⁻¹ : ℝ) : EReal) *
      ENNReal.log (hellingerIntegral (p * α) P R) :=
    mul_nonneg (EReal.coe_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hα1.le) hp_inv.le))
      (ENNReal.zero_le_log_iff.mpr (one_le_hellingerIntegral hpα))
  have hterm2_nn : 0 ≤ (((α - 1)⁻¹ * q⁻¹ : ℝ) : EReal) *
      ENNReal.log (hellingerIntegral (q * (α - p⁻¹)) R Q) :=
    mul_nonneg (EReal.coe_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hα1.le) hq_inv.le))
      (ENNReal.zero_le_log_iff.mpr (one_le_hellingerIntegral hq_ord))
  rw [EReal.toENNReal_add hterm1_nn hterm2_nn, weakTriangle_coeff_left_eq hα hp,
    weakTriangle_coeff_right_eq hα hq hpq, EReal.coe_mul, mul_assoc,
    EReal.toENNReal_mul (EReal.coe_nonneg.mpr hcoeff_nn), EReal.real_coe_toENNReal] at htoENN
  rwa [renyiDiv_ofReal hα₀ hα.ne', renyiDiv_ofReal (zero_lt_one.trans hpα) hpα.ne',
    renyiDiv_ofReal (zero_lt_one.trans hq_ord) hq_ord.ne']

/-- **Weak triangle inequality for Rényi divergence in conjugate-exponent form**: for probability
measures $P, Q, R$ and real parameters $\alpha > 1$, $p > 1$,
$$D_\alpha(P \Vert Q) \le \frac{\alpha - 1/p}{\alpha - 1}\, D_{p\alpha}(P \Vert R) +
  D_{(p\alpha - 1)/(p - 1)}(R \Vert Q).$$ -/
theorem renyiDiv_le_weakTriangle_of_lt {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {α p : ℝ} (hα : 1 < α) (hp : 1 < p) :
    renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal ((α - p⁻¹) / (α - 1)) * renyiDiv (ENNReal.ofReal (p * α)) P R +
        renyiDiv (ENNReal.ofReal ((p * α - 1) / (p - 1))) R Q := by
  let q : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < q := (one_lt_div hp1).mpr (by linarith)
  have hpq : p⁻¹ + q⁻¹ = 1 := by
    dsimp only [q]
    field_simp [hp0, hp1.ne']
    ring
  have hord : q * (α - p⁻¹) = (p * α - 1) / (p - 1) := by
    dsimp only [q]
    field_simp [hp0, hp1.ne']
  rw [← hord]
  exact renyiDiv_le_weakTriangle P Q R hα hp hq hpq

/-- **Triangle inequality for max-divergence ($\alpha = \infty$)**: for $\sigma$-finite measures
$P, Q, R$, $D_\infty(P \Vert Q) \le D_\infty(P \Vert R) + D_\infty(R \Vert Q)$. -/
theorem maxDiv_triangle {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [SigmaFinite P] [SigmaFinite Q] [SigmaFinite R] :
    maxDiv P Q ≤ maxDiv P R + maxDiv R Q := by
  by_cases hPR : maxDiv P R = ∞
  · rw [hPR, top_add]; exact le_top
  by_cases hRQ : maxDiv R Q = ∞
  · rw [hRQ, add_top]; exact le_top
  have hPR_dom := (maxDiv_le_ofReal_iff (ENNReal.toReal_nonneg (a := maxDiv P R))).mp
    (by rw [ENNReal.ofReal_toReal hPR])
  have hRQ_dom := (maxDiv_le_ofReal_iff (ENNReal.toReal_nonneg (a := maxDiv R Q))).mp
    (by rw [ENNReal.ofReal_toReal hRQ])
  have hsum_nn : 0 ≤ (maxDiv P R).toReal + (maxDiv R Q).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hPQ_dom :
      P ≤ ENNReal.ofReal (Real.exp ((maxDiv P R).toReal + (maxDiv R Q).toReal)) • Q := by
    rw [Measure.le_iff]
    intro s _
    calc
      P s ≤ ENNReal.ofReal (Real.exp (maxDiv P R).toReal) * R s := hPR_dom s
      _ ≤ ENNReal.ofReal (Real.exp (maxDiv P R).toReal) *
          (ENNReal.ofReal (Real.exp (maxDiv R Q).toReal) * Q s) :=
        mul_le_mul_of_nonneg_left (hRQ_dom s) zero_le
      _ = (ENNReal.ofReal (Real.exp ((maxDiv P R).toReal + (maxDiv R Q).toReal)) • Q) s := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          _root_.smul_apply, smul_eq_mul]
  calc
    maxDiv P Q ≤ ENNReal.ofReal ((maxDiv P R).toReal + (maxDiv R Q).toReal) :=
      (maxDiv_le_ofReal_iff hsum_nn).mpr hPQ_dom
    _ = maxDiv P R + maxDiv R Q := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hPR, ENNReal.ofReal_toReal hRQ]

end WeakTriangle

/-! ### Non-vacuity and ordinary-triangle-failure witnesses on `Bool` -/

section Witnesses

private noncomputable def boolBernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_boolBernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (boolBernoulli p) := ⟨by
  simp only [boolBernoulli, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma boolBernoulli_singleton_true (p : ℝ) :
    boolBernoulli p {true} = ENNReal.ofReal p := by
  simp [boolBernoulli]

private lemma boolBernoulli_singleton_false (p : ℝ) :
    boolBernoulli p {false} = ENNReal.ofReal (1 - p) := by
  simp [boolBernoulli]

private lemma hellingerIntegral_dirac_true_boolBernoulli {α p : ℝ} (hα : 1 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    hellingerIntegral α (Measure.dirac true) (boolBernoulli p) =
      ENNReal.ofReal (p ^ (1 - α)) := by
  have : IsProbabilityMeasure (boolBernoulli p) :=
    isProbabilityMeasure_boolBernoulli hp0.le hp1
  rw [hellingerIntegral_fintype_of_one_lt (Measure.dirac true) hα]
  have hdom : ∀ x : Bool, boolBernoulli p {x} = 0 → Measure.dirac true {x} = 0 := fun x hx ↦ by
    cases x
    · simp
    · rw [boolBernoulli_singleton_true, ENNReal.ofReal_eq_zero] at hx
      exact absurd hx (not_le.mpr hp0)
  have htrue : 0 < boolBernoulli p {true} := by
    rw [boolBernoulli_singleton_true, ENNReal.ofReal_pos]
    exact hp0
  split_ifs
  simp only [Finset.sum_filter, Fintype.sum_bool, boolBernoulli_singleton_true,
    Measure.dirac_apply' _ (MeasurableSet.singleton true), mem_singleton_iff, indicator_of_mem,
    Pi.one_apply, ENNReal.one_rpow, one_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton false), Bool.true_eq_false,
    indicator_of_notMem, not_false_eq_true, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hα),
    zero_mul, ite_self, add_zero]
  split_ifs with h1
  · rw [ENNReal.ofReal_rpow_of_pos hp0]
  · exact absurd htrue (by simpa [boolBernoulli_singleton_true] using h1)

private lemma hellingerIntegral_boolBernoulli_of_one_lt {α p q : ℝ} (hα : 1 < α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    hellingerIntegral α (boolBernoulli p) (boolBernoulli q) =
      ENNReal.ofReal (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := by
  have : IsProbabilityMeasure (boolBernoulli q) :=
    isProbabilityMeasure_boolBernoulli hq0.le hq1.le
  rw [hellingerIntegral_fintype_of_one_lt (boolBernoulli p) hα]
  have hdom : ∀ x : Bool, boolBernoulli q {x} = 0 → boolBernoulli p {x} = 0 := fun x hx ↦ by
    cases x
    · rw [boolBernoulli_singleton_false, ENNReal.ofReal_eq_zero] at hx
      linarith
    · rw [boolBernoulli_singleton_true, ENNReal.ofReal_eq_zero] at hx
      linarith
  have htrue : 0 < boolBernoulli q {true} := by
    rw [boolBernoulli_singleton_true, ENNReal.ofReal_pos]
    exact hq0
  have hfalse : 0 < boolBernoulli q {false} := by
    rw [boolBernoulli_singleton_false, ENNReal.ofReal_pos]
    linarith
  split_ifs
  simp only [Finset.sum_filter, Fintype.sum_bool]
  split_ifs
  rw [boolBernoulli_singleton_true, boolBernoulli_singleton_true,
    boolBernoulli_singleton_false, boolBernoulli_singleton_false,
    ENNReal.ofReal_rpow_of_nonneg hp0 (zero_lt_one.trans hα).le,
    ENNReal.ofReal_rpow_of_pos hq0, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hp1)
      (zero_lt_one.trans hα).le,
    ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0 _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hp1) _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hp0 _) (Real.rpow_nonneg hq0.le _))
      (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp1) _)
        (Real.rpow_nonneg (sub_pos.mpr hq1).le _))]

private lemma renyiDiv_ofReal_dirac_true_boolBernoulli {α p : ℝ} (hα : 1 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    renyiDiv (ENNReal.ofReal α) (Measure.dirac true) (boolBernoulli p) =
      ENNReal.ofReal (-Real.log p) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [renyiDiv_ofReal hα₀ hα.ne',
    hellingerIntegral_dirac_true_boolBernoulli hα hp0 hp1,
    Real.rpow_def_of_pos hp0, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]
  congr 1
  field_simp [hα1]
  ring

/-- **Failure of the ordinary triangle inequality for Rényi divergence**: on `Bool`, the
probability measures $P = \delta_{\mathrm{true}}$, $R = \frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$, and $Q = \frac{1}{4}\delta_{\mathrm{true}} +
\frac{3}{4}\delta_{\mathrm{false}}$ satisfy
$$D_2(P \Vert R) + D_2(R \Vert Q) = \log(8/3) < \log 4 = D_2(P \Vert Q).$$ -/
theorem exists_bool_renyiDiv_two_add_lt :
    ∃ P Q R : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsProbabilityMeasure R ∧ renyiDiv 2 P R + renyiDiv 2 R Q < renyiDiv 2 P Q := by
  let P : Measure Bool := Measure.dirac true
  let R : Measure Bool := boolBernoulli (1 / 2)
  let Q : Measure Bool := boolBernoulli (1 / 4)
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hPQ : renyiDiv 2 P Q = ENNReal.ofReal (Real.log 4) := by
    rw [h2, renyiDiv_ofReal_dirac_true_boolBernoulli one_lt_two (by norm_num) (by norm_num),
      one_div, Real.log_inv, neg_neg]
  have hPR : renyiDiv 2 P R = ENNReal.ofReal (Real.log 2) := by
    rw [h2, renyiDiv_ofReal_dirac_true_boolBernoulli one_lt_two (by norm_num) (by norm_num),
      one_div, Real.log_inv, neg_neg]
  have hRQ : renyiDiv 2 R Q = ENNReal.ofReal (Real.log (4 / 3)) := by
    rw [h2, renyiDiv_ofReal zero_lt_two (by norm_num),
      hellingerIntegral_boolBernoulli_of_one_lt one_lt_two (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have hval : (1 / 2 : ℝ) ^ (2 : ℝ) * (1 / 4 : ℝ) ^ (1 - (2 : ℝ)) +
        (1 - 1 / 2 : ℝ) ^ (2 : ℝ) * (1 - 1 / 4 : ℝ) ^ (1 - (2 : ℝ)) = 4 / 3 := by
      norm_num
    rw [hval, ENNReal.log_ofReal_of_pos (by norm_num),
      show (2 - 1 : ℝ)⁻¹ = 1 by norm_num, EReal.coe_one, one_mul, EReal.real_coe_toENNReal]
  refine ⟨P, Q, R, inferInstance, hQ, hR, ?_⟩
  rw [hPQ, hPR, hRQ, ← ENNReal.ofReal_add (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num)), ← Real.log_mul (by norm_num) (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Non-vacuity and strict slack witness for the weak triangle inequality**: on `Bool`, with
$P = \delta_{\mathrm{true}}$, $R = \frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$, $Q = \frac{1}{4}\delta_{\mathrm{true}} +
\frac{3}{4}\delta_{\mathrm{false}}$, and $\alpha = p = q = 2$,
$$0 < D_2(P \Vert Q) < \frac{3}{2} D_4(P \Vert R) + D_3(R \Vert Q) < \infty.$$ -/
theorem exists_bool_renyiDiv_weakTriangle_strict :
    ∃ P Q R : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsProbabilityMeasure R ∧
      0 < renyiDiv (ENNReal.ofReal 2) P Q ∧
      renyiDiv (ENNReal.ofReal 2) P Q <
        ENNReal.ofReal ((2 - (2 : ℝ)⁻¹) / (2 - 1)) * renyiDiv (ENNReal.ofReal (2 * 2)) P R +
          renyiDiv (ENNReal.ofReal (2 * (2 - (2 : ℝ)⁻¹))) R Q ∧
      ENNReal.ofReal ((2 - (2 : ℝ)⁻¹) / (2 - 1)) * renyiDiv (ENNReal.ofReal (2 * 2)) P R +
          renyiDiv (ENNReal.ofReal (2 * (2 - (2 : ℝ)⁻¹))) R Q < ∞ := by
  let P : Measure Bool := Measure.dirac true
  let R : Measure Bool := boolBernoulli (1 / 2)
  let Q : Measure Bool := boolBernoulli (1 / 4)
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have hPQ : renyiDiv (ENNReal.ofReal 2) P Q = ENNReal.ofReal (Real.log 4) := by
    rw [renyiDiv_ofReal_dirac_true_boolBernoulli one_lt_two (by norm_num) (by norm_num),
      one_div, Real.log_inv, neg_neg]
  have hPR : renyiDiv (ENNReal.ofReal (2 * 2)) P R = ENNReal.ofReal (Real.log 2) := by
    rw [show (2 * 2 : ℝ) = 4 by norm_num,
      renyiDiv_ofReal_dirac_true_boolBernoulli (by norm_num) (by norm_num) (by norm_num),
      one_div, Real.log_inv, neg_neg]
  have hRQ : renyiDiv (ENNReal.ofReal (2 * (2 - (2 : ℝ)⁻¹))) R Q =
      ENNReal.ofReal (2⁻¹ * Real.log (20 / 9)) := by
    rw [show 2 * (2 - (2 : ℝ)⁻¹) = 3 by norm_num, renyiDiv_ofReal (by norm_num) (by norm_num),
      hellingerIntegral_boolBernoulli_of_one_lt (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have hval : (1 / 2 : ℝ) ^ (3 : ℝ) * (1 / 4 : ℝ) ^ (1 - (3 : ℝ)) +
        (1 - 1 / 2 : ℝ) ^ (3 : ℝ) * (1 - 1 / 4 : ℝ) ^ (1 - (3 : ℝ)) = 20 / 9 := by
      norm_num
    rw [hval, ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul, EReal.real_coe_toENNReal]
    congr 1
    norm_num
  have hRHS : ENNReal.ofReal ((2 - (2 : ℝ)⁻¹) / (2 - 1)) * renyiDiv (ENNReal.ofReal (2 * 2)) P R +
      renyiDiv (ENNReal.ofReal (2 * (2 - (2 : ℝ)⁻¹))) R Q =
      ENNReal.ofReal (2⁻¹ * Real.log (160 / 9)) := by
    rw [hPR, hRQ, show ((2 : ℝ) - (2 : ℝ)⁻¹) / (2 - 1) = 3 / 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
    congr 1
    have hlog8 : (3 : ℝ) * Real.log 2 = Real.log 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      norm_num
    calc
      3 / 2 * Real.log 2 + 2⁻¹ * Real.log (20 / 9)
          = 2⁻¹ * (3 * Real.log 2 + Real.log (20 / 9)) := by ring
      _ = 2⁻¹ * (Real.log 8 + Real.log (20 / 9)) := by rw [hlog8]
      _ = 2⁻¹ * Real.log (160 / 9) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
  refine ⟨P, Q, R, inferInstance, hQ, hR, ?_, ?_, ?_⟩
  · rw [hPQ, ENNReal.ofReal_pos]
    exact Real.log_pos (by norm_num)
  · rw [hPQ, hRHS,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    have hlog16 : Real.log 4 = 2⁻¹ * Real.log 16 := by
      have h16 : (16 : ℝ) = 4 ^ (2 : ℕ) := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      ring
    rw [hlog16]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  · rw [hRHS]
    exact ENNReal.ofReal_lt_top

end Witnesses

end PaperLib.InformationTheory
