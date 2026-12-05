/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Contractive Schur Tests and Endpoint Positive-Kernel Norms

Establishes Sinnamon's contractive Schur test ($1 < q \le p < \infty$) for nonnegative integral
kernels on $s$-finite measure spaces, exact endpoint operator-norm characterizations ($L^p \to L^1$
and $L^\infty \to L^q$), and concrete positive and hypothesis-sharpness witnesses:

1. **Sinnamon's contractive Schur test** (`1 < q ≤ p < ∞`): if $0 < u < \infty$ $\nu$-a.e. obeys
   $(\int_\alpha K(x, y) (\int_\beta K(x, z) u(z)\,d\nu(z))^{q - 1} d\mu(x))^{1 / (p - 1)} \le
   C_2 u(y)$ $\nu$-a.e., then $\|T_K g\|_{L^q(\mu)} \le C_2^{(p - 1)/q} \|u\|_{L^p(\nu)}^{(p - q)/q}
   \|g\|_{L^p(\nu)}$ (dropping $\|u\|_{L^p(\nu)}$ when $p = q$), with real Bochner counterparts.
2. **Endpoint positive-kernel norms**: Tonelli's theorem and $L^p$–$L^{p'}$ duality on
   $\sigma$-finite $\nu$ give $\|T_K\|_{L^p \to L^1} = \|y \mapsto \int_\alpha K(x, y)\,d\mu(x)
   \|_{L^{p'}(\nu)}$, while testing $g \equiv 1$ gives $\|T_K\|_{L^\infty \to L^q} =
   \|x \mapsto \int_\beta K(x, y)\,d\nu(y)\|_{L^q(\mu)}$.
3. **Witnesses**: a positive witness on $(\mathbb{R}, dx)$ at $(p, q) = (3, 2)$ with
   $u(y) = (1 + y^2)^{-1} \in L^3(\mathbb{R})$, and a unit-tile sharpness counterexample on
   $((0, \infty), dx) \times (\mathbb{N}, \mathrm{count})$ showing $\|u\|_{L^\infty(\nu)} \le 1$
   cannot replace $u \in L^p(\nu)$ when $1 < q < p < \infty$.

## Main declarations

* `MeasureTheory.lintegral_rpow_lintegral_mul_le_contractive_diag`,
  `MeasureTheory.lintegral_rpow_lintegral_mul_le_contractive`,
  `MeasureTheory.eLpNorm_lintegral_mul_le_contractive`,
  `MeasureTheory.eLpNorm_lintegral_mul_le_contractive_diag`,
  `MeasureTheory.memLp_lintegral_mul_contractive`: extended-real Sinnamon Schur tests.
* `MeasureTheory.ae_integrable_integral_mul_contractive`,
  `MeasureTheory.eLpNorm_integral_mul_le_contractive`,
  `MeasureTheory.memLp_integral_mul_contractive`: real-valued Bochner counterparts.
* `MeasureTheory.eLpNorm_lintegral_mul_one_le`,
  `MeasureTheory.col_eLpNorm_le_of_forall_lintegral_mul_one_le`,
  `MeasureTheory.iSup_eLpNorm_lintegral_mul_one_eq`,
  `MeasureTheory.eLpNorm_lintegral_mul_top_le`,
  `MeasureTheory.row_eLpNorm_le_of_lintegral_mul_top_le`,
  `MeasureTheory.iSup_eLpNorm_lintegral_mul_top_eq`: endpoint positive-kernel operator norms.
* `MeasureTheory.contractiveSchur_indicator_unitIcc_witness`,
  `MeasureTheory.not_contractiveSchur_of_bounded_weight_witness`: positive and sharpness witnesses.
-/

public section
noncomputable section

open Function
open scoped ENNReal NNReal

namespace MeasureTheory

section Helpers
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private theorem ae_aemeasurable_row [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
  (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ hx ↦
    (hK.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx.mono fun _ ↦ Eq.symm)

private theorem ae_aemeasurable_col [SFinite μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ K x y) μ :=
  (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν)
    (ν := μ)).quasiMeasurePreserving.ae hK.ae_eq_mk)).mono fun _ hy ↦
    (hK.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr (hy.mono fun _ ↦ Eq.symm)

private theorem aemeasurable_col_lintegral [SFinite μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : AEMeasurable (fun y ↦ ∫⁻ x, K x y ∂μ) ν :=
  (hK.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving).lintegral_prod_right'

private theorem eLpNorm_const_one_top_le (ν : Measure β) :
    eLpNorm (fun _ : β ↦ (1 : ℝ≥0∞)) ∞ ν ≤ 1 := by
  rw [eLpNorm_exponent_top aestronglyMeasurable_const]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ by simp)

private theorem eLpNorm_mul_const_ennreal_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (q c : ℝ≥0∞) : eLpNorm (fun x ↦ f x * c) q μ ≤ eLpNorm f q μ * c := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero (hf.mul_const c).aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top (hf.mul_const c).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with _ hx
    exact mul_le_mul_left (by simpa only [eNorm_eq_self] using hx) c
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hf.mul_const c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [show (fun x ↦ (f x * c) ^ q.toReal) = fun x ↦ f x ^ q.toReal * c ^ q.toReal from
      funext fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
    lintegral_mul_const'' _ (hf.pow_const q.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq_pos.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

private theorem one_lt_toReal {r : ℝ≥0∞} (hr1 : 1 < r) (hr : r ≠ ∞) : 1 < r.toReal := by
  simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr).2 hr1

private theorem contractive_rhs_lt_top {p q A U G : ℝ≥0∞} (hq : 1 < q) (hqp : q ≤ p)
    (hp_top : p ≠ ∞) (hA : A ≠ ∞) (hU : U ≠ ∞) (hG : G < ∞) :
    A ^ ((p.toReal - 1) / q.toReal) * U ^ ((p.toReal - q.toReal) / q.toReal) * G < ∞ := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hq).ne' (hqp.trans_lt hp_top.lt_top).ne
  have hp_gt : 1 < p.toReal := one_lt_toReal (hq.trans_le hqp) hp_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (sub_pos.2 hp_gt).le hq_pos.le) hA)
    (ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hp_top hqp)) hq_pos.le) hU)) hG
end Helpers

/-! ### Section 1: Extended-real Sinnamon contractive Schur test (`1 < q ≤ p < ∞`) -/

section ENNRealContractiveSchur
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

private theorem sinnamon_kernel_split {a b c : ℝ≥0∞} {q q' : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hconj : q'⁻¹ + q⁻¹ = 1) (hc0 : 0 < c) (hctop : c ≠ ∞) :
    a * b = (a ^ (1 / q') * c ^ (1 / q')) * (a ^ (1 / q) * b * c⁻¹ ^ (1 / q')) := by
  have ha : a ^ (1 / q') * a ^ (1 / q) = a := by
    rw [one_div, one_div, ← ENNReal.rpow_add_of_nonneg q'⁻¹ q⁻¹ (inv_nonneg.2 hq'.le)
      (inv_nonneg.2 hq.le), hconj, ENNReal.rpow_one]
  have hc : c ^ (1 / q') * c⁻¹ ^ (1 / q') = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq'.le),
      ENNReal.mul_inv_cancel hc0.ne' hctop, ENNReal.one_rpow]
  calc a * b = (a ^ (1 / q') * a ^ (1 / q)) * b * (c ^ (1 / q') * c⁻¹ ^ (1 / q')) := by
        rw [ha, hc, mul_one]
    _ = (a ^ (1 / q') * c ^ (1 / q')) * (a ^ (1 / q) * b * c⁻¹ ^ (1 / q')) := by ring

private theorem rpow_sub_one_mul_inv_rpow_sub_one {c : ℝ≥0∞} {p q : ℝ}
    (hq : 1 < q) (hqp : q ≤ p) (hc0 : 0 < c) (hctop : c ≠ ∞) :
    c ^ (p - 1) * c⁻¹ ^ (q - 1) = c ^ (p - q) := by
  have hq1 : 0 ≤ q - 1 := (sub_pos.2 hq).le
  rw [← sub_add_sub_cancel p q 1, ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hqp) hq1, mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ hq1, ENNReal.mul_inv_cancel hc0.ne' hctop, ENNReal.one_rpow,
    mul_one]

private theorem lintegral_rpow_lintegral_mul_le_sinnamon_aux
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p q : ℝ} (hq : 1 < q)
    (hqp : q ≤ p) {u : β → ℝ≥0∞} (hu : AEMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    (hu_top : ∀ᵐ y ∂ν, u y ≠ ∞) {C₂ : ℝ≥0∞}
    (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (q - 1) ∂μ) ^ (1 / (p - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ ≤ C₂ ^ (p - 1) * ∫⁻ y, u y ^ (p - q) * g y ^ q ∂ν := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.2 (hq.trans_le hqp)
  set q' : ℝ := Real.conjExponent q
  have hq_conj : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  have hq'0 : 0 < q' := hq_conj.symm.pos
  have hq_div : (1 / q') * q = q - 1 := by
    rw [one_div, eq_sub_of_add_eq hq_conj.symm.inv_add_inv_eq_one, sub_mul, one_mul,
      inv_mul_cancel₀ hq0.ne']
  set U : α → ℝ≥0∞ := fun x ↦ ∫⁻ z, K x z * u z ∂ν
  have hU_meas : AEMeasurable U μ := (hK.mul hu.comp_snd).lintegral_prod_right'
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, K x y * g y ∂ν) ^ q ≤
      ∫⁻ y, (K x y * U x ^ (q - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂ν := by
    filter_upwards [ae_aemeasurable_row hK] with x hKx
    have hsplit : (fun y ↦ K x y * g y) =ᵐ[ν] fun y ↦ (K x y ^ (1 / q') * u y ^ (1 / q')) *
        (K x y ^ (1 / q) * g y * (u y)⁻¹ ^ (1 / q')) := by
      filter_upwards [hu_pos, hu_top] with y hy0 hytop
      exact sinnamon_kernel_split hq0 hq'0 hq_conj.symm.inv_add_inv_eq_one hy0 hytop
    have hHolder : ∫⁻ y, K x y * g y ∂ν ≤
        (∫⁻ y, (K x y ^ (1 / q') * u y ^ (1 / q')) ^ q' ∂ν) ^ (1 / q') *
          (∫⁻ y, (K x y ^ (1 / q) * g y * (u y)⁻¹ ^ (1 / q')) ^ q ∂ν) ^ (1 / q) := by
      rw [lintegral_congr_ae hsplit]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq_conj.symm
        ((hKx.pow_const _).mul (hu.pow_const _))
        (((hKx.pow_const _).mul hg).mul (hu.inv.pow_const _))
    have hterm1 : (∫⁻ y, (K x y ^ (1 / q') * u y ^ (1 / q')) ^ q' ∂ν) = U x :=
      lintegral_congr fun _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq'0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    have hterm2 : ∫⁻ y, (K x y ^ (1 / q) * g y * (u y)⁻¹ ^ (1 / q')) ^ q ∂ν =
        ∫⁻ y, K x y * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂ν :=
      lintegral_congr fun _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          hq_div, mul_assoc]
    have hsub_meas : AEMeasurable (fun y ↦ K x y * (g y ^ q * (u y)⁻¹ ^ (q - 1))) ν :=
      hKx.mul ((hg.pow_const q).mul (hu.inv.pow_const (q - 1)))
    calc (∫⁻ y, K x y * g y ∂ν) ^ q
        ≤ (U x ^ (1 / q') * (∫⁻ y, K x y * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂ν) ^ (1 / q)) ^ q := by
          rw [← hterm1, ← hterm2]; exact ENNReal.rpow_le_rpow hHolder hq0.le
      _ = U x ^ (q - 1) * ∫⁻ y, K x y * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            hq_div, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ = ∫⁻ y, (K x y * U x ^ (q - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂ν :=
          (lintegral_const_mul'' _ hsub_meas).symm.trans (lintegral_congr fun _ ↦ by ring)
  have hjoint : AEMeasurable (uncurry fun x y ↦
      (K x y * U x ^ (q - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1))) (μ.prod ν) :=
    (hK.mul (hU_meas.pow_const (q - 1)).comp_fst).mul
      (((hg.pow_const q).mul (hu.inv.pow_const (q - 1))).comp_snd)
  have hcol_le : ∀ᵐ y ∂ν,
      ∫⁻ x, (K x y * U x ^ (q - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂μ ≤
        C₂ ^ (p - 1) * (u y ^ (p - q) * g y ^ q) := by
    filter_upwards [hu_bound, ae_aemeasurable_col hK, hu_pos, hu_top] with y hy_bound hKy hy0 hytop
    have hx_int : ∫⁻ x, K x y * U x ^ (q - 1) ∂μ ≤ C₂ ^ (p - 1) * u y ^ (p - 1) := by
      calc ∫⁻ x, K x y * U x ^ (q - 1) ∂μ
          = ((∫⁻ x, K x y * U x ^ (q - 1) ∂μ) ^ (1 / (p - 1))) ^ (p - 1) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
        _ ≤ C₂ ^ (p - 1) * u y ^ (p - 1) :=
            (ENNReal.rpow_le_rpow hy_bound hp1.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp1.le)
    calc ∫⁻ x, (K x y * U x ^ (q - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) ∂μ
        = (∫⁻ x, K x y * U x ^ (q - 1) ∂μ) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) :=
          lintegral_mul_const'' _ (hKy.mul (hU_meas.pow_const (q - 1)))
      _ ≤ (C₂ ^ (p - 1) * u y ^ (p - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) :=
          mul_le_mul_left hx_int _
      _ = C₂ ^ (p - 1) * (u y ^ (p - q) * g y ^ q) := by
          rw [show (C₂ ^ (p - 1) * u y ^ (p - 1)) * (g y ^ q * (u y)⁻¹ ^ (q - 1)) =
            C₂ ^ (p - 1) * ((u y ^ (p - 1) * (u y)⁻¹ ^ (q - 1)) * g y ^ q) by ring,
            rpow_sub_one_mul_inv_rpow_sub_one hq hqp hy0 hytop]
  exact (lintegral_mono_ae hrow).trans <| (lintegral_lintegral_swap hjoint).trans_le <|
    (lintegral_mono_ae hcol_le).trans_eq <|
      lintegral_const_mul'' _ ((hu.pow_const (p - q)).mul (hg.pow_const q))

/-- **Sinnamon's diagonal Schur test** (`p = q`, `1 < p`) in extended reals (`ℝ≥0∞`), without
assuming `∫⁻ y, u y ^ p ∂ν < ∞`. -/
theorem lintegral_rpow_lintegral_mul_le_contractive_diag
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p : ℝ} (hp : 1 < p)
    {u : β → ℝ≥0∞} (hu : AEMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y) (hu_top : ∀ᵐ y ∂ν, u y ≠ ∞)
    {C₂ : ℝ≥0∞} (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (p - 1) ∂μ) ^ (1 / (p - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      C₂ ^ ((p - 1) / p) * (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have haux := lintegral_rpow_lintegral_mul_le_sinnamon_aux hK hp le_rfl hu hu_pos hu_top
    hu_bound hg
  simp only [sub_self, ENNReal.rpow_zero, one_mul] at haux
  exact (ENNReal.rpow_le_rpow haux (one_div_nonneg.2 hp0.le)).trans_eq <| by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul, mul_one_div]

/-- **Sinnamon's contractive Schur test** (`1 < q ≤ p`) in extended reals (`ℝ≥0∞`). -/
theorem lintegral_rpow_lintegral_mul_le_contractive
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p q : ℝ} (hq : 1 < q)
    (hqp : q ≤ p) {u : β → ℝ≥0∞} (hu : AEMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    (hu_top : ∀ᵐ y ∂ν, u y ≠ ∞) {C₂ : ℝ≥0∞} (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (q - 1) ∂μ) ^ (1 / (p - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      C₂ ^ ((p - 1) / q) * (∫⁻ y, u y ^ p ∂ν) ^ ((p - q) / (p * q)) *
        (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) := by
  rcases hqp.eq_or_lt with rfl | hqp_lt
  · simp only [sub_self, zero_div, ENNReal.rpow_zero, mul_one]
    exact lintegral_rpow_lintegral_mul_le_contractive_diag hK hq hu hu_pos hu_top hu_bound hg
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans hqp_lt
  have hpq_pos : 0 < p - q := sub_pos.2 hqp_lt
  have hr_conj : (p / (p - q)).HolderConjugate (p / q) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hpq_pos).2 (sub_lt_self p hq0), by field_simp; ring⟩
  have haux := lintegral_rpow_lintegral_mul_le_sinnamon_aux hK hq hqp hu hu_pos hu_top hu_bound hg
  have hHolder : ∫⁻ y, u y ^ (p - q) * g y ^ q ∂ν ≤
      (∫⁻ y, u y ^ p ∂ν) ^ ((p - q) / p) * (∫⁻ y, g y ^ p ∂ν) ^ (q / p) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_conj (hu.pow_const (p - q)) (hg.pow_const q)
    have hu_eq : (∫⁻ y, (u y ^ (p - q)) ^ (p / (p - q)) ∂ν) = ∫⁻ y, u y ^ p ∂ν :=
      lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hpq_pos.ne']
    have hg_eq : (∫⁻ y, (g y ^ q) ^ (p / q) ∂ν) = ∫⁻ y, g y ^ p ∂ν :=
      lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
    simpa only [Pi.mul_apply, hu_eq, hg_eq, one_div_div] using h
  refine (ENNReal.rpow_le_rpow (haux.trans (mul_le_mul_right hHolder _))
    (one_div_nonneg.2 hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div,
    show ((p - q) / p) * (1 / q) = (p - q) / (p * q) by field_simp,
    show (q / p) * (1 / q) = 1 / p by field_simp, mul_assoc]

/-- **Sinnamon's contractive Schur test** in `eLpNorm` form for `1 < q ≤ p < ∞`. -/
theorem eLpNorm_lintegral_mul_le_contractive
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p q : ℝ≥0∞} (hq : 1 < q)
    (hqp : q ≤ p) (hp_top : p ≠ ∞) {u : β → ℝ≥0∞} (hu : AEMeasurable u ν)
    (hu_pos : ∀ᵐ y ∂ν, 0 < u y) (hu_top : ∀ᵐ y ∂ν, u y ≠ ∞) {C₂ : ℝ≥0∞}
    (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ ≤
      C₂ ^ ((p.toReal - 1) / q.toReal) * eLpNorm u p ν ^ ((p.toReal - q.toReal) / q.toReal) *
        eLpNorm g p ν := by
  have hq_top : q ≠ ∞ := (hqp.trans_lt hp_top.lt_top).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans (hq.trans_le hqp)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, K x y * g y ∂ν) μ :=
    (hK.mul hg.comp_snd).lintegral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [← ENNReal.rpow_mul, show (1 / p.toReal) * ((p.toReal - q.toReal) / q.toReal) =
    (p.toReal - q.toReal) / (p.toReal * q.toReal) by field_simp]
  exact lintegral_rpow_lintegral_mul_le_contractive hK (one_lt_toReal hq hq_top)
    (ENNReal.toReal_mono hp_top hqp) hu hu_pos hu_top hu_bound hg

/-- **Sinnamon's diagonal Schur test** (`p = q`, `1 < p < ∞`) in `eLpNorm` form without assuming
`u ∈ L^p(ν)`. -/
theorem eLpNorm_lintegral_mul_le_contractive_diag
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : β → ℝ≥0∞} (hu : AEMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    (hu_top : ∀ᵐ y ∂ν, u y ≠ ∞) {C₂ : ℝ≥0∞}
    (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (p.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) p μ ≤
      C₂ ^ ((p.toReal - 1) / p.toReal) * eLpNorm g p ν := by
  simpa only [sub_self, zero_div, ENNReal.rpow_zero, mul_one] using
    eLpNorm_lintegral_mul_le_contractive hK hp le_rfl hp_top hu hu_pos hu_top hu_bound hg

/-- **Sinnamon's contractive Schur test** as `MemLp` membership when `u, g ∈ L^p(ν)` and
`C₂ : ℝ≥0` is finite. -/
theorem memLp_lintegral_mul_contractive
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p q : ℝ≥0∞} (hq : 1 < q)
    (hqp : q ≤ p) (hp_top : p ≠ ∞) {u : β → ℝ≥0∞} (hu : MemLp u p ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    {C₂ : ℝ≥0} (hu_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ≥0∞} (hg : MemLp g p ν) : MemLp (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ := by
  have hu_top : ∀ᵐ y ∂ν, u y ≠ ∞ := (hu.ae_enorm_lt_top (zero_lt_one.trans (hq.trans_le hqp)).ne'
    ).mono fun _ hy ↦ by simpa only [eNorm_eq_self] using hy.ne
  exact memLp_iff.2 <| (eLpNorm_lintegral_mul_le_contractive hK hq hqp hp_top
    hu.aestronglyMeasurable.aemeasurable hu_pos hu_top hu_bound
    hg.aestronglyMeasurable.aemeasurable).trans_lt <|
    contractive_rhs_lt_top hq hqp hp_top ENNReal.coe_ne_top hu.eLpNorm_lt_top.ne hg.eLpNorm_lt_top

end ENNRealContractiveSchur

/-! ### Section 2: Real-valued Bochner Sinnamon contractive Schur test -/
section RealContractiveSchur
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
private theorem eLpNorm_lintegral_ofReal_mul_le_contractive
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2) {p q : ℝ≥0∞} (hq : 1 < q) (hqp : q ≤ p)
    (hp_top : p ≠ ∞) {u : β → ℝ} (hu : AEStronglyMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hu_inner_int : ∀ᵐ x ∂μ, Integrable (fun z ↦ K x z * u z) ν)
    (hu_outer_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1)) μ)
    (hu_bound : ∀ᵐ y ∂ν,
      (∫ x, K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν) q μ ≤
      ENNReal.ofReal C₂ ^ ((p.toReal - 1) / q.toReal) *
        eLpNorm u p ν ^ ((p.toReal - q.toReal) / q.toReal) * eLpNorm g p ν := by
  have hq_real : 1 < q.toReal := one_lt_toReal hq (hqp.trans_lt hp_top.lt_top).ne
  have hp_real : 1 < p.toReal := hq_real.trans_le (ENNReal.toReal_mono hp_top hqp)
  have hK_col_nn : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ K x y := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hK_nn)
  have hu_nn : ∀ᵐ z ∂ν, 0 ≤ u z := hu_pos.mono fun _ hz ↦ hz.le
  have hinner_eq : ∀ᵐ x ∂μ, 0 ≤ ∫ z, K x z * u z ∂ν ∧
      ∫⁻ z, ENNReal.ofReal (K x z) * ENNReal.ofReal (u z) ∂ν =
        ENNReal.ofReal (∫ z, K x z * u z ∂ν) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK_nn, hu_inner_int] with x hxK hx_int
    have hprod_nn : ∀ᵐ z ∂ν, 0 ≤ K x z * u z := by
      filter_upwards [hxK, hu_nn] with z hzK hzu using mul_nonneg hzK hzu
    exact ⟨integral_nonneg_of_ae hprod_nn, ofReal_integral_eq_lintegral_ofReal hx_int hprod_nn ▸
      lintegral_congr_ae (hxK.mono fun _ hzK ↦ (ENNReal.ofReal_mul hzK).symm)⟩
  have hu_bound_enn : ∀ᵐ y ∂ν,
      (∫⁻ x, ENNReal.ofReal (K x y) *
        (∫⁻ z, ENNReal.ofReal (K x z) * ENNReal.ofReal (u z) ∂ν) ^ (q.toReal - 1) ∂μ) ^
        (1 / (p.toReal - 1)) ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (u y) := by
    filter_upwards [hK_col_nn, hu_outer_int, hu_bound] with y hyK hy_int hy_le
    have houter_nn : ∀ᵐ x ∂μ, 0 ≤ K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) := by
      filter_upwards [hyK, hinner_eq] with x hxK hx_in
      exact mul_nonneg hxK (Real.rpow_nonneg hx_in.1 _)
    have hlhs : ∫⁻ x, ENNReal.ofReal (K x y) *
        (∫⁻ z, ENNReal.ofReal (K x z) * ENNReal.ofReal (u z) ∂ν) ^ (q.toReal - 1) ∂μ =
        ENNReal.ofReal (∫ x, K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hy_int houter_nn]
      refine lintegral_congr_ae ?_
      filter_upwards [hyK, hinner_eq] with x hxK hx_in
      rw [hx_in.2, ENNReal.ofReal_rpow_of_nonneg hx_in.1 (sub_pos.2 hq_real).le,
        ← ENNReal.ofReal_mul hxK]
    rw [hlhs, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae houter_nn)
      (one_div_nonneg.2 (sub_pos.2 hp_real).le), ← ENNReal.ofReal_mul hC₂]
    exact ENNReal.ofReal_le_ofReal hy_le
  have hu_norm_eq : eLpNorm (fun y ↦ ENNReal.ofReal (u y)) p ν = eLpNorm u p ν := by
    rw [eLpNorm_congr_ae (hu_nn.mono fun _ hy ↦ (Real.eNorm_of_nonneg hy).symm), eLpNorm_eNorm _ hu]
  simpa only [hu_norm_eq, eLpNorm_eNorm _ hg] using
    eLpNorm_lintegral_mul_le_contractive (K := fun x y ↦ ENNReal.ofReal (K x y))
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hK).aemeasurable hq hqp hp_top
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hu).aemeasurable
      (hu_pos.mono fun _ hy ↦ ENNReal.ofReal_pos.2 hy) (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
      hu_bound_enn hg.eNorm

/-- **Sinnamon's contractive Schur test** (real-valued fiberwise integrability): under the real
contractive Schur hypotheses with `u, g ∈ L^p(ν)`, `y ↦ K x y * g y` is Bochner `ν`-integrable
for `μ`-almost every `x`. -/
theorem ae_integrable_integral_mul_contractive
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2) {p q : ℝ≥0∞} (hq : 1 < q) (hqp : q ≤ p)
    (hp_top : p ≠ ∞) {u : β → ℝ} (hu : MemLp u p ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hu_inner_int : ∀ᵐ x ∂μ, Integrable (fun z ↦ K x z * u z) ν)
    (hu_outer_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1)) μ)
    (hu_bound : ∀ᵐ y ∂ν,
      (∫ x, K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ} (hg : MemLp g p ν) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * g y) ν := by
  have hmem_dom : MemLp (fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν) q μ :=
    memLp_iff.2 <| (eLpNorm_lintegral_ofReal_mul_le_contractive hK hK_nn hq hqp hp_top
      hu.aestronglyMeasurable hu_pos hC₂ hu_inner_int hu_outer_int hu_bound
      hg.aestronglyMeasurable).trans_lt <| contractive_rhs_lt_top hq hqp hp_top
      ENNReal.ofReal_ne_top hu.eLpNorm_lt_top.ne hg.eLpNorm_lt_top
  have hprod_meas : AEStronglyMeasurable (uncurry fun x y ↦ K x y * g y) (μ.prod ν) :=
    hK.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  filter_upwards [MemLp.ae_enorm_lt_top hmem_dom (zero_lt_one.trans hq).ne',
    hprod_meas.prodMk_left, Measure.ae_ae_of_ae_prod hK_nn] with x hx_fin hx_meas hx_nn
  refine ⟨hx_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ y, ‖K x y * g y‖ₑ ∂ν = ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν :=
    lintegral_congr_ae (hx_nn.mono fun y hy ↦ by
      dsimp only; rw [eNorm_mul, Real.eNorm_of_nonneg hy])
  rw [heq]; simpa only [eNorm_eq_self] using hx_fin

/-- **Sinnamon's contractive Schur test** (real-valued Bochner `eLpNorm` bound). -/
theorem eLpNorm_integral_mul_le_contractive
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2) {p q : ℝ≥0∞} (hq : 1 < q) (hqp : q ≤ p)
    (hp_top : p ≠ ∞) {u : β → ℝ} (hu : AEStronglyMeasurable u ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hu_inner_int : ∀ᵐ x ∂μ, Integrable (fun z ↦ K x z * u z) ν)
    (hu_outer_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1)) μ)
    (hu_bound : ∀ᵐ y ∂ν,
      (∫ x, K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ ∫ y, K x y * g y ∂ν) q μ ≤
      ENNReal.ofReal (C₂ ^ ((p.toReal - 1) / q.toReal)) *
        eLpNorm u p ν ^ ((p.toReal - q.toReal) / q.toReal) * eLpNorm g p ν := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hq).ne' (hqp.trans_lt hp_top.lt_top).ne
  have hbound := eLpNorm_lintegral_ofReal_mul_le_contractive hK hK_nn hq hqp hp_top hu hu_pos hC₂
    hu_inner_int hu_outer_int hu_bound hg
  have hprod_meas : AEStronglyMeasurable (uncurry fun x y ↦ K x y * g y) (μ.prod ν) :=
    hK.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (eLpNorm_mono_eNorm_ae hprod_meas.integral_prod_right' ?_).trans (hbound.trans_eq <| by
    rw [ENNReal.ofReal_rpow_of_nonneg hC₂
      (div_nonneg (sub_pos.2 (one_lt_toReal (hq.trans_le hqp) hp_top)).le hq_pos.le)])
  filter_upwards [Measure.ae_ae_of_ae_prod hK_nn] with x hx_nn
  rw [eNorm_eq_self]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq <| lintegral_congr_ae
    (hx_nn.mono fun y hy ↦ by dsimp only [uncurry]; rw [eNorm_mul, Real.eNorm_of_nonneg hy])

/-- **Sinnamon's contractive Schur test** (real-valued Bochner `MemLp` conclusion). -/
theorem memLp_integral_mul_contractive
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2) {p q : ℝ≥0∞} (hq : 1 < q) (hqp : q ≤ p)
    (hp_top : p ≠ ∞) {u : β → ℝ} (hu : MemLp u p ν) (hu_pos : ∀ᵐ y ∂ν, 0 < u y)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hu_inner_int : ∀ᵐ x ∂μ, Integrable (fun z ↦ K x z * u z) ν)
    (hu_outer_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1)) μ)
    (hu_bound : ∀ᵐ y ∂ν,
      (∫ x, K x y * (∫ z, K x z * u z ∂ν) ^ (q.toReal - 1) ∂μ) ^ (1 / (p.toReal - 1)) ≤ C₂ * u y)
    {g : β → ℝ} (hg : MemLp g p ν) : MemLp (fun x ↦ ∫ y, K x y * g y ∂ν) q μ :=
  memLp_iff.2 <| (eLpNorm_integral_mul_le_contractive hK hK_nn hq hqp hp_top
    hu.aestronglyMeasurable hu_pos hC₂ hu_inner_int hu_outer_int hu_bound
    hg.aestronglyMeasurable).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hp_top hqp))
        (ENNReal.toReal_pos (zero_lt_one.trans hq).ne' (hqp.trans_lt hp_top.lt_top).ne).le)
      hu.eLpNorm_lt_top.ne)) hg.eLpNorm_lt_top
end RealContractiveSchur

/-! ### Section 3: Endpoint positive-kernel operator norms (`L^p → L^1` and `L^∞ → L^q`) -/
section EndpointNorms
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
private theorem eLpNorm_one_lintegral_mul_eq [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) 1 μ = ∫⁻ y, (∫⁻ x, K x y ∂μ) * g y ∂ν := by
  have hjoint : AEMeasurable (uncurry fun x y ↦ K x y * g y) (μ.prod ν) := hK.mul hg.comp_snd
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, K x y * g y ∂ν) μ := hjoint.lintegral_prod_right'
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [lintegral_lintegral_swap hjoint]
  exact lintegral_congr_ae ((ae_aemeasurable_col hK).mono fun _ hKy ↦ lintegral_mul_const'' _ hKy)

/-- **Endpoint `L^p(ν) → L^1(μ)` upper bound** for nonnegative kernels on `s`-finite spaces. -/
theorem eLpNorm_lintegral_mul_one_le [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' : ℝ≥0∞} [hp : p.HolderConjugate p'] {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) 1 μ ≤
      eLpNorm (fun y ↦ ∫⁻ x, K x y ∂μ) p' ν * eLpNorm g p ν := by
  have hp' : p'.HolderConjugate p := hp.symm
  have hprod := ((aemeasurable_col_lintegral hK).mul hg).aestronglyMeasurable
  rw [eLpNorm_one_lintegral_mul_eq hK hg, show (∫⁻ y, (∫⁻ x, K x y ∂μ) * g y ∂ν) =
    eLpNorm ((fun y ↦ ∫⁻ x, K x y ∂μ) * g) 1 ν by
      rw [eLpNorm_one_eq_lintegral_eNorm hprod]; simp only [Pi.mul_apply, eNorm_eq_self]]
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos zero_lt_one

private theorem eLpNorm_le_of_forall_lintegral_mul_le_of_ne_top [SigmaFinite ν]
    {M : β → ℝ≥0∞} (hM : Measurable M) {p p' : ℝ≥0∞} (hp_top : p ≠ ∞) (hp'_top : p' ≠ ∞)
    [hp : p.HolderConjugate p'] {C : ℝ≥0∞}
    (hC : ∀ g : β → ℝ≥0∞, Measurable g → eLpNorm g p ν < ∞ →
      ∫⁻ y, M y * g y ∂ν ≤ C * eLpNorm g p ν) : eLpNorm M p' ν ≤ C := by
  have hs_conj : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
  set s := p.toReal; set r := p'.toReal
  have hr0 : 0 < r := zero_lt_one.trans hs_conj.symm.lt
  have hr_sub : 0 < r - 1 := sub_pos.2 hs_conj.symm.lt
  have hrs_div : r / s = r - 1 := by
    rw [div_eq_mul_inv, eq_sub_of_add_eq hs_conj.inv_add_inv_eq_one, mul_sub, mul_one,
      mul_inv_cancel₀ hr0.ne']
  have hrs : (r - 1) * s = r := by rw [← hrs_div, div_mul_cancel₀ _ hs_conj.pos.ne']
  set u : ℕ → β → ℝ≥0∞ := fun N ↦ (spanningSets ν N).indicator (fun y ↦ min (M y) (N : ℝ≥0∞))
  have hu_meas : ∀ N, Measurable (u N) := fun N ↦
    (hM.min measurable_const).indicator (measurableSet_spanningSets ν N)
  have hu_mono : Monotone u := fun m n hmn y ↦ by
    by_cases hym : y ∈ spanningSets ν m
    · simp only [u, Set.indicator_of_mem hym,
        Set.indicator_of_mem (monotone_spanningSets ν hmn hym)]
      exact min_le_min_left _ (Nat.cast_le.2 hmn)
    · simp only [u, Set.indicator_of_notMem hym, zero_le]
  have hu_le_M : ∀ N y, u N y ≤ M y := fun N y ↦
    (Set.indicator_le_self' (fun _ _ ↦ zero_le) y).trans (min_le_left _ _)
  have hu_iSup : (fun y ↦ ⨆ N, u N y) = M := funext fun y ↦
    le_antisymm (iSup_le fun N ↦ hu_le_M N y) <| forall_lt_iff_le.1 fun c hc ↦ by
      obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν ▸ Set.mem_univ y)
      obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      refine lt_of_lt_of_le ?_ (le_iSup (fun k ↦ u k y) (max N₀ N₁))
      simp only [u, Set.indicator_of_mem (monotone_spanningSets ν (le_max_left _ _) hN₀),
        lt_inf_iff]
      exact ⟨hc, hN₁.trans_le (Nat.cast_le.2 (le_max_right N₀ N₁))⟩
  rw [← hu_iSup, eLpNorm_iSup_eq_iSup_eLpNorm (fun N ↦ (hu_meas N).aemeasurable)
    (.of_forall fun y _ _ hmn ↦ hu_mono hmn y)]
  refine iSup_le fun N ↦ ?_
  set X := eLpNorm (u N) p' ν
  have hX_lt : X < ∞ := by
    have hdom : eLpNorm (u N) p' ν ≤
        eLpNorm ((spanningSets ν N).indicator (fun _ ↦ (N : ℝ≥0∞))) p' ν :=
      eLpNorm_mono_eNorm (hu_meas N).aestronglyMeasurable fun y ↦ by
        by_cases hy : y ∈ spanningSets ν N <;> simp [u, hy]
    rw [eLpNorm_indicator_const (measurableSet_spanningSets ν N).nullMeasurableSet
      hp.symm.ne_zero hp'_top] at hdom
    simp only [eNorm_eq_self] at hdom
    exact hdom.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (one_div_nonneg.2 hr0.le) (measure_spanningSets_lt_top ν N).ne))
  set g : β → ℝ≥0∞ := fun y ↦ u N y ^ (r - 1)
  have hg_meas : Measurable g := (hu_meas N).pow_const (r - 1)
  have hXr_eq : ∫⁻ y, u N y ^ r ∂ν = X ^ r := by
    rw [show X = (∫⁻ y, ‖u N y‖ₑ ^ r ∂ν) ^ (1 / r) from eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp.symm.ne_zero hp'_top (hu_meas N).aestronglyMeasurable]
    simp only [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hg_norm : eLpNorm g p ν = X ^ (r - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne_zero hp_top hg_meas.aestronglyMeasurable]
    simp only [g, eNorm_eq_self, ← ENNReal.rpow_mul]
    rw [show (∫⁻ y, u N y ^ ((r - 1) * s) ∂ν) = X ^ r by simp_rw [hrs]; exact hXr_eq,
      ← ENNReal.rpow_mul, mul_one_div, hrs_div]
  refine ENNReal.le_of_rpow_le_mul_rpow_sub_one (r := r) hX_lt.ne ?_
  calc X ^ r = ∫⁻ y, u N y * g y ∂ν := hXr_eq.symm.trans <| lintegral_congr fun y ↦ by
        simp only [g]; conv_lhs => rw [show r = 1 + (r - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr_sub.le, ENNReal.rpow_one]
    _ ≤ ∫⁻ y, M y * g y ∂ν := lintegral_mono fun y ↦ mul_le_mul_left (hu_le_M N y) _
    _ ≤ C * X ^ (r - 1) := (hC g hg_meas (hg_norm ▸ ENNReal.rpow_lt_top_of_nonneg hr_sub.le
        hX_lt.ne)).trans_eq (by rw [hg_norm])

/-- **Endpoint `L^p(ν) → L^1(μ)` converse bound** on `s`-finite `μ` and `σ`-finite `ν`. -/
theorem col_eLpNorm_le_of_forall_lintegral_mul_one_le [SFinite μ] [SigmaFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' : ℝ≥0∞} [hp : p.HolderConjugate p'] {C : ℝ≥0∞}
    (hC : ∀ g : β → ℝ≥0∞, Measurable g → eLpNorm g p ν < ∞ →
      eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) 1 μ ≤ C * eLpNorm g p ν) :
    eLpNorm (fun y ↦ ∫⁻ x, K x y ∂μ) p' ν ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC_top
  · exact le_top
  have hM : AEMeasurable (fun y ↦ ∫⁻ x, K x y ∂μ) ν := aemeasurable_col_lintegral hK
  set M₀ : β → ℝ≥0∞ := hM.mk _
  have hM₀_meas : Measurable M₀ := hM.measurable_mk
  have hM_ae : (fun y ↦ ∫⁻ x, K x y ∂μ) =ᵐ[ν] M₀ := hM.ae_eq_mk
  have hpair : ∀ g : β → ℝ≥0∞, Measurable g → eLpNorm g p ν < ∞ →
      ∫⁻ y, M₀ y * g y ∂ν ≤ C * eLpNorm g p ν := fun g hg hg_lt ↦ by
    have hcongr : ∫⁻ y, M₀ y * g y ∂ν = ∫⁻ y, (∫⁻ x, K x y ∂μ) * g y ∂ν :=
      lintegral_congr_ae (hM_ae.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    rw [hcongr, ← eLpNorm_one_lintegral_mul_eq hK hg.aemeasurable]
    exact hC g hg hg_lt
  rw [eLpNorm_congr_ae hM_ae]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : p' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p').1 rfl
    rw [eLpNorm_one_eq_lintegral_eNorm hM₀_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    calc ∫⁻ y, M₀ y ∂ν = ∫⁻ y, M₀ y * 1 ∂ν := by simp only [mul_one]
      _ ≤ C * eLpNorm (fun _ : β ↦ (1 : ℝ≥0∞)) ∞ ν :=
          hpair _ measurable_const ((eLpNorm_const_one_top_le ν).trans_lt ENNReal.one_lt_top)
      _ ≤ C := (mul_le_mul_right (eLpNorm_const_one_top_le ν) C).trans_eq (mul_one C)
  rcases eq_or_ne p' ∞ with rfl | hp'_top
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    have hae : M₀ ≤ᵐ[ν] fun _ ↦ C :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hM₀_meas.aemeasurable fun s hs hνs ↦ by
        set g : β → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
        have hg_meas : Measurable g := measurable_const.indicator hs
        have hg_norm : eLpNorm g 1 ν = ν s := by
          rw [eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable]
          simp only [g, eNorm_eq_self, lintegral_indicator_const hs, one_mul]
        calc ∫⁻ y in s, M₀ y ∂ν = ∫⁻ y, M₀ y * g y ∂ν := by
              rw [← lintegral_indicator hs]
              exact lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [g, hy]
          _ ≤ ∫⁻ _ in s, C ∂ν :=
              (hpair g hg_meas (hg_norm ▸ hνs)).trans_eq (by rw [hg_norm, setLIntegral_const])
    rw [eLpNorm_exponent_top hM₀_meas.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ hy ↦ by simpa using hy)
  exact eLpNorm_le_of_forall_lintegral_mul_le_of_ne_top hM₀_meas hp_top hp'_top hpair

/-- **Exact `L^p(ν) → L^1(μ)` operator supremum** of a nonnegative integral kernel. -/
theorem iSup_eLpNorm_lintegral_mul_one_eq [SFinite μ] [SigmaFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' : ℝ≥0∞} [hp : p.HolderConjugate p'] :
    (⨆ (g : β → ℝ≥0∞) (_ : AEMeasurable g ν) (_ : eLpNorm g p ν ≤ 1),
      eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) 1 μ) =
      eLpNorm (fun y ↦ ∫⁻ x, K x y ∂μ) p' ν := by
  set S := ⨆ (g : β → ℝ≥0∞) (_ : AEMeasurable g ν) (_ : eLpNorm g p ν ≤ 1),
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) 1 μ
  refine le_antisymm (iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hg1 ↦
    (eLpNorm_lintegral_mul_one_le (p := p) (p' := p') hK hg).trans
      ((mul_le_mul_right hg1 _).trans_eq (mul_one _))) ?_
  refine col_eLpNorm_le_of_forall_lintegral_mul_one_le (p := p) (p' := p') hK fun g hg hg_lt ↦ ?_
  rcases eq_or_ne (eLpNorm g p ν) 0 with hg0 | hg0
  · exact (eLpNorm_lintegral_mul_one_le (p := p) (p' := p') hK hg.aemeasurable).trans_eq
      (by rw [hg0, mul_zero, mul_zero])
  · set c := eLpNorm g p ν
    set g' : β → ℝ≥0∞ := fun y ↦ g y * c⁻¹
    have hg'_meas : AEMeasurable g' ν := hg.aemeasurable.mul_const c⁻¹
    have hg'_norm : eLpNorm g' p ν ≤ 1 :=
      (eLpNorm_mul_const_ennreal_le hg.aemeasurable p c⁻¹).trans_eq
        (ENNReal.mul_inv_cancel hg0 hg_lt.ne)
    have hle_S : eLpNorm (fun x ↦ ∫⁻ y, K x y * g' y ∂ν) 1 μ ≤ S :=
      le_iSup_of_le g' (le_iSup_of_le hg'_meas (le_iSup_of_le hg'_norm le_rfl))
    have hae_scale : (fun x ↦ ∫⁻ y, K x y * g y ∂ν) =ᵐ[μ]
        fun x ↦ (∫⁻ y, K x y * g' y ∂ν) * c := by
      filter_upwards [ae_aemeasurable_row hK] with x hKx
      rw [← lintegral_mul_const'' _ (hKx.fun_mul hg'_meas)]
      exact lintegral_congr fun y ↦ by
        simp only [g', mul_assoc, ENNReal.inv_mul_cancel hg0 hg_lt.ne, mul_one]
    rw [eLpNorm_congr_ae hae_scale]
    exact (eLpNorm_mul_const_ennreal_le (hK.mul hg'_meas.comp_snd).lintegral_prod_right' 1 c).trans
      (mul_le_mul_left hle_S c)

/-- **Endpoint `L^∞(ν) → L^q(μ)` upper bound** for nonnegative kernels when `ν` is `s`-finite. -/
theorem eLpNorm_lintegral_mul_top_le [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {q : ℝ≥0∞} {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ ≤
      eLpNorm (fun x ↦ ∫⁻ y, K x y ∂ν) q μ * eLpNorm g ∞ ν := by
  have hTg : AEMeasurable (fun x ↦ ∫⁻ y, K x y * g y ∂ν) μ :=
    (hK.mul hg.comp_snd).lintegral_prod_right'
  refine (eLpNorm_mono_eNorm_ae hTg.aestronglyMeasurable ?_).trans
    (eLpNorm_mul_const_ennreal_le hK.lintegral_prod_right' q (eLpNorm g ∞ ν))
  filter_upwards [ae_aemeasurable_row hK] with x hKx
  simp only [eNorm_eq_self]
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_mul_const'' _ hKx)
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν)] with y hy
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact mul_le_mul_right (by simpa only [eNorm_eq_self] using hy) _

/-- **Endpoint `L^∞(ν) → L^q(μ)` converse bound** testing `g = fun _ ↦ 1`. -/
theorem row_eLpNorm_le_of_lintegral_mul_top_le {K : α → β → ℝ≥0∞} {q C : ℝ≥0∞}
    (hC : eLpNorm (fun x ↦ ∫⁻ y, K x y * 1 ∂ν) q μ ≤
      C * eLpNorm (fun _ : β ↦ (1 : ℝ≥0∞)) ∞ ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y ∂ν) q μ ≤ C := by
  simpa only [mul_one] using hC.trans (mul_le_mul_right (eLpNorm_const_one_top_le ν) C)

/-- **Exact `L^∞(ν) → L^q(μ)` operator supremum** of a nonnegative integral kernel. -/
theorem iSup_eLpNorm_lintegral_mul_top_eq [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {q : ℝ≥0∞} :
    (⨆ (g : β → ℝ≥0∞) (_ : AEMeasurable g ν) (_ : eLpNorm g ∞ ν ≤ 1),
      eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ) =
      eLpNorm (fun x ↦ ∫⁻ y, K x y ∂ν) q μ :=
  le_antisymm (iSup_le fun _ ↦ iSup_le fun hg ↦ iSup_le fun hg1 ↦
    (eLpNorm_lintegral_mul_top_le hK hg).trans ((mul_le_mul_right hg1 _).trans_eq (mul_one _)))
    (le_iSup_of_le (fun _ ↦ 1) (le_iSup_of_le aemeasurable_const
      (le_iSup_of_le (eLpNorm_const_one_top_le ν) (by simp only [mul_one, le_rfl]))))
end EndpointNorms

/-! ### Section 4: Positive and sharpness witnesses -/

section Witnesses
private theorem lintegral_indicator_unitIcc_const (c : ℝ≥0∞) :
    ∫⁻ y : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ c) y ∂volume = c := by
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

private theorem pairwise_disjoint_unitIoc :
    Pairwise (Disjoint on fun n : ℕ ↦ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
  intro m n hmn; rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hxm, hxn⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [hxm.2, hxn.1, (show (m : ℝ) + 1 ≤ n by exact_mod_cast Nat.succ_le_of_lt hlt)]
  · linarith [hxn.2, hxm.1, (show (n : ℝ) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt hgt)]

private theorem tsum_indicator_unitIoc_eq {f : ℕ → ℝ≥0∞} {x : ℝ} {n₀ : ℕ}
    (hn₀ : x ∈ Set.Ioc (n₀ : ℝ) ((n₀ : ℝ) + 1)) :
    (∑' n : ℕ, (Set.Ioc (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ f n) x) = f n₀ := by
  rw [tsum_eq_single n₀]
  · simp [Set.indicator_of_mem hn₀]
  · intro n hn
    simp [Set.indicator_of_notMem fun hxn ↦
      Set.disjoint_left.1 (pairwise_disjoint_unitIoc hn) hxn hn₀]

/-- **Positive contractive Schur witness** on `(ℝ, volume)` for `(p, q) = (3, 2)`. -/
theorem contractiveSchur_indicator_unitIcc_witness :
    let μ : Measure ℝ := volume
    let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y
    let u : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 + y ^ 2)⁻¹)
    let g : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
    AEMeasurable (uncurry K) (μ.prod μ) ∧ MemLp u 3 μ ∧ (∀ᵐ y ∂μ, 0 < u y) ∧ (∀ᵐ y ∂μ, u y ≠ ∞) ∧
      (∀ᵐ y ∂μ,
        (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂μ) ^ ((2 : ℝ) - 1) ∂μ) ^ (1 / ((3 : ℝ) - 1)) ≤
          2 * u y) ∧
      MemLp (fun x ↦ ∫⁻ y, K x y * g y ∂μ) 2 μ ∧ eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂μ) 2 μ ≠ 0 ∧
      eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂μ) 2 μ ≤
        (2 : ℝ≥0∞) ^ (((3 : ℝ) - 1) / 2) * eLpNorm u 3 μ ^ (((3 : ℝ) - 2) / 2) * eLpNorm g 3 μ := by
  intro μ K u g
  have h1_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hK_meas : AEMeasurable (uncurry K) (μ.prod μ) :=
    ((h1_meas.comp measurable_fst).mul (h1_meas.comp measurable_snd)).aemeasurable
  have hu_meas : Measurable u :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.pow_const 2)).inv)
  have hu_pos : ∀ᵐ y ∂μ, 0 < u y := .of_forall fun _ ↦
    ENNReal.ofReal_pos.2 (inv_pos.2 (by positivity))
  have hu_top : ∀ᵐ y ∂μ, u y ≠ ∞ := .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hu_le_one : ∀ y : ℝ, u y ≤ 1 := fun y ↦ by
    dsimp only [u]; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y]))
  have hg_le_one : ∀ x : ℝ, g x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hx]
  have hu_mem : MemLp u 3 μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
    have hdom : ∫⁻ y : ℝ, u y ^ (3 : ℝ) ∂μ ≤ ∫⁻ y : ℝ, u y ∂μ := lintegral_mono fun y ↦
      (ENNReal.rpow_le_rpow_of_exponent_ge (hu_le_one y) (by norm_num)).trans_eq
        (ENNReal.rpow_one _)
    have hint_lt : ∫⁻ y : ℝ, u y ∂μ < ∞ :=
      (lintegral_mono fun y ↦ by dsimp only [u]; rw [Real.eNorm_of_nonneg (by positivity)]).trans_lt
        (hasFiniteIntegral_iff_eNorm.1 integrable_inv_one_add_sq.hasFiniteIntegral)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hdom.trans_lt hint_lt).ne
  have hg_mem : MemLp g 3 μ := by
    rw [memLp_iff]; dsimp only [g, μ]
    rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num),
      Real.volume_Icc]; simp
  have hu_bound : ∀ᵐ y ∂μ,
      (∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂μ) ^ ((2 : ℝ) - 1) ∂μ) ^ (1 / ((3 : ℝ) - 1)) ≤
        2 * u y := .of_forall fun y ↦ by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show 1 / ((3 : ℝ) - 1) = 1 / 2 by norm_num]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · have hinner_le : ∀ x : ℝ, (∫⁻ z, K x z * u z ∂μ) ^ (1 : ℝ) ≤ 1 := fun x ↦ by
        rw [ENNReal.rpow_one]
        refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_indicator_unitIcc_const 1)
        change g x * g z * u z ≤ g z
        exact (mul_le_mul' (mul_le_mul_left (hg_le_one x) _) (hu_le_one z)).trans_eq
          (by rw [one_mul, mul_one])
      have houter_le : ∫⁻ x, K x y * (∫⁻ z, K x z * u z ∂μ) ^ (1 : ℝ) ∂μ ≤ 1 := by
        refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_indicator_unitIcc_const 1)
        change g x * g y * (∫⁻ z, K x z * u z ∂μ) ^ (1 : ℝ) ≤ g x
        rw [show g y = 1 by simp [g, hy], mul_one]
        exact (mul_le_mul_right (hinner_le x) (g x)).trans_eq (mul_one _)
      have hhalf : (1 / 2 : ℝ) ≤ (1 + y ^ 2)⁻¹ :=
        one_div (2 : ℝ) ▸ inv_anti₀ (by positivity) (by nlinarith [hy.1, hy.2])
      have huy_ge : (1 : ℝ≥0∞) ≤ 2 * u y := by
        dsimp only [u]
        rw [show (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1 / 2) by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; norm_num]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hhalf) 2
      exact (ENNReal.rpow_le_rpow houter_le (by norm_num)).trans (by simpa using huy_ge)
    · rw [show (fun x ↦ K x y * (∫⁻ z, K x z * u z ∂μ) ^ (1 : ℝ)) = fun _ ↦ 0 from
          funext fun _ ↦ by simp [K, Set.indicator_of_notMem hy],
        lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
  have hTg_eq : (fun x ↦ ∫⁻ y, K x y * g y ∂μ) = g := funext fun x ↦ by
    rw [show (fun y ↦ K x y * g y) = fun y ↦ g x * g y from
      funext fun y ↦ by by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [K, g, hy],
      lintegral_const_mul _ h1_meas]
    dsimp only [g, μ]; rw [lintegral_indicator_unitIcc_const 1, mul_one]
  have hTg_ne : eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂μ) 2 μ ≠ 0 := by
    rw [hTg_eq]; dsimp only [g, μ]
    rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num),
      Real.volume_Icc]; simp
  refine ⟨hK_meas, hu_mem, hu_pos, hu_top, hu_bound,
    memLp_lintegral_mul_contractive hK_meas (p := 3) (q := 2) (by norm_num) (by norm_num)
      (by norm_num) hu_mem hu_pos (C₂ := 2)
      (by simpa only [ENNReal.toReal_ofNat, ENNReal.coe_ofNat] using hu_bound) hg_mem, hTg_ne, ?_⟩
  simpa only [ENNReal.toReal_ofNat] using eLpNorm_lintegral_mul_le_contractive hK_meas
    (p := 3) (q := 2) (by norm_num) (by norm_num) (by norm_num) hu_meas.aemeasurable hu_pos hu_top
    (by simpa only [ENNReal.toReal_ofNat] using hu_bound) h1_meas.aemeasurable

/-- **Bounded-weight sharpness counterexample** on `((0, ∞), volume) × (ℕ, Measure.count)` for
`(p, q) = (3, 2)`: `‖u‖_{L^∞(ν)} ≤ 1` cannot replace `u ∈ L³(ν)` when `1 < q < p < ∞`. -/
theorem not_contractiveSchur_of_bounded_weight_witness :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let ν : Measure ℕ := Measure.count
    let K : ℝ → ℕ → ℝ≥0∞ := fun x n ↦ (Set.Ioc (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ 1) x
    let u : ℕ → ℝ≥0∞ := fun _ ↦ 1
    let g : ℕ → ℝ≥0∞ := fun n ↦ ((n : ℝ≥0∞) + 1) ^ (-(1 / 2 : ℝ))
    Measurable (uncurry K) ∧ (∀ n, 0 < u n ∧ u n ≠ ∞) ∧ eLpNorm u ∞ ν ≤ 1 ∧ ¬ MemLp u 3 ν ∧
      (∀ n,
        (∫⁻ x, K x n * (∫⁻ m, K x m * u m ∂ν) ^ ((2 : ℝ) - 1) ∂μ) ^ (1 / ((3 : ℝ) - 1)) ≤
          1 * u n) ∧
      MemLp g 3 ν ∧ eLpNorm (fun x ↦ ∫⁻ n, K x n * g n ∂ν) 2 μ = ∞ ∧
      ∀ C : ℝ≥0, ¬ (eLpNorm (fun x ↦ ∫⁻ n, K x n * g n ∂ν) 2 μ ≤ C * eLpNorm g 3 ν) := by
  intro μ ν K u g
  have hcast : Measurable (fun p : ℝ × ℕ ↦ (p.2 : ℝ)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_snd
  have hK_meas : Measurable (uncurry K) := by
    rw [show uncurry K =
      {p : ℝ × ℕ | (p.2 : ℝ) < p.1 ∧ p.1 ≤ (p.2 : ℝ) + 1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) from
      funext fun ⟨x, n⟩ ↦ by
        by_cases h : (n : ℝ) < x ∧ x ≤ (n : ℝ) + 1 <;>
          simp [uncurry, K, Set.mem_Ioc, Set.mem_ofPred_eq, h]]
    exact measurable_const.indicator ((measurableSet_lt hcast measurable_fst).inter
      (measurableSet_le measurable_fst (hcast.add measurable_const)))
  have hu_not_mem : ¬ MemLp u 3 ν := fun hmem ↦ by
    have hlt := hmem.eLpNorm_lt_top
    dsimp only [u, ν] at hlt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      aestronglyMeasurable_const] at hlt
    simp only [eNorm_eq_self, ENNReal.one_rpow, lintegral_count, ENNReal.tsum_const,
      ENat.card_eq_top_of_infinite, ENat.toENNReal_top, mul_one, ENNReal.toReal_ofNat] at hlt
    rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hlt
    exact lt_irrefl ∞ hlt
  have hμ_Ioc : ∀ n : ℕ, μ (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) = 1 := fun n ↦ by
    have hsub : Set.Ioc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦
      Set.mem_Ioi.2 ((Nat.cast_nonneg n).trans_lt hx.1)
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 hsub, Real.volume_Ioc]
    ring_nf; exact ENNReal.ofReal_one
  have hrow_le_one : ∀ x : ℝ, ∫⁻ m, K x m ∂ν ≤ 1 := fun x ↦ by
    dsimp only [ν, K]; rw [lintegral_count]
    by_cases hx : ∃ m₀ : ℕ, x ∈ Set.Ioc (m₀ : ℝ) ((m₀ : ℝ) + 1)
    · obtain ⟨m₀, hm₀⟩ := hx; rw [tsum_indicator_unitIoc_eq hm₀]
    · push Not at hx; simp [Set.indicator_of_notMem (hx _)]
  have hu_bound : ∀ n : ℕ,
      (∫⁻ x, K x n * (∫⁻ m, K x m * u m ∂ν) ^ ((2 : ℝ) - 1) ∂μ) ^ (1 / ((3 : ℝ) - 1)) ≤
        1 * u n := fun n ↦ by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show 1 / ((3 : ℝ) - 1) = 1 / 2 by norm_num]
    dsimp only [u]; simp only [ENNReal.rpow_one, mul_one]
    have hle : ∫⁻ x, K x n * ∫⁻ m, K x m ∂ν ∂μ ≤ 1 :=
      (lintegral_mono fun x ↦ mul_le_mul_right (hrow_le_one x) (K x n)).trans_eq <| by
        simp only [mul_one, K, lintegral_indicator_const measurableSet_Ioc, hμ_Ioc n]
    exact (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (ENNReal.one_rpow _)
  have hg_meas : Measurable g := measurable_from_top
  have hg_mem : MemLp g 3 ν := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg_meas.aestronglyMeasurable]
    dsimp only [ν]; simp only [eNorm_eq_self, ENNReal.toReal_ofNat, lintegral_count]
    have hterm : ∀ n : ℕ, g n ^ (3 : ℝ) = (((n + 1 : ℝ≥0) ^ (-(3 / 2 : ℝ)) : ℝ≥0) : ℝ≥0∞) :=
      fun n ↦ by
        dsimp only [g]; rw [← ENNReal.rpow_mul, show -(1 / 2 : ℝ) * 3 = -(3 / 2 : ℝ) by norm_num,
          show ((n : ℝ≥0∞) + 1) = ((n + 1 : ℝ≥0) : ℝ≥0∞) by simp,
          ENNReal.coe_rpow_of_ne_zero (by positivity)]
    simp_rw [hterm]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_)
    exact ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).2
      (Real.summable_nat_rpow.2 (by norm_num))).congr fun _ ↦ by push_cast; simp
  have hTg_top : eLpNorm (fun x ↦ ∫⁻ n, K x n * g n ∂ν) 2 μ = ∞ := by
    have hTg_meas : AEMeasurable (fun x ↦ ∫⁻ n, K x n * g n ∂ν) μ :=
      (hK_meas.aemeasurable.mul hg_meas.aemeasurable.comp_snd).lintegral_prod_right'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hTg_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
    have hint_top : ∫⁻ x, (∫⁻ n, K x n * g n ∂ν) ^ (2 : ℝ) ∂μ = ∞ := by
      rw [eq_top_iff]
      set F : ℕ → ℝ → ℝ≥0∞ := fun n ↦
        (Set.Ioc (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ g n ^ (2 : ℝ))
      have hpoint : ∀ x : ℝ, (∑' n : ℕ, F n x) ≤ (∫⁻ n, K x n * g n ∂ν) ^ (2 : ℝ) := fun x ↦ by
        by_cases hx : ∃ n₀ : ℕ, x ∈ Set.Ioc (n₀ : ℝ) ((n₀ : ℝ) + 1)
        · obtain ⟨n₀, hn₀⟩ := hx; rw [tsum_indicator_unitIoc_eq hn₀]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          dsimp only [ν]; rw [lintegral_count]
          exact (show g n₀ = K x n₀ * g n₀ by simp [K, Set.indicator_of_mem hn₀]).trans_le
            (le_tsum (fun n ↦ K x n * g n) n₀)
        · push Not at hx; simp [F, Set.indicator_of_notMem (hx _)]
      have hsum_top : (∑' n : ℕ, g n ^ (2 : ℝ)) = ∞ := by
        have hterm : ∀ n : ℕ, g n ^ (2 : ℝ) = (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
          dsimp only [g]
          rw [← ENNReal.rpow_mul, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, ENNReal.rpow_neg_one,
            show ((n : ℝ≥0∞) + 1) = ((n + 1 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_inv (by positivity)]
        simp_rw [hterm, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
        exact fun hs ↦ Real.not_summable_natCast_inv
          ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).1 (hs.congr fun _ ↦ by simp))
      calc (∞ : ℝ≥0∞) = ∑' n : ℕ, g n ^ (2 : ℝ) := hsum_top.symm
        _ = ∑' n : ℕ, ∫⁻ x, F n x ∂μ := tsum_congr fun n ↦ by
            simp only [F, lintegral_indicator_const measurableSet_Ioc, hμ_Ioc n, mul_one]
        _ = ∫⁻ x, ∑' n : ℕ, F n x ∂μ := (lintegral_tsum fun _ ↦
            (measurable_const.indicator measurableSet_Ioc).aemeasurable).symm
        _ ≤ ∫⁻ x, (∫⁻ n, K x n * g n ∂ν) ^ (2 : ℝ) ∂μ := lintegral_mono hpoint
    rw [hint_top, ENNReal.top_rpow_of_pos (by norm_num)]
  refine ⟨hK_meas, fun _ ↦ ⟨zero_lt_one, ENNReal.one_ne_top⟩, eLpNorm_const_one_top_le ν,
    hu_not_mem, hu_bound, hg_mem, hTg_top, fun C hle ↦ ?_⟩
  rw [hTg_top] at hle
  exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_mem.eLpNorm_lt_top)) hle
end Witnesses
end MeasureTheory
