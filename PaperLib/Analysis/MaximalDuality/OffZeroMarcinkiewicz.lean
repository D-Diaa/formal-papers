module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Off-Zero Marcinkiewicz Interpolation from Finite $p_0 > 0$ to $\infty$

Marcinkiewicz interpolation for subadditive operators from an arbitrary finite exponent $p_0 > 0$
to $\infty$, in both weak-type layer-cake form and strong-type `eLpNorm` form with explicit
interpolated constants.

## Main declarations

- `MeasureTheory.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_le_eLpNormEssSup`: weak-type
  Marcinkiewicz interpolation from any finite $p_0 > 0$ to $\infty$.
- `MeasureTheory.eLpNorm_le_of_strongType_and_top`: strong-type `eLpNorm` Marcinkiewicz
  interpolation from any finite $p_0 > 0$ to $\infty$ with explicit constant.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

section MarcinkiewiczP0Top

variable {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private lemma meas_ofReal_lt_le_of_truncation [TopologicalSpace G] [ESeminormedAddMonoid G]
    {T : (α → G) → β → ℝ≥0∞} {v g : α → G} {p₀ b c d t : ℝ} {A : ℝ≥0∞} {S : Set α}
    (hSdef : S = {x | ENNReal.ofReal (c * t) < ‖g x‖ₑ}) (hvg : v =ᵐ[μ] g)
    (hSmeas : MeasurableSet S) (hp₀ : 0 < p₀) (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hbcd : b * c + d ≤ 1)
    (hadd : T (S.indicator v + Sᶜ.indicator v) ≤ᵐ[ν] T (S.indicator v) + T (Sᶜ.indicator v))
    (hweak : ENNReal.ofReal (d * t) ^ p₀ * ν {y | ENNReal.ofReal (d * t) < T (S.indicator v) y} ≤
      A * ∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ)
    (hinfty : T (Sᶜ.indicator v) ≤ᵐ[ν]
      fun _ ↦ ENNReal.ofReal b * eLpNormEssSup (Sᶜ.indicator v) μ) :
    ν {y | ENNReal.ofReal t < T v y} ≤
      A * ENNReal.ofReal (d ^ (-p₀)) * ENNReal.ofReal (t ^ (-p₀)) *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ^ p₀ ∂μ := by
  have hTv_le : T v ≤ᵐ[ν] T (S.indicator v) + T (Sᶜ.indicator v) := by
    rwa [Set.indicator_self_add_compl S v] at hadd
  have hTg₂ : ∀ᵐ y ∂ν, T (Sᶜ.indicator v) y ≤ ENNReal.ofReal (b * (c * t)) :=
    hinfty.mono fun _ hy ↦ hy.trans <| (mul_le_mul_right (essSup_le_of_ae_le _ (hvg.mono
      fun x hx ↦ by
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_notMem (by simp [hxS]), eNorm_zero]; exact zero_le
        · rw [Set.indicator_of_mem (by simp [hxS]), hx]; rw [hSdef] at hxS; exact not_lt.mp hxS))
      _).trans_eq (ENNReal.ofReal_mul hb).symm
  have hincl : {y | ENNReal.ofReal t < T v y} ≤ᵐ[ν]
      {y | ENNReal.ofReal (d * t) < T (S.indicator v) y} := by
    filter_upwards [hTv_le, hTg₂] with y hsum hlow hy
    have hconst : ENNReal.ofReal (d * t) + ENNReal.ofReal (b * (c * t)) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add (mul_pos hd ht).le (mul_nonneg hb (mul_pos hc ht).le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hbcd) ht.le])
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      (hconst.trans_lt (hy.trans_le (hsum.trans (add_le_add le_rfl hlow))))
  have hSae : ({x | ENNReal.ofReal (c * t) < ‖v x‖ₑ} : Set α) =ᵐ[μ] S :=
    hvg.mono fun x hx ↦ by simp [hSdef, hx]
  have hint : ∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ =
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ^ p₀ ∂μ := by
    rw [Measure.restrict_congr_set hSae, ← lintegral_indicator hSmeas]
    exact lintegral_congr fun x ↦ by
      by_cases hxS : x ∈ S <;> simp [hxS, ENNReal.zero_rpow_of_pos hp₀]
  calc ν {y | ENNReal.ofReal t < T v y}
      ≤ ν {y | ENNReal.ofReal (d * t) < T (S.indicator v) y} := measure_mono_ae hincl
    _ ≤ ENNReal.ofReal ((d * t) ^ (-p₀)) * (A * ∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ) :=
        TauCeti.meas_ofReal_lt_le_of_weak (mul_pos hd ht) hweak
    _ = A * ENNReal.ofReal (d ^ (-p₀)) * ENNReal.ofReal (t ^ (-p₀)) *
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}, ‖v x‖ₑ ^ p₀ ∂μ := by
        rw [hint, Real.mul_rpow hd.le ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]; ring

/-- **Marcinkiewicz interpolation from arbitrary finite `p₀ > 0` to `∞` (weak-type form)**:
if a subadditive operator `T` satisfies a weak-type `L^{p₀}` bound and an `L^∞` bound with
constant `b ≥ 0`, then `∫⁻ y, T v y ^ p ∂ν` is bounded by an explicit multiple of
`∫⁻ x, ‖v x‖ₑ ^ p ∂μ` for every `p > p₀` and parameters `c, d > 0` with `b * c + d ≤ 1`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_le_eLpNormEssSup
    [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G] [ESeminormedAddMonoid G]
    {T : (α → G) → β → ℝ≥0∞} {v : α → G} {p₀ p b c d : ℝ} {A : ℝ≥0∞}
    (hv : AEMeasurable v μ) (hTv : AEMeasurable (T v) ν)
    (hp₀ : 0 < p₀) (hlt : p₀ < p) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hbcd : b * c + d ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ (g : α → G), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s ^ p₀ * ν {y | s < T g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ)
    (hinfty : ∀ (g : α → G), AEMeasurable g μ → T g ≤ᵐ[ν]
      fun _ ↦ ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (p₀ - p) / (p - p₀)) * (A * ENNReal.ofReal (d ^ (-p₀))) *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hmain := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (A₀ := A * ENNReal.ofReal (d ^ (-p₀))) (A₁ := 0) (p₁ := p + 1)
    hv.eNorm hTv hp₀ hlt (lt_add_one p) hc fun t ht ↦ ?_
  · simpa only [mul_zero, add_zero] using hmain
  · simp only [zero_mul, add_zero]
    have hS : MeasurableSet {x | ENNReal.ofReal (c * t) < ‖hv.mk v x‖ₑ} :=
      measurableSet_lt measurable_const hv.measurable_mk.eNorm
    exact meas_ofReal_lt_le_of_truncation rfl hv.ae_eq_mk hS hp₀ ht hb hc hd hbcd
      (hadd _ _ (hv.indicator hS) (hv.indicator hS.compl))
      (hweak _ (hv.indicator hS) _) (hinfty _ (hv.indicator hS.compl))

/-- **Marcinkiewicz interpolation from arbitrary finite `p₀ > 0` to `∞` (strong-type `eLpNorm`
form)** with explicit constant for every `0 < p₀ < p < ∞`. -/
theorem eLpNorm_le_of_strongType_and_top [NormedAddCommGroup G]
    {T : (α → G) → β → ℝ≥0∞} {v : α → G} {p₀ p : ℝ≥0∞} {b : ℝ} {C₀ : ℝ≥0∞}
    (hp₀ : 0 < p₀) (hlt : p₀ < p) (hp_top : p ≠ ∞) (hb : 0 ≤ b) (hv : AEStronglyMeasurable v μ)
    (hTmeas : ∀ g : α → G, AEStronglyMeasurable g μ → AEMeasurable (T g) ν)
    (hadd : ∀ (g h : α → G), AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hstrong : ∀ (g : α → G), AEStronglyMeasurable g μ → eLpNorm (T g) p₀ ν ≤ C₀ * eLpNorm g p₀ μ)
    (hinfty : ∀ (g : α → G), AEStronglyMeasurable g μ → T g ≤ᵐ[ν]
      fun _ ↦ ENNReal.ofReal b * eLpNormEssSup g μ) :
    eLpNorm (T v) p ν ≤
      2 * ENNReal.ofReal ((p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal)) *
        ENNReal.ofReal b ^ (1 - p₀.toReal / p.toReal) * C₀ ^ (p₀.toReal / p.toReal) *
        eLpNorm v p μ := by
  have hp₀_top : p₀ ≠ ∞ := (hlt.trans_le le_top).ne
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀.ne' hp₀_top
  have hp_zero : p ≠ 0 := (hp₀.trans hlt).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have hlt_r : p₀.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hlt
  have hsub : 0 < p.toReal - p₀.toReal := sub_pos.mpr hlt_r
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [eLpNorm_congr_ae ((hinfty v hv).mono fun _ hy ↦ by
      simp only [ENNReal.ofReal_zero, zero_mul] at hy; exact nonpos_iff_eq_zero.mp hy),
      show (fun _ : β ↦ (0 : ℝ≥0∞)) = 0 from rfl, eLpNorm_zero]; exact zero_le
  set c : ℝ := 1 / (2 * b); set d : ℝ := 1 / 2
  have hc : 0 < c := by positivity
  have hd : 0 < d := by norm_num [d]
  have hbcd : b * c + d ≤ 1 := by
    rw [show b * c = 1 / 2 by dsimp only [c]; field_simp]; norm_num [d]
  have hweak : ∀ (g : α → G), AEStronglyMeasurable g μ → ∀ s : ℝ≥0∞,
      s ^ p₀.toReal * ν {y | s < T g y} ≤ C₀ ^ p₀.toReal * ∫⁻ x, ‖g x‖ₑ ^ p₀.toReal ∂μ := by
    intro g hg s
    rcases eq_or_ne s 0 with rfl | _; · simp [ENNReal.zero_rpow_of_pos hp₀_pos]
    rcases eq_or_ne s ∞ with rfl | _; · simp
    calc s ^ p₀.toReal * ν {y | s < T g y}
        ≤ s ^ p₀.toReal * ν {y | s ^ p₀.toReal ≤ T g y ^ p₀.toReal} :=
          mul_le_mul_right (measure_mono (s := {y | s < T g y}) fun _ hy ↦
            ENNReal.rpow_le_rpow hy.le hp₀_pos.le) _
      _ ≤ ∫⁻ y, T g y ^ p₀.toReal ∂ν :=
          mul_meas_ge_le_lintegral₀ ((hTmeas g hg).pow_const p₀.toReal) _
      _ = eLpNorm (T g) p₀ ν ^ p₀.toReal := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' hp₀_top
            (hTmeas g hg).aestronglyMeasurable, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]; simp only [eNorm_eq_self]
      _ ≤ (C₀ * eLpNorm g p₀ μ) ^ p₀.toReal := ENNReal.rpow_le_rpow (hstrong g hg) hp₀_pos.le
      _ = C₀ ^ p₀.toReal * ∫⁻ x, ‖g x‖ₑ ^ p₀.toReal ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' hp₀_top hg,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
  have hint : ∫⁻ y, T v y ^ p.toReal ∂ν ≤
      ENNReal.ofReal (p.toReal * c ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal)) *
        (C₀ ^ p₀.toReal * ENNReal.ofReal (d ^ (-p₀.toReal))) * ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ := by
    have hmain := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
      (A₀ := C₀ ^ p₀.toReal * ENNReal.ofReal (d ^ (-p₀.toReal))) (A₁ := 0) (p₁ := p.toReal + 1)
      hv.eNorm (hTmeas v hv) hp₀_pos hlt_r (lt_add_one p.toReal) hc fun t ht ↦ ?_
    · simpa only [mul_zero, add_zero] using hmain
    · simp only [zero_mul, add_zero]
      have hS : MeasurableSet {x | ENNReal.ofReal (c * t) < ‖hv.mk v x‖ₑ} :=
        measurableSet_lt measurable_const hv.stronglyMeasurable_mk.eNorm
      exact meas_ofReal_lt_le_of_truncation rfl hv.ae_eq_mk hS hp₀_pos ht hb hc hd hbcd
        (hadd _ _ (hv.indicator hS) (hv.indicator hS.compl))
        (hweak _ (hv.indicator hS) _) (hinfty _ (hv.indicator hS.compl))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top (hTmeas v hv).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top hv]; simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p₀.toReal * (1 / p.toReal) = p₀.toReal / p.toReal by ring]; congr 1
  have hreal : (p.toReal * c ^ (p₀.toReal - p.toReal) /
      (p.toReal - p₀.toReal) * d ^ (-p₀.toReal)) ^ (1 / p.toReal) =
      2 * (p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal) *
        b ^ (1 - p₀.toReal / p.toReal) := by
    have hcd : p.toReal * c ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) * d ^ (-p₀.toReal) =
        (2 : ℝ) ^ p.toReal * (p.toReal / (p.toReal - p₀.toReal)) * b ^ (p.toReal - p₀.toReal) := by
      dsimp only [c, d]; rw [one_div, one_div, Real.inv_rpow (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by positivity), neg_sub,
        ← Real.rpow_neg (by norm_num), neg_neg, Real.mul_rpow (by norm_num) hb_pos.le,
        show (2 : ℝ) ^ p.toReal = (2 : ℝ) ^ (p.toReal - p₀.toReal) * (2 : ℝ) ^ p₀.toReal by
          rw [← Real.rpow_add (by norm_num), sub_add_cancel]]; ring
    rw [hcd, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, ← Real.rpow_mul hb_pos.le,
      show (p.toReal - p₀.toReal) * (1 / p.toReal) = 1 - p₀.toReal / p.toReal by field_simp]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hb_pos.le (sub_nonneg.mpr (div_le_one_of_le₀ hlt_r.le hp_pos.le)),
    mul_comm (C₀ ^ _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), hreal, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end MarcinkiewiczP0Top

end MeasureTheory
