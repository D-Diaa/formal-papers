/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Monotone-$C^1$ Shift-Correlation Inequalities and Trigonometric Shear Shifts

One-dimensional change-of-variables inequalities for shift-correlation double integrals
`∫ s in Set.Icc a b, ∫ t, F (t + φ s) * G (t + ψ s)` when `δ s = ψ s - φ s` is injective and
differentiable on `(a, b)`, together with trigonometric shear-shift specializations on `[0, π / 2]`
and `[0, π]`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.cosShift`: the cosine shear shift `r * (1 - Real.cos ψ)`.
* `MeasureTheory.sinShift`: the sine shear shift `r * (1 - Real.sin ψ)`.

## Main results

* `MeasureTheory.integral_shift_mul_eq`, `MeasureTheory.lintegral_shift_mul_eq`:
  translation invariance for shifted product Bochner and Lebesgue integrals on `ℝ`.
* `MeasureTheory.lintegral_setLIntegral_shift_mul_eq`,
  `MeasureTheory.integrableOn_integral_shift_mul_of_lintegral_ne_top`,
  `MeasureTheory.ofReal_setIntegral_shift_mul_eq_lintegral`,
  `MeasureTheory.setIntegral_shift_mul_eq_integral_setIntegral`:
  Tonelli swap and Bochner-to-Lebesgue bridge for shift-correlation double integrals.
* `MeasureTheory.lintegral_shift_correlation_ge`, `MeasureTheory.lintegral_shift_correlation_le`,
  `MeasureTheory.integrableOn_integral_shift_correlation`,
  `MeasureTheory.setIntegral_shift_correlation_le`,
  `MeasureTheory.setIntegral_shift_correlation_ge`,
  `MeasureTheory.setIntegral_shift_correlation_ge_of_integrableOn`:
  general one-dimensional change-of-variables shift-correlation bounds.
* `MeasureTheory.integrableOn_integral_mul_cosShift_sinShift`,
  `MeasureTheory.setIntegral_mul_cosShift_sinShift_le`,
  `MeasureTheory.setIntegral_mul_cosShift_sinShift_le_of_support`,
  `MeasureTheory.setIntegral_mul_cosShift_sinShift_le_sharp`,
  `MeasureTheory.setIntegral_mul_cosShift_sinShift_ge`:
  adjacent-branch trigonometric shear-shift bounds on `[0, π / 2]`.
* `MeasureTheory.setIntegral_Icc_pi_mul_cos_sub_add_eq_two_mul`,
  `MeasureTheory.integrableOn_integral_mul_cos_sub_add_Icc_pi`,
  `MeasureTheory.integrableOn_integral_mul_cos_sub_add`,
  `MeasureTheory.setIntegral_mul_cos_sub_add_ge`,
  `MeasureTheory.setIntegral_mul_cos_sub_add_ge_of_integrableOn`,
  `MeasureTheory.setIntegral_mul_cos_sub_add_le_of_support`,
  `MeasureTheory.setIntegral_mul_cos_sub_add_le_sharp`,
  `MeasureTheory.shift_correlation_indicator_witness`:
  opposite-branch symmetry, integrability, two-sided bounds, and concrete evaluation witness on
  `[1 / 2, 1]`.

## References

* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Ch. 3 (§§3.6–3.7), ISBN 978-3-540-34513-8, doi:10.1007/978-3-540-34514-5.
* L. Grafakos, *Classical Fourier Analysis* (2014), 3rd ed., Graduate Texts in Mathematics 249,
  Springer, New York, doi:10.1007/978-1-4939-1194-3.
* E. H. Lieb and M. Loss, *Analysis* (2001), 2nd ed., Graduate Studies in Mathematics 14,
  American Mathematical Society, Providence, RI, doi:10.1090/gsm/014.

## Tags

shift correlation, Tonelli theorem, change of variables, shear shift, trigonometric integral
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Part 1: Translation invariance, Tonelli swap, and change-of-variables bounds -/

section GeneralShiftCorrelation

variable {F G φ ψ δ' : ℝ → ℝ} {S S_F S_G : Set ℝ} {a b m M : ℝ}

/-- Translation invariance of shifted product Bochner integrals on `ℝ`. -/
theorem integral_shift_mul_eq (F G : ℝ → ℝ) (c d : ℝ) :
    ∫ t, F (t + c) * G (t + d) = ∫ u, F u * G (u + (d - c)) := by
  simpa only [add_add_sub_cancel] using
    integral_add_right_eq_self (μ := volume) (fun u ↦ F u * G (u + (d - c))) c

/-- Translation invariance of shifted product Lebesgue integrals on `ℝ`. -/
theorem lintegral_shift_mul_eq (f g : ℝ → ℝ≥0∞) (c d : ℝ) :
    ∫⁻ t, f (t + c) * g (t + d) = ∫⁻ u, f u * g (u + (d - c)) := by
  simpa only [add_add_sub_cancel] using
    lintegral_add_right_eq_self (μ := volume) (fun u ↦ f u * g (u + (d - c))) c

private lemma aemeasurable_shift_prod (hF : Measurable F) (hG : Measurable G)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S)) :
    AEMeasurable (Function.uncurry fun s u ↦
        ENNReal.ofReal (F u) * ENNReal.ofReal (G (u + (ψ s - φ s))))
      ((volume.restrict S).prod volume) :=
  ((ENNReal.measurable_ofReal.comp (hF.comp measurable_snd)).aemeasurable).mul <|
    (ENNReal.measurable_ofReal.comp hG).comp_aemeasurable
      (measurable_snd.aemeasurable.add hδ_meas.comp_fst)

private lemma lintegral_ofReal_shift_mul_eq (hF_nonneg : ∀ t, 0 ≤ F t) (c d : ℝ) :
    ∫⁻ t, ENNReal.ofReal (F (t + c) * G (t + d)) =
      ∫⁻ u, ENNReal.ofReal (F u) * ENNReal.ofReal (G (u + (d - c))) :=
  (lintegral_congr fun t ↦ ENNReal.ofReal_mul (hF_nonneg (t + c))).trans
    (lintegral_shift_mul_eq (fun t ↦ ENNReal.ofReal (F t)) (fun t ↦ ENNReal.ofReal (G t)) c d)

private lemma lintegral_ofReal_ne_top_of_integrable
    (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume) :
    ∫⁻ u, ENNReal.ofReal (F u) ≠ ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nonneg)]
  exact ENNReal.ofReal_ne_top

private lemma integrable_of_ae_ofReal_eq {μ : Measure ℝ} {g : ℝ → ℝ} {H : ℝ → ℝ≥0∞}
    (hH : AEMeasurable H μ) (hnn : ∀ x, 0 ≤ g x)
    (hae : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) = H x) (hfin : ∫⁻ x, H x ∂μ ≠ ⊤) :
    Integrable g μ := by
  have hae_eq : g =ᵐ[μ] fun x ↦ (H x).toReal := by
    filter_upwards [hae] with x hx; rw [← hx, ENNReal.toReal_ofReal (hnn x)]
  refine ⟨hH.ennreal_toReal.aestronglyMeasurable.congr hae_eq.symm, ?_⟩
  have henorm : ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, H x ∂μ := by
    refine lintegral_congr_ae ?_; filter_upwards [hae] with x hx
    rw [Real.eNorm_eq_ofReal (hnn x), hx]
  rw [HasFiniteIntegral, henorm]; exact lt_top_iff_ne_top.mpr hfin

private lemma ofReal_integral_shift_mul_eq_of_lt_top (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) {c d : ℝ}
    (hlt : ∫⁻ t, ENNReal.ofReal (F (t + c) * G (t + d)) < ⊤) :
    ENNReal.ofReal (∫ t, F (t + c) * G (t + d)) =
      ∫⁻ t, ENNReal.ofReal (F (t + c) * G (t + d)) := by
  have hmeas : Measurable (fun t ↦ F (t + c) * G (t + d)) :=
    (hF.comp (measurable_id.add_const c)).mul (hG.comp (measurable_id.add_const d))
  have hnn : ∀ t, 0 ≤ F (t + c) * G (t + d) := fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _)
  refine ofReal_integral_eq_lintegral_ofReal ⟨hmeas.aestronglyMeasurable, ?_⟩ (ae_of_all _ hnn)
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hlt

private lemma ofReal_inv_mul_integrals (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hF_int : Integrable F volume) (hG_int : Integrable G volume) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal ((1 / c) * (∫ u, F u) * (∫ v, G v)) =
      ENNReal.ofReal (1 / c) * (∫⁻ u, ENNReal.ofReal (F u)) * (∫⁻ v, ENNReal.ofReal (G v)) := by
  rw [ENNReal.ofReal_mul (mul_nonneg (one_div_nonneg.mpr hc.le) (integral_nonneg hF_nonneg)),
    ENNReal.ofReal_mul (one_div_nonneg.mpr hc.le),
    ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nonneg),
    ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nonneg)]

/-- Tonelli swap for shift-correlation Lebesgue double integrals on `ℝ`. -/
theorem lintegral_setLIntegral_shift_mul_eq (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S)) :
    ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) =
      ∫⁻ u, ENNReal.ofReal (F u) * ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s))) :=
  (lintegral_congr fun s ↦ lintegral_ofReal_shift_mul_eq hF_nonneg (φ s) (ψ s)).trans <|
    (lintegral_lintegral_swap (aemeasurable_shift_prod hF hG hδ_meas)).trans <|
      lintegral_congr fun _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma aemeasurable_inner_lintegral_shift (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S)) :
    AEMeasurable (fun s ↦ ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)))
      (volume.restrict S) := by
  rw [show (fun s ↦ ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s))) =
      fun s ↦ ∫⁻ u, ENNReal.ofReal (F u) * ENNReal.ofReal (G (u + (ψ s - φ s))) from
    funext fun s ↦ lintegral_ofReal_shift_mul_eq hF_nonneg (φ s) (ψ s)]
  exact (aemeasurable_shift_prod hF hG hδ_meas).lintegral_prod_right

private lemma ae_ofReal_integral_shift_eq_lintegral (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S))
    (hfin : ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤) :
    ∀ᵐ s ∂(volume.restrict S), ENNReal.ofReal (∫ t, F (t + φ s) * G (t + ψ s)) =
      ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) :=
  (ae_lt_top' (aemeasurable_inner_lintegral_shift hF hG hF_nonneg hδ_meas) hfin).mono
    fun _ hs ↦ ofReal_integral_shift_mul_eq_of_lt_top hF hG hF_nonneg hG_nonneg hs

/-- Finiteness of the shift-correlation Lebesgue double integral implies Bochner integrability of
the inner shift-correlation function on `S`. -/
theorem integrableOn_integral_shift_mul_of_lintegral_ne_top (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S))
    (hfin : ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤) :
    IntegrableOn (fun s ↦ ∫ t, F (t + φ s) * G (t + ψ s)) S volume :=
  integrable_of_ae_ofReal_eq (aemeasurable_inner_lintegral_shift hF hG hF_nonneg hδ_meas)
    (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _))
    (ae_ofReal_integral_shift_eq_lintegral hF hG hF_nonneg hG_nonneg hδ_meas hfin) hfin

/-- When the shift-correlation Lebesgue double integral is finite, it equals `ENNReal.ofReal` of
the corresponding iterated Bochner integral. -/
theorem ofReal_setIntegral_shift_mul_eq_lintegral (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S))
    (hfin : ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤) :
    ENNReal.ofReal (∫ s in S, ∫ t, F (t + φ s) * G (t + ψ s)) =
      ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrableOn_integral_shift_mul_of_lintegral_ne_top hF hG hF_nonneg hG_nonneg hδ_meas hfin)
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _))]
  exact lintegral_congr_ae (ae_ofReal_integral_shift_eq_lintegral hF hG hF_nonneg hG_nonneg
    hδ_meas hfin)

private lemma lt_top_of_mul_lt_top {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a * b < ⊤) : b < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top ha] at hab
  exact lt_irrefl ⊤ hab

/-- Real Tonelli identity for shift-correlation Bochner integrals when the Lebesgue double
integral is finite. -/
theorem setIntegral_shift_mul_eq_integral_setIntegral (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hδ_meas : AEMeasurable (fun s ↦ ψ s - φ s) (volume.restrict S))
    (hfin : ∫⁻ s in S, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤) :
    ∫ s in S, ∫ t, F (t + φ s) * G (t + ψ s) = ∫ u, F u * ∫ s in S, G (u + (ψ s - φ s)) := by
  -- Step 1: Apply Tonelli swap on `ℝ≥0∞` and establish measurability of the outer RHS integrand.
  have hswap := lintegral_setLIntegral_shift_mul_eq hF hG hF_nonneg hδ_meas
  have hfin_rhs :
      ∫⁻ u, ENNReal.ofReal (F u) * ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s))) ≠ ⊤ :=
    hswap ▸ hfin
  have hmeas_rhs : AEMeasurable (fun u ↦
      ENNReal.ofReal (F u) * ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s)))) volume := by
    rw [show (fun u ↦ ENNReal.ofReal (F u) * ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s)))) =
        fun u ↦ ∫⁻ s in S, ENNReal.ofReal (F u) * ENNReal.ofReal (G (u + (ψ s - φ s))) from
      funext fun _ ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm]
    exact (aemeasurable_shift_prod hF hG hδ_meas).lintegral_prod_left
  -- Step 2: Identify the `ℝ≥0∞` integrand with `ENNReal.ofReal` of the Bochner RHS a.e.
  have hae_eq : ∀ᵐ u ∂volume, ENNReal.ofReal (F u * ∫ s in S, G (u + (ψ s - φ s))) =
      ENNReal.ofReal (F u) * ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s))) := by
    filter_upwards [ae_lt_top' hmeas_rhs hfin_rhs] with u hu
    rw [ENNReal.ofReal_mul (hF_nonneg u)]
    by_cases hFu : F u = 0; · simp [hFu]
    have hpos : ENNReal.ofReal (F u) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hF_nonneg u) (Ne.symm hFu))).ne'
    have hGu_lt : ∫⁻ s in S, ENNReal.ofReal (G (u + (ψ s - φ s))) < ⊤ :=
      lt_top_of_mul_lt_top hpos hu
    have hGu_int : IntegrableOn (fun s ↦ G (u + (ψ s - φ s))) S volume :=
      ⟨(hG.comp_aemeasurable (aemeasurable_const.add hδ_meas)).aestronglyMeasurable,
        by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hG_nonneg _)] using hGu_lt⟩
    rw [ofReal_integral_eq_lintegral_ofReal hGu_int (ae_of_all _ fun _ ↦ hG_nonneg _)]
  -- Step 3: Conclude equality of Bochner integrals from equality of `ENNReal.ofReal` values.
  have hnn_rhs : ∀ u, 0 ≤ F u * ∫ s in S, G (u + (ψ s - φ s)) :=
    fun u ↦ mul_nonneg (hF_nonneg u) (integral_nonneg fun _ ↦ hG_nonneg _)
  have hint_rhs := integrable_of_ae_ofReal_eq hmeas_rhs hnn_rhs hae_eq hfin_rhs
  refine (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _))
    (integral_nonneg hnn_rhs)).mp ?_
  rw [ofReal_setIntegral_shift_mul_eq_lintegral hF hG hF_nonneg hG_nonneg hδ_meas hfin,
    hswap, ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ hnn_rhs)]
  exact (lintegral_congr_ae hae_eq).symm

private lemma aemeasurable_of_hasDerivAt_Ioo {δ : ℝ → ℝ}
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt δ (δ' s) s) :
    AEMeasurable δ (volume.restrict (Set.Ioo a b)) :=
  ContinuousOn.aemeasurable
    (fun s hs ↦ (hδ' s hs).continuousAt.continuousWithinAt) measurableSet_Ioo

private lemma image_Ioo_ae_eq_image_Icc (δ : ℝ → ℝ) (a b : ℝ) :
    δ '' Set.Ioo a b =ᵐ[volume] δ '' Set.Icc a b := by
  refine ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr (image_mono Ioo_subset_Icc_self)], ?_⟩
  refine measure_mono_null ?_ (Set.Finite.measure_zero (Set.toFinite {δ a, δ b}) _)
  rintro y ⟨⟨s, ⟨has, hsb⟩, rfl⟩, hnot⟩
  by_cases h1 : s = a; · simp [h1]
  by_cases h2 : s = b; · simp [h2]
  exact False.elim (hnot ⟨s, ⟨lt_of_le_of_ne has (Ne.symm h1), lt_of_le_of_ne hsb h2⟩, rfl⟩)

private lemma lintegral_abs_deriv_mul_shift (G : ℝ → ℝ) {φ ψ δ' : ℝ → ℝ} {a b : ℝ}
    (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (u : ℝ) :
    ∫⁻ s in Set.Ioo a b, ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + (ψ s - φ s))) =
      ∫⁻ y in (fun s ↦ ψ s - φ s) '' Set.Ioo a b, ENNReal.ofReal (G (u + y)) :=
  (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun s hs ↦ (hδ' s hs).hasDerivWithinAt) hδ_inj
    (fun y ↦ ENNReal.ofReal (G (u + y)))).symm

private lemma lintegral_abs_deriv_mul_shift_le (G : ℝ → ℝ) {φ ψ δ' : ℝ → ℝ} {a b : ℝ}
    (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (u : ℝ) :
    ∫⁻ s in Set.Ioo a b, ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + (ψ s - φ s))) ≤
      ∫⁻ v, ENNReal.ofReal (G v) := by
  rw [lintegral_abs_deriv_mul_shift G hδ_inj hδ' u]
  exact (setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_add_left_eq_self (μ := volume) (fun v ↦ ENNReal.ofReal (G v)) u)

/-- Lebesgue-integral lower bound for shift-correlation double integrals along an injective
differentiable shift difference `δ s = ψ s - φ s` with `|δ' s| ≤ M` on `(a, b)`. -/
theorem lintegral_shift_correlation_ge (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hM : 0 < M)
    (hδ'_le : ∀ s ∈ Set.Ioo a b, |δ' s| ≤ M) (hF_supp : ∀ u ∉ S_F, F u = 0)
    (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hcov : ∀ u ∈ S_F, ∀ v ∈ S_G, v - u ∈ (fun s ↦ ψ s - φ s) '' Set.Icc a b) :
    ENNReal.ofReal (1 / M) * (∫⁻ u, ENNReal.ofReal (F u)) * (∫⁻ v, ENNReal.ofReal (G v)) ≤
      ∫⁻ s in Set.Icc a b, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) := by
  -- Step 1: Restrict to `(a, b)` and apply Tonelli's theorem.
  set δ : ℝ → ℝ := fun s ↦ ψ s - φ s
  rw [← setLIntegral_congr Ioo_ae_eq_Icc,
    lintegral_setLIntegral_shift_mul_eq hF hG hF_nonneg (aemeasurable_of_hasDerivAt_Ioo hδ')]
  -- Step 2: Lower-bound each inner `s`-integral via one-dimensional change of variables.
  have hinner : ∀ u, ENNReal.ofReal (F u) * (ENNReal.ofReal (1 / M) * ∫⁻ v, ENNReal.ofReal (G v)) ≤
      ENNReal.ofReal (F u) * ∫⁻ s in Set.Ioo a b, ENNReal.ofReal (G (u + δ s)) := by
    intro u; by_cases hu : u ∈ S_F
    · refine mul_le_mul_right ?_ _
      have hsupp : (fun y ↦ ENNReal.ofReal (G (u + y))).support ⊆ δ '' Set.Icc a b := by
        intro y hy; by_contra hnot
        have huy : u + y ∉ S_G :=
          fun hmem ↦ hnot (by simpa [add_sub_cancel_left] using hcov u hu _ hmem)
        simp [Function.mem_support, hG_supp _ huy] at hy
      have hcov_u : ∫⁻ v, ENNReal.ofReal (G v) =
          ∫⁻ y in δ '' Set.Ioo a b, ENNReal.ofReal (G (u + y)) := by
        rw [setLIntegral_congr (image_Ioo_ae_eq_image_Icc δ a b),
          setLIntegral_eq_of_support_subset hsupp,
          lintegral_add_left_eq_self (μ := volume) (fun v ↦ ENNReal.ofReal (G v)) u]
      rw [hcov_u, ← lintegral_abs_deriv_mul_shift G hδ_inj hδ' u]
      have hstep : ∫⁻ s in Set.Ioo a b, ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + δ s)) ≤
          ENNReal.ofReal M * ∫⁻ s in Set.Ioo a b, ENNReal.ofReal (G (u + δ s)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Ioo fun s hs ↦
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hδ'_le s hs)) _
      refine (mul_le_mul_right hstep _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hM.le),
        one_div_mul_cancel hM.ne', ENNReal.ofReal_one, one_mul]
    · simp [hF_supp u hu]
  -- Step 3: Integrate the pointwise bound over `u`.
  exact (((lintegral_mul_const (ENNReal.ofReal (1 / M) * ∫⁻ v, ENNReal.ofReal (G v))
    (ENNReal.measurable_ofReal.comp hF)).trans (by dsimp only [Function.comp_apply]; ring)).symm.le
    ).trans (lintegral_mono hinner)

/-- Lebesgue-integral upper bound for shift-correlation double integrals along an injective
differentiable shift difference `δ s = ψ s - φ s` with `m ≤ |δ' s|` on the active support. -/
theorem lintegral_shift_correlation_le (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hm : 0 < m)
    (hF_supp : ∀ u ∉ S_F, F u = 0) (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hδ'_ge : ∀ s ∈ Set.Ioo a b,
      (∃ u ∈ S_F, ∃ v ∈ S_G, ψ s - φ s = v - u) → m ≤ |δ' s|) :
    ∫⁻ s in Set.Icc a b, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≤
      ENNReal.ofReal (1 / m) * (∫⁻ u, ENNReal.ofReal (F u)) * (∫⁻ v, ENNReal.ofReal (G v)) := by
  -- Step 1: Restrict to `(a, b)` and apply Tonelli's theorem.
  set δ : ℝ → ℝ := fun s ↦ ψ s - φ s
  rw [← setLIntegral_congr Ioo_ae_eq_Icc,
    lintegral_setLIntegral_shift_mul_eq hF hG hF_nonneg (aemeasurable_of_hasDerivAt_Ioo hδ')]
  -- Step 2: Upper-bound each inner `s`-integral using `m ≤ |δ' s|` on the active support.
  have hinner : ∀ u, ENNReal.ofReal (F u) * ∫⁻ s in Set.Ioo a b, ENNReal.ofReal (G (u + δ s)) ≤
      ENNReal.ofReal (F u) * (ENNReal.ofReal (1 / m) * ∫⁻ v, ENNReal.ofReal (G v)) := by
    intro u; by_cases hu : u ∈ S_F
    · refine mul_le_mul_right ?_ _
      have hpt : ∀ s ∈ Set.Ioo a b, ENNReal.ofReal (G (u + δ s)) ≤
          ENNReal.ofReal (1 / m) * (ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + δ s))) := by
        intro s hs; by_cases hv : u + δ s ∈ S_G
        · have hge : m ≤ |δ' s| := hδ'_ge s hs ⟨u, hu, u + δ s, hv, by ring⟩
          have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / m) * ENNReal.ofReal |δ' s| := by
            rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hm.le), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by rw [one_div_mul_eq_div, le_div_iff₀ hm]; linarith)
          simpa only [one_mul, mul_assoc] using mul_le_mul_left hone (ENNReal.ofReal (G (u + δ s)))
        · simp [hG_supp _ hv]
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_abs_deriv_mul_shift_le G hδ_inj hδ' u) _
    · simp [hF_supp u hu]
  -- Step 3: Integrate the pointwise bound over `u`.
  exact (lintegral_mono hinner).trans_eq
    ((lintegral_mul_const (ENNReal.ofReal (1 / m) * ∫⁻ v, ENNReal.ofReal (G v))
      (ENNReal.measurable_ofReal.comp hF)).trans (by dsimp only [Function.comp_apply]; ring))

private lemma lintegral_shift_correlation_ne_top_of_le (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) (hF_int : Integrable F volume)
    (hG_int : Integrable G volume) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hm : 0 < m)
    (hF_supp : ∀ u ∉ S_F, F u = 0) (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hδ'_ge : ∀ s ∈ Set.Ioo a b,
      (∃ u ∈ S_F, ∃ v ∈ S_G, ψ s - φ s = v - u) → m ≤ |δ' s|) :
    ∫⁻ s in Set.Icc a b, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_ofReal_ne_top_of_integrable hF_nonneg hF_int))
      (lintegral_ofReal_ne_top_of_integrable hG_nonneg hG_int))
    (lintegral_shift_correlation_le hF hG hF_nonneg hδ_inj hδ' hm hF_supp hG_supp hδ'_ge)

private lemma aemeasurable_Icc_of_hasDerivAt_Ioo {δ : ℝ → ℝ}
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt δ (δ' s) s) :
    AEMeasurable δ (volume.restrict (Set.Icc a b)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact aemeasurable_of_hasDerivAt_Ioo hδ'

/-- Bochner integrability of the shift-correlation integral on `[a, b]` under a positive lower
bound on `|δ' s|` over the active support. -/
theorem integrableOn_integral_shift_correlation (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) (hF_int : Integrable F volume)
    (hG_int : Integrable G volume) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hm : 0 < m)
    (hF_supp : ∀ u ∉ S_F, F u = 0) (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hδ'_ge : ∀ s ∈ Set.Ioo a b, (∃ u ∈ S_F, ∃ v ∈ S_G, ψ s - φ s = v - u) → m ≤ |δ' s|) :
    IntegrableOn (fun s ↦ ∫ t, F (t + φ s) * G (t + ψ s)) (Set.Icc a b) volume :=
  integrableOn_integral_shift_mul_of_lintegral_ne_top hF hG hF_nonneg hG_nonneg
    (aemeasurable_Icc_of_hasDerivAt_Ioo hδ')
    (lintegral_shift_correlation_ne_top_of_le hF hG hF_nonneg hG_nonneg hF_int hG_int hδ_inj hδ'
      hm hF_supp hG_supp hδ'_ge)

/-- Bochner-integral upper bound for shift-correlation double integrals on `[a, b]` under a
positive lower bound `m ≤ |δ' s|` on the active support. -/
theorem setIntegral_shift_correlation_le (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) (hF_int : Integrable F volume)
    (hG_int : Integrable G volume) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hm : 0 < m)
    (hF_supp : ∀ u ∉ S_F, F u = 0) (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hδ'_ge : ∀ s ∈ Set.Ioo a b, (∃ u ∈ S_F, ∃ v ∈ S_G, ψ s - φ s = v - u) → m ≤ |δ' s|) :
    ∫ s in Set.Icc a b, ∫ t, F (t + φ s) * G (t + ψ s) ≤ (1 / m) * (∫ u, F u) * (∫ v, G v) := by
  have hfin := lintegral_shift_correlation_ne_top_of_le hF hG hF_nonneg hG_nonneg hF_int hG_int
    hδ_inj hδ' hm hF_supp hG_supp hδ'_ge
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (one_div_nonneg.mpr hm.le) (integral_nonneg hF_nonneg))
    (integral_nonneg hG_nonneg))).mp ?_
  rw [ofReal_setIntegral_shift_mul_eq_lintegral hF hG hF_nonneg hG_nonneg
    (aemeasurable_Icc_of_hasDerivAt_Ioo hδ') hfin,
    ofReal_inv_mul_integrals hF_nonneg hG_nonneg hF_int hG_int hm]
  exact lintegral_shift_correlation_le hF hG hF_nonneg hδ_inj hδ' hm hF_supp hG_supp hδ'_ge

/-- Bochner-integral lower bound for shift-correlation double integrals on `[a, b]` when the
Lebesgue double integral is finite. -/
theorem setIntegral_shift_correlation_ge (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) (hF_int : Integrable F volume)
    (hG_int : Integrable G volume) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hM : 0 < M)
    (hδ'_le : ∀ s ∈ Set.Ioo a b, |δ' s| ≤ M) (hF_supp : ∀ u ∉ S_F, F u = 0)
    (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hcov : ∀ u ∈ S_F, ∀ v ∈ S_G, v - u ∈ (fun s ↦ ψ s - φ s) '' Set.Icc a b)
    (hfin : ∫⁻ s in Set.Icc a b, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤) :
    (1 / M) * (∫ u, F u) * (∫ v, G v) ≤ ∫ s in Set.Icc a b, ∫ t, F (t + φ s) * G (t + ψ s) := by
  refine (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _))).mp ?_
  rw [ofReal_setIntegral_shift_mul_eq_lintegral hF hG hF_nonneg hG_nonneg
    (aemeasurable_Icc_of_hasDerivAt_Ioo hδ') hfin,
    ofReal_inv_mul_integrals hF_nonneg hG_nonneg hF_int hG_int hM]
  exact lintegral_shift_correlation_ge hF hG hF_nonneg hδ_inj hδ' hM hδ'_le hF_supp hG_supp hcov

/-- Bochner-integral lower bound for shift-correlation double integrals on `[a, b]` when the
outer integral is Bochner integrable and `δ' ≠ 0` almost everywhere on `(a, b)`. -/
theorem setIntegral_shift_correlation_ge_of_integrableOn (hF : Measurable F) (hG : Measurable G)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hG_nonneg : ∀ t, 0 ≤ G t) (hF_int : Integrable F volume)
    (hG_int : Integrable G volume) (hδ_inj : InjOn (fun s ↦ ψ s - φ s) (Set.Ioo a b))
    (hδ' : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ψ s - φ s) (δ' s) s) (hM : 0 < M)
    (hδ'_le : ∀ s ∈ Set.Ioo a b, |δ' s| ≤ M) (hF_supp : ∀ u ∉ S_F, F u = 0)
    (hG_supp : ∀ v ∉ S_G, G v = 0)
    (hcov : ∀ u ∈ S_F, ∀ v ∈ S_G, v - u ∈ (fun s ↦ ψ s - φ s) '' Set.Icc a b)
    (hint : IntegrableOn (fun s ↦ ∫ t, F (t + φ s) * G (t + ψ s)) (Set.Icc a b) volume)
    (hδ'_ne : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), δ' s ≠ 0) :
    (1 / M) * (∫ u, F u) * (∫ v, G v) ≤ ∫ s in Set.Icc a b, ∫ t, F (t + φ s) * G (t + ψ s) := by
  -- Step 1: Bound the `|δ'|`-weighted Lebesgue double integral over `(a, b)` via Tonelli and COV.
  set δ : ℝ → ℝ := fun s ↦ ψ s - φ s
  have hδ_meas_oo := aemeasurable_of_hasDerivAt_Ioo hδ'
  have hδ'_meas_oo : AEMeasurable (fun s ↦ ENNReal.ofReal |δ' s|)
      (volume.restrict (Set.Ioo a b)) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_deriv δ))).aemeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only [Function.comp_apply]; rw [(hδ' s hs).deriv])
  have hweighted_fin : ∫⁻ s in Set.Ioo a b,
      ENNReal.ofReal |δ' s| * ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) < ⊤ := by
    have hswap : ∫⁻ s in Set.Ioo a b,
          ENNReal.ofReal |δ' s| * ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) =
        ∫⁻ u, ENNReal.ofReal (F u) *
          ∫⁻ s in Set.Ioo a b, ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + δ s)) := by
      refine (lintegral_congr fun s ↦ by
        rw [lintegral_ofReal_shift_mul_eq hF_nonneg (φ s) (ψ s),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]).trans ?_
      refine (lintegral_lintegral_swap
        (hδ'_meas_oo.comp_fst.mul (aemeasurable_shift_prod hF hG hδ_meas_oo))).trans ?_
      exact lintegral_congr fun _ ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_congr fun _ ↦ by ring
    rw [hswap]
    have hle : ∫⁻ u, ENNReal.ofReal (F u) *
          ∫⁻ s in Set.Ioo a b, ENNReal.ofReal |δ' s| * ENNReal.ofReal (G (u + δ s)) ≤
        (∫⁻ u, ENNReal.ofReal (F u)) * (∫⁻ v, ENNReal.ofReal (G v)) :=
      (lintegral_mono fun u ↦
        mul_le_mul_right (lintegral_abs_deriv_mul_shift_le G hδ_inj hδ' u) _).trans_eq
        (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hF))
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (lintegral_ofReal_ne_top_of_integrable hF_nonneg hF_int)
      (lintegral_ofReal_ne_top_of_integrable hG_nonneg hG_int)))
  -- Step 2: Deduce a.e. finiteness of the inner integral where `δ' ≠ 0`, then on `[a, b]`.
  have hae_ofReal : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      ENNReal.ofReal (∫ t, F (t + φ s) * G (t + ψ s)) =
        ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) := by
    have hprod_lt := ae_lt_top'
      (hδ'_meas_oo.mul (aemeasurable_inner_lintegral_shift hF hG hF_nonneg hδ_meas_oo))
      hweighted_fin.ne
    filter_upwards [hprod_lt, hδ'_ne] with s hs hne
    refine ofReal_integral_shift_mul_eq_of_lt_top hF hG hF_nonneg hG_nonneg ?_
    dsimp only [Pi.mul_apply] at hs
    have hpos : ENNReal.ofReal |δ' s| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hne)).ne'
    exact lt_top_of_mul_lt_top hpos hs
  have hfin : ∫⁻ s in Set.Icc a b, ∫⁻ t, ENNReal.ofReal (F (t + φ s) * G (t + ψ s)) ≠ ⊤ := by
    rw [← setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_congr_ae hae_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hF_nonneg _) (hG_nonneg _))]
    exact ENNReal.ofReal_ne_top
  -- Step 3: Apply the general Bochner lower bound.
  exact setIntegral_shift_correlation_ge hF hG hF_nonneg hG_nonneg hF_int hG_int hδ_inj hδ' hM
    hδ'_le hF_supp hG_supp hcov hfin

end GeneralShiftCorrelation

/-! ### Part 2: Trigonometric shear shifts and adjacent/opposite branch inequalities -/

section TrigonometricShearShifts

/-- The cosine shear shift `r * (1 - Real.cos ψ)`. -/
@[expose] noncomputable def cosShift (r ψ : ℝ) : ℝ := r * (1 - Real.cos ψ)

/-- The sine shear shift `r * (1 - Real.sin ψ)`. -/
@[expose] noncomputable def sinShift (r ψ : ℝ) : ℝ := r * (1 - Real.sin ψ)

/-- Definitional expansion of `cosShift`. -/
lemma cosShift_def (r ψ : ℝ) : cosShift r ψ = r * (1 - Real.cos ψ) := rfl

/-- Definitional expansion of `sinShift`. -/
lemma sinShift_def (r ψ : ℝ) : sinShift r ψ = r * (1 - Real.sin ψ) := rfl

/-- Evaluation of `cosShift` at `0`. -/
@[simp, grind =] lemma cosShift_zero (r : ℝ) : cosShift r 0 = 0 := by simp [cosShift_def]

/-- Evaluation of `cosShift` at `π / 2`. -/
@[simp, grind =] lemma cosShift_pi_div_two (r : ℝ) : cosShift r (Real.pi / 2) = r := by
  simp [cosShift_def]

/-- Evaluation of `cosShift` at `π`. -/
@[simp, grind =] lemma cosShift_pi (r : ℝ) : cosShift r Real.pi = 2 * r := by
  rw [cosShift_def, Real.cos_pi]; ring

/-- Evaluation of `cosShift` at radius `0`. -/
@[simp, grind =] lemma cosShift_zero_radius (ψ : ℝ) : cosShift 0 ψ = 0 := by simp [cosShift_def]

/-- Evaluation of `sinShift` at `0`. -/
@[simp, grind =] lemma sinShift_zero (r : ℝ) : sinShift r 0 = r := by simp [sinShift_def]

/-- Evaluation of `sinShift` at `π / 2`. -/
@[simp, grind =] lemma sinShift_pi_div_two (r : ℝ) : sinShift r (Real.pi / 2) = 0 := by
  simp [sinShift_def]

/-- Evaluation of `sinShift` at radius `0`. -/
@[simp, grind =] lemma sinShift_zero_radius (ψ : ℝ) : sinShift 0 ψ = 0 := by simp [sinShift_def]

/-- Complementary-angle identity relating `sinShift` and `cosShift`. -/
lemma sinShift_eq_cosShift_sub (r ψ : ℝ) : sinShift r ψ = cosShift r (Real.pi / 2 - ψ) := by
  rw [sinShift_def, cosShift_def, Real.cos_pi_div_two_sub]

/-- Reflection of `cosShift` across `π / 2`. -/
lemma cosShift_pi_sub (r ψ : ℝ) : cosShift r (Real.pi - ψ) = r * (1 + Real.cos ψ) := by
  rw [cosShift_def, Real.cos_pi_sub]; ring

/-- Difference between cosine and sine shear shifts. -/
lemma cosShift_sub_sinShift (r ψ : ℝ) :
    cosShift r ψ - sinShift r ψ = r * (Real.sin ψ - Real.cos ψ) := by
  rw [cosShift_def, sinShift_def]; ring

/-- Difference between sine and cosine shear shifts. -/
lemma sinShift_sub_cosShift (r ψ : ℝ) :
    sinShift r ψ - cosShift r ψ = r * (Real.cos ψ - Real.sin ψ) := by
  rw [cosShift_def, sinShift_def]; ring

/-- Nonnegativity of `cosShift` for nonnegative radius `r`. -/
lemma cosShift_nonneg {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) : 0 ≤ cosShift r ψ :=
  mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one ψ))

/-- Nonnegativity of `sinShift` for nonnegative radius `r`. -/
lemma sinShift_nonneg {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) : 0 ≤ sinShift r ψ :=
  mul_nonneg hr (sub_nonneg.mpr (Real.sin_le_one ψ))

variable {F : ℝ → ℝ} {r c w : ℝ}

private lemma eq_zero_of_support_Icc_of_not_nonneg (hw : ¬ 0 ≤ w)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) (t : ℝ) : F t = 0 :=
  hF_supp t fun h ↦ hw (by linarith [h.1, h.2])

private lemma sq_sub_le_sq_of_mem_Icc {u v : ℝ} (hu : u ∈ Set.Icc c (c + w))
    (hv : v ∈ Set.Icc c (c + w)) : (v - u) ^ 2 ≤ w ^ 2 := by
  nlinarith [hu.1, hu.2, hv.1, hv.2]

private lemma sin_cos_pos_of_mem_Ioo_pi_div_two {ψ : ℝ} (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin ψ ∧ 0 < Real.cos ψ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hψ.1 (lt_trans hψ.2 (half_lt_self Real.pi_pos)),
   Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hψ.1, hψ.2⟩⟩

private lemma hasDerivAt_sinShift_sub_cosShift (r ψ : ℝ) :
    HasDerivAt (fun s ↦ sinShift r s - cosShift r s) (-r * (Real.sin ψ + Real.cos ψ)) ψ := by
  rw [show (fun s ↦ sinShift r s - cosShift r s) = fun s ↦ r * (Real.cos s - Real.sin s) from
    funext (sinShift_sub_cosShift r)]
  convert ((Real.hasDerivAt_cos ψ).sub (Real.hasDerivAt_sin ψ)).const_mul r using 1; ring

private lemma strictAntiOn_sinShift_sub_cosShift (hr : 0 < r) :
    StrictAntiOn (fun s ↦ sinShift r s - cosShift r s) (Set.Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (fun ψ _ ↦ (hasDerivAt_sinShift_sub_cosShift r ψ).continuousAt.continuousWithinAt)
    fun ψ hψ ↦ ?_
  rw [interior_Icc] at hψ
  obtain ⟨hsin, hcos⟩ := sin_cos_pos_of_mem_Ioo_pi_div_two hψ
  rw [(hasDerivAt_sinShift_sub_cosShift r ψ).deriv]; nlinarith

private lemma injOn_Ioo_sinShift_sub_cosShift (hr : 0 < r) :
    InjOn (fun s ↦ sinShift r s - cosShift r s) (Set.Ioo 0 (Real.pi / 2)) :=
  (strictAntiOn_sinShift_sub_cosShift hr).injOn.mono Ioo_subset_Icc_self

private lemma adjacent_deriv_sq_add_diff_sq (r ψ : ℝ) :
    (sinShift r ψ - cosShift r ψ) ^ 2 + (-r * (Real.sin ψ + Real.cos ψ)) ^ 2 = 2 * r ^ 2 := by
  rw [sinShift_sub_cosShift]; nlinarith [Real.sin_sq_add_cos_sq ψ]

private lemma radius_le_abs_adjacent_deriv (hr : 0 < r) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) : r ≤ |-r * (Real.sin ψ + Real.cos ψ)| := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pos_of_mem_Ioo_pi_div_two hψ
  simpa only [Real.sqrt_sq hr.le, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
    (show r ^ 2 ≤ (-r * (Real.sin ψ + Real.cos ψ)) ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq ψ, mul_nonneg hsin.le hcos.le])

/-- Bochner integrability of the adjacent-branch shift-correlation integral on `[0, π / 2]`. -/
theorem integrableOn_integral_mul_cosShift_sinShift (hr : 0 < r) (hF : Measurable F)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume) :
    IntegrableOn (fun ψ ↦ ∫ t, F (t + cosShift r ψ) * F (t + sinShift r ψ))
      (Set.Icc 0 (Real.pi / 2)) volume :=
  integrableOn_integral_shift_correlation (S_F := Set.univ) (S_G := Set.univ)
    (δ' := fun ψ ↦ -r * (Real.sin ψ + Real.cos ψ)) hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_sinShift_sub_cosShift hr)
    (fun ψ _ ↦ hasDerivAt_sinShift_sub_cosShift r ψ) hr
    (fun _ h ↦ False.elim (h trivial)) (fun _ h ↦ False.elim (h trivial))
    (fun _ hψ _ ↦ radius_le_abs_adjacent_deriv hr hψ)

/-- General upper bound `(1 / r) * (∫ F)^2` for the adjacent-branch shift correlation. -/
theorem setIntegral_mul_cosShift_sinShift_le (hr : 0 < r) (hF : Measurable F)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume) :
    ∫ ψ in Set.Icc 0 (Real.pi / 2), ∫ t, F (t + cosShift r ψ) * F (t + sinShift r ψ) ≤
      (1 / r) * (∫ u, F u) ^ 2 := by
  simpa only [sq, mul_assoc] using setIntegral_shift_correlation_le
    (S_F := Set.univ) (S_G := Set.univ) (δ' := fun ψ ↦ -r * (Real.sin ψ + Real.cos ψ))
    hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_sinShift_sub_cosShift hr)
    (fun ψ _ ↦ hasDerivAt_sinShift_sub_cosShift r ψ) hr
    (fun _ h ↦ False.elim (h trivial)) (fun _ h ↦ False.elim (h trivial))
    (fun _ hψ _ ↦ radius_le_abs_adjacent_deriv hr hψ)

/-- Parametric support-dependent upper bound for the adjacent-branch shift correlation on
`[0, π / 2]` when `F` is supported in `[c, c + w]` with `0 ≤ w ≤ r`. -/
theorem setIntegral_mul_cosShift_sinShift_le_of_support (hr : 0 < r) (hw0 : 0 ≤ w) (hwr : w ≤ r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    ∫ ψ in Set.Icc 0 (Real.pi / 2), ∫ t, F (t + cosShift r ψ) * F (t + sinShift r ψ) ≤
      (1 / Real.sqrt (2 * r ^ 2 - w ^ 2)) * (∫ u, F u) ^ 2 := by
  have hm : 0 < Real.sqrt (2 * r ^ 2 - w ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hle := setIntegral_shift_correlation_le
    (S_F := Set.Icc c (c + w)) (S_G := Set.Icc c (c + w))
    (δ' := fun ψ ↦ -r * (Real.sin ψ + Real.cos ψ)) hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_sinShift_sub_cosShift hr)
    (fun ψ _ ↦ hasDerivAt_sinShift_sub_cosShift r ψ) hm hF_supp hF_supp ?_
  · simpa only [sq, mul_assoc] using hle
  · rintro ψ _ ⟨u, hu, v, hv, hvu⟩
    have hdiff_sq : (sinShift r ψ - cosShift r ψ) ^ 2 ≤ w ^ 2 :=
      hvu ▸ sq_sub_le_sq_of_mem_Icc hu hv
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [adjacent_deriv_sq_add_diff_sq r ψ])

/-- Sharp adjacent-branch upper bound `(3 / (r * √14)) * (∫ F)^2` when `w ≤ (2 / 3) * r`. -/
theorem setIntegral_mul_cosShift_sinShift_le_sharp (hr : 0 < r) (hwr : w ≤ (2 / 3) * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    ∫ ψ in Set.Icc 0 (Real.pi / 2), ∫ t, F (t + cosShift r ψ) * F (t + sinShift r ψ) ≤
      (3 / (r * Real.sqrt 14)) * (∫ u, F u) ^ 2 := by
  by_cases hw0 : 0 ≤ w
  · have hbase := setIntegral_mul_cosShift_sinShift_le_of_support (w := (2 / 3) * r) hr
      (by positivity) (by linarith) hF hF_nonneg hF_int fun t ht ↦
      hF_supp t fun hmem ↦ ht ⟨hmem.1, le_trans hmem.2 (by linarith)⟩
    have hconst : 1 / Real.sqrt (2 * r ^ 2 - ((2 / 3) * r) ^ 2) = 3 / (r * Real.sqrt 14) := by
      rw [show 2 * r ^ 2 - ((2 / 3) * r) ^ 2 = (r / 3) ^ 2 * 14 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hr.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 14)).ne']
    simpa only [hconst] using hbase
  · simp [eq_zero_of_support_Icc_of_not_nonneg hw0 hF_supp]

/-- Lower bound `(1 / (r * √2)) * (∫ F)^2` for the adjacent-branch shift correlation on
`[0, π / 2]` when `F` is supported in `[c, c + w]` with `w ≤ r`. -/
theorem setIntegral_mul_cosShift_sinShift_ge (hr : 0 < r) (hwr : w ≤ r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    (1 / (r * Real.sqrt 2)) * (∫ u, F u) ^ 2 ≤
      ∫ ψ in Set.Icc 0 (Real.pi / 2), ∫ t, F (t + cosShift r ψ) * F (t + sinShift r ψ) := by
  have hM : 0 < r * Real.sqrt 2 := mul_pos hr (Real.sqrt_pos.mpr (by norm_num))
  have hge := setIntegral_shift_correlation_ge_of_integrableOn
    (S_F := Set.Icc c (c + w)) (S_G := Set.Icc c (c + w))
    (δ' := fun ψ ↦ -r * (Real.sin ψ + Real.cos ψ)) hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_sinShift_sub_cosShift hr)
    (fun ψ _ ↦ hasDerivAt_sinShift_sub_cosShift r ψ) hM ?_ hF_supp hF_supp ?_
    (integrableOn_integral_mul_cosShift_sinShift hr hF hF_nonneg hF_int)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ψ hψ ↦ by
      obtain ⟨hsin, hcos⟩ := sin_cos_pos_of_mem_Ioo_pi_div_two hψ; nlinarith)
  · simpa only [sq, mul_assoc] using hge
  · intro ψ _
    have h2 : (r * Real.sqrt 2) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM.le]
    exact Real.sqrt_le_sqrt
      (by nlinarith [adjacent_deriv_sq_add_diff_sq r ψ, sq_nonneg (sinShift r ψ - cosShift r ψ)])
  · intro u hu v hv
    refine intermediate_value_Icc' (half_pos Real.pi_pos).le
      (fun ψ _ ↦ (hasDerivAt_sinShift_sub_cosShift r ψ).continuousAt.continuousWithinAt) ?_
    simp only [sinShift_pi_div_two, cosShift_pi_div_two, zero_sub, sinShift_zero, cosShift_zero,
      sub_zero, mem_Icc]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private lemma opposite_shift_symm (F : ℝ → ℝ) (r ψ : ℝ) :
    ∫ t, F (t + r * (1 - Real.cos (Real.pi - ψ))) * F (t + r * (1 + Real.cos (Real.pi - ψ))) =
      ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) :=
  integral_congr_ae <| ae_of_all _ fun _ ↦ by
    dsimp only; rw [Real.cos_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

private lemma integrableOn_Icc_pi_of_symm {g : ℝ → ℝ} (hsymm : ∀ ψ, g (Real.pi - ψ) = g ψ)
    (hint : IntegrableOn g (Set.Icc 0 (Real.pi / 2)) volume) :
    IntegrableOn g (Set.Icc 0 Real.pi) volume := by
  have hint1 : IntervalIntegrable g volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (half_pos Real.pi_pos).le).mpr hint
  have hint2 : IntervalIntegrable g volume (Real.pi / 2) Real.pi := by
    have hcomp := hint1.comp_sub_left Real.pi
    rw [show (fun x ↦ g (Real.pi - x)) = g from funext hsymm, sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    exact hcomp.symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mp (hint1.trans hint2)

/-- Reflection symmetry on `[0, π]` vs `[0, π / 2]` for the opposite-branch shift correlation. -/
theorem setIntegral_Icc_pi_mul_cos_sub_add_eq_two_mul (F : ℝ → ℝ) (r : ℝ) :
    ∫ ψ in Set.Icc 0 Real.pi,
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) =
      2 * ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) := by
  set g : ℝ → ℝ := fun ψ ↦ ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ))
  have hsymm : ∀ ψ, g (Real.pi - ψ) = g ψ := opposite_shift_symm F r
  have hhalf0 : (0 : ℝ) ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  by_cases hint : IntegrableOn g (Set.Icc 0 (Real.pi / 2)) volume
  · have hint1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf0).mpr hint
    have hint2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (half_lt_self Real.pi_pos).le).mpr
      ((integrableOn_Icc_pi_of_symm hsymm hint).mono_set (Icc_subset_Icc_left hhalf0))
    have hright : ∫ ψ in (Real.pi / 2)..Real.pi, g ψ = ∫ ψ in (0 : ℝ)..(Real.pi / 2), g ψ := by
      have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [show (fun x ↦ g (Real.pi - x)) = g from funext hsymm, sub_zero,
        show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
      exact hc.symm
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhalf0,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hright]; ring
  · have hnot : ¬ IntegrableOn g (Set.Icc 0 Real.pi) volume :=
      fun h ↦ hint (h.mono_set (Icc_subset_Icc_right (half_lt_self Real.pi_pos).le))
    rw [integral_undef hnot, integral_undef hint, mul_zero]

private lemma hasDerivAt_opposite_shift_diff (r ψ : ℝ) :
    HasDerivAt (fun s ↦ r * (1 + Real.cos s) - r * (1 - Real.cos s))
      (-2 * r * Real.sin ψ) ψ := by
  rw [show (fun s ↦ r * (1 + Real.cos s) - r * (1 - Real.cos s)) = fun s ↦ 2 * r * Real.cos s from
    funext fun _ ↦ by ring]
  convert (Real.hasDerivAt_cos ψ).const_mul (2 * r) using 1; ring

private lemma strictAntiOn_opposite_shift_diff (hr : 0 < r) :
    StrictAntiOn (fun s ↦ r * (1 + Real.cos s) - r * (1 - Real.cos s)) (Set.Icc 0 Real.pi) :=
  fun _ hx _ hy hxy ↦ by nlinarith [Real.strictAntiOn_cos hx hy hxy]

private lemma injOn_Ioo_opposite_shift_diff (hr : 0 < r) :
    InjOn (fun s ↦ r * (1 + Real.cos s) - r * (1 - Real.cos s)) (Set.Ioo 0 Real.pi) :=
  (strictAntiOn_opposite_shift_diff hr).injOn.mono Ioo_subset_Icc_self

private lemma abs_opposite_deriv_le (hr : 0 < r) (ψ : ℝ) : |-2 * r * Real.sin ψ| ≤ 2 * r := by
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr]
  nlinarith [Real.abs_sin_le_one ψ]

private lemma mem_image_opposite_shift_diff {u v : ℝ} (hwr : w ≤ 2 * r)
    (hu : u ∈ Set.Icc c (c + w)) (hv : v ∈ Set.Icc c (c + w)) :
    v - u ∈ (fun s ↦ r * (1 + Real.cos s) - r * (1 - Real.cos s)) '' Set.Icc 0 Real.pi := by
  refine intermediate_value_Icc' Real.pi_pos.le (by fun_prop) ?_
  simp only [Real.cos_pi, Real.cos_zero, mem_Icc]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private lemma sqrt_le_abs_opposite_deriv {ψ u v : ℝ} (hu : u ∈ Set.Icc c (c + w))
    (hv : v ∈ Set.Icc c (c + w)) (hvu : r * (1 + Real.cos ψ) - r * (1 - Real.cos ψ) = v - u) :
    Real.sqrt (4 * r ^ 2 - w ^ 2) ≤ |-2 * r * Real.sin ψ| := by
  have hdiff_sq : (r * (1 + Real.cos ψ) - r * (1 - Real.cos ψ)) ^ 2 ≤ w ^ 2 :=
    hvu ▸ sq_sub_le_sq_of_mem_Icc hu hv
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_add_cos_sq ψ])

/-- Bochner integrability on `[0, π]` of the opposite-branch shift correlation for `w < 2 * r`. -/
theorem integrableOn_integral_mul_cos_sub_add_Icc_pi (hr : 0 < r) (hwr : w < 2 * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    IntegrableOn (fun ψ ↦ ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)))
      (Set.Icc 0 Real.pi) volume := by
  by_cases hw0 : 0 ≤ w
  · exact integrableOn_integral_shift_correlation
      (S_F := Set.Icc c (c + w)) (S_G := Set.Icc c (c + w))
      (δ' := fun ψ ↦ -2 * r * Real.sin ψ) hF hF hF_nonneg hF_nonneg hF_int hF_int
      (injOn_Ioo_opposite_shift_diff hr)
      (fun ψ _ ↦ hasDerivAt_opposite_shift_diff r ψ) (Real.sqrt_pos.mpr (by nlinarith))
      hF_supp hF_supp (fun _ _ ⟨_, hu, _, hv, hvu⟩ ↦ sqrt_le_abs_opposite_deriv hu hv hvu)
  · simp [eq_zero_of_support_Icc_of_not_nonneg hw0 hF_supp]

/-- Bochner integrability on `[0, π / 2]` of the opposite-branch shift correlation for
`w < 2 * r`. -/
theorem integrableOn_integral_mul_cos_sub_add (hr : 0 < r) (hwr : w < 2 * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    IntegrableOn (fun ψ ↦ ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)))
      (Set.Icc 0 (Real.pi / 2)) volume :=
  (integrableOn_integral_mul_cos_sub_add_Icc_pi hr hwr hF hF_nonneg hF_int hF_supp).mono_set
    (Icc_subset_Icc_right (half_lt_self Real.pi_pos).le)

/-- Bochner-integral lower bound `(1 / (4 * r)) * (∫ F)^2` for the opposite-branch shift
correlation on `[0, π / 2]` when `w ≤ 2 * r` and the outer integral is Bochner integrable. -/
theorem setIntegral_mul_cos_sub_add_ge_of_integrableOn (hr : 0 < r) (hwr : w ≤ 2 * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0)
    (hint : IntegrableOn
      (fun ψ ↦ ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)))
      (Set.Icc 0 (Real.pi / 2)) volume) :
    (1 / (4 * r)) * (∫ u, F u) ^ 2 ≤
      ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) := by
  have hge_pi := setIntegral_shift_correlation_ge_of_integrableOn
    (S_F := Set.Icc c (c + w)) (S_G := Set.Icc c (c + w))
    (δ' := fun ψ ↦ -2 * r * Real.sin ψ) hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_opposite_shift_diff hr)
    (fun ψ _ ↦ hasDerivAt_opposite_shift_diff r ψ) (by positivity : (0 : ℝ) < 2 * r)
    (fun ψ _ ↦ abs_opposite_deriv_le hr ψ) hF_supp hF_supp
    (fun _ hu _ hv ↦ mem_image_opposite_shift_diff hwr hu hv)
    (integrableOn_Icc_pi_of_symm (opposite_shift_symm F r) hint)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ψ hψ ↦ by
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2])
  rw [setIntegral_Icc_pi_mul_cos_sub_add_eq_two_mul] at hge_pi
  linarith [show (1 / (4 * r)) * (∫ u, F u) ^ 2 =
    (1 / 2) * ((1 / (2 * r)) * (∫ u, F u) * (∫ u, F u)) by ring]

/-- Bochner-integral lower bound `(1 / (4 * r)) * (∫ F)^2` for the opposite-branch shift
correlation on `[0, π / 2]` when `F` is supported in `[c, c + w]` with `w < 2 * r`. -/
theorem setIntegral_mul_cos_sub_add_ge (hr : 0 < r) (hwr : w < 2 * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    (1 / (4 * r)) * (∫ u, F u) ^ 2 ≤
      ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) :=
  setIntegral_mul_cos_sub_add_ge_of_integrableOn hr hwr.le hF hF_nonneg hF_int hF_supp
    (integrableOn_integral_mul_cos_sub_add hr hwr hF hF_nonneg hF_int hF_supp)

/-- Parametric support-dependent upper bound for the opposite-branch shift correlation on
`[0, π / 2]` when `F` is supported in `[c, c + w]` with `0 ≤ w < 2 * r`. -/
theorem setIntegral_mul_cos_sub_add_le_of_support (hr : 0 < r) (hw0 : 0 ≤ w) (hwr : w < 2 * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) ≤
      (1 / (2 * Real.sqrt (4 * r ^ 2 - w ^ 2))) * (∫ u, F u) ^ 2 := by
  have hm : 0 < Real.sqrt (4 * r ^ 2 - w ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hle_pi := setIntegral_shift_correlation_le
    (S_F := Set.Icc c (c + w)) (S_G := Set.Icc c (c + w))
    (δ' := fun ψ ↦ -2 * r * Real.sin ψ) hF hF hF_nonneg hF_nonneg hF_int hF_int
    (injOn_Ioo_opposite_shift_diff hr)
    (fun ψ _ ↦ hasDerivAt_opposite_shift_diff r ψ) hm hF_supp hF_supp
    (fun _ _ ⟨_, hu, _, hv, hvu⟩ ↦ sqrt_le_abs_opposite_deriv hu hv hvu)
  rw [setIntegral_Icc_pi_mul_cos_sub_add_eq_two_mul] at hle_pi
  linarith [show (1 / (2 * Real.sqrt (4 * r ^ 2 - w ^ 2))) * (∫ u, F u) ^ 2 =
    (1 / 2) * ((1 / Real.sqrt (4 * r ^ 2 - w ^ 2)) * (∫ u, F u) * (∫ u, F u)) by ring]

/-- Sharp opposite-branch upper bound `(3 / (8 * r * √2)) * (∫ F)^2` on `[0, π / 2]` when
`w ≤ (2 / 3) * r`. -/
theorem setIntegral_mul_cos_sub_add_le_sharp (hr : 0 < r) (hwr : w ≤ (2 / 3) * r)
    (hF : Measurable F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume)
    (hF_supp : ∀ t ∉ Set.Icc c (c + w), F t = 0) :
    ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + r * (1 - Real.cos ψ)) * F (t + r * (1 + Real.cos ψ)) ≤
      (3 / (8 * r * Real.sqrt 2)) * (∫ u, F u) ^ 2 := by
  by_cases hw0 : 0 ≤ w
  · have hbase := setIntegral_mul_cos_sub_add_le_of_support (w := (2 / 3) * r) hr (by positivity)
      (by linarith) hF hF_nonneg hF_int fun t ht ↦
      hF_supp t fun hmem ↦ ht ⟨hmem.1, le_trans hmem.2 (by linarith)⟩
    have hconst : 1 / (2 * Real.sqrt (4 * r ^ 2 - ((2 / 3) * r) ^ 2)) =
        3 / (8 * r * Real.sqrt 2) := by
      rw [show 4 * r ^ 2 - ((2 / 3) * r) ^ 2 = (4 * r / 3) ^ 2 * 2 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hr.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
    simpa only [hconst] using hbase
  · simp [eq_zero_of_support_Icc_of_not_nonneg hw0 hF_supp]

end TrigonometricShearShifts

/-! ### Part 3: Active non-vacuity witness -/

section NonVacuityWitness

/-- Active non-vacuity witness on `F = 1_{[1/2, 1]}` at `r = 3 / 4, w = 1 / 2`. -/
theorem shift_correlation_indicator_witness :
    let F : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    (∫ u, F u = 1 / 2) ∧
    (1 / (3 * Real.sqrt 2) ≤
        ∫ ψ in Set.Icc 0 (Real.pi / 2),
          ∫ t, F (t + cosShift (3 / 4) ψ) * F (t + sinShift (3 / 4) ψ) ∧
      ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + cosShift (3 / 4) ψ) * F (t + sinShift (3 / 4) ψ) ≤ 1 / Real.sqrt 14) ∧
    (1 / 12 ≤
        ∫ ψ in Set.Icc 0 (Real.pi / 2),
          ∫ t, F (t + (3 / 4) * (1 - Real.cos ψ)) * F (t + (3 / 4) * (1 + Real.cos ψ)) ∧
      ∫ ψ in Set.Icc 0 (Real.pi / 2),
        ∫ t, F (t + (3 / 4) * (1 - Real.cos ψ)) * F (t + (3 / 4) * (1 + Real.cos ψ)) ≤
          1 / (8 * Real.sqrt 2)) := by
  intro F
  have hF_meas : Measurable F := measurable_const.indicator measurableSet_Icc
  have hF_nn : ∀ t, 0 ≤ F t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hF_int : Integrable F volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hF_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 2), F t = 0 := fun t ht ↦
    Set.indicator_of_notMem (by rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at ht) _
  have hmass : ∫ u, F u = 1 / 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hadj_ge := setIntegral_mul_cosShift_sinShift_ge (r := 3 / 4) (c := 1 / 2) (w := 1 / 2)
    (by norm_num) (by norm_num) hF_meas hF_nn hF_int hF_supp
  have hadj_le := setIntegral_mul_cosShift_sinShift_le_sharp (r := 3 / 4) (c := 1 / 2) (w := 1 / 2)
    (by norm_num) (by norm_num) hF_meas hF_nn hF_int hF_supp
  have hopp_ge := setIntegral_mul_cos_sub_add_ge (r := 3 / 4) (c := 1 / 2) (w := 1 / 2)
    (by norm_num) (by norm_num) hF_meas hF_nn hF_int hF_supp
  have hopp_le := setIntegral_mul_cos_sub_add_le_sharp (r := 3 / 4) (c := 1 / 2) (w := 1 / 2)
    (by norm_num) (by norm_num) hF_meas hF_nn hF_int hF_supp
  rw [hmass] at hadj_ge hadj_le hopp_ge hopp_le
  refine ⟨hmass, ⟨by convert hadj_ge using 1; ring, by convert hadj_le using 1; ring⟩,
    ⟨by convert hopp_ge using 1; norm_num, by convert hopp_le using 1; ring⟩⟩

end NonVacuityWitness

end MeasureTheory
