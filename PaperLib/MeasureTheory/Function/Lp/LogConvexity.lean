/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Log-Convexity of `Lᵖ` Norms and Weighted Moment Interpolation

This module develops two closely related interpolation inequalities derived from Hölder's
inequality, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on arbitrary measure spaces `(α, μ)`:

1. **`Lᵖ` log-convexity interpolation (`PaperLib.MeasureTheory.eLpNorm_interp_toReal`)**:
   if `f ∈ L^q(μ) ∩ L^r(μ)` and `p⁻¹ = (1 - θ) q⁻¹ + θ r⁻¹` for `θ ∈ [0, 1]`, then
   `f ∈ L^p(μ)` and the interpolation inequality holds both in `ℝ≥0∞` and for the `.toReal`
   projections.
2. **Weighted moment interpolation
   (`PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le_of_convex`,
   `PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le`,
   `PaperLib.MeasureTheory.integrable_and_integral_norm_rpow_mul_rpow_le`,
   `PaperLib.MeasureTheory.integrable_and_integral_norm_rpow_mul_rpow_le_of_le`)**:
   logarithmic convexity of `a ↦ ∫ x, w x ^ a * g x ∂μ` on `[0, ∞)` for a.e. nonnegative
   functions `w, g : α → ℝ`, together with its order-based form and specialization to radial
   norm weights `w x = ‖x‖` and `g x = ‖f x‖ ^ r`.

## Main results

* `PaperLib.MeasureTheory.eLpNorm_interp_toReal`: `L^p` log-convexity interpolation for `MemLp`,
  `eLpNorm`, and `(eLpNorm _ _ _).toReal`.
* `PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le_of_convex`: weighted moment
  interpolation in convex-combination form for `θ ∈ [0, 1]`.
* `PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le`: weighted moment interpolation in
  order form for `0 ≤ a ≤ b ≤ c` with `a < c`.
* `PaperLib.MeasureTheory.integrable_and_integral_norm_rpow_mul_rpow_le`: radial norm moment
  interpolation in convex-combination form.
* `PaperLib.MeasureTheory.integrable_and_integral_norm_rpow_mul_rpow_le_of_le`: radial norm moment
  interpolation in order form.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`), Chapter 4.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014 (DOI: `10.1007/978-1-4939-1194-3`), Section 1.1.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 30, Springer, 1961 (DOI: `10.1007/978-3-642-64971-4`), Chapter 1.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer, 2018 (DOI: `10.1007/978-3-319-78337-6`).

## Tags

Lp space, log-convexity, interpolation, Hölder inequality, moment inequality
-/

public section

open _root_.MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section LpLogConvexity

/-- **`Lᵖ` log-convexity interpolation:** if `f ∈ L^q(μ) ∩ L^r(μ)` and
`p⁻¹ = (1 - θ) q⁻¹ + θ r⁻¹` with `θ ∈ [0, 1]`, then `f ∈ L^p(μ)` and both the `ℝ≥0∞` and
`.toReal` `Lᵖ` interpolation bounds hold. -/
theorem eLpNorm_interp_toReal {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {p q r : ℝ≥0∞} {θ : ℝ} {f : α → G}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hpqr : p⁻¹ = ENNReal.ofReal (1 - θ) * q⁻¹ + ENNReal.ofReal θ * r⁻¹)
    (hq : MemLp f q μ) (hr : MemLp f r μ) :
    MemLp f p μ ∧
      eLpNorm f p μ ≤ eLpNorm f q μ ^ (1 - θ) * eLpNorm f r μ ^ θ ∧
      (eLpNorm f p μ).toReal ≤ (eLpNorm f q μ).toReal ^ (1 - θ) * (eLpNorm f r μ).toReal ^ θ := by
  have hle := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) hθ hpqr
  have hnt : eLpNorm f q μ ^ (1 - θ) * eLpNorm f r μ ^ θ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hq.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hθ.1 hr.eLpNorm_ne_top)
  refine ⟨memLp_iff.2 (hle.trans_lt hnt.lt_top), hle, ?_⟩
  have htoReal := ENNReal.toReal_mono hnt hle
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal

end LpLogConvexity

section WeightedMoment

private lemma rpow_convex_mul_rpow_eq {w g a b c θ : ℝ}
    (hw : 0 ≤ w) (hg : 0 ≤ g) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hb : b = (1 - θ) * a + θ * c) :
    (w ^ a * g) ^ (1 - θ) * (w ^ c * g) ^ θ = w ^ b * g := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hwa : 0 ≤ w ^ a := Real.rpow_nonneg hw a
  have hwc : 0 ≤ w ^ c := Real.rpow_nonneg hw c
  rw [Real.mul_rpow hwa hg, Real.mul_rpow hwc hg]
  have hg_mul : g ^ (1 - θ) * g ^ θ = g := by
    rw [← Real.rpow_add_of_nonneg hg h1θ.le hθ0.le, sub_add_cancel, Real.rpow_one]
  have hw_a : (w ^ a) ^ (1 - θ) = w ^ ((1 - θ) * a) := by
    rw [← Real.rpow_mul hw, mul_comm a (1 - θ)]
  have hw_c : (w ^ c) ^ θ = w ^ (θ * c) := by
    rw [← Real.rpow_mul hw, mul_comm c θ]
  have hw_mul : (w ^ a) ^ (1 - θ) * (w ^ c) ^ θ = w ^ b := by
    rw [hw_a, hw_c, ← Real.rpow_add_of_nonneg hw (mul_nonneg h1θ.le ha) (mul_nonneg hθ0.le hc),
      ← hb]
  calc
    (w ^ a) ^ (1 - θ) * g ^ (1 - θ) * ((w ^ c) ^ θ * g ^ θ)
        = ((w ^ a) ^ (1 - θ) * (w ^ c) ^ θ) * (g ^ (1 - θ) * g ^ θ) := by ring
    _ = w ^ b * g := by rw [hw_mul, hg_mul]

/-- **Weighted moment interpolation (convex form):** for a.e. nonnegative `w, g : α → ℝ` and
exponents `a, c ≥ 0`, `θ ∈ [0, 1]`, `b = (1 - θ) * a + θ * c`, integrability of `w ^ a * g` and
`w ^ c * g` implies integrability of `w ^ b * g` and the log-convexity integral bound. -/
theorem integrable_and_integral_rpow_mul_le_of_convex {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ}
    (hw : AEStronglyMeasurable w μ) (hg : AEStronglyMeasurable g μ)
    (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {a b c θ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hb : b = (1 - θ) * a + θ * c)
    (hia : Integrable (fun x ↦ w x ^ a * g x) μ)
    (hic : Integrable (fun x ↦ w x ^ c * g x) μ) :
    Integrable (fun x ↦ w x ^ b * g x) μ ∧
      ∫ x, w x ^ b * g x ∂μ ≤
        (∫ x, w x ^ a * g x ∂μ) ^ (1 - θ) * (∫ x, w x ^ c * g x ∂μ) ^ θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hba : b = a := by linarith
    subst hba
    refine ⟨hia, ?_⟩
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, le_refl]
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have hbc : b = c := by linarith
    subst hbc
    refine ⟨hic, ?_⟩
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, le_refl]
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set p : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hp1 : 1 < p := one_lt_inv₀ h1θ |>.2 (sub_lt_self 1 hθ0)
  have hq1 : 1 < q := one_lt_inv₀ hθ0 |>.2 hθ1
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp1, by simp [p, q]⟩
  have htr : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hp1),
      ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hq1),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hconj.inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩
  let u : α → ℝ := fun x ↦ (w x ^ a * g x) ^ (1 - θ)
  let v : α → ℝ := fun x ↦ (w x ^ c * g x) ^ θ
  have hu_meas : AEStronglyMeasurable u μ :=
    (((hw.aemeasurable.pow_const a).aestronglyMeasurable.mul hg).aemeasurable.pow_const
      (1 - θ)).aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v μ :=
    (((hw.aemeasurable.pow_const c).aestronglyMeasurable.mul hg).aemeasurable.pow_const
      θ).aestronglyMeasurable
  have hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x := by
    filter_upwards [hw_nn, hg_nn] with x hwx hgx
    exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hwx a) hgx) (1 - θ)
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x := by
    filter_upwards [hw_nn, hg_nn] with x hwx hgx
    exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hwx c) hgx) θ
  have hu_rpow : (fun x ↦ u x ^ p) =ᵐ[μ] fun x ↦ w x ^ a * g x := by
    filter_upwards [hw_nn, hg_nn] with x hwx hgx
    have hnn : 0 ≤ w x ^ a * g x := mul_nonneg (Real.rpow_nonneg hwx a) hgx
    dsimp only [u]
    rw [← Real.rpow_mul hnn, mul_inv_cancel₀ h1θ.ne', Real.rpow_one]
  have hv_rpow : (fun x ↦ v x ^ q) =ᵐ[μ] fun x ↦ w x ^ c * g x := by
    filter_upwards [hw_nn, hg_nn] with x hwx hgx
    have hnn : 0 ≤ w x ^ c * g x := mul_nonneg (Real.rpow_nonneg hwx c) hgx
    dsimp only [v]
    rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have hu_norm_rpow : (fun x ↦ ‖u x‖ ^ p) =ᵐ[μ] fun x ↦ w x ^ a * g x := by
    filter_upwards [hu_nn, hu_rpow] with x hux hx
    rw [Real.norm_of_nonneg hux, hx]
  have hv_norm_rpow : (fun x ↦ ‖v x‖ ^ q) =ᵐ[μ] fun x ↦ w x ^ c * g x := by
    filter_upwards [hv_nn, hv_rpow] with x hvx hx
    rw [Real.norm_of_nonneg hvx, hx]
  have hu_mem : MemLp u (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hu_meas (ENNReal.ofReal_ne_zero_iff.2 (zero_lt_one.trans hp1))
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_lt_one.trans hp1).le]
    exact hia.congr hu_norm_rpow.symm
  have hv_mem : MemLp v (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hv_meas (ENNReal.ofReal_ne_zero_iff.2 (zero_lt_one.trans hq1))
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_lt_one.trans hq1).le]
    exact hic.congr hv_norm_rpow.symm
  have huv_eq : (fun x ↦ u x * v x) =ᵐ[μ] fun x ↦ w x ^ b * g x := by
    filter_upwards [hw_nn, hg_nn] with x hwx hgx
    exact rpow_convex_mul_rpow_eq hwx hgx ha hc hθ0 hθ1 hb
  have hint : Integrable (fun x ↦ w x ^ b * g x) μ :=
    (hu_mem.integrable_mul hv_mem).congr huv_eq
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hu_nn hv_nn hu_mem hv_mem
  rw [integral_congr_ae huv_eq] at hle
  refine ⟨hint, hle.trans_eq ?_⟩
  have hp_inv : 1 / p = 1 - θ := by simp [p]
  have hq_inv : 1 / q = θ := by simp [q]
  rw [hp_inv, hq_inv, integral_congr_ae hu_rpow, integral_congr_ae hv_rpow]

/-- **Weighted moment interpolation (order form):** for a.e. nonnegative `w, g : α → ℝ` and
exponents `0 ≤ a ≤ b ≤ c` with `a < c`, integrability of `w ^ a * g` and `w ^ c * g` implies
integrability of `w ^ b * g` and the log-convexity integral bound with exponents
`(c - b) / (c - a)` and `(b - a) / (c - a)`. -/
theorem integrable_and_integral_rpow_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ}
    (hw : AEStronglyMeasurable w μ) (hg : AEStronglyMeasurable g μ)
    (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (hia : Integrable (fun x ↦ w x ^ a * g x) μ)
    (hic : Integrable (fun x ↦ w x ^ c * g x) μ) :
    Integrable (fun x ↦ w x ^ b * g x) μ ∧
      ∫ x, w x ^ b * g x ∂μ ≤
        (∫ x, w x ^ a * g x ∂μ) ^ ((c - b) / (c - a)) *
          (∫ x, w x ^ c * g x ∂μ) ^ ((b - a) / (c - a)) := by
  have hca : 0 < c - a := sub_pos.2 hac
  set θ : ℝ := (b - a) / (c - a)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hab) hca.le, (div_le_one hca).2 (sub_le_sub_right hbc a)⟩
  have h1θ : 1 - θ = (c - b) / (c - a) := by
    rw [one_sub_div hca.ne']
    ring
  have hb : b = (1 - θ) * a + θ * c := by
    rw [h1θ]
    dsimp only [θ]
    field_simp [hca.ne']
    ring
  have hc : 0 ≤ c := ha.trans hac.le
  have h := integrable_and_integral_rpow_mul_le_of_convex hw hg hw_nn hg_nn ha hc hθ hb hia hic
  rwa [h1θ] at h

/-- **Weighted norm moment interpolation (convex form):** specialization of
`PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le_of_convex` to `w x = ‖x‖` and
`g x = ‖f x‖ ^ r`. -/
theorem integrable_and_integral_norm_rpow_mul_rpow_le {E G : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup G]
    {μ : Measure E} {f : E → G} (hf : AEStronglyMeasurable f μ)
    {r a b c θ : ℝ} (_hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hb : b = (1 - θ) * a + θ * c)
    (hia : Integrable (fun x ↦ ‖x‖ ^ a * ‖f x‖ ^ r) μ)
    (hic : Integrable (fun x ↦ ‖x‖ ^ c * ‖f x‖ ^ r) μ) :
    Integrable (fun x ↦ ‖x‖ ^ b * ‖f x‖ ^ r) μ ∧
      ∫ x, ‖x‖ ^ b * ‖f x‖ ^ r ∂μ ≤
        (∫ x, ‖x‖ ^ a * ‖f x‖ ^ r ∂μ) ^ (1 - θ) *
          (∫ x, ‖x‖ ^ c * ‖f x‖ ^ r ∂μ) ^ θ :=
  integrable_and_integral_rpow_mul_le_of_convex
    continuous_norm.aestronglyMeasurable
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable
    (Filter.Eventually.of_forall norm_nonneg)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) r)
    ha hc hθ hb hia hic

/-- **Weighted norm moment interpolation (order form):** specialization of
`PaperLib.MeasureTheory.integrable_and_integral_rpow_mul_le` to `w x = ‖x‖` and
`g x = ‖f x‖ ^ r` for `0 ≤ a ≤ b ≤ c` with `a < c`. -/
theorem integrable_and_integral_norm_rpow_mul_rpow_le_of_le {E G : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup G]
    {μ : Measure E} {f : E → G} (hf : AEStronglyMeasurable f μ)
    {r a b c : ℝ} (_hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (hia : Integrable (fun x ↦ ‖x‖ ^ a * ‖f x‖ ^ r) μ)
    (hic : Integrable (fun x ↦ ‖x‖ ^ c * ‖f x‖ ^ r) μ) :
    Integrable (fun x ↦ ‖x‖ ^ b * ‖f x‖ ^ r) μ ∧
      ∫ x, ‖x‖ ^ b * ‖f x‖ ^ r ∂μ ≤
        (∫ x, ‖x‖ ^ a * ‖f x‖ ^ r ∂μ) ^ ((c - b) / (c - a)) *
          (∫ x, ‖x‖ ^ c * ‖f x‖ ^ r ∂μ) ^ ((b - a) / (c - a)) :=
  integrable_and_integral_rpow_mul_le
    continuous_norm.aestronglyMeasurable
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable
    (Filter.Eventually.of_forall norm_nonneg)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) r)
    ha hab hbc hac hia hic

end WeightedMoment

section Examples

/-- Non-vacuity witness for `eLpNorm_interp_toReal` on two-point measure
`μ = Measure.dirac 1 + Measure.dirac 2` with `q = 2`, `r = 6`, `p = 3`, `θ = 1 / 2`. -/
example :
    let μ : Measure ℝ := Measure.dirac 1 + Measure.dirac 2
    let f : ℝ → ℝ := fun x ↦ x
    MemLp f 3 μ ∧
      eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1 - (1 / 2 : ℝ)) * eLpNorm f 6 μ ^ (1 / 2 : ℝ) ∧
      (eLpNorm f 3 μ).toReal ≤
        (eLpNorm f 2 μ).toReal ^ (1 - (1 / 2 : ℝ)) * (eLpNorm f 6 μ).toReal ^ (1 / 2 : ℝ) := by
  intro μ f
  have h2 : MemLp f 2 μ :=
    (memLp_dirac (show ‖f 1‖ₑ < ⊤ from eNorm_lt_top)).add_measure
      (memLp_dirac (show ‖f 2‖ₑ < ⊤ from eNorm_lt_top))
  have h6 : MemLp f 6 μ :=
    (memLp_dirac (show ‖f 1‖ₑ < ⊤ from eNorm_lt_top)).add_measure
      (memLp_dirac (show ‖f 2‖ₑ < ⊤ from eNorm_lt_top))
  refine eLpNorm_interp_toReal (p := 3) (q := 2) (r := 6) (θ := 1 / 2)
    (by norm_num) ?_ h2 h6
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
    ← mul_add, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ * (1 + (3 : ℝ≥0∞)⁻¹) by rw [mul_add, mul_one],
    show (1 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = 4 * (3 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.mul_inv_cancel (a := (3 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
    ← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
    mul_assoc ((2 : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Non-vacuity witness for `integrable_and_integral_norm_rpow_mul_rpow_le_of_le` on
`μ = Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2` with `a = 0`, `b = 2`, `c = 3`, `r = 2`,
exercising both `x = 0` (`‖0‖ = 0`) and `‖x‖ > 0`. -/
example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2
    let f : ℝ → ℝ := fun x ↦ x + 1
    Integrable (fun x ↦ ‖x‖ ^ (2 : ℝ) * ‖f x‖ ^ (2 : ℝ)) μ ∧
      ∫ x, ‖x‖ ^ (2 : ℝ) * ‖f x‖ ^ (2 : ℝ) ∂μ ≤
        (∫ x, ‖x‖ ^ (0 : ℝ) * ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (((3 : ℝ) - 2) / (3 - 0)) *
          (∫ x, ‖x‖ ^ (3 : ℝ) * ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (((2 : ℝ) - 0) / (3 - 0)) := by
  intro μ f
  have hf_meas : AEStronglyMeasurable f μ :=
    (measurable_id.add measurable_const).aestronglyMeasurable
  have hi0 : Integrable (fun x ↦ ‖x‖ ^ (0 : ℝ) * ‖f x‖ ^ (2 : ℝ)) μ :=
    ((integrable_dirac (eNorm_lt_top)).add_measure (integrable_dirac (eNorm_lt_top))).add_measure
      (integrable_dirac (eNorm_lt_top))
  have hi3 : Integrable (fun x ↦ ‖x‖ ^ (3 : ℝ) * ‖f x‖ ^ (2 : ℝ)) μ :=
    ((integrable_dirac (eNorm_lt_top)).add_measure (integrable_dirac (eNorm_lt_top))).add_measure
      (integrable_dirac (eNorm_lt_top))
  exact integrable_and_integral_norm_rpow_mul_rpow_le_of_le hf_meas (r := 2) (a := 0) (b := 2)
    (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi0 hi3

end Examples

end PaperLib.MeasureTheory
