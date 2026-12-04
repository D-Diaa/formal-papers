/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kružkov Sign Approximation and Periodic Weak-$*$ Space-Average Convergence

This module collects reusable analytic primitives for scalar conservation laws:

1. **Kružkov's smoothed sign approximation**: pointwise inequality
   `||a| - a * Real.sign b| ≤ 2 |a - b|`, $L^1$ mollified-sign error estimates on any
   finite-dimensional real normed space with an additive Haar measure (both explicit modulus bound
   and `sSup` $L^1$-continuity modulus forms), and the weighted integral comparison estimate.
2. **Periodic weak-$*$ space-average convergence**: for a spatially $\mathbb{Z}^d$-periodic
   bounded measurable function on $(0, \infty) \times \mathbb{R}^d$, rescaled spatial test
   integrals against a compactly supported continuous unit-mass kernel converge to the integral
   over $(0, \infty) \times [0, 1)^d$.

For the two-dimensional Murat–Tartar div–curl lemma, see
`PaperLib.Analysis.ConservationLaw.DivCurl2D`.

## Main declarations

* `ConservationLaw.abs_sub_mul_sign_le`: pointwise Kružkov sign-approximation inequality.
* `ConservationLaw.integral_abs_sub_mul_mollify_sign_le_of_bound`,
  `ConservationLaw.integral_abs_sub_mul_mollify_sign_le`: Kružkov's $L^1$ smoothed-sign estimate.
* `ConservationLaw.abs_integral_abs_mul_sub_integral_mul_mollify_le_of_bound`,
  `ConservationLaw.abs_integral_abs_mul_sub_integral_mul_mollify_le`: weighted Kružkov
  smoothed-sign comparison estimate.
* `ConservationLaw.unitCube`: the half-open unit periodicity cell $[0, 1)^d$ in
  `EuclideanSpace ℝ (Fin d)`, with membership, measurability, and volume API lemmas.
* `ConservationLaw.tendsto_rescaled_test_integral_periodic`: periodic weak-$*$ space-average
  convergence for rescaled compactly supported continuous kernels.
-/

@[expose] public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Kružkov's Smoothed Sign Approximation -/

section KruzkovSign

private lemma abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

/-- Pointwise Kružkov sign-approximation inequality: for all real `a, b`,
`||a| - a * Real.sign b| ≤ 2 * |a - b|`. -/
theorem abs_sub_mul_sign_le (a b : ℝ) : |(|a| - a * Real.sign b)| ≤ 2 * |a - b| := by
  have hb : b * Real.sign b = |b| := by
    rcases lt_trichotomy b 0 with h | rfl | h
    · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg_one]
    · simp
    · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]
  have hdecomp : |a| - a * Real.sign b = (|a| - |b|) - (a - b) * Real.sign b := by linarith [hb]
  rw [hdecomp]
  calc |(|a| - |b|) - (a - b) * Real.sign b|
      ≤ |(|a| - |b|)| + |(a - b) * Real.sign b| := abs_sub _ _
    _ ≤ |a - b| + |a - b| * |Real.sign b| := by
        rw [abs_mul]; exact add_le_add (abs_abs_sub_abs_le_abs_sub a b) le_rfl
    _ ≤ |a - b| + |a - b| * 1 := by gcongr; exact abs_realSign_le_one b
    _ = 2 * |a - b| := by ring

private lemma measurable_realSign : Measurable (Real.sign : ℝ → ℝ) := by
  have h : (Real.sign : ℝ → ℝ) = fun x ↦ if x < 0 then -1 else if 0 < x then 1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · simp
    · rw [Real.sign_of_pos hx, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma measurePreserving_shearSub (h : ℝ) :
    MeasurePreserving (fun p : E × E ↦ (p.1 - h • p.2, p.2)) (μ.prod μ) (μ.prod μ) := by
  have hmeas : Measurable (fun p : E × E ↦ (p.1 - h • p.2, p.2)) :=
    (measurable_fst.sub (measurable_const.smul measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hsec : MeasurableSet ((fun x : E ↦ (x, y)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  exact (measurePreserving_sub_right μ (h • y)).measure_preimage hsec.nullMeasurableSet

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma abs_integral_mollify_sign_le_one (w : E → ℝ) {β : E → ℝ} (hβ_int : Integrable β μ)
    (hβ_nn : ∀ y, 0 ≤ β y) (hβ_one : ∫ y, β y ∂μ = 1) (h : ℝ) (x : E) :
    |∫ y, β y * Real.sign (w (x - h • y)) ∂μ| ≤ 1 := by
  calc |∫ y, β y * Real.sign (w (x - h • y)) ∂μ|
      ≤ ∫ y, |β y * Real.sign (w (x - h • y))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, β y ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hβ_int
          (.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (hβ_nn y)]
        exact mul_le_of_le_one_right (hβ_nn y) (abs_realSign_le_one _)
    _ = 1 := hβ_one

private lemma integrable_uncurry_mul_sign {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (h : ℝ) :
    Integrable (fun p : E × E ↦ β p.2 * (w p.1 * Real.sign (w (p.1 - h • p.2)))) (μ.prod μ) := by
  have hshift_meas : AEStronglyMeasurable (fun p : E × E ↦ w (p.1 - h • p.2)) (μ.prod μ) :=
    (hw.aestronglyMeasurable.comp_fst (ν := μ)).comp_measurePreserving
      (measurePreserving_shearSub (μ := μ) h)
  have hsign_meas : AEStronglyMeasurable
      (fun p : E × E ↦ Real.sign (w (p.1 - h • p.2))) (μ.prod μ) :=
    (measurable_realSign.comp_aemeasurable hshift_meas.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ β p.2 * (w p.1 * Real.sign (w (p.1 - h • p.2)))) (μ.prod μ) :=
    (hβ_int.aestronglyMeasurable.comp_snd (μ := μ)).mul
      ((hw.aestronglyMeasurable.comp_fst (ν := μ)).mul hsign_meas)
  have hdom : Integrable (fun p : E × E ↦ |β p.2| * |w p.1|) (μ.prod μ) :=
    (hw.norm.mul_prod hβ_int.norm).congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, mul_comm])
  refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |β p.2| * (|w p.1| * |Real.sign (w (p.1 - h • p.2))|)
      ≤ |β p.2| * (|w p.1| * 1) := by gcongr; exact abs_realSign_le_one _
    _ = |β p.2| * |w p.1| := by ring

private lemma integrable_uncurry_mul_sub {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (h : ℝ) :
    Integrable (fun p : E × E ↦ β p.2 * |w (p.1 - h • p.2) - w p.1|) (μ.prod μ) := by
  have hbase_int : Integrable (fun p : E × E ↦ |β p.2| * |w p.1|) (μ.prod μ) :=
    (hw.norm.mul_prod hβ_int.norm).congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, mul_comm])
  have hshift_int : Integrable (fun p : E × E ↦ |β p.2| * |w (p.1 - h • p.2)|) (μ.prod μ) :=
    (measurePreserving_shearSub (μ := μ) h).integrable_comp_of_integrable hbase_int
  have hshift_meas : AEStronglyMeasurable (fun p : E × E ↦ w (p.1 - h • p.2)) (μ.prod μ) :=
    (hw.aestronglyMeasurable.comp_fst (ν := μ)).comp_measurePreserving
      (measurePreserving_shearSub (μ := μ) h)
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ β p.2 * |w (p.1 - h • p.2) - w p.1|) (μ.prod μ) :=
    (hβ_int.aestronglyMeasurable.comp_snd (μ := μ)).mul
      (hshift_meas.sub (hw.aestronglyMeasurable.comp_fst (ν := μ))).norm
  refine (hshift_int.add hbase_int).mono' hmeas (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  calc |β p.2| * |w (p.1 - h • p.2) - w p.1|
      ≤ |β p.2| * (|w (p.1 - h • p.2)| + |w p.1|) := by gcongr; exact abs_sub _ _
    _ = |β p.2| * |w (p.1 - h • p.2)| + |β p.2| * |w p.1| := by ring

private lemma aestronglyMeasurable_mul_mollify_sign {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (h : ℝ) :
    AEStronglyMeasurable (fun x ↦ w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ) μ := by
  refine (integrable_uncurry_mul_sign hw hβ_int h).aestronglyMeasurable.integral_prod_right'.congr
    (.of_forall fun x ↦ ?_)
  simp_rw [mul_left_comm (β _) (w x), integral_const_mul]

private lemma integrable_abs_sub_mul_mollify_sign {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (hβ_nn : ∀ y, 0 ≤ β y) (hβ_one : ∫ y, β y ∂μ = 1) (h : ℝ) :
    Integrable (fun x ↦ |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)|) μ := by
  have hm := aestronglyMeasurable_mul_mollify_sign hw hβ_int h
  refine (hw.norm.const_mul 2).mono' (hw.norm.aestronglyMeasurable.sub hm).norm
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have hc := abs_integral_mollify_sign_le_one w hβ_int hβ_nn hβ_one h x
  calc |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)|
      ≤ |(|w x|)| + |w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ| := abs_sub _ _
    _ = |w x| + |w x| * |∫ y, β y * Real.sign (w (x - h • y)) ∂μ| := by rw [abs_abs, abs_mul]
    _ ≤ |w x| + |w x| * 1 := by gcongr
    _ = 2 * ‖w x‖ := by rw [Real.norm_eq_abs]; ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma bddAbove_translation_modulus {w : E → ℝ} (hw : Integrable w μ) (h : ℝ) :
    BddAbove ((fun y : E ↦ ∫ x, |w (x - y) - w x| ∂μ) '' closedBall 0 h) := by
  refine ⟨2 * ∫ x, |w x| ∂μ, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  calc ∫ x, |w (x - y) - w x| ∂μ
      ≤ ∫ x, (|w (x - y)| + |w x|) ∂μ :=
        integral_mono ((hw.comp_sub_right y).sub hw).norm ((hw.comp_sub_right y).norm.add hw.norm)
          fun _ ↦ abs_sub _ _
    _ = (∫ x, |w (x - y)| ∂μ) + ∫ x, |w x| ∂μ := integral_add (hw.comp_sub_right y).norm hw.norm
    _ = 2 * ∫ x, |w x| ∂μ := by rw [integral_sub_right_eq_self (fun x ↦ |w x|) y]; ring

/-- **Kružkov's smoothed sign approximation lemma (explicit modulus bound).**
For an integrable function `w : E → ℝ`, a nonnegative unit-mass kernel `β` supported in the closed
unit ball, and `h > 0`, if every `L¹` translation error at step `‖y‖ ≤ h` is at most `ω`, then
`∫ x, ||w x| - w x * (∫ y, β y * Real.sign (w (x - h • y)))| ≤ 2 * ω`. -/
theorem integral_abs_sub_mul_mollify_sign_le_of_bound {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (hβ_nn : ∀ y, 0 ≤ β y) (hβ_supp : tsupport β ⊆ closedBall 0 1)
    (hβ_one : ∫ y, β y ∂μ = 1) {h ω : ℝ} (hh : 0 < h)
    (hω : ∀ y : E, ‖y‖ ≤ h → ∫ x, |w (x - y) - w x| ∂μ ≤ ω) :
    ∫ x, |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ ≤ 2 * ω := by
  have hprod_diff : Integrable (fun p : E × E ↦ 2 * (β p.2 * |w (p.1 - h • p.2) - w p.1|))
      (μ.prod μ) :=
    (integrable_uncurry_mul_sub hw hβ_int h).const_mul 2
  have hprod_sign := integrable_uncurry_mul_sign hw hβ_int h
  have hprod_abs : Integrable (fun p : E × E ↦ β p.2 * |w p.1|) (μ.prod μ) :=
    (hw.norm.mul_prod hβ_int).congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, mul_comm])
  have hdiff_int := integrable_abs_sub_mul_mollify_sign hw hβ_int hβ_nn hβ_one h
  have hpt : ∀ᵐ x ∂μ,
      |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ≤
        ∫ y, 2 * (β y * |w (x - h • y) - w x|) ∂μ := by
    filter_upwards [hprod_abs.prod_right_ae, hprod_sign.prod_right_ae,
      hprod_diff.prod_right_ae] with x h1 h2 h3
    have heq : |w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ =
        ∫ y, β y * (|w x| - w x * Real.sign (w (x - h • y))) ∂μ := by
      have hsub : (fun y ↦ β y * (|w x| - w x * Real.sign (w (x - h • y)))) =
          (fun y ↦ β y * |w x| - β y * (w x * Real.sign (w (x - h • y)))) := by ext y; ring
      rw [hsub, integral_sub h1 h2, integral_mul_const, hβ_one, one_mul]
      congr 1; simp_rw [mul_left_comm (β _) (w x), integral_const_mul]
    rw [heq]
    calc |∫ y, β y * (|w x| - w x * Real.sign (w (x - h • y))) ∂μ|
        ≤ ∫ y, |β y * (|w x| - w x * Real.sign (w (x - h • y)))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, 2 * (β y * |w (x - h • y) - w x|) ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) h3
            (.of_forall fun y ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hβ_nn y)]
          calc β y * |(|w x| - w x * Real.sign (w (x - h • y)))|
              ≤ β y * (2 * |w x - w (x - h • y)|) :=
                mul_le_mul_of_nonneg_left (abs_sub_mul_sign_le _ _) (hβ_nn y)
            _ = 2 * (β y * |w (x - h • y) - w x|) := by rw [abs_sub_comm]; ring
  calc ∫ x, |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ
      ≤ ∫ x, (∫ y, 2 * (β y * |w (x - h • y) - w x|) ∂μ) ∂μ :=
        integral_mono_ae hdiff_int hprod_diff.integral_prod_left hpt
    _ = ∫ y, (∫ x, 2 * (β y * |w (x - h • y) - w x|) ∂μ) ∂μ := integral_integral_swap hprod_diff
    _ = ∫ y, 2 * (β y * ∫ x, |w (x - h • y) - w x| ∂μ) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [integral_const_mul, integral_const_mul]
    _ ≤ ∫ y, 2 * (β y * ω) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun y ↦ ?_) ((hβ_int.mul_const ω).const_mul 2)
          (.of_forall fun y ↦ ?_)
        · exact mul_nonneg zero_le_two (mul_nonneg (hβ_nn y) (integral_nonneg fun _ ↦ abs_nonneg _))
        · by_cases hy : y ∈ closedBall (0 : E) 1
          · have hhy : ‖h • y‖ ≤ h := by
              rw [norm_smul, Real.norm_of_nonneg hh.le]
              exact mul_le_of_le_one_right hh.le (mem_closedBall_zero_iff.mp hy)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hω (h • y) hhy) (hβ_nn y)) zero_le_two
          · have hβ0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hβ_supp hmem)
            simp [hβ0]
    _ = 2 * ω := by rw [integral_const_mul, integral_mul_const, hβ_one, one_mul]

/-- **Kružkov's smoothed sign approximation lemma ($L^1$ continuity modulus form).**
For an integrable function `w : E → ℝ`, a nonnegative unit-mass kernel `β` supported in the closed
unit ball, and `h > 0`,
`∫ x, ||w x| - w x * (∫ y, β y * Real.sign (w (x - h • y)))| ≤ 2 * ω_w(h)`,
where `ω_w(h) = sSup ((fun y ↦ ∫ x, |w (x - y) - w x| ∂μ) '' closedBall 0 h)`. -/
theorem integral_abs_sub_mul_mollify_sign_le {w β : E → ℝ} (hw : Integrable w μ)
    (hβ_int : Integrable β μ) (hβ_nn : ∀ y, 0 ≤ β y) (hβ_supp : tsupport β ⊆ closedBall 0 1)
    (hβ_one : ∫ y, β y ∂μ = 1) {h : ℝ} (hh : 0 < h) :
    ∫ x, |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ ≤
      2 * sSup ((fun y : E ↦ ∫ x, |w (x - y) - w x| ∂μ) '' closedBall 0 h) :=
  integral_abs_sub_mul_mollify_sign_le_of_bound hw hβ_int hβ_nn hβ_supp hβ_one hh
    fun y hy ↦ le_csSup (bddAbove_translation_modulus hw h) ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩

/-- **Weighted Kružkov smoothed-sign comparison estimate (explicit modulus bound).**
For any integrable `w : E → ℝ`, bounded measurable weight `ρ : E → ℝ` with `|ρ| ≤ M` a.e.,
nonnegative unit-mass kernel `β` supported in `closedBall 0 1`, and `h > 0`,
`|∫ |w| ρ - ∫ w ρ (sign w)^h| ≤ 2 M ω`. -/
theorem abs_integral_abs_mul_sub_integral_mul_mollify_le_of_bound {w β ρ : E → ℝ}
    (hw : Integrable w μ) (hβ_int : Integrable β μ) (hβ_nn : ∀ y, 0 ≤ β y)
    (hβ_supp : tsupport β ⊆ closedBall 0 1) (hβ_one : ∫ y, β y ∂μ = 1)
    (hρ_meas : AEStronglyMeasurable ρ μ) {M : ℝ} (hM : 0 ≤ M) (hρ_bdd : ∀ᵐ x ∂μ, |ρ x| ≤ M)
    {h ω : ℝ} (hh : 0 < h) (hω : ∀ y : E, ‖y‖ ≤ h → ∫ x, |w (x - y) - w x| ∂μ ≤ ω) :
    |(∫ x, |w x| * ρ x ∂μ) -
        ∫ x, w x * ρ x * (∫ y, β y * Real.sign (w (x - h • y)) ∂μ) ∂μ| ≤ 2 * M * ω := by
  have h1 : Integrable (fun x ↦ |w x| * ρ x) μ := by
    refine (hw.norm.mul_const M).mono' (hw.norm.aestronglyMeasurable.mul hρ_meas) ?_
    filter_upwards [hρ_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : Integrable (fun x ↦ w x * ρ x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ) μ := by
    have hm := aestronglyMeasurable_mul_mollify_sign hw hβ_int h
    have hmeas : AEStronglyMeasurable
        (fun x ↦ w x * ρ x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ) μ :=
      (hm.mul hρ_meas).congr (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    refine (hw.norm.mul_const M).mono' hmeas ?_
    filter_upwards [hρ_bdd] with x hx
    have hc := abs_integral_mollify_sign_le_one w hβ_int hβ_nn hβ_one h x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |w x| * |ρ x| * |∫ y, β y * Real.sign (w (x - h • y)) ∂μ|
        ≤ |w x| * M * 1 := by gcongr
      _ = |w x| * M := mul_one _
  have hdiff_int := integrable_abs_sub_mul_mollify_sign hw hβ_int hβ_nn hβ_one h
  rw [← integral_sub h1 h2]
  calc |∫ x, (|w x| * ρ x - w x * ρ x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ) ∂μ|
      ≤ ∫ x, |(|w x| * ρ x - w x * ρ x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ := by
        refine integral_mono_ae (h1.sub h2).norm (hdiff_int.const_mul M) ?_
        filter_upwards [hρ_bdd] with x hx
        have hfac : |w x| * ρ x - w x * ρ x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ =
            ρ x * (|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ) := by ring
        rw [hfac, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = M * ∫ x, |(|w x| - w x * ∫ y, β y * Real.sign (w (x - h • y)) ∂μ)| ∂μ :=
        integral_const_mul M _
    _ ≤ M * (2 * ω) :=
        mul_le_mul_of_nonneg_left
          (integral_abs_sub_mul_mollify_sign_le_of_bound hw hβ_int hβ_nn hβ_supp hβ_one hh hω) hM
    _ = 2 * M * ω := by ring

/-- **Weighted Kružkov smoothed-sign comparison estimate ($L^1$ continuity modulus form).** -/
theorem abs_integral_abs_mul_sub_integral_mul_mollify_le {w β ρ : E → ℝ}
    (hw : Integrable w μ) (hβ_int : Integrable β μ) (hβ_nn : ∀ y, 0 ≤ β y)
    (hβ_supp : tsupport β ⊆ closedBall 0 1) (hβ_one : ∫ y, β y ∂μ = 1)
    (hρ_meas : AEStronglyMeasurable ρ μ) {M : ℝ} (hM : 0 ≤ M) (hρ_bdd : ∀ᵐ x ∂μ, |ρ x| ≤ M)
    {h : ℝ} (hh : 0 < h) :
    |(∫ x, |w x| * ρ x ∂μ) -
        ∫ x, w x * ρ x * (∫ y, β y * Real.sign (w (x - h • y)) ∂μ) ∂μ| ≤
      2 * M * sSup ((fun y : E ↦ ∫ x, |w (x - y) - w x| ∂μ) '' closedBall 0 h) :=
  abs_integral_abs_mul_sub_integral_mul_mollify_le_of_bound hw hβ_int hβ_nn hβ_supp hβ_one
    hρ_meas hM hρ_bdd hh fun y hy ↦
      le_csSup (bddAbove_translation_modulus hw h) ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩

end Haar

end KruzkovSign

/-! ### Section 2: Periodic Weak-$*$ Space-Average Convergence -/

section PeriodicAveraging

/-- The half-open unit periodicity cell `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ico 0 1 := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' unitCube d =
      Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by ext f; simp
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_unitCube d).nullMeasurableSet, hpre, volume_pi_pi]
  simp

private def intVec {d : ℕ} (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (m i : ℝ))

private def shiftedCube {d : ℕ} (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun y ↦ y + intVec m) '' unitCube d

private lemma mem_shiftedCube {d : ℕ} (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ shiftedCube m ↔ ∀ i : Fin d, x i ∈ Set.Ico (m i : ℝ) ((m i : ℝ) + 1) := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := hy i
    exact ⟨by simp [intVec]; linarith [h.1], by simp [intVec]; linarith [h.2]⟩
  · intro hx
    refine ⟨x - intVec m, fun i ↦ ?_, sub_add_cancel x (intVec m)⟩
    have h := hx i
    exact ⟨by simp [intVec]; linarith [h.1], by simp [intVec]; linarith [h.2]⟩

private lemma measurableSet_shiftedCube {d : ℕ} (m : Fin d → ℤ) :
    MeasurableSet (shiftedCube m) := by
  have heq : shiftedCube m = (fun x ↦ x - intVec m) ⁻¹' unitCube d := by
    ext x; rw [mem_shiftedCube, mem_preimage, mem_unitCube]
    refine forall_congr' fun i ↦ ?_
    simp only [PiLp.sub_apply, intVec, mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [heq]
  exact (measurableSet_unitCube d).preimage (measurable_id.sub measurable_const)

private lemma pairwiseDisjoint_shiftedCube (d : ℕ) :
    Pairwise (Function.onFun Disjoint (shiftedCube (d := d))) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; funext i
  have h1 := (mem_shiftedCube m₁ x).mp hx₁ i
  have h2 := (mem_shiftedCube m₂ x).mp hx₂ i
  have hi1 : m₁ i < m₂ i + 1 := by exact_mod_cast lt_of_le_of_lt h1.1 h2.2
  have hi2 : m₂ i < m₁ i + 1 := by exact_mod_cast lt_of_le_of_lt h2.1 h1.2
  omega

private lemma norm_sub_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : ‖x - y‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := hx i; have hyi := hy i
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have habs : |x i - y i| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
        nlinarith [abs_nonneg (x i - y i)]
    _ = d := by simp

private lemma unitCube_subset_closedBall (d : ℕ) :
    unitCube d ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d + 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := fun _ ↦ by simp
  have hnorm := norm_sub_le_sqrt_of_mem_unitCube hz h0
  rw [sub_zero] at hnorm
  linarith

private lemma exists_box_cover_shiftedCube {d : ℕ} {β : EuclideanSpace ℝ (Fin d) → ℝ} {R lam : ℝ}
    (hR : 0 ≤ R) (hlam : 1 ≤ lam) (hβ_supp : tsupport β ⊆ closedBall 0 R) :
    ∃ S : Finset (Fin d → ℤ),
      (∀ x : EuclideanSpace ℝ (Fin d), β (lam⁻¹ • x) ≠ 0 → ∃ m ∈ S, x ∈ shiftedCube m) ∧
      (S.card : ℝ) ≤ (2 * R + 5) ^ d * lam ^ d := by
  classical
  have hlam_pos : 0 < lam := by linarith
  let B : ℤ := ⌈lam * R⌉ + 1
  have hB_pos : 0 < B := by
    have : (0 : ℤ) ≤ ⌈lam * R⌉ := Int.ceil_nonneg (mul_nonneg hlam_pos.le hR)
    omega
  refine ⟨Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B, fun x hx ↦ ?_, ?_⟩
  · have hmem_ts : lam⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hβ_supp (subset_tsupport β hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
      inv_mul_le_iff₀ hlam_pos] at hmem_ts
    refine ⟨fun i ↦ ⌊x i⌋, ?_, (mem_shiftedCube _ x).mpr fun i ↦
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hxi : |x i| ≤ lam * R := (PiLp.norm_apply_le x i).trans hmem_ts
    have hlow := (abs_le.mp hxi).1; have hhigh := (abs_le.mp hxi).2
    have hceil : lam * R ≤ (⌈lam * R⌉ : ℝ) := Int.le_ceil _
    have hm_le : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
    have hlt_m : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
    have h1 : (-B : ℤ) ≤ ⌊x i⌋ := by
      have hcast : ((-B : ℤ) : ℝ) < ((⌊x i⌋ + 1 : ℤ) : ℝ) := by push_cast [B]; linarith
      have : -B < ⌊x i⌋ + 1 := by exact_mod_cast hcast
      omega
    have h2 : ⌊x i⌋ ≤ B := by
      exact_mod_cast (by push_cast [B]; linarith : (⌊x i⌋ : ℝ) ≤ (B : ℝ))
    exact ⟨h1, h2⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have hIcc : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hcast : ((B + 1 - -B).toNat : ℝ) = ((B + 1 - -B : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ B + 1 - -B)
      rw [hcast]; push_cast; ring
    rw [hIcc]
    have hB_lt : (B : ℝ) < lam * R + 2 := by
      have := Int.ceil_lt_add_one (lam * R); push_cast [B]; linarith
    nlinarith

private lemma sum_cellAverage_eq_one {d : ℕ} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ_cont : Continuous β) (hβ_cs : HasCompactSupport β) (hβ_int : ∫ y, β y = 1)
    {lam : ℝ} (hlam_pos : 0 < lam) {S : Finset (Fin d → ℤ)}
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), β (lam⁻¹ • x) ≠ 0 → ∃ m ∈ S, x ∈ shiftedCube m) :
    lam ^ (-(d : ℝ)) *
      ∑ m ∈ S, ∫ y in unitCube d, β (lam⁻¹ • (y + intVec m)) = 1 := by
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint shiftedCube :=
    fun _ _ _ _ hne ↦ pairwiseDisjoint_shiftedCube d hne
  have hβ_rescaled_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ β (lam⁻¹ • x)) volume :=
    (hβ_cont.integrable_of_hasCompactSupport hβ_cs).comp_smul (inv_ne_zero hlam_pos.ne')
  have hsum_eq : ∑ m ∈ S, ∫ y in unitCube d, β (lam⁻¹ • (y + intVec m)) =
      ∫ x in ⋃ m ∈ S, shiftedCube m, β (lam⁻¹ • x) := by
    rw [integral_biUnion_finset S (fun m _ ↦ measurableSet_shiftedCube m) hdisj
      (fun _ _ ↦ hβ_rescaled_int.integrableOn)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact ((measurePreserving_add_right volume (intVec m)).setIntegral_image_emb
      (measurableEmbedding_addRight (intVec m))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ β (lam⁻¹ • x)) (unitCube d)).symm
  have hcompl : ∀ x ∉ ⋃ m ∈ S, shiftedCube m, β (lam⁻¹ • x) = 0 := by
    intro x hx; by_contra hne
    obtain ⟨m, hmS, hxm⟩ := hcover x hne
    exact hx (mem_biUnion hmS hxm)
  rw [hsum_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hscale : ∫ x : EuclideanSpace ℝ (Fin d), β (lam⁻¹ • x) =
      lam ^ d * ∫ y : EuclideanSpace ℝ (Fin d), β y := by
    have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) β lam⁻¹
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hlam_pos d),
      smul_eq_mul] at h
    exact h
  rw [hscale, hβ_int, mul_one, ← Real.rpow_natCast lam d, ← Real.rpow_add hlam_pos,
    neg_add_cancel, Real.rpow_zero]

private lemma abs_sub_cellAverage_le {d : ℕ} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ_cont : Continuous β) {lam η δ : ℝ} (hlam_pos : 0 < lam)
    (hδ : ∀ ⦃a b : EuclideanSpace ℝ (Fin d)⦄, dist a b < δ → dist (β a) (β b) < η)
    (hstep : Real.sqrt d / lam < δ) (m : Fin d → ℤ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) :
    |β (lam⁻¹ • (y + intVec m)) - ∫ z in unitCube d, β (lam⁻¹ • (z + intVec m))| ≤ η := by
  have hβm_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ β (lam⁻¹ • (z + intVec m))) :=
    by fun_prop
  have hdiff_le : ∀ z ∈ unitCube d,
      |β (lam⁻¹ • (y + intVec m)) - β (lam⁻¹ • (z + intVec m))| ≤ η := by
    intro z hz
    have hdist : dist (lam⁻¹ • (y + intVec m)) (lam⁻¹ • (z + intVec m)) < δ := by
      rw [dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
      calc lam⁻¹ * ‖y - z‖ ≤ lam⁻¹ * Real.sqrt d :=
            mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_of_mem_unitCube hy hz)
              (inv_nonneg.mpr hlam_pos.le)
        _ = Real.sqrt d / lam := by ring
        _ < δ := hstep
    exact (Real.dist_eq _ _ ▸ hδ hdist).le
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
      β (lam⁻¹ • (y + intVec m))) (unitCube d) volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have hβm_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ β (lam⁻¹ • (z + intVec m)))
      (unitCube d) volume :=
    (hβm_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (unitCube_subset_closedBall d)
  have hc_eq : β (lam⁻¹ • (y + intVec m)) - ∫ z in unitCube d, β (lam⁻¹ • (z + intVec m)) =
      ∫ z in unitCube d, (β (lam⁻¹ • (y + intVec m)) - β (lam⁻¹ • (z + intVec m))) := by
    rw [integral_sub hconst_int hβm_int, setIntegral_const, Measure.real_def, volume_unitCube,
      ENNReal.toReal_one, one_smul]
  rw [hc_eq]
  calc |∫ z in unitCube d, (β (lam⁻¹ • (y + intVec m)) - β (lam⁻¹ • (z + intVec m)))|
      ≤ ∫ z in unitCube d, |β (lam⁻¹ • (y + intVec m)) - β (lam⁻¹ • (z + intVec m))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _z in unitCube d, η := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by rw [volume_unitCube]; simp))
          (measurableSet_unitCube d) hdiff_le
        exact ((continuous_const.sub hβm_cont).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set (unitCube_subset_closedBall d)
    _ = η := by
        rw [setIntegral_const, Measure.real_def, volume_unitCube, ENNReal.toReal_one, one_smul]

private lemma periodic_integral_eq_sum_unitCube {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : ∀ m : Fin d → ℤ,
      ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
        f (p.1, p.2 + intVec m) = f p)
    {α : ℝ → ℝ} {β : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} {S : Finset (Fin d → ℤ)}
    (hmain_int : IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p * α p.1 * β (lam⁻¹ • p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin d), β (lam⁻¹ • x) ≠ 0 → ∃ m ∈ S, x ∈ shiftedCube m) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        f p * α p.1 * β (lam⁻¹ • p.2) =
      ∑ m ∈ S, ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d,
        f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m)) := by
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun m ↦ Set.Ioi (0 : ℝ) ×ˢ shiftedCube m) := by
    intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_shiftedCube d hne) hp₁.2 hp₂.2
  have hsub : (⋃ m ∈ S, Set.Ioi (0 : ℝ) ×ˢ shiftedCube m) ⊆
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    iUnion₂_subset fun _ _ ↦ Set.prod_mono_right (Set.subset_univ _)
  have hrestr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      f p * α p.1 * β (lam⁻¹ • p.2) =
      ∫ p in ⋃ m ∈ S, Set.Ioi (0 : ℝ) ×ˢ shiftedCube m, f p * α p.1 * β (lam⁻¹ • p.2) := by
    rw [← Measure.restrict_restrict_of_subset hsub]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hnot
    by_cases hβ0 : β (lam⁻¹ • p.2) = 0
    · simp [hβ0]
    · exfalso; obtain ⟨m, hmS, hxm⟩ := hcover p.2 hβ0
      exact hnot (mem_biUnion hmS ⟨hp.1, hxm⟩)
  rw [hrestr, integral_biUnion_finset S
      (fun m _ ↦ measurableSet_Ioi.prod (measurableSet_shiftedCube m)) hdisj
      (fun _ _ ↦ hmain_int.mono_set (Set.prod_mono_right (Set.subset_univ _)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let T : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, p.2 + intVec m)
  have hT_mp : MeasurePreserving T volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (intVec m))
  have hT_emb : MeasurableEmbedding T :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_addRight (intVec m))
  have hT_img : T '' (Set.Ioi (0 : ℝ) ×ˢ unitCube d) = Set.Ioi (0 : ℝ) ×ˢ shiftedCube m := by
    ext ⟨t, x⟩; simp only [Set.mem_image, Set.mem_prod, Prod.exists, T, Prod.mk.injEq, shiftedCube]
    exact ⟨fun ⟨t', y, ⟨ht', hy⟩, h1, h2⟩ ↦ ⟨h1 ▸ ht', y, hy, h2⟩,
      fun ⟨ht, y, hy, h2⟩ ↦ ⟨t, y, ⟨ht, hy⟩, rfl, h2⟩⟩
  rw [← hT_img, hT_mp.setIntegral_image_emb hT_emb]
  refine setIntegral_congr_ae (measurableSet_Ioi.prod (measurableSet_unitCube d)) ?_
  have hsub_le : volume.restrict (Set.Ioi (0 : ℝ) ×ˢ unitCube d) ≤
      volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    Measure.restrict_mono (Set.prod_mono_right (Set.subset_univ _)) le_rfl
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioi.prod (measurableSet_unitCube d))).mp
    (ae_mono hsub_le (hf_per m))] with p hp hpmem
  dsimp only [T]; rw [hp hpmem]

/-- **Periodic weak-$*$ space-average convergence (Panov's averaging lemma).**
Let `f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` be essentially bounded and spatially `ℤ^d`-periodic on
`(0, ∞) × ℝ^d`, let `α : ℝ → ℝ` be integrable on `(0, ∞)`, and let
`β : EuclideanSpace ℝ (Fin d) → ℝ` be continuous with compact support and unit integral. Then as
`k → ∞`, `(k + 1) ^ (-d) * ∫_{(0, ∞) × ℝ^d} f(t, x) α(t) β(x / (k + 1)) dt dx` converges to
`∫_{(0, ∞) × [0, 1)^d} f(t, x) α(t) dt dx`. -/
theorem tendsto_rescaled_test_integral_periodic {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hf_per : ∀ m : Fin d → ℤ,
      ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
        f (p.1, p.2 + WithLp.toLp 2 (fun i ↦ (m i : ℝ))) = f p)
    {α : ℝ → ℝ} (hα : IntegrableOn α (Set.Ioi (0 : ℝ)) volume)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ_cont : Continuous β) (hβ_cs : HasCompactSupport β)
    (hβ_int : ∫ y, β y = 1) :
    Tendsto (fun k : ℕ ↦
        ((k + 1 : ℝ) ^ (-(d : ℝ))) *
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
            f p * α p.1 * β (((k + 1 : ℝ)⁻¹) • p.2))
      atTop
      (𝓝 (∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1)) := by
  set M : ℝ := (eLpNorm f ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hf_bdd : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)), |f p| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ))]
      with p hp
    have hp' : ‖f p‖ₑ ≤ eLpNorm f ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
      rw [eLpNorm_exponent_top]
      · exact hp
      · exact hf.aestronglyMeasurable
    have hto := ENNReal.toReal_mono hf.eLpNorm_ne_top hp'
    simpa only [M, toReal_eNorm, Real.norm_eq_abs] using hto
  obtain ⟨R₀, hR₀⟩ := hβ_cs.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R₀ 0
  have hβ_supp : tsupport β ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hsub_le : volume.restrict (Set.Ioi (0 : ℝ) ×ˢ unitCube d) ≤
      volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    Measure.restrict_mono (Set.prod_mono_right (Set.subset_univ _)) le_rfl
  have h1_unit : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (volume.restrict (unitCube d)) :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have hα_cell : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ |α p.1|)
      (Set.Ioi (0 : ℝ) ×ˢ unitCube d) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using hα.norm.mul_prod h1_unit
  have hcell_int : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p * α p.1)
      (Set.Ioi (0 : ℝ) ×ˢ unitCube d) volume := by
    have hα_c : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ α p.1)
        (Set.Ioi (0 : ℝ) ×ˢ unitCube d) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa using hα.mul_prod h1_unit
    refine (hα_c.norm.const_mul M).mono'
      ((hf.aestronglyMeasurable.mono_measure hsub_le).mul hα_c.aestronglyMeasurable) ?_
    filter_upwards [ae_mono hsub_le hf_bdd] with p hp
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  obtain ⟨Cβ, hCβ⟩ := hβ_cont.norm.bddAbove_range_of_hasCompactSupport hβ_cs.norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Iα : ℝ := ∫ t in Set.Ioi (0 : ℝ), |α t|
  have hIα_nn : 0 ≤ Iα := integral_nonneg fun _ ↦ abs_nonneg _
  set Kconst : ℝ := (2 * R + 5) ^ d * (M * Iα) + 1
  have hKconst_pos : 0 < Kconst := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (hβ_cs.uniformContinuous_of_continuous hβ_cont)
      (ε / (2 * Kconst)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt d / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  set lam : ℝ := (k + 1 : ℝ)
  have hlam_pos : 0 < lam := by positivity
  have hlam_ge : 1 ≤ lam := by dsimp [lam]; linarith
  obtain ⟨S, hcover, hcard⟩ := exists_box_cover_shiftedCube (le_max_right R₀ 0) hlam_ge hβ_supp
  let c : (Fin d → ℤ) → ℝ := fun m ↦ ∫ y in unitCube d, β (lam⁻¹ • (y + intVec m))
  have hsum_c : lam ^ (-(d : ℝ)) * ∑ m ∈ S, c m = 1 :=
    sum_cellAverage_eq_one hβ_cont hβ_cs hβ_int hlam_pos hcover
  have hmain_int : IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p * α p.1 * β (lam⁻¹ • p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
    have hα_prod : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ α p.1 * β (lam⁻¹ • p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hα.mul_prod ((hβ_cont.integrable_of_hasCompactSupport hβ_cs).comp_smul
        (inv_ne_zero hlam_pos.ne')).integrableOn
    refine (hα_prod.norm.const_mul M).mono'
      ((hf.aestronglyMeasurable.mul hα_prod.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [hf_bdd] with p hp
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hlhs_sum := periodic_integral_eq_sum_unitCube hf_per hmain_int hcover
  have hrhs_sum : ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 =
      lam ^ (-(d : ℝ)) * ∑ m ∈ S, ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * c m := by
    have hfac : ∑ m ∈ S, ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * c m =
        (∑ m ∈ S, c m) * ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_mul_const, mul_comm]
    rw [hfac, ← mul_assoc, hsum_c, one_mul]
  have hstep : Real.sqrt d / lam < δ := by
    rw [div_lt_iff₀ hlam_pos]
    have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    exact ((div_lt_iff₀ hδ_pos).mp (by linarith)).trans_eq (mul_comm _ _)
  have hterm : ∀ m ∈ S,
      |((∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m))) -
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * c m)| ≤
        (ε / (2 * Kconst)) * (M * Iα) := by
    intro m _
    have h1_int : IntegrableOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m)))
        (Set.Ioi (0 : ℝ) ×ˢ unitCube d) volume := by
      have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          β (lam⁻¹ • (p.2 + intVec m))) := by fun_prop
      refine (hcell_int.norm.mul_const Cβ).mono'
        (hcell_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCβ ⟨_, rfl⟩) (abs_nonneg _)
    rw [← integral_sub h1_int (hcell_int.mul_const (c m))]
    calc |∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d,
            (f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m)) - f p * α p.1 * c m)|
        ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d,
            |f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m)) - f p * α p.1 * c m| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, ((ε / (2 * Kconst)) * M) * |α p.1| := by
          refine integral_mono_ae (h1_int.sub (hcell_int.mul_const (c m))).norm
            (hα_cell.const_mul _) ?_
          filter_upwards [ae_mono hsub_le hf_bdd,
            ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_unitCube d))] with p hp hpmem
          have hfac : f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m)) - f p * α p.1 * c m =
              f p * α p.1 * (β (lam⁻¹ • (p.2 + intVec m)) - c m) := by ring
          rw [hfac, abs_mul, abs_mul]
          calc |f p| * |α p.1| * |β (lam⁻¹ • (p.2 + intVec m)) - c m|
              ≤ M * |α p.1| * (ε / (2 * Kconst)) := by
                gcongr
                exact abs_sub_cellAverage_le hβ_cont hlam_pos hδ hstep m hpmem.2
            _ = (ε / (2 * Kconst)) * M * |α p.1| := by ring
      _ = (ε / (2 * Kconst)) * (M * Iα) := by
          rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict]
          have hprod : ∫ p : ℝ × EuclideanSpace ℝ (Fin d), |α p.1|
              ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (unitCube d)) = Iα := by
            have := integral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
              (ν := volume.restrict (unitCube d)) (fun t : ℝ ↦ |α t|)
              (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
            simpa only [mul_one, integral_const, Measure.restrict_apply_univ, Measure.real_def,
              volume_unitCube, ENNReal.toReal_one, smul_eq_mul, Iα] using this
          rw [hprod]; ring
  rw [Real.dist_eq, hlhs_sum, hrhs_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hlam_pos _)]
  have hcancel : lam ^ (-(d : ℝ)) * lam ^ d = 1 := by
    rw [← Real.rpow_natCast lam d, ← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
  calc lam ^ (-(d : ℝ)) *
          |∑ m ∈ S,
              ((∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m))) -
                ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * c m)|
      ≤ lam ^ (-(d : ℝ)) * ∑ m ∈ S,
          |((∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * β (lam⁻¹ • (p.2 + intVec m))) -
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ unitCube d, f p * α p.1 * c m)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ lam ^ (-(d : ℝ)) * ∑ _m ∈ S, ((ε / (2 * Kconst)) * (M * Iα)) := by
        gcongr with m hm; exact hterm m hm
    _ = lam ^ (-(d : ℝ)) * (S.card : ℝ) * ((ε / (2 * Kconst)) * (M * Iα)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ lam ^ (-(d : ℝ)) * ((2 * R + 5) ^ d * lam ^ d) * ((ε / (2 * Kconst)) * (M * Iα)) := by
        gcongr
    _ = (2 * R + 5) ^ d * (M * Iα) * (ε / (2 * Kconst)) := by
        calc lam ^ (-(d : ℝ)) * ((2 * R + 5) ^ d * lam ^ d) * ((ε / (2 * Kconst)) * (M * Iα))
            = (lam ^ (-(d : ℝ)) * lam ^ d) * ((2 * R + 5) ^ d * (M * Iα) * (ε / (2 * Kconst))) := by
              ring
          _ = _ := by rw [hcancel, one_mul]
    _ ≤ Kconst * (ε / (2 * Kconst)) := by gcongr; dsimp [Kconst]; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end PeriodicAveraging

end ConservationLaw
