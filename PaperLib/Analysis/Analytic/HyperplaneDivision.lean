/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Division of Real-Analytic Functions Along Affine Coordinate Hyperplanes

This module establishes the coordinate-hyperplane division theorem for real-analytic maps
`h : E × ℝ → F` into a real Banach space `F` (with `E` an arbitrary real normed space, possibly
infinite-dimensional). When `h` is real-analytic at `(x, y₀)` and vanishes along the slice
`{(x', y₀)}` near `x`, the piecewise hyperplane quotient `RealAnalytic.hyperplaneQuot h y₀` (equal
to `(p.2 - y₀)⁻¹ • h p` for `p.2 ≠ y₀` and to the vertical partial derivative
`fderiv ℝ (fun t : ℝ ↦ h (p.1, t)) y₀ 1` on `p.2 = y₀`) is again real-analytic at `(x, y₀)` and
factors `h` near `(x, y₀)` via `h p = (p.2 - y₀) • q p`.

On product domains `U ×ˢ S` with `U ⊆ E` and `S ⊆ ℝ` open, this yields global existence and
uniqueness (`Set.EqOn`) of an analytic hyperplane quotient—and its specialization to open
interval slabs `U ×ˢ Ioo L₁ L₃`—proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via parametric analytic integration
(`AnalyticAt.intervalIntegral_comp`).

## Main definitions

* `RealAnalytic.hyperplaneQuot`: piecewise coordinate-hyperplane quotient of `h : E × ℝ → F` along
  `{p | p.2 = y₀}`.

## Main results

* `RealAnalytic.hyperplaneQuot_def`, `RealAnalytic.hyperplaneQuot_self`,
  `RealAnalytic.hyperplaneQuot_of_eq`, `RealAnalytic.hyperplaneQuot_of_ne`: unfolding and
  piecewise evaluation API for `RealAnalytic.hyperplaneQuot`.
* `RealAnalytic.smul_hyperplaneQuot_of_eq_zero`,
  `RealAnalytic.eqOn_hyperplaneQuot_of_continuousOn`: pointwise factorization and uniqueness among
  continuous quotients on `U ×ˢ S`.
* `AnalyticAt.hyperplaneQuot_of_vanish`: local analyticity and factorization near `(x, y₀)`.
* `AnalyticOnNhd.hyperplaneQuot`, `AnalyticOnNhd.existsUnique_hyperplane_div`,
  `AnalyticOnNhd.existsUnique_hyperplane_div_Ioo`, `AnalyticOnNhd.hyperplane_div_iff`,
  `AnalyticOnNhd.hyperplane_div_iff_Ioo`: global analyticity, existence, uniqueness, and
  factorization equivalence on open product domains and open interval slabs `U ×ˢ Ioo L₁ L₃`.
* `RealAnalytic.existsUnique_hyperplane_div_x_mul_sin`,
  `RealAnalytic.not_exists_continuousOn_hyperplane_div_const_one`,
  `RealAnalytic.exists_discontinuous_hyperplane_div_ne_quot`: positive evaluation on `ℝ × ℝ` and
  sharpness counterexamples on `ℝ ×ˢ Ioo (-1) 1` and `ℝ × ℝ`.

## References

* S. G. Krantz and H. R. Parks, *A Primer of Real Analytic Functions*, 2nd ed., Birkhäuser Boston,
  2002, `doi:10.1007/978-0-8176-8134-0`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland
  Mathematical Library **7**, North-Holland, 1973, `doi:10.1016/s0924-6509(08)x7016-3`.

## Tags

real analytic functions, hyperplane division, Weierstrass division, Fréchet derivative
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Interval Topology

/-! ### 1. Coordinate-Hyperplane Quotient and Uniqueness Among Continuous Factors -/

namespace RealAnalytic

section HyperplaneQuot

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate-hyperplane quotient of `h : E × ℝ → F` along `{p | p.2 = y₀}`, given by the
vertical partial derivative `fderiv ℝ (fun t : ℝ ↦ h (p.1, t)) y₀ 1` on `p.2 = y₀` and by
`(p.2 - y₀)⁻¹ • h p` away from `p.2 = y₀`. -/
@[expose] noncomputable def hyperplaneQuot (h : E × ℝ → F) (y₀ : ℝ) (p : E × ℝ) : F :=
  if p.2 = y₀ then fderiv ℝ (fun t : ℝ ↦ h (p.1, t)) y₀ 1 else (p.2 - y₀)⁻¹ • h p

/-- Definitional unfolding of `hyperplaneQuot`. -/
theorem hyperplaneQuot_def (h : E × ℝ → F) (y₀ : ℝ) (p : E × ℝ) :
    hyperplaneQuot h y₀ p =
      if p.2 = y₀ then fderiv ℝ (fun t : ℝ ↦ h (p.1, t)) y₀ 1 else (p.2 - y₀)⁻¹ • h p := rfl

/-- Value of `hyperplaneQuot` on the hyperplane `p.2 = y₀`. -/
@[simp, grind =]
theorem hyperplaneQuot_self (h : E × ℝ → F) (x : E) (y₀ : ℝ) :
    hyperplaneQuot h y₀ (x, y₀) = fderiv ℝ (fun t : ℝ ↦ h (x, t)) y₀ 1 := by
  simp [hyperplaneQuot_def]

/-- Value of `hyperplaneQuot` on any point `p` satisfying `p.2 = y₀`. -/
theorem hyperplaneQuot_of_eq {h : E × ℝ → F} {y₀ : ℝ} {p : E × ℝ} (hp : p.2 = y₀) :
    hyperplaneQuot h y₀ p = fderiv ℝ (fun t : ℝ ↦ h (p.1, t)) y₀ 1 := by
  simp [hyperplaneQuot_def, hp]

/-- Value of `hyperplaneQuot` away from the hyperplane `p.2 = y₀`. -/
@[simp, grind =]
theorem hyperplaneQuot_of_ne {h : E × ℝ → F} {y₀ : ℝ} {p : E × ℝ} (hp : p.2 ≠ y₀) :
    hyperplaneQuot h y₀ p = (p.2 - y₀)⁻¹ • h p := by
  simp [hyperplaneQuot_def, hp]

/-- Pointwise factorization `(p.2 - y₀) • hyperplaneQuot h y₀ p = h p` whenever `h` vanishes at
`(p.1, y₀)`. -/
theorem smul_hyperplaneQuot_of_eq_zero {h : E × ℝ → F} {y₀ : ℝ} {p : E × ℝ}
    (hz : h (p.1, y₀) = 0) : (p.2 - y₀) • hyperplaneQuot h y₀ p = h p := by
  rcases p with ⟨x, y⟩
  by_cases hy : y = y₀
  · subst y
    simpa using hz.symm
  · rw [hyperplaneQuot_of_ne hy, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hy), one_smul]

/-- Uniqueness of continuous hyperplane quotients on `U ×ˢ S`: if `S ⊆ ℝ` is open, `h₁` is
continuous on `U ×ˢ S`, and `h p = (p.2 - y₀) • h₁ p` on `U ×ˢ S`, then `h₁` agrees with
`hyperplaneQuot h y₀` on `U ×ˢ S`. -/
theorem eqOn_hyperplaneQuot_of_continuousOn [TopologicalSpace E] {U : Set E} {S : Set ℝ}
    {h h₁ : E × ℝ → F} {y₀ : ℝ} (hS : IsOpen S) (hh₁ : ContinuousOn h₁ (U ×ˢ S))
    (hfac : ∀ p ∈ U ×ˢ S, h p = (p.2 - y₀) • h₁ p) :
    Set.EqOn h₁ (hyperplaneQuot h y₀) (U ×ˢ S) := by
  rintro ⟨x, y⟩ ⟨hxU, hyS⟩
  by_cases hy : y = y₀
  · subst y
    rw [hyperplaneQuot_self]
    have hslice_cont : ContinuousOn (fun t : ℝ ↦ h₁ (x, t)) S :=
      hh₁.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hxU, ht⟩
    have hcont_at : ContinuousAt (fun t : ℝ ↦ h₁ (x, t)) y₀ :=
      hslice_cont.continuousAt (hS.mem_nhds hyS)
    have hslope_tend :
        Tendsto (slope (fun t : ℝ ↦ (t - y₀) • h₁ (x, t)) y₀) (𝓝[≠] y₀) (𝓝 (h₁ (x, y₀))) := by
      refine (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_sub_smul (fun s : ℝ ↦ h₁ (x, s)) (Ne.symm ht)]
    have hderiv_smul : HasDerivAt (fun t : ℝ ↦ (t - y₀) • h₁ (x, t)) (h₁ (x, y₀)) y₀ :=
      hasDerivAt_iff_tendsto_slope.mpr hslope_tend
    have hev : (fun t : ℝ ↦ h (x, t)) =ᶠ[𝓝 y₀] fun t : ℝ ↦ (t - y₀) • h₁ (x, t) := by
      filter_upwards [hS.mem_nhds hyS] with t ht
      exact hfac (x, t) ⟨hxU, ht⟩
    have hderiv_h : HasDerivAt (fun t : ℝ ↦ h (x, t)) (h₁ (x, y₀)) y₀ :=
      hderiv_smul.congr_of_eventuallyEq hev
    simpa using (congrArg (fun T : ℝ →L[ℝ] F ↦ T 1) hderiv_h.hasFDerivAt.fderiv).symm
  · rw [hyperplaneQuot_of_ne hy, hfac (x, y) ⟨hxU, hyS⟩, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hy), one_smul]

end HyperplaneQuot

end RealAnalytic

/-! ### 2. Local Analytic Hyperplane Division -/

namespace AnalyticAt

section LocalDivision

private noncomputable def verticalContraction (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.fst ℝ E ℝ).prod 0) +
    t • ((0 : (E × ℝ) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E ℝ))

private lemma verticalContraction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (v : E × ℝ) :
    verticalContraction E t v = (v.1, t * v.2) := by
  simp [verticalContraction, smul_eq_mul]

private lemma norm_verticalContraction_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖verticalContraction E t‖ ≤ 1 :=
  (verticalContraction E t).opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, verticalContraction_apply, Prod.norm_def, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    exact max_le (le_max_left _ _)
      ((mul_le_of_le_one_left (abs_nonneg v.2) ht.2).trans (le_max_right _ _))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma hyperplaneQuot_eq_integral_of_ball {h : E × ℝ → F} {x : E} {y₀ r₀ : ℝ}
    (hball : ∀ w ∈ Metric.ball (x, y₀) r₀, AnalyticAt ℝ h w)
    {z : E × ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (z.1, y₀ + t * (z.2 - y₀)) ∈ Metric.ball (x, y₀) r₀)
    (hzy₀ : h (z.1, y₀) = 0) :
    RealAnalytic.hyperplaneQuot h y₀ z =
      ∫ t in (0 : ℝ)..1, fderiv ℝ h (z.1, y₀ + t * (z.2 - y₀)) ((0 : E), (1 : ℝ)) := by
  by_cases hy : z.2 = y₀
  · have hy_eq : ∀ t : ℝ, y₀ + t * (z.2 - y₀) = y₀ := fun t ↦ by simp [hy]
    simp_rw [hy_eq]
    rw [intervalIntegral.integral_const, sub_zero, one_smul, RealAnalytic.hyperplaneQuot_of_eq hy]
    have hdiff_pt : DifferentiableAt ℝ h (z.1, y₀) :=
      (hball (z.1, y₀) (by simpa [hy] using hseg 0 ⟨le_rfl, zero_le_one⟩)).differentiableAt
    have hcomp := (hdiff_pt.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right z.1 y₀)).fderiv
    exact congrArg (fun T : ℝ →L[ℝ] F ↦ T 1) hcomp
  · have hcont_fd : ContinuousOn
        (fun t : ℝ ↦ fderiv ℝ h (z.1, y₀ + t * (z.2 - y₀)) ((0 : E), (1 : ℝ)))
        (Icc (0 : ℝ) 1) := by
      intro t ht
      let ev : (E × ℝ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))
      exact (ev.continuous.continuousAt.comp
        (((hball _ (hseg t ht)).fderiv.continuousAt.comp
          (f := fun s : ℝ ↦ (z.1, y₀ + s * (z.2 - y₀))) (by fun_prop)))).continuousWithinAt
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ h (z.1, y₀ + s * (z.2 - y₀)))
          ((z.2 - y₀) • fderiv ℝ h (z.1, y₀ + t * (z.2 - y₀)) ((0 : E), (1 : ℝ))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hline : HasDerivAt (fun s : ℝ ↦ (z.1, y₀ + s * (z.2 - y₀))) ((0 : E), z.2 - y₀) t :=
        HasDerivAt.prodMk (hasDerivAt_const t z.1)
          (by simpa using ((hasDerivAt_id t).mul_const (z.2 - y₀)).const_add y₀)
      have hcomp := (hball _ (hseg t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
      have hvec : ((0 : E), z.2 - y₀) = (z.2 - y₀) • ((0 : E), (1 : ℝ)) := by
        ext <;> simp
      rwa [hvec, map_smul] at hcomp
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_const.smul hcont_fd).intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_smul] at hFTC
    have hdiff_val : h z - h (z.1, y₀) = h z := by rw [hzy₀, sub_zero]
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel, hdiff_val] at hFTC
    rw [RealAnalytic.hyperplaneQuot_of_ne hy, ← hFTC, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hy), one_smul]

/-- **Local analytic hyperplane division**: if `h : E × ℝ → F` into a real Banach space `F` is
real-analytic at `(x, y₀)` and vanishes on `{(x', y₀)}` for `x'` near `x`, then
`RealAnalytic.hyperplaneQuot h y₀` is real-analytic at `(x, y₀)` and satisfies
`h p = (p.2 - y₀) • RealAnalytic.hyperplaneQuot h y₀ p` on a neighborhood of `(x, y₀)`. -/
theorem hyperplaneQuot_of_vanish {h : E × ℝ → F} {x : E} {y₀ : ℝ}
    (hh : AnalyticAt ℝ h (x, y₀)) (hzero : ∀ᶠ x' in 𝓝 x, h (x', y₀) = 0) :
    AnalyticAt ℝ (RealAnalytic.hyperplaneQuot h y₀) (x, y₀) ∧
      ∀ᶠ p in 𝓝 (x, y₀), h p = (p.2 - y₀) • RealAnalytic.hyperplaneQuot h y₀ p := by
  -- Step 1: Establish local analyticity of the parametric vertical-derivative integral.
  let L : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := verticalContraction E
  have hL_cont : Continuous L := by
    unfold L verticalContraction
    fun_prop
  let ev : (E × ℝ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))
  have hg_an : AnalyticAt ℝ (fun w : E × ℝ ↦ fderiv ℝ h w ((0 : E), (1 : ℝ))) (x, y₀) :=
    (ev.analyticAt _).comp hh.fderiv
  have hint_an : AnalyticAt ℝ (fun z : E × ℝ ↦
      ∫ t in (0 : ℝ)..1, fderiv ℝ h ((x, y₀) + L t (z - (x, y₀))) ((0 : E), (1 : ℝ))) (x, y₀) :=
    hg_an.intervalIntegral_comp hL_cont.aestronglyMeasurable (.of_forall fun t ht ↦
      norm_verticalContraction_le_one (E := E) <|
        Ioc_subset_Icc_self <| by rwa [uIoc_of_le zero_le_one] at ht)
  -- Step 2: Identify `RealAnalytic.hyperplaneQuot h y₀` with the integral near `(x, y₀)`.
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hh.eventually_analyticAt
  obtain ⟨r₁, hr₁, hzero_ball⟩ := Metric.eventually_nhds_iff_ball.mp hzero
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  have heq_quot : RealAnalytic.hyperplaneQuot h y₀ =ᶠ[𝓝 (x, y₀)] fun z : E × ℝ ↦
      ∫ t in (0 : ℝ)..1, fderiv ℝ h ((x, y₀) + L t (z - (x, y₀))) ((0 : E), (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (x, y₀) hr] with z hz
    have hzx : z.1 ∈ Metric.ball x r₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      exact ((le_max_left ‖z.1 - x‖ ‖z.2 - y₀‖).trans_eq
        (Prod.norm_def (z - (x, y₀))).symm).trans_lt (hz.trans_le (min_le_right _ _))
    have hL_pt (t : ℝ) : (x, y₀) + L t (z - (x, y₀)) = (z.1, y₀ + t * (z.2 - y₀)) := by
      rw [show L t = verticalContraction E t from rfl, verticalContraction_apply]
      ext <;> simp
    have hseg_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (z.1, y₀ + t * (z.2 - y₀)) ∈ Metric.ball (x, y₀) r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, ← hL_pt t, add_sub_cancel_left]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖L t (z - (x, y₀))‖ ≤ ‖L t‖ * ‖z - (x, y₀)‖ := (L t).le_opNorm _
        _ ≤ 1 * ‖z - (x, y₀)‖ :=
            mul_le_mul_of_nonneg_right (norm_verticalContraction_le_one (E := E) ht)
              (norm_nonneg _)
        _ < r₀ := by simpa using hz.trans_le (min_le_left _ _)
    simp_rw [hL_pt]
    exact hyperplaneQuot_eq_integral_of_ball hball hseg_mem (hzero_ball z.1 hzx)
  -- Step 3: Deduce local analyticity and factorization near `(x, y₀)`.
  refine ⟨hint_an.congr heq_quot.symm, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hzero] with p hp
  exact (RealAnalytic.smul_hyperplaneQuot_of_eq_zero hp).symm

end LocalDivision

end AnalyticAt

/-! ### 3. Global Analytic Hyperplane Division on Product Domains -/

namespace AnalyticOnNhd

section GlobalDivision

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Global analytic hyperplane quotient regularity**: if `U ⊆ E` is open, `h : E × ℝ → F` into
a real Banach space `F` is real-analytic on a neighborhood of `U ×ˢ S`, and `h (x, y₀) = 0` for
all `x ∈ U`, then `RealAnalytic.hyperplaneQuot h y₀` is real-analytic on `U ×ˢ S`. -/
theorem hyperplaneQuot {U : Set E} {S : Set ℝ} {h : E × ℝ → F} {y₀ : ℝ}
    (hU : IsOpen U) (hh : AnalyticOnNhd ℝ h (U ×ˢ S)) (hzero : ∀ x ∈ U, h (x, y₀) = 0) :
    AnalyticOnNhd ℝ (RealAnalytic.hyperplaneQuot h y₀) (U ×ˢ S) := by
  rintro ⟨x, y⟩ ⟨hxU, hyS⟩
  by_cases hy : y = y₀
  · subst y
    have hzero_nhd : ∀ᶠ x' in 𝓝 x, h (x', y₀) = 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hxU) hzero
    exact ((hh (x, y₀) ⟨hxU, hyS⟩).hyperplaneQuot_of_vanish hzero_nhd).1
  · have hinv_an : AnalyticAt ℝ (fun p : E × ℝ ↦ (p.2 - y₀)⁻¹ • h p) (x, y) :=
      ((analyticAt_snd.sub analyticAt_const).inv (sub_ne_zero.mpr hy)).smul
        (hh (x, y) ⟨hxU, hyS⟩)
    refine hinv_an.congr ?_
    have hopen_ne : IsOpen {p : E × ℝ | p.2 ≠ y₀} :=
      isOpen_ne.preimage continuous_snd
    filter_upwards [hopen_ne.mem_nhds hy] with p hp
    exact (RealAnalytic.hyperplaneQuot_of_ne hp).symm

/-- **Global existence and uniqueness of analytic hyperplane quotients**: if `U ⊆ E` and `S ⊆ ℝ`
are open, `h : E × ℝ → F` into a real Banach space `F` is real-analytic on `U ×ˢ S`, and
`h (x, y₀) = 0` for all `x ∈ U`, then there exists an analytic map `h₁ : E × ℝ → F` on `U ×ˢ S`
factoring `h p = (p.2 - y₀) • h₁ p` on `U ×ˢ S`, and any continuous map `h₂` on `U ×ˢ S` with
the same factorization agrees with `h₁` on `U ×ˢ S`. -/
theorem existsUnique_hyperplane_div {U : Set E} {S : Set ℝ} {h : E × ℝ → F} {y₀ : ℝ}
    (hU : IsOpen U) (hS : IsOpen S) (hh : AnalyticOnNhd ℝ h (U ×ˢ S))
    (hzero : ∀ x ∈ U, h (x, y₀) = 0) :
    ∃ h₁ : E × ℝ → F, AnalyticOnNhd ℝ h₁ (U ×ˢ S) ∧
      (∀ p ∈ U ×ˢ S, h p = (p.2 - y₀) • h₁ p) ∧
      ∀ h₂ : E × ℝ → F, ContinuousOn h₂ (U ×ˢ S) →
        (∀ p ∈ U ×ˢ S, h p = (p.2 - y₀) • h₂ p) → Set.EqOn h₂ h₁ (U ×ˢ S) := by
  refine ⟨RealAnalytic.hyperplaneQuot h y₀, hh.hyperplaneQuot hU hzero, fun p hp ↦ ?_,
    fun _ hh₂ hfac ↦ RealAnalytic.eqOn_hyperplaneQuot_of_continuousOn hS hh₂ hfac⟩
  exact (RealAnalytic.smul_hyperplaneQuot_of_eq_zero (hzero p.1 hp.1)).symm

/-- **Open-slab hyperplane division on `U ×ˢ Ioo L₁ L₃`**: specialization of
`AnalyticOnNhd.existsUnique_hyperplane_div` to an open interval `S = Ioo L₁ L₃`. -/
theorem existsUnique_hyperplane_div_Ioo {U : Set E} {L₁ L₂ L₃ : ℝ} {h : E × ℝ → F}
    (hU : IsOpen U) (hh : AnalyticOnNhd ℝ h (U ×ˢ Set.Ioo L₁ L₃))
    (hzero : ∀ x ∈ U, h (x, L₂) = 0) :
    ∃ h₁ : E × ℝ → F, AnalyticOnNhd ℝ h₁ (U ×ˢ Set.Ioo L₁ L₃) ∧
      (∀ p ∈ U ×ˢ Set.Ioo L₁ L₃, h p = (p.2 - L₂) • h₁ p) ∧
      ∀ h₂ : E × ℝ → F, ContinuousOn h₂ (U ×ˢ Set.Ioo L₁ L₃) →
        (∀ p ∈ U ×ˢ Set.Ioo L₁ L₃, h p = (p.2 - L₂) • h₂ p) →
        Set.EqOn h₂ h₁ (U ×ˢ Set.Ioo L₁ L₃) :=
  hh.existsUnique_hyperplane_div hU isOpen_Ioo hzero

/-- **Analytic divisibility criterion across a hyperplane slice**: when `U ⊆ E` is open and
`y₀ ∈ S`, an analytic function `h` on `U ×ˢ S` vanishes on `U × {y₀}` iff it factors as
`h p = (p.2 - y₀) • h₁ p` for a function `h₁` analytic on `U ×ˢ S`. -/
theorem hyperplane_div_iff {U : Set E} {S : Set ℝ} {h : E × ℝ → F} {y₀ : ℝ}
    (hU : IsOpen U) (hy₀ : y₀ ∈ S) (hh : AnalyticOnNhd ℝ h (U ×ˢ S)) :
    (∀ x ∈ U, h (x, y₀) = 0) ↔
      ∃ h₁ : E × ℝ → F, AnalyticOnNhd ℝ h₁ (U ×ˢ S) ∧
        ∀ p ∈ U ×ˢ S, h p = (p.2 - y₀) • h₁ p := by
  refine ⟨fun hzero ↦ ⟨RealAnalytic.hyperplaneQuot h y₀, hh.hyperplaneQuot hU hzero,
    fun p hp ↦ (RealAnalytic.smul_hyperplaneQuot_of_eq_zero (hzero p.1 hp.1)).symm⟩, ?_⟩
  rintro ⟨h₁, -, hfac⟩ x hx
  simpa using hfac (x, y₀) ⟨hx, hy₀⟩

/-- **Open-slab divisibility criterion for `L₁ < L₂ < L₃`**: an analytic function `h` on
`U ×ˢ Ioo L₁ L₃` vanishes on `U × {L₂}` iff it factors as `h p = (p.2 - L₂) • h₁ p` for a map
`h₁` analytic on `U ×ˢ Ioo L₁ L₃`. -/
theorem hyperplane_div_iff_Ioo {U : Set E} {L₁ L₂ L₃ : ℝ} {h : E × ℝ → F}
    (hU : IsOpen U) (h₁₂ : L₁ < L₂) (h₂₃ : L₂ < L₃)
    (hh : AnalyticOnNhd ℝ h (U ×ˢ Set.Ioo L₁ L₃)) :
    (∀ x ∈ U, h (x, L₂) = 0) ↔
      ∃ h₁ : E × ℝ → F, AnalyticOnNhd ℝ h₁ (U ×ˢ Set.Ioo L₁ L₃) ∧
        ∀ p ∈ U ×ˢ Set.Ioo L₁ L₃, h p = (p.2 - L₂) • h₁ p :=
  hh.hyperplane_div_iff hU ⟨h₁₂, h₂₃⟩

end GlobalDivision

end AnalyticOnNhd

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

namespace RealAnalytic

/-- Positive witness on `ℝ × ℝ`: `h (x, y) = x * Real.sin (y - 1)` admits a unique global
real-analytic hyperplane quotient along `y = 1`, taking the value `x` on the hyperplane `y = 1`. -/
theorem existsUnique_hyperplane_div_x_mul_sin :
    ∃ h₁ : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ h₁ (Set.univ ×ˢ Set.univ) ∧
      (∀ p : ℝ × ℝ, p.1 * Real.sin (p.2 - 1) = (p.2 - 1) * h₁ p) ∧
      (∀ x : ℝ, h₁ (x, 1) = x) ∧
      ∀ h₂ : ℝ × ℝ → ℝ, ContinuousOn h₂ (Set.univ ×ˢ Set.univ) →
        (∀ p : ℝ × ℝ, p.1 * Real.sin (p.2 - 1) = (p.2 - 1) * h₂ p) →
        Set.EqOn h₂ h₁ (Set.univ ×ˢ Set.univ) := by
  let h : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.sin (p.2 - 1)
  have hh_an : AnalyticOnNhd ℝ h (Set.univ ×ˢ Set.univ) := fun p _ ↦
    analyticAt_fst.mul (Real.analyticAt_sin.comp (analyticAt_snd.sub analyticAt_const))
  have hzero : ∀ x ∈ (Set.univ : Set ℝ), h (x, 1) = 0 := fun x _ ↦ by simp [h]
  obtain ⟨h₁, hh₁_an, hh₁_fac, hh₁_uniq⟩ :=
    hh_an.existsUnique_hyperplane_div isOpen_univ isOpen_univ hzero
  have hh₁_eq : Set.EqOn h₁ (hyperplaneQuot h 1) (Set.univ ×ˢ Set.univ) :=
    eqOn_hyperplaneQuot_of_continuousOn isOpen_univ hh₁_an.continuousOn hh₁_fac
  refine ⟨h₁, hh₁_an, fun p ↦ by simpa [h, smul_eq_mul] using hh₁_fac p ⟨trivial, trivial⟩,
    fun x ↦ ?_, fun h₂ hh₂ hfac₂ ↦ hh₁_uniq h₂ hh₂ fun p _ ↦ by
      simpa [h, smul_eq_mul] using hfac₂ p⟩
  rw [hh₁_eq ⟨trivial, trivial⟩, hyperplaneQuot_self]
  have hderiv : HasDerivAt (fun t : ℝ ↦ h (x, t)) x 1 := by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - 1)) (Real.cos ((1 : ℝ) - 1)) 1 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin ((1 : ℝ) - 1)).comp (h := fun t : ℝ ↦ t - 1) (1 : ℝ)
          ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ))
    simpa [h] using hsin.const_mul x
  simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) hderiv.hasFDerivAt.fderiv

/-- Sharpness witness on `ℝ ×ˢ Ioo (-1) 1`: the non-vanishing function `(x, y) ↦ (1 : ℝ)`
cannot be factored as `(y - 0) • h₁ (x, y)` even for a continuous function `h₁` on
`ℝ ×ˢ Ioo (-1) 1`. -/
theorem not_exists_continuousOn_hyperplane_div_const_one :
    ¬ ∃ h₁ : ℝ × ℝ → ℝ,
      ContinuousOn h₁ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1, (1 : ℝ) = (p.2 - 0) • h₁ p := by
  rintro ⟨h₁, -, hfac⟩
  have h0 := hfac ((0 : ℝ), (0 : ℝ)) ⟨trivial, by norm_num, by norm_num⟩
  norm_num at h0

/-- Sharpness of continuity for uniqueness: dropping continuity of `h₂` allows distinct factor
functions satisfying `x * y = (y - 0) • h₂ (x, y)` everywhere on `ℝ × ℝ`. -/
theorem exists_discontinuous_hyperplane_div_ne_quot :
    ∃ h₂ : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, p.1 * p.2 = (p.2 - 0) • h₂ p) ∧
      h₂ (0, 0) ≠ hyperplaneQuot (fun p : ℝ × ℝ ↦ p.1 * p.2) 0 (0, 0) := by
  classical
  refine ⟨fun p ↦ if p.2 = 0 then (1 : ℝ) else p.1, fun p ↦ ?_, ?_⟩
  · by_cases hp : p.2 = 0 <;> simp [hp, smul_eq_mul, mul_comm]
  · simp [hyperplaneQuot_self]

end RealAnalytic
