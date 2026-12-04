/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# $C^1$ Regularity Upgrade for Lipschitz and Absolutely Continuous Functions

This module establishes the classical one-dimensional regularity upgrade from absolute continuity
(and in particular local or global Lipschitz continuity) with an almost-everywhere continuous
derivative to genuine $C^1$ regularity for maps `h : ℝ → E` valued in a real Banach space `E`,
together with real-valued `deriv` specializations and $C^1$ interval-diffeomorphism inversion
under a strictly positive continuous derivative.

## Main declarations

* `AbsolutelyContinuousOnInterval.eq_add_intervalIntegral_of_ae_hasDerivAt`,
  `AbsolutelyContinuousOnInterval.intervalIntegral_eq_sub_of_ae_hasDerivAt`: Banach-valued
  fundamental theorem of calculus recovering `h x = h a + ∫ t in a..x, g t` on `Set.Icc a b`
  from `AbsolutelyContinuousOnInterval h a b`, `ContinuousOn g (Set.Icc a b)`, and
  `∀ᵐ x ∂volume, x ∈ Set.Ioo a b → HasDerivAt h (g x) x`.
* `AbsolutelyContinuousOnInterval.hasDerivWithinAt_Icc_of_ae_hasDerivAt`,
  `AbsolutelyContinuousOnInterval.hasDerivAt_of_mem_Ioo_of_ae_hasDerivAt`,
  `AbsolutelyContinuousOnInterval.contDiffOn_one_Icc_of_ae_hasDerivAt`,
  `AbsolutelyContinuousOnInterval.derivWithin_Icc_eq_of_ae_hasDerivAt`: pointwise differentiability
  and $C^1$ upgrade on `Set.Icc a b` (`a < b`) and `Set.Ioo a b`.
* `LipschitzOnWith.hasDerivWithinAt_Icc_of_ae_hasDerivAt`,
  `LipschitzOnWith.contDiffOn_one_Icc_of_ae_hasDerivAt`,
  `LocallyLipschitzOn.hasDerivAt_of_isOpen_of_ae_hasDerivAt`,
  `LocallyLipschitzOn.contDiffOn_one_of_isOpen_of_ae_hasDerivAt`,
  `LipschitzOnWith.contDiffOn_one_of_isOpen_of_ae_hasDerivAt`,
  `LocallyLipschitz.hasDerivAt_of_ae_hasDerivAt`,
  `LocallyLipschitz.contDiff_one_of_ae_hasDerivAt`,
  `LipschitzWith.contDiff_one_of_ae_hasDerivAt`: Lipschitz and locally Lipschitz $C^1$ upgrades
  on closed intervals, open subsets of `ℝ`, and all of `ℝ`.
* `AbsolutelyContinuousOnInterval.contDiffOn_one_Icc_of_ae_deriv_eq`,
  `LipschitzOnWith.contDiffOn_one_Icc_of_ae_deriv_eq`,
  `LocallyLipschitzOn.contDiffOn_one_of_isOpen_of_ae_deriv_eq`,
  `LocallyLipschitz.contDiff_one_of_ae_deriv_eq`,
  `LipschitzWith.contDiff_one_of_ae_deriv_eq`: real-valued specializations stated directly in
  terms of `deriv h x = g x` almost everywhere (discharging a.e. differentiability automatically).
* `LipschitzOnWith.strictMonoOn_Icc_of_ae_hasDerivAt_pos`,
  `LipschitzOnWith.exists_contDiffOn_one_inverse_Icc`,
  `LipschitzOnWith.exists_contDiffOn_one_inverse_Icc_of_ae_deriv_eq`: strict monotonicity and
  existence of a strictly increasing $C^1$ inverse on `Set.Icc (h a) (h b)` with derivative
  `(g ∘ hinv)⁻¹` when `g > 0` on `Set.Icc a b`.
* `exists_lipschitz_contDiffOn_one_witness`, `exists_lipschitz_c1_inverse_witness`,
  `lipschitzWith_one_abs_not_contDiff_one`, `ae_hasDerivAt_zero_indicator_not_contDiff_one`:
  nontrivial positive non-vacuity witnesses and sharpness counterexamples showing neither
  continuity of `g` nor absolute continuity of `h` can be omitted.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

section IntervalIntegralRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma ae_mem_Ioo_of_mem_Icc {a b : ℝ} :
    ∀ᵐ x ∂volume, x ∈ Icc a b → x ∈ Ioo a b := by
  have hnull : volume ({a, b} : Set ℝ) = 0 := by
    rw [Set.insert_eq]
    exact measure_union_null (by simp) (by simp)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hxIcc
  refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
  · rintro rfl; exact hx (by simp)
  · rintro rfl; exact hx (by simp)

omit [CompleteSpace E] in
private lemma absolutelyContinuousOnInterval_intervalIntegral_of_continuousOn
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, g t) a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith M (fun x ↦ ∫ t in a..x, g t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hsub : (∫ t in a..x, g t) - (∫ t in a..y, g t) = ∫ t in y..x, g t := by
      have h1 : IntervalIntegrable g volume a x :=
        (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
      have h2 : IntervalIntegrable g volume a y :=
        (hg.mono (by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)).intervalIntegrable
      exact intervalIntegral.integral_interval_sub_left h1 h2
    rw [hsub]
    calc ‖∫ t in y..x, g t‖
      _ ≤ (M : ℝ) * |x - y| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have htIcc : t ∈ Icc a b :=
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)) ht
        exact (hC t htIcc).trans (le_max_left C 0)
      _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]
  exact hlip.absolutelyContinuousOnInterval

/-- Banach-valued fundamental theorem of calculus for absolutely continuous functions with a
continuous almost-everywhere derivative on `[a, b]`: if `h : ℝ → E` is absolutely continuous on
`uIcc a b` (`a ≤ b`), `g : ℝ → E` is continuous on `Icc a b`, and `HasDerivAt h (g x) x` holds for
almost every `x ∈ Ioo a b`, then `h x = h a + ∫ t in a..x, g t` for every `x ∈ Icc a b`. -/
theorem AbsolutelyContinuousOnInterval.eq_add_intervalIntegral_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ∀ x ∈ Icc a b, h x = h a + ∫ t in a..x, g t := by
  let P : ℝ → E := fun x ↦ ∫ t in a..x, g t
  have hP_ac : AbsolutelyContinuousOnInterval P a b :=
    absolutelyContinuousOnInterval_intervalIntegral_of_continuousOn hab hg
  have hd_ac : AbsolutelyContinuousOnInterval (fun x ↦ h x - P x) a b := hh.sub hP_ac
  have hP_deriv : ∀ x ∈ Ioo a b, HasDerivAt P (g x) x := by
    intro x hx
    have hint : IntervalIntegrable g volume a x :=
      (hg.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
    have hcontAt : ContinuousAt g x := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
      ⟨Ioo a b, isOpen_Ioo.mem_nhds hx,
        (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hd_zero : ∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt (fun t ↦ h t - P t) 0 x := by
    filter_upwards [ae_mem_Ioo_of_mem_Icc (a := a) (b := b), hderiv] with x hxIoo hxderiv hxu
    rw [uIcc_of_le hab] at hxu
    have hx' : x ∈ Ioo a b := hxIoo hxu
    have hsub : HasDerivAt (fun t ↦ h t - P t) (g x - g x) x := (hxderiv hx').sub (hP_deriv x hx')
    simpa [sub_self] using hsub
  obtain ⟨C, hC⟩ := hd_ac.const_of_ae_hasDerivAt_zero hd_zero
  have haC : h a = C := by
    have hCa := hC a left_mem_uIcc
    simpa [P] using hCa
  intro x hx
  have hCx := hC x (by rw [uIcc_of_le hab]; exact hx)
  rw [← haC] at hCx
  exact eq_add_of_sub_eq hCx

/-- Under the hypotheses of
`AbsolutelyContinuousOnInterval.eq_add_intervalIntegral_of_ae_hasDerivAt`, for all
`u, v ∈ Icc a b` one has `∫ t in u..v, g t = h v - h u`. -/
theorem AbsolutelyContinuousOnInterval.intervalIntegral_eq_sub_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ t in u..v, g t = h v - h u := by
  have hrep := hh.eq_add_intervalIntegral_of_ae_hasDerivAt hab hg hderiv
  have hint_u : IntervalIntegrable g volume a u :=
    (hg.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
  have hint_v : IntervalIntegrable g volume a v :=
    (hg.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2)).intervalIntegrable
  rw [hrep v hv, hrep u hu, add_sub_add_left_eq_sub]
  exact (intervalIntegral.integral_interval_sub_left hint_v hint_u).symm

/-- If `h : ℝ → E` is absolutely continuous on `uIcc a b` (`a ≤ b`), `g : ℝ → E` is continuous on
`Icc a b`, and `HasDerivAt h (g x) x` holds for almost every `x ∈ Ioo a b`, then `h` has
derivative `g x` within `Icc a b` at every `x ∈ Icc a b`. -/
theorem AbsolutelyContinuousOnInterval.hasDerivWithinAt_Icc_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x := by
  have hrep := hh.eq_add_intervalIntegral_of_ae_hasDerivAt hab hg hderiv
  intro x hx
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hEq : x = a := le_antisymm hx.2 hx.1
    subst hEq
    have hsing : Icc x x = {x} := Icc_self x
    rw [hsing, hasDerivWithinAt_iff_isLittleO]
    simp
  · have hint : IntervalIntegrable g volume a x :=
      (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc a b] x) volume :=
      ⟨Icc a b, self_mem_nhdsWithin, hg.aestronglyMeasurable measurableSet_Icc⟩
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hP : HasDerivWithinAt (fun y ↦ h a + ∫ t in a..y, g t) (g x) (Icc a b) x := by
      simpa using (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hg x hx)).const_add
        (h a)
    exact hP.congr (fun y hy ↦ hrep y hy) (hrep x hx)

/-- If `h : ℝ → E` is absolutely continuous on `uIcc a b`, `g : ℝ → E` is continuous on `Icc a b`,
and `HasDerivAt h (g x) x` holds for almost every `x ∈ Ioo a b`, then `HasDerivAt h (g x) x` holds
at every interior point `x ∈ Ioo a b`. -/
theorem AbsolutelyContinuousOnInterval.hasDerivAt_of_mem_Ioo_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ}
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ∀ x ∈ Ioo a b, HasDerivAt h (g x) x := by
  intro x hx
  have hab : a ≤ b := (hx.1.trans hx.2).le
  exact (hh.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab hg hderiv x
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- $C^1$ regularity upgrade on a nondegenerate closed interval `[a, b]` (`a < b`): if `h : ℝ → E`
is absolutely continuous on `uIcc a b`, `g : ℝ → E` is continuous on `Icc a b`, and
`HasDerivAt h (g x) x` holds for almost every `x ∈ Ioo a b`, then `ContDiffOn ℝ 1 h (Icc a b)`. -/
theorem AbsolutelyContinuousOnInterval.contDiffOn_one_Icc_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ContDiffOn ℝ 1 h (Icc a b) := by
  have hdw := hh.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab.le hg hderiv
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun x hx ↦ (hdw x hx).differentiableWithinAt, ?_⟩
  exact hg.congr fun x hx ↦ (hdw x hx).derivWithin (huniq x hx)

/-- Under the hypotheses of `AbsolutelyContinuousOnInterval.contDiffOn_one_Icc_of_ae_hasDerivAt`,
`derivWithin h (Icc a b) x = g x` for every `x ∈ Icc a b`. -/
theorem AbsolutelyContinuousOnInterval.derivWithin_Icc_eq_of_ae_hasDerivAt
    {h g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ∀ x ∈ Icc a b, derivWithin h (Icc a b) x = g x := by
  have hdw := hh.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab.le hg hderiv
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  exact fun x hx ↦ (hdw x hx).derivWithin (huniq x hx)

end IntervalIntegralRepresentation

section LipschitzC1Upgrade

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise differentiability within `Icc a b` for a Lipschitz map `h : ℝ → E` whose
almost-everywhere derivative on `Ioo a b` agrees with a continuous function `g` on `Icc a b`. -/
theorem LipschitzOnWith.hasDerivWithinAt_Icc_of_ae_hasDerivAt
    {h g : ℝ → E} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x := by
  have hac : AbsolutelyContinuousOnInterval h a b :=
    (by rwa [uIcc_of_le hab] : LipschitzOnWith K h (uIcc a b)).absolutelyContinuousOnInterval
  exact hac.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab hg hderiv

/-- $C^1$ regularity upgrade on a nondegenerate closed interval `[a, b]` (`a < b`): if `h : ℝ → E`
is Lipschitz on `Icc a b`, `g : ℝ → E` is continuous on `Icc a b`, and `HasDerivAt h (g x) x`
holds for almost every `x ∈ Ioo a b`, then `ContDiffOn ℝ 1 h (Icc a b)`. -/
theorem LipschitzOnWith.contDiffOn_one_Icc_of_ae_hasDerivAt
    {h g : ℝ → E} {K : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x) :
    ContDiffOn ℝ 1 h (Icc a b) := by
  have hac : AbsolutelyContinuousOnInterval h a b :=
    (by rwa [uIcc_of_le hab.le] : LipschitzOnWith K h (uIcc a b)).absolutelyContinuousOnInterval
  exact hac.contDiffOn_one_Icc_of_ae_hasDerivAt hab hg hderiv

/-- On an open set `s ⊆ ℝ`, if `h : ℝ → E` is locally Lipschitz on `s`, `g : ℝ → E` is continuous
on `s`, and `HasDerivAt h (g x) x` holds for almost every `x ∈ s`, then `HasDerivAt h (g x) x`
holds at every `x ∈ s`. -/
theorem LocallyLipschitzOn.hasDerivAt_of_isOpen_of_ae_hasDerivAt
    {h g : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hh : LocallyLipschitzOn s h)
    (hg : ContinuousOn g s)
    (hderiv : ∀ᵐ x ∂volume, x ∈ s → HasDerivAt h (g x) x) :
    ∀ x ∈ s, HasDerivAt h (g x) x := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hh hx
  have hts : t ∩ s ∈ 𝓝 x := by
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at ht
    exact inter_mem ht (hs.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hts
  have hIcc : Icc (x - ε / 2) (x + ε / 2) ⊆ t ∩ s := by
    intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hlip : LipschitzOnWith K h (uIcc (x - ε / 2) (x + ε / 2)) := by
    rw [uIcc_of_le (by linarith)]
    exact hK.mono (hIcc.trans inter_subset_left)
  have hcont : ContinuousOn g (Icc (x - ε / 2) (x + ε / 2)) :=
    hg.mono (hIcc.trans inter_subset_right)
  have hae : ∀ᵐ y ∂volume, y ∈ Ioo (x - ε / 2) (x + ε / 2) → HasDerivAt h (g y) y := by
    filter_upwards [hderiv] with y hy hyIoo
    exact hy ((hIcc.trans inter_subset_right) (Ioo_subset_Icc_self hyIoo))
  exact hlip.absolutelyContinuousOnInterval.hasDerivAt_of_mem_Ioo_of_ae_hasDerivAt hcont hae x
    ⟨by linarith, by linarith⟩

/-- $C^1$ regularity upgrade on an open set `s ⊆ ℝ`: if `h : ℝ → E` is locally Lipschitz on `s`,
`g : ℝ → E` is continuous on `s`, and `HasDerivAt h (g x) x` holds for almost every `x ∈ s`, then
`ContDiffOn ℝ 1 h s`. -/
theorem LocallyLipschitzOn.contDiffOn_one_of_isOpen_of_ae_hasDerivAt
    {h g : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hh : LocallyLipschitzOn s h)
    (hg : ContinuousOn g s)
    (hderiv : ∀ᵐ x ∂volume, x ∈ s → HasDerivAt h (g x) x) :
    ContDiffOn ℝ 1 h s := by
  have hd := hh.hasDerivAt_of_isOpen_of_ae_hasDerivAt hs hg hderiv
  rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun x hx ↦ (hd x hx).hasDerivWithinAt.derivWithin (hs.uniqueDiffOn x hx)

/-- $C^1$ regularity upgrade for a `LipschitzOnWith` map `h : ℝ → E` on an open set `s ⊆ ℝ`
(such as an open interval `Ioo a b`) whose almost-everywhere derivative agrees with a continuous
function `g` on `s`. -/
theorem LipschitzOnWith.contDiffOn_one_of_isOpen_of_ae_hasDerivAt
    {h g : ℝ → E} {K : ℝ≥0} {s : Set ℝ} (hs : IsOpen s)
    (hh : LipschitzOnWith K h s)
    (hg : ContinuousOn g s)
    (hderiv : ∀ᵐ x ∂volume, x ∈ s → HasDerivAt h (g x) x) :
    ContDiffOn ℝ 1 h s :=
  LocallyLipschitzOn.contDiffOn_one_of_isOpen_of_ae_hasDerivAt hs
    (fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hh⟩) hg hderiv

/-- Global pointwise differentiability on `ℝ`: if `h : ℝ → E` is locally Lipschitz, `g : ℝ → E` is
continuous, and `HasDerivAt h (g x) x` holds almost everywhere, then `HasDerivAt h (g x) x` holds
for every `x : ℝ`. -/
theorem LocallyLipschitz.hasDerivAt_of_ae_hasDerivAt
    {h g : ℝ → E}
    (hh : LocallyLipschitz h)
    (hg : Continuous g)
    (hderiv : ∀ᵐ x ∂volume, HasDerivAt h (g x) x) :
    ∀ x : ℝ, HasDerivAt h (g x) x := fun x ↦
  (hh.locallyLipschitzOn (s := univ)).hasDerivAt_of_isOpen_of_ae_hasDerivAt isOpen_univ
    hg.continuousOn (hderiv.mono fun _ hx _ ↦ hx) x (mem_univ x)

/-- Global $C^1$ regularity upgrade on `ℝ`: if `h : ℝ → E` is locally Lipschitz, `g : ℝ → E` is
continuous, and `HasDerivAt h (g x) x` holds almost everywhere, then `ContDiff ℝ 1 h`. -/
theorem LocallyLipschitz.contDiff_one_of_ae_hasDerivAt
    {h g : ℝ → E}
    (hh : LocallyLipschitz h)
    (hg : Continuous g)
    (hderiv : ∀ᵐ x ∂volume, HasDerivAt h (g x) x) :
    ContDiff ℝ 1 h := by
  rw [← contDiffOn_univ]
  exact (hh.locallyLipschitzOn (s := univ)).contDiffOn_one_of_isOpen_of_ae_hasDerivAt isOpen_univ
    hg.continuousOn (hderiv.mono fun _ hx _ ↦ hx)

/-- Global $C^1$ regularity upgrade on `ℝ` for a globally Lipschitz map `h : ℝ → E` with a
continuous almost-everywhere derivative `g : ℝ → E`. -/
theorem LipschitzWith.contDiff_one_of_ae_hasDerivAt
    {h g : ℝ → E} {K : ℝ≥0}
    (hh : LipschitzWith K h)
    (hg : Continuous g)
    (hderiv : ∀ᵐ x ∂volume, HasDerivAt h (g x) x) :
    ContDiff ℝ 1 h :=
  hh.locallyLipschitz.contDiff_one_of_ae_hasDerivAt hg hderiv

end LipschitzC1Upgrade

section RealDerivSpecializations

/-- Real-valued $C^1$ regularity upgrade on `[a, b]` (`a < b`) stated directly in terms of `deriv`:
if `h : ℝ → ℝ` is absolutely continuous on `uIcc a b`, `g : ℝ → ℝ` is continuous on `Icc a b`, and
`deriv h x = g x` for almost every `x ∈ Ioo a b`, then `ContDiffOn ℝ 1 h (Icc a b)` and
`HasDerivWithinAt h (g x) (Icc a b) x` for every `x ∈ Icc a b`. -/
theorem AbsolutelyContinuousOnInterval.contDiffOn_one_Icc_of_ae_deriv_eq
    {h g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : AbsolutelyContinuousOnInterval h a b)
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → deriv h x = g x) :
    ContDiffOn ℝ 1 h (Icc a b) ∧ ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x := by
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x := by
    filter_upwards [hh.ae_differentiableAt, hderiv] with x hdiff heq hx
    have hxu : x ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self hx
    rw [← heq hx]
    exact (hdiff hxu).hasDerivAt
  exact ⟨hh.contDiffOn_one_Icc_of_ae_hasDerivAt hab hg hae,
    hh.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab.le hg hae⟩

/-- Real-valued Lipschitz $C^1$ regularity upgrade on `[a, b]` (`a < b`) stated directly in terms
of `deriv`: if `h : ℝ → ℝ` is Lipschitz on `Icc a b`, `g : ℝ → ℝ` is continuous on `Icc a b`, and
`deriv h x = g x` for almost every `x ∈ Ioo a b`, then `ContDiffOn ℝ 1 h (Icc a b)` and
`HasDerivWithinAt h (g x) (Icc a b) x` for every `x ∈ Icc a b`. -/
theorem LipschitzOnWith.contDiffOn_one_Icc_of_ae_deriv_eq
    {h g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → deriv h x = g x) :
    ContDiffOn ℝ 1 h (Icc a b) ∧ ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x := by
  have hac : AbsolutelyContinuousOnInterval h a b :=
    (by rwa [uIcc_of_le hab.le] : LipschitzOnWith K h (uIcc a b)).absolutelyContinuousOnInterval
  exact hac.contDiffOn_one_Icc_of_ae_deriv_eq hab hg hderiv

/-- Real-valued $C^1$ regularity upgrade on an open set `s ⊆ ℝ` stated directly in terms of
`deriv`: if `h : ℝ → ℝ` is locally Lipschitz on `s`, `g : ℝ → ℝ` is continuous on `s`, and
`deriv h x = g x` for almost every `x ∈ s`, then `ContDiffOn ℝ 1 h s` and `HasDerivAt h (g x) x`
for every `x ∈ s`. -/
theorem LocallyLipschitzOn.contDiffOn_one_of_isOpen_of_ae_deriv_eq
    {h g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hh : LocallyLipschitzOn s h)
    (hg : ContinuousOn g s)
    (hderiv : ∀ᵐ x ∂volume, x ∈ s → deriv h x = g x) :
    ContDiffOn ℝ 1 h s ∧ ∀ x ∈ s, HasDerivAt h (g x) x := by
  have hpoint : ∀ x ∈ s, HasDerivAt h (g x) x := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ := hh hx
    have hts : t ∩ s ∈ 𝓝 x := by
      rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at ht
      exact inter_mem ht (hs.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hts
    have hIcc : Icc (x - ε / 2) (x + ε / 2) ⊆ t ∩ s := by
      intro y hy
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hlip : LipschitzOnWith K h (Icc (x - ε / 2) (x + ε / 2)) :=
      hK.mono (hIcc.trans inter_subset_left)
    have hcont : ContinuousOn g (Icc (x - ε / 2) (x + ε / 2)) :=
      hg.mono (hIcc.trans inter_subset_right)
    have hae : ∀ᵐ y ∂volume, y ∈ Ioo (x - ε / 2) (x + ε / 2) → deriv h y = g y := by
      filter_upwards [hderiv] with y hy hyIoo
      exact hy ((hIcc.trans inter_subset_right) (Ioo_subset_Icc_self hyIoo))
    have hdw := (hlip.contDiffOn_one_Icc_of_ae_deriv_eq (by linarith) hcont hae).2 x
      ⟨by linarith, by linarith⟩
    exact hdw.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨?_, hpoint⟩
  rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hpoint x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun x hx ↦ (hpoint x hx).hasDerivWithinAt.derivWithin (hs.uniqueDiffOn x hx)

/-- Global real-valued $C^1$ regularity upgrade on `ℝ` stated directly in terms of `deriv`: if
`h : ℝ → ℝ` is locally Lipschitz, `g : ℝ → ℝ` is continuous, and `deriv h x = g x` almost
everywhere, then `ContDiff ℝ 1 h` and `HasDerivAt h (g x) x` for every `x : ℝ`. -/
theorem LocallyLipschitz.contDiff_one_of_ae_deriv_eq
    {h g : ℝ → ℝ}
    (hh : LocallyLipschitz h)
    (hg : Continuous g)
    (hderiv : ∀ᵐ x ∂volume, deriv h x = g x) :
    ContDiff ℝ 1 h ∧ ∀ x : ℝ, HasDerivAt h (g x) x := by
  have hres := (hh.locallyLipschitzOn (s := univ)).contDiffOn_one_of_isOpen_of_ae_deriv_eq
    isOpen_univ hg.continuousOn (hderiv.mono fun _ hx _ ↦ hx)
  exact ⟨contDiffOn_univ.mp hres.1, fun x ↦ hres.2 x (mem_univ x)⟩

/-- Global real-valued $C^1$ regularity upgrade on `ℝ` for a globally Lipschitz map `h : ℝ → ℝ`
with `deriv h x = g x` almost everywhere for a continuous `g : ℝ → ℝ`. -/
theorem LipschitzWith.contDiff_one_of_ae_deriv_eq
    {h g : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h)
    (hg : Continuous g)
    (hderiv : ∀ᵐ x ∂volume, deriv h x = g x) :
    ContDiff ℝ 1 h ∧ ∀ x : ℝ, HasDerivAt h (g x) x :=
  hh.locallyLipschitz.contDiff_one_of_ae_deriv_eq hg hderiv

end RealDerivSpecializations

section RealC1InverseOnIcc

/-- If `h : ℝ → ℝ` is Lipschitz on `Icc a b` (`a < b`) and its almost-everywhere derivative on
`Ioo a b` agrees with a strictly positive continuous function `g` on `Icc a b`, then `h` is
strictly increasing on `Icc a b`. -/
theorem LipschitzOnWith.strictMonoOn_Icc_of_ae_hasDerivAt_pos
    {h g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    StrictMonoOn h (Icc a b) := by
  have hac : AbsolutelyContinuousOnInterval h a b :=
    (by rwa [uIcc_of_le hab.le] : LipschitzOnWith K h (uIcc a b)).absolutelyContinuousOnInterval
  have hhd := hac.hasDerivAt_of_mem_Ioo_of_ae_hasDerivAt hg hderiv
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hh.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hhd x hx).deriv]
  exact hpos x (Ioo_subset_Icc_self hx)

private lemma hasDerivWithinAt_left_inverse_of_strictMonoOn
    {h hinv g : ℝ → ℝ} {a b y : ℝ}
    (_hmono : StrictMonoOn h (Icc a b))
    (hmaps : MapsTo hinv (Icc (h a) (h b)) (Icc a b))
    (hright : RightInvOn hinv h (Icc (h a) (h b)))
    (hinv_cont : ContinuousOn hinv (Icc (h a) (h b)))
    (hinv_inj : InjOn hinv (Icc (h a) (h b)))
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g x)
    (hy : y ∈ Icc (h a) (h b)) :
    HasDerivWithinAt hinv (g (hinv y))⁻¹ (Icc (h a) (h b)) y := by
  have hx : hinv y ∈ Icc a b := hmaps hy
  have hgne : g (hinv y) ≠ 0 := (hpos (hinv y) hx).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_h : Tendsto (slope h (hinv y)) (𝓝[Icc a b \ {hinv y}] (hinv y)) (𝓝 (g (hinv y))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hderiv (hinv y) hx)
  have htend_inv :
      Tendsto hinv (𝓝[Icc (h a) (h b) \ {y}] y) (𝓝[Icc a b \ {hinv y}] (hinv y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hinv_cont y hy).mono_left (nhdsWithin_mono y sdiff_subset)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨hmaps hz.1, fun heq ↦ hz.2 (hinv_inj hz.1 hy heq)⟩
  have hcomp :
      Tendsto (fun z ↦ (slope h (hinv y) (hinv z))⁻¹)
        (𝓝[Icc (h a) (h b) \ {y}] y) (𝓝 (g (hinv y))⁻¹) :=
    (hslope_h.comp htend_inv).inv₀ hgne
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [slope_def_field, hright hz.1, hright hy, inv_div]

/-- $C^1$ interval-diffeomorphism inversion for a Lipschitz map `h : ℝ → ℝ` on `[a, b]` (`a < b`)
whose almost-everywhere derivative agrees with a strictly positive continuous function `g` on
`[a, b]`: `h` maps `Icc a b` bijectively onto `Icc (h a) (h b)` and admits a strictly increasing
$C^1$ inverse `hinv : ℝ → ℝ` on `Icc (h a) (h b)` with derivative `(g (hinv y))⁻¹` at every
`y ∈ Icc (h a) (h b)` (and genuine two-sided `HasDerivAt` at every `y ∈ Ioo (h a) (h b)`). -/
theorem LipschitzOnWith.exists_contDiffOn_one_inverse_Icc
    {h g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    h '' Icc a b = Icc (h a) (h b) ∧
    ∃ hinv : ℝ → ℝ,
      ContDiffOn ℝ 1 hinv (Icc (h a) (h b)) ∧
      StrictMonoOn hinv (Icc (h a) (h b)) ∧
      MapsTo hinv (Icc (h a) (h b)) (Icc a b) ∧
      LeftInvOn hinv h (Icc a b) ∧
      RightInvOn hinv h (Icc (h a) (h b)) ∧
      (∀ y ∈ Icc (h a) (h b), HasDerivWithinAt hinv (g (hinv y))⁻¹ (Icc (h a) (h b)) y) ∧
      (∀ y ∈ Ioo (h a) (h b), HasDerivAt hinv (g (hinv y))⁻¹ y) := by
  classical
  have hmono : StrictMonoOn h (Icc a b) :=
    hh.strictMonoOn_Icc_of_ae_hasDerivAt_pos hab hg hderiv hpos
  have hhab : h a < h b := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have himg : h '' Icc a b = Icc (h a) (h b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab.le hh.continuousOn)
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1,
      hmono.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2⟩
  have hdw : ∀ x ∈ Icc a b, HasDerivWithinAt h (g x) (Icc a b) x :=
    hh.hasDerivWithinAt_Icc_of_ae_hasDerivAt hab.le hg hderiv
  let hinv : ℝ → ℝ := Function.invFunOn h (Icc a b)
  have hmaps : MapsTo hinv (Icc (h a) (h b)) (Icc a b) := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_mem hy
  have hleft : LeftInvOn hinv h (Icc a b) := hmono.injOn.leftInvOn_invFunOn
  have hright : RightInvOn hinv h (Icc (h a) (h b)) := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_eq hy
  have hinv_mono : StrictMonoOn hinv (Icc (h a) (h b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    push Not at hle
    have := hmono.monotoneOn (hmaps hy₂) (hmaps hy₁) hle
    rw [hright hy₂, hright hy₁] at this
    linarith
  have hinv_cont : ContinuousOn hinv (Icc (h a) (h b)) := by
    have hcomp : IsCompact (Icc a b) := isCompact_Icc
    have hhomeo : ContinuousOn hinv (h '' Icc a b) := by
      have hbi : BijOn h (Icc a b) (h '' Icc a b) :=
        ⟨mapsTo_image h (Icc a b), hmono.injOn, surjOn_image h (Icc a b)⟩
      let fsub : Icc a b → (h '' Icc a b) := fun x ↦ ⟨h x, mem_image_of_mem h x.2⟩
      have hfsub_cont : Continuous fsub :=
        (continuousOn_iff_continuous_domRestrict.mp hh.continuousOn).subtype_mk _
      let e : Icc a b ≃ₜ (h '' Icc a b) :=
        Continuous.homeoOfEquivCompactToT2 (f := hbi.equiv h) hfsub_cont
      have hcont_sub : Continuous ((h '' Icc a b).domRestrict hinv) := by
        have heq : ((h '' Icc a b).domRestrict hinv) = fun y ↦ (e.symm y : ℝ) := by
          ext y
          have hye : h (e.symm y : ℝ) = y := congrArg Subtype.val (e.apply_symm_apply y)
          have h1 : hinv (h (e.symm y : ℝ)) = (e.symm y : ℝ) := hleft (e.symm y).2
          simpa [hye] using h1
        rw [heq]
        exact continuous_subtype_val.comp e.symm.continuous
      exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    rwa [himg] at hhomeo
  have hinv_dw :
      ∀ y ∈ Icc (h a) (h b), HasDerivWithinAt hinv (g (hinv y))⁻¹ (Icc (h a) (h b)) y :=
    fun y hy ↦ hasDerivWithinAt_left_inverse_of_strictMonoOn hmono hmaps hright hinv_cont
      hinv_mono.injOn hdw hpos hy
  have hinv_d : ∀ y ∈ Ioo (h a) (h b), HasDerivAt hinv (g (hinv y))⁻¹ y :=
    fun y hy ↦ (hinv_dw y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hinv_c1 : ContDiffOn ℝ 1 hinv (Icc (h a) (h b)) := by
    have huniq : UniqueDiffOn ℝ (Icc (h a) (h b)) := uniqueDiffOn_Icc hhab
    rw [contDiffOn_one_iff_derivWithin huniq]
    refine ⟨fun y hy ↦ (hinv_dw y hy).differentiableWithinAt, ?_⟩
    have hcont_g : ContinuousOn (fun y ↦ (g (hinv y))⁻¹) (Icc (h a) (h b)) :=
      (hg.comp hinv_cont hmaps).inv₀ fun y hy ↦ (hpos (hinv y) (hmaps hy)).ne'
    exact hcont_g.congr fun y hy ↦ (hinv_dw y hy).derivWithin (huniq y hy)
  exact ⟨himg, hinv, hinv_c1, hinv_mono, hmaps, hleft, hright, hinv_dw, hinv_d⟩

/-- Real-valued `deriv` version of `LipschitzOnWith.exists_contDiffOn_one_inverse_Icc`: if
`h : ℝ → ℝ` is Lipschitz on `Icc a b` (`a < b`), `g : ℝ → ℝ` is continuous and strictly positive on
`Icc a b`, and `deriv h x = g x` for almost every `x ∈ Ioo a b`, then
`h '' Icc a b = Icc (h a) (h b)` and `h` admits a strictly increasing $C^1$ inverse `hinv` on
`Icc (h a) (h b)` with derivative `(g (hinv y))⁻¹`. -/
theorem LipschitzOnWith.exists_contDiffOn_one_inverse_Icc_of_ae_deriv_eq
    {h g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hh : LipschitzOnWith K h (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ᵐ x ∂volume, x ∈ Ioo a b → deriv h x = g x)
    (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    h '' Icc a b = Icc (h a) (h b) ∧
    ∃ hinv : ℝ → ℝ,
      ContDiffOn ℝ 1 hinv (Icc (h a) (h b)) ∧
      StrictMonoOn hinv (Icc (h a) (h b)) ∧
      MapsTo hinv (Icc (h a) (h b)) (Icc a b) ∧
      LeftInvOn hinv h (Icc a b) ∧
      RightInvOn hinv h (Icc (h a) (h b)) ∧
      (∀ y ∈ Icc (h a) (h b), HasDerivWithinAt hinv (g (hinv y))⁻¹ (Icc (h a) (h b)) y) ∧
      (∀ y ∈ Ioo (h a) (h b), HasDerivAt hinv (g (hinv y))⁻¹ y) := by
  have hac : AbsolutelyContinuousOnInterval h a b :=
    (by rwa [uIcc_of_le hab.le] : LipschitzOnWith K h (uIcc a b)).absolutelyContinuousOnInterval
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt h (g x) x := by
    filter_upwards [hac.ae_differentiableAt, hderiv] with x hdiff heq hx
    have hxu : x ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self hx
    rw [← heq hx]
    exact (hdiff hxu).hasDerivAt
  exact hh.exists_contDiffOn_one_inverse_Icc hab hg hae hpos

end RealC1InverseOnIcc

section Witnesses

/-- Active non-vacuity witness on any nontrivial real Banach space `E`: for any nonzero `v : E`,
the quadratic curve `h(x) = x ^ 2 • v` satisfies all hypotheses of
`LipschitzOnWith.contDiffOn_one_Icc_of_ae_hasDerivAt` on `[0, 1]` with continuous derivative
`g(x) = (2 * x) • v`, yielding `ContDiffOn ℝ 1 h (Icc 0 1)`. -/
theorem exists_lipschitz_contDiffOn_one_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (h g : ℝ → E) (K : ℝ≥0),
      (∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧
      LipschitzOnWith K h (Icc 0 1) ∧
      ContinuousOn g (Icc 0 1) ∧
      (∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt h (g x) x) ∧
      ContDiffOn ℝ 1 h (Icc 0 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let h : ℝ → E := fun x ↦ (x ^ 2) • v
  let g : ℝ → E := fun x ↦ (2 * x) • v
  have hderiv : ∀ x : ℝ, HasDerivAt h (g x) x := by
    intro x
    simpa [h, g] using ((hasDerivAt_pow 2 x).smul_const v)
  have hlip : LipschitzOnWith ⟨2 * ‖v‖, by positivity⟩ h (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [h, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hfac : |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    rw [hfac]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [hx.1, hy.1])]
      linarith [hx.2, hy.2]
    calc |x + y| * |x - y| * ‖v‖
      _ = |x + y| * ‖v‖ * |x - y| := by ring
      _ ≤ 2 * ‖v‖ * |x - y| := by gcongr
      _ = 2 * ‖v‖ * dist x y := by rw [Real.dist_eq]
  have hg : ContinuousOn g (Icc 0 1) :=
    ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt h (g x) x :=
    Eventually.of_forall fun x _ ↦ hderiv x
  refine ⟨h, g, ⟨2 * ‖v‖, by positivity⟩, ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩,
    hlip, hg, hae, hlip.contDiffOn_one_Icc_of_ae_hasDerivAt zero_lt_one hg hae⟩
  simp [g, hv]

/-- Active non-vacuity witness for `LipschitzOnWith.exists_contDiffOn_one_inverse_Icc`: the affine
map `h(x) = 2 * x + 1` on `[0, 1]` is `2`-Lipschitz with constant derivative `2 > 0`, maps `[0, 1]`
onto `[1, 3]`, and admits a strictly increasing $C^1$ inverse on `[1, 3]`. -/
theorem exists_lipschitz_c1_inverse_witness :
    ∃ (h g : ℝ → ℝ) (K : ℝ≥0),
      LipschitzOnWith K h (Icc 0 1) ∧
      ContinuousOn g (Icc 0 1) ∧
      (∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt h (g x) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧
      h '' Icc 0 1 = Icc (h 0) (h 1) ∧
      ∃ hinv : ℝ → ℝ, ContDiffOn ℝ 1 hinv (Icc (h 0) (h 1)) ∧
        LeftInvOn hinv h (Icc 0 1) ∧ RightInvOn hinv h (Icc (h 0) (h 1)) := by
  let h : ℝ → ℝ := fun x ↦ 2 * x + 1
  let g : ℝ → ℝ := fun _ ↦ 2
  have hlip : LipschitzOnWith 2 h (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    simp only [h, Real.dist_eq, NNReal.coe_ofNat]
    rw [show 2 * x + 1 - (2 * y + 1) = 2 * (x - y) by ring, abs_mul]
    norm_num
  have hg : ContinuousOn g (Icc 0 1) := continuousOn_const
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt h (g x) x :=
    Eventually.of_forall fun x _ ↦ by
      simpa [h, g] using ((hasDerivAt_id x).const_mul 2).add_const 1
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x := fun _ _ ↦ by norm_num [g]
  obtain ⟨himg, hinv, hc1, _, _, hleft, hright, _, _⟩ :=
    hlip.exists_contDiffOn_one_inverse_Icc zero_lt_one hg hae hpos
  exact ⟨h, g, 2, hlip, hg, hae, hpos, himg, hinv, hc1, hleft, hright⟩

/-- Sharpness of the continuity hypothesis on `g`: `abs : ℝ → ℝ` is globally `1`-Lipschitz and
differentiable almost everywhere (at every `x ≠ 0`), yet is not differentiable at `0` and fails
both `ContDiff ℝ 1 abs` and `ContDiffOn ℝ 1 abs (Icc (-1) 1)`. -/
theorem lipschitzWith_one_abs_not_contDiff_one :
    LipschitzWith 1 (abs : ℝ → ℝ) ∧
    (∀ᵐ x ∂volume, HasDerivAt (abs : ℝ → ℝ) (if 0 < x then 1 else -1) x) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
    ¬ ContDiff ℝ 1 (abs : ℝ → ℝ) ∧
    ¬ ContDiffOn ℝ 1 (abs : ℝ → ℝ) (Icc (-1) 1) := by
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have hae : ∀ᵐ x ∂volume, HasDerivAt (abs : ℝ → ℝ) (if 0 < x then 1 else -1) x := by
    have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hne : x ≠ 0 := by simpa using hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt.not_gt, ↓reduceIte]
      exact (hasDerivAt_id x).neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ abs_of_neg hy)
    · simp only [hgt, ↓reduceIte]
      exact (hasDerivAt_id x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ abs_of_pos hy)
  have hnotdiff : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := not_differentiableAt_abs_zero
  have hnotc1 : ¬ ContDiff ℝ 1 (abs : ℝ → ℝ) :=
    fun hc ↦ hnotdiff (hc.differentiable one_ne_zero 0)
  have hnotc1_Icc : ¬ ContDiffOn ℝ 1 (abs : ℝ → ℝ) (Icc (-1) 1) := fun hc ↦
    hnotdiff ((hc.differentiableOn one_ne_zero 0 ⟨by norm_num, by norm_num⟩).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num)))
  exact ⟨hlip, hae, hnotdiff, hnotc1, hnotc1_Icc⟩

/-- Sharpness of the absolute-continuity / Lipschitz hypothesis on `h`: the Heaviside indicator
`Set.indicator (Ici 0) (fun _ ↦ (1 : ℝ))` satisfies `HasDerivAt _ 0 x` almost everywhere (with
globally continuous `g ≡ 0`), yet is discontinuous at `0` and fails `ContDiff ℝ 1`. -/
theorem ae_hasDerivAt_zero_indicator_not_contDiff_one :
    let step : ℝ → ℝ := Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (∀ᵐ x ∂volume, HasDerivAt step 0 x) ∧
    ¬ ContinuousAt step 0 ∧
    ¬ ContDiff ℝ 1 step := by
  intro step
  have hae : ∀ᵐ x ∂volume, HasDerivAt step 0 x := by
    have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hne : x ≠ 0 := by simpa using hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
          Set.indicator_of_notMem (not_le.mpr hy) _)
    · exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦
          Set.indicator_of_mem (le_of_lt hy) _)
  have hnotcont : ¬ ContinuousAt step 0 := by
    intro hcont
    have hlim : Tendsto (fun n : ℕ ↦ step (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (step 0)) := by
      refine hcont.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.neg
    have hzero : (fun n : ℕ ↦ step (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 := by
      ext n
      have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_lt_zero.mpr (by positivity)
      exact Set.indicator_of_notMem (not_le.mpr hneg) _
    rw [hzero] at hlim
    have hstep0 : step 0 = 1 := Set.indicator_of_mem le_rfl _
    rw [hstep0] at hlim
    have : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at this
  have hnotc1 : ¬ ContDiff ℝ 1 step := fun hc ↦ hnotcont hc.continuous.continuousAt
  exact ⟨hae, hnotcont, hnotc1⟩

end Witnesses
