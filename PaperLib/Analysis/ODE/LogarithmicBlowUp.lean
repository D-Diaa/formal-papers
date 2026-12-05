/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ikeda–Sobajima–Wakasa Logarithmic Scale-Average and Blow-Up Machinery

Smooth dyadic cutoff calculus, the Ikeda–Sobajima logarithmic scale-averaging operator (1D and
general `SFinite` measure space), and the Ikeda–Sobajima–Wakasa coupled logarithmic ODI blow-up
lemma with active witnesses and large-`δ` sharpness counterexample.

## Main declarations

* Cutoffs: `ODE.dyadicCutoff`, `ODE.dyadicShellCutoff`, `ODE.rescaledDyadicCutoff`,
  `ODE.rescaledDyadicShellCutoff`, `ODE.contDiff_dyadicCutoff`, `ODE.antitone_dyadicCutoff`,
  `ODE.hasCompactSupport_deriv_dyadicCutoff`, `ODE.exists_deriv_dyadicCutoff_bounds`,
  `ODE.hasDerivAt_rescaledDyadicCutoff`, `ODE.hasDerivAt_deriv_rescaledDyadicCutoff`.
* Scale averages: `ODE.dyadicShellMoment`, `ODE.logScaleAverage1D`, `ODE.spacetimeLogScaleAverage`,
  `ODE.continuousOn_dyadicShellMoment`, `ODE.hasDerivAt_logScaleAverage1D`,
  `ODE.contDiffOn_logScaleAverage1D`, `ODE.logScaleAverage1D_le_log_two_mul`,
  `ODE.logScaleAverage1D_le`, `ODE.hasDerivAt_spacetimeLogScaleAverage`,
  `ODE.spacetimeLogScaleAverage_le_log_two_mul`, `ODE.spacetimeLogScaleAverage_le`.
* Blow-up ODI: `ODE.SatisfiesLogBlowupODI`, `ODE.logBlowupThreshold`, `ODE.logBlowupExpConst`,
  `ODE.SatisfiesLogBlowupODI.lifespan_le_exp`, `ODE.SatisfiesLogBlowupODI.lifespan_le_exp_min`,
  `ODE.exists_satisfiesLogBlowupODI_witness`, `ODE.not_logBlowup_unguarded_large_delta`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace ODE

/-! ### Smooth dyadic cutoff and shell cutoff -/

section DyadicCutoff

/-- Canonical smooth dyadic cutoff `η(t) = 1 - Real.smoothTransition (2 * t - 1)`. -/
def dyadicCutoff (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t - 1)

theorem dyadicCutoff_def : dyadicCutoff = fun t ↦ 1 - Real.smoothTransition (2 * t - 1) := rfl

@[simp, grind =]
theorem dyadicCutoff_apply (t : ℝ) : dyadicCutoff t = 1 - Real.smoothTransition (2 * t - 1) := rfl

/-- `ODE.dyadicCutoff` is `C^∞` on `ℝ`. -/
theorem contDiff_dyadicCutoff {n : ℕ∞} : ContDiff ℝ n dyadicCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma contDiff_deriv_dyadicCutoff : ContDiff ℝ (⊤ : ℕ∞) (deriv dyadicCutoff) := by
  simpa only [Function.iterate_one] using (contDiff_dyadicCutoff (n := (⊤ : ℕ∞))).iterate_deriv 1

/-- Range bounds `0 ≤ dyadicCutoff t ∧ dyadicCutoff t ≤ 1`. -/
theorem dyadicCutoff_mem_Icc (t : ℝ) : 0 ≤ dyadicCutoff t ∧ dyadicCutoff t ≤ 1 := by
  rw [dyadicCutoff_apply]
  exact ⟨by linarith [Real.smoothTransition.le_one (2 * t - 1)],
    by linarith [Real.smoothTransition.nonneg (2 * t - 1)]⟩

/-- Nonnegativity of `ODE.dyadicCutoff`. -/
theorem dyadicCutoff_nonneg (t : ℝ) : 0 ≤ dyadicCutoff t := (dyadicCutoff_mem_Icc t).1

/-- Upper bound `dyadicCutoff t ≤ 1`. -/
theorem dyadicCutoff_le_one (t : ℝ) : dyadicCutoff t ≤ 1 := (dyadicCutoff_mem_Icc t).2

/-- Plateau identity `dyadicCutoff t = 1` for `t ≤ 1 / 2`. -/
theorem dyadicCutoff_eq_one_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : dyadicCutoff t = 1 := by
  rw [dyadicCutoff_apply, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- Vanishing identity `dyadicCutoff t = 0` for `1 ≤ t`. -/
theorem dyadicCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : dyadicCutoff t = 0 := by
  rw [dyadicCutoff_apply, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Strict positivity `0 < dyadicCutoff t` for `t < 1`. -/
theorem dyadicCutoff_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < dyadicCutoff t := by
  rw [dyadicCutoff_apply]
  linarith [Real.smoothTransition.lt_one_of_lt_one (x := 2 * t - 1) (by linarith)]

/-- `ODE.dyadicCutoff` is antitone on `ℝ`. -/
theorem antitone_dyadicCutoff : Antitone dyadicCutoff := fun x y hxy ↦ by
  rw [dyadicCutoff_apply, dyadicCutoff_apply]
  linarith [Real.smoothTransition.monotone (show 2 * x - 1 ≤ 2 * y - 1 by linarith)]

private lemma deriv_eq_zero_of_const_nhds {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous (deriv f))
    (hleft : ∀ x < a, ∃ c, f =ᶠ[𝓝 x] fun _ ↦ c) (hright : ∀ x > b, ∃ c, f =ᶠ[𝓝 x] fun _ ↦ c)
    {t : ℝ} (ht : t ∉ Ioo a b) : deriv f t = 0 := by
  rcases le_or_gt t a with hle | hgt
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨c, hc⟩ := hleft t hlt; rw [hc.deriv_eq, deriv_const]
    · exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) <|
        tendsto_const_nhds.congr' <| eventually_of_mem (self_mem_nhdsWithin (s := Iio t))
          fun s hs ↦ by obtain ⟨c, hc⟩ := hleft s hs; rw [hc.deriv_eq, deriv_const]
  · rcases lt_or_eq_of_le (by by_contra hlt; exact ht ⟨hgt, lt_of_not_ge hlt⟩ : b ≤ t) with
      hlt | rfl
    · obtain ⟨c, hc⟩ := hright t hlt; rw [hc.deriv_eq, deriv_const]
    · exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) <|
        tendsto_const_nhds.congr' <| eventually_of_mem (self_mem_nhdsWithin (s := Ioi b))
          fun s hs ↦ by obtain ⟨c, hc⟩ := hright s hs; rw [hc.deriv_eq, deriv_const]

/-- First derivative of `ODE.dyadicCutoff` vanishes outside `(1 / 2, 1)`. -/
theorem deriv_dyadicCutoff_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (1 / 2 : ℝ) 1) :
    deriv dyadicCutoff t = 0 :=
  deriv_eq_zero_of_const_nhds ((contDiff_dyadicCutoff (n := (2 : ℕ∞))).continuous_deriv (by simp))
    (fun _ hx ↦ ⟨1, eventually_of_mem (Iio_mem_nhds hx) fun _ hs ↦
      dyadicCutoff_eq_one_of_le_half hs.le⟩)
    (fun _ hx ↦ ⟨0, eventually_of_mem (Ioi_mem_nhds hx) fun _ hs ↦
      dyadicCutoff_eq_zero_of_one_le hs.le⟩) ht

/-- Second derivative of `ODE.dyadicCutoff` vanishes outside `(1 / 2, 1)`. -/
theorem deriv_deriv_dyadicCutoff_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (1 / 2 : ℝ) 1) :
    deriv (deriv dyadicCutoff) t = 0 :=
  deriv_eq_zero_of_const_nhds (contDiff_deriv_dyadicCutoff.continuous_deriv (by simp))
    (fun _ hx ↦ ⟨0, eventually_of_mem (Iio_mem_nhds hx) fun _ hs ↦
      deriv_dyadicCutoff_eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr hs.le h.1⟩)
    (fun _ hx ↦ ⟨0, eventually_of_mem (Ioi_mem_nhds hx) fun _ hs ↦
      deriv_dyadicCutoff_eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr hs.le h.2⟩) ht

/-- Support of `deriv dyadicCutoff` is contained in `(1 / 2, 1)`. -/
theorem support_deriv_dyadicCutoff_subset :
    Function.support (deriv dyadicCutoff) ⊆ Ioo (1 / 2 : ℝ) 1 := fun _ ht ↦
  by_contra fun hnot ↦ ht (deriv_dyadicCutoff_eq_zero_of_notMem_Ioo hnot)

/-- First derivative of `ODE.dyadicCutoff` has compact support in `[1 / 2, 1]`. -/
theorem hasCompactSupport_deriv_dyadicCutoff : HasCompactSupport (deriv dyadicCutoff) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_deriv_dyadicCutoff_subset.trans Ioo_subset_Icc_self)

/-- Second derivative of `ODE.dyadicCutoff` has compact support in `[1 / 2, 1]`. -/
theorem hasCompactSupport_deriv_deriv_dyadicCutoff :
    HasCompactSupport (deriv (deriv dyadicCutoff)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ ht ↦
    Ioo_subset_Icc_self <| by_contra fun hnot ↦
      ht (deriv_deriv_dyadicCutoff_eq_zero_of_notMem_Ioo hnot)

/-- Uniform positive upper bounds on `|deriv dyadicCutoff|` and `|deriv (deriv dyadicCutoff)|`. -/
theorem exists_deriv_dyadicCutoff_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t : ℝ, |deriv dyadicCutoff t| ≤ C₁ ∧ |deriv (deriv dyadicCutoff) t| ≤ C₂ := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 2 : ℝ) 1)
    ((contDiff_dyadicCutoff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 2 : ℝ) 1)
    (contDiff_deriv_dyadicCutoff.continuous_deriv (by simp)).continuousOn
  refine ⟨max B₁ 1, max B₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    lt_of_lt_of_le zero_lt_one (le_max_right ..), fun t ↦ ?_⟩
  by_cases ht : t ∈ Ioo (1 / 2 : ℝ) 1
  · refine ⟨?_, ?_⟩
    · simpa [Real.norm_eq_abs] using (hB₁ t (Ioo_subset_Icc_self ht)).trans (le_max_left ..)
    · simpa [Real.norm_eq_abs] using (hB₂ t (Ioo_subset_Icc_self ht)).trans (le_max_left ..)
  · rw [deriv_dyadicCutoff_eq_zero_of_notMem_Ioo ht,
      deriv_deriv_dyadicCutoff_eq_zero_of_notMem_Ioo ht, abs_zero]
    exact ⟨le_trans zero_le_one (le_max_right ..), le_trans zero_le_one (le_max_right ..)⟩

/-- Dyadic shell truncation `η^*(t)` vanishing for `t < 1 / 2` and equal to `η(t)` for `t ≥ 1/2`. -/
def dyadicShellCutoff (t : ℝ) : ℝ := if t < 1 / 2 then 0 else dyadicCutoff t

theorem dyadicShellCutoff_def :
    dyadicShellCutoff = fun t ↦ if t < 1 / 2 then 0 else dyadicCutoff t := rfl

@[simp, grind =]
theorem dyadicShellCutoff_apply (t : ℝ) :
    dyadicShellCutoff t = if t < 1 / 2 then 0 else dyadicCutoff t := rfl

/-- `dyadicShellCutoff t = 0` for `t < 1 / 2`. -/
theorem dyadicShellCutoff_of_lt_half {t : ℝ} (ht : t < 1 / 2) : dyadicShellCutoff t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `dyadicShellCutoff t = dyadicCutoff t` for `1 / 2 ≤ t`. -/
theorem dyadicShellCutoff_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    dyadicShellCutoff t = dyadicCutoff t := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- `dyadicShellCutoff t = 0` for `1 ≤ t`. -/
theorem dyadicShellCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : dyadicShellCutoff t = 0 :=
  (dyadicShellCutoff_of_half_le (by linarith)).trans (dyadicCutoff_eq_zero_of_one_le ht)

/-- Pointwise bounds `0 ≤ η^*(t) ≤ η(t) ≤ 1` for `ODE.dyadicShellCutoff`. -/
theorem dyadicShellCutoff_nonneg (t : ℝ) : 0 ≤ dyadicShellCutoff t := by
  rw [dyadicShellCutoff_apply]; split_ifs <;> [exact le_rfl; exact dyadicCutoff_nonneg t]

/-- Pointwise domination `dyadicShellCutoff t ≤ dyadicCutoff t`. -/
theorem dyadicShellCutoff_le_dyadicCutoff (t : ℝ) : dyadicShellCutoff t ≤ dyadicCutoff t := by
  rw [dyadicShellCutoff_apply]; split_ifs <;> [exact dyadicCutoff_nonneg t; exact le_rfl]

/-- Upper bound `dyadicShellCutoff t ≤ 1`. -/
theorem dyadicShellCutoff_le_one (t : ℝ) : dyadicShellCutoff t ≤ 1 :=
  (dyadicShellCutoff_le_dyadicCutoff t).trans (dyadicCutoff_le_one t)

/-- Support of `ODE.dyadicShellCutoff` is contained in `[1 / 2, 1]`. -/
theorem support_dyadicShellCutoff_subset :
    Function.support dyadicShellCutoff ⊆ Icc (1 / 2 : ℝ) 1 := fun _ ht ↦
  ⟨by_contra fun hlt ↦ ht (dyadicShellCutoff_of_lt_half (lt_of_not_ge hlt)),
    by_contra fun hgt ↦ ht (dyadicShellCutoff_eq_zero_of_one_le (le_of_not_ge hgt))⟩

/-- Measurability of `ODE.dyadicShellCutoff`. -/
theorem measurable_dyadicShellCutoff : Measurable dyadicShellCutoff :=
  Measurable.ite measurableSet_Iio measurable_const
    (contDiff_dyadicCutoff (n := (0 : ℕ∞))).continuous.measurable

/-- Wherever `deriv dyadicCutoff t ≠ 0`, `dyadicShellCutoff t = dyadicCutoff t`. -/
theorem dyadicShellCutoff_eq_of_deriv_ne_zero {t : ℝ} (ht : deriv dyadicCutoff t ≠ 0) :
    dyadicShellCutoff t = dyadicCutoff t :=
  dyadicShellCutoff_of_half_le (support_deriv_dyadicCutoff_subset ht).1.le

/-- Scale-rescaled smooth dyadic cutoff `η_R(t) = η(t / R)`. -/
def rescaledDyadicCutoff (R t : ℝ) : ℝ := dyadicCutoff (t / R)

theorem rescaledDyadicCutoff_def (R : ℝ) :
    rescaledDyadicCutoff R = fun t ↦ dyadicCutoff (t / R) := rfl

@[simp, grind =] theorem rescaledDyadicCutoff_apply (R t : ℝ) :
    rescaledDyadicCutoff R t = dyadicCutoff (t / R) := rfl

/-- Scale-rescaled dyadic shell cutoff `η_R^*(t) = η^*(t / R)`. -/
def rescaledDyadicShellCutoff (R t : ℝ) : ℝ := dyadicShellCutoff (t / R)

theorem rescaledDyadicShellCutoff_def (R : ℝ) :
    rescaledDyadicShellCutoff R = fun t ↦ dyadicShellCutoff (t / R) := rfl

@[simp, grind =] theorem rescaledDyadicShellCutoff_apply (R t : ℝ) :
    rescaledDyadicShellCutoff R t = dyadicShellCutoff (t / R) := rfl

/-- Nonnegativity of `ODE.rescaledDyadicCutoff`. -/
theorem rescaledDyadicCutoff_nonneg (R t : ℝ) : 0 ≤ rescaledDyadicCutoff R t :=
  dyadicCutoff_nonneg _

/-- Upper bound `rescaledDyadicCutoff R t ≤ 1`. -/
theorem rescaledDyadicCutoff_le_one (R t : ℝ) : rescaledDyadicCutoff R t ≤ 1 :=
  dyadicCutoff_le_one _

/-- For `R > 0` and `t ≤ R / 2`, `rescaledDyadicCutoff R t = 1`. -/
theorem rescaledDyadicCutoff_eq_one_of_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ R / 2) :
    rescaledDyadicCutoff R t = 1 :=
  dyadicCutoff_eq_one_of_le_half ((div_le_iff₀ hR).mpr (by linarith))

/-- For `R > 0` and `R ≤ t`, `rescaledDyadicCutoff R t = 0`. -/
theorem rescaledDyadicCutoff_eq_zero_of_le {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    rescaledDyadicCutoff R t = 0 := dyadicCutoff_eq_zero_of_one_le ((one_le_div hR).mpr ht)

/-- Monotonicity of `ODE.rescaledDyadicCutoff` in `0 < σ ≤ R` for `0 ≤ t`. -/
theorem rescaledDyadicCutoff_mono_scale {σ R t : ℝ} (hσ : 0 < σ) (hσR : σ ≤ R) (ht : 0 ≤ t) :
    rescaledDyadicCutoff σ t ≤ rescaledDyadicCutoff R t :=
  antitone_dyadicCutoff (div_le_div_of_nonneg_left ht hσ hσR)

/-- `ODE.rescaledDyadicCutoff R` is `C^∞` for every `R : ℝ`. -/
theorem contDiff_rescaledDyadicCutoff (R : ℝ) {n : ℕ∞} : ContDiff ℝ n (rescaledDyadicCutoff R) :=
  contDiff_dyadicCutoff.comp (contDiff_id.div_const R)

/-- First derivative `HasDerivAt` law for `ODE.rescaledDyadicCutoff`. -/
theorem hasDerivAt_rescaledDyadicCutoff (R t : ℝ) :
    HasDerivAt (rescaledDyadicCutoff R) (R⁻¹ * deriv dyadicCutoff (t / R)) t := by
  have hd := ((contDiff_dyadicCutoff (n := (⊤ : ℕ∞))).differentiable (by simp) (t / R)).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / R) R⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const R
  change HasDerivAt (dyadicCutoff ∘ fun s ↦ s / R) _ t; convert hd.comp t hdiv using 1; ring

/-- First derivative formula for `ODE.rescaledDyadicCutoff`. -/
theorem deriv_rescaledDyadicCutoff (R t : ℝ) :
    deriv (rescaledDyadicCutoff R) t = R⁻¹ * deriv dyadicCutoff (t / R) :=
  (hasDerivAt_rescaledDyadicCutoff R t).deriv

/-- Second derivative `HasDerivAt` law for `ODE.rescaledDyadicCutoff`. -/
theorem hasDerivAt_deriv_rescaledDyadicCutoff (R t : ℝ) :
    HasDerivAt (deriv (rescaledDyadicCutoff R))
      ((R ^ 2)⁻¹ * deriv (deriv dyadicCutoff) (t / R)) t := by
  rw [show deriv (rescaledDyadicCutoff R) = fun s ↦ R⁻¹ * deriv dyadicCutoff (s / R) from
    funext (deriv_rescaledDyadicCutoff R)]
  have hd2 := (contDiff_deriv_dyadicCutoff.differentiable (by simp) (t / R)).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / R) R⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const R
  change HasDerivAt (fun y ↦ R⁻¹ * (deriv dyadicCutoff ∘ fun s ↦ s / R) y) _ t
  convert (hd2.comp t hdiv).const_mul R⁻¹ using 1; ring

/-- Second derivative formula for `ODE.rescaledDyadicCutoff`. -/
theorem deriv_deriv_rescaledDyadicCutoff (R t : ℝ) :
    deriv (deriv (rescaledDyadicCutoff R)) t = (R ^ 2)⁻¹ * deriv (deriv dyadicCutoff) (t / R) :=
  (hasDerivAt_deriv_rescaledDyadicCutoff R t).deriv

/-- Support of `deriv (rescaledDyadicCutoff R)` is contained in `(R / 2, R)` for `R > 0`. -/
theorem support_deriv_rescaledDyadicCutoff_subset {R : ℝ} (hR : 0 < R) :
    Function.support (deriv (rescaledDyadicCutoff R)) ⊆ Ioo (R / 2) R := fun t ht ↦ by
  rw [Function.mem_support, deriv_rescaledDyadicCutoff] at ht
  have hmem := support_deriv_dyadicCutoff_subset (right_ne_zero_of_mul ht)
  exact ⟨by linarith [(lt_div_iff₀ hR).mp hmem.1], (div_lt_one hR).mp hmem.2⟩

/-- Pointwise bounds `0 ≤ η_R^*(t) ≤ η_R(t) ≤ 1` for `ODE.rescaledDyadicShellCutoff`. -/
theorem rescaledDyadicShellCutoff_nonneg (R t : ℝ) : 0 ≤ rescaledDyadicShellCutoff R t :=
  dyadicShellCutoff_nonneg _

/-- Pointwise domination `rescaledDyadicShellCutoff R t ≤ rescaledDyadicCutoff R t`. -/
theorem rescaledDyadicShellCutoff_le_rescaledDyadicCutoff (R t : ℝ) :
    rescaledDyadicShellCutoff R t ≤ rescaledDyadicCutoff R t := dyadicShellCutoff_le_dyadicCutoff _

/-- Upper bound `rescaledDyadicShellCutoff R t ≤ 1`. -/
theorem rescaledDyadicShellCutoff_le_one (R t : ℝ) : rescaledDyadicShellCutoff R t ≤ 1 :=
  dyadicShellCutoff_le_one _

/-- For `R > 0` and `t < R / 2`, `rescaledDyadicShellCutoff R t = 0`. -/
theorem rescaledDyadicShellCutoff_eq_zero_of_lt {R t : ℝ} (hR : 0 < R) (ht : t < R / 2) :
    rescaledDyadicShellCutoff R t = 0 :=
  dyadicShellCutoff_of_lt_half ((div_lt_iff₀ hR).mpr (by linarith))

/-- For `R > 0` and `R / 2 ≤ t`, `rescaledDyadicShellCutoff R t = rescaledDyadicCutoff R t`. -/
theorem rescaledDyadicShellCutoff_eq_of_le {R t : ℝ} (hR : 0 < R) (ht : R / 2 ≤ t) :
    rescaledDyadicShellCutoff R t = rescaledDyadicCutoff R t :=
  dyadicShellCutoff_of_half_le ((le_div_iff₀ hR).mpr (by linarith))

/-- For `R > 0` and `R ≤ t`, `rescaledDyadicShellCutoff R t = 0`. -/
theorem rescaledDyadicShellCutoff_eq_zero_of_le {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    rescaledDyadicShellCutoff R t = 0 :=
  dyadicShellCutoff_eq_zero_of_one_le ((one_le_div hR).mpr ht)

/-- Measurability of `ODE.rescaledDyadicShellCutoff R`. -/
theorem measurable_rescaledDyadicShellCutoff (R : ℝ) : Measurable (rescaledDyadicShellCutoff R) :=
  measurable_dyadicShellCutoff.comp (measurable_id.div_const R)

/-- Support of `ODE.rescaledDyadicShellCutoff R` is contained in `[R / 2, R]` for `R > 0`. -/
theorem support_rescaledDyadicShellCutoff_subset {R : ℝ} (hR : 0 < R) :
    Function.support (rescaledDyadicShellCutoff R) ⊆ Icc (R / 2) R := fun _ ht ↦
  ⟨by_contra fun hlt ↦ ht (rescaledDyadicShellCutoff_eq_zero_of_lt hR (lt_of_not_ge hlt)),
    by_contra fun hgt ↦ ht (rescaledDyadicShellCutoff_eq_zero_of_le hR (le_of_not_ge hgt))⟩

/-- Wherever `deriv (rescaledDyadicCutoff R) t ≠ 0`, `η_R^*(t) = η_R(t)`. -/
theorem rescaledDyadicShellCutoff_eq_of_deriv_ne_zero {R t : ℝ}
    (ht : deriv (rescaledDyadicCutoff R) t ≠ 0) :
    rescaledDyadicShellCutoff R t = rescaledDyadicCutoff R t := by
  rw [deriv_rescaledDyadicCutoff] at ht
  exact dyadicShellCutoff_eq_of_deriv_ne_zero (right_ne_zero_of_mul ht)

end DyadicCutoff

/-! ### Logarithmic scale averages (1D and general measure space) -/

section LogScaleAverage

/-- Dyadic shell moment `∫ t in (0, σ), g(t) * η_σ^*(t)^k dt`. -/
def dyadicShellMoment (k : ℝ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Ioo 0 σ, g t * rescaledDyadicShellCutoff σ t ^ k

theorem dyadicShellMoment_def (k : ℝ) (g : ℝ → ℝ) :
    dyadicShellMoment k g = fun σ ↦ ∫ t in Ioo 0 σ, g t * rescaledDyadicShellCutoff σ t ^ k := rfl

@[simp, grind =] theorem dyadicShellMoment_apply (k : ℝ) (g : ℝ → ℝ) (σ : ℝ) :
    dyadicShellMoment k g σ = ∫ t in Ioo 0 σ, g t * rescaledDyadicShellCutoff σ t ^ k := rfl

/-- Nonnegativity of `ODE.dyadicShellMoment` for nonnegative `g` on `(0, σ)`. -/
theorem dyadicShellMoment_nonneg {k σ : ℝ} {g : ℝ → ℝ} (hg : ∀ t ∈ Ioo 0 σ, 0 ≤ g t) :
    0 ≤ dyadicShellMoment k g σ :=
  setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (hg t ht) (Real.rpow_nonneg (rescaledDyadicShellCutoff_nonneg σ t) k)

/-- Extending `(0, σ)` to `(0, T)` leaves `ODE.dyadicShellMoment` unchanged for `0 < k`, `σ ≤ T`. -/
theorem dyadicShellMoment_eq_setIntegral_Ioo {k T σ : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hσ : 0 < σ) (hσT : σ ≤ T) :
    dyadicShellMoment k g σ = ∫ t in Ioo 0 T, g t * rescaledDyadicShellCutoff σ t ^ k := by
  rw [dyadicShellMoment_apply]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hσT) fun t ht ↦ ?_).symm
  rw [rescaledDyadicShellCutoff_eq_zero_of_le hσ (not_lt.mp fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩),
    Real.zero_rpow hk.ne', mul_zero]

/-- Continuity of `ODE.dyadicShellMoment k g` on `(0, T)` via dominated convergence. -/
theorem continuousOn_dyadicShellMoment {k T : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg : ∀ R ∈ Ioo 0 T, IntegrableOn g (Ioo 0 R) volume) :
    ContinuousOn (dyadicShellMoment k g) (Ioo 0 T) := fun σ₀ hσ₀ ↦ by
  set R₁ := (σ₀ + T) / 2
  have hgR₁ : IntegrableOn g (Ioo 0 R₁) volume :=
    hg R₁ ⟨by dsimp [R₁]; linarith [hσ₀.1, hσ₀.2], by dsimp [R₁]; linarith [hσ₀.2]⟩
  have hcont_at : ContinuousAt (fun σ ↦ ∫ t in Ioo 0 R₁, g t * rescaledDyadicShellCutoff σ t ^ k)
      σ₀ := by
    refine continuousAt_of_dominated (bound := fun t ↦ ‖g t‖)
      (Eventually.of_forall fun σ ↦ hgR₁.aestronglyMeasurable.mul
        ((measurable_rescaledDyadicShellCutoff σ).pow_const k).aestronglyMeasurable)
      (Eventually.of_forall fun σ ↦ Eventually.of_forall fun t ↦ by
        rw [norm_mul, Real.norm_of_nonneg
          (Real.rpow_nonneg (rescaledDyadicShellCutoff_nonneg σ t) k)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.rpow_le_one (rescaledDyadicShellCutoff_nonneg σ t)
            (rescaledDyadicShellCutoff_le_one σ t) hk.le)) hgR₁.norm ?_
    filter_upwards [show ∀ᵐ t ∂(volume.restrict (Ioo 0 R₁)), t ≠ σ₀ / 2 by
      rw [ae_iff]; exact measure_mono_null
        (fun t ht ↦ by simpa using ht : {t : ℝ | ¬ t ≠ σ₀ / 2} ⊆ {σ₀ / 2})
        ((Measure.restrict_apply_le _ _ |>.trans_eq (by simp)).antisymm bot_le)] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [ContinuousAt, rescaledDyadicShellCutoff_eq_zero_of_lt hσ₀.1 hlt,
        Real.zero_rpow hk.ne', mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds (max_lt hσ₀.1 (show 2 * t < σ₀ by linarith))] with σ hσ
      rw [rescaledDyadicShellCutoff_eq_zero_of_lt (lt_of_le_of_lt (le_max_left ..) hσ)
        (by linarith [lt_of_le_of_lt (le_max_right ..) hσ]), Real.zero_rpow hk.ne', mul_zero]
    · rw [ContinuousAt, rescaledDyadicShellCutoff_eq_of_le hσ₀.1 hgt.le, rescaledDyadicCutoff_apply]
      have hcr : ContinuousAt (fun σ ↦ g t * dyadicCutoff (t / σ) ^ k) σ₀ :=
        continuousAt_const.mul ((Real.continuous_rpow_const hk.le).continuousAt.comp
          ((contDiff_dyadicCutoff (n := (0 : ℕ∞))).continuous.continuousAt.comp
            (continuousAt_const.div continuousAt_id hσ₀.1.ne')))
      refine hcr.tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhds hσ₀.1 (show σ₀ < 2 * t by linarith)] with σ hσ
      rw [rescaledDyadicShellCutoff_eq_of_le hσ.1 (by linarith [hσ.2]), rescaledDyadicCutoff_apply]
  exact (hcont_at.congr <| by
    filter_upwards [Ioo_mem_nhds hσ₀.1 (show σ₀ < R₁ by dsimp [R₁]; linarith [hσ₀.2])] with σ hσ
    exact (dyadicShellMoment_eq_setIntegral_Ioo hk hσ.1 hσ.2.le).symm).continuousWithinAt

/-- One-dimensional Ikeda–Sobajima logarithmic scale average. -/
def logScaleAverage1D (k : ℝ) (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ σ in Ioo 0 R, dyadicShellMoment k g σ / σ

theorem logScaleAverage1D_def (k : ℝ) (g : ℝ → ℝ) :
    logScaleAverage1D k g = fun R ↦ ∫ σ in Ioo 0 R, dyadicShellMoment k g σ / σ := rfl

@[simp, grind =] theorem logScaleAverage1D_apply (k : ℝ) (g : ℝ → ℝ) (R : ℝ) :
    logScaleAverage1D k g R = ∫ σ in Ioo 0 R, dyadicShellMoment k g σ / σ := rfl

/-- `logScaleAverage1D k g R = 0` for `R ≤ 0`. -/
theorem logScaleAverage1D_of_nonpos {k R : ℝ} (g : ℝ → ℝ) (hR : R ≤ 0) :
    logScaleAverage1D k g R = 0 := by
  rw [logScaleAverage1D_apply, Ioo_eq_empty (not_lt.mpr hR), setIntegral_empty]

theorem logScaleAverage1D_zero (k : ℝ) (g : ℝ → ℝ) : logScaleAverage1D k g 0 = 0 :=
  logScaleAverage1D_of_nonpos g le_rfl

/-- Nonnegativity of `ODE.logScaleAverage1D` for nonnegative `g` on `(0, R)`. -/
theorem logScaleAverage1D_nonneg {k R : ℝ} {g : ℝ → ℝ} (hg : ∀ t ∈ Ioo 0 R, 0 ≤ g t) :
    0 ≤ logScaleAverage1D k g R :=
  setIntegral_nonneg measurableSet_Ioo fun _ hσ ↦
    div_nonneg (dyadicShellMoment_nonneg fun t ht ↦ hg t ⟨ht.1, ht.2.trans hσ.2⟩) hσ.1.le

private lemma setIntegral_rescaledDyadicShellCutoff_rpow_div_le {k R t : ℝ}
    (hk : 0 < k) (ht : t ∈ Ioo 0 R) :
    IntegrableOn (fun σ ↦ rescaledDyadicShellCutoff σ t ^ k / σ) (Ioo 0 R) volume ∧
      ∫ σ in Ioo 0 R, rescaledDyadicShellCutoff σ t ^ k / σ ≤
        Real.log 2 * rescaledDyadicCutoff R t ^ k := by
  have ht0 : 0 < t := ht.1; have h2t : t ≤ 2 * t := by linarith
  have hdom : Integrable
      (indicator (Ioc t (2 * t)) (fun σ : ℝ ↦ rescaledDyadicCutoff R t ^ k * σ⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le h2t).mp <|
        intervalIntegral.intervalIntegrable_inv
          (fun _ hx ↦ by rw [uIcc_of_le h2t] at hx; exact (lt_of_lt_of_le ht0 hx.1).ne')
          continuousOn_id).const_mul _)
  have hpt : ∀ σ ∈ Ioo 0 R, rescaledDyadicShellCutoff σ t ^ k / σ ≤
      indicator (Ioc t (2 * t)) (fun σ : ℝ ↦ rescaledDyadicCutoff R t ^ k * σ⁻¹) σ := fun σ hσ ↦ by
    by_cases hmem : σ ∈ Ioc t (2 * t)
    · rw [indicator_of_mem hmem, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (rescaledDyadicShellCutoff_nonneg σ t)
        ((rescaledDyadicShellCutoff_le_rescaledDyadicCutoff σ t).trans
          (rescaledDyadicCutoff_mono_scale hσ.1 hσ.2.le ht0.le)) hk.le) (inv_nonneg.mpr hσ.1.le)
    · rw [indicator_of_notMem hmem]
      rcases le_or_gt σ t with hle | hgt
      · rw [rescaledDyadicShellCutoff_eq_zero_of_le hσ.1 hle, Real.zero_rpow hk.ne', zero_div]
      · rw [rescaledDyadicShellCutoff_eq_zero_of_lt hσ.1
          (by linarith [lt_of_not_ge fun hle2 ↦ hmem ⟨hgt, hle2⟩]), Real.zero_rpow hk.ne', zero_div]
  have hint : IntegrableOn (fun σ ↦ rescaledDyadicShellCutoff σ t ^ k / σ) (Ioo 0 R) volume := by
    refine hdom.integrableOn.mono'
      (((measurable_dyadicShellCutoff.comp (measurable_const.div measurable_id)).pow_const k).div
        measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    rw [Real.norm_of_nonneg (div_nonneg
      (Real.rpow_nonneg (rescaledDyadicShellCutoff_nonneg σ t) k) hσ.1.le)]
    exact hpt σ hσ
  refine ⟨hint, (setIntegral_mono_on hint hdom.integrableOn measurableSet_Ioo hpt).trans <|
    (setIntegral_le_integral hdom (Eventually.of_forall fun σ ↦
      indicator_nonneg (fun _ (hu : _ ∈ Ioc t (2 * t)) ↦ mul_nonneg
        (Real.rpow_nonneg (rescaledDyadicCutoff_nonneg R t) k)
        (inv_nonneg.mpr (ht0.trans hu.1).le)) σ)).trans_eq ?_⟩
  rw [integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le h2t, integral_inv_of_pos ht0 (by positivity),
    mul_div_cancel_right₀ 2 ht0.ne', mul_comm]

private lemma integrableOn_prod_dyadicShellCutoff {k R : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hg : IntegrableOn g (Ioo 0 R) volume) :
    Integrable (fun p : ℝ × ℝ ↦ g p.2 * rescaledDyadicShellCutoff p.1 p.2 ^ k / p.1)
      ((volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo 0 R))) := by
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g p.2 * rescaledDyadicShellCutoff p.1 p.2 ^ k / p.1)
      ((volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo 0 R))) :=
    (hg.aestronglyMeasurable.comp_snd.mul
      (((measurable_dyadicShellCutoff.comp
        (measurable_snd.div measurable_fst)).pow_const k).div measurable_fst).aestronglyMeasurable
      ).congr (Eventually.of_forall fun p ↦ (mul_div_assoc (g p.2) _ p.1).symm)
  refine ⟨hmeas_prod, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas_prod.eNorm]
  calc ∫⁻ t in Ioo 0 R, ∫⁻ σ in Ioo 0 R, ‖g t * rescaledDyadicShellCutoff σ t ^ k / σ‖ₑ
      ≤ ∫⁻ t in Ioo 0 R, ENNReal.ofReal (Real.log 2) * ‖g t‖ₑ :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
          obtain ⟨hint, hle⟩ := setIntegral_rescaledDyadicShellCutoff_rpow_div_le hk ht
          have hnn : ∀ σ ∈ Ioo 0 R, 0 ≤ rescaledDyadicShellCutoff σ t ^ k / σ := fun σ hσ ↦
            div_nonneg (Real.rpow_nonneg (rescaledDyadicShellCutoff_nonneg σ t) k) hσ.1.le
          rw [setLIntegral_congr_fun measurableSet_Ioo (fun σ hσ ↦ by
              rw [mul_div_assoc, eNorm_mul, Real.eNorm_eq_ofReal (hnn σ hσ)]),
            lintegral_const_mul'' _ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
            ← ofReal_integral_eq_lintegral_ofReal hint
              (ae_restrict_of_forall_mem measurableSet_Ioo hnn), mul_comm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hle.trans <|
            mul_le_of_le_one_right (Real.log_nonneg one_le_two)
              (Real.rpow_le_one (rescaledDyadicCutoff_nonneg R t)
                (rescaledDyadicCutoff_le_one R t) hk.le))) bot_le
    _ = ENNReal.ofReal (Real.log 2) * ∫⁻ t in Ioo 0 R, ‖g t‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.hasFiniteIntegral

/-- Integrability of `σ ↦ dyadicShellMoment k g σ / σ` on `(0, R)` for `k > 0`, `g ∈ L¹(0, R)`. -/
theorem integrableOn_dyadicShellMoment_div {k R : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hg : IntegrableOn g (Ioo 0 R) volume) :
    IntegrableOn (fun σ ↦ dyadicShellMoment k g σ / σ) (Ioo 0 R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty (not_lt.mpr hR)]; exact integrableOn_empty
  · refine (integrableOn_prod_dyadicShellCutoff hk hg).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ ?_)
    dsimp only; rw [dyadicShellMoment_eq_setIntegral_Ioo hk hσ.1 hσ.2.le, ← integral_div]

/-- Sharp `log 2` upper bound for `ODE.logScaleAverage1D`. -/
theorem logScaleAverage1D_le_log_two_mul {k R : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg_int : IntegrableOn g (Ioo 0 R) volume) (hg_nn : ∀ t ∈ Ioo 0 R, 0 ≤ g t) :
    logScaleAverage1D k g R ≤
      Real.log 2 * ∫ t in Ioo 0 R, g t * rescaledDyadicCutoff R t ^ k := by
  rcases le_or_gt R 0 with hR | hR
  · rw [logScaleAverage1D_of_nonpos g hR, Ioo_eq_empty (not_lt.mpr hR), setIntegral_empty, mul_zero]
  · have hprod := integrableOn_prod_dyadicShellCutoff hk hg_int
    have hcut_int : IntegrableOn (fun t ↦ g t * rescaledDyadicCutoff R t ^ k) (Ioo 0 R) volume :=
      hg_int.norm.mono' (hg_int.aestronglyMeasurable.mul
        ((contDiff_rescaledDyadicCutoff R (n := (0 : ℕ∞))).continuous.measurable.pow_const
          k).aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
            rw [norm_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg (rescaledDyadicCutoff_nonneg R t) k)]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Real.rpow_le_one (rescaledDyadicCutoff_nonneg R t)
                (rescaledDyadicCutoff_le_one R t) hk.le))
    rw [show logScaleAverage1D k g R =
          ∫ p : ℝ × ℝ, g p.2 * rescaledDyadicShellCutoff p.1 p.2 ^ k / p.1
            ∂((volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo 0 R))) by
        rw [logScaleAverage1D_apply, integral_prod _ hprod]
        exact setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ by
          rw [dyadicShellMoment_eq_setIntegral_Ioo hk hσ.1 hσ.2.le, ← integral_div],
      integral_prod_symm _ hprod, ← integral_const_mul]
    refine setIntegral_mono_on hprod.integral_prod_right (hcut_int.const_mul _)
      measurableSet_Ioo fun t ht ↦ ?_
    dsimp only
    rw [show (∫ σ in Ioo 0 R, g t * rescaledDyadicShellCutoff σ t ^ k / σ) =
        g t * ∫ σ in Ioo 0 R, rescaledDyadicShellCutoff σ t ^ k / σ by
      simp_rw [mul_div_assoc]; exact integral_const_mul _ _]
    exact (mul_le_mul_of_nonneg_left (setIntegral_rescaledDyadicShellCutoff_rpow_div_le hk ht).2
      (hg_nn t ht)).trans_eq (by ring)

/-- Ikeda–Sobajima upper bound `logScaleAverage1D k g R ≤ ∫ t in (0, R), g(t) * η_R(t)^k dt`. -/
theorem logScaleAverage1D_le {k R : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg_int : IntegrableOn g (Ioo 0 R) volume) (hg_nn : ∀ t ∈ Ioo 0 R, 0 ≤ g t) :
    logScaleAverage1D k g R ≤ ∫ t in Ioo 0 R, g t * rescaledDyadicCutoff R t ^ k :=
  (logScaleAverage1D_le_log_two_mul hk hg_int hg_nn).trans
    (mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (hg_nn t ht) (Real.rpow_nonneg (rescaledDyadicCutoff_nonneg R t) k))
      (by linarith [Real.log_two_lt_d9]))

/-- Exact derivative `HasDerivAt (logScaleAverage1D k g) (dyadicShellMoment k g R / R) R`. -/
theorem hasDerivAt_logScaleAverage1D {k T R : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg : ∀ R' ∈ Ioo 0 T, IntegrableOn g (Ioo 0 R') volume) (hR : R ∈ Ioo 0 T) :
    HasDerivAt (logScaleAverage1D k g) (dyadicShellMoment k g R / R) R := by
  have hcont_div : ContinuousOn (fun σ ↦ dyadicShellMoment k g σ / σ) (Ioo 0 T) :=
    (continuousOn_dyadicShellMoment hk hg).div continuousOn_id fun σ hσ ↦ hσ.1.ne'
  refine (intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.1.le).mpr
        (integrableOn_dyadicShellMoment_div hk (hg R hR)))
      (hcont_div.stronglyMeasurableAtFilter isOpen_Ioo R hR)
      (hcont_div.continuousAt (Ioo_mem_nhds hR.1 hR.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hR.1 hR.2] with r hr
  rw [logScaleAverage1D_apply, intervalIntegral.integral_of_le hr.1.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Pointwise derivative identity for `ODE.logScaleAverage1D` on `(0, T)`. -/
theorem deriv_logScaleAverage1D {k T R : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg : ∀ R' ∈ Ioo 0 T, IntegrableOn g (Ioo 0 R') volume) (hR : R ∈ Ioo 0 T) :
    deriv (logScaleAverage1D k g) R = dyadicShellMoment k g R / R :=
  (hasDerivAt_logScaleAverage1D hk hg hR).deriv

/-- `C^1` regularity of `ODE.logScaleAverage1D` on `(0, T)`. -/
theorem contDiffOn_logScaleAverage1D {k T : ℝ} {g : ℝ → ℝ} (hk : 0 < k)
    (hg : ∀ R' ∈ Ioo 0 T, IntegrableOn g (Ioo 0 R') volume) :
    ContDiffOn ℝ 1 (logScaleAverage1D k g) (Ioo 0 T) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun R hR ↦
      (hasDerivAt_logScaleAverage1D hk hg hR).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr <| ((continuousOn_dyadicShellMoment hk hg).div
      continuousOn_id fun σ hσ ↦ hσ.1.ne').congr fun R hR ↦ deriv_logScaleAverage1D hk hg hR⟩

/-- Spacetime logarithmic scale average over an arbitrary measure space `(X, μ)`. -/
def spacetimeLogScaleAverage {X : Type*} [MeasurableSpace X] (k : ℝ) (μ : Measure X)
    (T : ℝ) (W : ℝ → X → ℝ) (R : ℝ) : ℝ :=
  ∫ σ in Ioo 0 R, (∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicShellCutoff σ t ^ k ∂μ) / σ

theorem spacetimeLogScaleAverage_def {X : Type*} [MeasurableSpace X] (k : ℝ) (μ : Measure X)
    (T : ℝ) (W : ℝ → X → ℝ) : spacetimeLogScaleAverage k μ T W = fun R ↦
      ∫ σ in Ioo 0 R, (∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicShellCutoff σ t ^ k ∂μ) / σ :=
  rfl

@[simp, grind =]
theorem spacetimeLogScaleAverage_apply {X : Type*} [MeasurableSpace X] (k : ℝ) (μ : Measure X)
    (T : ℝ) (W : ℝ → X → ℝ) (R : ℝ) : spacetimeLogScaleAverage k μ T W R =
      ∫ σ in Ioo 0 R, (∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicShellCutoff σ t ^ k ∂μ) / σ :=
  rfl

/-- Reduction of `ODE.spacetimeLogScaleAverage` to `ODE.logScaleAverage1D` for `k > 0`, `R ≤ T`. -/
theorem spacetimeLogScaleAverage_eq_logScaleAverage1D {X : Type*} [MeasurableSpace X]
    {k T R : ℝ} (μ : Measure X) (W : ℝ → X → ℝ) (hk : 0 < k) (hRT : R ≤ T) :
    spacetimeLogScaleAverage k μ T W R = logScaleAverage1D k (fun t ↦ ∫ x, W t x ∂μ) R := by
  rw [spacetimeLogScaleAverage_apply, logScaleAverage1D_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
  congr 1; rw [dyadicShellMoment_eq_setIntegral_Ioo hk hσ.1 (hσ.2.le.trans hRT)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ integral_mul_const _ _

private lemma integrableOn_slice_of_uncurry {X : Type*} [MeasurableSpace X] {R : ℝ}
    {μ : Measure X} [SFinite μ] {W : ℝ → X → ℝ}
    (hW : IntegrableOn (Function.uncurry W) (Ioo 0 R ×ˢ univ) (volume.prod μ)) :
    IntegrableOn (fun t ↦ ∫ x, W t x ∂μ) (Ioo 0 R) volume := by
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hW
  exact hW.integral_prod_left

/-- First derivative `HasDerivAt` formula for `ODE.spacetimeLogScaleAverage` on `(0, T)`. -/
theorem hasDerivAt_spacetimeLogScaleAverage {X : Type*} [MeasurableSpace X] {k T R : ℝ}
    {μ : Measure X} [SFinite μ] {W : ℝ → X → ℝ} (hk : 0 < k)
    (hW_int : ∀ R' ∈ Ioo 0 T, IntegrableOn (Function.uncurry W) (Ioo 0 R' ×ˢ univ)
      (volume.prod μ)) (hR : R ∈ Ioo 0 T) :
    HasDerivAt (spacetimeLogScaleAverage k μ T W)
      ((∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicShellCutoff R t ^ k ∂μ) / R) R := by
  have hd1 := hasDerivAt_logScaleAverage1D hk
    (fun R' hR' ↦ integrableOn_slice_of_uncurry (hW_int R' hR')) hR
  rw [show dyadicShellMoment k (fun t ↦ ∫ x, W t x ∂μ) R / R =
      (∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicShellCutoff R t ^ k ∂μ) / R by
    congr 1; rw [dyadicShellMoment_eq_setIntegral_Ioo hk hR.1 hR.2.le]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ (integral_mul_const _ _).symm] at hd1
  refine hd1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hR.1 hR.2] with r hr
  exact spacetimeLogScaleAverage_eq_logScaleAverage1D μ W hk hr.2.le

/-- `C^1` regularity of `ODE.spacetimeLogScaleAverage` on `(0, T)`. -/
theorem contDiffOn_spacetimeLogScaleAverage {X : Type*} [MeasurableSpace X] {k T : ℝ}
    {μ : Measure X} [SFinite μ] {W : ℝ → X → ℝ} (hk : 0 < k)
    (hW_int : ∀ R' ∈ Ioo 0 T, IntegrableOn (Function.uncurry W) (Ioo 0 R' ×ˢ univ)
      (volume.prod μ)) :
    ContDiffOn ℝ 1 (spacetimeLogScaleAverage k μ T W) (Ioo 0 T) :=
  (contDiffOn_logScaleAverage1D hk
    (fun R' hR' ↦ integrableOn_slice_of_uncurry (hW_int R' hR'))).congr fun _ hR ↦
      spacetimeLogScaleAverage_eq_logScaleAverage1D μ W hk hR.2.le

/-- Sharp `log 2` upper bound for `ODE.spacetimeLogScaleAverage` on `[0, T)`. -/
theorem spacetimeLogScaleAverage_le_log_two_mul {X : Type*} [MeasurableSpace X] {k T R : ℝ}
    {μ : Measure X} [SFinite μ] {W : ℝ → X → ℝ} (hk : 0 < k)
    (hW_int : ∀ R' ∈ Ioo 0 T, IntegrableOn (Function.uncurry W) (Ioo 0 R' ×ˢ univ)
      (volume.prod μ))
    (hW_nn : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, 0 ≤ W t x) (hR : R ∈ Ico 0 T) :
    spacetimeLogScaleAverage k μ T W R ≤
      Real.log 2 * ∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicCutoff R t ^ k ∂μ := by
  rw [spacetimeLogScaleAverage_eq_logScaleAverage1D μ W hk hR.2.le]
  rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
  · rw [logScaleAverage1D_zero]
    exact mul_nonneg (Real.log_nonneg one_le_two) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      integral_nonneg_of_ae ((hW_nn t ht).mono fun _ hx ↦
        mul_nonneg hx (Real.rpow_nonneg (rescaledDyadicCutoff_nonneg 0 t) k)))
  · refine (logScaleAverage1D_le_log_two_mul hk
      (integrableOn_slice_of_uncurry (hW_int R ⟨hR_pos, hR.2⟩))
      (fun t ht ↦ integral_nonneg_of_ae (hW_nn t ⟨ht.1, ht.2.trans hR.2⟩))).trans_eq ?_
    congr 1
    rw [(setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_right hR.2.le) fun t ht ↦ by
        rw [rescaledDyadicCutoff_eq_zero_of_le hR_pos (not_lt.mp fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩),
          Real.zero_rpow hk.ne', mul_zero]).symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ (integral_mul_const _ _).symm

/-- Ikeda–Sobajima upper bound for `ODE.spacetimeLogScaleAverage` on `[0, T)`. -/
theorem spacetimeLogScaleAverage_le {X : Type*} [MeasurableSpace X] {k T R : ℝ}
    {μ : Measure X} [SFinite μ] {W : ℝ → X → ℝ} (hk : 0 < k)
    (hW_int : ∀ R' ∈ Ioo 0 T, IntegrableOn (Function.uncurry W) (Ioo 0 R' ×ˢ univ)
      (volume.prod μ))
    (hW_nn : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂μ, 0 ≤ W t x) (hR : R ∈ Ico 0 T) :
    spacetimeLogScaleAverage k μ T W R ≤
      ∫ t in Ioo 0 T, ∫ x, W t x * rescaledDyadicCutoff R t ^ k ∂μ :=
  (spacetimeLogScaleAverage_le_log_two_mul hk hW_int hW_nn hR).trans
    (mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      integral_nonneg_of_ae ((hW_nn t ht).mono fun _ hx ↦
        mul_nonneg hx (Real.rpow_nonneg (rescaledDyadicCutoff_nonneg R t) k)))
      (by linarith [Real.log_two_lt_d9]))

end LogScaleAverage

/-! ### Ikeda–Sobajima–Wakasa logarithmic ODI blow-up lemma -/

section LogBlowupODI

/-- Coupled scalar logarithmic ODI of Ikeda–Sobajima–Wakasa on `[t₀, T)`. -/
def SatisfiesLogBlowupODI (δ M₁ M₂ p₁ p₂ t₀ T : ℝ) (Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Ico t₀ T) ∧ DifferentiableOn ℝ Y (Ioo t₀ T) ∧
    ∀ t ∈ Ioo t₀ T, 0 ≤ Y t ∧ δ ≤ M₁ * t * deriv Y t ∧
      Y t ^ p₁ ≤ M₂ * t * Real.log t ^ (p₂ - 1) * deriv Y t

theorem satisfiesLogBlowupODI_def (δ M₁ M₂ p₁ p₂ t₀ T : ℝ) :
    SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T = fun Y ↦
      ContinuousOn Y (Ico t₀ T) ∧ DifferentiableOn ℝ Y (Ioo t₀ T) ∧
        ∀ t ∈ Ioo t₀ T, 0 ≤ Y t ∧ δ ≤ M₁ * t * deriv Y t ∧
          Y t ^ p₁ ≤ M₂ * t * Real.log t ^ (p₂ - 1) * deriv Y t := rfl

@[simp, grind =] theorem satisfiesLogBlowupODI_iff (δ M₁ M₂ p₁ p₂ t₀ T : ℝ) (Y : ℝ → ℝ) :
    SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y ↔
      ContinuousOn Y (Ico t₀ T) ∧ DifferentiableOn ℝ Y (Ioo t₀ T) ∧
        ∀ t ∈ Ioo t₀ T, 0 ≤ Y t ∧ δ ≤ M₁ * t * deriv Y t ∧
          Y t ^ p₁ ≤ M₂ * t * Real.log t ^ (p₂ - 1) * deriv Y t := Iff.rfl

/-- Monotonicity of `ODE.SatisfiesLogBlowupODI` in `δ₁ ≤ δ₂`. -/
theorem SatisfiesLogBlowupODI.mono_delta {δ₁ δ₂ M₁ M₂ p₁ p₂ t₀ T : ℝ} {Y : ℝ → ℝ}
    (hδ : δ₁ ≤ δ₂) (h : SatisfiesLogBlowupODI δ₂ M₁ M₂ p₁ p₂ t₀ T Y) :
    SatisfiesLogBlowupODI δ₁ M₁ M₂ p₁ p₂ t₀ T Y :=
  ⟨h.1, h.2.1, fun t ht ↦ ⟨(h.2.2 t ht).1, hδ.trans (h.2.2 t ht).2.1, (h.2.2 t ht).2.2⟩⟩

/-- Explicit computable smallness threshold `δ₀` for the logarithmic ODI blow-up lemma. -/
def logBlowupThreshold (t₀ M₁ M₂ p₁ p₂ : ℝ) : ℝ :=
  M₁ * ((4 ^ p₁ * M₂) / (p₁ - 1)) ^ (1 / (p₁ - 1)) * (Real.log t₀) ^ (-(p₁ - p₂ + 1) / (p₁ - 1))

theorem logBlowupThreshold_def (t₀ M₁ M₂ p₁ : ℝ) :
    logBlowupThreshold t₀ M₁ M₂ p₁ = fun p₂ ↦
      M₁ * ((4 ^ p₁ * M₂) / (p₁ - 1)) ^ (1 / (p₁ - 1)) *
        (Real.log t₀) ^ (-(p₁ - p₂ + 1) / (p₁ - 1)) := rfl

@[simp, grind =] theorem logBlowupThreshold_apply (t₀ M₁ M₂ p₁ p₂ : ℝ) :
    logBlowupThreshold t₀ M₁ M₂ p₁ p₂ = M₁ * ((4 ^ p₁ * M₂) / (p₁ - 1)) ^ (1 / (p₁ - 1)) *
      (Real.log t₀) ^ (-(p₁ - p₂ + 1) / (p₁ - 1)) := rfl

/-- Strict positivity of `ODE.logBlowupThreshold` for `t₀ > 1`, `M₁, M₂ > 0`, `p₁ > 1`. -/
theorem logBlowupThreshold_pos {t₀ M₁ M₂ p₁ : ℝ} (ht₀ : 1 < t₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hp₁ : 1 < p₁) (p₂ : ℝ) : 0 < logBlowupThreshold t₀ M₁ M₂ p₁ p₂ := by
  have := Real.log_pos ht₀; have := sub_pos.mpr hp₁; rw [logBlowupThreshold_apply]; positivity

/-- Explicit computable exponential constant `C` for the logarithmic ODI blow-up lemma. -/
def logBlowupExpConst (M₁ M₂ p₁ p₂ : ℝ) : ℝ :=
  4 * (M₁ ^ (p₁ - 1) * (4 ^ p₁ * M₂ / (p₁ - 1))) ^ (1 / (p₁ - p₂ + 1))

theorem logBlowupExpConst_def (M₁ M₂ p₁ : ℝ) :
    logBlowupExpConst M₁ M₂ p₁ = fun p₂ ↦
      4 * (M₁ ^ (p₁ - 1) * (4 ^ p₁ * M₂ / (p₁ - 1))) ^ (1 / (p₁ - p₂ + 1)) := rfl

@[simp, grind =] theorem logBlowupExpConst_apply (M₁ M₂ p₁ p₂ : ℝ) :
    logBlowupExpConst M₁ M₂ p₁ p₂ =
      4 * (M₁ ^ (p₁ - 1) * (4 ^ p₁ * M₂ / (p₁ - 1))) ^ (1 / (p₁ - p₂ + 1)) := rfl

/-- Strict positivity of `ODE.logBlowupExpConst` for `M₁, M₂ > 0`, `p₁ > 1`. -/
theorem logBlowupExpConst_pos {M₁ M₂ p₁ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp₁ : 1 < p₁)
    (p₂ : ℝ) : 0 < logBlowupExpConst M₁ M₂ p₁ p₂ := by
  have := sub_pos.mpr hp₁; rw [logBlowupExpConst_apply]; positivity

private lemma hasDerivAt_neg_rpow_neg_sub_one {p₁ : ℝ} (hp₁ : 1 < p₁)
    {Y : ℝ → ℝ} {t : ℝ} (hY_diff : DifferentiableAt ℝ Y t) (hY_pos : 0 < Y t) :
    HasDerivAt (fun s ↦ -(Y s) ^ (-(p₁ - 1)) / (p₁ - 1)) (Y t ^ (-p₁) * deriv Y t) t := by
  have hp1_sub : p₁ - 1 ≠ 0 := (sub_pos.mpr hp₁).ne'
  have hpow : HasDerivAt (fun s ↦ Y s ^ (-(p₁ - 1))) (-(p₁ - 1) * Y t ^ (-p₁) * deriv Y t) t := by
    convert HasDerivAt.rpow hY_diff.hasDerivAt (hasDerivAt_const t (-(p₁ - 1))) hY_pos using 1
    rw [show -(p₁ - 1) - 1 = -p₁ by ring]; ring
  convert hpow.neg.div_const (p₁ - 1) using 1; field_simp [hp1_sub]

/-- Sharp Ikeda–Sobajima–Wakasa logarithmic ODI blow-up estimate for `0 < δ ≤ δ₀`. -/
theorem SatisfiesLogBlowupODI.lifespan_le_exp {δ M₁ M₂ p₁ p₂ t₀ T : ℝ} {Y : ℝ → ℝ}
    (h : SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y)
    (ht₀ : 1 < t₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp₁ : 1 < p₁) (hp₂ : p₂ < p₁ + 1)
    (hδ : δ ∈ Ioc 0 (logBlowupThreshold t₀ M₁ M₂ p₁ p₂)) :
    T ≤ Real.exp (logBlowupExpConst M₁ M₂ p₁ p₂ * δ ^ (-(p₁ - 1) / (p₁ - p₂ + 1))) := by
  have hδ_pos : 0 < δ := hδ.1; have hp1_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hgap : 0 < p₁ - p₂ + 1 := by linarith
  have hlog_t₀ : 0 < Real.log t₀ := Real.log_pos ht₀
  set K := 4 ^ p₁ * M₂ / (p₁ - 1); have hK_pos : 0 < K := by positivity
  set L := (M₁ ^ (p₁ - 1) * K) ^ (1 / (p₁ - p₂ + 1)) * δ ^ (-(p₁ - 1) / (p₁ - p₂ + 1))
  have hL_pos : 0 < L := by positivity
  rw [show logBlowupExpConst M₁ M₂ p₁ p₂ * δ ^ (-(p₁ - 1) / (p₁ - p₂ + 1)) = 4 * L by
    rw [logBlowupExpConst_apply]; dsimp [L, K]; ring]
  have hL_rpow : L ^ (p₁ - p₂ + 1) = M₁ ^ (p₁ - 1) * K * δ ^ (-(p₁ - 1)) := by
    dsimp [L]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hgap.ne', Real.rpow_one, ← Real.rpow_mul hδ_pos.le]
    congr 2; field_simp [hgap.ne']
  have hlog_le_L : Real.log t₀ ≤ L := by
    have hδ2 : δ ≤ M₁ * K ^ (1 / (p₁ - 1)) * Real.log t₀ ^ (-(p₁ - p₂ + 1) / (p₁ - 1)) := hδ.2
    have hpow_le := Real.rpow_le_rpow hδ_pos.le hδ2 hp1_sub.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK_pos.le,
      one_div_mul_cancel hp1_sub.ne', Real.rpow_one, ← Real.rpow_mul hlog_t₀.le,
      div_mul_cancel₀ _ hp1_sub.ne', Real.rpow_neg hlog_t₀.le] at hpow_le
    refine (Real.rpow_le_rpow_iff hlog_t₀.le hL_pos.le hgap).mp ?_
    rw [hL_rpow, Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _)]
    have hne : Real.log t₀ ^ (p₁ - p₂ + 1) ≠ 0 := (Real.rpow_pos_of_pos hlog_t₀ _).ne'
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq <| by
      rw [← mul_assoc, mul_comm (Real.log t₀ ^ (p₁ - p₂ + 1)), mul_assoc, mul_inv_cancel₀ hne,
        mul_one]
  by_contra! hT_gt
  set t₁ := Real.exp (2 * L); set t₂ := Real.exp (4 * L)
  have ht₀_pos : 0 < t₀ := lt_trans zero_lt_one ht₀; have ht₁_pos : 0 < t₁ := Real.exp_pos _
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rw [← Real.exp_log ht₀_pos]; exact Real.exp_lt_exp.mpr (by linarith)
  have ht₁_lt_t₂ : t₁ < t₂ := Real.exp_lt_exp.mpr (by linarith)
  have ht₁_lt_T : t₁ < T := ht₁_lt_t₂.trans hT_gt
  have hY_t₀_nonneg : 0 ≤ Y t₀ := by
    have ht₀T : t₀ < T := ht₀_lt_t₁.trans ht₁_lt_T
    refine ge_of_tendsto ((h.1 t₀ ⟨le_rfl, ht₀T⟩).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀T),
        self_mem_nhdsWithin (s := Ioi t₀)] with t htT ht0; exact ⟨le_of_lt ht0, htT⟩) ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀T),
      self_mem_nhdsWithin (s := Ioi t₀)] with t htT ht0; exact (h.2.2 t ⟨ht0, htT⟩).1
  have hY_t₁_lb : (δ / M₁) * L ≤ Y t₁ := by
    have hle := monotoneOn_of_deriv_nonneg (f := fun s ↦ Y s - (δ / M₁) * Real.log s)
      (convex_Icc t₀ t₁)
      ((h.1.mono (Icc_subset_Ico_right ht₁_lt_T)).sub (continuousOn_const.mul
        (Real.continuousOn_log.mono fun _ ht ↦ (lt_of_lt_of_le ht₀_pos ht.1).ne')))
      ((h.2.1.mono (by rw [interior_Icc]; exact Ioo_subset_Ioo_right ht₁_lt_T.le)).sub
        ((differentiableOn_const _).mul (Real.differentiableOn_log.mono fun _ ht ↦ by
          rw [interior_Icc] at ht; exact (lt_trans ht₀_pos ht.1).ne'))) (fun t ht ↦ by
        rw [interior_Icc] at ht; have ht_m : t ∈ Ioo t₀ T := ⟨ht.1, ht.2.trans ht₁_lt_T⟩
        have ht_p : 0 < t := lt_trans ht₀_pos ht.1
        have hsub : HasDerivAt (fun s ↦ Y s - (δ / M₁) * Real.log s)
            (deriv Y t - (δ / M₁) * t⁻¹) t :=
          (((h.2.1 t ht_m).differentiableAt (Ioo_mem_nhds ht_m.1 ht_m.2)).hasDerivAt).sub
            ((Real.hasDerivAt_log ht_p.ne').const_mul (δ / M₁))
        rw [hsub.deriv, sub_nonneg, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hM₁ ht_p)]
        linarith [(h.2.2 t ht_m).2.1]) ⟨le_rfl, ht₀_lt_t₁.le⟩ ⟨ht₀_lt_t₁.le, le_rfl⟩ ht₀_lt_t₁.le
    dsimp only at hle; rw [Real.log_exp (2 * L)] at hle
    linarith [mul_le_mul_of_nonneg_left (show L ≤ 2 * L - Real.log t₀ by linarith)
      (show 0 ≤ δ / M₁ by positivity)]
  have hY_t₁_pos : 0 < Y t₁ := lt_of_lt_of_le (by positivity) hY_t₁_lb
  have hY_pos_on : ∀ t ∈ Icc t₁ t₂, 0 < Y t := fun t ht ↦ lt_of_lt_of_le hY_t₁_pos <|
    monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) (h.1.mono (Icc_subset_Ico ht₀_lt_t₁.le hT_gt))
      (h.2.1.mono (by rw [interior_Icc]; exact Ioo_subset_Ioo ht₀_lt_t₁.le hT_gt.le))
      (fun u hu ↦ by
        rw [interior_Icc] at hu; have hm : u ∈ Ioo t₀ T := ⟨ht₀_lt_t₁.trans hu.1, hu.2.trans hT_gt⟩
        have := mul_pos hM₁ (lt_trans ht₀_pos hm.1); nlinarith [(h.2.2 u hm).2.1])
      ⟨le_rfl, ht₁_lt_t₂.le⟩ ht ht.1
  set B := (M₂ * (4 * L) ^ max (p₂ - 1) 0 * (2 * L) ^ min (p₂ - 1) 0)⁻¹
  have hB_pos : 0 < B := by positivity
  have hG_eval := monotoneOn_of_deriv_nonneg
    (f := fun s ↦ -(Y s) ^ (-(p₁ - 1)) / (p₁ - 1) - B * Real.log s) (convex_Icc t₁ t₂)
    (((((h.1.mono (Icc_subset_Ico ht₀_lt_t₁.le hT_gt)).rpow_const fun t ht ↦
        Or.inl (hY_pos_on t ht).ne').neg).div_const _).sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun _ ht ↦ (lt_of_lt_of_le ht₁_pos ht.1).ne')))
    (DifferentiableOn.sub (fun t ht ↦ by
        rw [interior_Icc] at ht; have hm : t ∈ Ioo t₀ T := ⟨ht₀_lt_t₁.trans ht.1, ht.2.trans hT_gt⟩
        exact (hasDerivAt_neg_rpow_neg_sub_one hp₁
          ((h.2.1 t hm).differentiableAt (Ioo_mem_nhds hm.1 hm.2))
          (hY_pos_on t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
      ((differentiableOn_const _).mul (Real.differentiableOn_log.mono fun _ ht ↦ by
        rw [interior_Icc] at ht; exact (lt_trans ht₁_pos ht.1).ne'))) (fun t ht ↦ by
      rw [interior_Icc] at ht; have ht_m : t ∈ Ioo t₀ T := ⟨ht₀_lt_t₁.trans ht.1, ht.2.trans hT_gt⟩
      have ht_p : 0 < t := lt_trans ht₁_pos ht.1
      have hYt : 0 < Y t := hY_pos_on t (Ioo_subset_Icc_self ht)
      have hd_sub : HasDerivAt (fun s ↦ -(Y s) ^ (-(p₁ - 1)) / (p₁ - 1) - B * Real.log s)
          (Y t ^ (-p₁) * deriv Y t - B * t⁻¹) t :=
        (hasDerivAt_neg_rpow_neg_sub_one hp₁
          ((h.2.1 t ht_m).differentiableAt (Ioo_mem_nhds ht_m.1 ht_m.2)) hYt).sub
          ((Real.hasDerivAt_log ht_p.ne').const_mul B)
      rw [hd_sub.deriv, sub_nonneg]
      have hlog_b : 2 * L ≤ Real.log t ∧ Real.log t ≤ 4 * L := by
        rw [← Real.log_exp (2 * L), ← Real.log_exp (4 * L)]
        exact ⟨Real.log_le_log ht₁_pos ht.1.le, Real.log_le_log ht_p ht.2.le⟩
      have hlog_p : 0 < Real.log t := by linarith
      have hrpow_log : Real.log t ^ (p₂ - 1) ≤
          (4 * L) ^ max (p₂ - 1) 0 * (2 * L) ^ min (p₂ - 1) 0 := by
        rw [show Real.log t ^ (p₂ - 1) =
            Real.log t ^ max (p₂ - 1) 0 * Real.log t ^ min (p₂ - 1) 0 by
          rw [← Real.rpow_add hlog_p, max_add_min, add_zero]]
        exact mul_le_mul (Real.rpow_le_rpow hlog_p.le hlog_b.2 (le_max_right ..))
          (Real.rpow_le_rpow_of_nonpos (by positivity) hlog_b.1 (min_le_right ..))
          (by positivity) (by positivity)
      have hder_nn : 0 ≤ deriv Y t := by
        have := mul_pos hM₁ ht_p; nlinarith [(h.2.2 t ht_m).2.1]
      have hM₂_b : Y t ^ p₁ ≤
          M₂ * t * ((4 * L) ^ max (p₂ - 1) 0 * (2 * L) ^ min (p₂ - 1) 0) * deriv Y t :=
        (h.2.2 t ht_m).2.2.trans (by gcongr)
      rw [show B * t⁻¹ = (M₂ * (4 * L) ^ max (p₂ - 1) 0 * (2 * L) ^ min (p₂ - 1) 0 * t)⁻¹ by
        dsimp [B]; rw [mul_inv]; ring, Real.rpow_neg hYt.le, ← div_eq_inv_mul,
        inv_le_iff_one_le_mul₀ (by positivity)]
      exact ((mul_inv_cancel₀ (Real.rpow_pos_of_pos hYt _).ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hM₂_b (by positivity))).trans_eq (by rw [div_eq_mul_inv]; ring))
    ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ ht₁_lt_t₂.le
  dsimp only at hG_eval
  rw [Real.log_exp (2 * L), Real.log_exp (4 * L), neg_div, neg_div] at hG_eval
  have hB_upper : Y t₁ ^ (p₁ - 1) * B * (2 * L) ≤ 1 / (p₁ - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (show B * (2 * L) ≤ Y t₁ ^ (-(p₁ - 1)) / (p₁ - 1) by
      linarith [div_pos (Real.rpow_pos_of_pos (hY_pos_on t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩) (-(p₁ - 1)))
        hp1_sub]) (Real.rpow_nonneg hY_t₁_pos.le (p₁ - 1))
    rw [Real.rpow_neg hY_t₁_pos.le, mul_div_assoc',
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hY_t₁_pos _).ne'] at h1; linarith
  have hB_lb : (4 ^ p₁ * M₂ * L ^ (p₂ - 1))⁻¹ ≤ B := by
    have hpow : (4 * L) ^ max (p₂ - 1) 0 * (2 * L) ^ min (p₂ - 1) 0 ≤ 4 ^ p₁ * L ^ (p₂ - 1) := by
      rw [Real.mul_rpow (by norm_num) hL_pos.le, Real.mul_rpow (by norm_num) hL_pos.le,
        show 4 ^ max (p₂ - 1) 0 * L ^ max (p₂ - 1) 0 * (2 ^ min (p₂ - 1) 0 * L ^ min (p₂ - 1) 0) =
          4 ^ max (p₂ - 1) 0 * 2 ^ min (p₂ - 1) 0 * L ^ (p₂ - 1) by
          rw [← show L ^ max (p₂ - 1) 0 * L ^ min (p₂ - 1) 0 = L ^ (p₂ - 1) by
            rw [← Real.rpow_add hL_pos, max_add_min, add_zero]]; ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4p1 : (4 : ℝ) ≤ 4 ^ p₁ := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp₁.le
      rcases le_or_gt (p₂ - 1) 0 with hp₂_le | hp₂_gt
      · rw [max_eq_right hp₂_le, min_eq_left hp₂_le, Real.rpow_zero, one_mul]
        linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two hp₂_le]
      · rw [max_eq_left hp₂_gt.le, min_eq_right hp₂_gt.le, Real.rpow_zero, mul_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by linarith)
    dsimp [B]; rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpow hM₂.le]
  have hY_pow_lb : (δ / M₁ * L) ^ (p₁ - 1) ≤ Y t₁ ^ (p₁ - 1) :=
    Real.rpow_le_rpow (by positivity) hY_t₁_lb hp1_sub.le
  have hcombine : (δ / M₁ * L) ^ (p₁ - 1) * (4 ^ p₁ * M₂ * L ^ (p₂ - 1))⁻¹ * (2 * L) ≤
      1 / (p₁ - 1) := (show _ ≤ Y t₁ ^ (p₁ - 1) * B * (2 * L) by gcongr).trans hB_upper
  rw [show (δ / M₁ * L) ^ (p₁ - 1) * (4 ^ p₁ * M₂ * L ^ (p₂ - 1))⁻¹ * (2 * L) =
      2 * (1 / (p₁ - 1)) by
    rw [Real.mul_rpow (by positivity) hL_pos.le, Real.div_rpow hδ_pos.le hM₁.le,
      div_eq_mul_inv, mul_inv]
    have hLc : L ^ (p₁ - 1) * (L ^ (p₂ - 1))⁻¹ * L = L ^ (p₁ - p₂ + 1) := by
      rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
      nth_rw 2 [← Real.rpow_one L]; rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hδc : δ ^ (p₁ - 1) * δ ^ (-(p₁ - 1)) = 1 := by
      rw [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
    have hMc : (M₁ ^ (p₁ - 1))⁻¹ * M₁ ^ (p₁ - 1) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hM₁ _).ne'
    have h4M : 4 ^ p₁ * M₂ ≠ 0 := by positivity
    calc _ = 2 * (δ ^ (p₁ - 1) * (M₁ ^ (p₁ - 1))⁻¹ * (4 ^ p₁ * M₂)⁻¹ *
            (L ^ (p₁ - 1) * (L ^ (p₂ - 1))⁻¹ * L)) := by ring
      _ = 2 * ((δ ^ (p₁ - 1) * δ ^ (-(p₁ - 1))) * ((M₁ ^ (p₁ - 1))⁻¹ * M₁ ^ (p₁ - 1)) *
            ((4 ^ p₁ * M₂)⁻¹ * (4 ^ p₁ * M₂) / (p₁ - 1))) := by rw [hLc, hL_rpow]; ring
      _ = 2 * (1 / (p₁ - 1)) := by rw [hδc, hMc, inv_mul_cancel₀ h4M]; ring] at hcombine
  linarith [show (0 : ℝ) < 1 / (p₁ - 1) by positivity]

/-- Existential formulation of the sharp Ikeda–Sobajima–Wakasa logarithmic ODI blow-up lemma. -/
theorem exists_lifespan_le_exp_of_satisfiesLogBlowupODI {t₀ M₁ M₂ p₁ p₂ : ℝ}
    (ht₀ : 1 < t₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp₁ : 1 < p₁) (hp₂ : p₂ < p₁ + 1) :
    ∃ δ₀ > 0, ∃ M₃ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ T : ℝ, ∀ Y : ℝ → ℝ,
      SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y →
      T ≤ Real.exp (M₃ * δ ^ (-(p₁ - 1) / (p₁ - p₂ + 1))) :=
  ⟨logBlowupThreshold t₀ M₁ M₂ p₁ p₂, logBlowupThreshold_pos ht₀ hM₁ hM₂ hp₁ p₂,
    logBlowupExpConst M₁ M₂ p₁ p₂, logBlowupExpConst_pos hM₁ hM₂ hp₁ p₂,
    fun _ hδ _ _ hY ↦ hY.lifespan_le_exp ht₀ hM₁ hM₂ hp₁ hp₂ hδ⟩

/-- Unconditional lifespan finiteness for all `δ > 0` by clamping to `min δ δ₀`. -/
theorem SatisfiesLogBlowupODI.lifespan_le_exp_min {δ M₁ M₂ p₁ p₂ t₀ T : ℝ} {Y : ℝ → ℝ}
    (h : SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y)
    (ht₀ : 1 < t₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp₁ : 1 < p₁) (hp₂ : p₂ < p₁ + 1)
    (hδ : 0 < δ) :
    T ≤ Real.exp (logBlowupExpConst M₁ M₂ p₁ p₂ *
      (min δ (logBlowupThreshold t₀ M₁ M₂ p₁ p₂)) ^ (-(p₁ - 1) / (p₁ - p₂ + 1))) :=
  (h.mono_delta (min_le_left ..)).lifespan_le_exp ht₀ hM₁ hM₂ hp₁ hp₂
    ⟨lt_min hδ (logBlowupThreshold_pos ht₀ hM₁ hM₂ hp₁ p₂), min_le_right ..⟩

private lemma satisfiesLogBlowupODI_affine {δ : ℝ} (hδ : 1 ≤ δ) :
    SatisfiesLogBlowupODI δ 1 (Real.log 3)⁻¹ 2 2 3 (3 + δ⁻¹) (fun t ↦ δ * (t - 3)) := by
  have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ δ * (t - 3)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  refine ⟨hcd.continuous.continuousOn, (hcd.differentiable (by simp)).differentiableOn,
    fun t ht ↦ ?_⟩
  rw [show deriv (fun s : ℝ ↦ δ * (s - 3)) t = δ by simp]
  have hY_le1 : δ * (t - 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ_pos.le).trans_eq (mul_inv_cancel₀ hδ_pos.ne')
  have hY_sq : (δ * (t - 3)) ^ (2 : ℝ) ≤ 1 := by
    rw [Real.rpow_two]; nlinarith [mul_nonneg hδ_pos.le (show 0 ≤ t - 3 by linarith [ht.1])]
  have hlog_rat : 1 ≤ (Real.log 3)⁻¹ * Real.log t :=
    (inv_mul_cancel₀ hlog3_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.log_lt_log (by norm_num) ht.1).le (inv_nonneg.mpr hlog3_pos.le))
  refine ⟨mul_nonneg hδ_pos.le (by linarith [ht.1]), by nlinarith [ht.1], ?_⟩
  rw [show Real.log t ^ ((2 : ℝ) - 1) = Real.log t by norm_num [Real.rpow_one]]
  have hrhs_ge : 3 ≤ (Real.log 3)⁻¹ * t * Real.log t * δ :=
    ((mul_le_mul (mul_le_mul ht.1.le hlog_rat zero_le_one (by linarith [ht.1])) hδ zero_le_one
      (mul_nonneg (by linarith [ht.1]) (zero_le_one.trans hlog_rat))).trans_eq (by ring)).trans'
      (by linarith)
  linarith

/-- Active non-vacuity witness for `ODE.SatisfiesLogBlowupODI` on `[3, 4)` via `Y(t) = t - 3`. -/
theorem exists_satisfiesLogBlowupODI_witness :
    ∃ (δ M₁ M₂ p₁ p₂ t₀ T : ℝ) (Y : ℝ → ℝ),
      1 < t₀ ∧ 0 < δ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 1 < p₁ ∧ p₂ < p₁ + 1 ∧ t₀ < T ∧
      SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y := by
  refine ⟨1, 1, (Real.log 3)⁻¹, 2, 2, 3, 4, fun t ↦ t - 3, by norm_num, zero_lt_one,
    zero_lt_one, inv_pos.mpr (Real.log_pos (by norm_num)), one_lt_two, by norm_num, by norm_num, ?_⟩
  have haff := satisfiesLogBlowupODI_affine (δ := 1) le_rfl
  rw [show (3 : ℝ) + (1 : ℝ)⁻¹ = 4 by norm_num] at haff; simpa only [one_mul] using haff

/-- Negative witness for `ODE.SatisfiesLogBlowupODI`: `Y ≡ 0` fails whenever `δ > 0`, `t₀ < T`. -/
theorem exists_not_satisfiesLogBlowupODI_witness :
    ∃ (δ M₁ M₂ p₁ p₂ t₀ T : ℝ) (Y : ℝ → ℝ),
      1 < t₀ ∧ 0 < δ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 1 < p₁ ∧ p₂ < p₁ + 1 ∧ t₀ < T ∧
      ¬ SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y := by
  refine ⟨1, 1, 1, 2, 2, 3, 4, fun _ ↦ 0, by norm_num, zero_lt_one, zero_lt_one,
    zero_lt_one, one_lt_two, by norm_num, by norm_num, fun h ↦ ?_⟩
  have hmid := (h.2.2 (7 / 2) ⟨by norm_num, by norm_num⟩).2.1
  rw [deriv_const] at hmid; linarith

/-- Large-`δ` sharpness counterexample refuting the unguarded exponential bound when `δ ≤ δ₀` is
omitted. -/
theorem not_logBlowup_unguarded_large_delta :
    ∃ (t₀ M₁ M₂ p₁ p₂ : ℝ),
      2 < t₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 1 < p₁ ∧ 1 < p₂ ∧ p₂ < p₁ + 1 ∧
      ∀ M₃ > 0, ∃ δ > 0, ∃ T > 2, t₀ ∈ Ioo 2 T ∧
        ∃ Y : ℝ → ℝ, ContDiff ℝ ∞ Y ∧ (∀ t ∈ Ico t₀ T, 0 ≤ Y t) ∧
          SatisfiesLogBlowupODI δ M₁ M₂ p₁ p₂ t₀ T Y ∧
          Real.exp (M₃ * δ ^ (-(p₁ - 1) / (p₁ - p₂ + 1))) < T := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3, 1, (Real.log 3)⁻¹, 2, 2, by norm_num, zero_lt_one,
    inv_pos.mpr (Real.log_pos (by norm_num)), one_lt_two, one_lt_two, by norm_num, fun M₃ hM₃ ↦ ?_⟩
  set δ := max 1 (M₃ / Real.log 2)
  have h1_le_δ : 1 ≤ δ := le_max_left ..; have hδ_pos : 0 < δ := zero_lt_one.trans_le h1_le_δ
  have hδ_inv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
  refine ⟨δ, hδ_pos, 3 + δ⁻¹, by linarith, ⟨by norm_num, by linarith⟩,
    fun t ↦ δ * (t - 3), contDiff_const.mul (contDiff_id.sub contDiff_const),
    fun _ ht ↦ mul_nonneg hδ_pos.le (sub_nonneg.mpr ht.1),
    satisfiesLogBlowupODI_affine h1_le_δ, ?_⟩
  rw [show -((2 : ℝ) - 1) / ((2 : ℝ) - 2 + 1) = -1 by norm_num, Real.rpow_neg_one]
  have hM₃_le : M₃ * δ⁻¹ ≤ Real.log 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hδ_pos]
    exact ((div_le_iff₀ hlog2_pos).mp (le_max_right 1 (M₃ / Real.log 2))).trans_eq (mul_comm _ _)
  linarith [(Real.exp_le_exp.mpr hM₃_le).trans_eq (Real.exp_log zero_lt_two)]

end LogBlowupODI

end ODE
