/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integrable Bihari Inequality, Euler Beta Scaling, and Strauss Bootstrap

Reusable comparison and integral-estimate tools on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **Integrable Bihari–LaSalle inequality and right-inverse primitive**: right-inverse
   `PaperLib.ODE.bihariRightInverse ω r₀` on `(0, ∞)` with full inverse/monotonicity API;
   extension of `ODE.bihari_lasalle_add_integral` and `ODE.bihari_lasalle` to nonnegative
   interval-integrable weights via `L¹` continuous approximation; integrable Grönwall
   zero-trapping; and a.e. Lebesgue differentiation on `Ioc a b` and `Icc a b`.
2. **Euler beta scaling integral**: interval integrability and closed-form Beta evaluation of
   `(t - s) ^ (-a) * s ^ (-b)` on `[0, t]` for `0 < t` and `a, b < 1`.
3. **Strauss bootstrap lemma**: connected-domain continuity bootstrap for
   `M t ≤ c₁ + c₂ * (M t) ^ γ` (`γ > 1`) below `(1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)`, with
   non-vacuity and threshold-sharpness witnesses.

## Main declarations

* `PaperLib.ODE.bihariRightInverse`, `PaperLib.ODE.bihariRightInverse_def`,
  `PaperLib.ODE.bihariRightInverse_pos`, `PaperLib.ODE.bihariRightInverse_bihariPrimitive`,
  `PaperLib.ODE.bihariPrimitive_bihariRightInverse`,
  `PaperLib.ODE.le_bihariRightInverse_of_bihariPrimitive_le`,
  `PaperLib.ODE.strictMonoOn_bihariRightInverse`, `PaperLib.ODE.continuousOn_bihariPrimitive`,
  `PaperLib.ODE.mem_image_bihariPrimitive_Ioi_of_le`,
  `PaperLib.ODE.bihari_lasalle_integrable_add_integral`, `PaperLib.ODE.bihari_lasalle_integrable`,
  `PaperLib.ODE.le_bihariRightInverse_of_bihari_integrable`,
  `PaperLib.ODE.gronwall_integrable_le_mul_exp`, `PaperLib.ODE.gronwall_integrable_eq_zero`,
  `PaperLib.ODE.ae_hasDerivAt_intervalIntegral_of_integrableOn`,
  `PaperLib.ODE.ae_hasDerivAt_intervalIntegral_of_integrableOn_Icc`,
  `PaperLib.ODE.intervalIntegrable_sub_rpow_mul_rpow`,
  `PaperLib.ODE.intervalIntegral_sub_rpow_mul_rpow`,
  `PaperLib.ODE.strauss_bootstrap`, `PaperLib.ODE.strauss_bootstrap_Icc`,
  `PaperLib.ODE.strauss_bootstrap_Ico`,
  `PaperLib.ODE.bihari_lasalle_integrable_counterexample_nonmonotone`,
  `PaperLib.ODE.strauss_bootstrap_sharpness_at_threshold`. -/

public section
noncomputable section
open Filter MeasureTheory ODE Set
open scoped Topology
namespace PaperLib.ODE

/-! ### Section 1: Bihari Right-Inverse Primitive and Integrable Bihari–LaSalle Inequality -/

section BihariRightInverse

/-- Right inverse of `ODE.bihariPrimitive ω r₀` on `(0, ∞)`, defined via `Function.invFunOn`. -/
def bihariRightInverse (ω : ℝ → ℝ) (r₀ y : ℝ) : ℝ :=
  Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y

/-- Explicit defining formula for `PaperLib.ODE.bihariRightInverse`. -/
theorem bihariRightInverse_def (ω : ℝ → ℝ) (r₀ y : ℝ) :
    bihariRightInverse ω r₀ y = Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y := by
  rfl

/-- Positivity of `PaperLib.ODE.bihariRightInverse ω r₀ y` when
`y ∈ bihariPrimitive ω r₀ '' Ioi 0`. -/
theorem bihariRightInverse_pos {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∈ bihariPrimitive ω r₀ '' Ioi 0) :
    0 < bihariRightInverse ω r₀ y := Function.invFunOn_mem hy

/-- Right-inversion identity: `bihariPrimitive ω r₀ (bihariRightInverse ω r₀ y) = y` whenever `y`
lies in `bihariPrimitive ω r₀ '' Ioi 0`. -/
@[simp, grind =]
theorem bihariPrimitive_bihariRightInverse {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∈ bihariPrimitive ω r₀ '' Ioi 0) :
    bihariPrimitive ω r₀ (bihariRightInverse ω r₀ y) = y := Function.invFunOn_eq hy

/-- Left-inversion identity: `bihariRightInverse ω r₀ (bihariPrimitive ω r₀ r) = r` for `r > 0`
when `r₀ > 0` and `ω` is continuous and strictly positive on `(0, ∞)`. -/
theorem bihariRightInverse_bihariPrimitive {ω : ℝ → ℝ} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hωp : ∀ σ > 0, 0 < ω σ) (hr : 0 < r) :
    bihariRightInverse ω r₀ (bihariPrimitive ω r₀ r) = r :=
  (strictMonoOn_bihariPrimitive hr₀ hω hωp).injOn.leftInvOn_invFunOn hr

/-- Order inversion for `PaperLib.ODE.bihariRightInverse`: if `r > 0`,
`y ∈ bihariPrimitive ω r₀ '' Ioi 0`, and `bihariPrimitive ω r₀ r ≤ y`, then
`r ≤ bihariRightInverse ω r₀ y`. -/
theorem le_bihariRightInverse_of_bihariPrimitive_le {ω : ℝ → ℝ} {r₀ r y : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hωp : ∀ σ > 0, 0 < ω σ)
    (hr : 0 < r) (hy : y ∈ bihariPrimitive ω r₀ '' Ioi 0) (hle : bihariPrimitive ω r₀ r ≤ y) :
    r ≤ bihariRightInverse ω r₀ y := by
  by_contra hlt; push Not at hlt
  have hstrict := strictMonoOn_bihariPrimitive hr₀ hω hωp (bihariRightInverse_pos hy) hr hlt
  rw [bihariPrimitive_bihariRightInverse hy] at hstrict; exact not_lt_of_ge hle hstrict

/-- Strict monotonicity of `PaperLib.ODE.bihariRightInverse ω r₀` on
`bihariPrimitive ω r₀ '' Ioi 0` when `r₀ > 0` and `ω` is continuous and strictly positive on
`(0, ∞)`. -/
theorem strictMonoOn_bihariRightInverse {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hωp : ∀ σ > 0, 0 < ω σ) :
    StrictMonoOn (bihariRightInverse ω r₀) (bihariPrimitive ω r₀ '' Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle; push Not at hle
  have hprim := (strictMonoOn_bihariPrimitive hr₀ hω hωp).monotoneOn
    (bihariRightInverse_pos hy₂) (bihariRightInverse_pos hy₁) hle
  rw [bihariPrimitive_bihariRightInverse hy₁, bihariPrimitive_bihariRightInverse hy₂] at hprim
  exact not_lt_of_ge hprim hlt

/-- Continuity of `ODE.bihariPrimitive ω r₀` on `(0, ∞)` when `r₀ > 0` and `ω` is continuous and
strictly positive on `(0, ∞)`. -/
theorem continuousOn_bihariPrimitive {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hωp : ∀ σ > 0, 0 < ω σ) :
    ContinuousOn (bihariPrimitive ω r₀) (Ioi 0) :=
  fun _ hr ↦ (hasDerivAt_bihariPrimitive hr₀ hr hω hωp).continuousAt.continuousWithinAt

/-- Intermediate-value membership criterion for `bihariPrimitive ω r₀ '' Ioi 0`: any `y` bracketed
between `bihariPrimitive ω r₀ r₁` and `bihariPrimitive ω r₀ r₂` (`0 < r₁, r₂`) lies in the
image of `(0, ∞)`. -/
theorem mem_image_bihariPrimitive_Ioi_of_le {ω : ℝ → ℝ} {r₀ r₁ r₂ y : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hωp : ∀ σ > 0, 0 < ω σ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : bihariPrimitive ω r₀ r₁ ≤ y) (h₂ : y ≤ bihariPrimitive ω r₀ r₂) :
    y ∈ bihariPrimitive ω r₀ '' Ioi 0 := by
  have hr12 : r₁ ≤ r₂ := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (h₁.trans h₂) (strictMonoOn_bihariPrimitive hr₀ hω hωp hr₂ hr₁ hlt)
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hr12
    ((continuousOn_bihariPrimitive hr₀ hω hωp).mono fun _ hs ↦ hr₁.trans_le hs.1) ⟨h₁, h₂⟩
  exact ⟨r, hr₁.trans_le hr.1, rfl⟩

end BihariRightInverse

section IntegrableBihari

private lemma omega_nonneg_and_bounded_on_Icc {g ω : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0)) (hωp : ∀ r > 0, 0 < ω r) :
    (∀ s ∈ Icc a b, 0 ≤ ω (g s)) ∧ ∃ W ≥ 0, ∀ s ∈ Icc a b, ω (g s) ≤ W := by
  have hω0 : 0 ≤ ω 0 := ge_of_tendsto ((hωc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    (eventually_nhdsWithin_of_forall fun r hr ↦ (hωp r hr).le)
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hωc.comp hg fun s hs ↦ hg₀ s hs)
  refine ⟨fun s hs ↦ hω0.trans (hωm self_mem_Ici (hg₀ s hs) (hg₀ s hs)), max W₀ 0,
    le_max_right _ _, fun s hs ↦ ?_⟩
  have h1 : |ω (g s)| ≤ W₀ := by simpa [Real.norm_eq_abs] using hW₀ s hs
  exact (le_abs_self _).trans (h1.trans (le_max_left _ _))

private lemma abs_sub_posPart_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) : |a - max b 0| ≤ |a - b| := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]
  · rw [max_eq_right hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith

/-- **Integrable Bihari–LaSalle inequality (envelope form).**
Let `g : ℝ → ℝ` be continuous and nonnegative on `[a, b]`, let `h : ℝ → ℝ` be interval integrable
on `a..b` and a.e. nonnegative on `(a, b]`, let `0 < k`, `0 ≤ M`, `0 < r₀`, and let `ω : ℝ → ℝ`
be continuous and nondecreasing on `[0, ∞)` with `ω r > 0` for `r > 0`. If
`g t ≤ k + M * ∫ s in a..t, h s * ω (g s)` for all `t ∈ [a, b]`, then for every `t ∈ [a, b]`,
`bihariPrimitive ω r₀ (k + M * ∫ s in a..t, h s * ω (g s)) ≤`
`bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s`. -/
theorem bihari_lasalle_integrable_add_integral {g h ω : ℝ → ℝ} {a b k M r₀ : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hh : IntervalIntegrable h volume a b) (hh₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hk : 0 < k) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0))
    (hωp : ∀ r > 0, 0 < ω r)
    (hle : ∀ t ∈ Icc a b, g t ≤ k + M * ∫ s in a..t, h s * ω (g s)) :
    ∀ t ∈ Icc a b,
      bihariPrimitive ω r₀ (k + M * ∫ s in a..t, h s * ω (g s)) ≤
        bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hωI : ContinuousOn ω (Ioi 0) := hωc.mono Ioi_subset_Ici_self
  have hωg_cont : ContinuousOn (fun s ↦ ω (g s)) (Icc a b) := hωc.comp hg fun s hs ↦ hg₀ s hs
  obtain ⟨hωg_nn, W, hW_nn, hW_le⟩ := omega_nonneg_and_bounded_on_Icc hg hg₀ hωc hωm hωp
  have hh_icc : IntegrableOn h (Icc a b) := hh.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hh₀_icc : 0 ≤ᵐ[volume.restrict (Icc a b)] h := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h_weak : (volume.restrict (Icc a b)).WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top isCompact_Icc.measure_lt_top.ne
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      bihariPrimitive ω r₀ (k + M * ∫ s in a..t, h s * ω (g s)) ≤
        bihariPrimitive ω r₀ (k + M * W * ε) + M * (∫ s in a..t, h s) + M * ε := fun ε hε ↦ by
    obtain ⟨φ₀, hφ₀_int, hφ₀_mem⟩ := hh_icc.exists_boundedContinuous_integral_sub_le hε
    let φ : ℝ → ℝ := fun s ↦ max (φ₀ s) 0
    have hφ_cont : Continuous φ := φ₀.continuous.max continuous_const
    have hφ_icc : IntegrableOn φ (Icc a b) := hφ_cont.continuousOn.integrableOn_Icc
    have h_err_int : ∀ s ∈ Icc a b, ∫ r in a..s, |h r - φ r| ≤ ε := fun s hs ↦ by
      have h_i1 : IntegrableOn (fun r ↦ |h r - φ r|) (Icc a b) := (hh_icc.sub hφ_icc).abs
      rw [intervalIntegral.integral_of_le hs.1]
      calc ∫ r in Ioc a s, |h r - φ r|
          ≤ ∫ r in Icc a b, |h r - φ r| :=
            setIntegral_mono_set h_i1 (ae_of_all _ fun _ ↦ abs_nonneg _)
              ((Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)).eventuallySubset)
        _ ≤ ∫ r in Icc a b, |h r - φ₀ r| := integral_mono_ae h_i1 (hh_icc.sub hφ₀_mem).abs
            (hh₀_icc.mono fun _ hs' ↦ abs_sub_posPart_le_abs_sub hs')
        _ ≤ ε := by simpa only [Real.norm_eq_abs] using hφ₀_int
    have h_int_err : ∀ s ∈ Icc a b, IntervalIntegrable (fun r ↦ |h r - φ r|) volume a s :=
      fun s hs ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hh_icc.sub hφ_icc).mono_set (Icc_subset_Icc_right hs.2)).abs)
    have h_int_φωg : ∀ s ∈ Icc a b, IntervalIntegrable (fun r ↦ φ r * ω (g r)) volume a s :=
      fun s hs ↦ ((hφ_cont.continuousOn.mul hωg_cont).mono (by
        rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have h_comp_int : ∀ s ∈ Icc a b,
        ∫ r in a..s, h r * ω (g r) ≤ (∫ r in a..s, φ r * ω (g r)) + W * ε := fun s hs ↦ by
      have h_int_hωg : IntervalIntegrable (fun r ↦ h r * ω (g r)) volume a s :=
        (hh.mono_set (by
            rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2)).mul_continuousOn
          ((uIcc_of_le hs.1).symm ▸ hωg_cont.mono (Icc_subset_Icc_right hs.2))
      have hmono : ∫ r in a..s, h r * ω (g r) ≤
          ∫ r in a..s, (φ r * ω (g r) + W * |h r - φ r|) := by
        refine intervalIntegral.integral_mono_on hs.1 h_int_hωg
          ((h_int_φωg s hs).add ((h_int_err s hs).const_mul W)) fun r hr ↦ ?_
        have hr_b : r ∈ Icc a b := ⟨hr.1, hr.2.trans hs.2⟩
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self (h r - φ r)) (hωg_nn r hr_b)
        have h2 := mul_le_mul_of_nonneg_left (hW_le r hr_b) (abs_nonneg (h r - φ r))
        linarith
      rw [intervalIntegral.integral_add (h_int_φωg s hs) ((h_int_err s hs).const_mul W),
        intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (by gcongr; exact h_err_int s hs)
    let cε : ℝ := k + M * W * ε
    have hcongr_M : ∀ s ∈ Icc a b,
        ∫ r in a..s, (M * φ r) * ω (g r) = M * ∫ r in a..s, φ r * ω (g r) := fun s _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have h_ineq_φ : ∀ s ∈ Icc a b, g s ≤ cε + ∫ r in a..s, (M * φ r) * ω (g r) := fun s hs ↦ by
      have hmul := mul_le_mul_of_nonneg_left (h_comp_int s hs) hM
      rw [hcongr_M s hs]; linarith [hle s hs]
    obtain ⟨_, hbih_φ⟩ := bihari_lasalle_add_integral hg hg₀
      (continuousOn_const.mul hφ_cont.continuousOn) (fun s _ ↦ mul_nonneg hM (le_max_right _ _))
      (by positivity : 0 < cε) hr₀ hωc hωm hωp h_ineq_φ t ht
    change bihariPrimitive ω r₀ (cε + ∫ s in a..t, (M * φ s) * ω (g s)) ≤
      bihariPrimitive ω r₀ cε + ∫ s in a..t, M * φ s at hbih_φ
    have h_rhs_le : k + M * ∫ r in a..t, h r * ω (g r) ≤
        cε + ∫ r in a..t, (M * φ r) * ω (g r) := by
      have hmul := mul_le_mul_of_nonneg_left (h_comp_int t ht) hM; rw [hcongr_M t ht]; linarith
    have h_lhs_pos : 0 < k + M * ∫ r in a..t, h r * ω (g r) := by
      have hint_nn : 0 ≤ ∫ r in a..t, h r * ω (g r) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hh₀_icc,
          ae_restrict_mem measurableSet_Icc] with r hr_nn hr_mem
        exact mul_nonneg hr_nn (hωg_nn r ⟨hr_mem.1, hr_mem.2.trans ht.2⟩)
      linarith [mul_nonneg hM hint_nn]
    have hprim_mono := (strictMonoOn_bihariPrimitive hr₀ hωI hωp).monotoneOn
      h_lhs_pos (h_lhs_pos.trans_le h_rhs_le) h_rhs_le
    have h_φ_le_h : ∫ r in a..t, φ r ≤ (∫ r in a..t, h r) + ε := by
      have hh_t : IntervalIntegrable h volume a t :=
        hh.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
      have hmono : ∫ r in a..t, φ r ≤ ∫ r in a..t, (h r + |h r - φ r|) :=
        intervalIntegral.integral_mono_on ht.1 (hφ_cont.intervalIntegrable _ _)
          (hh_t.add (h_int_err t ht)) fun r _ ↦ by linarith [neg_le_abs (h r - φ r)]
      rw [intervalIntegral.integral_add hh_t (h_int_err t ht)] at hmono
      exact hmono.trans (by gcongr; exact h_err_int t ht)
    have h_Mφ : ∫ r in a..t, M * φ r ≤ M * (∫ r in a..t, h r) + M * ε := by
      rw [intervalIntegral.integral_const_mul]; linarith [mul_le_mul_of_nonneg_left h_φ_le_h hM]
    linarith [hprim_mono, hbih_φ, h_Mφ]
  have h_lim : Tendsto
      (fun ε : ℝ ↦ bihariPrimitive ω r₀ (k + M * W * ε) + M * (∫ s in a..t, h s) + M * ε)
      (𝓝[>] 0) (𝓝 (bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s)) := by
    have h_arg : Tendsto (fun ε : ℝ ↦ k + M * W * ε) (𝓝[>] 0) (𝓝 k) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ k + M * W * ε).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h_prim : Tendsto (fun ε : ℝ ↦ bihariPrimitive ω r₀ (k + M * W * ε)) (𝓝[>] 0)
        (𝓝 (bihariPrimitive ω r₀ k)) :=
      (hasDerivAt_bihariPrimitive hr₀ hk hωI hωp).continuousAt.tendsto.comp h_arg
    have h_mε : Tendsto (fun ε : ℝ ↦ M * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ M * ε).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa only [add_zero] using (h_prim.add tendsto_const_nhds).add h_mε
  exact ge_of_tendsto h_lim (eventually_nhdsWithin_of_forall hbound_eps)

/-- **Integrable Bihari–LaSalle inequality (pointwise form at positive values).**
Under the hypotheses of `PaperLib.ODE.bihari_lasalle_integrable_add_integral`, whenever
`t ∈ [a, b]` satisfies `0 < g t`, one has
`bihariPrimitive ω r₀ (g t) ≤ bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s`. -/
theorem bihari_lasalle_integrable {g h ω : ℝ → ℝ} {a b k M r₀ : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hh : IntervalIntegrable h volume a b) (hh₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hk : 0 < k) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0))
    (hωp : ∀ r > 0, 0 < ω r)
    (hle : ∀ t ∈ Icc a b, g t ≤ k + M * ∫ s in a..t, h s * ω (g s))
    {t : ℝ} (ht : t ∈ Icc a b) (hgt : 0 < g t) :
    bihariPrimitive ω r₀ (g t) ≤ bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s := by
  have h_env := bihari_lasalle_integrable_add_integral hg hg₀ hh hh₀ hk hM hr₀ hωc hωm hωp hle t ht
  have hmono := (strictMonoOn_bihariPrimitive hr₀ (hωc.mono Ioi_subset_Ici_self) hωp).monotoneOn
  exact (hmono hgt (hgt.trans_le (hle t ht)) (hle t ht)).trans h_env

/-- **Explicit upper bound via `PaperLib.ODE.bihariRightInverse` for the integrable Bihari–LaSalle
inequality.** Under the hypotheses of `PaperLib.ODE.bihari_lasalle_integrable_add_integral`,
whenever `bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s` lies in `bihariPrimitive ω r₀ '' Ioi 0`,
one has `g t ≤ bihariRightInverse ω r₀ (bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s)` (covering
both `0 < g t` and `g t = 0`). -/
theorem le_bihariRightInverse_of_bihari_integrable {g h ω : ℝ → ℝ} {a b k M r₀ : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hh : IntervalIntegrable h volume a b) (hh₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hk : 0 < k) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0))
    (hωp : ∀ r > 0, 0 < ω r)
    (hle : ∀ t ∈ Icc a b, g t ≤ k + M * ∫ s in a..t, h s * ω (g s))
    {t : ℝ} (ht : t ∈ Icc a b)
    (him : bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s ∈ bihariPrimitive ω r₀ '' Ioi 0) :
    g t ≤ bihariRightInverse ω r₀ (bihariPrimitive ω r₀ k + M * ∫ s in a..t, h s) := by
  rcases (hg₀ t ht).eq_or_lt with h0 | hgt
  · rw [← h0]; exact (bihariRightInverse_pos him).le
  · exact le_bihariRightInverse_of_bihariPrimitive_le hr₀ (hωc.mono Ioi_subset_Ici_self) hωp hgt
      him (bihari_lasalle_integrable hg hg₀ hh hh₀ hk hM hr₀ hωc hωm hωp hle ht hgt)

/-- **Integrable Grönwall bound derived from Bihari–LaSalle.**
If `g` is continuous and nonnegative on `[a, b]`, `h` is interval integrable on `a..b` and a.e.
nonnegative on `(a, b]`, `0 ≤ k`, `0 ≤ M`, and `g t ≤ k + M * ∫ s in a..t, h s * g s` for all
`t ∈ [a, b]`, then `g t ≤ k * Real.exp (M * ∫ s in a..t, h s)` for all `t ∈ [a, b]`. -/
theorem gronwall_integrable_le_mul_exp {g h : ℝ → ℝ} {a b k M : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hh : IntervalIntegrable h volume a b) (hh₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hle : ∀ t ∈ Icc a b, g t ≤ k + M * ∫ s in a..t, h s * g s) :
    ∀ t ∈ Icc a b, g t ≤ k * Real.exp (M * ∫ s in a..t, h s) := by
  have hlog : ∀ c > 0, ∀ t ∈ Icc a b, (∀ s ∈ Icc a b, g s ≤ c + M * ∫ r in a..s, h r * g r) →
      g t ≤ c * Real.exp (M * ∫ s in a..t, h s) := fun c hc t ht hlec ↦ by
    rcases (hg₀ t ht).eq_or_lt with h0 | hgt
    · rw [← h0]; positivity
    · have hbih := bihari_lasalle_integrable (ω := id) hg hg₀ hh hh₀ hc hM one_pos
        continuousOn_id (fun _ _ _ _ h ↦ h) (fun _ hr ↦ hr) hlec ht hgt
      simp only [bihariPrimitive_def, id_eq] at hbih
      rw [integral_inv_of_pos one_pos hgt, integral_inv_of_pos one_pos hc, div_one, div_one] at hbih
      have hexp := Real.exp_le_exp.mpr hbih
      rwa [Real.exp_log hgt, Real.exp_add, Real.exp_log hc] at hexp
  intro t ht
  rcases hk.eq_or_lt with rfl | hk_pos
  · have h_lim : Tendsto (fun ε : ℝ ↦ ε * Real.exp (M * ∫ s in a..t, h s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        ε * Real.exp (M * ∫ s in a..t, h s)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ge_of_tendsto h_lim (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      have hε' : 0 < ε := mem_Ioi.mp hε
      exact hlog ε hε' t ht fun s hs ↦ by linarith [hle s hs])
  · exact hlog k hk_pos t ht hle

/-- **Integrable Grönwall zero-trapping.**
If `g` is continuous and nonnegative on `[a, b]`, `h` is interval integrable on `a..b` and a.e.
nonnegative on `(a, b]`, and `g t ≤ ∫ s in a..t, h s * g s` for all `t ∈ [a, b]`, then `g t = 0`
for all `t ∈ [a, b]`. -/
theorem gronwall_integrable_eq_zero {g h : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hh : IntervalIntegrable h volume a b) (hh₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] h)
    (hle : ∀ t ∈ Icc a b, g t ≤ ∫ s in a..t, h s * g s) :
    ∀ t ∈ Icc a b, g t = 0 := fun t ht ↦ by
  have hzero := gronwall_integrable_le_mul_exp hg hg₀ hh hh₀ le_rfl zero_le_one
    (fun s hs ↦ by simpa only [zero_add, one_mul] using hle s hs) t ht
  rw [zero_mul] at hzero; exact le_antisymm hzero (hg₀ t ht)

/-- **Lebesgue differentiation of interval primitives on `Ioc a b`.**
If `f : ℝ → E` is integrable on `[a, b]` with `E` a Banach space and
`F t = F a + ∫ s in a..t, f s` for all `t ∈ [a, b]`, then `HasDerivAt F (f t) t` for almost every
`t ∈ (a, b]`. -/
theorem ae_hasDerivAt_intervalIntegral_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F f : ℝ → E} {a b : ℝ} (hf : IntegrableOn f (Icc a b))
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, f s) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt F (f t) t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty hba.not_gt]
  have hf_int : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf_int.ae_hasDerivAt_integral] with t ht htoo
  have hd := (ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self htoo) a
    (uIcc_of_le hab.le ▸ left_mem_Icc.mpr hab.le)).const_add (F a)
  exact hd.congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds htoo.1 htoo.2) hF)

/-- **Lebesgue differentiation of interval primitives on `Icc a b`.**
Companion form of `PaperLib.ODE.ae_hasDerivAt_intervalIntegral_of_integrableOn` restricted to
`[a, b]`. -/
theorem ae_hasDerivAt_intervalIntegral_of_integrableOn_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F f : ℝ → E} {a b : ℝ} (hf : IntegrableOn f (Icc a b))
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, f s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (f t) t := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_hasDerivAt_intervalIntegral_of_integrableOn hf hF

end IntegrableBihari

/-! ### Section 2: Euler Beta Scaling Integral -/

section BetaScaling

private lemma sub_rpow_mul_rpow_eq {t a b s : ℝ} (ht : 0 < t) (hs : s ∈ Icc 0 t) :
    t ^ (-a - b) * ((s / t) ^ (-b) * (1 - s / t) ^ (-a)) = (t - s) ^ (-a) * s ^ (-b) := by
  have h1s : 1 - s / t = (t - s) / t := by field_simp [ht.ne']
  rw [h1s, Real.div_rpow hs.1 ht.le, Real.div_rpow (sub_nonneg.mpr hs.2) ht.le,
    show -a - b = -a + -b by ring, Real.rpow_add ht]
  have hta : t ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have htb : t ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp [hta, htb]

/-- **Interval integrability of the Beta scaling kernel.**
For `0 < t`, `a < 1`, and `b < 1`, the function `s ↦ (t - s) ^ (-a) * s ^ (-b)` is interval
integrable on `0..t`. -/
theorem intervalIntegrable_sub_rpow_mul_rpow {t a b : ℝ} (ht : 0 < t) (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b)) volume 0 t := by
  have hunit : IntervalIntegrable
      (fun u : ℝ ↦ u ^ ((1 - b) - 1) * (1 - u) ^ ((1 - a) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (sub_pos.mpr hb) (sub_pos.mpr ha)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hscaled : IntervalIntegrable
      (fun s : ℝ ↦ (s / t) ^ (-b) * (1 - s / t) ^ (-a)) volume 0 t := by
    simpa [div_eq_mul_inv, inv_inv] using hunit.comp_mul_right (c := t⁻¹)
  exact (hscaled.const_mul (t ^ (-a - b))).congr fun s hs ↦
    sub_rpow_mul_rpow_eq ht (uIoc_of_le ht.le ▸ hs |> fun h ↦ ⟨h.1.le, h.2⟩)

/-- **Euler Beta scaling integral on `[0, t]`.**
For `0 < t`, `a < 1`, and `b < 1`,
`∫ s in (0 : ℝ)..t, (t - s) ^ (-a) * s ^ (-b) =`
`ProbabilityTheory.beta (1 - a) (1 - b) * t ^ (1 - a - b)`. -/
theorem intervalIntegral_sub_rpow_mul_rpow {t a b : ℝ} (ht : 0 < t) (ha : a < 1) (hb : b < 1) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-a) * s ^ (-b) =
      ProbabilityTheory.beta (1 - a) (1 - b) * t ^ (1 - a - b) := by
  have hcongr : ∫ s in (0 : ℝ)..t, (t - s) ^ (-a) * s ^ (-b) =
      ∫ s in (0 : ℝ)..t, t ^ (-a - b) * ((s / t) ^ (-b) * (1 - s / t) ^ (-a)) :=
    intervalIntegral.integral_congr fun s hs ↦
      (sub_rpow_mul_rpow_eq ht (uIcc_of_le ht.le ▸ hs)).symm
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u : ℝ ↦ u ^ (-b) * (1 - u) ^ (-a)) ht.ne',
    zero_div, div_self ht.ne', smul_eq_mul]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (sub_pos.mpr hb) (sub_pos.mpr ha)
  simp only [sub_sub_cancel_left] at hbeta
  rw [hbeta, ProbabilityTheory.beta_comm (1 - b) (1 - a)]
  have hpow : t ^ (-a - b) * t = t ^ (1 - a - b) := by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (-a - b) * (t * ProbabilityTheory.beta (1 - a) (1 - b))
      = ProbabilityTheory.beta (1 - a) (1 - b) * (t ^ (-a - b) * t) := by ring
    _ = ProbabilityTheory.beta (1 - a) (1 - b) * t ^ (1 - a - b) := by rw [hpow]

end BetaScaling

/-! ### Section 3: Strauss Bootstrap Lemma -/

section StraussBootstrap

private lemma strauss_threshold_eval {c₁ c₂ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 1 < γ)
    (hthresh : c₁ * c₂ ^ ((γ - 1)⁻¹) < (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)) :
    let xStar : ℝ := c₁ / (1 - γ⁻¹)
    0 < xStar ∧ c₁ < xStar ∧ c₁ + c₂ * xStar ^ γ < xStar := by
  intro xStar
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγm1_pos : 0 < γ - 1 := sub_pos.mpr hγ
  have h_one_sub : 0 < 1 - γ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  have hxStar_pos : 0 < xStar := div_pos hc₁ h_one_sub
  have h1 : xStar * c₂ ^ ((γ - 1)⁻¹) < γ ^ (-(γ - 1)⁻¹) := by
    rw [show xStar = c₁ / (1 - γ⁻¹) from rfl, div_mul_eq_mul_div, div_lt_iff₀ h_one_sub]; linarith
  have hpow_lt := Real.rpow_lt_rpow (mul_nonneg hxStar_pos.le (Real.rpow_nonneg hc₂.le _))
    h1 hγm1_pos
  rw [Real.mul_rpow hxStar_pos.le (Real.rpow_nonneg hc₂.le _), ← Real.rpow_mul hc₂.le,
    inv_mul_cancel₀ hγm1_pos.ne', Real.rpow_one, ← Real.rpow_mul hγ_pos.le, neg_mul,
    inv_mul_cancel₀ hγm1_pos.ne', Real.rpow_neg_one] at hpow_lt
  have hmul : c₂ * xStar ^ γ < γ⁻¹ * xStar := by
    have hpow_eq : xStar ^ γ = xStar ^ (γ - 1) * xStar := by
      conv_lhs => rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add hxStar_pos, Real.rpow_one]
    rw [hpow_eq, ← mul_assoc, mul_comm c₂ (xStar ^ (γ - 1))]
    exact mul_lt_mul_of_pos_right hpow_lt hxStar_pos
  have hc₁_eq : c₁ = (1 - γ⁻¹) * xStar := by dsimp [xStar]; field_simp [h_one_sub.ne']
  exact ⟨hxStar_pos, lt_div_iff₀ h_one_sub |>.mpr (by nlinarith [inv_pos.mpr hγ_pos]), by linarith⟩

/-- **Strauss bootstrap lemma on connected real domains.**
Let `I ⊆ ℝ` be a connected set containing `0`, and let `M : ℝ → ℝ` be continuous and nonnegative
on `I`. Suppose `c₁ > 0`, `c₂ > 0`, `γ > 1`, `M 0 ≤ c₁`, `M t ≤ c₁ + c₂ * (M t) ^ γ` for all
`t ∈ I`, and the smallness condition `c₁ * c₂ ^ ((γ - 1)⁻¹) < (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)`
holds. Then `M t < c₁ / (1 - γ⁻¹)` for all `t ∈ I`. -/
theorem strauss_bootstrap {I : Set ℝ} (hI : IsConnected I) (h0 : (0 : ℝ) ∈ I)
    {M : ℝ → ℝ} (hM : ContinuousOn M I) (hM₀ : ∀ t ∈ I, 0 ≤ M t)
    {c₁ c₂ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 1 < γ)
    (hinit : M 0 ≤ c₁) (hineq : ∀ t ∈ I, M t ≤ c₁ + c₂ * (M t) ^ γ)
    (hthresh : c₁ * c₂ ^ ((γ - 1)⁻¹) < (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)) :
    ∀ t ∈ I, M t < c₁ / (1 - γ⁻¹) := by
  let xStar : ℝ := c₁ / (1 - γ⁻¹)
  obtain ⟨_, hc₁_lt, hcrit⟩ := strauss_threshold_eval hc₁ hc₂ hγ hthresh
  have hM_sub : Continuous fun t : I ↦ M t := continuousOn_iff_continuous_domRestrict.mp hM
  let S : Set I := {t : I | M t < xStar}
  have hS_eq : S = {t : I | M t ≤ xStar} := by
    ext t
    refine ⟨fun (h : M t < xStar) ↦ show M t ≤ xStar from h.le, fun (hle : M t ≤ xStar) ↦ ?_⟩
    have hrpow : (M t) ^ γ ≤ xStar ^ γ := Real.rpow_le_rpow (hM₀ t t.2) hle (by positivity)
    exact ((hineq t t.2).trans (by gcongr)).trans_lt hcrit
  have hS_closed : IsClosed S := by rw [hS_eq]; exact isClosed_Iic.preimage hM_sub
  have hpre : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI.isPreconnected
  have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, isOpen_Iio.preimage hM_sub⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨⟨0, h0⟩, hinit.trans_lt hc₁_lt⟩)
  exact fun t ht ↦ ((by rw [hS_univ]; trivial : (⟨t, ht⟩ : I) ∈ S) : M t < xStar)

/-- **Strauss bootstrap lemma on a compact interval `[0, T]`.** -/
theorem strauss_bootstrap_Icc {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ → ℝ} (hM : ContinuousOn M (Icc 0 T)) (hM₀ : ∀ t ∈ Icc 0 T, 0 ≤ M t)
    {c₁ c₂ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 1 < γ)
    (hinit : M 0 ≤ c₁) (hineq : ∀ t ∈ Icc 0 T, M t ≤ c₁ + c₂ * (M t) ^ γ)
    (hthresh : c₁ * c₂ ^ ((γ - 1)⁻¹) < (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)) :
    ∀ t ∈ Icc 0 T, M t < c₁ / (1 - γ⁻¹) :=
  strauss_bootstrap (isConnected_Icc hT) (left_mem_Icc.mpr hT) hM hM₀ hc₁ hc₂ hγ hinit hineq
    hthresh

/-- **Strauss bootstrap lemma on a half-open interval `[0, T)`.** -/
theorem strauss_bootstrap_Ico {T : ℝ} (hT : 0 < T)
    {M : ℝ → ℝ} (hM : ContinuousOn M (Ico 0 T)) (hM₀ : ∀ t ∈ Ico 0 T, 0 ≤ M t)
    {c₁ c₂ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 1 < γ)
    (hinit : M 0 ≤ c₁) (hineq : ∀ t ∈ Ico 0 T, M t ≤ c₁ + c₂ * (M t) ^ γ)
    (hthresh : c₁ * c₂ ^ ((γ - 1)⁻¹) < (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹)) :
    ∀ t ∈ Ico 0 T, M t < c₁ / (1 - γ⁻¹) :=
  strauss_bootstrap (isConnected_Ico hT) (left_mem_Ico.mpr hT) hM hM₀ hc₁ hc₂ hγ hinit hineq
    hthresh

end StraussBootstrap

/-! ### Section 4: Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive singular-weight witness for `PaperLib.ODE.bihari_lasalle_integrable`.**
On `[0, 1 / 4]`, with singular integrable weight `h s = s ^ (-1 / 2) / 2` (unbounded near `0`),
modulus `ω y = y ^ 2`, `k = 1`, `M = 1`, `r₀ = 1`, the function `g t = (1 - √t)⁻¹` satisfies
`g t = 1 + ∫ s in 0..t, h s * (g s) ^ 2` and achieves exact equality in
`PaperLib.ODE.bihari_lasalle_integrable` and
`PaperLib.ODE.le_bihariRightInverse_of_bihari_integrable`. -/
private theorem bihari_lasalle_integrable_singular_witness :
    let g : ℝ → ℝ := fun t ↦ (1 - Real.sqrt t)⁻¹
    let h : ℝ → ℝ := fun s ↦ s ^ (-(1 / 2 : ℝ)) / 2
    let ω : ℝ → ℝ := fun y ↦ y ^ 2
    ContinuousOn g (Icc 0 (1 / 4)) ∧ (∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 < g t) ∧
      IntervalIntegrable h volume 0 (1 / 4) ∧ (0 ≤ᵐ[volume.restrict (Ioc 0 (1 / 4))] h) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), g t = 1 + ∫ s in (0 : ℝ)..t, h s * ω (g s)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4),
        bihariPrimitive ω 1 (g t) = bihariPrimitive ω 1 1 + 1 * ∫ s in (0 : ℝ)..t, h s) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4),
        g t = bihariRightInverse ω 1 (bihariPrimitive ω 1 1 + 1 * ∫ s in (0 : ℝ)..t, h s)) := by
  intro g h ω
  have hsub_pos : ∀ s ∈ Icc (0 : ℝ) (1 / 4), 0 < 1 - Real.sqrt s := fun s hs ↦ by
    have hsqrt : Real.sqrt s ≤ 1 / 2 := (Real.sqrt_le_sqrt hs.2).trans_eq (by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two])
    linarith
  have hg_cont : ContinuousOn g (Icc 0 (1 / 4)) :=
    (continuousOn_const.sub Real.continuous_sqrt.continuousOn).inv₀ fun s hs ↦ (hsub_pos s hs).ne'
  have hg_pos : ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 < g t := fun t ht ↦ inv_pos.mpr (hsub_pos t ht)
  have hh_int : IntervalIntegrable h volume 0 (1 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))).div_const 2
  have hh_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 (1 / 4))] h := ae_restrict_of_forall_mem
    measurableSet_Ioc fun s hs ↦ div_nonneg (Real.rpow_nonneg hs.1.le _) zero_le_two
  have h_eq_int : ∀ t ∈ Icc (0 : ℝ) (1 / 4), g t = 1 + ∫ s in (0 : ℝ)..t, h s * ω (g s) := by
    intro t ht; rcases ht.1.eq_or_lt with rfl | _
    · simp [g]
    have hsub : Icc 0 t ⊆ Icc 0 (1 / 4) := Icc_subset_Icc_right ht.2
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt g (h s * ω (g s)) s := fun s hs ↦ by
      have hs_mem : s ∈ Icc (0 : ℝ) (1 / 4) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd1 : HasDerivAt (fun x ↦ 1 - Real.sqrt x) (-(2 * Real.sqrt s)⁻¹) s := by
        simpa [one_div] using (Real.hasDerivAt_sqrt hs.1.ne').const_sub 1
      refine (hd1.inv (hsub_pos s hs_mem).ne').congr_deriv ?_
      have hpow_neg : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
        rw [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow]
      dsimp only [h, ω, g]; rw [hpow_neg, neg_neg]
      field_simp [(Real.sqrt_pos.mpr hs.1).ne', (hsub_pos s hs_mem).ne']
    have hint_sub : IntervalIntegrable (fun s ↦ h s * ω (g s)) volume 0 t :=
      (hh_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num)]; exact hsub)).mul_continuousOn
        ((uIcc_of_le ht.1).symm ▸ ((hg_cont.mono hsub).pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hg_cont.mono hsub)
      hderiv hint_sub
    have hg0 : g 0 = 1 := by simp [g]
    linarith
  have h_prim_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      bihariPrimitive ω 1 (g t) = bihariPrimitive ω 1 1 + 1 * ∫ s in (0 : ℝ)..t, h s :=
    fun t ht ↦ by
    have hle_prim := bihari_lasalle_integrable hg_cont (fun s hs ↦ (hg_pos s hs).le) hh_int hh_nn
      one_pos zero_le_one one_pos (by fun_prop) (fun x hx y hy hxy ↦ pow_le_pow_left₀ hx hxy 2)
      (fun r hr ↦ sq_pos_of_pos hr) (fun s hs ↦ by rw [one_mul]; exact (h_eq_int s hs).le)
      ht (hg_pos t ht)
    have h_lhs_val : bihariPrimitive ω 1 (g t) = Real.sqrt t := by
      rw [bihariPrimitive_def]
      have h_ge : 1 ≤ g t := (one_le_inv₀ (hsub_pos t ht)).mpr (sub_le_self _ (Real.sqrt_nonneg _))
      have hint_inv : IntervalIntegrable (fun σ : ℝ ↦ (σ ^ 2)⁻¹) volume 1 (g t) :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le h_ge]
          exact (continuousOn_pow 2).inv₀ fun σ hσ ↦ pow_ne_zero 2 (zero_lt_one.trans_le hσ.1).ne')
      have hd_inv : ∀ σ ∈ Ioo 1 (g t), HasDerivAt (fun x : ℝ ↦ -x⁻¹) (σ ^ 2)⁻¹ σ := fun σ hσ ↦ by
        simpa [neg_neg, inv_pow] using (hasDerivAt_inv (zero_lt_one.trans hσ.1).ne').fun_neg
      have hc_inv : ContinuousOn (fun x : ℝ ↦ -x⁻¹) (Icc 1 (g t)) :=
        (continuousOn_id.inv₀ fun (σ : ℝ) (hσ : σ ∈ Icc 1 (g t)) ↦
          (zero_lt_one.trans_le hσ.1).ne').neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_ge hc_inv hd_inv hint_inv]
      simp only [g, inv_inv, inv_one]; ring
    have h_rhs_val : ∫ s in (0 : ℝ)..t, h s = Real.sqrt t := by
      simp only [h, intervalIntegral.integral_div]
      rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2))),
        Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
      have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hhalf]; ring
    refine le_antisymm hle_prim ?_
    rw [bihariPrimitive_self, zero_add, one_mul, h_lhs_val, h_rhs_val]
  refine ⟨hg_cont, hg_pos, hh_int, hh_nn, h_eq_int, h_prim_eq, fun t ht ↦ le_antisymm
    (le_bihariRightInverse_of_bihari_integrable hg_cont (fun s hs ↦ (hg_pos s hs).le) hh_int hh_nn
      one_pos zero_le_one one_pos (by fun_prop) (fun x hx y hy hxy ↦ pow_le_pow_left₀ hx hxy 2)
      (fun r hr ↦ sq_pos_of_pos hr) (fun s hs ↦ by rw [one_mul]; exact (h_eq_int s hs).le) ht
      ⟨g t, hg_pos t ht, h_prim_eq t ht⟩) (by
    rw [← h_prim_eq t ht, bihariRightInverse_bihariPrimitive one_pos (by fun_prop)
      (fun r hr ↦ sq_pos_of_pos hr) (hg_pos t ht)])⟩

/-- **Sharpness witness for `PaperLib.ODE.bihari_lasalle_integrable` (non-monotone `ω`).**
Dropping `MonotoneOn ω (Ici 0)` allows `ω y = max (10 - 16 * y) (1 / 4)` (continuous and strictly
positive everywhere), `g t = max (1 / 2) (3 * t - 1)`, `k = 1`, `h ≡ 1` on `[0, 1]` to satisfy all
other hypotheses while
`bihariPrimitive ω 1 (g 1) = 4 > 1 = bihariPrimitive ω 1 1 + ∫ s in 0..1, 1`. -/
theorem bihari_lasalle_integrable_counterexample_nonmonotone :
    let g : ℝ → ℝ := fun t ↦ max (1 / 2) (3 * t - 1)
    let h : ℝ → ℝ := fun _ ↦ 1
    let ω : ℝ → ℝ := fun y ↦ max (10 - 16 * y) (1 / 4)
    ContinuousOn g (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      IntervalIntegrable h volume 0 1 ∧ (0 ≤ᵐ[volume.restrict (Ioc 0 1)] h) ∧
      ContinuousOn ω (Ici 0) ∧ (∀ r > 0, 0 < ω r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 1 + 1 * ∫ s in (0 : ℝ)..t, h s * ω (g s)) ∧
      0 < g 1 ∧ bihariPrimitive ω 1 1 + 1 * ∫ s in (0 : ℝ)..1, h s < bihariPrimitive ω 1 (g 1) := by
  intro g h ω
  have hω_cont : Continuous ω :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  have hg_cont : Continuous g :=
    continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hω_pos : ∀ r, 0 < ω r := fun r ↦ lt_max_of_lt_right (by norm_num)
  have h_ineq : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 1 + 1 * ∫ s in (0 : ℝ)..t, h s * ω (g s) := fun t ht ↦ by
    rw [one_mul]; rcases le_or_gt t (1 / 2) with ht12 | ht12
    · have hg_val : g t = 1 / 2 := max_eq_left (by linarith)
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, h s * ω (g s) := intervalIntegral.integral_nonneg ht.1
        fun _ _ ↦ by dsimp [h]; rw [one_mul]; exact (hω_pos _).le
      linarith
    · have h_int_half : (1 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 2), h s * ω (g s) := by
        have hcongr : ∫ s in (0 : ℝ)..(1 / 2), h s * ω (g s) = ∫ _ in (0 : ℝ)..(1 / 2), (2 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
            dsimp [h, ω, g]; rw [max_eq_left (by linarith [hs.2] : 3 * s - 1 ≤ 1 / 2), one_mul]
            norm_num
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      have h_int_tail : 0 ≤ ∫ s in (1 / 2 : ℝ)..t, h s * ω (g s) := intervalIntegral.integral_nonneg
        ht12.le fun _ _ ↦ by dsimp [h]; rw [one_mul]; exact (hω_pos _).le
      have hint_ge : (1 : ℝ) ≤ ∫ s in (0 : ℝ)..t, h s * ω (g s) := by
        have hint_full : IntervalIntegrable (fun s ↦ h s * ω (g s)) volume 0 1 :=
          (continuousOn_const.mul (hω_cont.comp hg_cont).continuousOn).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_full.mono_set (by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right (by norm_num)))
          (hint_full.mono_set (by
            rw [uIcc_of_le ht12.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc (by norm_num) ht.2))]
        linarith
      have hg_le2 : g t ≤ 2 := max_le (by norm_num) (by linarith [ht.2])
      linarith
  have hg1 : g 1 = 2 := by norm_num [g]
  have h_prim : bihariPrimitive ω 1 2 = 4 := by
    rw [bihariPrimitive_def]
    have hcongr : ∫ σ in (1 : ℝ)..2, (ω σ)⁻¹ = ∫ _ in (1 : ℝ)..2, (4 : ℝ) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hσ
        dsimp [ω]; rw [max_eq_right (by linarith [hσ.1] : 10 - 16 * σ ≤ 1 / 4)]; norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  refine ⟨hg_cont.continuousOn, fun _ _ ↦ le_trans (by norm_num) (le_max_left _ _),
    intervalIntegrable_const, ae_of_all _ (fun _ ↦ zero_le_one), hω_cont.continuousOn,
    fun r _ ↦ hω_pos r, h_ineq, by rw [hg1]; norm_num, ?_⟩
  rw [hg1, h_prim, bihariPrimitive_self]
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, zero_add]; norm_num

/-- **Positive non-vacuity witness for `PaperLib.ODE.strauss_bootstrap`.**
For `γ = 2`, `c₁ = 1 / 5`, `c₂ = 1`, and `M t = 1 / 5 + t / 25` on `[0, 1]`, all bootstrap
hypotheses hold and `PaperLib.ODE.strauss_bootstrap_Icc` yields `M t < 2 / 5` on `[0, 1]`. -/
private theorem strauss_bootstrap_witness :
    let M : ℝ → ℝ := fun t ↦ 1 / 5 + t / 25
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ M t) ∧ M 0 ≤ 1 / 5 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, M t ≤ 1 / 5 + 1 * (M t) ^ (2 : ℝ)) ∧
      (1 / 5 : ℝ) * (1 : ℝ) ^ (((2 : ℝ) - 1)⁻¹) <
        (1 - (2 : ℝ)⁻¹) * (2 : ℝ) ^ (-((2 : ℝ) - 1)⁻¹) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M t < (1 / 5 : ℝ) / (1 - (2 : ℝ)⁻¹) := by
  intro M
  have hM_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ M t := fun t ht ↦ by dsimp [M]; linarith [ht.1]
  have hinit : M 0 ≤ 1 / 5 := by norm_num [M]
  have hineq : ∀ t ∈ Icc (0 : ℝ) 1, M t ≤ 1 / 5 + 1 * (M t) ^ (2 : ℝ) := fun t ht ↦ by
    dsimp [M]; rw [Real.rpow_two]; nlinarith [ht.1, ht.2]
  have hthresh : (1 / 5 : ℝ) * (1 : ℝ) ^ (((2 : ℝ) - 1)⁻¹) <
      (1 - (2 : ℝ)⁻¹) * (2 : ℝ) ^ (-((2 : ℝ) - 1)⁻¹) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, inv_one, Real.rpow_one, Real.rpow_neg_one]; norm_num
  exact ⟨hM_nn, hinit, hineq, hthresh, strauss_bootstrap_Icc zero_le_one (by fun_prop) hM_nn
    (by norm_num) one_pos one_lt_two hinit hineq hthresh⟩

/-- **Sharpness of the Strauss bootstrap threshold constant.**
When strict threshold inequality `<` is weakened to equality `=`, here at `γ = 2`, `c₂ = 1`,
`c₁ = 1 / 4 = (1 - 2⁻¹) * 2 ^ (-(2 - 1)⁻¹)`, the function `M t = 1 / 4 + t` on `[0, 1]`
satisfies every other hypothesis of `PaperLib.ODE.strauss_bootstrap`, yet
`M 1 = 5 / 4 > 1 / 2 = c₁ / (1 - 2⁻¹)`. -/
theorem strauss_bootstrap_sharpness_at_threshold :
    let M : ℝ → ℝ := fun t ↦ 1 / 4 + t
    let c₁ : ℝ := 1 / 4
    let c₂ : ℝ := 1
    let γ : ℝ := 2
    ContinuousOn M (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ M t) ∧ M 0 ≤ c₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, M t ≤ c₁ + c₂ * (M t) ^ γ) ∧
      c₁ * c₂ ^ ((γ - 1)⁻¹) = (1 - γ⁻¹) * γ ^ (-(γ - 1)⁻¹) ∧ c₁ / (1 - γ⁻¹) < M 1 := by
  intro M c₁ c₂ γ
  refine ⟨by fun_prop, fun t ht ↦ by dsimp [M]; linarith [ht.1], by norm_num [M, c₁],
    fun t _ ↦ ?_, ?_, ?_⟩
  · dsimp [M, c₁, c₂, γ]; rw [Real.rpow_two]; nlinarith [sq_nonneg (1 / 4 + t - 1 / 2)]
  · dsimp [c₁, c₂, γ]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, inv_one, Real.rpow_one, Real.rpow_neg_one]; norm_num
  · dsimp [M, c₁, γ]; norm_num

end Witnesses
end PaperLib.ODE
end

