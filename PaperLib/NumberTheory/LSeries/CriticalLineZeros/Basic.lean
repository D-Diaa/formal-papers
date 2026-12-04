module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.MellinInversion
public import TauCeti.Analysis.Complex.FiniteOrder

import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Critical-Line Zero Counting, Stirling Strip Bounds, Cahen–Mellin, and Contour Shifting

This module provides reusable analytic infrastructure for counting zeros (and odd-order zeros)
along vertical lines, together with the core complex-analytic tools used in
Hardy/Selberg/Siegel-type critical-line zero arguments:

1. **Critical-line zero counting and sign-change criteria**:
   `PaperLib.CriticalLineZeros.criticalOddZeroSet`, `PaperLib.CriticalLineZeros.criticalZeroSet`,
   `PaperLib.CriticalLineZeros.criticalOddZeroCount`, and
   `PaperLib.CriticalLineZeros.criticalZeroCount`, with finiteness for entire
   non-identically-zero functions, monotonicity in `T`, invariance under nonvanishing analytic
   multipliers, real-analytic sign-change / odd-order zero equivalences, integration without sign
   cancellation on odd-zero-free intervals, and disjoint-interval counting.
2. **Complex Stirling vertical-strip bounds**:
   uniform upper bounds for `‖Complex.Gamma s‖` on vertical strips
   (`exists_norm_Gamma_le_on_strip`), explicit lower bounds on vertical lines
   (`exists_norm_Gamma_ge_on_line`), and polynomial-order bounds for ratios
   `Complex.Gamma (κ - s) / Complex.Gamma s` (`exists_norm_Gamma_ratio_le`), proved from
   `TauCeti.abs_log_norm_Gamma_sub_stirling_le`.
3. **Complex Cahen–Mellin integral**:
   integrability (`integrable_Gamma_mul_cpow_neg`) and the exact identity
   `(1 / (2 * π)) * ∫ t : ℝ, Γ(c + it) z^{-(c + it)} dt = exp (-z)` for `c > 0` and
   `Re z > 0` (`cahen_mellin_complex`), proved via `Complex.integral_cpow_neg_mul_Gamma` and
   analytic continuation from the positive real axis.
4. **Phragmén–Lindelöf vertical-strip convexity and vertical contour shifting**:
   sharp interpolated convexity bounds (`phragmen_lindelof_convexity_interp`,
   `phragmen_lindelof_convexity`) for finite-order functions on vertical strips, and Cauchy–Goursat
   vertical contour shifting (`vertical_integral_eq_of_decay`).

## Main declarations

- `PaperLib.CriticalLineZeros.criticalOddZeroSet`, `PaperLib.CriticalLineZeros.criticalZeroSet`,
  `PaperLib.CriticalLineZeros.criticalOddZeroCount`, `PaperLib.CriticalLineZeros.criticalZeroCount`
- `PaperLib.CriticalLineZeros.criticalOddZeroCount_le_criticalZeroCount`,
  `PaperLib.CriticalLineZeros.criticalOddZeroCount_eq_of_mul`,
  `PaperLib.CriticalLineZeros.criticalZeroCount_eq_of_mul`
- `PaperLib.CriticalLineZeros.exists_odd_analyticOrderNatAt_of_sign_change`,
  `PaperLib.CriticalLineZeros.nonneg_or_nonpos_of_no_odd_zero`,
  `PaperLib.CriticalLineZeros.abs_intervalIntegral_mul_eq_of_no_odd_zero`,
  `PaperLib.CriticalLineZeros.sign_change_of_odd_analyticOrderNatAt`,
  `PaperLib.CriticalLineZeros.card_le_criticalOddZeroCount_of_pairwise_disjoint`
- `PaperLib.CriticalLineZeros.exists_norm_Gamma_le_on_strip`,
  `PaperLib.CriticalLineZeros.exists_norm_Gamma_ge_on_line`,
  `PaperLib.CriticalLineZeros.exists_norm_Gamma_ratio_le`
- `PaperLib.CriticalLineZeros.integrable_Gamma_mul_cpow_neg`,
  `PaperLib.CriticalLineZeros.cahen_mellin_complex`
- `PaperLib.CriticalLineZeros.phragmen_lindelof_convexity_interp`,
  `PaperLib.CriticalLineZeros.phragmen_lindelof_convexity`,
  `PaperLib.CriticalLineZeros.vertical_integral_eq_of_decay`
-/

public section

open Bornology Complex Filter MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.CriticalLineZeros

/-! ### 1. Critical-line zero sets, counts, multiplier invariance, and sign changes -/

/-- The set of ordinates `t ∈ [0, T]` at which `F (σ + t * I)` vanishes to odd analytic order. -/
@[expose] def criticalOddZeroSet (F : ℂ → ℂ) (σ T : ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))}

/-- The set of ordinates `t ∈ [0, T]` at which `F (σ + t * I) = 0`. -/
@[expose] def criticalZeroSet (F : ℂ → ℂ) (σ T : ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ F ((σ : ℂ) + (t : ℂ) * I) = 0}

/-- The number of ordinates `t ∈ [0, T]` at which `F (σ + t * I)` has an odd-order zero. -/
@[expose] noncomputable def criticalOddZeroCount (F : ℂ → ℂ) (σ T : ℝ) : ℕ :=
  (criticalOddZeroSet F σ T).ncard

/-- The number of ordinates `t ∈ [0, T]` at which `F (σ + t * I) = 0`. -/
@[expose] noncomputable def criticalZeroCount (F : ℂ → ℂ) (σ T : ℝ) : ℕ :=
  (criticalZeroSet F σ T).ncard

/-- Definitional expansion of `criticalOddZeroSet`. -/
theorem criticalOddZeroSet_def (F : ℂ → ℂ) (σ T : ℝ) :
    criticalOddZeroSet F σ T =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))} := rfl

/-- Definitional expansion of `criticalZeroSet`. -/
theorem criticalZeroSet_def (F : ℂ → ℂ) (σ T : ℝ) :
    criticalZeroSet F σ T =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ F ((σ : ℂ) + (t : ℂ) * I) = 0} := rfl

/-- Definitional expansion of `criticalOddZeroCount`. -/
theorem criticalOddZeroCount_def (F : ℂ → ℂ) (σ T : ℝ) :
    criticalOddZeroCount F σ T = (criticalOddZeroSet F σ T).ncard := rfl

/-- Definitional expansion of `criticalZeroCount`. -/
theorem criticalZeroCount_def (F : ℂ → ℂ) (σ T : ℝ) :
    criticalZeroCount F σ T = (criticalZeroSet F σ T).ncard := rfl

@[grind =]
theorem mem_criticalOddZeroSet_iff {F : ℂ → ℂ} {σ T t : ℝ} :
    t ∈ criticalOddZeroSet F σ T ↔
      0 ≤ t ∧ t ≤ T ∧ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I)) :=
  Iff.rfl

@[grind =]
theorem mem_criticalZeroSet_iff {F : ℂ → ℂ} {σ T t : ℝ} :
    t ∈ criticalZeroSet F σ T ↔ 0 ≤ t ∧ t ≤ T ∧ F ((σ : ℂ) + (t : ℂ) * I) = 0 :=
  Iff.rfl

/-- Every odd-order zero on `Re s = σ` is in particular a zero. -/
theorem criticalOddZeroSet_subset_criticalZeroSet (F : ℂ → ℂ) (σ T : ℝ) :
    criticalOddZeroSet F σ T ⊆ criticalZeroSet F σ T := by
  intro t ht
  refine ⟨ht.1, ht.2.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
  intro h0
  rw [mem_criticalOddZeroSet_iff, h0] at ht
  exact Nat.not_odd_zero ht.2.2

/-- Monotonicity of `criticalOddZeroSet` in the upper height `T`. -/
theorem criticalOddZeroSet_mono (F : ℂ → ℂ) (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    criticalOddZeroSet F σ T₁ ⊆ criticalOddZeroSet F σ T₂ :=
  fun _ ht ↦ ⟨ht.1, ht.2.1.trans hT, ht.2.2⟩

/-- Monotonicity of `criticalZeroSet` in the upper height `T`. -/
theorem criticalZeroSet_mono (F : ℂ → ℂ) (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    criticalZeroSet F σ T₁ ⊆ criticalZeroSet F σ T₂ :=
  fun _ ht ↦ ⟨ht.1, ht.2.1.trans hT, ht.2.2⟩

/-- For an entire function not identically zero, `criticalZeroSet F σ T` is finite. -/
theorem criticalZeroSet_finite {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (σ T : ℝ) : (criticalZeroSet F σ T).Finite := by
  obtain ⟨s, hs⟩ := hne
  let γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * I
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    have him := congrArg Complex.im h
    simpa [γ] using him
  have hK : IsCompact (γ '' Set.Icc 0 T) := isCompact_Icc.image (by fun_prop)
  have hFan : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have hfin := hFan.finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_univ (Set.mem_univ s) hs hK (Set.subset_univ _)
  refine (hfin.preimage (hγ_inj.injOn.mono (Set.subset_univ _))).subset fun t ht ↦ ?_
  exact ⟨Set.mem_image_of_mem γ ⟨ht.1, ht.2.1⟩, ht.2.2⟩

/-- For an entire function not identically zero, `criticalOddZeroSet F σ T` is finite. -/
theorem criticalOddZeroSet_finite {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (σ T : ℝ) : (criticalOddZeroSet F σ T).Finite :=
  (criticalZeroSet_finite hF hne σ T).subset (criticalOddZeroSet_subset_criticalZeroSet F σ T)

/-- For an entire function not identically zero, the odd-order zero count is at most the total
zero count. -/
theorem criticalOddZeroCount_le_criticalZeroCount {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : ∃ s, F s ≠ 0) (σ T : ℝ) :
    criticalOddZeroCount F σ T ≤ criticalZeroCount F σ T :=
  Set.ncard_le_ncard (criticalOddZeroSet_subset_criticalZeroSet F σ T)
    (criticalZeroSet_finite hF hne σ T)

/-- Monotonicity of `criticalOddZeroCount` in `T` for entire non-identically-zero functions. -/
theorem criticalOddZeroCount_mono {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    criticalOddZeroCount F σ T₁ ≤ criticalOddZeroCount F σ T₂ :=
  Set.ncard_le_ncard (criticalOddZeroSet_mono F σ hT) (criticalOddZeroSet_finite hF hne σ T₂)

/-- Monotonicity of `criticalZeroCount` in `T` for entire non-identically-zero functions. -/
theorem criticalZeroCount_mono {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    criticalZeroCount F σ T₁ ≤ criticalZeroCount F σ T₂ :=
  Set.ncard_le_ncard (criticalZeroSet_mono F σ hT) (criticalZeroSet_finite hF hne σ T₂)

/-- Multiplying by a function analytic and nonzero at `z` preserves `analyticOrderNatAt`. -/
theorem analyticOrderNatAt_mul_eq_of_ne_zero {F G h : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hh : AnalyticAt ℂ h z) (hhz : h z ≠ 0)
    (hG : ∀ w, G w = h w * F w) :
    analyticOrderNatAt G z = analyticOrderNatAt F z := by
  have hGeq : G = h * F := funext hG
  have hh0 : analyticOrderAt h z = 0 := hh.analyticOrderAt_eq_zero.mpr hhz
  rw [analyticOrderNatAt, analyticOrderNatAt, hGeq, analyticOrderAt_mul hh hF, hh0, zero_add]

/-- On `Re s = σ`, multiplying an entire function `F` by an analytic nonvanishing factor `h`
preserves `analyticOrderNatAt` at every point `σ + t * I`. -/
theorem analyticOrderNatAt_eq_of_mul_on_line {F G h : ℂ → ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hh : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ})
    (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0) (hG : ∀ s, G s = h s * F s) (t : ℝ) :
    analyticOrderNatAt G ((σ : ℂ) + (t : ℂ) * I) =
      analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I) :=
  analyticOrderNatAt_mul_eq_of_ne_zero (hF.analyticAt _)
    (hh _ (by simp)) (hh_ne _ (by simp)) hG

/-- Multiplying an entire function by a factor analytic and nonvanishing on `{s | s.re = σ}`
preserves `criticalOddZeroSet`. -/
theorem criticalOddZeroSet_eq_of_mul {F G h : ℂ → ℂ} {σ T : ℝ}
    (hF : Differentiable ℂ F) (hh : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ})
    (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0) (hG : ∀ s, G s = h s * F s) :
    criticalOddZeroSet G σ T = criticalOddZeroSet F σ T := by
  ext t
  simp only [mem_criticalOddZeroSet_iff,
    analyticOrderNatAt_eq_of_mul_on_line hF hh hh_ne hG t]

/-- Multiplying by a factor nonvanishing on `{s | s.re = σ}` preserves `criticalZeroSet`. -/
theorem criticalZeroSet_eq_of_mul {F G h : ℂ → ℂ} {σ T : ℝ}
    (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0) (hG : ∀ s, G s = h s * F s) :
    criticalZeroSet G σ T = criticalZeroSet F σ T := by
  ext t
  have hne : h ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := hh_ne _ (by simp)
  simp only [mem_criticalZeroSet_iff, hG, mul_eq_zero, hne, false_or]

/-- Multiplying an entire function by a factor analytic and nonvanishing on `{s | s.re = σ}`
preserves `criticalOddZeroCount`. -/
theorem criticalOddZeroCount_eq_of_mul {F G h : ℂ → ℂ} {σ T : ℝ}
    (hF : Differentiable ℂ F) (hh : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ})
    (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0) (hG : ∀ s, G s = h s * F s) :
    criticalOddZeroCount G σ T = criticalOddZeroCount F σ T := by
  rw [criticalOddZeroCount_def, criticalOddZeroCount_def,
    criticalOddZeroSet_eq_of_mul hF hh hh_ne hG]

/-- Multiplying by a factor nonvanishing on `{s | s.re = σ}` preserves `criticalZeroCount`. -/
theorem criticalZeroCount_eq_of_mul {F G h : ℂ → ℂ} {σ T : ℝ}
    (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0) (hG : ∀ s, G s = h s * F s) :
    criticalZeroCount G σ T = criticalZeroCount F σ T := by
  rw [criticalZeroCount_def, criticalZeroCount_def, criticalZeroSet_eq_of_mul hh_ne hG]

/-- Local normal form of a real-valued restriction `g` of an entire non-identically-zero function
`F` along `Re s = σ`: near `t₀`, `g t = (t - t₀) ^ n * w t` where
`n = analyticOrderNatAt F (σ + t₀ * I)` and `w` is continuous at `t₀` with `w t₀ ≠ 0`. -/
private lemma exists_local_factor_real_restriction {F : ℂ → ℂ} {g : ℝ → ℝ} {c : ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I)) (t₀ : ℝ) :
    ∃ w : ℝ → ℝ, ContinuousAt w t₀ ∧ w t₀ ≠ 0 ∧
      ∀ᶠ t in 𝓝 t₀,
        g t = (t - t₀) ^ analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I) * w t := by
  obtain ⟨s, hs⟩ := hne
  let z₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
  let n : ℕ := analyticOrderNatAt F z₀
  have hFan : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have htop : analyticOrderAt F z₀ ≠ ⊤ :=
    hFan.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ z₀)
      (by simp [(hF.analyticAt s).analyticOrderAt_eq_zero.2 hs])
  obtain ⟨u, hu, hu0, hFu⟩ :=
    (hF.analyticAt z₀).analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt htop).symm
  let γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * I
  have hγ_cont : Continuous γ := by fun_prop
  let v : ℝ → ℂ := fun t ↦ I ^ n * u (γ t) / c
  have hu_at : ContinuousAt u (γ t₀) := hu.continuousAt
  have hcomp_cont : ContinuousAt (fun t : ℝ ↦ u (γ t)) t₀ :=
    hu_at.comp (hγ_cont.continuousAt (x := t₀))
  have hv_cont : ContinuousAt v t₀ := (continuousAt_const.mul hcomp_cont).div_const c
  have hv0 : v t₀ ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ I_ne_zero) hu0) hc
  have hfeq : ∀ᶠ t in 𝓝 t₀, (g t : ℂ) = (((t - t₀) ^ n : ℝ) : ℂ) * v t := by
    filter_upwards [(hγ_cont.continuousAt.tendsto).eventually hFu] with t ht
    have hsub : γ t - z₀ = ((t - t₀ : ℝ) : ℂ) * I := by
      simp only [γ, z₀, ofReal_sub]; ring
    have hmul : c * (g t : ℂ) = c * ((((t - t₀) ^ n : ℝ) : ℂ) * v t) := by
      calc c * (g t : ℂ) = F (γ t) := hg t
        _ = (γ t - z₀) ^ n • u (γ t) := ht
        _ = ((t - t₀ : ℝ) : ℂ) ^ n * (I ^ n * u (γ t)) := by
            rw [hsub, mul_pow, smul_eq_mul]; ring
        _ = c * ((((t - t₀) ^ n : ℝ) : ℂ) * v t) := by
            dsimp [v]; push_cast; field_simp
    exact mul_left_cancel₀ hc hmul
  have hv_real : ∀ᶠ t in 𝓝[≠] t₀, (v t).im = 0 := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hfeq] with t ht hne_t
    have hne0 : (t - t₀) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne_t)
    have him := congrArg Complex.im ht
    simp only [ofReal_im, mul_im, ofReal_re, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him.symm).resolve_left hne0
  have hv0_im : (v t₀).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.continuousAt.comp hv_cont).tendsto.mono_left
      nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hv_real.mono fun _ h ↦ h.symm))
  refine ⟨fun t ↦ (v t).re, Complex.continuous_re.continuousAt.comp hv_cont,
    fun hre ↦ hv0 (Complex.ext hre hv0_im), ?_⟩
  filter_upwards [hfeq] with t ht
  have hre := congrArg Complex.re ht
  simp only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at hre
  exact hre

/-- Continuity of a real-valued restriction `g` of an entire function `F` along `Re s = σ`. -/
private lemma continuous_real_restriction {F : ℂ → ℂ} {g : ℝ → ℝ} {c : ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I)) : Continuous g := by
  have hcomp : Continuous (fun t : ℝ ↦ (g t : ℂ)) := by
    have heq : (fun t : ℝ ↦ (g t : ℂ)) = fun t : ℝ ↦ c⁻¹ * F ((σ : ℂ) + (t : ℂ) * I) := by
      ext t; rw [← hg t, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [heq]
    exact continuous_const.mul (hF.continuous.comp (by fun_prop))
  exact (Complex.continuous_re.comp hcomp).congr fun _ ↦ by simp

/-- Openness of the set of points in `(a, b)` where a continuous function is locally positive
on a punctured neighborhood. -/
private lemma isOpen_eventually_pos_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IsOpen {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < f t} := by
  refine isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦ ?_
  obtain ⟨U, hUf, hU_open, ht₀U⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht₀.2)
  refine mem_of_superset (inter_mem (isOpen_Ioo.mem_nhds ht₀.1) (hU_open.mem_nhds ht₀U))
    fun t₁ ht₁ ↦ ⟨ht₁.1, ?_⟩
  rcases eq_or_ne t₁ t₀ with rfl | h10
  · exact ht₀.2
  · exact (hf.continuousAt.eventually (lt_mem_nhds (hUf t₁ ht₁.2 h10))).filter_mono
      nhdsWithin_le_nhds

/-- If `F (σ + t * I)` has no odd-order zero on `(a, b)`, then `g` has constant non-strict sign
on `(a, b)`: either `∀ t ∈ Ioo a b, 0 ≤ g t` or `∀ t ∈ Ioo a b, g t ≤ 0`. -/
theorem nonneg_or_nonpos_of_no_odd_zero {F : ℂ → ℂ} {g : ℝ → ℝ} {c : ℂ} {σ a b : ℝ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I))
    (hno : ∀ t ∈ Set.Ioo a b, ¬ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))) :
    (∀ t ∈ Set.Ioo a b, 0 ≤ g t) ∨ (∀ t ∈ Set.Ioo a b, g t ≤ 0) := by
  by_cases hab : a < b
  · have hg_cont : Continuous g := continuous_real_restriction hF hc hg
    let Upos : Set ℝ := {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < g t}
    let Uneg : Set ℝ := {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < (-g) t}
    have hdisj : Disjoint Upos Uneg := Set.disjoint_iff.mpr fun t₀ ⟨h1, h2⟩ ↦ by
      have : (𝓝[≠] t₀).NeBot := inferInstance
      obtain ⟨t, ht1, ht2⟩ := (h1.2.and h2.2).exists
      have hneg : g t < 0 := by simpa using ht2
      linarith
    have hcov : Set.Ioo a b ⊆ Upos ∪ Uneg := fun t₀ ht₀ ↦ by
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (hno t₀ ht₀)
      obtain ⟨w, hw_cont, hw0, hgw⟩ := exists_local_factor_real_restriction hF hne hc hg t₀
      have hpow_pos : ∀ {t : ℝ}, t ≠ t₀ →
          0 < (t - t₀) ^ analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I) := fun hne_t ↦ by
        rw [hk, ← two_mul, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_t)) k
      rcases lt_or_gt_of_ne hw0 with hw_neg | hw_pos
      · right; refine ⟨ht₀, eventually_nhdsWithin_iff.mpr ?_⟩
        filter_upwards [hgw, hw_cont.eventually (gt_mem_nhds hw_neg)] with t hgt hwt hne_t
        simp only [Pi.neg_apply, hgt]; linarith [mul_neg_of_pos_of_neg (hpow_pos hne_t) hwt]
      · left; refine ⟨ht₀, eventually_nhdsWithin_iff.mpr ?_⟩
        filter_upwards [hgw, hw_cont.eventually (lt_mem_nhds hw_pos)] with t hgt hwt hne_t
        rw [hgt]; exact mul_pos (hpow_pos hne_t) hwt
    rcases isPreconnected_Ioo.subset_or_subset (isOpen_eventually_pos_on_Ioo hg_cont a b)
        (isOpen_eventually_pos_on_Ioo hg_cont.neg a b) hdisj hcov with hsub | hsub
    · left; intro t₀ ht₀
      have : (𝓝[≠] t₀).NeBot := inferInstance
      exact ge_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hsub ht₀).2.mono fun _ h ↦ h.le)
    · right; intro t₀ ht₀
      have : (𝓝[≠] t₀).NeBot := inferInstance
      have hle : 0 ≤ -g t₀ := ge_of_tendsto
        (hg_cont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hsub ht₀).2.mono fun _ h ↦ h.le)
      linarith
  · left; intro t ht; exact absurd (ht.1.trans ht.2) hab

/-- If `g` changes sign on `(a, b)` (i.e. `g t₁ * g t₂ < 0` for some `t₁, t₂ ∈ Ioo a b`), then
`F (σ + t * I)` has an odd-order zero in `Ioo a b`. -/
theorem exists_odd_analyticOrderNatAt_of_sign_change {F : ℂ → ℂ} {g : ℝ → ℝ} {c : ℂ}
    {σ a b : ℝ} (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I))
    (hchg : ∃ t₁ ∈ Set.Ioo a b, ∃ t₂ ∈ Set.Ioo a b, g t₁ * g t₂ < 0) :
    ∃ t₀ ∈ Set.Ioo a b, Odd (analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I)) := by
  by_contra hno
  have hno' : ∀ t ∈ Set.Ioo a b, ¬ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I)) :=
    fun t ht hodd ↦ hno ⟨t, ht, hodd⟩
  obtain ⟨t₁, ht₁, t₂, ht₂, _⟩ := hchg
  rcases nonneg_or_nonpos_of_no_odd_zero hF hne hc hg hno' with hpos | hneg
  · linarith [mul_nonneg (hpos t₁ ht₁) (hpos t₂ ht₂)]
  · linarith [mul_nonneg_of_nonpos_of_nonpos (hneg t₁ ht₁) (hneg t₂ ht₂)]

/-- If `F (σ + t * I)` has no odd-order zero on `(a, b)` and `a ≤ b`, then for any nonnegative
weight `w`, `|∫ t in a..b, w t * g t| = ∫ t in a..b, w t * |g t|`. -/
theorem abs_intervalIntegral_mul_eq_of_no_odd_zero {F : ℂ → ℂ} {g w : ℝ → ℝ} {c : ℂ}
    {σ a b : ℝ} (hab : a ≤ b) (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I))
    (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hno : ∀ t ∈ Set.Ioo a b, ¬ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))) :
    |∫ t in a..b, w t * g t| = ∫ t in a..b, w t * |g t| := by
  have hg_cont : Continuous g := continuous_real_restriction hF hc hg
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hnn : 0 ≤ ∫ t in a..b, w t * |g t| :=
    intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg (hw_nn t ht) (abs_nonneg _)
  rcases nonneg_or_nonpos_of_no_odd_zero hF hne hc hg hno with hpos | hneg
  · have hcongr : Set.EqOn (fun t ↦ w t * g t) (fun t ↦ w t * |g t|) (Set.uIcc a b) := fun t ht ↦ by
      have hpos_cc := (closure_Ioo hlt.ne ▸
        (isClosed_Ici.preimage hg_cont).closure_subset_iff.mpr hpos) (Set.uIcc_of_le hab ▸ ht)
      exact congrArg (w t * ·) (abs_of_nonneg hpos_cc).symm
    rw [intervalIntegral.integral_congr hcongr, abs_of_nonneg hnn]
  · have hcongr : Set.EqOn (fun t ↦ -(w t * g t)) (fun t ↦ w t * |g t|) (Set.uIcc a b) :=
      fun t ht ↦ by
        have hneg_cc := (closure_Ioo hlt.ne ▸
          (isClosed_Iic.preimage hg_cont).closure_subset_iff.mpr hneg) (Set.uIcc_of_le hab ▸ ht)
        dsimp only; rw [abs_of_nonpos hneg_cc, mul_neg]
    rw [← abs_neg, ← intervalIntegral.integral_neg, intervalIntegral.integral_congr hcongr,
      abs_of_nonneg hnn]

/-- If `F (σ + t * I)` has an odd-order zero at `t₀`, then its real restriction `g` changes sign
across `t₀` in every open interval `(a, b)` containing `t₀`. -/
theorem sign_change_of_odd_analyticOrderNatAt {F : ℂ → ℂ} {g : ℝ → ℝ} {c : ℂ} {σ t₀ : ℝ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) (hc : c ≠ 0)
    (hg : ∀ t : ℝ, c * (g t : ℂ) = F ((σ : ℂ) + (t : ℂ) * I))
    (hodd : Odd (analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I)))
    {a b : ℝ} (ha : a < t₀) (hb : t₀ < b) :
    ∃ t₁ ∈ Set.Ioo a t₀, ∃ t₂ ∈ Set.Ioo t₀ b, g t₁ * g t₂ < 0 := by
  obtain ⟨w, hw_cont, hw0, hgw⟩ := exists_local_factor_real_restriction hF hne hc hg t₀
  let n := analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I)
  have hprod : ∀ᶠ t in 𝓝 t₀, 0 < w t₀ * w t :=
    (continuousAt_const.mul hw_cont).eventually (lt_mem_nhds (mul_self_pos.mpr hw0))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hgw.and hprod)
  let δ : ℝ := min (ε / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr ha)) (half_pos (sub_pos.mpr hb)))
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_lt_a : δ < t₀ - a :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr ha)))
  have hδ_lt_b : δ < b - t₀ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hb)))
  obtain ⟨hg1, hw1⟩ := hball (by rw [Metric.mem_ball, Real.dist_eq]; simpa [abs_of_pos hδ] :
    t₀ - δ ∈ Metric.ball t₀ ε)
  obtain ⟨hg2, hw2⟩ := hball (by rw [Metric.mem_ball, Real.dist_eq]; simpa [abs_of_pos hδ] :
    t₀ + δ ∈ Metric.ball t₀ ε)
  refine ⟨t₀ - δ, ⟨by linarith, by linarith⟩, t₀ + δ, ⟨by linarith, by linarith⟩, ?_⟩
  have hww : 0 < w (t₀ - δ) * w (t₀ + δ) := pos_of_mul_pos_right
    ((show w t₀ ^ 2 * (w (t₀ - δ) * w (t₀ + δ)) = (w t₀ * w (t₀ - δ)) * (w t₀ * w (t₀ + δ)) by
      ring).symm ▸ mul_pos hw1 hw2) (sq_pos_of_ne_zero hw0).le
  have hpow : (t₀ - δ - t₀) ^ n * (t₀ + δ - t₀) ^ n = -(δ ^ (2 * n)) := by
    rw [show t₀ - δ - t₀ = -δ by ring, show t₀ + δ - t₀ = δ by ring,
      hodd.neg_pow, neg_mul, ← pow_add, two_mul]
  rw [hg1, hg2, show ((t₀ - δ - t₀) ^ n * w (t₀ - δ)) * ((t₀ + δ - t₀) ^ n * w (t₀ + δ)) =
    ((t₀ - δ - t₀) ^ n * (t₀ + δ - t₀) ^ n) * (w (t₀ - δ) * w (t₀ + δ)) by ring, hpow]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hδ _)) hww

/-- If `m` pairwise disjoint open intervals `(a j, b j) ⊆ (0, T)` each contain an odd-order zero
of `F (σ + t * I)`, then `m ≤ criticalOddZeroCount F σ T`. -/
theorem card_le_criticalOddZeroCount_of_pairwise_disjoint {F : ℂ → ℂ} {σ T : ℝ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) {m : ℕ} {a b : Fin m → ℝ}
    (hsub : ∀ j, Set.Ioo (a j) (b j) ⊆ Set.Ioo 0 T)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))))
    (hodd : ∀ j, ∃ t ∈ Set.Ioo (a j) (b j),
      Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))) :
    m ≤ criticalOddZeroCount F σ T := by
  classical
  choose t ht_mem ht_odd using hodd
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne_ij
    exact (hdisj hne_ij).le_bot ⟨ht_mem i, hij ▸ ht_mem j⟩
  have hrange_sub : Set.range t ⊆ criticalOddZeroSet F σ T := by
    rintro _ ⟨j, rfl⟩
    have h0T := hsub j (ht_mem j)
    exact ⟨h0T.1.le, h0T.2.le, ht_odd j⟩
  have hle := Set.ncard_le_ncard hrange_sub (criticalOddZeroSet_finite hF hne σ T)
  simpa [criticalOddZeroCount_def, Set.ncard_range_of_injective ht_inj] using hle

/-! ### 2. Complex Stirling vertical-strip bounds -/

/-- Asymptotic Stirling estimate for `Real.log ‖Complex.Gamma s‖` on a bounded-real-part strip
`|s.re| ≤ M` at large height `|s.im| ≥ T₀`. -/
private lemma exists_abs_log_norm_Gamma_sub_asymp_le (M : ℝ) (hM : 0 ≤ M) :
    ∃ K > 0, ∃ T₀ ≥ 1, ∀ s : ℂ, |s.re| ≤ M → T₀ ≤ |s.im| →
      abs (Real.log ‖Complex.Gamma s‖ -
        ((s.re - 1 / 2) * Real.log |s.im| - (Real.pi / 2) * |s.im| +
          Real.log (2 * Real.pi) / 2)) ≤ K / |s.im| := by
  let K : ℝ := 16 + (M + 1 / 2) * (M ^ 2 / 2) + (Real.pi / 2) ^ 3 * M ^ 2 / 6 + M ^ 2 / 2
  let T₀ : ℝ := max 1 (2 * M + 2)
  refine ⟨K, by dsimp [K]; positivity, T₀, le_max_left _ _, fun s hsre hsim ↦ ?_⟩
  have him_ge1 : 1 ≤ |s.im| := (le_max_left (1 : ℝ) (2 * M + 2)).trans hsim
  have him_pos : 0 < |s.im| := by linarith
  have him_ne : s.im ≠ 0 := abs_pos.mp him_pos
  have h2M : 2 * M ≤ |s.im| := le_trans (by linarith [le_max_right (1 : ℝ) (2 * M + 2)]) hsim
  have hnorm_ge : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs0 : s ≠ 0 := norm_pos_iff.mp (him_pos.trans_le hnorm_ge)
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have harg_le : |s.arg| ≤ Real.pi - Real.pi / 3 := by
    have hcos_ge : Real.cos (2 * Real.pi / 3) ≤ Real.cos |s.arg| := by
      have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      rw [hcos23, Real.cos_abs, Complex.cos_arg hs0]
      exact (le_div_iff₀ hnorm_pos).mpr (by linarith [(abs_le.mp hsre).1])
    by_contra! hgt
    have := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi s⟩ (by linarith : 2 * Real.pi / 3 < |s.arg|)
    linarith
  have hstir := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) harg_le hs0
  have hstir_bd : 2 / ((1 - Real.cos (Real.pi / 3)) ^ 3 * ‖s‖) ≤ 16 / |s.im| := by
    rw [Real.cos_pi_div_three, show (2 : ℝ) / ((1 - 1 / 2) ^ 3 * ‖s‖) = 16 / ‖s‖ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) him_pos hnorm_ge
  have him_arg : s.im * s.arg = |s.im| * |s.arg| := by
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · rw [abs_of_neg hneg, abs_of_neg (Complex.arg_neg_iff.mpr hneg)]; ring
    · have hsin : 0 < Real.sin s.arg := by rw [Complex.sin_arg s]; exact div_pos hpos hnorm_pos
      have harg_pos : 0 < s.arg := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · simp [h0] at hsin
        · exact absurd (Complex.arg_neg_iff.mp hneg) (not_lt.mpr hpos.le)
      rw [abs_of_pos hpos, abs_of_pos harg_pos]
  let θ : ℝ := Real.pi / 2 - |s.arg|
  have hθ_abs : |θ| ≤ Real.pi / 2 := by
    dsimp [θ]
    exact abs_le.mpr
      ⟨by linarith [Real.pi_pos, harg_le], by linarith [Real.pi_pos, abs_nonneg s.arg]⟩
  have hsinθ : Real.sin θ = s.re / ‖s‖ := by
    dsimp [θ]; rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hs0]
  have hθ_le : |θ| ≤ (Real.pi / 2) * M / |s.im| := by
    have hmul := Real.mul_le_sin (abs_nonneg θ) hθ_abs
    have hsin_abs : Real.sin |θ| = |Real.sin θ| := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [Real.pi_pos, (abs_le.mp hθ_abs).2]))]
      · have hsin_nn : 0 ≤ -Real.sin θ := by
          rw [← Real.sin_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
            (by linarith [Real.pi_pos, (abs_le.mp hθ_abs).1])
        rw [abs_of_nonpos h, Real.sin_neg, ← abs_neg (Real.sin θ), abs_of_nonneg hsin_nn]
    rw [hsin_abs, hsinθ, abs_div, abs_norm] at hmul
    calc |θ| = (Real.pi / 2) * ((2 / Real.pi) * |θ|) := by field_simp
      _ ≤ (Real.pi / 2) * (|s.re| / ‖s‖) := by gcongr
      _ ≤ (Real.pi / 2) * M / |s.im| := by
          rw [mul_div_assoc']; exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hsre (by positivity)) him_pos hnorm_ge
  have hnorm_diff : ‖s‖ - |s.im| ≤ M ^ 2 / (2 * |s.im|) := by
    have hsq : ‖s‖ ^ 2 - |s.im| ^ 2 = s.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]; ring
    have hdiff_eq : ‖s‖ - |s.im| = s.re ^ 2 / (‖s‖ + |s.im|) := by
      rw [eq_div_iff (by positivity : ‖s‖ + |s.im| ≠ 0)]; linarith [hsq]
    rw [hdiff_eq]
    exact div_le_div₀ (sq_nonneg M) (sq_le_sq' (abs_le.mp hsre).1 (abs_le.mp hsre).2)
      (by positivity) (by linarith [hnorm_ge])
  have hlog_diff : abs (Real.log ‖s‖ - Real.log |s.im|) ≤ M ^ 2 / (2 * |s.im|) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log him_pos hnorm_ge)),
      ← Real.log_div hnorm_pos.ne' him_pos.ne']
    calc Real.log (‖s‖ / |s.im|) ≤ ‖s‖ / |s.im| - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hnorm_pos him_pos)
      _ = (‖s‖ - |s.im|) / |s.im| := by field_simp
      _ ≤ (M ^ 2 / (2 * |s.im|)) / |s.im| := div_le_div_of_nonneg_right hnorm_diff him_pos.le
      _ = M ^ 2 / (2 * |s.im| ^ 2) := by ring
      _ ≤ M ^ 2 / (2 * |s.im|) := by gcongr; nlinarith
  have hterm1 : |(s.re - 1 / 2) * (Real.log ‖s‖ - Real.log |s.im|)| ≤
      ((M + 1 / 2) * (M ^ 2 / 2)) / |s.im| := by
    rw [abs_mul]
    have hre1 : |s.re - 1 / 2| ≤ M + 1 / 2 := by
      linarith [abs_sub s.re (1 / 2), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    calc |s.re - 1 / 2| * abs (Real.log ‖s‖ - Real.log |s.im|)
        ≤ (M + 1 / 2) * (M ^ 2 / (2 * |s.im|)) :=
          mul_le_mul hre1 hlog_diff (abs_nonneg _) (by positivity)
      _ = ((M + 1 / 2) * (M ^ 2 / 2)) / |s.im| := by ring
  have hterm2 : abs (|s.im| * θ - s.re) ≤
      ((Real.pi / 2) ^ 3 * M ^ 2 / 6 + M ^ 2 / 2) / |s.im| := by
    have hid : |s.im| * θ - s.re = |s.im| * (θ - Real.sin θ) + (|s.im| - ‖s‖) * Real.sin θ := by
      rw [hsinθ]; field_simp; ring
    have hcub2 : |θ| ^ 3 ≤ (Real.pi / 2) * ((Real.pi / 2) * M / |s.im|) ^ 2 := by
      rw [show |θ| ^ 3 = |θ| * |θ| ^ 2 by ring]
      exact mul_le_mul hθ_abs
        (pow_le_pow_left₀ (abs_nonneg _) hθ_le 2) (sq_nonneg _) (by positivity)
    have h1 : |s.im| * |θ - Real.sin θ| ≤ ((Real.pi / 2) ^ 3 * M ^ 2 / 6) / |s.im| := by
      calc |s.im| * |θ - Real.sin θ| ≤ |s.im| * (|θ| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le θ) him_pos.le
        _ ≤ |s.im| * (((Real.pi / 2) * ((Real.pi / 2) * M / |s.im|) ^ 2) / 6) := by gcongr
        _ = ((Real.pi / 2) ^ 3 * M ^ 2 / 6) / |s.im| := by field_simp
    have h2 : abs ((|s.im| - ‖s‖) * Real.sin θ) ≤ (M ^ 2 / 2) / |s.im| := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hnorm_ge)]
      calc (‖s‖ - |s.im|) * |Real.sin θ| ≤ (M ^ 2 / (2 * |s.im|)) * 1 :=
            mul_le_mul hnorm_diff (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
        _ = (M ^ 2 / 2) / |s.im| := by ring
    rw [hid]
    calc abs (|s.im| * (θ - Real.sin θ) + (|s.im| - ‖s‖) * Real.sin θ)
        ≤ abs (|s.im| * (θ - Real.sin θ)) + abs ((|s.im| - ‖s‖) * Real.sin θ) := abs_add_le _ _
      _ = |s.im| * |θ - Real.sin θ| + abs ((|s.im| - ‖s‖) * Real.sin θ) := by
          rw [abs_mul, abs_of_pos him_pos]
      _ ≤ ((Real.pi / 2) ^ 3 * M ^ 2 / 6) / |s.im| + (M ^ 2 / 2) / |s.im| := add_le_add h1 h2
      _ = ((Real.pi / 2) ^ 3 * M ^ 2 / 6 + M ^ 2 / 2) / |s.im| := (add_div _ _ _).symm
  have hdiff_eq :
      ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2) -
        ((s.re - 1 / 2) * Real.log |s.im| - (Real.pi / 2) * |s.im| + Real.log (2 * Real.pi) / 2) =
        (s.re - 1 / 2) * (Real.log ‖s‖ - Real.log |s.im|) + (|s.im| * θ - s.re) := by
    rw [him_arg]; dsimp [θ]; ring
  calc abs (Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log |s.im| -
        (Real.pi / 2) * |s.im| + Real.log (2 * Real.pi) / 2))
      ≤ abs (Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
            Real.log (2 * Real.pi) / 2)) +
          abs ((s.re - 1 / 2) * (Real.log ‖s‖ - Real.log |s.im|) + (|s.im| * θ - s.re)) := by
        rw [← hdiff_eq]; exact abs_sub_le _ _ _
    _ ≤ 16 / |s.im| +
          (|(s.re - 1 / 2) * (Real.log ‖s‖ - Real.log |s.im|)| + abs (|s.im| * θ - s.re)) :=
        add_le_add (hstir.trans hstir_bd) (abs_add_le _ _)
    _ ≤ 16 / |s.im| + (((M + 1 / 2) * (M ^ 2 / 2)) / |s.im| +
          ((Real.pi / 2) ^ 3 * M ^ 2 / 6 + M ^ 2 / 2) / |s.im|) :=
        add_le_add le_rfl (add_le_add hterm1 hterm2)
    _ = K / |s.im| := by dsimp [K]; ring

/-- Uniform Stirling upper bound for `‖Complex.Gamma s‖` on a closed vertical strip
`σ₁ ≤ Re s ≤ σ₂` at sufficiently large height `|Im s| ≥ T₀`. -/
theorem exists_norm_Gamma_le_on_strip (σ₁ σ₂ : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ → T₀ ≤ |s.im| →
      ‖Complex.Gamma s‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |s.im|) := by
  let M : ℝ := max |σ₁| |σ₂|
  obtain ⟨K, _, T₁, hT₁, hasymp⟩ := exists_abs_log_norm_Gamma_sub_asymp_le M (by positivity)
  refine ⟨Real.exp 1 * Real.sqrt (2 * Real.pi), by positivity, max T₁ K,
    hT₁.trans (le_max_left _ _), fun s hs hsim ↦ ?_⟩
  have hre : |s.re| ≤ M := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
    by linarith [hs.2, le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
  have him_pos : 0 < |s.im| := lt_of_lt_of_le (by linarith [hT₁]) ((le_max_left T₁ K).trans hsim)
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have := congrArg Complex.im hn; simp only [neg_im, natCast_im, neg_zero] at this
    exact abs_pos.mp him_pos this
  have hlog := (abs_le.mp (hasymp s hre ((le_max_left _ _).trans hsim))).2
  have hK_le : K / |s.im| ≤ 1 := (div_le_one him_pos).mpr ((le_max_right T₁ K).trans hsim)
  have hexp_le := Real.exp_le_exp.mpr (by linarith : Real.log ‖Complex.Gamma s‖ ≤
    1 + Real.log (2 * Real.pi) / 2 + (s.re - 1 / 2) * Real.log |s.im| + (-(Real.pi / 2) * |s.im|))
  have hsqrt_exp : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm, div_eq_mul_inv, one_div]
  rw [Real.exp_log (norm_pos_iff.mpr hGamma_ne), Real.exp_add, Real.exp_add, Real.exp_add,
    mul_comm (s.re - 1 / 2), ← Real.rpow_def_of_pos him_pos, hsqrt_exp] at hexp_le
  simpa only [mul_assoc] using hexp_le

/-- Explicit Stirling lower bound for `‖Complex.Gamma (σ + t * I)‖` at sufficiently large
`|t| ≥ T₀`. -/
theorem exists_norm_Gamma_ge_on_line (σ : ℝ) :
    ∃ T₀ ≥ 1, ∀ t : ℝ, T₀ ≤ |t| →
      Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) ≤
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨K, _, T₁, hT₁, hasymp⟩ := exists_abs_log_norm_Gamma_sub_asymp_le |σ| (abs_nonneg σ)
  refine ⟨max T₁ (K / Real.log 2), hT₁.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : 0 < |t| := by linarith [hT₁.trans (le_max_left T₁ (K / Real.log 2))]
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have := congrArg Complex.im hn; simp only [hs_im, neg_im, natCast_im, neg_zero] at this
    exact abs_pos.mp ht_pos this
  have him_ge : T₁ ≤ |s.im| := by simpa [hs_im] using (le_max_left T₁ (K / Real.log 2)).trans ht
  have hlog := (abs_le.mp (hasymp s (by simp [hs_re]) him_ge)).1
  have hK_le : K / |t| ≤ Real.log 2 := by
    rw [div_le_iff₀ ht_pos]; have := (le_max_right T₁ (K / Real.log 2)).trans ht
    rw [div_le_iff₀ hlog2] at this; linarith
  have hsqrt : Real.log (Real.sqrt (Real.pi / 2)) = Real.log (2 * Real.pi) / 2 - Real.log 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_div Real.pi_ne_zero two_ne_zero, Real.log_mul two_ne_zero Real.pi_ne_zero]; ring
  rw [hs_re, hs_im] at hlog
  have hexp_ge := Real.exp_le_exp.mpr (by linarith :
    Real.log (Real.sqrt (Real.pi / 2)) + (σ - 1 / 2) * Real.log |t| + (-(Real.pi / 2) * |t|) ≤
      Real.log ‖Complex.Gamma s‖)
  rw [Real.exp_log (norm_pos_iff.mpr hGamma_ne), Real.exp_add, Real.exp_add,
    Real.exp_log (Real.sqrt_pos.mpr (by positivity)), mul_comm (σ - 1 / 2),
    ← Real.rpow_def_of_pos ht_pos] at hexp_ge
  simpa only [s, mul_assoc] using hexp_ge

/-- Polynomial-order Stirling bound for the Gamma ratio
`‖Complex.Gamma (κ - (σ + t * I)) / Complex.Gamma (σ + t * I)‖` at large `|t|`. -/
theorem exists_norm_Gamma_ratio_le (κ σ : ℝ) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Complex.Gamma ((κ : ℂ) - ((σ : ℂ) + (t : ℂ) * I)) /
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (κ - 2 * σ) := by
  obtain ⟨C₁, hC₁, T₁, hT₁, hup⟩ := exists_norm_Gamma_le_on_strip (κ - σ) (κ - σ)
  obtain ⟨T₂, _, hlo⟩ := exists_norm_Gamma_ge_on_line σ
  let C : ℝ := C₁ / Real.sqrt (Real.pi / 2)
  refine ⟨C, div_pos hC₁ (Real.sqrt_pos.mpr (by positivity)),
    max T₁ T₂, hT₁.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith [hT₁.trans ((le_max_left T₁ T₂).trans ht)]
  let w : ℂ := (κ : ℂ) - ((σ : ℂ) + (t : ℂ) * I)
  have hw_re : w.re = κ - σ := by simp [w]
  have hw_im : |w.im| = |t| := by simp [w]
  have hnum := hup w (by simp [hw_re]) (by rw [hw_im]; exact (le_max_left _ _).trans ht)
  rw [hw_re, hw_im] at hnum
  have hden := hlo t ((le_max_right _ _).trans ht)
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  have hsq : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrpow : |t| ^ (κ - 2 * σ) * |t| ^ (σ - 1 / 2) = |t| ^ (κ - σ - 1 / 2) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  calc ‖Complex.Gamma w‖
      ≤ C₁ * |t| ^ (κ - σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) := hnum
    _ = C * |t| ^ (κ - 2 * σ) *
          (Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)) := by
        dsimp [C]; rw [← hrpow]; field_simp [hsq]
    _ ≤ C * |t| ^ (κ - 2 * σ) * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ := by gcongr

/-! ### 3. Cahen–Mellin integral for complex argument `Re z > 0` -/

/-- Norm of `z ^ (-(c + t * I))` for nonzero `z`. -/
private lemma norm_cpow_neg_add_mul_I {z : ℂ} (hz : z ≠ 0) (c t : ℝ) :
    ‖z ^ (-((c : ℂ) + (t : ℂ) * I))‖ = ‖z‖ ^ (-c) * Real.exp (t * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
    show (Complex.log z * -((c : ℂ) + (t : ℂ) * I)).re =
      -c * Real.log ‖z‖ + t * z.arg by
      simp [Complex.log_re, Complex.log_im]; ring,
    Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm (-c)]

/-- Integrability of `t ↦ Real.exp (-δ * |t|)` on `ℝ` for `δ > 0`. -/
private lemma integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ Real.exp (-δ * |t|)) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-δ * |y|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun y hy ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-δ * |y|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

/-- Continuity of `t ↦ Complex.Gamma (c + t * I)` on `ℝ` when `c > 0`. -/
private lemma continuous_Gamma_vertical {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at this
      linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]).continuousAt.comp (by fun_prop)

/-- Uniform exponential-tail domination for `‖Gamma (c + t * I) * z ^ (-(c + t * I))‖`
and its `z`-derivative on a closed ball inside `{w : ℂ | 0 < w.re}`. -/
private lemma exists_dominating_Gamma_cpow_on_ball {c : ℝ} (hc : 0 < c) {z₀ : ℂ}
    (hz₀ : 0 < z₀.re) :
    ∃ δ > 0, ∃ C > 0, ∀ z ∈ Metric.closedBall z₀ (z₀.re / 2), ∀ t : ℝ,
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * z ^ (-((c : ℂ) + (t : ℂ) * I))‖ ≤
        C * Real.exp (-δ * |t|) ∧
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
        (-((c : ℂ) + (t : ℂ) * I)) * z ^ (-((c : ℂ) + (t : ℂ) * I) - 1)‖ ≤
        C * Real.exp (-δ * |t|) := by
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀
  have hre_min : ∀ z ∈ Metric.closedBall z₀ r, r ≤ z.re := fun z hz ↦ by
    have h := (Complex.abs_re_le_norm (z - z₀)).trans
      (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz)
    linarith [(abs_le.mp h).1, show (z - z₀).re = z.re - z₀.re from rfl,
      show r = z₀.re / 2 from rfl]
  have hnorm_max : ∀ z ∈ Metric.closedBall z₀ r, ‖z‖ ≤ ‖z₀‖ + r := fun z hz ↦ by
    have hdz : ‖z - z₀‖ ≤ r := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + r := by linarith
  let η : ℝ := r / (‖z₀‖ + r)
  have hη : 0 < η := div_pos hr (by positivity)
  have harg_bd : ∀ z ∈ Metric.closedBall z₀ r, |z.arg| ≤ Real.pi / 2 - η := fun z hz ↦ by
    have hz_re : 0 < z.re := hr.trans_le (hre_min z hz)
    have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz_re
    have hsin : Real.sin (Real.pi / 2 - |z.arg|) = z.re / ‖z‖ := by
      rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hz0]
    have hle_sin := Real.sin_le
      (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)] :
        0 ≤ Real.pi / 2 - |z.arg|)
    have hratio : η ≤ z.re / ‖z‖ :=
      div_le_div₀ hz_re.le (hre_min z hz) (norm_pos_iff.mpr hz0) (hnorm_max z hz)
    linarith
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  obtain ⟨C₁, hC₁, T₀, hT₀, hGamma⟩ := exists_norm_Gamma_le_on_strip c c
  let m : ℕ := ⌈max (c + 1 / 2) 0⌉₊
  let K_poly : ℝ := (m.factorial : ℝ) * δ⁻¹ ^ m
  have hcore_tail : ∀ t : ℝ, T₀ ≤ |t| →
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
        Real.exp ((Real.pi / 2 - η) * |t|) ≤ C₁ * (|c| + 2) * K_poly * Real.exp (-δ * |t|) :=
    fun t ht ↦ by
      have ht1 : 1 ≤ |t| := hT₀.trans ht
      have ht_pos : 0 < |t| := by linarith
      have hG_bd : ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤
          C₁ * |t| ^ (c - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) := by
        simpa using hGamma ((c : ℂ) + (t : ℂ) * I) (by simp) (by simpa using ht)
      have hpoly :
          (|c| + |t| + 1) * |t| ^ (c - 1 / 2) ≤ (|c| + 2) * K_poly * Real.exp (δ * |t|) := by
        have h1 : |c| + |t| + 1 ≤ (|c| + 2) * |t| := by nlinarith [abs_nonneg c]
        have h2 : |t| * |t| ^ (c - 1 / 2) = |t| ^ (c + 1 / 2) := by
          rw [show (c + 1 / 2 : ℝ) = 1 + (c - 1 / 2) by ring, Real.rpow_add ht_pos, Real.rpow_one]
        have h3 : |t| ^ (c + 1 / 2) ≤ |t| ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 ((le_max_left _ _).trans (Nat.le_ceil _))
        have h4 : |t| ^ m ≤ K_poly * Real.exp (δ * |t|) := by
          have hpow := Real.pow_div_factorial_le_exp (δ * |t|) (by positivity) m
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow] at hpow
          have _hδm : 0 < δ ^ m := pow_pos hδ m
          calc |t| ^ m = (δ ^ m)⁻¹ * (δ ^ m * |t| ^ m) := by field_simp
            _ ≤ (δ ^ m)⁻¹ * (Real.exp (δ * |t|) * (m.factorial : ℝ)) := by gcongr
            _ = K_poly * Real.exp (δ * |t|) := by dsimp [K_poly]; rw [inv_pow]; ring
        calc (|c| + |t| + 1) * |t| ^ (c - 1 / 2)
            ≤ (|c| + 2) * |t| * |t| ^ (c - 1 / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht_pos.le _)
          _ = (|c| + 2) * |t| ^ (c + 1 / 2) := by rw [mul_assoc, h2]
          _ ≤ (|c| + 2) * |t| ^ m := by gcongr; simpa [Real.rpow_natCast] using h3
          _ ≤ (|c| + 2) * (K_poly * Real.exp (δ * |t|)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (|c| + 2) * K_poly * Real.exp (δ * |t|) := by ring
      have hexp_comb : Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - η) * |t|) =
          Real.exp (-2 * δ * |t|) := by rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
      calc ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            Real.exp ((Real.pi / 2 - η) * |t|)
          ≤ (C₁ * |t| ^ (c - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)) * (|c| + |t| + 1) *
              Real.exp ((Real.pi / 2 - η) * |t|) := by gcongr
        _ = C₁ * ((|c| + |t| + 1) * |t| ^ (c - 1 / 2)) *
              (Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - η) * |t|)) := by ring
        _ ≤ C₁ * ((|c| + 2) * K_poly * Real.exp (δ * |t|)) * Real.exp (-2 * δ * |t|) := by
            rw [hexp_comb]; gcongr
        _ = C₁ * (|c| + 2) * K_poly * (Real.exp (δ * |t|) * Real.exp (-2 * δ * |t|)) := by ring
        _ = C₁ * (|c| + 2) * K_poly * Real.exp (-δ * |t|) := by rw [← Real.exp_add]; congr 2; ring
  obtain ⟨M_G, hM_G⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp (continuous_Gamma_vertical hc)).continuousOn (s := Set.Icc (-T₀) T₀)
  let M_z : ℝ := max (r ^ (-c)) ((‖z₀‖ + r) ^ (-c))
  have hM_z : ∀ z ∈ Metric.closedBall z₀ r, ‖z‖ ^ (-c) ≤ M_z := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ :=
      norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (hr.trans_le (hre_min z hz)))
    rcases le_total (-c) 0 with hc0 | hc0
    · exact (Real.rpow_le_rpow_of_nonpos hr (hre_min z hz |>.trans
        (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))) hc0).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hz_pos.le (hnorm_max z hz) hc0).trans (le_max_right _ _)
  let K₀ : ℝ := max (C₁ * (|c| + 2) * K_poly)
    (max M_G 0 * (|c| + T₀ + 1) * Real.exp (Real.pi / 2 * T₀))
  have hcore_all : ∀ t : ℝ, ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
      Real.exp ((Real.pi / 2 - η) * |t|) ≤ K₀ * Real.exp (-δ * |t|) := fun t ↦ by
    by_cases ht : T₀ ≤ |t|
    · exact (hcore_tail t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · push Not at ht
      have hMG : ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ ≤ max M_G 0 :=
        (le_trans (le_abs_self _) (hM_G t (abs_le.mp ht.le))).trans (le_max_left _ _)
      have hexp_head : Real.exp ((Real.pi / 2 - η) * |t|) ≤
          Real.exp (Real.pi / 2 * T₀) * Real.exp (-δ * |t|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hle : (Real.pi / 2 - η + δ) * |t| ≤ Real.pi / 2 * |t| := by gcongr; dsimp [δ]; linarith
        linarith [mul_le_mul_of_nonneg_left ht.le Real.pi_pos.le]
      calc ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            Real.exp ((Real.pi / 2 - η) * |t|)
          ≤ max M_G 0 * (|c| + T₀ + 1) * (Real.exp (Real.pi / 2 * T₀) * Real.exp (-δ * |t|)) := by
            gcongr
        _ ≤ K₀ * Real.exp (-δ * |t|) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let C : ℝ := max 1 (K₀ * (M_z * max 1 r⁻¹))
  refine ⟨δ, hδ, C, by positivity, fun z hz t ↦ ?_⟩
  have hz_re : r ≤ z.re := hre_min z hz
  have hz_pos : 0 < ‖z‖ := (lt_of_lt_of_le hr hz_re).trans_le
    (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hpow_bd : ‖z ^ (-((c : ℂ) + (t : ℂ) * I))‖ ≤
      M_z * Real.exp ((Real.pi / 2 - η) * |t|) := by
    rw [norm_cpow_neg_add_mul_I hz0 c t]
    refine mul_le_mul (hM_z z hz) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    exact (le_abs_self _).trans <| by
      rw [abs_mul, mul_comm (Real.pi / 2 - η)]
      exact mul_le_mul_of_nonneg_left (harg_bd z hz) (abs_nonneg t)
  have hfac_norm : ‖-((c : ℂ) + (t : ℂ) * I)‖ ≤ |c| + |t| + 1 := by
    rw [norm_neg]
    calc ‖(c : ℂ) + (t : ℂ) * I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |c| + |t| := by simp [Complex.norm_real]
      _ ≤ |c| + |t| + 1 := by linarith
  have hmain : (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
      Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * max 1 r⁻¹) ≤ C * Real.exp (-δ * |t|) := by
    calc (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
          Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * max 1 r⁻¹)
        ≤ (K₀ * Real.exp (-δ * |t|)) * (M_z * max 1 r⁻¹) :=
          mul_le_mul_of_nonneg_right (hcore_all t) (by positivity)
      _ = K₀ * (M_z * max 1 r⁻¹) * Real.exp (-δ * |t|) := by ring
      _ ≤ C * Real.exp (-δ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  constructor
  · rw [norm_mul]
    calc ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * ‖z ^ (-((c : ℂ) + (t : ℂ) * I))‖
        ≤ ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (M_z * Real.exp ((Real.pi / 2 - η) * |t|)) := by
          gcongr
      _ = (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * 1 *
            Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * 1) := by ring
      _ ≤ (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * max 1 r⁻¹) := by
          gcongr
          · exact le_add_of_nonneg_left (by positivity)
          · exact le_max_left _ _
      _ ≤ C * Real.exp (-δ * |t|) := hmain
  · have hpow_sub1 : ‖z ^ (-((c : ℂ) + (t : ℂ) * I) - 1)‖ ≤
        r⁻¹ * M_z * Real.exp ((Real.pi / 2 - η) * |t|) := by
      rw [show -((c : ℂ) + (t : ℂ) * I) - 1 = -((c : ℂ) + (t : ℂ) * I) + (-1 : ℂ) by ring,
        Complex.cpow_add _ _ hz0, Complex.cpow_neg_one, norm_mul, norm_inv]
      have hinv : ‖z‖⁻¹ ≤ r⁻¹ :=
        inv_anti₀ hr (hz_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm z)))
      calc ‖z ^ (-((c : ℂ) + (t : ℂ) * I))‖ * ‖z‖⁻¹
          ≤ (M_z * Real.exp ((Real.pi / 2 - η) * |t|)) * r⁻¹ :=
            mul_le_mul hpow_bd hinv (inv_nonneg.mpr hz_pos.le) (by positivity)
        _ = r⁻¹ * M_z * Real.exp ((Real.pi / 2 - η) * |t|) := by ring
    rw [norm_mul, norm_mul]
    calc ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * ‖-((c : ℂ) + (t : ℂ) * I)‖ *
          ‖z ^ (-((c : ℂ) + (t : ℂ) * I) - 1)‖
        ≤ ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            (r⁻¹ * M_z * Real.exp ((Real.pi / 2 - η) * |t|)) := by gcongr
      _ = (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * r⁻¹) := by ring
      _ ≤ (‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I)‖ * (|c| + |t| + 1) *
            Real.exp ((Real.pi / 2 - η) * |t|)) * (M_z * max 1 r⁻¹) := by
          gcongr; exact le_max_right _ _
      _ ≤ C * Real.exp (-δ * |t|) := hmain

/-- Integrability of `t ↦ Complex.Gamma (c + t * I) * z ^ (-(c + t * I))` for `c > 0`
and `Re z > 0`. -/
theorem integrable_Gamma_mul_cpow_neg {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ ↦
      Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * z ^ (-((c : ℂ) + (t : ℂ) * I))) := by
  obtain ⟨δ, hδ, C, _, hbd⟩ := exists_dominating_Gamma_cpow_on_ball hc hz
  refine ((integrable_exp_neg_mul_abs hδ).const_mul C).mono' ?_ ?_
  · refine (continuous_Gamma_vertical hc).aestronglyMeasurable.mul ?_
    have heq : (fun t : ℝ ↦ z ^ (-((c : ℂ) + (t : ℂ) * I))) =
        fun t : ℝ ↦ Complex.exp (Complex.log z * -((c : ℂ) + (t : ℂ) * I)) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero (Complex.ne_zero_of_re_pos hz) _
    rw [heq]; exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Eventually.of_forall fun t ↦ (hbd z (Metric.mem_closedBall_self (half_pos hz).le) t).1

/-- **Complex Cahen–Mellin integral**: for `c > 0` and `Re z > 0`,
`(1 / (2 * π)) * ∫ t : ℝ, Γ(c + it) z^{-(c + it)} dt = exp (-z)`. -/
theorem cahen_mellin_complex {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * z ^ (-((c : ℂ) + (t : ℂ) * I)) =
      Complex.exp (-z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * w ^ (-((c : ℂ) + (t : ℂ) * I))
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ hz₀ ↦ by
    have hz₀_re : 0 < z₀.re := hz₀
    obtain ⟨δ, hδ, C, _, hbd⟩ := exists_dominating_Gamma_cpow_on_ball hc hz₀_re
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀_re
    let G' : ℂ → ℝ → ℂ := fun w t ↦
      Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
        (-((c : ℂ) + (t : ℂ) * I)) * w ^ (-((c : ℂ) + (t : ℂ) * I) - 1)
    have hball_re : ∀ {w : ℂ}, w ∈ Metric.ball z₀ r → 0 < w.re := fun {w} hw ↦ by
      have h := (Complex.abs_re_le_norm (w - z₀)).trans
        (by simpa [Complex.dist_eq] using (Metric.mem_ball.mp hw).le)
      linarith [(abs_le.mp h).1, show (w - z₀).re = w.re - z₀.re from rfl,
        show r = z₀.re / 2 from rfl]
    have h_meas' : AEStronglyMeasurable (G' z₀) volume := by
      have heq : (fun t : ℝ ↦ z₀ ^ (-((c : ℂ) + (t : ℂ) * I) - 1)) =
          fun t : ℝ ↦ Complex.exp (Complex.log z₀ * (-((c : ℂ) + (t : ℂ) * I) - 1)) :=
        funext fun t ↦ Complex.cpow_def_of_ne_zero (Complex.ne_zero_of_re_pos hz₀_re) _
      refine Continuous.aestronglyMeasurable
        (((continuous_Gamma_vertical hc).mul (by fun_prop)).mul ?_)
      rw [heq]; fun_prop
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      (by filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
          exact (integrable_Gamma_mul_cpow_neg hc (hball_re hw)).aestronglyMeasurable)
      (integrable_Gamma_mul_cpow_neg hc hz₀_re) h_meas'
      (Eventually.of_forall fun t w hw ↦ (hbd w (Metric.ball_subset_closedBall hw) t).2)
      ((integrable_exp_neg_mul_abs hδ).const_mul C)
      (Eventually.of_forall fun t w hw ↦ by
        have hcpow := (hasDerivAt_id w).cpow_const (c := -((c : ℂ) + (t : ℂ) * I))
          (Complex.mem_slitPlane_iff.mpr (Or.inl (hball_re hw)))
        exact (hcpow.const_mul _).congr_deriv (by dsimp [G']; ring))).2
    exact (hd.const_mul (1 / (2 * Real.pi : ℂ))).differentiableAt.differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U :=
    hF_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hE_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (-w)) U :=
    fun w _ ↦ (differentiable_id.neg.cexp).analyticAt w
  have h_real : ∀ x : ℝ, 0 < x → F (x : ℂ) = Complex.exp (-(x : ℂ)) := fun x hx ↦ by
    have hcomm : ∫ t : ℝ, Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((c : ℂ) + (t : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun t ↦ mul_comm _ _)
    dsimp [F]
    rw [hcomm, Complex.integral_cpow_neg_mul_Gamma hc hx, ← Complex.ofReal_neg, Complex.ofReal_exp]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = Complex.exp (-w) := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div, Nat.cast_add, Nat.cast_one] using
            (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0))
        have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa only [add_zero] using tendsto_const_nhds.add hinv
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto 1).comp h0
      · have := congrArg Complex.re h; simp only [ofReal_re, one_re] at this
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        F ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = Complex.exp (-((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) :=
      Eventually.of_forall fun n ↦ h_real _ (by positivity)
    exact htend.frequently hev.frequently
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hE_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq hz

/-! ### 4. Phragmén–Lindelöf vertical-strip convexity and vertical contour shifting -/

/-- Uniform exponential bound for `(1 + |u|) ^ α * Real.exp (-u ^ 2)` over `ℝ`. -/
private lemma one_add_abs_rpow_mul_exp_neg_sq_le {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    (1 + |u|) ^ α * Real.exp (-u ^ 2) ≤ 2 ^ α * ((⌈α / 2⌉₊.factorial : ℝ)) := by
  let m : ℕ := ⌈α / 2⌉₊
  have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_total |u| 1 with hu | hu
  · have h1 : (1 + |u|) ^ α ≤ 2 ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
    have h2 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm_fac (by positivity))
  · have h1 : (1 + |u|) ^ α ≤ (2 * |u|) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
    have h3 : |u| ^ α ≤ (u ^ 2) ^ m := by
      have hsq : |u| ^ α = (u ^ 2) ^ (α / 2) := by
        rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]; congr 1; ring
      rw [hsq, ← Real.rpow_natCast (u ^ 2) m]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_abs u]) (Nat.le_ceil _)
    have h4 : (u ^ 2) ^ m * Real.exp (-u ^ 2) ≤ (m.factorial : ℝ) := by
      have hpow := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) m
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hpow
      calc (u ^ 2) ^ m * Real.exp (-u ^ 2)
          ≤ (Real.exp (u ^ 2) * (m.factorial : ℝ)) * Real.exp (-u ^ 2) := by gcongr
        _ = (m.factorial : ℝ) * (Real.exp (u ^ 2) * Real.exp (-u ^ 2)) := by ring
        _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (1 + |u|) ^ α * Real.exp (-u ^ 2)
        ≤ (2 ^ α * |u| ^ α) * Real.exp (-u ^ 2) := by
          rw [← Real.mul_rpow zero_le_two (abs_nonneg u)]; gcongr
      _ ≤ 2 ^ α * ((u ^ 2) ^ m * Real.exp (-u ^ 2)) := by rw [mul_assoc]; gcongr
      _ ≤ 2 ^ α * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Phragmén–Lindelöf vertical-strip convexity bound** (sharp interpolated exponent):
if `L` is entire of finite order (`TauCeti.IsFiniteOrder L`) on a vertical strip `σ₁ ≤ Re s ≤ σ₂`
(`σ₁ < σ₂`) with `‖L (σ₂ + i t)‖ ≤ M₂` and `‖L (σ₁ + i t)‖ ≤ M₁ * (1 + |t|) ^ α` (`α ≥ 0`),
then there exists `C > 0` such that for all `s` in the closed strip,
`‖L s‖ ≤ C * (1 + |s.im|) ^ (α * (σ₂ - s.re) / (σ₂ - σ₁))`. -/
theorem phragmen_lindelof_convexity_interp {L : ℂ → ℂ} {σ₁ σ₂ M₁ M₂ α : ℝ}
    (hσ : σ₁ < σ₂) (hα : 0 ≤ α) (hL : Differentiable ℂ L) (hord : TauCeti.IsFiniteOrder L)
    (h₁ : ∀ t : ℝ, ‖L ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (1 + |t|) ^ α)
    (h₂ : ∀ t : ℝ, ‖L ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ →
      ‖L s‖ ≤ C * (1 + |s.im|) ^ (α * (σ₂ - s.re) / (σ₂ - σ₁)) := by
  let B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  let Kα : ℝ := 2 ^ α * ((⌈α / 2⌉₊.factorial : ℝ))
  let C : ℝ := max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) + 1
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (by simpa using h₁ 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h₂ 0)
  have hC : 0 < C := by
    have : 0 ≤ max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) := le_max_of_le_right (by positivity)
    dsimp [C]; linarith
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  let t₀ : ℝ := s.im
  let R : ℝ := 1 + |t₀|
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg t₀)
  have hR0 : 0 < R := by linarith
  let q : ℂ → ℂ := fun w ↦ -(α : ℂ) * ((σ₂ : ℂ) - w) / ((σ₂ : ℂ) - (σ₁ : ℂ))
  let F : ℂ → ℂ := fun w ↦ L w * Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (q w)
  have hF_diff : Differentiable ℂ F :=
    (hL.mul ((differentiable_id.sub_const _).pow 2).cexp).mul (Differentiable.const_cpow
      (((differentiable_const (-(α : ℂ))).mul
        ((differentiable_const (σ₂ : ℂ)).sub differentiable_id)).div_const _)
      (Or.inl (ofReal_ne_zero.mpr hR0.ne')))
  have hq_re : ∀ w : ℂ, (q w).re = -α * (σ₂ - w.re) / (σ₂ - σ₁) := fun w ↦ by
    have hsub : ((σ₂ : ℂ) - (σ₁ : ℂ)) = ((σ₂ - σ₁ : ℝ) : ℂ) := by push_cast; rfl
    dsimp [q]; rw [hsub, Complex.div_ofReal_re]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul, sub_zero]
  have hnorm_Rpow : ∀ w : ℂ, ‖(R : ℂ) ^ (q w)‖ = R ^ (-α * (σ₂ - w.re) / (σ₂ - σ₁)) :=
    fun w ↦ by rw [Complex.norm_cpow_eq_rpow_re_of_pos hR0, hq_re]
  have hnorm_exp : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) :=
    fun w ↦ by
      rw [Complex.norm_exp]; congr 1
      simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hF_ord : ∃ A B₀ : ℝ, F =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hord
    refine ⟨A + 1, 1, Asymptotics.IsBigO.trans (g := L) ?_ ?_⟩
    · refine Asymptotics.IsBigO.of_bound (Real.exp B) ?_
      rw [Filter.eventually_inf_principal]
      refine Eventually.of_forall fun w hw ↦ ?_
      have hw' := Set.Ioo_subset_Icc_self hw
      have hre_sq : w.re ^ 2 ≤ B := by
        rcases le_total w.re 0 with hneg | hpos
        · exact (by nlinarith [hw'.1] : w.re ^ 2 ≤ σ₁ ^ 2).trans (le_max_left _ _)
        · exact (by nlinarith [hw'.2] : w.re ^ 2 ≤ σ₂ ^ 2).trans (le_max_right _ _)
      have hexp_bd : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
        rw [hnorm_exp]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
      have hR_bd : ‖(R : ℂ) ^ (q w)‖ ≤ 1 := by
        rw [hnorm_Rpow]; refine Real.rpow_le_one_of_one_le_of_nonpos hR1 ?_
        have hpos : 0 ≤ α * (σ₂ - w.re) / (σ₂ - σ₁) :=
          div_nonneg (mul_nonneg hα (by linarith [hw.2])) (sub_pos.mpr hσ).le
        linarith [show -α * (σ₂ - w.re) / (σ₂ - σ₁) = -(α * (σ₂ - w.re) / (σ₂ - σ₁)) by ring]
      dsimp [F]; rw [norm_mul, norm_mul]
      calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * ‖(R : ℂ) ^ (q w)‖
          ≤ ‖L w‖ * Real.exp B * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd (norm_nonneg _)) hR_bd
              (norm_nonneg _) (by positivity)
        _ = Real.exp B * ‖L w‖ := by ring
    · simpa only [one_mul] using (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left
  have hleft : ∀ w : ℂ, w.re = σ₁ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hw_eq : w = (σ₁ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hLw : ‖L w‖ ≤ M₁ * (1 + |w.im|) ^ α := by simpa [← hw_eq] using h₁ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤
        Real.exp B * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_exp, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_left (σ₁ ^ 2) (σ₂ ^ 2)])
    have hR_w : ‖(R : ℂ) ^ (q w)‖ = R ^ (-α) := by
      rw [hnorm_Rpow, hw]; congr 1; have hsub : σ₂ - σ₁ ≠ 0 := (sub_pos.mpr hσ).ne'; field_simp
    have htri : 1 + |w.im| ≤ R * (1 + |w.im - t₀|) := by
      have h1 : |w.im| ≤ |t₀| + |w.im - t₀| := by
        simpa [sub_add_cancel] using abs_add_le t₀ (w.im - t₀)
      dsimp [R]; nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]
    have hpow_ratio : (1 + |w.im|) ^ α * R ^ (-α) ≤ (1 + |w.im - t₀|) ^ α := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR0 α),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      exact Real.rpow_le_rpow (by positivity) htri hα
    dsimp [F]; rw [norm_mul, norm_mul, hR_w]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * R ^ (-α)
        ≤ (M₁ * (1 + |w.im|) ^ α) * (Real.exp B * Real.exp (-(w.im - t₀) ^ 2)) * R ^ (-α) := by
          gcongr
      _ = M₁ * Real.exp B * (((1 + |w.im|) ^ α * R ^ (-α)) * Real.exp (-(w.im - t₀) ^ 2)) := by ring
      _ ≤ M₁ * Real.exp B * ((1 + |w.im - t₀|) ^ α * Real.exp (-(w.im - t₀) ^ 2)) := by gcongr
      _ ≤ M₁ * Real.exp B * Kα := by gcongr; exact one_add_abs_rpow_mul_exp_neg_sq_le hα (w.im - t₀)
      _ ≤ C := by dsimp [C]; linarith [le_max_left (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hw_eq : w = (σ₂ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hLw : ‖L w‖ ≤ M₂ := by simpa [← hw_eq] using h₂ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
      rw [hnorm_exp, hw]
      exact Real.exp_le_exp.mpr
        (by linarith [le_max_right (σ₁ ^ 2) (σ₂ ^ 2), sq_nonneg (w.im - t₀)])
    have hR_w : ‖(R : ℂ) ^ (q w)‖ = 1 := by
      rw [hnorm_Rpow, hw, sub_self, mul_zero, zero_div, Real.rpow_zero]
    dsimp [F]; rw [norm_mul, norm_mul, hR_w, mul_one]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖
        ≤ M₂ * Real.exp B := mul_le_mul hLw hexp_w (norm_nonneg _) hM₂
      _ ≤ C := by dsimp [C]; linarith [le_max_right (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hstrip := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    hσ hF_diff.diffContOnCl hF_ord hleft hright hs
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * I) ^ 2)‖ := by
    rw [hnorm_exp]; dsimp [t₀]
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]; exact sq_nonneg s.re
  have hR_s : ‖(R : ℂ) ^ (q s)‖ = (1 + |s.im|) ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) := by
    rw [hnorm_Rpow]; dsimp [R, t₀]; congr 1; ring
  dsimp [F] at hstrip; rw [norm_mul, norm_mul, hR_s] at hstrip
  have hL_mul : ‖L s‖ * (1 + |s.im|) ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) ≤ C :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hexp_s)
      (Real.rpow_nonneg (by positivity) _)).trans hstrip
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hL_mul
  exact hL_mul

/-- **Phragmén–Lindelöf vertical-strip convexity bound** (uniform exponent `α`):
if `L` is entire of finite order on `σ₁ ≤ Re s ≤ σ₂` (`σ₁ < σ₂`) with `‖L (σ₂ + i t)‖ ≤ M₂`
and `‖L (σ₁ + i t)‖ ≤ M₁ * (1 + |t|) ^ α` (`α ≥ 0`), then there exists `C > 0` such that
`‖L s‖ ≤ C * (1 + |s.im|) ^ α` for all `s` with `s.re ∈ Set.Icc σ₁ σ₂`. -/
theorem phragmen_lindelof_convexity {L : ℂ → ℂ} {σ₁ σ₂ M₁ M₂ α : ℝ}
    (hσ : σ₁ < σ₂) (hα : 0 ≤ α) (hL : Differentiable ℂ L) (hord : TauCeti.IsFiniteOrder L)
    (h₁ : ∀ t : ℝ, ‖L ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (1 + |t|) ^ α)
    (h₂ : ∀ t : ℝ, ‖L ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ → ‖L s‖ ≤ C * (1 + |s.im|) ^ α := by
  obtain ⟨C, hC, hbd⟩ := phragmen_lindelof_convexity_interp hσ hα hL hord h₁ h₂
  refine ⟨C, hC, fun s hs ↦ (hbd s hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) ?_) hC.le)⟩
  have hfrac : (σ₂ - s.re) / (σ₂ - σ₁) ≤ 1 := (div_le_one (sub_pos.mpr hσ)).mpr (by linarith [hs.1])
  calc α * (σ₂ - s.re) / (σ₂ - σ₁) = α * ((σ₂ - s.re) / (σ₂ - σ₁)) := by ring
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left hfrac hα
    _ = α := mul_one α

/-- **Vertical contour-shift theorem** (Cauchy–Goursat on a strip):
if `σ₁ ≤ σ₂`, `F` is continuous on `{s | σ₁ ≤ s.re ∧ s.re ≤ σ₂}` and complex differentiable on
`{s | σ₁ < s.re ∧ s.re < σ₂}`, vertically integrable along `Re s = σ₁` and `Re s = σ₂`, and
the horizontal norm integrals `∫ x in σ₁..σ₂, ‖F (x ± i T)‖` tend to `0` as `T → +∞`, then
`∫ t : ℝ, F (σ₁ + t * I) = ∫ t : ℝ, F (σ₂ + t * I)`. -/
theorem vertical_integral_eq_of_decay {F : ℂ → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hcont : ContinuousOn F {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂})
    (hdiff : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re ∧ s.re < σ₂})
    (hint₁ : Complex.VerticalIntegrable F σ₁) (hint₂ : Complex.VerticalIntegrable F σ₂)
    (htop : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + (T : ℂ) * I)‖) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) - (T : ℂ) * I)‖) atTop (𝓝 0)) :
    (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * I) := by
  have htop0 : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, F ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T ↦ intervalIntegral.norm_integral_le_integral_norm hσ) htop
  have hbot0 :
      Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T ↦ by
      simpa [sub_eq_add_neg] using intervalIntegral.norm_integral_le_integral_norm hσ) hbot
  have hlim₁ :=
    MeasureTheory.intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
  have hlim₂ :=
    MeasureTheory.intervalIntegral_tendsto_integral hint₂ tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ᶠ T : ℝ in atTop,
      (∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in σ₁..σ₂, F ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, F ((σ₂ : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, F ((σ₁ : ℂ) + (t : ℂ) * I)) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    let z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I
    let w : ℂ := (σ₂ : ℂ) + (T : ℂ) * I
    have hc : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
      hcont.mono fun u hu ↦ by
        have hre : u.re ∈ Set.Icc σ₁ σ₂ := by simpa [z, w, Set.uIcc_of_le hσ] using hu.1
        exact ⟨hre.1, hre.2⟩
    have hd : DifferentiableOn ℂ F
        (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im)) :=
      hdiff.mono fun u hu ↦ by
        have hre : u.re ∈ Set.Ioo σ₁ σ₂ := by
          simpa [z, w, min_eq_left hσ, max_eq_right hσ] using hu.1
        exact ⟨hre.1, hre.2⟩
    simpa only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_mul, zero_add, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w hc hd
  have heq := tendsto_nhds_unique
    (((hbot0.sub htop0).add (hlim₂.const_mul I)).sub (hlim₁.const_mul I))
    (tendsto_const_nhds.congr' (hrect.mono fun _ h ↦ h.symm))
  simp only [sub_self, zero_add] at heq
  have hdiff_I : I * ((∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * I)) -
      ∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * I)) = 0 := by rw [mul_sub]; exact heq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff_I).resolve_left I_ne_zero)).symm

end PaperLib.CriticalLineZeros
