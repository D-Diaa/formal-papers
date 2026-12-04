/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Extension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Stokes–Cauchy Identity and Punctured Horizontal Limits

This module establishes Fubini interchange on continuous rectangles, the Stokes–Cauchy
rectangle identity for the order-`q` almost-analytic extension against the Cauchy kernel
`(z - λ)⁻¹` on horizontal strips away from the real axis, punctured vertical-strip limit
convergence as `ε → 0⁺`, and the elementary horizontal boundary integral bounds and Poisson
arctan evaluation needed in the scalar Helffer–Sjöstrand representation theorem.

## Main declarations

* **Fubini and rectangular Stokes identity:**
  `LinearPMap.intervalIntegral_swap_of_continuousOn`,
  `LinearPMap.helfferSjostrand_rectangle_sub_inv`.
* **Punctured-strip limit and horizontal kernel estimates:**
  `LinearPMap.tendsto_punctured_intervalIntegral`,
  `LinearPMap.integral_eps_div_norm_sub_le`,
  `LinearPMap.integral_poisson_eq_arctan_sub`.

## References

* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff BigOperators

namespace LinearPMap

section CauchyRectangle

/-- Fubini interchange of iterated interval integrals for a jointly continuous function on
`[A, B] × [y₁, y₂]` with `A ≤ B` and `y₁ ≤ y₂`. -/
theorem intervalIntegral_swap_of_continuousOn {g : ℝ → ℝ → ℂ} {A B y₁ y₂ : ℝ}
    (hAB : A ≤ B) (hy : y₁ ≤ y₂)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂)) :
    ∫ y in y₁..y₂, ∫ x in A..B, g x y = ∫ x in A..B, ∫ y in y₁..y₂, g x y := by
  rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hAB]
  simp_rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hy]
  have hcont_sw : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (Icc y₁ y₂ ×ˢ Icc A B) :=
    hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hcont_sw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- **Stokes–Cauchy rectangle identity**: on `[A, B] × [y₁, y₂]` away from the real axis
(`y ≠ 0` on `[y₁, y₂]`), integrating `2 * ∂̄ f̃_q(x, y) * (x + i y - λ)⁻¹` equals the boundary
contour integral of `f̃_q(z) * (z - λ)⁻¹` around the rectangle. -/
theorem helfferSjostrand_rectangle_sub_inv {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hχ : IsHelfferSjostrandCutoff χ)
    {A B y₁ y₂ : ℝ} (hAB : A ≤ B) (hy : y₁ ≤ y₂) (hy0 : ∀ y ∈ Icc y₁ y₂, y ≠ 0) (lam : ℝ) :
    ∫ y in y₁..y₂, ∫ x in A..B,
        2 * dbarAlmostAnalyticExt f χ q x y * (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ =
      (∫ y in y₁..y₂,
          (almostAnalyticExt f χ q B y * (((B : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ q A y * (((A : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹)) +
        I * ∫ x in A..B,
          (almostAnalyticExt f χ q x y₂ * (((x : ℂ) + (y₂ : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ q x y₁ * (((x : ℂ) + (y₁ : ℂ) * I) - (lam : ℂ))⁻¹) := by
  let R : ℝ → ℝ → ℂ := fun x y ↦ (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹
  let H : ℝ → ℝ → ℂ := fun x y ↦ almostAnalyticExt f χ q x y * R x y
  let fx : ℝ → ℝ → ℂ := fun x y ↦
    ((deriv χ (y / realBracket x) * -(x * y / realBracket x ^ 3) : ℝ) : ℂ) *
        (∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
      (χ (y / realBracket x) : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  let fy : ℝ → ℝ → ℂ := fun x y ↦
    ((deriv χ (y / realBracket x) * (realBracket x)⁻¹ : ℝ) : ℂ) *
        (∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
      (χ (y / realBracket x) : ℂ) * (I * ∑ k ∈ Finset.range q,
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
  let Hx : ℝ → ℝ → ℂ := fun x y ↦ fx x y * R x y + almostAnalyticExt f χ q x y * (-(R x y ^ 2))
  let Hy : ℝ → ℝ → ℂ := fun x y ↦
    fy x y * R x y + almostAnalyticExt f χ q x y * (-I * R x y ^ 2)
  have hzne : ∀ (x y : ℝ), y ∈ Icc y₁ y₂ → ((x : ℂ) + (y : ℂ) * I) - (lam : ℂ) ≠ 0 :=
    fun x y hy' h0 ↦ hy0 y hy' (by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        sub_zero, Complex.zero_im] at him
      exact him)
  have hHx_deriv : ∀ x y, y ∈ Icc y₁ y₂ → HasDerivAt (fun t ↦ H t y) (Hx x y) x :=
    fun x y hy' ↦ by
      have hzx : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + (y : ℂ) * I) - (lam : ℂ)) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)).sub_const (lam : ℂ)
      have hRx : HasDerivAt (fun t ↦ R t y) (-(R x y ^ 2)) x := by
        convert hzx.inv (hzne x y hy') using 1; dsimp only [R]; field_simp [hzne x y hy']
      exact (hasDerivAt_almostAnalyticExt_x hf hχ x y).mul hRx
  have hHy_deriv : ∀ x y, y ∈ Icc y₁ y₂ → HasDerivAt (fun s ↦ H x s) (Hy x y) y :=
    fun x y hy' ↦ by
      have hzy : HasDerivAt (fun s : ℝ ↦ ((x : ℂ) + (s : ℂ) * I) - (lam : ℂ)) I y := by
        simpa using
          (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)).sub_const (lam : ℂ)
      have hRy : HasDerivAt (fun s ↦ R x s) (-I * R x y ^ 2) y := by
        convert hzy.inv (hzne x y hy') using 1; dsimp only [R]; field_simp [hzne x y hy']
      exact (hasDerivAt_almostAnalyticExt_y hχ q x y).mul hRy
  have hsum_eq : ∀ x y, Hx x y + I * Hy x y = 2 * dbarAlmostAnalyticExt f χ q x y * R x y := by
    intro x y; have h1 := fx_add_I_mul_fy_eq_two_mul_dbar f χ q x y; dsimp only [Hx, Hy, fx, fy]
    calc _ = (fx x y + I * fy x y) * R x y +
            almostAnalyticExt f χ q x y * R x y ^ 2 * (-1 - I * I) := by ring
      _ = _ := by rw [h1, Complex.I_mul_I]; ring
  have hR_all : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 p.2) (univ ×ˢ Icc y₁ y₂) :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) |>.sub
      continuous_const).continuousOn.inv₀ fun p hp ↦ hzne p.1 p.2 hp.2
  have hR_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂) :=
    hR_all.mono (Set.prod_mono (subset_univ _) Subset.rfl)
  have hftilde_cont := continuous_almostAnalyticExt hf hχ
  have hratio : Continuous (fun p : ℝ × ℝ ↦ p.2 / realBracket p.1) :=
    continuous_snd.div (continuous_realBracket.comp continuous_fst)
      fun p ↦ realBracket_ne_zero p.1
  have hfx_cont : Continuous (fun p : ℝ × ℝ ↦ fx p.1 p.2) := by
    have hc1 := Complex.continuous_ofReal.comp ((hχ.continuous_deriv.comp hratio).mul
      (((continuous_fst.mul continuous_snd).div
        ((continuous_realBracket.comp continuous_fst).pow 3)
        fun p ↦ pow_ne_zero 3 (realBracket_ne_zero p.1)).neg))
    have hc3 : Continuous (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) :=
      continuous_finsetSum _ fun k hk ↦ ((Complex.continuous_ofReal.comp
        ((hf.continuous_iteratedDeriv (k + 1) (by
          have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ q + 1))).comp
          continuous_fst)).mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow k)).div_const _
    exact (hc1.mul (continuous_taylorSum hf le_rfl)).add
      ((Complex.continuous_ofReal.comp (hχ.continuous.comp hratio)).mul hc3)
  have hfy_cont : Continuous (fun p : ℝ × ℝ ↦ fy p.1 p.2) := by
    have hc1 := Complex.continuous_ofReal.comp ((hχ.continuous_deriv.comp hratio).mul
      ((continuous_realBracket.comp continuous_fst).inv₀ fun p ↦ realBracket_ne_zero p.1))
    have hc3 : Continuous (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range q,
        ((iteratedDeriv (k + 1) f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) :=
      continuous_finsetSum _ fun k hk ↦ ((Complex.continuous_ofReal.comp
        ((hf.continuous_iteratedDeriv (k + 1) (by
          have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ q + 1))).comp
          continuous_fst)).mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow k)).div_const _
    exact (hc1.mul (continuous_taylorSum hf le_rfl)).add
      ((Complex.continuous_ofReal.comp (hχ.continuous.comp hratio)).mul
        (continuous_const.mul hc3))
  have hHx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hx p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂) :=
    (hfx_cont.continuousOn.mul hR_cont).add (hftilde_cont.continuousOn.mul (hR_cont.pow 2).neg)
  have hHy_all : ContinuousOn (fun p : ℝ × ℝ ↦ Hy p.1 p.2) (univ ×ˢ Icc y₁ y₂) :=
    (hfy_cont.continuousOn.mul hR_all).add
      (hftilde_cont.continuousOn.mul (continuousOn_const.mul (hR_all.pow 2)))
  have hHy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hy p.1 p.2) (Icc A B ×ˢ Icc y₁ y₂) :=
    hHy_all.mono (Set.prod_mono (subset_univ _) Subset.rfl)
  have hHx_int_x : ∀ y ∈ Icc y₁ y₂, IntervalIntegrable (fun x ↦ Hx x y) volume A B :=
    fun y hy' ↦ (hHx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨by simpa [uIcc_of_le hAB] using hx, hy'⟩).intervalIntegrable
  have hHy_int_x : ∀ y ∈ Icc y₁ y₂, IntervalIntegrable (fun x ↦ Hy x y) volume A B :=
    fun y hy' ↦ (hHy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨by simpa [uIcc_of_le hAB] using hx, hy'⟩).intervalIntegrable
  have hHy_int_y : ∀ x ∈ Icc A B, IntervalIntegrable (fun y ↦ Hy x y) volume y₁ y₂ :=
    fun x hx ↦ (hHy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy' ↦ ⟨hx, by simpa [uIcc_of_le hy] using hy'⟩).intervalIntegrable
  have hside_int_y : IntervalIntegrable (fun y ↦ H B y - H A y) volume y₁ y₂ :=
    (((hftilde_cont.continuousOn.mul hR_cont).comp
        (continuousOn_const.prodMk continuous_id.continuousOn)
        fun y hy' ↦ ⟨right_mem_Icc.mpr hAB, hy'⟩).sub
      ((hftilde_cont.continuousOn.mul hR_cont).comp
        (continuousOn_const.prodMk continuous_id.continuousOn)
        fun y hy' ↦ ⟨left_mem_Icc.mpr hAB, hy'⟩)).intervalIntegrable_of_Icc hy
  have hIHy_int_y : IntervalIntegrable (fun y ↦ I * ∫ x in A..B, Hy x y) volume y₁ y₂ := by
    have hcont : ContinuousOn (fun y ↦ ∫ x in A..B, Hy x y) (Icc y₁ y₂) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y : Icc y₁ y₂ ↦ fun x ↦ Hy x y) ?_ A B
      rw [continuousOn_iff_continuous_domRestrict] at hHy_all
      exact hHy_all.comp (Continuous.subtype_mk
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        fun p ↦ ⟨trivial, p.1.2⟩)
    exact (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hy
  have hinner_eq : ∀ y ∈ Icc y₁ y₂,
      ∫ x in A..B, 2 * dbarAlmostAnalyticExt f χ q x y * R x y =
        (H B y - H A y) + I * ∫ x in A..B, Hy x y := fun y hy' ↦ by
    have hrew : (fun x ↦ 2 * dbarAlmostAnalyticExt f χ q x y * R x y) =
        fun x ↦ Hx x y + I * Hy x y := funext fun x ↦ (hsum_eq x y).symm
    rw [hrew, intervalIntegral.integral_add (hHx_int_x y hy') ((hHy_int_x y hy').const_mul I),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hHx_deriv x y hy')
        (hHx_int_x y hy'), intervalIntegral.integral_const_mul]
  calc ∫ y in y₁..y₂, ∫ x in A..B, 2 * dbarAlmostAnalyticExt f χ q x y * R x y
      = ∫ y in y₁..y₂, ((H B y - H A y) + I * ∫ x in A..B, Hy x y) :=
          intervalIntegral.integral_congr fun y hy' ↦
            hinner_eq y (by simpa [uIcc_of_le hy] using hy')
    _ = (∫ y in y₁..y₂, (H B y - H A y)) + I * ∫ y in y₁..y₂, ∫ x in A..B, Hy x y := by
          rw [intervalIntegral.integral_add hside_int_y hIHy_int_y,
            intervalIntegral.integral_const_mul]
    _ = (∫ y in y₁..y₂, (H B y - H A y)) + I * ∫ x in A..B, ∫ y in y₁..y₂, Hy x y := by
          rw [intervalIntegral_swap_of_continuousOn hAB hy hHy_cont]
    _ = (∫ y in y₁..y₂, (H B y - H A y)) + I * ∫ x in A..B, (H x y₂ - H x y₁) := by
          congr 2; refine intervalIntegral.integral_congr fun x hx ↦ ?_
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y hy' ↦ hHy_deriv x y (by simpa [uIcc_of_le hy] using hy'))
            (hHy_int_y x (by simpa [uIcc_of_le hAB] using hx))

/-- **Punctured interval integral limit**: if `F : ℝ → ℂ` is integrable on `[-Y, Y]` and a.e.
bounded by `M ≥ 0` on `( -Y, Y ]`, then the symmetric punctured integral
`∫_{-Y}^{-ε} F + ∫_{ε}^{Y} F` converges to `∫_{-Y}^{Y} F` as `ε → 0⁺`. -/
theorem tendsto_punctured_intervalIntegral {F : ℝ → ℂ} {Y M : ℝ} (hY : 0 < Y) (hM : 0 ≤ M)
    (hF_int : IntervalIntegrable F volume (-Y) Y)
    (hF_bd : ∀ᵐ y ∂(volume.restrict (Ioc (-Y) Y)), ‖F y‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ (∫ y in (-Y)..(-ε), F y) + ∫ y in ε..Y, F y) (𝓝[>] 0)
      (𝓝 (∫ y in (-Y)..Y, F y)) := by
  refine Metric.tendsto_nhds.mpr fun δ0 hδ0 ↦ ?_
  filter_upwards
    [Ioo_mem_nhdsGT (lt_min hY (div_pos hδ0 (by positivity : 0 < 2 * (M + 1))))] with ε hε
  have hε0 : 0 < ε := hε.1
  have hεY : ε < Y := hε.2.trans_le (min_le_left _ _)
  have h1 : (∫ y in (-Y)..(-ε), F y) + ∫ y in (-ε)..Y, F y = ∫ y in (-Y)..Y, F y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (by linarith : -Y ≤ Y)]; exact ⟨by linarith, by linarith⟩)))
      (hF_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith : -Y ≤ Y)]; exact ⟨by linarith, by linarith⟩)
        right_mem_uIcc))
  have h2 : (∫ y in (-ε)..ε, F y) + ∫ y in ε..Y, F y = ∫ y in (-ε)..Y, F y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith : -Y ≤ Y)]; exact ⟨by linarith, by linarith⟩)
        (by rw [uIcc_of_le (by linarith : -Y ≤ Y)]; exact ⟨by linarith, hεY.le⟩)))
      (hF_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith : -Y ≤ Y)]; exact ⟨by linarith, hεY.le⟩) right_mem_uIcc))
  have hdiff : ((∫ y in (-Y)..(-ε), F y) + ∫ y in ε..Y, F y) - ∫ y in (-Y)..Y, F y =
      -∫ y in (-ε)..ε, F y := by
    linear_combination h1 + h2
  rw [dist_eq_norm, hdiff, norm_neg, intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
  have hnt : ‖∫ x in Ioc (-ε) ε, F x‖ ≤ ∫ _ in Ioc (-ε) ε, M :=
    norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (by linarith) hεY.le) hF_bd)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith : -ε ≤ ε),
    show ε - -ε = 2 * ε by ring] at hnt
  have hlt :=
    (lt_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp (hε.2.trans_le (min_le_right _ _))
  exact hnt.trans_lt (by nlinarith)

/-- **Horizontal Cauchy-modulus bound**: for `A ≤ B` and `ε > 0`,
`∫_A^B (ε / ‖x + i ε - λ‖) dx ≤ (B - A + 2) √ε`. -/
theorem integral_eps_div_norm_sub_le {A B lam ε : ℝ} (hAB : A ≤ B) (hε : 0 < ε) :
    ∫ x in A..B, ε / ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖ ≤ (B - A + 2) * √ε := by
  let S : Set ℝ := Icc (lam - √ε) (lam + √ε)
  have hpt : ∀ x : ℝ, ε / ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖ ≤
      √ε + S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    have him : ε ≤ ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖ := by
      simpa [abs_of_pos hε] using Complex.abs_im_le_norm (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))
    have hre : |x - lam| ≤ ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      linarith [(div_le_one (hε.trans_le him)).mpr him, Real.sqrt_nonneg ε]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hgt : √ε < |x - lam| := by
        rw [lt_abs]; by_contra hnot; push Not at hnot; exact hx ⟨by linarith, by linarith⟩
      exact (div_le_div_of_nonneg_left hε.le (Real.sqrt_pos.mpr hε)
        (hgt.le.trans hre)).trans_eq Real.div_sqrt
  have hint_ind : IntegrableOn (S.indicator (fun _ ↦ (1 : ℝ))) (Ioc A B) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  rw [intervalIntegral.integral_of_le hAB]
  calc ∫ x in Ioc A B, ε / ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖
      ≤ ∫ x in Ioc A B, (√ε + S.indicator (fun _ ↦ (1 : ℝ)) x) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hint_ind) (.of_forall hpt)
    _ = (∫ _ in Ioc A B, √ε) + ∫ x in Ioc A B, S.indicator (fun _ ↦ (1 : ℝ)) x :=
        integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_ind
    _ ≤ (B - A) * √ε + 2 * √ε := by
        have h1 : ∫ _ in Ioc A B, √ε = (B - A) * √ε := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hAB]
        have h2 : ∫ x in Ioc A B, S.indicator (fun _ ↦ (1 : ℝ)) x ≤ 2 * √ε := by
          calc _ ≤ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x :=
                setIntegral_le_integral
                  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
                    measurableSet_Icc)
                  (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
            _ = 2 * √ε := by
                rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
                  Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg ε])]; ring
        linarith
    _ = (B - A + 2) * √ε := by ring

/-- **Poisson kernel interval integral**: for `ε > 0`,
`∫_A^B (ε / ((x - λ)^2 + ε^2)) dx = arctan((B - λ) / ε) - arctan((A - λ) / ε)`. -/
theorem integral_poisson_eq_arctan_sub {A B lam ε : ℝ} (hε : 0 < ε) :
    ∫ x in A..B, ε / ((x - lam) ^ 2 + ε ^ 2) =
      Real.arctan ((B - lam) / ε) - Real.arctan ((A - lam) / ε) := by
  have hderiv : ∀ x ∈ uIcc A B,
      HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - lam) / ε)) (ε / ((x - lam) ^ 2 + ε ^ 2)) x := by
    intro x _
    refine ((((hasDerivAt_id x).sub_const lam).div_const ε).arctan).congr_deriv ?_
    dsimp only [id]; field_simp [hε.ne']; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').intervalIntegrable
      _ _)

end CauchyRectangle
end LinearPMap
end
