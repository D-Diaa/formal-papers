/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

/-!
# Uniform Newman Tauberian theorem and pole extraction on the 1-line

This module establishes, under standard Lean axioms, a uniform version of Newman's Tauberian
theorem for bounded Laplace transforms on compact subsets of the imaginary axis, and applies it
via Abel summation to Dirichlet polynomials on compact subsets of the line `re s = 1`, covering
both the holomorphic case (mean value `0`) and the simple-pole case (mean value `κ`).

## Main declarations

* `PaperLib.LSeries.tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul`: uniform convergence of
  truncated Laplace transforms `∫ t in 0..T, f t * cexp (-z * t)` to a holomorphic continuation `G`
  on compact subsets of `{z : ℂ | z.re = 0}`.
* `PaperLib.LSeries.tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul_of_analyticAt`: pointwise
  analyticity variant on the imaginary axis.
* `PaperLib.LSeries.sum_Icc_div_cpow_eq_add_mul_integral`: Abel summation expressing a Dirichlet
  polynomial `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / n ^ s` in terms of the truncated Laplace transform of
  `t ↦ exp (-t) * ∑ n ∈ Finset.Icc 1 ⌊exp t⌋₊, a n`.
* `PaperLib.LSeries.integral_Ici_exp_neg_mul_sum_eq_LSeries_div`: identification of the Laplace
  transform of `t ↦ exp (-t) * ∑ n ∈ Finset.Icc 1 ⌊exp t⌋₊, a n` with `L / (1 + z)` for
  `0 < z.re`.
* `PaperLib.LSeries.tendstoUniformlyOn_sum_Icc_div_cpow_of_tendsto_zero`: uniform convergence of
  Dirichlet polynomials on compact subsets of `{s : ℂ | s.re = 1}` when the partial sums satisfy
  `A(x) / x → 0` and the Dirichlet series extends analytically across `re s = 1`.
* `PaperLib.LSeries.poleRemainder` and `PaperLib.LSeries.poleRemainder_def`: explicit remainder in
  the simple-pole decomposition of a Dirichlet polynomial on `{s : ℂ | s.re = 1}`.
* `PaperLib.LSeries.sum_Icc_div_cpow_eq_pole_add_poleRemainder`: exact pole decomposition for
  `1 ≤ x` and `s ≠ 1`.
* `PaperLib.LSeries.analyticAt_poleRemainder`: analyticity of `poleRemainder` at points where `H`
  is analytic (for `0 < x`).
* `PaperLib.LSeries.tendstoUniformlyOn_poleRemainder`: uniform convergence of `poleRemainder` to `0`
  on compact subsets of `{s : ℂ | s.re = 1}`.

## References

* D. J. Newman, *Simple Analytic Proof of the Prime Number Theorem*, The American Mathematical
  Monthly **87** (1980), no. 9, 693–696, `doi:10.1080/00029890.1980.11995126`.
* D. Zagier, *Newman's Short Proof of the Prime Number Theorem*, The American Mathematical Monthly
  **104** (1997), no. 8, 705–708, `doi:10.1080/00029890.1997.11990704`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics **163**, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
-/

public section

open Filter MeasureTheory Set Metric Complex TauCeti TauCeti.LSeries
open scoped Topology Real Interval

namespace PaperLib.LSeries

/-! ### Uniform Newman Tauberian theorem for Laplace transforms -/

/-- Thickening a vertical segment of height `R + B + 1` inside an open set `Ω` containing the
closed right half-plane yields a uniform detour width `δ > 0` and an open convex rectangle
`U ⊆ Ω` containing every translate `z + circleMap 0 R θ` and `z + newmanDetour R δ s` for
`z.re = 0` and `|z.im| ≤ B`. -/
private theorem exists_convex_newmanDetour_subset_uniform {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω) {R B : ℝ} (hR : 0 ≤ R) :
    ∃ δ > 0, ∃ U ⊆ Ω, IsOpen U ∧ Convex ℝ U ∧
      (∀ z : ℂ, z.re = 0 → |z.im| ≤ B →
        ∀ θ ∈ Icc (-π / 2) (π / 2), z + circleMap 0 R θ ∈ U) ∧
      (∀ z : ℂ, z.re = 0 → |z.im| ≤ B →
        ∀ s ∈ Icc (-1 : ℝ) 1, z + newmanDetour R δ s ∈ U) := by
  set K₀ : Set ℂ := {w | w.re = 0} ∩ closedBall 0 (R + B + 1)
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall 0 (R + B + 1)).inter_left (isClosed_eq continuous_re continuous_const)
  obtain ⟨r, hr, hrΩ⟩ := hK₀.exists_thickening_subset_open hΩ
    fun w hw ↦ hcover (le_of_eq hw.1.symm)
  set η := min r 1
  have hη : 0 < η := lt_min hr one_pos
  have hηr : η ≤ r := min_le_left r 1
  have hη1 : η ≤ 1 := min_le_right r 1
  set U : Set ℂ :=
    {w | -η < w.re} ∩ ({w | -(R + B + η) < w.im} ∩ {w | w.im < R + B + η})
  refine ⟨η / 2, half_pos hη, U, fun w hw ↦ ?_, ?_, ?_,
    fun z hzre hzim θ hθ ↦ ?_, fun z hzre hzim s hs ↦ ?_⟩
  · obtain ⟨hw1, hw2, hw3⟩ := hw
    rcases le_or_gt 0 w.re with h0 | h0
    · exact hcover h0
    refine hrΩ (mem_thickening_iff.mpr ⟨w.im * I, ⟨by simp, ?_⟩, ?_⟩)
    · rw [mem_closedBall, dist_zero_right, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> simp only [mem_ofPred_eq] at hw2 hw3 <;> linarith
    · have he : w - w.im * I = w.re := by
        nth_rewrite 1 [← re_add_im w]
        ring
      rw [dist_eq_norm, he, norm_real, Real.norm_eq_abs, abs_of_neg h0]
      simp only [mem_ofPred_eq] at hw1
      linarith
  · exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const))
  · exact (convex_halfSpace_re_gt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  · have hc := circleMap_mem_closedBall (0 : ℂ) hR θ
    rw [mem_closedBall, dist_zero_right] at hc
    have him := abs_le.mp ((abs_im_le_norm _).trans hc)
    have hre : 0 ≤ (circleMap 0 R θ).re := by
      rw [circleMap_zero_re]
      exact mul_nonneg hR (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    have hzim' := abs_le.mp hzim
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mem_ofPred_eq, add_re, add_im, hzre, zero_add] <;>
      linarith [him.1, him.2, hzim'.1, hzim'.2]
  · have hs2 : 1 - s ^ 2 ≤ 1 := by nlinarith
    have hs2' : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hRs : |R * s| ≤ R := by
      rw [abs_mul, abs_of_nonneg hR]
      exact mul_le_of_le_one_right hR (abs_le.mpr hs)
    have hzim' := abs_le.mp hzim
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mem_ofPred_eq, add_re, add_im, hzre, zero_add, newmanDetour_re, newmanDetour_im]
    · nlinarith
    · linarith [neg_abs_le (R * s), le_abs_self (R * s), hzim'.1, hzim'.2]
    · linarith [neg_abs_le (R * s), le_abs_self (R * s), hzim'.1, hzim'.2]

/-- Uniform Newman contour estimate at a point `z` with `z.re = 0`: shifting `f` by `cexp (-z * t)`
and `G` by `w ↦ G (z + w)` yields the same semicircle bound `2 * M / R` plus the translated detour
integral. -/
private theorem norm_sub_intervalIntegral_mul_cexp_le_detour {f : ℝ → ℂ} {G : ℂ → ℂ}
    {M R δ T : ℝ} {U : Set ℂ} {z : ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hLaplace : ∀ w : ℂ, 0 < w.re → G w = ∫ t in Ici (0 : ℝ), f t * cexp (-w * t))
    (hz : z.re = 0) (hR : 0 < R) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hU : IsOpen U) (hconv : Convex ℝ U) (hG : DifferentiableOn ℂ G U)
    (hcirc : ∀ θ ∈ Icc (-π / 2) (π / 2), z + circleMap 0 R θ ∈ U)
    (hdet : ∀ s ∈ Icc (-1 : ℝ) 1, z + newmanDetour R δ s ∈ U) :
    ‖G z - ∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖ ≤
      2 * M / R + ‖(∫ s in (-1 : ℝ)..1,
        deriv (newmanDetour R δ) s *
          (G (z + newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
            (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) /
          (2 * π * I)‖ := by
  let fz : ℝ → ℂ := fun t ↦ f t * cexp (-z * t)
  let Gz : ℂ → ℂ := fun w ↦ G (z + w)
  let Uz : Set ℂ := (fun w ↦ z + w) ⁻¹' U
  have hfz_meas : AEStronglyMeasurable fz (volume.restrict (Ici 0)) :=
    (aestronglyMeasurable_mul_cexp_neg_mul_iff z).mpr hf
  have hfz_bound : ∀ t ∈ Ici (0 : ℝ), ‖fz t‖ ≤ M := by
    intro t ht
    simp only [fz, norm_mul, Complex.norm_exp, re_mul_ofReal, neg_re, hz, neg_zero, zero_mul,
      Real.exp_zero, mul_one]
    exact hbound t ht
  have hGz_lap : ∀ w : ℂ, 0 < w.re → Gz w = ∫ t in Ici (0 : ℝ), fz t * cexp (-w * t) := by
    intro w hw
    have hre : 0 < (z + w).re := by simp [hz, hw]
    rw [show Gz w = G (z + w) from rfl, hLaplace (z + w) hre]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    simp only [fz, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hUz_open : IsOpen Uz := hU.preimage (continuous_const.add continuous_id)
  have hUz_conv : Convex ℝ Uz := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hmem : a • (z + w₁) + b • (z + w₂) ∈ U := hconv hw₁ hw₂ ha hb hab
    have heq : z + (a • w₁ + b • w₂) = a • (z + w₁) + b • (z + w₂) := by
      simp only [Complex.real_smul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -z * hab'
    simpa only [Uz, mem_preimage, heq] using hmem
  have hGz_diff : DifferentiableOn ℂ Gz Uz :=
    hG.comp (differentiable_const z |>.add differentiable_id).differentiableOn fun _ hw ↦ hw
  have hid := integral_right_semicircle_add_integral_newmanDetour_mul_kernel
    (f := fz) (G := Gz) (T := T) hR hδ hUz_open hUz_conv hGz_diff hcirc hdet
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hR' := norm_integral_right_semicircle_mul_kernel_le hfz_meas hfz_bound hGz_lap hR hT
  have hL' := norm_integral_left_semicircle_mul_kernel_le (f := fz)
    (fun t ht ↦ hfz_bound t ht.1) hR hT
  have hGz0 : Gz 0 = G z := by simp [Gz]
  rw [hGz0] at hid
  rw [← mul_div_cancel_left₀ (G z - ∫ t in (0 : ℝ)..T, fz t) h2πI,
    eq_sub_of_add_eq hid.symm, sub_div, add_div]
  refine (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans ?_
  linarith [show 2 * M / R = M / R + M / R by ring]

/-- The real detour decay integral
`∫ s in -1..1, ‖deriv γ s * (1 + (γ s)² / R²) / γ s‖ * exp (-(T * δ * (1 - s²)))`
tends to `0` as `T → ∞`. -/
private theorem tendsto_integral_newmanDetour_norm_mul_exp {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    Tendsto (fun T : ℝ ↦ ∫ s in (-1 : ℝ)..1,
      ‖deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
        newmanDetour R δ s‖ * Real.exp (-(T * δ * (1 - s ^ 2)))) atTop (𝓝 0) := by
  set γ := newmanDetour R δ
  set g : ℝ → ℝ := fun s ↦ ‖deriv γ s * (1 + γ s ^ 2 / (R : ℂ) ^ 2) / γ s‖
  have hI : [[(-1 : ℝ), 1]] = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hg_cont : ContinuousOn g [[(-1 : ℝ), 1]] := by
    have hγ' : Continuous (deriv γ) := by
      rw [funext (deriv_newmanDetour R δ)]
      fun_prop
    exact ((hγ'.continuousOn.mul (by fun_prop)).div (continuous_newmanDetour R δ).continuousOn
      fun s _ ↦ newmanDetour_ne_zero hR.ne' hδ.ne' s).norm
  have hF_cont (T : ℝ) : ContinuousOn
      (fun s ↦ g s * Real.exp (-(T * δ * (1 - s ^ 2)))) [[(-1 : ℝ), 1]] :=
    hg_cont.mul (by fun_prop)
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume) (a := -1) (b := 1)
    (F := fun (T : ℝ) s ↦ g s * Real.exp (-(T * δ * (1 - s ^ 2))))
    (f := fun _ ↦ (0 : ℝ)) g
    (.of_forall fun T ↦ ((hF_cont T).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((eventually_ge_atTop 0).mono fun T hT ↦ .of_forall fun s hs ↦ by
      have hs' : s ∈ Icc (-1 : ℝ) 1 := hI ▸ uIoc_subset_uIcc hs
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      nlinarith [mul_nonneg hT hδ.le])
    hg_cont.intervalIntegrable ?_
  · rw [intervalIntegral.integral_zero] at hlim
    exact hlim
  · filter_upwards [Measure.ae_ne volume 1] with s hs1 hs
    rw [uIoc_of_le (by norm_num)] at hs
    have hpos : 0 < δ * (1 - s ^ 2) := mul_pos hδ (by nlinarith [hs.1, lt_of_le_of_ne hs.2 hs1])
    have hneg : -(δ * (1 - s ^ 2)) < 0 := neg_lt_zero.mpr hpos
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg hneg)).const_mul (g s)
    rw [mul_zero] at h
    refine h.congr fun T ↦ ?_
    simp only [Function.comp_apply, id_eq]
    congr 2
    ring

/-- **Uniform Newman Tauberian theorem for bounded Laplace transforms.** Let `f : ℝ → ℂ` be
measurable and bounded by `M` on `[0, ∞)`, and let `G` be holomorphic on an open set `Ω`
containing the closed right half-plane `0 ≤ re z`, agreeing with the Laplace transform of `f` on
`0 < re z`. Then the truncated Laplace transforms `z ↦ ∫ t in 0..T, f t * exp (-z * t)` converge
uniformly to `G` on every compact subset `K` of the imaginary axis `re z = 0` as `T → ∞`. -/
theorem tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul
    {f : ℝ → ℂ} {G : ℂ → ℂ} {M : ℝ} {Ω K : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))
    (hK_compact : IsCompact K) (hK_sub : K ⊆ {z : ℂ | z.re = 0}) :
    TendstoUniformlyOn
      (fun (T : ℝ) (z : ℂ) ↦ ∫ t in (0 : ℝ)..T, f t * cexp (-z * t))
      G atTop K := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (mem_Ici.mpr le_rfl))
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp [tendstoUniformlyOn_empty]
  -- Extract a uniform bound `B ≥ 0` on `|z.im|` over the compact set `K`.
  obtain ⟨B, hB_bound⟩ := hK_compact.isBounded.subset_closedBall 0
  have hK_im : ∀ z ∈ K, |z.im| ≤ max B 0 := fun z hz ↦ by
    have h : ‖z‖ ≤ B := by simpa [mem_closedBall, dist_zero_right] using hB_bound hz
    exact (abs_im_le_norm z).trans (h.trans (le_max_left _ _))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Choose `R > 0` with `2 * M / R ≤ ε / 2`.
  set R : ℝ := 4 * (M + 1) / ε
  have hR : 0 < R := by positivity
  have hMR : 2 * M / R ≤ ε / 2 := by
    rw [div_le_iff₀ hR]
    simp only [R]
    field_simp
    nlinarith
  obtain ⟨δ, hδ, U, hUΩ, hU, hconv, hcirc, hdet⟩ :=
    exists_convex_newmanDetour_subset_uniform hΩ hcover hR.le (B := max B 0)
  -- Bound `‖G (z + newmanDetour R δ s)‖` uniformly on the compact set `K ×ˢ [-1, 1]`.
  have hcomp_prod : IsCompact (K ×ˢ Icc (-1 : ℝ) 1) := hK_compact.prod isCompact_Icc
  have hG_cont_prod : ContinuousOn (fun p : ℂ × ℝ ↦ ‖G (p.1 + newmanDetour R δ p.2)‖)
      (K ×ˢ Icc (-1 : ℝ) 1) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ p.1 + newmanDetour R δ p.2)
        (K ×ˢ Icc (-1 : ℝ) 1) :=
      (continuous_fst.add ((continuous_newmanDetour R δ).comp continuous_snd)).continuousOn
    exact (hG.continuousOn.comp hmap fun p hp ↦
      hUΩ (hdet p.1 (hK_sub hp.1) (hK_im p.1 hp.1) p.2 hp.2)).norm
  obtain ⟨CG, hCG_bound⟩ := hcomp_prod.exists_bound_of_continuousOn hG_cont_prod
  set C : ℝ := max CG 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hG_le : ∀ z ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1, ‖G (z + newmanDetour R δ s)‖ ≤ C := by
    intro z hz s hs
    have h := hCG_bound (z, s) ⟨hz, hs⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  -- The uniform real detour bound tends to `0`.
  have hdet_lim : Tendsto (fun T : ℝ ↦
      (C / (2 * π)) * ∫ s in (-1 : ℝ)..1,
        ‖deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
          newmanDetour R δ s‖ * Real.exp (-(T * δ * (1 - s ^ 2)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_newmanDetour_norm_mul_exp hR hδ).const_mul (C / (2 * π))
  filter_upwards [eventually_ge_atTop 0,
    hdet_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with T hT hTdet z hz
  rw [dist_eq_norm]
  have hmain := norm_sub_intervalIntegral_mul_cexp_le_detour hf hbound hLaplace
    (hK_sub hz) hR hδ hT hU hconv (hG.mono hUΩ)
    (hcirc z (hK_sub hz) (hK_im z hz)) (hdet z (hK_sub hz) (hK_im z hz))
  -- Bound the detour term uniformly in `z ∈ K`.
  have hdet_z :
      ‖(∫ s in (-1 : ℝ)..1,
        deriv (newmanDetour R δ) s *
          (G (z + newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
            (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) /
          (2 * π * I)‖ ≤
      (C / (2 * π)) * ∫ s in (-1 : ℝ)..1,
        ‖deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
          newmanDetour R δ s‖ * Real.exp (-(T * δ * (1 - s ^ 2))) := by
    rw [norm_div, norm_mul, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
      (.of_forall fun s hs ↦ ?_) ?_
    · have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hrew : deriv (newmanDetour R δ) s *
          (G (z + newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
            (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s) =
          G (z + newmanDetour R δ s) *
            (deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
              newmanDetour R δ s) * cexp (T * newmanDetour R δ s) := by ring
      rw [hrew, norm_mul, norm_mul, Complex.norm_exp, re_ofReal_mul, newmanDetour_re]
      have hexp_eq : T * -(δ * (1 - s ^ 2)) = -(T * δ * (1 - s ^ 2)) := by ring
      rw [hexp_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hG_le z hz s hs') (norm_nonneg _)) (Real.exp_pos _).le
    · have hγ' : Continuous (deriv (newmanDetour R δ)) := by
        rw [funext (deriv_newmanDetour R δ)]
        fun_prop
      have hcont : ContinuousOn (fun s ↦
          C * (‖deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
            newmanDetour R δ s‖ * Real.exp (-(T * δ * (1 - s ^ 2))))) [[(-1 : ℝ), 1]] :=
        continuousOn_const.mul ((((hγ'.continuousOn.mul (by fun_prop)).div
          (continuous_newmanDetour R δ).continuousOn
          fun s _ ↦ newmanDetour_ne_zero hR.ne' hδ.ne' s).norm).mul (by fun_prop))
      exact hcont.intervalIntegrable
  linarith

/-- **Uniform Newman Tauberian theorem, with a pointwise analyticity hypothesis.** Let `f : ℝ → ℂ`
be measurable and bounded on `[0, ∞)`, and let `G` agree with the Laplace transform of `f` on
`0 < re z` and be analytic at every point of `re z = 0`. Then the truncated Laplace transforms
converge uniformly to `G` on every compact subset `K` of `re z = 0` as `T → ∞`. -/
theorem tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul_of_analyticAt
    {f : ℝ → ℂ} {G : ℂ → ℂ} {M : ℝ} {K : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hG : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G z)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))
    (hK_compact : IsCompact K) (hK_sub : K ⊆ {z : ℂ | z.re = 0}) :
    TendstoUniformlyOn
      (fun (T : ℝ) (z : ℂ) ↦ ∫ t in (0 : ℝ)..T, f t * cexp (-z * t))
      G atTop K := by
  obtain ⟨Ω, hΩ, hcover, hGΩ⟩ := (TauCeti.exists_isOpen_differentiableOn_iff_analyticAt
    ((differentiableOn_integral_mul_cexp_neg_mul hbound).congr hLaplace)).mpr hG
  exact tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul
    hf hbound hΩ hcover hGΩ hLaplace hK_compact hK_sub

/-! ### Abel summation and the Laplace transform of `t ↦ exp (-t) A(exp t)` -/

/-- The step function `t ↦ (exp (-t) : ℂ) * ∑ n ∈ Icc 1 ⌊exp t⌋₊, a n` is measurable. -/
private theorem aestronglyMeasurable_exp_neg_mul_sum (a : ℕ → ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)))
      (volume.restrict (Ici 0)) := by
  have h1 : Measurable (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp measurable_neg)
  have h2 : Measurable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) :=
    (measurable_from_nat (f := fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n)).comp
      Real.measurable_exp.nat_floor
  exact (h1.mul h2).aestronglyMeasurable

/-- The step function `t ↦ (exp (-t) : ℂ) * ∑ n ∈ Icc 1 ⌊exp t⌋₊, a n` is bounded on `[0, T]`
for every `T`, hence interval integrable on `[0, T]`. -/
private theorem intervalIntegrable_exp_neg_mul_sum (a : ℕ → ℂ) (T : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)))
      volume 0 T := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)))
      (volume.restrict (uIoc 0 T)) := by
    have h1 : Measurable (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp measurable_neg)
    have h2 : Measurable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) :=
      (measurable_from_nat (f := fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n)).comp
        Real.measurable_exp.nat_floor
    exact (h1.mul h2).aestronglyMeasurable
  set C : ℝ := Real.exp (max 0 (-T)) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (max 0 T)⌋₊, ‖a n‖
  refine intervalIntegrable_iff.mpr (Integrable.mono' (integrableOn_const (C := C)
    (hs := measure_Ioc_lt_top.ne)) hmeas ?_)
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  have ht' : t ∈ uIcc 0 T := uIoc_subset_uIcc ht
  have ht_lo : min 0 T ≤ t := ht'.1
  have ht_hi : t ≤ max 0 T := ht'.2
  have hfloor : ⌊Real.exp t⌋₊ ≤ ⌊Real.exp (max 0 T)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.mpr ht_hi)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
  · rcases le_total 0 T with hT | hT
    · rw [min_eq_left hT] at ht_lo
      exact (neg_nonpos.mpr ht_lo).trans (le_max_left 0 (-T))
    · rw [min_eq_right hT] at ht_lo
      exact (neg_le_neg ht_lo).trans (le_max_right 0 (-T))
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hfloor) fun _ _ _ ↦ norm_nonneg _)

/-- **Abel summation into a truncated Laplace transform.** For any sequence `a : ℕ → ℂ`, complex
exponent `s`, and cutoff `x ≥ 1`,
`∑_{1 ≤ n ≤ x} a n / n ^ s` equals `x ^ (1 - s) * (A(x) / x)` plus
`s * ∫_0^{log x} e^{-t} A(e^t) e^{-(s-1)t} dt`, where `A(u) = ∑_{1 ≤ n ≤ u} a n`. -/
theorem sum_Icc_div_cpow_eq_add_mul_integral (a : ℕ → ℂ) (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ) ^ s =
      (x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) +
        s * ∫ t in (0 : ℝ)..Real.log x,
          ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) *
            cexp (-(s - 1) * t) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  -- Handle `s = 0` directly, since `x ^ (-0) = 1` has zero derivative.
  rcases eq_or_ne s 0 with rfl | _
  · simp only [cpow_zero, div_one, sub_zero, cpow_one, zero_mul, add_zero]
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hx0.ne')]
  -- Apply Mathlib's `sum_mul_eq_sub_integral_mul₀` to `c n = if n = 0 then 0 else a n`
  -- and `g u = (u : ℂ) ^ (-s)`.
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n
  have hc0 : c 0 = 0 := by simp [c]
  have hsum_c : ∀ u : ℝ, ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, a k := by
    intro u
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [c, (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1).ne']
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s)
  have hg_diff : ∀ u ∈ Icc (1 : ℝ) x, DifferentiableAt ℝ g u := fun u hu ↦
    differentiableAt_id.ofReal_cpow_const (-s)
      (by simpa only [id_eq] using (show u ≠ 0 by linarith [hu.1]))
  have hg_deriv : ∀ u ∈ Icc (1 : ℝ) x, deriv g u = (-s) * (u : ℂ) ^ (-s - 1) := fun u hu ↦
    Complex.deriv_ofReal_cpow_const (-s) (by linarith [hu.1])
  have hg_int : IntegrableOn (deriv g) (Icc (1 : ℝ) x) := by
    refine (ContinuousOn.integrableOn_Icc fun u hu ↦ ?_).congr_fun
      (fun u hu ↦ (hg_deriv u hu).symm) measurableSet_Icc
    exact continuousWithinAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const u (-s - 1)
        (Or.inr (by linarith [hu.1]))).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x hg_diff hg_int
  -- Rewrite the LHS sum.
  have hLHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, g k * c k =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ) ^ s := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, mul_zero, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1).ne'
    simp only [g, c, hk0, ↓reduceIte, ofReal_natCast, cpow_neg, div_eq_mul_inv, mul_comm]
  -- Rewrite the boundary term.
  have hbdry : g x * (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) =
      (x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) := by
    rw [hsum_c x]
    have hx_pow : (x : ℂ) ^ (1 - s) / (x : ℂ) = (x : ℂ) ^ (-s) := by
      have h1 : (x : ℂ) ^ (1 - s) = (x : ℂ) * (x : ℂ) ^ (-s) := by
        rw [sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'), cpow_one]
      rw [h1, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hx0.ne')]
    simp only [g]
    rw [← hx_pow]
    ring
  -- Change of variables `u = exp t` on `Ioc 1 x = exp '' Ioc 0 (log x)`.
  have himg : Real.exp '' Ioc (0 : ℝ) (Real.log x) = Ioc (1 : ℝ) x := by
    ext u
    simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨t, ⟨ht0, htx⟩, rfl⟩
      exact ⟨Real.one_lt_exp_iff.mpr ht0, (Real.exp_le_exp.mpr htx).trans_eq (Real.exp_log hx0)⟩
    · intro ⟨hu1, hux⟩
      exact ⟨Real.log u, ⟨Real.log_pos hu1, Real.log_le_log (zero_lt_one.trans hu1) hux⟩,
        Real.exp_log (zero_lt_one.trans hu1)⟩
  have hcov : ∫ u in Ioc (1 : ℝ) x, deriv g u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      -s * ∫ t in (0 : ℝ)..Real.log x,
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) *
          cexp (-(s - 1) * t) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    rw [intervalIntegral.integral_of_le hlog_nn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hexp_mem : Real.exp t ∈ Icc (1 : ℝ) x :=
      ⟨Real.one_le_exp ht.1.le, (Real.exp_le_exp.mpr ht.2).trans_eq (Real.exp_log hx0)⟩
    rw [abs_of_pos (Real.exp_pos t), Complex.real_smul, hg_deriv _ hexp_mem, hsum_c]
    have hpow : ((Real.exp t : ℝ) : ℂ) ^ (-s - 1) = cexp ((-s - 1) * (t : ℂ)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
        ← ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
    rw [hpow, ofReal_exp, ofReal_exp]
    have hexp_id : cexp (t : ℂ) * cexp ((-s - 1) * (t : ℂ)) =
        cexp (-(t : ℂ)) * cexp (-(s - 1) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    simp only [ofReal_neg]
    linear_combination (-(s : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) * hexp_id
  rw [hLHS, hbdry, hcov] at habel
  linear_combination habel

/-- **Laplace transform of `t ↦ exp (-t) A(exp t)`.** If `‖∑_{1 ≤ n ≤ u} a n‖ ≤ M * u` for all
`u ≥ 1`, `0 < z.re`, and `LSeriesHasSum a (1 + z) L`, then
`∫ t in Ici 0, exp (-t) A(exp t) exp (-z * t) = L / (1 + z)`. -/
theorem integral_Ici_exp_neg_mul_sum_eq_LSeries_div {a : ℕ → ℂ} {M : ℝ} {z L : ℂ}
    (hbound : ∀ u : ℝ, 1 ≤ u → ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ≤ M * u)
    (hz : 0 < z.re) (hL : LSeriesHasSum a (1 + z) L) :
    ∫ t in Ici (0 : ℝ),
      ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) * cexp (-z * t) =
      L / (1 + z) := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_exp_neg_mul_sum a
  have hf_bound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n‖
        ≤ Real.exp (-t) * (M * Real.exp t) :=
          mul_le_mul_of_nonneg_left (hbound _ h1) (Real.exp_pos _).le
      _ = M := by
          rw [Real.exp_neg]
          field_simp
  have hint : IntegrableOn (fun t : ℝ ↦ f t * cexp (-z * t)) (Ici 0) :=
    integrableOn_mul_cexp_neg_mul hf_meas hf_bound hz
  -- Along `N + 1 : ℕ`, the LHS of Abel summation tends to `L`.
  have hLHS_lim : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N + 1), a n / (n : ℂ) ^ (1 + z)) atTop (𝓝 L) := by
    have hsum := hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    refine hsum.congr fun N ↦ ?_
    simp only [Function.comp_apply, Finset.range_eq_Ico]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 2), _root_.LSeries.term_zero, zero_add,
      show N + 2 = (N + 1) + 1 by omega, Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact _root_.LSeries.term_of_ne_zero
      (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1).ne' a (1 + z)
  -- The boundary term `((N + 1) : ℂ) ^ (-z) * (A(N + 1) / (N + 1))` tends to `0`.
  have hbdry_lim : Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ) : ℂ) ^ (1 - (1 + z)) *
        ((∑ n ∈ Finset.Icc 1 ⌊(N + 1 : ℝ)⌋₊, a n) / ((N + 1 : ℝ) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hM0 : 0 ≤ M := by
      have h1 := hbound 1 le_rfl
      linarith [norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, a n)]
    have hdec : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ (-z.re)) * M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-z.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hz
      have h2 : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [zero_mul, Function.comp_apply] using (h1.comp h2).mul_const M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hdec
    have hNpos : (0 : ℝ) < N + 1 := by positivity
    have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
    have hre : (1 - (1 + z)).re = -z.re := by simp
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hNpos, hre,
      Complex.norm_real, Real.norm_of_nonneg hNpos.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
    rw [div_le_iff₀ hNpos]
    exact hbound (N + 1 : ℝ) hN1
  -- The integral term tends to `(1 + z) * ∫ t in Ici 0, f t * cexp (-z * t)`.
  have hint_lim : Tendsto (fun N : ℕ ↦
      (1 + z) * ∫ t in (0 : ℝ)..Real.log (N + 1 : ℝ), f t * cexp (-z * t))
      atTop (𝓝 ((1 + z) * ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))) := by
    rw [integral_Ici_eq_integral_Ioi]
    have hlog : Tendsto (fun N : ℕ ↦ Real.log (N + 1 : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact (intervalIntegral_tendsto_integral_Ioi 0
      (hint.mono_set Ioi_subset_Ici_self) hlog).const_mul (1 + z)
  -- Compare limits via `sum_Icc_div_cpow_eq_add_mul_integral`.
  have hsum_lim : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N + 1), a n / (n : ℂ) ^ (1 + z))
      atTop (𝓝 (0 + (1 + z) * ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))) := by
    refine (hbdry_lim.add hint_lim).congr fun N ↦ ?_
    have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
    have habel := sum_Icc_div_cpow_eq_add_mul_integral a (1 + z) hN1
    have hfloor : ⌊(N + 1 : ℝ)⌋₊ = N + 1 := by exact_mod_cast Nat.floor_natCast (N + 1)
    simp only [add_sub_cancel_left] at habel
    rw [← habel, hfloor]
  have heq : L = (1 + z) * ∫ t in Ici (0 : ℝ), f t * cexp (-z * t) := by
    simpa only [zero_add] using tendsto_nhds_unique hLHS_lim hsum_lim
  have h1z : (1 + z : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hre
    linarith
  exact eq_div_iff_mul_eq h1z |>.mpr (by rw [mul_comm, ← heq])

/-! ### Uniform convergence on `{s | s.re = 1}`: zero mean value -/

/-- If `A(x) / x → κ` as `x → ∞`, then `‖A(u)‖ ≤ M * u` uniformly on `u ≥ 1` for some `M ≥ 0`. -/
private theorem exists_bound_sum_Icc_of_tendsto {a : ℕ → ℂ} {κ : ℂ}
    (hA : Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) atTop (𝓝 κ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 1 ≤ u → ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ≤ M * u := by
  have hball : ∀ᶠ u : ℝ in atTop, ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) / (u : ℂ) - κ‖ < 1 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hA) 1 one_pos
  rw [Filter.eventually_atTop] at hball
  obtain ⟨R₀, hR₀⟩ := hball
  set R : ℝ := max R₀ 1
  set M₁ : ℝ := ‖κ‖ + 1
  set M₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊R⌋₊, ‖a n‖
  refine ⟨max M₁ M₂, le_trans (by positivity : (0 : ℝ) ≤ M₁) (le_max_left _ _), fun u hu ↦ ?_⟩
  rcases le_or_gt R u with hRu | huR
  · have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hlt := hR₀ u ((le_max_left R₀ 1).trans hRu)
    have hdiv : ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) / (u : ℂ)‖ ≤ M₁ := by
      have := norm_add_le ((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) / (u : ℂ) - κ) κ
      rw [sub_add_cancel] at this
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le, div_le_iff₀ hu0] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0.le)
  · have hfloor : ⌊u⌋₊ ≤ ⌊R⌋₊ := Nat.floor_le_floor huR.le
    have hsum : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ≤ M₂ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hfloor) fun _ _ _ ↦ norm_nonneg _)
    calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ≤ M₂ := hsum
      _ ≤ max M₁ M₂ := le_max_right _ _
      _ = max M₁ M₂ * 1 := (mul_one _).symm
      _ ≤ max M₁ M₂ * u := mul_le_mul_of_nonneg_left hu
          (le_trans (by positivity : (0 : ℝ) ≤ M₁) (le_max_left _ _))

/-- **Uniform convergence of Dirichlet polynomials on compact subsets of `re s = 1` (zero mean
value).** If `A(x) / x → 0` as `x → ∞`, `LSeriesHasSum a s (F s)` for `1 < re s`, and `F` is
analytic at every point of `re s = 1`, then `∑_{1 ≤ n ≤ x} a n / n ^ s → F s` uniformly on every
compact subset `K` of `{s : ℂ | s.re = 1}`. -/
theorem tendstoUniformlyOn_sum_Icc_div_cpow_of_tendsto_zero {a : ℕ → ℂ} {F : ℂ → ℂ} {K : Set ℂ}
    (hA : Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) atTop (𝓝 0))
    (hF_an : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ F s)
    (hF_sum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s))
    (hK_compact : IsCompact K) (hK_sub : K ⊆ {s : ℂ | s.re = 1}) :
    TendstoUniformlyOn
      (fun (x : ℝ) (s : ℂ) ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ) ^ s)
      F atTop K := by
  obtain ⟨M, _, hM_bound⟩ := exists_bound_sum_Icc_of_tendsto hA
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n
  let G : ℂ → ℂ := fun z ↦ F (1 + z) / (1 + z)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_exp_neg_mul_sum a
  have hf_bound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M := by
    intro t ht
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp (mem_Ici.mp ht)
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n‖
        ≤ Real.exp (-t) * (M * Real.exp t) :=
          mul_le_mul_of_nonneg_left (hM_bound _ h1) (Real.exp_pos _).le
      _ = M := by
          rw [Real.exp_neg]
          field_simp
  have hG_an : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G z := by
    intro z hz
    have h1z_re : (1 + z).re = 1 := by simp [hz]
    have h1z_ne : (1 + z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [hz] at this
    have hshift : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) z := analyticAt_const.add analyticAt_id
    exact ((hF_an (1 + z) h1z_re).comp hshift).div hshift h1z_ne
  have hG_lap : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t) := fun z hz ↦
    (integral_Ici_exp_neg_mul_sum_eq_LSeries_div hM_bound hz
      (hF_sum (1 + z) (by simpa using hz))).symm
  -- Apply the uniform Newman theorem on the shifted compact set `K' = (· - 1) '' K`.
  let K' : Set ℂ := (fun s : ℂ ↦ s - 1) '' K
  have hK'_compact : IsCompact K' := hK_compact.image (continuous_id.sub continuous_const)
  have hK'_sub : K' ⊆ {z : ℂ | z.re = 0} := by
    rintro _ ⟨s, hs, rfl⟩
    have hs_re : s.re = 1 := hK_sub hs
    simp [hs_re]
  have hnewman := tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul_of_analyticAt
    hf_meas hf_bound hG_an hG_lap hK'_compact hK'_sub
  -- Bound `‖s‖` on `K`.
  obtain ⟨R, hR_bound⟩ := hK_compact.isBounded.subset_closedBall 0
  set C : ℝ := max R 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hK_norm : ∀ s ∈ K, ‖s‖ ≤ C := fun s hs ↦ by
    have h : ‖s‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR_bound hs
    exact h.trans (le_max_left _ _)
  -- Combine boundary term and integral term via `Metric.tendstoUniformlyOn_iff`.
  rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
  intro ε hε
  have hA_ev : ∀ᶠ x : ℝ in atTop,
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)‖ < ε / 2 := by
    have := (Metric.tendsto_nhds.mp hA) (ε / 2) (half_pos hε)
    simpa [dist_zero_right] using this
  have hI_ev : ∀ᶠ x : ℝ in atTop, ∀ z ∈ K',
      dist (G z) (∫ t in (0 : ℝ)..Real.log x, f t * cexp (-z * t)) < ε / (2 * (C + 1)) :=
    Real.tendsto_log_atTop.eventually (hnewman (ε / (2 * (C + 1))) (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hA_ev, hI_ev] with x hx hAx hIx s hs
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs_re : s.re = 1 := hK_sub hs
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs_re
    norm_num at hs_re
  have habel := sum_Icc_div_cpow_eq_add_mul_integral a s hx
  rw [dist_eq_norm, habel]
  have hsplit : F s - ((x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) +
        s * ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) =
      -((x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ))) +
        s * (G (s - 1) - ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) := by
    have hGs : s * G (s - 1) = F s := by
      simp only [G, add_sub_cancel]
      exact mul_div_cancel₀ (F s) hs_ne
    linear_combination -hGs
  rw [hsplit]
  have hpow_norm : ‖(x : ℂ) ^ (1 - s)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp [hs_re]
  have hterm1 : ‖-((x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)))‖ < ε / 2 := by
    rw [norm_neg, norm_mul, hpow_norm, one_mul]
    exact hAx
  have hterm2 : ‖s * (G (s - 1) - ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t))‖ <
      ε / 2 := by
    rw [norm_mul]
    have hdist := hIx (s - 1) ⟨s, hs, rfl⟩
    rw [dist_eq_norm] at hdist
    calc ‖s‖ * ‖G (s - 1) - ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)‖
        ≤ C * ‖G (s - 1) - ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)‖ :=
          mul_le_mul_of_nonneg_right (hK_norm s hs) (norm_nonneg _)
      _ ≤ (C + 1) * ‖G (s - 1) - ∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### Simple-pole decomposition and uniform convergence on `{s | s.re = 1}` -/

/-- Explicit remainder in the simple-pole decomposition of a Dirichlet polynomial with mean value
`κ` and regular part `H` on the line `re s = 1`. -/
noncomputable def poleRemainder (a : ℕ → ℂ) (H : ℂ → ℂ) (κ : ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ) +
    s * (∫ t in (0 : ℝ)..Real.log x,
      ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
        cexp (-(s - 1) * t)) - (H s - κ)

/-- Definitional expansion of `poleRemainder`. -/
theorem poleRemainder_def (a : ℕ → ℂ) (H : ℂ → ℂ) (κ : ℂ) (x : ℝ) (s : ℂ) :
    poleRemainder a H κ x s =
      (x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ) +
        s * (∫ t in (0 : ℝ)..Real.log x,
          ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
            cexp (-(s - 1) * t)) - (H s - κ) := by
  rfl

/-- Exact evaluation of `∫ t in 0..log x, cexp (-(s - 1) * t)` for `x > 0` and `s ≠ 1`. -/
private theorem intervalIntegral_cexp_neg_sub_one {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    ∫ t in (0 : ℝ)..Real.log x, cexp (-(s - 1) * t) =
      ((x : ℂ) ^ (1 - s) - 1) / (1 - s) := by
  have hc : -(s - 1) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hs)
  rw [integral_exp_mul_complex hc]
  have h1 : -(s - 1) = 1 - s := by ring
  have hexp : cexp (-(s - 1) * (Real.log x : ℂ)) = (x : ℂ) ^ (1 - s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, h1, mul_comm]
  rw [hexp, h1]
  simp

/-- **Simple-pole decomposition of a Dirichlet polynomial.** For `1 ≤ x` and `s ≠ 1`,
`∑_{1 ≤ n ≤ x} a n / n ^ s` equals
`(H s + κ / (s - 1)) + κ * x ^ (1 - s) / (1 - s) + poleRemainder a H κ x s`. -/
theorem sum_Icc_div_cpow_eq_pole_add_poleRemainder (a : ℕ → ℂ) (H : ℂ → ℂ) (κ : ℂ)
    {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ) ^ s =
      (H s + κ / (s - 1)) + κ * (x : ℂ) ^ (1 - s) / (1 - s) + poleRemainder a H κ x s := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [sum_Icc_div_cpow_eq_add_mul_integral a s hx]
  -- Split the truncated Laplace integral by subtracting `κ * cexp (-(s - 1) * t)`.
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) *
        cexp (-(s - 1) * t)) volume 0 (Real.log x) :=
    (intervalIntegrable_mul_cexp_neg_mul_iff (s - 1)).mpr
      (intervalIntegrable_exp_neg_mul_sum a (Real.log x))
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ κ * cexp (-(s - 1) * t)) volume 0 (Real.log x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ κ * cexp (-(s - 1) * t)).intervalIntegrable _ _
  have hsplit_int :
      (∫ t in (0 : ℝ)..Real.log x,
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
          cexp (-(s - 1) * t)) =
      (∫ t in (0 : ℝ)..Real.log x,
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) *
          cexp (-(s - 1) * t)) -
      κ * (((x : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
    have hcongr : (fun t : ℝ ↦
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
          cexp (-(s - 1) * t)) =
      fun t : ℝ ↦
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n)) *
          cexp (-(s - 1) * t) - κ * cexp (-(s - 1) * t) := funext fun t ↦ sub_mul _ _ _
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral_cexp_neg_sub_one hx0 hs]
  have hs1 : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs
  rw [poleRemainder_def, hsplit_int]
  field_simp [hs1, hs1']
  ring

/-- **Analyticity of `poleRemainder`.** For `0 < x`, if `H` is analytic at `s`, then
`poleRemainder a H κ x` is analytic at `s`. -/
theorem analyticAt_poleRemainder (a : ℕ → ℂ) {H : ℂ → ℂ} (κ : ℂ) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hH : AnalyticAt ℂ H s) :
    AnalyticAt ℂ (poleRemainder a H κ x) s := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (1 - w)) s := by
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ (x : ℂ) ^ (1 - w)) :=
      (differentiable_const (1 : ℂ) |>.sub differentiable_id).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact hdiff.analyticAt s
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ ∫ t in (0 : ℝ)..Real.log x,
      ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
        cexp (-(w - 1) * t)) s := by
    have hentire : Differentiable ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..Real.log x,
        ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
          cexp (-z * t)) :=
      differentiable_intervalIntegral_mul_cexp_neg_mul
    exact (hentire.comp (differentiable_id.sub_const 1)).analyticAt s
  rw [show poleRemainder a H κ x = fun w : ℂ ↦
      (x : ℂ) ^ (1 - w) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ) +
        w * (∫ t in (0 : ℝ)..Real.log x,
          ((Real.exp (-t) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) - κ) *
            cexp (-(w - 1) * t)) - (H w - κ) from funext fun _ ↦ poleRemainder_def ..]
  exact ((h1.mul analyticAt_const).add (analyticAt_id.mul h2)).sub (hH.sub analyticAt_const)

/-- **Uniform vanishing of `poleRemainder` on compact subsets of `re s = 1`.** If `A(x) / x → κ`,
`H` is analytic at every point of `re s = 1`, and `LSeriesHasSum a s (H s + κ / (s - 1))` for
`1 < re s`, then `poleRemainder a H κ x s → 0` uniformly on every compact subset `K` of
`{s : ℂ | s.re = 1}` as `x → ∞`. -/
theorem tendstoUniformlyOn_poleRemainder {a : ℕ → ℂ} {H : ℂ → ℂ} {κ : ℂ} {K : Set ℂ}
    (hA : Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ)) atTop (𝓝 κ))
    (hH_an : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ H s)
    (hH_sum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (H s + κ / (s - 1)))
    (hK_compact : IsCompact K) (hK_sub : K ⊆ {s : ℂ | s.re = 1}) :
    TendstoUniformlyOn (poleRemainder a H κ) (fun _ ↦ 0) atTop K := by
  obtain ⟨M, _, hM_bound⟩ := exists_bound_sum_Icc_of_tendsto hA
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n - κ
  let G : ℂ → ℂ := fun z ↦ (H (1 + z) - κ) / (1 + z)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)) :=
    (aestronglyMeasurable_exp_neg_mul_sum a).sub aestronglyMeasurable_const
  have hf_bound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M + ‖κ‖ := by
    intro t ht
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp (mem_Ici.mp ht)
    have hnorm : ‖(Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-t) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n‖
          ≤ Real.exp (-t) * (M * Real.exp t) :=
            mul_le_mul_of_nonneg_left (hM_bound _ h1) (Real.exp_pos _).le
        _ = M := by
            rw [Real.exp_neg]
            field_simp
    have hsub := norm_sub_le ((Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) κ
    linarith
  have hG_an : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G z := by
    intro z hz
    have h1z_re : (1 + z).re = 1 := by simp [hz]
    have h1z_ne : (1 + z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [hz] at this
    have hshift : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) z := analyticAt_const.add analyticAt_id
    exact (((hH_an (1 + z) h1z_re).comp hshift).sub analyticAt_const).div hshift h1z_ne
  -- Identify the Laplace transform of `f` on `0 < z.re` with `G z = (H (1 + z) - κ) / (1 + z)`.
  have hG_lap : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t) := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      intro h
      rw [h, zero_re] at hz
      exact lt_irrefl _ hz
    have h1z_ne : (1 + z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) *
          cexp (-z * t)) (Ici 0) :=
      integrableOn_mul_cexp_neg_mul (aestronglyMeasurable_exp_neg_mul_sum a) (fun t ht ↦ by
        have h1 : 1 ≤ Real.exp t := Real.one_le_exp (mem_Ici.mp ht)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-t) * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n‖
            ≤ Real.exp (-t) * (M * Real.exp t) :=
              mul_le_mul_of_nonneg_left (hM_bound _ h1) (Real.exp_pos _).le
          _ = M := by
              rw [Real.exp_neg]
              field_simp) hz
    have hint2 : IntegrableOn (fun t : ℝ ↦ κ * cexp (-z * t)) (Ici 0) :=
      integrableOn_mul_cexp_neg_mul aestronglyMeasurable_const (fun _ _ ↦ le_rfl) hz
    have hcongr : (fun t : ℝ ↦ f t * cexp (-z * t)) =
        fun t : ℝ ↦ ((Real.exp (-t) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n) *
          cexp (-z * t) - κ * cexp (-z * t) := funext fun t ↦ sub_mul _ _ _
    have hconst_int : ∫ t in Ici (0 : ℝ), κ * cexp (-z * t) = κ / z := by
      rw [integral_Ici_eq_integral_Ioi]
      have hlim := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
        (hint2.mono_set Ioi_subset_Ici_self) tendsto_id
      have hval : Tendsto (fun T : ℝ ↦ κ * ((cexp (-z * T) - 1) / (-z))) atTop (𝓝 (κ / z)) := by
        have hexp0 : Tendsto (fun T : ℝ ↦ cexp (-z * T)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have h := Real.tendsto_exp_atBot.comp
            (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hz))
          refine h.congr fun T ↦ ?_
          rw [Complex.norm_exp, re_mul_ofReal, neg_re, Function.comp_apply, id_eq, mul_comm]
        have hsub := ((hexp0.sub (tendsto_const_nhds (x := (1 : ℂ)))).div_const (-z)).const_mul κ
        convert hsub using 1
        simp only [zero_sub]
        field_simp [hz_ne]
      refine tendsto_nhds_unique hlim (hval.congr fun T ↦ ?_)
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.mpr hz_ne)]
      simp
    have hL := integral_Ici_exp_neg_mul_sum_eq_LSeries_div hM_bound hz
      (hH_sum (1 + z) (by simpa using hz))
    rw [hcongr, integral_sub hint1 hint2, hL, hconst_int]
    simp only [G, add_sub_cancel_left]
    field_simp [hz_ne, h1z_ne]
    ring
  -- Apply the uniform Newman theorem on `K' = (· - 1) '' K`.
  let K' : Set ℂ := (fun s : ℂ ↦ s - 1) '' K
  have hK'_compact : IsCompact K' := hK_compact.image (continuous_id.sub continuous_const)
  have hK'_sub : K' ⊆ {z : ℂ | z.re = 0} := by
    rintro _ ⟨s, hs, rfl⟩
    have hs_re : s.re = 1 := hK_sub hs
    simp [hs_re]
  have hnewman := tendstoUniformlyOn_intervalIntegral_mul_cexp_neg_mul_of_analyticAt
    hf_meas hf_bound hG_an hG_lap hK'_compact hK'_sub
  obtain ⟨R, hR_bound⟩ := hK_compact.isBounded.subset_closedBall 0
  set C : ℝ := max R 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hK_norm : ∀ s ∈ K, ‖s‖ ≤ C := fun s hs ↦ by
    have h : ‖s‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR_bound hs
    exact h.trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hnewman ⊢
  intro ε hε
  have hA_ev : ∀ᶠ x : ℝ in atTop,
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ‖ < ε / 2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hA) (ε / 2) (half_pos hε)
  have hI_ev : ∀ᶠ x : ℝ in atTop, ∀ z ∈ K',
      dist (G z) (∫ t in (0 : ℝ)..Real.log x, f t * cexp (-z * t)) < ε / (2 * (C + 1)) :=
    Real.tendsto_log_atTop.eventually (hnewman (ε / (2 * (C + 1))) (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hA_ev, hI_ev] with x hx hAx hIx s hs
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs_re : s.re = 1 := hK_sub hs
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs_re
    norm_num at hs_re
  rw [dist_zero_left]
  have hrew : poleRemainder a H κ x s =
      (x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ) +
        s * ((∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) - (H s - κ) / s) := by
    rw [poleRemainder_def]
    have hcancel : s * ((H s - κ) / s) = H s - κ := mul_div_cancel₀ _ hs_ne
    linear_combination hcancel
  rw [hrew]
  have hpow_norm : ‖(x : ℂ) ^ (1 - s)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp [hs_re]
  have hterm1 : ‖(x : ℂ) ^ (1 - s) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) / (x : ℂ) - κ)‖ < ε / 2 := by
    rw [norm_mul, hpow_norm, one_mul]
    exact hAx
  have hterm2 : ‖s * ((∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) -
      (H s - κ) / s)‖ < ε / 2 := by
    rw [norm_mul]
    have hdist := hIx (s - 1) ⟨s, hs, rfl⟩
    rw [dist_eq_norm'] at hdist
    simp only [G, add_sub_cancel] at hdist
    calc ‖s‖ * ‖(∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) - (H s - κ) / s‖
        ≤ C * ‖(∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) - (H s - κ) / s‖ :=
          mul_le_mul_of_nonneg_right (hK_norm s hs) (norm_nonneg _)
      _ ≤ (C + 1) * ‖(∫ t in (0 : ℝ)..Real.log x, f t * cexp (-(s - 1) * t)) - (H s - κ) / s‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

end PaperLib.LSeries
