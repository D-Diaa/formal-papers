module

public import PaperLib.Analysis.SpecialFunctions.IncompleteBetaAsymptotics.InverseMap

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Bounds on Temme Coefficients and IBP Amplitudes

This module establishes uniform bounds on the six real integration-by-parts amplitudes
`temmeG1..temmeF3` (`TauCeti.exists_temmeHierarchy_bound`) and on Temme's first two uniform
asymptotic coefficients `TauCeti.temmeBetaC0` and `TauCeti.temmeBetaC1`
(`TauCeti.exists_abs_temmeBetaC0_le`, `TauCeti.exists_abs_temmeBetaC1_le`) over
`(x, x₀) ∈ (0, 1) × [δ, 1 - δ]` for `0 < δ < 1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace TauCeti

/-! ### Uniform bounds on the Temme IBP hierarchy and coefficients `c₀`, `c₁` -/

private lemma abs_temmeBetaT_sub_ge {δ x₀ s : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hx₀ : x₀ ∈ Icc δ (1 - δ)) (hs : δ ≤ |s|) : δ ^ 2 / 2 ≤ |temmeBetaT x₀ s - x₀| := by
  by_contra! hlt
  have hx₀' := Icc_sub_one_subset_Ioo hδ hx₀
  set t := temmeBetaT x₀ s
  have ht := temmeBetaT_mem_Ioo hx₀' s
  have hJ_le : temmeJ t x₀ ≤ 4 / δ ^ 2 := by
    have hcont : ContinuousOn
        (fun θ : ℝ ↦ 2 * θ / ((x₀ + θ * (t - x₀)) * (1 - (x₀ + θ * (t - x₀))))) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
        have hm := convex_seg_mem_Ioo ht hx₀' hθ; mul_ne_zero hm.1.ne' (sub_pos.mpr hm.2).ne'
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((by fun_prop : Continuous fun θ : ℝ ↦ (8 / δ ^ 2) * θ).intervalIntegrable 0 1)
      fun θ hθ ↦ by
        have hθ_bd : |θ * (t - x₀)| < δ ^ 2 / 2 := by
          rw [abs_mul, abs_of_nonneg hθ.1]; nlinarith [hθ.2, abs_nonneg (t - x₀)]
        have hsq : δ ^ 2 / 2 < δ / 2 := by nlinarith
        have hu1 : δ / 2 ≤ x₀ + θ * (t - x₀) := by linarith [hx₀.1, (abs_lt.mp hθ_bd).1]
        have hu2 : x₀ + θ * (t - x₀) ≤ 1 - δ / 2 := by linarith [hx₀.2, (abs_lt.mp hθ_bd).2]
        have hden : δ ^ 2 / 4 ≤ (x₀ + θ * (t - x₀)) * (1 - (x₀ + θ * (t - x₀))) := by nlinarith
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
        calc 2 * θ = (8 / δ ^ 2) * θ * (δ ^ 2 / 4) := by field_simp [hδ.ne']; ring
          _ ≤ (8 / δ ^ 2) * θ * ((x₀ + θ * (t - x₀)) * (1 - (x₀ + θ * (t - x₀)))) :=
              mul_le_mul_of_nonneg_left hden (mul_nonneg (by positivity) hθ.1)
    have hval : ∫ θ in (0 : ℝ)..1, (8 / δ ^ 2) * θ = 4 / δ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; field_simp [hδ.ne']; ring
    rw [temmeJ_def]; linarith
  have hs_eq : s ^ 2 = (t - x₀) ^ 2 * temmeJ t x₀ := by
    rw [← temmeBetaEta_temmeBetaT hx₀' s, temmeBetaEta_eq_sub_mul_sqrt_temmeJ ht hx₀', mul_pow,
      Real.sq_sqrt (temmeJ_pos ht hx₀').le]
  have hsq_u : (t - x₀) ^ 2 < (δ ^ 2 / 2) ^ 2 := by
    nlinarith [sq_abs (t - x₀), abs_nonneg (t - x₀)]
  have hs_lt : s ^ 2 < δ ^ 2 := by
    rw [hs_eq]
    calc (t - x₀) ^ 2 * temmeJ t x₀ ≤ (t - x₀) ^ 2 * (4 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hJ_le (sq_nonneg _)
      _ < (δ ^ 2 / 2) ^ 2 * (4 / δ ^ 2) := mul_lt_mul_of_pos_right hsq_u (by positivity)
      _ = δ ^ 2 := by field_simp [hδ.ne']; ring
  nlinarith [sq_abs s]

private lemma temmeBetaT_mul_one_sub_le_exp {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) ≤ Real.exp (-(1 / 2) * s ^ 2) := by
  set t := temmeBetaT x₀ s
  have ht := temmeBetaT_mem_Ioo hx₀ s
  have hη := neg_half_mul_temmeBetaEta_sq ht hx₀
  rw [temmeBetaEta_temmeBetaT hx₀ s] at hη
  have hlog : Real.log (t * (1 - t)) ≤ -(1 / 2 : ℝ) * s ^ 2 := by
    have hlt1 := Real.log_neg ht.1 ht.2
    have hlt2 := Real.log_neg (sub_pos.mpr ht.2) (by linarith [ht.1])
    have hx0_neg : x₀ * Real.log x₀ + (1 - x₀) * Real.log (1 - x₀) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx₀.1.le (Real.log_neg hx₀.1 hx₀.2).le)
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx₀.2).le
          (Real.log_neg (sub_pos.mpr hx₀.2) (by linarith [hx₀.1])).le)
    rw [Real.log_div ht.1.ne' hx₀.1.ne',
      Real.log_div (sub_pos.mpr ht.2).ne' (sub_pos.mpr hx₀.2).ne'] at hη
    rw [Real.log_mul ht.1.ne' (sub_pos.mpr ht.2).ne']
    nlinarith [mul_le_mul_of_nonpos_right hx₀.2.le hlt1.le,
      mul_le_mul_of_nonpos_right (by linarith [hx₀.1] : 1 - x₀ ≤ 1) hlt2.le]
  calc t * (1 - t) = Real.exp (Real.log (t * (1 - t))) :=
        (Real.exp_log (mul_pos ht.1 (sub_pos.mpr ht.2))).symm
    _ ≤ Real.exp (-(1 / 2) * s ^ 2) := Real.exp_le_exp.mpr hlog

private lemma abs_mul_exp_neg_half_sq_le_one (s : ℝ) :
    |s| * Real.exp (-(1 / 2 : ℝ) * s ^ 2) ≤ 1 := by
  have h1 : |s| ≤ 1 + (1 / 2 : ℝ) * s ^ 2 := by
    nlinarith [sq_nonneg (|s| - 1), sq_abs s]
  have hexp : Real.exp (-(1 / 2 : ℝ) * s ^ 2) = (Real.exp ((1 / 2 : ℝ) * s ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * s ^ 2)]

private noncomputable def temmeH1 (x₀ t : ℝ) : ℝ := t * (1 - t) / (t - x₀) ^ 3

private noncomputable def temmeH1' (x₀ t : ℝ) : ℝ :=
  ((1 - 2 * t) * (t - x₀) - 3 * (t * (1 - t))) / (t - x₀) ^ 4

private noncomputable def temmeH1'' (x₀ t : ℝ) : ℝ :=
  (-2 * (t - x₀) ^ 2 - 6 * (1 - 2 * t) * (t - x₀) + 12 * (t * (1 - t))) / (t - x₀) ^ 5

private noncomputable def temmeH2 (x₀ t : ℝ) : ℝ := temmeH1' x₀ t * (t * (1 - t)) / (t - x₀)

private noncomputable def temmeH2' (x₀ t : ℝ) : ℝ :=
  ((temmeH1'' x₀ t * (t * (1 - t)) + temmeH1' x₀ t * (1 - 2 * t)) * (t - x₀) -
    temmeH1' x₀ t * (t * (1 - t))) / (t - x₀) ^ 2

private lemma hasDerivAt_temmeQ (t : ℝ) : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * t) t :=
  ((hasDerivAt_id' t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id' t))).congr_deriv
    (by simp only [Pi.sub_apply]; ring)

private lemma hasDerivAt_temmeH1 {x₀ t : ℝ} (hne : t ≠ x₀) :
    HasDerivAt (temmeH1 x₀) (temmeH1' x₀ t) t := by
  have hu : t - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hden : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ 3) (3 * (t - x₀) ^ 2) t :=
    (((hasDerivAt_id' t).sub_const x₀).pow 3).congr_deriv (by ring)
  refine ((hasDerivAt_temmeQ t).div hden (pow_ne_zero 3 hu)).congr_deriv ?_
  dsimp only [temmeH1']; field_simp

private lemma hasDerivAt_temmeH1' {x₀ t : ℝ} (hne : t ≠ x₀) :
    HasDerivAt (temmeH1' x₀) (temmeH1'' x₀ t) t := by
  have hu : t - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hqp : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun y : ℝ ↦ (1 - 2 * y) * (y - x₀) - 3 * (y * (1 - y)))
      (-2 * (t - x₀) - 2 * (1 - 2 * t)) t :=
    ((hqp.mul ((hasDerivAt_id' t).sub_const x₀)).sub
      ((hasDerivAt_temmeQ t).const_mul 3)).congr_deriv (by ring)
  have hden : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ 4) (4 * (t - x₀) ^ 3) t :=
    (((hasDerivAt_id' t).sub_const x₀).pow 4).congr_deriv (by ring)
  refine (hnum.div hden (pow_ne_zero 4 hu)).congr_deriv ?_
  dsimp only [temmeH1'']; field_simp; ring

private lemma hasDerivAt_temmeH2 {x₀ t : ℝ} (hne : t ≠ x₀) :
    HasDerivAt (temmeH2 x₀) (temmeH2' x₀ t) t :=
  (((hasDerivAt_temmeH1' hne).mul (hasDerivAt_temmeQ t)).div
    ((hasDerivAt_id' t).sub_const x₀) (sub_ne_zero.mpr hne)).congr_deriv
    (by dsimp only [temmeH2', Pi.mul_apply]; ring)

private lemma temmeHierarchy_exterior_eq {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≠ 0) :
    let t := temmeBetaT x₀ s
    let σ := Real.sqrt (x₀ * (1 - x₀))
    let γ₁ := temmeGamma1 x₀
    let K₂ := temmeF2 (x₀, 0)
    temmeG2 (x₀, s) = 1 / s ^ 3 - γ₁ / s - σ * temmeH1 x₀ t ∧
    temmeF2 (x₀, s) = -3 / s ^ 4 + γ₁ / s ^ 2 -
      σ * temmeH1' x₀ t * (s * (t * (1 - t)) / (t - x₀)) ∧
    temmeG3 (x₀, s) = -3 / s ^ 5 + γ₁ / s ^ 3 - K₂ / s - σ * temmeH2 x₀ t ∧
    temmeF3 (x₀, s) = 15 / s ^ 6 - 3 * γ₁ / s ^ 4 + K₂ / s ^ 2 -
      σ * temmeH2' x₀ t * (s * (t * (1 - t)) / (t - x₀)) := by
  intro t σ γ₁ K₂
  have hne := temmeBetaT_ne_self hx₀ hs
  have hg2 : ∀ s' ≠ (0 : ℝ),
      temmeG2 (x₀, s') = 1 / s' ^ 3 - γ₁ / s' - σ * temmeH1 x₀ (temmeBetaT x₀ s') := fun s' hs' ↦ by
    have hmul := mul_temmeG2_eq hx₀ s'
    rw [temmeF1_of_ne hx₀ hs', (temmeG1_F1_G2_at_zero hx₀).2.1] at hmul
    have h1 := congrArg (· / s') hmul
    simp only [mul_div_cancel_left₀ _ hs'] at h1
    have hu' : temmeBetaT x₀ s' - x₀ ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs')
    rw [h1]; dsimp only [temmeH1, σ, γ₁]; field_simp; ring
  have hf2 : ∀ s' ≠ (0 : ℝ), temmeF2 (x₀, s') = -3 / s' ^ 4 + γ₁ / s' ^ 2 -
      σ * temmeH1' x₀ (temmeBetaT x₀ s') *
        (s' * (temmeBetaT x₀ s' * (1 - temmeBetaT x₀ s')) / (temmeBetaT x₀ s' - x₀)) := by
    intro s' hs'; set t' := temmeBetaT x₀ s'; have hne' := temmeBetaT_ne_self hx₀ hs'
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 / y ^ 3) (-3 / s' ^ 4) s' :=
      ((hasDerivAt_const s' (1 : ℝ)).div (hasDerivAt_pow 3 s') (pow_ne_zero 3 hs')).congr_deriv
        (by field_simp; ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ γ₁ / y) (-γ₁ / s' ^ 2) s' :=
      ((hasDerivAt_const s' γ₁).div (hasDerivAt_id' s') hs').congr_deriv (by field_simp; ring)
    have hd3 : HasDerivAt (fun y : ℝ ↦ σ * temmeH1 x₀ (temmeBetaT x₀ y))
        (σ * temmeH1' x₀ t' * (s' * t' * (1 - t') / (t' - x₀))) s' := by
      simpa [mul_assoc] using
        ((hasDerivAt_temmeH1 hne').comp s' (hasDerivAt_temmeBetaT_of_ne hx₀ hs')).const_mul σ
    have hval := (hasDerivAt_temmeG2_slice hx₀ s').unique
      (((hd1.sub hd2).sub hd3).congr_of_eventuallyEq
        ((eventually_ne_nhds hs').mono fun _ hy ↦ hg2 _ hy))
    rw [hval]; ring
  have hg3 : ∀ s' ≠ (0 : ℝ), temmeG3 (x₀, s') =
      -3 / s' ^ 5 + γ₁ / s' ^ 3 - K₂ / s' - σ * temmeH2 x₀ (temmeBetaT x₀ s') := by
    intro s' hs'; have hmul := mul_temmeG3_eq hx₀ s'
    rw [hf2 s' hs'] at hmul
    have h1 := congrArg (· / s') hmul
    simp only [mul_div_cancel_left₀ _ hs'] at h1
    have hu' : temmeBetaT x₀ s' - x₀ ≠ 0 := sub_ne_zero.mpr (temmeBetaT_ne_self hx₀ hs')
    rw [h1]; dsimp only [temmeH2, K₂]; field_simp; ring
  have hf3 : temmeF3 (x₀, s) = 15 / s ^ 6 - 3 * γ₁ / s ^ 4 + K₂ / s ^ 2 -
      σ * temmeH2' x₀ t * (s * (t * (1 - t)) / (t - x₀)) := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -3 / y ^ 5) (15 / s ^ 6) s :=
      ((hasDerivAt_const s (-3 : ℝ)).div (hasDerivAt_pow 5 s) (pow_ne_zero 5 hs)).congr_deriv
        (by field_simp; ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ γ₁ / y ^ 3) (-3 * γ₁ / s ^ 4) s :=
      ((hasDerivAt_const s γ₁).div (hasDerivAt_pow 3 s) (pow_ne_zero 3 hs)).congr_deriv
        (by field_simp; ring)
    have hd3 : HasDerivAt (fun y : ℝ ↦ K₂ / y) (-K₂ / s ^ 2) s :=
      ((hasDerivAt_const s K₂).div (hasDerivAt_id' s) hs).congr_deriv (by field_simp; ring)
    have hd4 : HasDerivAt (fun y : ℝ ↦ σ * temmeH2 x₀ (temmeBetaT x₀ y))
        (σ * temmeH2' x₀ t * (s * t * (1 - t) / (t - x₀))) s := by
      simpa [mul_assoc] using
        ((hasDerivAt_temmeH2 hne).comp s (hasDerivAt_temmeBetaT_of_ne hx₀ hs)).const_mul σ
    have hval := (hasDerivAt_temmeG3_slice hx₀ s).unique
      ((((hd1.add hd2).sub hd3).sub hd4).congr_of_eventuallyEq
        ((eventually_ne_nhds hs).mono fun _ hy ↦ hg3 _ hy))
    rw [hval]; ring
  exact ⟨hg2 s hs, hf2 s hs, hg3 s hs, hf3⟩

/-- Uniform bound on all six Temme IBP amplitudes `g₁, f₁, g₂, f₂, g₃, f₃` for
`x₀ ∈ [δ, 1 - δ]` (`0 < δ < 1 / 2`) and `s ∈ ℝ`. -/
theorem exists_temmeHierarchy_bound {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ M > 0, ∀ x₀ ∈ Icc δ (1 - δ), ∀ s : ℝ,
      |temmeG1 (x₀, s)| ≤ M ∧ |temmeF1 (x₀, s)| ≤ M ∧ |temmeG2 (x₀, s)| ≤ M ∧
      |temmeF2 (x₀, s)| ≤ M ∧ |temmeG3 (x₀, s)| ≤ M ∧ |temmeF3 (x₀, s)| ≤ M := by
  have hsub := Icc_sub_one_subset_Ioo hδ
  have hcomp_bd (h : ℝ × ℝ → ℝ) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1 ×ˢ univ)) :
      ∃ C ≥ 0, ∀ p ∈ Icc δ (1 - δ) ×ˢ Icc (-δ) δ, |h p| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hh.continuousOn.mono fun _ hp ↦ ⟨hsub hp.1, mem_univ _⟩)
    exact ⟨max C 0, le_max_right _ _, fun p hp ↦ (hC p hp).trans (le_max_left _ _)⟩
  obtain ⟨Cg1, _, hCg1⟩ := hcomp_bd temmeG1 contDiffOn_temmeG1
  obtain ⟨Cf1, _, hCf1⟩ := hcomp_bd temmeF1 contDiffOn_temmeF1
  obtain ⟨Cg2, _, hCg2⟩ := hcomp_bd temmeG2 contDiffOn_temmeG2
  obtain ⟨Cf2, _, hCf2⟩ := hcomp_bd temmeF2 contDiffOn_temmeF2
  obtain ⟨Cg3, _, hCg3⟩ := hcomp_bd temmeG3 contDiffOn_temmeG3
  obtain ⟨Cf3, _, hCf3⟩ := hcomp_bd temmeF3 contDiffOn_temmeF3
  let K : ℝ := max (max Cg1 Cf1) (max (max Cg2 Cf2) (max Cg3 Cf3))
  let d₀ := δ ^ 2 / 2
  have hd₀ : 0 < d₀ := by positivity
  have hd₀1 : d₀ ≤ 1 := by dsimp only [d₀]; nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  let Γ := 1 / (12 * δ ^ 2)
  let P := 1 / δ ^ 6
  let U := 28 / d₀ ^ 8
  let M : ℝ := max (K + 1) ((15 + 3 * Γ + K) * P + U)
  refine ⟨M, lt_of_lt_of_le (by positivity : 0 < K + 1) (le_max_left _ _), fun x₀ hx₀ s ↦ ?_⟩
  by_cases hs : |s| ≤ δ
  · have hm : (x₀, s) ∈ Icc δ (1 - δ) ×ˢ Icc (-δ) δ := ⟨hx₀, abs_le.mp hs⟩
    have hKM : K ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact ⟨(hCg1 _ hm).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hKM)),
      (hCf1 _ hm).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hKM)),
      (hCg2 _ hm).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) hKM))),
      (hCf2 _ hm).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) hKM))),
      (hCg3 _ hm).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hKM))),
      (hCf3 _ hm).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hKM)))⟩
  · push Not at hs
    have hx₀' := hsub hx₀
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    set t := temmeBetaT x₀ s
    have ht := temmeBetaT_mem_Ioo hx₀' s
    have hu_ge := abs_temmeBetaT_sub_ge hδ hδ2 hx₀ hs.le
    have hu_pos : 0 < |t - x₀| := lt_of_lt_of_le hd₀ hu_ge
    have hu_ne : t - x₀ ≠ 0 := abs_ne_zero.mp hu_pos.ne'
    have hu_le1 : |t - x₀| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht.1, hx₀'.2], by linarith [ht.2, hx₀'.1]⟩
    have hq_nn : 0 ≤ t * (1 - t) := (mul_pos ht.1 (sub_pos.mpr ht.2)).le
    have hq_le1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have hqp_le1 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hσ_le1 : Real.sqrt (x₀ * (1 - x₀)) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [hx₀'.1, hx₀'.2]
    have hσ_nn : 0 ≤ Real.sqrt (x₀ * (1 - x₀)) := Real.sqrt_nonneg _
    have hsq_bd : |s| * (t * (1 - t)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (temmeBetaT_mul_one_sub_le_exp hx₀' s) (abs_nonneg s)).trans
        (abs_mul_exp_neg_half_sq_le_one s)
    have hγ := abs_temmeGamma1_le hδ hx₀
    have hK₂ : |temmeF2 (x₀, 0)| ≤ K := (hCf2 _ ⟨hx₀, ⟨by linarith, hδ.le⟩⟩).trans
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) hK₂
    have hΓ_nn : 0 ≤ Γ := by positivity
    have hP_pos : 0 < P := by positivity
    have hinv_s {k : ℕ} (hk : k ≤ 6) : 1 / |s| ^ k ≤ P := by
      have h1 : 1 / |s| ^ k ≤ 1 / δ ^ k := by gcongr
      have h2 : δ ^ 6 ≤ δ ^ k := pow_le_pow_of_le_one hδ.le hδ1 hk
      exact h1.trans (by dsimp only [P]; gcongr)
    have hinv_u {k : ℕ} (hk : k ≤ 8) : 1 / |t - x₀| ^ k ≤ 1 / d₀ ^ k := by gcongr
    have hU_bd {k : ℕ} (hk : k ≤ 8) {c : ℝ} (hc : c ≤ 28) : c / d₀ ^ k ≤ U := by
      have h2 : d₀ ^ 8 ≤ d₀ ^ k := pow_le_pow_of_le_one hd₀.le hd₀1 hk
      calc c / d₀ ^ k = c * (1 / d₀ ^ k) := by ring
        _ ≤ 28 * (1 / d₀ ^ 8) := by gcongr
        _ = U := by dsimp only [U]; ring
    have hM_bd {a b : ℝ} (ha : a ≤ (15 + 3 * Γ + K) * P) (hb : b ≤ U) : a + b ≤ M :=
      (add_le_add ha hb).trans (le_max_right _ _)
    have hH1 : |temmeH1 x₀ t| ≤ 1 / d₀ ^ 3 := by
      rw [temmeH1, abs_div, abs_of_nonneg hq_nn, abs_pow]
      calc t * (1 - t) / |t - x₀| ^ 3 ≤ 1 / |t - x₀| ^ 3 := by gcongr
        _ ≤ 1 / d₀ ^ 3 := hinv_u (by omega)
    have hH1' : |temmeH1' x₀ t| ≤ 4 / d₀ ^ 4 := by
      rw [temmeH1', abs_div, abs_pow]
      have hnum : |(1 - 2 * t) * (t - x₀) - 3 * (t * (1 - t))| ≤ 4 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hq_nn]
          nlinarith [hqp_le1, hu_le1, hq_le1, abs_nonneg (1 - 2 * t), abs_nonneg (t - x₀)])
      calc _ ≤ 4 / |t - x₀| ^ 4 := by gcongr
        _ ≤ 4 / d₀ ^ 4 := by gcongr
    have hH1'' : |temmeH1'' x₀ t| ≤ 20 / d₀ ^ 5 := by
      rw [temmeH1'', abs_div, abs_pow]
      have hnum : |-2 * (t - x₀) ^ 2 - 6 * (1 - 2 * t) * (t - x₀) + 12 * (t * (1 - t))| ≤ 20 := by
        have h1 : |-2 * (t - x₀) ^ 2| ≤ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
          nlinarith [pow_le_one₀ (abs_nonneg (t - x₀)) hu_le1 (n := 2)]
        have h2 : |6 * (1 - 2 * t) * (t - x₀)| ≤ 6 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          nlinarith [hqp_le1, hu_le1, abs_nonneg (1 - 2 * t), abs_nonneg (t - x₀)]
        have h3 : |12 * (t * (1 - t))| ≤ 12 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg hq_nn]; linarith
        exact ((abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by norm_num)
      calc _ ≤ 20 / |t - x₀| ^ 5 := by gcongr
        _ ≤ 20 / d₀ ^ 5 := by gcongr
    have hH2 : |temmeH2 x₀ t| ≤ 4 / d₀ ^ 5 := by
      rw [temmeH2, abs_div, abs_mul, abs_of_nonneg hq_nn, div_eq_mul_one_div, ← pow_one |t - x₀|]
      calc _ ≤ (4 / d₀ ^ 4) * 1 * (1 / d₀ ^ 1) :=
            mul_le_mul (mul_le_mul hH1' hq_le1 hq_nn (by positivity))
              (hinv_u (k := 1) (by omega)) (by positivity) (by positivity)
        _ = 4 / d₀ ^ 5 := by ring
    have hH2' : |temmeH2' x₀ t| ≤ 28 / d₀ ^ 7 := by
      have h4d5 : 4 / d₀ ^ 4 ≤ 4 / d₀ ^ 5 := by
        have := pow_le_pow_of_le_one hd₀.le hd₀1 (by omega : 4 ≤ 5); gcongr
      rw [temmeH2', abs_div, abs_pow]
      have hnum : |((temmeH1'' x₀ t * (t * (1 - t)) + temmeH1' x₀ t * (1 - 2 * t)) * (t - x₀) -
          temmeH1' x₀ t * (t * (1 - t)))| ≤ 28 / d₀ ^ 5 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hq_nn]
        have ha1 : |temmeH1'' x₀ t * (t * (1 - t))| ≤ 20 / d₀ ^ 5 * 1 := by
          rw [abs_mul, abs_of_nonneg hq_nn]
          exact mul_le_mul hH1'' hq_le1 hq_nn (by positivity)
        have ha2 : |temmeH1' x₀ t * (1 - 2 * t)| ≤ 4 / d₀ ^ 5 * 1 := by
          rw [abs_mul]
          exact mul_le_mul (hH1'.trans h4d5) hqp_le1 (abs_nonneg _) (by positivity)
        have ha : |temmeH1'' x₀ t * (t * (1 - t)) + temmeH1' x₀ t * (1 - 2 * t)| ≤
            20 / d₀ ^ 5 * 1 + 4 / d₀ ^ 5 * 1 := (abs_add_le _ _).trans (add_le_add ha1 ha2)
        have hc := mul_le_mul (hH1'.trans h4d5) hq_le1 hq_nn (by positivity)
        have hd := mul_le_mul ha hu_le1 (abs_nonneg _) (by positivity)
        calc _ ≤ (20 / d₀ ^ 5 * 1 + 4 / d₀ ^ 5 * 1) * 1 + 4 / d₀ ^ 5 * 1 := add_le_add hd hc
          _ = 28 / d₀ ^ 5 := by ring
      calc _ ≤ (28 / d₀ ^ 5) * (1 / |t - x₀| ^ 2) := by rw [div_eq_mul_one_div]; gcongr
        _ ≤ (28 / d₀ ^ 5) * (1 / d₀ ^ 2) := by have := hinv_u (k := 2) (by omega); gcongr
        _ = 28 / d₀ ^ 7 := by ring
    have hsq_u : |Real.sqrt (x₀ * (1 - x₀)) * (s * (t * (1 - t)) / (t - x₀))| ≤ 1 / d₀ := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hσ_nn, abs_of_nonneg hq_nn, div_eq_mul_one_div,
        ← pow_one |t - x₀|]
      calc _ ≤ 1 * (1 * (1 / d₀ ^ 1)) :=
            mul_le_mul hσ_le1 (mul_le_mul hsq_bd (hinv_u (k := 1) (by omega))
              (by positivity) (by positivity)) (by positivity) zero_le_one
        _ = 1 / d₀ := by ring
    obtain ⟨hg2_eq, hf2_eq, hg3_eq, hf3_eq⟩ := temmeHierarchy_exterior_eq hx₀' hs_ne
    have hs_inv (c : ℝ) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ 6) : |c / s ^ k| ≤ c * P := by
      rw [abs_div, abs_of_nonneg hc, abs_pow, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hinv_s hk) hc
    have hγ_inv {k : ℕ} (hk : k ≤ 6) : |temmeGamma1 x₀ / s ^ k| ≤ Γ * P := by
      rw [abs_div, abs_pow, div_eq_mul_one_div]
      exact mul_le_mul hγ (hinv_s hk) (by positivity) hΓ_nn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [temmeG1_of_ne hx₀' hs_ne]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_nonneg hσ_nn, abs_div, abs_one, ← pow_one |s|]
      have h1 : Real.sqrt (x₀ * (1 - x₀)) / |t - x₀| ≤ U :=
        (div_le_div_of_nonneg_right hσ_le1 hu_pos.le).trans
          ((div_le_div_of_nonneg_left zero_le_one hd₀ hu_ge).trans
            (by simpa only [pow_one] using hU_bd (k := 1) (by omega) (c := 1) (by norm_num)))
      have h2 : 1 / |s| ^ 1 ≤ (15 + 3 * Γ + K) * P :=
        (hinv_s (by omega)).trans (le_mul_of_one_le_left hP_pos.le (by linarith))
      exact (add_le_add h1 h2).trans (by linarith [le_max_right (K + 1) ((15 + 3 * Γ + K) * P + U)])
    · rw [temmeF1_of_ne hx₀' hs_ne]
      have hrew : s * Real.sqrt (x₀ * (1 - x₀)) * (t * (1 - t)) / (t - x₀) ^ 3 =
          (Real.sqrt (x₀ * (1 - x₀)) * (s * (t * (1 - t)) / (t - x₀))) / (t - x₀) ^ 2 := by
        field_simp
      rw [hrew]; refine (abs_sub _ _).trans (hM_bd ?_ ?_)
      · exact (hs_inv 1 zero_le_one (k := 2) (by omega)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hP_pos.le)
      · rw [abs_div, abs_pow, div_eq_mul_one_div]
        exact (mul_le_mul hsq_u (hinv_u (k := 2) (by omega)) (by positivity)
          (by positivity)).trans_eq (by ring) |>.trans
          (hU_bd (k := 3) (by omega) (c := 1) (by norm_num))
    · rw [hg2_eq]
      refine (abs_sub _ _).trans (hM_bd ?_ ?_)
      · refine (abs_sub _ _).trans ?_
        have h1 := hs_inv 1 zero_le_one (k := 3) (by omega)
        have h2 : |temmeGamma1 x₀ / s| ≤ Γ * P := by
          simpa only [pow_one] using hγ_inv (k := 1) (by omega)
        exact (add_le_add h1 h2).trans (by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hP_pos.le)
      · rw [abs_mul, abs_of_nonneg hσ_nn]
        exact (mul_le_mul hσ_le1 hH1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _) |>.trans
          (hU_bd (k := 3) (by omega) (c := 1) (by norm_num))
    · rw [hf2_eq, show Real.sqrt (x₀ * (1 - x₀)) * temmeH1' x₀ t * (s * (t * (1 - t)) / (t - x₀)) =
          temmeH1' x₀ t * (Real.sqrt (x₀ * (1 - x₀)) * (s * (t * (1 - t)) / (t - x₀))) by ring]
      refine (abs_sub _ _).trans (hM_bd ?_ ?_)
      · refine (abs_add_le _ _).trans ?_
        have h3 : |-3 / s ^ 4| ≤ 3 * P := by
          simpa [neg_div] using hs_inv 3 (by norm_num) (k := 4) (by omega)
        have h2 := hγ_inv (k := 2) (by omega)
        exact (add_le_add h3 h2).trans (by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hP_pos.le)
      · rw [abs_mul]
        exact (mul_le_mul hH1' hsq_u (abs_nonneg _) (by positivity)).trans_eq (by ring) |>.trans
          (hU_bd (k := 5) (by omega) (c := 4) (by norm_num))
    · rw [hg3_eq]
      refine (abs_sub _ _).trans (hM_bd ?_ ?_)
      · have hK1 : |temmeF2 (x₀, 0) / s| ≤ K * P := by
          rw [abs_div, div_eq_mul_one_div, ← pow_one |s|]
          exact mul_le_mul hK₂ (hinv_s (k := 1) (by omega)) (by positivity) hK_nn
        have h3 : |-3 / s ^ 5| ≤ 3 * P := by
          simpa [neg_div] using hs_inv 3 (by norm_num) (k := 5) (by omega)
        have h2 := hγ_inv (k := 3) (by omega)
        calc |-3 / s ^ 5 + temmeGamma1 x₀ / s ^ 3 - temmeF2 (x₀, 0) / s|
            ≤ |-3 / s ^ 5| + |temmeGamma1 x₀ / s ^ 3| + |temmeF2 (x₀, 0) / s| :=
              (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 3 * P + Γ * P + K * P := add_le_add (add_le_add h3 h2) hK1
          _ ≤ (15 + 3 * Γ + K) * P := by
              rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hP_pos.le
      · rw [abs_mul, abs_of_nonneg hσ_nn]
        exact (mul_le_mul hσ_le1 hH2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _) |>.trans
          (hU_bd (k := 5) (by omega) (c := 4) (by norm_num))
    · rw [hf3_eq, show Real.sqrt (x₀ * (1 - x₀)) * temmeH2' x₀ t * (s * (t * (1 - t)) / (t - x₀)) =
          temmeH2' x₀ t * (Real.sqrt (x₀ * (1 - x₀)) * (s * (t * (1 - t)) / (t - x₀))) by ring]
      refine (abs_sub _ _).trans (hM_bd ?_ ?_)
      · have hK2 : |temmeF2 (x₀, 0) / s ^ 2| ≤ K * P := by
          rw [abs_div, abs_pow, div_eq_mul_one_div]
          exact mul_le_mul hK₂ (hinv_s (k := 2) (by omega)) (by positivity) hK_nn
        have h15 := hs_inv 15 (by norm_num) (k := 6) (by omega)
        have h3γ : |3 * temmeGamma1 x₀ / s ^ 4| ≤ 3 * Γ * P := by
          rw [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact (mul_le_mul_of_nonneg_left (hγ_inv (k := 4) (by omega)) (by norm_num)).trans_eq
            (by ring)
        calc |15 / s ^ 6 - 3 * temmeGamma1 x₀ / s ^ 4 + temmeF2 (x₀, 0) / s ^ 2|
            ≤ |15 / s ^ 6| + |3 * temmeGamma1 x₀ / s ^ 4| + |temmeF2 (x₀, 0) / s ^ 2| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ ≤ 15 * P + 3 * Γ * P + K * P := add_le_add (add_le_add h15 h3γ) hK2
          _ = (15 + 3 * Γ + K) * P := by ring
      · rw [abs_mul]
        exact (mul_le_mul hH2' hsq_u (abs_nonneg _) (by positivity)).trans_eq (by ring) |>.trans
          (hU_bd (k := 8) (by omega) (c := 28) (by norm_num))

/-- Uniform bound on `TauCeti.temmeBetaC0 x x₀` for `x ∈ (0, 1)` and `x₀ ∈ [δ, 1 - δ]`
(`0 < δ < 1 / 2`). -/
theorem exists_abs_temmeBetaC0_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ M > 0, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), |temmeBetaC0 x x₀| ≤ M := by
  obtain ⟨M, hM, hbd⟩ := exists_temmeHierarchy_bound hδ hδ2
  refine ⟨M, hM, fun x hx x₀ hx₀ ↦ ?_⟩
  rw [temmeBetaC0_eq_neg_temmeG1 hx (Icc_sub_one_subset_Ioo hδ hx₀), abs_neg]
  exact (hbd x₀ hx₀ (temmeBetaEta x x₀)).1

/-- Uniform bound on `TauCeti.temmeBetaC1 x x₀` for `x ∈ (0, 1)` and `x₀ ∈ [δ, 1 - δ]`
(`0 < δ < 1 / 2`). -/
theorem exists_abs_temmeBetaC1_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ M > 0, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), |temmeBetaC1 x x₀| ≤ M := by
  obtain ⟨M, hM, hbd⟩ := exists_temmeHierarchy_bound hδ hδ2
  refine ⟨M + (1 / (12 * δ ^ 2)) * M, by positivity, fun x hx x₀ hx₀ ↦ ?_⟩
  rw [temmeBetaC1_eq_temmeG2_G1 hx (Icc_sub_one_subset_Ioo hδ hx₀)]
  have h1 := (hbd x₀ hx₀ (temmeBetaEta x x₀)).2.2.1
  have h2 := (hbd x₀ hx₀ (temmeBetaEta x x₀)).1
  have hγ := abs_temmeGamma1_le hδ hx₀
  calc |-temmeG2 (x₀, temmeBetaEta x x₀) + temmeGamma1 x₀ * temmeG1 (x₀, temmeBetaEta x x₀)|
      ≤ |temmeG2 (x₀, temmeBetaEta x x₀)| +
          |temmeGamma1 x₀| * |temmeG1 (x₀, temmeBetaEta x x₀)| := by
        rw [← abs_neg (temmeG2 _), ← abs_mul]; exact abs_add_le _ _
    _ ≤ M + (1 / (12 * δ ^ 2)) * M :=
        add_le_add h1 (mul_le_mul hγ h2 (abs_nonneg _) (by positivity))

end TauCeti
