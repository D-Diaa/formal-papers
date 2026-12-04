/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.NumberTheory.Pretentious.HalaszTheorem
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillIteration
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillReduction
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillTop

/-!
# Matomäki–Radziwiłł Short-Interval Theorem for Non-Pretentious Multiplicative Functions

This module assembles the multi-scale prime-factorization iteration
(`PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillIteration`), the top-frequency
estimate (`PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillTop`), and the
reduction lemmas (`PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillReduction`)
into the full
Matomäki–Radziwiłł short-interval $L^2$ cancellation theorem for arbitrary `1`-bounded
multiplicative functions (both continuous integral and discrete sum forms).

## Main results

- `PaperLib.Pretentious.exists_integral_shortIntervalAvg_sq_le_of_distance_ge`: continuous
  short-interval $L^2$ cancellation on `(X, 2X]`.
- `PaperLib.Pretentious.exists_sum_shortIntervalAvg_sq_le_of_distance_ge`: discrete
  short-interval $L^2$ cancellation on `Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊`.
-/

open Complex Real MeasureTheory Set Filter
open scoped BigOperators

namespace PaperLib.Pretentious

public section

noncomputable section

/-! ### 1. Large-interval Halász helper for completely multiplicative functions -/

private lemma exists_integral_shortIntervalAvg_sq_le_large_cm
    (η Δ₀ : ℝ) (hη : 0 < η) (hΔ₀ : 0 < Δ₀) :
    ∃ (B X₀ : ℝ), 2 ≤ B ∧ 10 ≤ X₀ ∧
      ∀ (f : ArithmeticFunction ℂ), f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ (X H : ℝ), X₀ ≤ X → Δ₀ * X < H → H ≤ X / 4 →
        (∀ t : ℝ, |t| ≤ B * X →
          B ≤ _root_.Pretentious.distance f (_root_.Pretentious.archTwist t) X) →
        (1 / X) * ∫ x in Set.Ioc X (2 * X),
          ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤ η := by
  obtain ⟨C, hC, hHMT⟩ := _root_.Pretentious.exists_halasz_montgomery_tenenbaum
  set ε_lg : ℝ := Real.sqrt η
  have hε_lg : 0 < ε_lg := Real.sqrt_pos.mpr hη
  set δ₀ : ℝ := Δ₀ * ε_lg / (15 * C)
  have hδ₀ : 0 < δ₀ := by positivity
  set T : ℝ := max 1 (1 / δ₀)
  have hT1 : 1 ≤ T := le_max_left _ _
  set B : ℝ := max (max 2 T) (4 / δ₀)
  have hB2 : 2 ≤ B := (le_max_left 2 T).trans (le_max_left _ _)
  set X₀ : ℝ := max 10 (Real.exp ((2 / δ₀) ^ 2))
  refine ⟨B, X₀, hB2, le_max_left _ _, fun f hf_cm hf X H hX hH_lo hH_hi hdist ↦ ?_⟩
  have hX10 : 10 ≤ X := (le_max_left 10 _).trans hX
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := lt_trans (mul_pos hΔ₀ hX_pos) hH_lo
  have hpoint : ∀ y : ℝ, X ≤ y → ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤ Δ₀ * ε_lg / 5 := by
    intro y hy
    obtain ⟨t₀, ht₀, _, hbd⟩ := hHMT hf_cm hf (by linarith : 3 ≤ y) hT1
    set M : ℝ := _root_.Pretentious.distanceSq f (_root_.Pretentious.archTwist t₀) y
    have ht₀_abs : |t₀| ≤ B * X := by
      have h1 : |t₀| ≤ T := abs_le.mpr ht₀
      have hTB : T ≤ B := (le_max_right 2 T).trans (le_max_left _ _)
      nlinarith
    have harch_bd : ∀ n : ℕ, ‖_root_.Pretentious.archTwist t₀ n‖ ≤ 1 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [_root_.Pretentious.norm_archTwist_of_ne_zero t₀ hn0]
    have hM_ge : B ^ 2 ≤ M := by
      have hsq : B ^ 2 ≤ _root_.Pretentious.distanceSq f (_root_.Pretentious.archTwist t₀) X := by
        rw [_root_.Pretentious.distanceSq_def,
          ← _root_.Pretentious.sq_distanceOn (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p)]
        exact pow_le_pow_left₀ (by linarith) (hdist t₀ ht₀_abs) 2
      exact hsq.trans (_root_.Pretentious.distanceSqOn_mono le_rfl hy
        (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p))
    have hM_ge_B : B ≤ M := by nlinarith
    have hM_pos : 0 < M := by linarith
    have hterm1 : (1 + M) * Real.exp (-M) ≤ δ₀ := by
      have hprod : (1 + M) * (M / 2) ≤ 2 * Real.exp M := by
        have h1 : 1 + M ≤ 2 * Real.exp (M / 2) := by linarith [Real.add_one_le_exp (M / 2)]
        have h2 : M / 2 ≤ Real.exp (M / 2) := by linarith [Real.add_one_le_exp (M / 2)]
        have h := mul_le_mul h1 h2 (by positivity) (by positivity)
        rwa [show 2 * Real.exp (M / 2) * Real.exp (M / 2) = 2 * Real.exp M by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at h
      have hdiv : (1 + M) * Real.exp (-M) ≤ 4 / M := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos M) hM_pos]; linarith
      exact hdiv.trans ((div_le_iff₀ hM_pos).mpr (by
        have := (div_le_iff₀ hδ₀).mp ((le_max_right _ _).trans hM_ge_B); linarith))
    have hterm2 : 1 / T ≤ δ₀ := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ₀).mp (le_max_right 1 (1 / δ₀)); linarith
    have hterm3 : Real.log (Real.log y) / Real.log y ≤ δ₀ := by
      have hlogy_ge : (2 / δ₀) ^ 2 ≤ Real.log y := by
        rw [← Real.log_exp ((2 / δ₀) ^ 2)]
        exact Real.log_le_log (Real.exp_pos _) (((le_max_right 10 _).trans hX).trans hy)
      set u : ℝ := Real.log y
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hlogy_ge
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsqrt_ge : 2 / δ₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / δ₀)]; exact Real.sqrt_le_sqrt hlogy_ge
      have hlogu : Real.log u ≤ 2 * Real.sqrt u := by
        have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
          (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
        rw [Real.log_sqrt hu_pos.le] at h1; linarith
      calc Real.log u / u
          ≤ (2 * Real.sqrt u) / u := div_le_div_of_nonneg_right hlogu hu_pos.le
        _ = 2 / Real.sqrt u := by
            rw [div_eq_div_iff hu_pos.ne' hsqrt_pos.ne']
            nlinarith [Real.mul_self_sqrt hu_pos.le]
        _ ≤ δ₀ := by
            rw [div_le_iff₀ hsqrt_pos]
            have := (div_le_iff₀ hδ₀).mp hsqrt_ge; linarith
    calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y
        ≤ C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log y) / Real.log y) := hbd
      _ ≤ C * (δ₀ + δ₀ + δ₀) := by gcongr
      _ = Δ₀ * ε_lg / 5 := by dsimp only [δ₀]; field_simp [hC.ne']; ring
  have hpt_sq : ∀ x ∈ Set.Ioc X (2 * X),
      ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤ η := by
    intro x hx
    have hx_pos : 0 < x := hX_pos.trans hx.1
    have h1 := hpoint x hx.1.le
    have h2 := hpoint (x + H) (by linarith [hx.1])
    have hsub_eq : (Finset.Icc 1 ⌊x + H⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) =
        Finset.Icc 1 ⌊x + H⌋₊ \ Finset.Icc 1 ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, hgt⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, hle⟩ ↦
          not_lt_of_ge hle ((Nat.floor_lt hx_pos.le).mpr hgt)⟩,
        fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, (Nat.floor_lt hx_pos.le).mp
          (by by_contra hle; exact hnot ⟨h1, Nat.le_of_not_lt hle⟩)⟩⟩
    have hsub_fin : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + H⌋₊ := fun n hn ↦ by
      have hn' := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans (Nat.floor_mono (by linarith))⟩
    have hnorm : ‖_root_.Pretentious.shortIntervalAvg f x H‖ ≤ ε_lg := by
      rw [_root_.Pretentious.shortIntervalAvg_def, hsub_eq, Finset.sum_sdiff_eq_sub hsub_fin,
        norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
      have htri : ‖(∑ n ∈ Finset.Icc 1 ⌊x + H⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
          (x + H) * (Δ₀ * ε_lg / 5) + x * (Δ₀ * ε_lg / 5) :=
        (norm_sub_le _ _).trans (add_le_add
          (((div_le_iff₀ (by positivity)).mp h2).trans_eq (mul_comm _ _))
          (((div_le_iff₀ hx_pos).mp h1).trans_eq (mul_comm _ _)))
      have hnum : (x + H) * (Δ₀ * ε_lg / 5) + x * (Δ₀ * ε_lg / 5) ≤ 5 * X * (Δ₀ * ε_lg / 5) := by
        have : 0 ≤ Δ₀ * ε_lg / 5 := by positivity
        nlinarith [hx.2]
      calc 1 / H * ‖(∑ n ∈ Finset.Icc 1 ⌊x + H⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
          ≤ 1 / H * (5 * X * (Δ₀ * ε_lg / 5)) :=
            mul_le_mul_of_nonneg_left (htri.trans hnum) (by positivity)
        _ = (Δ₀ * X / H) * ε_lg := by ring
        _ ≤ 1 * ε_lg := mul_le_mul_of_nonneg_right
            ((div_le_one hH_pos).mpr hH_lo.le) hε_lg.le
        _ = ε_lg := one_mul _
    calc ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2
        ≤ ε_lg ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = η := Real.sq_sqrt hη.le
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ _root_.Pretentious.shortIntervalAvg f x H)
      (volume.restrict (Set.Ioc X (2 * X))) := by
    have hg : Measurable (fun x : ℝ ↦ (1 / (H : ℂ)) * ∑ n ∈ Finset.Icc 1 ⌊2 * X + H⌋₊,
        (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ f n) x) :=
      measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
        measurable_const.indicator measurableSet_Ico)
    refine hg.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
    classical
    dsimp only
    rw [_root_.Pretentious.shortIntervalAvg_def]; congr 1
    simp_rw [Set.indicator_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, hlo, hhi⟩
      exact ⟨⟨h1, (Nat.le_floor_iff (by linarith [hx.1])).mpr (by linarith)⟩, hhi⟩
    · rintro ⟨⟨h1, h2⟩, hgt⟩
      have hn_le : (n : ℝ) ≤ x + H :=
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith [hx.1]))
      exact ⟨⟨h1, h2.trans (Nat.floor_mono (by linarith [hx.2]))⟩, by linarith, hgt⟩
  have hint : IntegrableOn (fun x : ℝ ↦ ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2)
      (Set.Ioc X (2 * X)) volume := by
    refine Integrable.mono' (g := fun _ : ℝ ↦ η)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hmeas.norm.pow 2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq x hx
  have hvol : volume.real (Set.Ioc X (2 * X)) = X := by
    rw [Measure.real_def, Real.volume_Ioc, show 2 * X - X = X by ring,
      ENNReal.toReal_ofReal hX_pos.le]
  have hint_le : ∫ x in Set.Ioc X (2 * X), ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤
      X * η := by
    calc ∫ x in Set.Ioc X (2 * X), ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2
        ≤ ∫ _x in Set.Ioc X (2 * X), η :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc hpt_sq
      _ = X * η := by rw [setIntegral_const, smul_eq_mul, hvol]
  calc (1 / X) * ∫ x in Set.Ioc X (2 * X), ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2
      ≤ (1 / X) * (X * η) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = η := by field_simp [hX_pos.ne']

/-! ### 2. Completely multiplicative Matomäki–Radziwiłł short-interval theorem -/

private lemma continuous_norm_dyadicDirichletPoly_sq (f : ℕ → ℂ) (X : ℝ) :
    Continuous (fun t : ℝ ↦ ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2) := by
  have hD : Continuous (_root_.Pretentious.dyadicDirichletPoly f X) := by
    rw [show _root_.Pretentious.dyadicDirichletPoly f X = fun t : ℝ ↦
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) from
      funext (_root_.Pretentious.dyadicDirichletPoly_def f X)]
    have hcsum : ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) →
        Continuous (fun t : ℝ ↦ ∑ n ∈ s, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        intro hpos
        simp_rw [Finset.sum_insert ha]
        refine (continuous_const.mul (Continuous.const_cpow (by fun_prop)
          (Or.inl (Nat.cast_ne_zero.mpr (hpos a (Finset.mem_insert_self a s)).ne')))).add
          (ih fun n hn ↦ hpos n (Finset.mem_insert_of_mem hn))
    refine hcsum _ fun n hn ↦ lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
  exact hD.norm.pow 2

private lemma exists_integral_shortIntervalAvg_sq_le_cm :
    ∀ (η : ℝ), 0 < η →
      ∃ (B H₀ X₀ : ℝ), 2 ≤ B ∧ 4 ≤ H₀ ∧ 100 ≤ X₀ ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ (X H : ℝ), X₀ ≤ X → H₀ ≤ H → H ≤ X / 4 →
          (∀ t : ℝ, |t| ≤ B * X →
            B ≤ _root_.Pretentious.distance f (_root_.Pretentious.archTwist t) X) →
          (1 / X) * ∫ x in Set.Ioc X (2 * X),
            ‖_root_.Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤ η := by
  intro η hη
  set K_s : ℕ := max 1 ⌈Real.sqrt (48000 / η)⌉₊
  have hK_s1 : 1 ≤ K_s := le_max_left _ _
  have hK_s_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hK_s1
  have hKs_sq : (1 / (K_s : ℝ)) ^ 2 ≤ η / 48000 := by
    have h1 : Real.sqrt (48000 / η) ≤ (K_s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 48000 / η ≤ (K_s : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hK_s_pos) (by norm_num)]
    have := (div_le_iff₀ hη).mp h2; linarith
  set Δ : ℝ := min (1 / 4 : ℝ) (Real.sqrt (η / 48000))
  have hΔ0 : 0 < Δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hΔ14 : Δ ≤ 1 / 4 := min_le_left _ _
  have hΔ12 : Δ ≤ 1 / 2 := hΔ14.trans (by norm_num)
  have hΔ_sq : Δ ^ 2 ≤ η / 48000 := by
    have h1 : Δ ≤ Real.sqrt (η / 48000) := min_le_right _ _
    exact (pow_le_pow_left₀ hΔ0.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  set η₁ : ℝ := η / (8 * 6000 * (K_s : ℝ))
  have hη₁ : 0 < η₁ := by positivity
  set η₂ : ℝ := Real.sqrt (η / 48000)
  have hη₂ : 0 < η₂ := Real.sqrt_pos.mpr (by positivity)
  have hη₂_sq : η₂ ^ 2 = η / 48000 := Real.sq_sqrt (by positivity)
  obtain ⟨B_hmt, X₀_hmt, hB_hmt1, hX₀_hmt10, hhmt⟩ :=
    exists_norm_shortIntervalAvg_le_of_distance_ge η₂ Δ hη₂ hΔ0 hΔ12
  obtain ⟨B_lg, X₀_lg, hB_lg2, hX₀_lg10, hlg⟩ :=
    exists_integral_shortIntervalAvg_sq_le_large_cm η Δ hη hΔ0
  set γ : ℝ := η₁ / (8 * 16384)
  have hγ : 0 < γ := by positivity
  obtain ⟨B_top, X₀_top, hB_top1, hX₀_top10, htop⟩ :=
    exists_integral_dyadicDirichletPoly_top_le hγ
  set K : ℝ := max 1 (Real.sqrt (1 / γ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK_sq : 1 / K ^ 2 ≤ γ := by
    have h1 : 1 / γ ≤ K ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 (Real.sqrt (1 / γ))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
    have := (div_le_iff₀ hγ).mp h1; linarith
  set T₀ : ℝ := min 1 (Real.sqrt (γ / 2) / Δ)
  have hT₀_pos : 0 < T₀ := lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr (by positivity)) hΔ0)
  have hT₀_le1 : T₀ ≤ 1 := min_le_left _ _
  set M_L : ℝ := max (Real.exp 160) (Real.exp ((10 ^ 6 : ℝ) / γ))
  have hML_160 : Real.exp 160 ≤ M_L := le_max_left _ _
  have hML_pos : 0 < M_L := lt_of_lt_of_le (Real.exp_pos 160) hML_160
  have hML_log : (10 ^ 6 : ℝ) / Real.log M_L ≤ γ := by
    have h1 : (10 ^ 6 : ℝ) / γ ≤ Real.log M_L := by
      rw [← Real.log_exp ((10 ^ 6 : ℝ) / γ)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hlog_pos : 0 < Real.log M_L := lt_of_lt_of_le (by positivity) h1
    rw [div_le_iff₀ hlog_pos]
    have := (div_le_iff₀ hγ).mp h1; linarith
  set B : ℝ := max (max B_lg B_hmt) B_top
  have hB2 : 2 ≤ B := hB_lg2.trans ((le_max_left _ _).trans (le_max_left _ _))
  set H₀ : ℝ := max (max 4 (Real.sqrt (48000 / η))) (max (2 / γ) (4 * K * Real.exp M_L))
  have hH₀4 : 4 ≤ H₀ := (le_max_left 4 _).trans (le_max_left _ _)
  set X₀ : ℝ := max (max (max 100 X₀_hmt) (max X₀_lg X₀_top))
    (max (Real.exp (10 ^ 6 : ℝ)) (Real.exp (100 * M_L)))
  have hX₀100 : 100 ≤ X₀ :=
    ((le_max_left 100 _).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨B, H₀, X₀, hB2, hH₀4, hX₀100, fun f hf_cm hf X H hX hH hHX hdist ↦ ?_⟩
  by_cases hH_large : Δ * X < H
  · exact hlg f hf_cm hf X H
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hX)
      hH_large hHX fun t ht ↦
        ((le_max_left B_lg B_hmt).trans (le_max_left _ _)).trans
          (hdist t (ht.trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (by linarith))))
  push Not at hH_large
  have hX100 : 100 ≤ X := hX₀100.trans hX
  have hX_pos : 0 < X := by linarith
  have hH4 : 4 ≤ H := hH₀4.trans hH
  have hH_pos : 0 < H := by linarith
  have hHΔ : H / X ≤ Δ := (div_le_iff₀ hX_pos).mpr hH_large
  have hH_inv_sq : (1 / H) ^ 2 ≤ η / 48000 := by
    have h1 : Real.sqrt (48000 / η) ≤ H :=
      ((le_max_right 4 _).trans (le_max_left _ _)).trans hH
    have h2 : 48000 / η ≤ H ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hH_pos) (by norm_num)]
    have := (div_le_iff₀ hη).mp h2; linarith
  have hX_exp6 : Real.exp (10 ^ 6 : ℝ) ≤ X :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hML_hi : M_L ≤ (1 / 100 : ℝ) * Real.log X := by
    have h1 : 100 * M_L ≤ Real.log X := by
      rw [← Real.log_exp (100 * M_L)]
      exact Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
    linarith
  have hvar : ∀ k ∈ Finset.range K_s,
      _root_.Pretentious.shortIntervalVariance f X
        (H / (X + (k : ℝ) * X / (K_s : ℝ))) Δ ≤ η₁ := by
    intro k hk
    set Y_k : ℝ := X + (k : ℝ) * X / (K_s : ℝ)
    have hYk_lo : X ≤ Y_k := by
      dsimp only [Y_k]; linarith [show 0 ≤ (k : ℝ) * X / (K_s : ℝ) by positivity]
    have hYk_hi : Y_k ≤ 2 * X := by
      have hk_le : (k : ℝ) ≤ (K_s : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
      have hdiv : (k : ℝ) * X / (K_s : ℝ) ≤ X := by rw [div_le_iff₀ hK_s_pos]; nlinarith
      dsimp only [Y_k]; linarith
    have hYk_pos : 0 < Y_k := by linarith
    set δ_k : ℝ := H / Y_k
    have hδk_pos : 0 < δ_k := div_pos hH_pos hYk_pos
    have hδk_le_HX : δ_k ≤ H / X := div_le_div_of_nonneg_left hH_pos.le hX_pos hYk_lo
    have hδk_le_Δ : δ_k ≤ Δ := hδk_le_HX.trans hHΔ
    have hδk_ge : H / (2 * X) ≤ δ_k := div_le_div_of_nonneg_left hH_pos.le hYk_pos hYk_hi
    set T_k : ℝ := K / δ_k
    have hTk_lo : 1 ≤ T_k := by
      have h1 : δ_k ≤ 1 / 4 := hδk_le_Δ.trans hΔ14
      rw [show (1 : ℝ) ≤ K / δ_k ↔ δ_k ≤ K from one_le_div hδk_pos]; linarith
    have hTk_hi : T_k ≤ X / (2 * Real.exp M_L) := by
      have hH_exp : 4 * K * Real.exp M_L ≤ H :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hH
      have h1 : T_k ≤ 2 * K * X / H := by
        have := div_le_div_of_nonneg_left hK_pos.le (by positivity : 0 < H / (2 * X)) hδk_ge
        exact this.trans_eq (by field_simp [hX_pos.ne', hH_pos.ne'])
      have h2 : 2 * K * X / H ≤ X / (2 * Real.exp M_L) := by
        rw [div_le_div_iff₀ hH_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left hH_exp hX_pos.le
        linarith
      exact h1.trans h2
    have hTk_le_X : T_k ≤ X := hTk_hi.trans <| by
      have hexp1 : 1 ≤ Real.exp M_L := Real.one_le_exp hML_pos.le
      rw [div_le_iff₀ (by positivity)]; nlinarith
    obtain ⟨S_rem, hS_meas, hS_sub, hS_compl, hS_card⟩ :=
      exists_dyadicDirichletPoly_integral_le_small_add_wellSpaced f hf_cm hf hX_exp6
        hML_160 hML_hi hTk_lo hTk_hi
    have hS_top : ∫ t in S_rem, ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ γ := by
      refine htop ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hX)
        hTk_lo hTk_le_X hf_cm hf (fun t ht ↦ ?_) hS_meas hS_sub fun 𝒯 h𝒯_mem h𝒯_ws ↦ ?_
      · exact (le_max_right _ _).trans
          (hdist t (ht.trans (mul_le_mul_of_nonneg_right hB2 hX_pos.le)))
      · exact (hS_card 𝒯 h𝒯_mem h𝒯_ws).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hint_Icc : IntegrableOn (fun t : ℝ ↦ ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2)
        (Set.Icc (-T_k) T_k) volume :=
      (continuous_norm_dyadicDirichletPoly_sq f X).continuousOn.integrableOn_Icc
    have hint_full : ∫ t in Set.Icc (-T_k) T_k,
        ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ 2 * γ := by
      have hunion : (Set.Icc (-T_k) T_k \ S_rem) ∪ S_rem = Set.Icc (-T_k) T_k :=
        Set.sdiff_union_of_subset hS_sub
      rw [← hunion, setIntegral_union disjoint_sdiff_left hS_meas
        (hint_Icc.mono_set Set.sdiff_subset) (hint_Icc.mono_set hS_sub)]
      linarith [hS_compl.trans hML_log]
    have hsub_mid : {t : ℝ | T₀ < |t| ∧ |t| ≤ T_k} ⊆ Set.Icc (-T_k) T_k :=
      fun t ht ↦ Set.mem_Icc.mpr (abs_le.mp ht.2)
    have hint_mid : ∫ t in {t : ℝ | T₀ < |t| ∧ |t| ≤ T_k},
        ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ 2 * γ :=
      (setIntegral_mono_set hint_Icc (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub_mid)).trans hint_full
    have hlow : (Δ * T₀) ^ 2 * (1 + T₀ / X) ≤ γ := by
      have h1 : Δ * T₀ ≤ Real.sqrt (γ / 2) := by
        have := mul_le_mul_of_nonneg_left (min_le_right 1 (Real.sqrt (γ / 2) / Δ)) hΔ0.le
        rwa [mul_div_cancel₀ _ hΔ0.ne'] at this
      have h2 : (Δ * T₀) ^ 2 ≤ γ / 2 :=
        (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt (by positivity))
      have h3 : 1 + T₀ / X ≤ 2 := by
        have : T₀ / X ≤ 1 := (div_le_one hX_pos).mpr (by linarith only [hT₀_le1, hX100])
        linarith only [this]
      exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq (by ring)
    have htail : 1 / (K * δ_k * X) ≤ γ := by
      have hH_γ : 2 / γ ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
      have h1 : H / 2 ≤ K * δ_k * X := by
        have h2 : H / 2 ≤ δ_k * X := by
          have := mul_le_mul_of_nonneg_right hδk_ge hX_pos.le
          rwa [show H / (2 * X) * X = H / 2 by field_simp [hX_pos.ne']] at this
        refine h2.trans ?_
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg hδk_pos.le hX_pos.le) hK1
      have h2 : 1 / (K * δ_k * X) ≤ 2 / H :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity) h1).trans_eq (by ring)
      exact h2.trans ((div_le_iff₀ hH_pos).mpr (by
        have := (div_le_iff₀ hγ).mp hH_γ; linarith only [this]))
    have hcut := _root_.Pretentious.shortIntervalVariance_le_cutoff hf (X := X) (δ := δ_k)
      (Δ := Δ) (T₀ := T₀) (K := K) (by linarith only [hX100])
      hδk_pos hδk_le_Δ hΔ12 hT₀_pos hK_pos
    have hmid' : ∫ t in {t : ℝ | T₀ < |t| ∧ |t| ≤ K / δ_k},
        ‖_root_.Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ 2 * γ := hint_mid
    have htot : 16384 * (5 * γ) ≤ η₁ := by dsimp only [γ]; linarith only [hη₁]
    linarith only [hcut, hlow, hmid', htail, hK_sq, htot]
  have hlong : ∀ x ∈ Set.Icc X (2 * X),
      ‖_root_.Pretentious.shortIntervalAvg f x (Δ * x)‖ ≤ η₂ :=
    hhmt f hf_cm hf X
      ((((le_max_right 100 _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX)
      fun t ht ↦ ((le_max_right B_lg B_hmt).trans (le_max_left _ _)).trans
        (hdist t (ht.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) hX_pos.le)))
  have hbridge := integral_shortIntervalAvg_sq_le_of_variance hf K_s (by linarith only [hX100])
    (by linarith only [hH4]) (by linarith only [hHX]) hΔ0 hΔ12 hK_s1 hHΔ hvar hlong
  have hHX_sq : (H / X) ^ 2 ≤ η / 48000 :=
    (pow_le_pow_left₀ (by positivity) hHΔ 2).trans hΔ_sq
  have hKη₁ : (K_s : ℝ) * η₁ = η / 48000 := by dsimp only [η₁]; field_simp [hK_s_pos.ne']; ring
  linarith only [hbridge, hKs_sq, hH_inv_sq, hHX_sq, hΔ_sq, hKη₁, hη₂_sq, hη]

/-! ### 3. General multiplicative Matomäki–Radziwiłł theorems (continuous and discrete) -/

/-- **Matomäki–Radziwiłł short-interval $L^2$ cancellation theorem (continuous integral form)**:
for every `ε > 0`, there exist `B ≥ 2`, `H₀ ≥ 4`, and `X₀ ≥ 100` such that every `1`-bounded
multiplicative function `g : ArithmeticFunction ℂ` whose pretentious distance to every
`archTwist t` (`|t| ≤ B * X`) at scale `X ≥ X₀` is at least `B` satisfies
`(1 / X) * ∫ x in Set.Ioc X (2 * X), ‖shortIntervalAvg g x H‖ ^ 2 ≤ ε` for all
`H₀ ≤ H ≤ X / 4`. -/
theorem exists_integral_shortIntervalAvg_sq_le_of_distance_ge :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (B H₀ X₀ : ℝ), 2 ≤ B ∧ 4 ≤ H₀ ∧ 100 ≤ X₀ ∧
        ∀ (g : ArithmeticFunction ℂ), g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
        ∀ (X H : ℝ), X₀ ≤ X → H₀ ≤ H → H ≤ X / 4 →
          (∀ t : ℝ, |t| ≤ B * X →
            B ≤ _root_.Pretentious.distance g (_root_.Pretentious.archTwist t) X) →
          (1 / X) * ∫ x in Set.Ioc X (2 * X),
            ‖_root_.Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤ ε := by
  obtain ⟨C_tr, hC_tr, htr⟩ := exists_integral_shortIntervalAvg_sq_le_of_completelyMultiplicative
  intro ε hε
  set D : ℕ := max 1 ⌈(2 * C_tr / ε) ^ 4⌉₊
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hD_tail : C_tr * (D : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε / 2 := by
    have h1 : (2 * C_tr / ε) ^ 4 ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 2 * C_tr / ε ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (2 * C_tr / ε) 4, ← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    rw [Real.rpow_neg hD_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp h2; linarith
  set η : ℝ := (ε / (2 * C_tr)) ^ 2
  have hη : 0 < η := by positivity
  have hsqrt_η : C_tr * Real.sqrt η = ε / 2 := by
    rw [Real.sqrt_sq (by positivity)]; field_simp [hC_tr.ne']
  obtain ⟨B_cm, H₀_cm, X₀_cm, hB_cm2, hH₀_cm4, hX₀_cm100, hcm⟩ :=
    exists_integral_shortIntervalAvg_sq_le_cm η hη
  set B : ℝ := max B_cm (Real.sqrt (B_cm ^ 2 + 92))
  have hB2 : 2 ≤ B := hB_cm2.trans (le_max_left _ _)
  set H₀ : ℝ := (D : ℝ) * H₀_cm
  have hH₀4 : 4 ≤ H₀ := by
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
    nlinarith
  set X₀ : ℝ := max ((D : ℝ) * X₀_cm) ((D : ℝ) ^ 2)
  have hX₀100 : 100 ≤ X₀ := by
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
    exact (by nlinarith : (100 : ℝ) ≤ (D : ℝ) * X₀_cm).trans (le_max_left _ _)
  refine ⟨B, H₀, X₀, hB2, hH₀4, hX₀100, fun g hg_mult hg X H hX hH hHX hdist ↦ ?_⟩
  have hX_D : (D : ℝ) * X₀_cm ≤ X := (le_max_left _ _).trans hX
  have hX_D2 : (D : ℝ) ^ 2 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith [hX₀100.trans hX]
  have htransfer : (1 / X) * ∫ x in Set.Ioc X (2 * X),
      ‖_root_.Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤
      C_tr * ((D : ℝ) ^ (-(1 / 4 : ℝ)) + Real.sqrt η) := by
    refine htr hg_mult hg D (by nlinarith) (by nlinarith) (by linarith) hD1 hη.le ?_
    intro g_cm hgcm_cm hgcm_bd hgcm_prime d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hd_leD : (d : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hdD
    have hXd_ge : X₀_cm ≤ X / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr ((mul_le_mul_of_nonneg_left hd_leD (by linarith)).trans
        (by linarith))
    have hHd_ge : H₀_cm ≤ H / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr ((mul_le_mul_of_nonneg_left hd_leD (by linarith)).trans
        (by linarith))
    have hHd_le : H / (d : ℝ) ≤ (X / (d : ℝ)) / 4 := by
      rw [div_div, mul_comm (d : ℝ) 4, ← div_div]
      exact div_le_div_of_nonneg_right hHX hd_pos.le
    refine hcm g_cm hgcm_cm hgcm_bd (X / (d : ℝ)) (H / (d : ℝ)) hXd_ge hHd_ge hHd_le fun t ht ↦ ?_
    have ht_BX : |t| ≤ B * X := by
      have h1 : X / (d : ℝ) ≤ X := div_le_self hX_pos.le hd_ge1
      have h2 : B_cm * (X / (d : ℝ)) ≤ B * X :=
        mul_le_mul (le_max_left _ _) h1 (by positivity) (by linarith)
      exact ht.trans h2
    have harch_bd : ∀ n : ℕ, ‖_root_.Pretentious.archTwist t n‖ ≤ 1 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [_root_.Pretentious.norm_archTwist_of_ne_zero t hn0]
    have hdist_eq :
        _root_.Pretentious.distance g_cm (_root_.Pretentious.archTwist t) (X / (d : ℝ)) =
        _root_.Pretentious.distance g (_root_.Pretentious.archTwist t) (X / (d : ℝ)) := by
      rw [_root_.Pretentious.distance_def, _root_.Pretentious.distance_def,
        _root_.Pretentious.distanceOn_def, _root_.Pretentious.distanceOn_def,
        _root_.Pretentious.distanceSqOn_def, _root_.Pretentious.distanceSqOn_def]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hgcm_prime p (_root_.Pretentious.mem_primesInRange.mp hp).1]
    rw [hdist_eq]
    have hXd_le_X : X / (d : ℝ) ≤ X := div_le_self hX_pos.le hd_ge1
    have hshift := distanceSq_le_add_of_le hg harch_bd (by linarith : 2 ≤ X / (d : ℝ)) hXd_le_X
    have hlog_ratio : Real.log (Real.log X / Real.log (X / (d : ℝ))) ≤ 1 := by
      have hXd_sq : X ≤ (X / (d : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hd_pos)]
        have hd2 : (d : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_leD 2
        nlinarith
      have hlog_Xd_pos : 0 < Real.log (X / (d : ℝ)) := Real.log_pos (by linarith)
      have hlog_le : Real.log X ≤ 2 * Real.log (X / (d : ℝ)) := by
        have := Real.log_le_log hX_pos hXd_sq
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hrat2 : Real.log X / Real.log (X / (d : ℝ)) ≤ 2 :=
        (div_le_iff₀ hlog_Xd_pos).mpr hlog_le
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      exact (Real.log_le_log (div_pos hlogX_pos hlog_Xd_pos) hrat2).trans
        (by linarith [Real.log_two_lt_d9])
    have hB_sq : B_cm ^ 2 + 92 ≤
        _root_.Pretentious.distanceSq g (_root_.Pretentious.archTwist t) X := by
      have h1 : B_cm ^ 2 + 92 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (le_max_right B_cm (Real.sqrt (B_cm ^ 2 + 92))) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have h2 : B ^ 2 ≤ _root_.Pretentious.distanceSq g (_root_.Pretentious.archTwist t) X := by
        rw [_root_.Pretentious.distanceSq_def,
          ← _root_.Pretentious.sq_distanceOn (fun p _ ↦ hg p) (fun p _ ↦ harch_bd p)]
        exact pow_le_pow_left₀ (by linarith) (hdist t ht_BX) 2
      exact h1.trans h2
    have hsq_Xd : B_cm ^ 2 ≤
        _root_.Pretentious.distanceSq g (_root_.Pretentious.archTwist t) (X / (d : ℝ)) := by
      linarith
    rw [_root_.Pretentious.distance_def, _root_.Pretentious.distanceOn_def,
      ← _root_.Pretentious.distanceSq_def]
    exact Real.le_sqrt_of_sq_le hsq_Xd
  linarith [mul_add C_tr ((D : ℝ) ^ (-(1 / 4 : ℝ))) (Real.sqrt η)]

/-- **Matomäki–Radziwiłł short-interval $L^2$ cancellation theorem (discrete sum form)**:
for every `ε > 0`, there exist `B ≥ 2`, `H₀ ≥ 4`, and `X₀ ≥ 100` such that every `1`-bounded
multiplicative function `g : ArithmeticFunction ℂ` whose pretentious distance to every
`archTwist t` (`|t| ≤ B * X`) at scale `X ≥ X₀` is at least `B` satisfies
`(1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ‖shortIntervalAvg g m H‖ ^ 2 ≤ ε` for all
`H₀ ≤ H ≤ X / 4`. -/
theorem exists_sum_shortIntervalAvg_sq_le_of_distance_ge :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (B H₀ X₀ : ℝ), 2 ≤ B ∧ 4 ≤ H₀ ∧ 100 ≤ X₀ ∧
        ∀ (g : ArithmeticFunction ℂ), g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
        ∀ (X H : ℝ), X₀ ≤ X → H₀ ≤ H → H ≤ X / 4 →
          (∀ t : ℝ, |t| ≤ B * X →
            B ≤ _root_.Pretentious.distance g (_root_.Pretentious.archTwist t) X) →
          (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
            ‖_root_.Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤ ε := by
  intro ε hε
  obtain ⟨B, H₀_c, X₀_c, hB2, hH₀_c4, hX₀_c100, hint⟩ :=
    exists_integral_shortIntervalAvg_sq_le_of_distance_ge (ε / 8) (by positivity)
  set H₀ : ℝ := max H₀_c (Real.sqrt (256 / ε))
  set X₀ : ℝ := max X₀_c (256 / ε)
  refine ⟨B, H₀, X₀, hB2, hH₀_c4.trans (le_max_left _ _), hX₀_c100.trans (le_max_left _ _),
    fun g hg_mult hg X H hX hH hHX hdist ↦ ?_⟩
  have hX_pos : 0 < X := by linarith [hX₀_c100.trans ((le_max_left _ _).trans hX)]
  have hH_pos : 0 < H := by linarith [hH₀_c4.trans ((le_max_left _ _).trans hH)]
  have hcont := hint g hg_mult hg X H ((le_max_left _ _).trans hX)
    ((le_max_left _ _).trans hH) hHX hdist
  have hdisc := sum_shortIntervalAvg_sq_le_integral hg (X := X) (H := H)
    (by linarith [hX₀_c100.trans ((le_max_left _ _).trans hX)])
    (by linarith [hH₀_c4.trans ((le_max_left _ _).trans hH)]) (by linarith)
  have h64H : 64 / H ^ 2 ≤ ε / 4 := by
    have h1 : 256 / ε ≤ H ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos hH_pos) (by norm_num)]
    have := (div_le_iff₀ hε).mp h1; linarith
  have h64X : 64 / X ≤ ε / 4 := by
    have h1 : 256 / ε ≤ X := (le_max_right _ _).trans hX
    rw [div_le_div_iff₀ hX_pos (by norm_num)]
    have := (div_le_iff₀ hε).mp h1; linarith
  linarith

end

end

end PaperLib.Pretentious
