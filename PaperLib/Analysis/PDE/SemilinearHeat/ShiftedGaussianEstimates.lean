/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.SemilinearHeat.ShiftedGaussianBootstrap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Velázquez–Nguyen Shifted-Gaussian Parabolic Delayed Integral and Smoothing Estimates

Proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Velázquez–Nguyen shifted-Gaussian parabolic delayed integral and $L^\infty$ smoothing estimates
for uniformly bounded classical solutions of the perturbed Ornstein–Uhlenbeck heat equation.

## Main results

* `PaperLib.SemilinearHeat.velazquez_shiftedGaussian_parabolic_estimates_proved`: Velázquez's
  delayed quadratic Volterra inequality in shifted Gaussian $L^{2, r_s(\tau)}_\rho$ norms and
  the parabolic $L^\infty \leftarrow L^{2, r}_\rho$ smoothing bound on $|y| \le \frac{1}{2} K_0
  \sqrt{s}$.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596, Proposition 2.3,
  doi:10.1080/03605309208820896.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626, Section 3, Lemma 3.3,
  doi:10.3934/dcds.2015.35.3585.

## Tags

semilinear heat equation, Ornstein-Uhlenbeck, shifted Gaussian norm, parabolic smoothing
-/

public section

namespace PaperLib.SemilinearHeat

open _root_.MeasureTheory Real Set Filter PaperLib.MeasureTheory PaperLib.OrnsteinUhlenbeck
open scoped Topology Convolution RealInnerProductSpace NNReal

private theorem continuous_const_mul_outerCutoff {n : ℕ} (C₁ K₀ s : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ C₁ * outerCutoff K₀ s z) :=
  continuous_const.mul (outerCutoff_continuous K₀ s)

private theorem abs_const_mul_outerCutoff_le {n : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (K₀ s : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    |C₁ * outerCutoff K₀ s z| ≤ 2 * C₁ := by
  rw [abs_of_nonneg (mul_nonneg hC₁ (outerCutoff_nonneg K₀ s z))]
  calc C₁ * outerCutoff K₀ s z ≤ C₁ * 2 :=
        mul_le_mul_of_nonneg_left (outerCutoff_le_two K₀ s z) hC₁
    _ = 2 * C₁ := by ring

/-- Piece 2b of the Case B nonlinear Duhamel integral: hypercontractive $L^4$ bootstrap on
$[\bar{s} + \log 4, \tau']$ and Volterra integral comparison. -/
private theorem velazquez_part1_caseB_piece2b
    {n : ℕ} {K₀ M₀ C₁ s₀ C_l4 S_init M_nl : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hs₀ : 1 ≤ s₀)
    (hS_nn : 0 ≤ S_init) (hMnl_nn : 0 ≤ M_nl)
    {q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    {s τ : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hsbar_half : s / 2 ≤ s - Real.log s)
    (hτ : τ ∈ Set.Icc (s - Real.log s) s) (hcase : s - Real.log s + 2 * K₀ + Real.log 4 < τ)
    {G_nl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hGnl_cont : ContinuousOn (Function.uncurry G_nl)
      (Set.Icc (s - Real.log s) (τ - 2 * K₀) ×ˢ Set.univ))
    (hGnl_nn : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ G_nl u y)
    (hGnl_bdd : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      ∀ y : EuclideanSpace ℝ (Fin n), G_nl u y ≤ M_nl)
    (hGnl_slice : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - 2 * K₀ - (s - Real.log s)) / 2)) (G_nl u) ≤
        Real.exp 1 * Real.exp (τ - 2 * K₀ - u) *
          (C₁ * shiftedGaussianNorm 2 (K₀ * Real.exp ((u - (s - Real.log s)) / 2))
              (fun z ↦ (q z u) ^ 2) +
            C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) * Real.exp (-(K₀ ^ 2 / 128) * s)))
    (hl4_step : ∀ {u : ℝ}, s - Real.log s + Real.log 4 ≤ u → u ≤ s →
      shiftedGaussianNorm 4 (K₀ * Real.exp ((u - (s - Real.log s)) / 2)) (fun y ↦ q y u) ≤
        C_l4 * (shiftedGaussianNorm 2
            (K₀ * Real.exp ((u - Real.log 4 - (s - Real.log s)) / 2))
            (fun y ↦ q y (u - Real.log 4)) +
          Real.exp (u - (s - Real.log s)) / (s - Real.log s) ^ 2 +
          Real.exp (-(K₀ ^ 2 / 128) * s))) :
    shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - 2 * K₀ - (s - Real.log s)) / 2))
        (fun y ↦ ∫ u in (s - Real.log s + Real.log 4)..(τ - 2 * K₀), G_nl u y) ≤
      (3 * Real.exp 1 * C₁ * C_l4 ^ 2) *
        (∫ t in (s - Real.log s)..max (s - Real.log s) (τ - 2 * K₀),
          Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
            (K₀ * Real.exp ((t - (s - Real.log s)) / 2)) (fun y ↦ q y t)) ^ 2 /
            (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20)) +
      Real.exp 1 * (C₁ * (3 * C_l4 ^ 2 * (2 + 1)) +
        C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)))) *
        (Real.exp (τ - (s - Real.log s)) *
          (S_init + (1 + (τ - (s - Real.log s))) / (s - Real.log s) ^ 2 +
            Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  have hδ₀_pos : 0 < δ₀ := by positivity
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set sbar := s - Real.log s
  set τ' := τ - 2 * K₀
  set rτ' := K₀ * Real.exp ((τ' - sbar) / 2)
  have hrτ'_nn : 0 ≤ rτ' := by positivity
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have hsbar_le_s : sbar ≤ s := by dsimp only [sbar]; linarith [Real.log_nonneg hs_ge]
  have hexp_s_le : Real.exp (-δ₀ * s) ≤ Real.exp (-δ₀ * sbar) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hτ'_gt : sbar + Real.log 4 < τ' := by dsimp only [τ']; linarith
  have hτ'_sbar : sbar ≤ τ' := by linarith
  have hτ'_le_τ : τ' ≤ τ := by dsimp only [τ']; linarith
  have hτ'_le_s : τ' ≤ s := hτ'_le_τ.trans hτ.2
  have hexp_τ'_le : Real.exp (τ' - sbar) ≤ Real.exp (τ - sbar) :=
    Real.exp_le_exp.2 (by linarith)
  have h1_le_tau : 1 / sbar ^ 2 ≤ (1 + (τ - sbar)) / sbar ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [hτ.1]) (sq_nonneg _)
  set rhs_lin : ℝ := Real.exp (τ - sbar) *
    (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar))
  set volt : ℝ := ∫ t in sbar..max sbar τ',
    Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
      (K₀ * Real.exp ((t - sbar) / 2)) (fun y ↦ q y t)) ^ 2 /
      (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20)
  set g_fn : ℝ → ℝ := fun t ↦
    shiftedGaussianNorm 2 (K₀ * Real.exp ((t - sbar) / 2)) (fun y ↦ q y t)
  have hg_cont : ContinuousOn g_fn (Set.Icc sbar τ') :=
    continuousOn_shiftedGaussianNorm_two (M := M₀)
      (hq_cont.mono (Set.prod_mono subset_rfl fun t ht ↦ by change s₀ ≤ t; linarith [ht.1]))
      (fun t ht y ↦ hq_bdd t (by linarith [ht.1]) y)
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).div_const 2))).continuousOn
      (fun _ _ ↦ by positivity)
  have hg_nn : ∀ t ∈ Set.Icc sbar τ', 0 ≤ g_fn t := fun _ _ ↦
    shiftedGaussianNorm_nonneg (by positivity) _
  have hg_le : ∀ t ∈ Set.Icc sbar τ', g_fn t ≤ M₀ := fun t ht ↦
    shiftedGaussianNorm_le_of_bdd two_pos (by positivity) hM₀.le
      (hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, by change s₀ ≤ t; linarith [ht.1]⟩).aestronglyMeasurable
      (hq_bdd t (by linarith [ht.1]))
  have hg_shift_cont : ContinuousOn (fun u ↦ (g_fn (u - Real.log 4)) ^ 2)
      (Set.Icc (sbar + Real.log 4) τ') :=
    (hg_cont.comp (continuousOn_id.sub continuousOn_const) fun u hu ↦ by
      change u - Real.log 4 ∈ Set.Icc sbar τ'; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩).pow 2
  have hint_g : IntervalIntegrable (fun u ↦ Real.exp (τ' - u) * (g_fn (u - Real.log 4)) ^ 2)
      volume (sbar + Real.log 4) τ' :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn.mul
      hg_shift_cont).intervalIntegrable_of_Icc hτ'_gt.le
  have hint_e1 : IntervalIntegrable (fun u ↦ Real.exp (τ' - u) * Real.exp (2 * (u - sbar)))
      volume (sbar + Real.log 4) τ' :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      ).intervalIntegrable _ _
  have hint_e2 : IntervalIntegrable (fun u ↦ Real.exp (τ' - u))
      volume (sbar + Real.log 4) τ' :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  set g_bd2 : ℝ → ℝ := fun u ↦
    (3 * Real.exp 1 * C₁ * C_l4 ^ 2) * (Real.exp (τ' - u) * (g_fn (u - Real.log 4)) ^ 2) +
    ((3 * Real.exp 1 * C₁ * C_l4 ^ 2) / sbar ^ 4) *
      (Real.exp (τ' - u) * Real.exp (2 * (u - sbar))) +
    (Real.exp 1 * (3 * C₁ * C_l4 ^ 2 + C₁ * C_χ) * Real.exp (-δ₀ * sbar)) * Real.exp (τ' - u)
  have hgbd2_int : IntervalIntegrable g_bd2 volume (sbar + Real.log 4) τ' :=
    ((hint_g.const_mul _).add (hint_e1.const_mul _)).add (hint_e2.const_mul _)
  have hT2b_raw : shiftedGaussianNorm 2 rτ' (fun y ↦ ∫ u in (sbar + Real.log 4)..τ', G_nl u y) ≤
      ∫ u in (sbar + Real.log 4)..τ', g_bd2 u :=
    shiftedGaussianNorm_two_integral_le hτ'_gt.le hrτ'_nn hMnl_nn
      (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_left (by linarith)) subset_rfl))
      (fun u hu ↦ hGnl_nn u ⟨by linarith [hu.1], hu.2⟩)
      (fun u hu ↦ hGnl_bdd u ⟨by linarith [hu.1], hu.2⟩) hgbd2_int fun u hu ↦ by
        have hslice := hGnl_slice u ⟨by linarith [hu.1], hu.2⟩
        rw [shiftedGaussianNorm_two_sq_eq (by positivity)] at hslice
        have hl4 := hl4_step hu.1 (hu.2.trans hτ'_le_s)
        have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have hq4_sq : (shiftedGaussianNorm 4 (K₀ * Real.exp ((u - sbar) / 2))
            (fun z ↦ q z u)) ^ 2 ≤
            3 * C_l4 ^ 2 * ((g_fn (u - Real.log 4)) ^ 2 +
              Real.exp (2 * (u - sbar)) / sbar ^ 4 + Real.exp (-δ₀ * sbar)) := by
          have h1 := pow_le_pow_left₀ (shiftedGaussianNorm_nonneg (by positivity) _) hl4 2
          rw [mul_pow] at h1
          have h2 := hsq3 (g_fn (u - Real.log 4)) (Real.exp (u - sbar) / sbar ^ 2)
            (Real.exp (-δ₀ * s))
          have h3 : (Real.exp (u - sbar) / sbar ^ 2) ^ 2 =
              Real.exp (2 * (u - sbar)) / sbar ^ 4 := by
            rw [div_pow, sq (Real.exp _), ← Real.exp_add, ← pow_mul]; congr 2; ring
          have h4 : (Real.exp (-δ₀ * s)) ^ 2 ≤ Real.exp (-δ₀ * sbar) := by
            rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
          rw [h3] at h2
          have h2' : (g_fn (u - Real.log 4) + Real.exp (u - sbar) / sbar ^ 2 +
              Real.exp (-δ₀ * s)) ^ 2 ≤ 3 * ((g_fn (u - Real.log 4)) ^ 2 +
              Real.exp (2 * (u - sbar)) / sbar ^ 4 + Real.exp (-δ₀ * sbar)) := by linarith
          exact h1.trans ((mul_le_mul_of_nonneg_left h2' (sq_nonneg C_l4)).trans_eq (by ring))
        refine hslice.trans ?_
        have h_inner : C₁ * (shiftedGaussianNorm 4 (K₀ * Real.exp ((u - sbar) / 2))
              (fun z ↦ q z u)) ^ 2 + C₁ * C_χ * Real.exp (-δ₀ * s) ≤
            C₁ * (3 * C_l4 ^ 2 * ((g_fn (u - Real.log 4)) ^ 2 +
              Real.exp (2 * (u - sbar)) / sbar ^ 4 + Real.exp (-δ₀ * sbar))) +
              C₁ * C_χ * Real.exp (-δ₀ * sbar) := by gcongr
        calc Real.exp 1 * Real.exp (τ' - u) *
              (C₁ * (shiftedGaussianNorm 4 (K₀ * Real.exp ((u - sbar) / 2))
                (fun z ↦ q z u)) ^ 2 + C₁ * C_χ * Real.exp (-δ₀ * s))
            ≤ Real.exp 1 * Real.exp (τ' - u) *
                (C₁ * (3 * C_l4 ^ 2 * ((g_fn (u - Real.log 4)) ^ 2 +
                  Real.exp (2 * (u - sbar)) / sbar ^ 4 + Real.exp (-δ₀ * sbar))) +
                  C₁ * C_χ * Real.exp (-δ₀ * sbar)) :=
              mul_le_mul_of_nonneg_left h_inner (by positivity)
          _ = g_bd2 u := by dsimp only [g_bd2]; ring
  have hI_g : ∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u) * (g_fn (u - Real.log 4)) ^ 2 ≤
      volt := by
    have hsub : ∫ u in (sbar + Real.log 4)..τ',
        Real.exp (τ' - u) * (g_fn (u - Real.log 4)) ^ 2 =
        ∫ t in sbar..(τ' - Real.log 4), Real.exp (τ' - (t + Real.log 4)) * (g_fn t) ^ 2 := by
      have := intervalIntegral.integral_comp_sub_right
        (fun t ↦ Real.exp (τ' - (t + Real.log 4)) * (g_fn t) ^ 2) (Real.log 4)
        (a := sbar + Real.log 4) (b := τ')
      simpa only [sub_add_cancel, add_sub_cancel_right] using this
    have hvolt_int := intervalIntegrable_exp_mul_sq_div_one_sub_exp_rpow
      (a := sbar) (b := τ') (M := M₀) (θ := (1 : ℝ) / 20) hτ'_sbar
      (by norm_num) (by norm_num) hg_cont hg_nn hg_le
    have hvolt_eq : volt = ∫ t in sbar..τ',
        Real.exp (τ' - t) * (g_fn t) ^ 2 / (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20) := by
      dsimp only [volt, g_fn, τ']
      rw [max_eq_right hτ'_sbar]
      refine intervalIntegral.integral_congr fun t _ ↦ by
        rw [show τ - t - 2 * K₀ = τ - 2 * K₀ - t by ring]
    rw [hsub, hvolt_eq]
    have hmid_mem : τ' - Real.log 4 ∈ Set.uIcc sbar τ' :=
      Set.Icc_subset_uIcc ⟨by linarith, by linarith⟩
    have hvolt_left : IntervalIntegrable (fun t ↦ Real.exp (τ' - t) * (g_fn t) ^ 2 /
        (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20)) volume sbar (τ' - Real.log 4) :=
      hvolt_int.mono_set (Set.uIcc_subset_uIcc_left hmid_mem)
    have hvolt_right : IntervalIntegrable (fun t ↦ Real.exp (τ' - t) * (g_fn t) ^ 2 /
        (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20)) volume (τ' - Real.log 4) τ' :=
      hvolt_int.mono_set (Set.uIcc_subset_uIcc_right hmid_mem)
    have h1 : ∫ t in sbar..(τ' - Real.log 4), Real.exp (τ' - (t + Real.log 4)) * (g_fn t) ^ 2 ≤
        ∫ t in sbar..(τ' - Real.log 4),
          Real.exp (τ' - t) * (g_fn t) ^ 2 / (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (((Real.continuous_exp.comp (continuous_const.sub (continuous_id.add
          continuous_const))).continuousOn.mul
          ((hg_cont.mono (Set.Icc_subset_Icc_right (by linarith))).pow 2))
            |>.intervalIntegrable_of_Icc (by linarith))
        hvolt_left fun t ht ↦ ?_
      have hden_pos : 0 < (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20) :=
        Real.rpow_pos_of_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [ht.2]))) _
      have hden_le : (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [ht.2])))
          (by linarith [Real.exp_pos (-(τ' - t))]) (by positivity)
      have hnum : Real.exp (τ' - (t + Real.log 4)) * (g_fn t) ^ 2 ≤
          Real.exp (τ' - t) * (g_fn t) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
      exact hnum.trans ((le_div_iff₀ hden_pos).2
        (mul_le_of_le_one_right (by positivity) hden_le))
    have h2 : 0 ≤ ∫ t in (τ' - Real.log 4)..τ',
        Real.exp (τ' - t) * (g_fn t) ^ 2 / (1 - Real.exp (-(τ' - t))) ^ ((1 : ℝ) / 20) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        div_nonneg (by positivity)
          (Real.rpow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [ht.2]))) _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hvolt_left hvolt_right
    linarith
  have hI_e1 : (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u) * Real.exp (2 * (u - sbar))) /
      sbar ^ 4 ≤ 2 * rhs_lin := by
    have hrew : (fun u ↦ Real.exp (τ' - u) * Real.exp (2 * (u - sbar))) =
        fun u ↦ Real.exp (τ' - sbar) * Real.exp (u - sbar) := by
      funext u; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hprim : ∫ u in (sbar + Real.log 4)..τ', Real.exp (u - sbar) =
        Real.exp (τ' - sbar) - Real.exp (Real.log 4) := by
      have := intervalIntegral.integral_comp_sub_right Real.exp sbar
        (a := sbar + Real.log 4) (b := τ')
      rw [add_sub_cancel_left, integral_exp] at this; exact this
    have hle_s : Real.exp (τ' - sbar) - Real.exp (Real.log 4) ≤ s := by
      have h1 : Real.exp (τ' - sbar) ≤ Real.exp (Real.log s) :=
        Real.exp_le_exp.2 (by dsimp only [sbar]; linarith)
      rw [Real.exp_log hs_pos] at h1
      linarith [Real.exp_pos (Real.log 4)]
    have hs_sbar : s / sbar ^ 4 ≤ 2 * (1 / sbar ^ 2) := by
      have hs_le : s ≤ 2 * sbar := by linarith
      have hsbar_ge1 : 1 ≤ sbar := by linarith
      have hsq_le : sbar ^ 2 ≤ sbar ^ 3 := by
        calc sbar ^ 2 = sbar ^ 2 * 1 := (mul_one _).symm
          _ ≤ sbar ^ 2 * sbar := mul_le_mul_of_nonneg_left hsbar_ge1 (sq_nonneg _)
          _ = sbar ^ 3 := by ring
      calc s / sbar ^ 4 ≤ (2 * sbar) / sbar ^ 4 := div_le_div_of_nonneg_right hs_le (by positivity)
        _ = 2 / sbar ^ 3 := by field_simp
        _ ≤ 2 / sbar ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hsbar_pos) hsq_le
        _ = 2 * (1 / sbar ^ 2) := by ring
    have h1 : Real.exp (τ' - sbar) * (Real.exp (τ' - sbar) - Real.exp (Real.log 4)) / sbar ^ 4 ≤
        2 * (Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2)) := by
      calc Real.exp (τ' - sbar) * (Real.exp (τ' - sbar) - Real.exp (Real.log 4)) / sbar ^ 4
          ≤ Real.exp (τ - sbar) * s / sbar ^ 4 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            by_cases hnn : 0 ≤ Real.exp (τ' - sbar) - Real.exp (Real.log 4)
            · exact mul_le_mul hexp_τ'_le hle_s hnn (Real.exp_pos _).le
            · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
                (le_of_not_ge hnn)).trans (by positivity)
        _ = Real.exp (τ - sbar) * (s / sbar ^ 4) := by ring
        _ ≤ Real.exp (τ - sbar) * (2 * (1 / sbar ^ 2)) :=
            mul_le_mul_of_nonneg_left hs_sbar (Real.exp_pos _).le
        _ ≤ Real.exp (τ - sbar) * (2 * ((1 + (τ - sbar)) / sbar ^ 2)) := by gcongr
        _ = _ := by ring
    rw [hprim]
    have h2 : Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) ≤ rhs_lin := by
      dsimp only [rhs_lin]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.exp_pos (-δ₀ * sbar)]
    linarith
  have hI_e2 : (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u)) * Real.exp (-δ₀ * sbar) ≤
      rhs_lin := by
    have hprim : ∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u) =
        Real.exp (τ' - (sbar + Real.log 4)) - 1 := by
      have := intervalIntegral.integral_comp_sub_left Real.exp τ'
        (a := sbar + Real.log 4) (b := τ')
      rw [sub_self, integral_exp, Real.exp_zero] at this; exact this
    have hle : Real.exp (τ' - (sbar + Real.log 4)) - 1 ≤ Real.exp (τ - sbar) := by
      have : Real.exp (τ' - (sbar + Real.log 4)) ≤ Real.exp (τ - sbar) :=
        Real.exp_le_exp.2 (by linarith)
      linarith
    rw [hprim]
    have h1 : (Real.exp (τ' - (sbar + Real.log 4)) - 1) * Real.exp (-δ₀ * sbar) ≤
        Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have h2 : Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) ≤ rhs_lin := by
      dsimp only [rhs_lin]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have : 0 ≤ (1 + (τ - sbar)) / sbar ^ 2 := div_nonneg (by linarith [hτ.1]) (sq_nonneg _)
      linarith
    exact h1.trans h2
  rw [intervalIntegral.integral_add ((hint_g.const_mul _).add (hint_e1.const_mul _))
    (hint_e2.const_mul _), intervalIntegral.integral_add (hint_g.const_mul _)
    (hint_e1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hT2b_raw
  have h1 : (3 * Real.exp 1 * C₁ * C_l4 ^ 2) *
      (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u) * (g_fn (u - Real.log 4)) ^ 2) ≤
      (3 * Real.exp 1 * C₁ * C_l4 ^ 2) * volt :=
    mul_le_mul_of_nonneg_left hI_g (by positivity)
  have h2 : ((3 * Real.exp 1 * C₁ * C_l4 ^ 2) / sbar ^ 4) *
      (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u) * Real.exp (2 * (u - sbar))) ≤
      (3 * Real.exp 1 * C₁ * C_l4 ^ 2) * (2 * rhs_lin) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hI_e1 (by positivity)
  have h3 : (Real.exp 1 * (3 * C₁ * C_l4 ^ 2 + C₁ * C_χ) * Real.exp (-δ₀ * sbar)) *
      (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u)) ≤
      Real.exp 1 * (3 * C₁ * C_l4 ^ 2 + C₁ * C_χ) * rhs_lin := by
    have : (Real.exp 1 * (3 * C₁ * C_l4 ^ 2 + C₁ * C_χ) * Real.exp (-δ₀ * sbar)) *
        (∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u)) =
        (Real.exp 1 * (3 * C₁ * C_l4 ^ 2 + C₁ * C_χ)) *
          ((∫ u in (sbar + Real.log 4)..τ', Real.exp (τ' - u)) * Real.exp (-δ₀ * sbar)) := by
      ring
    rw [this]; exact mul_le_mul_of_nonneg_left hI_e2 (by positivity)
  linarith

/-- Piece 2a of the Case B nonlinear Duhamel integral: bound over $[\bar{s}, \bar{s} + \log 4]$
using linear propagation over the fixed horizon $\log 4$. -/
private theorem velazquez_part1_caseB_piece2a
    {n : ℕ} {K₀ M₀ C₁ s₀ A_init S_init M_nl : ℝ} {C_lin : ℝ → ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hs₀ : 1 ≤ s₀)
    (hAinit_pos : 0 < A_init) (hClin_pos : ∀ D ≥ 0, 0 < C_lin D)
    (hS_nn : 0 ≤ S_init) (hMnl_nn : 0 ≤ M_nl)
    {q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    {s τ : ℝ} (hs_ge : 1 ≤ s)
    {G_nl : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hτ : τ ∈ Set.Icc (s - Real.log s) s)
    (hcase : s - Real.log s + 2 * K₀ + Real.log 4 < τ)
    (hGnl_cont : ContinuousOn (Function.uncurry G_nl)
      (Set.Icc (s - Real.log s) (τ - 2 * K₀) ×ˢ Set.univ))
    (hGnl_nn : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ G_nl u y)
    (hGnl_bdd : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      ∀ y : EuclideanSpace ℝ (Fin n), G_nl u y ≤ M_nl)
    (hGnl_slice : ∀ u ∈ Set.Icc (s - Real.log s) (τ - 2 * K₀),
      shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - 2 * K₀ - (s - Real.log s)) / 2)) (G_nl u) ≤
        Real.exp 1 * Real.exp (τ - 2 * K₀ - u) *
          (C₁ * shiftedGaussianNorm 2 (K₀ * Real.exp ((u - (s - Real.log s)) / 2))
              (fun z ↦ (q z u) ^ 2) +
            C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) * Real.exp (-(K₀ ^ 2 / 128) * s)))
    (hlin_prop : ∀ {t₀ t D : ℝ}, 0 ≤ D → s - Real.log s ≤ t₀ → t₀ ≤ t → t ≤ s → t - t₀ ≤ D →
      shiftedGaussianNorm 2 (K₀ * Real.exp ((t - (s - Real.log s)) / 2)) (fun y ↦ q y t) ≤
        C_lin D * (shiftedGaussianNorm 2 (K₀ * Real.exp ((t₀ - (s - Real.log s)) / 2))
            (fun y ↦ q y t₀) +
          Real.exp (t - (s - Real.log s)) / (s - Real.log s) ^ 2 +
          Real.exp (-(K₀ ^ 2 / 128) * s)))
    (hinit_s : shiftedGaussianNorm 2 K₀ (fun y ↦ q y (s - Real.log s)) ≤
      A_init * (S_init + 1 / (s - Real.log s) ^ 2 +
        Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s)))) :
    shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - 2 * K₀ - (s - Real.log s)) / 2))
        (fun y ↦ ∫ u in (s - Real.log s)..(s - Real.log s + Real.log 4), G_nl u y) ≤
      Real.exp 1 * Real.log 4 *
        (C₁ * M₀ * (C_lin (Real.log 4) * (A_init + 4)) +
          C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)))) *
        (Real.exp (τ - (s - Real.log s)) *
          (S_init + (1 + (τ - (s - Real.log s))) / (s - Real.log s) ^ 2 +
            Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  have hδ₀_pos : 0 < δ₀ := by positivity
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set sbar := s - Real.log s
  set τ' := τ - 2 * K₀
  set rτ' := K₀ * Real.exp ((τ' - sbar) / 2)
  have hrτ'_nn : 0 ≤ rτ' := by positivity
  have hsbar_pos : 0 < sbar := by linarith
  have hsbar_le_s : sbar ≤ s := by dsimp only [sbar]; linarith [Real.log_nonneg hs_ge]
  have hexp_s_le : Real.exp (-δ₀ * s) ≤ Real.exp (-δ₀ * sbar) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hτ'_gt : sbar + Real.log 4 < τ' := by dsimp only [τ', sbar]; linarith
  have hτ'_le_s : τ' ≤ s := by dsimp only [τ']; linarith [hτ.2]
  have hexp_τ'_le : Real.exp (τ' - sbar) ≤ Real.exp (τ - sbar) :=
    Real.exp_le_exp.2 (by dsimp only [τ']; linarith)
  have h1_le_tau : 1 / sbar ^ 2 ≤ (1 + (τ - sbar)) / sbar ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [hτ.1]) (sq_nonneg _)
  set B_early_c : ℝ := C_lin (Real.log 4) * (A_init + 4)
  set B_e : ℝ := B_early_c * (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar))
  set rhs_lin : ℝ := Real.exp (τ - sbar) *
    (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar))
  have h1 := shiftedGaussianNorm_two_integral_le (by linarith) hrτ'_nn hMnl_nn
    (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hτ'_gt.le) subset_rfl))
    (fun u hu ↦ hGnl_nn u ⟨hu.1, hu.2.trans hτ'_gt.le⟩)
    (fun u hu ↦ hGnl_bdd u ⟨hu.1, hu.2.trans hτ'_gt.le⟩)
    (g_bd := fun _ ↦ Real.exp 1 * Real.exp (τ' - sbar) *
      (C₁ * M₀ * B_e + C₁ * C_χ * Real.exp (-δ₀ * sbar)))
    intervalIntegrable_const fun u hu ↦ by
      have hslice := hGnl_slice u ⟨hu.1, hu.2.trans hτ'_gt.le⟩
      set ru := K₀ * Real.exp ((u - sbar) / 2)
      have hru_nn : 0 ≤ ru := by positivity
      have hqu_c : Continuous (fun z : E ↦ q z u) :=
        hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, by change s₀ ≤ u; linarith [hu.1]⟩
      have hqu2_c : Continuous (fun z : E ↦ (q z u) ^ 2) := hqu_c.pow 2
      have hcmq : Continuous (fun z : E ↦ M₀ * |q z u|) :=
        continuous_const.mul hqu_c.abs
      have hq2_le : shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) ≤
          M₀ * shiftedGaussianNorm 2 ru (fun z ↦ q z u) := by
        have hpt : ∀ z, |(q z u) ^ 2| ≤ M₀ * |q z u| := fun z ↦ by
          rw [abs_pow, sq]
          exact mul_le_mul_of_nonneg_right (hq_bdd u (by linarith [hu.1]) z) (abs_nonneg _)
        have hmo := shiftedGaussianNorm_mono_pointwise two_pos hru_nn
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (M := M₀ ^ 2) (by norm_num)
            hqu2_c.aestronglyMeasurable (fun z ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
                (hq_bdd u (by linarith [hu.1]) z) 2) ξ)
          (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (M := M₀ ^ 2) (by norm_num)
            hcmq.aestronglyMeasurable (fun z ↦ by
              rw [abs_mul, abs_of_nonneg hM₀.le, abs_abs, sq]
              exact mul_le_mul_of_nonneg_left (hq_bdd u (by linarith [hu.1]) z) hM₀.le) ξ)
          (bddAbove_shiftedGaussianNorm_of_bdd (M := M₀ ^ 2) two_pos (by positivity)
            hcmq.aestronglyMeasurable (fun z ↦ by
              rw [abs_mul, abs_of_nonneg hM₀.le, abs_abs, sq]
              exact mul_le_mul_of_nonneg_left (hq_bdd u (by linarith [hu.1]) z) hM₀.le)) hpt
        rw [shiftedGaussianNorm_const_mul two_pos hru_nn hM₀.le, shiftedGaussianNorm_abs] at hmo
        exact hmo
      have hprop_u := hlin_prop hlog4_pos.le le_rfl hu.1
        (hu.2.trans (hτ'_gt.le.trans hτ'_le_s)) (by linarith [hu.2])
      rw [sub_self, zero_div, Real.exp_zero, mul_one] at hprop_u
      have he_u : Real.exp (u - sbar) ≤ 4 :=
        (Real.exp_le_exp.2 (by linarith [hu.2])).trans_eq (Real.exp_log (by norm_num))
      have hgu_le : shiftedGaussianNorm 2 ru (fun z ↦ q z u) ≤ B_e := by
        have hsum_le : shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar) +
            Real.exp (u - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s) ≤
            (A_init + 4) * (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar)) := by
          have h1 : Real.exp (u - sbar) / sbar ^ 2 ≤ 4 * (1 / sbar ^ 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right he_u (sq_nonneg _)
          have h2 : 0 ≤ 4 * S_init := by positivity
          have h3 : 0 ≤ 3 * Real.exp (-δ₀ * sbar) := by positivity
          linarith [hinit_s, hexp_s_le]
        dsimp only [B_e, B_early_c]
        exact hprop_u.trans ((mul_le_mul_of_nonneg_left hsum_le
          (hClin_pos _ hlog4_pos.le).le).trans_eq (by ring))
      have h1' : Real.exp (τ' - u) ≤ Real.exp (τ' - sbar) :=
        Real.exp_le_exp.2 (by linarith [hu.1])
      refine hslice.trans ?_
      have hq2_bd : shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) ≤ M₀ * B_e :=
        hq2_le.trans (mul_le_mul_of_nonneg_left hgu_le hM₀.le)
      have h_in : C₁ * shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) +
          C₁ * C_χ * Real.exp (-δ₀ * s) ≤
          C₁ * M₀ * B_e + C₁ * C_χ * Real.exp (-δ₀ * sbar) := by
        have h1'' : C₁ * shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) ≤ C₁ * (M₀ * B_e) :=
          mul_le_mul_of_nonneg_left hq2_bd hC₁.le
        have h2'' : C₁ * C_χ * Real.exp (-δ₀ * s) ≤ C₁ * C_χ * Real.exp (-δ₀ * sbar) :=
          mul_le_mul_of_nonneg_left hexp_s_le (by positivity)
        linarith
      have h_in_nn : 0 ≤ C₁ * shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) +
          C₁ * C_χ * Real.exp (-δ₀ * s) :=
        add_nonneg (mul_nonneg hC₁.le (shiftedGaussianNorm_nonneg hru_nn _)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le) h_in h_in_nn
        (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
  have hBe_rhs : Real.exp (τ' - sbar) * (C₁ * M₀ * B_e + C₁ * C_χ * Real.exp (-δ₀ * sbar)) ≤
      (C₁ * M₀ * B_early_c + C₁ * C_χ) * rhs_lin := by
    dsimp only [B_e, rhs_lin]
    have h1' : S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar) ≤
        S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar) := by linarith
    have h2' : Real.exp (-δ₀ * sbar) ≤
        S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar) := by
      have : 0 ≤ (1 + (τ - sbar)) / sbar ^ 2 := div_nonneg (by linarith [hτ.1]) (sq_nonneg _)
      linarith
    have hClin_nn : 0 ≤ C_lin (Real.log 4) := (hClin_pos _ hlog4_pos.le).le
    have h_sum : C₁ * M₀ * (B_early_c * (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar))) +
        C₁ * C_χ * Real.exp (-δ₀ * sbar) ≤ (C₁ * M₀ * B_early_c + C₁ * C_χ) *
        (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar)) := by
      have ha : C₁ * M₀ * (B_early_c * (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar))) ≤
          C₁ * M₀ * B_early_c *
            (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1' (by dsimp only [B_early_c]; positivity)
      have hb : C₁ * C_χ * Real.exp (-δ₀ * sbar) ≤
          C₁ * C_χ * (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar)) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      linarith
    calc Real.exp (τ' - sbar) * (C₁ * M₀ * (B_early_c *
          (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar))) +
          C₁ * C_χ * Real.exp (-δ₀ * sbar))
        ≤ Real.exp (τ - sbar) * ((C₁ * M₀ * B_early_c + C₁ * C_χ) *
            (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar))) :=
          mul_le_mul hexp_τ'_le h_sum (by dsimp only [B_early_c]; positivity)
            (Real.exp_pos _).le
      _ = _ := by ring
  calc shiftedGaussianNorm 2 rτ' (fun y ↦ ∫ u in sbar..(sbar + Real.log 4), G_nl u y)
      ≤ Real.log 4 * (Real.exp 1 * (Real.exp (τ' - sbar) *
          (C₁ * M₀ * B_e + C₁ * C_χ * Real.exp (-δ₀ * sbar)))) := by linarith
    _ ≤ Real.log 4 * (Real.exp 1 * ((C₁ * M₀ * B_early_c + C₁ * C_χ) * rhs_lin)) := by
        gcongr
    _ = _ := by ring

/-- Nonlinear Duhamel kernel integrand in Case B. -/
private noncomputable def velazquezNLKernel {n : ℕ} (K₀ C₁ a' s τ : ℝ)
    (q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp ((1 + C₁ / (s - Real.log s) ^ a') * (τ - 2 * K₀ - u)) *
    ouDriftSemigroup (τ - 2 * K₀ - u) (fun z ↦ C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)) y

/-- Duhamel comparison and norm-splitting projection at $\tau' = \tau - 2 K_0$ in Case B. -/
private theorem velazquez_part1_caseB_duhamel_proj
    {n : ℕ} {K₀ M₀ C₁ a' s₀ : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s τ : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1)
    (hcase : s - Real.log s + 2 * K₀ + Real.log 4 < τ) :
    let sbar := s - Real.log s
    let τ' := τ - 2 * K₀
    let Λ_s := C₁ / sbar ^ a'
    let G_nl := velazquezNLKernel K₀ C₁ a' s τ q
    let M_nl := Real.exp ((1 + Λ_s) * (τ' - sbar)) * (C₁ * (M₀ ^ 2 + 2))
    let rτ' := K₀ * Real.exp ((τ' - sbar) / 2)
    ContinuousOn (Function.uncurry G_nl) (Set.Icc sbar τ' ×ˢ Set.univ) ∧
      (∀ u ∈ Set.Icc sbar τ', ∀ y, 0 ≤ G_nl u y) ∧
      (∀ u ∈ Set.Icc sbar τ', ∀ y, G_nl u y ≤ M_nl) ∧
      shiftedGaussianNorm 2 rτ' (fun y ↦ q y τ') ≤
        shiftedGaussianNorm 2 rτ' (fun y ↦
          Real.exp ((1 + Λ_s) * (τ' - sbar)) *
            ouDriftSemigroup (τ' - sbar) (fun z ↦ |q z sbar|) y) +
        (shiftedGaussianNorm 2 rτ' (fun y ↦ ∫ u in sbar..(sbar + Real.log 4), G_nl u y) +
          shiftedGaussianNorm 2 rτ' (fun y ↦ ∫ u in (sbar + Real.log 4)..τ', G_nl u y)) +
        ((C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) * (τ' - sbar)) *
          shiftedGaussianNorm 2 rτ' (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) +
        ((C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) *
          ((1 + 2 * (n : ℝ)) * Real.exp (τ' - sbar))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set sbar := s - Real.log s
  set τ' := τ - 2 * K₀
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have hτ'_gt : sbar + Real.log 4 < τ' := by dsimp only [τ', sbar]; linarith
  have hτ'_sbar : sbar ≤ τ' := by linarith
  set Λ_s : ℝ := C₁ / sbar ^ a'
  have hΛs_nn : 0 ≤ Λ_s := by positivity
  let F_nl : E → ℝ → ℝ := fun z t ↦ C₁ * ((q z t) ^ 2 + outerCutoff K₀ s z)
  have hFnl_cont : ContinuousOn (Function.uncurry F_nl) (Set.univ ×ˢ Set.Icc sbar (τ' + 1)) :=
    continuousOn_const.mul (((hq_cont.mono (Set.prod_mono subset_rfl
      fun t ht ↦ by change s₀ ≤ t; linarith [ht.1])).pow 2).add
      ((outerCutoff_continuous K₀ s).comp continuous_fst).continuousOn)
  have hFnl_nn : ∀ t ∈ Set.Icc sbar (τ' + 1), ∀ z, 0 ≤ F_nl z t := fun t _ z ↦
    mul_nonneg hC₁.le (add_nonneg (sq_nonneg _) (outerCutoff_nonneg K₀ s z))
  have hFnl_bdd : ∀ t ∈ Set.Icc sbar (τ' + 1), ∀ z, F_nl z t ≤ C₁ * (M₀ ^ 2 + 2) :=
    fun t ht z ↦ by
      have hq2 : (q z t) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq_bdd t (by linarith [ht.1]) z) 2
      have hle2 := outerCutoff_le_two K₀ s z
      dsimp only [F_nl]
      exact mul_le_mul_of_nonneg_left (add_le_add hq2 hle2) hC₁.le
  have hnl_cmp : ∀ y : E, |q y τ'| ≤
      Real.exp ((1 + Λ_s) * (τ' - sbar)) * ouDriftSemigroup (τ' - sbar) (fun z ↦ |q z sbar|) y +
      (∫ u in sbar..τ', Real.exp ((1 + Λ_s) * (τ' - u)) *
        ouDriftSemigroup (τ' - u) (fun z ↦ F_nl z u) y) +
      (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) *
        ((τ' - sbar) * ‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (τ' - sbar)) := fun y ↦
    ou_duhamel_comparison (α := α_coeff) (N := N_rem) (F := F_nl)
      (t₀ := sbar) (t₁ := τ' + 1) (Λ := Λ_s) (M₀ := M₀)
      (M_F := C₁ * (M₀ ^ 2 + 2)) (C_q := C₁ / sbar ^ 2) (by linarith) hΛs_nn hM₀.le
      (by positivity) (by positivity)
      (hq_cont.mono (Set.prod_mono subset_rfl fun t ht ↦ by change s₀ ≤ t; linarith [ht.1]))
      (fun t ht ↦ hq_c2 t (by linarith [ht.1]))
      (fun z t ht ↦ hq_diff z t (by linarith [ht.1]))
      (fun t ht z ↦ hq_bdd t (by linarith [ht.1]) z)
      (fun t ht z ↦ hq_pde t (by linarith [ht.1]) z)
      (fun t ht z ↦ (hα t (by linarith [ht.1]) z).trans
        (div_le_div_of_nonneg_left hC₁.le (Real.rpow_pos_of_pos hsbar_pos a')
          (Real.rpow_le_rpow hsbar_pos.le ht.1.le ha'.le)))
      (fun t ht z ↦ by
        have h1 := hN t (by linarith [ht.1]) z
        have hind := indicator_le_outerCutoff_of_ratio hK₀ hs_pos
          (by linarith [ht.1] : 49 / 64 * s ≤ t) z
        have hinv : (‖z‖ ^ 2 + 1) / t ^ 2 ≤ (‖z‖ ^ 2 + 1) / sbar ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hsbar_pos)
            (pow_le_pow_left₀ hsbar_pos.le ht.1.le 2)
        calc |N_rem z t|
            ≤ C₁ * ((q z t) ^ 2 + (‖z‖ ^ 2 + 1) / sbar ^ 2 + outerCutoff K₀ s z) :=
              h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le)
          _ = F_nl z t + C₁ / sbar ^ 2 * (‖z‖ ^ 2 + 1) := by dsimp only [F_nl]; ring)
      hFnl_cont hFnl_nn hFnl_bdd τ' ⟨hτ'_sbar, by linarith⟩ y
  set rτ' := K₀ * Real.exp ((τ' - sbar) / 2)
  have hrτ'_nn : 0 ≤ rτ' := by positivity
  have hqτ'_c : Continuous (fun y : E ↦ q y τ') :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ τ'; linarith⟩
  have hqsbar_c : Continuous (fun y : E ↦ q y sbar) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ sbar; linarith⟩
  set a1 : E → ℝ := fun y ↦
    Real.exp ((1 + Λ_s) * (τ' - sbar)) * ouDriftSemigroup (τ' - sbar) (fun z ↦ |q z sbar|) y
  set G_nl : ℝ → E → ℝ := velazquezNLKernel K₀ C₁ a' s τ q
  set a2 : E → ℝ := fun y ↦ ∫ u in sbar..τ', G_nl u y
  have hGnl_cont : ContinuousOn (Function.uncurry G_nl) (Set.Icc sbar τ' ×ˢ Set.univ) :=
    continuousOn_ouDriftSemigroup_family (F := F_nl) le_rfl (M := C₁ * (M₀ ^ 2 + 2))
      (hFnl_cont.mono (Set.prod_mono subset_rfl fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩))
      (fun u hu z ↦ by
        rw [abs_of_nonneg (hFnl_nn u ⟨hu.1, by linarith [hu.2]⟩ z)]
        exact hFnl_bdd u ⟨hu.1, by linarith [hu.2]⟩ z)
  have hGnl_nn : ∀ u ∈ Set.Icc sbar τ', ∀ y, 0 ≤ G_nl u y := fun u hu y ↦
    mul_nonneg (Real.exp_pos _).le
      (ouDriftSemigroup_nonneg (τ' - u) (fun z ↦ hFnl_nn u ⟨hu.1, by linarith [hu.2]⟩ z) y)
  set M_nl : ℝ := Real.exp ((1 + Λ_s) * (τ' - sbar)) * (C₁ * (M₀ ^ 2 + 2))
  have hGnl_bdd : ∀ u ∈ Set.Icc sbar τ', ∀ y, G_nl u y ≤ M_nl := fun u hu y ↦
    mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hu.1]))
      ((le_abs_self _).trans (ouDriftSemigroup_abs_le' (M := C₁ * (M₀ ^ 2 + 2))
        ((hFnl_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, ⟨hu.1, by linarith [hu.2]⟩⟩).aestronglyMeasurable)
        (fun z ↦ by
          dsimp
          rw [abs_of_nonneg (hFnl_nn u ⟨hu.1, by linarith [hu.2]⟩ z)]
          exact hFnl_bdd u ⟨hu.1, by linarith [hu.2]⟩ z) y))
      (ouDriftSemigroup_nonneg (τ' - u) (fun z ↦ hFnl_nn u ⟨hu.1, by linarith [hu.2]⟩ z) y)
      (Real.exp_pos _).le
  have ha1_meas : AEStronglyMeasurable a1 volume :=
    (continuous_const.mul (continuous_ouDriftSemigroup (sub_nonneg.2 hτ'_sbar) (M := M₀)
      hqsbar_c.abs (fun z ↦ by rw [abs_abs]; exact hq_bdd sbar (by linarith) z))
      ).aestronglyMeasurable
  have ha1_bdd : ∀ y, |a1 y| ≤ Real.exp ((1 + Λ_s) * (τ' - sbar)) * M₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (ouDriftSemigroup_abs_le' hqsbar_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd sbar (by linarith) z) y) (Real.exp_pos _).le
  have ha2_cont : Continuous a2 := continuous_intervalIntegral_of_continuousOn hτ'_sbar
    hGnl_cont fun u hu y ↦ by rw [abs_of_nonneg (hGnl_nn u hu y)]; exact hGnl_bdd u hu y
  have ha2_bdd : ∀ y, |a2 y| ≤ (τ' - sbar) * M_nl := fun y ↦ by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hτ'_sbar fun u hu ↦ hGnl_nn u hu y)]
    have hcy : ContinuousOn (fun u ↦ G_nl u y) (Set.Icc sbar τ') :=
      hGnl_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
    calc ∫ u in sbar..τ', G_nl u y ≤ ∫ _ in sbar..τ', M_nl :=
          intervalIntegral.integral_mono_on hτ'_sbar (hcy.intervalIntegrable_of_Icc hτ'_sbar)
            intervalIntegrable_const fun u hu ↦ hGnl_bdd u hu y
      _ = (τ' - sbar) * M_nl := by rw [intervalIntegral.integral_const, smul_eq_mul]
  set c3 : ℝ := (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) * (τ' - sbar)
  set c4 : ℝ := (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) *
    ((1 + 2 * (n : ℝ)) * Real.exp (τ' - sbar))
  have hproj := shiftedGaussianNorm_two_le_of_duhamel_bound (f := fun y ↦ q y τ')
    (a1 := a1) (a2 := a2) (c3 := c3) (c4 := c4) hrτ'_nn (by positivity) (by positivity)
    (by positivity) (by positivity) hqτ'_c.aestronglyMeasurable ⟨M₀, hq_bdd τ' (by linarith)⟩
    ha1_meas ha1_bdd ha2_cont.aestronglyMeasurable ha2_bdd (fun y ↦ by
      have := hnl_cmp y; dsimp only [a1, a2, G_nl, velazquezNLKernel, F_nl, c3, c4]; linarith)
  set a2_1 : E → ℝ := fun y ↦ ∫ u in sbar..(sbar + Real.log 4), G_nl u y
  set a2_2 : E → ℝ := fun y ↦ ∫ u in (sbar + Real.log 4)..τ', G_nl u y
  have ha2_split : a2 = fun y ↦ a2_1 y + a2_2 y := by
    funext y; dsimp only [a2, a2_1, a2_2]
    have hcy : ContinuousOn (fun u ↦ G_nl u y) (Set.Icc sbar τ') :=
      hGnl_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcy.mono (Set.Icc_subset_Icc_right hτ'_gt.le)).intervalIntegrable_of_Icc (by linarith))
      ((hcy.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        hτ'_gt.le)).symm
  have hT2 : shiftedGaussianNorm 2 rτ' a2 ≤
      shiftedGaussianNorm 2 rτ' a2_1 + shiftedGaussianNorm 2 rτ' a2_2 := by
    rw [ha2_split]
    have ha21_c := continuous_intervalIntegral_of_continuousOn (by linarith)
      (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hτ'_gt.le) subset_rfl))
      (fun u hu y ↦ by
        rw [abs_of_nonneg (hGnl_nn u ⟨hu.1, hu.2.trans hτ'_gt.le⟩ y)]
        exact hGnl_bdd u ⟨hu.1, hu.2.trans hτ'_gt.le⟩ y)
    have ha22_c := continuous_intervalIntegral_of_continuousOn hτ'_gt.le
      (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_left (by linarith)) subset_rfl))
      (fun u hu y ↦ by
        rw [abs_of_nonneg (hGnl_nn u ⟨by linarith [hu.1], hu.2⟩ y)]
        exact hGnl_bdd u ⟨by linarith [hu.1], hu.2⟩ y)
    have ha21_b : ∀ y, |a2_1 y| ≤ Real.log 4 * M_nl := fun y ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun u hu ↦ hGnl_nn u ⟨hu.1, hu.2.trans hτ'_gt.le⟩ y)]
      have hcy : ContinuousOn (fun u ↦ G_nl u y) (Set.Icc sbar (sbar + Real.log 4)) :=
        (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hτ'_gt.le) subset_rfl)).comp
          (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
      calc ∫ u in sbar..(sbar + Real.log 4), G_nl u y
          ≤ ∫ _ in sbar..(sbar + Real.log 4), M_nl :=
            intervalIntegral.integral_mono_on (by linarith)
              (hcy.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
              fun u hu ↦ hGnl_bdd u ⟨hu.1, hu.2.trans hτ'_gt.le⟩ y
        _ = Real.log 4 * M_nl := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have ha22_b : ∀ y, |a2_2 y| ≤ (τ' - (sbar + Real.log 4)) * M_nl := fun y ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hτ'_gt.le
        fun u hu ↦ hGnl_nn u ⟨by linarith [hu.1], hu.2⟩ y)]
      have hcy : ContinuousOn (fun u ↦ G_nl u y) (Set.Icc (sbar + Real.log 4) τ') :=
        (hGnl_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_left (by linarith)) subset_rfl)).comp
          (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
      calc ∫ u in (sbar + Real.log 4)..τ', G_nl u y
          ≤ ∫ _ in (sbar + Real.log 4)..τ', M_nl :=
            intervalIntegral.integral_mono_on hτ'_gt.le
              (hcy.intervalIntegrable_of_Icc hτ'_gt.le) intervalIntegrable_const
              fun u hu ↦ hGnl_bdd u ⟨by linarith [hu.1], hu.2⟩ y
        _ = (τ' - (sbar + Real.log 4)) * M_nl := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
    exact shiftedGaussianNorm_two_add_le hrτ'_nn ha21_c.aestronglyMeasurable
      ha22_c.aestronglyMeasurable
      (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num)
        ha21_c.aestronglyMeasurable ha21_b ξ)
      (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num)
        ha22_c.aestronglyMeasurable ha22_b ξ)
      (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity)
        ha21_c.aestronglyMeasurable ha21_b)
      (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity)
        ha22_c.aestronglyMeasurable ha22_b)
  exact ⟨hGnl_cont, hGnl_nn, hGnl_bdd, by linarith⟩

/-- Nonlinear Duhamel and Volterra estimate on $[\bar{s}, \tau']$ with $\tau' = \tau - 2 K_0 >
\bar{s} + \log 4$. -/
private theorem velazquez_part1_caseB
    {n : ℕ} {K₀ M₀ C₁ a' s₀ C_q2 A_init C_l4 : ℝ} {C_lin : ℝ → ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    (hC_q2_pos : 0 < C_q2) (hAinit_pos : 0 < A_init) (hCl4_pos : 0 < C_l4)
    (hClin_pos : ∀ D ≥ 0, 0 < C_lin D)
    (hC_q2 : ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ y : EuclideanSpace ℝ (Fin n),
            |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) ''
        Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 2 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C_q2 * (r ^ 2 + 1))
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s τ : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hsbar_half : s / 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s))
    (hlog_bound : C₁ * Real.log s / (s - Real.log s) ^ a' ≤ 1)
    (hτ : τ ∈ Set.Icc (s - Real.log s) s) (hcase : s - Real.log s + 2 * K₀ + Real.log 4 < τ)
    (hlin_prop : ∀ {t₀ t D : ℝ}, 0 ≤ D → s - Real.log s ≤ t₀ → t₀ ≤ t → t ≤ s → t - t₀ ≤ D →
      shiftedGaussianNorm 2 (K₀ * Real.exp ((t - (s - Real.log s)) / 2)) (fun y ↦ q y t) ≤
        C_lin D * (shiftedGaussianNorm 2 (K₀ * Real.exp ((t₀ - (s - Real.log s)) / 2))
            (fun y ↦ q y t₀) +
          Real.exp (t - (s - Real.log s)) / (s - Real.log s) ^ 2 +
          Real.exp (-(K₀ ^ 2 / 128) * s)))
    (hinit_s : shiftedGaussianNorm 2 K₀ (fun y ↦ q y (s - Real.log s)) ≤
      A_init * (sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
          Set.Icc (s - Real.log s - 1) (s - Real.log s)) +
        1 / (s - Real.log s) ^ 2 + Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s))))
    (hl4_step : ∀ {u : ℝ}, s - Real.log s + Real.log 4 ≤ u → u ≤ s →
      shiftedGaussianNorm 4 (K₀ * Real.exp ((u - (s - Real.log s)) / 2)) (fun y ↦ q y u) ≤
        C_l4 * (shiftedGaussianNorm 2
            (K₀ * Real.exp ((u - Real.log 4 - (s - Real.log s)) / 2))
            (fun y ↦ q y (u - Real.log 4)) +
          Real.exp (u - (s - Real.log s)) / (s - Real.log s) ^ 2 +
          Real.exp (-(K₀ ^ 2 / 128) * s))) :
    shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - (s - Real.log s)) / 2)) (fun y ↦ q y τ) ≤
      (C_lin (2 * K₀) * (Real.exp 1 * A_init +
        Real.exp 1 * Real.log 4 * (C₁ * M₀ * (C_lin (Real.log 4) * (A_init + 4)) +
          C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)))) +
        Real.exp 1 * (C₁ * (3 * C_l4 ^ 2 * (2 + 1)) +
          C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2)))) +
        C₁ * Real.exp 1 * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ))) +
        3 * Real.exp 1 * C₁ * C_l4 ^ 2 + 1)) *
      (Real.exp (τ - (s - Real.log s)) *
          (sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
              Set.Icc (s - Real.log s - 1) (s - Real.log s)) +
            (1 + (τ - (s - Real.log s))) / (s - Real.log s) ^ 2 +
            Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s))) +
        ∫ t in (s - Real.log s)..max (s - Real.log s) (τ - 2 * K₀),
          Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
            (K₀ * Real.exp ((t - (s - Real.log s)) / 2)) (fun y ↦ q y t)) ^ 2 /
            (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  have hδ₀_pos : 0 < δ₀ := by positivity
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  have hCχ_pos : 0 < C_χ := by positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set sbar := s - Real.log s
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have hsbar_le_s : sbar ≤ s := by
    dsimp only [sbar]; linarith [Real.log_nonneg hs_ge]
  have hexp_s_le : Real.exp (-δ₀ * s) ≤ Real.exp (-δ₀ * sbar) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsqrt_eq : Real.exp ((s - sbar) / 2) = Real.sqrt s := by
    rw [show s - sbar = Real.log s by dsimp only [sbar]; ring, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hs_pos]; congr 1; ring
  set S_init := sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
    Set.Icc (sbar - 1) sbar)
  have hS_bdd : BddAbove ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
      Set.Icc (sbar - 1) sbar) := by
    refine ⟨M₀, ?_⟩; rintro _ ⟨σ, hσ, rfl⟩
    have hσ_c : Continuous (fun y : E ↦ q y σ) :=
      hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, by change s₀ ≤ σ; linarith [hσ.1]⟩
    exact shiftedGaussianNorm_le_of_bdd two_pos le_rfl hM₀.le hσ_c.aestronglyMeasurable
      (hq_bdd σ (by linarith [hσ.1]))
  have hS_nn : 0 ≤ S_init :=
    (shiftedGaussianNorm_nonneg le_rfl (fun y ↦ q y (sbar - 1))).trans
      (le_csSup hS_bdd ⟨sbar - 1, ⟨le_rfl, by linarith⟩, rfl⟩)
  set rhs_lin : ℝ := Real.exp (τ - sbar) *
    (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar))
  have hrhs_lin_nn : 0 ≤ rhs_lin := by
    dsimp only [rhs_lin]; have := (Real.exp_pos (-δ₀ * sbar)).le; have : 0 ≤ τ - sbar :=
      sub_nonneg.2 hτ.1; positivity
  set volt : ℝ := ∫ t in sbar..max sbar (τ - 2 * K₀),
    Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
      (K₀ * Real.exp ((t - sbar) / 2)) (fun y ↦ q y t)) ^ 2 /
      (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20)
  have h1_le_exp : 1 ≤ Real.exp (τ - sbar) := Real.one_le_exp (sub_nonneg.2 hτ.1)
  have h1_le_tau : 1 / sbar ^ 2 ≤ (1 + (τ - sbar)) / sbar ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [hτ.1]) (sq_nonneg _)
  set B_early_c : ℝ := C_lin (Real.log 4) * (A_init + 4)
  set C_b_lin : ℝ := Real.exp 1 * A_init +
    Real.exp 1 * Real.log 4 * (C₁ * M₀ * B_early_c + C₁ * C_χ) +
    Real.exp 1 * (C₁ * (3 * C_l4 ^ 2 * (2 + 1)) + C₁ * C_χ) +
    C₁ * Real.exp 1 * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)))
  set C_b_volt : ℝ := 3 * Real.exp 1 * C₁ * C_l4 ^ 2
  set τ' := τ - 2 * K₀
  have hτ'_gt : sbar + Real.log 4 < τ' := by dsimp only [τ']; linarith
  have hτ'_sbar : sbar ≤ τ' := by linarith
  have hτ'_le_τ : τ' ≤ τ := by dsimp only [τ']; linarith
  have hτ'_le_s : τ' ≤ s := hτ'_le_τ.trans hτ.2
  have hvolt_nn : 0 ≤ volt := by
    dsimp only [volt]; rw [max_eq_right hτ'_sbar]
    exact intervalIntegral.integral_nonneg hτ'_sbar fun t ht ↦
      div_nonneg (by positivity)
        (Real.rpow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
          (by dsimp only [τ'] at ht; linarith [ht.2]))) _)
  have hstepB1 := hlin_prop (by positivity : 0 ≤ 2 * K₀) hτ'_sbar hτ'_le_τ hτ.2
    (by dsimp only [τ']; linarith)
  set Λ_s : ℝ := C₁ / sbar ^ a'
  have hΛs_nn : 0 ≤ Λ_s := by positivity
  have hexp_Λs : ∀ u ∈ Set.Icc sbar τ', Real.exp (Λ_s * (τ' - u)) ≤ Real.exp 1 := fun u hu ↦
    Real.exp_le_exp.2 (by
      have h1 : τ' - u ≤ Real.log s := by dsimp only [sbar] at hu ⊢; linarith [hu.1, hτ'_le_s]
      calc Λ_s * (τ' - u) ≤ Λ_s * Real.log s := mul_le_mul_of_nonneg_left h1 hΛs_nn
        _ = C₁ * Real.log s / sbar ^ a' := by dsimp only [Λ_s]; ring
        _ ≤ 1 := hlog_bound)
  obtain ⟨hGnl_cont, hGnl_nn, hGnl_bdd, hproj⟩ :=
    velazquez_part1_caseB_duhamel_proj hK₀ hM₀ hC₁ ha' hs₀ hq_cont hq_c2 hq_diff hq_bdd hq_pde
      hα hN hs_ge hsbar_ge hsbar_ratio hcase
  set rτ' := K₀ * Real.exp ((τ' - sbar) / 2)
  have hrτ'_nn : 0 ≤ rτ' := by positivity
  have hqsbar_c : Continuous (fun y : E ↦ q y sbar) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ sbar; linarith⟩
  set G_nl : ℝ → E → ℝ := velazquezNLKernel K₀ C₁ a' s τ q
  set a1 : E → ℝ := fun y ↦
    Real.exp ((1 + Λ_s) * (τ' - sbar)) * ouDriftSemigroup (τ' - sbar) (fun z ↦ |q z sbar|) y
  set a2_1 : E → ℝ := fun y ↦ ∫ u in sbar..(sbar + Real.log 4), G_nl u y
  set a2_2 : E → ℝ := fun y ↦ ∫ u in (sbar + Real.log 4)..τ', G_nl u y
  set c3 : ℝ := (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) * (τ' - sbar)
  set c4 : ℝ := (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) *
    ((1 + 2 * (n : ℝ)) * Real.exp (τ' - sbar))
  have hexp_τ'_le : Real.exp (τ' - sbar) ≤ Real.exp (τ - sbar) :=
    Real.exp_le_exp.2 (by linarith)
  -- Term 1 bound.
  have hT1 : shiftedGaussianNorm 2 rτ' a1 ≤ Real.exp 1 * A_init * rhs_lin := by
    rw [shiftedGaussianNorm_const_mul two_pos hrτ'_nn (Real.exp_pos _).le]
    have hr_eq : rτ' = Real.exp ((τ' - sbar) / 2) * K₀ := by dsimp only [rτ']; ring
    rw [hr_eq]
    have hcon := ouDriftSemigroup_shiftedGaussianNorm_two_le (sub_nonneg.2 hτ'_sbar) hK₀.le
      hM₀.le hqsbar_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd sbar (by linarith) z)
    have habs_eq : shiftedGaussianNorm 2 K₀ (fun z ↦ |q z sbar|) =
        shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar) := by
      exact shiftedGaussianNorm_abs _ _ _
    rw [habs_eq] at hcon
    have hexp_split : Real.exp ((1 + Λ_s) * (τ' - sbar)) =
        Real.exp (Λ_s * (τ' - sbar)) * Real.exp (τ' - sbar) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinit_rhs : Real.exp (τ' - sbar) * shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar) ≤
        A_init * rhs_lin := by
      dsimp only [rhs_lin]
      calc Real.exp (τ' - sbar) * shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar)
          ≤ Real.exp (τ - sbar) * (A_init * (S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar))) :=
            mul_le_mul hexp_τ'_le hinit_s (shiftedGaussianNorm_nonneg hK₀.le _)
              (Real.exp_pos _).le
        _ ≤ Real.exp (τ - sbar) * (A_init * (S_init + (1 + (τ - sbar)) / sbar ^ 2 +
              Real.exp (-δ₀ * sbar))) := by gcongr
        _ = _ := by ring
    calc Real.exp ((1 + Λ_s) * (τ' - sbar)) *
          shiftedGaussianNorm 2 (Real.exp ((τ' - sbar) / 2) * K₀)
            (ouDriftSemigroup (τ' - sbar) fun z ↦ |q z sbar|)
        ≤ (Real.exp 1 * Real.exp (τ' - sbar)) *
          shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar) := by
          rw [hexp_split]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hexp_Λs sbar ⟨le_rfl, hτ'_sbar⟩)
            (Real.exp_pos _).le) hcon (shiftedGaussianNorm_nonneg (by positivity) _) (by positivity)
      _ = Real.exp 1 *
          (Real.exp (τ' - sbar) * shiftedGaussianNorm 2 K₀ (fun z ↦ q z sbar)) := by
          ring
      _ ≤ Real.exp 1 * (A_init * rhs_lin) :=
          mul_le_mul_of_nonneg_left hinit_rhs (Real.exp_pos _).le
      _ = _ := by ring
  -- Term 3 bound.
  have hT3 : c3 * shiftedGaussianNorm 2 rτ' (fun y : E ↦ ‖y‖ ^ 2) + c4 ≤
      C₁ * Real.exp 1 * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ))) * rhs_lin := by
    have hq2 := (hC_q2 rτ' hrτ'_nn).2
    have hrτ'2 : rτ' ^ 2 + 1 ≤ (K₀ ^ 2 + 1) * Real.exp (τ' - sbar) := by
      have h1 : rτ' ^ 2 = K₀ ^ 2 * Real.exp (τ' - sbar) := by
        dsimp only [rτ']; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have h2 : 1 ≤ Real.exp (τ' - sbar) := Real.one_le_exp (sub_nonneg.2 hτ'_sbar)
      calc rτ' ^ 2 + 1 = K₀ ^ 2 * Real.exp (τ' - sbar) + 1 := by rw [h1]
        _ ≤ K₀ ^ 2 * Real.exp (τ' - sbar) + Real.exp (τ' - sbar) := by linarith
        _ = _ := by ring
    have hΛ1 := hexp_Λs sbar ⟨le_rfl, hτ'_sbar⟩
    have hfrac : Real.exp (τ' - sbar) * (1 + (τ' - sbar)) / sbar ^ 2 ≤ rhs_lin := by
      dsimp only [rhs_lin]
      have h1 : Real.exp (τ' - sbar) * ((1 + (τ' - sbar)) / sbar ^ 2) ≤
          Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) := by gcongr
      rw [← mul_div_assoc] at h1
      have : 0 ≤ Real.exp (τ - sbar) * (S_init + Real.exp (-δ₀ * sbar)) := by positivity
      linarith
    have hq2' : shiftedGaussianNorm 2 rτ' (fun y : E ↦ ‖y‖ ^ 2) ≤
        C_q2 * ((K₀ ^ 2 + 1) * Real.exp (τ' - sbar)) :=
      hq2.trans (mul_le_mul_of_nonneg_left hrτ'2 hC_q2_pos.le)
    calc c3 * shiftedGaussianNorm 2 rτ' (fun y : E ↦ ‖y‖ ^ 2) + c4
        ≤ c3 * (C_q2 * ((K₀ ^ 2 + 1) * Real.exp (τ' - sbar))) + c4 := by gcongr
      _ = (C₁ / sbar ^ 2) * Real.exp (Λ_s * (τ' - sbar)) * Real.exp (τ' - sbar) *
            ((τ' - sbar) * (C_q2 * (K₀ ^ 2 + 1)) + (1 + 2 * (n : ℝ))) := by
          dsimp only [c3, c4]; ring
      _ ≤ (C₁ / sbar ^ 2) * Real.exp 1 * Real.exp (τ' - sbar) *
            ((1 + (τ' - sbar)) * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)))) := by
          have htau_nn : 0 ≤ τ' - sbar := sub_nonneg.2 hτ'_sbar
          have h_alg : (τ' - sbar) * (C_q2 * (K₀ ^ 2 + 1)) + (1 + 2 * (n : ℝ)) ≤
              (1 + (τ' - sbar)) * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ))) := by
            have h1 : 0 ≤ C_q2 * (K₀ ^ 2 + 1) := by positivity
            have h2 : 0 ≤ (τ' - sbar) * (1 + 2 * (n : ℝ)) := by positivity
            linarith
          gcongr
      _ = C₁ * Real.exp 1 * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ))) *
            (Real.exp (τ' - sbar) * (1 + (τ' - sbar)) / sbar ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hGnl_slice : ∀ u ∈ Set.Icc sbar τ',
      shiftedGaussianNorm 2 rτ' (G_nl u) ≤
        Real.exp 1 * Real.exp (τ' - u) *
          (C₁ * shiftedGaussianNorm 2 (K₀ * Real.exp ((u - sbar) / 2))
              (fun z ↦ (q z u) ^ 2) +
            C₁ * C_χ * Real.exp (-δ₀ * s)) := fun u hu ↦ by
    rw [show G_nl u = fun y ↦ Real.exp ((1 + Λ_s) * (τ' - u)) *
      ouDriftSemigroup (τ' - u) (fun z ↦ C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)) y from rfl]
    rw [shiftedGaussianNorm_const_mul two_pos hrτ'_nn (Real.exp_pos _).le]
    set ru := K₀ * Real.exp ((u - sbar) / 2)
    have hru_nn : 0 ≤ ru := by positivity
    have hr_eq : rτ' = Real.exp ((τ' - u) / 2) * ru := by
      dsimp only [rτ', ru]; rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hru_le : ru ≤ K₀ * Real.sqrt s := by
      dsimp only [ru]; rw [← hsqrt_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hu.2, hτ'_le_s])) hK₀.le
    rw [hr_eq]
    have hqu_c : Continuous (fun z : E ↦ q z u) :=
      hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, by change s₀ ≤ u; linarith [hu.1]⟩
    have hFu_c : Continuous (fun z : E ↦ C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)) :=
      continuous_const.mul ((hqu_c.pow 2).add (outerCutoff_continuous K₀ s))
    have hFu_b : ∀ z, |C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)| ≤ C₁ * (M₀ ^ 2 + 2) := fun z ↦ by
      rw [abs_of_nonneg (mul_nonneg hC₁.le (add_nonneg (sq_nonneg _) (outerCutoff_nonneg K₀ s z)))]
      have hq2 : (q z u) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq_bdd u (by linarith [hu.1]) z) 2
      exact mul_le_mul_of_nonneg_left (add_le_add hq2 (outerCutoff_le_two K₀ s z)) hC₁.le
    have hcon := ouDriftSemigroup_shiftedGaussianNorm_two_le (sub_nonneg.2 hu.2) hru_nn
      (by positivity : 0 ≤ C₁ * (M₀ ^ 2 + 2)) hFu_c.aestronglyMeasurable hFu_b
    have hadd : shiftedGaussianNorm 2 ru (fun z ↦ C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)) ≤
        C₁ * shiftedGaussianNorm 2 ru (fun z ↦ (q z u) ^ 2) +
          C₁ * C_χ * Real.exp (-δ₀ * s) := by
      have hrew : (fun z : E ↦ C₁ * ((q z u) ^ 2 + outerCutoff K₀ s z)) =
          fun z : E ↦ C₁ * (q z u) ^ 2 + C₁ * outerCutoff K₀ s z := by
        funext z; ring
      rw [hrew]
      have hcq2 : Continuous (fun z : E ↦ C₁ * (q z u) ^ 2) :=
        continuous_const.mul (hqu_c.pow 2)
      have hq2_b : ∀ z, |C₁ * (q z u) ^ 2| ≤ C₁ * M₀ ^ 2 := fun z ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            (hq_bdd u (by linarith [hu.1]) z) 2) hC₁.le
      have h1 := shiftedGaussianNorm_two_add_le hru_nn
        hcq2.aestronglyMeasurable
        (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
        (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num)
          hcq2.aestronglyMeasurable hq2_b ξ)
        (fun ξ ↦ integrable_rpow_heatKernel_of_bdd (by norm_num)
          (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
          (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s) ξ)
        (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity)
          hcq2.aestronglyMeasurable hq2_b)
        (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity)
          (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
          (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s))
      rw [shiftedGaussianNorm_const_mul two_pos hru_nn hC₁.le,
        shiftedGaussianNorm_const_mul two_pos hru_nn hC₁.le] at h1
      have hrad := shiftedGaussianNorm_mono_radius (q := 2) (f := outerCutoff (n := n) K₀ s) hru_nn
        hru_le (bddAbove_shiftedGaussianNorm_of_bdd two_pos two_pos.le
          (outerCutoff_continuous (n := n) K₀ s).aestronglyMeasurable
          (fun z ↦ by
            rw [abs_of_nonneg (outerCutoff_nonneg K₀ s z)]; exact outerCutoff_le_two K₀ s z))
      have hcut := outerCutoff_shiftedGaussianNorm_le (n := n) hK₀ hs_pos hlarge
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
      have : C₁ * shiftedGaussianNorm 2 ru (outerCutoff (n := n) K₀ s) ≤
          C₁ * C_χ * Real.exp (-δ₀ * s) := by
        calc C₁ * shiftedGaussianNorm 2 ru (outerCutoff (n := n) K₀ s)
            ≤ C₁ * (C_χ * Real.exp (-δ₀ * s)) :=
              mul_le_mul_of_nonneg_left (hrad.trans hcut) hC₁.le
          _ = _ := by ring
      linarith
    have hexp_split : Real.exp ((1 + Λ_s) * (τ' - u)) =
        Real.exp (Λ_s * (τ' - u)) * Real.exp (τ' - u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (hexp_Λs u hu) (Real.exp_pos _).le)
      (hcon.trans hadd) (shiftedGaussianNorm_nonneg (by positivity) _) (by positivity)
  have hT2a : shiftedGaussianNorm 2 rτ' a2_1 ≤
      Real.exp 1 * Real.log 4 * (C₁ * M₀ * B_early_c + C₁ * C_χ) * rhs_lin :=
    velazquez_part1_caseB_piece2a hK₀ hM₀ hC₁ hs₀ hAinit_pos hClin_pos hS_nn (by positivity)
      hq_cont hq_bdd hs_ge hsbar_ge hτ hcase hGnl_cont hGnl_nn hGnl_bdd hGnl_slice hlin_prop hinit_s
  have hT2b : shiftedGaussianNorm 2 rτ' a2_2 ≤
      C_b_volt * volt + Real.exp 1 * (C₁ * (3 * C_l4 ^ 2 * (2 + 1)) + C₁ * C_χ) * rhs_lin :=
    velazquez_part1_caseB_piece2b hK₀ hM₀ hC₁ hs₀ hS_nn (by positivity) hq_cont hq_bdd
      hs_ge hsbar_ge hsbar_half hτ hcase hGnl_cont hGnl_nn hGnl_bdd hGnl_slice hl4_step
  have hτ'_bd : shiftedGaussianNorm 2 rτ' (fun y ↦ q y τ') ≤
      C_b_lin * rhs_lin + C_b_volt * volt := by
    dsimp only [C_b_lin]; linarith
  have hrem : Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s) ≤ rhs_lin := by
    dsimp only [rhs_lin]
    have h1 : Real.exp (τ - sbar) / sbar ^ 2 ≤
        Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h1_le_tau (Real.exp_pos _).le
    have h2 : Real.exp (-δ₀ * s) ≤ Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) :=
      hexp_s_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1_le_exp)
    have h0 : 0 ≤ Real.exp (τ - sbar) * S_init := mul_nonneg (Real.exp_pos _).le hS_nn
    calc Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s)
        ≤ Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) +
            Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) := add_le_add h1 h2
      _ ≤ Real.exp (τ - sbar) * S_init +
            (Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) +
              Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar)) := le_add_of_nonneg_left h0
      _ = _ := by ring
  have hClin_log4 : 0 ≤ C_lin (Real.log 4) := (hClin_pos _ hlog4_pos.le).le
  have hCb_lin_nn : 0 ≤ C_b_lin := by dsimp only [C_b_lin, B_early_c]; positivity
  have hCb_volt_nn : 0 ≤ C_b_volt := by dsimp only [C_b_volt]; positivity
  have hinner_fin : shiftedGaussianNorm 2 rτ' (fun y ↦ q y τ') +
      Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s) ≤
      (C_b_lin + C_b_volt + 1) * (rhs_lin + volt) := by
    have hx1 : 0 ≤ C_b_lin * volt := mul_nonneg hCb_lin_nn hvolt_nn
    have hx2 : 0 ≤ C_b_volt * rhs_lin := mul_nonneg hCb_volt_nn hrhs_lin_nn
    linarith
  refine hstepB1.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hinner_fin (hClin_pos (2 * K₀) (by positivity)).le
  exact hmul.trans_eq (mul_assoc _ _ _).symm

/-- Pointwise $L^\infty \leftarrow L^{2, r}_\rho$ parabolic smoothing estimate on
$\|y\| \le \frac{1}{2} K_0 \sqrt{s}$. -/
private theorem velazquez_part2_smoothing
    {n : ℕ} {K₀ M₀ C₁ s₀ : ℝ} (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hs₀ : 1 ≤ s₀)
    {q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    {s : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ K₀ * Real.sqrt s / 2)
    (hcmp : |q y s| ≤
      Real.exp ((1 + (C₁ + C₁ * M₀)) * (s - (s - 1))) *
        ouDriftSemigroup (s - (s - 1)) (fun z ↦ |q z (s - 1)|) y +
      (∫ u in (s - 1)..s, Real.exp ((1 + (C₁ + C₁ * M₀)) * (s - u)) *
        ouDriftSemigroup (s - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y) +
      (C₁ / (s - 1) ^ 2) * Real.exp ((C₁ + C₁ * M₀) * (s - (s - 1))) *
        ((s - (s - 1)) * ‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (s - (s - 1)))) :
    |q y s| ≤
      (max (Real.exp (1 + (C₁ + C₁ * M₀)) * (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2))
        (max (Real.exp (1 + (C₁ + C₁ * M₀)) * C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))))
          (C₁ * Real.exp (C₁ + C₁ * M₀) * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1)))) *
      (sSup ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - (s - Real.log s)) / 2))
        (fun z ↦ q z t)) '' Set.Icc (s - 1) s) + 1 / s + Real.exp (-(K₀ ^ 2 / 128) * s)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  set sbar := s - Real.log s
  have hs_pos : 0 < s := by linarith
  have hsbar_le_s : sbar ≤ s := by dsimp only [sbar]; linarith [Real.log_nonneg hs_ge]
  have hsqrt_eq : Real.exp ((s - sbar) / 2) = Real.sqrt s := by
    rw [show s - sbar = Real.log s by dsimp only [sbar]; ring, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hs_pos]; congr 1; ring
  have hs1_ge : s₀ ≤ s - 1 := by linarith
  rw [show s - (s - 1) = 1 by ring] at hcmp
  simp only [mul_one, one_mul] at hcmp
  set S_p2 := sSup ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - sbar) / 2))
    (fun z ↦ q z t)) '' Set.Icc (s - 1) s)
  have hS_bdd : BddAbove ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - sbar) / 2))
      (fun z ↦ q z t)) '' Set.Icc (s - 1) s) := by
    refine ⟨M₀, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    have ht_c : Continuous (fun z : E ↦ q z t) :=
      hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, by change s₀ ≤ t; linarith [ht.1]⟩
    exact shiftedGaussianNorm_le_of_bdd two_pos (by positivity) hM₀.le ht_c.aestronglyMeasurable
      (hq_bdd t (by linarith [ht.1]))
  have hS_nn : 0 ≤ S_p2 :=
    (shiftedGaussianNorm_nonneg (by positivity) (fun z ↦ q z (s - 1))).trans
      (le_csSup hS_bdd ⟨s - 1, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hqs1_c : Continuous (fun z : E ↦ q z (s - 1)) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hs1_ge⟩
  have hT1 : Real.exp (1 + Λ_lin) * ouDriftSemigroup 1 (fun z ↦ |q z (s - 1)|) y ≤
      Real.exp (1 + Λ_lin) * (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2) * S_p2 := by
    have h1 := (le_abs_self _).trans (ouDriftSemigroup_one_pointwise_le hM₀.le
      hqs1_c.abs.aestronglyMeasurable (fun z ↦ by rw [abs_abs]; exact hq_bdd (s - 1) hs1_ge z) y)
    have hrad_le : Real.exp (-(1 : ℝ) / 2) * ‖y‖ ≤ K₀ * Real.exp ((s - 1 - sbar) / 2) := by
      have h2 : K₀ * Real.exp ((s - 1 - sbar) / 2) =
          Real.exp (-(1 : ℝ) / 2) * (K₀ * Real.sqrt s) := by
        rw [← hsqrt_eq, mul_left_comm, ← Real.exp_add]; congr 2; ring
      have h3 : ‖y‖ ≤ K₀ * Real.sqrt s := by
        have : 0 ≤ K₀ * Real.sqrt s := by positivity
        linarith
      rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have h2 := shiftedGaussianNorm_mono_radius (q := 2) (f := fun z ↦ |q z (s - 1)|)
      (by positivity) hrad_le (bddAbove_shiftedGaussianNorm_of_bdd two_pos hM₀.le
        hqs1_c.abs.aestronglyMeasurable (fun z ↦ by rw [abs_abs]; exact hq_bdd (s - 1) hs1_ge z))
    have habs_eq : shiftedGaussianNorm 2 (K₀ * Real.exp ((s - 1 - sbar) / 2))
        (fun z ↦ |q z (s - 1)|) =
        shiftedGaussianNorm 2 (K₀ * Real.exp ((s - 1 - sbar) / 2)) (fun z ↦ q z (s - 1)) := by
      exact shiftedGaussianNorm_abs _ _ _
    rw [habs_eq] at h2
    have h3 := le_csSup hS_bdd ⟨s - 1, ⟨le_rfl, by linarith⟩, rfl⟩
    calc Real.exp (1 + Λ_lin) * ouDriftSemigroup 1 (fun z ↦ |q z (s - 1)|) y
        ≤ Real.exp (1 + Λ_lin) * ((1 - Real.exp (-1)) ^ (-(n : ℝ) / 2) * S_p2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3)
            (Real.rpow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))) _)))
            (Real.exp_pos _).le
      _ = _ := by ring
  have hT2 : (∫ u in (s - 1)..s, Real.exp ((1 + Λ_lin) * (s - u)) *
        ouDriftSemigroup (s - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y) ≤
      Real.exp (1 + Λ_lin) * C₁ * C_χ * Real.exp (-δ₀ * s) := by
    have hcont_int : ContinuousOn (fun u ↦ Real.exp ((1 + Λ_lin) * (s - u)) *
        ouDriftSemigroup (s - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y) (Set.Icc (s - 1) s) :=
      (continuousOn_ouDriftSemigroup_family (F := fun z _ ↦ C₁ * outerCutoff K₀ s z) le_rfl
        (M := 2 * C₁)
        ((continuous_const_mul_outerCutoff C₁ K₀ s).comp continuous_fst).continuousOn
        (fun _ _ z ↦ abs_const_mul_outerCutoff_le hC₁.le K₀ s z)).comp
        (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
    calc ∫ u in (s - 1)..s, Real.exp ((1 + Λ_lin) * (s - u)) *
            ouDriftSemigroup (s - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y
        ≤ ∫ _ in (s - 1)..s, Real.exp (1 + Λ_lin) * C₁ * C_χ * Real.exp (-δ₀ * s) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hcont_int.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
            fun u hu ↦ by
              rw [ouDriftSemigroup_const_mul]
              have hcut := ouDriftSemigroup_outerCutoff_pointwise_le hK₀ hs_pos hlarge
                (sub_nonneg.2 hu.2) hy
              calc Real.exp ((1 + Λ_lin) * (s - u)) *
                    (C₁ * ouDriftSemigroup (s - u) (outerCutoff K₀ s) y)
                  ≤ Real.exp (1 + Λ_lin) * (C₁ * (C_χ * Real.exp (-δ₀ * s))) :=
                    mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hu.1]))
                      (mul_le_mul_of_nonneg_left hcut hC₁.le)
                      (mul_nonneg hC₁.le
                        (ouDriftSemigroup_nonneg (s - u) (outerCutoff_nonneg K₀ s) y))
                      (Real.exp_pos _).le
                _ = _ := by ring
      _ = Real.exp (1 + Λ_lin) * C₁ * C_χ * Real.exp (-δ₀ * s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hT3 : (C₁ / (s - 1) ^ 2) * Real.exp Λ_lin *
      (‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp 1) ≤
      C₁ * Real.exp Λ_lin * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1) * (1 / s) := by
    have hinv : C₁ / (s - 1) ^ 2 ≤ 4 * C₁ / s ^ 2 := by
      have hhalf : s / 2 ≤ s - 1 := by linarith
      have hsq : s ^ 2 / 4 ≤ (s - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hhalf 2; linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hs_pos)]
      nlinarith
    have hy2 : ‖y‖ ^ 2 ≤ K₀ ^ 2 * s / 4 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le] at h1; linarith
    calc (C₁ / (s - 1) ^ 2) * Real.exp Λ_lin * (‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp 1)
        ≤ (4 * C₁ / s ^ 2) * Real.exp Λ_lin *
            (K₀ ^ 2 * s / 4 + (1 + 2 * (n : ℝ)) * Real.exp 1 * s) := by
          have h1 : (1 + 2 * (n : ℝ)) * Real.exp 1 ≤ (1 + 2 * (n : ℝ)) * Real.exp 1 * s :=
            le_mul_of_one_le_right (by positivity) hs_ge
          gcongr
      _ = C₁ * Real.exp Λ_lin * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1) * (1 / s) := by
          field_simp
  set C_p2 : ℝ := max (Real.exp (1 + Λ_lin) * (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2))
    (max (Real.exp (1 + Λ_lin) * C₁ * C_χ)
      (C₁ * Real.exp Λ_lin * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1)))
  have h1 : Real.exp (1 + Λ_lin) * (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2) ≤ C_p2 := le_max_left _ _
  have h2 : Real.exp (1 + Λ_lin) * C₁ * C_χ ≤ C_p2 :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C₁ * Real.exp Λ_lin * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1) ≤ C_p2 :=
    (le_max_right _ _).trans (le_max_right _ _)
  have : 0 ≤ 1 / s := by positivity
  have : 0 ≤ Real.exp (-δ₀ * s) := (Real.exp_pos _).le
  nlinarith

/-- **Velázquez–Nguyen Shifted-Gaussian Parabolic Delayed Integral and Smoothing Estimates
(`1992 / 2015`).**
Let $q \colon \mathbb{R}^n \times [s_0, \infty) \to \mathbb{R}$ ($n \ge 1$, $s_0 \ge 1$) be a
uniformly bounded classical solution of $\partial_s q = \mathcal{L} q + \alpha(y, s) q +
N_{\mathrm{rem}}(y, s)$ with $\alpha(y, s) \le C_1 / s^{a'}$ and
$|N_{\mathrm{rem}}(y, s)| \le C_1 \bigl(q^2 + (|y|^2 + 1) / s^2 + \mathbf{1}_{|y| \ge 2 K_0
\sqrt{s}}\bigr)$. Setting $\bar{s} = s - \log s$ and $r_s(\tau) = K_0 e^{(\tau - \bar{s}) / 2}$,
for $s$ sufficiently large the shifted Gaussian norm
$g(\tau) = \|q(\cdot, \tau)\|_{L^{2, r_s(\tau)}_\rho}$ satisfies Velázquez's delayed quadratic
Volterra inequality on $[\bar{s}, s]$ together with the parabolic
$L^\infty \leftarrow L^{2, r}_\rho$ smoothing bound on $|y| \le \frac{1}{2} K_0 \sqrt{s}$. -/
theorem velazquez_shiftedGaussian_parabolic_estimates_proved
    {n : ℕ} (_hn : 1 ≤ n) {K₀ M₀ C₁ a' s₀ : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0))) :
    ∃ C₀ > 0, ∃ δ₀ > 0, ∃ s₁ ≥ s₀ + 2, ∀ s ≥ s₁,
      (∀ τ ∈ Set.Icc (s - Real.log s) s,
        shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - (s - Real.log s)) / 2)) (fun y ↦ q y τ) ≤
          C₀ * (Real.exp (τ - (s - Real.log s)) *
              (sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
                  Set.Icc (s - Real.log s - 1) (s - Real.log s)) +
                (1 + (τ - (s - Real.log s))) / (s - Real.log s) ^ 2 +
                Real.exp (-δ₀ * (s - Real.log s))) +
            ∫ t in (s - Real.log s)..max (s - Real.log s) (τ - 2 * K₀),
              Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
                (K₀ * Real.exp ((t - (s - Real.log s)) / 2)) (fun y ↦ q y t)) ^ 2 /
                (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20))) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ K₀ * Real.sqrt s / 2 → |q y s| ≤ C₀ *
        (sSup ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - (s - Real.log s)) / 2))
          (fun z ↦ q z t)) '' Set.Icc (s - 1) s) + 1 / s + Real.exp (-δ₀ * s))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C_one, hC_one_pos, hC_one⟩ := ouDriftSemigroup_one_shiftedGaussianNorm_le (n := n) hK₀
  obtain ⟨C_hyp, hC_hyp_pos, hC_hyp⟩ := ouDriftSemigroup_log4_shiftedGaussianNorm_four_le (n := n)
  obtain ⟨C_q2, hC_q2_pos, hC_q2⟩ := shiftedGaussianNorm_two_norm_sq_le (n := n)
  obtain ⟨C_q4, hC_q4_pos, hC_q4⟩ := shiftedGaussianNorm_four_norm_sq_le (n := n)
  obtain ⟨s₁, hs₁_ge, hs₁⟩ := exists_large_s1 hK₀ hC₁ ha' hs₀
  set δ₀ : ℝ := K₀ ^ 2 / 128
  have hδ₀_pos : 0 < δ₀ := by positivity
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  have hCχ_pos : 0 < C_χ := by positivity
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C_lin : ℝ → ℝ := fun D ↦
    Real.exp ((1 + Λ_lin) * D) + D * Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ +
      C₁ * Real.exp (Λ_lin * D) * (D * C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp D)
  have hClin_pos : ∀ D ≥ 0, 0 < C_lin D := fun D hD ↦ by dsimp only [C_lin]; positivity
  set A_init : ℝ := Real.exp (1 + Λ_lin) * C_one + Real.exp (1 + Λ_lin) * C₁ * C_χ +
    4 * C₁ * Real.exp Λ_lin * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1)
  have hAinit_pos : 0 < A_init := by dsimp only [A_init]; positivity
  set C_l4 : ℝ := 4 * (Real.exp ((1 + Λ_lin) * Real.log 4) * C_hyp +
    Real.log 4 * Real.exp ((1 + Λ_lin) * Real.log 4) * C₁ * C_χ +
    C₁ * Real.exp (Λ_lin * Real.log 4) *
      (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4))
  have hCl4_pos : 0 < C_l4 := by dsimp only [C_l4]; positivity
  set C_p2 : ℝ := max (Real.exp (1 + Λ_lin) * (1 - Real.exp (-1)) ^ (-(n : ℝ) / 2))
    (max (Real.exp (1 + Λ_lin) * C₁ * C_χ)
      (C₁ * Real.exp Λ_lin * (K₀ ^ 2 + 4 * (1 + 2 * (n : ℝ)) * Real.exp 1)))
  set C_caseA : ℝ := C_lin (2 * K₀ + Real.log 4) * (A_init + 1)
  set C_caseB : ℝ := C_lin (2 * K₀) * (Real.exp 1 * A_init +
    Real.exp 1 * Real.log 4 * (C₁ * M₀ * (C_lin (Real.log 4) * (A_init + 4)) + C₁ * C_χ) +
    Real.exp 1 * (C₁ * (3 * C_l4 ^ 2 * (2 + 1)) + C₁ * C_χ) +
    C₁ * Real.exp 1 * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ))) +
    3 * Real.exp 1 * C₁ * C_l4 ^ 2 + 1)
  set C₀ : ℝ := max C_p2 (max C_caseA C_caseB)
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 < C_caseA := mul_pos (hClin_pos _ (by positivity)) (by positivity)
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨C₀, hC₀_pos, δ₀, hδ₀_pos, s₁, hs₁_ge, fun s hs ↦ ?_⟩
  rcases hs₁ s hs with ⟨hsbar_ge, hsbar_half, hsbar_ratio, hlarge, hlog_bound⟩
  have hs_ge : 1 ≤ s := by linarith
  set sbar := s - Real.log s
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have hsbar_le_s : sbar ≤ s := by dsimp only [sbar]; linarith [Real.log_nonneg hs_ge]
  have hexp_s_le : Real.exp (-δ₀ * s) ≤ Real.exp (-δ₀ * sbar) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hinit_s := velazquez_initial_bound hK₀ hM₀ hC₁ ha' hs₀ hC_one_pos hC_one hC_q2_pos hC_q2
    hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN hs_ge hsbar_ge hsbar_half hsbar_ratio hlarge
  constructor
  · intro τ hτ
    set S_init := sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
      Set.Icc (sbar - 1) sbar)
    have hS_bdd : BddAbove ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
        Set.Icc (sbar - 1) sbar) := by
      refine ⟨M₀, ?_⟩; rintro _ ⟨σ, hσ, rfl⟩
      have hσ_c : Continuous (fun y : E ↦ q y σ) :=
        hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, by change s₀ ≤ σ; linarith [hσ.1]⟩
      exact shiftedGaussianNorm_le_of_bdd two_pos le_rfl hM₀.le hσ_c.aestronglyMeasurable
        (hq_bdd σ (by linarith [hσ.1]))
    have hS_nn : 0 ≤ S_init :=
      (shiftedGaussianNorm_nonneg le_rfl (fun y ↦ q y (sbar - 1))).trans
        (le_csSup hS_bdd ⟨sbar - 1, ⟨le_rfl, by linarith⟩, rfl⟩)
    set rhs_lin : ℝ := Real.exp (τ - sbar) *
      (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar))
    have hrhs_lin_nn : 0 ≤ rhs_lin := by
      dsimp only [rhs_lin]; have := (Real.exp_pos (-δ₀ * sbar)).le; have : 0 ≤ τ - sbar :=
        sub_nonneg.2 hτ.1; positivity
    set volt : ℝ := ∫ t in sbar..max sbar (τ - 2 * K₀),
      Real.exp (τ - t - 2 * K₀) * (shiftedGaussianNorm 2
        (K₀ * Real.exp ((t - sbar) / 2)) (fun y ↦ q y t)) ^ 2 /
        (1 - Real.exp (-(τ - t - 2 * K₀))) ^ ((1 : ℝ) / 20)
    have hvolt_nn : 0 ≤ volt := by
      rcases le_or_gt (τ - 2 * K₀) sbar with hle | hgt
      · dsimp only [volt]; rw [max_eq_left hle, intervalIntegral.integral_same]
      · dsimp only [volt]; rw [max_eq_right hgt.le]
        exact intervalIntegral.integral_nonneg hgt.le fun t ht ↦
          div_nonneg (by positivity)
            (Real.rpow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [ht.2]))) _)
    have h1_le_exp : 1 ≤ Real.exp (τ - sbar) := Real.one_le_exp (sub_nonneg.2 hτ.1)
    have h1_le_tau : 1 / sbar ^ 2 ≤ (1 + (τ - sbar)) / sbar ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hτ.1]) (sq_nonneg _)
    by_cases hcase : τ ≤ sbar + 2 * K₀ + Real.log 4
    · -- Case A: short time horizon `τ - s̄ ≤ 2 K₀ + log 4`.
      have hprop := velazquez_linear_prop hK₀ hM₀ hC₁ ha' hs₀ hC_q2_pos hC_q2
        hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN (by positivity : 0 ≤ 2 * K₀ + Real.log 4)
        hs_ge hsbar_ge hsbar_half hsbar_ratio hlarge le_rfl hτ.1 hτ.2 (by linarith)
      rw [sub_self, zero_div, Real.exp_zero, mul_one] at hprop
      have hinner : shiftedGaussianNorm 2 K₀ (fun y ↦ q y sbar) +
          Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s) ≤ (A_init + 1) * rhs_lin := by
        have h_init_le : shiftedGaussianNorm 2 K₀ (fun y ↦ q y sbar) ≤ A_init * rhs_lin := by
          have : S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar) ≤ rhs_lin := by
            dsimp only [rhs_lin]
            have htau_nn : 0 ≤ τ - sbar := sub_nonneg.2 hτ.1
            calc S_init + 1 / sbar ^ 2 + Real.exp (-δ₀ * sbar)
                ≤ S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar) := by linarith
              _ = 1 * (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar)) := by ring
              _ ≤ Real.exp (τ - sbar) *
                    (S_init + (1 + (τ - sbar)) / sbar ^ 2 + Real.exp (-δ₀ * sbar)) :=
                  mul_le_mul_of_nonneg_right h1_le_exp (by positivity)
          exact hinit_s.trans (mul_le_mul_of_nonneg_left this hAinit_pos.le)
        have h_rem_le : Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s) ≤ rhs_lin := by
          dsimp only [rhs_lin]
          have h1 : Real.exp (τ - sbar) / sbar ^ 2 ≤
              Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) := by
            rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h1_le_tau (Real.exp_pos _).le
          have h2 : Real.exp (-δ₀ * s) ≤ Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) :=
            hexp_s_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1_le_exp)
          have h0 : 0 ≤ Real.exp (τ - sbar) * S_init := mul_nonneg (Real.exp_pos _).le hS_nn
          calc Real.exp (τ - sbar) / sbar ^ 2 + Real.exp (-δ₀ * s)
              ≤ Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) +
                  Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar) := add_le_add h1 h2
            _ ≤ Real.exp (τ - sbar) * S_init +
                  (Real.exp (τ - sbar) * ((1 + (τ - sbar)) / sbar ^ 2) +
                    Real.exp (τ - sbar) * Real.exp (-δ₀ * sbar)) := le_add_of_nonneg_left h0
            _ = _ := by ring
        linarith
      have hC_ge : C_caseA ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      calc shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - sbar) / 2)) (fun y ↦ q y τ)
          ≤ C_caseA * rhs_lin := by
            dsimp only [C_caseA]
            exact hprop.trans ((mul_le_mul_of_nonneg_left hinner
              (hClin_pos _ (by positivity)).le).trans_eq (by ring))
        _ ≤ C₀ * (rhs_lin + volt) :=
            mul_le_mul hC_ge (le_add_of_nonneg_right hvolt_nn) hrhs_lin_nn hC₀_pos.le
    · -- Case B: `τ > s̄ + 2 K₀ + log 4`.
      push Not at hcase
      have hB := velazquez_part1_caseB hK₀ hM₀ hC₁ ha' hs₀ hC_q2_pos hAinit_pos hCl4_pos hClin_pos
        hC_q2 hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN hs_ge hsbar_ge hsbar_half hsbar_ratio
        hlarge hlog_bound hτ hcase
        (fun hD ht₀ ht hts hdur ↦ velazquez_linear_prop hK₀ hM₀ hC₁ ha' hs₀ hC_q2_pos hC_q2
          hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN hD hs_ge hsbar_ge hsbar_half hsbar_ratio
          hlarge ht₀ ht hts hdur)
        hinit_s
        (fun hu1 hu2 ↦ velazquez_l4_step hK₀ hM₀ hC₁ ha' hs₀ hC_hyp_pos hC_hyp hC_q4_pos hC_q4
          hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN hs_ge hsbar_ge hsbar_ratio hlarge hu1 hu2)
      have hC_ge : C_caseB ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      exact hB.trans (mul_le_mul_of_nonneg_right hC_ge (add_nonneg hrhs_lin_nn hvolt_nn))
  · intro y hy
    have hcmp := velazquez_linear_comparison hK₀ hM₀ hC₁ ha' hs₀
      hq_cont hq_c2 hq_diff hq_bdd hq_pde hα hN hs_ge hsbar_ge hsbar_ratio
      (by linarith : s - Real.log s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s) y
    have hP2 := velazquez_part2_smoothing hK₀ hM₀ hC₁ hs₀ hq_cont hq_bdd hs_ge hsbar_ge
      hlarge y hy hcmp
    have hS_bdd : BddAbove ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - sbar) / 2))
        (fun z ↦ q z t)) '' Set.Icc (s - 1) s) := by
      refine ⟨M₀, ?_⟩; rintro _ ⟨t, ht, rfl⟩
      have ht_c : Continuous (fun z : E ↦ q z t) :=
        hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, by change s₀ ≤ t; linarith [ht.1]⟩
      exact shiftedGaussianNorm_le_of_bdd two_pos (by positivity) hM₀.le ht_c.aestronglyMeasurable
        (hq_bdd t (by linarith [ht.1]))
    have hS_nn : 0 ≤ sSup ((fun t ↦ shiftedGaussianNorm 2 (K₀ * Real.exp ((t - sbar) / 2))
        (fun z ↦ q z t)) '' Set.Icc (s - 1) s) :=
      (shiftedGaussianNorm_nonneg (by positivity) (fun z ↦ q z (s - 1))).trans
        (le_csSup hS_bdd ⟨s - 1, ⟨le_rfl, by linarith⟩, rfl⟩)
    exact hP2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end PaperLib.SemilinearHeat
