/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.GrandMaximalOp
public import PaperLib.Analysis.SemigroupMultiplier.TangentialMaximal

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uchiyama Grand Maximal Domination on Markov Heat Semigroups

This module proves Uchiyama's pointwise domination of the $\alpha$-Hölder grand maximal function
by the Hardy–Littlewood maximal function of $(\mathcal{N}_0 g)^\theta$ for a Markov heat semigroup
satisfying polynomial doubling `(D)` and two-sided Gaussian bounds `(UG)+(LG)`, and deduces the
corresponding $L^1$ and $L^2$ bounds by the radial heat maximal function.

## Main declarations

- `grandMaximalOp_le_maximalFunction_of_markov`: Uchiyama's pointwise bound
  $\mathcal{M}_\alpha g(x) \le C\,(M_{\mathrm{HL}}((\mathcal{N}_0 g)^\theta)(x))^{1/\theta}$.
- `lintegral_grandMaximalOp_le_of_markov`: uniform $L^1$ and $L^2$ control of
  `grandMaximalOp μ α g` by `heatMaximalOp μ P g`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Metric Set Filter Topology TopologicalSpace PaperLib.MeasureTheory

namespace MeasureTheory

section Uchiyama

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Joint measurability of `(x, y) ↦ regKernel μ P t x y` on `Y × Y` under polynomial doubling
and two-sided assumptions. -/
private lemma measurable_regKernel_prod {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun p : Y × Y ↦ regKernel μ P t p.1 p.2) := by
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  have hD_mm := isDoublingMetricMeasure_of_isPolyDoubling hD hBall
  have : SecondCountableTopology Y := hD_mm.toSecondCountableTopology
  have ht2 : 0 < t / 2 := half_pos ht
  have heq : (fun p : Y × Y ↦ regKernel μ P t p.1 p.2) =
      fun p ↦ ∫ w, P (t / 2) p.1 w * P (t / 2) w p.2 ∂μ := by
    ext ⟨x, y⟩
    have h := regKernel_eq_integral_split hD hUG hSymm hMeas hCK hBall ht2 ht2 x y
    rwa [add_halves] at h
  rw [heq]
  have hprod : StronglyMeasurable (fun q : (Y × Y) × Y ↦
      P (t / 2) q.1.1 q.2 * P (t / 2) q.2 q.1.2) :=
    (((hMeas (t / 2) ht2).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hMeas (t / 2) ht2).comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right hprod).measurable

/-- One step of the Uchiyama recursion: for `ψ` satisfying weighted amplitude and `α`-Hölder bounds
at scale `r_m ≤ r`, the residual `ψ'(x) = ψ(x) - ∫ K_t(x, y) ψ(y) dμ(y)` at scale `√t = δ r_m`
gains a factor `C_step * δ ^ α` in both bounds. -/
private lemma uchiyama_step {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ γ c_h C_h α M C_m1 C_th : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    (hα_pos : 0 < α) (hα_le_γ : α ≤ γ) (hM_pos : 0 < M)
    (hC_h : 0 < C_h) (hC_m1 : 0 < C_m1) (hC_th : 0 < C_th)
    (hhold : ∀ t : ℝ, 0 < t → ∀ y z w : Y, dist y z ≤ Real.sqrt t →
      |regKernel μ P t y w - regKernel μ P t z w| ≤
        C_h * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
          (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist y w) ^ 2 / (c_h * t)))
    (hmom : ∀ t : ℝ, 0 < t → ∀ x : Y,
      ∫⁻ w, ENNReal.ofReal (|regKernel μ P t x w| * (1 + dist x w / Real.sqrt t) ^ (M + α)) ∂μ ≤
        ENNReal.ofReal C_m1)
    (htail : ∀ (u : Y) {s : ℝ}, 0 < s →
      ∫⁻ w, ENNReal.ofReal ((1 + dist u w / s) ^ (M + α) *
        Real.exp (-(dist u w) ^ 2 / (c_h * s ^ 2))) ∂μ ≤ ENNReal.ofReal C_th * μ (ball u s))
    {x₀ : Y} {r r_m δ A : ℝ} (hr : 0 < r) (hr_m : 0 < r_m) (hrm_le : r_m ≤ r)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) (hA : 0 ≤ A)
    {ψ : Y → ℝ} (hψ_meas : Measurable ψ)
    (hψ1 : ∀ z, |ψ z| ≤ A * (1 + dist x₀ z / r) ^ (-M))
    (hψ2 : ∀ u v, |ψ u - ψ v| ≤ A * (dist u v / r_m) ^ α *
      max ((1 + dist x₀ u / r) ^ (-M)) ((1 + dist x₀ v / r) ^ (-M))) :
    let t := (δ * r_m) ^ 2
    let ψ' := fun x ↦ ψ x - ∫ y, regKernel μ P t x y * ψ y ∂μ
    let C_step := max (2 * C_m1) (1 + C_h * C_th)
    Measurable ψ' ∧
    (∀ z, |ψ' z| ≤ C_step * δ ^ α * A * (1 + dist x₀ z / r) ^ (-M)) ∧
    (∀ u v, |ψ' u - ψ' v| ≤ C_step * δ ^ α * A * (dist u v / (δ * r_m)) ^ α *
      max ((1 + dist x₀ u / r) ^ (-M)) ((1 + dist x₀ v / r) ^ (-M))) := by
  intro t ψ' C_step
  set s : ℝ := δ * r_m
  have hs_pos : 0 < s := mul_pos hδ_pos hr_m
  have ht_pos : 0 < t := sq_pos_of_pos hs_pos
  have hrt : Real.sqrt t = s := Real.sqrt_sq hs_pos.le
  have hs_le_r : s ≤ r := by nlinarith
  set w : Y → ℝ := fun z ↦ (1 + dist x₀ z / r) ^ (-M)
  have hw_pos : ∀ z, 0 < w z := fun z ↦ Real.rpow_pos_of_pos (by positivity) _
  have hw_le_one : ∀ z, w z ≤ 1 := fun z ↦
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [div_nonneg (dist_nonneg (x := x₀) (y := z)) hr.le])
      (neg_nonpos.mpr hM_pos.le)
  have hw_peetre : ∀ u v : Y, w v ≤ (1 + dist u v / s) ^ M * w u := fun u v ↦ by
    have htri : 1 + dist x₀ u / r ≤ (1 + dist x₀ v / r) * (1 + dist u v / s) := by
      have hd1 : dist x₀ u ≤ dist x₀ v + dist v u := dist_triangle _ _ _
      rw [dist_comm v u] at hd1
      have hdiv : dist u v / r ≤ dist u v / s :=
        div_le_div_of_nonneg_left dist_nonneg hs_pos hs_le_r
      have h1 : 1 + dist x₀ u / r ≤ 1 + dist x₀ v / r + dist u v / s := by
        have := div_le_div_of_nonneg_right hd1 hr.le; rw [add_div] at this; linarith
      nlinarith [div_nonneg (dist_nonneg (x := x₀) (y := v)) hr.le,
        div_nonneg (dist_nonneg (x := u) (y := v)) hs_pos.le]
    have hp := Real.rpow_le_rpow (by positivity) htri hM_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at hp
    have hu_pos : 0 < (1 + dist x₀ u / r) ^ M := Real.rpow_pos_of_pos (by positivity) _
    have hv_pos : 0 < (1 + dist x₀ v / r) ^ M := Real.rpow_pos_of_pos (by positivity) _
    change (1 + dist x₀ v / r) ^ (-M) ≤ (1 + dist u v / s) ^ M * (1 + dist x₀ u / r) ^ (-M)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hv_pos hu_pos, one_mul]
    linarith
  have hmax_peetre : ∀ u v : Y, max (w u) (w v) ≤ (1 + dist u v / s) ^ M * w u := fun u v ↦ by
    refine max_le ?_ (hw_peetre u v)
    have h1 : 1 ≤ (1 + dist u v / s) ^ M :=
      Real.one_le_rpow
        (by linarith [div_nonneg (dist_nonneg (x := u) (y := v)) hs_pos.le]) hM_pos.le
    nlinarith [hw_pos u]
  have hint_K : ∀ x : Y, Integrable (fun y ↦ regKernel μ P t x y) μ := fun x ↦
    (hUG.integrable_kernel_real hD hSymm ht_pos x
      ((hMeas t ht_pos).comp (measurable_const.prodMk measurable_id))).congr
      ((regKernel_ae_eq hCK ht_pos x).mono fun y hy ↦ by
        dsimp only at hy ⊢
        rw [hSymm t ht_pos x y, hy, regKernel_symm hSymm ht_pos y x])
  have hint_Kψ : ∀ x : Y, Integrable (fun y ↦ regKernel μ P t x y * ψ y) μ := fun x ↦ by
    have h1 : Integrable (fun y ↦ ψ y * regKernel μ P t x y) μ :=
      (hint_K x).bdd_mul (c := A) hψ_meas.aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact (hψ1 y).trans (by nlinarith [hw_le_one y]))
    exact h1.congr (.of_forall fun y ↦ mul_comm _ _)
  have hmeas_int : Measurable (fun x ↦ ∫ y, regKernel μ P t x y * ψ y ∂μ) := by
    have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
    have hK_meas := measurable_regKernel_prod hD hUG hSymm hMeas hCK hBall ht_pos
    exact (StronglyMeasurable.integral_prod_right
      (hK_meas.mul (hψ_meas.comp measurable_snd)).stronglyMeasurable).measurable
  have hψ'1_tight : ∀ x : Y, |ψ' x| ≤ C_m1 * δ ^ α * A * w x := fun x ↦ by
    have h1 : ψ' x = ∫ y, regKernel μ P t x y * (ψ x - ψ y) ∂μ := by
      have hconst : ψ x = ∫ y, regKernel μ P t x y * ψ x ∂μ := by
        rw [integral_mul_const, integral_regKernel_eq_one_of_markov hSymm hCK hMarkov ht_pos x,
          one_mul]
      calc ψ' x = (∫ y, regKernel μ P t x y * ψ x ∂μ) - ∫ y, regKernel μ P t x y * ψ y ∂μ := by
            dsimp only [ψ']; rw [← hconst]
        _ = ∫ y, (regKernel μ P t x y * ψ x - regKernel μ P t x y * ψ y) ∂μ :=
            (integral_sub ((hint_K x).mul_const (ψ x)) (hint_Kψ x)).symm
        _ = ∫ y, regKernel μ P t x y * (ψ x - ψ y) ∂μ :=
            integral_congr_ae (.of_forall fun y ↦ by ring)
    rw [h1]
    have hpt : ∀ y : Y,
        ENNReal.ofReal ‖regKernel μ P t x y * (ψ x - ψ y)‖ ≤
          ENNReal.ofReal (δ ^ α * A * w x) *
            ENNReal.ofReal (|regKernel μ P t x y| * (1 + dist x y / Real.sqrt t) ^ (M + α)) := by
      intro y
      rw [Real.norm_eq_abs, abs_mul, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_eq : dist x y / r_m = δ * (dist x y / Real.sqrt t) := by
        rw [hrt]; dsimp only [s]; field_simp [hδ_pos.ne', hr_m.ne']
      have hdiff : |ψ x - ψ y| ≤
          A * δ ^ α * (1 + dist x y / Real.sqrt t) ^ (M + α) * w x := by
        have hda : (dist x y / Real.sqrt t) ^ α ≤ (1 + dist x y / Real.sqrt t) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
        have hmx : max (w x) (w y) ≤ (1 + dist x y / Real.sqrt t) ^ M * w x := by
          rw [hrt]; exact hmax_peetre x y
        calc |ψ x - ψ y|
          _ ≤ A * (dist x y / r_m) ^ α * max (w x) (w y) := hψ2 x y
          _ = A * (δ ^ α * (dist x y / Real.sqrt t) ^ α) * max (w x) (w y) := by
            rw [hd_eq, Real.mul_rpow hδ_pos.le (by positivity)]
          _ ≤ A * (δ ^ α * (1 + dist x y / Real.sqrt t) ^ α) *
                ((1 + dist x y / Real.sqrt t) ^ M * w x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hda (Real.rpow_nonneg hδ_pos.le _)) hA) hmx
              (le_trans (hw_pos x).le (le_max_left _ _)) (by positivity)
          _ = A * δ ^ α * (1 + dist x y / Real.sqrt t) ^ (M + α) * w x := by
            rw [Real.rpow_add (by positivity)]; ring
      calc |regKernel μ P t x y| * |ψ x - ψ y|
        _ ≤ |regKernel μ P t x y| *
              (A * δ ^ α * (1 + dist x y / Real.sqrt t) ^ (M + α) * w x) :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = δ ^ α * A * w x *
              (|regKernel μ P t x y| * (1 + dist x y / Real.sqrt t) ^ (M + α)) := by ring
    have henorm : ENNReal.ofReal |∫ y, regKernel μ P t x y * (ψ x - ψ y) ∂μ| ≤
        ENNReal.ofReal (C_m1 * δ ^ α * A * w x) := by
      calc ENNReal.ofReal |∫ y, regKernel μ P t x y * (ψ x - ψ y) ∂μ|
        _ = ‖∫ y, regKernel μ P t x y * (ψ x - ψ y) ∂μ‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
        _ ≤ ∫⁻ y, ENNReal.ofReal ‖regKernel μ P t x y * (ψ x - ψ y)‖ ∂μ := by
          simp_rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y, ENNReal.ofReal (δ ^ α * A * w x) *
              ENNReal.ofReal (|regKernel μ P t x y| * (1 + dist x y / Real.sqrt t) ^ (M + α)) ∂μ :=
          lintegral_mono hpt
        _ = ENNReal.ofReal (δ ^ α * A * w x) *
              ∫⁻ y, ENNReal.ofReal (|regKernel μ P t x y| *
                (1 + dist x y / Real.sqrt t) ^ (M + α)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (δ ^ α * A * w x) * ENNReal.ofReal C_m1 :=
          mul_le_mul_right (hmom t ht_pos x) _
        _ = ENNReal.ofReal (C_m1 * δ ^ α * A * w x) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henorm
  have hC1_le : 2 * C_m1 ≤ C_step := le_max_left _ _
  have hC2_le : 1 + C_h * C_th ≤ C_step := le_max_right _ _
  refine ⟨hψ_meas.sub hmeas_int, fun z ↦ ?_, ?_⟩
  · change |ψ' z| ≤ C_step * δ ^ α * A * w z
    exact (hψ'1_tight z).trans (by
      have : 0 ≤ δ ^ α * A * w z := by have := (hw_pos z).le; positivity
      nlinarith)
  intro u v
  have hmax_nn : 0 ≤ max (w u) (w v) := le_trans (hw_pos u).le (le_max_left _ _)
  by_cases hfar : s ≤ dist u v
  · have hge1 : (1 : ℝ) ≤ (dist u v / s) ^ α :=
      Real.one_le_rpow ((one_le_div hs_pos).mpr hfar) hα_pos.le
    calc |ψ' u - ψ' v|
      _ ≤ |ψ' u| + |ψ' v| := abs_sub _ _
      _ ≤ C_m1 * δ ^ α * A * w u + C_m1 * δ ^ α * A * w v :=
        add_le_add (hψ'1_tight u) (hψ'1_tight v)
      _ ≤ 2 * C_m1 * δ ^ α * A * max (w u) (w v) := by
        have : 0 ≤ C_m1 * δ ^ α * A := by positivity
        nlinarith [le_max_left (w u) (w v), le_max_right (w u) (w v)]
      _ ≤ C_step * δ ^ α * A * max (w u) (w v) := by
        have : 0 ≤ δ ^ α * A * max (w u) (w v) := by positivity
        nlinarith
      _ ≤ C_step * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by
        have : 0 ≤ C_step * δ ^ α * A * max (w u) (w v) := by positivity
        nlinarith
  · push Not at hfar
    have hduv_le : dist u v ≤ Real.sqrt t := by rw [hrt]; exact hfar.le
    have hsplit : ψ' u - ψ' v =
        (ψ u - ψ v) - ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ := by
      have h0 : ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * ψ u ∂μ = 0 := by
        rw [integral_mul_const, integral_sub (hint_K u) (hint_K v),
          integral_regKernel_eq_one_of_markov hSymm hCK hMarkov ht_pos u,
          integral_regKernel_eq_one_of_markov hSymm hCK hMarkov ht_pos v, sub_self, zero_mul]
      have hint_a : Integrable (fun y ↦ (regKernel μ P t u y - regKernel μ P t v y) * ψ y) μ :=
        ((hint_Kψ u).sub (hint_Kψ v)).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
      have hint_b : Integrable (fun y ↦ (regKernel μ P t u y - regKernel μ P t v y) * ψ u) μ :=
        (((hint_K u).sub (hint_K v)).mul_const (ψ u)).congr
          (.of_forall fun y ↦ by simp only [Pi.sub_apply])
      have hsub1 : ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ =
          (∫ y, (regKernel μ P t u y - regKernel μ P t v y) * ψ y ∂μ) -
            ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * ψ u ∂μ := by
        rw [← integral_sub hint_a hint_b]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)
      have hsub2 : ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * ψ y ∂μ =
          (∫ y, regKernel μ P t u y * ψ y ∂μ) - ∫ y, regKernel μ P t v y * ψ y ∂μ := by
        rw [← integral_sub (hint_Kψ u) (hint_Kψ v)]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)
      rw [hsub1, h0, sub_zero, hsub2]; dsimp only [ψ']; ring
    rw [hsplit]
    have hterm1 : |ψ u - ψ v| ≤ δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by
      have hd_eq : dist u v / r_m = δ * (dist u v / s) := by
        dsimp only [s]; field_simp [hδ_pos.ne', hr_m.ne']
      calc |ψ u - ψ v|
        _ ≤ A * (dist u v / r_m) ^ α * max (w u) (w v) := hψ2 u v
        _ = δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by
          rw [hd_eq, Real.mul_rpow hδ_pos.le (by positivity)]; ring
    have hbu_pos : 0 < (μ (ball u s)).toReal :=
      ENNReal.toReal_pos (hBall u s hs_pos).1.ne' (hBall u s hs_pos).2.ne
    have hvol_u : μ (ball u s) = ENNReal.ofReal (μ (ball u s)).toReal :=
      (ENNReal.ofReal_toReal (hBall u s hs_pos).2.ne).symm
    have hrpow_γ : (dist u v / s) ^ γ ≤ (dist u v / s) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' (by positivity)
        ((div_le_one hs_pos).mpr hfar.le) hα_pos.le hα_le_γ
    have hpt2 : ∀ y : Y,
        ENNReal.ofReal ‖(regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u)‖ ≤
          ENNReal.ofReal (C_h * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) *
              (μ (ball u s)).toReal⁻¹) *
            ENNReal.ofReal ((1 + dist u y / s) ^ (M + α) *
              Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2))) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : |regKernel μ P t u y - regKernel μ P t v y| ≤
          C_h * (μ (ball u s)).toReal⁻¹ * (dist u v / s) ^ α *
            Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2)) := by
        have h0 := hhold t ht_pos u v y hduv_le
        rw [hrt] at h0
        exact h0.trans (by gcongr)
      have hψy : |ψ y - ψ u| ≤ A * δ ^ α * (1 + dist u y / s) ^ (M + α) * max (w u) (w v) := by
        have hd_eq : dist y u / r_m = δ * (dist u y / s) := by
          rw [dist_comm]; dsimp only [s]; field_simp [hδ_pos.ne', hr_m.ne']
        have hda : (dist u y / s) ^ α ≤ (1 + dist u y / s) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
        have hmx : max (w u) (w y) ≤ (1 + dist u y / s) ^ M * max (w u) (w v) :=
          (hmax_peetre u y).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        calc |ψ y - ψ u|
          _ ≤ A * (dist y u / r_m) ^ α * max (w y) (w u) := hψ2 y u
          _ = A * (δ ^ α * (dist u y / s) ^ α) * max (w u) (w y) := by
            rw [hd_eq, Real.mul_rpow hδ_pos.le (by positivity), max_comm]
          _ ≤ A * (δ ^ α * (1 + dist u y / s) ^ α) *
                ((1 + dist u y / s) ^ M * max (w u) (w v)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hda (Real.rpow_nonneg hδ_pos.le _)) hA) hmx
              (le_trans (hw_pos u).le (le_max_left _ _)) (by positivity)
          _ = A * δ ^ α * (1 + dist u y / s) ^ (M + α) * max (w u) (w v) := by
            rw [Real.rpow_add (by positivity)]; ring
      calc |regKernel μ P t u y - regKernel μ P t v y| * |ψ y - ψ u|
        _ ≤ (C_h * (μ (ball u s)).toReal⁻¹ * (dist u v / s) ^ α *
              Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2))) *
            (A * δ ^ α * (1 + dist u y / s) ^ (M + α) * max (w u) (w v)) :=
          mul_le_mul hk hψy (abs_nonneg _) (by positivity)
        _ = C_h * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) *
              (μ (ball u s)).toReal⁻¹ *
            ((1 + dist u y / s) ^ (M + α) *
              Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2))) := by ring
    have hterm2 : |∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ| ≤
        C_h * C_th * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by
      set I := ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ
      have henorm : ENNReal.ofReal |I| ≤
          ENNReal.ofReal (C_h * C_th * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v)) := by
        calc ENNReal.ofReal |I|
          _ = ‖I‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
          _ ≤ ∫⁻ y, ENNReal.ofReal ‖(regKernel μ P t u y - regKernel μ P t v y) *
                (ψ y - ψ u)‖ ∂μ := by
            simp_rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ y, ENNReal.ofReal (C_h * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) *
                  (μ (ball u s)).toReal⁻¹) *
                ENNReal.ofReal ((1 + dist u y / s) ^ (M + α) *
                  Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2))) ∂μ := lintegral_mono hpt2
          _ = ENNReal.ofReal (C_h * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) *
                  (μ (ball u s)).toReal⁻¹) *
                ∫⁻ y, ENNReal.ofReal ((1 + dist u y / s) ^ (M + α) *
                  Real.exp (-(dist u y) ^ 2 / (c_h * s ^ 2))) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (C_h * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) *
                  (μ (ball u s)).toReal⁻¹) *
                (ENNReal.ofReal C_th * μ (ball u s)) := by gcongr; exact htail u hs_pos
          _ = ENNReal.ofReal (C_h * C_th * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v)) := by
            nth_rw 2 [hvol_u]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hbu_pos.ne']
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henorm
    change |(ψ u - ψ v) - ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ| ≤
      C_step * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v)
    calc |(ψ u - ψ v) - ∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ|
      _ ≤ |ψ u - ψ v| +
            |∫ y, (regKernel μ P t u y - regKernel μ P t v y) * (ψ y - ψ u) ∂μ| := abs_sub _ _
      _ ≤ (1 + C_h * C_th) * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by linarith
      _ ≤ C_step * δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by
        have : 0 ≤ δ ^ α * A * (dist u v / s) ^ α * max (w u) (w v) := by positivity
        nlinarith

/-- Net-discretization bound for a single scale `t = s ^ 2` (`s ≤ r`):
`∫⁻ x, ofReal ((1 + dist x₀ x / r)^{-M}) * ‖P_t g x‖ₑ dμ` is bounded by
`C * (r / s)^{d (1 - θ) / θ} * μ(ball x₀ r) * (M_HL((N_0 g)^θ) x₀)^{1/θ}` when `θ M ≥ 2 d + 2`. -/
private lemma lintegral_weight_mul_heatOp_le {P : ℝ → Y → Y → ℝ} {d C_d θ M : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hM_pos : 0 < M) (hθM : 2 * d + 2 ≤ θ * M) :
    ∃ C > 0, ∀ (g : Y → ℂ) (x₀ : Y) {r s : ℝ}, 0 < r → 0 < s → s ≤ r →
      ∫⁻ x, ENNReal.ofReal ((1 + dist x₀ x / r) ^ (-M)) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (r / s) ^ (d * (1 - θ) / θ)) * μ (ball x₀ r) *
          (TauCeti.maximalFunction μ
            (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x₀) ^ θ⁻¹ := by
  have hd_pos : 0 < d := hD.dim_pos
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  obtain ⟨C_dyad, hC_dyad, hdyad⟩ :=
    lintegral_inv_poly_mul_le_maximalFunction hD hBall (β := d + 2) (by linarith)
  have hA2_pos : 0 < (C_d * (2 : ℝ) ^ d) ^ θ :=
    Real.rpow_pos_of_pos (mul_pos hD.const_pos (Real.rpow_pos_of_pos two_pos d)) _
  have hA4_pos : 0 < (C_d * (4 : ℝ) ^ d) ^ (1 - θ) :=
    Real.rpow_pos_of_pos (mul_pos hD.const_pos (Real.rpow_pos_of_pos (by norm_num) d)) _
  have h2d2_pos : 0 < (2 : ℝ) ^ (d + 2) := Real.rpow_pos_of_pos two_pos _
  set K₀ : ℝ := (C_d * (2 : ℝ) ^ d) ^ θ * (C_d * (4 : ℝ) ^ d) ^ (1 - θ) *
      (2 : ℝ) ^ (d + 2) * C_dyad
  have hK₀_pos : 0 < K₀ := by positivity
  set C : ℝ := (2 : ℝ) ^ M * K₀ ^ θ⁻¹
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hK₀_pos _)
  refine ⟨C, hC_pos, fun g x₀ {r s} hr hs hs_le ↦ ?_⟩
  have hD_mm := isDoublingMetricMeasure_of_isPolyDoubling hD hBall
  have : SeparableSpace Y := hD_mm.toSeparableSpace
  obtain ⟨S, hSc, hSsep, hScov⟩ :=
    exists_maximal_separated_net (Y := Y) (δ := s / 2) (by positivity)
  have : Countable S := hSc.to_subtype
  set N : Y → ℝ≥0∞ := nontangentialMaximalOp μ P g
  set M_hl : ℝ≥0∞ := TauCeti.maximalFunction μ (fun y ↦ N y ^ θ) x₀
  set w : Y → ℝ := fun z ↦ (1 + dist x₀ z / r) ^ (-M)
  set N_u : S → ℝ≥0∞ := fun u ↦ ⨅ y ∈ ball u.1 (s / 4), N y
  have hcov : (univ : Set Y) ⊆ ⋃ u : S, ball u.1 (s / 2) := fun x _ ↦ by
    obtain ⟨u, huS, hxu⟩ := hScov x
    exact mem_iUnion.mpr ⟨⟨u, huS⟩, mem_ball.mpr hxu⟩
  have hball_u : ∀ u : S,
      ∫⁻ x in ball u.1 (s / 2), ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ M) *
          (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) := fun u ↦ by
    have hpt : ∀ x ∈ ball u.1 (s / 2),
        ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ M * w u.1) * N_u u := fun x hx ↦ by
      have hwx : w x ≤ (2 : ℝ) ^ M * w u.1 := by
        have htri : 1 + dist x₀ u.1 / r ≤ 2 * (1 + dist x₀ x / r) := by
          have h1 : dist x₀ u.1 ≤ dist x₀ x + dist x u.1 := dist_triangle _ _ _
          have h2 : dist x u.1 < s / 2 := mem_ball.mp hx
          have h3 : dist x u.1 / r ≤ 1 := (div_le_one hr).mpr (by linarith)
          have h4 := div_le_div_of_nonneg_right h1 hr.le; rw [add_div] at h4
          linarith [div_nonneg (dist_nonneg (x := x₀) (y := x)) hr.le]
        have hp := Real.rpow_le_rpow (by positivity) htri hM_pos.le
        rw [Real.mul_rpow two_pos.le (by positivity)] at hp
        have hx_p : 0 < (1 + dist x₀ x / r) ^ M := Real.rpow_pos_of_pos (by positivity) _
        have hu_p : 0 < (1 + dist x₀ u.1 / r) ^ M := Real.rpow_pos_of_pos (by positivity) _
        change (1 + dist x₀ x / r) ^ (-M) ≤ (2 : ℝ) ^ M * (1 + dist x₀ u.1 / r) ^ (-M)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hx_p hu_p, one_mul]
        linarith
      have hNx : ‖heatOp μ P (s ^ 2) g x‖ₑ ≤ N_u u := by
        refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
        have hxy : dist y x < Real.sqrt (s ^ 2) := by
          rw [Real.sqrt_sq hs.le]
          have h1 : dist y u.1 < s / 4 := mem_ball.mp hy
          have h2 : dist x u.1 < s / 2 := mem_ball.mp hx
          have h3 := dist_triangle y u.1 x; rw [dist_comm u.1 x] at h3; linarith
        exact le_iSup_of_le ⟨s ^ 2, sq_pos_of_pos hs⟩ <|
          le_iSup_of_le x <| le_iSup_of_le hxy le_rfl
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hwx) hNx
    calc ∫⁻ x in ball u.1 (s / 2), ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ
      _ ≤ ∫⁻ _ in ball u.1 (s / 2), ENNReal.ofReal ((2 : ℝ) ^ M * w u.1) * N_u u ∂μ :=
        setLIntegral_mono_ae' measurableSet_ball (.of_forall hpt)
      _ = ENNReal.ofReal ((2 : ℝ) ^ M * w u.1) * N_u u * μ (ball u.1 (s / 2)) :=
        setLIntegral_const _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ M) *
            (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]; ring
  have hsum_θ : (∑' u : S, ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) ^ θ ≤
      ENNReal.ofReal (K₀ * (r / s) ^ (d * (1 - θ))) * μ (ball x₀ r) ^ θ * M_hl := by
    have hdisj : Pairwise fun u v : S ↦ Disjoint (ball u.1 (s / 4)) (ball v.1 (s / 4)) := by
      intro u v huv
      rw [Set.disjoint_left]
      intro y hyu hyv
      have hsep : s / 2 ≤ dist u.1 v.1 := hSsep u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
      have h1 : dist y u.1 < s / 4 := mem_ball.mp hyu
      have h2 : dist y v.1 < s / 4 := mem_ball.mp hyv
      have h3 := dist_triangle u.1 y v.1; rw [dist_comm u.1 y] at h3; linarith
    have hrs_pos : 0 < (r / s) ^ (d * (1 - θ)) := Real.rpow_pos_of_pos (by positivity) _
    set Q : ℝ := (C_d * (2 : ℝ) ^ d) ^ θ * (C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ))
    have hQ_pos : 0 < Q := by positivity
    have hterm : ∀ u : S,
        (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) ^ θ ≤
          ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
            ∫⁻ y in ball u.1 (s / 4),
              ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ := fun u ↦ by
      set B4 := ball u.1 (s / 4)
      have hB4_0 : μ B4 ≠ 0 := (hBall u.1 (s / 4) (by positivity)).1.ne'
      have hB4_t : μ B4 ≠ ⊤ := (hBall u.1 (s / 4) (by positivity)).2.ne
      have hB2_le : μ (ball u.1 (s / 2)) ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ B4 := by
        have h := hD.measure_ball_mul_le u.1 (by positivity : 0 < s / 4)
          (show (1 : ℝ) ≤ 2 by norm_num)
        rwa [show (2 : ℝ) * (s / 4) = s / 2 by ring] at h
      have hB0_le : μ (ball x₀ r) ≤
          ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d *
            (1 + dist x₀ u.1 / r) ^ d) * μ B4 := by
        set lam_u : ℝ := 4 * (r / s) * (1 + dist x₀ u.1 / r)
        have hlam_ge : 1 ≤ lam_u := by
          have h1 : 1 ≤ r / s := (one_le_div hs).mpr hs_le
          have h2 : 1 ≤ 1 + dist x₀ u.1 / r := by
            linarith [div_nonneg (dist_nonneg (x := x₀) (y := u.1)) hr.le]
          dsimp only [lam_u]; nlinarith
        have hsub : ball x₀ r ⊆ ball u.1 (lam_u * (s / 4)) := fun y hy ↦ by
          rw [mem_ball] at hy ⊢
          have hrad : lam_u * (s / 4) = r + dist x₀ u.1 := by
            dsimp only [lam_u]; field_simp [hs.ne', hr.ne']
          rw [hrad]
          linarith [dist_triangle y x₀ u.1]
        calc μ (ball x₀ r)
          _ ≤ μ (ball u.1 (lam_u * (s / 4))) := measure_mono hsub
          _ ≤ ENNReal.ofReal (C_d * lam_u ^ d) * μ B4 :=
            hD.measure_ball_mul_le u.1 (by positivity) hlam_ge
          _ = ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d *
                (1 + dist x₀ u.1 / r) ^ d) * μ B4 := by
            congr 2; dsimp only [lam_u]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]; ring
      have hB4_inv : (μ B4)⁻¹ ≤
          ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d * (1 + dist x₀ u.1 / r) ^ d) *
            (μ (ball x₀ r))⁻¹ := by
        have hB0_0 : μ (ball x₀ r) ≠ 0 := (hBall x₀ r hr).1.ne'
        have hB0_t : μ (ball x₀ r) ≠ ⊤ := (hBall x₀ r hr).2.ne
        calc (μ B4)⁻¹
          _ = μ (ball x₀ r) * (μ (ball x₀ r))⁻¹ * (μ B4)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hB0_0 hB0_t, one_mul]
          _ ≤ (ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d *
                (1 + dist x₀ u.1 / r) ^ d) * μ B4) * (μ (ball x₀ r))⁻¹ * (μ B4)⁻¹ := by gcongr
          _ = ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d * (1 + dist x₀ u.1 / r) ^ d) *
                (μ (ball x₀ r))⁻¹ * (μ B4 * (μ B4)⁻¹) := by ring
          _ = ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d * (1 + dist x₀ u.1 / r) ^ d) *
                (μ (ball x₀ r))⁻¹ := by
            rw [ENNReal.mul_inv_cancel hB4_0 hB4_t, mul_one]
      have hB4_rpow : μ B4 ^ θ = ((μ B4)⁻¹) ^ (1 - θ) * μ B4 := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        conv_rhs => rhs; rw [← ENNReal.rpow_one (μ B4)]
        rw [← ENNReal.rpow_add _ _ hB4_0 hB4_t]
        congr 1; ring
      have hB4_int : ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2))) * (μ B4 * N_u u ^ θ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) *
            ∫⁻ y in B4, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2))) * (μ B4 * N_u u ^ θ)
          _ = ∫⁻ _ in B4,
                ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2))) * N_u u ^ θ ∂μ := by
            rw [setLIntegral_const]; ring
          _ ≤ ∫⁻ y in B4,
                ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) *
                  (ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ) ∂μ := by
            refine setLIntegral_mono_ae' measurableSet_ball (.of_forall fun y hy ↦ ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
            have htri : 1 + dist x₀ y / r ≤ 2 * (1 + dist x₀ u.1 / r) := by
              have h1 := dist_triangle x₀ u.1 y
              have h2 : dist u.1 y < s / 4 := by rw [dist_comm]; exact mem_ball.mp hy
              have h3 : dist u.1 y / r ≤ 1 := (div_le_one hr).mpr (by linarith)
              have h4 := div_le_div_of_nonneg_right h1 hr.le; rw [add_div] at h4
              linarith [div_nonneg (dist_nonneg (x := x₀) (y := u.1)) hr.le]
            have hpow : (1 + dist x₀ u.1 / r) ^ (-(d + 2)) ≤
                (2 : ℝ) ^ (d + 2) * (1 + dist x₀ y / r) ^ (-(d + 2)) := by
              have hp := Real.rpow_le_rpow (by positivity) htri (by linarith : 0 ≤ d + 2)
              rw [Real.mul_rpow two_pos.le (by positivity)] at hp
              have hy_p : 0 < (1 + dist x₀ y / r) ^ (d + 2) :=
                Real.rpow_pos_of_pos (by positivity) _
              have hu_p : 0 < (1 + dist x₀ u.1 / r) ^ (d + 2) :=
                Real.rpow_pos_of_pos (by positivity) _
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hu_p hy_p, one_mul]
              linarith
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow)
              (ENNReal.rpow_le_rpow (iInf₂_le y hy) hθ_pos.le)
      have hexp_le : (1 + dist x₀ u.1 / r) ^ (-M * θ) *
          (1 + dist x₀ u.1 / r) ^ (d * (1 - θ)) ≤ (1 + dist x₀ u.1 / r) ^ (-(d + 2)) := by
        rw [← Real.rpow_add (by positivity)]
        refine Real.rpow_le_rpow_of_exponent_le
          (by linarith [div_nonneg (dist_nonneg (x := x₀) (y := u.1)) hr.le]) ?_
        nlinarith
      have hwu_rpow : ENNReal.ofReal (w u.1) ^ θ =
          ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hθ_pos.le,
          ← Real.rpow_mul (by positivity)]
      have hC4_nn : 0 ≤ C_d * (4 : ℝ) ^ d :=
        mul_nonneg hD.const_pos.le (Real.rpow_nonneg (by norm_num) _)
      have hB4_inv_rpow : ((μ B4)⁻¹) ^ (1 - θ) ≤
          ENNReal.ofReal ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
            (1 + dist x₀ u.1 / r) ^ (d * (1 - θ))) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) := by
        calc ((μ B4)⁻¹) ^ (1 - θ)
          _ ≤ (ENNReal.ofReal (C_d * (4 : ℝ) ^ d * (r / s) ^ d * (1 + dist x₀ u.1 / r) ^ d) *
                (μ (ball x₀ r))⁻¹) ^ (1 - θ) := ENNReal.rpow_le_rpow hB4_inv h1θ_pos.le
          _ = ENNReal.ofReal ((C_d * (4 : ℝ) ^ d * (r / s) ^ d *
                (1 + dist x₀ u.1 / r) ^ d) ^ (1 - θ)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by
                have : 0 ≤ (r / s) ^ d := Real.rpow_nonneg (by positivity) _
                have : 0 ≤ (1 + dist x₀ u.1 / r) ^ d := Real.rpow_nonneg (by positivity) _
                positivity) h1θ_pos.le]
          _ = ENNReal.ofReal ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
                (1 + dist x₀ u.1 / r) ^ (d * (1 - θ))) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) := by
            congr 2
            rw [Real.mul_rpow (mul_nonneg hC4_nn (Real.rpow_nonneg (by positivity) _))
                (Real.rpow_nonneg (by positivity) _),
              Real.mul_rpow hC4_nn (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hcomb : ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) *
          ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) *
          ENNReal.ofReal ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
            (1 + dist x₀ u.1 / r) ^ (d * (1 - θ))) ≤
          ENNReal.ofReal Q * ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2))) := by
        rw [← ENNReal.ofReal_mul hA2_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hQ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (C_d * (2 : ℝ) ^ d) ^ θ * (1 + dist x₀ u.1 / r) ^ (-M * θ) *
              ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
                (1 + dist x₀ u.1 / r) ^ (d * (1 - θ)))
          _ = Q * ((1 + dist x₀ u.1 / r) ^ (-M * θ) * (1 + dist x₀ u.1 / r) ^ (d * (1 - θ))) := by
            dsimp only [Q]; ring
          _ ≤ Q * (1 + dist x₀ u.1 / r) ^ (-(d + 2)) := mul_le_mul_of_nonneg_left hexp_le hQ_pos.le
      calc (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) ^ θ
        _ = ENNReal.ofReal (w u.1) ^ θ * μ (ball u.1 (s / 2)) ^ θ * N_u u ^ θ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le]
        _ ≤ ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) *
              (ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) * μ B4 ^ θ) * N_u u ^ θ := by
          rw [hwu_rpow]
          gcongr
          calc μ (ball u.1 (s / 2)) ^ θ
            _ ≤ (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ B4) ^ θ :=
              ENNReal.rpow_le_rpow hB2_le hθ_pos.le
            _ = ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) * μ B4 ^ θ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
                ENNReal.ofReal_rpow_of_nonneg
                  (mul_nonneg hD.const_pos.le (Real.rpow_nonneg two_pos.le d)) hθ_pos.le]
        _ = ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) *
              ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) *
              ((μ B4)⁻¹) ^ (1 - θ) * (μ B4 * N_u u ^ θ) := by rw [hB4_rpow]; ring
        _ ≤ ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) *
              ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) *
              (ENNReal.ofReal ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
                (1 + dist x₀ u.1 / r) ^ (d * (1 - θ))) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ)) *
              (μ B4 * N_u u ^ θ) := by gcongr
        _ = (ENNReal.ofReal ((C_d * (2 : ℝ) ^ d) ^ θ) *
              ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-M * θ)) *
              ENNReal.ofReal ((C_d * (4 : ℝ) ^ d) ^ (1 - θ) * (r / s) ^ (d * (1 - θ)) *
                (1 + dist x₀ u.1 / r) ^ (d * (1 - θ)))) *
              (((μ (ball x₀ r))⁻¹) ^ (1 - θ) * (μ B4 * N_u u ^ θ)) := by ring
        _ ≤ (ENNReal.ofReal Q * ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2)))) *
              (((μ (ball x₀ r))⁻¹) ^ (1 - θ) * (μ B4 * N_u u ^ θ)) := mul_le_mul_left hcomb _
        _ = ENNReal.ofReal Q * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
              (ENNReal.ofReal ((1 + dist x₀ u.1 / r) ^ (-(d + 2))) * (μ B4 * N_u u ^ θ)) := by ring
        _ ≤ ENNReal.ofReal Q * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
              (ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) *
                ∫⁻ y in B4, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ) := by
          gcongr
        _ = ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
              ∫⁻ y in B4, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ := by
          rw [ENNReal.ofReal_mul hQ_pos.le]; ring
    have hsum_disj : ∑' u : S, ∫⁻ y in ball u.1 (s / 4),
          ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ ≤
        ∫⁻ y, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ := by
      rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
      exact setLIntegral_le_lintegral _ _
    have hB0_rpow : ((μ (ball x₀ r))⁻¹) ^ (1 - θ) * μ (ball x₀ r) = μ (ball x₀ r) ^ θ := by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      conv_lhs => rhs; rw [← ENNReal.rpow_one (μ (ball x₀ r))]
      rw [← ENNReal.rpow_add _ _ (hBall x₀ r hr).1.ne' (hBall x₀ r hr).2.ne]
      congr 1; ring
    calc (∑' u : S, ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) ^ θ
      _ ≤ ∑' u : S, (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) ^ θ :=
        tsum_rpow_le _ hθ_pos hθ_lt.le
      _ ≤ ∑' u : S, ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
            ∫⁻ y in ball u.1 (s / 4),
              ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ :=
        tsum_le_tsum hterm
      _ = ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
            ∑' u : S, ∫⁻ y in ball u.1 (s / 4),
              ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-(d + 2))) * N y ^ θ ∂μ :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ((μ (ball x₀ r))⁻¹) ^ (1 - θ) *
            (ENNReal.ofReal C_dyad * μ (ball x₀ r) * M_hl) := by
        gcongr; exact hsum_disj.trans (hdyad (fun y ↦ N y ^ θ) x₀ hr)
      _ = (ENNReal.ofReal (Q * (2 : ℝ) ^ (d + 2)) * ENNReal.ofReal C_dyad) *
            (((μ (ball x₀ r))⁻¹) ^ (1 - θ) * μ (ball x₀ r)) * M_hl := by ring
      _ = ENNReal.ofReal (K₀ * (r / s) ^ (d * (1 - θ))) * μ (ball x₀ r) ^ θ * M_hl := by
        rw [← ENNReal.ofReal_mul (by positivity), hB0_rpow]
        congr 3; dsimp only [K₀, Q]; ring
  have hsum : ∑' u : S, ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u ≤
      ENNReal.ofReal (K₀ ^ θ⁻¹ * (r / s) ^ (d * (1 - θ) / θ)) * μ (ball x₀ r) * M_hl ^ θ⁻¹ := by
    have h1 := ENNReal.rpow_le_rpow hsum_θ (inv_nonneg.mpr hθ_pos.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hθ_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hθ_pos.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg (by positivity) _))
        (inv_nonneg.mpr hθ_pos.le),
      Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), div_eq_mul_inv] at h1
    exact h1
  calc ∫⁻ x, ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ
    _ = ∫⁻ x in univ, ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ :=
      (setLIntegral_univ _).symm
    _ ≤ ∫⁻ x in ⋃ u : S, ball u.1 (s / 2), ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ :=
      lintegral_mono_set hcov
    _ ≤ ∑' u : S, ∫⁻ x in ball u.1 (s / 2), ENNReal.ofReal (w x) * ‖heatOp μ P (s ^ 2) g x‖ₑ ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' u : S, ENNReal.ofReal ((2 : ℝ) ^ M) *
          (ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u) := tsum_le_tsum hball_u
    _ = ENNReal.ofReal ((2 : ℝ) ^ M) *
          ∑' u : S, ENNReal.ofReal (w u.1) * μ (ball u.1 (s / 2)) * N_u u := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ M) *
          (ENNReal.ofReal (K₀ ^ θ⁻¹ * (r / s) ^ (d * (1 - θ) / θ)) *
            μ (ball x₀ r) * M_hl ^ θ⁻¹) := mul_le_mul_right hsum _
    _ = ENNReal.ofReal (C * (r / s) ^ (d * (1 - θ) / θ)) * μ (ball x₀ r) * M_hl ^ θ⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
      congr 3; dsimp only [C]; ring

/-- **Uchiyama's grand maximal domination** for Markov heat semigroups with `(D)+(UG)+(LG)`:
there exist `α ∈ (0, 1]`, `θ ∈ (0, 1)`, and `C > 0` (depending only on `(d, C_d, C₁, c₁, C₂, c₂)`)
such that for every `g ∈ L¹(μ)` and every `x₀ : Y`,
`grandMaximalOp μ α g x₀ ≤ ENNReal.ofReal C * (M_HL((N_0 g)^θ) x₀)^{1/θ}`. -/
theorem grandMaximalOp_le_maximalFunction_of_markov
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ α θ C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ {g : Y → ℂ}, Integrable g μ → ∀ x₀ : Y,
        grandMaximalOp μ α g x₀ ≤
          ENNReal.ofReal C *
            (TauCeti.maximalFunction μ
              (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x₀) ^ θ⁻¹ := by
  have hd_pos : 0 < d := hD.dim_pos
  obtain ⟨γ, c_h, C_h, hγ, hc_h, hC_h, hhold⟩ :=
    holder_regKernel_left_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  set α : ℝ := min (γ / 2) 1
  have hα_pos : 0 < α := lt_min (half_pos hγ) one_pos
  have hα_le_1 : α ≤ 1 := min_le_right _ _
  have hα_le_γ : α ≤ γ := (min_le_left _ _).trans (by linarith)
  set θ : ℝ := (d + α / 2) / (d + α)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set η : ℝ := α - d * (1 - θ) / θ
  have hη_pos : 0 < η := by
    have h1 : 1 - θ = (α / 2) / (d + α) := by
      dsimp only [θ]; field_simp [show d + α ≠ 0 by linarith]; ring
    have h2 : d * (1 - θ) / θ = d * (α / 2) / (d + α / 2) := by
      rw [h1]; dsimp only [θ]
      field_simp [show d + α ≠ 0 by linarith, show d + α / 2 ≠ 0 by linarith]
    have h3 : d * (α / 2) / (d + α / 2) < α / 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < d + α / 2)]; nlinarith
    dsimp only [η]; linarith
  set M : ℝ := (2 * d + 2) / θ
  have hM_pos : 0 < M := div_pos (by linarith) hθ_pos
  have hθM : 2 * d + 2 ≤ θ * M := by dsimp only [M]; rw [mul_div_cancel₀ _ hθ_pos.ne']
  obtain ⟨C_m1, hC_m1, hmom⟩ :=
    lintegral_regKernel_mul_poly_le hD hUG hSymm hMeas hBall (by linarith : 0 ≤ M + α)
  obtain ⟨C_m0, hC_m0, hmom0⟩ :=
    lintegral_regKernel_mul_poly_le hD hUG hSymm hMeas hBall le_rfl
  obtain ⟨C_th, hC_th, htail⟩ :=
    lintegral_poly_mul_exp_le hD (α := M + α) (c := c_h) (by linarith) hc_h
  obtain ⟨C_net, hC_net, hnet⟩ :=
    lintegral_weight_mul_heatOp_le (P := P) hD hBall hθ_pos hθ_lt hM_pos hθM
  set C_step : ℝ := max (2 * C_m1) (1 + C_h * C_th)
  have hC_step_gt1 : 1 < C_step := lt_of_lt_of_le (by nlinarith) (le_max_right _ _)
  have hC_step_pos : 0 < C_step := zero_lt_one.trans hC_step_gt1
  set δ : ℝ := min (1 / 2) ((2 * C_step) ^ (-η⁻¹))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt1 : δ < 1 := hδ_le.trans_lt (by norm_num)
  have hratio_η : C_step * δ ^ η ≤ 1 / 2 := by
    have h1 : δ ^ η ≤ ((2 * C_step) ^ (-η⁻¹)) ^ η :=
      Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hη_pos.le
    rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hη_pos.ne',
      Real.rpow_neg_one] at h1
    have := mul_le_mul_of_nonneg_left h1 hC_step_pos.le
    rwa [show C_step * (2 * C_step)⁻¹ = 1 / 2 by field_simp [hC_step_pos.ne']] at this
  have hratio_α : C_step * δ ^ α ≤ 1 / 2 := by
    have hη_le_α : η ≤ α := by
      dsimp only [η]
      have : 0 ≤ d * (1 - θ) / θ :=
        div_nonneg (mul_nonneg hd_pos.le (sub_nonneg.mpr hθ_lt.le)) hθ_pos.le
      linarith
    have h1 : δ ^ α ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le hη_le_α
    nlinarith
  have h3M_pos : 0 < (3 : ℝ) ^ M := Real.rpow_pos_of_pos (by norm_num) _
  have h2d_pos : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos _
  have hδp_pos : 0 < δ ^ (-(d * (1 - θ) / θ)) := Real.rpow_pos_of_pos hδ_pos _
  set K_term : ℝ := (3 : ℝ) ^ M * C_d * (2 : ℝ) ^ d * C_net * δ ^ (-(d * (1 - θ) / θ))
  have hK_term_pos : 0 < K_term := by have := hD.const_pos; positivity
  set C_final : ℝ := 2 * K_term
  refine ⟨α, θ, C_final, hα_pos, hα_le_1, hθ_pos, hθ_lt, by positivity, fun {g} hg x₀ ↦ ?_⟩
  rw [grandMaximalOp_def]
  refine iSup_le fun z₀ ↦ iSup_le fun ⟨r, hr'⟩ ↦ iSup_le fun hx₀ ↦ iSup_le fun ⟨φ, hφ⟩ ↦ ?_
  have hr : 0 < r := hr'
  set v₀ : ℝ := (μ (ball z₀ r)).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (hBall z₀ r hr).1.ne' (hBall z₀ r hr).2.ne
  set A₀ : ℝ := (3 : ℝ) ^ M * v₀⁻¹
  have hA₀_pos : 0 < A₀ := mul_pos h3M_pos (inv_pos.mpr hv₀_pos)
  set w : Y → ℝ := fun z ↦ (1 + dist x₀ z / r) ^ (-M)
  have hw_le1 : ∀ z, w z ≤ 1 := fun z ↦
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [div_nonneg (dist_nonneg (x := x₀) (y := z)) hr.le])
      (neg_nonpos.mpr hM_pos.le)
  let rseq : ℕ → ℝ := fun m ↦ δ ^ m * r
  let tseq : ℕ → ℝ := fun m ↦ (rseq (m + 1)) ^ 2
  let ψ : ℕ → Y → ℝ := fun m ↦ Nat.rec φ
    (fun k prev x ↦ prev x - ∫ y, regKernel μ P (tseq k) x y * prev y ∂μ) m
  have hψ0 : ∀ z, ψ 0 z = φ z := fun _ ↦ rfl
  have hψS : ∀ k x, ψ (k + 1) x = ψ k x - ∫ y, regKernel μ P (tseq k) x y * ψ k y ∂μ :=
    fun _ _ ↦ rfl
  have hrseq_pos : ∀ m, 0 < rseq m := fun m ↦ mul_pos (pow_pos hδ_pos m) hr
  have hrseq_le : ∀ m, rseq m ≤ r := fun m ↦ by
    have h1 : δ ^ m ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt1.le
    dsimp only [rseq]; nlinarith
  have hw_ball : ∀ z ∈ ball z₀ r, (3 : ℝ) ^ (-M) ≤ w z := fun z hz ↦ by
    have hdz : dist x₀ z < 2 * r := by
      have h1 := mem_ball.mp hx₀; have h2 := mem_ball.mp hz
      have h3 := dist_triangle x₀ z₀ z; rw [dist_comm z₀ z] at h3; linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by have := (div_lt_iff₀ hr).mpr hdz; linarith) (neg_nonpos.mpr hM_pos.le)
  have hψ_props : ∀ m : ℕ, Measurable (ψ m) ∧
      (∀ z, |ψ m z| ≤ (C_step * δ ^ α) ^ m * A₀ * w z) ∧
      (∀ u v, |ψ m u - ψ m v| ≤ (C_step * δ ^ α) ^ m * A₀ * (dist u v / rseq m) ^ α *
        max (w u) (w v)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨(hφ.continuous hα_pos hr).measurable, ?_, ?_⟩
      · intro z
        rw [hψ0 z, pow_zero, one_mul]
        by_cases hz : z ∈ ball z₀ r
        · have h3M : 1 ≤ (3 : ℝ) ^ M * w z := by
            have := mul_le_mul_of_nonneg_left (hw_ball z hz) h3M_pos.le
            rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel,
              Real.rpow_zero] at this
          have h1 : |φ z| ≤ v₀⁻¹ := hφ.2.1 z
          calc |φ z| ≤ v₀⁻¹ * 1 := by linarith
            _ ≤ v₀⁻¹ * ((3 : ℝ) ^ M * w z) :=
              mul_le_mul_of_nonneg_left h3M (inv_nonneg.mpr hv₀_pos.le)
            _ = A₀ * w z := by dsimp only [A₀]; ring
        · rw [hφ.1 z hz, abs_zero]
          exact mul_nonneg hA₀_pos.le (Real.rpow_nonneg (by positivity) _)
      · intro u v
        rw [hψ0 u, hψ0 v, pow_zero, one_mul]
        have hr0 : rseq 0 = r := by dsimp only [rseq]; simp
        rw [hr0]
        by_cases hball_uv : u ∈ ball z₀ r ∨ v ∈ ball z₀ r
        · have h3 : (3 : ℝ) ^ (-M) ≤ max (w u) (w v) := by
            rcases hball_uv with hu | hv
            · exact (hw_ball u hu).trans (le_max_left _ _)
            · exact (hw_ball v hv).trans (le_max_right _ _)
          have h3M : 1 ≤ (3 : ℝ) ^ M * max (w u) (w v) := by
            have := mul_le_mul_of_nonneg_left h3 h3M_pos.le
            rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel,
              Real.rpow_zero] at this
          calc |φ u - φ v|
            _ ≤ v₀⁻¹ * (dist u v / r) ^ α * 1 := by rw [mul_one]; exact hφ.2.2 u v
            _ ≤ v₀⁻¹ * (dist u v / r) ^ α * ((3 : ℝ) ^ M * max (w u) (w v)) :=
              mul_le_mul_of_nonneg_left h3M (by positivity)
            _ = A₀ * (dist u v / r) ^ α * max (w u) (w v) := by dsimp only [A₀]; ring
        · push Not at hball_uv
          rw [hφ.1 u hball_uv.1, hφ.1 v hball_uv.2, sub_self, abs_zero]
          have : 0 ≤ max (w u) (w v) :=
            le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
          positivity
    | succ m ih =>
      have hstep := uchiyama_step hD hUG hSymm hMeas hCK hBall hMarkov hα_pos hα_le_γ hM_pos
        hC_h hC_m1 hC_th hhold hmom htail hr (hrseq_pos m) (hrseq_le m) hδ_pos hδ_le
        (by positivity : 0 ≤ (C_step * δ ^ α) ^ m * A₀) ih.1 ih.2.1 ih.2.2
      have hrseq_succ : δ * rseq m = rseq (m + 1) := by dsimp only [rseq]; rw [pow_succ]; ring
      have htseq_eq : (δ * rseq m) ^ 2 = tseq m := by rw [hrseq_succ]
      refine ⟨?_, fun z ↦ ?_, fun u v ↦ ?_⟩
      · have h1 := hstep.1
        rw [htseq_eq] at h1; exact h1
      · have h := hstep.2.1 z
        rw [htseq_eq] at h
        rw [hψS m z]
        calc |ψ m z - ∫ y, regKernel μ P (tseq m) z y * ψ m y ∂μ|
          _ ≤ C_step * δ ^ α * ((C_step * δ ^ α) ^ m * A₀) * w z := h
          _ = (C_step * δ ^ α) ^ (m + 1) * A₀ * w z := by rw [pow_succ]; ring
      · have h := hstep.2.2 u v
        rw [htseq_eq, hrseq_succ] at h
        rw [hψS m u, hψS m v]
        calc _ ≤ C_step * δ ^ α * ((C_step * δ ^ α) ^ m * A₀) *
                (dist u v / rseq (m + 1)) ^ α * max (w u) (w v) := h
          _ = (C_step * δ ^ α) ^ (m + 1) * A₀ *
                (dist u v / rseq (m + 1)) ^ α * max (w u) (w v) := by rw [pow_succ]; ring
  have htelesc : ∀ m : ℕ,
      (∫ y, Complex.ofReal (ψ m y) * g y ∂μ) - (∫ y, Complex.ofReal (ψ (m + 1) y) * g y ∂μ) =
        ∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ := fun m ↦ by
    have ht_pos : 0 < tseq m := sq_pos_of_pos (hrseq_pos (m + 1))
    have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
    have hψm_bdd : ∀ z, |ψ m z| ≤ (C_step * δ ^ α) ^ m * A₀ := fun z ↦
      ((hψ_props m).2.1 z).trans (by
        have : 0 ≤ (C_step * δ ^ α) ^ m * A₀ := by positivity
        nlinarith [hw_le1 z])
    have hint_m : ∀ k, Integrable (fun y ↦ Complex.ofReal (ψ k y) * g y) μ := fun k ↦
      hg.bdd_mul (c := (C_step * δ ^ α) ^ k * A₀)
        (Complex.continuous_ofReal.measurable.comp (hψ_props k).1).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have : 0 ≤ (C_step * δ ^ α) ^ k * A₀ := by positivity
          exact ((hψ_props k).2.1 y).trans (by nlinarith [hw_le1 y]))
    have hdiff_eq : (∫ y, Complex.ofReal (ψ m y) * g y ∂μ) -
          (∫ y, Complex.ofReal (ψ (m + 1) y) * g y ∂μ) =
        ∫ y, Complex.ofReal (∫ x, regKernel μ P (tseq m) y x * ψ m x ∂μ) * g y ∂μ := by
      rw [← integral_sub (hint_m m) (hint_m (m + 1))]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hψS m y, Complex.ofReal_sub]; ring
    rw [hdiff_eq]
    have hK_meas := measurable_regKernel_prod hD hUG hSymm hMeas hCK hBall ht_pos
    have hint_prod : Integrable (fun p : Y × Y ↦
        ((regKernel μ P (tseq m) p.1 p.2 * ψ m p.2 : ℝ) : ℂ) * g p.1) (μ.prod μ) := by
      have haesm : AEStronglyMeasurable
          (fun p : Y × Y ↦ ((regKernel μ P (tseq m) p.1 p.2 * ψ m p.2 : ℝ) : ℂ) * g p.1)
          (μ.prod μ) :=
        (Complex.continuous_ofReal.measurable.comp
          (hK_meas.mul ((hψ_props m).1.comp measurable_snd))).aestronglyMeasurable.mul
          (hg.aestronglyMeasurable.comp_fst)
      refine ⟨haesm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
      calc ∫⁻ y, ∫⁻ x, ‖((regKernel μ P (tseq m) y x * ψ m x : ℝ) : ℂ) * g y‖ₑ ∂μ ∂μ
        _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) *
              ENNReal.ofReal (|regKernel μ P (tseq m) y x| *
                (1 + dist y x / Real.sqrt (tseq m)) ^ (0 : ℝ)) * ‖g y‖ₑ ∂μ ∂μ := by
          refine lintegral_mono fun y ↦ lintegral_mono fun x ↦ ?_
          rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            Real.rpow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (hψm_bdd x) (abs_nonneg _)).trans_eq (mul_comm _ _))) _
        _ ≤ ∫⁻ y, ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) * ENNReal.ofReal C_m0 * ‖g y‖ₑ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [lintegral_mul_const' _ _ eNorm_lt_top.ne,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr; exact hmom0 (tseq m) ht_pos y
        _ = ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) * ENNReal.ofReal C_m0 *
              ∫⁻ y, ‖g y‖ₑ ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hg.2
    have hinner1 : ∀ y : Y,
        ((∫ x, regKernel μ P (tseq m) y x * ψ m x ∂μ : ℝ) : ℂ) * g y =
          ∫ x, ((regKernel μ P (tseq m) y x * ψ m x : ℝ) : ℂ) * g y ∂μ := fun y ↦ by
      rw [integral_mul_const]
      congr 1
      exact (integral_ofReal (f := fun x ↦ regKernel μ P (tseq m) y x * ψ m x)).symm
    simp_rw [hinner1]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [heatOp_eq_regKernel hSymm hCK ht_pos g x, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [regKernel_symm hSymm ht_pos y x, Complex.ofReal_mul]; ring
  set M_hl : ℝ≥0∞ := TauCeti.maximalFunction μ (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x₀
  have hterm_m : ∀ m : ℕ,
      ‖∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ‖ₑ ≤
        ENNReal.ofReal (K_term * ((1 / 2 : ℝ) ^ m)) * M_hl ^ θ⁻¹ := fun m ↦ by
    have hB0_le : μ (ball x₀ r) ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball z₀ r) := by
      have hsub : ball x₀ r ⊆ ball z₀ (2 * r) := fun y hy ↦ by
        rw [mem_ball] at hy ⊢; linarith [mem_ball.mp hx₀, dist_triangle y x₀ z₀]
      exact (measure_mono hsub).trans (hD.measure_ball_mul_le z₀ hr (by norm_num))
    have hvol_z₀ : μ (ball z₀ r) = ENNReal.ofReal v₀ :=
      (ENNReal.ofReal_toReal (hBall z₀ r hr).2.ne).symm
    have hratio_pow : (C_step * δ ^ α) ^ m * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ) ≤
        δ ^ (-(d * (1 - θ) / θ)) * (1 / 2 : ℝ) ^ m := by
      have hr_div : r / rseq (m + 1) = δ ^ (-(m + 1 : ℝ)) := by
        dsimp only [rseq]
        rw [div_mul_eq_div_div_swap, div_self hr.ne', one_div, ← Real.rpow_natCast,
          ← Real.rpow_neg hδ_pos.le, Nat.cast_add, Nat.cast_one]
      rw [hr_div, ← Real.rpow_mul hδ_pos.le]
      have hexp : (C_step * δ ^ α) ^ m * δ ^ (-(m + 1 : ℝ) * (d * (1 - θ) / θ)) =
          δ ^ (-(d * (1 - θ) / θ)) * (C_step * δ ^ η) ^ m := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ α), ← Real.rpow_mul hδ_pos.le,
          mul_pow, ← Real.rpow_natCast (δ ^ η), ← Real.rpow_mul hδ_pos.le]
        have h1 : δ ^ (α * (m : ℝ)) * δ ^ (-(m + 1 : ℝ) * (d * (1 - θ) / θ)) =
            δ ^ (-(d * (1 - θ) / θ)) * δ ^ (η * (m : ℝ)) := by
          rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 1; dsimp only [η]; ring
        calc C_step ^ m * δ ^ (α * (m : ℝ)) * δ ^ (-(m + 1 : ℝ) * (d * (1 - θ) / θ))
          _ = C_step ^ m * (δ ^ (α * (m : ℝ)) * δ ^ (-(m + 1 : ℝ) * (d * (1 - θ) / θ))) := by ring
          _ = C_step ^ m * (δ ^ (-(d * (1 - θ) / θ)) * δ ^ (η * (m : ℝ))) := by rw [h1]
          _ = δ ^ (-(d * (1 - θ) / θ)) * (C_step ^ m * δ ^ (η * (m : ℝ))) := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_η m) hδp_pos.le
    calc ‖∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ‖ₑ
      _ ≤ ∫⁻ x, ‖Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) *
            (ENNReal.ofReal (w x) * ‖heatOp μ P (tseq m) g x‖ₑ) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr; exact (hψ_props m).2.1 x
      _ = ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) *
            ∫⁻ x, ENNReal.ofReal (w x) * ‖heatOp μ P ((rseq (m + 1)) ^ 2) g x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) *
            (ENNReal.ofReal (C_net * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) *
              μ (ball x₀ r) * M_hl ^ θ⁻¹) :=
        mul_le_mul_right (hnet g x₀ hr (hrseq_pos (m + 1)) (hrseq_le (m + 1))) _
      _ ≤ ENNReal.ofReal ((C_step * δ ^ α) ^ m * A₀) *
            (ENNReal.ofReal (C_net * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) *
              (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * ENNReal.ofReal v₀) * M_hl ^ θ⁻¹) := by
        gcongr; rwa [← hvol_z₀]
      _ ≤ ENNReal.ofReal (K_term * ((1 / 2 : ℝ) ^ m)) * M_hl ^ θ⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        gcongr
        have hC_d_nn : 0 ≤ C_d := hD.const_pos.le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsimpl : (C_step * δ ^ α) ^ m * ((3 : ℝ) ^ M * v₀⁻¹) *
            (C_net * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) *
            (C_d * (2 : ℝ) ^ d) * v₀ =
            ((3 : ℝ) ^ M * C_d * (2 : ℝ) ^ d * C_net) *
              ((C_step * δ ^ α) ^ m * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) := by
          field_simp [hv₀_pos.ne']
        have hsimpl' : (C_step * δ ^ α) ^ m * (3 : ℝ) ^ M * v₀⁻¹ *
            (C_net * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) *
            (C_d * (2 : ℝ) ^ d) * v₀ =
            ((3 : ℝ) ^ M * C_d * (2 : ℝ) ^ d * C_net) *
              ((C_step * δ ^ α) ^ m * (r / rseq (m + 1)) ^ (d * (1 - θ) / θ)) := by
          linarith [hsimpl]
        rw [hsimpl']
        have hcoef_nn : 0 ≤ (3 : ℝ) ^ M * C_d * (2 : ℝ) ^ d * C_net := by
          have := hD.const_pos.le; positivity
        calc _ ≤ ((3 : ℝ) ^ M * C_d * (2 : ℝ) ^ d * C_net) *
                (δ ^ (-(d * (1 - θ) / θ)) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hratio_pow hcoef_nn
          _ = K_term * (1 / 2 : ℝ) ^ m := by dsimp only [K_term]; ring
  have hpartial : ∀ N : ℕ, ‖∫ y, Complex.ofReal (φ y) * g y ∂μ‖ₑ ≤
      (∑ m ∈ Finset.range N, ‖∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ‖ₑ) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀) * ∫⁻ y, ‖g y‖ₑ ∂μ := fun N ↦ by
    have hsum_eq : (∫ y, Complex.ofReal (φ y) * g y ∂μ) =
        (∑ m ∈ Finset.range N, ∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ) +
          ∫ y, Complex.ofReal (ψ N y) * g y ∂μ := by
      induction N with
      | zero => simp [ψ]
      | succ N ih =>
        rw [Finset.sum_range_succ, add_assoc, ← htelesc N, sub_add_cancel, ih]
    have hrem : ‖∫ y, Complex.ofReal (ψ N y) * g y ∂μ‖ₑ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀) * ∫⁻ y, ‖g y‖ₑ ∂μ := by
      calc ‖∫ y, Complex.ofReal (ψ N y) * g y ∂μ‖ₑ
        _ ≤ ∫⁻ y, ‖Complex.ofReal (ψ N y) * g y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y, ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀) * ‖g y‖ₑ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          have hpow : (C_step * δ ^ α) ^ N ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_left₀ (by positivity) hratio_α N
          have hnn : 0 ≤ (C_step * δ ^ α) ^ N * A₀ := by positivity
          calc |ψ N y| ≤ (C_step * δ ^ α) ^ N * A₀ * w y := (hψ_props N).2.1 y
            _ ≤ (C_step * δ ^ α) ^ N * A₀ * 1 := mul_le_mul_of_nonneg_left (hw_le1 y) hnn
            _ ≤ (1 / 2 : ℝ) ^ N * A₀ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right hpow hA₀_pos.le
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀) * ∫⁻ y, ‖g y‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hsum_eq]
    exact (eNorm_add_le _ _).trans (add_le_add (eNorm_sum_le _ _) hrem)
  have hgeom_sum : ∑' m : ℕ, ‖∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ‖ₑ ≤
      ENNReal.ofReal C_final * M_hl ^ θ⁻¹ := by
    have hts : ∑' m : ℕ, ENNReal.ofReal (K_term * ((1 / 2 : ℝ) ^ m)) = ENNReal.ofReal C_final := by
      have hsumm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum_r : ∑' m : ℕ, K_term * ((1 / 2 : ℝ) ^ m) = C_final := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        dsimp only [C_final]; norm_num; ring
      rw [← hsum_r, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (hsumm.mul_left _)]
    calc ∑' m : ℕ, ‖∫ x, Complex.ofReal (ψ m x) * heatOp μ P (tseq m) g x ∂μ‖ₑ
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (K_term * ((1 / 2 : ℝ) ^ m)) * M_hl ^ θ⁻¹ :=
        tsum_le_tsum hterm_m
      _ = (∑' m : ℕ, ENNReal.ofReal (K_term * ((1 / 2 : ℝ) ^ m))) * M_hl ^ θ⁻¹ :=
        ENNReal.tsum_mul_right
      _ = ENNReal.ofReal C_final * M_hl ^ θ⁻¹ := by rw [hts]
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal C_final * M_hl ^ θ⁻¹ +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀) * ∫⁻ y, ‖g y‖ₑ ∂μ) atTop
      (𝓝 (ENNReal.ofReal C_final * M_hl ^ θ⁻¹ + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * A₀) atTop (𝓝 (0 * A₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const A₀
    rw [zero_mul] at h0
    have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N * A₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have h2 := (ENNReal.continuous_mul_const hg.2.ne).continuousAt.tendsto.comp h1
    simpa only [Function.comp_def, zero_mul] using h2
  rw [add_zero] at htend
  refine ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  exact (hpartial N).trans (add_le_add_left ((sum_le_tsum _).trans hgeom_sum) _)

/-- `L¹` and `L²` bounds for the grand maximal function of a Markov heat semigroup:
`∫⁻ grandMaximalOp μ α g ≤ C₁ * ∫⁻ heatMaximalOp μ P g` and
`∫⁻ (grandMaximalOp μ α g)^2 ≤ C₂ * ∫⁻ (heatMaximalOp μ P g)^2`. -/
theorem lintegral_grandMaximalOp_le_of_markov
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ α C₁' C₂' : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C₁' ∧ 0 < C₂' ∧
      (∀ {g : Y → ℂ}, Integrable g μ →
        ∫⁻ x, grandMaximalOp μ α g x ∂μ ≤
          ENNReal.ofReal C₁' * ∫⁻ x, heatMaximalOp μ P g x ∂μ) ∧
      (∀ {g : Y → ℂ}, Integrable g μ →
        ∫⁻ x, grandMaximalOp μ α g x ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal C₂' * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) := by
  obtain ⟨α, θ, C_g, hα_pos, hα_le1, hθ_pos, hθ_lt1, hC_g, hgrand⟩ :=
    grandMaximalOp_le_maximalFunction_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  obtain ⟨C_nt1, hC_nt1, hnt1⟩ :=
    lintegral_nontangentialMaximalOp_le_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  obtain ⟨C_nt2, hC_nt2, hnt2⟩ :=
    lintegral_sq_nontangentialMaximalOp_le_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  have hD_mm := isDoublingMetricMeasure_of_isPolyDoubling hD hBall
  have : SeparableSpace Y := hD_mm.toSeparableSpace
  have hDoub := hD.isDoublingMeasureWith
  set D₀ : ℝ≥0 := (C_d * (2 : ℝ) ^ d).toNNReal ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := by
    have h1 : 0 < C_d * (2 : ℝ) ^ d :=
      mul_pos hD.const_pos (Real.rpow_pos_of_pos two_pos d)
    change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2
    rw [max_eq_left h1.le]; positivity
  have hinv_gt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθ_pos, hθ_lt1⟩
  have h2inv_gt1 : 1 < 2 * θ⁻¹ := by linarith
  set C_hl1 : ℝ := (θ⁻¹ * (2 : ℝ) ^ θ⁻¹ / (θ⁻¹ - 1)) * (D₀ : ℝ) ^ 3
  set C_hl2 : ℝ := (2 * θ⁻¹ * (2 : ℝ) ^ (2 * θ⁻¹) / (2 * θ⁻¹ - 1)) * (D₀ : ℝ) ^ 3
  have hC_hl1 : 0 < C_hl1 := by
    have : 0 < (2 : ℝ) ^ θ⁻¹ := Real.rpow_pos_of_pos two_pos _
    have : 0 < θ⁻¹ - 1 := sub_pos.mpr hinv_gt1
    positivity
  have hC_hl2 : 0 < C_hl2 := by
    have : 0 < (2 : ℝ) ^ (2 * θ⁻¹) := Real.rpow_pos_of_pos two_pos _
    have : 0 < 2 * θ⁻¹ - 1 := sub_pos.mpr h2inv_gt1
    positivity
  have hD0_eq : (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) := by
    rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine ⟨α, C_g * C_hl1 * C_nt1, C_g ^ 2 * C_hl2 * C_nt2, hα_pos, hα_le1,
    by positivity, by positivity, fun {g} hg ↦ ?_, fun {g} hg ↦ ?_⟩
  · have hmeas_nt : AEMeasurable (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) μ :=
      (measurable_nontangentialMaximalOp μ P g).aemeasurable.pow_const θ
    have hhl1 := hDoub.lintegral_rpow_maximalFunction_ennreal_le hmeas_nt hinv_gt1
    have hc1 : ENNReal.ofReal (θ⁻¹ * (2 : ℝ) ^ θ⁻¹ / (θ⁻¹ - 1)) * (D₀ : ℝ≥0∞) ^ 3 =
        ENNReal.ofReal C_hl1 := by
      rw [hD0_eq, ← ENNReal.ofReal_mul (by
        have : 0 < (2 : ℝ) ^ θ⁻¹ := Real.rpow_pos_of_pos two_pos _
        have : 0 < θ⁻¹ - 1 := sub_pos.mpr hinv_gt1; positivity)]
    rw [hc1] at hhl1
    calc ∫⁻ x, grandMaximalOp μ α g x ∂μ
      _ ≤ ∫⁻ x, ENNReal.ofReal C_g *
            (TauCeti.maximalFunction μ
              (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x) ^ θ⁻¹ ∂μ :=
        lintegral_mono (hgrand hg)
      _ = ENNReal.ofReal C_g * ∫⁻ x, (TauCeti.maximalFunction μ
            (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x) ^ θ⁻¹ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_g * (ENNReal.ofReal C_hl1 *
            ∫⁻ y, (nontangentialMaximalOp μ P g y ^ θ) ^ θ⁻¹ ∂μ) :=
        mul_le_mul_right hhl1 _
      _ = ENNReal.ofReal (C_g * C_hl1) * ∫⁻ y, nontangentialMaximalOp μ P g y ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_g.le]
        congr 1; refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (C_g * C_hl1) *
            (ENNReal.ofReal C_nt1 * ∫⁻ x, heatMaximalOp μ P g x ∂μ) :=
        mul_le_mul_right (hnt1 hg) _
      _ = ENNReal.ofReal (C_g * C_hl1 * C_nt1) * ∫⁻ x, heatMaximalOp μ P g x ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  · have hmeas_nt : AEMeasurable (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) μ :=
      (measurable_nontangentialMaximalOp μ P g).aemeasurable.pow_const θ
    have hhl2 := hDoub.lintegral_rpow_maximalFunction_ennreal_le hmeas_nt h2inv_gt1
    have hc2 : ENNReal.ofReal (2 * θ⁻¹ * (2 : ℝ) ^ (2 * θ⁻¹) / (2 * θ⁻¹ - 1)) * (D₀ : ℝ≥0∞) ^ 3 =
        ENNReal.ofReal C_hl2 := by
      rw [hD0_eq, ← ENNReal.ofReal_mul (by
        have : 0 < (2 : ℝ) ^ (2 * θ⁻¹) := Real.rpow_pos_of_pos two_pos _
        have : 0 < 2 * θ⁻¹ - 1 := sub_pos.mpr h2inv_gt1; positivity)]
    rw [hc2] at hhl2
    calc ∫⁻ x, grandMaximalOp μ α g x ^ (2 : ℝ) ∂μ
      _ ≤ ∫⁻ x, (ENNReal.ofReal C_g *
            (TauCeti.maximalFunction μ
              (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x) ^ θ⁻¹) ^ (2 : ℝ) ∂μ :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hgrand hg x) (by norm_num)
      _ = ENNReal.ofReal (C_g ^ 2) * ∫⁻ x, (TauCeti.maximalFunction μ
            (fun y ↦ nontangentialMaximalOp μ P g y ^ θ) x) ^ (2 * θ⁻¹) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hC_g.le (by norm_num), ← ENNReal.rpow_mul,
          mul_comm θ⁻¹ 2, Real.rpow_two]
      _ ≤ ENNReal.ofReal (C_g ^ 2) * (ENNReal.ofReal C_hl2 *
            ∫⁻ y, (nontangentialMaximalOp μ P g y ^ θ) ^ (2 * θ⁻¹) ∂μ) :=
        mul_le_mul_right hhl2 _
      _ = ENNReal.ofReal (C_g ^ 2 * C_hl2) *
            ∫⁻ y, nontangentialMaximalOp μ P g y ^ (2 : ℝ) ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C_g)]
        congr 1; refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.rpow_mul, show θ * (2 * θ⁻¹) = 2 by field_simp [hθ_pos.ne']]
      _ ≤ ENNReal.ofReal (C_g ^ 2 * C_hl2) *
            (ENNReal.ofReal C_nt2 * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) :=
        mul_le_mul_right (hnt2 hg) _
      _ = ENNReal.ofReal (C_g ^ 2 * C_hl2 * C_nt2) *
            ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end Uchiyama

end MeasureTheory
