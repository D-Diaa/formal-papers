/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.EuclideanConfiguration.Maga

import PaperLib.MeasureTheory.Measure.EuclideanConfiguration.EquilateralTrilinear
import PaperLib.MeasureTheory.Geometric.BallHausdorffContent
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.Geometric.MarstrandProjection

/-!
# Iosevich–Liu Equilateral-Triangle Dimension Threshold Theorem

Unconditional proof under standard Lean axioms of the Iosevich–Liu Hausdorff-dimension threshold
theorem for equilateral triangles in compact subsets of $\mathbb{R}^d$ ($d \ge 4$)
(`EuclideanGeometry.iosevich_liu_equilateral_triangle`), paired with the planar sharpness
corollary `EuclideanGeometry.not_exists_equilateral_threshold_lt_two` demonstrating that no
threshold $s_0 < 2$ exists in $\mathbb{R}^2$.

## Main results

* `EuclideanGeometry.iosevich_liu_equilateral_triangle`: for every $d \ge 4$, existence of
  $s_0 \in (0, d)$ such that every compact $E \subset \mathbb{R}^d$ with
  $\dim_{\mathcal{H}}(E) > s_0$ contains an equilateral triangle of positive side length.
* `EuclideanGeometry.not_exists_equilateral_threshold_lt_two`:
  non-existence of any sub-full Hausdorff dimension threshold $s_0 < 2$ in $\mathbb{R}^2$.

## References

* A. Iosevich and B. Liu, *Equilateral triangles in subsets of $\mathbb{R}^d$ of large Hausdorff
  dimension*, Israel Journal of Mathematics **231** (2019), 123–142.
* P. Maga, *Full dimensional sets without given patterns*, Real Analysis Exchange **36** (2011),
  79–90.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
-/

noncomputable section

open EuclideanGeometry Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### Coarse-scale ball comparison on $\mathbb{R}^4$ -/

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def equilLocus : Set (E4 × E4) :=
  {p | ‖p.2‖ ∈ Icc (1 / 8 : ℝ) (1 / 4) ∧ ‖p.1‖ = ‖p.2‖ ∧ ‖p.1 - p.2‖ = ‖p.2‖}

private lemma equilConfigMeasure_compl_equilLocus :
    equilConfigMeasure equilLocusᶜ = 0 := by
  refine measure_mono_null (fun p hp ↦ ?_) equilConfigMeasure_compl_locus_eq_zero
  by_contra hnot
  dsimp only [mem_compl_iff, equilLocus] at hp
  change ¬(‖p.2‖ < 1 / 8 ∨ 1 / 4 < ‖p.2‖ ∨ ‖p.1‖ ≠ ‖p.2‖ ∨ ‖p.1 - p.2‖ ≠ ‖p.2‖) at hnot
  push Not at hnot
  exact hp ⟨⟨hnot.1, hnot.2.1⟩, hnot.2.2.1, hnot.2.2.2⟩

private lemma trilinear_mono_and_sub_le {a₁ b₁ c₁ a₂ b₂ c₂ B : ℝ}
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂)
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) (hc : c₂ ≤ c₁)
    (haB : a₁ ≤ B) (hbB : b₁ ≤ B) (hcB : c₁ ≤ B) :
    a₂ * b₂ * c₂ ≤ a₁ * b₁ * c₁ ∧
      a₁ * b₁ * c₁ - a₂ * b₂ * c₂ ≤ B ^ 2 * ((a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂)) := by
  have ha₁ : 0 ≤ a₁ := ha₂.trans ha
  have hb₁ : 0 ≤ b₁ := hb₂.trans hb
  have hc₁ : 0 ≤ c₁ := hc₂.trans hc
  have hB : 0 ≤ B := ha₁.trans haB
  refine ⟨mul_le_mul (mul_le_mul ha hb hb₂ ha₁) hc hc₂ (mul_nonneg ha₁ hb₁), ?_⟩
  have htel : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      (a₁ - a₂) * (b₁ * c₁) + (b₁ - b₂) * (a₂ * c₁) + (c₁ - c₂) * (a₂ * b₂) := by ring
  have p1 : (a₁ - a₂) * (b₁ * c₁) ≤ (a₁ - a₂) * B ^ 2 :=
    mul_le_mul_of_nonneg_left ((mul_le_mul hbB hcB hc₁ hB).trans_eq (sq B).symm)
      (sub_nonneg.mpr ha)
  have p2 : (b₁ - b₂) * (a₂ * c₁) ≤ (b₁ - b₂) * B ^ 2 :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul (ha.trans haB) hcB hc₁ hB).trans_eq (sq B).symm) (sub_nonneg.mpr hb)
  have p3 : (c₁ - c₂) * (a₂ * b₂) ≤ (c₁ - c₂) * B ^ 2 :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul (ha.trans haB) (hb.trans hbB) hb₂ hB).trans_eq (sq B).symm)
      (sub_nonneg.mpr hc)
  rw [htel]
  linarith

private lemma coarse_scale_trilinear_ge (μ : Measure E4) [IsProbabilityMeasure μ]
    (hsupp : μ (Metric.closedBall (0 : E4) 1)ᶜ = 0)
    {ρ δ₄ η : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 8)
    (hδ₄_pos : 0 < δ₄) (hη_pos : 0 < η)
    (hρ_pow : (1 + ρ) ^ 4 ≤ 1 + 1 / 2000)
    (hη_pow : (1 + η) * ρ ^ (-δ₄) ≤ 1 + 1 / 2000)
    (hball : ∀ z : E4, (μ (Metric.closedBall z ρ)).toReal ≤ (1 + η) * ρ ^ (4 - δ₄)) :
    2⁻¹ ^ 5 * volUnitBall4⁻¹ ^ 2 ≤ equilTrilinear (mollifyMeasure μ ρ) := by
  let c_main : ℝ := 2⁻¹ ^ 5 * volUnitBall4⁻¹ ^ 2
  let K₀ : ℝ := (4096 / 4095 : ℝ) ^ 4
  have hK₀_ge : 1 ≤ K₀ := by norm_num [K₀]
  have hK₀_le : K₀ ≤ 1 + 1 / 1000 := by norm_num [K₀]
  let Λ : ℝ := K₀ * ((1 + η) * ρ ^ (-δ₄))
  have hρ_rpow_ge : 1 ≤ ρ ^ (-δ₄) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ_pos (by linarith) (by linarith)
  have hΛ_ge : 1 ≤ Λ := by
    have h1 : 1 ≤ (1 + η) * ρ ^ (-δ₄) := by nlinarith
    nlinarith
  have hΛ_le : Λ ≤ 2 := by
    calc Λ ≤ (1 + 1 / 1000) * (1 + 1 / 2000) :=
          mul_le_mul hK₀_le hη_pow (by positivity) (by positivity)
      _ ≤ 2 := by norm_num
  let B : ℝ := Λ / volUnitBall4
  have hB_pos : 0 < B := div_pos (by linarith) volUnitBall4_pos
  let w₀ : E4 → ℝ := (Metric.closedBall (0 : E4) (1 + ρ)).indicator (fun _ ↦ B)
  let f := mollifyMeasure μ ρ
  have hf_nn : ∀ x, 0 ≤ f x := mollifyMeasure_nonneg μ hρ_pos
  have hf_le_w₀ : ∀ x, f x ≤ w₀ x := by
    intro x
    dsimp only [w₀]
    by_cases hx : x ∈ Metric.closedBall (0 : E4) (1 + ρ)
    · rw [Set.indicator_of_mem hx]
      have hdom : ∀ y : E4, equilMollifier (ρ⁻¹ • (x - y)) ≤
          (Metric.closedBall x ρ).indicator (fun _ ↦ K₀ / volUnitBall4) y := by
        intro y
        by_cases hy : y ∈ Metric.closedBall x ρ
        · rw [Set.indicator_of_mem hy]
          exact equilMollifier_le _
        · rw [Set.indicator_of_notMem hy]
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
          have h1 : 1 ≤ ‖ρ⁻¹ • (x - y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
            exact (one_le_inv_mul₀ hρ_pos).mpr hy.le
          rw [equilMollifier_eq_zero_of_one_le_norm h1]
      have hint_ind : Integrable
          ((Metric.closedBall x ρ).indicator (fun _ ↦ K₀ / volUnitBall4)) μ :=
        (integrableOn_const (measure_ne_top μ _)).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      have hint_mol : Integrable (fun y ↦ equilMollifier (ρ⁻¹ • (x - y))) μ :=
        (integrable_const (K₀ / volUnitBall4)).mono'
          (continuous_equilMollifier.comp
            ((continuous_const.sub continuous_id).const_smul ρ⁻¹)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (equilMollifier_nonneg _)]
            exact equilMollifier_le _)
      calc f x
          ≤ ρ⁻¹ ^ 4 * ∫ y, (Metric.closedBall x ρ).indicator
              (fun _ ↦ K₀ / volUnitBall4) y ∂μ :=
            mul_le_mul_of_nonneg_left (integral_mono hint_mol hint_ind hdom) (by positivity)
        _ = ρ⁻¹ ^ 4 * ((K₀ / volUnitBall4) * (μ (Metric.closedBall x ρ)).toReal) := by
            rw [integral_indicator Metric.isClosed_closedBall.measurableSet,
              setIntegral_const, smul_eq_mul, mul_comm (μ.real _), measureReal_def]
        _ ≤ ρ⁻¹ ^ 4 * ((K₀ / volUnitBall4) * ((1 + η) * ρ ^ (4 - δ₄))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hball x) (div_nonneg (by positivity) volUnitBall4_pos.le))
              (by positivity)
        _ = B := by
            have hrp : ρ⁻¹ ^ 4 * ρ ^ (4 - δ₄) = ρ ^ (-δ₄) := by
              rw [inv_pow, ← Real.rpow_natCast ρ 4, ← Real.rpow_neg hρ_pos.le,
                ← Real.rpow_add hρ_pos]; congr 1; ring
            dsimp only [B, Λ]
            calc ρ⁻¹ ^ 4 * (K₀ / volUnitBall4 * ((1 + η) * ρ ^ (4 - δ₄)))
                = K₀ * ((1 + η) * (ρ⁻¹ ^ 4 * ρ ^ (4 - δ₄))) / volUnitBall4 := by ring
              _ = K₀ * ((1 + η) * ρ ^ (-δ₄)) / volUnitBall4 := by rw [hrp]
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hae_zero : (fun y : E4 ↦ equilMollifier (ρ⁻¹ • (x - y))) =ᵐ[μ] 0 := by
        refine (ae_iff.mpr hsupp).mono fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hgt : ρ < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
        have h1 : 1 ≤ ‖ρ⁻¹ • (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
          exact (one_le_inv_mul₀ hρ_pos).mpr hgt.le
        exact equilMollifier_eq_zero_of_one_le_norm h1
      exact (mollifyMeasure_eq_zero_of_ae_zero μ ρ hae_zero).le
  have hw₀_nn : ∀ x, 0 ≤ w₀ x := fun x ↦ (hf_nn x).trans (hf_le_w₀ x)
  have hw₀_le_B : ∀ x, w₀ x ≤ B := fun x ↦ by
    dsimp only [w₀]
    by_cases hx : x ∈ Metric.closedBall (0 : E4) (1 + ρ)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hB_pos.le
  have hw₀_int : Integrable w₀ volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hf_int_eq := integrable_mollifyMeasure μ hρ_pos
  have hdiff_nn : ∀ x, 0 ≤ w₀ x - f x := fun x ↦ sub_nonneg.mpr (hf_le_w₀ x)
  have hL1_diff : ∫ x, (w₀ x - f x) ≤ 1 / 384 := by
    rw [integral_sub hw₀_int hf_int_eq.1, hf_int_eq.2,
      integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      smul_eq_mul, volume_closedBall_four 0 (by positivity)]
    rw [show (1 + ρ) ^ 4 * volUnitBall4 * B = Λ * (1 + ρ) ^ 4 by
      dsimp only [B]; field_simp [volUnitBall4_pos.ne']]
    calc Λ * (1 + ρ) ^ 4 - 1
        ≤ ((1 + 1 / 1000) * (1 + 1 / 2000)) * (1 + 1 / 2000) - 1 := by
          have h1 : Λ ≤ (1 + 1 / 1000) * (1 + 1 / 2000) :=
            mul_le_mul hK₀_le hη_pow (by positivity) (by positivity)
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ρ) 4]
      _ ≤ 1 / 384 := by norm_num
  have hm_w₀ : Measurable w₀ := measurable_const.indicator
    Metric.isClosed_closedBall.measurableSet
  let H₁ : E4 → ℝ := fun z ↦ ∫ uv, w₀ (z + uv.1) * w₀ (z + uv.2) * w₀ z ∂equilConfigMeasure
  let H₂ : E4 → ℝ := fun z ↦ ∫ uv, f (z + uv.1) * f (z + uv.2) * f z ∂equilConfigMeasure
  have hw_uv_int : ∀ z : E4,
      Integrable (fun uv : E4 × E4 ↦ w₀ (z + uv.1) * w₀ (z + uv.2) * w₀ z)
        equilConfigMeasure := fun z ↦
    (integrable_const (B ^ 3)).mono'
      (((hm_w₀.comp (measurable_const.add measurable_fst)).mul
        (hm_w₀.comp (measurable_const.add measurable_snd))).mul
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun uv ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw₀_nn _) (hw₀_nn _)) (hw₀_nn _))]
        exact (trilinear_mono_and_sub_le (hw₀_nn _) (hw₀_nn _) (hw₀_nn _)
          (hw₀_le_B _) (hw₀_le_B _) (hw₀_le_B _) le_rfl le_rfl le_rfl).1.trans_eq (by ring))
  have hf_uv_int : ∀ z : E4,
      Integrable (fun uv : E4 × E4 ↦ f (z + uv.1) * f (z + uv.2) * f z)
        equilConfigMeasure := fun z ↦
    (hw_uv_int z).mono'
      ((((continuous_mollifyMeasure μ ρ).comp (continuous_const.add continuous_fst)).mul
        ((continuous_mollifyMeasure μ ρ).comp (continuous_const.add continuous_snd))).mul
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun uv ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _)) (hf_nn _))]
        exact (trilinear_mono_and_sub_le (hf_nn _) (hf_nn _) (hf_nn _)
          (hf_le_w₀ _) (hf_le_w₀ _) (hf_le_w₀ _)
          (hw₀_le_B _) (hw₀_le_B _) (hw₀_le_B _)).1)
  have hH₂_le_H₁ : ∀ z, H₂ z ≤ H₁ z := fun z ↦
    integral_mono (hf_uv_int z) (hw_uv_int z) fun uv ↦
      (trilinear_mono_and_sub_le (hf_nn _) (hf_nn _) (hf_nn _)
        (hf_le_w₀ _) (hf_le_w₀ _) (hf_le_w₀ _)
        (hw₀_le_B _) (hw₀_le_B _) (hw₀_le_B _)).1
  have hH₁_int : Integrable H₁ volume := by
    have hm_prod : Measurable fun p : E4 × (E4 × E4) ↦
        w₀ (p.1 + p.2.1) * w₀ (p.1 + p.2.2) * w₀ p.1 :=
      ((hm_w₀.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).mul
        (hm_w₀.comp (measurable_fst.add (measurable_snd.comp measurable_snd)))).mul
        (hm_w₀.comp measurable_fst)
    refine (hw₀_int.const_mul (B ^ 2)).mono' hm_prod.aestronglyMeasurable.integral_prod_right'
      (Eventually.of_forall fun z ↦ ?_)
    have hnn_z : 0 ≤ H₁ z := integral_nonneg fun uv ↦
      mul_nonneg (mul_nonneg (hw₀_nn _) (hw₀_nn _)) (hw₀_nn _)
    rw [Real.norm_of_nonneg hnn_z]
    refine (integral_mono (hw_uv_int z) (integrable_const (B ^ 2 * w₀ z)) fun uv ↦ ?_).trans_eq
      (by simp)
    have h12 : w₀ (z + uv.1) * w₀ (z + uv.2) ≤ B ^ 2 :=
      (mul_le_mul (hw₀_le_B _) (hw₀_le_B _) (hw₀_nn _) hB_pos.le).trans_eq (sq B).symm
    exact mul_le_mul_of_nonneg_right h12 (hw₀_nn z)
  have hH₂_int : Integrable H₂ volume := by
    have hm_f : Measurable f := (continuous_mollifyMeasure μ ρ).measurable
    have hm_prod : Measurable fun p : E4 × (E4 × E4) ↦
        f (p.1 + p.2.1) * f (p.1 + p.2.2) * f p.1 :=
      ((hm_f.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).mul
        (hm_f.comp (measurable_fst.add (measurable_snd.comp measurable_snd)))).mul
        (hm_f.comp measurable_fst)
    refine hH₁_int.mono' hm_prod.aestronglyMeasurable.integral_prod_right'
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (hf_nn _) (hf_nn _)) (hf_nn _))]
    exact hH₂_le_H₁ z
  have hTw₀ : 2 * c_main ≤ equilTrilinear w₀ := by
    have hcore : ∀ z ∈ Metric.ball (0 : E4) (1 / 2), H₁ z = B ^ 3 := by
      intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
      have hae_B3 : (fun uv : E4 × E4 ↦ w₀ (z + uv.1) * w₀ (z + uv.2) * w₀ z) =ᵐ[equilConfigMeasure]
          fun _ ↦ B ^ 3 := by
        refine (ae_iff.mpr equilConfigMeasure_compl_equilLocus).mono fun uv ⟨h1, h2, _⟩ ↦ ?_
        have hzu : z + uv.1 ∈ Metric.closedBall (0 : E4) (1 + ρ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_add_le z uv.1, h1.2, h2]
        have hzv : z + uv.2 ∈ Metric.closedBall (0 : E4) (1 + ρ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_add_le z uv.2, h1.2]
        have hz0 : z ∈ Metric.closedBall (0 : E4) (1 + ρ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        simp only [w₀, Set.indicator_of_mem hzu, Set.indicator_of_mem hzv,
          Set.indicator_of_mem hz0]; ring
      dsimp only [H₁]; rw [integral_congr_ae hae_B3]; simp
    calc 2 * c_main
        ≤ Λ ^ 3 * (2⁻¹ ^ 4 * volUnitBall4⁻¹ ^ 2) := by
          have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ_ge
          dsimp only [c_main]
          nlinarith [sq_nonneg volUnitBall4⁻¹]
      _ = ((1 / 2 : ℝ) ^ 4 * volUnitBall4) * B ^ 3 := by
          dsimp only [B]
          field_simp [volUnitBall4_pos.ne']
      _ = ∫ z in Metric.ball (0 : E4) (1 / 2), H₁ z := by
          rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcore,
            setIntegral_const, smul_eq_mul, volume_ball_four 0 (by norm_num)]
      _ ≤ equilTrilinear w₀ :=
          setIntegral_le_integral hH₁_int (Eventually.of_forall fun z ↦
            integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (hw₀_nn _) (hw₀_nn _)) (hw₀_nn _))
  have hT_diff : equilTrilinear w₀ - equilTrilinear f ≤ c_main := by
    let δf : E4 → ℝ := fun x ↦ w₀ x - f x
    have hδf_meas : Measurable δf := hm_w₀.sub (continuous_mollifyMeasure μ ρ).measurable
    have hδf_int : Integrable δf volume := hw₀_int.sub hf_int_eq.1
    have hδ_uv_int : ∀ z : E4,
        Integrable (fun uv : E4 × E4 ↦ δf (z + uv.1) + δf (z + uv.2) + δf z)
          equilConfigMeasure := fun z ↦
      (integrable_const (3 * B)).mono'
        (((hδf_meas.comp (measurable_const.add measurable_fst)).add
          (hδf_meas.comp (measurable_const.add measurable_snd))).add
          measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun uv ↦ by
          have d1 := hdiff_nn (z + uv.1); have d2 := hdiff_nn (z + uv.2); have d3 := hdiff_nn z
          have b1 : δf (z + uv.1) ≤ B := (sub_le_self _ (hf_nn _)).trans (hw₀_le_B _)
          have b2 : δf (z + uv.2) ≤ B := (sub_le_self _ (hf_nn _)).trans (hw₀_le_B _)
          have b3 : δf z ≤ B := (sub_le_self _ (hf_nn _)).trans (hw₀_le_B _)
          rw [Real.norm_of_nonneg (by positivity)]
          linarith)
    have hpt_z : ∀ z : E4, H₁ z - H₂ z ≤
        B ^ 2 * ∫ uv, (δf (z + uv.1) + δf (z + uv.2) + δf z) ∂equilConfigMeasure := by
      intro z
      rw [← integral_sub (hw_uv_int z) (hf_uv_int z), ← integral_const_mul]
      refine integral_mono ((hw_uv_int z).sub (hf_uv_int z)) ((hδ_uv_int z).const_mul (B ^ 2))
        fun uv ↦ ?_
      exact (trilinear_mono_and_sub_le (hf_nn _) (hf_nn _) (hf_nn _)
        (hf_le_w₀ _) (hf_le_w₀ _) (hf_le_w₀ _)
        (hw₀_le_B _) (hw₀_le_B _) (hw₀_le_B _)).2
    have hlin_diff : ∫⁻ z : E4, ENNReal.ofReal (H₁ z - H₂ z) ≤
        ENNReal.ofReal (B ^ 2 * (3 * (1 / 384))) := by
      let Ψ : E4 → E4 × E4 → ℝ≥0∞ := fun z uv ↦
        ENNReal.ofReal (δf (z + uv.1) + δf (z + uv.2) + δf z)
      have hmΨ : Measurable (Function.uncurry Ψ) :=
        ENNReal.measurable_ofReal.comp
          (((hδf_meas.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).add
            (hδf_meas.comp (measurable_fst.add (measurable_snd.comp measurable_snd)))).add
            (hδf_meas.comp measurable_fst))
      have hlin_δ : ∫⁻ x : E4, ENNReal.ofReal (δf x) ≤ ENNReal.ofReal (1 / 384) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hδf_int (Eventually.of_forall hdiff_nn)]
        exact ENNReal.ofReal_le_ofReal hL1_diff
      calc ∫⁻ z : E4, ENNReal.ofReal (H₁ z - H₂ z)
          ≤ ∫⁻ z : E4, ENNReal.ofReal (B ^ 2) * ∫⁻ uv, Ψ z uv ∂equilConfigMeasure := by
            refine lintegral_mono fun z ↦ ?_
            refine (ENNReal.ofReal_le_ofReal (hpt_z z)).trans ?_
            rw [ENNReal.ofReal_mul (sq_nonneg B)]
            refine mul_le_mul_right ?_ _
            rw [ofReal_integral_eq_lintegral_ofReal (hδ_uv_int z) (Eventually.of_forall fun uv ↦
              add_nonneg (add_nonneg (hdiff_nn _) (hdiff_nn _)) (hdiff_nn _))]
        _ = ENNReal.ofReal (B ^ 2) * ∫⁻ uv, (∫⁻ z : E4, Ψ z uv) ∂equilConfigMeasure := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_lintegral_swap hmΨ.aemeasurable]
        _ ≤ ENNReal.ofReal (B ^ 2) * ∫⁻ _uv, ENNReal.ofReal (3 * (1 / 384))
              ∂equilConfigMeasure := by
            refine mul_le_mul_right (lintegral_mono fun uv ↦ ?_) _
            let m₁ : E4 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (δf (z + uv.1))
            let m₂ : E4 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (δf (z + uv.2))
            let m₃ : E4 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (δf z)
            have hm₁ : Measurable m₁ :=
              ENNReal.measurable_ofReal.comp (hδf_meas.comp (measurable_id.add measurable_const))
            have hm₂ : Measurable m₂ :=
              ENNReal.measurable_ofReal.comp (hδf_meas.comp (measurable_id.add measurable_const))
            have hsum_z : ∀ z : E4, Ψ z uv = m₁ z + (m₂ z + m₃ z) := fun z ↦ by
              dsimp only [Ψ, m₁, m₂, m₃]
              rw [add_assoc, ENNReal.ofReal_add (hdiff_nn _)
                (add_nonneg (hdiff_nn _) (hdiff_nn _)),
                ENNReal.ofReal_add (hdiff_nn _) (hdiff_nn _)]
            simp_rw [hsum_z]
            rw [lintegral_add_left hm₁, lintegral_add_left hm₂,
              lintegral_add_right_eq_self m₃ uv.1,
              lintegral_add_right_eq_self m₃ uv.2, ← add_assoc]
            exact (add_le_add (add_le_add hlin_δ hlin_δ) hlin_δ).trans_eq (by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
        _ = ENNReal.ofReal (B ^ 2 * (3 * (1 / 384))) := by
            rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (sq_nonneg B)]
    have hreal_diff : equilTrilinear w₀ - equilTrilinear f =
        (∫⁻ z : E4, ENNReal.ofReal (H₁ z - H₂ z)).toReal := by
      rw [equilTrilinear_sub_eq hH₁_int hH₂_int]
      exact integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z ↦ sub_nonneg.mpr (hH₂_le_H₁ z))
        (hH₁_int.sub hH₂_int).aestronglyMeasurable
    rw [hreal_diff]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_diff).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hΛ_sq : Λ ^ 2 ≤ 4 := by nlinarith
    have hB_sq : B ^ 2 * (3 * (1 / 384)) = (Λ ^ 2 / 128) * volUnitBall4⁻¹ ^ 2 := by
      dsimp only [B]; ring
    rw [hB_sq]
    dsimp only [c_main]
    have hfrac : Λ ^ 2 / 128 ≤ 2⁻¹ ^ 5 := by linarith
    exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  change c_main ≤ equilTrilinear f
  linarith

/-! ### Frostman ball renormalization and base case $d = 4$ -/

private lemma exists_mem_of_mollifyMeasure_pos {μ : Measure E4} {K : Set E4}
    (hK : μ Kᶜ = 0) {r : ℝ} (hr : 0 < r) {w : E4} (hpos : 0 < mollifyMeasure μ r w) :
    ∃ y ∈ K, dist w y < r := by
  by_contra hnot
  push Not at hnot
  have hae0 : (fun y : E4 ↦ equilMollifier (r⁻¹ • (w - y))) =ᵐ[μ] 0 := by
    have haeK : ∀ᵐ y : E4 ∂μ, y ∈ K := by rw [ae_iff]; exact hK
    refine haeK.mono fun y hy ↦ ?_
    have hd := hnot y hy
    rw [dist_eq_norm] at hd
    have h1 : 1 ≤ ‖r⁻¹ • (w - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (one_le_inv_mul₀ hr).mpr hd
    exact equilMollifier_eq_zero_of_one_le_norm h1
  rw [mollifyMeasure_eq_zero_of_ae_zero μ r hae0] at hpos
  exact lt_irrefl 0 hpos

private lemma frostman_ball_renormalization {s₀ η : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_ge : 4 - 1 / 64 ≤ s₀) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    {E : Set E4} (hE : IsCompact E) (hdim : ENNReal.ofReal s₀ < dimH E) :
    ∃ (x₀ : E4) (r₀ : ℝ) (K : Set E4) (μ1 : Measure E4),
      0 < r₀ ∧ IsCompact K ∧ K ⊆ Metric.closedBall 0 1 ∧
      (∀ z ∈ K, x₀ + r₀ • z ∈ E) ∧
      IsProbabilityMeasure μ1 ∧ μ1 Kᶜ = 0 ∧
      IsFrostmanMeasure μ1 (4 - 1 / 64) 2 ⊤ ∧
      (∀ z : E4, ∀ {r : ℝ}, 0 < r → (μ1 (Metric.closedBall z r)).toReal ≤ (1 + η) * r ^ s₀) := by
  let s₀_nn : ℝ≥0 := ⟨s₀, hs₀_pos.le⟩
  have hs₀_coe : (s₀_nn : ℝ≥0∞) = ENNReal.ofReal s₀ :=
    (ENNReal.ofReal_eq_coe_nnreal hs₀_pos.le).symm
  have hH_top : μH[s₀] E = ⊤ :=
    hausdorffMeasure_of_lt_dimH (s := E) (d := s₀_nn) (hs₀_coe ▸ hdim)
  obtain ⟨μ, C, _, hμ_compl, hμ_pos, hμ_frost⟩ :=
    exists_frostmanMeasure_of_isCompact hs₀_pos.le hE (by rw [hH_top]; exact ENNReal.zero_lt_top)
  let ratio : E4 × {r : ℝ // 0 < r} → ℝ :=
    fun p ↦ (μ (Metric.closedBall p.1 p.2.1)).toReal / p.2.1 ^ s₀
  let Dset : Set ℝ := Set.range ratio
  have hD_bdd : BddAbove Dset := by
    refine ⟨C.toReal, ?_⟩
    rintro _ ⟨⟨x, r, hr⟩, rfl⟩
    dsimp only [ratio]
    have hle := hμ_frost.measure_closedBall_le_of_top x hr.le
    rw [ENNReal.ofReal_rpow_of_pos hr] at hle
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hμ_frost.const_ne_top ENNReal.ofReal_ne_top) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)] at htr
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hr s₀)).mpr htr
  obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall (0 : E4)
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hE_sub : E ⊆ Metric.closedBall 0 R₁ :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hR₁_mem : ratio (0, ⟨R₁, hR₁_pos⟩) ∈ Dset := ⟨(0, ⟨R₁, hR₁_pos⟩), rfl⟩
  have hS_pos : 0 < sSup Dset := by
    have hμR_pos : 0 < (μ (Metric.closedBall 0 R₁)).toReal :=
      ENNReal.toReal_pos (hμ_pos.trans_le (measure_mono hE_sub)).ne' (measure_ne_top μ _)
    have hr_pos : 0 < ratio (0, ⟨R₁, hR₁_pos⟩) :=
      div_pos hμR_pos (Real.rpow_pos_of_pos hR₁_pos s₀)
    exact hr_pos.trans_le (le_csSup hD_bdd hR₁_mem)
  have hlt_sup : sSup Dset / (1 + η) < sSup Dset :=
    div_lt_self hS_pos (by linarith)
  obtain ⟨_, ⟨⟨x₀, r₀, hr₀⟩, rfl⟩, hopt⟩ := exists_lt_of_lt_csSup ⟨_, hR₁_mem⟩ hlt_sup
  dsimp only [ratio] at hopt
  have hμ₀_tr_pos : 0 < (μ (Metric.closedBall x₀ r₀)).toReal := by
    have h1 : 0 < (μ (Metric.closedBall x₀ r₀)).toReal / r₀ ^ s₀ :=
      (div_pos hS_pos (by linarith)).trans hopt
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hr₀ s₀)).mp h1
  let μ₀ : ℝ≥0∞ := μ (Metric.closedBall x₀ r₀)
  have hμ₀_ne0 : μ₀ ≠ 0 := fun h ↦ by simp [μ₀, h] at hμ₀_tr_pos
  have hμ₀_top : μ₀ ≠ ⊤ := measure_ne_top μ _
  let T : E4 → E4 := fun y ↦ r₀⁻¹ • (y - x₀)
  have hT_cont : Continuous T := (continuous_id.sub continuous_const).const_smul r₀⁻¹
  let K : Set E4 := T '' (E ∩ Metric.closedBall x₀ r₀)
  have hK_comp : IsCompact K :=
    (hE.inter_right Metric.isClosed_closedBall).image hT_cont
  have hK_sub : K ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨y, ⟨_, hyB⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr₀).mpr (by rw [mul_one]; exact Metric.mem_closedBall.mp hyB)
  have hK_back : ∀ z ∈ K, x₀ + r₀ • z ∈ E := by
    rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩
    dsimp only [T]
    rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
    exact hyE
  let ν : Measure E4 := μ₀⁻¹ • μ.restrict (Metric.closedBall x₀ r₀)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ₀_ne0 hμ₀_top
  let μ1 : Measure E4 := ν.map T
  have hμ1_prob : IsProbabilityMeasure μ1 := by
    refine ⟨?_⟩
    rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  have hμ1_compl : μ1 Kᶜ = 0 := by
    rw [Measure.map_apply hT_cont.measurable hK_comp.isClosed.measurableSet.compl]
    simp only [ν, smul_apply, Measure.restrict_apply
      (hK_comp.isClosed.measurableSet.compl.preimage hT_cont.measurable), smul_eq_mul]
    have hsub_compl : T ⁻¹' Kᶜ ∩ Metric.closedBall x₀ r₀ ⊆ Eᶜ := by
      rintro y ⟨hyK, hyB⟩ hyE
      exact hyK ⟨y, ⟨hyE, hyB⟩, rfl⟩
    rw [measure_mono_null hsub_compl hμ_compl, mul_zero]
  have hball_bound : ∀ z : E4, ∀ {r : ℝ}, 0 < r →
      (μ1 (Metric.closedBall z r)).toReal ≤ (1 + η) * r ^ s₀ := by
    intro z r hr
    have hpre : T ⁻¹' Metric.closedBall z r ⊆ Metric.closedBall (x₀ + r₀ • z) (r₀ * r) := by
      intro y hy
      rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : y - (x₀ + r₀ • z) = r₀ • (T y - z) := by
        dsimp only [T]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, sub_sub]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hr₀.le]
      exact mul_le_mul_of_nonneg_left hy hr₀.le
    have hμ1_le : μ1 (Metric.closedBall z r) ≤
        μ₀⁻¹ * μ (Metric.closedBall (x₀ + r₀ • z) (r₀ * r)) := by
      rw [Measure.map_apply hT_cont.measurable Metric.isClosed_closedBall.measurableSet]
      simp only [ν, smul_apply, Measure.restrict_apply
        (Metric.isClosed_closedBall.measurableSet.preimage hT_cont.measurable), smul_eq_mul]
      exact mul_le_mul_right (measure_mono (inter_subset_left.trans hpre)) _
    have htr_le := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμ₀_ne0) (measure_ne_top μ _)) hμ1_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at htr_le
    have hsup_le : (μ (Metric.closedBall (x₀ + r₀ • z) (r₀ * r))).toReal ≤
        sSup Dset * (r₀ * r) ^ s₀ := by
      have hmem : ratio (x₀ + r₀ • z, ⟨r₀ * r, mul_pos hr₀ hr⟩) ∈ Dset :=
        ⟨(x₀ + r₀ • z, ⟨r₀ * r, mul_pos hr₀ hr⟩), rfl⟩
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hr₀ hr) s₀)).mp (le_csSup hD_bdd hmem)
    refine htr_le.trans ((mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans ?_)
    rw [Real.mul_rpow hr₀.le hr.le]
    have hopt' : sSup Dset < (1 + η) * (μ₀.toReal / r₀ ^ s₀) :=
      (div_lt_iff₀' (by linarith)).mp hopt
    have hfac : μ₀.toReal⁻¹ * (sSup Dset * r₀ ^ s₀) ≤ 1 + η := by
      rw [inv_mul_le_iff₀ hμ₀_tr_pos]
      have h1 := mul_lt_mul_of_pos_right hopt' (Real.rpow_pos_of_pos hr₀ s₀)
      rw [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr₀ s₀).ne'] at h1
      linarith
    calc μ₀.toReal⁻¹ * (sSup Dset * (r₀ ^ s₀ * r ^ s₀))
        = (μ₀.toReal⁻¹ * (sSup Dset * r₀ ^ s₀)) * r ^ s₀ := by ring
      _ ≤ (1 + η) * r ^ s₀ := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hr.le _)
  have hμ1_frost : IsFrostmanMeasure μ1 (4 - 1 / 64) 2 ⊤ := by
    refine ⟨ENNReal.zero_lt_top, ENNReal.ofNat_ne_top, fun z r _ ↦ ?_⟩
    rcases le_or_gt 1 r with hr1 | hr1
    · calc μ1 (Metric.closedEBall z r)
          ≤ μ1 Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ 2 * r ^ (4 - 1 / 64 : ℝ) := by
            have hpow : (1 : ℝ≥0∞) ≤ r ^ (4 - 1 / 64 : ℝ) := by
              simpa using ENNReal.rpow_le_rpow hr1 (by norm_num : (0 : ℝ) ≤ 4 - 1 / 64)
            calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
              _ ≤ 2 * r ^ (4 - 1 / 64 : ℝ) := mul_le_mul' one_le_two hpow
    · rcases eq_or_ne r 0 with rfl | hr0
      · have h0 : μ1 (Metric.closedEBall z 0) = 0 := by
          rw [← nonpos_iff_eq_zero]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          rw [zero_add]
          have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 + η) * t ^ s₀))
              (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ ↦ (1 + η) * t ^ s₀) (𝓝[>] 0) (𝓝 0) := by
              have h0_pow : Tendsto (fun t : ℝ ↦ t ^ s₀) (𝓝[>] 0) (𝓝 0) := by
                simpa [Real.zero_rpow hs₀_pos.ne'] using
                  (Real.continuousAt_rpow_const 0 s₀ (Or.inr hs₀_pos.le)).tendsto.mono_left
                    nhdsWithin_le_nhds
              simpa using h0_pow.const_mul (1 + η)
            exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h1
          obtain ⟨t, ht_lt, ht_pos⟩ :=
            ((htend.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
          have hsub0 : Metric.closedEBall z 0 ⊆ Metric.closedBall z t := fun y hy ↦ by
            rw [Metric.mem_closedEBall, nonpos_iff_eq_zero, edist_eq_zero] at hy
            subst hy; exact Metric.mem_closedBall_self ht_pos.le
          calc μ1 (Metric.closedEBall z 0)
              ≤ μ1 (Metric.closedBall z t) := measure_mono hsub0
            _ = ENNReal.ofReal (μ1 (Metric.closedBall z t)).toReal :=
                (ENNReal.ofReal_toReal (measure_ne_top μ1 _)).symm
            _ ≤ ENNReal.ofReal ((1 + η) * t ^ s₀) :=
                ENNReal.ofReal_le_ofReal (hball_bound z ht_pos)
            _ ≤ ε := ht_lt.le
        rw [h0]
        exact zero_le
      · have hr_top : r ≠ ⊤ := (hr1.trans ENNReal.one_lt_top).ne
        let t : ℝ := r.toReal
        have ht_pos : 0 < t := ENNReal.toReal_pos hr0 hr_top
        have ht_le1 : t ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1.le
        have hcb : Metric.closedEBall z r = Metric.closedBall z t := by
          ext y
          simp only [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist]
          rw [← ENNReal.ofReal_toReal hr_top]
          exact ENNReal.ofReal_le_ofReal_iff ht_pos.le
        rw [hcb, ← ENNReal.ofReal_toReal (measure_ne_top μ1 _)]
        have htr_le : (μ1 (Metric.closedBall z t)).toReal ≤ 2 * t ^ (4 - 1 / 64 : ℝ) := by
          calc (μ1 (Metric.closedBall z t)).toReal
              ≤ (1 + η) * t ^ s₀ := hball_bound z ht_pos
            _ ≤ 2 * t ^ (4 - 1 / 64 : ℝ) :=
                mul_le_mul (by linarith)
                  (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hs₀_ge)
                  (Real.rpow_nonneg ht_pos.le _) zero_le_two
        refine (ENNReal.ofReal_le_ofReal htr_le).trans_eq ?_
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_rpow_of_pos ht_pos, ENNReal.ofReal_toReal hr_top]
  exact ⟨x₀, r₀, K, μ1, hr₀, hK_comp, hK_sub, hK_back, hμ1_prob, hμ1_compl, hμ1_frost,
    hball_bound⟩

private theorem iosevich_liu_base_four :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < (4 : ℝ) ∧
      ∀ E : Set E4, IsCompact E →
        ENNReal.ofReal s₀ < dimH E →
          ∃ t : ℝ, ContainsEquilateralTriangle E t := by
  let c_main : ℝ := 2⁻¹ ^ 5 * volUnitBall4⁻¹ ^ 2
  have hc_pos : 0 < c_main := by have := volUnitBall4_pos; positivity
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := high_freq_tail_norm_le
  have htend_M : Tendsto (fun x : ℝ ↦ 2 * (C_tail * x ^ (-(7 / 256 : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 256)).const_mul C_tail
      |>.const_mul 2
  obtain ⟨M, hM16, hM_small⟩ :=
    ((eventually_ge_atTop (16 : ℝ)).and
      (htend_M.eventually (gt_mem_nhds (by positivity : 0 < c_main / 4)))).exists
  have hM_pos : 0 < M := by linarith
  let δ_low : ℝ := (c_main / 4) / (6 * (volume.real (Metric.ball (0 : E4) M)) ^ 2 + 1)
  have hδ_low_pos : 0 < δ_low := by positivity
  have hcont0 : ContinuousAt (FourierTransform.fourier equilMollifierC) 0 :=
    continuous_fourier_equilMollifierC.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hcont0 δ_low hδ_low_pos
  have hcont_pow : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ 4) 0 := by fun_prop
  rw [Metric.continuousAt_iff] at hcont_pow
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcont_pow (1 / 2000) (by norm_num)
  let ρ : ℝ := min (1 / 8) (min (r₂ / 2) (r₁ / (4 * M)))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ 1 / 8 := min_le_left _ _
  have hρ_pow : (1 + ρ) ^ 4 ≤ 1 + 1 / 2000 := by
    have hlt : dist ρ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
      have hle : ρ ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hd := hr₂ hlt
    rw [Real.dist_eq] at hd
    have h1 : (1 + (0 : ℝ)) ^ 4 = 1 := by norm_num
    rw [h1] at hd
    linarith [(abs_lt.mp hd).2]
  have hρ_low : ∀ η : E4, ‖η‖ ≤ 2 * M * ρ →
      ‖FourierTransform.fourier equilMollifierC η - 1‖ ≤ δ_low := by
    intro η hη
    have hlt : dist η 0 < r₁ := by
      rw [dist_zero_right]
      have hle : ρ ≤ r₁ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
      have hprod : 2 * M * ρ ≤ r₁ / 2 := by
        calc 2 * M * ρ ≤ 2 * M * (r₁ / (4 * M)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = r₁ / 2 := by field_simp [hM_pos.ne']; ring
      linarith
    have hd := hr₁ hlt
    rw [dist_eq_norm, fourier_equilMollifierC_zero] at hd
    exact hd.le
  have hcont_rpow : ContinuousAt (fun t : ℝ ↦ ρ ^ (-t)) 0 :=
    (Real.continuousAt_const_rpow hρ_pos.ne').comp continuous_neg.continuousAt
  rw [Metric.continuousAt_iff] at hcont_rpow
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := hcont_rpow (1 / 5000) (by norm_num)
  let δ₄ : ℝ := min (1 / 128) (r₃ / 2)
  have hδ₄_pos : 0 < δ₄ := by positivity
  have hδ₄_lt : δ₄ < 1 / 64 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let η : ℝ := 1 / 5000
  have hη_pow : (1 + η) * ρ ^ (-δ₄) ≤ 1 + 1 / 2000 := by
    have hlt : dist δ₄ 0 < r₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₄_pos]
      have hle : δ₄ ≤ r₃ / 2 := min_le_right _ _
      linarith
    have hd := hr₃ hlt
    rw [Real.dist_eq, neg_zero, Real.rpow_zero] at hd
    have h1 : ρ ^ (-δ₄) ≤ 1 + 1 / 5000 := by linarith [(abs_lt.mp hd).2]
    calc (1 + η) * ρ ^ (-δ₄)
        ≤ (1 + 1 / 5000) * (1 + 1 / 5000) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num [η])
      _ ≤ 1 + 1 / 2000 := by norm_num
  let s₀ : ℝ := 4 - δ₄
  refine ⟨s₀, by dsimp [s₀]; linarith, by dsimp [s₀]; linarith, fun E hE hdim ↦ ?_⟩
  obtain ⟨x₀, r₀, K, μ1, hr₀, hK_comp, hK_sub, hK_back, hμ1_prob, hμ1_compl, hμ1_frost,
    hball_bound⟩ :=
    frostman_ball_renormalization (s₀ := s₀) (η := η) (by dsimp [s₀]; linarith)
      (by dsimp [s₀]; linarith) (by norm_num [η]) (by norm_num [η]) hE hdim
  have hK_supp_ball : μ1 (Metric.closedBall (0 : E4) 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub) hμ1_compl
  have hcoarse : c_main ≤ equilTrilinear (mollifyMeasure μ1 ρ) :=
    coarse_scale_trilinear_ge μ1 hK_supp_ball hρ_pos hρ_le hδ₄_pos (by norm_num [η])
      hρ_pow hη_pow (fun z ↦ hball_bound z hρ_pos)
  have hpos_all : ∀ {ε : ℝ}, 0 < ε → ε ≤ ρ →
      c_main / 2 ≤ equilTrilinear (mollifyMeasure μ1 ε) := by
    intro ε hε hερ
    let S_M : Set (E4 × E4) := Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M
    have hS_meas : MeasurableSet S_M := Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet
    have hdiff_int : (∫ p, equilFreqIntegrand μ1 ε p) - ∫ p, equilFreqIntegrand μ1 ρ p =
        (∫ p in S_M, (equilFreqIntegrand μ1 ε p - equilFreqIntegrand μ1 ρ p)) +
          (∫ p in S_Mᶜ, equilFreqIntegrand μ1 ε p) -
          (∫ p in S_Mᶜ, equilFreqIntegrand μ1 ρ p) := by
      have h1 : (∫ p, equilFreqIntegrand μ1 ε p) =
          (∫ p in S_M, equilFreqIntegrand μ1 ε p) + ∫ p in S_Mᶜ, equilFreqIntegrand μ1 ε p :=
        (integral_add_compl hS_meas (integrable_equilFreqIntegrand μ1 hε)).symm
      have h2 : (∫ p, equilFreqIntegrand μ1 ρ p) =
          (∫ p in S_M, equilFreqIntegrand μ1 ρ p) + ∫ p in S_Mᶜ, equilFreqIntegrand μ1 ρ p :=
        (integral_add_compl hS_meas (integrable_equilFreqIntegrand μ1 hρ_pos)).symm
      have h3 : ∫ p in S_M, (equilFreqIntegrand μ1 ε p - equilFreqIntegrand μ1 ρ p) =
          (∫ p in S_M, equilFreqIntegrand μ1 ε p) - ∫ p in S_M, equilFreqIntegrand μ1 ρ p :=
        integral_sub (integrable_equilFreqIntegrand μ1 hε).integrableOn
          (integrable_equilFreqIntegrand μ1 hρ_pos).integrableOn
      rw [h1, h2, h3]
      ring
    have hlow := low_freq_box_diff_le μ1 hε hερ hM_pos hδ_low_pos.le hρ_low
    have hlow_quarter : 6 * δ_low * (volume.real (Metric.ball (0 : E4) M)) ^ 2 ≤ c_main / 4 := by
      have hden_pos : 0 < 6 * (volume.real (Metric.ball (0 : E4) M)) ^ 2 + 1 := by positivity
      have hrew_q : 6 * δ_low * (volume.real (Metric.ball (0 : E4) M)) ^ 2 =
          (6 * (volume.real (Metric.ball (0 : E4) M)) ^ 2 * (c_main / 4)) /
            (6 * (volume.real (Metric.ball (0 : E4) M)) ^ 2 + 1) := by
        dsimp only [δ_low]; ring
      rw [hrew_q, div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg (volume.real (Metric.ball (0 : E4) M))]
    have hhi_ε := htail μ1 hμ1_frost hε hM16
    have hhi_ρ := htail μ1 hμ1_frost hρ_pos hM16
    have hnorm_tot : ‖(∫ p, equilFreqIntegrand μ1 ε p) - ∫ p, equilFreqIntegrand μ1 ρ p‖ ≤
        c_main / 2 := by
      rw [hdiff_int]
      refine ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
      linarith [hlow.trans hlow_quarter]
    have hre_diff : |equilTrilinear (mollifyMeasure μ1 ε) - equilTrilinear (mollifyMeasure μ1 ρ)| ≤
        c_main / 2 := by
      rw [equilTrilinear_eq_re_integral_fourier μ1 hε,
        equilTrilinear_eq_re_integral_fourier μ1 hρ_pos, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hnorm_tot
    linarith [(abs_le.mp hre_diff).1]
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + (Nat.ceil ρ⁻¹ : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_le : ∀ n, ε n ≤ ρ := fun n ↦ by
    refine inv_le_of_inv_le₀ hρ_pos ?_
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ρ⁻¹ ≤ (Nat.ceil ρ⁻¹ : ℝ) := Nat.le_ceil ρ⁻¹
      _ ≤ (n : ℝ) + (Nat.ceil ρ⁻¹ : ℝ) + 1 := by linarith
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hex_n : ∀ n : ℕ, ∃ (y₁ y₂ y₃ : E4) (t : ℝ),
      y₁ ∈ K ∧ y₂ ∈ K ∧ y₃ ∈ K ∧ t ∈ Icc (1 / 8 : ℝ) (1 / 4) ∧
      |dist y₁ y₂ - t| ≤ 2 * ε n ∧ |dist y₁ y₃ - t| ≤ 2 * ε n ∧
      |dist y₂ y₃ - t| ≤ 2 * ε n := by
    intro n
    have hT_pos : 0 < equilTrilinear (mollifyMeasure μ1 (ε n)) :=
      (half_pos hc_pos).trans_le (hpos_all (hε_pos n) (hε_le n))
    let f_n := mollifyMeasure μ1 (ε n)
    have hex_z : ∃ z : E4, 0 < ∫ uv, f_n (z + uv.1) * f_n (z + uv.2) * f_n z
        ∂equilConfigMeasure := by
      by_contra hno; push Not at hno
      linarith [show equilTrilinear f_n ≤ 0 from integral_nonpos hno]
    obtain ⟨z, hz_pos⟩ := hex_z
    have hz_loc : 0 < ∫ uv in equilLocus, f_n (z + uv.1) * f_n (z + uv.2) * f_n z
        ∂equilConfigMeasure := by
      have hrest : equilConfigMeasure.restrict equilLocus = equilConfigMeasure :=
        Measure.restrict_eq_self_of_ae_mem
          (by rw [ae_iff]; exact equilConfigMeasure_compl_equilLocus)
      rwa [hrest]
    have hex_uv : ∃ uv ∈ equilLocus, 0 < f_n (z + uv.1) * f_n (z + uv.2) * f_n z := by
      by_contra hno; push Not at hno
      have hm_loc : MeasurableSet equilLocus :=
        (isClosed_Icc.preimage (continuous_norm.comp continuous_snd)).measurableSet.inter
          ((isClosed_eq (continuous_norm.comp continuous_fst)
            (continuous_norm.comp continuous_snd)).measurableSet.inter
            (isClosed_eq (continuous_norm.comp (continuous_fst.sub continuous_snd))
              (continuous_norm.comp continuous_snd)).measurableSet)
      have hle0 : ∫ uv in equilLocus, f_n (z + uv.1) * f_n (z + uv.2) * f_n z
          ∂equilConfigMeasure ≤ 0 := by
        rw [← integral_indicator hm_loc]; refine integral_nonpos fun uv ↦ ?_
        by_cases huv : uv ∈ equilLocus
        · rw [Set.indicator_of_mem huv]; exact hno uv huv
        · rw [Set.indicator_of_notMem huv]; exact le_rfl
      linarith
    obtain ⟨⟨u, v⟩, ⟨ht_mem, huv1, huv2⟩, hprod_pos⟩ := hex_uv
    have hn1 := mollifyMeasure_nonneg μ1 (hε_pos n) (z + u)
    have hn2 := mollifyMeasure_nonneg μ1 (hε_pos n) (z + v)
    have hn3 := mollifyMeasure_nonneg μ1 (hε_pos n) z
    have hp1 : 0 < f_n (z + u) := lt_of_le_of_ne hn1 fun h0 ↦ by simp [← h0] at hprod_pos
    have hp2 : 0 < f_n (z + v) := lt_of_le_of_ne hn2 fun h0 ↦ by simp [← h0] at hprod_pos
    have hp3 : 0 < f_n z := lt_of_le_of_ne hn3 fun h0 ↦ by simp [← h0] at hprod_pos
    obtain ⟨y₁, hy₁K, hd₁⟩ := exists_mem_of_mollifyMeasure_pos hμ1_compl (hε_pos n) hp3
    obtain ⟨y₂, hy₂K, hd₂⟩ := exists_mem_of_mollifyMeasure_pos hμ1_compl (hε_pos n) hp1
    obtain ⟨y₃, hy₃K, hd₃⟩ := exists_mem_of_mollifyMeasure_pos hμ1_compl (hε_pos n) hp2
    have hadj : ∀ {a b q₁ q₂ : E4}, dist a q₁ < ε n → dist b q₂ < ε n → dist a b = ‖v‖ →
        |dist q₁ q₂ - ‖v‖| ≤ 2 * ε n := fun {a b q₁ q₂} h1 h2 hab ↦ by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [dist_triangle a q₁ b, dist_triangle q₁ q₂ b, dist_comm q₂ b]
      · linarith [dist_triangle q₁ a q₂, dist_triangle a b q₂, dist_comm q₁ a]
    exact ⟨y₁, y₂, y₃, ‖v‖, hy₁K, hy₂K, hy₃K, ht_mem,
      hadj hd₁ hd₂ (by simp [dist_eq_norm, huv1]),
      hadj hd₁ hd₃ (by simp [dist_eq_norm]),
      hadj hd₂ hd₃ (by rw [dist_eq_norm, add_sub_add_left_eq_sub, huv2])⟩
  choose y₁ y₂ y₃ t hy₁ hy₂ hy₃ ht hd12 hd13 hd23 using hex_n
  have hK_prod_comp : IsCompact (K ×ˢ (K ×ˢ (K ×ˢ Icc (1 / 8 : ℝ) (1 / 4)))) :=
    hK_comp.prod (hK_comp.prod (hK_comp.prod isCompact_Icc))
  obtain ⟨⟨p₁, p₂, p₃, t₀⟩, ⟨hp₁K, hp₂K, hp₃K, ht₀_mem⟩, φ, hφ_mono, hφ_tend⟩ :=
    hK_prod_comp.tendsto_subseq (x := fun n ↦ (y₁ n, y₂ n, y₃ n, t n))
      (fun n ↦ ⟨hy₁ n, hy₂ n, hy₃ n, ht n⟩)
  have ht₁ := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have ht₂ := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have ht₃ := (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
    hφ_tend
  have htt := (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
    hφ_tend
  have hε_sub : Tendsto (fun k ↦ 2 * ε (φ k)) atTop (𝓝 0) := by
    simpa using (hε_tend.comp hφ_mono.tendsto_atTop).const_mul 2
  have hdist_lim : ∀ {a b : ℕ → E4} {pa pb : E4},
      Tendsto a atTop (𝓝 pa) → Tendsto b atTop (𝓝 pb) →
      (∀ k, |dist (a k) (b k) - t (φ k)| ≤ 2 * ε (φ k)) → dist pa pb = t₀ :=
    fun ha hb hbound ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto (((ha.dist hb).sub htt).abs) hε_sub (Eventually.of_forall hbound)))
  have h12_eq : dist p₁ p₂ = t₀ := hdist_lim ht₁ ht₂ (fun k ↦ hd12 (φ k))
  have h13_eq : dist p₁ p₃ = t₀ := hdist_lim ht₁ ht₃ (fun k ↦ hd13 (φ k))
  have h23_eq : dist p₂ p₃ = t₀ := hdist_lim ht₂ ht₃ (fun k ↦ hd23 (φ k))
  refine ⟨r₀ * t₀, containsEquilateralTriangle_iff.mpr
    ⟨mul_pos hr₀ (by linarith [ht₀_mem.1]), x₀ + r₀ • p₁, hK_back p₁ hp₁K,
      x₀ + r₀ • p₂, hK_back p₂ hp₂K, x₀ + r₀ • p₃, hK_back p₃ hp₃K, ?_, ?_, ?_⟩⟩
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le,
      ← dist_eq_norm, h12_eq]
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le,
      ← dist_eq_norm, h23_eq]
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le,
      ← dist_eq_norm, h13_eq]

/-! ### Marstrand orthogonal hyperplane slicing dimension step $d \to d + 1$ -/

private lemma ennreal_le_div_of_mul_le {M B : ℝ} {x : ℝ≥0∞} (hM : 0 < M)
    (h : ENNReal.ofReal M * x ≤ ENNReal.ofReal B) : x ≤ ENNReal.ofReal (B / M) := by
  have hinv := mul_le_mul_right h (ENNReal.ofReal M)⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_inv_of_pos hM, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)] at hinv
  exact hinv.trans_eq (by rw [inv_mul_eq_div])

private lemma ballHausdorffContent_ne_zero_of_open_rieszEnergy {Y : Type*} [MetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {β c₀ B : ℝ}
    (hβ : 0 < β) (hc₀ : 0 < c₀) (hB : 0 < B) {S : Set Y}
    (hopen : ∀ V : Set Y, IsOpen V → S ⊆ V →
      ∃ ν : Measure Y, IsFiniteMeasure ν ∧ ν Vᶜ = 0 ∧
        ENNReal.ofReal c₀ ≤ ν Set.univ ∧ rieszEnergy β ν ≤ ENNReal.ofReal B) :
    ballHausdorffContent β S ≠ 0 := by
  have hpos_const : 0 < ENNReal.ofReal (c₀ ^ 2 / (2 ^ (β + 2) * B)) :=
    ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_pos hc₀) (mul_pos (Real.rpow_pos_of_pos two_pos _) hB))
  refine (hpos_const.trans_le ?_).ne'
  rw [ballHausdorffContent_def]
  refine le_iInf₂ fun c hcov ↦ ?_
  let V : Set Y := ⋃ i : ℕ, Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2
  have hV_open : IsOpen V := isOpen_iUnion fun i ↦ by cases c i <;> simp [Metric.isOpen_ball]
  obtain ⟨ν, hν_fin, hν_Vc, hν_univ, hν_riesz⟩ := hopen V hV_open hcov
  let M : ℝ := 2 * B / c₀
  have hM_pos : 0 < M := by positivity
  let pot : Y → ℝ≥0∞ := rieszPotentialMeasure β ν
  have hpot_meas : Measurable pot := measurable_rieszPotentialMeasure β ν
  let G : Set Y := {x : Y | pot x ≤ ENNReal.ofReal M}
  have hG_meas : MeasurableSet G := measurableSet_le hpot_meas measurable_const
  have hGc_le : ν Gᶜ ≤ ENNReal.ofReal (c₀ / 2) := by
    have hmul : ENNReal.ofReal M * ν Gᶜ ≤ ENNReal.ofReal B :=
      (by rw [setLIntegral_const, mul_comm] :
        ENNReal.ofReal M * ν Gᶜ = ∫⁻ _x in Gᶜ, ENNReal.ofReal M ∂ν).trans_le
        ((setLIntegral_mono' hG_meas.compl fun x hx ↦ le_of_not_ge hx).trans
          ((setLIntegral_le_lintegral _ _).trans (rieszEnergy_def β ν ▸ hν_riesz)))
    refine (ennreal_le_div_of_mul_le hM_pos hmul).trans_eq ?_
    congr 1; dsimp [M]; field_simp [hc₀.ne', hB.ne']
  have hGV_ge : ENNReal.ofReal (c₀ / 2) ≤ ν (G ∩ V) := by
    have hcov_univ : Set.univ ⊆ G ∩ V ∪ Gᶜ ∪ Vᶜ := fun x _ ↦ by
      by_cases hxG : x ∈ G
      · by_cases hxV : x ∈ V
        · exact Or.inl (Or.inl ⟨hxG, hxV⟩)
        · exact Or.inr hxV
      · exact Or.inl (Or.inr hxG)
    have huniv_le : ENNReal.ofReal c₀ ≤ ν (G ∩ V) + ENNReal.ofReal (c₀ / 2) :=
      hν_univ.trans ((measure_mono hcov_univ).trans
        (((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)).trans
          (by rw [hν_Vc, add_zero]; exact add_le_add_right hGc_le _)))
    rw [show ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]] at huniv_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp huniv_le
  have hball_i : ∀ i : ℕ,
      ν (G ∩ Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2) ≤
        ENNReal.ofReal (M * 2 ^ β) * Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ β := fun i ↦ by
    cases c i with
    | none => simp
    | some p =>
      rcases p with ⟨z, r⟩; dsimp only [Option.elim_some]
      by_cases hne : (G ∩ Metric.ball z (r : ℝ)).Nonempty
      · obtain ⟨x₀, hx₀G, hx₀B⟩ := hne
        have hr_pos : (0 : ℝ) < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hx₀B)
        have h2r_pos : 0 < ENNReal.ofReal (2 * (r : ℝ)) ^ β :=
          ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
        have h2r_top : ENNReal.ofReal (2 * (r : ℝ)) ^ β ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hβ.le ENNReal.ofReal_ne_top
        have hpot_lo : (ENNReal.ofReal (2 * (r : ℝ)) ^ β)⁻¹ * ν (Metric.ball z (r : ℝ)) ≤
            ENNReal.ofReal M := by
          calc (ENNReal.ofReal (2 * (r : ℝ)) ^ β)⁻¹ * ν (Metric.ball z (r : ℝ))
              = ∫⁻ _w in Metric.ball z (r : ℝ), (ENNReal.ofReal (2 * (r : ℝ)) ^ β)⁻¹ ∂ν := by
                rw [setLIntegral_const, mul_comm]
            _ ≤ ∫⁻ w in Metric.ball z (r : ℝ), edist x₀ w ^ (-β) ∂ν := by
                refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
                have hd : edist x₀ w ≤ ENNReal.ofReal (2 * (r : ℝ)) := by
                  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by
                    linarith [Metric.mem_ball.mp hx₀B, Metric.mem_ball.mp hw,
                      dist_triangle x₀ z w, dist_comm z w])
                rw [ENNReal.rpow_neg]
                exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hd hβ.le)
            _ ≤ pot x₀ := by
                dsimp only [pot]; rw [rieszPotentialMeasure_def]
                exact setLIntegral_le_lintegral _ _
            _ ≤ ENNReal.ofReal M := hx₀G
        have hmul := mul_le_mul_right hpot_lo (ENNReal.ofReal (2 * (r : ℝ)) ^ β)
        rw [← mul_assoc, ENNReal.mul_inv_cancel h2r_pos.ne' h2r_top, one_mul] at hmul
        refine (measure_mono inter_subset_right).trans (hmul.trans_eq ?_)
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal,
          ENNReal.mul_rpow_of_nonneg _ _ hβ.le, ENNReal.ofReal_rpow_of_pos two_pos,
          ENNReal.ofReal_mul hM_pos.le]
        ring
      · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
  have hsum : ENNReal.ofReal (c₀ / 2) ≤
      ENNReal.ofReal (M * 2 ^ β) * ∑' i, Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ β := by
    calc ENNReal.ofReal (c₀ / 2)
        ≤ ν (G ∩ V) := hGV_ge
      _ = ν (⋃ i, G ∩ Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2) := by
          dsimp only [V]; rw [inter_iUnion]
      _ ≤ ∑' i, ν (G ∩ Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal (M * 2 ^ β) * Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ β :=
          tsum_le_tsum hball_i
      _ = ENNReal.ofReal (M * 2 ^ β) * ∑' i, Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ β :=
          ENNReal.tsum_mul_left
  have hK_pos : 0 < M * 2 ^ β := mul_pos hM_pos (Real.rpow_pos_of_pos two_pos β)
  have hinv := mul_le_mul_right hsum (ENNReal.ofReal (M * 2 ^ β))⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne'
    ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_inv_of_pos hK_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le)] at hinv
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hinv
  rw [show (2 : ℝ) ^ (β + 2) = 2 ^ β * 4 by
    rw [show β + 2 = β + 1 + 1 by ring, Real.rpow_add_one two_pos.ne',
      Real.rpow_add_one two_pos.ne']; ring]
  dsimp [M]
  have h2b_ne : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos two_pos β).ne'
  field_simp [hc₀.ne', hB.ne', h2b_ne]; ring

private def slabSet {m : ℕ} (δ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | |⟪x, (q.1 : EuclideanSpace ℝ (Fin m))⟫_ℝ - q.2| < δ}

private def slabMeas {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) (δ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (ENNReal.ofReal (2 * δ))⁻¹ • μ.restrict (slabSet δ q)

private lemma slab_moments_and_energy_le {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))) [IsProbabilityMeasure μ] :
    ∃ C_sph : ℝ, 0 < C_sph ∧
      ∀ {δ : ℝ}, 0 < δ →
        let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        (Measurable fun q ↦ slabMeas μ δ q Set.univ) ∧
        (∫⁻ q, slabMeas μ δ q Set.univ ∂(σ.prod volume) = 1) ∧
        (∀ {s : ℝ}, 0 ≤ s →
          (Measurable fun q ↦ rieszEnergy s (slabMeas μ δ q)) ∧
          ∫⁻ q, rieszEnergy s (slabMeas μ δ q) ∂(σ.prod volume) ≤
            ENNReal.ofReal C_sph * rieszEnergy (s + 1) μ) := by
  let Ed1 := EuclideanSpace ℝ (Fin (d + 1))
  let S_sph := Metric.sphere (0 : Ed1) 1
  have : Nontrivial Ed1 := inferInstance
  obtain ⟨C_sph, hC_pos, hanti⟩ := uniformSphereMeasure_abs_inner_lt_le (E := Ed1)
    (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨C_sph, hC_pos, fun {δ} hδ ↦ ?_⟩
  let σ : Measure S_sph := TauCeti.Probability.uniformSphereMeasure Ed1
  have : IsProbabilityMeasure σ := inferInstance
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * δ))⁻¹
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_mul : c * ENNReal.ofReal (2 * δ) = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  let U_pair : Set ((S_sph × ℝ) × Ed1) := {p | |⟪p.2, (p.1.1 : Ed1)⟫_ℝ - p.1.2| < δ}
  have hU_open : IsOpen U_pair := isOpen_lt
    (((continuous_snd.inner (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).sub
      (continuous_snd.comp continuous_fst)).abs) continuous_const
  let ind : (S_sph × ℝ) × Ed1 → ℝ≥0∞ := U_pair.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator hU_open.measurableSet
  have hslab_open : ∀ q : S_sph × ℝ, IsOpen (slabSet δ q) := fun q ↦
    isOpen_lt (((continuous_id.inner continuous_const).sub continuous_const).abs) continuous_const
  have hind_y : ∀ (u : S_sph) (x : Ed1),
      ∫⁻ y : ℝ, ind ((u, y), x) = ENNReal.ofReal (2 * δ) := fun u x ↦ by
    have hset : {y : ℝ | |⟪x, (u : Ed1)⟫_ℝ - y| < δ} =
        Ioo (⟪x, (u : Ed1)⟫_ℝ - δ) (⟪x, (u : Ed1)⟫_ℝ + δ) := by
      ext y; simp only [mem_ofPred_eq, mem_Ioo, abs_sub_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hcongr : (fun y : ℝ ↦ ind ((u, y), x)) =
        (Ioo (⟪x, (u : Ed1)⟫_ℝ - δ) (⟪x, (u : Ed1)⟫_ℝ + δ)).indicator 1 := by
      ext y; dsimp only [ind, U_pair]
      by_cases hy : y ∈ Ioo (⟪x, (u : Ed1)⟫_ℝ - δ) (⟪x, (u : Ed1)⟫_ℝ + δ)
      · have h1 : |⟪x, (u : Ed1)⟫_ℝ - y| < δ := by
          rw [← mem_ofPred_eq (p := fun y ↦ |⟪x, (u : Ed1)⟫_ℝ - y| < δ), hset]; exact hy
        simp [Set.indicator_of_mem hy, h1]
      · have h1 : ¬ |⟪x, (u : Ed1)⟫_ℝ - y| < δ := fun h ↦ hy (by rw [← hset]; exact h)
        simp [Set.indicator_of_notMem hy, h1]
    rw [hcongr, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]; congr 1; ring
  have hind_q : ∀ x : Ed1, ∫⁻ q, ind (q, x) ∂(σ.prod volume) = ENNReal.ofReal (2 * δ) := fun x ↦ by
    let gx : S_sph × ℝ → ℝ≥0∞ := fun q ↦ ind (q, x)
    have hgx : Measurable gx := hind_meas.comp (measurable_id.prodMk measurable_const)
    rw [show (fun q ↦ ind (q, x)) = gx from rfl, lintegral_prod gx hgx.aemeasurable]
    simp_rw [gx, hind_y]; simp
  have hM_eq : ∀ q : S_sph × ℝ, slabMeas μ δ q Set.univ = c * ∫⁻ x, ind (q, x) ∂μ := fun q ↦ by
    rw [slabMeas, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]; congr 1
    exact (lintegral_indicator_one (hslab_open q).measurableSet).symm
  have hM_meas : Measurable fun q ↦ slabMeas μ δ q Set.univ :=
    (funext hM_eq) ▸ hind_meas.lintegral_prod_right'.const_mul c
  have hM_int : ∫⁻ q, slabMeas μ δ q Set.univ ∂(σ.prod volume) = 1 := by
    simp_rw [hM_eq]
    rw [lintegral_const_mul c hind_meas.lintegral_prod_right',
      lintegral_lintegral_swap (f := fun q x ↦ ind (q, x)) hind_meas.aemeasurable]
    simp_rw [hind_q]; rw [lintegral_const, measure_univ, mul_one, hc_mul]
  refine ⟨hM_meas, hM_int, fun {s} hs ↦ ?_⟩
  let K_s : (S_sph × ℝ) × (Ed1 × Ed1) → ℝ≥0∞ :=
    fun r ↦ edist r.2.1 r.2.2 ^ (-s) * ind (r.1, r.2.1) * ind (r.1, r.2.2)
  have hKs_meas : Measurable K_s :=
    ((((ENNReal.continuous_rpow_const (y := -s)).measurable.comp
      (continuous_edist.comp continuous_snd).measurable).mul
      (hind_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (hind_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hR_eq : ∀ q : S_sph × ℝ,
      rieszEnergy s (slabMeas μ δ q) = (c * c) * ∫⁻ xw, K_s (q, xw) ∂(μ.prod μ) := fun q ↦ by
    rw [slabMeas, rieszEnergy_smul_of_ne_top s hc_top, sq, rieszEnergy_restrict_eq_setLIntegral]
    congr 1
    let gq : Ed1 × Ed1 → ℝ≥0∞ := fun xw ↦ K_s (q, xw)
    have hgq : Measurable gq := hKs_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod gq hgq.aemeasurable, ← lintegral_indicator (hslab_open q).measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ slabSet δ q
    · have h1 : ind (q, x) = 1 := Set.indicator_of_mem hx 1
      rw [Set.indicator_of_mem hx, ← lintegral_indicator (hslab_open q).measurableSet]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w ∈ slabSet δ q
      · have h2 : ind (q, w) = 1 := Set.indicator_of_mem hw 1
        rw [Set.indicator_of_mem hw]; dsimp only [gq, K_s]; rw [h1, h2, mul_one, mul_one]
      · have h2 : ind (q, w) = 0 := Set.indicator_of_notMem hw 1
        rw [Set.indicator_of_notMem hw]; dsimp only [gq, K_s]; rw [h2, mul_zero]
    · have h1 : ind (q, x) = 0 := Set.indicator_of_notMem hx 1
      rw [Set.indicator_of_notMem hx]
      dsimp only [gq, K_s]; simp_rw [h1, mul_zero, zero_mul, lintegral_zero]
  have hR_meas : Measurable fun q ↦ rieszEnergy s (slabMeas μ δ q) :=
    (funext hR_eq) ▸ hKs_meas.lintegral_prod_right'.const_mul (c * c)
  have hpair_le : ∀ x w : Ed1,
      ∫⁻ q, ind (q, x) * ind (q, w) ∂(σ.prod volume) ≤
        ENNReal.ofReal (2 * δ) *
          (ENNReal.ofReal C_sph * ENNReal.ofReal (2 * δ) * (edist x w)⁻¹) := fun x w ↦ by
    let hp : S_sph × ℝ → ℝ≥0∞ := fun q ↦ ind (q, x) * ind (q, w)
    have hhp : Measurable hp :=
      (hind_meas.comp (measurable_id.prodMk measurable_const)).mul
        (hind_meas.comp (measurable_id.prodMk measurable_const))
    let cap : Set S_sph := {u : S_sph | |⟪x - w, (u : Ed1)⟫_ℝ| < 2 * δ}
    have hcap_meas : MeasurableSet cap :=
      (isOpen_lt (continuous_const.inner continuous_subtype_val).abs continuous_const).measurableSet
    have hinner_u : ∀ u : S_sph,
        ∫⁻ y : ℝ, hp (u, y) ≤ cap.indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) u := fun u ↦ by
      by_cases hu : u ∈ cap
      · rw [Set.indicator_of_mem hu, ← hind_y u x]
        exact lintegral_mono fun y ↦ mul_le_of_le_one_right zero_le (Set.indicator_le_self _ _ _)
      · rw [Set.indicator_of_notMem hu]
        have hzero : ∀ y : ℝ, hp (u, y) = 0 := fun y ↦ by
          dsimp only [hp, ind]
          by_cases hx1 : |⟪x, (u : Ed1)⟫_ℝ - y| < δ
          · have hw1 : ((u, y), w) ∉ U_pair := fun hw1_mem ↦ hu (by
              have hw1' : |⟪w, (u : Ed1)⟫_ℝ - y| < δ := hw1_mem
              rw [abs_lt] at hx1 hw1'
              change |⟪x - w, (u : Ed1)⟫_ℝ| < 2 * δ
              rw [show ⟪x - w, (u : Ed1)⟫_ℝ = (⟪x, (u : Ed1)⟫_ℝ - y) - (⟪w, (u : Ed1)⟫_ℝ - y) by
                rw [inner_sub_left]; ring]
              exact abs_lt.mpr ⟨by linarith, by linarith⟩)
            rw [Set.indicator_of_notMem hw1 1, mul_zero]
          · have hx1' : ((u, y), x) ∉ U_pair := hx1
            rw [Set.indicator_of_notMem hx1' 1, zero_mul]
        simp_rw [hzero, lintegral_zero]; exact le_rfl
    rw [lintegral_prod hp hhp.aemeasurable]
    calc ∫⁻ u : S_sph, ∫⁻ y : ℝ, hp (u, y) ∂volume ∂σ
        ≤ ∫⁻ u : S_sph, cap.indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) u ∂σ :=
          lintegral_mono hinner_u
      _ = ENNReal.ofReal (2 * δ) * σ cap := by
          rw [lintegral_indicator hcap_meas, setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal (2 * δ) *
            (ENNReal.ofReal C_sph * ENNReal.ofReal (2 * δ) * (edist x w)⁻¹) := by
          rw [edist_dist, dist_eq_norm]
          exact mul_le_mul_right (hanti (x - w) (2 * δ) (by positivity)) _
  refine ⟨hR_meas, ?_⟩
  simp_rw [hR_eq]
  rw [lintegral_const_mul (c * c) hKs_meas.lintegral_prod_right',
    lintegral_lintegral_swap (f := fun q xw ↦ K_s (q, xw)) hKs_meas.aemeasurable]
  calc (c * c) * ∫⁻ xw : Ed1 × Ed1, (∫⁻ q, K_s (q, xw) ∂(σ.prod volume)) ∂(μ.prod μ)
      ≤ (c * c) * ∫⁻ xw : Ed1 × Ed1, edist xw.1 xw.2 ^ (-s) *
          (ENNReal.ofReal (2 * δ) *
            (ENNReal.ofReal C_sph * ENNReal.ofReal (2 * δ) * (edist xw.1 xw.2)⁻¹)) ∂(μ.prod μ) := by
        refine mul_le_mul_right (lintegral_mono fun xw ↦ ?_) _
        have hK_rew : ∀ q, K_s (q, xw) =
            edist xw.1 xw.2 ^ (-s) * (ind (q, xw.1) * ind (q, xw.2)) := fun _ ↦ mul_assoc _ _ _
        simp_rw [hK_rew]
        have hm_qw : Measurable (fun q : S_sph × ℝ ↦ ind (q, xw.1) * ind (q, xw.2)) :=
          (hind_meas.comp (measurable_id.prodMk measurable_const)).mul
            (hind_meas.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_const_mul _ hm_qw]
        exact mul_le_mul_right (hpair_le xw.1 xw.2) _
    _ = ∫⁻ xw : Ed1 × Ed1, ENNReal.ofReal C_sph * edist xw.1 xw.2 ^ (-(s + 1)) ∂(μ.prod μ) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc_top hc_top)]
        refine lintegral_congr fun xw ↦ ?_
        have h_rpow : edist xw.1 xw.2 ^ (-s) * (edist xw.1 xw.2)⁻¹ =
            edist xw.1 xw.2 ^ (-(s + 1)) := by
          rcases eq_or_ne (edist xw.1 xw.2) 0 with h0 | hne0
          · rw [h0]
            rcases eq_or_lt_of_le hs with rfl | hs_pos
            · simp
            · rw [ENNReal.zero_rpow_of_neg (by linarith), ENNReal.inv_zero, ENNReal.top_mul_top,
                ENNReal.zero_rpow_of_neg (by linarith)]
          · rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add (-s) (-1) hne0 (edist_ne_top _ _)]
            congr 1; ring
        calc (c * c) * (edist xw.1 xw.2 ^ (-s) * (ENNReal.ofReal (2 * δ) *
                (ENNReal.ofReal C_sph * ENNReal.ofReal (2 * δ) * (edist xw.1 xw.2)⁻¹)))
            = (c * ENNReal.ofReal (2 * δ)) * (c * ENNReal.ofReal (2 * δ)) *
                ENNReal.ofReal C_sph * (edist xw.1 xw.2 ^ (-s) * (edist xw.1 xw.2)⁻¹) := by ring
          _ = ENNReal.ofReal C_sph * edist xw.1 xw.2 ^ (-(s + 1)) := by
                rw [hc_mul, one_mul, one_mul, h_rpow]
    _ = ENNReal.ofReal C_sph * rieszEnergy (s + 1) μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rieszEnergy_eq_lintegral_prod]

private lemma exists_frequent_good_slab {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))) [IsProbabilityMeasure μ]
    {R β : ℝ} (hR : 1 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) (hβ : 0 < β)
    (hI₁ : rieszEnergy 1 μ < ⊤) (hIβ : rieszEnergy (β + 1) μ < ⊤) :
    ∃ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × ℝ) (c₀ B : ℝ),
      0 < c₀ ∧ 0 < B ∧
      ∀ N : ℕ, ∃ k ≥ N,
        ENNReal.ofReal c₀ ≤ slabMeas μ ((k + 1 : ℝ)⁻¹) q Set.univ ∧
        rieszEnergy β (slabMeas μ ((k + 1 : ℝ)⁻¹) q) ≤ ENNReal.ofReal B := by
  let Ed1 := EuclideanSpace ℝ (Fin (d + 1))
  let S_sph := Metric.sphere (0 : Ed1) 1
  have : Nontrivial Ed1 := inferInstance
  let σ : Measure S_sph := TauCeti.Probability.uniformSphereMeasure Ed1
  have : IsProbabilityMeasure σ := inferInstance
  let μ_prod := σ.prod (volume : Measure ℝ)
  obtain ⟨C_sph, hC_pos, hmom⟩ := slab_moments_and_energy_le hd μ
  let K₁ : ℝ := C_sph * (rieszEnergy 1 μ).toReal + 1
  let Kβ : ℝ := C_sph * (rieszEnergy (β + 1) μ).toReal + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hKβ_pos : 0 < Kβ := by positivity
  let V_Ω : ℝ := 2 * (R + 1)
  have hV_pos : 0 < V_Ω := by positivity
  let Ω : Set (S_sph × ℝ) := Set.univ ×ˢ Icc (-(R + 1)) (R + 1)
  have hΩ_meas : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Icc
  have hΩ_vol : μ_prod Ω = ENNReal.ofReal V_Ω := by
    rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]; congr 1; dsimp [V_Ω]; ring
  let c₀ : ℝ := 1 / (2 * V_Ω)
  have hc₀_pos : 0 < c₀ := by positivity
  let B : ℝ := 32 * K₁ * Kβ
  have hB_pos : 0 < B := by positivity
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_le1 : ∀ k, δ k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let G : ℕ → Set (S_sph × ℝ) := fun k ↦
    {q ∈ Ω | ENNReal.ofReal c₀ ≤ slabMeas μ (δ k) q Set.univ ∧
      rieszEnergy β (slabMeas μ (δ k) q) ≤ ENNReal.ofReal B}
  have hG_info : ∀ k : ℕ, MeasurableSet (G k) ∧ ENNReal.ofReal (1 / (32 * K₁)) ≤ μ_prod (G k) := by
    intro k
    obtain ⟨hM_meas, hM_int, hR_all⟩ := hmom (hδ_pos k)
    obtain ⟨hR0_meas, hR0_int⟩ := hR_all le_rfl
    obtain ⟨hRβ_meas, hRβ_int⟩ := hR_all hβ.le
    have hM2_le : ∫⁻ q, (slabMeas μ (δ k) q Set.univ) ^ 2 ∂μ_prod ≤ ENNReal.ofReal K₁ := by
      simp_rw [← rieszEnergy_zero_exp]
      refine hR0_int.trans ?_
      rw [zero_add, ← ENNReal.ofReal_toReal hI₁.ne, ← ENNReal.ofReal_mul hC_pos.le]
      exact ENNReal.ofReal_le_ofReal (by dsimp [K₁]; linarith)
    have hRβ_le : ∫⁻ q, rieszEnergy β (slabMeas μ (δ k) q) ∂μ_prod ≤ ENNReal.ofReal Kβ := by
      refine hRβ_int.trans ?_
      rw [← ENNReal.ofReal_toReal hIβ.ne, ← ENNReal.ofReal_mul hC_pos.le]
      exact ENNReal.ofReal_le_ofReal (by dsimp [Kβ]; linarith)
    refine ⟨hΩ_meas.inter ((measurableSet_le measurable_const hM_meas).inter
      (measurableSet_le hRβ_meas measurable_const)), ?_⟩
    have hout_zero : ∀ q ∉ Ω, slabMeas μ (δ k) q Set.univ = 0 := fun ⟨u, y⟩ hq ↦ by
      have hy_not : y ∉ Icc (-(R + 1)) (R + 1) := fun hy ↦ hq ⟨trivial, hy⟩
      rw [slabMeas, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      have hsub : slabSet (δ k) (u, y) ⊆ (Metric.closedBall (0 : Ed1) R)ᶜ := fun x hx hxB ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hxB
        have hin : |⟪x, (u : Ed1)⟫_ℝ| ≤ R := (abs_real_inner_le_norm x u.1).trans
          (by rw [norm_eq_of_mem_sphere u, mul_one]; exact hxB)
        have hlt : |⟪x, (u : Ed1)⟫_ℝ - y| < 1 := lt_of_lt_of_le hx (hδ_le1 k)
        rw [abs_le] at hin; rw [abs_lt] at hlt
        exact hy_not ⟨by linarith, by linarith⟩
      rw [measure_mono_null hsub hsupp, mul_zero]
    let A : Set (S_sph × ℝ) := {q ∈ Ω | ENNReal.ofReal c₀ ≤ slabMeas μ (δ k) q Set.univ}
    have hA_meas : MeasurableSet A := hΩ_meas.inter (measurableSet_le measurable_const hM_meas)
    have hAc_int : ∫⁻ q in Aᶜ, slabMeas μ (δ k) q Set.univ ∂μ_prod ≤ ENNReal.ofReal (1 / 2) := by
      have hle_ind : ∀ q ∈ Aᶜ,
          slabMeas μ (δ k) q Set.univ ≤ Ω.indicator (fun _ ↦ ENNReal.ofReal c₀) q := fun q hq ↦ by
        by_cases hqΩ : q ∈ Ω
        · rw [Set.indicator_of_mem hqΩ]; exact le_of_not_ge fun hge ↦ hq ⟨hqΩ, hge⟩
        · rw [Set.indicator_of_notMem hqΩ, hout_zero q hqΩ]
      calc ∫⁻ q in Aᶜ, slabMeas μ (δ k) q Set.univ ∂μ_prod
          ≤ ∫⁻ q, Ω.indicator (fun _ ↦ ENNReal.ofReal c₀) q ∂μ_prod :=
            (setLIntegral_mono' hA_meas.compl hle_ind).trans (setLIntegral_le_lintegral _ _)
        _ = ENNReal.ofReal (1 / 2) := by
            rw [lintegral_indicator hΩ_meas, setLIntegral_const, mul_comm, hΩ_vol,
              ← ENNReal.ofReal_mul hV_pos.le]
            congr 1; dsimp [c₀]; field_simp [hV_pos.ne']
    have hA_int : ENNReal.ofReal (1 / 2) ≤ ∫⁻ q in A, slabMeas μ (δ k) q Set.univ ∂μ_prod := by
      have htot :=
        (lintegral_add_compl (μ := μ_prod) (fun q ↦ slabMeas μ (δ k) q Set.univ) hA_meas).symm
      rw [hM_int] at htot
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
        (by rw [← h1, htot]; exact add_le_add_right hAc_int _)
    have hA_amgm : ∫⁻ q in A, slabMeas μ (δ k) q Set.univ ∂μ_prod ≤
        ENNReal.ofReal (4 * K₁) * μ_prod A + ENNReal.ofReal (1 / 4) := by
      have hpt_amgm : ∀ q : S_sph × ℝ, slabMeas μ (δ k) q Set.univ ≤
          ENNReal.ofReal (4 * K₁) + ENNReal.ofReal ((4 * K₁)⁻¹) *
            (slabMeas μ (δ k) q Set.univ) ^ 2 := fun q ↦ by
        rcases eq_or_ne (slabMeas μ (δ k) q Set.univ) ⊤ with htop | hfin
        · rw [htop, sq, ENNReal.top_mul_top,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
          exact le_add_self
        · rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set r := (slabMeas μ (δ k) q Set.univ).toReal
          have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
          have hprod : (4 * K₁) * (4 * K₁ + (4 * K₁)⁻¹ * r ^ 2) = (4 * K₁) ^ 2 + r ^ 2 := by
            rw [mul_add, ← sq, mul_inv_cancel_left₀ (by positivity) (r ^ 2)]
          have h3 : 2 * r ≤ 4 * K₁ + (4 * K₁)⁻¹ * r ^ 2 :=
            le_of_mul_le_mul_left (a := 4 * K₁)
              (by nlinarith [sq_nonneg (r - 4 * K₁), hprod]) (by positivity)
          linarith
      let m_sq : S_sph × ℝ → ℝ≥0∞ :=
        fun q ↦ ENNReal.ofReal ((4 * K₁)⁻¹) * (slabMeas μ (δ k) q Set.univ) ^ 2
      calc ∫⁻ q in A, slabMeas μ (δ k) q Set.univ ∂μ_prod
          ≤ (∫⁻ _q in A, ENNReal.ofReal (4 * K₁) ∂μ_prod) + ∫⁻ q in A, m_sq q ∂μ_prod :=
            (setLIntegral_mono' hA_meas fun q _ ↦ hpt_amgm q).trans_eq
              (lintegral_add_left measurable_const _)
        _ ≤ ENNReal.ofReal (4 * K₁) * μ_prod A +
              ENNReal.ofReal ((4 * K₁)⁻¹) * ENNReal.ofReal K₁ := by
            rw [setLIntegral_const, mul_comm]; refine add_le_add_right ?_ _; dsimp only [m_sq]
            rw [lintegral_const_mul _ (hM_meas.pow_const 2)]
            exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hM2_le) _
        _ = ENNReal.ofReal (4 * K₁) * μ_prod A + ENNReal.ofReal (1 / 4) := by
            congr 1; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hK₁_pos.ne']
    have hA_ge : ENNReal.ofReal (1 / (16 * K₁)) ≤ μ_prod A := by
      have hle := hA_int.trans hA_amgm
      rw [show ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at hle
      have hq4 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle
      have hinv := mul_le_mul_right hq4 (ENNReal.ofReal (4 * K₁))⁻¹
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)] at hinv
      exact (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hK₁_pos.ne']; ring))).trans hinv
    let Bad : Set (S_sph × ℝ) := {q | ENNReal.ofReal B < rieszEnergy β (slabMeas μ (δ k) q)}
    have hBad_meas : MeasurableSet Bad := measurableSet_lt measurable_const hRβ_meas
    have hBad_le : μ_prod Bad ≤ ENNReal.ofReal (1 / (32 * K₁)) := by
      have hmul : ENNReal.ofReal B * μ_prod Bad ≤ ENNReal.ofReal Kβ :=
        (by rw [setLIntegral_const, mul_comm] :
          ENNReal.ofReal B * μ_prod Bad = ∫⁻ _q in Bad, ENNReal.ofReal B ∂μ_prod).trans_le
          ((setLIntegral_mono' hBad_meas fun q hq ↦ hq.le).trans
            ((setLIntegral_le_lintegral _ _).trans hRβ_le))
      refine (ennreal_le_div_of_mul_le hB_pos hmul).trans_eq ?_
      congr 1; dsimp [B]; field_simp [hK₁_pos.ne', hKβ_pos.ne']
    have hA_sub : A ⊆ G k ∪ Bad := fun q hq ↦ by
      by_cases hleB : rieszEnergy β (slabMeas μ (δ k) q) ≤ ENNReal.ofReal B
      · exact Or.inl ⟨hq.1, hq.2, hleB⟩
      · exact Or.inr (lt_of_not_ge hleB)
    have hsum_A : ENNReal.ofReal (1 / (32 * K₁)) + ENNReal.ofReal (1 / (32 * K₁)) ≤
        μ_prod (G k) + ENNReal.ofReal (1 / (32 * K₁)) := by
      rw [← show ENNReal.ofReal (1 / (16 * K₁)) =
          ENNReal.ofReal (1 / (32 * K₁)) + ENNReal.ofReal (1 / (32 * K₁)) by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hK₁_pos.ne']; ring]
      exact hA_ge.trans ((measure_mono hA_sub).trans
        ((measure_union_le _ _).trans (add_le_add_right hBad_le _)))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_A
  let U : ℕ → Set (S_sph × ℝ) := fun N ↦ ⋃ k ≥ N, G k
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N ↦
    MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hG_info k).1
  have hU_anti : Antitone U := fun m n hmn q hq ↦ by
    rcases mem_iUnion₂.mp hq with ⟨k, hkn, hqk⟩
    exact mem_iUnion₂.mpr ⟨k, hmn.trans hkn, hqk⟩
  have hU0_fin : μ_prod (U 0) ≠ ⊤ := by
    have hsub : U 0 ⊆ Ω := iUnion₂_subset fun k _ q hq ↦ hq.1
    exact ne_top_of_le_ne_top (by rw [hΩ_vol]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have htend := tendsto_measure_iInter_atTop (fun N ↦ (hU_meas N).nullMeasurableSet)
    hU_anti ⟨0, hU0_fin⟩
  have hU_ge : ∀ N, ENNReal.ofReal (1 / (32 * K₁)) ≤ μ_prod (U N) := fun N ↦
    ((hG_info N).2).trans (measure_mono (subset_iUnion₂_of_subset N le_rfl Subset.rfl))
  have hinter_pos : 0 < μ_prod (⋂ N, U N) :=
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (ge_of_tendsto' htend hU_ge)
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hinter_pos.ne'
  refine ⟨q, c₀, B, hc₀_pos, hB_pos, fun N ↦ ?_⟩
  rcases mem_iUnion₂.mp (mem_iInter.mp hq N) with ⟨k, hkN, _, hM_ge, hR_le⟩
  exact ⟨k, hkN, hM_ge, hR_le⟩

private theorem iosevich_liu_step_succ {d : ℕ} (hd : 4 ≤ d)
    (ih : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < (d : ℝ) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        ENNReal.ofReal s₀ < dimH K →
          ∃ t : ℝ, ContainsEquilateralTriangle K t) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < ((d + 1 : ℕ) : ℝ) ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact E →
        ENNReal.ofReal s₁ < dimH E →
          ∃ t : ℝ, ContainsEquilateralTriangle E t := by
  obtain ⟨s₀, hs₀_pos, hs₀_lt, h_ih⟩ := ih
  refine ⟨s₀ + 1, by linarith, by push_cast; linarith, fun E hE hdim ↦ ?_⟩
  have hex_α : ∃ α : ℝ, s₀ < α ∧ ENNReal.ofReal (α + 1) < dimH E := by
    by_cases htop : dimH E = ⊤
    · exact ⟨s₀ + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · have htr : s₀ + 1 < (dimH E).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mp hdim
      let α : ℝ := (s₀ + ((dimH E).toReal - 1)) / 2
      exact ⟨α, by dsimp [α]; linarith, ENNReal.ofReal_toReal htop ▸
        (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by dsimp [α]; linarith))⟩
  obtain ⟨α, hs₀_α, hα1_dim⟩ := hex_α
  let β : ℝ := (s₀ + α) / 2
  have hs₀_β : s₀ < β := by dsimp [β]; linarith
  have hβ_α : β < α := by dsimp [β]; linarith
  have hβ_pos : 0 < β := hs₀_pos.trans hs₀_β
  let α1_nn : ℝ≥0 := ⟨α + 1, by linarith⟩
  have hα1_coe : (α1_nn : ℝ≥0∞) = ENNReal.ofReal (α + 1) :=
    (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
  have hH_top : μH[α + 1] E = ⊤ :=
    hausdorffMeasure_of_lt_dimH (s := E) (d := α1_nn) (hα1_coe ▸ hα1_dim)
  obtain ⟨μ₀, C₀, hμ₀_fin, hμ₀_compl, hμ₀_pos, hμ₀_frost⟩ :=
    exists_frostmanMeasure_of_isCompact (by linarith : 0 ≤ α + 1) hE
      (by rw [hH_top]; exact ENNReal.zero_lt_top)
  have hμ₀_univ_ne0 : μ₀ Set.univ ≠ 0 := (hμ₀_pos.trans_le (measure_mono (subset_univ E))).ne'
  let μ : Measure (EuclideanSpace ℝ (Fin (d + 1))) := (μ₀ Set.univ)⁻¹ • μ₀
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ₀_univ_ne0 (measure_ne_top μ₀ _)]⟩
  have hμ_compl : μ Eᶜ = 0 := by rw [smul_apply, smul_eq_mul, hμ₀_compl, mul_zero]
  have hμ_frost : IsFrostmanMeasure μ (α + 1) ((μ₀ Set.univ)⁻¹ * C₀) ⊤ :=
    ⟨ENNReal.zero_lt_top,
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμ₀_univ_ne0) hμ₀_frost.const_ne_top,
      fun x r _ ↦ by
        rw [smul_apply, smul_eq_mul, mul_assoc]
        exact mul_le_mul_right (hμ₀_frost.measure_closedEBall_le x le_top) _⟩
  obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
  let R : ℝ := max R₀ 1
  have hE_ball : E ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hμ_ball : μ (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hE_ball) hμ_compl
  have hI₁ : rieszEnergy 1 μ < ⊤ := hμ_frost.rieszEnergy_lt_top zero_le_one (by linarith)
  have hIβ : rieszEnergy (β + 1) μ < ⊤ :=
    hμ_frost.rieszEnergy_lt_top (by positivity) (by linarith)
  obtain ⟨⟨u, y⟩, c₀, B, hc₀_pos, hB_pos, hfreq⟩ :=
    exists_frequent_good_slab (by omega) μ (le_max_right R₀ 1) hμ_ball hβ_pos hI₁ hIβ
  let S_uy : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    E ∩ {z | ⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = y}
  have hbhc : ballHausdorffContent β S_uy ≠ 0 := by
    refine ballHausdorffContent_ne_zero_of_open_rieszEnergy hβ_pos hc₀_pos hB_pos
      fun V hV_open hSV ↦ ?_
    have hEV_comp : IsCompact (E \ V) := hE.diff hV_open
    have hex_η : ∃ η : ℝ, 0 < η ∧
        ∀ z ∈ E \ V, η ≤ |⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ - y| := by
      rcases (E \ V).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun z hz ↦ by simp [hemp] at hz⟩
      · have hcont : ContinuousOn
            (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
              |⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ - y|) (E \ V) :=
          (((continuous_id.inner continuous_const).sub continuous_const).abs).continuousOn
        obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hEV_comp.exists_isMinOn hne hcont
        have hz₀_ne : ⟪z₀, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ≠ y :=
          fun heq ↦ hz₀_mem.2 (hSV ⟨hz₀_mem.1, heq⟩)
        exact ⟨|⟪z₀, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ - y|,
          abs_pos.mpr (sub_ne_zero.mpr hz₀_ne), fun z hz ↦ hz₀_min hz⟩
    obtain ⟨η, hη_pos, hη_min⟩ := hex_η
    obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hη_pos
    obtain ⟨k, hkN, hM_ge, hR_le⟩ := hfreq N
    let δ_k : ℝ := ((k : ℝ) + 1)⁻¹
    have hδ_lt_η : δ_k < η := by
      have hle : δ_k ≤ 1 / ((N : ℝ) + 1) := by
        dsimp only [δ_k]; rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkN 1)
      exact hle.trans_lt hN_lt
    let ν := slabMeas μ δ_k (u, y)
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      dsimp only [ν, slabMeas]
      rw [smul_apply, smul_eq_mul]
      have hc_lt : (ENNReal.ofReal (2 * δ_k))⁻¹ < ⊤ :=
        ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by dsimp [δ_k]; positivity))
      exact ENNReal.mul_lt_top hc_lt (measure_lt_top _ _)
    have hν_Vc : ν Vᶜ = 0 := by
      dsimp only [ν, slabMeas]
      rw [smul_apply, Measure.restrict_apply hV_open.isClosed_compl.measurableSet, smul_eq_mul]
      have hsub_compl : Vᶜ ∩ slabSet δ_k (u, y) ⊆ Eᶜ := fun z ⟨hzV, hzs⟩ hzE ↦
        not_lt_of_ge (hη_min z ⟨hzE, hzV⟩) (lt_trans hzs hδ_lt_η)
      rw [measure_mono_null hsub_compl hμ_compl, mul_zero]
    exact ⟨ν, hν_fin, hν_Vc, hM_ge, hR_le⟩
  have hH_ne0 : μH[β] S_uy ≠ 0 :=
    (ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero hβ_pos.le S_uy).not.mp hbhc
  have hs₀_lt_slice : ENNReal.ofReal s₀ < dimH S_uy :=
    (ENNReal.ofReal_lt_ofReal_iff hβ_pos |>.mpr hs₀_β).trans_le
      (ENNReal.ofReal_eq_coe_nnreal hβ_pos.le ▸
        le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨β, hβ_pos.le⟩) hH_ne0)
  let e_last : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
  have hnorm_eu : ‖e_last‖ = ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
    rw [norm_eq_of_mem_sphere u]; simp [e_last, PiLp.norm_single]
  let L : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    Submodule.reflection (ℝ ∙ (e_last - u.1))ᗮ
  have hL_e : L e_last = u.1 := Submodule.reflection_sub hnorm_eu
  let projInit : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun j : Fin d ↦ z (Fin.castSucc j))
  have hproj_cont : Continuous projInit :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.castSucc j))
  let p_u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ projInit (L.symm z)
  have hpu_cont : Continuous p_u := hproj_cont.comp L.symm.continuous
  let snoc_y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun x ↦ WithLp.toLp 2 (Fin.snoc x.ofLp y)
  have hsnoc_iso : Isometry snoc_y := by
    refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
    have hsq : dist (snoc_y x₁) (snoc_y x₂) ^ 2 = dist x₁ x₂ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp [snoc_y, PiLp.sub_apply]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  let ι : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦ L (snoc_y x)
  have hι_iso : Isometry ι := L.isometry.comp hsnoc_iso
  have hS_comp : IsCompact S_uy :=
    hE.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  let K : Set (EuclideanSpace ℝ (Fin d)) := p_u '' S_uy
  have hK_comp : IsCompact K := hS_comp.image hpu_cont
  have hlast_Lsymm : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      (L.symm z) (Fin.last d) = ⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := fun z ↦ by
    have h1 : ⟪L.symm z, e_last⟫_ℝ = (L.symm z) (Fin.last d) := by
      simp [e_last, EuclideanSpace.inner_single_right]
    have h2 : ⟪L.symm z, e_last⟫_ℝ = ⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
      rw [← L.inner_map_map (L.symm z) e_last, L.apply_symm_apply, hL_e]
    exact h1.symm.trans h2
  have hreconstruct : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      ⟪z, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = y → ι (p_u z) = z := fun z hzy ↦ by
    have hsnoc_eq : snoc_y (projInit (L.symm z)) = L.symm z := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [snoc_y, hlast_Lsymm z, hzy]
      · simp [snoc_y, projInit]
    dsimp only [ι, p_u]; rw [hsnoc_eq, L.apply_symm_apply]
  have hι_K : ι '' K = S_uy := by
    ext z; constructor
    · rintro ⟨_, ⟨w, ⟨hwE, hwy⟩, rfl⟩, rfl⟩
      rw [hreconstruct w hwy]; exact ⟨hwE, hwy⟩
    · rintro ⟨hzE, hzy⟩
      exact ⟨p_u z, ⟨z, ⟨hzE, hzy⟩, rfl⟩, hreconstruct z hzy⟩
  have hdim_K : ENNReal.ofReal s₀ < dimH K := by rwa [← hι_iso.dimH_image K, hι_K]
  obtain ⟨t, ht⟩ := h_ih K hK_comp hdim_K
  refine ⟨t, ?_⟩
  rw [containsEquilateralTriangle_iff] at ht ⊢
  obtain ⟨ht_pos, x₁, hx₁K, x₂, hx₂K, x₃, hx₃K, h12, h23, h13⟩ := ht
  have hι_mem : ∀ x ∈ K, ι x ∈ E := fun x hx ↦ by
    have hmem : ι x ∈ ι '' K := ⟨x, hx, rfl⟩
    rw [hι_K] at hmem; exact hmem.1
  exact ⟨ht_pos, ι x₁, hι_mem x₁ hx₁K, ι x₂, hι_mem x₂ hx₂K, ι x₃, hι_mem x₃ hx₃K,
    (hι_iso.dist_eq x₁ x₂).trans h12, (hι_iso.dist_eq x₂ x₃).trans h23,
    (hι_iso.dist_eq x₁ x₃).trans h13⟩

end PaperLib.MeasureTheory

end

public section

open PaperLib.MeasureTheory
open scoped ENNReal

namespace EuclideanGeometry

/-- **Iosevich–Liu equilateral-triangle Hausdorff-dimension threshold theorem** (Iosevich & Liu,
*Israel J. Math.* **231** (2019), 123–142): for every dimension $d \ge 4$, there exists a critical
exponent $s_0 \in (0, d)$ such that every compact subset $E \subset \mathbb{R}^d$ satisfying
$\dim_{\mathcal{H}}(E) > s_0$ contains the vertices of an equilateral triangle of some positive
side length $t$. -/
theorem iosevich_liu_equilateral_triangle
    {d : ℕ} (hd : 4 ≤ d) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < (d : ℝ) ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E →
        ENNReal.ofReal s₀ < dimH E →
          ∃ t : ℝ, ContainsEquilateralTriangle E t := by
  exact Nat.le_induction iosevich_liu_base_four (fun _ h4 ih ↦ iosevich_liu_step_succ h4 ih) d hd

/-- Planar dimensional contrast: in $\mathbb{R}^2$, there exists no real threshold $s_0 < 2$ such
that every compact subset $E \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(E) > s_0$ contains an
equilateral triangle. -/
theorem not_exists_equilateral_threshold_lt_two :
    ¬ ∃ s₀ : ℝ, s₀ < 2 ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E →
        ENNReal.ofReal s₀ < dimH E →
          ∃ t : ℝ, ContainsEquilateralTriangle E t := by
  rintro ⟨s₀, hs₀, hfor⟩
  obtain ⟨E, hcomp, hdim, hno⟩ := exists_compact_full_dimH_not_containsEquilateralTriangle
  have hlt : ENNReal.ofReal s₀ < dimH E := by
    rw [hdim, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hs₀
  obtain ⟨t, ht⟩ := hfor E hcomp hlt
  exact hno t ht

end EuclideanGeometry

end
