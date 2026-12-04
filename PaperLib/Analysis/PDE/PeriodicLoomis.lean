module

public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicSobolev

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 3D Loomis–Whitney Sobolev and Measure-Space Trilinear Inequalities

This module establishes the 3D Loomis–Whitney $H^1 \hookrightarrow L^6$ Sobolev inequality on
arbitrary 3D Cartesian boxes $(a_0, b_0) \times (a_1, b_1) \times (a_2, b_2) \subseteq \mathbb{R}^3$
for classical $C^1$ functions, together with canonical measure-space $L^6$–$L^2$ trilinear
interpolation and Young $\varepsilon$-absorption inequalities, and their specializations to
`TauCeti.PDE.periodicBox`.

## Main declarations

* `PaperLib.Analysis.PDE.pow_twelve_integral_abs_trilinear_le`:
  measure-space $L^6$–$L^2$–$L^2$ trilinear interpolation inequality
  $(\int |f| |g| |k|)^{12} \le (\int f^6)^2 (\int g^2)^3 (\int g^6) (\int k^2)^6$.
* `PaperLib.Analysis.PDE.pow_twelve_integral_abs_trilinear_le_of_sobolev`,
  `PaperLib.Analysis.PDE.integral_abs_trilinear_young_le`:
  measure-space $L^6$–$H^1$ trilinear interpolation bound and Young $\varepsilon$-absorption
  corollary.
* `PaperLib.Analysis.PDE.integral_box_pow_six_le`, `PaperLib.Analysis.PDE.boxSobolevSixConst`,
  `PaperLib.Analysis.PDE.integral_box_pow_six_le_h1`:
  3D Loomis–Whitney $H^1 \hookrightarrow L^6$ Sobolev inequalities on an arbitrary Cartesian box
  `Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`.
* `PaperLib.Analysis.PDE.integral_periodicBox_pow_six_le`, `PaperLib.Analysis.PDE.loomisSixConst`,
  `PaperLib.Analysis.PDE.integral_periodicBox_pow_six_le_h1`,
  `PaperLib.Analysis.PDE.integral_periodicBox_trilinear_le`:
  specializations to `TauCeti.PDE.periodicBox`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### 1. Measure-space `L⁶–L²` trilinear interpolation and Young inequalities -/

section MeasureTrilinear

private lemma abs_cube_le_sq_add_pow_four (t : ℝ) : |t| ^ 3 ≤ t ^ 2 + t ^ 4 := by
  have h1 : 0 ≤ |t| ^ 2 * (|t| - 1) ^ 2 := by positivity
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h3 : |t| ^ 4 = t ^ 4 := by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  nlinarith

private lemma pow_four_le_sq_add_pow_six (t : ℝ) : t ^ 4 ≤ t ^ 2 + t ^ 6 := by
  have h1 : 0 ≤ t ^ 2 * (t ^ 2 - 1) ^ 2 := by positivity
  nlinarith

private lemma sq_mul_sq_le_pow_six_add_abs_cube (a b : ℝ) :
    a ^ 2 * b ^ 2 ≤ a ^ 6 + |b| ^ 3 := by
  rcases le_total (a ^ 2) |b| with hab | hba
  · have h1 : a ^ 2 * b ^ 2 = a ^ 2 * |b| ^ 2 := by rw [sq_abs]
    have h2 : a ^ 2 * |b| ^ 2 ≤ |b| * |b| ^ 2 :=
      mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    have h3 : |b| * |b| ^ 2 = |b| ^ 3 := by ring
    linarith [show (0 : ℝ) ≤ a ^ 6 by positivity]
  · have h1 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    have h2 : |b| ^ 2 ≤ (a ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg b) hba 2
    have h3 : a ^ 2 * b ^ 2 ≤ a ^ 2 * (a ^ 2) ^ 2 := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    have h4 : a ^ 2 * (a ^ 2) ^ 2 = a ^ 6 := by ring
    linarith [show (0 : ℝ) ≤ |b| ^ 3 by positivity]

private lemma pow_four_mul_abs_le_pow_six_add_abs_cube (a b : ℝ) :
    a ^ 4 * |b| ≤ a ^ 6 + |b| ^ 3 := by
  rcases le_total (a ^ 2) |b| with hab | hba
  · have h1 : a ^ 4 ≤ |b| ^ 2 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ |b| ^ 2 := pow_le_pow_left₀ (sq_nonneg a) hab 2
    have h2 : a ^ 4 * |b| ≤ |b| ^ 2 * |b| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
    have h3 : |b| ^ 2 * |b| = |b| ^ 3 := by ring
    linarith [show (0 : ℝ) ≤ a ^ 6 by positivity]
  · have h1 : a ^ 4 * |b| ≤ a ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have h2 : a ^ 4 * a ^ 2 = a ^ 6 := by ring
    linarith [show (0 : ℝ) ≤ |b| ^ 3 by positivity]

private lemma abs_trilinear_le_sq_mul_sq_add_sq (a b c : ℝ) :
    |a| * |b| * |c| ≤ a ^ 2 * b ^ 2 + c ^ 2 := by
  have h1 : 0 ≤ (|a| * |b| - |c|) ^ 2 := sq_nonneg _
  have h2 : (|a| * |b|) ^ 2 = a ^ 2 * b ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  have h3 : |c| ^ 2 = c ^ 2 := sq_abs c
  nlinarith

/-- Measure-space `L⁶–L²–L²` trilinear interpolation inequality:
`(∫ |f| |g| |k|)¹² ≤ (∫ f⁶)² (∫ g²)³ (∫ g⁶) (∫ k²)⁶`. -/
theorem pow_twelve_integral_abs_trilinear_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g k : α → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hk_m : AEStronglyMeasurable k μ)
    (hf6 : Integrable (fun x ↦ f x ^ 6) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hg6 : Integrable (fun x ↦ g x ^ 6) μ) (hk2 : Integrable (fun x ↦ k x ^ 2) μ) :
    (∫ x, |f x| * |g x| * |k x| ∂μ) ^ 12 ≤
      (∫ x, f x ^ 6 ∂μ) ^ 2 * (∫ x, g x ^ 2 ∂μ) ^ 3 * (∫ x, g x ^ 6 ∂μ) *
        (∫ x, k x ^ 2 ∂μ) ^ 6 := by
  have hg4 : Integrable (fun x ↦ g x ^ 4) μ :=
    (hg2.add hg6).mono' (hg_m.pow 4) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_four_le_sq_add_pow_six (g x))
  have hg3 : Integrable (fun x ↦ |g x| ^ 3) μ :=
    (hg2.add hg4).mono' ((continuous_abs.comp_aestronglyMeasurable hg_m).pow 3)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact abs_cube_le_sq_add_pow_four (g x))
  have hfg2 : Integrable (fun x ↦ f x ^ 2 * g x ^ 2) μ :=
    (hf6.add hg3).mono' ((hf_m.pow 2).mul (hg_m.pow 2)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact sq_mul_sq_le_pow_six_add_abs_cube (f x) (g x))
  have hf4g : Integrable (fun x ↦ f x ^ 4 * |g x|) μ :=
    (hf6.add hg3).mono' ((hf_m.pow 4).mul (continuous_abs.comp_aestronglyMeasurable hg_m))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_four_mul_abs_le_pow_six_add_abs_cube (f x) (g x))
  have hfgk : Integrable (fun x ↦ |f x| * |g x| * |k x|) μ :=
    (hfg2.add hk2).mono'
      (((continuous_abs.comp_aestronglyMeasurable hf_m).mul
        (continuous_abs.comp_aestronglyMeasurable hg_m)).mul
        (continuous_abs.comp_aestronglyMeasurable hk_m))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact abs_trilinear_le_sq_mul_sq_add_sq (f x) (g x) (k x))
  have hfg2_sq : Integrable (fun x ↦ (|f x| * |g x|) ^ 2) μ := by
    have heq : (fun x ↦ (|f x| * |g x|) ^ 2) = fun x ↦ f x ^ 2 * g x ^ 2 := by
      ext x; rw [mul_pow, sq_abs, sq_abs]
    rwa [heq]
  have hk2_abs : Integrable (fun x ↦ |k x| ^ 2) μ := by
    have heq : (fun x ↦ |k x| ^ 2) = fun x ↦ k x ^ 2 := by ext x; exact sq_abs _
    rwa [heq]
  set X := ∫ x, |f x| * |g x| * |k x| ∂μ
  set A := ∫ x, f x ^ 2 * g x ^ 2 ∂μ
  set B := ∫ x, |g x| ^ 3 ∂μ
  set C := ∫ x, f x ^ 6 ∂μ
  set E2 := ∫ x, g x ^ 2 ∂μ
  set E6 := ∫ x, g x ^ 6 ∂μ
  set K2 := ∫ x, k x ^ 2 ∂μ
  have hcs : X ^ 2 ≤ A * K2 := by
    have hr2 : (fun x ↦ (|f x| * |g x|) ^ 2) = fun x ↦ f x ^ 2 * g x ^ 2 := by
      ext x; rw [mul_pow, sq_abs, sq_abs]
    have hr3 : (fun x ↦ |k x| ^ 2) = fun x ↦ k x ^ 2 := by ext x; exact sq_abs _
    have hc := sq_integral_mul_le (μ := μ) (f := fun x ↦ |f x| * |g x|) (g := fun x ↦ |k x|)
      hfg2_sq hk2_abs hfgk
    rwa [hr2, hr3] at hc
  have hcube : A ^ 3 ≤ C * B ^ 2 := cube_integral_sq_mul_sq_le hf6 hg3 hfg2 hf4g
  have hfour : B ^ 4 ≤ E2 ^ 3 * E6 := pow_four_integral_cube_abs_le hg2 hg3 hg4 hg6
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
  have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hE6_nn : 0 ≤ E6 := integral_nonneg fun _ ↦ by positivity
  have hK2_nn : 0 ≤ K2 := integral_nonneg fun _ ↦ sq_nonneg _
  calc X ^ 12 = (X ^ 2) ^ 6 := by ring
    _ ≤ (A * K2) ^ 6 := pow_le_pow_left₀ (sq_nonneg _) hcs 6
    _ = (A ^ 3) ^ 2 * K2 ^ 6 := by ring
    _ ≤ (C * B ^ 2) ^ 2 * K2 ^ 6 := by gcongr
    _ = C ^ 2 * B ^ 4 * K2 ^ 6 := by ring
    _ ≤ C ^ 2 * (E2 ^ 3 * E6) * K2 ^ 6 := by gcongr
    _ = C ^ 2 * E2 ^ 3 * E6 * K2 ^ 6 := by ring

/-- Canonical measure-space `L⁶–H¹` trilinear interpolation inequality:
if `∫ f⁶ ≤ M₆`, `∫ g² ≤ G₂`, `∫ g⁶ ≤ K_S (G₂ + D)³`, and `∫ k² ≤ D`, then
`(∫ |f| |g| |k|)¹² ≤ (M₆² K_S G₂³) (G₂ + D)⁹`. -/
theorem pow_twelve_integral_abs_trilinear_le_of_sobolev
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g k : α → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hk_m : AEStronglyMeasurable k μ)
    (hf6 : Integrable (fun x ↦ f x ^ 6) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hg6 : Integrable (fun x ↦ g x ^ 6) μ) (hk2 : Integrable (fun x ↦ k x ^ 2) μ)
    {M₆ G₂ K_S D : ℝ} (hG₂ : 0 ≤ G₂) (hKS : 0 ≤ K_S) (hD : 0 ≤ D)
    (hm6 : ∫ x, f x ^ 6 ∂μ ≤ M₆) (hm2 : ∫ x, g x ^ 2 ∂μ ≤ G₂)
    (hmg6 : ∫ x, g x ^ 6 ∂μ ≤ K_S * (G₂ + D) ^ 3) (hmk2 : ∫ x, k x ^ 2 ∂μ ≤ D) :
    (∫ x, |f x| * |g x| * |k x| ∂μ) ^ 12 ≤ (M₆ ^ 2 * K_S * G₂ ^ 3) * (G₂ + D) ^ 9 := by
  have h12 := pow_twelve_integral_abs_trilinear_le hf_m hg_m hk_m hf6 hg2 hg6 hk2
  have hC_nn : 0 ≤ ∫ x, f x ^ 6 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hE2_nn : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hE6_nn : 0 ≤ ∫ x, g x ^ 6 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hK2_nn : 0 ≤ ∫ x, k x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hK2_le : ∫ x, k x ^ 2 ∂μ ≤ G₂ + D := by linarith
  calc (∫ x, |f x| * |g x| * |k x| ∂μ) ^ 12
      ≤ (∫ x, f x ^ 6 ∂μ) ^ 2 * (∫ x, g x ^ 2 ∂μ) ^ 3 * (∫ x, g x ^ 6 ∂μ) *
          (∫ x, k x ^ 2 ∂μ) ^ 6 := h12
    _ ≤ M₆ ^ 2 * G₂ ^ 3 * (K_S * (G₂ + D) ^ 3) * (G₂ + D) ^ 6 := by gcongr
    _ = (M₆ ^ 2 * K_S * G₂ ^ 3) * (G₂ + D) ^ 9 := by ring

/-- Young `ε`-absorption corollary of the measure-space `L⁶–H¹` trilinear interpolation
inequality: for every `η > 0`,
`∫ |f| |g| |k| ≤ η D + η G₂ + (27 (1 + K_S M₆²) / (256 η³)) G₂`. -/
theorem integral_abs_trilinear_young_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g k : α → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hk_m : AEStronglyMeasurable k μ)
    (hf6 : Integrable (fun x ↦ f x ^ 6) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hg6 : Integrable (fun x ↦ g x ^ 6) μ) (hk2 : Integrable (fun x ↦ k x ^ 2) μ)
    {M₆ G₂ K_S D η : ℝ} (hG₂ : 0 ≤ G₂) (hKS : 0 ≤ K_S) (hD : 0 ≤ D) (hη : 0 < η)
    (hm6 : ∫ x, f x ^ 6 ∂μ ≤ M₆) (hm2 : ∫ x, g x ^ 2 ∂μ ≤ G₂)
    (hmg6 : ∫ x, g x ^ 6 ∂μ ≤ K_S * (G₂ + D) ^ 3) (hmk2 : ∫ x, k x ^ 2 ∂μ ≤ D) :
    ∫ x, |f x| * |g x| * |k x| ∂μ ≤
      η * D + η * G₂ + (27 * (1 + K_S * M₆ ^ 2) / (256 * η ^ 3)) * G₂ := by
  have hX12 := pow_twelve_integral_abs_trilinear_le_of_sobolev hf_m hg_m hk_m hf6 hg2 hg6 hk2
    hG₂ hKS hD hm6 hm2 hmg6 hmk2
  let b : ℝ := (4 / 3) * η * (G₂ + D)
  let a : ℝ := (27 * (1 + K_S * M₆ ^ 2) / (64 * η ^ 3)) * G₂
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hab_eq : a ^ 3 * b ^ 9 = (1 + K_S * M₆ ^ 2) ^ 3 * (G₂ ^ 3 * (G₂ + D) ^ 9) := by
    dsimp only [a, b]
    field_simp [hη.ne']
    ring
  have hu_le : K_S * M₆ ^ 2 ≤ (1 + K_S * M₆ ^ 2) ^ 3 := by
    have hu : 0 ≤ K_S * M₆ ^ 2 := by positivity
    nlinarith [sq_nonneg (K_S * M₆ ^ 2)]
  have hconst_le : M₆ ^ 2 * K_S * G₂ ^ 3 * (G₂ + D) ^ 9 ≤ a ^ 3 * b ^ 9 := by
    rw [hab_eq]
    have hprod_nn : 0 ≤ G₂ ^ 3 * (G₂ + D) ^ 9 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hu_le hprod_nn
    linarith
  have hy := young_three_nine ha_nn hb_nn (hX12.trans hconst_le)
  have hrhs : (a + 3 * b) / 4 = η * D + η * G₂ +
      (27 * (1 + K_S * M₆ ^ 2) / (256 * η ^ 3)) * G₂ := by
    dsimp only [a, b]; ring
  linarith

end MeasureTrilinear

/-! ### 2. 3D Loomis–Whitney `H¹ ↪ L⁶` inequalities on an arbitrary Cartesian box -/

section LoomisWhitney3D

private lemma integrableOn_Ioo_of_continuous {a b : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn φ (Ioo a b) volume :=
  hφ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_box_of_continuous {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn F (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) volume :=
  (hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private lemma integrable_box_prod {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) volume) :
    Integrable F ((volume.restrict (Ioo a₀ b₀)).prod
      ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂)))) := by
  change Integrable F (volume.restrict (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) at hF
  rwa [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict] at hF

private lemma setIntegral_box_eq_prod_integral {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : ℝ × ℝ × ℝ → ℝ} :
    ∫ x in Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, F x =
      ∫ x, F x ∂((volume.restrict (Ioo a₀ b₀)).prod
        ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂)))) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict]

private lemma setIntegral_box_eq_iterated_012 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) volume) :
    ∫ x in Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, F x =
      ∫ x₀ in Ioo a₀ b₀, ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, F (x₀, x₁, x₂) := by
  have h1 := integrable_box_prod hF
  rw [setIntegral_box_eq_prod_integral, integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae] with x₀ hx₀
  exact integral_prod (fun q : ℝ × ℝ ↦ F (x₀, q)) hx₀

private lemma setIntegral_box_eq_iterated_120 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) volume) :
    ∫ x in Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, F x =
      ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, ∫ x₀ in Ioo a₀ b₀, F (x₀, x₁, x₂) := by
  have h1 := integrable_box_prod hF
  rw [setIntegral_box_eq_prod_integral, integral_prod_symm _ h1]
  exact integral_prod (fun q : ℝ × ℝ ↦ ∫ x₀ in Ioo a₀ b₀, F (x₀, q)) h1.swap.integral_prod_left

private lemma setIntegral_box_eq_iterated_021 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) volume) :
    ∫ x in Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, F x =
      ∫ x₀ in Ioo a₀ b₀, ∫ x₂ in Ioo a₂ b₂, ∫ x₁ in Ioo a₁ b₁, F (x₀, x₁, x₂) := by
  have h1 := integrable_box_prod hF
  rw [setIntegral_box_eq_prod_integral, integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae] with x₀ hx₀
  exact integral_prod_symm (fun q : ℝ × ℝ ↦ F (x₀, q)) hx₀

private lemma iterated_split_linear {a₀ b₀ a₁ b₁ a₂ b₂ c : ℝ}
    {P Q : (ℝ × ℝ) × ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    ∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁,
        (c * (∫ w in Ioo a₂ b₂, P ((u, v), w)) + ∫ w in Ioo a₂ b₂, Q ((u, v), w)) =
      c * (∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, P ((u, v), w)) +
        ∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, Q ((u, v), w) := by
  have hc1 := continuous_setIntegral_Ioo_param (a := a₂) (b := b₂) hP
  have hc2 := continuous_setIntegral_Ioo_param (a := a₂) (b := b₂) hQ
  have hinner : ∀ u, ∫ v in Ioo a₁ b₁,
      (c * (∫ w in Ioo a₂ b₂, P ((u, v), w)) + ∫ w in Ioo a₂ b₂, Q ((u, v), w)) =
      c * (∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, P ((u, v), w)) +
        ∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, Q ((u, v), w) := fun u ↦ by
    have hi1 : IntegrableOn (fun v ↦ c * ∫ w in Ioo a₂ b₂, P ((u, v), w)) (Ioo a₁ b₁) volume :=
      integrableOn_Ioo_of_continuous (continuous_const.mul (hc1.comp (Continuous.prodMk_right u)))
    have hi2 : IntegrableOn (fun v ↦ ∫ w in Ioo a₂ b₂, Q ((u, v), w)) (Ioo a₁ b₁) volume :=
      integrableOn_Ioo_of_continuous (hc2.comp (Continuous.prodMk_right u))
    rw [integral_add hi1 hi2, integral_const_mul]
  simp_rw [hinner]
  have ho1 : IntegrableOn
      (fun u ↦ c * ∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, P ((u, v), w)) (Ioo a₀ b₀) volume :=
    integrableOn_Ioo_of_continuous (continuous_const.mul (continuous_setIntegral_Ioo_param hc1))
  have ho2 : IntegrableOn
      (fun u ↦ ∫ v in Ioo a₁ b₁, ∫ w in Ioo a₂ b₂, Q ((u, v), w)) (Ioo a₀ b₀) volume :=
    integrableOn_Ioo_of_continuous (continuous_setIntegral_Ioo_param hc2)
  rw [integral_add ho1 ho2, integral_const_mul]

private lemma integral_sqrt_mul_sqrt_le {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφ_nn : ∀ t, 0 ≤ φ t) (hψ_nn : ∀ t, 0 ≤ ψ t) :
    ∫ t in Ioo a b, Real.sqrt (φ t) * Real.sqrt (ψ t) ≤
      Real.sqrt (∫ t in Ioo a b, φ t) * Real.sqrt (∫ t in Ioo a b, ψ t) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (Ioo a b))
    (f := fun t ↦ Real.sqrt (φ t)) (g := fun t ↦ Real.sqrt (ψ t))
    (integrableOn_Ioo_of_continuous (hφ.sqrt.pow 2))
    (integrableOn_Ioo_of_continuous (hψ.sqrt.pow 2))
    (integrableOn_Ioo_of_continuous (hφ.sqrt.mul hψ.sqrt))
  have h1 : (fun t ↦ Real.sqrt (φ t) ^ 2) = φ := funext fun t ↦ Real.sq_sqrt (hφ_nn t)
  have h2 : (fun t ↦ Real.sqrt (ψ t) ^ 2) = ψ := funext fun t ↦ Real.sq_sqrt (hψ_nn t)
  rwa [h1, h2] at hcs

private lemma continuous_reassoc0 :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.1, q.1.2)) := by fun_prop

private lemma continuous_reassoc1 :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2, q.1.2)) := by fun_prop

private lemma continuous_reassoc2 :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) := by fun_prop

private lemma integral_box_pow_six_le_sqrt_prod {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {f f₀ f₁ f₂ : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hd0 : ∀ x₁ x₂ t, HasDerivAt (fun s ↦ f (s, x₁, x₂)) (f₀ (t, x₁, x₂)) t)
    (hd1 : ∀ x₀ x₂ t, HasDerivAt (fun s ↦ f (x₀, s, x₂)) (f₁ (x₀, t, x₂)) t)
    (hd2 : ∀ x₀ x₁ t, HasDerivAt (fun s ↦ f (x₀, x₁, s)) (f₂ (x₀, x₁, t)) t) :
    let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
    ∫ x in Ω, f x ^ 6 ≤
      Real.sqrt ((b₀ - a₀)⁻¹ * (∫ x in Ω, f x ^ 4) +
          ∫ x in Ω, |4 * f x ^ 3 * f₀ x|) *
      Real.sqrt ((b₁ - a₁)⁻¹ * (∫ x in Ω, f x ^ 4) +
          ∫ x in Ω, |4 * f x ^ 3 * f₁ x|) *
      Real.sqrt ((b₂ - a₂)⁻¹ * (∫ x in Ω, f x ^ 4) +
          ∫ x in Ω, |4 * f x ^ 3 * f₂ x|) := by
  let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  let M₀ : ℝ × ℝ → ℝ := fun p ↦
    (b₀ - a₀)⁻¹ * (∫ x₀ in Ioo a₀ b₀, f (x₀, p.1, p.2) ^ 4) +
      ∫ x₀ in Ioo a₀ b₀, |4 * f (x₀, p.1, p.2) ^ 3 * f₀ (x₀, p.1, p.2)|
  let M₁ : ℝ × ℝ → ℝ := fun p ↦
    (b₁ - a₁)⁻¹ * (∫ x₁ in Ioo a₁ b₁, f (p.1, x₁, p.2) ^ 4) +
      ∫ x₁ in Ioo a₁ b₁, |4 * f (p.1, x₁, p.2) ^ 3 * f₁ (p.1, x₁, p.2)|
  let M₂ : ℝ × ℝ → ℝ := fun p ↦
    (b₂ - a₂)⁻¹ * (∫ x₂ in Ioo a₂ b₂, f (p.1, p.2, x₂) ^ 4) +
      ∫ x₂ in Ioo a₂ b₂, |4 * f (p.1, p.2, x₂) ^ 3 * f₂ (p.1, p.2, x₂)|
  have hl0 : 0 ≤ b₀ - a₀ := by linarith
  have hl1 : 0 ≤ b₁ - a₁ := by linarith
  have hl2 : 0 ≤ b₂ - a₂ := by linarith
  have hM₀_nn : ∀ p, 0 ≤ M₀ p := fun _ ↦
    add_nonneg (mul_nonneg (inv_nonneg.mpr hl0)
      (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hM₁_nn : ∀ p, 0 ≤ M₁ p := fun _ ↦
    add_nonneg (mul_nonneg (inv_nonneg.mpr hl1)
      (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hM₂_nn : ∀ p, 0 ≤ M₂ p := fun _ ↦
    add_nonneg (mul_nonneg (inv_nonneg.mpr hl2)
      (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hP0 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f (q.2, q.1.1, q.1.2) ^ 4) :=
    (hf.comp continuous_reassoc0).pow 4
  have hQ0 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      |4 * f (q.2, q.1.1, q.1.2) ^ 3 * f₀ (q.2, q.1.1, q.1.2)|) :=
    ((continuous_const.mul ((hf.comp continuous_reassoc0).pow 3)).mul
      (hf₀.comp continuous_reassoc0)).abs
  have hP1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1, q.2, q.1.2) ^ 4) :=
    (hf.comp continuous_reassoc1).pow 4
  have hQ1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      |4 * f (q.1.1, q.2, q.1.2) ^ 3 * f₁ (q.1.1, q.2, q.1.2)|) :=
    ((continuous_const.mul ((hf.comp continuous_reassoc1).pow 3)).mul
      (hf₁.comp continuous_reassoc1)).abs
  have hP2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1, q.1.2, q.2) ^ 4) :=
    (hf.comp continuous_reassoc2).pow 4
  have hQ2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      |4 * f (q.1.1, q.1.2, q.2) ^ 3 * f₂ (q.1.1, q.1.2, q.2)|) :=
    ((continuous_const.mul ((hf.comp continuous_reassoc2).pow 3)).mul
      (hf₂.comp continuous_reassoc2)).abs
  have hM₀_cont : Continuous M₀ :=
    (continuous_const.mul (continuous_setIntegral_Ioo_param hP0)).add
      (continuous_setIntegral_Ioo_param hQ0)
  have hM₁_cont : Continuous M₁ :=
    (continuous_const.mul (continuous_setIntegral_Ioo_param hP1)).add
      (continuous_setIntegral_Ioo_param hQ1)
  have hM₂_cont : Continuous M₂ :=
    (continuous_const.mul (continuous_setIntegral_Ioo_param hP2)).add
      (continuous_setIntegral_Ioo_param hQ2)
  have hle0 : ∀ x₀ ∈ Ioo a₀ b₀, ∀ x₁ x₂, f (x₀, x₁, x₂) ^ 4 ≤ M₀ (x₁, x₂) := by
    intro x₀ hx₀ x₁ x₂
    have hc : Continuous (fun s : ℝ ↦ (s, x₁, x₂)) := by fun_prop
    exact le_inv_length_mul_integral_add_integral_deriv
      (f := fun s ↦ f (s, x₁, x₂) ^ 4)
      (f' := fun s ↦ 4 * f (s, x₁, x₂) ^ 3 * f₀ (s, x₁, x₂))
      ha₀ ((hf.comp hc).pow 4).continuousOn
      ((continuous_const.mul ((hf.comp hc).pow 3)).mul (hf₀.comp hc)).continuousOn
      (fun _ _ ↦ Even.pow_nonneg (by decide) _)
      (fun s _ ↦ (HasDerivAt.fun_pow (hd0 x₁ x₂ s) 4).congr_deriv (by norm_num))
      (Ioo_subset_Icc_self hx₀)
  have hle1 : ∀ x₀, ∀ x₁ ∈ Ioo a₁ b₁, ∀ x₂, f (x₀, x₁, x₂) ^ 4 ≤ M₁ (x₀, x₂) := by
    intro x₀ x₁ hx₁ x₂
    have hc : Continuous (fun s : ℝ ↦ (x₀, s, x₂)) := by fun_prop
    exact le_inv_length_mul_integral_add_integral_deriv
      (f := fun s ↦ f (x₀, s, x₂) ^ 4)
      (f' := fun s ↦ 4 * f (x₀, s, x₂) ^ 3 * f₁ (x₀, s, x₂))
      ha₁ ((hf.comp hc).pow 4).continuousOn
      ((continuous_const.mul ((hf.comp hc).pow 3)).mul (hf₁.comp hc)).continuousOn
      (fun _ _ ↦ Even.pow_nonneg (by decide) _)
      (fun s _ ↦ (HasDerivAt.fun_pow (hd1 x₀ x₂ s) 4).congr_deriv (by norm_num))
      (Ioo_subset_Icc_self hx₁)
  have hle2 : ∀ x₀ x₁, ∀ x₂ ∈ Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 4 ≤ M₂ (x₀, x₁) := by
    intro x₀ x₁ x₂ hx₂
    have hc : Continuous (fun s : ℝ ↦ (x₀, x₁, s)) := by fun_prop
    exact le_inv_length_mul_integral_add_integral_deriv
      (f := fun s ↦ f (x₀, x₁, s) ^ 4)
      (f' := fun s ↦ 4 * f (x₀, x₁, s) ^ 3 * f₂ (x₀, x₁, s))
      ha₂ ((hf.comp hc).pow 4).continuousOn
      ((continuous_const.mul ((hf.comp hc).pow 3)).mul (hf₂.comp hc)).continuousOn
      (fun _ _ ↦ Even.pow_nonneg (by decide) _)
      (fun s _ ↦ (HasDerivAt.fun_pow (hd2 x₀ x₁ s) 4).congr_deriv (by norm_num))
      (Ioo_subset_Icc_self hx₂)
  have hpt6 : ∀ x₀ ∈ Ioo a₀ b₀, ∀ x₁ ∈ Ioo a₁ b₁, ∀ x₂ ∈ Ioo a₂ b₂,
      f (x₀, x₁, x₂) ^ 6 ≤
        Real.sqrt (M₂ (x₀, x₁)) * (Real.sqrt (M₀ (x₁, x₂)) * Real.sqrt (M₁ (x₀, x₂))) := by
    intro x₀ hx₀ x₁ hx₁ x₂ hx₂
    have h12 : (f (x₀, x₁, x₂) ^ 6) ^ 2 ≤ M₂ (x₀, x₁) * (M₀ (x₁, x₂) * M₁ (x₀, x₂)) := by
      calc (f (x₀, x₁, x₂) ^ 6) ^ 2
          = f (x₀, x₁, x₂) ^ 4 * (f (x₀, x₁, x₂) ^ 4 * f (x₀, x₁, x₂) ^ 4) := by ring
        _ ≤ M₂ (x₀, x₁) * (M₀ (x₁, x₂) * M₁ (x₀, x₂)) := by
            have h0 := hle0 x₀ hx₀ x₁ x₂
            have h1 := hle1 x₀ x₁ hx₁ x₂
            have h2 := hle2 x₀ x₁ x₂ hx₂
            have hnn4 : 0 ≤ f (x₀, x₁, x₂) ^ 4 := Even.pow_nonneg (by decide) _
            exact mul_le_mul h2 (mul_le_mul h0 h1 hnn4 (hM₀_nn _))
              (mul_nonneg hnn4 hnn4) (hM₂_nn _)
    rw [← Real.sqrt_mul (hM₀_nn _), ← Real.sqrt_mul (hM₂_nn _)]
    have hnn6 : 0 ≤ f (x₀, x₁, x₂) ^ 6 := Even.pow_nonneg (by decide) _
    rw [← Real.sqrt_sq hnn6]
    exact Real.sqrt_le_sqrt h12
  let J₀ : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in Ioo a₂ b₂, M₀ (x₁, x₂)
  let J₁ : ℝ → ℝ := fun x₀ ↦ ∫ x₂ in Ioo a₂ b₂, M₁ (x₀, x₂)
  let J₂ : ℝ → ℝ := fun x₀ ↦ ∫ x₁ in Ioo a₁ b₁, M₂ (x₀, x₁)
  have hJ₀_cont : Continuous J₀ := continuous_setIntegral_Ioo_param hM₀_cont
  have hJ₁_cont : Continuous J₁ := continuous_setIntegral_Ioo_param hM₁_cont
  have hJ₂_cont : Continuous J₂ := continuous_setIntegral_Ioo_param hM₂_cont
  let I₀ : ℝ := ∫ x₁ in Ioo a₁ b₁, J₀ x₁
  let I₁ : ℝ := ∫ x₀ in Ioo a₀ b₀, J₁ x₀
  let I₂ : ℝ := ∫ x₀ in Ioo a₀ b₀, J₂ x₀
  have hstep1 : ∀ x₀ ∈ Ioo a₀ b₀, ∀ x₁ ∈ Ioo a₁ b₁,
      ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6 ≤
        Real.sqrt (J₁ x₀) * (Real.sqrt (M₂ (x₀, x₁)) * Real.sqrt (J₀ x₁)) := by
    intro x₀ hx₀ x₁ hx₁
    have hcf : Continuous (fun x₂ ↦ f (x₀, x₁, x₂) ^ 6) :=
      (hf.pow 6).comp (continuous_reassoc2.comp (Continuous.prodMk_right (x₀, x₁)))
    have hc0 : Continuous (fun x₂ ↦ M₀ (x₁, x₂)) := hM₀_cont.comp (Continuous.prodMk_right x₁)
    have hc1 : Continuous (fun x₂ ↦ M₁ (x₀, x₂)) := hM₁_cont.comp (Continuous.prodMk_right x₀)
    have hcs := integral_sqrt_mul_sqrt_le (a := a₂) (b := b₂) hc0 hc1
      (fun _ ↦ hM₀_nn _) (fun _ ↦ hM₁_nn _)
    calc ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6
        ≤ ∫ x₂ in Ioo a₂ b₂,
            Real.sqrt (M₂ (x₀, x₁)) * (Real.sqrt (M₀ (x₁, x₂)) * Real.sqrt (M₁ (x₀, x₂))) :=
          setIntegral_mono_on (integrableOn_Ioo_of_continuous hcf)
            (integrableOn_Ioo_of_continuous (continuous_const.mul (hc0.sqrt.mul hc1.sqrt)))
            measurableSet_Ioo (fun x₂ hx₂ ↦ hpt6 x₀ hx₀ x₁ hx₁ x₂ hx₂)
      _ = Real.sqrt (M₂ (x₀, x₁)) *
            ∫ x₂ in Ioo a₂ b₂, Real.sqrt (M₀ (x₁, x₂)) * Real.sqrt (M₁ (x₀, x₂)) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (M₂ (x₀, x₁)) * (Real.sqrt (J₀ x₁) * Real.sqrt (J₁ x₀)) :=
          mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = Real.sqrt (J₁ x₀) * (Real.sqrt (M₂ (x₀, x₁)) * Real.sqrt (J₀ x₁)) := by ring
  have hstep2 : ∀ x₀ ∈ Ioo a₀ b₀,
      ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6 ≤
        Real.sqrt I₀ * (Real.sqrt (J₁ x₀) * Real.sqrt (J₂ x₀)) := by
    intro x₀ hx₀
    have hc_in : Continuous (fun x₁ ↦ ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6) :=
      (continuous_setIntegral_Ioo_param ((hf.pow 6).comp continuous_reassoc2)).comp
        (Continuous.prodMk_right x₀)
    have hc2 : Continuous (fun x₁ ↦ M₂ (x₀, x₁)) := hM₂_cont.comp (Continuous.prodMk_right x₀)
    have hcs := integral_sqrt_mul_sqrt_le (a := a₁) (b := b₁) hc2 hJ₀_cont
      (fun _ ↦ hM₂_nn _) (fun _ ↦ integral_nonneg fun _ ↦ hM₀_nn _)
    calc ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6
        ≤ ∫ x₁ in Ioo a₁ b₁,
            Real.sqrt (J₁ x₀) * (Real.sqrt (M₂ (x₀, x₁)) * Real.sqrt (J₀ x₁)) :=
          setIntegral_mono_on (integrableOn_Ioo_of_continuous hc_in)
            (integrableOn_Ioo_of_continuous (continuous_const.mul (hc2.sqrt.mul hJ₀_cont.sqrt)))
            measurableSet_Ioo (fun x₁ hx₁ ↦ hstep1 x₀ hx₀ x₁ hx₁)
      _ = Real.sqrt (J₁ x₀) * ∫ x₁ in Ioo a₁ b₁, Real.sqrt (M₂ (x₀, x₁)) * Real.sqrt (J₀ x₁) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (J₁ x₀) * (Real.sqrt (J₂ x₀) * Real.sqrt I₀) :=
          mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = Real.sqrt I₀ * (Real.sqrt (J₁ x₀) * Real.sqrt (J₂ x₀)) := by ring
  have hS_le : ∫ x in Ω, f x ^ 6 ≤ Real.sqrt I₀ * Real.sqrt I₁ * Real.sqrt I₂ := by
    have hc_mid := continuous_setIntegral_Ioo_param (a := a₂) (b := b₂)
      ((hf.pow 6).comp continuous_reassoc2)
    have hc_out := continuous_setIntegral_Ioo_param (a := a₁) (b := b₁) hc_mid
    have hcs := integral_sqrt_mul_sqrt_le (a := a₀) (b := b₀) hJ₁_cont hJ₂_cont
      (fun _ ↦ integral_nonneg fun _ ↦ hM₁_nn _) (fun _ ↦ integral_nonneg fun _ ↦ hM₂_nn _)
    calc ∫ x in Ω, f x ^ 6
        = ∫ x₀ in Ioo a₀ b₀, ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, f (x₀, x₁, x₂) ^ 6 :=
          setIntegral_box_eq_iterated_012 (integrableOn_box_of_continuous (hf.pow 6))
      _ ≤ ∫ x₀ in Ioo a₀ b₀, Real.sqrt I₀ * (Real.sqrt (J₁ x₀) * Real.sqrt (J₂ x₀)) :=
          setIntegral_mono_on (integrableOn_Ioo_of_continuous hc_out)
            (integrableOn_Ioo_of_continuous
              (continuous_const.mul (hJ₁_cont.sqrt.mul hJ₂_cont.sqrt)))
            measurableSet_Ioo hstep2
      _ = Real.sqrt I₀ * ∫ x₀ in Ioo a₀ b₀, Real.sqrt (J₁ x₀) * Real.sqrt (J₂ x₀) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt I₀ * (Real.sqrt I₁ * Real.sqrt I₂) :=
          mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = Real.sqrt I₀ * Real.sqrt I₁ * Real.sqrt I₂ := by ring
  have hI0_eq : I₀ = (b₀ - a₀)⁻¹ * (∫ x in Ω, f x ^ 4) +
      ∫ x in Ω, |4 * f x ^ 3 * f₀ x| := by
    dsimp only [I₀, J₀, M₀]
    rw [iterated_split_linear hP0 hQ0]
    dsimp only
    rw [← setIntegral_box_eq_iterated_120 (F := fun x ↦ f x ^ 4)
        (integrableOn_box_of_continuous (hf.pow 4)),
      ← setIntegral_box_eq_iterated_120 (F := fun x ↦ |4 * f x ^ 3 * f₀ x|)
        (integrableOn_box_of_continuous (((continuous_const.mul (hf.pow 3)).mul hf₀).abs))]
  have hI1_eq : I₁ = (b₁ - a₁)⁻¹ * (∫ x in Ω, f x ^ 4) +
      ∫ x in Ω, |4 * f x ^ 3 * f₁ x| := by
    dsimp only [I₁, J₁, M₁]
    rw [iterated_split_linear hP1 hQ1]
    dsimp only
    rw [← setIntegral_box_eq_iterated_021 (F := fun x ↦ f x ^ 4)
        (integrableOn_box_of_continuous (hf.pow 4)),
      ← setIntegral_box_eq_iterated_021 (F := fun x ↦ |4 * f x ^ 3 * f₁ x|)
        (integrableOn_box_of_continuous (((continuous_const.mul (hf.pow 3)).mul hf₁).abs))]
  have hI2_eq : I₂ = (b₂ - a₂)⁻¹ * (∫ x in Ω, f x ^ 4) +
      ∫ x in Ω, |4 * f x ^ 3 * f₂ x| := by
    dsimp only [I₂, J₂, M₂]
    rw [iterated_split_linear hP2 hQ2]
    dsimp only
    rw [← setIntegral_box_eq_iterated_012 (F := fun x ↦ f x ^ 4)
        (integrableOn_box_of_continuous (hf.pow 4)),
      ← setIntegral_box_eq_iterated_012 (F := fun x ↦ |4 * f x ^ 3 * f₂ x|)
        (integrableOn_box_of_continuous (((continuous_const.mul (hf.pow 3)).mul hf₂).abs))]
  rwa [hI0_eq, hI1_eq, hI2_eq] at hS_le

/-- **3D Loomis–Whitney `H¹ ↪ L⁶` Sobolev inequality** on an arbitrary 3D Cartesian box
`Ω = Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂` for `C¹` functions:
`∫_Ω f⁶ ≤ (((b₀ - a₀)⁻¹ ‖f‖₂ + 4 ‖∂₀ f‖₂) ((b₁ - a₁)⁻¹ ‖f‖₂ + 4 ‖∂₁ f‖₂) *`
`((b₂ - a₂)⁻¹ ‖f‖₂ + 4 ‖∂₂ f‖₂))²`. -/
theorem integral_box_pow_six_le {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {f f₀ f₁ f₂ : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hd0 : ∀ x₁ x₂ t, HasDerivAt (fun s ↦ f (s, x₁, x₂)) (f₀ (t, x₁, x₂)) t)
    (hd1 : ∀ x₀ x₂ t, HasDerivAt (fun s ↦ f (x₀, s, x₂)) (f₁ (x₀, t, x₂)) t)
    (hd2 : ∀ x₀ x₁ t, HasDerivAt (fun s ↦ f (x₀, x₁, s)) (f₂ (x₀, x₁, t)) t) :
    let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
    ∫ x in Ω, f x ^ 6 ≤
      (((b₀ - a₀)⁻¹ * Real.sqrt (∫ x in Ω, f x ^ 2) +
          4 * Real.sqrt (∫ x in Ω, f₀ x ^ 2)) *
       ((b₁ - a₁)⁻¹ * Real.sqrt (∫ x in Ω, f x ^ 2) +
          4 * Real.sqrt (∫ x in Ω, f₁ x ^ 2)) *
       ((b₂ - a₂)⁻¹ * Real.sqrt (∫ x in Ω, f x ^ 2) +
          4 * Real.sqrt (∫ x in Ω, f₂ x ^ 2))) ^ 2 := by
  let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hS_le := integral_box_pow_six_le_sqrt_prod ha₀ ha₁ ha₂ hf hf₀ hf₁ hf₂ hd0 hd1 hd2
  set S := ∫ x in Ω, f x ^ 6
  set F2 := ∫ x in Ω, f x ^ 2
  set I₀ := (b₀ - a₀)⁻¹ * (∫ x in Ω, f x ^ 4) + ∫ x in Ω, |4 * f x ^ 3 * f₀ x|
  set I₁ := (b₁ - a₁)⁻¹ * (∫ x in Ω, f x ^ 4) + ∫ x in Ω, |4 * f x ^ 3 * f₁ x|
  set I₂ := (b₂ - a₂)⁻¹ * (∫ x in Ω, f x ^ 4) + ∫ x in Ω, |4 * f x ^ 3 * f₂ x|
  have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _
  have hF2_nn : 0 ≤ F2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hF4_nn : 0 ≤ ∫ x in Ω, f x ^ 4 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _
  have hF4_le : ∫ x in Ω, f x ^ 4 ≤ Real.sqrt F2 * Real.sqrt S := by
    have h4 := sq_integral_pow_four_le (μ := volume.restrict Ω)
      (integrableOn_box_of_continuous (hf.pow 2))
      (integrableOn_box_of_continuous (hf.pow 4))
      (integrableOn_box_of_continuous (hf.pow 6))
    rw [← Real.sqrt_mul hF2_nn, ← Real.sqrt_sq hF4_nn]
    exact Real.sqrt_le_sqrt h4
  have hderiv_cs : ∀ (g : ℝ × ℝ × ℝ → ℝ), Continuous g →
      ∫ x in Ω, |4 * f x ^ 3 * g x| ≤ 4 * Real.sqrt S * Real.sqrt (∫ x in Ω, g x ^ 2) :=
    fun g hg ↦ by
      have hrew : (fun x ↦ |4 * f x ^ 3 * g x|) = fun x ↦ 4 * (|f x| ^ 3 * |g x|) := by
        ext x; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, mul_assoc]
      rw [hrew, integral_const_mul]
      have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict Ω)
        (f := fun x ↦ |f x| ^ 3) (g := fun x ↦ |g x|)
        (integrableOn_box_of_continuous ((hf.abs.pow 3).pow 2))
        (integrableOn_box_of_continuous (hg.abs.pow 2))
        (integrableOn_box_of_continuous ((hf.abs.pow 3).mul hg.abs))
      have hr1 : (fun x ↦ (|f x| ^ 3) ^ 2) = fun x ↦ f x ^ 6 := by
        ext x; calc (|f x| ^ 3) ^ 2 = (|f x| ^ 2) ^ 3 := by ring
          _ = (f x ^ 2) ^ 3 := by rw [sq_abs]
          _ = f x ^ 6 := by ring
      have hr2 : (fun x ↦ |g x| ^ 2) = fun x ↦ g x ^ 2 := by ext x; exact sq_abs _
      rw [hr1, hr2] at hcs
      linarith
  set A₀ := (b₀ - a₀)⁻¹ * Real.sqrt F2 + 4 * Real.sqrt (∫ x in Ω, f₀ x ^ 2)
  set A₁ := (b₁ - a₁)⁻¹ * Real.sqrt F2 + 4 * Real.sqrt (∫ x in Ω, f₁ x ^ 2)
  set A₂ := (b₂ - a₂)⁻¹ * Real.sqrt F2 + 4 * Real.sqrt (∫ x in Ω, f₂ x ^ 2)
  have hl0 : 0 ≤ b₀ - a₀ := by linarith
  have hl1 : 0 ≤ b₁ - a₁ := by linarith
  have hl2 : 0 ≤ b₂ - a₂ := by linarith
  have hI0_le : I₀ ≤ Real.sqrt S * A₀ := by
    have h1 := mul_le_mul_of_nonneg_left hF4_le (inv_nonneg.mpr hl0)
    have h2 := hderiv_cs f₀ hf₀
    dsimp only [I₀, A₀]; linarith
  have hI1_le : I₁ ≤ Real.sqrt S * A₁ := by
    have h1 := mul_le_mul_of_nonneg_left hF4_le (inv_nonneg.mpr hl1)
    have h2 := hderiv_cs f₁ hf₁
    dsimp only [I₁, A₁]; linarith
  have hI2_le : I₂ ≤ Real.sqrt S * A₂ := by
    have h1 := mul_le_mul_of_nonneg_left hF4_le (inv_nonneg.mpr hl2)
    have h2 := hderiv_cs f₂ hf₂
    dsimp only [I₂, A₂]; linarith
  have hI0_nn : 0 ≤ I₀ := add_nonneg (mul_nonneg (inv_nonneg.mpr hl0) hF4_nn)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hI1_nn : 0 ≤ I₁ := add_nonneg (mul_nonneg (inv_nonneg.mpr hl1) hF4_nn)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hI2_nn : 0 ≤ I₂ := add_nonneg (mul_nonneg (inv_nonneg.mpr hl2) hF4_nn)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hS2 : S ^ 2 ≤ (Real.sqrt S) ^ 3 * (A₀ * A₁ * A₂) := by
    calc S ^ 2 ≤ (Real.sqrt I₀ * Real.sqrt I₁ * Real.sqrt I₂) ^ 2 :=
          pow_le_pow_left₀ hS_nn hS_le 2
      _ = I₀ * I₁ * I₂ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hI0_nn, Real.sq_sqrt hI1_nn, Real.sq_sqrt hI2_nn]
      _ ≤ (Real.sqrt S * A₀) * (Real.sqrt S * A₁) * (Real.sqrt S * A₂) := by gcongr
      _ = (Real.sqrt S) ^ 3 * (A₀ * A₁ * A₂) := by ring
  have hS4 : S ^ 4 ≤ S ^ 3 * (A₀ * A₁ * A₂) ^ 2 := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((Real.sqrt S) ^ 3 * (A₀ * A₁ * A₂)) ^ 2 := by gcongr
      _ = (Real.sqrt S ^ 2) ^ 3 * (A₀ * A₁ * A₂) ^ 2 := by ring
      _ = S ^ 3 * (A₀ * A₁ * A₂) ^ 2 := by rw [Real.sq_sqrt hS_nn]
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · change S ≤ (A₀ * A₁ * A₂) ^ 2
    rw [← hS0]
    exact sq_nonneg _
  · exact le_of_mul_le_mul_left
      (by linarith : S ^ 3 * S ≤ S ^ 3 * (A₀ * A₁ * A₂) ^ 2) (pow_pos hSpos 3)

/-- Constant in the additive 3D `H¹ ↪ L⁶` Sobolev inequality on a box with side lengths
`l₀, l₁, l₂`: `8 (l₀⁻² + 16) (l₁⁻² + 16) (l₂⁻² + 16)`. -/
@[expose] def boxSobolevSixConst (l₀ l₁ l₂ : ℝ) : ℝ :=
  8 * (l₀⁻¹ ^ 2 + 16) * (l₁⁻¹ ^ 2 + 16) * (l₂⁻¹ ^ 2 + 16)

/-- Nonnegativity of `boxSobolevSixConst`. -/
theorem boxSobolevSixConst_nonneg (l₀ l₁ l₂ : ℝ) : 0 ≤ boxSobolevSixConst l₀ l₁ l₂ := by
  unfold boxSobolevSixConst; positivity

/-- Additive 3D Loomis–Whitney `H¹ ↪ L⁶` Sobolev inequality on an arbitrary 3D Cartesian box
`Ω = Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`:
`∫_Ω f⁶ ≤ boxSobolevSixConst (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) *`
`(‖f‖₂² + ‖∂₀ f‖₂² + ‖∂₁ f‖₂² + ‖∂₂ f‖₂²)³`. -/
theorem integral_box_pow_six_le_h1 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {f f₀ f₁ f₂ : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hd0 : ∀ x₁ x₂ t, HasDerivAt (fun s ↦ f (s, x₁, x₂)) (f₀ (t, x₁, x₂)) t)
    (hd1 : ∀ x₀ x₂ t, HasDerivAt (fun s ↦ f (x₀, s, x₂)) (f₁ (x₀, t, x₂)) t)
    (hd2 : ∀ x₀ x₁ t, HasDerivAt (fun s ↦ f (x₀, x₁, s)) (f₂ (x₀, x₁, t)) t) :
    let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
    ∫ x in Ω, f x ^ 6 ≤
      boxSobolevSixConst (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) *
        ((∫ x in Ω, f x ^ 2) + (∫ x in Ω, f₀ x ^ 2) +
          (∫ x in Ω, f₁ x ^ 2) + (∫ x in Ω, f₂ x ^ 2)) ^ 3 := by
  let Ω := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hbase := integral_box_pow_six_le ha₀ ha₁ ha₂ hf hf₀ hf₁ hf₂ hd0 hd1 hd2
  set F := ∫ x in Ω, f x ^ 2
  set D₀ := ∫ x in Ω, f₀ x ^ 2
  set D₁ := ∫ x in Ω, f₁ x ^ 2
  set D₂ := ∫ x in Ω, f₂ x ^ 2
  set H := F + D₀ + D₁ + D₂
  have hF : 0 ≤ F := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₁ : 0 ≤ D₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₂ : 0 ≤ D₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpair : ∀ (c d x y : ℝ), 0 ≤ x → 0 ≤ y → x + y ≤ H →
      (c * Real.sqrt x + d * Real.sqrt y) ^ 2 ≤ 2 * (c ^ 2 + d ^ 2) * H := by
    intro c d x y hx hy hxy
    have hsq : (c * Real.sqrt x + d * Real.sqrt y) ^ 2 ≤ 2 * (c ^ 2 * x + d ^ 2 * y) := by
      have hdiff : 2 * (c ^ 2 * Real.sqrt x ^ 2 + d ^ 2 * Real.sqrt y ^ 2) -
          (c * Real.sqrt x + d * Real.sqrt y) ^ 2 =
          (c * Real.sqrt x - d * Real.sqrt y) ^ 2 := by ring
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at hdiff
      nlinarith [sq_nonneg (c * Real.sqrt x - d * Real.sqrt y)]
    have hxy' : c ^ 2 * x + d ^ 2 * y ≤ (c ^ 2 + d ^ 2) * H := by
      nlinarith [sq_nonneg c, sq_nonneg d]
    linarith
  have h0 := hpair (b₀ - a₀)⁻¹ 4 F D₀ hF hD₀ (by linarith)
  have h1 := hpair (b₁ - a₁)⁻¹ 4 F D₁ hF hD₁ (by linarith)
  have h2 := hpair (b₂ - a₂)⁻¹ 4 F D₂ hF hD₂ (by linarith)
  have hmul : (((b₀ - a₀)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₀) *
      ((b₁ - a₁)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₁) *
      ((b₂ - a₂)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₂)) ^ 2 ≤
      boxSobolevSixConst (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) * H ^ 3 := by
    rw [mul_pow, mul_pow]
    calc ((b₀ - a₀)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₀) ^ 2 *
          ((b₁ - a₁)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₁) ^ 2 *
          ((b₂ - a₂)⁻¹ * Real.sqrt F + 4 * Real.sqrt D₂) ^ 2
        ≤ (2 * ((b₀ - a₀)⁻¹ ^ 2 + 4 ^ 2) * H) * (2 * ((b₁ - a₁)⁻¹ ^ 2 + 4 ^ 2) * H) *
            (2 * ((b₂ - a₂)⁻¹ ^ 2 + 4 ^ 2) * H) := by gcongr
      _ = boxSobolevSixConst (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) * H ^ 3 := by
          unfold boxSobolevSixConst; ring
  exact hbase.trans hmul

end LoomisWhitney3D

/-! ### 3. Specializations to `TauCeti.PDE.periodicBox` -/

section PeriodicBoxCorollaries

private def toEuclid3 (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

private lemma continuous_toEuclid3 : Continuous toEuclid3 :=
  (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd)

private lemma setIntegral_periodicBox_eq_box {L₁ L₂ h : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) :
    ∫ x in periodicBox L₁ L₂ h, g x =
      ∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂ ×ˢ Ioo (-h) h, g (toEuclid3 p) := by
  rw [setIntegral_periodicBox_eq_iterated_012 (integrableOn_periodicBox_of_continuous hg),
    setIntegral_box_eq_iterated_012 (F := fun p ↦ g (toEuclid3 p))
      (integrableOn_box_of_continuous (hg.comp continuous_toEuclid3))]
  rfl

/-- **3D Loomis–Whitney `H¹ ↪ L⁶` Sobolev inequality** on `periodicBox L₁ L₂ h` for `C¹`
functions:
`∫_Ω f⁶ ≤ ((L₁⁻¹ ‖f‖₂ + 4 ‖∂₀ f‖₂) (L₂⁻¹ ‖f‖₂ + 4 ‖∂₁ f‖₂) ((2h)⁻¹ ‖f‖₂ + 4 ‖∂₂ f‖₂))²`. -/
theorem integral_periodicBox_pow_six_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hd0 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hd1 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 1 s)) (f₁ (replaceCoord x 1 t)) t)
    (hd2 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 2 s)) (f₂ (replaceCoord x 2 t)) t) :
    ∫ x in periodicBox L₁ L₂ h, f x ^ 6 ≤
      ((L₁⁻¹ * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
          4 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2)) *
       (L₂⁻¹ * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
          4 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₁ x ^ 2)) *
       ((2 * h)⁻¹ * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
          4 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₂ x ^ 2))) ^ 2 := by
  have hf' : Continuous (fun p ↦ f (toEuclid3 p)) := hf.comp continuous_toEuclid3
  have hf₀' : Continuous (fun p ↦ f₀ (toEuclid3 p)) := hf₀.comp continuous_toEuclid3
  have hf₁' : Continuous (fun p ↦ f₁ (toEuclid3 p)) := hf₁.comp continuous_toEuclid3
  have hf₂' : Continuous (fun p ↦ f₂ (toEuclid3 p)) := hf₂.comp continuous_toEuclid3
  have hbox := integral_box_pow_six_le (a₀ := 0) (b₀ := L₁) (a₁ := 0) (b₁ := L₂)
    (a₂ := -h) (b₂ := h) hL₁ hL₂ (by linarith) hf' hf₀' hf₁' hf₂'
    (fun x₁ x₂ t ↦ by
      have hd := hd0 (WithLp.toLp 2 ![0, x₁, x₂]) t
      simpa only [toEuclid3, replaceCoord_zero_vec] using hd)
    (fun x₀ x₂ t ↦ by
      have hd := hd1 (WithLp.toLp 2 ![x₀, 0, x₂]) t
      simpa only [toEuclid3, replaceCoord_one_vec] using hd)
    (fun x₀ x₁ t ↦ by
      have hd := hd2 (WithLp.toLp 2 ![x₀, x₁, 0]) t
      simpa only [toEuclid3, replaceCoord_two_vec] using hd)
  dsimp only at hbox
  have hlen2 : h - -h = 2 * h := by ring
  rw [sub_zero, sub_zero, hlen2] at hbox
  rwa [setIntegral_periodicBox_eq_box (g := fun x ↦ f x ^ 6) (hf.pow 6),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f x ^ 2) (hf.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₀ x ^ 2) (hf₀.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₁ x ^ 2) (hf₁.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₂ x ^ 2) (hf₂.pow 2)]

/-- Simplified `H¹ ↪ L⁶` constant on `periodicBox L₁ L₂ h`:
`8 (L₁⁻² + 16) (L₂⁻² + 16) ((2h)⁻² + 16)`. -/
@[expose] def loomisSixConst (L₁ L₂ h : ℝ) : ℝ :=
  boxSobolevSixConst L₁ L₂ (2 * h)

/-- Nonnegativity of `loomisSixConst`. -/
theorem loomisSixConst_nonneg (L₁ L₂ h : ℝ) : 0 ≤ loomisSixConst L₁ L₂ h :=
  boxSobolevSixConst_nonneg L₁ L₂ (2 * h)

/-- Additive `H¹ ↪ L⁶` Sobolev inequality on `periodicBox L₁ L₂ h`:
`∫_Ω f⁶ ≤ loomisSixConst L₁ L₂ h * (‖f‖₂² + ‖∂₀ f‖₂² + ‖∂₁ f‖₂² + ‖∂₂ f‖₂²)³`. -/
theorem integral_periodicBox_pow_six_le_h1 {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hd0 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hd1 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 1 s)) (f₁ (replaceCoord x 1 t)) t)
    (hd2 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 2 s)) (f₂ (replaceCoord x 2 t)) t) :
    ∫ x in periodicBox L₁ L₂ h, f x ^ 6 ≤
      loomisSixConst L₁ L₂ h *
        ((∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
          (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) +
          (∫ x in periodicBox L₁ L₂ h, f₁ x ^ 2) +
          (∫ x in periodicBox L₁ L₂ h, f₂ x ^ 2)) ^ 3 := by
  have hf' : Continuous (fun p ↦ f (toEuclid3 p)) := hf.comp continuous_toEuclid3
  have hf₀' : Continuous (fun p ↦ f₀ (toEuclid3 p)) := hf₀.comp continuous_toEuclid3
  have hf₁' : Continuous (fun p ↦ f₁ (toEuclid3 p)) := hf₁.comp continuous_toEuclid3
  have hf₂' : Continuous (fun p ↦ f₂ (toEuclid3 p)) := hf₂.comp continuous_toEuclid3
  have hbox := integral_box_pow_six_le_h1 (a₀ := 0) (b₀ := L₁) (a₁ := 0) (b₁ := L₂)
    (a₂ := -h) (b₂ := h) hL₁ hL₂ (by linarith) hf' hf₀' hf₁' hf₂'
    (fun x₁ x₂ t ↦ by
      have hd := hd0 (WithLp.toLp 2 ![0, x₁, x₂]) t
      simpa only [toEuclid3, replaceCoord_zero_vec] using hd)
    (fun x₀ x₂ t ↦ by
      have hd := hd1 (WithLp.toLp 2 ![x₀, 0, x₂]) t
      simpa only [toEuclid3, replaceCoord_one_vec] using hd)
    (fun x₀ x₁ t ↦ by
      have hd := hd2 (WithLp.toLp 2 ![x₀, x₁, 0]) t
      simpa only [toEuclid3, replaceCoord_two_vec] using hd)
  dsimp only at hbox
  have hlen2 : h - -h = 2 * h := by ring
  rw [sub_zero, sub_zero, hlen2] at hbox
  rw [loomisSixConst, setIntegral_periodicBox_eq_box (g := fun x ↦ f x ^ 6) (hf.pow 6),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f x ^ 2) (hf.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₀ x ^ 2) (hf₀.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₁ x ^ 2) (hf₁.pow 2),
    setIntegral_periodicBox_eq_box (g := fun x ↦ f₂ x ^ 2) (hf₂.pow 2)]
  exact hbox

/-- Young-type `L⁶–L²` trilinear integral bound on `periodicBox L₁ L₂ h` for continuous functions:
for `η > 0`, with `∫ f⁶ ≤ M₆`, `∫ g² ≤ G₂`, `∫ g⁶ ≤ K_S (G₂ + D)³`, and `∫ k² ≤ D`,
`∫ |f| |g| |k| ≤ η D + η G₂ + (27 (1 + K_S M₆²) / (256 η³)) G₂`. -/
theorem integral_periodicBox_trilinear_le {L₁ L₂ h : ℝ}
    {f g k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    {M₆ G₂ K_S D η : ℝ} (hG₂ : 0 ≤ G₂) (hKS : 0 ≤ K_S) (hD : 0 ≤ D)
    (hη : 0 < η)
    (hf6 : ∫ x in periodicBox L₁ L₂ h, f x ^ 6 ≤ M₆)
    (hg2 : ∫ x in periodicBox L₁ L₂ h, g x ^ 2 ≤ G₂)
    (hg6 : ∫ x in periodicBox L₁ L₂ h, g x ^ 6 ≤ K_S * (G₂ + D) ^ 3)
    (hk2 : ∫ x in periodicBox L₁ L₂ h, k x ^ 2 ≤ D) :
    ∫ x in periodicBox L₁ L₂ h, |f x| * |g x| * |k x| ≤
      η * D + η * G₂ + (27 * (1 + K_S * M₆ ^ 2) / (256 * η ^ 3)) * G₂ :=
  integral_abs_trilinear_young_le (μ := volume.restrict (periodicBox L₁ L₂ h))
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    (integrableOn_periodicBox_of_continuous (hf.pow 6))
    (integrableOn_periodicBox_of_continuous (hg.pow 2))
    (integrableOn_periodicBox_of_continuous (hg.pow 6))
    (integrableOn_periodicBox_of_continuous (hk.pow 2))
    hG₂ hKS hD hη hf6 hg2 hg6 hk2

end PeriodicBoxCorollaries

end PaperLib.Analysis.PDE
