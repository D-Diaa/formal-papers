/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.Duality
public import PaperLib.Analysis.Complex.AnalyticBesov.Parseval

import PaperLib.Analysis.Interpolation.MixedRieszThorin
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Littlewood–Paley Embeddings $\mathcal{B}^0_{p,p} \hookrightarrow H^p \hookrightarrow H^1$

Establishes the Littlewood–Paley embeddings between `Complex.DiskAnalyticBesovSpace` and
`Complex.DiskHardySpace` for `1 ≤ p ≤ 2`, building on `Parseval` and `Duality`.

## Main declarations

* `Complex.cauchyTransform`, `hasDerivAt_cauchyTransform`, `hasSum_cauchyTransform`,
  `analyticBesovESeminorm_cauchyTransform_le`: Cauchy–Szegő derivative operator and mixed
  Riesz–Thorin interpolation (`2 ≤ p' ≤ ∞`).
* `Complex.radialMean_le_of_besov`, `Complex.DiskAnalyticBesovSpace.toDiskHardySpace`,
  `Complex.DiskHardySpace.toDiskHardySpaceOne`,
  `Complex.DiskAnalyticBesovSpace.toDiskHardySpaceOne`: Littlewood–Paley embedding
  $\mathcal{B}^0_{p,p} \hookrightarrow H^p \hookrightarrow H^1$ ($1 \le p \le 2$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Shared Private Helpers -/

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma continuous_radialSlice_aux {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
  hg.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hr0 hr1)

private lemma summable_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have h0 := summable_geometric_of_lt_one hr0 hr1
  exact (h1.add h0).congr fun n ↦ by simp [add_mul]

private lemma integral_fourier_int_eq (m : ℤ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) m θ : ℂ) ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases hm : m = 0
  · subst hm; simp [MeasureTheory.probReal_univ]
  · have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-m)
    rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hm)] at hc
    simpa [fourierCoeff, fourier_neg, smul_eq_mul, hm] using hc

/-! ### Section 3: Cauchy–Szegő Derivative Operator, Mixed Riesz–Thorin, and
$\mathcal{B}^0_{p,p} \hookrightarrow H^p \hookrightarrow H^1$ ($1 \le p \le 2$) -/

section LittlewoodPaleyEmbedding

/-- The Cauchy–Szegő integral transform of `g : AddCircle 1 → ℂ` on the unit disc:
`(cauchyTransform g)(z) = ∫ w, g w / (1 - z * star (circleChar w)) ∂unitCircleMeasure`. -/
def cauchyTransform (g : AddCircle (1 : ℝ) → ℂ) (z : ℂ) : ℂ :=
  ∫ w : AddCircle (1 : ℝ),
    g w / (1 - z * star (PolydiscHardyCore.circleChar w)) ∂PolydiscHardyCore.unitCircleMeasure

/-- Defining integral formula for `cauchyTransform`. -/
theorem cauchyTransform_def (g : AddCircle (1 : ℝ) → ℂ) (z : ℂ) :
    cauchyTransform g z = ∫ w : AddCircle (1 : ℝ),
      g w / (1 - z * star (PolydiscHardyCore.circleChar w))
        ∂PolydiscHardyCore.unitCircleMeasure := rfl

private lemma norm_one_sub_mul_star_circleChar_ge {z : ℂ} (w : AddCircle (1 : ℝ)) :
    1 - ‖z‖ ≤ ‖1 - z * star (PolydiscHardyCore.circleChar w)‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (z * star (PolydiscHardyCore.circleChar w))
  rwa [norm_one, norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, mul_one] at h1

private lemma one_sub_mul_star_circleChar_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (w : AddCircle (1 : ℝ)) : 1 - z * star (PolydiscHardyCore.circleChar w) ≠ 0 := fun h0 ↦ by
  have hge := norm_one_sub_mul_star_circleChar_ge (z := z) w
  rw [h0, norm_zero] at hge; linarith [mem_ball_zero_iff.mp hz]

/-- Derivative formula for `cauchyTransform g` for `g ∈ L¹(unitCircleMeasure)` on `ball 0 1`. -/
theorem hasDerivAt_cauchyTransform {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g PolydiscHardyCore.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (cauchyTransform g)
      (∫ w : AddCircle (1 : ℝ),
        g w * star (PolydiscHardyCore.circleChar w) /
          (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure) z := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set δ : ℝ := (1 - ‖z‖) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hsub : ball z δ ⊆ ball (0 : ℂ) 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    have hd : ‖x - z‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hx
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    dsimp [δ] at hd ⊢; linarith
  have hden_lb : ∀ x ∈ ball z δ, ∀ w : AddCircle (1 : ℝ),
      δ ≤ ‖1 - x * star (PolydiscHardyCore.circleChar w)‖ := fun x hx w ↦ by
    have hd : ‖x - z‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hx
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    have hge := norm_one_sub_mul_star_circleChar_ge (z := x) w
    have h1 : 1 - ‖z‖ = 2 * δ := by dsimp [δ]; ring
    linarith
  let F : ℂ → AddCircle (1 : ℝ) → ℂ :=
    fun x w ↦ g w / (1 - x * star (PolydiscHardyCore.circleChar w))
  let F' : ℂ → AddCircle (1 : ℝ) → ℂ :=
    fun x w ↦ g w * star (PolydiscHardyCore.circleChar w) /
      (1 - x * star (PolydiscHardyCore.circleChar w)) ^ 2
  have hstar_c : Continuous fun w : AddCircle (1 : ℝ) ↦ star (PolydiscHardyCore.circleChar w) :=
    continuous_star.comp PolydiscHardyCore.continuous_circleChar
  have hF_meas : ∀ x ∈ ball z δ, AEStronglyMeasurable (F x) μ := fun x hx ↦
    hg.aestronglyMeasurable.mul
      (((continuous_const.sub (continuous_const.mul hstar_c)).inv₀
        fun w ↦ one_sub_mul_star_circleChar_ne_zero (hsub hx) w).aestronglyMeasurable)
  have hF_int : Integrable (F z) μ :=
    Integrable.mono' (hg.norm.const_mul δ⁻¹) (hF_meas z (mem_ball_self hδ0))
      (Eventually.of_forall fun w ↦ by
        dsimp [F]; rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ hδ0 (hden_lb z (mem_ball_self hδ0) w)) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (F' z) μ :=
    (hg.aestronglyMeasurable.mul hstar_c.aestronglyMeasurable).mul
      ((((continuous_const.sub (continuous_const.mul hstar_c)).pow 2).inv₀
        fun w ↦ pow_ne_zero 2 (one_sub_mul_star_circleChar_ne_zero hz w)).aestronglyMeasurable)
  have h_bound : ∀ᵐ w ∂μ, ∀ x ∈ ball z δ, ‖F' x w‖ ≤ (δ ^ 2)⁻¹ * ‖g w‖ := by
    filter_upwards with w x hx; dsimp [F']
    rw [norm_div, norm_mul, Complex.norm_conj, PolydiscHardyCore.norm_circleChar, mul_one,
      norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le (hden_lb x hx w) 2)) (norm_nonneg _)
  have h_diff : ∀ᵐ w ∂μ, ∀ x ∈ ball z δ, HasDerivAt (F · w) (F' x w) x := by
    filter_upwards with w x hx
    have hden : HasDerivAt (fun y : ℂ ↦ 1 - y * star (PolydiscHardyCore.circleChar w))
        (-star (PolydiscHardyCore.circleChar w)) x := by
      convert ((hasDerivAt_id x).mul_const
        (star (PolydiscHardyCore.circleChar w))).const_sub (1 : ℂ)
      all_goals simp
    refine ((hasDerivAt_const x (g w)).div hden
      (one_sub_mul_star_circleChar_ne_zero (hsub hx) w)).congr_deriv ?_
    dsimp [F']; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z hδ0) (Eventually.mono (Metric.ball_mem_nhds z hδ0) hF_meas) hF_int
    hF'_meas h_bound (hg.norm.const_mul (δ ^ 2)⁻¹) h_diff
  exact hmain.2

/-- Taylor series of `cauchyTransform g` on `Metric.ball (0 : ℂ) 1` for `g ∈ L¹`. -/
theorem hasSum_cauchyTransform {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g PolydiscHardyCore.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (∫ w : AddCircle (1 : ℝ), g w * star (PolydiscHardyCore.circleChar w) ^ n
        ∂PolydiscHardyCore.unitCircleMeasure) * z ^ n) (cauchyTransform g z) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let term : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun n w ↦ g w * star (PolydiscHardyCore.circleChar w) ^ n * z ^ n
  have hnorm_term : ∀ n w, ‖term n w‖ = ‖z‖ ^ n * ‖g w‖ := fun n w ↦ by
    dsimp [term]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
      PolydiscHardyCore.norm_circleChar, one_pow, mul_one, mul_comm]
  have hterm_int : ∀ n : ℕ, Integrable (term n) μ := fun n ↦
    Integrable.mono' (hg.norm.const_mul (‖z‖ ^ n))
      ((hg.aestronglyMeasurable.mul
        ((continuous_star.comp
          PolydiscHardyCore.continuous_circleChar).pow n).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
      (Eventually.of_forall fun w ↦ (hnorm_term n w).le)
  have hsum_int : Summable fun n : ℕ ↦ ∫ w, ‖term n w‖ ∂μ := by
    refine ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right (∫ w, ‖g w‖ ∂μ)).congr
      fun n ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ (hnorm_term n w).symm)
  have htsum_pt : ∀ w : AddCircle (1 : ℝ),
      ∑' n : ℕ, term n w = g w / (1 - z * star (PolydiscHardyCore.circleChar w)) := fun w ↦ by
    have hu1 : ‖z * star (PolydiscHardyCore.circleChar w)‖ < 1 := by
      rw [norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, mul_one]; exact hz1
    have hgeo := hasSum_geometric_of_norm_lt_one hu1
    rw [div_eq_mul_inv, ← (hgeo.mul_left (g w)).tsum_eq]
    exact tsum_congr fun n ↦ by dsimp [term]; rw [mul_pow]; ring
  have hhas := hasSum_integral_of_summable_integral_norm hterm_int hsum_int
  rw [show (∫ w, ∑' n, term n w ∂μ) = cauchyTransform g z from
    integral_congr_ae (Eventually.of_forall htsum_pt)] at hhas
  exact hhas.congr_fun fun n ↦ by dsimp [term]; rw [integral_mul_const]

private lemma hasSum_deriv_cauchyTransform {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g PolydiscHardyCore.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (((n : ℂ) + 1) * ∫ w : AddCircle (1 : ℝ),
        g w * star (PolydiscHardyCore.circleChar w) ^ (n + 1)
          ∂PolydiscHardyCore.unitCircleMeasure) * z ^ n) (deriv (cauchyTransform g) z) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let term : ℕ → AddCircle (1 : ℝ) → ℂ := fun n w ↦
    (((n : ℂ) + 1) * g w * star (PolydiscHardyCore.circleChar w) ^ (n + 1)) * z ^ n
  have hnorm_term : ∀ n w, ‖term n w‖ = (((n : ℝ) + 1) * ‖z‖ ^ n) * ‖g w‖ := fun n w ↦ by
    dsimp [term]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
      PolydiscHardyCore.norm_circleChar, one_pow, mul_one,
      show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (n + 1)]
    ring
  have hterm_int : ∀ n : ℕ, Integrable (term n) μ := fun n ↦
    Integrable.mono' (hg.norm.const_mul (((n : ℝ) + 1) * ‖z‖ ^ n))
      (((aestronglyMeasurable_const.mul hg.aestronglyMeasurable).mul
        ((continuous_star.comp
          PolydiscHardyCore.continuous_circleChar).pow (n + 1)).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
      (Eventually.of_forall fun w ↦ (hnorm_term n w).le)
  have hsum_int : Summable fun n : ℕ ↦ ∫ w, ‖term n w‖ ∂μ := by
    refine ((summable_add_one_mul_pow (norm_nonneg z) hz1).mul_right (∫ w, ‖g w‖ ∂μ)).congr
      fun n ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ (hnorm_term n w).symm)
  have htsum_pt : ∀ w : AddCircle (1 : ℝ),
      ∑' n : ℕ, term n w = g w * star (PolydiscHardyCore.circleChar w) /
        (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2 := fun w ↦ by
    set u : ℂ := z * star (PolydiscHardyCore.circleChar w)
    have hu1 : ‖u‖ < 1 := by
      dsimp [u]
      rw [norm_mul, Complex.norm_conj, PolydiscHardyCore.norm_circleChar, mul_one]; exact hz1
    have hinv_sq : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * u ^ n) ((1 - u) ^ 2)⁻¹ := by
      have hsum_add := (hasSum_coe_mul_geometric_of_norm_lt_one hu1).add
        (hasSum_geometric_of_norm_lt_one hu1)
      have hne : 1 - u ≠ 0 := one_sub_mul_star_circleChar_ne_zero hz w
      have hval : u / (1 - u) ^ 2 + (1 - u)⁻¹ = ((1 - u) ^ 2)⁻¹ := by field_simp [hne]; ring
      rw [hval] at hsum_add
      exact hsum_add.congr_fun fun n ↦ by ring
    rw [div_eq_mul_inv,
      ← (hinv_sq.mul_left (g w * star (PolydiscHardyCore.circleChar w))).tsum_eq]
    exact tsum_congr fun n ↦ by dsimp [term, u]; rw [mul_pow, pow_succ]; ring
  rw [(hasDerivAt_cauchyTransform hg hz).deriv]
  have hhas := hasSum_integral_of_summable_integral_norm hterm_int hsum_int
  rw [show (∫ w, ∑' n, term n w ∂μ) = ∫ w, g w * star (PolydiscHardyCore.circleChar w) /
      (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2 ∂μ from
    integral_congr_ae (Eventually.of_forall htsum_pt)] at hhas
  exact hhas.congr_fun fun n ↦ by
    dsimp [term]; rw [integral_mul_const]; congr 1; simp_rw [mul_assoc]; rw [integral_const_mul]

private def besovRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun ρ ↦ ENNReal.ofReal (1 - ρ)⁻¹

private instance sigmaFinite_besovRadialMeasure : SigmaFinite besovRadialMeasure :=
  SigmaFinite.withDensity_ofReal _

private lemma ae_mem_Ioo_besovRadialMeasure : ∀ᵐ ρ ∂besovRadialMeasure, ρ ∈ Ioo (0 : ℝ) 1 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)

private lemma eProdLpNorm_besovRadial_eq {r : ℝ≥0∞} (hr1 : 1 ≤ r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    eProdLpNorm (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((1 - p.1 : ℝ) : ℂ) * deriv F ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      r r besovRadialMeasure PolydiscHardyCore.unitCircleMeasure =
      analyticBesovESeminorm r r F := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rw [eProdLpNorm_def]
  have hsec_ae : (fun ρ : ℝ ↦ eLpNorm (fun θ : AddCircle (1 : ℝ) ↦
        ((1 - ρ : ℝ) : ℂ) * deriv F ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) r μ) =ᵐ[
      besovRadialMeasure] fun ρ ↦ ENNReal.ofReal (1 - ρ) * radialSliceELpNorm r (deriv F) ρ :=
    ae_mem_Ioo_besovRadialMeasure.mono fun ρ hρ ↦ by
      dsimp only; rw [radialSliceELpNorm_def]
      have hmul_eq : (fun θ : AddCircle (1 : ℝ) ↦
          ((1 - ρ : ℝ) : ℂ) * deriv F ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) =
          ((1 - ρ : ℝ) : ℂ) • fun θ : AddCircle (1 : ℝ) ↦
            deriv F ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) := rfl
      rw [hmul_eq, eLpNorm_const_smul, ← ofReal_norm,
        Complex.norm_of_nonneg (sub_nonneg.mpr hρ.2.le)]
  rw [eLpNorm_congr_ae hsec_ae]
  have hmeas_g : AEMeasurable (fun ρ : ℝ ↦
      ENNReal.ofReal (1 - ρ) * radialSliceELpNorm r (deriv F) ρ) besovRadialMeasure :=
    ((measurable_const.sub measurable_id).ennreal_ofReal.aemeasurable.mul
      (aemeasurable_radialSliceELpNorm r (hF.deriv isOpen_ball))).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rw [eLpNorm_exponent_top hmeas_g.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm,
      analyticBesovESeminorm_top]; simp only [eNorm_eq_self]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_mem_Ioo_besovRadialMeasure] with ρ hρ
      exact le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.1) * radialSliceELpNorm ⊤ (deriv F) s.1) ⟨ρ, hρ⟩
    · refine iSup_le fun ⟨ρ₀, hρ₀⟩ ↦ ?_
      by_contra hlt; push Not at hlt
      set M := essSup (fun ρ : ℝ ↦ ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ)
        besovRadialMeasure
      have hae_vol : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ ≤ M := by
        have hae : ∀ᵐ ρ ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun ρ ↦
            ENNReal.ofReal (1 - ρ)⁻¹),
            ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ ≤ M := ae_le_essSup
        rw [ae_withDensity_iff (f := fun ρ : ℝ ↦ ENNReal.ofReal (1 - ρ)⁻¹) (by fun_prop)] at hae
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with ρ hρ hmem
        exact hρ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hmem.2))).ne'
      have hfin_ρ₀ : radialSliceELpNorm ⊤ (deriv F) ρ₀ ≠ ⊤ :=
        (radialSliceELpNorm_lt_top ⊤ (hF.deriv isOpen_ball).continuousOn hρ₀.1.le hρ₀.2).ne
      have hcont_l : ContinuousAt (fun ρ : ℝ ↦
          ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ₀) ρ₀ :=
        ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt)
          (Or.inr hfin_ρ₀)
      obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp (hcont_l.eventually (Ioi_mem_nhds hlt))
      set b : ℝ := min 1 (ρ₀ + ε)
      have hρ₀b : ρ₀ < b := lt_min hρ₀.2 (by linarith)
      have hIoo_sub : Ioo ρ₀ b ⊆ Ioo (0 : ℝ) 1 := fun ρ hρ ↦
        ⟨hρ₀.1.trans hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
      have hmeas_pos : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo ρ₀ b) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ₀b)
      have hex : ∃ ρ ∈ Ioo ρ₀ b, ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ ≤ M := by
        have hne : (Ioo ρ₀ b \ {ρ | ¬ ENNReal.ofReal (1 - ρ) *
            radialSliceELpNorm ⊤ (deriv F) ρ ≤ M}).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
          exact hmeas_pos.ne' (measure_mono_null hemp hae_vol)
        obtain ⟨ρ, hρ1, hρ2⟩ := hne; exact ⟨ρ, hρ1, not_not.mp hρ2⟩
      obtain ⟨ρ, hρ_in, hρ_le⟩ := hex
      have hd : dist ρ ρ₀ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hρ_in.1)]
        linarith [hρ_in.2.trans_le (min_le_right _ _)]
      have hgt : M < ENNReal.ofReal (1 - ρ) * radialSliceELpNorm ⊤ (deriv F) ρ :=
        (hε hd).trans_le (mul_le_mul_of_nonneg_left
          (radialSliceELpNorm_mono ⊤ (hF.deriv isOpen_ball) hρ₀.1.le hρ_in.1.le
            (hρ_in.2.trans_le (min_le_left _ _))) zero_le)
      exact hgt.not_ge hρ_le
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [eLpNorm_eq_eLpNorm' hr0 hr_top hmeas_g.aestronglyMeasurable, eLpNorm',
      analyticBesovESeminorm_of_ne_top r hr_top]
    congr 1
    change ∫⁻ ρ, (ENNReal.ofReal (1 - ρ) * radialSliceELpNorm r (deriv F) ρ) ^ r.toReal
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun ρ ↦ ENNReal.ofReal (1 - ρ)⁻¹) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (f := fun ρ : ℝ ↦ ENNReal.ofReal (1 - ρ)⁻¹)
      (g := fun ρ : ℝ ↦ (ENNReal.ofReal (1 - ρ) * radialSliceELpNorm r (deriv F) ρ) ^ r.toReal)
      (by fun_prop)
      (((measurable_const.sub measurable_id).ennreal_ofReal.aemeasurable.mul
        (aemeasurable_radialSliceELpNorm r (hF.deriv isOpen_ball))).pow_const r.toReal)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg h1ρ.le hr_pos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1ρ.le),
      ← Real.rpow_neg_one, ← Real.rpow_add h1ρ, add_comm (-1 : ℝ) r.toReal, ← sub_eq_add_neg]

private lemma analyticBesovESeminorm_top_cauchyTransform_le {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MemLp g ⊤ PolydiscHardyCore.unitCircleMeasure) :
    analyticBesovESeminorm ⊤ ⊤ (cauchyTransform g) ≤
      eLpNorm g ⊤ PolydiscHardyCore.unitCircleMeasure := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hg_int : Integrable g μ := hg.integrable le_top
  have hdiff : DifferentiableOn ℂ (cauchyTransform g) (ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_cauchyTransform hg_int hz).differentiableAt.differentiableWithinAt
  rw [analyticBesovESeminorm_top]
  set M : ℝ := (eLpNorm g ⊤ μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = eLpNorm g ⊤ μ := ENNReal.ofReal_toReal hg.eLpNorm_ne_top
  have hae_g : ∀ᵐ w ∂μ, ‖g w‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := g) (μ := μ)
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable, ← hM_eq] at h1
    filter_upwards [h1] with w hw
    rw [← ofReal_norm] at hw; exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hw
  refine iSup_le fun r ↦ ?_
  have h1r : 0 < 1 - r.1 := sub_pos.mpr r.2.2
  have hslice : radialSliceELpNorm ⊤ (deriv (cauchyTransform g)) r.1 ≤
      ENNReal.ofReal (M / (1 - r.1 ^ 2)) := by
    refine radialSliceELpNorm_top_le_of_forall (hdiff.deriv isOpen_ball).continuousOn r.2.1.le r.2.2
      fun θ ↦ ?_
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    set z : ℂ := (r.1 : ℂ) * PolydiscHardyCore.circleChar θ
    have hz : z ∈ ball (0 : ℂ) 1 := mul_circleChar_mem_ball r.2.1.le r.2.2 θ
    rw [(hasDerivAt_cauchyTransform hg_int hz).deriv]
    have hrot : ∫ w : AddCircle (1 : ℝ),
        (‖1 - z * star (PolydiscHardyCore.circleChar w)‖ ^ 2)⁻¹ ∂μ = (1 - r.1 ^ 2)⁻¹ := by
      let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      let e : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
        (Homeomorph.neg (AddCircle (1 : ℝ))).trans (Homeomorph.addLeft θ)
      have hmp : MeasurePreserving e μ μ :=
        (measurePreserving_add_left AddCircle.haarAddCircle θ).comp
          (Measure.measurePreserving_neg AddCircle.haarAddCircle)
      have hsub : ∫ w : AddCircle (1 : ℝ),
            (‖1 - z * star (PolydiscHardyCore.circleChar w)‖ ^ 2)⁻¹ ∂μ =
          ∫ w : AddCircle (1 : ℝ),
            (‖1 - (r.1 : ℂ) * PolydiscHardyCore.circleChar (e w)‖ ^ 2)⁻¹ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp [z, e]; rw [mul_assoc]
          have hch : PolydiscHardyCore.circleChar θ *
              (starRingEnd ℂ) (PolydiscHardyCore.circleChar w) =
              PolydiscHardyCore.circleChar (θ + -w) := by
            rw [PolydiscHardyCore.circleChar_def, PolydiscHardyCore.circleChar_def,
              PolydiscHardyCore.circleChar_def]
            simp only [fourier_apply, one_zsmul, ← Circle.coe_inv_eq_conj,
              AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul]
          rw [hch])
      rw [hsub, hmp.integral_comp e.measurableEmbedding (fun u : AddCircle (1 : ℝ) ↦
        (‖1 - (r.1 : ℂ) * PolydiscHardyCore.circleChar u‖ ^ 2)⁻¹)]
      have hmean := radialMean_one_inv_one_sub_sq r.2.1.le r.2.2
      rw [DiskHardySpace.radialMean_def] at hmean; rw [← hmean]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.rpow_one, norm_inv, norm_pow])
    have hint_k : Integrable (fun w : AddCircle (1 : ℝ) ↦
        (‖1 - z * star (PolydiscHardyCore.circleChar w)‖ ^ 2)⁻¹) μ :=
      ((continuous_const.sub (continuous_const.mul
        (continuous_star.comp PolydiscHardyCore.continuous_circleChar))).norm.pow 2 |>.inv₀
        fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (one_sub_mul_star_circleChar_ne_zero hz w))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_lhs : Integrable (fun w : AddCircle (1 : ℝ) ↦
        ‖g w * star (PolydiscHardyCore.circleChar w) /
          (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2‖) μ :=
      Integrable.mono' (hint_k.const_mul M)
        (((hg.aestronglyMeasurable.mul
          (continuous_star.comp PolydiscHardyCore.continuous_circleChar).aestronglyMeasurable).mul
          ((((continuous_const.sub (continuous_const.mul
            (continuous_star.comp PolydiscHardyCore.continuous_circleChar))).pow 2).inv₀
            fun w ↦ pow_ne_zero 2
              (one_sub_mul_star_circleChar_ne_zero hz w)).aestronglyMeasurable)).norm)
        (hae_g.mono fun w hw ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul, norm_star,
            PolydiscHardyCore.norm_circleChar, mul_one, norm_pow, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (sq_nonneg _)))
    calc ‖∫ w, g w * star (PolydiscHardyCore.circleChar w) /
            (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2 ∂μ‖
        ≤ ∫ w, ‖g w * star (PolydiscHardyCore.circleChar w) /
            (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w, M * (‖1 - z * star (PolydiscHardyCore.circleChar w)‖ ^ 2)⁻¹ ∂μ :=
          integral_mono_ae hint_lhs (hint_k.const_mul M) (hae_g.mono fun w hw ↦ by
            dsimp only
            rw [norm_div, norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, mul_one,
              norm_pow, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (sq_nonneg _)))
      _ = M / (1 - r.1 ^ 2) := by rw [integral_const_mul, hrot, ← div_eq_mul_inv]
  rw [← hM_eq]
  calc ENNReal.ofReal (1 - r.1) * radialSliceELpNorm ⊤ (deriv (cauchyTransform g)) r.1
      ≤ ENNReal.ofReal (1 - r.1) * ENNReal.ofReal (M / (1 - r.1 ^ 2)) :=
        mul_le_mul_of_nonneg_left hslice zero_le
    _ = ENNReal.ofReal ((1 - r.1) * (M / (1 - r.1 ^ 2))) := (ENNReal.ofReal_mul h1r.le).symm
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal <| by
        rw [show (1 - r.1) * (M / (1 - r.1 ^ 2)) = M / (1 + r.1) by
          rw [show 1 - r.1 ^ 2 = (1 - r.1) * (1 + r.1) by ring]
          field_simp [h1r.ne', (by linarith [r.2.1] : 1 + r.1 ≠ 0)]]
        exact div_le_self hM_nn (by linarith [r.2.1])

private lemma eProdLpNorm_cauchyDeriv_two_le (s : SimpleFunc (AddCircle (1 : ℝ)) ℂ) :
    eProdLpNorm (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform s) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      2 2 besovRadialMeasure PolydiscHardyCore.unitCircleMeasure ≤
      (1 : ℝ≥0) * eLpNorm s 2 PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hs_int : Integrable s μ := s.integrable_of_isFiniteMeasure
  have hdiff : DifferentiableOn ℂ (cauchyTransform s) (ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_cauchyTransform hs_int hz).differentiableAt.differentiableWithinAt
  rw [eProdLpNorm_besovRadial_eq (by norm_num) hdiff, ENNReal.coe_one, one_mul]
  let sL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    (s.memLp_of_isFiniteMeasure 2 AddCircle.haarAddCircle).toLp s
  have hsL2_ae : (sL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] s := MemLp.coeFn_toLp _
  have hpars := hasSum_sq_fourierCoeff sL2
  have hcoeff_eq : ∀ k : ℕ, (∫ w : AddCircle (1 : ℝ),
        s w * star (PolydiscHardyCore.circleChar w) ^ k ∂μ) =
      fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) (k : ℤ) := fun k ↦ by
    rw [fourierCoeff]; change ∫ w, _ ∂AddCircle.haarAddCircle = _
    refine integral_congr_ae (hsL2_ae.symm.mono fun w hw ↦ ?_)
    dsimp only; rw [hw, smul_eq_mul, mul_comm, ← star_pow, PolydiscHardyCore.circleChar_pow,
      Complex.star_def, ← fourier_neg]
  have hsum_nat : Summable fun k : ℕ ↦ ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) (k : ℤ)‖ ^ 2 :=
    hpars.summable.comp_injective fun _ _ h ↦ Int.ofNat.inj h
  have hsum_nat_le : ∑' k : ℕ, ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) (k : ℤ)‖ ^ 2 ≤
      ∫ w : AddCircle (1 : ℝ), ‖s w‖ ^ 2 ∂μ := by
    have hsplit := tsum_of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2) hsum_nat
      (hpars.summable.comp_injective fun _ _ h ↦ by omega)
    have htot : ∑' k : ℤ, ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2 =
        ∫ w : AddCircle (1 : ℝ), ‖s w‖ ^ 2 ∂μ := by
      rw [hpars.tsum_eq]; change ∫ w, _ ∂AddCircle.haarAddCircle = ∫ w, _ ∂AddCircle.haarAddCircle
      exact integral_congr_ae (hsL2_ae.mono fun w hw ↦ by dsimp only; rw [hw])
    rw [← htot, hsplit]
    have htsum_nn : 0 ≤ ∑' n : ℕ, ‖fourierCoeff (sL2 : _ → ℂ) (-((n : ℤ) + 1))‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hrad_eq : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      DiskHardySpace.radialMean 2 (deriv (cauchyTransform s)) ρ =
        ∑' n : ℕ, ((n + 1 : ℝ) ^ 2) * ρ ^ (2 * n) *
          ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) ((n + 1 : ℕ) : ℤ)‖ ^ 2 := fun ρ hρ ↦ by
    let c : ℕ → ℂ := fun n ↦
      ((n : ℂ) + 1) * fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) ((n + 1 : ℕ) : ℤ)
    have hbd_c : ∀ n : ℕ, ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) ((n + 1 : ℕ) : ℤ)‖ ≤
        (∫ w, ‖s w‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := fun n ↦ by
      have hsq : ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) ((n + 1 : ℕ) : ℤ)‖ ^ 2 ≤
          ∫ w, ‖s w‖ ^ 2 ∂μ :=
        (hsum_nat.le_tsum (n + 1) fun _ _ ↦ sq_nonneg _).trans hsum_nat_le
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hsum_c : Summable fun n : ℕ ↦ ‖c n‖ * ρ ^ n := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1.le _))
        (fun n ↦ ?_)
        ((summable_add_one_mul_pow hρ.1.le hρ.2).mul_right ((∫ w, ‖s w‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)))
      rw [show ‖c n‖ = ((n : ℝ) + 1) *
          ‖fourierCoeff (sL2 : AddCircle (1 : ℝ) → ℂ) ((n + 1 : ℕ) : ℤ)‖ by
        dsimp [c]; rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
          exact_mod_cast Complex.norm_natCast (n + 1)]]
      calc ((n : ℝ) + 1) * ‖fourierCoeff (sL2 : _ → ℂ) ((n + 1 : ℕ) : ℤ)‖ * ρ ^ n
          = ((n : ℝ) + 1) * ρ ^ n * ‖fourierCoeff (sL2 : _ → ℂ) ((n + 1 : ℕ) : ℤ)‖ := by ring
        _ ≤ ((n : ℝ) + 1) * ρ ^ n * (∫ w, ‖s w‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hbd_c n) (mul_nonneg (by positivity) (pow_nonneg hρ.1.le _))
    have hrep : ∀ θ : AddCircle (1 : ℝ),
        HasSum (fun n : ℕ ↦ c n * ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) ^ n)
          (deriv (cauchyTransform s) ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) := fun θ ↦
      (hasSum_deriv_cauchyTransform hs_int (mul_circleChar_mem_ball hρ.1.le hρ.2 θ)).congr_fun
        fun n ↦ by dsimp [c]; congr 2; exact (hcoeff_eq (n + 1)).symm
    rw [radialMean_two_eq_tsum_of_hasSum hρ.1.le hsum_c hrep]
    refine tsum_congr fun n ↦ ?_; dsimp [c]
    rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (n + 1),
      mul_pow]; ring
  have heLp_sq : eLpNorm s 2 μ = ENNReal.ofReal (∫ w, ‖s w‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) s.aestronglyMeasurable, eLpNorm',
      ENNReal.toReal_ofNat]; congr 1
    have hint_sq : Integrable (fun w ↦ ‖s w‖ ^ 2) μ := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (s.memLp_of_isFiniteMeasure 2 μ).integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun w ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [heLp_sq]
  exact analyticBesovESeminorm_two_two_le_of_radialMean_tsum hdiff hsum_nat hsum_nat_le hrad_eq

private lemma aesm_weighted_deriv {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ((1 - p.1 : ℝ) : ℂ) * deriv F ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      (besovRadialMeasure.prod PolydiscHardyCore.unitCircleMeasure) := by
  have hcont_on : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ((1 - p.1 : ℝ) : ℂ) * deriv F ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul
      ((hF.deriv isOpen_ball).continuousOn.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (PolydiscHardyCore.continuous_circleChar.comp continuous_snd)).continuousOn fun p hp ↦
            mul_circleChar_mem_ball hp.1.1.le hp.1.2 p.2)
  have hmeas_vol : AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ((1 - p.1 : ℝ) : ℂ) * deriv F ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod PolydiscHardyCore.unitCircleMeasure) := by
    rw [show (volume.restrict (Ioo (0 : ℝ) 1)).prod PolydiscHardyCore.unitCircleMeasure =
        (volume.prod PolydiscHardyCore.unitCircleMeasure).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) by
      rw [← Measure.restrict_univ (μ := PolydiscHardyCore.unitCircleMeasure),
        Measure.prod_restrict, Measure.restrict_univ]]
    exact hcont_on.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  exact hmeas_vol.mono_ac
    ((withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl)

private lemma eProdLpNorm_cauchyDeriv_simple_le {p' : ℝ≥0∞} (hp' : 2 ≤ p') (hp'_top : p' ≠ ⊤)
    (s : SimpleFunc (AddCircle (1 : ℝ)) ℂ) :
    eProdLpNorm (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform s) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
      p' p' besovRadialMeasure PolydiscHardyCore.unitCircleMeasure ≤
      eLpNorm s p' PolydiscHardyCore.unitCircleMeasure := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set ν := besovRadialMeasure
  rcases eq_or_lt_of_le hp' with rfl | hp'2
  · simpa using eProdLpNorm_cauchyDeriv_two_le s
  have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos (by positivity) hp'_top
  have hp'_gt2 : 2 < p'.toReal := by simpa using ENNReal.toReal_strict_mono hp'_top hp'2
  let θ : ℝ := 1 - 2 / p'.toReal
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; rw [sub_pos, div_lt_one hp'_pos]; exact hp'_gt2,
    by dsimp [θ]; linarith [div_pos two_pos hp'_pos]⟩
  have hinv : p'⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = 2 / p'.toReal by dsimp [θ]; ring,
      ENNReal.ofReal_div_of_pos hp'_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hp'_top,
      div_eq_mul_inv, mul_comm (2 : ℝ≥0∞) p'⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have hae_prod : ∀ᵐ p : ℝ × AddCircle (1 : ℝ) ∂(ν.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
      (ae_mem_Ioo_besovRadialMeasure.mono fun _ hρ ↦ Eventually.of_forall fun _ ↦ hρ)
  have hT_asm : ∀ u : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform u) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2)) (ν.prod μ) :=
    fun u ↦ aesm_weighted_deriv fun z hz ↦
      (hasDerivAt_cauchyTransform u.integrable_of_isFiniteMeasure
        hz).differentiableAt.differentiableWithinAt
  let Tfun : SimpleFunc (AddCircle (1 : ℝ)) ℂ → (ℝ × AddCircle (1 : ℝ) →ₘ[ν.prod μ] ℂ) :=
    fun u ↦ AEEqFun.mk (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ((1 - p.1 : ℝ) : ℂ) *
        deriv (cauchyTransform u) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2)) (hT_asm u)
  have hint_cd : ∀ (u : SimpleFunc (AddCircle (1 : ℝ)) ℂ) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      Integrable (fun w : AddCircle (1 : ℝ) ↦ u w * star (PolydiscHardyCore.circleChar w) /
        (1 - z * star (PolydiscHardyCore.circleChar w)) ^ 2) μ := fun u z hz ↦
    Integrable.mono' (u.integrable_of_isFiniteMeasure.norm.const_mul ((1 - ‖z‖) ^ 2)⁻¹)
      ((u.aestronglyMeasurable.mul (continuous_star.comp
        PolydiscHardyCore.continuous_circleChar).aestronglyMeasurable).mul
        ((((continuous_const.sub (continuous_const.mul
          (continuous_star.comp PolydiscHardyCore.continuous_circleChar))).pow 2).inv₀
          fun w ↦ pow_ne_zero 2 (one_sub_mul_star_circleChar_ne_zero hz w)).aestronglyMeasurable))
      (Eventually.of_forall fun w ↦ by
        rw [mul_div_assoc, norm_mul, mul_comm, norm_div, norm_star,
          PolydiscHardyCore.norm_circleChar, norm_pow, one_div]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)))
            (pow_le_pow_left₀ (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)
              (norm_one_sub_mul_star_circleChar_ge w) 2)) (norm_nonneg _))
  let T : SimpleFunc (AddCircle (1 : ℝ)) ℂ →ₗ[ℂ] (ℝ × AddCircle (1 : ℝ) →ₘ[ν.prod μ] ℂ) :=
    { toFun := Tfun
      map_add' := fun u v ↦ AEEqFun.ext (by
        filter_upwards [AEEqFun.coeFn_mk _ (hT_asm (u + v)), AEEqFun.coeFn_add (Tfun u) (Tfun v),
          AEEqFun.coeFn_mk _ (hT_asm u), AEEqFun.coeFn_mk _ (hT_asm v), hae_prod]
          with p h1 h2 h3 h4 hp
        have hz : (p.1 : ℂ) * PolydiscHardyCore.circleChar p.2 ∈ ball (0 : ℂ) 1 :=
          mul_circleChar_mem_ball hp.1.le hp.2 p.2
        have hadd :
            deriv (cauchyTransform ⇑(u + v)) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) =
            deriv (cauchyTransform ⇑u) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) +
              deriv (cauchyTransform ⇑v) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) := by
          rw [FunLike.coe_add, (hasDerivAt_cauchyTransform
              (by simpa [FunLike.coe_add] using (u + v).integrable_of_isFiniteMeasure) hz).deriv,
            (hasDerivAt_cauchyTransform u.integrable_of_isFiniteMeasure hz).deriv,
            (hasDerivAt_cauchyTransform v.integrable_of_isFiniteMeasure hz).deriv,
            ← integral_add (hint_cd u _ hz) (hint_cd v _ hz)]
          exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp only [Pi.add_apply]; ring)
        rw [h1, h2, Pi.add_apply, h3, h4, hadd]; ring)
      map_smul' := fun c u ↦ AEEqFun.ext (by
        filter_upwards [AEEqFun.coeFn_mk _ (hT_asm (c • u)), AEEqFun.coeFn_smul c (Tfun u),
          AEEqFun.coeFn_mk _ (hT_asm u), hae_prod] with p h1 h2 h3 hp
        have hz : (p.1 : ℂ) * PolydiscHardyCore.circleChar p.2 ∈ ball (0 : ℂ) 1 :=
          mul_circleChar_mem_ball hp.1.le hp.2 p.2
        have hsm :
            deriv (cauchyTransform ⇑(c • u)) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) =
            c * deriv (cauchyTransform ⇑u) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) := by
          rw [FunLike.coe_smul, (hasDerivAt_cauchyTransform
              (by simpa [FunLike.coe_smul] using (c • u).integrable_of_isFiniteMeasure) hz).deriv,
            (hasDerivAt_cauchyTransform u.integrable_of_isFiniteMeasure hz).deriv,
            ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun w ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring)
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, hsm]; ring) }
  have hT_eq : ∀ u : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      ⇑(T u) =ᵐ[ν.prod μ] fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform u) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2) := fun u ↦
    AEEqFun.coeFn_mk _ (hT_asm u)
  have h0 : ∀ u : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eProdLpNorm (T u) 2 2 ν μ ≤ (1 : ℝ≥0) * eLpNorm u 2 μ := fun u ↦ by
    rw [eProdLpNorm_congr_ae (hT_eq u)]; exact eProdLpNorm_cauchyDeriv_two_le u
  have h1 : ∀ u : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eProdLpNorm (T u) ⊤ ⊤ ν μ ≤ (1 : ℝ≥0) * eLpNorm u ⊤ μ := fun u ↦ by
    rw [eProdLpNorm_congr_ae (hT_eq u), eProdLpNorm_besovRadial_eq le_top fun z hz ↦
      (hasDerivAt_cauchyTransform u.integrable_of_isFiniteMeasure
        hz).differentiableAt.differentiableWithinAt, ENNReal.coe_one, one_mul]
    exact analyticBesovESeminorm_top_cauchyTransform_le (u.memLp_of_isFiniteMeasure ⊤ μ)
  have hinterp := eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm (by norm_num) le_top (by norm_num)
    le_top hθ hinv hinv hinv h0 h1 s
  rw [eProdLpNorm_congr_ae (hT_eq s)] at hinterp
  simpa [NNReal.one_rpow] using hinterp

/-- **Cauchy–Szegő Besov bound** for `2 ≤ p' ≤ ∞` and continuous `g : AddCircle 1 → ℂ`:
`analyticBesovESeminorm p' p' (cauchyTransform g) ≤ eLpNorm g p' unitCircleMeasure`. -/
theorem analyticBesovESeminorm_cauchyTransform_le {p' : ℝ≥0∞} (hp' : 2 ≤ p')
    {g : AddCircle (1 : ℝ) → ℂ} (hg : Continuous g) :
    analyticBesovESeminorm p' p' (cauchyTransform g) ≤
      eLpNorm g p' PolydiscHardyCore.unitCircleMeasure := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set ν := besovRadialMeasure
  obtain ⟨Mg, hMg⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn
    hg.continuousOn
  rcases eq_or_ne p' ⊤ with rfl | hp'_top
  · exact analyticBesovESeminorm_top_cauchyTransform_le (MemLp.of_bound hg.aestronglyMeasurable
      (max Mg 0) (Eventually.of_forall fun w ↦ (hMg w (mem_univ _)).trans (le_max_left _ _)))
  have hg_int : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_g : DifferentiableOn ℂ (cauchyTransform g) (ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_cauchyTransform hg_int hz).differentiableAt.differentiableWithinAt
  have hae_prod : ∀ᵐ p : ℝ × AddCircle (1 : ℝ) ∂(ν.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
      (ae_mem_Ioo_besovRadialMeasure.mono fun _ hρ ↦ Eventually.of_forall fun _ ↦ hρ)
  rw [← eProdLpNorm_besovRadial_eq (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp') hdiff_g]
  let sn : ℕ → SimpleFunc (AddCircle (1 : ℝ)) ℂ :=
    SimpleFunc.approxOn g hg.measurable (range g ∪ {0}) 0 (by simp)
  have hsn_le_Mg : ∀ n w, ‖sn n w‖ ≤ 2 * max Mg 0 := fun n w ↦ by
    have hed := SimpleFunc.edist_approxOn_y0_le hg.measurable
      (by simp : (0 : ℂ) ∈ range g ∪ {0}) w n
    rw [edist_zero_left, edist_zero_left, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hed
    exact (NNReal.coe_le_coe.mpr hed).trans (by
      have h1 : ‖g w‖ ≤ max Mg 0 := (hMg w (mem_univ _)).trans (le_max_left _ _)
      simpa [coe_nnNorm, two_mul] using add_le_add h1 h1)
  have hae_tendsto : ∀ᵐ p : ℝ × AddCircle (1 : ℝ) ∂(ν.prod μ),
      Tendsto (fun n ↦ ((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform (sn n)) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))
        atTop (𝓝 (((1 - p.1 : ℝ) : ℂ) *
          deriv (cauchyTransform g) ((p.1 : ℂ) * PolydiscHardyCore.circleChar p.2))) :=
    hae_prod.mono fun p hp ↦ by
      set z : ℂ := (p.1 : ℂ) * PolydiscHardyCore.circleChar p.2
      have hz : z ∈ ball (0 : ℂ) 1 := mul_circleChar_mem_ball hp.1.le hp.2 p.2
      refine Tendsto.const_mul _ ?_
      simp_rw [(hasDerivAt_cauchyTransform (sn _).integrable_of_isFiniteMeasure hz).deriv]
      rw [(hasDerivAt_cauchyTransform hg_int hz).deriv]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * max Mg 0) / (1 - p.1) ^ 2)
        (fun n ↦ ((sn n).aestronglyMeasurable.mul
          (continuous_star.comp PolydiscHardyCore.continuous_circleChar).aestronglyMeasurable).mul
          ((((continuous_const.sub (continuous_const.mul
            (continuous_star.comp PolydiscHardyCore.continuous_circleChar))).pow 2).inv₀
            fun w ↦ pow_ne_zero 2 (one_sub_mul_star_circleChar_ne_zero hz w)).aestronglyMeasurable))
        (integrable_const _) (fun n ↦ Eventually.of_forall fun w ↦ ?_)
        (Eventually.of_forall fun w ↦
          ((SimpleFunc.tendsto_approxOn hg.measurable (by simp)
            (subset_closure (Or.inl ⟨w, rfl⟩))).mul tendsto_const_nhds).div_const _)
      rw [norm_div, norm_mul, norm_star, PolydiscHardyCore.norm_circleChar, mul_one, norm_pow]
      have hden : 1 - p.1 ≤ ‖1 - z * star (PolydiscHardyCore.circleChar w)‖ := by
        have h := norm_one_sub_mul_star_circleChar_ge (z := z) w
        have hzn : ‖z‖ = p.1 := by
          dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg hp.1.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
        rwa [hzn] at h
      exact div_le_div₀ (by positivity) (hsn_le_Mg n w) (sq_pos_of_pos (sub_pos.mpr hp.2))
        (pow_le_pow_left₀ (sub_nonneg.mpr hp.2.le) hden 2)
  have hfatou := eProdLpNorm_le_liminf_of_ae_tendsto
    (fun n ↦ aesm_weighted_deriv fun z hz ↦
      (hasDerivAt_cauchyTransform (sn n).integrable_of_isFiniteMeasure
        hz).differentiableAt.differentiableWithinAt)
    (aesm_weighted_deriv hdiff_g) hae_tendsto p' p'
  have hg_mem : eLpNorm g p' μ < ∞ :=
    (MemLp.of_bound hg.aestronglyMeasurable (max Mg 0)
      (Eventually.of_forall fun w ↦ (hMg w (mem_univ _)).trans (le_max_left _ _))).eLpNorm_lt_top
  have hsub_t : Tendsto (fun n ↦ eLpNorm (⇑(sn n) - g) p' μ) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp'_top hg.measurable hg_mem
  have hnorm_t : Tendsto (fun n ↦ eLpNorm (sn n) p' μ) atTop (𝓝 (eLpNorm g p' μ)) := by
    have hp'1 : 1 ≤ p' := le_trans (by norm_num) hp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ eLpNorm g p' μ - eLpNorm (⇑(sn n) - g) p' μ)
      (h := fun n ↦ eLpNorm g p' μ + eLpNorm (⇑(sn n) - g) p' μ)
      (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds hsub_t (Or.inl hg_mem.ne))
      (by simpa using tendsto_const_nhds.add hsub_t)
      (Eventually.of_forall fun n ↦ tsub_le_iff_right.mpr <| by
        have h1 := eLpNorm_add_le (f := ⇑(sn n)) (g := g - ⇑(sn n)) (μ := μ) hp'1
        rw [eLpNorm_sub_comm] at h1
        refine (le_of_eq ?_).trans h1; congr 1; ext w; simp)
      (Eventually.of_forall fun n ↦ by
        have h1 := eLpNorm_add_le (f := g) (g := ⇑(sn n) - g) (μ := μ) hp'1
        refine (le_of_eq ?_).trans h1; congr 1; ext w; simp)
  exact hfatou.trans ((liminf_le_liminf
    (Eventually.of_forall fun n ↦ eProdLpNorm_cauchyDeriv_simple_le hp' hp'_top (sn n))).trans_eq
    hnorm_t.liminf_eq)

private lemma cauchyTransform_trigPoly_eq_poly (c : ℤ →₀ ℂ) :
    EqOn (cauchyTransform fun θ : AddCircle (1 : ℝ) ↦
        c.sum fun k a ↦ a * (fourier (T := 1) k θ : ℂ))
      (fun z : ℂ ↦ c.sum fun k a ↦ if 0 ≤ k then a * z ^ k.toNat else 0)
      (ball (0 : ℂ) 1) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  intro z hz
  let P : AddCircle (1 : ℝ) → ℂ := fun θ ↦ c.sum fun k a ↦ a * (fourier (T := 1) k θ : ℂ)
  have hP_int : Integrable P μ :=
    (continuous_finsetSum c.support fun k _ ↦
      continuous_const.mul (fourier (T := 1) k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcoeff : ∀ n : ℕ, ∫ w : AddCircle (1 : ℝ),
      P w * star (PolydiscHardyCore.circleChar w) ^ n ∂μ = c (n : ℤ) := fun n ↦ by
    have hsum_eq : (fun w : AddCircle (1 : ℝ) ↦ P w * star (PolydiscHardyCore.circleChar w) ^ n) =
        fun w ↦ ∑ k ∈ c.support, c k * (fourier (T := 1) (k - (n : ℤ)) w : ℂ) := funext fun w ↦ by
      dsimp only [P, Finsupp.sum]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← star_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def, ← fourier_neg,
        show (fourier (T := 1) k w : ℂ) * (fourier (T := 1) (-(n : ℤ)) w : ℂ) =
          (fourier (T := 1) (k - (n : ℤ)) w : ℂ) by rw [← fourier_add, sub_eq_add_neg]]
    rw [hsum_eq, integral_finsetSum c.support (f := fun k w ↦
        c k * (fourier (T := 1) (k - (n : ℤ)) w : ℂ)) fun k _ ↦
      (continuous_const.mul
        (fourier (T := 1) (k - (n : ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have horth : ∀ k : ℤ, ∫ w : AddCircle (1 : ℝ),
        c k * (fourier (T := 1) (k - (n : ℤ)) w : ℂ) ∂μ = if k = (n : ℤ) then c k else 0 :=
      fun k ↦ by
        dsimp only [μ]
        rw [integral_const_mul, PolydiscHardyCore.unitCircleMeasure_def, integral_fourier_int_eq]
        by_cases hkn : k = (n : ℤ) <;> simp [hkn, sub_eq_zero]
    simp_rw [horth]
    by_cases hmem : (n : ℤ) ∈ c.support
    · simp [Finset.sum_ite_eq', hmem]
    · simp [Finset.sum_ite_eq', hmem, Finsupp.notMem_support_iff.mp hmem]
  have hhas := (hasSum_cauchyTransform hP_int hz).congr_fun fun n ↦ by rw [hcoeff n]
  rw [← hhas.tsum_eq]
  have hfin : (fun n : ℕ ↦ c (n : ℤ) * z ^ n).support ⊆
      (c.support.filter fun k : ℤ ↦ 0 ≤ k).image Int.toNat := fun n hn ↦ by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
    exact Finset.mem_image.mpr ⟨(n : ℤ), Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hn.1, Int.natCast_nonneg n⟩, Int.toNat_natCast n⟩
  rw [tsum_eq_sum (s := (c.support.filter fun k : ℤ ↦ 0 ≤ k).image Int.toNat) fun n hn ↦ by
    by_contra h0; exact hn (hfin h0),
    Finset.sum_image (fun a ha b hb hab ↦ by
      have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2; omega)]
  dsimp [Finsupp.sum]; rw [← Finset.sum_filter]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hk).2]

private lemma holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hpq.pos,
    ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]

private lemma radialPairing_trig_eq_cauchyPairing {p : ℝ} (hp1 : 1 < p)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p))
    {r : ℝ} (hr_pos : 0 < r) (hr1 : r < 1) (c : ℤ →₀ ℂ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let P : AddCircle (1 : ℝ) → ℂ := fun θ ↦ c.sum fun k a ↦ a * (fourier (T := 1) k θ : ℂ)
    let Q : ℂ → ℂ := fun z ↦ c.sum fun k a ↦ if 0 ≤ k then a * z ^ k.toNat else 0
    ∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)
        ∂PolydiscHardyCore.unitCircleMeasure =
      cauchyPairing (fun z ↦ f ((r : ℂ) * z)) Q := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hpe_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hpe_ge1⟩
  intro _ P Q
  have hP_cont : Continuous P := by
    dsimp only [P, Finsupp.sum]
    exact continuous_finsetSum c.support fun k _ ↦
      continuous_const.mul (fourier (T := 1) k).continuous
  have hR_gt : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos, hr1⟩
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) r⁻¹) := by
    dsimp only [Q, Finsupp.sum]
    refine (Differentiable.fun_sum fun k _ ↦ ?_).differentiableOn
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]; exact (differentiable_const _).mul (differentiable_id.pow _)
    · simp only [hk, ↓reduceIte]; exact differentiable_const 0
  have ha_sum : Summable fun n : ℕ ↦
      ‖DiskAnalyticBesovSpace.taylorCoeffCLM n f * (r : ℂ) ^ n‖ := by
    have hpos2 : 0 < (1 + r) / 2 := by linarith
    have hrad := Complex.hasSum_taylorSeries_on_ball f.differentiableOn
      (show (((1 + r) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hpos2.le]; linarith)
    have hlim := hrad.summable.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ ‖(((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
        (((1 + r) / 2 : ℝ) : ℂ) ^ n)‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hpos2.le)
        ((div_lt_one hpos2).mpr (by linarith))).mul_left C)
    have hcn : ‖DiskAnalyticBesovSpace.taylorCoeffCLM n f‖ * ((1 + r) / 2) ^ n ≤ C := by
      rw [DiskAnalyticBesovSpace.taylorCoeffCLM_apply,
        ← Complex.norm_of_nonneg hpos2.le, ← norm_pow, ← norm_mul]
      by_cases h : n < N + 1
      · exact (Finset.le_sup' (fun k ↦ ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) *
          (((1 + r) / 2 : ℝ) : ℂ) ^ k‖) (Finset.mem_range.mpr h)).trans (le_max_right _ _)
      · have hlt : ‖(((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
            (((1 + r) / 2 : ℝ) : ℂ) ^ n)‖ ≤ 1 := by
          have h1 := hN n (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have heq : ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
              (((1 + r) / 2 : ℝ) : ℂ) ^ n =
              (n.factorial : ℂ)⁻¹ • ((((1 + r) / 2 : ℝ) : ℂ) - 0) ^ n •
                iteratedDeriv n f 0 := by simp only [sub_zero, smul_eq_mul]; ring
          rw [heq]; exact h1.le
        exact hlt.trans (le_max_left _ _)
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le]
    calc ‖DiskAnalyticBesovSpace.taylorCoeffCLM n f‖ * r ^ n
        = (‖DiskAnalyticBesovSpace.taylorCoeffCLM n f‖ * ((1 + r) / 2) ^ n) *
            (r / ((1 + r) / 2)) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hpos2.ne']
      _ ≤ C * (r / ((1 + r) / 2)) ^ n := mul_le_mul_of_nonneg_right hcn (by positivity)
  have hneg_orth : ∀ k : ℤ, k < 0 → ∫ θ : AddCircle (1 : ℝ),
      f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star ((fourier (T := 1) k θ : ℂ)) ∂μ = 0 :=
    fun k hk ↦ by
      let term : ℕ → AddCircle (1 : ℝ) → ℂ := fun n θ ↦
        (DiskAnalyticBesovSpace.taylorCoeffCLM n f * (r : ℂ) ^ n) *
          (fourier (T := 1) ((n : ℤ) - k) θ : ℂ)
      have htsum : (fun θ : AddCircle (1 : ℝ) ↦
            f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star ((fourier (T := 1) k θ : ℂ))) =
          fun θ ↦ ∑' n : ℕ, term n θ := funext fun θ ↦ by
        have hhas := f.hasSum_taylorCoeffCLM_mul_pow (mul_circleChar_mem_ball hr_pos.le hr1 θ)
        rw [← (hhas.mul_right (star ((fourier (T := 1) k θ : ℂ)))).tsum_eq]
        exact tsum_congr fun n ↦ by
          dsimp only [term]
          rw [mul_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def, ← fourier_neg,
            mul_assoc, mul_assoc,
            show (fourier (T := 1) (n : ℤ) θ : ℂ) * (fourier (T := 1) (-k) θ : ℂ) =
              (fourier (T := 1) ((n : ℤ) - k) θ : ℂ) by rw [← fourier_add, sub_eq_add_neg]]
          ring
      rw [htsum, ← integral_tsum_of_summable_integral_norm (F := term)
        (fun n ↦ (continuous_const.mul
          (fourier (T := 1) ((n : ℤ) - k)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (ha_sum.congr fun n ↦ by
          simp [term, fourier_apply, Circle.norm_coe, MeasureTheory.probReal_univ])]
      rw [show (fun n : ℕ ↦ ∫ θ, term n θ ∂μ) = fun _ ↦ 0 from funext fun n ↦ by
        dsimp only [term, μ]
        rw [integral_const_mul, PolydiscHardyCore.unitCircleMeasure_def, integral_fourier_int_eq]
        simp [show (n : ℤ) - k ≠ 0 by omega], tsum_zero]
  have hdiff_eq : (fun θ : AddCircle (1 : ℝ) ↦
        f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) -
          f ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
            star (Q (PolydiscHardyCore.circleChar θ))) =
      fun θ ↦ ∑ k ∈ c.support, if k < 0 then
        star (c k) * (f ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
          star ((fourier (T := 1) k θ : ℂ))) else 0 := funext fun θ ↦ by
    dsimp only [P, Q, Finsupp.sum]
    rw [star_sum, star_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 ≤ k
    · simp only [hk, not_lt.mpr hk, ↓reduceIte]
      rw [PolydiscHardyCore.circleChar_pow, Int.toNat_of_nonneg hk, sub_self]
    · simp only [hk, not_le.mp hk, ↓reduceIte, star_zero, mul_zero, sub_zero, star_mul']; ring
  have hint1 : Integrable (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)) μ :=
    ((continuous_radialSlice_aux f.continuousOn hr_pos.le hr1).mul
      hP_cont.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
      star (Q (PolydiscHardyCore.circleChar θ))) μ :=
    ((continuous_radialSlice_aux f.continuousOn hr_pos.le hr1).mul
      ((hQ_diff.continuousOn.comp_continuous PolydiscHardyCore.continuous_circleChar fun θ ↦ by
        rw [mem_ball_zero_iff, PolydiscHardyCore.norm_circleChar]
        exact hR_gt).star)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [cauchyPairing_def, ← sub_eq_zero, ← integral_sub hint1 hint2, hdiff_eq,
    integral_finsetSum _ fun k _ ↦ by
      by_cases hk : k < 0
      · simp only [hk, ↓reduceIte]
        exact (continuous_const.mul ((continuous_radialSlice_aux f.continuousOn hr_pos.le hr1).mul
          (fourier (T := 1) k).continuous.star)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · simp only [hk, ↓reduceIte]; exact integrable_const 0]
  exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k < 0
    · simp only [hk, ↓reduceIte, integral_const_mul, hneg_orth k hk, mul_zero]
    · simp [hk]

private lemma radialPairing_trig_le_of_besov {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p))
    {r : ℝ} (hr_pos : 0 < r) (hr1 : r < 1) (c : ℤ →₀ ℂ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let q : ℝ := Real.conjExponent p
    let P : AddCircle (1 : ℝ) → ℂ := fun θ ↦ c.sum fun k a ↦ a * (fourier (T := 1) k θ : ℂ)
    ‖∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)
        ∂PolydiscHardyCore.unitCircleMeasure‖ ≤
      9 * (‖f 0‖ + f.seminorm) *
        (eLpNorm P (ENNReal.ofReal q) PolydiscHardyCore.unitCircleMeasure).toReal := by
  intro _ q P
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set Nf : ℝ := ‖f 0‖ + f.seminorm
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpe_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hpe_ge1⟩
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have hq2 : 2 ≤ q := (inv_le_inv₀ hpq.symm.pos two_pos).mp (by
    have := hpq.inv_add_inv_eq_one; linarith [inv_anti₀ hp0 hp2])
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := holderConjugate_ofReal hpq
  have hqe_ge2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2
  have hP_cont : Continuous P := by
    dsimp only [P, Finsupp.sum]
    exact continuous_finsetSum c.support fun k _ ↦
      continuous_const.mul (fourier (T := 1) k).continuous
  let Q : ℂ → ℂ := fun z ↦ c.sum fun k a ↦ if 0 ≤ k then a * z ^ k.toNat else 0
  let fr : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  have hR_gt : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos, hr1⟩
  have hfr_diff : DifferentiableOn ℂ fr (ball (0 : ℂ) r⁻¹) :=
    f.differentiableOn.comp
      (differentiableOn_const (r : ℂ) |>.mul differentiableOn_id) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr_pos).trans_eq
        (mul_inv_cancel₀ hr_pos.ne')
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) r⁻¹) := by
    dsimp only [Q, Finsupp.sum]
    refine (Differentiable.fun_sum fun k _ ↦ ?_).differentiableOn
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]; exact (differentiable_const _).mul (differentiable_id.pow _)
    · simp only [hk, ↓reduceIte]; exact differentiable_const 0
  rw [radialPairing_trig_eq_cauchyPairing hp1 f hr_pos hr1 c]
  have hduality := norm_cauchyPairing_le_besov (p := ENNReal.ofReal p) (p' := ENNReal.ofReal q)
    (q := ENNReal.ofReal p) (q' := ENNReal.ofReal q) hR_gt hfr_diff hQ_diff
  have hQ_eq_C : EqOn Q (cauchyTransform P) (ball (0 : ℂ) 1) :=
    (cauchyTransform_trigPoly_eq_poly c).symm
  obtain ⟨MP, hMP⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn
    hP_cont.continuousOn
  have hP_fin : eLpNorm P (ENNReal.ofReal q) μ < ∞ :=
    (MemLp.of_bound hP_cont.aestronglyMeasurable (max MP 0)
      (Eventually.of_forall fun w ↦ (hMP w (mem_univ _)).trans (le_max_left _ _))).eLpNorm_lt_top
  have hQ0_le : ‖Q 0‖ ≤ (eLpNorm P (ENNReal.ofReal q) μ).toReal := by
    rw [hQ_eq_C (mem_ball_self one_pos), cauchyTransform_def]
    simp only [zero_mul, sub_zero, div_one]
    have h1 : ‖∫ w, P w ∂μ‖ ≤ ∫ w, ‖P w‖ ∂μ := norm_integral_le_integral_norm _
    have h2 : ∫ w, ‖P w‖ ∂μ = (eLpNorm P 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hP_cont.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm
          (hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h3 : (eLpNorm P 1 μ).toReal ≤ (eLpNorm P (ENNReal.ofReal q) μ).toReal :=
      ENNReal.toReal_mono hP_fin.ne
        (eLpNorm_le_eLpNorm_of_exponent_le (le_trans (by norm_num) hqe_ge2))
    linarith
  have hQ_besov : (analyticBesovESeminorm (ENNReal.ofReal q) (ENNReal.ofReal q) Q).toReal ≤
      (eLpNorm P (ENNReal.ofReal q) μ).toReal := by
    rw [analyticBesovESeminorm_congr (ENNReal.ofReal q) (ENNReal.ofReal q) hQ_eq_C]
    exact ENNReal.toReal_mono hP_fin.ne
      (analyticBesovESeminorm_cauchyTransform_le hqe_ge2 hP_cont)
  have hfr_toReal : (analyticBesovESeminorm (ENNReal.ofReal p) (ENNReal.ofReal p) fr).toReal ≤
      f.seminorm := by
    have hfr_besov : analyticBesovESeminorm (ENNReal.ofReal p) (ENNReal.ofReal p) fr ≤
        ENNReal.ofReal f.seminorm := by
      rw [f.ofReal_seminorm]
      exact DiskAnalyticBesovSpace.analyticBesovESeminorm_radDil_le (ENNReal.ofReal p) hpe_ge1
        hr_pos.le hr1 f.differentiableOn
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfr_besov
    rwa [ENNReal.toReal_ofReal f.seminorm_nonneg] at h1
  rw [show fr 0 = f 0 by simp [fr], mul_assoc (8 : ℝ)] at hduality
  have hmul_le := mul_le_mul hfr_toReal hQ_besov ENNReal.toReal_nonneg f.seminorm_nonneg
  have h0_le := mul_le_mul_of_nonneg_left hQ0_le (norm_nonneg (f 0))
  have h8 := mul_le_mul_of_nonneg_left hmul_le (by norm_num : (0 : ℝ) ≤ 8)
  have hnn0 : 0 ≤ ‖f 0‖ * (eLpNorm P (ENNReal.ofReal q) μ).toReal :=
    mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have hnn1 : 0 ≤ f.seminorm * (eLpNorm P (ENNReal.ofReal q) μ).toReal :=
    mul_nonneg f.seminorm_nonneg ENNReal.toReal_nonneg
  rw [show 9 * Nf * (eLpNorm P (ENNReal.ofReal q) μ).toReal =
    9 * (‖f 0‖ * (eLpNorm P (ENNReal.ofReal q) μ).toReal) +
      9 * (f.seminorm * (eLpNorm P (ENNReal.ofReal q) μ).toReal) by dsimp [Nf]; ring]
  linarith

private lemma radialPairing_continuous_le_of_besov {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p))
    {r : ℝ} (hr_pos : 0 < r) (hr1 : r < 1) (g : C(AddCircle (1 : ℝ), ℂ)) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let q : ℝ := Real.conjExponent p
    ‖∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ)
        ∂PolydiscHardyCore.unitCircleMeasure‖ ≤
      9 * (‖f 0‖ + f.seminorm) *
        (eLpNorm g (ENNReal.ofReal q) PolydiscHardyCore.unitCircleMeasure).toReal := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set Nf : ℝ := ‖f 0‖ + f.seminorm
  have hNf_nn : 0 ≤ Nf := add_nonneg (norm_nonneg _) f.seminorm_nonneg
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp1
  have hq2 : 2 ≤ Real.conjExponent p := (inv_le_inv₀ hpq.symm.pos two_pos).mp (by
    have := hpq.inv_add_inv_eq_one; linarith [inv_anti₀ (zero_lt_one.trans hp1) hp2])
  have hqe_ge2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.conjExponent p) := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2
  have hdense : Dense ((Submodule.span ℂ (range (@fourier 1)) : Submodule ℂ _) :
      Set C(AddCircle (1 : ℝ), ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Mf : ℝ := ‖∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ‖ + 9 * Nf + 1
  have hMf_pos : 0 < Mf := by dsimp [Mf]; positivity
  obtain ⟨h, hh_span, hh_dist⟩ := Metric.mem_closure_iff.mp (hdense g) (ε / Mf)
    (div_pos hε hMf_pos)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh_span
  let P : AddCircle (1 : ℝ) → ℂ := fun θ ↦ c.sum fun k a ↦ a * (fourier (T := 1) k θ : ℂ)
  have hdist_pt : ∀ θ : AddCircle (1 : ℝ), ‖g θ - P θ‖ ≤ ε / Mf := fun θ ↦ by
    have hP_eq : (c.sum fun k a ↦ a • fourier (T := 1) k) θ = P θ := by
      simp [P, Finsupp.sum, ContinuousMap.coe_sum, ContinuousMap.coe_smul]
    rw [← hP_eq]
    exact (ContinuousMap.norm_coe_le_norm (g - c.sum fun k a ↦ a • fourier (T := 1) k) θ).trans
      (by simpa [dist_eq_norm] using hh_dist.le)
  have hP_cont : Continuous P := continuous_finsetSum c.support fun k _ ↦
    continuous_const.mul (fourier (T := 1) k).continuous
  have hint_g :
      Integrable (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ)) μ :=
    ((continuous_radialSlice_aux f.continuousOn hr_pos.le hr1).mul
      g.continuous.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_P :
      Integrable (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)) μ :=
    ((continuous_radialSlice_aux f.continuousOn hr_pos.le hr1).mul
      hP_cont.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_int : ‖(∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) ∂μ) -
      (∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) ∂μ)‖ ≤
      (ε / Mf) * ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ := by
    rw [← integral_sub hint_g hint_P]
    calc ‖∫ θ, (f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) -
            f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)) ∂μ‖
        ≤ ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) -
            f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ, (ε / Mf) * ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ :=
          integral_mono (hint_g.sub hint_P).norm
            (((continuous_radialSlice_aux f.continuousOn hr_pos.le
              hr1).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).const_mul _) fun θ ↦ by
            rw [← mul_sub, ← star_sub, norm_mul, norm_star, mul_comm]
            exact mul_le_mul_of_nonneg_right (hdist_pt θ) (norm_nonneg _)
      _ = (ε / Mf) * ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ :=
          integral_const_mul _ _
  have heLp_diff : (eLpNorm P (ENNReal.ofReal (Real.conjExponent p)) μ).toReal ≤
      (eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ).toReal + ε / Mf := by
    have hsub_le : eLpNorm (fun θ ↦ P θ - g θ) (ENNReal.ofReal (Real.conjExponent p)) μ ≤
        ENNReal.ofReal (ε / Mf) :=
      (eLpNorm_mono_eNorm (g := fun _ : AddCircle (1 : ℝ) ↦ ε / Mf)
        (hP_cont.sub g.continuous).aestronglyMeasurable fun θ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, Pi.sub_apply, norm_sub_rev,
          Real.norm_of_nonneg (div_nonneg hε.le hMf_pos.le)]
        exact ENNReal.ofReal_le_ofReal (hdist_pt θ)).trans_eq (by
          rw [eLpNorm_const' (ε / Mf) (by positivity) ENNReal.ofReal_ne_top, measure_univ,
            ENNReal.one_rpow, mul_one, ← ofReal_norm,
            Real.norm_of_nonneg (div_nonneg hε.le hMf_pos.le)])
    have htri : eLpNorm P (ENNReal.ofReal (Real.conjExponent p)) μ ≤
        eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ + ENNReal.ofReal (ε / Mf) := by
      have h1 := eLpNorm_add_le (f := ⇑g) (g := fun θ ↦ P θ - g θ) (μ := μ)
        (le_trans (by norm_num) hqe_ge2)
      refine (le_of_eq ?_).trans (h1.trans (add_le_add le_rfl hsub_le)); congr 1; ext θ; simp
    obtain ⟨Mg, hMg⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn
      g.continuous.continuousOn
    have hg_fin : eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ < ∞ :=
      (MemLp.of_bound g.continuous.aestronglyMeasurable (max Mg 0)
        (Eventually.of_forall fun w ↦
          (hMg w (mem_univ _)).trans (le_max_left _ _))).eLpNorm_lt_top
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_fin.ne, ENNReal.ofReal_ne_top⟩)
      htri
    rwa [ENNReal.toReal_add hg_fin.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hε.le hMf_pos.le)] at hreal
  have htri_int : ‖∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) ∂μ‖ ≤
      ‖∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) ∂μ‖ +
        ‖(∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) ∂μ) -
          (∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) ∂μ)‖ := by
    simpa using norm_add_le (∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) ∂μ)
      ((∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) ∂μ) -
        (∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (P θ) ∂μ))
  have hle_Mf : (∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ) + 9 * Nf ≤ Mf := by
    dsimp [Mf]; rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; linarith
  have hfrac : (ε / Mf) * ((∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ) + 9 * Nf) ≤
      ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hMf_pos]; exact mul_le_mul_of_nonneg_left hle_Mf hε.le
  calc ‖∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * star (g θ) ∂μ‖
      ≤ 9 * Nf * (eLpNorm P (ENNReal.ofReal (Real.conjExponent p)) μ).toReal +
          (ε / Mf) * ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ := by
        linarith [htri_int, radialPairing_trig_le_of_besov hp1 hp2 f hr_pos hr1 c, hdiff_int]
    _ ≤ 9 * Nf * ((eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ).toReal + ε / Mf) +
          (ε / Mf) * ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ := by
        linarith [mul_le_mul_of_nonneg_left heLp_diff (by positivity : (0 : ℝ) ≤ 9 * Nf)]
    _ = 9 * Nf * (eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ).toReal +
          (ε / Mf) * ((∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ) + 9 * Nf) := by
        ring
    _ ≤ 9 * Nf * (eLpNorm g (ENNReal.ofReal (Real.conjExponent p)) μ).toReal + ε := by linarith

private lemma radialMean_for_delta_le_of_besov {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p))
    {r : ℝ} (hr_pos : 0 < r) (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    let h : AddCircle (1 : ℝ) → ℂ := fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
    let q : ℝ := Real.conjExponent p
    ∫ θ, ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2 + δ) ^ ((p - 2) / 2) ∂PolydiscHardyCore.unitCircleMeasure ≤
      9 * (‖f 0‖ + f.seminorm) *
        (∫ θ, (‖h θ‖ ^ 2 + δ) ^ (p / 2) ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / q) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set Nf : ℝ := ‖f 0‖ + f.seminorm
  have hNf_nn : 0 ≤ Nf := add_nonneg (norm_nonneg _) f.seminorm_nonneg
  let h : AddCircle (1 : ℝ) → ℂ := fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have hh_cont : Continuous h := continuous_radialSlice_aux f.continuousOn hr_pos.le hr1
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent hp1
  let w_fn : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (‖h θ‖ ^ 2 + δ) ^ ((p - 2) / 2)
  have hw_cont : Continuous w_fn :=
    (hh_cont.norm.pow 2 |>.add continuous_const).rpow_const fun _ ↦
      Or.inl (by positivity : 0 < ‖h _‖ ^ 2 + δ).ne'
  let gδ : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ ↦ (w_fn θ : ℂ) * h θ,
    (Complex.continuous_ofReal.comp hw_cont).mul hh_cont⟩
  have hpair_val : ∫ θ, h θ * star (gδ θ) ∂μ = ((∫ θ, ‖h θ‖ ^ 2 * w_fn θ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [gδ, ContinuousMap.coe_mk]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        mul_comm (h θ) (w_fn θ : ℂ), mul_assoc, Complex.mul_conj', Complex.ofReal_mul,
        Complex.ofReal_pow]; ring)
  have hpair_bd := radialPairing_continuous_le_of_besov hp1 hp2 f hr_pos hr1 gδ
  rw [hpair_val, Complex.norm_of_nonneg (integral_nonneg fun θ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))] at hpair_bd
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_norm : (eLpNorm gδ (ENNReal.ofReal q) μ).toReal ≤
      (∫ θ, (‖h θ‖ ^ 2 + δ) ^ (p / 2) ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
      gδ.continuous.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hq_pos.le]
    have hpt_q : ∀ θ : AddCircle (1 : ℝ), ‖gδ θ‖ ^ q ≤ (‖h θ‖ ^ 2 + δ) ^ (p / 2) := fun θ ↦ by
      have hpos_d : 0 < ‖h θ‖ ^ 2 + δ := by positivity
      have hnorm_g : ‖gδ θ‖ = (‖h θ‖ ^ 2 + δ) ^ ((p - 2) / 2) * ‖h θ‖ := by
        dsimp [gδ, w_fn]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hpos_d.le _)]
      rw [hnorm_g, Real.mul_rpow (Real.rpow_nonneg hpos_d.le _) (norm_nonneg _),
        ← Real.rpow_mul hpos_d.le]
      have hhh : ‖h θ‖ ^ q ≤ (‖h θ‖ ^ 2 + δ) ^ (q / 2) := by
        rw [show ‖h θ‖ ^ q = (‖h θ‖ ^ 2) ^ (q / 2) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
      have hexp : ((p - 2) / 2) * q + q / 2 = p / 2 := by have := hpq.mul_eq_add; linarith
      calc (‖h θ‖ ^ 2 + δ) ^ (((p - 2) / 2) * q) * ‖h θ‖ ^ q
          ≤ (‖h θ‖ ^ 2 + δ) ^ (((p - 2) / 2) * q) * (‖h θ‖ ^ 2 + δ) ^ (q / 2) :=
            mul_le_mul_of_nonneg_left hhh (Real.rpow_nonneg hpos_d.le _)
        _ = (‖h θ‖ ^ 2 + δ) ^ (p / 2) := by rw [← Real.rpow_add hpos_d, hexp]
    have hint_rhs : Integrable (fun θ ↦ (‖h θ‖ ^ 2 + δ) ^ (p / 2)) μ :=
      ((hh_cont.norm.pow 2 |>.add continuous_const).rpow_const fun _ ↦
        Or.inr (by positivity)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlin_le : (∫⁻ θ, ‖gδ θ‖ₑ ^ q ∂μ) ≤
        ENNReal.ofReal (∫ θ, (‖h θ‖ ^ 2 + δ) ^ (p / 2) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)]
      refine lintegral_mono fun θ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (gδ θ)) hq_pos.le]
      exact ENNReal.ofReal_le_ofReal (hpt_q θ)
    have hint_nn : 0 ≤ ∫ θ, (‖h θ‖ ^ 2 + δ) ^ (p / 2) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hpow_le : (∫⁻ θ, ‖gδ θ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal ((∫ θ, (‖h θ‖ ^ 2 + δ) ^ (p / 2) ∂μ) ^ (1 / q)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
      exact ENNReal.rpow_le_rpow hlin_le (by positivity)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow_le
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)] at hreal
  exact hpair_bd.trans (mul_le_mul_of_nonneg_left hq_norm (by positivity))

/-- Key Besov–Hardy pairing bound for `1 < p ≤ 2`: for every
`f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)` and `r ∈ [0, 1)`,
`DiskHardySpace.radialMean p f r ≤ (9 * (‖f 0‖ + f.seminorm)) ^ p`. -/
theorem radialMean_le_of_besov {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean p f r ≤ (9 * (‖f 0‖ + f.seminorm)) ^ p := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set Nf : ℝ := ‖f 0‖ + f.seminorm
  have hNf_nn : 0 ≤ Nf := add_nonneg (norm_nonneg _) f.seminorm_nonneg
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent hp1
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [DiskHardySpace.radialMean_def]
    simp only [Complex.ofReal_zero, zero_mul, integral_const, probReal_univ, one_smul]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by dsimp [Nf]; linarith [norm_nonneg (f 0), f.seminorm_nonneg]) hp0.le
  let h : AddCircle (1 : ℝ) → ℂ := fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have hh_cont : Continuous h := continuous_radialSlice_aux f.continuousOn hr_pos.le hr1
  rcases eq_or_lt_of_le (DiskHardySpace.radialMean_nonneg p f r) with hzero | hI_pos
  · rw [← hzero]; exact Real.rpow_nonneg (by positivity) p
  obtain ⟨Mh, hMh⟩ :=
    (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn hh_cont.continuousOn
  set B : ℝ := max Mh 0
  have hseq_tendsto : ∀ θ : AddCircle (1 : ℝ),
      Tendsto (fun n : ℕ ↦ ‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖h θ‖ ^ 2)) := fun θ ↦ by
    simpa [one_div] using
      tendsto_const_nhds (x := ‖h θ‖ ^ 2).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ∫ θ, ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ ((p - 2) / 2) ∂μ)
      atTop (𝓝 (∫ θ, ‖h θ‖ ^ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (B ^ 2 + 1) ^ (p / 2))
      (fun n ↦ ((hh_cont.norm.pow 2).mul ((hh_cont.norm.pow 2 |>.add continuous_const).rpow_const
        fun _ ↦ Or.inl (by positivity : 0 < ‖h _‖ ^ 2 + ((n : ℝ) + 1)⁻¹).ne')).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun θ ↦ ?_)
    · have hδ1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))]
      have h1 : ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ ((p - 2) / 2) ≤
          (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (p / 2) :=
        calc ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ ((p - 2) / 2)
            ≤ (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) * (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ ((p - 2) / 2) :=
              mul_le_mul_of_nonneg_right
                (by linarith [inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)])
                (Real.rpow_nonneg (by positivity) _)
          _ = (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (p / 2) := by
              rw [← Real.rpow_one_add' (by positivity) (by linarith)]; congr 1; ring
      have hbh : ‖h θ‖ ≤ B := (hMh θ (mem_univ _)).trans (le_max_left _ _)
      exact h1.trans (Real.rpow_le_rpow (by positivity)
        (by nlinarith [norm_nonneg (h θ)]) (by positivity))
    · rcases eq_or_lt_of_le (norm_nonneg (h θ)) with h0 | hpos
      · simp [← h0, Real.zero_rpow hp0.ne']
      · have hval : ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2) ^ ((p - 2) / 2) = ‖h θ‖ ^ p := by
          rw [show ‖h θ‖ ^ 2 * (‖h θ‖ ^ 2) ^ ((p - 2) / 2) = (‖h θ‖ ^ 2) ^ (p / 2) by
            rw [← Real.rpow_one_add' (sq_nonneg _) (by linarith)]; congr 1; ring,
            ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
        rw [← hval]
        exact tendsto_const_nhds.mul ((Real.continuousAt_rpow_const (‖h θ‖ ^ 2) ((p - 2) / 2)
          (Or.inl (sq_pos_of_pos hpos).ne')).tendsto.comp (hseq_tendsto θ))
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      9 * Nf * (∫ θ, (‖h θ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (p / 2) ∂μ) ^ (1 / q))
      atTop (𝓝 (9 * Nf * (∫ θ, ‖h θ‖ ^ p ∂μ) ^ (1 / q))) := by
    refine Tendsto.const_mul _
      ((Real.continuous_rpow_const (div_nonneg zero_le_one hpq.symm.pos.le)).tendsto _ |>.comp ?_)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (B ^ 2 + 1) ^ (p / 2))
      (fun n ↦ ((hh_cont.norm.pow 2 |>.add continuous_const).rpow_const fun _ ↦
        Or.inr (by positivity)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun θ ↦ ?_)
    · have hδ1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hbh : ‖h θ‖ ≤ B := (hMh θ (mem_univ _)).trans (le_max_left _ _)
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg (h θ)]) (by positivity)
    · have hval : (‖h θ‖ ^ 2) ^ (p / 2) = ‖h θ‖ ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      rw [← hval]
      exact (Real.continuous_rpow_const (by positivity)).tendsto _ |>.comp (hseq_tendsto θ)
  have hfinal : DiskHardySpace.radialMean p f r ≤
      9 * Nf * (DiskHardySpace.radialMean p f r) ^ (1 / q) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦
      radialMean_for_delta_le_of_besov hp1 hp2 f hr_pos hr1
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
  set I : ℝ := DiskHardySpace.radialMean p f r
  have hdiv : I ^ (1 / p) ≤ 9 * Nf := by
    have hmul : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← Real.rpow_add hI_pos, show 1 / p + 1 / q = 1 by
        simpa [one_div] using hpq.inv_add_inv_eq_one, Real.rpow_one]
    conv_lhs at hfinal => rw [← hmul]
    exact le_of_mul_le_mul_right hfinal (Real.rpow_pos_of_pos hI_pos _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hdiv hp0.le
  rwa [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow

/-- Every `f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)` with `1 ≤ p ≤ 2`
satisfies `DiskHardySpace.SatisfiesHardyBound p f`. -/
theorem DiskAnalyticBesovSpace.satisfiesHardyBound_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)) :
    DiskHardySpace.SatisfiesHardyBound p f := by
  rw [DiskHardySpace.satisfiesHardyBound_iff]
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · refine ⟨‖f 0‖ + f.seminorm, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
    have h1 : analyticBesovESeminorm 1 1 f < ⊤ := by simpa using f.satisfiesAnalyticBesovBound
    simpa [DiskAnalyticBesovSpace.seminorm_def] using
      radialMean_one_le_of_besov_one_one f.differentiableOn h1 hr0 hr1
  · exact ⟨(9 * (‖f 0‖ + f.seminorm)) ^ p,
      fun r ⟨hr0, hr1⟩ ↦ radialMean_le_of_besov hp1_lt hp2 f hr0 hr1⟩

private instance fact_one_le_ofReal {p : ℝ} [Fact (1 ≤ p)] :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

/-- Canonical witness `Fact ((1 : ℝ) ≤ 1)` for `DiskHardySpace 1`. -/
instance DiskAnalyticBesovSpace.instFactOneLeOneReal : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- **Littlewood–Paley embedding** $\mathcal{B}^0_{p,p}(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$
for `1 ≤ p ≤ 2`: continuous linear map with operator norm at most `9`. -/
def DiskAnalyticBesovSpace.toDiskHardySpace {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)] :
    DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p) →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
        (DiskAnalyticBesovSpace.satisfiesHardyBound_of_le_two Fact.out hp2 f)
      map_add' := fun f g ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp only [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.add_apply, add_apply]
      map_smul' := fun c f ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp only [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          RingHom.id_apply, DiskHardySpace.smul_apply, smul_apply] }
    9 fun f ↦ by
      have hp1 : 1 ≤ p := Fact.out
      let F : DiskHardySpace p := DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
        (DiskAnalyticBesovSpace.satisfiesHardyBound_of_le_two hp1 hp2 f)
      refine DiskHardySpace.norm_le_of_forall_radialMean_le F (by positivity) fun r ⟨hr0, hr1⟩ ↦ ?_
      have hcongr : DiskHardySpace.radialMean p F r = DiskHardySpace.radialMean p f r := by
        rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp [F]
          rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
            (mul_circleChar_mem_ball hr0 hr1 θ)])
      rw [hcongr, f.norm_def]
      rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
      · have h1 : analyticBesovESeminorm 1 1 f < ⊤ := by simpa using f.satisfiesAnalyticBesovBound
        have hle : DiskHardySpace.radialMean 1 f r ≤ ‖f 0‖ + f.seminorm := by
          simpa [DiskAnalyticBesovSpace.seminorm_def] using
            radialMean_one_le_of_besov_one_one f.differentiableOn h1 hr0 hr1
        rw [Real.rpow_one]; linarith [norm_nonneg (f 0), f.seminorm_nonneg]
      · exact radialMean_le_of_besov hp1_lt hp2 f hr0 hr1

@[simp, grind =]
theorem DiskAnalyticBesovSpace.toDiskHardySpace_apply {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)]
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)) (z : ℂ) :
    DiskAnalyticBesovSpace.toDiskHardySpace hp2 f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [DiskAnalyticBesovSpace.toDiskHardySpace]
    exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
  · rw [DiskHardySpace.eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]

/-- Operator-norm bound `‖toDiskHardySpace hp2 f‖ ≤ 9 * ‖f‖`. -/
theorem DiskAnalyticBesovSpace.norm_toDiskHardySpace_le {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)]
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)) :
    ‖DiskAnalyticBesovSpace.toDiskHardySpace hp2 f‖ ≤ 9 * ‖f‖ :=
  ((DiskAnalyticBesovSpace.toDiskHardySpace hp2).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg f))

/-- For `1 ≤ p` and `f : DiskHardySpace p`, the $H^1$ radial mean at `r ∈ [0, 1)` is bounded
by `‖f‖`. -/
theorem radialMean_one_le_norm_of_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean 1 f r ≤ ‖f‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have h1 := radialSliceELpNorm_le_of_le hpe1 f r
  rw [show radialSliceELpNorm 1 f r = ENNReal.ofReal (DiskHardySpace.radialMean 1 f r) by
        simpa using radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top
          f.continuousOn hr0 hr1,
      radialSliceELpNorm_eq_ofReal_radialMean
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp1)).ne' ENNReal.ofReal_ne_top
        f.continuousOn hr0 hr1, ENNReal.toReal_ofReal (zero_le_one.trans hp1)] at h1
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (DiskHardySpace.radialMean_nonneg p f r) _)).mp h1
  calc DiskHardySpace.radialMean 1 f r
      ≤ (DiskHardySpace.radialMean p f r) ^ (1 / p) := hreal
    _ ≤ (‖f‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg p f r)
        (DiskHardySpace.radialMean_le_norm_rpow f ⟨hr0, hr1⟩) (by positivity)
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg f),
          mul_one_div_cancel (zero_lt_one.trans_le hp1).ne', Real.rpow_one]

/-- Continuous linear embedding $H^p(\mathbb{D}) \hookrightarrow H^1(\mathbb{D})$ for `1 ≤ p`
(with operator norm at most `1`). -/
def DiskHardySpace.toDiskHardySpaceOne {p : ℝ} [Fact (1 ≤ p)] :
    DiskHardySpace p →L[ℂ] DiskHardySpace 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
        ((DiskHardySpace.satisfiesHardyBound_iff 1 f).mpr
          ⟨‖f‖, fun _ hr ↦ radialMean_one_le_norm_of_diskHardySpace f hr.1 hr.2⟩)
      map_add' := fun f g ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp only [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.add_apply]
      map_smul' := fun c f ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp only [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          RingHom.id_apply, DiskHardySpace.smul_apply] }
    1 fun f ↦ by
      let F : DiskHardySpace 1 := DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
        ((DiskHardySpace.satisfiesHardyBound_iff 1 f).mpr
          ⟨‖f‖, fun _ hr ↦ radialMean_one_le_norm_of_diskHardySpace f hr.1 hr.2⟩)
      rw [one_mul]
      refine DiskHardySpace.norm_le_of_forall_radialMean_le F (norm_nonneg f) fun r ⟨hr0, hr1⟩ ↦ ?_
      rw [Real.rpow_one]
      have hcongr : DiskHardySpace.radialMean 1 F r = DiskHardySpace.radialMean 1 f r := by
        rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp [F]
          rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
            (mul_circleChar_mem_ball hr0 hr1 θ)])
      rw [hcongr]; exact radialMean_one_le_norm_of_diskHardySpace f hr0 hr1

@[simp, grind =]
theorem DiskHardySpace.toDiskHardySpaceOne_apply {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) (z : ℂ) : DiskHardySpace.toDiskHardySpaceOne f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [DiskHardySpace.toDiskHardySpaceOne]
    exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
  · rw [DiskHardySpace.eq_zero_of_notMem _ hz, f.eq_zero_of_notMem hz]

/-- Continuous linear embedding $\mathcal{B}^0_{p,p}(\mathbb{D}) \hookrightarrow H^1(\mathbb{D})$
for `1 ≤ p ≤ 2`, obtained by composing
$\mathcal{B}^0_{p,p} \hookrightarrow H^p \hookrightarrow H^1$. -/
def DiskAnalyticBesovSpace.toDiskHardySpaceOne {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)] :
    DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p) →L[ℂ] DiskHardySpace 1 :=
  DiskHardySpace.toDiskHardySpaceOne.comp (DiskAnalyticBesovSpace.toDiskHardySpace hp2)

@[simp, grind =]
theorem DiskAnalyticBesovSpace.toDiskHardySpaceOne_apply {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)]
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)) (z : ℂ) :
    DiskAnalyticBesovSpace.toDiskHardySpaceOne hp2 f z = f z := by
  simp [DiskAnalyticBesovSpace.toDiskHardySpaceOne]

/-- Operator-norm bound `‖toDiskHardySpaceOne hp2 f‖ ≤ 9 * ‖f‖`. -/
theorem DiskAnalyticBesovSpace.norm_toDiskHardySpaceOne_le {p : ℝ} (hp2 : p ≤ 2) [Fact (1 ≤ p)]
    (f : DiskAnalyticBesovSpace (ENNReal.ofReal p) (ENNReal.ofReal p)) :
    ‖DiskAnalyticBesovSpace.toDiskHardySpaceOne hp2 f‖ ≤ 9 * ‖f‖ :=
  ((DiskHardySpace.toDiskHardySpaceOne.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg _))).trans
    (by simpa using DiskAnalyticBesovSpace.norm_toDiskHardySpace_le hp2 f)

end LittlewoodPaleyEmbedding

end Complex
