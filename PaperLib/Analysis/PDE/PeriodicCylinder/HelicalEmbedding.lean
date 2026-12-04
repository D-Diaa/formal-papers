/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicCylinder.HelicalSymmetry

import PaperLib.Analysis.PDE.BallMorrey
import PaperLib.Analysis.PrimitiveEquations.AnisotropicSobolev
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Helical Ladyzhenskaya Interpolation on Non-Helical Cylinders

Rotation-invariant Fubini decomposition on slab cylinders `slabCylinder x r`, two-sided
geometric slice-weight bounds (`sliceWeight_le_of_one`, `le_sliceWeight_two`), and the
unconditional helical Ladyzhenskaya / Gagliardo–Nirenberg interpolation inequality on
non-helical cylinders `C(x, 1) ⊆ C(x, 2)`.

## Main declarations

* `PeriodicCylinder.sliceWeight`: geometric slice-length weight
  `W(x, r, w) = μ{z ∈ [-π, π) : ‖R₂(σz) w - x̃‖ < r}`.
* `PeriodicCylinder.lintegral_slabCylinder_comp_rot2`: rotation-invariant Fubini identity on
  `slabCylinder x r`.
* `PeriodicCylinder.sliceWeight_eq_zero_of_abs_norm_sub_ge`,
  `PeriodicCylinder.sliceWeight_le_of_one`, `PeriodicCylinder.le_sliceWeight_two`: support and
  two-sided `O((1 + ‖x̃‖)⁻¹)` bounds for `sliceWeight`.
* `PeriodicCylinder.exists_helical_l4_cylinder_le`: helical Gagliardo–Nirenberg / Ladyzhenskaya
  interpolation inequality on non-helical cylinders `C(x, 1)` controlled by `L²` and `H¹`
  norms on `C(x, 2)`.
-/

@[expose] public section

noncomputable section

namespace PeriodicCylinder

open Filter Function MeasureTheory Metric Real Set WithLp
open _root_.TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Slice Weight and Rotation-Invariant Fubini Identity -/

section SliceWeight

/-- Geometric slice-length weight `W(x, r, w) = μ{z ∈ [-π, π) : ‖R₂(σz) w - x̃‖ < r}`. -/
def sliceWeight (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  volume {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < r}

theorem sliceWeight_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    sliceWeight σ x r w = volume {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < r} := rfl

private lemma lintegral_slabCylinder_eq_lintegral_slice (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 < r) {H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w : EuclideanSpace ℝ (Fin 2),
      ∫⁻ z in {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < r},
        H (lift23 (rot2 (σ * z) w) z) =
      ∫⁻ y in slabCylinder x r, H y := by
  have hpre : vec3EquivProd ⁻¹' (ball (projXY x) r ×ˢ Ico (-π) π) = slabCylinder x r := by
    ext y; change (projXY y ∈ ball (projXY x) r ∧ y 2 ∈ Ico (-π) π) ↔ y ∈ slabCylinder x r
    exact (mem_slabCylinder_iff_ball hr).symm
  have h1 := measurePreserving_vec3EquivProd.setLIntegral_comp_preimage_emb
    vec3EquivProd.measurableEmbedding (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ H (lift23 p.1 p.2))
    (ball (projXY x) r ×ˢ Ico (-π) π)
  rw [hpre] at h1
  simp_rw [show ∀ y, H (lift23 (vec3EquivProd y).1 (vec3EquivProd y).2) = H y from
    fun y ↦ congrArg H (lift23_projXY y)] at h1
  have hmeas_prod : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ H (lift23 p.1 p.2))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod volume |>.restrict
        (ball (projXY x) r ×ˢ Ico (-π) π)) := by
    rw [← Measure.volume_eq_prod]
    exact (hH.comp vec3EquivProd.symm.measurable).aemeasurable.restrict
  rw [h1, Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas_prod]
  have hinner : ∀ z : ℝ, ∫⁻ u in ball (projXY x) r, H (lift23 u z) =
      ∫⁻ w, {w | ‖rot2 (σ * z) w - projXY x‖ < r}.indicator
        (fun w ↦ H (lift23 (rot2 (σ * z) w) z)) w := fun z ↦ by
    have hset : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | ‖rot2 (σ * z) w - projXY x‖ < r} :=
      ((rot2 (σ * z)).continuous.sub continuous_const).norm.measurable measurableSet_Iio
    have hmp := (rot2_measurePreserving (σ * z)).setLIntegral_comp_preimage_emb
      (rot2 (σ * z)).toHomeomorph.measurableEmbedding (fun u ↦ H (lift23 u z)) (ball (projXY x) r)
    rw [show (rot2 (σ * z)) ⁻¹' ball (projXY x) r = {w | ‖rot2 (σ * z) w - projXY x‖ < r} from
      rfl] at hmp
    rw [← hmp, lintegral_indicator hset]
  simp_rw [hinner]
  have hmeasF : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      {w | ‖rot2 (σ * p.1) w - projXY x‖ < r}.indicator
        (fun w ↦ H (lift23 (rot2 (σ * p.1) w) p.1)) p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          {w | ‖rot2 (σ * p.1) w - projXY x‖ < r}.indicator
            (fun w ↦ H (lift23 (rot2 (σ * p.1) w) p.1)) p.2) =
        {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖rot2 (σ * p.1) p.2 - projXY x‖ < r}.indicator
          (fun p ↦ H (lift23 (rot2 (σ * p.1) p.2) p.1)) := by ext p; simp [indicator]
    rw [heq]
    have hm_lift2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        lift23 (rot2 (σ * p.1) p.2) p.1) := vec3EquivProd.symm.measurable.comp
      ((continuous_rot2_apply.comp ((continuous_const.mul continuous_fst).prodMk
        continuous_snd)).measurable.prodMk measurable_fst)
    exact (hH.comp hm_lift2).indicator (((continuous_rot2_apply.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)).sub
      continuous_const).norm.measurable measurableSet_Iio)
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ico (-π) π))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := fun z w ↦ {w' | ‖rot2 (σ * z) w' - projXY x‖ < r}.indicator
      (fun w' ↦ H (lift23 (rot2 (σ * z) w') z)) w) hmeasF.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  have hset_z : MeasurableSet {z : ℝ | ‖rot2 (σ * z) w - projXY x‖ < r} :=
    ((continuous_rot2_apply.comp ((continuous_const.mul continuous_id).prodMk
      continuous_const)).sub continuous_const).norm.measurable measurableSet_Iio
  have hind : (fun z : ℝ ↦ {w' : EuclideanSpace ℝ (Fin 2) |
        ‖rot2 (σ * z) w' - projXY x‖ < r}.indicator
          (fun w' ↦ H (lift23 (rot2 (σ * z) w') z)) w) =
      {z : ℝ | ‖rot2 (σ * z) w - projXY x‖ < r}.indicator
        (fun z ↦ H (lift23 (rot2 (σ * z) w) z)) := by ext z; simp [indicator]
  rw [hind, setLIntegral_indicator hset_z, inter_comm]; rfl

/-- Rotation-invariant Fubini identity on `slabCylinder x r`: for any nonnegative measurable
planar function `g : ℝ² → ℝ≥0∞`,
`∫⁻ y in slabCylinder x r, g (R₂(-σ y₂) ỹ) = ∫⁻ w, g w * sliceWeight σ x r w`. -/
theorem lintegral_slabCylinder_comp_rot2 (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in slabCylinder x r, g (rot2 (-σ * y 2) (projXY y)) =
      ∫⁻ w, g w * sliceWeight σ x r w := by
  have hm_rot : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ rot2 (-σ * y 2) (projXY y)) :=
    (continuous_rot2_apply.comp
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _)))).measurable
  change ∫⁻ y in slabCylinder x r, (g ∘ fun y ↦ rot2 (-σ * y 2) (projXY y)) y = _
  rw [← lintegral_slabCylinder_eq_lintegral_slice σ x hr (hg.comp hm_rot)]
  refine lintegral_congr fun w ↦ ?_
  have hcongr : ∀ z : ℝ, (g ∘ fun y ↦ rot2 (-σ * y 2) (projXY y))
      (lift23 (rot2 (σ * z) w) z) = g w := fun z ↦ by
    dsimp only [comp_apply]
    rw [lift23_apply_two, projXY_lift23, ← rot2_add, neg_mul, neg_add_cancel, rot2_zero]; rfl
  simp_rw [hcongr, setLIntegral_const, sliceWeight_def]

/-- `sliceWeight σ x r w` vanishes whenever `|‖w‖ - ‖projXY x‖| ≥ r`. -/
theorem sliceWeight_eq_zero_of_abs_norm_sub_ge (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} {w : EuclideanSpace ℝ (Fin 2)} (hw : r ≤ |‖w‖ - ‖projXY x‖|) :
    sliceWeight σ x r w = 0 := by
  have hempty : {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < r} = ∅ := by
    ext z; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]; intro _
    calc r ≤ |‖w‖ - ‖projXY x‖| := hw
      _ = |‖rot2 (σ * z) w‖ - ‖projXY x‖| := by rw [(rot2 (σ * z)).norm_map]
      _ ≤ ‖rot2 (σ * z) w - projXY x‖ := abs_norm_sub_norm_le _ _
  rw [sliceWeight_def, hempty, measure_empty]

private lemma norm_rot2_sub_self_eq (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2 θ w - w‖ = 2 * ‖w‖ * |sin (θ / 2)| := by
  have hsq : ‖rot2 θ w - w‖ ^ 2 = (2 * ‖w‖ * |sin (θ / 2)|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, rot2_apply_zero, rot2_apply_one]
    have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have h2 := cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
      linarith [cos_sq_add_sin_sq (θ / 2)]
    have hnw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [mul_pow, mul_pow, sq_abs, hnw]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * (cos_sq_add_sin_sq θ - 2 * hcos)
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_rot2_sub_self_le (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2 θ w - w‖ ≤ ‖w‖ * |θ| := by
  rw [norm_rot2_sub_self_eq]
  calc 2 * ‖w‖ * |sin (θ / 2)| ≤ 2 * ‖w‖ * |θ / 2| :=
        mul_le_mul_of_nonneg_left abs_sin_le_abs (by positivity)
    _ = ‖w‖ * |θ| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring

/-- Upper bound on the slice weight for radius `1`: `W(x, 1, w) ≤ 12π / (1 + ‖x̃‖)`. -/
theorem sliceWeight_le_of_one {σ : ℝ} (hσ : |σ| = 1) (x : EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 2)) :
    sliceWeight σ x 1 w ≤ ENNReal.ofReal (12 * π / (1 + ‖projXY x‖)) := by
  by_cases hx : ‖projXY x‖ ≤ 2
  · have hvol : sliceWeight σ x 1 w ≤ volume (Ico (-π) π) := measure_mono fun _ hz ↦ hz.1
    rw [volume_Ico, sub_neg_eq_add] at hvol
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by positivity)]; nlinarith [pi_pos, norm_nonneg (projXY x)]
  · push Not at hx
    by_cases hw : 1 ≤ |‖w‖ - ‖projXY x‖|
    · rw [sliceWeight_eq_zero_of_abs_norm_sub_ge σ x hw]; exact bot_le
    · push Not at hw
      have hw1 : 1 < ‖w‖ := by linarith [(abs_lt.mp hw).1]
      have hw3 : 1 + ‖projXY x‖ ≤ 3 * ‖w‖ := by linarith [(abs_lt.mp hw).1]
      let S := {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < 1}
      have hsub : ∀ T ⊆ S, (∀ z₁ ∈ T, ∀ z₂ ∈ T, |z₁ - z₂| ≤ π) →
          volume T ≤ ENNReal.ofReal (2 * π / ‖w‖) := fun T hTS hdiam ↦ by
        rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
        · simp
        · have hIcc : T ⊆ Icc (z₀ - π / ‖w‖) (z₀ + π / ‖w‖) := fun z hz ↦ by
            have hrot : ‖rot2 (σ * (z - z₀)) w - w‖ < 2 := by
              have htri : ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖ < 2 := calc
                ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖
                  = ‖(rot2 (σ * z) w - projXY x) - (rot2 (σ * z₀) w - projXY x)‖ := by
                      rw [sub_sub_sub_cancel_right]
                _ ≤ ‖rot2 (σ * z) w - projXY x‖ + ‖rot2 (σ * z₀) w - projXY x‖ := norm_sub_le _ _
                _ < 1 + 1 := add_lt_add (hTS hz).2 (hTS hz₀).2
                _ = 2 := by norm_num
              calc ‖rot2 (σ * (z - z₀)) w - w‖
                _ = ‖rot2 (σ * z₀) (rot2 (σ * (z - z₀)) w - w)‖ := ((rot2 (σ * z₀)).norm_map _).symm
                _ = ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖ := by
                    rw [map_sub, ← rot2_add]; congr 2; ring_nf
                _ < 2 := htri
            rw [norm_rot2_sub_self_eq] at hrot
            have hle : |σ * (z - z₀) / 2| ≤ π / 2 := by
              rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
              exact div_le_div_of_nonneg_right (hdiam z hz z₀ hz₀) (two_pos : (0 : ℝ) < 2).le
            have hj := mul_abs_le_abs_sin hle
            rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hj
            have h2 : (‖w‖ * |z - z₀| * 2) / π < 2 := calc
              (‖w‖ * |z - z₀| * 2) / π = 2 * ‖w‖ * (2 / π * (|z - z₀| / 2)) := by ring
              _ ≤ 2 * ‖w‖ * |sin (σ * (z - z₀) / 2)| := by gcongr
              _ < 2 := hrot
            rw [div_lt_iff₀ pi_pos] at h2
            have hlt : |z - z₀| < π / ‖w‖ := (lt_div_iff₀ (by positivity)).mpr (by linarith)
            exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          refine (measure_mono hIcc).trans ?_
          rw [volume_Icc]; refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl
      have hS_sub : S ⊆ (S ∩ Ico (-π) 0) ∪ (S ∩ Ico 0 π) := fun z hz ↦ by
        rcases lt_or_ge z 0 with hz0 | hz0 <;>
          [exact Or.inl ⟨hz, hz.1.1, hz0⟩; exact Or.inr ⟨hz, hz0, hz.1.2⟩]
      have hd1 : ∀ z₁ ∈ S ∩ Ico (-π) 0, ∀ z₂ ∈ S ∩ Ico (-π) 0, |z₁ - z₂| ≤ π := fun _ h₁ _ h₂ ↦
        abs_le.mpr ⟨by linarith [h₁.2.1, h₂.2.2], by linarith [h₁.2.2, h₂.2.1]⟩
      have hd2 : ∀ z₁ ∈ S ∩ Ico 0 π, ∀ z₂ ∈ S ∩ Ico 0 π, |z₁ - z₂| ≤ π := fun _ h₁ _ h₂ ↦
        abs_le.mpr ⟨by linarith [h₁.2.1, h₂.2.2], by linarith [h₁.2.2, h₂.2.1]⟩
      calc sliceWeight σ x 1 w
        _ ≤ volume (S ∩ Ico (-π) 0) + volume (S ∩ Ico 0 π) :=
            (measure_mono hS_sub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (2 * π / ‖w‖) + ENNReal.ofReal (2 * π / ‖w‖) :=
            add_le_add (hsub _ inter_subset_left hd1) (hsub _ inter_subset_left hd2)
        _ = ENNReal.ofReal (4 * π / ‖w‖) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (12 * π / (1 + ‖projXY x‖)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]

/-- Lower bound on the slice weight for radius `2` on the annulus `|‖w‖ - ‖x̃‖| < 3/2`. -/
theorem le_sliceWeight_two {σ : ℝ} (hσ : |σ| = 1) (x : EuclideanSpace ℝ (Fin 3))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : |‖w‖ - ‖projXY x‖| < 3 / 2) :
    ENNReal.ofReal ((1 / 4) / (1 + ‖projXY x‖)) ≤ sliceWeight σ x 2 w := by
  have hpi_ge : (1 / 4) / (1 + ‖projXY x‖) ≤ 2 * π := by
    have : (1 / 4) / (1 + ‖projXY x‖) ≤ 1 / 4 :=
      div_le_self (by norm_num) (by linarith [norm_nonneg (projXY x)])
    linarith [two_le_pi]
  by_cases h0 : w = 0 ∨ projXY x = 0
  · have hsub : Ico (-π) π ⊆ {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < 2} := fun z hz ↦ by
      refine ⟨hz, ?_⟩
      rcases h0 with rfl | hx0
      · simpa [abs_of_nonneg (norm_nonneg _)] using hw.trans (by norm_num)
      · rw [hx0, sub_zero, (rot2 (σ * z)).norm_map]
        rw [hx0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hw; linarith
    have hv : volume (Ico (-π) π) = ENNReal.ofReal (2 * π) := by
      rw [volume_Ico, sub_neg_eq_add, ← two_mul]
    exact (ENNReal.ofReal_le_ofReal hpi_ge).trans (hv ▸ measure_mono hsub)
  · push Not at h0; rcases h0 with ⟨hw0, hx0⟩
    let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ ⟨u 0, u 1⟩
    have htoC_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖toC u‖ = ‖u‖ := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [toC, Real.norm_eq_abs, sq]
    have htoC_rot : ∀ θ (u : EuclideanSpace ℝ (Fin 2)),
        toC (rot2 θ u) = Complex.exp (-θ * Complex.I) * toC u := fun θ u ↦ by
      apply Complex.ext <;> [simp [toC, Complex.exp_re, Complex.exp_im];
        (simp [toC, Complex.exp_re, Complex.exp_im]; ring)]
    have hcx0 : toC (projXY x) ≠ 0 :=
      fun h ↦ hx0 (by rw [← norm_eq_zero, ← htoC_norm, h, norm_zero])
    let θ₀ : ℝ := Complex.arg (toC w / toC (projXY x))
    let z₀ : ℝ := σ * θ₀
    have hσ2 : σ * σ = 1 := by rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl <;> norm_num
    have halign : ‖rot2 (σ * z₀) w - projXY x‖ = |‖w‖ - ‖projXY x‖| := by
      rw [show σ * z₀ = θ₀ by dsimp [z₀]; rw [← mul_assoc, hσ2, one_mul], ← htoC_norm,
        show toC (rot2 θ₀ w - projXY x) = toC (rot2 θ₀ w) - toC (projXY x) from
          Complex.ext rfl rfl, htoC_rot]
      have harg := Complex.norm_mul_exp_arg_mul_I (toC w / toC (projXY x))
      have hexp : Complex.exp (-θ₀ * Complex.I) * toC w =
          (↑(‖w‖ / ‖projXY x‖) : ℂ) * toC (projXY x) := by
        have h1 : Complex.exp (-θ₀ * Complex.I) * (toC w / toC (projXY x)) =
            ↑(‖toC w / toC (projXY x)‖) := by
          calc Complex.exp (-θ₀ * Complex.I) * (toC w / toC (projXY x))
            _ = Complex.exp (-θ₀ * Complex.I) *
                  (↑‖toC w / toC (projXY x)‖ * Complex.exp (θ₀ * Complex.I)) := by rw [harg]
            _ = ↑‖toC w / toC (projXY x)‖ *
                  (Complex.exp (-θ₀ * Complex.I) * Complex.exp (θ₀ * Complex.I)) := by ring
            _ = ↑‖toC w / toC (projXY x)‖ := by
                rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
        calc Complex.exp (-θ₀ * Complex.I) * toC w
          _ = (Complex.exp (-θ₀ * Complex.I) * (toC w / toC (projXY x))) * toC (projXY x) := by
              rw [mul_assoc, div_mul_cancel₀ _ hcx0]
          _ = (↑(‖w‖ / ‖projXY x‖) : ℂ) * toC (projXY x) := by
              rw [h1, norm_div, htoC_norm, htoC_norm]
      have hxpos : 0 < ‖projXY x‖ := norm_pos_iff.mpr hx0
      rw [hexp, show (↑(‖w‖ / ‖projXY x‖) : ℂ) * toC (projXY x) - toC (projXY x) =
          (↑(‖w‖ / ‖projXY x‖ - 1) : ℂ) * toC (projXY x) by push_cast; ring,
        norm_mul, Complex.norm_real, htoC_norm, Real.norm_eq_abs,
        show ‖w‖ / ‖projXY x‖ - 1 = (‖w‖ - ‖projXY x‖) / ‖projXY x‖ by field_simp [hxpos.ne'],
        abs_div, abs_of_pos hxpos, div_mul_cancel₀ _ hxpos.ne']
    let δ : ℝ := (1 / 4) / (1 + ‖projXY x‖)
    have hgood : ∀ z : ℝ, |z - z₀| < δ → ‖rot2 (σ * z) w - projXY x‖ < 2 := fun z hz ↦ by
      have hrot_diff : ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖ = ‖rot2 (σ * (z - z₀)) w - w‖ := by
        calc ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖
          _ = ‖rot2 (σ * z₀) (rot2 (σ * (z - z₀)) w - w)‖ := by
              rw [map_sub, ← rot2_add]; congr 2; ring_nf
          _ = ‖rot2 (σ * (z - z₀)) w - w‖ := (rot2 (σ * z₀)).norm_map _
      have hw_ub : ‖w‖ < ‖projXY x‖ + 3 / 2 := by linarith [(abs_lt.mp hw).2]
      have h1 : ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖ < 1 / 2 := by
        rw [hrot_diff]
        calc ‖rot2 (σ * (z - z₀)) w - w‖ ≤ ‖w‖ * |σ * (z - z₀)| := norm_rot2_sub_self_le _ _
          _ = ‖w‖ * |z - z₀| := by rw [abs_mul, hσ, one_mul]
          _ ≤ ‖w‖ * δ := mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
          _ < (‖projXY x‖ + 3 / 2) * δ := by nlinarith [show 0 < δ by positivity]
          _ ≤ 1 / 2 := by
              dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg (projXY x)]
      calc ‖rot2 (σ * z) w - projXY x‖
        _ = ‖(rot2 (σ * z) w - rot2 (σ * z₀) w) + (rot2 (σ * z₀) w - projXY x)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖rot2 (σ * z) w - rot2 (σ * z₀) w‖ + ‖rot2 (σ * z₀) w - projXY x‖ := norm_add_le _ _
        _ < 1 / 2 + 3 / 2 := add_lt_add h1 (halign.symm ▸ hw)
        _ = 2 := by norm_num
    have hz₀_mem : z₀ ∈ Icc (-π) π := by
      have h1 : -π ≤ θ₀ := (Complex.neg_pi_lt_arg _).le; have h2 : θ₀ ≤ π := Complex.arg_le_pi _
      rcases abs_eq zero_le_one |>.mp hσ with hpos | hneg <;>
        [simpa [z₀, hpos] using ⟨h1, h2⟩; simpa [z₀, hneg] using ⟨by linarith, by linarith⟩]
    have hδle : δ ≤ 1 / 4 := div_le_self (by norm_num) (by linarith [norm_nonneg (projXY x)])
    rcases le_or_gt z₀ 0 with hz0 | hz0
    · refine (show ENNReal.ofReal δ = volume (Ioo z₀ (z₀ + δ)) by
        rw [volume_Ioo, add_sub_cancel_left]).trans_le (measure_mono fun z ⟨hlo, hhi⟩ ↦ ?_)
      exact ⟨⟨by linarith [hz₀_mem.1], by linarith [two_le_pi]⟩,
        hgood z (by rw [abs_of_pos (sub_pos.mpr hlo)]; linarith)⟩
    · refine (show ENNReal.ofReal δ = volume (Ioo (z₀ - δ) z₀) by
        rw [volume_Ioo, sub_sub_cancel]).trans_le (measure_mono fun z ⟨hlo, hhi⟩ ↦ ?_)
      exact ⟨⟨by linarith [two_le_pi], hhi.trans_le hz₀_mem.2⟩,
        hgood z (by rw [abs_of_neg (sub_neg.mpr hhi), neg_sub]; linarith)⟩

end SliceWeight

/-! ### 2. Polar Coordinate Estimates, Cutoffs, and Helical Ladyzhenskaya Interpolation -/

section HelicalInterpolation

private lemma lintegral_euclideanTwo_polar (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    ∫⁻ w : EuclideanSpace ℝ (Fin 2), f w =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * f (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]) := by
  have h1 := ((PiLp.volume_preserving_toLp (Fin 2)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding f).symm
  have h2 : (∫⁻ x : Fin 2 → ℝ, f (toLp 2 x)) = ∫⁻ p : ℝ × ℝ, f (toLp 2 ![p.1, p.2]) := by
    have hmp := (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).measurableEmbedding
      (fun p : ℝ × ℝ ↦ f (toLp 2 ![p.1, p.2]))
    rw [← hmp]; exact lintegral_congr fun x ↦ by congr 1; ext i; fin_cases i <;> rfl
  rw [h1, h2, ← _root_.lintegral_comp_polarCoord_symm]; rfl

private lemma periodic_setLIntegral_Ioc_eq' {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * π)) (a b : ℝ) :
    ∫⁻ t in Ioc a (a + 2 * π), f t = ∫⁻ t in Ioc b (b + 2 * π), f t := by
  refine (isAddFundamentalDomain_Ioc two_pi_pos a).setLIntegral_eq
    (isAddFundamentalDomain_Ioc two_pi_pos b) f fun g t ↦ ?_
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
  change f (g.1 + t) = f t; rw [← hk, add_comm]; exact (hf.zsmul k) t

private lemma lift23_zero_contDiff :
    ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ lift23 w 0) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.of_le (mod_cast le_top)).comp
    (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le (mod_cast le_top)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.of_le (mod_cast le_top)
      · exact contDiff_const)

private lemma norm_eq_slice_rot2 {σ : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_hel : IsHelicalVector σ u) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖u y‖ = ‖u (lift23 (rot2 (-σ * y 2) (projXY y)) 0)‖ := by
  have harg : rotZ (-σ * y 2) (toLp 2 ![y 0, y 1, 0]) = lift23 (rot2 (-σ * y 2) (projXY y)) 0 := by
    ext i; fin_cases i <;> simp [cos_neg, sin_neg]
  conv_lhs => rw [hu_hel.eq_rotZ_slice y, (rotZ (σ * y 2)).norm_map, harg]

private lemma norm_fderiv_slice_le {σ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu_diff : Differentiable ℝ u)
    (hu_hel : IsHelicalVector σ u) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (lift23 w 0))
        (rot2 (-σ * y 2) (projXY y))‖ ≤ ‖fderiv ℝ u y‖ := by
  let z := y 2; let w₀ := rot2 (-σ * z) (projXY y)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun h ↦ lift23 (rot2 (σ * z) h) 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun (i : Fin 3) ↦ by
        fin_cases i
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (rot2 (σ * z)).continuous
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (rot2 (σ * z)).continuous
        · exact continuous_const) }
  have hL : ∀ h, L h = lift23 (rot2 (σ * z) h) 0 := fun _ ↦ rfl
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    have h2 : (L h).ofLp 2 = 0 := rfl
    simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hsq : ‖(L h).ofLp 0‖ ^ 2 + ‖(L h).ofLp 1‖ ^ 2 = ‖rot2 (σ * z) h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [hsq, (rot2 (σ * z)).norm_map]
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦ L w + lift23 0 z
  have hTw : T w₀ = y := by ext i; fin_cases i <;> simp [T, hL, w₀, z, ← rot2_add]
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (lift23 w 0)) =
      (rotZ (-σ * z) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ u ∘ T := by
    ext1 w
    have hs := hu_hel.eq_rotZ_slice (T w)
    have hT2 : T w 2 = z := by simp [T, hL]
    have hTp : rotZ (-σ * T w 2) (toLp 2 ![T w 0, T w 1, 0]) = lift23 w 0 := by
      rw [hT2]; ext i; fin_cases i <;> simp [T, hL, cos_neg, sin_neg]
      · linear_combination w 0 * cos_sq_add_sin_sq (σ * z)
      · linear_combination w 1 * cos_sq_add_sin_sq (σ * z)
    rw [hTp] at hs
    simp only [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe]
    rw [hs, hT2, ← rotZ_add, neg_mul, neg_add_cancel, rotZ_zero]; rfl
  let Rlin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := rotZ (-σ * z)
  have hfd_u : HasFDerivAt u (fderiv ℝ u y) (T w₀) := hTw ▸ (hu_diff y).hasFDerivAt
  have hfd := (Rlin.hasFDerivAt.comp w₀ (hfd_u.comp w₀ (L.hasFDerivAt.add_const _))).fderiv
  rw [← heq] at hfd; rw [hfd]
  calc ‖Rlin.comp ((fderiv ℝ u y).comp L)‖
    _ ≤ ‖Rlin‖ * (‖fderiv ℝ u y‖ * ‖L‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖fderiv ℝ u y‖ * 1) := by
        gcongr; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Rlin]
    _ = ‖fderiv ℝ u y‖ := by ring

private lemma norm_deriv_polar_rad_le {σ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu_diff : Differentiable ℝ u)
    (hu_hel : IsHelicalVector σ u) (y : EuclideanSpace ℝ (Fin 3)) (ρ ξ : ℝ)
    (hy : rot2 (-σ * y 2) (projXY y) = toLp 2 ![ρ * cos ξ, ρ * sin ξ]) :
    ‖deriv (fun r : ℝ ↦ u (lift23 (toLp 2 ![r * cos ξ, r * sin ξ]) 0)) ρ‖ ≤ ‖fderiv ℝ u y‖ := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦ u (lift23 w 0)
  let dir : EuclideanSpace ℝ (Fin 2) := toLp 2 ![cos ξ, sin ξ]
  have hdir_norm : ‖dir‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [dir, Real.norm_eq_abs, sq_abs, one_pow]; exact cos_sq_add_sin_sq ξ
  have hcurve : HasDerivAt (fun r : ℝ ↦ toLp 2 ![r * cos ξ, r * sin ξ]) dir ρ := by
    rw [show (fun r : ℝ ↦ toLp 2 ![r * cos ξ, r * sin ξ]) = fun r : ℝ ↦ r • dir from
      funext fun r ↦ by ext i; fin_cases i <;> simp [dir]]
    simpa using (hasDerivAt_id ρ).smul_const dir
  have hderiv : HasDerivAt (fun r : ℝ ↦ u (lift23 (toLp 2 ![r * cos ξ, r * sin ξ]) 0))
      (fderiv ℝ u₀ (toLp 2 ![ρ * cos ξ, ρ * sin ξ]) dir) ρ :=
    ((hu_diff.comp (lift23_zero_contDiff.differentiable one_ne_zero)) _).hasFDerivAt.comp_hasDerivAt
      ρ hcurve
  rw [hderiv.deriv, ← hy]
  calc ‖fderiv ℝ u₀ (rot2 (-σ * y 2) (projXY y)) dir‖
    _ ≤ ‖fderiv ℝ u₀ (rot2 (-σ * y 2) (projXY y))‖ * ‖dir‖ := (fderiv ℝ u₀ _).le_opNorm _
    _ ≤ ‖fderiv ℝ u y‖ := by rw [hdir_norm, mul_one]; exact norm_fderiv_slice_le hu_diff hu_hel y

private lemma norm_deriv_polar_ang_le {σ : ℝ} (hσ : |σ| = 1)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu_diff : Differentiable ℝ u)
    (hu_hel : IsHelicalVector σ u) (y : EuclideanSpace ℝ (Fin 3)) (ρ ξ : ℝ)
    (hy : rot2 (-σ * y 2) (projXY y) = toLp 2 ![ρ * cos ξ, ρ * sin ξ]) :
    ‖deriv (fun t : ℝ ↦ u (lift23 (toLp 2 ![ρ * cos t, ρ * sin t]) 0)) ξ‖ ≤
      ‖fderiv ℝ u y‖ + ‖u y‖ := by
  let z := y 2
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ u (lift23 (toLp 2 ![ρ * cos t, ρ * sin t]) 0)
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := (hu_diff _).comp ξ
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp
      (differentiable_pi.mpr fun (i : Fin 3) ↦ by
        fin_cases i
        · exact differentiable_const _ |>.mul differentiable_cos
        · exact differentiable_const _ |>.mul differentiable_sin
        · exact differentiable_const 0) ξ)
  have hγ_eq : (fun s : ℝ ↦ Φ (ξ + σ * s)) = fun s : ℝ ↦
      rotZ (-σ * (z + s)) (u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
    ext1 s
    have hrot2 : rot2 (-σ * (z + s))
        (projXY (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        toLp 2 ![ρ * cos (ξ + σ * s), ρ * sin (ξ + σ * s)] := by
      have hp : projXY (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = projXY y := by
        ext i; fin_cases i <;> simp
      rw [hp, show -σ * (z + s) = -σ * s + -σ * z by ring, rot2_add, hy]
      ext i; fin_cases i <;> simp [cos_add, sin_add] <;> ring
    have hs := hu_hel.eq_rotZ_slice (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hsub_rot : rotZ (-σ * (z + s))
        (toLp 2 ![(y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0,
          (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1, 0]) =
        lift23 (toLp 2 ![ρ * cos (ξ + σ * s), ρ * sin (ξ + σ * s)]) 0 := by
      rw [← hrot2]; ext i; fin_cases i <;> simp [z]
    rw [show (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = z + s by simp [z],
      hsub_rot] at hs
    dsimp [Φ]; rw [hs, ← rotZ_add, neg_mul, neg_add_cancel, rotZ_zero]; rfl
  have ha_xi : HasDerivAt (fun s : ℝ ↦ ξ + σ * s) σ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add ξ)
  have hΦ₀ : HasDerivAt Φ (deriv Φ ξ) (ξ + σ * 0) := by simpa using hΦ_diff.hasDerivAt
  have hL : HasDerivAt (fun s : ℝ ↦ Φ (ξ + σ * s)) (σ • deriv Φ ξ) 0 := by
    simpa [Function.comp_def] using hΦ₀.scomp (0 : ℝ) ha_xi
  let L₁ : EuclideanSpace ℝ (Fin 3) := rotZ (-σ * z) (fderiv ℝ u y (EuclideanSpace.single 2 1))
  let L₂ : EuclideanSpace ℝ (Fin 3) := (-σ) • toLp 2
    ![-sin (-σ * z) * u y 0 + cos (-σ * z) * u y 1,
      -cos (-σ * z) * u y 0 - sin (-σ * z) * u y 1, 0]
  have hR : HasDerivAt (fun s : ℝ ↦
      rotZ (-σ * (z + s)) (u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) (L₁ + L₂) 0 := by
    have hu_s : HasDerivAt (fun s : ℝ ↦ u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (fderiv ℝ u y (EuclideanSpace.single 2 1)) 0 :=
      (by simpa using (hu_diff y).hasFDerivAt : HasFDerivAt u (fderiv ℝ u y)
        (y + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add y)
    have ha : HasDerivAt (fun s : ℝ ↦ -σ * (z + s)) (-σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add z).const_mul (-σ)
    have hc : HasDerivAt (fun s ↦ cos (-σ * (z + s))) (-sin (-σ * z) * (-σ)) 0 := by
      simpa [comp_def] using (hasDerivAt_cos (-σ * (z + 0))).comp (0 : ℝ) ha
    have hs' : HasDerivAt (fun s ↦ sin (-σ * (z + s))) (cos (-σ * z) * (-σ)) 0 := by
      simpa [comp_def] using (hasDerivAt_sin (-σ * (z + 0))).comp (0 : ℝ) ha
    have hcomp : ∀ i : Fin 3, HasDerivAt
        (fun s : ℝ ↦ rotZ (-σ * (z + s)) (u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) i)
        ((L₁ + L₂) i) 0 := fun i ↦ by
      have hproj : ∀ j : Fin 3, HasDerivAt
          (fun s : ℝ ↦ u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) j)
          (fderiv ℝ u y (EuclideanSpace.single 2 1) j) 0 := fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hu_s
      fin_cases i
      · convert (hc.mul (hproj 0)).add (hs'.mul (hproj 1)) using 1
        · ext1 s; simp [cos_neg, sin_neg]
        · simp [L₁, L₂]; ring
      · convert ((hs'.neg).mul (hproj 0)).add (hc.mul (hproj 1)) using 1
        · ext1 s; simp [cos_neg, sin_neg]
        · simp [L₁, L₂]; ring
      · convert hproj 2 using 1 <;> simp [L₁, L₂]
    have hpi : HasDerivAt
        (fun s : ℝ ↦ (rotZ (-σ * (z + s))
          (u (y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).ofLp)
        (L₁ + L₂).ofLp 0 := by
      have h := (hasFDerivAt_pi.mpr fun i ↦ (hcomp i).hasFDerivAt).hasDerivAt
      convert h using 1
      ext i; simp
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0
      hpi
  have heq_d : σ • deriv Φ ξ = L₁ + L₂ := hL.unique (hγ_eq ▸ hR)
  have hsingle_norm : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have hnorm_L1 : ‖L₁‖ ≤ ‖fderiv ℝ u y‖ := by
    dsimp [L₁]; rw [(rotZ (-σ * z)).norm_map]
    exact ((fderiv ℝ u y).le_opNorm _).trans_eq (by rw [hsingle_norm, mul_one])
  have hnorm_L2 : ‖L₂‖ ≤ ‖u y‖ := by
    dsimp [L₂]; rw [norm_smul, Real.norm_eq_abs, abs_neg, hσ, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hid : (-sin (-σ * z) * u y 0 + cos (-σ * z) * u y 1) ^ 2 +
        (-cos (-σ * z) * u y 0 - sin (-σ * z) * u y 1) ^ 2 = u y 0 ^ 2 + u y 1 ^ 2 := by
      linear_combination (u y 0 ^ 2 + u y 1 ^ 2) * cos_sq_add_sin_sq (-σ * z)
    change (-sin (-σ * z) * u y 0 + cos (-σ * z) * u y 1) ^ 2 +
        (-cos (-σ * z) * u y 0 - sin (-σ * z) * u y 1) ^ 2 + 0 ^ 2 ≤
      u y 0 ^ 2 + u y 1 ^ 2 + u y 2 ^ 2
    rw [hid]; nlinarith [sq_nonneg (u y 2)]
  calc ‖deriv Φ ξ‖ = |σ| * ‖deriv Φ ξ‖ := by rw [hσ, one_mul]
    _ = ‖σ • deriv Φ ξ‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖L₁ + L₂‖ := by rw [heq_d]
    _ ≤ ‖fderiv ℝ u y‖ + ‖u y‖ := (norm_add_le _ _).trans (add_le_add hnorm_L1 hnorm_L2)

private lemma integrableOn_slabCylinder {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IntegrableOn f (slabCylinder x r) := by
  have hsub : slabCylinder x r ⊆ closedBall x (|r| + π + |x 2| + 1) := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h01 : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 < |r| ^ 2 := by simpa [sq_abs] using hy.1
    have h2 : |y 2 - x 2| ≤ π + |x 2| :=
      (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨hy.2.1, hy.2.2.le⟩) le_rfl)
    have h2sq : (y 2 - x 2) ^ 2 ≤ (π + |x 2|) ^ 2 := by
      rw [← sq_abs (y 2 - x 2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [pi_pos, abs_nonneg r, abs_nonneg (x 2)]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

private lemma integrable_norm_pow_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {f : E → F}
    (hf : Continuous f) (hcs : HasCompactSupport f) {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun x ↦ ‖f x‖ ^ k) :=
  ((continuous_pow k).comp hf.norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcs fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0, hk]))

private lemma lintegral_enorm_pow_eq_ofReal_integral {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {f : E → F} {k : ℕ} (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ k) s μ) :
    ∫⁻ x in s, ‖f x‖ₑ ^ k ∂μ = ENNReal.ofReal (∫ x in s, ‖f x‖ ^ k ∂μ) := by
  have heq : (fun x ↦ ‖f x‖ₑ ^ k) = fun x ↦ ENNReal.ofReal (‖f x‖ ^ k) := by
    ext x; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  exact (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ by positivity)).symm

private lemma setIntegral_le_of_lintegral_enorm_pow_le {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace E] {μ : Measure E}
    {f : E → F} {s : Set E} {k : ℕ} (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ k) s μ)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∫⁻ x in s, ‖f x‖ₑ ^ k ∂μ ≤ ENNReal.ofReal B) :
    ∫ x in s, ‖f x‖ ^ k ∂μ ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ← lintegral_enorm_pow_eq_ofReal_integral hf_int]; exact hle

private lemma integral_norm_sq_le_of_lintegral {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {f : E → F}
    (hf : Continuous f) (hcs : HasCompactSupport f) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal B) : ∫ x, ‖f x‖ ^ 2 ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB]
  refine (le_of_eq ?_).trans hle
  rw [← setLIntegral_univ, lintegral_enorm_pow_eq_ofReal_integral
    (integrable_norm_pow_of_hasCompactSupport hf hcs two_ne_zero).integrableOn,
    Measure.restrict_univ]

private lemma norm_fderiv_norm_le_one {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖) w‖ ≤ 1 := by
  have hsq : 0 < ‖w‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hw)
  have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖)
      ((1 / (2 * √(‖w‖ ^ 2))) • (2 : ℕ) • innerSL ℝ w) w :=
    ((hasDerivAt_sqrt hsq.ne').comp_hasFDerivAt w
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (sqrt_sq (norm_nonneg u)).symm)
  rw [hd.fderiv, ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, innerSL_apply_norm, sqrt_sq (norm_nonneg w), one_div,
    abs_of_nonneg (by positivity), Nat.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [show (2 * ‖w‖)⁻¹ * (2 * ‖w‖) = 1 by field_simp [hwpos.ne']]

private lemma norm_fderiv_prod_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℝ × ℝ → F} {p : ℝ × ℝ} (hV : DifferentiableAt ℝ V p) :
    ‖fderiv ℝ V p‖ ≤
      ‖deriv (fun r ↦ V (r, p.2)) p.1‖ + ‖deriv (fun t ↦ V (p.1, t)) p.2‖ := by
  have h1 : HasDerivAt (fun r ↦ V (r, p.2)) (fderiv ℝ V p (1, 0)) p.1 :=
    hV.hasFDerivAt.comp_hasDerivAt p.1 (by simpa [add_zero] using
      ((hasDerivAt_id p.1).smul_const ((1 : ℝ), (0 : ℝ))).add_const (0, p.2))
  have h2 : HasDerivAt (fun t ↦ V (p.1, t)) (fderiv ℝ V p (0, 1)) p.2 :=
    hV.hasFDerivAt.comp_hasDerivAt p.2 (by simpa [zero_add] using
      ((hasDerivAt_id p.2).smul_const ((0 : ℝ), (1 : ℝ))).add_const (p.1, 0))
  rw [h1.deriv, h2.deriv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have heq : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [heq, map_add, map_smul, map_smul]
  have h1n : |h.1| ≤ ‖h‖ := (Real.norm_eq_abs h.1).symm.trans_le (norm_fst_le h)
  have h2n : |h.2| ≤ ‖h‖ := (Real.norm_eq_abs h.2).symm.trans_le (norm_snd_le h)
  calc ‖h.1 • fderiv ℝ V p (1, 0) + h.2 • fderiv ℝ V p (0, 1)‖
    _ ≤ |h.1| * ‖fderiv ℝ V p (1, 0)‖ + |h.2| * ‖fderiv ℝ V p (0, 1)‖ := by
        refine (norm_add_le _ _).trans_eq ?_; simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖h‖ * ‖fderiv ℝ V p (1, 0)‖ + ‖h‖ * ‖fderiv ℝ V p (0, 1)‖ := by gcongr
    _ = (‖fderiv ℝ V p (1, 0)‖ + ‖fderiv ℝ V p (0, 1)‖) * ‖h‖ := by ring

private lemma lintegral_polar_twoPi_le (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-2 * π) (2 * π),
        ENNReal.ofReal p.1 * g (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]) ≤
      2 * ∫⁻ w : EuclideanSpace ℝ (Fin 2), g w := by
  have hm_fun : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * g (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2])) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul (hg.comp
      (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst.mul (continuous_cos.comp continuous_snd);
          exact continuous_fst.mul (continuous_sin.comp continuous_snd)])).measurable))
  have hprod : ∀ s : Set ℝ,
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ s, ENNReal.ofReal p.1 * g (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]) =
        ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ξ in s,
          ENNReal.ofReal ρ * g (toLp 2 ![ρ * cos ξ, ρ * sin ξ]) := fun s ↦ by
    rw [Measure.volume_eq_prod, setLIntegral_prod _
      (by rw [← Measure.volume_eq_prod]; exact hm_fun.aemeasurable.restrict)]
  rw [hprod, lintegral_euclideanTwo_polar, hprod]
  have hinner : ∀ ρ : ℝ,
      ∫⁻ ξ in Ioo (-2 * π) (2 * π), ENNReal.ofReal ρ * g (toLp 2 ![ρ * cos ξ, ρ * sin ξ]) ≤
        2 * ∫⁻ ξ in Ioo (-π) π, ENNReal.ofReal ρ * g (toLp 2 ![ρ * cos ξ, ρ * sin ξ]) := fun ρ ↦ by
    let F : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ρ * g (toLp 2 ![ρ * cos ξ, ρ * sin ξ])
    have hper : Function.Periodic F (2 * π) :=
      fun ξ ↦ by simp only [F, cos_add_two_pi, sin_add_two_pi]
    have hsub : Ioo (-2 * π) (2 * π) ⊆ Ioc (-2 * π) (-2 * π + 2 * π) ∪ Ioc (0 : ℝ) (0 + 2 * π) :=
      fun ξ hξ ↦ by
        rcases le_or_gt ξ 0 with hle | hlt
        · exact Or.inl ⟨hξ.1, by linarith⟩
        · exact Or.inr ⟨hlt, by linarith [hξ.2]⟩
    have hIoo : ∫⁻ ξ in Ioo (-π) π, F ξ = ∫⁻ ξ in Ioc (-π) (-π + 2 * π), F ξ := by
      rw [show (-π + 2 * π : ℝ) = π by ring, restrict_Ioo_eq_restrict_Ioc]
    calc ∫⁻ ξ in Ioo (-2 * π) (2 * π), F ξ
      _ ≤ ∫⁻ ξ in Ioc (-2 * π) (-2 * π + 2 * π) ∪ Ioc (0 : ℝ) (0 + 2 * π), F ξ :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ ξ, ((Ioc (-2 * π) (-2 * π + 2 * π)).indicator F ξ +
            (Ioc (0 : ℝ) (0 + 2 * π)).indicator F ξ) := by
          rw [← lintegral_indicator (measurableSet_Ioc.union measurableSet_Ioc)]
          refine lintegral_mono fun ξ ↦ ?_; simp only [indicator, mem_union]
          split_ifs <;> first | exact le_self_add | exact le_add_self | tauto
      _ = (∫⁻ ξ in Ioc (-2 * π) (-2 * π + 2 * π), F ξ) + ∫⁻ ξ in Ioc (0 : ℝ) (0 + 2 * π), F ξ := by
          rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc) _,
            lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc]
      _ = 2 * ∫⁻ ξ in Ioo (-π) π, F ξ := by
          rw [periodic_setLIntegral_Ioc_eq' hper (-2 * π) (-π),
            periodic_setLIntegral_Ioc_eq' hper 0 (-π), ← hIoo, two_mul]
  refine (setLIntegral_mono' measurableSet_Ioi fun ρ _ ↦ hinner ρ).trans_eq ?_
  rw [lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]

private lemma exists_annular_cutoff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcut₁ : ∀ (x₀ : ℝ) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball x₀ R ∧ ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c₁ / (R - r) ^ k)
    (hcut₂ : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball x₀ R ∧ ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c₂ / (R - r) ^ k)
    {R : ℝ} (hRnn : 0 ≤ R) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 ψ ∧ (∀ w, ψ w ∈ Icc (0 : ℝ) 1) ∧
      (∀ w, |‖w‖ - R| ≤ 1 → ψ w = 1) ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ {w | |‖w‖ - R| < 3 / 2} ∧ ∀ w, ‖fderiv ℝ ψ w‖ ≤ max (2 * c₂) (4 * c₁) := by
  let M₁ : ℝ := max (2 * c₂) (4 * c₁)
  have hM₁ : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  by_cases hRsmall : R ≤ 5 / 4
  · obtain ⟨ψ, hψ_cd, hψ_01, hψ_eq, hψ_cs, hψ_ts, hψ_d⟩ :=
      hcut₂ 0 (r := R + 1) (R := R + 3 / 2) (by linarith) (by linarith)
    refine ⟨ψ, hψ_cd.of_le (mod_cast le_top), hψ_01, fun w hw ↦ hψ_eq ?_, hψ_cs, fun w hw ↦ ?_,
      fun w ↦ ?_⟩
    · simp only [mem_closedBall, dist_zero_right]; linarith [(abs_le.mp hw).2]
    · have hb := hψ_ts hw; simp only [mem_ball, dist_zero_right] at hb
      change |‖w‖ - R| < 3 / 2; refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [norm_nonneg w]
    · have hd1 := hψ_d 1 le_rfl w
      rw [norm_iteratedFDeriv_one, show R + 3 / 2 - (R + 1) = (1 / 2 : ℝ) by ring, pow_one] at hd1
      exact hd1.trans (le_trans (by linarith) (le_max_left _ _))
  · push Not at hRsmall
    obtain ⟨η, hη_cd, hη_01, hη_eq, hη_cs, hη_ts, hη_d⟩ :=
      hcut₁ R (r := 1) (R := 5 / 4) (by norm_num) (by norm_num)
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ η ‖w‖
    have hψ_zero_ball : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (R - 5 / 4), ψ w = 0 :=
      fun w hw ↦ by
        rw [mem_ball, dist_zero_right] at hw
        dsimp [ψ]; refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hb := hη_ts hmem; rw [mem_ball, Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_iff_contDiffAt]; intro w
      by_cases hw : w = 0
      · subst hw; exact contDiffAt_const.congr_of_eventuallyEq
          ((isOpen_ball.eventually_mem (mem_ball_self (by linarith))).mono fun u hu ↦
            hψ_zero_ball u hu)
      · exact (hη_cd.of_le (mod_cast le_top)).contDiffAt.comp w (contDiffAt_norm ℝ hw)
    have hψ_cs : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 5 / 4)) fun w hw ↦ ?_
      rw [mem_support] at hw; by_contra hnot; rw [mem_closedBall, dist_zero_right, not_le] at hnot
      apply hw; dsimp [ψ]; refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hb := hη_ts hmem; rw [mem_ball, Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
    have hψ_supp : support ψ ⊆ {w | |‖w‖ - R| ≤ 5 / 4} := fun w hw ↦ by
      rw [mem_support] at hw; by_contra hnot; apply hw; dsimp [ψ]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
      have hb := hη_ts hmem; rw [mem_ball, Real.dist_eq] at hb; exact hb.le
    have hψ_ts : tsupport ψ ⊆ {w | |‖w‖ - R| < 3 / 2} :=
      (closure_minimal hψ_supp (isClosed_le ((continuous_norm.sub continuous_const).abs)
        continuous_const)).trans fun w hw ↦ by
          change |‖w‖ - R| ≤ 5 / 4 at hw; change |‖w‖ - R| < 3 / 2; linarith
    refine ⟨ψ, hψ_cd, fun w ↦ hη_01 _, fun w hw ↦ hη_eq hw, hψ_cs, hψ_ts, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · subst hw
      have hev : ψ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] 0 :=
        (isOpen_ball.eventually_mem (mem_ball_self (by linarith))).mono fun u hu ↦ hψ_zero_ball u hu
      rw [hev.fderiv_eq]
      change ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0‖ ≤ M₁
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).fderiv, norm_zero]
      exact hM₁.le
    · have hfd : fderiv ℝ ψ w = (fderiv ℝ η ‖w‖).comp (fderiv ℝ norm w) :=
        ((hη_cd.differentiable (by simp) ‖w‖).hasFDerivAt.comp w
          ((contDiffAt_norm (n := 1) ℝ hw).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [hfd]
      have hd1 := hη_d 1 le_rfl ‖w‖
      rw [norm_iteratedFDeriv_one, show (5 / 4 : ℝ) - 1 = 1 / 4 by ring, pow_one] at hd1
      calc ‖(fderiv ℝ η ‖w‖).comp (fderiv ℝ norm w)‖
        _ ≤ ‖fderiv ℝ η ‖w‖‖ * ‖fderiv ℝ norm w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (c₁ / (1 / 4)) * 1 :=
            mul_le_mul hd1 (norm_fderiv_norm_le_one hw) (norm_nonneg _) (by positivity)
        _ = 4 * c₁ := by ring
        _ ≤ M₁ := le_max_right _ _

private lemma helical_l4_cylinder_small {σ : ℝ} (hσ : |σ| = 1)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcut₁ : ∀ (x₀ : ℝ) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball x₀ R ∧ ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c₁ / (R - r) ^ k)
    (hcut₂ : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball x₀ R ∧ ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c₂ / (R - r) ^ k)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiff ℝ 1 u) (hu_hel : IsHelicalVector σ u)
    (x : EuclideanSpace ℝ (Fin 3)) (hR : ‖projXY x‖ ≤ 4) :
    ∫ y in slabCylinder x 1, ‖u y‖ ^ 4 ≤
      38400 * π * ((lintegralPowLePowLIntegralFDerivConst
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 : ℝ) + 1) *
        max ((max (2 * c₂) (4 * c₁)) ^ 2) 1 *
        ((∫ y in slabCylinder x 2, ‖u y‖ ^ 2) *
          (∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2) +
         (∫ y in slabCylinder x 2, ‖u y‖ ^ 2) ^ 2) := by
  let G₂ : ℝ :=
    (lintegralPowLePowLIntegralFDerivConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 : ℝ)
  have hG₂ : 0 ≤ G₂ := NNReal.coe_nonneg _
  let M₁ : ℝ := max (2 * c₂) (4 * c₁)
  let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦ u (lift23 w 0)
  have hu₀_cd : ContDiff ℝ 1 u₀ := hu_cd.comp lift23_zero_contDiff
  have hu_cont : Continuous u := hu_cd.continuous
  have hdu_cont : Continuous (fderiv ℝ u) := hu_cd.continuous_fderiv one_ne_zero
  have hI₂_int : IntegrableOn (fun y ↦ ‖u y‖ ^ 2) (slabCylinder x 2) :=
    integrableOn_slabCylinder (hu_cont.norm.pow 2) x 2
  have hJ₂_int : IntegrableOn (fun y ↦ ‖fderiv ℝ u y‖ ^ 2) (slabCylinder x 2) :=
    integrableOn_slabCylinder (hdu_cont.norm.pow 2) x 2
  set I₂ : ℝ := ∫ y in slabCylinder x 2, ‖u y‖ ^ 2
  set J₂ : ℝ := ∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  have hJ₂_nn : 0 ≤ J₂ :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  obtain ⟨ψ, hψ_cd, hψ_01, hψ_eq, hψ_cs, hψ_ts, hψ_d⟩ :=
    exists_annular_cutoff hc₁ hc₂ hcut₁ hcut₂ (norm_nonneg (projXY x))
  let v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦ ψ w • u₀ w
  have hv₂_cd : ContDiff ℝ 1 v₂ := hψ_cd.smul hu₀_cd
  have hv₂_cs : HasCompactSupport v₂ := hψ_cs.smul_right
  have hLad := integral_norm_pow_four_le_four_mul_gns_mul
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (by simp) hv₂_cd hv₂_cs
  have hL4 : ∫ y in slabCylinder x 1, ‖u y‖ ^ 4 ≤ (12 * π) * ∫ w, ‖v₂ w‖ ^ 4 := by
    refine setIntegral_le_of_lintegral_enorm_pow_le
      (integrableOn_slabCylinder (hu_cont.norm.pow 4) x 1) (by positivity) ?_
    have hlhs_eq : ∫⁻ y in slabCylinder x 1, ‖u y‖ₑ ^ 4 ≤
        ∫⁻ y in slabCylinder x 1, ‖v₂ (rot2 (-σ * y 2) (projXY y))‖ₑ ^ 4 := by
      refine setLIntegral_mono' (measurableSet_slabCylinder x 1) fun y hy ↦ ?_
      have habs : |‖rot2 (-σ * y 2) (projXY y)‖ - ‖projXY x‖| ≤ 1 := by
        rw [(rot2 (-σ * y 2)).norm_map]
        have hlt : ‖projXY y - projXY x‖ < 1 := by
          rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_projXY_sub_sq]
          simpa using hy.1
        exact (abs_norm_sub_norm_le _ _).trans hlt.le
      rw [← ofReal_norm, ← ofReal_norm, norm_eq_slice_rot2 hu_hel y]
      dsimp [v₂]; rw [hψ_eq _ habs, one_smul]
    refine hlhs_eq.trans ?_
    have hg4 : Measurable (fun w ↦ ‖v₂ w‖ₑ ^ 4) := hv₂_cd.continuous.eNorm.measurable.pow_const 4
    change ∫⁻ y in slabCylinder x 1, (fun w ↦ ‖v₂ w‖ₑ ^ 4) (rot2 (-σ * y 2) (projXY y)) ≤ _
    rw [lintegral_slabCylinder_comp_rot2 σ x zero_lt_one hg4]
    have hsw : ∀ w, ‖v₂ w‖ₑ ^ 4 * sliceWeight σ x 1 w ≤ ENNReal.ofReal (12 * π) * ‖v₂ w‖ₑ ^ 4 :=
      fun w ↦ by
        rw [mul_comm]; gcongr
        exact (sliceWeight_le_of_one hσ x w).trans (ENNReal.ofReal_le_ofReal
          (div_le_self (by positivity) (by linarith [norm_nonneg (projXY x)])))
    refine (lintegral_mono hsw).trans_eq ?_
    have hv₂_int4 :=
      integrable_norm_pow_of_hasCompactSupport hv₂_cd.continuous hv₂_cs (k := 4) (by norm_num)
    rw [lintegral_const_mul _ hg4, ← setLIntegral_univ,
      lintegral_enorm_pow_eq_ofReal_integral hv₂_int4.integrableOn,
      ← ENNReal.ofReal_mul (by positivity), Measure.restrict_univ]
  have hweight : ∀ w ∈ tsupport ψ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal 20 * sliceWeight σ x 2 w :=
    fun w hw ↦ by
      have h20 : (1 / 20 : ℝ) ≤ (1 / 4) / (1 + ‖projXY x‖) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hmul := mul_le_mul_right ((ENNReal.ofReal_le_ofReal h20).trans
        (le_sliceWeight_two hσ x (hψ_ts hw))) (ENNReal.ofReal 20)
      rwa [← ENNReal.ofReal_mul (by norm_num), show (20 : ℝ) * (1 / 20) = 1 by norm_num,
        ENNReal.ofReal_one] at hmul
  have hL2 : ∫ w, ‖v₂ w‖ ^ 2 ≤ 20 * I₂ := by
    refine integral_norm_sq_le_of_lintegral hv₂_cd.continuous hv₂_cs (by positivity) ?_
    have hpt : ∀ w, ‖v₂ w‖ₑ ^ 2 ≤ ENNReal.ofReal 20 * (‖u₀ w‖ₑ ^ 2 * sliceWeight σ x 2 w) :=
      fun w ↦ by
        by_cases hw : w ∈ tsupport ψ
        · have hnorm : ‖v₂ w‖ₑ ^ 2 ≤ ‖u₀ w‖ₑ ^ 2 := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
              ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h01 := hψ_01 w
            dsimp [v₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h01.1, mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h01.1 h01.2)
          calc ‖v₂ w‖ₑ ^ 2 ≤ 1 * ‖u₀ w‖ₑ ^ 2 := by rwa [one_mul]
            _ ≤ (ENNReal.ofReal 20 * sliceWeight σ x 2 w) * ‖u₀ w‖ₑ ^ 2 := by
                gcongr; exact hweight w hw
            _ = ENNReal.ofReal 20 * (‖u₀ w‖ₑ ^ 2 * sliceWeight σ x 2 w) := by ring
        · simp [v₂, image_eq_zero_of_notMem_tsupport hw]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' (ENNReal.ofReal 20) _ ENNReal.ofReal_ne_top,
      ← lintegral_slabCylinder_comp_rot2 σ x two_pos
        (hu₀_cd.continuous.eNorm.measurable.pow_const 2)]
    have heq_u : ∫⁻ y in slabCylinder x 2, ‖u₀ (rot2 (-σ * y 2) (projXY y))‖ₑ ^ 2 =
        ∫⁻ y in slabCylinder x 2, ‖u y‖ₑ ^ 2 :=
      setLIntegral_congr_fun (measurableSet_slabCylinder x 2) fun y _ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_eq_slice_rot2 hu_hel y]
    rw [heq_u, lintegral_enorm_pow_eq_ofReal_integral hI₂_int, ← ENNReal.ofReal_mul (by norm_num)]
  have hH1 : ∫ w, ‖fderiv ℝ v₂ w‖ ^ 2 ≤ 40 * M₁ ^ 2 * I₂ + 40 * J₂ := by
    refine integral_norm_sq_le_of_lintegral (hv₂_cd.continuous_fderiv one_ne_zero)
      (hv₂_cs.fderiv (𝕜 := ℝ)) (by positivity) ?_
    let gH : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (2 * M₁ ^ 2) * ‖u₀ w‖ₑ ^ 2 + ENNReal.ofReal 2 * ‖fderiv ℝ u₀ w‖ₑ ^ 2
    have hgH_meas : Measurable gH :=
      ((hu₀_cd.continuous.eNorm.measurable.pow_const 2).const_mul _).add
        (((hu₀_cd.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const 2).const_mul _)
    have hpt : ∀ w, ‖fderiv ℝ v₂ w‖ₑ ^ 2 ≤ ENNReal.ofReal 20 * (gH w * sliceWeight σ x 2 w) :=
      fun w ↦ by
        by_cases hw : w ∈ tsupport ψ
        · have hfd : fderiv ℝ v₂ w = ψ w • fderiv ℝ u₀ w + (fderiv ℝ ψ w).smulRight (u₀ w) :=
            ((hψ_cd.differentiable one_ne_zero w).hasFDerivAt.smul
              (hu₀_cd.differentiable one_ne_zero w).hasFDerivAt).fderiv
          have hnorm_le : ‖fderiv ℝ v₂ w‖ ^ 2 ≤
              2 * M₁ ^ 2 * ‖u₀ w‖ ^ 2 + 2 * ‖fderiv ℝ u₀ w‖ ^ 2 := by
            have h1 : ‖fderiv ℝ v₂ w‖ ≤ M₁ * ‖u₀ w‖ + ‖fderiv ℝ u₀ w‖ := by
              rw [hfd]
              calc ‖ψ w • fderiv ℝ u₀ w + (fderiv ℝ ψ w).smulRight (u₀ w)‖
                _ ≤ |ψ w| * ‖fderiv ℝ u₀ w‖ + ‖fderiv ℝ ψ w‖ * ‖u₀ w‖ := by
                    refine (norm_add_le _ _).trans_eq ?_
                    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
                _ ≤ 1 * ‖fderiv ℝ u₀ w‖ + M₁ * ‖u₀ w‖ := by
                    have h01 := hψ_01 w
                    gcongr; exacts [abs_le.mpr ⟨by linarith [h01.1], h01.2⟩, hψ_d w]
                _ = M₁ * ‖u₀ w‖ + ‖fderiv ℝ u₀ w‖ := by ring
            nlinarith [sq_nonneg (M₁ * ‖u₀ w‖ - ‖fderiv ℝ u₀ w‖),
              pow_le_pow_left₀ (norm_nonneg _) h1 2]
          have hen : ‖fderiv ℝ v₂ w‖ₑ ^ 2 ≤ gH w := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ?_; dsimp only [gH]
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := 2 * M₁ ^ 2) (by positivity),
              ENNReal.ofReal_mul (p := 2) (q := ‖fderiv ℝ u₀ w‖ ^ 2) (by norm_num),
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm]
          calc ‖fderiv ℝ v₂ w‖ₑ ^ 2 ≤ 1 * gH w := by rwa [one_mul]
            _ ≤ (ENNReal.ofReal 20 * sliceWeight σ x 2 w) * gH w := by gcongr; exact hweight w hw
            _ = ENNReal.ofReal 20 * (gH w * sliceWeight σ x 2 w) := by ring
        · have hev : v₂ =ᶠ[𝓝 w] 0 :=
            ((isClosed_tsupport ψ).isOpen_compl.eventually_mem hw).mono fun u hu ↦ by
              simp [v₂, image_eq_zero_of_notMem_tsupport hu]
          rw [hev.fderiv_eq]; simp
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' (ENNReal.ofReal 20) _ ENNReal.ofReal_ne_top,
      ← lintegral_slabCylinder_comp_rot2 σ x two_pos hgH_meas]
    have hcy : ∫⁻ y in slabCylinder x 2, gH (rot2 (-σ * y 2) (projXY y)) ≤
        ENNReal.ofReal (2 * M₁ ^ 2 * I₂ + 2 * J₂) := by
      have hmono : ∫⁻ y in slabCylinder x 2, gH (rot2 (-σ * y 2) (projXY y)) ≤
          ∫⁻ y in slabCylinder x 2,
            (ENNReal.ofReal (2 * M₁ ^ 2) * ‖u y‖ₑ ^ 2 +
              ENNReal.ofReal 2 * ‖fderiv ℝ u y‖ₑ ^ 2) := by
        refine setLIntegral_mono' (measurableSet_slabCylinder x 2) fun y _ ↦ ?_
        dsimp [gH]
        have h1 : ‖u₀ (rot2 (-σ * y 2) (projXY y))‖ₑ ^ 2 = ‖u y‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm, norm_eq_slice_rot2 hu_hel y]
        have h2 : ‖fderiv ℝ u₀ (rot2 (-σ * y 2) (projXY y))‖ₑ ^ 2 ≤ ‖fderiv ℝ u y‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (norm_fderiv_slice_le (hu_cd.differentiable one_ne_zero) hu_hel y) 2)
        rw [h1]; gcongr
      refine hmono.trans_eq ?_
      rw [lintegral_add_left ((hu_cont.eNorm.measurable.pow_const 2).const_mul _) _,
        lintegral_const_mul _ (hu_cont.eNorm.measurable.pow_const 2),
        lintegral_const_mul _ (hdu_cont.eNorm.measurable.pow_const 2),
        lintegral_enorm_pow_eq_ofReal_integral hI₂_int,
        lintegral_enorm_pow_eq_ofReal_integral hJ₂_int,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (mul_le_mul_right hcy _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hbound : 38400 * π * (G₂ + 1) * (I₂ * J₂ + M₁ ^ 2 * I₂ ^ 2) ≤
      38400 * π * (G₂ + 1) * max (M₁ ^ 2) 1 * (I₂ * J₂ + I₂ ^ 2) := by
    have h1 : I₂ * J₂ + M₁ ^ 2 * I₂ ^ 2 ≤ max (M₁ ^ 2) 1 * (I₂ * J₂ + I₂ ^ 2) := by
      nlinarith [le_max_left (M₁ ^ 2) 1, le_max_right (M₁ ^ 2) 1, mul_nonneg hI₂_nn hJ₂_nn,
        sq_nonneg I₂]
    calc 38400 * π * (G₂ + 1) * (I₂ * J₂ + M₁ ^ 2 * I₂ ^ 2)
      _ ≤ 38400 * π * (G₂ + 1) * (max (M₁ ^ 2) 1 * (I₂ * J₂ + I₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  calc ∫ y in slabCylinder x 1, ‖u y‖ ^ 4
    _ ≤ (12 * π) * ∫ w, ‖v₂ w‖ ^ 4 := hL4
    _ ≤ (12 * π) * (4 * G₂ * (∫ w, ‖v₂ w‖ ^ 2) * ∫ w, ‖fderiv ℝ v₂ w‖ ^ 2) := by gcongr
    _ ≤ (12 * π) * (4 * (G₂ + 1) * (20 * I₂) * (40 * M₁ ^ 2 * I₂ + 40 * J₂)) := by gcongr; linarith
    _ = 38400 * π * (G₂ + 1) * (I₂ * J₂ + M₁ ^ 2 * I₂ ^ 2) := by ring
    _ ≤ 38400 * π * (G₂ + 1) * max (M₁ ^ 2) 1 * (I₂ * J₂ + I₂ ^ 2) := hbound

private lemma lintegral_polar_slabCylinder_le {σ : ℝ} (hσ : |σ| = 1)
    (x : EuclideanSpace ℝ (Fin 3)) (hR : 4 < ‖projXY x‖)
    {η χ : ℝ → ℝ} (hη_ts : tsupport η ⊆ ball ‖projXY x‖ (3 / 2))
    (hχ_ts : tsupport χ ⊆ ball 0 (2 * π))
    {F : ℝ × ℝ → ℝ≥0∞} {H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hH : Measurable H)
    {C : ℝ} (hC : 0 ≤ C)
    (hF_supp : ∀ p ∉ tsupport η ×ˢ tsupport χ, F p = 0)
    (hF_pt : ∀ p ∈ tsupport η ×ˢ tsupport χ,
      ∀ z ∈ {z ∈ Ico (-π) π |
        ‖rot2 (σ * z) (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]) - projXY x‖ < 2},
        F p ≤ ENNReal.ofReal C *
          H (lift23 (rot2 (σ * z) (toLp 2 ![p.1 * cos p.2, p.1 * sin p.2])) z)) :
    ∫⁻ p : ℝ × ℝ, F p ≤ ENNReal.ofReal (16 * C) * ∫⁻ y in slabCylinder x 2, H y := by
  let polarMap : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]
  let S_z : EuclideanSpace ℝ (Fin 2) → Set ℝ :=
    fun w ↦ {z ∈ Ico (-π) π | ‖rot2 (σ * z) w - projXY x‖ < 2}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun w ↦ ∫⁻ z in S_z w, H (lift23 (rot2 (σ * z) w) z)
  have hg_meas : Measurable g := by
    let Gf : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun p ↦
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖rot2 (σ * p.2) p.1 - projXY x‖ < 2}.indicator
        (fun p ↦ H (lift23 (rot2 (σ * p.2) p.1) p.2)) p
    have hGf : Measurable Gf := (hH.comp (vec3EquivProd.symm.measurable.comp
      ((continuous_rot2_apply.comp ((continuous_const.mul continuous_snd).prodMk
        continuous_fst)).measurable.prodMk measurable_snd))).indicator
      (((continuous_rot2_apply.comp ((continuous_const.mul continuous_snd).prodMk
        continuous_fst)).sub continuous_const).norm.measurable measurableSet_Iio)
    have heq : g = fun w ↦ ∫⁻ z in Ico (-π) π, Gf (w, z) := funext fun w ↦ by
      have hset : MeasurableSet {z : ℝ | ‖rot2 (σ * z) w - projXY x‖ < 2} :=
        ((continuous_rot2_apply.comp ((continuous_const.mul continuous_id).prodMk
          continuous_const)).sub continuous_const).norm.measurable measurableSet_Iio
      have hind : (fun z : ℝ ↦ Gf (w, z)) = {z : ℝ | ‖rot2 (σ * z) w - projXY x‖ < 2}.indicator
          (fun z ↦ H (lift23 (rot2 (σ * z) w) z)) := by ext z; simp [Gf, indicator]
      dsimp only [g, S_z]; rw [hind, setLIntegral_indicator hset, inter_comm]; rfl
    rw [heq]; exact hGf.lintegral_prod_right'
  let S_prod : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-2 * π) (2 * π)
  have hpt : ∀ p : ℝ × ℝ, F p ≤
      S_prod.indicator (fun q ↦ ENNReal.ofReal (8 * C) * (ENNReal.ofReal q.1 * g (polarMap q))) p :=
    fun p ↦ by
      by_cases hp : p ∈ tsupport η ×ˢ tsupport χ
      · have hρb := hη_ts hp.1; rw [mem_ball, Real.dist_eq] at hρb
        have hξb := hχ_ts hp.2; rw [mem_ball, Real.dist_eq, sub_zero] at hξb
        have hρ_lo : (5 / 8) * ‖projXY x‖ < p.1 := by linarith [(abs_lt.mp hρb).1]
        have hρ_pos : 0 < p.1 := by linarith
        have hpol_norm : ‖polarMap p‖ = p.1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hρ_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [polarMap, Real.norm_eq_abs, sq_abs]
          change (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2
          linear_combination p.1 ^ 2 * cos_sq_add_sin_sq p.2
        have hsw := le_sliceWeight_two hσ x (by rwa [hpol_norm])
        have hprod_le : (1 : ℝ) ≤ 8 * p.1 * ((1 / 4) / (1 + ‖projXY x‖)) := by
          have hpos : 0 < 1 + ‖projXY x‖ := by linarith
          rw [mul_div_assoc', one_le_div hpos]; nlinarith
        have hw_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (8 * p.1) * sliceWeight σ x 2 (polarMap p) := by
          have hmul := mul_le_mul_right hsw (ENNReal.ofReal (8 * p.1))
          rw [← ENNReal.ofReal_mul (by positivity)] at hmul
          exact (ENNReal.ofReal_one.symm ▸ ENNReal.ofReal_le_ofReal hprod_le).trans hmul
        have hS_meas_z : MeasurableSet (S_z (polarMap p)) :=
          measurableSet_Ico.inter (((continuous_rot2_apply.comp
            ((continuous_const.mul continuous_id).prodMk continuous_const)).sub
            continuous_const).norm.measurable measurableSet_Iio)
        have hsw_le : F p * sliceWeight σ x 2 (polarMap p) ≤ ENNReal.ofReal C * g (polarMap p) := by
          calc F p * sliceWeight σ x 2 (polarMap p)
            _ = ∫⁻ _ in S_z (polarMap p), F p := by rw [setLIntegral_const]; rfl
            _ ≤ ∫⁻ z in S_z (polarMap p),
                  ENNReal.ofReal C * H (lift23 (rot2 (σ * z) (polarMap p)) z) :=
                setLIntegral_mono' hS_meas_z (hF_pt p hp)
            _ = ENNReal.ofReal C * g (polarMap p) :=
                lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top
        rw [Set.indicator_of_mem (show p ∈ S_prod from
          ⟨hρ_pos, by linarith [(abs_lt.mp hξb).1], by linarith [(abs_lt.mp hξb).2]⟩)]
        calc F p = 1 * F p := (one_mul _).symm
          _ ≤ (ENNReal.ofReal (8 * p.1) * sliceWeight σ x 2 (polarMap p)) * F p := by gcongr
          _ = ENNReal.ofReal (8 * p.1) * (F p * sliceWeight σ x 2 (polarMap p)) := by ring
          _ ≤ ENNReal.ofReal (8 * p.1) * (ENNReal.ofReal C * g (polarMap p)) := by gcongr
          _ = ENNReal.ofReal (8 * C) * (ENNReal.ofReal p.1 * g (polarMap p)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]; ring
      · rw [hF_supp p hp]; exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    lintegral_const_mul' (ENNReal.ofReal (8 * C)) _ ENNReal.ofReal_ne_top]
  have h2pi := lintegral_polar_twoPi_le g hg_meas
  rw [lintegral_slabCylinder_eq_lintegral_slice σ x two_pos hH] at h2pi
  calc ENNReal.ofReal (8 * C) * ∫⁻ p in S_prod, ENNReal.ofReal p.1 * g (polarMap p)
    _ ≤ ENNReal.ofReal (8 * C) * (2 * ∫⁻ y in slabCylinder x 2, H y) := by gcongr
    _ = ENNReal.ofReal (16 * C) * ∫⁻ y in slabCylinder x 2, H y := by
        rw [← mul_assoc (ENNReal.ofReal (8 * C))]
        congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma helical_l4_cylinder_large {σ : ℝ} (hσ : |σ| = 1)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcut₁ : ∀ (x₀ : ℝ) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball x₀ R ∧ ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c₁ / (R - r) ^ k)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiff ℝ 1 u) (hu_hel : IsHelicalVector σ u)
    (x : EuclideanSpace ℝ (Fin 3)) (hR : 4 < ‖projXY x‖) :
    ∫ y in slabCylinder x 1, ‖u y‖ ^ 4 ≤
      15 * π * 4 * ((lintegralPowLePowLIntegralFDerivConst (volume : Measure (ℝ × ℝ)) 2 : ℝ) + 1) *
        16 * 16 * max (2 * (2 * c₁ + c₁ / π + 1) ^ 2) 8 *
        ((∫ y in slabCylinder x 2, ‖u y‖ ^ 2) *
          (∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2) +
         (∫ y in slabCylinder x 2, ‖u y‖ ^ 2) ^ 2) := by
  let Gₚ : ℝ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure (ℝ × ℝ)) 2 : ℝ)
  have hGₚ : 0 ≤ Gₚ := NNReal.coe_nonneg _
  let M₂ : ℝ := 2 * c₁ + c₁ / π + 1; let K₂ : ℝ := max (2 * M₂ ^ 2) 8
  set R : ℝ := ‖projXY x‖
  let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦ u (lift23 w 0)
  have hu₀_cd : ContDiff ℝ 1 u₀ := hu_cd.comp lift23_zero_contDiff
  have hu_cont : Continuous u := hu_cd.continuous
  have hdu_cont : Continuous (fderiv ℝ u) := hu_cd.continuous_fderiv one_ne_zero
  have hI₂_int : IntegrableOn (fun y ↦ ‖u y‖ ^ 2) (slabCylinder x 2) :=
    integrableOn_slabCylinder (hu_cont.norm.pow 2) x 2
  have hJ₂_int : IntegrableOn (fun y ↦ ‖fderiv ℝ u y‖ ^ 2) (slabCylinder x 2) :=
    integrableOn_slabCylinder (hdu_cont.norm.pow 2) x 2
  set I₂ : ℝ := ∫ y in slabCylinder x 2, ‖u y‖ ^ 2
  set J₂ : ℝ := ∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  have hJ₂_nn : 0 ≤ J₂ :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  obtain ⟨η, hη_cd, hη_01, hη_eq, hη_cs, hη_ts, hη_d⟩ :=
    hcut₁ R (r := 1) (R := 3 / 2) (by norm_num) (by norm_num)
  obtain ⟨χ, hχ_cd, hχ_01, hχ_eq, hχ_cs, hχ_ts, hχ_d⟩ :=
    hcut₁ 0 (r := π) (R := 2 * π) pi_pos.le (by linarith [pi_pos])
  let polarMap : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ toLp 2 ![p.1 * cos p.2, p.1 * sin p.2]
  have hpolar_cd : ContDiff ℝ 1 polarMap :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.contDiff.of_le (mod_cast le_top)).comp
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact (contDiff_fst.of_le (mod_cast le_top)).mul
            ((contDiff_cos.comp contDiff_snd).of_le (mod_cast le_top))
        · exact (contDiff_fst.of_le (mod_cast le_top)).mul
            ((contDiff_sin.comp contDiff_snd).of_le (mod_cast le_top)))
  have hpolar_norm : ∀ {ρ ξ : ℝ}, 0 ≤ ρ → ‖polarMap (ρ, ξ)‖ = ρ := fun {ρ ξ} hρ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [polarMap, Real.norm_eq_abs, sq_abs]
    change (ρ * cos ξ) ^ 2 + (ρ * sin ξ) ^ 2 = ρ ^ 2
    linear_combination ρ ^ 2 * cos_sq_add_sin_sq ξ
  let V : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ χ p.2 • (η p.1 • u₀ (polarMap p))
  have hV_cd : ContDiff ℝ 1 V := ((hχ_cd.of_le (mod_cast le_top)).comp contDiff_snd).smul
    (((hη_cd.of_le (mod_cast le_top)).comp contDiff_fst).smul (hu₀_cd.comp hpolar_cd))
  have hV_cs : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact (hη_cs.prod hχ_cs) fun p hp ↦ by
      rw [mem_support] at hp; by_contra hnot; rw [mem_prod, not_and_or] at hnot
      apply hp
      rcases hnot with h1 | h2
      · simp [V, image_eq_zero_of_notMem_tsupport h1]
      · simp [V, image_eq_zero_of_notMem_tsupport h2]
  have hLad := integral_norm_pow_four_le_four_mul_gns_mul (volume : Measure (ℝ × ℝ))
    (by simp) hV_cd hV_cs
  have hL4 : ∫ y in slabCylinder x 1, ‖u y‖ ^ 4 ≤ (15 * π) * ∫ p, ‖V p‖ ^ 4 := by
    refine setIntegral_le_of_lintegral_enorm_pow_le
      (integrableOn_slabCylinder (hu_cont.norm.pow 4) x 1) (by positivity) ?_
    let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := {w | |‖w‖ - R| ≤ 1}
    have hm_A1 : Measurable (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) :=
      (hu₀_cd.continuous.eNorm.measurable.pow_const 4).indicator
        (isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const).measurableSet
    have hlhs_eq : ∫⁻ y in slabCylinder x 1, ‖u y‖ₑ ^ 4 ≤
        ∫⁻ y in slabCylinder x 1, (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) (rot2 (-σ * y 2) (projXY y)) :=
      setLIntegral_mono' (measurableSet_slabCylinder x 1) fun y hy ↦ by
        have habs : rot2 (-σ * y 2) (projXY y) ∈ A₁ := by
          change |‖rot2 (-σ * y 2) (projXY y)‖ - R| ≤ 1; rw [(rot2 (-σ * y 2)).norm_map]
          have hlt : ‖projXY y - projXY x‖ < 1 := by
            rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_projXY_sub_sq]
            simpa using hy.1
          exact (abs_norm_sub_norm_le _ _).trans hlt.le
        rw [indicator_of_mem habs, ← ofReal_norm, ← ofReal_norm, norm_eq_slice_rot2 hu_hel y]
    refine hlhs_eq.trans ?_
    rw [lintegral_slabCylinder_comp_rot2 σ x zero_lt_one hm_A1]
    have hsw1 : ∀ w, (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) w * sliceWeight σ x 1 w ≤
        ENNReal.ofReal (12 * π / (1 + R)) * (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) w :=
      fun w ↦ by rw [mul_comm]; gcongr; exact sliceWeight_le_of_one hσ x w
    refine (lintegral_mono hsw1).trans ?_
    rw [lintegral_const_mul _ hm_A1, lintegral_euclideanTwo_polar]
    have hpolar_le : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) (polarMap p) ≤
        ENNReal.ofReal ((5 / 4) * R) * ∫⁻ p : ℝ × ℝ, ‖V p‖ₑ ^ 4 := by
      have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) (polarMap p) ≤
            ENNReal.ofReal ((5 / 4) * R) * ‖V p‖ₑ ^ 4 := fun ⟨ρ, ξ⟩ ⟨hρ, hξ⟩ ↦ by
        by_cases hmem : polarMap (ρ, ξ) ∈ A₁
        · have hρ_abs : |ρ - R| ≤ 1 := by simpa [A₁, hpolar_norm hρ.le] using hmem
          have hVeq : V (ρ, ξ) = u₀ (polarMap (ρ, ξ)) := by
            simp [V, hη_eq (by simpa [mem_closedBall, Real.dist_eq] using hρ_abs),
              hχ_eq (by simpa [mem_closedBall, Real.dist_eq, sub_zero] using
                abs_le.mpr ⟨hξ.1.le, hξ.2.le⟩)]
          rw [indicator_of_mem hmem, ← hVeq]
          have hρ_ub : ρ ≤ (5 / 4) * R := by linarith [(abs_le.mp hρ_abs).2]
          gcongr
        · simp [indicator_of_notMem hmem]
      refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans
        ((setLIntegral_le_lintegral _ _).trans_eq ?_)
      rw [lintegral_const_mul _ (hV_cd.continuous.eNorm.measurable.pow_const 4)]
    have hV_en4 : ∫⁻ p : ℝ × ℝ, ‖V p‖ₑ ^ 4 = ENNReal.ofReal (∫ p, ‖V p‖ ^ 4) := by
      have hV_int4 :=
        integrable_norm_pow_of_hasCompactSupport hV_cd.continuous hV_cs (k := 4) (by norm_num)
      rw [← setLIntegral_univ, lintegral_enorm_pow_eq_ofReal_integral hV_int4.integrableOn,
        Measure.restrict_univ]
    have hc_le : 12 * π / (1 + R) * ((5 / 4) * R) ≤ 15 * π := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    calc ENNReal.ofReal (12 * π / (1 + R)) * ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * (A₁.indicator fun w ↦ ‖u₀ w‖ₑ ^ 4) (polarMap p)
      _ ≤ ENNReal.ofReal (12 * π / (1 + R)) *
            (ENNReal.ofReal ((5 / 4) * R) * ENNReal.ofReal (∫ p, ‖V p‖ ^ 4)) := by
          rw [← hV_en4]; gcongr
      _ = ENNReal.ofReal (12 * π / (1 + R) * ((5 / 4) * R)) * ENNReal.ofReal (∫ p, ‖V p‖ ^ 4) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (15 * π * ∫ p, ‖V p‖ ^ 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
  have hL2 : ∫ p, ‖V p‖ ^ 2 ≤ 16 * I₂ := by
    refine integral_norm_sq_le_of_lintegral hV_cd.continuous hV_cs (by positivity) ?_
    refine (lintegral_polar_slabCylinder_le hσ x hR hη_ts hχ_ts
      (hu_cont.eNorm.measurable.pow_const 2) zero_le_one
      (fun p hp ↦ by
        rw [mem_prod, not_and_or] at hp
        rcases hp with h1 | h2
        · simp [V, image_eq_zero_of_notMem_tsupport h1]
        · simp [V, image_eq_zero_of_notMem_tsupport h2])
      fun p _ z _ ↦ ?_).trans_eq ?_
    · rw [ENNReal.ofReal_one, one_mul, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hη01 := hη_01 p.1; have hχ01 := hχ_01 p.2
      have harg : ‖u (lift23 (rot2 (σ * z) (polarMap p)) z)‖ = ‖u₀ (polarMap p)‖ := by
        rw [norm_eq_slice_rot2 hu_hel, lift23_apply_two, projXY_lift23, ← rot2_add, neg_mul,
          neg_add_cancel, rot2_zero]; rfl
      rw [harg]; dsimp [V]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hχ01.1,
        abs_of_nonneg hη01.1, mul_pow, mul_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hχ01.1 hχ01.2) |>.trans
        (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hη01.1 hη01.2))
    · rw [lintegral_enorm_pow_eq_ofReal_integral hI₂_int, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
  have hH1 : ∫ p, ‖fderiv ℝ V p‖ ^ 2 ≤ 16 * K₂ * (I₂ + J₂) := by
    refine integral_norm_sq_le_of_lintegral (hV_cd.continuous_fderiv one_ne_zero)
      (hV_cs.fderiv (𝕜 := ℝ)) (by positivity) ?_
    let H2 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun y ↦ ‖u y‖ₑ ^ 2 + ‖fderiv ℝ u y‖ₑ ^ 2
    have hH2_meas : Measurable H2 :=
      (hu_cont.eNorm.measurable.pow_const 2).add (hdu_cont.eNorm.measurable.pow_const 2)
    have hK₂_nn : 0 ≤ K₂ := le_trans (by norm_num) (le_max_right _ _)
    refine (lintegral_polar_slabCylinder_le hσ x hR hη_ts hχ_ts hH2_meas (C := K₂) hK₂_nn
      (fun p hp ↦ by
        have hev : V =ᶠ[𝓝 p] 0 :=
          (((isClosed_tsupport η).prod (isClosed_tsupport χ)).isOpen_compl.eventually_mem
            hp).mono fun q hq ↦ by
              rw [mem_compl_iff, mem_prod, not_and_or] at hq
              rcases hq with h1 | h2
              · simp [V, image_eq_zero_of_notMem_tsupport h1]
              · simp [V, image_eq_zero_of_notMem_tsupport h2]
        rw [hev.fderiv_eq]; simp)
      fun p hp z _ ↦ ?_).trans_eq ?_
    · have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
      have hχ_diff : Differentiable ℝ χ := hχ_cd.differentiable (by simp)
      have hu₀_diff : Differentiable ℝ u₀ := hu₀_cd.differentiable one_ne_zero
      have hpol_diff : Differentiable ℝ polarMap := hpolar_cd.differentiable one_ne_zero
      have hc1 : HasDerivAt (fun r : ℝ ↦ (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
        simpa [add_zero] using
          ((hasDerivAt_id p.1).smul_const ((1 : ℝ), (0 : ℝ))).add_const (0, p.2)
      have hc2 : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 := by
        simpa [zero_add] using
          ((hasDerivAt_id p.2).smul_const ((0 : ℝ), (1 : ℝ))).add_const (p.1, 0)
      have hV_rad : deriv (fun r ↦ V (r, p.2)) p.1 = χ p.2 • (deriv η p.1 • u₀ (polarMap p) +
          η p.1 • deriv (fun r ↦ u₀ (polarMap (r, p.2))) p.1) := by
        have hu_r : HasDerivAt (fun r ↦ u₀ (polarMap (r, p.2)))
            (deriv (fun r ↦ u₀ (polarMap (r, p.2))) p.1) p.1 :=
          ((hu₀_diff _).hasFDerivAt.comp p.1
            ((hpol_diff _).hasFDerivAt.comp_hasDerivAt p.1 hc1)).differentiableAt.hasDerivAt
        have hd := (((hη_diff p.1).hasDerivAt.smul hu_r).const_smul (χ p.2)).deriv
        have hfn : (χ p.2 • η • fun r ↦ u₀ (polarMap (r, p.2))) = fun r ↦ V (r, p.2) := rfl
        rw [hfn] at hd
        simpa [add_comm] using hd
      have hV_ang : deriv (fun t ↦ V (p.1, t)) p.2 = η p.1 • (deriv χ p.2 • u₀ (polarMap p) +
          χ p.2 • deriv (fun t ↦ u₀ (polarMap (p.1, t))) p.2) := by
        have hu_t : HasDerivAt (fun t ↦ u₀ (polarMap (p.1, t)))
            (deriv (fun t ↦ u₀ (polarMap (p.1, t))) p.2) p.2 :=
          ((hu₀_diff _).hasFDerivAt.comp p.2
            ((hpol_diff _).hasFDerivAt.comp_hasDerivAt p.2 hc2)).differentiableAt.hasDerivAt
        have hd := (((hχ_diff p.2).hasDerivAt.smul hu_t).const_smul (η p.1)).deriv
        have hfn : (η p.1 • χ • fun t ↦ u₀ (polarMap (p.1, t))) = fun t ↦ V (p.1, t) :=
          funext fun t ↦ smul_comm (η p.1) (χ t) _
        rw [hfn] at hd
        simpa [add_comm] using hd
      have hη_d1 : |deriv η p.1| ≤ 2 * c₁ := by
        have hd := hη_d 1 le_rfl p.1
        rw [norm_iteratedFDeriv_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, pow_one,
          ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at hd; linarith
      have hχ_d1 : |deriv χ p.2| ≤ c₁ / π := by
        have hd := hχ_d 1 le_rfl p.2
        rw [norm_iteratedFDeriv_one, show 2 * π - π = π by ring, pow_one,
          ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at hd; exact hd
      let y := lift23 (rot2 (σ * z) (polarMap p)) z
      have hy : rot2 (-σ * y 2) (projXY y) = toLp 2 ![p.1 * cos p.2, p.1 * sin p.2] := by
        change rot2 (-σ * z) (rot2 (σ * z) (polarMap p)) = polarMap p
        rw [← rot2_add, neg_mul, neg_add_cancel, rot2_zero]; rfl
      have hu_eq : ‖u₀ (polarMap p)‖ = ‖u y‖ := by
        rw [norm_eq_slice_rot2 hu_hel y]; congr 2; exact hy.symm
      have hrad_le :=
        norm_deriv_polar_rad_le (hu_cd.differentiable one_ne_zero) hu_hel y p.1 p.2 hy
      have hang_le :=
        norm_deriv_polar_ang_le hσ (hu_cd.differentiable one_ne_zero) hu_hel y p.1 p.2 hy
      have hη01 := hη_01 p.1; have hχ01 := hχ_01 p.2
      have hV1 : ‖deriv (fun r ↦ V (r, p.2)) p.1‖ ≤ 2 * c₁ * ‖u y‖ + ‖fderiv ℝ u y‖ := by
        rw [hV_rad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ01.1]
        calc χ p.2 * ‖deriv η p.1 • u₀ (polarMap p) +
              η p.1 • deriv (fun r ↦ u₀ (polarMap (r, p.2))) p.1‖
          _ ≤ 1 * (|deriv η p.1| * ‖u₀ (polarMap p)‖ +
                |η p.1| * ‖deriv (fun r ↦ u₀ (polarMap (r, p.2))) p.1‖) := by
              refine mul_le_mul hχ01.2 ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _) zero_le_one
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (2 * c₁) * ‖u y‖ + 1 * ‖fderiv ℝ u y‖ := by
              rw [one_mul, hu_eq, abs_of_nonneg hη01.1]; gcongr; exact hη01.2
          _ = 2 * c₁ * ‖u y‖ + ‖fderiv ℝ u y‖ := by ring
      have hV2 : ‖deriv (fun t ↦ V (p.1, t)) p.2‖ ≤
          (c₁ / π) * ‖u y‖ + (‖fderiv ℝ u y‖ + ‖u y‖) := by
        rw [hV_ang, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη01.1]
        calc η p.1 * ‖deriv χ p.2 • u₀ (polarMap p) +
              χ p.2 • deriv (fun t ↦ u₀ (polarMap (p.1, t))) p.2‖
          _ ≤ 1 * (|deriv χ p.2| * ‖u₀ (polarMap p)‖ +
                |χ p.2| * ‖deriv (fun t ↦ u₀ (polarMap (p.1, t))) p.2‖) := by
              refine mul_le_mul hη01.2 ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _) zero_le_one
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (c₁ / π) * ‖u y‖ + 1 * (‖fderiv ℝ u y‖ + ‖u y‖) := by
              rw [one_mul, hu_eq, abs_of_nonneg hχ01.1]; gcongr; exact hχ01.2
          _ = (c₁ / π) * ‖u y‖ + (‖fderiv ℝ u y‖ + ‖u y‖) := by ring
      have hfd_le : ‖fderiv ℝ V p‖ ≤ M₂ * ‖u y‖ + 2 * ‖fderiv ℝ u y‖ := by
        have hsum :=
          (norm_fderiv_prod_le ((hV_cd.differentiable one_ne_zero) p)).trans (add_le_add hV1 hV2)
        dsimp [M₂]; linarith
      have hfd_sq : ‖fderiv ℝ V p‖ ^ 2 ≤ K₂ * (‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2) := by
        have h3 : ‖fderiv ℝ V p‖ ^ 2 ≤ 2 * M₂ ^ 2 * ‖u y‖ ^ 2 + 8 * ‖fderiv ℝ u y‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hfd_le 2).trans
            (by nlinarith [sq_nonneg (M₂ * ‖u y‖ - 2 * ‖fderiv ℝ u y‖)])
        refine h3.trans ?_
        nlinarith [le_max_left (2 * M₂ ^ 2) 8, le_max_right (2 * M₂ ^ 2) 8,
          sq_nonneg ‖u y‖, sq_nonneg ‖fderiv ℝ u y‖]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal hfd_sq).trans_eq ?_; dsimp only [H2, y]
      rw [ENNReal.ofReal_mul hK₂_nn,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    · dsimp only [H2]
      rw [lintegral_add_left (hu_cont.eNorm.measurable.pow_const 2) _,
        lintegral_enorm_pow_eq_ofReal_integral hI₂_int,
        lintegral_enorm_pow_eq_ofReal_integral hJ₂_int,
        ← ENNReal.ofReal_add hI₂_nn hJ₂_nn, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫ y in slabCylinder x 1, ‖u y‖ ^ 4
    _ ≤ (15 * π) * ∫ p, ‖V p‖ ^ 4 := hL4
    _ ≤ (15 * π) * (4 * Gₚ * (∫ p, ‖V p‖ ^ 2) * ∫ p, ‖fderiv ℝ V p‖ ^ 2) := by gcongr
    _ ≤ (15 * π) * (4 * (Gₚ + 1) * (16 * I₂) * (16 * K₂ * (I₂ + J₂))) := by gcongr; linarith
    _ = 15 * π * 4 * (Gₚ + 1) * 16 * 16 * K₂ * (I₂ * J₂ + I₂ ^ 2) := by ring

/-- **Helical Ladyzhenskaya / Gagliardo–Nirenberg interpolation on non-helical cylinders**: for
`|σ| = 1`, there exists an absolute constant `C > 0` such that for every `C¹` `σ`-helical vector
field `u : ℝ³ → ℝ³` and every center `x : ℝ³`,
`∫_{C(x, 1)} ‖u‖⁴ ≤ C ((∫_{C(x, 2)} ‖u‖²)(∫_{C(x, 2)} ‖Du‖²) + (∫_{C(x, 2)} ‖u‖²)²)`. -/
theorem exists_helical_l4_cylinder_le (σ : ℝ) (hσ : |σ| = 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 1 u → IsHelicalVector σ u →
      ∀ (x : EuclideanSpace ℝ (Fin 3)),
        ∫ y in slabCylinder x 1, ‖u y‖ ^ 4 ≤
          C * ((∫ y in slabCylinder x 2, ‖u y‖ ^ 2) *
                (∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2) +
               (∫ y in slabCylinder x 2, ‖u y‖ ^ 2) ^ 2) := by
  obtain ⟨c₁, hc₁, hcut₁⟩ := exists_contDiff_cutoff_closedBall_higherOrder (E := ℝ) 1
  obtain ⟨c₂, hc₂, hcut₂⟩ :=
    exists_contDiff_cutoff_closedBall_higherOrder (E := EuclideanSpace ℝ (Fin 2)) 1
  let G₂ : ℝ := (lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 : ℝ)
  let Gₚ : ℝ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure (ℝ × ℝ)) 2 : ℝ)
  have hG₂ : 0 ≤ G₂ := NNReal.coe_nonneg _; have hGₚ : 0 ≤ Gₚ := NNReal.coe_nonneg _
  let C₁ : ℝ := 38400 * π * (G₂ + 1) * max ((max (2 * c₂) (4 * c₁)) ^ 2) 1
  let C₂ : ℝ := 15 * π * 4 * (Gₚ + 1) * 16 * 16 * max (2 * (2 * c₁ + c₁ / π + 1) ^ 2) 8
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun u hu_cd hu_hel x ↦ ?_⟩
  have hI₂_nn : 0 ≤ ∫ y in slabCylinder x 2, ‖u y‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  have hJ₂_nn : 0 ≤ ∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_slabCylinder x 2) fun _ _ ↦ by positivity
  have hnn : 0 ≤ (∫ y in slabCylinder x 2, ‖u y‖ ^ 2) *
      (∫ y in slabCylinder x 2, ‖fderiv ℝ u y‖ ^ 2) + (∫ y in slabCylinder x 2, ‖u y‖ ^ 2) ^ 2 :=
    add_nonneg (mul_nonneg hI₂_nn hJ₂_nn) (sq_nonneg _)
  by_cases hR : ‖projXY x‖ ≤ 4
  · exact (helical_l4_cylinder_small hσ hc₁ hc₂ hcut₁ hcut₂ hu_cd hu_hel x hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · exact (helical_l4_cylinder_large hσ hc₁ hcut₁ hu_cd hu_hel x (lt_of_not_ge hR)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

end HelicalInterpolation

end PeriodicCylinder
