/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.SobolevConstant
public import PaperLib.Analysis.SobolevSymmetrization.SplicedBubble

import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Sharp Critical Sobolev Constant and Spliced Talenti Potentials on Balls

Affine ball rescaling of three-piece spliced Talenti bubbles (`PaperLib.splicedRadialW1p0`) and
sharpness of the critical Sobolev constant `q = n p / (n - p)` for `1 < p < n`:

1. **Affine ball rescaling**: translation-dilation pullback between `W^{1,p}_0(B_{R_hat}(0))` and
   `W^{1,p}_0(B_R(x₀))` preserving the critical Sobolev quotient, the `L^{n/p}` potential norm,
   and the weak `p`-Laplace equation `-Δ_p u = V |u|^{p - 2} u`.
2. **Asymptotic sharpness and critical Sobolev constant**:
   `exists_splicedTalenti_ratio_gt`, `esobolevConstant_critical_eq_talentiConstant`,
   `sobolevConstant_critical_eq_talentiConstant`, `exists_splicedTalenti_potential_lt_on_ball`,
   and `exists_splicedTalenti_potential_lt`.

## Main declarations

* `TauCeti.exists_splicedTalenti_ratio_gt`: existence of nontrivial nonnegative
  `u ∈ W^{1,p}_0(B_R(0))` with critical Sobolev quotient exceeding `talentiConstant n p - ε`.
* `TauCeti.esobolevConstant_critical_eq_talentiConstant` and
  `TauCeti.sobolevConstant_critical_eq_talentiConstant`:
  `K_{np/(n-p), p}(Ω) = talentiConstant n p` on every nonempty open `Ω ⊆ ℝⁿ`.
* `TauCeti.exists_splicedTalenti_potential_lt_on_ball` and
  `TauCeti.exists_splicedTalenti_potential_lt`: existence of nontrivial nonnegative
  `u ∈ W^{1,p}_0(B_R(x₀))` and `0 ≤ V ∈ L^{n/p}(B_R(x₀))` solving `-Δ_p u = V |u|^{p-2} u` weakly
  with `(talentiConstant n p) ^ p * ‖V‖_{L^{n/p}(B_R(x₀))} < 1 + ε`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Affine Ball Rescaling of `W^{1,p}_0` Functions and Weak `p`-Laplace Equations -/

section BallRescaling

private abbrev sphereArea (n : ℕ) : ℝ :=
  (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

private lemma nat_pos_of_one_lt_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) : 0 < n := by
  exact_mod_cast (zero_lt_one.trans (hp1.trans hpn))

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance

private lemma sphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < sphereArea n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact mul_pos (Nat.cast_pos.mpr hn)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

private lemma ball_eq_preimage_affine {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R R_hat : ℝ}
    (hR : 0 < R) (hR_hat : 0 < R_hat) :
    ball x₀ R = (fun y : EuclideanSpace ℝ (Fin n) ↦ (R_hat / R) • (y - x₀)) ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin n)) R_hat := by
  have hs : 0 < R_hat / R := div_pos hR_hat hR
  ext y
  rw [mem_preimage, mem_ball_zero_iff, mem_ball, dist_eq_norm, norm_smul,
    Real.norm_of_nonneg hs.le, ← lt_div_iff₀' hs, div_div_cancel₀ hR_hat.ne']

private lemma setIntegral_comp_affine_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R R_hat : ℝ}
    (hR : 0 < R) (hR_hat : 0 < R_hat) (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in ball x₀ R, F ((R_hat / R) • (y - x₀)) =
      (R / R_hat) ^ n * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, F z := by
  set s : ℝ := R_hat / R; have hs : 0 < s := div_pos hR_hat hR
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀) ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin n)) R = ball x₀ R := by ext y; simp [dist_eq_norm]
  have hs_ball : s • ball (0 : EuclideanSpace ℝ (Fin n)) R =
      ball (0 : EuclideanSpace ℝ (Fin n)) R_hat := by
    rw [smul_ball hs.ne', smul_zero, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hR.ne']
  calc ∫ y in ball x₀ R, F (s • (y - x₀))
      = ∫ y in (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀) ⁻¹'
          ball (0 : EuclideanSpace ℝ (Fin n)) R, F (s • (y - x₀)) := by rw [hpre]
    _ = ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) R, F (s • w) :=
        (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
          x₀).setIntegral_preimage_emb (Homeomorph.subRight x₀).measurableEmbedding
          (fun w : EuclideanSpace ℝ (Fin n) ↦ F (s • w)) (ball 0 R)
    _ = (s ^ n)⁻¹ * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, F z := by
        have hsmul := Measure.setIntegral_comp_smul_of_pos
          (volume : Measure (EuclideanSpace ℝ (Fin n))) F (ball (0 : EuclideanSpace ℝ (Fin n)) R) hs
        rw [finrank_euclideanSpace_fin, hs_ball, smul_eq_mul] at hsmul; exact hsmul
    _ = (R / R_hat) ^ n * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, F z := by
        rw [← inv_pow, inv_div]

private lemma eLpNorm_comp_affine_ball {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R R_hat : ℝ} (hR : 0 < R) (hR_hat : 0 < R_hat)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEStronglyMeasurable f (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)))
    (t : ℝ≥0∞) :
    eLpNorm (fun y ↦ f ((R_hat / R) • (y - x₀))) t (volume.restrict (ball x₀ R)) =
      ENNReal.ofReal ((R / R_hat) ^ ((n : ℝ) / t.toReal)) *
        eLpNorm f t (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
  set s : ℝ := R_hat / R; set r : ℝ := R / R_hat
  have hr := div_pos hR hR_hat; have hsr : s = r⁻¹ := (inv_div R R_hat).symm
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ s • (y - x₀)
  have hΦ_pre := ball_eq_preimage_affine x₀ hR hR_hat
  let g : EuclideanSpace ℝ (Fin n) → F := fun z ↦
    (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat).indicator f (z - s • x₀)
  have hind : (ball x₀ R).indicator (fun y ↦ f (Φ y)) = fun y ↦ g (r⁻¹ • y) := by
    ext y; have h1 : r⁻¹ • y - s • x₀ = Φ y := by rw [← hsr, ← smul_sub]
    by_cases hy : Φ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_hat <;>
      simp [g, h1, hy, show y ∈ ball x₀ R ↔ Φ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_hat by
        rw [hΦ_pre]; rfl]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
    hind, Measure.eLpNorm_comp_inv_smul volume g hr.ne' t, abs_of_pos hr,
    finrank_euclideanSpace_fin]
  exact congrArg (_ * ·) <| eLpNorm_comp_measurePreserving
    ((aestronglyMeasurable_indicator_iff measurableSet_ball).2 hf)
    (measurePreserving_sub_right volume (s • x₀))

private lemma quasiMeasurePreserving_affine_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {R R_hat : ℝ} (hR : 0 < R) (hR_hat : 0 < R_hat) :
    QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ (R_hat / R) • (y - x₀))
      (volume.restrict (ball x₀ R))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
  set s : ℝ := R_hat / R; have hs := div_pos hR_hat hR
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ s • (y - x₀)
  have hΦ_pre := ball_eq_preimage_affine x₀ hR hR_hat
  have hemb : MeasurableEmbedding Φ :=
    ((Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero s hs.ne')).measurableEmbedding
  have hmap : Measure.map Φ volume = ENNReal.ofReal |(s ^ n)⁻¹| • volume := by
    change Measure.map ((fun w : EuclideanSpace ℝ (Fin n) ↦ s • w) ∘
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)) volume = _
    rw [← Measure.map_map (measurable_const_smul _) (measurable_sub_const x₀),
      (measurePreserving_sub_right volume x₀).map_eq, Measure.map_addHaar_smul volume hs.ne',
      finrank_euclideanSpace_fin]
  refine ⟨hemb.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS0 ↦ ?_⟩
  have hpreS : Φ ⁻¹' S ∩ ball x₀ R = Φ ⁻¹' (S ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R_hat) := by
    rw [hΦ_pre]; rfl
  rw [Measure.map_apply hemb.measurable hSm, Measure.restrict_apply (hemb.measurable hSm), hpreS,
    ← hemb.map_apply, hmap, smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply hSm] at hS0; simp [hS0]

private lemma mapsTo_translate_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    MapsTo (· + (-x₀)) (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))
      (⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin n))) := fun _ hy ↦ by
  change _ + -x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  simpa [mem_ball_zero_iff, sub_eq_add_neg, dist_eq_norm] using mem_ball.mp hy

private lemma mapsTo_dilate_ball {n : ℕ} {R R_hat : ℝ} (hR : 0 < R) (hR_hat : 0 < R_hat) :
    MapsTo (fun w : EuclideanSpace ℝ (Fin n) ↦ (R_hat / R) • w)
      (⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))
      (⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin n))) := fun _ hw ↦ by
  have hs := div_pos hR_hat hR
  change (R_hat / R) • _ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R_hat
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
  exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hs).trans_eq
    (div_mul_cancel₀ R_hat hR.ne')

private def rescaleBallTestFunction {n : ℕ} {R R_hat : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩, ℝ) :=
  dilateTestFunction (div_pos hR_hat hR).ne' (mapsTo_dilate_ball hR hR_hat)
    (translateTestFunction (mapsTo_translate_ball x₀ R) ψ)

private lemma rescaleBallTestFunction_apply {n : ℕ} {R R_hat : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) (y : EuclideanSpace ℝ (Fin n)) :
    rescaleBallTestFunction x₀ hR hR_hat ψ ((R_hat / R) • (y - x₀)) = ψ y := by
  simp [rescaleBallTestFunction, smul_smul, div_mul_div_cancel₀ hR_hat.ne', div_self hR.ne']

private lemma rescaleBallTestFunction_gradient {n : ℕ} {R R_hat : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y =
      (R_hat / R) • ∇ (rescaleBallTestFunction x₀ hR hR_hat ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        ((R_hat / R) • (y - x₀)) := by
  have hs := div_pos hR_hat hR
  dsimp only [rescaleBallTestFunction]
  rw [gradient_dilateTestFunction hs.ne' (mapsTo_dilate_ball hR hR_hat)]
  have hgrad_tr : ∀ w : EuclideanSpace ℝ (Fin n),
      ∇ (translateTestFunction (mapsTo_translate_ball x₀ R) ψ : EuclideanSpace ℝ (Fin n) → ℝ) w =
        ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (w + x₀) := fun w ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (by simp [toDual_gradient, sub_neg_eq_add])
  rw [hgrad_tr, smul_inv_smul₀ hs.ne', inv_smul_smul₀ hs.ne', sub_add_cancel]

private def rescaleBallW1p0 {n : ℕ} {p R R_hat : ℝ} (hn : 0 < n) [Fact (1 ≤ ENNReal.ofReal p)]
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) :
    W1p0 volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) :=
  let s : ℝ := R_hat / R
  have hs : 0 < s := div_pos hR_hat hR
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ s • (y - x₀)
  have hΦ_diff : DifferentiableOn ℝ Φ (ball x₀ R) :=
    ((differentiable_id.sub (differentiable_const x₀)).const_smul s).differentiableOn
  have hΦ_fd (y : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ Φ y = s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    (((hasFDerivAt_id y).sub_const x₀).const_smul s).fderiv
  have hΦ_inj : InjOn Φ (ball x₀ R) := fun _ _ _ _ heq ↦
    sub_left_inj.1 (smul_right_injective (EuclideanSpace ℝ (Fin n)) hs.ne' heq)
  have hΦ_pre : ball x₀ R = Φ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) R_hat :=
    ball_eq_preimage_affine x₀ hR hR_hat
  have hΦ_maps : MapsTo Φ (ball x₀ R) (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat) :=
    fun _ hy ↦ by rwa [hΦ_pre] at hy
  have hΦ_L : ∀ y ∈ ball x₀ R, ‖fderiv ℝ Φ y‖ ≤ s := fun y _ ↦ by
    rw [hΦ_fd y, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < s ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hs _
  have hΦ_det : ∀ y ∈ ball x₀ R,
      s ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ |(fderiv ℝ Φ y).det| := fun y _ ↦ by
    simp [hΦ_fd y, ContinuousLinearMap.det, LinearMap.det_smul, abs_of_pos hs]
  ⟨W1p.compL Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc_pos hΦ_det
    (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)),
   W1p.compL_mem_w1p0Submodule Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc_pos hΦ_det
     ((Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero s hs.ne')).isProperMap
     hΦ_pre u.2⟩

private lemma rescaleBallW1p0_value_ae {n : ℕ} {p R R_hat : ℝ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) :
    W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball x₀ R)] fun y ↦
        W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
          (ENNReal.ofReal p)) ((R_hat / R) • (y - x₀)) := by
  dsimp only [rescaleBallW1p0]; exact W1p.value_compL_ae _ _ _ _ _ _ _ _ _

private lemma rescaleBallW1p0_gradient_ae {n : ℕ} {p R R_hat : ℝ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) :
    W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball x₀ R)] fun y ↦
        (R_hat / R) • W1p.gradient (u : W1p volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p))
          ((R_hat / R) • (y - x₀)) := by
  have hfd : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (R_hat / R) • (z - x₀)) y =
        (R_hat / R) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := fun y ↦
    (((hasFDerivAt_id y).sub_const x₀).const_smul (R_hat / R)).fderiv
  have hgrad : W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
      W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball x₀ R)] fun y ↦
        (ContinuousLinearMap.adjoint
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (R_hat / R) • (z - x₀)) y))
          (W1p.gradient (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
            (ENNReal.ofReal p)) ((R_hat / R) • (y - x₀))) := by
    dsimp only [rescaleBallW1p0]; exact W1p.gradient_compL_ae _ _ _ _ _ _ _ _ _
  exact hgrad.mono fun y hy ↦ by
    dsimp only at hy ⊢
    rw [hy, hfd y, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
      ContinuousLinearMap.id_apply]

private lemma rescaleBallW1p0_nonneg {n : ℕ} {p R R_hat : ℝ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    {u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_nn : 0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)]
      W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
        (ENNReal.ofReal p))) :
    0 ≤ᵐ[volume.restrict (ball x₀ R)]
      W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) :=
  ((rescaleBallW1p0_value_ae hn x₀ hR hR_hat u).and
    ((quasiMeasurePreserving_affine_ball x₀ hR hR_hat).ae hu_nn)).mono fun _ ⟨hv, hnn⟩ ↦
    hv.symm ▸ hnn

private lemma rescaleBallW1p0_eLpNorm_value {n : ℕ} {p q R R_hat : ℝ} (hn : 0 < n) (hq : 0 < q)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) :
    eLpNorm (W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)))
      (ENNReal.ofReal q) (volume.restrict (ball x₀ R)) =
    ENNReal.ofReal ((R / R_hat) ^ ((n : ℝ) / q)) *
      eLpNorm (W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
        (ENNReal.ofReal p)))
        (ENNReal.ofReal q) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
  rw [eLpNorm_congr_ae (rescaleBallW1p0_value_ae hn x₀ hR hR_hat u),
    eLpNorm_comp_affine_ball x₀ hR hR_hat (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hq.le]

private lemma rescaleBallW1p0_eLpNorm_gradient {n : ℕ} {p R R_hat : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n))
    (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) :
    eLpNorm (W1p.gradient (rescaleBallW1p0 (nat_pos_of_one_lt_lt hp1 hpn) x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)))
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) =
    ENNReal.ofReal ((R / R_hat) ^ ((n : ℝ) / ((n : ℝ) * p / ((n : ℝ) - p)))) *
      eLpNorm (W1p.gradient (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
        (ENNReal.ofReal p)))
        (ENNReal.ofReal p) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
  have hp0 := zero_lt_one.trans hp1; have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := div_pos hR_hat hR; have hr := div_pos hR hR_hat
  have hscale :
      ‖R_hat / R‖ₑ * ENNReal.ofReal ((R / R_hat) ^ ((n : ℝ) / (ENNReal.ofReal p).toReal)) =
      ENNReal.ofReal ((R / R_hat) ^ ((n : ℝ) / ((n : ℝ) * p / ((n : ℝ) - p)))) := by
    have hexp : -1 + (n : ℝ) / p = (n : ℝ) / ((n : ℝ) * p / ((n : ℝ) - p)) := by
      field_simp [hp0.ne', hn_pos.ne', (sub_pos.mpr hpn).ne']; ring
    rw [ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, abs_of_pos hs,
      show R_hat / R = (R / R_hat)⁻¹ from (inv_div R R_hat).symm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ← Real.rpow_neg_one (R / R_hat),
      ← Real.rpow_add hr, hexp]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    W1p.gradient (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
      (ENNReal.ofReal p))
  have h1 : eLpNorm (W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)))
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) =
      eLpNorm ((R_hat / R) • fun y ↦ g ((R_hat / R) • (y - x₀)))
        (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
    eLpNorm_congr_ae (rescaleBallW1p0_gradient_ae hn x₀ hR hR_hat u)
  rw [h1, eLpNorm_const_smul, eLpNorm_comp_affine_ball x₀ hR hR_hat (Lp.aestronglyMeasurable _),
    ← mul_assoc, hscale]

private lemma rescaleBallW1p0_ne_zero {n : ℕ} {p R R_hat : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    {u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_ne : u ≠ 0) :
    rescaleBallW1p0 (nat_pos_of_one_lt_lt hp1 hpn) x₀ hR hR_hat u ≠ 0 := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hgu : eLpNorm (W1p.gradient (u : W1p volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)))
      (ENNReal.ofReal p) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) ≠ 0 :=
    fun h0 ↦ hu_ne (eq_zero_of_gradient_eq_zero_of_measure_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne (eNorm_eq_zero.mp (by rw [Lp.eNorm_def]; exact h0)))
  intro h0
  have hg0 : eLpNorm (W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
      W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)))
      (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) = 0 := by
    have hgv : W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) = 0 := by
      rw [h0, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
    rw [hgv]; exact (eLpNorm_congr_ae (Lp.coeFn_zero _ _ _)).trans eLpNorm_zero
  rw [rescaleBallW1p0_eLpNorm_gradient hp1 hpn x₀ hR hR_hat u] at hg0
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hR hR_hat) _)).ne'
    hgu) hg0

private lemma pLaplacePairing_ofTestFunctionₗ_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Ω (ENNReal.ofReal p)) (ψ : 𝓓(Ω, ℝ)) :
    PDE.pLaplacePairing u (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) ψ) =
      ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪PDE.pLaplaceVec p (W1p.gradient u z), ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) z⟫_ℝ := by
  rw [PDE.pLaplacePairing_def]
  have h1 : W1p.gradient (W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) ψ) =
      gradientTestFunctionLp (mu := volume) (Omega := Ω) (ENNReal.ofReal p) ψ :=
    W1p.gradient_ofTestFunctionₗ ψ
  have h2 := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) (ENNReal.ofReal p) ψ
  rw [h1]
  refine integral_congr_ae (h2.mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [ENNReal.toReal_ofReal hp0.le, hz]

private lemma rescaleBallW1p0_pLaplacePairing {n : ℕ} {p R R_hat : ℝ} (hp1 : 1 < p) (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p))
    (ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    PDE.pLaplacePairing (rescaleBallW1p0 hn x₀ hR hR_hat u :
        W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
      (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) ψ) =
    (R_hat / R) ^ p * (R / R_hat) ^ n *
      PDE.pLaplacePairing (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
        (ENNReal.ofReal p))
        (W1p.ofTestFunctionₗ volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
          (ENNReal.ofReal p) (rescaleBallTestFunction x₀ hR hR_hat ψ)) := by
  have hp0 := zero_lt_one.trans hp1; have hs := div_pos hR_hat hR
  rw [pLaplacePairing_ofTestFunctionₗ_eq hp0, pLaplacePairing_ofTestFunctionₗ_eq hp0]
  have hae : (fun y ↦ ⟪PDE.pLaplaceVec p (W1p.gradient (rescaleBallW1p0 hn x₀ hR hR_hat u :
          W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y),
        ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ)
      =ᵐ[volume.restrict (ball x₀ R)] fun y ↦ (R_hat / R) ^ p *
        ⟪PDE.pLaplaceVec p (W1p.gradient (u : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p))
            ((R_hat / R) • (y - x₀))),
          ∇ (rescaleBallTestFunction x₀ hR hR_hat ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            ((R_hat / R) • (y - x₀))⟫_ℝ :=
    (rescaleBallW1p0_gradient_ae hn x₀ hR hR_hat u).mono fun y hyg ↦ by
      dsimp only at hyg ⊢
      rw [hyg, PDE.pLaplaceVec_smul_of_nonneg hp1 hs.le,
        rescaleBallTestFunction_gradient x₀ hR hR_hat ψ y, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, ← Real.rpow_add_one hs.ne', sub_add_cancel]
  change ∫ y in ball x₀ R, _ = _ * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, _
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_comp_affine_ball x₀ hR hR_hat (fun z ↦ ⟪PDE.pLaplaceVec p (W1p.gradient (u :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p)) z),
      ∇ (rescaleBallTestFunction x₀ hR hR_hat ψ : EuclideanSpace ℝ (Fin n) → ℝ) z⟫_ℝ),
    ← mul_assoc]

private lemma rescaleBallW1p0_rhs_integral {n : ℕ} {p R R_hat : ℝ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩ (ENNReal.ofReal p))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    ∫ y in ball x₀ R,
      ((R_hat / R) ^ p * V ((R_hat / R) • (y - x₀))) *
        |W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
          W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y| ^ (p - 2) *
        W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
          W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y * ψ y =
    (R_hat / R) ^ p * (R / R_hat) ^ n *
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat,
        V z * |W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
          (ENNReal.ofReal p)) z| ^ (p - 2) *
        W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
          (ENNReal.ofReal p)) z * rescaleBallTestFunction x₀ hR hR_hat ψ z := by
  let B_hat : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R_hat, isOpen_ball⟩
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ (R_hat / R) • (y - x₀)
  have hae : (fun y ↦ ((R_hat / R) ^ p * V (Φ y)) *
        |W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
          W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y| ^ (p - 2) *
        W1p.value (rescaleBallW1p0 hn x₀ hR hR_hat u :
          W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y * ψ y)
      =ᵐ[volume.restrict (ball x₀ R)] fun y ↦ (R_hat / R) ^ p *
        (V (Φ y) * |W1p.value (u : W1p volume B_hat (ENNReal.ofReal p)) (Φ y)| ^ (p - 2) *
          W1p.value (u : W1p volume B_hat (ENNReal.ofReal p)) (Φ y) *
          rescaleBallTestFunction x₀ hR hR_hat ψ (Φ y)) := by
    filter_upwards [rescaleBallW1p0_value_ae hn x₀ hR hR_hat u] with y hyv
    rw [hyv, rescaleBallTestFunction_apply x₀ hR hR_hat ψ y]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_comp_affine_ball x₀ hR hR_hat
      (fun z ↦ V z * |W1p.value (u : W1p volume B_hat (ENNReal.ofReal p)) z| ^ (p - 2) *
        W1p.value (u : W1p volume B_hat (ENNReal.ofReal p)) z *
        rescaleBallTestFunction x₀ hR hR_hat ψ z), ← mul_assoc]

private lemma rescale_ball_potential_memLp {n : ℕ} {p R R_hat : ℝ} (hp0 : 0 < p) (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hR_hat : 0 < R_hat)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_mem : MemLp V (ENNReal.ofReal ((n : ℝ) / p))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat))) :
    MemLp (fun y ↦ (R_hat / R) ^ p * V ((R_hat / R) • (y - x₀)))
      (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R)) ∧
    (eLpNorm (fun y ↦ (R_hat / R) ^ p * V ((R_hat / R) • (y - x₀)))
      (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R)) =
      eLpNorm V (ENNReal.ofReal ((n : ℝ) / p))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := div_pos hR_hat hR; have hr := div_pos hR hR_hat
  have hnorm : eLpNorm (fun y ↦ (R_hat / R) ^ p * V ((R_hat / R) • (y - x₀)))
      (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R)) =
      eLpNorm V (ENNReal.ofReal ((n : ℝ) / p))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
    change eLpNorm ((R_hat / R) ^ p • fun y ↦ V ((R_hat / R) • (y - x₀)))
      (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R)) = _
    rw [eLpNorm_const_smul, eLpNorm_comp_affine_ball x₀ hR hR_hat hV_mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal (div_pos hn_pos hp0).le, ← mul_assoc, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.rpow_pos_of_pos hs p),
      show R_hat / R = (R / R_hat)⁻¹ from (inv_div _ _).symm, Real.inv_rpow hr.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hr.le p)),
      show (n : ℝ) / ((n : ℝ) / p) = p by field_simp [hp0.ne', hn_pos.ne'],
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hr p).ne', ENNReal.ofReal_one, one_mul]
  exact ⟨hnorm.trans_lt hV_mem.eLpNorm_lt_top, hnorm⟩

end BallRescaling

/-! ### 2. Asymptotic Sharpness and Critical Sobolev Constant -/

section PublicTheorems

private lemma tendsto_spliced_quotient {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    Tendsto (fun R : ℝ ↦
        (sphereArea n * ∫ r in Ioc 0 R,
            talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
          (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
        (sphereArea n * (talentiBubbleGradIntegral n p +
            (((n : ℝ) - p) / (p - 1)) ^ p * (2 : ℝ) ^ (n - 1) *
              R ^ (-(((n : ℝ) - p) / (p - 1)) - 1) +
            (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
              (2 : ℝ) ^ (p * (((n : ℝ) - p) / (p - 1) + 1)) *
              R ^ (-(((n : ℝ) - p) / (p - 1))))) ^ (1 / p))
      atTop (𝓝 (talentiConstant n p)) := by
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p); set β : ℝ := ((n : ℝ) - p) / (p - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp1)
  have hω_pos := sphereArea_pos hn; have hIg_pos := talentiBubbleGradIntegral_pos hp1 hpn
  have hIq_tendsto : Tendsto (fun R : ℝ ↦ ∫ r in Ioc 0 R,
      talentiBubbleProfile n p r ^ q * r ^ (n - 1)) atTop (𝓝 (talentiBubbleLqIntegral n p)) := by
    have h_ind : ∀ R : ℝ, ∫ r in Ioc 0 R, talentiBubbleProfile n p r ^ q * r ^ (n - 1) =
        ∫ r in Ioi (0 : ℝ), (Iic R).indicator
          (fun t ↦ talentiBubbleProfile n p t ^ q * t ^ (n - 1)) r := fun R ↦ by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    simp_rw [h_ind, talentiBubbleLqIntegral_def]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ talentiBubbleProfile n p r ^ q * r ^ (n - 1))
      (Eventually.of_forall fun R ↦
        (integrableOn_talentiBubbleLq hp1 hpn).aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun R ↦ (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
        have hnn := mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hr.out.le).le q)
          (pow_nonneg hr.out.le (n - 1))
        by_cases hle : r ≤ R
        · rw [indicator_of_mem hle, Real.norm_of_nonneg hnn]
        · rw [indicator_of_notMem hle, norm_zero]; exact hnn)
      (integrableOn_talentiBubbleLq hp1 hpn)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦
        tendsto_const_nhds.congr' ((eventually_ge_atTop r).mono fun R hR ↦
          (indicator_of_mem hR _).symm))
  have hgrad_err : Tendsto (fun R : ℝ ↦ talentiBubbleGradIntegral n p +
      β ^ p * (2 : ℝ) ^ (n - 1) * R ^ (-β - 1) +
      β ^ (p - 1) * (2 : ℝ) ^ (p * (β + 1)) * R ^ (-β))
      atTop (𝓝 (talentiBubbleGradIntegral n p)) := by
    have h1 : Tendsto (fun R : ℝ ↦ β ^ p * (2 : ℝ) ^ (n - 1) * R ^ (-β - 1)) atTop (𝓝 0) := by
      simpa [show -β - 1 = -(β + 1) by ring] using
        (tendsto_rpow_neg_atTop (by positivity : 0 < β + 1)).const_mul (β ^ p * (2 : ℝ) ^ (n - 1))
    have h2 : Tendsto (fun R : ℝ ↦ β ^ (p - 1) * (2 : ℝ) ^ (p * (β + 1)) * R ^ (-β))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hβ_pos).const_mul (β ^ (p - 1) * (2 : ℝ) ^ (p * (β + 1)))
    simpa using (tendsto_const_nhds.add h1).add h2
  rw [talentiConstant_def]
  exact Tendsto.div
    ((hIq_tendsto.const_mul (sphereArea n)).rpow_const
      (Or.inl (mul_pos hω_pos (talentiBubbleLqIntegral_pos hp1 hpn)).ne'))
    ((hgrad_err.const_mul (sphereArea n)).rpow_const (Or.inl (mul_pos hω_pos hIg_pos).ne'))
    (Real.rpow_pos_of_pos (mul_pos hω_pos hIg_pos) _).ne'

private lemma tendsto_spliced_potential {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    Tendsto (fun R : ℝ ↦
        (talentiConstant n p) ^ p *
          (sphereArea n * ((∫ r in Ioi (0 : ℝ),
                talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) +
              (((n : ℝ) - 1) * (2 * (((n : ℝ) - p) / (p - 1))) ^ (p - 1)) ^ ((n : ℝ) / p) *
                (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ))) ^ (p / (n : ℝ)))
      atTop (𝓝 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (nat_pos_of_one_lt_lt hp1 hpn)
  have hp0 := zero_lt_one.trans hp1
  set C : ℝ := (((n : ℝ) - 1) * (2 * (((n : ℝ) - p) / (p - 1))) ^ (p - 1)) ^ ((n : ℝ) / p) *
    (2 : ℝ) ^ (n - 1)
  have herr : Tendsto (fun R : ℝ ↦ C * R ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C
  have hlim := (((tendsto_const_nhds (x := ∫ r in Ioi (0 : ℝ),
      talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)).add herr).const_mul
    (sphereArea n)).rpow_const (Or.inr (div_pos hp0 hn_pos).le)).const_mul
    ((talentiConstant n p) ^ p)
  simpa only [add_zero, talentiConstant_rpow_mul_potential_eq_one hp1 hpn] using hlim

private lemma spliced_sharp_of_ge {n : ℕ} {p R : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : max 1 (2 * (((n : ℝ) - p) / (p - 1))) ≤ R) :
    1 < (((n : ℝ) - p) / (p - 1) + 1) * 1 * R ^ (p / (p - 1) - 1) := by
  have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < ((n : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpn) hp1_pos
  have hp'1 : 0 ≤ p / (p - 1) - 1 := sub_nonneg.mpr ((one_lt_div hp1_pos).mpr (by linarith)).le
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hpow : 1 ≤ R ^ (p / (p - 1) - 1) := Real.one_le_rpow hR1 hp'1
  nlinarith

private lemma spliced_collar_of_ge {n : ℕ} {p R : ℝ} (hp1 : 1 < p)
    (hR : max 1 (2 * (((n : ℝ) - p) / (p - 1))) ≤ R) :
    (((n : ℝ) - p) / (p - 1)) * 1 * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1)) := by
  have hp1_pos := sub_pos.mpr hp1
  have hp'1 : 0 < p / (p - 1) - 1 := sub_pos.mpr ((one_lt_div hp1_pos).mpr (by linarith))
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR2β : 2 * (((n : ℝ) - p) / (p - 1)) ≤ R := (le_max_right _ _).trans hR
  have hRp : R * R ^ (p / (p - 1) - 1) = R ^ (p / (p - 1)) := by
    rw [← Real.rpow_one_add' hR_pos.le (by linarith), add_sub_cancel]
  have h1 : (((n : ℝ) - p) / (p - 1)) * 1 * R ^ (p / (p - 1) - 1) ≤
      (R / 2) * R ^ (p / (p - 1) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR_pos.le _)
  have h2 : (R / 2) * R ^ (p / (p - 1) - 1) = R ^ (p / (p - 1)) / 2 := by rw [← hRp]; ring
  have hpow_nn : 0 ≤ R ^ (p / (p - 1)) := Real.rpow_nonneg hR_pos.le _
  linarith

private lemma spliced_eLpNorm_rpow_le_of_ge {n : ℕ} {p R : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : max 1 (2 * (((n : ℝ) - p) / (p - 1))) ≤ R) :
    (1 : ℝ) * (((n : ℝ) - 1) * ((((n : ℝ) - p) / (p - 1)) * R ^ (p / (p - 1) - 1) /
      (1 + R ^ (p / (p - 1)) - (((n : ℝ) - p) / (p - 1)) * 1 *
        R ^ (p / (p - 1) - 1))) ^ (p - 1) / R) ^ ((n : ℝ) / p) * (R + 1) ^ (n - 1) ≤
      (((n : ℝ) - 1) * (2 * (((n : ℝ) - p) / (p - 1))) ^ (p - 1)) ^ ((n : ℝ) / p) *
        (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ) := by
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR2β : 2 * β ≤ R := (le_max_right _ _).trans hR
  have hRp : R * R ^ (p' - 1) = R ^ p' := by
    rw [← Real.rpow_one_add' hR_pos.le (by
      have := sub_pos.mpr ((one_lt_div hp1_pos).mpr (by linarith : p - 1 < p)); linarith),
      add_sub_cancel]
  have hbp_pos : 0 < 1 + R ^ p' := by linarith [Real.rpow_nonneg hR_pos.le p']
  have hhalf : (1 + R ^ p') / 2 ≤ 1 + R ^ p' - β * 1 * R ^ (p' - 1) := by
    have h1 : β * R ^ (p' - 1) ≤ (R / 2) * R ^ (p' - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR_pos.le _)
    rw [show (R / 2) * R ^ (p' - 1) = R ^ p' / 2 by rw [← hRp]; ring] at h1
    linarith
  have hden_pos : 0 < (1 + R ^ p') / 2 := half_pos hbp_pos
  have hRp_le : R ^ (p' - 1) / (1 + R ^ p') ≤ R ^ (-1 : ℝ) := by
    rw [div_le_iff₀ hbp_pos, Real.rpow_neg_one, mul_comm, le_mul_inv_iff₀ hR_pos,
      ← Real.rpow_add_one hR_pos.ne', sub_add_cancel]
    linarith
  have hratio : β * R ^ (p' - 1) / (1 + R ^ p' - β * 1 * R ^ (p' - 1)) ≤ 2 * β * R ^ (-1 : ℝ) := by
    calc β * R ^ (p' - 1) / (1 + R ^ p' - β * 1 * R ^ (p' - 1))
        ≤ β * R ^ (p' - 1) / ((1 + R ^ p') / 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hhalf
      _ = 2 * β * (R ^ (p' - 1) / (1 + R ^ p')) := by rw [div_div_eq_mul_div]; ring
      _ ≤ 2 * β * R ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hRp_le (by positivity)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hMV_le : ((n : ℝ) - 1) * (β * R ^ (p' - 1) /
      (1 + R ^ p' - β * 1 * R ^ (p' - 1))) ^ (p - 1) / R ≤
      ((n : ℝ) - 1) * (2 * β) ^ (p - 1) * R ^ (-p) := by
    have hpow : (β * R ^ (p' - 1) / (1 + R ^ p' - β * 1 * R ^ (p' - 1))) ^ (p - 1) ≤
        (2 * β) ^ (p - 1) * R ^ (-(p - 1)) := by
      calc _ ≤ (2 * β * R ^ (-1 : ℝ)) ^ (p - 1) :=
            Real.rpow_le_rpow (div_nonneg (by positivity) (hden_pos.trans_le hhalf).le)
              hratio hp1_pos.le
        _ = (2 * β) ^ (p - 1) * R ^ (-(p - 1)) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
              ← Real.rpow_mul hR_pos.le]; ring_nf
    calc ((n : ℝ) - 1) * (β * R ^ (p' - 1) /
            (1 + R ^ p' - β * 1 * R ^ (p' - 1))) ^ (p - 1) / R
        ≤ ((n : ℝ) - 1) * ((2 * β) ^ (p - 1) * R ^ (-(p - 1))) * R ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one R]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hn1_nn)
            (Real.rpow_nonneg hR_pos.le _)
      _ = ((n : ℝ) - 1) * (2 * β) ^ (p - 1) * R ^ (-p) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hR_pos,
            show -(p - 1) + (-1 : ℝ) = -p by ring, mul_assoc]
  have h2R : (R + 1) ^ (n - 1) ≤ (2 * R) ^ (n - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h1 : (1 : ℝ) * (((n : ℝ) - 1) * (β * R ^ (p' - 1) /
      (1 + R ^ p' - β * 1 * R ^ (p' - 1))) ^ (p - 1) / R) ^ ((n : ℝ) / p) * (R + 1) ^ (n - 1) ≤
      (((n : ℝ) - 1) * (2 * β) ^ (p - 1) * R ^ (-p)) ^ ((n : ℝ) / p) * (2 * R) ^ (n - 1) := by
    rw [one_mul]
    exact mul_le_mul (Real.rpow_le_rpow (div_nonneg (mul_nonneg hn1_nn
        (Real.rpow_nonneg (div_nonneg (by positivity) (hden_pos.trans_le hhalf).le) _)) hR_pos.le)
      hMV_le (div_pos (Nat.cast_pos.mpr hn) hp0).le) h2R (by positivity) (by positivity)
  refine h1.trans_eq ?_
  set C_m : ℝ := ((n : ℝ) - 1) * (2 * β) ^ (p - 1)
  have hc_nn : 0 ≤ C_m := by dsimp only [C_m]; positivity
  rw [Real.mul_rpow hc_nn (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
    show -p * ((n : ℝ) / p) = -(n : ℝ) by field_simp [hp0.ne'], mul_pow,
    ← Real.rpow_natCast R (n - 1),
    mul_left_comm (C_m ^ ((n : ℝ) / p) * R ^ (-(n : ℝ))) ((2 : ℝ) ^ (n - 1)),
    mul_assoc (C_m ^ ((n : ℝ) / p)), ← Real.rpow_add hR_pos, Nat.cast_sub hn, Nat.cast_one,
    show -(n : ℝ) + ((n : ℝ) - 1) = -1 by ring]
  ring

private lemma spliced_quotient_le_of_ge {n : ℕ} {p R₁ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR₁_1 : 1 ≤ R₁) :
    (sphereArea n * ∫ r in Ioc 0 R₁,
      talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
        (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
      (sphereArea n * (talentiBubbleGradIntegral n p +
        (((n : ℝ) - p) / (p - 1)) ^ p * (2 : ℝ) ^ (n - 1) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1)) - 1) +
        (((n : ℝ) - p) / (p - 1)) ^ (p - 1) * (2 : ℝ) ^ (p * ((((n : ℝ) - p) / (p - 1)) + 1)) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1))))) ^ (1 / p) ≤
    (sphereArea n * ∫ r in Ioc 0 R₁,
      talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
        (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
      (sphereArea n * (talentiBubbleGradIntegral n p +
        1 * (((n : ℝ) - p) / (p - 1)) ^ p * (1 + 1 / R₁) ^ (n - 1) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1)) - 1) +
        (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
          (1 + 1 / R₁) ^ (p * ((((n : ℝ) - p) / (p - 1)) + 1)) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1))))) ^ (1 / p) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn
  have hp0 := zero_lt_one.trans hp1
  set β : ℝ := ((n : ℝ) - p) / (p - 1)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp1)
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le hR₁_1
  have h1R : 1 + 1 / R₁ ≤ 2 := by linarith [div_le_one_of_le₀ hR₁_1 hR₁_pos.le]
  have hIg_pos := talentiBubbleGradIntegral_pos hp1 hpn
  have hω_pos := sphereArea_pos hn
  have hnum_nn : 0 ≤ (sphereArea n * ∫ r in Ioc 0 R₁,
      talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
        (1 / ((n : ℝ) * p / ((n : ℝ) - p))) :=
    Real.rpow_nonneg (mul_nonneg hω_pos.le (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hr.1.le).le _)
        (pow_nonneg hr.1.le _))) _
  have hden_pos : 0 < (sphereArea n * (talentiBubbleGradIntegral n p +
      1 * β ^ p * (1 + 1 / R₁) ^ (n - 1) * R₁ ^ (-β - 1) +
      β ^ (p - 1) * (1 + 1 / R₁) ^ (p * (β + 1)) * R₁ ^ (-β))) ^ (1 / p) :=
    Real.rpow_pos_of_pos (mul_pos hω_pos (by positivity)) _
  have hden_le : (sphereArea n * (talentiBubbleGradIntegral n p +
      1 * β ^ p * (1 + 1 / R₁) ^ (n - 1) * R₁ ^ (-β - 1) +
      β ^ (p - 1) * (1 + 1 / R₁) ^ (p * (β + 1)) * R₁ ^ (-β))) ^ (1 / p) ≤
    (sphereArea n * (talentiBubbleGradIntegral n p +
      β ^ p * (2 : ℝ) ^ (n - 1) * R₁ ^ (-β - 1) +
      β ^ (p - 1) * (2 : ℝ) ^ (p * (β + 1)) * R₁ ^ (-β))) ^ (1 / p) := by
    refine Real.rpow_le_rpow (mul_nonneg hω_pos.le (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h1R _) (by positivity)) (by positivity)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h1R (by positivity)) (by positivity))
          (by positivity))) hω_pos.le) (one_div_nonneg.mpr hp0.le)
  exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

/-- **Sharp critical Sobolev quotient via spliced Talenti bubbles on balls**: for `1 < p < n`,
`0 < R`, and `0 < ε`, there exists a nontrivial nonnegative `u ∈ W^{1,p}_0(B_R(0))` whose critical
Sobolev quotient (`q = n p / (n - p)`) exceeds `talentiConstant n p - ε`. -/
theorem exists_splicedTalenti_ratio_gt {n : ℕ} {p R ε : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR : 0 < R) (hε : 0 < ε) :
    ∃ u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (ENNReal.ofReal p),
      u ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
        W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
          (ENNReal.ofReal p))) ∧
      talentiConstant n p - ε <
        (eLpNorm (W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
            (ENNReal.ofReal p)))
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R))).toReal /
        (eLpNorm (W1p.gradient (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
            (ENNReal.ofReal p)))
          (ENNReal.ofReal p) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R))).toReal := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hq_pos : 0 < q := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  obtain ⟨R₁, hR₁_ge, hR₁_quot⟩ :=
    ((eventually_ge_atTop (max 1 (2 * (((n : ℝ) - p) / (p - 1))))).and
      ((tendsto_spliced_quotient hp1 hpn).eventually
        (Ioi_mem_nhds (sub_lt_self (talentiConstant n p) hε)))).exists
  have hR₁_1 : 1 ≤ R₁ := (le_max_left _ _).trans hR₁_ge
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le hR₁_1
  have hsharp := spliced_sharp_of_ge hp1 hpn hR₁_ge
  have hcollar := spliced_collar_of_ge hp1 hR₁_ge
  have hR_hat_pos : 0 < PaperLib.splicedRadius n p R₁ 1 :=
    PaperLib.splicedRadius_pos hp1 hpn hR₁_pos zero_lt_one hsharp
  let u₀ := PaperLib.splicedRadialW1p0 hp1 hpn hR₁_pos zero_lt_one hsharp hcollar
  refine ⟨rescaleBallW1p0 hn 0 hR hR_hat_pos u₀,
    rescaleBallW1p0_ne_zero hp1 hpn 0 hR hR_hat_pos
      (PaperLib.splicedRadialW1p0_ne_zero hp1 hpn hR₁_pos zero_lt_one hsharp hcollar),
    rescaleBallW1p0_nonneg hn 0 hR hR_hat_pos
      (PaperLib.splicedRadialW1p0_nonneg hp1 hpn hR₁_pos zero_lt_one hsharp hcollar), ?_⟩
  have hc := Real.rpow_pos_of_pos (div_pos hR hR_hat_pos) ((n : ℝ) / q)
  rw [rescaleBallW1p0_eLpNorm_value hn hq_pos 0 hR hR_hat_pos u₀,
    rescaleBallW1p0_eLpNorm_gradient hp1 hpn 0 hR hR_hat_pos u₀, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, mul_div_mul_left _ _ hc.ne']
  exact (hR₁_quot.trans_le (spliced_quotient_le_of_ge hp1 hpn hR₁_1)).trans_le
    (PaperLib.splicedRadialW1p0_quotient_ge hp1 hpn hR₁_pos zero_lt_one hsharp hcollar)

/-- **Sharp critical Sobolev constant on arbitrary nonempty open sets**: for `1 < p < n` and any
nonempty open set `Ω ⊆ ℝⁿ`, the extended-real critical Sobolev constant equals
`ENNReal.ofReal (talentiConstant n p)`. -/
theorem esobolevConstant_critical_eq_talentiConstant {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    esobolevConstant volume Ω (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (ENNReal.ofReal p) = ENNReal.ofReal (talentiConstant n p) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hq_pos : 0 < q := div_pos (mul_pos hn_pos hp0) (sub_pos.mpr hpn)
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  have hB₁_ne : (B₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hexp : (ENNReal.ofReal q)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal p)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le)
        (inv_nonneg.mpr hn_pos.le)]
    congr 1; dsimp only [q]; field_simp [hp0.ne', hn_pos.ne', (sub_pos.mpr hpn).ne']; ring
  rw [esobolevConstant_eq_top_of_critical hΩ ENNReal.ofReal_ne_top hexp,
    ← esobolevConstant_eq_top_of_critical hB₁_ne ENNReal.ofReal_ne_top hexp]
  refine le_antisymm (esobolevConstant_le_iff.mpr fun u _ ↦ ?_) ?_
  · simpa only [Lp.eNorm_def] using eLpNorm_value_le_talentiConstant_mul hp1 hpn isBounded_ball u
  · have hfin := esobolevConstant_ne_top_critical (mu := volume) (Omega := B₁)
      ENNReal.ofReal_ne_top hexp
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    obtain ⟨u, hu_ne, -, hgt⟩ := exists_splicedTalenti_ratio_gt (n := n) hp1 hpn zero_lt_one hε
    change talentiConstant n p - ε <
      (eLpNorm (W1p.value (u : W1p volume B₁ (ENNReal.ofReal p))) (ENNReal.ofReal q)
        (volume.restrict B₁)).toReal /
      (eLpNorm (W1p.gradient (u : W1p volume B₁ (ENNReal.ofReal p))) (ENNReal.ofReal p)
        (volume.restrict B₁)).toReal at hgt
    have hg_ne : ‖W1p.gradient (u : W1p volume B₁ (ENNReal.ofReal p))‖ₑ ≠ 0 := fun h0 ↦
      hu_ne (eq_zero_of_gradient_eq_zero_of_measure_ne_top ENNReal.ofReal_ne_top
        measure_ball_lt_top.ne (eNorm_eq_zero.mp h0))
    have hle := eLpNorm_value_le_esobolevConstant_mul (Omega := B₁) (q := ENNReal.ofReal q) hg_ne
    have hg_ne' : eLpNorm (W1p.gradient (u : W1p volume B₁ (ENNReal.ofReal p))) (ENNReal.ofReal p)
        (volume.restrict B₁) ≠ 0 := by simpa only [Lp.eNorm_def] using hg_ne
    have hg_pos : 0 < (eLpNorm (W1p.gradient (u : W1p volume B₁ (ENNReal.ofReal p)))
        (ENNReal.ofReal p) (volume.restrict B₁)).toReal :=
      ENNReal.toReal_pos hg_ne' (Lp.eLpNorm_lt_top _).ne
    have hdiv_le : (eLpNorm (W1p.value (u : W1p volume B₁ (ENNReal.ofReal p))) (ENNReal.ofReal q)
          (volume.restrict B₁)).toReal /
        (eLpNorm (W1p.gradient (u : W1p volume B₁ (ENNReal.ofReal p))) (ENNReal.ofReal p)
          (volume.restrict B₁)).toReal ≤
        (esobolevConstant volume B₁ (ENNReal.ofReal q) (ENNReal.ofReal p)).toReal := by
      rw [div_le_iff₀ hg_pos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (Lp.eLpNorm_lt_top _).ne)
        (by simpa only [Lp.eNorm_def] using hle)
    linarith

/-- **Real-valued sharp critical Sobolev constant on arbitrary nonempty open sets**: for
`1 < p < n` and any nonempty open set `Ω ⊆ ℝⁿ`, `sobolevConstant` at `q = n p / (n - p)` equals
`talentiConstant n p`. -/
theorem sobolevConstant_critical_eq_talentiConstant {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    sobolevConstant volume Ω (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (ENNReal.ofReal p) = talentiConstant n p := by
  rw [sobolevConstant_def, esobolevConstant_critical_eq_talentiConstant hp1 hpn hΩ,
    ENNReal.toReal_ofReal (talentiConstant_pos hp1 hpn).le]

/-- **Sharp critical `p`-Laplace potential lower bound on arbitrary Euclidean balls**: for
`1 < p < n`, center `x₀ ∈ ℝⁿ`, radius `0 < R`, and `0 < ε`, there exist a nontrivial nonnegative
`u ∈ W^{1,p}_0(B_R(x₀))` and a nonnegative potential `V ∈ L^{n/p}(B_R(x₀))` solving
`-Δ_p u = V |u|^{p-2} u` weakly in `B_R(x₀)` with
`(talentiConstant n p) ^ p * ‖V‖_{L^{n/p}(B_R(x₀))} < 1 + ε`. -/
theorem exists_splicedTalenti_potential_lt_on_ball {n : ℕ} {p R ε : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    (x₀ : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (u : W1p0 volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
      u ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (ball x₀ R)]
        W1p.value (u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))) ∧
      MemLp V (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R)) ∧
      (∀ y, 0 ≤ V y) ∧
      (∀ ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        PDE.pLaplacePairing (u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p))
          (W1p.ofTestFunctionₗ volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) ψ) =
          ∫ y in ball x₀ R,
            V y * |W1p.value (u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y| ^
              (p - 2) *
              W1p.value (u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) y * ψ y) ∧
      (talentiConstant n p) ^ p *
        (eLpNorm V (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict (ball x₀ R))).toReal <
          1 + ε := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨R₁, hR₁_ge, hR₁_pot⟩ := ((eventually_ge_atTop (max 1 (2 * (((n : ℝ) - p) / (p - 1))))).and
    ((tendsto_spliced_potential hp1 hpn).eventually
      (Iio_mem_nhds (lt_add_of_pos_right 1 hε)))).exists
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le ((le_max_left _ _).trans hR₁_ge)
  have hsharp := spliced_sharp_of_ge hp1 hpn hR₁_ge
  have hcollar := spliced_collar_of_ge hp1 hR₁_ge
  have hR_hat_pos : 0 < PaperLib.splicedRadius n p R₁ 1 :=
    PaperLib.splicedRadius_pos hp1 hpn hR₁_pos zero_lt_one hsharp
  have hV₀_mem := PaperLib.memLp_splicedPotentialProfile hp1 hpn hR₁_pos zero_lt_one hsharp hcollar
  have hV₀_le := (PaperLib.eLpNorm_splicedPotentialProfile_rpow_le hp1 hpn hR₁_pos zero_lt_one
    hsharp hcollar).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (spliced_eLpNorm_rpow_le_of_ge hp1 hpn hR₁_ge))
      (sphereArea_pos hn).le)
  obtain ⟨hVR_mem, hVR_norm⟩ := rescale_ball_potential_memLp hp0 hn x₀ hR hR_hat_pos hV₀_mem
  refine ⟨rescaleBallW1p0 hn x₀ hR hR_hat_pos
      (PaperLib.splicedRadialW1p0 hp1 hpn hR₁_pos zero_lt_one hsharp hcollar),
    fun y ↦ (PaperLib.splicedRadius n p R₁ 1 / R) ^ p *
      PaperLib.splicedPotentialProfile n p R₁ 1
        ‖(PaperLib.splicedRadius n p R₁ 1 / R) • (y - x₀)‖,
    rescaleBallW1p0_ne_zero hp1 hpn x₀ hR hR_hat_pos
      (PaperLib.splicedRadialW1p0_ne_zero hp1 hpn hR₁_pos zero_lt_one hsharp hcollar),
    rescaleBallW1p0_nonneg hn x₀ hR hR_hat_pos
      (PaperLib.splicedRadialW1p0_nonneg hp1 hpn hR₁_pos zero_lt_one hsharp hcollar),
    hVR_mem, fun y ↦ mul_nonneg (Real.rpow_nonneg (div_pos hR_hat_pos hR).le _)
      (PaperLib.splicedPotentialProfile_nonneg hp1 hpn hR₁_pos.le hcollar.le
        (norm_nonneg _)),
    fun ψ ↦
      (rescaleBallW1p0_pLaplacePairing hp1 hn x₀ hR hR_hat_pos
          (PaperLib.splicedRadialW1p0 hp1 hpn hR₁_pos zero_lt_one hsharp hcollar) ψ).trans
        ((congrArg (_ * ·) (PaperLib.splicedRadialW1p0_pde hp1 hpn hR₁_pos zero_lt_one
          hsharp hcollar (rescaleBallTestFunction x₀ hR hR_hat_pos ψ))).trans
        (rescaleBallW1p0_rhs_integral hn x₀ hR hR_hat_pos
          (PaperLib.splicedRadialW1p0 hp1 hpn hR₁_pos zero_lt_one hsharp hcollar)
          (fun z ↦ PaperLib.splicedPotentialProfile n p R₁ 1 ‖z‖) ψ).symm), ?_⟩
  rw [hVR_norm]
  have hV₀_rpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hV₀_le
    (div_pos hp0 hn_pos).le
  rw [← Real.rpow_mul ENNReal.toReal_nonneg,
    show (n : ℝ) / p * (p / (n : ℝ)) = 1 by field_simp [hp0.ne', hn_pos.ne'], Real.rpow_one]
    at hV₀_rpow
  exact (mul_le_mul_of_nonneg_left hV₀_rpow
    (Real.rpow_nonneg (talentiConstant_pos hp1 hpn).le p)).trans_lt hR₁_pot

/-- **Sharp critical `p`-Laplace potential lower bound on centered balls**: for `1 < p < n` and
`0 < ε`, there exist a radius `0 < R_hat`, a nontrivial nonnegative `u ∈ W^{1,p}_0(B_{R_hat}(0))`,
and a nonnegative potential `V ∈ L^{n/p}(B_{R_hat}(0))` solving `-Δ_p u = V |u|^{p-2} u` weakly in
`B_{R_hat}(0)` with `(talentiConstant n p) ^ p * ‖V‖_{L^{n/p}(B_{R_hat}(0))} < 1 + ε`. -/
theorem exists_splicedTalenti_potential_lt {n : ℕ} {p ε : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)] (hε : 0 < ε) :
    ∃ R_hat : ℝ, 0 < R_hat ∧
      ∃ (u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
          (ENNReal.ofReal p))
        (V : EuclideanSpace ℝ (Fin n) → ℝ),
        u ≠ 0 ∧
        (0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)]
          W1p.value (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
            (ENNReal.ofReal p))) ∧
        MemLp V (ENNReal.ofReal ((n : ℝ) / p))
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) ∧
        (∀ x, 0 ≤ V x) ∧
        (∀ ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩, ℝ),
          PDE.pLaplacePairing
              (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
                (ENNReal.ofReal p))
              (W1p.ofTestFunctionₗ volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
                (ENNReal.ofReal p) ψ) =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat,
              V x * |W1p.value (u : W1p volume
                ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
                (ENNReal.ofReal p)) x| ^ (p - 2) *
                W1p.value (u : W1p volume
                  ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
                  (ENNReal.ofReal p)) x * ψ x) ∧
        (talentiConstant n p) ^ p *
          (eLpNorm V (ENNReal.ofReal ((n : ℝ) / p))
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat))).toReal < 1 + ε :=
  ⟨1, zero_lt_one, exists_splicedTalenti_potential_lt_on_ball hp1 hpn 0 zero_lt_one hε⟩

end PublicTheorems

end TauCeti
