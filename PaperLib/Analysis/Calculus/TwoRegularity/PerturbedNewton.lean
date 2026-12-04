/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.TwoRegularity.Basic

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Izmailov--Kurennoy--Solodov Perturbed Newton Lemma and Inverse Estimates

This module proves the residual estimate, Izmailov--Kurennoy--Solodov's perturbed Newton lemma
(anisotropic inverse bounds, range inverse bounds, residual bounds, range contraction, and
null-space half-step expansion on starlike sectors), and the corresponding Jacobian
transpose-inverse bounds at a $2$-regular zero.

## Main declarations

* `TwoRegularity.exists_norm_apply_le_range_add_sq`: residual estimate
  `‖f x‖ ≤ C (‖P_R e‖ + ‖e‖²)`.
* `TwoRegularity.exists_starlikeSector_isInvertible_and_pnm_bounds_within`,
  `TwoRegularity.exists_starlikeSector_isInvertible_and_pnm_bounds`:
  Izmailov--Kurennoy--Solodov Lemma 1 (within-sector and full-neighborhood variants).
* `TwoRegularity.exists_starlikeSector_isInvertible_fderiv_and_adjoint_inverse_bounds`:
  Jacobian transpose-inverse bounds `‖P_N ∘ (Df(x)†)⁻¹‖ ≤ C ‖e‖⁻¹`,
  `‖(Df(x)†)⁻¹‖ ≤ C ‖e‖⁻¹`, and `‖f x‖ ≤ C (‖P_R e‖ + ‖e‖²)`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace TwoRegularity

/-! ### Izmailov--Kurennoy--Solodov Lemma 1, residual bound, and transpose-inverse bounds -/

section LemmaOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma norm_fderiv_sub_fderiv_sub_fderiv_two_le {f : E → E} {xStar : E} {r₀ L : ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Metric.ball xStar r₀)) (hL_nn : 0 ≤ L)
    (hL : ∀ z ∈ Metric.ball xStar r₀,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ L * ‖z - xStar‖)
    {x : E} (hx : x ∈ Metric.ball xStar r₀) :
    ‖fderiv ℝ f x - fderiv ℝ f xStar - (fderiv ℝ (fderiv ℝ f) xStar) (x - xStar)‖ ≤
      L * ‖x - xStar‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ f) xStar
  let g : E → E →L[ℝ] E := fun z ↦ fderiv ℝ f z - H (z - xStar)
  have hmem_ball : Metric.closedBall xStar ‖x - xStar‖ ⊆ Metric.ball xStar r₀ := fun z hz ↦ by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
    exact hz.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hdiff : ∀ z ∈ Metric.closedBall xStar ‖x - xStar‖,
      HasFDerivWithinAt g (fderiv ℝ (fderiv ℝ f) z - H)
        (Metric.closedBall xStar ‖x - xStar‖) z := by
    intro z hz
    have hd1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
      (hf2.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem_ball hz))).hasFDerivAt_fderiv le_rfl
    have hd2 : HasFDerivAt (fun w ↦ H (w - xStar)) H z := by
      simpa only [map_sub] using (H.hasFDerivAt (x := z)).sub_const (H xStar)
    exact (hd1.sub hd2).hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall xStar ‖x - xStar‖,
      ‖fderiv ℝ (fderiv ℝ f) z - H‖ ≤ L * ‖x - xStar‖ := fun z hz ↦ by
    have hzd : ‖z - xStar‖ ≤ ‖x - xStar‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact (hL z (hmem_ball hz)).trans (mul_le_mul_of_nonneg_left hzd hL_nn)
  have hx_cb : x ∈ Metric.closedBall xStar ‖x - xStar‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hmvt := (convex_closedBall xStar ‖x - xStar‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hdiff hbound (Metric.mem_closedBall_self (norm_nonneg _)) hx_cb
  rw [show g xStar = fderiv ℝ f xStar by simp [g]] at hmvt
  simpa [g, H, sub_sub, add_comm, sq, mul_assoc, map_sub] using hmvt

private lemma norm_taylorRemainder2_le_half_mul_cube {f : E → E} {xStar : E} {r₀ L : ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Metric.ball xStar r₀)) (hL_nn : 0 ≤ L)
    (hL : ∀ z ∈ Metric.ball xStar r₀,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ L * ‖z - xStar‖)
    {x : E} (hx : x ∈ Metric.ball xStar r₀) :
    ‖ContDiff.taylorRemainder2 f xStar (x - xStar)‖ ≤ (1 / 2 : ℝ) * L * ‖x - xStar‖ ^ 3 := by
  have hseg : segment ℝ xStar (xStar + (x - xStar)) ⊆ Metric.ball xStar r₀ := by
    rw [add_sub_cancel]
    exact (convex_ball xStar r₀).segment_subset (Metric.mem_ball_self (by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact (norm_nonneg _).trans_lt hx)) hx
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (xStar + t • (x - xStar)) - fderiv ℝ (fderiv ℝ f) xStar‖ ≤
        L * ‖x - xStar‖ := fun t ht ↦ by
    have hdist : ‖(xStar + t • (x - xStar)) - xStar‖ ≤ ‖x - xStar‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hmem : xStar + t • (x - xStar) ∈ Metric.ball xStar r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢; exact hdist.trans_lt hx
    exact (hL _ hmem).trans (mul_le_mul_of_nonneg_left hdist hL_nn)
  exact (ContDiff.norm_taylorRemainder2_le_of_contDiffOn Metric.isOpen_ball hf2 hseg hM).trans_eq
    (by ring)

omit [CompleteSpace E] in
private lemma exists_ball_contDiffOn_of_contDiffAt {f : E → E} {xStar : E}
    (hf2 : ContDiffAt ℝ 2 f xStar) :
    ∃ r₁ > 0, ContDiffOn ℝ 2 f (Metric.ball xStar r₁) := by
  obtain ⟨u, hu, hcd⟩ := hf2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨r₁, hr₁, hcd.mono hr₁_sub⟩

omit [CompleteSpace E] in
private lemma exists_ball_contDiffOn_and_bigO_bounds {f : E → E} {xStar : E}
    (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar) :
    ∃ r₀ > 0, ∃ L ≥ 0, ContDiffOn ℝ 2 f (Metric.ball xStar r₀) ∧
      ∀ z ∈ Metric.ball xStar r₀,
        ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ L * ‖z - xStar‖ := by
  obtain ⟨r₁, hr₁, hcd⟩ := exists_ball_contDiffOn_of_contDiffAt hf2
  obtain ⟨L, hL⟩ := hf''.bound; obtain ⟨r₂, hr₂, hr₂_spec⟩ := Metric.mem_nhds_iff.mp hL
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max L 0, le_max_right L 0,
    hcd.mono (Metric.ball_subset_ball (min_le_left r₁ r₂)), fun z hz ↦ ?_⟩
  exact (hr₂_spec (Metric.ball_subset_ball (min_le_right r₁ r₂) hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))

/-- **Residual bound at a zero `f(x*) = 0`**:
`‖f x‖ ≤ C * (‖P_R (x - x*)‖ + ‖x - x*‖ ^ 2)` near `x*`. -/
theorem exists_norm_apply_le_range_add_sq {f : E → E} {xStar : E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection] :
    ∃ r₀ > 0, ∃ C > 0, ∀ x ∈ Metric.ball xStar r₀,
      ‖f x‖ ≤ C * (‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := by
  obtain ⟨r₁, hr₁, hcd⟩ := exists_ball_contDiffOn_of_contDiffAt hf2
  have hf'diff : DifferentiableAt ℝ (fderiv ℝ f) xStar :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨M, hM⟩ := hf'diff.isBigO_sub.bound
  obtain ⟨r₂, hr₂, hr₂_spec⟩ := Metric.mem_nhds_iff.mp hM
  let r₀ := min r₁ r₂; let M' := max M 0; let A := fderiv ℝ f xStar; let C := max ‖A‖ M' + 1
  refine ⟨r₀, lt_min hr₁ hr₂, C, by positivity, fun x hx ↦ ?_⟩
  let e := x - xStar
  have hx_cb : Metric.closedBall xStar ‖e‖ ⊆ Metric.ball xStar r₀ := fun z hz ↦ by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
    exact hz.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  let g : E → E := fun z ↦ f z - A (z - xStar)
  have hdiff : ∀ z ∈ Metric.closedBall xStar ‖e‖,
      HasFDerivWithinAt g (fderiv ℝ f z - A) (Metric.closedBall xStar ‖e‖) z := by
    intro z hz
    have hdz := (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (min_le_left r₁ r₂) (hx_cb hz)))).differentiableAt (by norm_num)
    have hA : HasFDerivAt (fun w ↦ A (w - xStar)) A z := by
      simpa only [map_sub] using (A.hasFDerivAt (x := z)).sub_const (A xStar)
    exact (hdz.hasFDerivAt.sub hA).hasFDerivWithinAt
  have hbd : ∀ z ∈ Metric.closedBall xStar ‖e‖, ‖fderiv ℝ f z - A‖ ≤ M' * ‖e‖ := fun z hz ↦ by
    have hzd : ‖z - xStar‖ ≤ ‖e‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact ((hr₂_spec (Metric.ball_subset_ball (min_le_right r₁ r₂) (hx_cb hz))).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hzd (le_max_right M 0))
  have hmvt := (convex_closedBall xStar ‖e‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hdiff hbd (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm] : x ∈ Metric.closedBall xStar ‖e‖)
  rw [show g xStar = 0 by simp [g, hf0], sub_zero] at hmvt
  have hAe : A e = A (A.range.starProjection e) :=
    (DFunLike.congr_fun (self_comp_starProjection_range hRN) e).symm
  have hfx_eq : f x = A (A.range.starProjection e) + g x := by rw [← hAe]; simp [g, e]
  have hgx_le : ‖g x‖ ≤ M' * ‖e‖ ^ 2 := by
    calc ‖g x‖ ≤ M' * ‖e‖ * ‖x - xStar‖ := hmvt
      _ = M' * ‖e‖ ^ 2 := by simp [e, sq, mul_assoc]
  have h1 : ‖A‖ ≤ C := (le_max_left ‖A‖ M').trans (le_add_of_nonneg_right zero_le_one)
  have h2 : M' ≤ C := (le_max_right ‖A‖ M').trans (le_add_of_nonneg_right zero_le_one)
  calc ‖f x‖ ≤ ‖A (A.range.starProjection e)‖ + ‖g x‖ := by rw [hfx_eq]; exact norm_add_le _ _
    _ ≤ ‖A‖ * ‖A.range.starProjection e‖ + M' * ‖e‖ ^ 2 := add_le_add (A.le_opNorm _) hgx_le
    _ ≤ C * (‖A.range.starProjection e‖ + ‖e‖ ^ 2) := (add_le_add
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))).trans_eq (by ring)

omit [CompleteSpace E] in
private lemma linear_comb_le_max_mul_add {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + b * y ≤ max (max a b) 0 * (x + y) :=
  (add_le_add (mul_le_mul_of_nonneg_right ((le_max_left a b).trans (le_max_left _ 0)) hx)
    (mul_le_mul_of_nonneg_right ((le_max_right a b).trans (le_max_left _ 0)) hy)).trans_eq
    (by ring)

omit [CompleteSpace E] in
private lemma starProjection_rescaled_inv {R N : Submodule ℝ E} [R.HasOrthogonalProjection]
    [N.HasOrthogonalProjection]
    (hsum : R.starProjection + N.starProjection = ContinuousLinearMap.id ℝ E)
    (hRN : R.starProjection ∘L N.starProjection = 0)
    (hNR : N.starProjection ∘L R.starProjection = 0) {t : ℝ} (ht : t ≠ 0) :
    (R.starProjection + t⁻¹ • N.starProjection) ∘L (R.starProjection + t • N.starProjection) =
      ContinuousLinearMap.id ℝ E ∧
    (R.starProjection + t • N.starProjection) ∘L (R.starProjection + t⁻¹ • N.starProjection) =
      ContinuousLinearMap.id ℝ E := by
  have aux : ∀ a b : ℝ, a * b = 1 →
      (R.starProjection + a • N.starProjection) ∘L (R.starProjection + b • N.starProjection) =
        ContinuousLinearMap.id ℝ E := fun a b hab ↦ by
    ext u
    have h1 := Submodule.starProjection_eq_self_iff.mpr (R.starProjection_apply_mem u)
    have h2 := DFunLike.congr_fun hRN u; have h3 := DFunLike.congr_fun hNR u
    have h4 := Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem u)
    have hu := DFunLike.congr_fun hsum u
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul,
      zero_apply, ContinuousLinearMap.id_apply] at h2 h3 hu ⊢
    rw [h1, h2, h3, h4, smul_zero, zero_add, add_zero, smul_smul, mul_comm b a, hab, one_smul]
    exact hu
  exact ⟨aux t⁻¹ t (inv_mul_cancel₀ ht), aux t t⁻¹ (mul_inv_cancel₀ ht)⟩

omit [CompleteSpace E] in
private lemma opNorm_starProjection_le_one' (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    ‖U.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using U.norm_starProjection_apply_le u

omit [CompleteSpace E] in
private lemma norm_half_bilin_self_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (H : E' →L[ℝ] E' →L[ℝ] E') (u v : E') :
    ‖(1 / 2 : ℝ) • H u v‖ ≤ (1 / 2 : ℝ) * ‖H‖ * ‖u‖ * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖H u v‖ ≤ (1 / 2 : ℝ) * (‖H u‖ * ‖v‖) := by gcongr; exact (H u).le_opNorm v
    _ ≤ (1 / 2 : ℝ) * ((‖H‖ * ‖u‖) * ‖v‖) := by gcongr; exact H.le_opNorm u
    _ = (1 / 2 : ℝ) * ‖H‖ * ‖u‖ * ‖v‖ := by ring

private lemma exists_starlikeSector_rescaled_invertible {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    {εs δs : ℝ} (hεs : 0 < εs) (hδs : 0 < δs)
    (r₀ L M_Ω : ℝ) (hr₀ : 0 < r₀) (hL_nn : 0 ≤ L) (hM_Ω_nn : 0 ≤ M_Ω)
    (hcd : ContDiffOn ℝ 2 f (Metric.ball xStar r₀))
    (hL : ∀ z ∈ Metric.ball xStar r₀,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ L * ‖z - xStar‖)
    (hΩ : ∀ x ∈ starlikeSector xStar vStar εs δs ∩ Metric.ball xStar r₀,
      ‖Ω x‖ ≤ M_Ω * ‖x - xStar‖)
    (hΩN : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeSector xStar vStar ε δ,
      ‖(fderiv ℝ f xStar).ker.starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖) :
    ∃ ε₁ > 0, ∃ δ₁ > 0, ∃ C_inv > 0, ∃ C_Rinv > 0,
      ε₁ ≤ min r₀ 1 ∧ ε₁ ≤ εs ∧ δ₁ ≤ δs ∧
      ∀ x ∈ starlikeSector xStar vStar ε₁ δ₁,
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        (∀ y : E, ‖(fderiv ℝ f x + Ω x).inverse y‖ ≤
          C_inv * (‖(fderiv ℝ f xStar).range.starProjection y‖ +
            ‖x - xStar‖⁻¹ * ‖(fderiv ℝ f xStar).ker.starProjection y‖)) ∧
        (∀ y : E, ‖(fderiv ℝ f xStar).range.starProjection ((fderiv ℝ f x + Ω x).inverse y)‖ ≤
          C_Rinv * ‖y‖) := by
  set A := fderiv ℝ f xStar; set N := A.ker; set R := A.range
  set H := fderiv ℝ (fderiv ℝ f) xStar; set T := twoRegularOp f xStar vStar
  obtain ⟨_, hproj_eq, hPR_add_PN, hPR_PN, hPN_PR, hPN_A, _, hPR_A, hA_PR⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  have hT_eq : T = A + N.starProjection ∘L H vStar := by
    rw [show T = twoRegularOp f xStar vStar from rfl, twoRegularOp_def, hproj_eq]
  have hT_inv : T.IsInvertible := by
    rwa [isTwoRegularAt_iff, ← twoRegularOp_def] at htwo
  obtain ⟨eR, heR⟩ := isInvertible_rangeCompression hRN
  let M_R : ℝ := ‖(eR.symm : R →L[ℝ] R)‖
  have hR_inv_bound : ∀ r : R, ‖(r : E)‖ ≤ M_R * ‖A (r : E)‖ := fun r ↦ by
    have hr_eq : r = eR.symm ((eR : R →L[ℝ] R) r) := (eR.symm_apply_apply r).symm
    have heRr : (eR : R →L[ℝ] R) r = R.orthogonalProjectionOnto (A (r : E)) := by rw [heR]; rfl
    calc ‖(r : E)‖ = ‖r‖ := rfl
      _ = ‖eR.symm (R.orthogonalProjectionOnto (A (r : E)))‖ := by
          conv_lhs => rw [hr_eq, heRr]
      _ ≤ M_R * ‖R.orthogonalProjectionOnto (A (r : E))‖ := (eR.symm : R →L[ℝ] R).le_opNorm _
      _ ≤ M_R * ‖A (r : E)‖ := by
          gcongr; simpa [Submodule.coe_orthogonalProjectionOnto_apply] using
            R.norm_starProjection_apply_le (A (r : E))
  let M_T : ℝ := max ‖T.inverse‖ 1
  have hM_T_pos : 0 < M_T := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨εΔ, hεΔ, δΔ, hδΔ, hΩN_spec⟩ := hΩN (6 * M_T)⁻¹ (by positivity)
  let K_diff : ℝ := ‖H‖ + L * r₀; let K_den : ℝ := K_diff + M_Ω + L + 1
  have hK_den_pos : 0 < K_den := by positivity
  let ε₁ := min (min r₀ 1) (min εΔ (min εs (6 * M_T * K_den)⁻¹))
  let δ₁ := min δΔ (min δs (6 * M_T * (‖H‖ + 1))⁻¹)
  let C_Rinv := M_R * (1 + 2 * M_T * (K_diff + M_Ω) * 2) + 1
  refine ⟨ε₁, by positivity, δ₁, by positivity, 2 * M_T, by positivity, C_Rinv, by positivity,
    min_le_left _ _, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans (min_le_left _ _), fun x hx ↦ ?_⟩
  have hx_r₀ : x ∈ Metric.ball xStar r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx_Δ : x ∈ starlikeSector xStar vStar εΔ δΔ :=
    starlikeSector_mono ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _) hx
  have hx_s : x ∈ starlikeSector xStar vStar εs δs :=
    starlikeSector_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans (min_le_left _ _)) hx
  let e := x - xStar; let t := ‖e‖
  have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have ht_le_one : t ≤ 1 := hx.2.1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_step : t ≤ (6 * M_T * K_den)⁻¹ :=
    hx.2.1.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_step : ‖t⁻¹ • e - vStar‖ ≤ (6 * M_T * (‖H‖ + 1))⁻¹ :=
    hx.2.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf'2_le := norm_fderiv_sub_fderiv_sub_fderiv_two_le hcd hL_nn hL hx_r₀
  have hf'1_le : ‖fderiv ℝ f x - A‖ ≤ K_diff * t := by
    have ht_r₀ : t ≤ r₀ := by rw [Metric.mem_ball, dist_eq_norm] at hx_r₀; exact hx_r₀.le
    calc ‖fderiv ℝ f x - A‖ ≤ ‖fderiv ℝ f x - A - H e‖ + ‖H e‖ := norm_le_norm_sub_add _ _
      _ ≤ L * t ^ 2 + ‖H‖ * t := add_le_add hf'2_le (H.le_opNorm e)
      _ = (‖H‖ + L * t) * t := by ring
      _ ≤ K_diff * t := by dsimp [K_diff]; gcongr
  have hΩx : ‖Ω x‖ ≤ M_Ω * t := hΩ x ⟨hx_s, hx_r₀⟩
  let D_t := R.starProjection + t⁻¹ • N.starProjection
  let D_inv := R.starProjection + t • N.starProjection
  obtain ⟨hDt_Dinv, hDinv_Dt⟩ := starProjection_rescaled_inv hPR_add_PN hPR_PN hPN_PR ht_pos.ne'
  let S := D_t ∘L (fderiv ℝ f x + Ω x)
  have hST_eq : S - T = R.starProjection ∘L (fderiv ℝ f x - A + Ω x) +
      N.starProjection ∘L H (t⁻¹ • e - vStar) +
      t⁻¹ • (N.starProjection ∘L (fderiv ℝ f x - A - H e)) + t⁻¹ • (N.starProjection ∘L Ω x) := by
    ext u; have h1 : R.starProjection (A u) = A u := DFunLike.congr_fun hPR_A u
    have h2 : N.starProjection (A u) = 0 := DFunLike.congr_fun hPN_A u
    simp only [S, hT_eq, D_t, sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      map_add, map_sub, map_smul, smul_sub]
    rw [h1, h2]; module
  have hST_norm : ‖S - T‖ ≤ 1 / (2 * M_T) := by
    have hR_op := opNorm_starProjection_le_one' R; have hN_op := opNorm_starProjection_le_one' N
    have h1 : ‖R.starProjection ∘L (fderiv ℝ f x - A + Ω x)‖ ≤ (K_diff + M_Ω) * t :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul hR_op ((norm_add_le _ _).trans (add_le_add hf'1_le hΩx))
          (norm_nonneg _) zero_le_one).trans_eq (by ring)
    have h2 : ‖N.starProjection ∘L H (t⁻¹ • e - vStar)‖ ≤ (6 * M_T)⁻¹ := by
      have hH1p : (0 : ℝ) < ‖H‖ + 1 := by positivity
      calc ‖N.starProjection ∘L H (t⁻¹ • e - vStar)‖
          ≤ 1 * (‖H‖ * ‖t⁻¹ • e - vStar‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hN_op (H.le_opNorm _) (norm_nonneg _) zero_le_one)
        _ ≤ 1 * ((‖H‖ + 1) * (6 * M_T * (‖H‖ + 1))⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul (le_add_of_nonneg_right zero_le_one) hδ_step (norm_nonneg _) hH1p.le)
            zero_le_one
        _ = (6 * M_T)⁻¹ := by field_simp [hH1p.ne', hM_T_pos.ne']
    have h3 : ‖t⁻¹ • (N.starProjection ∘L (fderiv ℝ f x - A - H e))‖ ≤ L * t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * ‖N.starProjection ∘L (fderiv ℝ f x - A - H e)‖
          ≤ t⁻¹ * (1 * (L * t ^ 2)) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hN_op hf'2_le (norm_nonneg _) zero_le_one)) (inv_nonneg.mpr ht_pos.le)
        _ = L * t := by field_simp [ht_pos.ne']
    have h4 : ‖t⁻¹ • (N.starProjection ∘L Ω x)‖ ≤ (6 * M_T)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * ‖N.starProjection ∘L Ω x‖
          ≤ t⁻¹ * ((6 * M_T)⁻¹ * t) := mul_le_mul_of_nonneg_left (hΩN_spec x hx_Δ)
            (inv_nonneg.mpr ht_pos.le)
        _ = (6 * M_T)⁻¹ := by field_simp [ht_pos.ne', hM_T_pos.ne']
    have ht_K : K_den * t ≤ (6 * M_T)⁻¹ :=
      (mul_le_mul_of_nonneg_left ht_step hK_den_pos.le).trans_eq
        (by field_simp [hK_den_pos.ne', hM_T_pos.ne'])
    have hadd_KL : (K_diff + M_Ω) * t + L * t ≤ K_den * t := by
      calc (K_diff + M_Ω) * t + L * t = (K_diff + M_Ω + L) * t := by ring
        _ ≤ K_den * t := mul_le_mul_of_nonneg_right (by dsimp [K_den]; linarith) ht_pos.le
    have htri : ‖S - T‖ ≤ ‖R.starProjection ∘L (fderiv ℝ f x - A + Ω x)‖ +
        ‖N.starProjection ∘L H (t⁻¹ • e - vStar)‖ +
        ‖t⁻¹ • (N.starProjection ∘L (fderiv ℝ f x - A - H e))‖ +
        ‖t⁻¹ • (N.starProjection ∘L Ω x)‖ := by
      rw [hST_eq]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    calc ‖S - T‖ ≤ (K_diff + M_Ω) * t + (6 * M_T)⁻¹ + L * t + (6 * M_T)⁻¹ :=
          htri.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
      _ ≤ 3 * (6 * M_T)⁻¹ := by linarith
      _ = 1 / (2 * M_T) := by field_simp [hM_T_pos.ne']; ring
  have hMT_mul : M_T * ‖S - T‖ < 1 :=
    (mul_le_mul_of_nonneg_left hST_norm hM_T_pos.le).trans_lt
      (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)
  have hS_inv : S.IsInvertible := hT_inv.of_mul_norm_sub_lt (le_max_left _ _) hMT_mul
  have hS_inv_bd : ‖S.inverse‖ ≤ 2 * M_T := by
    have h := hT_inv.norm_inverse_le_of_mul_norm_sub_lt (le_max_left _ _) hMT_mul
    have hdenom : (1 / 2 : ℝ) ≤ 1 - M_T * ‖S - T‖ := by
      have : M_T * ‖S - T‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hST_norm hM_T_pos.le).trans_eq
        (by field_simp [hM_T_pos.ne'])
      linarith
    exact h.trans ((div_le_div_of_nonneg_left hM_T_pos.le (by norm_num) hdenom).trans_eq (by ring))
  have hOp_eq : fderiv ℝ f x + Ω x = D_inv ∘L S := by
    rw [← ContinuousLinearMap.comp_assoc, hDinv_Dt, ContinuousLinearMap.id_comp]
  have hDinv_isInv : D_inv.IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hDinv_Dt hDt_Dinv
  have hOp_inv : (fderiv ℝ f x + Ω x).IsInvertible := hOp_eq ▸ hDinv_isInv.comp hS_inv
  have hOp_inverse_eq : (fderiv ℝ f x + Ω x).inverse = S.inverse ∘L D_t := by
    rw [hOp_eq, hDinv_isInv.inverse_comp_of_left, ContinuousLinearMap.inverse_eq hDinv_Dt hDt_Dinv]
  have hAniso : ∀ y : E, ‖(fderiv ℝ f x + Ω x).inverse y‖ ≤
      2 * M_T * (‖R.starProjection y‖ + t⁻¹ * ‖N.starProjection y‖) := fun y ↦ by
    rw [hOp_inverse_eq, ContinuousLinearMap.comp_apply]
    have hDt_y : ‖D_t y‖ ≤ ‖R.starProjection y‖ + t⁻¹ * ‖N.starProjection y‖ := by
      calc ‖D_t y‖ = ‖R.starProjection y + t⁻¹ • N.starProjection y‖ := rfl
        _ ≤ ‖R.starProjection y‖ + ‖t⁻¹ • N.starProjection y‖ := norm_add_le _ _
        _ = ‖R.starProjection y‖ + t⁻¹ * ‖N.starProjection y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    exact (S.inverse.le_opNorm _).trans (mul_le_mul hS_inv_bd hDt_y (norm_nonneg _) (by positivity))
  refine ⟨hOp_inv, hAniso, fun y ↦ ?_⟩
  set u := (fderiv ℝ f x + Ω x).inverse y
  have hPR_Au : R.starProjection (A u) = A (R.starProjection u) :=
    (DFunLike.congr_fun hPR_A u).trans (DFunLike.congr_fun hA_PR u).symm
  have hPR_eq : A (R.starProjection u) =
      R.starProjection y - R.starProjection ((fderiv ℝ f x - A + Ω x) u) := by
    have := congrArg R.starProjection (hOp_inv.self_apply_inverse y)
    rw [show (fderiv ℝ f x + Ω x) u = A u + (fderiv ℝ f x - A + Ω x) u by
      simp only [add_apply, sub_apply]; module, map_add, hPR_Au] at this
    exact eq_sub_of_add_eq this
  have hu_norm : ‖u‖ ≤ 2 * M_T * (1 + t⁻¹) * ‖y‖ :=
    (hAniso y).trans (by
      have := mul_le_mul_of_nonneg_left (add_le_add (R.norm_starProjection_apply_le y)
        (mul_le_mul_of_nonneg_left (N.norm_starProjection_apply_le y) (inv_nonneg.mpr ht_pos.le)))
        (by positivity : 0 ≤ 2 * M_T)
      exact this.trans_eq (by ring))
  have hdiff_u : ‖(fderiv ℝ f x - A + Ω x) u‖ ≤
      (K_diff + M_Ω) * t * (2 * M_T * (1 + t⁻¹) * ‖y‖) :=
    (fderiv ℝ f x - A + Ω x).le_opNorm u |>.trans <|
      mul_le_mul ((norm_add_le _ _).trans (add_le_add hf'1_le hΩx) |>.trans_eq (by ring))
        hu_norm (norm_nonneg u) (by positivity)
  calc ‖R.starProjection u‖
      ≤ M_R * ‖A (R.starProjection u)‖ :=
        hR_inv_bound ⟨R.starProjection u, R.starProjection_apply_mem u⟩
    _ = M_R * ‖R.starProjection y - R.starProjection ((fderiv ℝ f x - A + Ω x) u)‖ := by rw [hPR_eq]
    _ ≤ M_R * (‖y‖ + ‖(fderiv ℝ f x - A + Ω x) u‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (R.norm_starProjection_apply_le y)
          (R.norm_starProjection_apply_le _))) (by positivity)
    _ ≤ M_R * (‖y‖ + (K_diff + M_Ω) * t * (2 * M_T * (1 + t⁻¹) * ‖y‖)) := by gcongr
    _ = M_R * (1 + 2 * M_T * (K_diff + M_Ω) * (t + 1)) * ‖y‖ := by field_simp [ht_pos.ne']
    _ ≤ M_R * (1 + 2 * M_T * (K_diff + M_Ω) * 2) * ‖y‖ := by gcongr; linarith
    _ ≤ C_Rinv * ‖y‖ := mul_le_mul_of_nonneg_right (by dsimp [C_Rinv]; linarith) (norm_nonneg y)

private lemma pnm_pointwise_step_bounds {f : E → E} {xStar : E} {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    {r₁ L M_Ω M_ω C_inv C_Rinv : ℝ} (hL_nn : 0 ≤ L) (hM_Ω_nn : 0 ≤ M_Ω)
    (hC_inv_nn : 0 ≤ C_inv) (hC_Rinv_nn : 0 ≤ C_Rinv)
    (hcd : ContDiffOn ℝ 2 f (Metric.ball xStar r₁))
    (hL : ∀ z ∈ Metric.ball xStar r₁,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ L * ‖z - xStar‖)
    {x : E} (hx_ne : x ≠ xStar) (hx_ball : x ∈ Metric.ball xStar r₁)
    (hΩx : ‖Ω x‖ ≤ M_Ω * ‖x - xStar‖) (hωx : ‖ω x‖ ≤ M_ω * ‖x - xStar‖ ^ 2)
    (hOp_inv : (fderiv ℝ f x + Ω x).IsInvertible)
    (hAniso : ∀ y : E, ‖(fderiv ℝ f x + Ω x).inverse y‖ ≤
      C_inv * (‖(fderiv ℝ f xStar).range.starProjection y‖ +
        ‖x - xStar‖⁻¹ * ‖(fderiv ℝ f xStar).ker.starProjection y‖))
    (hRinv : ∀ y : E, ‖(fderiv ℝ f xStar).range.starProjection ((fderiv ℝ f x + Ω x).inverse y)‖ ≤
      C_Rinv * ‖y‖)
    (hPR_add_PN : (fderiv ℝ f xStar).range.starProjection + (fderiv ℝ f xStar).ker.starProjection =
      ContinuousLinearMap.id ℝ E)
    (hA_PN : fderiv ℝ f xStar ∘L (fderiv ℝ f xStar).ker.starProjection = 0)
    (hA_PR : fderiv ℝ f xStar ∘L (fderiv ℝ f xStar).range.starProjection = fderiv ℝ f xStar) :
    let e := x - xStar; let w := pnmStep f (Ω x) (ω x) x
    let R := (fderiv ℝ f xStar).range; let N := (fderiv ℝ f xStar).ker
    let H := fderiv ℝ (fderiv ℝ f) xStar
    ‖f x‖ ≤ max ‖fderiv ℝ f xStar‖ ((1 / 2 : ℝ) * ‖H‖ + (1 / 2 : ℝ) * L * r₁) *
      (‖R.starProjection e‖ + ‖e‖ ^ 2) ∧
    ‖R.starProjection (x + w - xStar)‖ ≤
      C_Rinv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * L * r₁ + M_Ω + M_ω) * ‖e‖ ^ 2 ∧
    ‖N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e‖ ≤
      (C_inv * ((1 / 2 : ℝ) * ‖H‖)) * ‖R.starProjection e‖ +
        C_inv * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
        (C_inv * (3 / 2 : ℝ)) * ‖N.starProjection ∘L Ω x‖ +
        (C_inv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω + 2 * L * r₁ + 2 * L)) * ‖e‖ ^ 2 := by
  set A := fderiv ℝ f xStar; set N := A.ker; set R := A.range; set H := fderiv ℝ (fderiv ℝ f) xStar
  let e := x - xStar; let t := ‖e‖
  have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have ht_r₁ : t ≤ r₁ := by rw [Metric.mem_ball, dist_eq_norm] at hx_ball; exact hx_ball.le
  have hrem_le := norm_taylorRemainder2_le_half_mul_cube hcd hL_nn hL hx_ball
  have hf'2_le := norm_fderiv_sub_fderiv_sub_fderiv_two_le hcd hL_nn hL hx_ball
  have hfx_Taylor : f x = A e + (1 / 2 : ℝ) • H e e + ContDiff.taylorRemainder2 f xStar e := by
    have h := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 f xStar e
    rw [show xStar + e = x from add_sub_cancel _ _, hf0, zero_add] at h; exact h
  have hfx_diff_le : ‖fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e‖ ≤ (3 / 2 : ℝ) * L * t ^ 3 := by
    have heq : fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e =
        (fderiv ℝ f x - A - H e) e - ContDiff.taylorRemainder2 f xStar e := by
      rw [hfx_Taylor]; simp only [sub_apply]; module
    rw [heq]
    exact ((norm_sub_le _ _).trans (add_le_add ((fderiv ℝ f x - A - H e).le_opNorm e |>.trans
      (mul_le_mul_of_nonneg_right hf'2_le ht_pos.le)) hrem_le)).trans_eq (by ring)
  have hH_ee : ‖(1 / 2 : ℝ) • H e e‖ ≤ (1 / 2 : ℝ) * ‖H‖ * t ^ 2 := by
    simpa [sq, mul_assoc] using norm_half_bilin_self_le H e e
  have hRes : ‖f x‖ ≤ max ‖A‖ ((1 / 2 : ℝ) * ‖H‖ + (1 / 2 : ℝ) * L * r₁) *
      (‖R.starProjection e‖ + t ^ 2) := by
    have hAe : A e = A (R.starProjection e) := (DFunLike.congr_fun hA_PR e).symm
    have ht3 : (1 / 2 : ℝ) * L * t ^ 3 ≤ (1 / 2 : ℝ) * L * r₁ * t ^ 2 := by
      calc (1 / 2 : ℝ) * L * t ^ 3 = (1 / 2 : ℝ) * L * t * t ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * L * r₁ * t ^ 2 := by gcongr
    have hraw : ‖f x‖ ≤ ‖A‖ * ‖R.starProjection e‖ +
        ((1 / 2 : ℝ) * ‖H‖ + (1 / 2 : ℝ) * L * r₁) * t ^ 2 := by
      calc ‖f x‖ = ‖A (R.starProjection e) + (1 / 2 : ℝ) • H e e +
            ContDiff.taylorRemainder2 f xStar e‖ := by rw [hfx_Taylor, hAe]
        _ ≤ ‖A‖ * ‖R.starProjection e‖ + (1 / 2 : ℝ) * ‖H‖ * t ^ 2 + (1 / 2 : ℝ) * L * t ^ 3 :=
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
              (add_le_add (add_le_add (A.le_opNorm _) hH_ee) hrem_le)
        _ ≤ _ := (add_le_add le_rfl ht3).trans_eq (by ring)
    simpa using hraw.trans
      (linear_comb_le_max_mul_add (norm_nonneg (R.starProjection e)) (sq_nonneg t))
  let w := pnmStep f (Ω x) (ω x) x; let e' := x + w - xStar
  have he' : e' = e + w := by dsimp [e', e]; abel
  let y_err := (fderiv ℝ f x + Ω x) e'
  have hy_err_eq : y_err = (fderiv ℝ f x e - f x) + Ω x e + ω x := by
    dsimp [y_err]; rw [he', map_add, fderiv_add_apply_pnmStep hOp_inv]
    simp only [add_apply]; module
  have hy_err_norm : ‖y_err‖ ≤ ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * L * r₁ + M_Ω + M_ω) * t ^ 2 := by
    have hL3 : (3 / 2 : ℝ) * L * t ^ 3 ≤ (3 / 2 : ℝ) * L * r₁ * t ^ 2 := by
      calc (3 / 2 : ℝ) * L * t ^ 3 = (3 / 2 : ℝ) * L * t * t ^ 2 := by ring
        _ ≤ (3 / 2 : ℝ) * L * r₁ * t ^ 2 := by gcongr
    have hfe : ‖fderiv ℝ f x e - f x‖ ≤ ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * L * r₁) * t ^ 2 := by
      rw [show fderiv ℝ f x e - f x = (1 / 2 : ℝ) • H e e +
        (fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e) by module]
      exact (norm_add_le _ _).trans ((add_le_add hH_ee (hfx_diff_le.trans hL3)).trans_eq (by ring))
    have hΩe : ‖Ω x e‖ ≤ M_Ω * t ^ 2 := (Ω x).le_opNorm e |>.trans
      ((mul_le_mul_of_nonneg_right hΩx ht_pos.le).trans_eq (by ring))
    exact (by rw [hy_err_eq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) :
      ‖y_err‖ ≤ _).trans ((add_le_add (add_le_add hfe hΩe) hωx).trans_eq (by ring))
  have hRange_step : ‖R.starProjection e'‖ ≤
      C_Rinv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * L * r₁ + M_Ω + M_ω) * t ^ 2 := by
    rw [show e' = (fderiv ℝ f x + Ω x).inverse y_err from (hOp_inv.inverse_apply_self e').symm]
    exact (hRinv y_err).trans
      ((mul_le_mul_of_nonneg_left hy_err_norm hC_Rinv_nn).trans_eq (by ring))
  let z := e' - (1 / 2 : ℝ) • N.starProjection e; let y_z := (fderiv ℝ f x + Ω x) z
  have hy_z_eq : y_z = (1 / 2 : ℝ) • H e (R.starProjection e) +
      Ω x (e - (1 / 2 : ℝ) • N.starProjection e) + ω x +
      ((fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e) -
        (1 / 2 : ℝ) • (fderiv ℝ f x - A - H e) (N.starProjection e)) := by
    have hANe : A (N.starProjection e) = 0 := DFunLike.congr_fun hA_PN e
    have he_sum : R.starProjection e + N.starProjection e = e := by
      simpa using DFunLike.congr_fun hPR_add_PN e
    have hH_split : H e (R.starProjection e) = H e e - H e (N.starProjection e) := by
      rw [← map_sub, show e - N.starProjection e = R.starProjection e from
        (eq_sub_of_add_eq he_sum).symm]
    dsimp [y_z, z]; rw [map_sub, show (fderiv ℝ f x + Ω x) e' = y_err from rfl, hy_err_eq, hH_split]
    simp only [add_apply, sub_apply, map_smul, map_sub, hANe, smul_sub, smul_add]; module
  have he_half : ‖e - (1 / 2 : ℝ) • N.starProjection e‖ ≤ (3 / 2 : ℝ) * t := by
    have hns : ‖(1 / 2 : ℝ) • N.starProjection e‖ ≤ (1 / 2 : ℝ) * t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (N.norm_starProjection_apply_le e) (by norm_num)
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hns).trans_eq (by ring))
  have hrem2 : ‖(1 / 2 : ℝ) • (fderiv ℝ f x - A - H e) (N.starProjection e)‖ ≤
      (1 / 2 : ℝ) * L * t ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hN_op := ((fderiv ℝ f x - A - H e).le_opNorm (N.starProjection e)).trans
      (mul_le_mul_of_nonneg_right hf'2_le (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hN_op.trans (mul_le_mul_of_nonneg_left
      (N.norm_starProjection_apply_le e) (by positivity))) (by norm_num)).trans_eq (by ring)
  have hR_yz : ‖R.starProjection y_z‖ ≤
      ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω + 2 * L * r₁) * t ^ 2 := by
    have hHeR : ‖(1 / 2 : ℝ) • H e (R.starProjection e)‖ ≤ (1 / 2 : ℝ) * ‖H‖ * t ^ 2 := by
      simpa [sq, mul_assoc] using (norm_half_bilin_self_le H e (R.starProjection e)).trans
        (mul_le_mul_of_nonneg_left (R.norm_starProjection_apply_le e) (by positivity))
    have hΩ_term : ‖Ω x (e - (1 / 2 : ℝ) • N.starProjection e)‖ ≤ (3 / 2 : ℝ) * M_Ω * t ^ 2 :=
      (Ω x).le_opNorm _ |>.trans ((mul_le_mul hΩx he_half (norm_nonneg _)
        (mul_nonneg hM_Ω_nn ht_pos.le)).trans_eq (by ring))
    have hL3 : 2 * L * t ^ 3 ≤ 2 * L * r₁ * t ^ 2 := by
      calc 2 * L * t ^ 3 = 2 * L * t * t ^ 2 := by ring
        _ ≤ 2 * L * r₁ * t ^ 2 := by gcongr
    have hy_norm : ‖y_z‖ ≤
        ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω) * t ^ 2 + 2 * L * t ^ 3 := by
      rw [hy_z_eq]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (norm_sub_le _ _))).trans
        ((add_le_add (add_le_add (add_le_add hHeR hΩ_term) hωx)
          (add_le_add hfx_diff_le hrem2)).trans_eq (by ring))
    exact (R.norm_starProjection_apply_le y_z).trans
      ((hy_norm.trans (add_le_add le_rfl hL3)).trans_eq (by ring))
  have hN_yz : t⁻¹ * ‖N.starProjection y_z‖ ≤ (1 / 2 : ℝ) * ‖H‖ * ‖R.starProjection e‖ +
      t⁻¹ * ‖N.starProjection (ω x)‖ + (3 / 2 : ℝ) * ‖N.starProjection ∘L Ω x‖ + 2 * L * t ^ 2 := by
    have hN_HeR := (N.norm_starProjection_apply_le _).trans
      (norm_half_bilin_self_le H e (R.starProjection e))
    have hN_Ω : ‖N.starProjection (Ω x (e - (1 / 2 : ℝ) • N.starProjection e))‖ ≤
        (3 / 2 : ℝ) * ‖N.starProjection ∘L Ω x‖ * t := by
      change ‖(N.starProjection ∘L Ω x) (e - (1 / 2 : ℝ) • N.starProjection e)‖ ≤ _
      exact (N.starProjection ∘L Ω x).le_opNorm _ |>.trans
        ((mul_le_mul_of_nonneg_left he_half (norm_nonneg _)).trans_eq (by ring))
    have hN_rem : ‖N.starProjection ((fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e) -
        (1 / 2 : ℝ) • (fderiv ℝ f x - A - H e) (N.starProjection e))‖ ≤ 2 * L * t ^ 3 :=
      (N.norm_starProjection_apply_le ((fderiv ℝ f x e - f x - (1 / 2 : ℝ) • H e e) -
        (1 / 2 : ℝ) • (fderiv ℝ f x - A - H e) (N.starProjection e))).trans
        ((norm_sub_le _ _).trans ((add_le_add hfx_diff_le hrem2).trans_eq (by ring)))
    have hN_raw : ‖N.starProjection y_z‖ ≤ (1 / 2 : ℝ) * ‖H‖ * t * ‖R.starProjection e‖ +
        (3 / 2 : ℝ) * ‖N.starProjection ∘L Ω x‖ * t + ‖N.starProjection (ω x)‖ + 2 * L * t ^ 3 := by
      rw [hy_z_eq, map_add, map_add, map_add]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
        (add_le_add (add_le_add (add_le_add (hN_HeR.trans_eq (by ring)) hN_Ω) le_rfl) hN_rem)
    exact (mul_le_mul_of_nonneg_left hN_raw (inv_nonneg.mpr ht_pos.le)).trans_eq
      (by field_simp [ht_pos.ne']; ring)
  have hNull_step : ‖N.starProjection e' - (1 / 2 : ℝ) • N.starProjection e‖ ≤
      (C_inv * ((1 / 2 : ℝ) * ‖H‖)) * ‖R.starProjection e‖ +
        C_inv * (t⁻¹ * ‖N.starProjection (ω x)‖) +
        (C_inv * (3 / 2 : ℝ)) * ‖N.starProjection ∘L Ω x‖ +
        (C_inv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω + 2 * L * r₁ + 2 * L)) * t ^ 2 := by
    have hz_eq : N.starProjection e' - (1 / 2 : ℝ) • N.starProjection e = N.starProjection z := by
      have hNN := Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem e)
      simp only [z, map_sub, map_smul, hNN]
    rw [hz_eq]
    refine (N.norm_starProjection_apply_le z).trans ?_
    rw [show z = (fderiv ℝ f x + Ω x).inverse y_z from (hOp_inv.inverse_apply_self z).symm]
    exact (hAniso y_z).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hR_yz hN_yz) hC_inv_nn).trans_eq (by ring))
  exact ⟨hRes, hRange_step, hNull_step⟩

/-- **Starlike-sector perturbed Newton bounds** (Izmailov--Kurennoy--Solodov), generalized to
asymptotic perturbation bounds within starlike sectors around `x*` along `v*`. -/
theorem exists_starlikeSector_isInvertible_and_pnm_bounds_within {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ) (hvnorm : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    (hΩ : ∃ εs > 0, ∃ δs > 0, Ω =O[𝓝[starlikeSector xStar vStar εs δs] xStar] fun x ↦ x - xStar)
    (hΩN : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeSector xStar vStar ε δ,
      ‖(fderiv ℝ f xStar).ker.starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖)
    (hω : ∃ εs > 0, ∃ δs > 0, ω =O[𝓝[starlikeSector xStar vStar εs δs] xStar]
      fun x ↦ ‖x - xStar‖ ^ 2) :
    ∃ εBar > 0, ∃ δBar > 0, ∃ C > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (starlikeSector xStar vStar εBar δBar).Nonempty ∧
      ∀ x ∈ starlikeSector xStar vStar εBar δBar,
        let e := x - xStar; let w := pnmStep f (Ω x) (ω x) x
        let R := (fderiv ℝ f xStar).range; let N := (fderiv ℝ f xStar).ker
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        (∀ y : E, ‖(fderiv ℝ f x + Ω x).inverse y‖ ≤
          C * (‖R.starProjection y‖ + ‖e‖⁻¹ * ‖N.starProjection y‖)) ∧
        (∀ y : E, ‖R.starProjection ((fderiv ℝ f x + Ω x).inverse y)‖ ≤ C * ‖y‖) ∧
        ‖f x‖ ≤ C * (‖R.starProjection e‖ + ‖e‖ ^ 2) ∧
        ‖R.starProjection (x + w - xStar)‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          C₁ * ‖R.starProjection e‖ + C₂ * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
            C₃ * ‖N.starProjection ∘L Ω x‖ + C₄ * ‖e‖ ^ 2 := by
  set H := fderiv ℝ (fderiv ℝ f) xStar
  obtain ⟨_, _, hPR_add_PN, _, _, _, hA_PN, _, hA_PR⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  obtain ⟨r₀, hr₀, L, hL_nn, hcd, hL⟩ := exists_ball_contDiffOn_and_bigO_bounds hf2 hf''
  obtain ⟨εΩ, hεΩ, δΩ, hδΩ, hΩ_within⟩ := hΩ
  obtain ⟨εω, hεω, δω, hδω, hω_within⟩ := hω
  obtain ⟨M_Ω₀, hM_Ω₀⟩ := hΩ_within.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM_Ω₀
  obtain ⟨rΩ, hrΩ, hrΩ_spec⟩ := hM_Ω₀
  obtain ⟨M_ω₀, hM_ω₀⟩ := hω_within.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM_ω₀
  obtain ⟨rω, hrω, hrω_spec⟩ := hM_ω₀
  let εs := min εΩ εω; have hεs : 0 < εs := lt_min hεΩ hεω
  let δs := min δΩ δω; have hδs : 0 < δs := lt_min hδΩ hδω
  let r₁ := min r₀ (min rΩ rω); have hr₁ : 0 < r₁ := lt_min hr₀ (lt_min hrΩ hrω)
  let M_Ω := max M_Ω₀ 0; let M_ω := max M_ω₀ 0
  have hcd₁ : ContDiffOn ℝ 2 f (Metric.ball xStar r₁) :=
    hcd.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hL₁ : ∀ z ∈ Metric.ball xStar r₁, ‖fderiv ℝ (fderiv ℝ f) z - H‖ ≤ L * ‖z - xStar‖ :=
    fun z hz ↦ hL z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hΩ₁ : ∀ x ∈ starlikeSector xStar vStar εs δs ∩ Metric.ball xStar r₁,
      ‖Ω x‖ ≤ M_Ω * ‖x - xStar‖ := fun x hx ↦ by
    have hball : dist x xStar < rΩ :=
      Metric.mem_ball.mp (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx.2)
    have hsec := starlikeSector_mono (min_le_left εΩ εω) (min_le_left δΩ δω) hx.1
    exact (hrΩ_spec hball hsec).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hω₁ : ∀ x ∈ starlikeSector xStar vStar εs δs ∩ Metric.ball xStar r₁,
      ‖ω x‖ ≤ M_ω * ‖x - xStar‖ ^ 2 := fun x hx ↦ by
    have hball : dist x xStar < rω := Metric.mem_ball.mp
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx.2)
    have hsec := starlikeSector_mono (min_le_right εΩ εω) (min_le_right δΩ δω) hx.1
    have h := hrω_spec hball hsec
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x - xStar‖)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨εBar, hεBar, δBar, hδBar, C_inv, hC_inv, C_Rinv, hC_Rinv,
      hε_le, hεs_le, hδs_le, hInv⟩ :=
    exists_starlikeSector_rescaled_invertible hRN htwo hεs hδs r₁ L M_Ω hr₁ hL_nn
      (le_max_right _ _) hcd₁ hL₁ hΩ₁ hΩN
  let C_Rstep := C_Rinv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * L * r₁ + M_Ω + M_ω)
  let C_res := max ‖fderiv ℝ f xStar‖ ((1 / 2 : ℝ) * ‖H‖ + (1 / 2 : ℝ) * L * r₁)
  let C := max (max C_inv C_Rinv) (max C_Rstep C_res) + 1
  let C₁ := C_inv * ((1 / 2 : ℝ) * ‖H‖) + 1; let C₂ := C_inv + 1
  let C₃ := C_inv * (3 / 2 : ℝ) + 1
  let C₄ := C_inv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω + 2 * L * r₁ + 2 * L) + 1
  refine ⟨εBar, hεBar, δBar, hδBar, C, by positivity, C₁, by positivity, C₂, by positivity,
    C₃, by positivity, C₄, by positivity, starlikeSector_nonempty hvnorm hεBar hδBar, fun x hx ↦ ?_⟩
  obtain ⟨hOp_inv, hAniso, hRinv⟩ := hInv x hx
  have hx_r₁ : x ∈ Metric.ball xStar r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hx.2.1.trans_le (hε_le.trans (min_le_left _ _))
  have hx_s : x ∈ starlikeSector xStar vStar εs δs := starlikeSector_mono hεs_le hδs_le hx
  obtain ⟨hRes, hRange_step, hNull_step⟩ := pnm_pointwise_step_bounds hf0 hL_nn
    (le_max_right _ _) hC_inv.le hC_Rinv.le hcd₁ hL₁ hx.1 hx_r₁
    (hΩ₁ x ⟨hx_s, hx_r₁⟩) (hω₁ x ⟨hx_s, hx_r₁⟩) hOp_inv hAniso hRinv
    hPR_add_PN hA_PN hA_PR
  have hC1 : C_inv ≤ C :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hC2 : C_Rinv ≤ C :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hC3 : C_Rstep ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hC4 : C_res ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨hOp_inv, fun y ↦ (hAniso y).trans (mul_le_mul_of_nonneg_right hC1 (by positivity)),
    fun y ↦ (hRinv y).trans (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _)),
    hRes.trans (mul_le_mul_of_nonneg_right hC4 (by positivity)),
    hRange_step.trans (mul_le_mul_of_nonneg_right hC3 (sq_nonneg _)), ?_⟩
  have hc1 : C_inv * ((1 / 2 : ℝ) * ‖H‖) ≤ C₁ := le_add_of_nonneg_right zero_le_one
  have hc2 : C_inv ≤ C₂ := le_add_of_nonneg_right zero_le_one
  have hc3 : C_inv * (3 / 2 : ℝ) ≤ C₃ := le_add_of_nonneg_right zero_le_one
  have hc4 : C_inv * ((1 / 2 : ℝ) * ‖H‖ + (3 / 2 : ℝ) * M_Ω + M_ω + 2 * L * r₁ + 2 * L) ≤ C₄ :=
    le_add_of_nonneg_right zero_le_one
  exact hNull_step.trans (by gcongr)

/-- **Starlike-sector perturbed Newton bounds** (Izmailov--Kurennoy--Solodov) under
full-neighborhood asymptotic perturbation hypotheses around `x*` along `v*`. -/
theorem exists_starlikeSector_isInvertible_and_pnm_bounds {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ) (hvnorm : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar)
    (hΩN : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeSector xStar vStar ε δ,
      ‖(fderiv ℝ f xStar).ker.starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖)
    (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2) :
    ∃ εBar > 0, ∃ δBar > 0, ∃ C > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (starlikeSector xStar vStar εBar δBar).Nonempty ∧
      ∀ x ∈ starlikeSector xStar vStar εBar δBar,
        let e := x - xStar; let w := pnmStep f (Ω x) (ω x) x
        let R := (fderiv ℝ f xStar).range; let N := (fderiv ℝ f xStar).ker
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        (∀ y : E, ‖(fderiv ℝ f x + Ω x).inverse y‖ ≤
          C * (‖R.starProjection y‖ + ‖e‖⁻¹ * ‖N.starProjection y‖)) ∧
        (∀ y : E, ‖R.starProjection ((fderiv ℝ f x + Ω x).inverse y)‖ ≤ C * ‖y‖) ∧
        ‖f x‖ ≤ C * (‖R.starProjection e‖ + ‖e‖ ^ 2) ∧
        ‖R.starProjection (x + w - xStar)‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          C₁ * ‖R.starProjection e‖ + C₂ * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
            C₃ * ‖N.starProjection ∘L Ω x‖ + C₄ * ‖e‖ ^ 2 :=
  exists_starlikeSector_isInvertible_and_pnm_bounds_within hf0 hf2 hf'' hRN hvnorm htwo
    ⟨1, one_pos, 1, one_pos, hΩ.mono nhdsWithin_le_nhds⟩ hΩN
    ⟨1, one_pos, 1, one_pos, hω.mono nhdsWithin_le_nhds⟩

/-- **Jacobian transpose-inverse and residual estimates** at a $2$-regular zero. -/
theorem exists_starlikeSector_isInvertible_fderiv_and_adjoint_inverse_bounds
    {f : E → E} {xStar vStar : E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ) (hvnorm : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar) :
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ x ∈ starlikeSector xStar vStar ε₀ δ₀,
      let e := x - xStar; let R := (fderiv ℝ f xStar).range; let N := (fderiv ℝ f xStar).ker
      (fderiv ℝ f x).IsInvertible ∧ (fderiv ℝ f x).adjoint.IsInvertible ∧
      (∀ y : E, ‖(fderiv ℝ f x).inverse y‖ ≤
        C * (‖R.starProjection y‖ + ‖e‖⁻¹ * ‖N.starProjection y‖)) ∧
      ‖N.starProjection ∘L (fderiv ℝ f x).adjoint.inverse‖ ≤ C * ‖e‖⁻¹ ∧
      ‖(fderiv ℝ f x).adjoint.inverse‖ ≤ C * ‖e‖⁻¹ ∧
      ‖f x‖ ≤ C * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, C₀, _, _, _, _, _, _, _, _, _, -, hspec⟩ :=
    exists_starlikeSector_isInvertible_and_pnm_bounds hf0 hf2 hf'' hRN hvnorm htwo
      (Asymptotics.isBigO_zero _ _) (fun Δ hΔ ↦ ⟨1, one_pos, 1, one_pos, fun x _ ↦ by
        simp [mul_nonneg hΔ.le (norm_nonneg (x - xStar))]⟩) (Asymptotics.isBigO_zero _ _)
  let N := (fderiv ℝ f xStar).ker; let R := (fderiv ℝ f xStar).range
  obtain ⟨_, _, _, hPR_PN, _, _, _, _, _⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  let C := C₀ * (ε₀ + 1) + 1
  have hC0_le : C₀ ≤ C := by dsimp [C]; nlinarith
  refine ⟨ε₀, hε₀, δ₀, hδ₀, C, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hinv, hAniso, _, hRes, _, _⟩ := hspec x hx
  simp only [add_zero] at hinv hAniso
  have hadj_inverse : (fderiv ℝ f x).adjoint.inverse = (fderiv ℝ f x).inverse.adjoint := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.ringInverse_adjoint]
  have ht_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have hPN_adj : ‖N.starProjection ∘L (fderiv ℝ f x).adjoint.inverse‖ ≤ C * ‖x - xStar‖⁻¹ := by
    have hadj_comp : (N.starProjection ∘L (fderiv ℝ f x).adjoint.inverse).adjoint =
        (fderiv ℝ f x).inverse ∘L N.starProjection := by
      rw [hadj_inverse, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_starProjection N).star_eq]
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, hadj_comp]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hPR_N : R.starProjection (N.starProjection y) = 0 := DFunLike.congr_fun hPR_PN y
    have hNN : ‖N.starProjection (N.starProjection y)‖ ≤ ‖y‖ :=
      (N.norm_starProjection_apply_le _).trans (N.norm_starProjection_apply_le y)
    calc ‖(fderiv ℝ f x).inverse (N.starProjection y)‖
        ≤ C₀ * (0 + ‖x - xStar‖⁻¹ * ‖y‖) :=
          (hAniso (N.starProjection y)).trans (by rw [hPR_N, norm_zero]; gcongr)
      _ = C₀ * ‖x - xStar‖⁻¹ * ‖y‖ := by ring
      _ ≤ C * ‖x - xStar‖⁻¹ * ‖y‖ := by gcongr
  have hfull_adj : ‖(fderiv ℝ f x).adjoint.inverse‖ ≤ C * ‖x - xStar‖⁻¹ := by
    rw [hadj_inverse, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have h1 : (1 : ℝ) ≤ ε₀ * ‖x - xStar‖⁻¹ :=
      (le_mul_inv_iff₀ ht_pos).mpr (by simpa using hx.2.1.le)
    have h1y : ‖y‖ ≤ ε₀ * ‖x - xStar‖⁻¹ * ‖y‖ :=
      ((one_mul ‖y‖).symm.le).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg y))
    calc ‖(fderiv ℝ f x).inverse y‖
        ≤ C₀ * (‖R.starProjection y‖ + ‖x - xStar‖⁻¹ * ‖N.starProjection y‖) := hAniso y
      _ ≤ C₀ * (‖y‖ + ‖x - xStar‖⁻¹ * ‖y‖) := by
          gcongr
          · exact R.norm_starProjection_apply_le y
          · exact N.norm_starProjection_apply_le y
      _ ≤ C₀ * (ε₀ * ‖x - xStar‖⁻¹ * ‖y‖ + ‖x - xStar‖⁻¹ * ‖y‖) := by gcongr
      _ = C₀ * (ε₀ + 1) * ‖x - xStar‖⁻¹ * ‖y‖ := by ring
      _ ≤ C * ‖x - xStar‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg y)
  refine ⟨hinv, hinv.adjoint, fun y ↦ (hAniso y).trans (mul_le_mul_of_nonneg_right hC0_le
    (by positivity)), hPN_adj, hfull_adj, hRes.trans (mul_le_mul_of_nonneg_right hC0_le
      (by positivity))⟩

end LemmaOne

end TwoRegularity

end
