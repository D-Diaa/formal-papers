/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceChart

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCampanato
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCubic
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceLinearized
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceSchauder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Interior Regularity Bootstrap for Gradient-Dependent Riemannian `p`-Laplace Equations

Establishes interior `C^{1,α}`, `C^2`, and `C^3` regularity and the pointwise `p`-Laplace--Beltrami
identity at noncritical points for `C^1` weak solutions of `-Δ_p v = F(v, ‖∇v‖)` (`1 < p`) on an
open subset `Ω` of a boundaryless smooth Riemannian manifold.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.`
  `exists_chart_contDiffOn_one_holder_grad_of_isWeakPLaplaceGradSolOn`: local
  `C^{1,α}` gradient Hölder regularity around any `x₀ ∈ Ω` where `Function.uncurry F` is
  continuous at `(v x₀, ‖mgradient I v x₀‖)`.
* `PaperLib.Analysis.NonlinearPotentialPDE.`
  `contMDiffAt_two_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceGradSolOn`: interior `C^2`
  regularity and pointwise identity `pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖`
  at noncritical points where `Function.uncurry F` is `C^1`.
* `PaperLib.Analysis.NonlinearPotentialPDE.`
  `contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceGradSolOn`: interior `C^3`
  regularity and pointwise `p`-Laplace--Beltrami identity at noncritical points where
  `Function.uncurry F` is `C^2`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti TauCeti.Manifold

/-! ### 1. Hölder and `C^{1,β}` Composition Helpers -/

section HolderAndC1H

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ProperSpace E₀]

private lemma exists_lip_of_c1_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : E₀} {r R : ℝ} (hrR : r < R) {f : E₀ → F} (hf : ContDiffOn ℝ 1 f (ball x₀ R)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ L) ∧
      (∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hrR))
  have hdb : ∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ max L₀ 0 := fun x hx ↦
    (hL₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  exact ⟨max L₀ 0, le_max_right _ _, hdb, fun x hx y hy ↦ (convex_ball x₀
    r).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hf.differentiableOn one_ne_zero z
      (ball_subset_ball hrR.le hz)).differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball hrR.le hz))) hdb hy hx⟩

private lemma c1_props_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : E₀} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {β : ℝ≥0} (hβ1 : β ≤ 1) {f : E₀ → F}
    (hf : ContDiffOn ℝ 1 f (ball x₀ R)) : (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball x₀ r, ‖f x‖ ≤ M) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ L) ∧
    (∃ K : ℝ≥0, HolderOnWith K β f (ball x₀ r)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball hrR))
  obtain ⟨L, hL0, hdb, hLip⟩ := exists_lip_of_c1_ball hrR hf
  have hLipOn : LipschitzOnWith L.toNNReal f (ball x₀ r) := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal L hL0, ← ENNReal.ofReal_mul hL0]
    exact ENNReal.ofReal_le_ofReal (hLip x hx y hy)
  have hD : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, edist x y ≤ ((2 * r).toNNReal : ℝ≥0) :=
    fun x hx y hy ↦ by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith)]
      exact ENNReal.ofReal_le_ofReal
        (by linarith [dist_triangle x x₀ y, mem_ball.mp hx, mem_ball.mp hy, dist_comm x₀ y])
  exact ⟨⟨max M₀ 0, le_max_right _ _, fun x hx ↦ (hM₀ x (ball_subset_closedBall hx)).trans
    (le_max_left _ _)⟩, ⟨L, hL0, hdb⟩, ⟨_, hLipOn.holderOnWith.of_le hD hβ1⟩⟩

private lemma holderOnWith_of_norm_sub_le {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] {S : Set X} {β : ℝ≥0} {C : ℝ} (hC : 0 ≤ C) {f : X → F}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * dist x y ^ (β : ℝ)) :
    HolderOnWith C.toNNReal β f S := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hf x hx y hy)

private lemma norm_sub_le_of_holderOnWith {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] {S : Set X} {K β : ℝ≥0} {f : X → F} (hf : HolderOnWith K β f S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : ‖f x - f y‖ ≤ (K : ℝ) * dist x y ^ (β : ℝ) := by
  simpa only [dist_eq_norm] using hf.dist_le_of_le hx hy le_rfl

private lemma exists_holderOnWith_bilinear {X F₁ F₂ F₃ : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {S : Set X} {β K₁ K₂ : ℝ≥0} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f₁ : X → F₁} {f₂ : X → F₂}
    (hb₁ : ∀ x ∈ S, ‖f₁ x‖ ≤ M₁) (hb₂ : ∀ x ∈ S, ‖f₂ x‖ ≤ M₂) (hh₁ : HolderOnWith K₁ β f₁ S)
    (hh₂ : HolderOnWith K₂ β f₂ S) : ∃ K : ℝ≥0, HolderOnWith K β (fun x ↦ B (f₁ x) (f₂ x)) S :=
  ⟨(‖B‖ * ((K₁ : ℝ) * M₂ + M₁ * K₂)).toNNReal,
    holderOnWith_of_norm_sub_le (C := ‖B‖ * ((K₁ : ℝ) * M₂ + M₁ * K₂)) (by positivity)
      fun x hx y hy ↦ by
        rw [show B (f₁ x) (f₂ x) - B (f₁ y) (f₂ y) =
            B (f₁ x - f₁ y) (f₂ x) + B (f₁ y) (f₂ x - f₂ y)
          from by simp only [map_sub, sub_apply]; abel]
        have ht₁ : ‖B (f₁ x - f₁ y) (f₂ x)‖ ≤
            ‖B‖ * ((K₁ : ℝ) * M₂ * dist x y ^ (β : ℝ)) := by
          have hmul := mul_le_mul (norm_sub_le_of_holderOnWith hh₁ hx hy) (hb₂ x hx)
            (norm_nonneg _) (by positivity)
          exact ((B.le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)).trans
            (mul_le_mul_of_nonneg_left (hmul.trans_eq (by ring)) (norm_nonneg B))
        have ht₂ : ‖B (f₁ y) (f₂ x - f₂ y)‖ ≤
            ‖B‖ * (M₁ * (K₂ : ℝ) * dist x y ^ (β : ℝ)) := by
          have hmul := mul_le_mul (hb₁ y hy) (norm_sub_le_of_holderOnWith hh₂ hx hy)
            (norm_nonneg _) hM₁
          exact ((B.le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)).trans
            (mul_le_mul_of_nonneg_left (hmul.trans_eq (by ring)) (norm_nonneg B))
        exact ((norm_add_le _ _).trans (add_le_add ht₁ ht₂)).trans_eq (by ring)⟩

private lemma abs_sqrt_sub_le_of_pos {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ (2 * Real.sqrt a)⁻¹ * |u - v| := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc |Real.sqrt u - Real.sqrt v| * (2 * Real.sqrt a)
      ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) := mul_le_mul_of_nonneg_left
        (by linarith [Real.sqrt_le_sqrt hu, Real.sqrt_le_sqrt hv]) (abs_nonneg _)
    _ = |u - v| := by
        rw [← abs_of_pos (by linarith [Real.sqrt_le_sqrt hu, Real.sqrt_le_sqrt hv] :
          0 < Real.sqrt u + Real.sqrt v), ← abs_mul]
        congr 1; nlinarith [Real.sq_sqrt (ha.trans_le hu).le, Real.sq_sqrt (ha.trans_le hv).le]

private lemma exists_holderOnWith_fderiv_bilinear {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] {x₀ : E₀} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {β : ℝ≥0} (hβ1 : β ≤ 1)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f₁ : E₀ → F₁} {f₂ : E₀ → F₂} {Kd₁ Kd₂ : ℝ≥0}
    (hf₁ : ContDiffOn ℝ 1 f₁ (ball x₀ R)) (hf₂ : ContDiffOn ℝ 1 f₂ (ball x₀ R))
    (hfd₁ : HolderOnWith Kd₁ β (fderiv ℝ f₁) (ball x₀ r))
    (hfd₂ : HolderOnWith Kd₂ β (fderiv ℝ f₂) (ball x₀ r)) :
    ∃ Kd : ℝ≥0, HolderOnWith Kd β (fderiv ℝ (fun x ↦ B (f₁ x) (f₂ x))) (ball x₀ r) := by
  obtain ⟨⟨M₁, hM₁0, hM₁⟩, ⟨L₁, hL₁0, hL₁⟩, ⟨K₁, hK₁⟩⟩ := c1_props_of_contDiffOn hr hrR hβ1 hf₁
  obtain ⟨⟨M₂, hM₂0, hM₂⟩, ⟨L₂, hL₂0, hL₂⟩, ⟨K₂, hK₂⟩⟩ := c1_props_of_contDiffOn hr hrR hβ1 hf₂
  let B₁ := (ContinuousLinearMap.compL ℝ E₀ F₂ F₃).comp B
  let B₂ := (ContinuousLinearMap.compL ℝ E₀ F₁ F₃).comp B.flip
  obtain ⟨KdA, hKdA⟩ := exists_holderOnWith_bilinear hM₁0 hL₂0 B₁ hM₁ hL₂ hK₁ hfd₂
  obtain ⟨KdB, hKdB⟩ := exists_holderOnWith_bilinear hM₂0 hL₁0 B₂ hM₂ hL₁ hK₂ hfd₁
  have hfd : ∀ x ∈ ball x₀ r, fderiv ℝ (fun y ↦ B (f₁ y) (f₂ y)) x =
      B₁ (f₁ x) (fderiv ℝ f₂ x) + B₂ (f₂ x) (fderiv ℝ f₁ x) := fun x hx ↦ by
    have hxR := ball_subset_ball hrR.le hx
    have hc : HasFDerivAt (fun y ↦ (B ∘ f₁) y (f₂ y))
        (B₁ (f₁ x) (fderiv ℝ f₂ x) + B₂ (f₂ x) (fderiv ℝ f₁ x)) x := by
      convert (B.hasFDerivAt.comp x ((hf₁.differentiableOn one_ne_zero x hxR).differentiableAt
        (isOpen_ball.mem_nhds hxR)).hasFDerivAt).clm_apply ((hf₂.differentiableOn one_ne_zero x
          hxR).differentiableAt (isOpen_ball.mem_nhds hxR)).hasFDerivAt using 1
      ext w; simp [B₁, B₂]
    exact hc.fderiv
  exact ⟨((KdA : ℝ) + KdB).toNNReal, holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦
    by
      rw [hfd x hx, hfd y hy, show (B₁ (f₁ x) (fderiv ℝ f₂ x) + B₂ (f₂ x) (fderiv ℝ f₁ x)) -
        (B₁ (f₁ y) (fderiv ℝ f₂ y) + B₂ (f₂ y) (fderiv ℝ f₁ y)) = (B₁ (f₁ x) (fderiv ℝ f₂ x) -
          B₁ (f₁ y) (fderiv ℝ f₂ y)) + (B₂ (f₂ x) (fderiv ℝ f₁ x) - B₂ (f₂ y) (fderiv ℝ f₁ y))
        by abel]
      exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le_of_holderOnWith hKdA hx hy)
        (norm_sub_le_of_holderOnWith hKdB hx hy))).trans_eq (by ring)⟩

private lemma exists_holderOnWith_fderiv_sqrt {x₀ : E₀} {r R a : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : 0 < a) {β : ℝ≥0} (hβ1 : β ≤ 1) {q : E₀ → ℝ} {Kdq : ℝ≥0}
    (hq : ContDiffOn ℝ 1 q (ball x₀ R)) (hqa : ∀ x ∈ ball x₀ r, a ≤ q x)
    (hfdq : HolderOnWith Kdq β (fderiv ℝ q) (ball x₀ r)) :
    ∃ Kd : ℝ≥0, HolderOnWith Kd β (fderiv ℝ (fun x ↦ Real.sqrt (q x))) (ball x₀ r) := by
  obtain ⟨-, ⟨L_q, hLq0, hLq⟩, ⟨K_q, hKq⟩⟩ := c1_props_of_contDiffOn hr hrR hβ1 hq
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let c : E₀ → ℝ := fun x ↦ 1 / (2 * Real.sqrt (q x))
  have hc_bnd : ∀ x ∈ ball x₀ r, ‖c x‖ ≤ (2 * Real.sqrt a)⁻¹ := fun x hx ↦ by
    have hqx := ha.trans_le (hqa x hx); have h1 := Real.sqrt_le_sqrt (hqa x hx)
    dsimp only [c]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
      inv_le_inv₀ (by positivity) (by positivity)]; linarith
  have hc_hold : HolderOnWith ((4 * a * Real.sqrt a)⁻¹ * K_q).toNNReal β c (ball x₀ r) :=
    holderOnWith_of_norm_sub_le (C := (4 * a * Real.sqrt a)⁻¹ * K_q) (by positivity)
      fun x hx y hy ↦ by
        have hqx := ha.trans_le (hqa x hx); have hqy := ha.trans_le (hqa y hy)
        have hsx := Real.sqrt_le_sqrt (hqa x hx); have hsy := Real.sqrt_le_sqrt (hqa y hy)
        have h1 := norm_sub_le_of_holderOnWith hKq hx hy; rw [Real.norm_eq_abs] at h1 ⊢
        have hpos_den : 0 < 2 * Real.sqrt (q x) * Real.sqrt (q y) :=
          mul_pos (mul_pos two_pos (hsa.trans_le hsx)) (hsa.trans_le hsy)
        rw [show c x - c y = (Real.sqrt (q y) - Real.sqrt (q x)) / (2 * Real.sqrt (q x) *
            Real.sqrt (q y)) by dsimp only [c]; field_simp [(hsa.trans_le hsx).ne',
              (hsa.trans_le hsy).ne'], abs_div, abs_sub_comm, abs_of_pos hpos_den]
        have hden : 2 * a ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
          have hmul := mul_le_mul hsx hsy hsa.le (by positivity)
          rw [Real.mul_self_sqrt ha.le] at hmul
          linarith
        exact (div_le_div₀ (by positivity) (abs_sqrt_sub_le_of_pos ha (hqa x hx) (hqa y hy))
          (by positivity) hden).trans
          ((by ring : ((2 * Real.sqrt a)⁻¹ * |q x - q y|) / (2 * a) =
            (4 * a * Real.sqrt a)⁻¹ * |q x - q y|).le.trans
            ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)))
  obtain ⟨Kd, hKd⟩ := exists_holderOnWith_bilinear (by positivity) hLq0
    (ContinuousLinearMap.lsmul ℝ ℝ) hc_bnd hLq hc_hold hfdq
  exact ⟨Kd, fun x hx y hy ↦ by
    have hfd : ∀ z ∈ ball x₀ r, fderiv ℝ (fun w ↦ Real.sqrt (q w)) z = c z • fderiv ℝ q z :=
      fun z hz ↦ (((hq.differentiableOn one_ne_zero z
        (ball_subset_ball hrR.le hz)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))).hasFDerivAt.sqrt
            (ha.trans_le (hqa z hz)).ne').fderiv
    simpa only [ContinuousLinearMap.lsmul_apply, hfd x hx, hfd y hy] using hKd x hx y hy⟩

private lemma exists_holderOnWith_fderiv_comp_c2 {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [ProperSpace Z] {x₀ : E₀} {r R δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hδ : 0 < δ) {β KdΦ : ℝ≥0} (hβ1 : β ≤ 1) {z₀ : Z} {Φ : E₀ → Z} {g : Z → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (ball x₀ R)) (hfdΦ : HolderOnWith KdΦ β (fderiv ℝ Φ) (ball x₀ r))
    (hg : ContDiffOn ℝ 2 g (ball z₀ δ)) (hΦ_map : ∀ x ∈ ball x₀ r, Φ x ∈ ball z₀ (δ / 2)) :
    ∃ Kd : ℝ≥0, HolderOnWith Kd β (fderiv ℝ (g ∘ Φ)) (ball x₀ r) := by
  obtain ⟨-, ⟨L_Φ, hLΦ0, hLΦ⟩, ⟨K_Φ, hKΦ⟩⟩ := c1_props_of_contDiffOn hr hrR hβ1 hΦ
  have hg1 : ContDiffOn ℝ 1 g (ball z₀ δ) := hg.of_le (by norm_num)
  obtain ⟨L_g, hLg0, hg_db, -⟩ := exists_lip_of_c1_ball (half_lt_self hδ) hg1
  obtain ⟨L_dg, hLdg0, -, hdg_lip⟩ := exists_lip_of_c1_ball (half_lt_self hδ)
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hg)).2.2
  obtain ⟨Kd, hKd⟩ := exists_holderOnWith_bilinear hLg0 hLΦ0 (ContinuousLinearMap.compL ℝ E₀ Z ℝ)
    (fun x hx ↦ hg_db (Φ x) (hΦ_map x hx)) hLΦ
    (holderOnWith_of_norm_sub_le (C := L_dg * K_Φ) (by positivity) fun x hx y hy ↦
      (hdg_lip (Φ x) (hΦ_map x hx) (Φ y) (hΦ_map y hy)).trans
        ((mul_le_mul_of_nonneg_left (norm_sub_le_of_holderOnWith hKΦ hx hy) hLdg0).trans_eq
          (by ring))) hfdΦ
  exact ⟨Kd, fun x hx y hy ↦ by
    have hfd : ∀ z ∈ ball x₀ r, fderiv ℝ (g ∘ Φ) z = (fderiv ℝ g (Φ z)).comp (fderiv ℝ Φ z) :=
      fun z hz ↦ by
        have hzR := ball_subset_ball hrR.le hz
        have hsub := ball_subset_ball (by linarith : δ / 2 ≤ δ) (hΦ_map z hz)
        exact (((hg1.differentiableOn one_ne_zero (Φ z) hsub).differentiableAt
          (isOpen_ball.mem_nhds hsub)).hasFDerivAt.comp z
          ((hΦ.differentiableOn one_ne_zero z hzR).differentiableAt
            (isOpen_ball.mem_nhds hzR)).hasFDerivAt).fderiv
    simpa only [ContinuousLinearMap.compL_apply, hfd x hx, hfd y hy] using hKd x hx y hy⟩

private lemma holderOnWith_fderiv_of_c2_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : E₀} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {β : ℝ≥0} (hβ1 : β ≤ 1)
    {f : E₀ → F} (hf : ContDiffOn ℝ 2 f (ball x₀ R)) :
    ∃ K : ℝ≥0, HolderOnWith K β (fderiv ℝ f) (ball x₀ r) :=
  (c1_props_of_contDiffOn hr hrR hβ1 <| ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1)
    isOpen_ball).mp (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf)).2.2).2.2

end HolderAndC1H

/-! ### 2. Interior `C^{1,α}`, `C^2`, and `C^3` Regularity Bootstrap -/

section Regularity

private lemma finrank_pos_of_tangent_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x₀ : M} {w : TangentSpace I x₀}
    (hw : w ≠ 0) : ∃ m : ℕ, Module.finrank ℝ E = m + 1 :=
  Nat.exists_eq_succ_of_ne_zero fun h0 ↦
    hw (@Subsingleton.elim _ (Module.finrank_zero_iff.mp h0) _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]

local instance instManifoldOne_PLapBoot : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)

local instance instManifoldTwo_PLapBoot : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)

local instance instContRiem_PLapBoot :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

private lemma exists_coord_c1alpha {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (hp : 1 < p)
    {F : ℝ → ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hv : IsWeakPLaplaceGradSolOn I p F Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω)
    (hF : ContinuousAt (Function.uncurry F) (v x₀, ‖mgradient I v x₀‖)) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (R₀ r_c α m_ρ M_ρ m_G M_G : ℝ) (K : ℝ≥0)
      (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (G : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))),
      let y₀ := e (extChartAt I x₀ x₀)
      let vE := fun y ↦ v ((extChartAt I x₀).symm (e.symm y))
      0 < R₀ ∧ 0 < r_c ∧ r_c ≤ R₀ / 4 ∧ 0 < α ∧ α < 1 ∧ 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧
      m_G ≤ M_G ∧ closedBall y₀ R₀ ⊆ e '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall y₀ R₀, (extChartAt I x₀).symm (e.symm y) ∈ Ω) ∧
      ContDiffOn ℝ ∞ ρ (ball y₀ R₀) ∧ ContDiffOn ℝ ∞ G (ball y₀ R₀) ∧
      (∀ y ∈ ball y₀ R₀, (G y).toLinearMap.IsSymmetric) ∧
      (∀ y ∈ closedBall y₀ R₀, m_ρ ≤ ρ y ∧ ρ y ≤ M_ρ) ∧
      (∀ y ∈ closedBall y₀ R₀, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧
        ⟪G y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧ ContDiffOn ℝ 1 vE (ball y₀ R₀) ∧
      (∀ y ∈ ball y₀ R₀, ‖mgradient I v ((extChartAt I x₀).symm (e.symm y))‖ =
        Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ) ∧
      (∀ y ∈ ball y₀ R₀, mgradient I v ((extChartAt I x₀).symm (e.symm y)) = 0 ↔ ∇ vE y = 0) ∧
      (∀ y ∈ ball y₀ R₀, ContDiffAt ℝ 2 vE y →
        mgradient I v ((extChartAt I x₀).symm (e.symm y)) ≠ 0 →
        ∑ i : Fin (m + 1),
          fderiv ℝ (fun z ↦ ⟪ρ z • TauCeti.PDE.metricPLaplaceVec p (G z) (∇ vE z),
            EuclideanSpace.single i 1⟫_ℝ) y (EuclideanSpace.single i 1) =
          ρ y * pLaplaceBeltrami I p v ((extChartAt I x₀).symm (e.symm y))) ∧
      HolderOnWith K (Real.toNNReal α) (∇ vE) (ball y₀ r_c) ∧ ∀ {r : ℝ}, r ≤ R₀ →
        ∀ ψ : 𝓓(⟨ball y₀ r, isOpen_ball⟩, ℝ),
          ∫ y in ball y₀ r, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
              ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
            ∫ y in ball y₀ r, (ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)) * ψ y := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨e, R₀, ρ, G, hR₀, hcb_tgt, hcb_Ω, hρ_cd, hG_cd, hG_sym,
    ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩,
    hvE_cd, hnorm_eq, hzero_iff, hdiv_bridge, hweak⟩ :=
    exists_chart_weakMetricPLaplace_of_isWeakPLaplaceGradSolOn I hm hΩ hv hx₀
  let φ := extChartAt I x₀; let y₀ := e (φ x₀)
  let vE := fun y ↦ v (φ.symm (e.symm y))
  have hρ_cd1 := hρ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hG_cd1 := hG_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hgvE_cont : ContinuousOn (∇ vE) (ball y₀ R₀) := (InnerProductSpace.toDual ℝ
    _).symm.continuous.comp_continuousOn (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ :=
    fun y ↦ (vE y, Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)
  have hpt_y₀ : φ.symm (e.symm y₀) = x₀ := by
    dsimp only [y₀]; rw [e.symm_apply_apply, φ.left_inv (mem_extChartAt_source x₀)]
  have hΦ_y₀ : Φ y₀ = (v x₀, ‖mgradient I v x₀‖) := by
    dsimp only [Φ, vE]; rw [← hnorm_eq y₀ (mem_ball_self hR₀), hpt_y₀]
  obtain ⟨δ, hδ, hδ_bnd⟩ := Metric.mem_nhds_iff.mp <| ((hΦ_y₀ ▸ hF).comp
    ((hvE_cd.continuousOn.prodMk (((hG_cd1.continuousOn.clm_apply hgvE_cont).inner
      hgvE_cont).sqrt)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀)))).eventually
    (Metric.ball_mem_nhds _ zero_lt_one)
  let R₁ := min (R₀ / 4) (δ / 2); let R := 2 * R₁
  have hR₁ : 0 < R₁ := lt_min (by positivity) (half_pos hδ)
  have hR_le_half : R ≤ R₀ / 2 := by dsimp only [R, R₁]; linarith [min_le_left (R₀ / 4) (δ / 2)]
  have hR_lt : R < R₀ := hR_le_half.trans_lt (half_lt_self hR₀)
  have hR_le_δ : R ≤ δ := by dsimp only [R, R₁]; linarith [min_le_right (R₀ / 4) (δ / 2)]
  obtain ⟨L_ρ, hLρ, -, hρ_l⟩ := exists_lip_of_c1_ball (half_lt_self hR₀) hρ_cd1
  obtain ⟨L_G, hLG, -, hG_l⟩ := exists_lip_of_c1_ball (half_lt_self hR₀) hG_cd1
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)
  let M_f : ℝ := M_ρ * (|Function.uncurry F (Φ y₀)| + 1)
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ; have hMf0 : 0 ≤ M_f := mul_nonneg hMρ0 (by positivity)
  have hf_bnd : ∀ y ∈ ball y₀ R, |f y| ≤ M_f := fun y hy ↦ by
    have h1 := mem_ball.mp (hδ_bnd (ball_subset_ball hR_le_δ hy)); rw [Real.dist_eq] at h1
    dsimp only [Function.comp_apply] at h1
    have htri := abs_sub_abs_le_abs_sub (Function.uncurry F (Φ y)) (Function.uncurry F (Φ y₀))
    change |Function.uncurry F (Φ y)| - |Function.uncurry F (Φ y₀)| ≤ _ at htri
    have hρy := hρ_b y (ball_subset_closedBall (ball_subset_ball hR_lt.le hy))
    dsimp only [f, M_f]; rw [abs_mul, abs_of_pos (hmρ.trans_le hρy.1)]
    exact mul_le_mul hρy.2 (by change |Function.uncurry F (Φ y)| ≤ _; linarith)
      (abs_nonneg _) hMρ0
  have hR₁_sub_R : ball y₀ R₁ ⊆ ball y₀ R := ball_subset_ball (by dsimp only [R]; linarith)
  have hR_sub_R₀2 : ball y₀ R ⊆ ball y₀ (R₀ / 2) := ball_subset_ball hR_le_half
  let b : ContDiffBump y₀ := ⟨R₁, 3 * R₁ / 2, hR₁, by linarith⟩
  let bTest : 𝓓(⟨ball y₀ R, isOpen_ball⟩, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [b, R]; linarith)⟩
  have hInt : IntegrableOn (fun y ↦ f y * (bTest : _ → ℝ) y) (ball y₀ R) volume := by
    dsimp only [f, vE, φ, y₀]; exact (hweak hR_lt.le bTest).2.1
  have hf_aesm : AEStronglyMeasurable f (volume.restrict (ball y₀ R₁)) :=
    (hInt.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set volume hR₁_sub_R)).congr
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [show (bTest : _ → ℝ) y = 1 from b.one_of_mem_closedBall (ball_subset_closedBall hy),
            mul_one])
  have hf_bnd_ae : ∀ᵐ y ∂volume.restrict (ball y₀ R₁), |f y| ≤ M_f := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hf_bnd y (hR₁_sub_R hy)
  obtain ⟨uW, huW_val, huW_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨ball y₀ R₁, isOpen_ball⟩) (p := ENNReal.ofReal p) isOpen_ball hvE_cd
    (isCompact_closedBall y₀ R₁) ball_subset_closedBall (closedBall_subset_ball (by linarith))
  obtain ⟨α, hα0, hα1, hcamp⟩ :=
    TauCeti.PDE.exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace (n := m) hp
  have hR₁_sub_R₀ : ball y₀ R₁ ⊆ ball y₀ R₀ := hR₁_sub_R.trans (ball_subset_ball hR_lt.le)
  obtain ⟨vRep, K_g, hvRep_cd, hvRep_ae, -, hgvRep_h⟩ := hcamp hR₁ hmρ hMρ hLρ hmG hMG hLG hMf0
    ((hρ_cd1.continuousOn.mono hR₁_sub_R₀).aestronglyMeasurable measurableSet_ball)
    ((hG_cd1.continuousOn.mono hR₁_sub_R₀).aestronglyMeasurable measurableSet_ball) hf_aesm
    (fun y hy ↦ hρ_b y (ball_subset_closedBall (hR₁_sub_R₀ hy))) (fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa only [Real.norm_eq_abs] using
        hρ_l y₁ (hR_sub_R₀2 (hR₁_sub_R hy₁)) y₂ (hR_sub_R₀2 (hR₁_sub_R hy₂)))
    (fun y hy ↦ hG_sym y (hR₁_sub_R₀ hy))
    (fun y hy ↦ hG_e y (ball_subset_closedBall (hR₁_sub_R₀ hy)))
    (fun y₁ hy₁ y₂ hy₂ ↦ hG_l y₁ (hR_sub_R₀2 (hR₁_sub_R hy₁)) y₂ (hR_sub_R₀2 (hR₁_sub_R hy₂)))
    (by filter_upwards [hf_bnd_ae] with y hy; simpa only [Real.norm_eq_abs] using hy) fun ψ ↦ by
      rw [setIntegral_congr_ae measurableSet_ball <| by
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mp huW_grad] with y hy hyB
        rw [hy hyB]]
      exact (hweak (by linarith) ψ).2.2
  have hvRep_eq : EqOn vRep vE (ball y₀ (R₁ / 2)) :=
    Measure.eqOn_open_of_ae_eq (hvRep_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (half_le_self hR₁.le)) huW_val))
      isOpen_ball hvRep_cd.continuousOn
      (hvE_cd.continuousOn.mono (ball_subset_ball (by linarith)))
  exact ⟨e, R₀, R₁ / 2, α, m_ρ, M_ρ, m_G, M_G, K_g, ρ, G, hR₀, half_pos hR₁,
    by dsimp only [R₁]; linarith [min_le_left (R₀ / 4) (δ / 2)], hα0, hα1, hmρ, hMρ, hmG, hMG,
    hcb_tgt, hcb_Ω, hρ_cd, hG_cd, hG_sym, hρ_b, hG_e, hvE_cd, hnorm_eq, hzero_iff, hdiv_bridge,
    fun y₁ hy₁ y₂ hy₂ ↦ by
      have hg_eq : ∀ y ∈ ball y₀ (R₁ / 2), ∇ vE y = ∇ vRep y := fun y hy ↦ by
        simp only [gradient, (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          (hvRep_eq hz).symm).fderiv_eq]
      rw [hg_eq y₁ hy₁, hg_eq y₂ hy₂]; exact hgvRep_h y₁ hy₁ y₂ hy₂,
    fun hr ψ ↦ (hweak hr ψ).2.2⟩

/-- **Local `C^{1,α}` gradient Hölder regularity** for weak solutions of `-Δ_p v = F(v, ‖∇v‖)`
(`1 < p`) on an open subset `Ω` of a boundaryless smooth Riemannian `(m + 1)`-manifold whenever
`Function.uncurry F` is continuous at `(v x₀, ‖mgradient I v x₀‖)`. -/
theorem exists_chart_contDiffOn_one_holder_grad_of_isWeakPLaplaceGradSolOn
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (hp : 1 < p) {F : ℝ → ℝ → ℝ}
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p F Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) (hF : ContinuousAt (Function.uncurry F) (v x₀, ‖mgradient I v x₀‖)) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (r α : ℝ) (K : ℝ≥0), 0 < r ∧ 0 < α ∧
      α < 1 ∧ closedBall (e (extChartAt I x₀ x₀)) r ⊆ e '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall (e (extChartAt I x₀ x₀)) r, (extChartAt I x₀).symm (e.symm y) ∈ Ω) ∧
      ContDiffOn ℝ 1 (fun y ↦ v ((extChartAt I x₀).symm (e.symm y)))
        (ball (e (extChartAt I x₀ x₀)) r) ∧
      HolderOnWith K (Real.toNNReal α)
        (∇ (fun y ↦ v ((extChartAt I x₀).symm (e.symm y))))
        (ball (e (extChartAt I x₀ x₀)) r) := by
  obtain ⟨e, R₀, r_c, α, -, -, -, -, K, -, -, -, hr_c, hr_le, hα0, hα1, -, -, -, -,
    hcb_tgt, hcb_Ω, -, -, -, -, -, hvE_cd, -, -, -, hgvE_h, -⟩ :=
    exists_coord_c1alpha I hm hp hΩ hv hx₀ hF
  have hsub : closedBall (e (extChartAt I x₀ x₀)) r_c ⊆ closedBall (e (extChartAt I x₀ x₀)) R₀ :=
    closedBall_subset_closedBall (by linarith)
  exact ⟨e, r_c, α, K, hr_c, hα0, hα1, hsub.trans hcb_tgt,
    fun y hy ↦ hcb_Ω y (hsub hy), hvE_cd.mono (ball_subset_ball (by linarith)), hgvE_h⟩

private lemma exists_coord_c2_and_pLaplaceBeltrami {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} (hp : 1 < p) {F : ℝ → ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hv : IsWeakPLaplaceGradSolOn I p F Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω)
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (v x₀, ‖mgradient I v x₀‖))
    (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 2 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖ ∧
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (r₁ : ℝ) (β K_Hv : ℝ≥0)
      (m_ρ M_ρ m_G M_G c₀ M_v : ℝ) (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (G : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))),
      let y₀ := e (extChartAt I x₀ x₀)
      let vE := fun y ↦ v ((extChartAt I x₀).symm (e.symm y))
      0 < r₁ ∧ 0 < β ∧ β < 1 ∧ 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧ 0 < c₀ ∧ c₀ ≤ M_v ∧
      ContDiffOn ℝ 3 ρ (ball y₀ r₁) ∧ ContDiffOn ℝ 3 G (ball y₀ r₁) ∧
      (∀ y ∈ ball y₀ r₁, (G y).toLinearMap.IsSymmetric) ∧
      (∀ y ∈ ball y₀ r₁, m_ρ ≤ ρ y ∧ ρ y ≤ M_ρ) ∧
      (∀ y ∈ ball y₀ r₁, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧ ⟪G y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧
      ContDiffOn ℝ 2 vE (ball y₀ r₁) ∧ (∀ y ∈ ball y₀ r₁, c₀ ≤ ‖∇ vE y‖ ∧ ‖∇ vE y‖ ≤ M_v) ∧
      HolderOnWith K_Hv β (fderiv ℝ (∇ vE)) (ball y₀ r₁) ∧
      Real.sqrt ⟪G y₀ (∇ vE y₀), ∇ vE y₀⟫_ℝ = ‖mgradient I v x₀‖ ∧
      (v =ᶠ[𝓝 x₀] (vE ∘ e) ∘ extChartAt I x₀) ∧ ∀ {r : ℝ}, r ≤ r₁ →
        ∀ ψ : 𝓓(⟨ball y₀ r, isOpen_ball⟩, ℝ),
          ∫ y in ball y₀ r, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
              ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
            ∫ y in ball y₀ r, (ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)) * ψ y := by
  obtain ⟨e, R₀, r_c, α, m_ρ, M_ρ, m_G, M_G, K_g, ρ, G, hR₀, hr_c, hr_le, hα0, hα1, hmρ, hMρ,
    hmG, hMG, -, -, hρ_cd, hG_cd, hG_sym, hρ_b, hG_e, hvE_cd, hnorm_eq, hzero_iff, hdiv_bridge,
    hgvE_h, hweak⟩ := exists_coord_c1alpha I hm hp hΩ hv hx₀ hF.continuousAt
  let φ := extChartAt I x₀; let y₀ := e (φ x₀)
  let vE := fun y ↦ v (φ.symm (e.symm y)); let R := R₀ / 2
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hρ_cd3 := hρ_cd.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hG_cd3 := hG_cd.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨L_ρ, hLρ, hρ_db, -⟩ := exists_lip_of_c1_ball hR_lt (hρ_cd3.of_le (by norm_num))
  obtain ⟨L_G, hLG, hG_db, -⟩ := exists_lip_of_c1_ball hR_lt (hG_cd3.of_le (by norm_num))
  have hv_ev_x₀ : v =ᶠ[𝓝 x₀] (vE ∘ e) ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀)]
      with z hz
    change v z = v (φ.symm (e.symm (e (φ z)))); rw [e.symm_apply_apply, φ.left_inv hz]
  have hpt_y₀ : φ.symm (e.symm y₀) = x₀ := by
    dsimp only [y₀]; rw [e.symm_apply_apply, φ.left_inv (mem_extChartAt_source x₀)]
  have hgvE_y₀_ne : ∇ vE y₀ ≠ 0 :=
    (hzero_iff y₀ (mem_ball_self hR₀)).not.mp (by rwa [hpt_y₀])
  have hc₀_pos : 0 < ‖∇ vE y₀‖ / 2 := half_pos (norm_pos_iff.mpr hgvE_y₀_ne)
  have hgvE_cont : ContinuousOn (∇ vE) (ball y₀ R₀) := (InnerProductSpace.toDual ℝ
    _).symm.continuous.comp_continuousOn (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨r_nz, hr_nz, hr_nz_sub⟩ := Metric.mem_nhds_iff.mp <| (continuous_norm.continuousAt.comp
    (hgvE_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀)))).preimage_mem_nhds
    (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr hgvE_y₀_ne)))
  obtain ⟨u_F, hu_F_nhds, hu_F_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨δ_F, hδ_F, hδ_F_sub⟩ := Metric.mem_nhds_iff.mp hu_F_nhds
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ :=
    fun y ↦ (vE y, Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)
  have hsqrt_y₀ : Real.sqrt ⟪G y₀ (∇ vE y₀), ∇ vE y₀⟫_ℝ = ‖mgradient I v x₀‖ := by
    have h1 := hnorm_eq y₀ (mem_ball_self hR₀); rw [hpt_y₀] at h1; exact h1.symm
  have hΦ_y₀ : Φ y₀ = (v x₀, ‖mgradient I v x₀‖) := by dsimp only [Φ, vE]; rw [hpt_y₀, hsqrt_y₀]
  obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.mp <| ((hvE_cd.continuousOn.prodMk
    (((hG_cd3.continuousOn.clm_apply hgvE_cont).inner hgvE_cont).sqrt)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hR₀))).eventually
    (by change ∀ᶠ z in 𝓝 (Φ y₀), _; rw [hΦ_y₀]; exact Metric.ball_mem_nhds _ (half_pos hδ_F))
  let r₀ := min (min (r_c / 2) r_nz) (r_F / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min (half_pos hr_c) hr_nz) (half_pos hr_F)
  have hr₀_lerc : r₀ ≤ r_c :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (half_le_self hr_c.le))
  have hr₀_leR : r₀ ≤ R := hr₀_lerc.trans (by dsimp only [R]; linarith)
  have hr₀_ltR₀ : r₀ < R₀ := hr₀_leR.trans_lt hR_lt
  have hr₀_ltrF : r₀ < r_F := (min_le_right _ _).trans_lt (half_lt_self hr_F)
  obtain ⟨M_g0, hMg0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn
    (hgvE_cont.mono (closedBall_subset_ball hr₀_ltR₀))
  let c₀ : ℝ := ‖∇ vE y₀‖ / 2; let M_v : ℝ := max M_g0 c₀
  have hgv_b : ∀ y ∈ ball y₀ r₀, c₀ ≤ ‖∇ vE y‖ ∧ ‖∇ vE y‖ ≤ M_v := fun y hy ↦
    ⟨(hr_nz_sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy)).le,
      (hMg0 y (ball_subset_closedBall hy)).trans (le_max_left _ _)⟩
  let β := Real.toNNReal α; have hβ0 : 0 < β := Real.toNNReal_pos.mpr hα0
  have hβ1 : β < 1 := by exact_mod_cast (by rwa [Real.coe_toNNReal α hα0.le] : (β : ℝ) < 1)
  obtain ⟨K_dρ, hK_dρ⟩ :=
    holderOnWith_fderiv_of_c2_ball hr₀ hr₀_ltR₀ hβ1.le (hρ_cd3.of_le (by norm_num))
  obtain ⟨K_dG, hK_dG⟩ :=
    holderOnWith_fderiv_of_c2_ball hr₀ hr₀_ltR₀ hβ1.le (hG_cd3.of_le (by norm_num))
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)
  obtain ⟨K_f, hK_f⟩ : ∃ K_f : ℝ≥0, HolderOnWith K_f β f (ball y₀ r₀) := by
    obtain ⟨-, -, ⟨K_ρ, hK_ρ⟩⟩ := c1_props_of_contDiffOn hr₀ hr₀_ltR₀ hβ1.le
      (hρ_cd3.of_le (by norm_num))
    obtain ⟨-, -, ⟨K_G, hK_G⟩⟩ := c1_props_of_contDiffOn hr₀ hr₀_ltR₀ hβ1.le
      (hG_cd3.of_le (by norm_num))
    obtain ⟨-, -, ⟨K_v, hK_v⟩⟩ := c1_props_of_contDiffOn hr₀ hr₀_ltR₀ hβ1.le hvE_cd
    have hG_op : ∀ y ∈ ball y₀ r₀, ‖G y‖ ≤ M_G := fun y hy ↦
      TauCeti.PDE.opNorm_le_of_isSymmetric_quadratic_le hmG hMG
        (hG_sym y (ball_subset_ball hr₀_ltR₀.le hy))
        (fun ξ ↦ (hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy)) ξ).1)
        (fun ξ ↦ (hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy)) ξ).2)
    have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
    obtain ⟨K_Gg, hK_Gg⟩ :=
      exists_holderOnWith_bilinear hMG0 (hc₀_pos.le.trans (le_max_right _ _))
        (ContinuousLinearMap.id _ _) hG_op (fun y hy ↦ (hgv_b y hy).2) hK_G
        (hgvE_h.mono (ball_subset_ball hr₀_lerc))
    obtain ⟨K_q, hK_q⟩ := exists_holderOnWith_bilinear (mul_nonneg hMG0 (hc₀_pos.le.trans
      (le_max_right _ _))) (hc₀_pos.le.trans (le_max_right _ _)) (innerSL ℝ) (fun y hy ↦
        ((G y).le_opNorm _).trans (mul_le_mul (hG_op y hy) (hgv_b y hy).2 (norm_nonneg _) hMG0))
      (fun y hy ↦ (hgv_b y hy).2) hK_Gg (hgvE_h.mono (ball_subset_ball hr₀_lerc))
    let a_s := m_G * c₀ ^ 2
    have ha_s : 0 < a_s := mul_pos hmG (sq_pos_of_pos hc₀_pos)
    have hqa : ∀ y ∈ ball y₀ r₀, a_s ≤ ⟪G y (∇ vE y), ∇ vE y⟫_ℝ := fun y hy ↦
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀_pos.le (hgv_b y hy).1 2) hmG.le).trans
        (hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy)) _).1
    let K_Φ : ℝ≥0 := (max (K_v : ℝ) ((2 * Real.sqrt a_s)⁻¹ * K_q)).toNNReal
    have hK_Φ : HolderOnWith K_Φ β Φ (ball y₀ r₀) :=
      holderOnWith_of_norm_sub_le (C := max (K_v : ℝ) ((2 * Real.sqrt a_s)⁻¹ * K_q))
        (by positivity) fun x hx y hy ↦ by
        have hq_sub : |⟪G x (∇ vE x), ∇ vE x⟫_ℝ - ⟪G y (∇ vE y), ∇ vE y⟫_ℝ| ≤
            (K_q : ℝ) * dist x y ^ (β : ℝ) := by
          have h := norm_sub_le_of_holderOnWith hK_q hx hy
          rw [Real.norm_eq_abs] at h
          exact h
        rw [Prod.norm_def]; exact max_le
          ((norm_sub_le_of_holderOnWith hK_v hx hy).trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)))
          ((abs_sqrt_sub_le_of_pos ha_s (hqa x hx) (hqa y hy)).trans <|
            ((mul_le_mul_of_nonneg_left hq_sub (by positivity)).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    obtain ⟨M_F0, hMF0⟩ := (isCompact_closedBall (v x₀, ‖mgradient I v x₀‖)
      (δ_F / 2)).exists_bound_of_continuousOn
      ((hu_F_cd.continuousOn.mono hδ_F_sub).mono (closedBall_subset_ball (half_lt_self hδ_F)))
    obtain ⟨L_F, hLF, -, hF_lip⟩ := exists_lip_of_c1_ball (half_lt_self hδ_F)
      (hu_F_cd.mono hδ_F_sub)
    exact exists_holderOnWith_bilinear (hmρ.le.trans hMρ) (le_max_right M_F0 0)
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun y hy ↦ by
        have h := hρ_b y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy))
        rw [Real.norm_eq_abs, abs_of_pos (hmρ.trans_le h.1)]; exact h.2)
      (fun y hy ↦ (hMF0 (Φ y) (ball_subset_closedBall (hr_F_sub (ball_subset_ball hr₀_ltrF.le
        hy)))).trans (le_max_left _ _)) hK_ρ (holderOnWith_of_norm_sub_le (C := L_F * K_Φ)
        (by positivity) fun y₁ hy₁ y₂ hy₂ ↦ (hF_lip (Φ y₁) (hr_F_sub (ball_subset_ball
          hr₀_ltrF.le hy₁)) (Φ y₂) (hr_F_sub (ball_subset_ball hr₀_ltrF.le hy₂))).trans
          ((mul_le_mul_of_nonneg_left (norm_sub_le_of_holderOnWith hK_Φ hy₁ hy₂) hLF).trans_eq
            (by ring)))
  obtain ⟨M_f0, hMf0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn <|
    (hρ_cd3.continuousOn.mono (closedBall_subset_ball hr₀_ltR₀)).mul
      ((hu_F_cd.continuousOn.mono hδ_F_sub).comp ((hvE_cd.continuousOn.mono
        (closedBall_subset_ball hr₀_ltR₀)).prodMk (((hG_cd3.continuousOn.mono
          (closedBall_subset_ball hr₀_ltR₀)).clm_apply (hgvE_cont.mono
            (closedBall_subset_ball hr₀_ltR₀))).inner (hgvE_cont.mono
              (closedBall_subset_ball hr₀_ltR₀)) |>.sqrt)) fun y hy ↦
        ball_subset_ball (half_le_self hδ_F.le) (hr_F_sub (closedBall_subset_ball hr₀_ltrF hy)))
  obtain ⟨hvE_cd2, ⟨K_Hv, hHv_h⟩, hdiv_eq⟩ :=
    TauCeti.PDE.contDiffOn_two_and_div_eq_of_weakMetricPLaplace hp (half_pos hr₀)
      (half_lt_self hr₀) hβ0 hβ1 hmρ hMρ hLρ hmG hMG hLG hc₀_pos (le_max_right _ _)
      (le_max_right M_f0 0) ((hρ_cd3.mono (ball_subset_ball hr₀_ltR₀.le)).of_le (by norm_num))
      ((hG_cd3.mono (ball_subset_ball hr₀_ltR₀.le)).of_le (by norm_num))
      (fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy)))
      (fun y hy ↦ hG_sym y (ball_subset_ball hr₀_ltR₀.le hy))
      (fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_ltR₀.le hy)))
      (fun y hy ↦ hρ_db y (ball_subset_ball hr₀_leR hy))
      (fun y hy ↦ hG_db y (ball_subset_ball hr₀_leR hy)) hK_dρ hK_dG
      (fun y hy ↦ by
        dsimp only [f]
        simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply,
          Function.uncurry_apply_pair] using
          (hMf0 y (ball_subset_closedBall hy)).trans (le_max_left _ _))
      hK_f (hvE_cd.mono (ball_subset_ball hr₀_ltR₀.le)) hgv_b
      (hgvE_h.mono (ball_subset_ball hr₀_lerc)) (hweak hr₀_ltR₀.le)
  have hv_cd2 : ContMDiffAt I 𝓘(ℝ) 2 v x₀ := (((hvE_cd2.contDiffAt (isOpen_ball.mem_nhds
    (mem_ball_self (half_pos hr₀)))).comp (φ x₀) e.contDiff.contDiffAt).contMDiffAt.comp x₀
    (contMDiffAt_extChartAt (I := I) (n := 2) (x := x₀))).congr_of_eventuallyEq hv_ev_x₀
  have hpde : pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖ := by
    have hb := hdiv_bridge y₀ (mem_ball_self hR₀)
      (hvE_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀))))
      (by rwa [hpt_y₀])
    have hd := hdiv_eq y₀ (mem_ball_self (half_pos hr₀))
    dsimp only [f] at hd
    rw [hpt_y₀] at hb
    rw [hsqrt_y₀] at hd
    dsimp only [vE, φ] at hd
    rw [hpt_y₀] at hd
    have hρy₀ : 0 < ρ y₀ := hmρ.trans_le (hρ_b y₀ (ball_subset_closedBall (mem_ball_self hR₀))).1
    exact mul_left_cancel₀ hρy₀.ne' (by linarith)
  have hr1_leR₀ : r₀ / 2 ≤ R₀ := (half_le_self hr₀.le).trans hr₀_ltR₀.le
  exact ⟨hv_cd2, hpde, e, r₀ / 2, β, K_Hv, m_ρ, M_ρ, m_G, M_G, c₀, M_v, ρ, G,
    half_pos hr₀, hβ0, hβ1, hmρ, hMρ, hmG, hMG, hc₀_pos, le_max_right _ _,
    hρ_cd3.mono (ball_subset_ball hr1_leR₀), hG_cd3.mono (ball_subset_ball hr1_leR₀),
    fun y hy ↦ hG_sym y (ball_subset_ball hr1_leR₀ hy),
    fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr1_leR₀ hy)),
    fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr1_leR₀ hy)), hvE_cd2,
    fun y hy ↦ hgv_b y (ball_subset_ball (half_le_self hr₀.le) hy), hHv_h, hsqrt_y₀, hv_ev_x₀,
    fun hr ↦ hweak (hr.trans hr1_leR₀)⟩

/-- **Interior `C²` regularity and pointwise `p`-Laplace--Beltrami equation**: if `v` is a `C¹`
weak solution of `-Δ_p v = F(v, ‖∇v‖)` (`1 < p`) on an open subset `Ω` of a boundaryless smooth
Riemannian manifold, `x₀ ∈ Ω` is noncritical (`mgradient I v x₀ ≠ 0`), and `Function.uncurry F`
is `C¹` at `(v x₀, ‖mgradient I v x₀‖)`, then `v` is `C²` at `x₀` and solves
`pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖` pointwise. -/
theorem contMDiffAt_two_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceGradSolOn
    {p : ℝ} (hp : 1 < p) {F : ℝ → ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p F Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω)
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (v x₀, ‖mgradient I v x₀‖))
    (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 2 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖ := by
  obtain ⟨m, hm⟩ := finrank_pos_of_tangent_ne_zero (I := I) hgrad
  obtain ⟨hv_cd2, hpde, -⟩ := exists_coord_c2_and_pLaplaceBeltrami I hm hp hΩ hv hx₀ hF hgrad
  exact ⟨hv_cd2, hpde⟩

/-- **Interior `C³` regularity and pointwise `p`-Laplace--Beltrami equation**: if `v` is a `C¹`
weak solution of `-Δ_p v = F(v, ‖∇v‖)` (`1 < p`) on an open subset `Ω` of a boundaryless smooth
Riemannian manifold, `x₀ ∈ Ω` is noncritical (`mgradient I v x₀ ≠ 0`), and `Function.uncurry F`
is `C²` at `(v x₀, ‖mgradient I v x₀‖)`, then `v` is `C³` at `x₀` and solves
`pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖` pointwise. -/
theorem contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceGradSolOn
    {p : ℝ} (hp : 1 < p) {F : ℝ → ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p F Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (v x₀, ‖mgradient I v x₀‖))
    (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 3 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -F (v x₀) ‖mgradient I v x₀‖ := by
  obtain ⟨m, hm⟩ := finrank_pos_of_tangent_ne_zero (I := I) hgrad
  obtain ⟨-, hpde, e, r₁, β, K_Hv, m_ρ, M_ρ, m_G, M_G, c₀, M_v, ρ, G, hr₁, hβ0, hβ1, hmρ, hMρ,
    hmG, hMG, hc₀, hcM, hρ_cd3, hG_cd3, hG_sym, hρ_b, hG_e, hvE_cd2, hgv_b, hHv_h, hsqrt_y₀,
    hv_ev_x₀, hvE_sol⟩ :=
    exists_coord_c2_and_pLaplaceBeltrami I hm hp hΩ hv hx₀ (hF.of_le (by norm_num)) hgrad
  let y₀ := e (extChartAt I x₀ x₀); let vE := fun y ↦ v ((extChartAt I x₀).symm (e.symm y))
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ ⟪G y (∇ vE y), ∇ vE y⟫_ℝ
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ := fun y ↦ (vE y, Real.sqrt (q y))
  obtain ⟨u_F, hu_F_nhds, hu_F_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨δ_F, hδ_F, hδ_F_sub⟩ := Metric.mem_nhds_iff.mp hu_F_nhds
  have hF_cd2 := hu_F_cd.mono hδ_F_sub
  have hgvE_cont : ContinuousOn (∇ vE) (ball y₀ r₁) := (InnerProductSpace.toDual ℝ
    _).symm.continuous.comp_continuousOn (hvE_cd2.continuousOn_fderiv_of_isOpen isOpen_ball
    (by norm_num))
  have hΦ_y₀ : Φ y₀ = (v x₀, ‖mgradient I v x₀‖) := by
    dsimp only [Φ, vE, q]; rw [show (extChartAt I x₀).symm (e.symm y₀) = x₀ by
      dsimp only [y₀]; rw [e.symm_apply_apply,
        (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)], hsqrt_y₀]
  obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.mp <| ((hvE_cd2.continuousOn.prodMk
    (((hG_cd3.continuousOn.clm_apply hgvE_cont).inner hgvE_cont).sqrt)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))).eventually
    (by change ∀ᶠ z in 𝓝 (Φ y₀), _; rw [hΦ_y₀]; exact Metric.ball_mem_nhds _ (half_pos hδ_F))
  let r₂ := min (r₁ / 2) r_F; let r₃ := r₂ / 2
  have hr₂ : 0 < r₂ := lt_min (half_pos hr₁) hr_F; have hr₃ : 0 < r₃ := half_pos hr₂
  have hr₃₂ : r₃ < r₂ := half_lt_self hr₂
  have hr₂₁ : r₂ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr₃₁ : r₃ < r₁ := hr₃₂.trans hr₂₁
  have hsub₂ : ball y₀ r₂ ⊆ ball y₀ r₁ := ball_subset_ball hr₂₁.le
  have hsub₃ : ball y₀ r₃ ⊆ ball y₀ r₁ := ball_subset_ball hr₃₁.le
  have hρ_cd1 := hρ_cd3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hG_cd1 := hG_cd3.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hvE_cd1 := hvE_cd2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hgvE_cd1 : ContDiffOn ℝ 1 (∇ vE) (ball y₀ r₁) := (InnerProductSpace.toDual ℝ
    _).symm.contDiff.comp_contDiffOn <| ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1)
      isOpen_ball).mp (by simpa only [Nat.cast_one, one_add_one_eq_two] using hvE_cd2)).2.2
  have hGg_cd1 := hG_cd1.clm_apply hgvE_cd1; have hq_cd1 := hGg_cd1.inner ℝ hgvE_cd1
  have hqa₁ : ∀ y ∈ ball y₀ r₁, m_G * c₀ ^ 2 ≤ q y := fun y hy ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b y hy).1 2) hmG.le).trans
      (hG_e y hy _).1
  have hs_cd1 : ContDiffOn ℝ 1 (fun y ↦ Real.sqrt (q y)) (ball y₀ r₁) := hq_cd1.sqrt fun y hy ↦
    (mul_pos hmG (sq_pos_of_pos hc₀) |>.trans_le (hqa₁ y hy)).ne'
  have hΦ_map₂ : ∀ y ∈ ball y₀ r₂, Φ y ∈ ball (v x₀, ‖mgradient I v x₀‖) (δ_F / 2) := fun y hy ↦
    hr_F_sub (ball_subset_ball (min_le_right _ _) hy)
  have hgF_cd1 : ContDiffOn ℝ 1 (Function.uncurry F ∘ Φ) (ball y₀ r₂) :=
    (hF_cd2.of_le (by norm_num)).comp ((hvE_cd1.prodMk hs_cd1).mono hsub₂) fun y hy ↦
      ball_subset_ball (half_le_self hδ_F.le) (hΦ_map₂ y hy)
  obtain ⟨K_dρ, hK_dρ⟩ := holderOnWith_fderiv_of_c2_ball hr₃ hr₃₁ hβ1.le
    (hρ_cd3.of_le (by norm_num))
  obtain ⟨K_dG, hK_dG⟩ := holderOnWith_fderiv_of_c2_ball hr₃ hr₃₁ hβ1.le
    (hG_cd3.of_le (by norm_num))
  obtain ⟨K_dv, hK_dv⟩ := holderOnWith_fderiv_of_c2_ball hr₃ hr₃₁ hβ1.le hvE_cd2
  obtain ⟨K_dGg, hK_dGg⟩ := exists_holderOnWith_fderiv_bilinear hr₃ hr₃₁ hβ1.le
    (ContinuousLinearMap.id _ _) hG_cd1 hgvE_cd1 hK_dG (hHv_h.mono hsub₃)
  obtain ⟨K_dq, hK_dq⟩ := exists_holderOnWith_fderiv_bilinear hr₃ hr₃₁ hβ1.le (innerSL ℝ)
    hGg_cd1 hgvE_cd1 hK_dGg (hHv_h.mono hsub₃)
  obtain ⟨K_ds, hK_ds⟩ := exists_holderOnWith_fderiv_sqrt hr₃ hr₃₁
    (mul_pos hmG (sq_pos_of_pos hc₀)) hβ1.le hq_cd1 (fun y hy ↦ hqa₁ y (hsub₃ hy)) hK_dq
  have hK_dΦ : HolderOnWith (max (K_dv : ℝ) K_ds).toNNReal β (fderiv ℝ Φ) (ball y₀ r₃) :=
    holderOnWith_of_norm_sub_le (C := max (K_dv : ℝ) K_ds) (by positivity) fun x hx y hy ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      have hfd : ∀ z ∈ ball y₀ r₃, fderiv ℝ Φ z =
          (fderiv ℝ vE z).prod (fderiv ℝ (fun u ↦ Real.sqrt (q u)) z) := fun z hz ↦
        (((hvE_cd1.differentiableOn one_ne_zero z (hsub₃ hz)).differentiableAt
          (isOpen_ball.mem_nhds (hsub₃ hz))).hasFDerivAt.prodMk
          ((hs_cd1.differentiableOn one_ne_zero z (hsub₃ hz)).differentiableAt
            (isOpen_ball.mem_nhds (hsub₃ hz))).hasFDerivAt).fderiv
      rw [sub_apply, hfd x hx, hfd y hy, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.prod_apply, Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (((fderiv ℝ vE x - fderiv ℝ vE y).le_opNorm w).trans <|
        mul_le_mul_of_nonneg_right ((norm_sub_le_of_holderOnWith hK_dv hx hy).trans <|
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg w))
        (((fderiv ℝ (fun u ↦ Real.sqrt (q u)) x -
            fderiv ℝ (fun u ↦ Real.sqrt (q u)) y).le_opNorm w).trans <|
          mul_le_mul_of_nonneg_right ((norm_sub_le_of_holderOnWith hK_ds hx hy).trans <|
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg w))
  obtain ⟨K_dgF, hK_dgF⟩ := exists_holderOnWith_fderiv_comp_c2 hr₃ hr₃₁ hδ_F hβ1.le
    (hvE_cd1.prodMk hs_cd1) hK_dΦ hF_cd2 fun y hy ↦ hΦ_map₂ y (ball_subset_ball hr₃₂.le hy)
  obtain ⟨K_df, hK_df⟩ := exists_holderOnWith_fderiv_bilinear hr₃ hr₃₂ hβ1.le
    (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_cd1.mono hsub₂) hgF_cd1 hK_dρ hK_dgF
  have hvE_cd3 :=
    TauCeti.PDE.contDiffAt_three_of_weakMetricPLaplace hp hr₃ hβ0 hβ1 hmρ hMρ hmG hMG hc₀ hcM
      (hρ_cd3.mono hsub₃) (hG_cd3.mono hsub₃) (fun y hy ↦ hρ_b y (hsub₃ hy))
      (fun y hy ↦ hG_sym y (hsub₃ hy)) (fun y hy ↦ hG_e y (hsub₃ hy))
      (((hρ_cd1.mono hsub₂).mul hgF_cd1).mono (ball_subset_ball hr₃₂.le)) hK_df
      (hvE_cd2.mono hsub₃) (fun y hy ↦ hgv_b y (hsub₃ hy)) (hHv_h.mono hsub₃) (hvE_sol hr₃₁.le)
  exact ⟨((hvE_cd3.comp (extChartAt I x₀ x₀) e.contDiff.contDiffAt).contMDiffAt.comp
    x₀ (contMDiffAt_extChartAt (I := I) (n := 3) (x := x₀))).congr_of_eventuallyEq hv_ev_x₀, hpde⟩

end Regularity

/-! ### 3. Non-Vacuity and Non-Tautology Witness -/

example :
    let g : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    let hg : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    @IsWeakPLaplaceGradSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg 2 (fun _ t ↦ t) Set.univ
      (fun _ ↦ 0) ∧
    ¬ @IsWeakPLaplaceGradSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg 2 (fun _ t ↦ t + 1)
      Set.univ (fun _ ↦ 0) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact ⟨isWeakPLaplaceGradSolOn_const_of_eq_zero 𝓘(ℝ, ℝ) rfl, fun hsol ↦ by
    have h0 := eq_zero_of_isWeakPLaplaceGradSolOn_const 𝓘(ℝ, ℝ) isOpen_univ Set.univ_nonempty hsol
    norm_num at h0⟩

example :
    let g : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    let hg : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    @IsWeakPLaplaceGradSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg 3 (fun _ t ↦ t - 1) Set.univ
      id ∧
    @mgradient ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ g id (0 : ℝ) ≠ 0 ∧
    ContDiffAt ℝ 2 (Function.uncurry (fun _ t : ℝ ↦ t - 1))
      (id (0 : ℝ), ‖@mgradient ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ g id (0 : ℝ)‖) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ω ℝ
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)).of_le (by simp)
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hmg : ∀ x : ℝ, mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = (1 : ℝ) := fun x ↦ by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, mvfderiv_eq_fderiv]
    simp only [fderiv_id, ContinuousLinearMap.id_comp, ContinuousLinearEquiv.coe_coe]
    change (NormedSpace.fromTangentSpace x) w = inner ℝ (1 : ℝ) ((NormedSpace.fromTangentSpace x) w)
    rw [RCLike.inner_apply, conj_trivial, mul_one]
  refine ⟨(isWeakPLaplaceGradSolOn_iff 𝓘(ℝ, ℝ) 3 (fun _ t ↦ t - 1) Set.univ id).mpr
    ⟨contMDiffOn_id, fun ψ hψ hψc _ ↦ ?_⟩,
    by rw [hmg]; exact (one_ne_zero : (1 : ℝ) ≠ 0),
    ((contDiff_snd.sub contDiff_const).contDiffAt)⟩
  have hdiff : Differentiable ℝ ψ := fun x ↦ by
    have hx := (hψ.mdifferentiable (by decide) x).differentiableAt
    simpa [mfderiv_eq_fderiv] using hx
  have hcont : Continuous (deriv ψ) :=
    (contDiff_iff_contDiffAt.mpr fun x ↦ (hψ.contMDiffAt (x := x)).contDiffAt).continuous_deriv
      le_rfl
  have hmgT : ∀ x : ℝ, mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = 1 := hmg
  have hnm : ∀ x : ℝ, ‖mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x‖ = (1 : ℝ) := fun x ↦ by
    have h1 : inner ℝ (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x) = 1 :=
      by
        rw [inner_mgradient, mvfderiv_eq_fderiv]
        simp only [fderiv_id, ContinuousLinearMap.id_comp, ContinuousLinearEquiv.coe_coe]
        rw [hmg x]
        rfl
    rw [norm_eq_sqrt_real_inner, h1, Real.sqrt_one]
  have hflux : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec 3 (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x))
      (mgradient 𝓘(ℝ, ℝ) ψ x)) = deriv ψ := funext fun x ↦ by
    have hp3 : TauCeti.PDE.pLaplaceVec 3 (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x) =
        mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x := by
      rw [TauCeti.PDE.pLaplaceVec_def, hnm x, Real.one_rpow, one_smul]
    rw [hp3, real_inner_comm, inner_mgradient, mvfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change (fderiv ℝ ψ x) ((NormedSpace.fromTangentSpace x) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x)) =
      deriv ψ x
    rw [hmgT x]
    change (fderiv ℝ ψ x) (1 : ℝ) = deriv ψ x
    rw [(hdiff x).hasDerivAt.hasFDerivAt.fderiv]
    simp
  have hρc : ∀ x : ℝ, chartVolumeDensity (I := 𝓘(ℝ, ℝ)) (M := ℝ) (0 : ℝ) x =
      chartVolumeDensity (I := 𝓘(ℝ, ℝ)) (M := ℝ) (0 : ℝ) 0 := fun x ↦ by
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def]
    congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL]
    rw [TangentBundle.symmL_trivializationAt_eq_core (by simp),
      TangentBundle.symmL_trivializationAt_eq_core (by simp)]
    change ⟪tangentCoordChange 𝓘(ℝ, ℝ) 0 x x (Module.finBasis ℝ ℝ i),
        tangentCoordChange 𝓘(ℝ, ℝ) 0 x x (Module.finBasis ℝ ℝ j)⟫_ℝ =
      ⟪tangentCoordChange 𝓘(ℝ, ℝ) 0 0 0 (Module.finBasis ℝ ℝ i),
        tangentCoordChange 𝓘(ℝ, ℝ) 0 0 0 (Module.finBasis ℝ ℝ j)⟫_ℝ
    simp [tangentCoordChange]
  let K₀ : TopologicalSpace.PositiveCompacts ℝ :=
    ⟨⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩, ⟨(1 : ℝ) / 2, by rw [interior_Icc]; norm_num⟩⟩
  have hhaar : (Module.finBasis ℝ ℝ).addHaar =
      (Module.finBasis ℝ ℝ).addHaar (Set.Icc 0 1) • volume := by
    have h1 := Measure.addHaarMeasure_unique ((Module.finBasis ℝ ℝ).addHaar) K₀
    have h2 := Measure.addHaarMeasure_unique (volume : Measure ℝ) K₀
    have hv1 : (volume : Measure ℝ) ↑K₀ = 1 := Real.volume_Icc.trans (by norm_num)
    rw [hv1, one_smul] at h2
    conv_lhs => rw [h1, ← h2]
    rfl
  have hint_eq : ∀ g : ℝ → ℝ, ∫ x in (Set.univ : Set ℝ), g x ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ =
      (chartVolumeDensity (I := 𝓘(ℝ, ℝ)) (M := ℝ) 0 0 *
        ((Module.finBasis ℝ ℝ).addHaar (Set.Icc 0 1)).toReal) * ∫ y : ℝ, g y := fun g ↦ by
    rw [TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ, ℝ)) (α := (0 : ℝ))
      (by simp) MeasurableSet.univ g]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Set.image_id, id_eq, Measure.restrict_univ, hρc, smul_eq_mul, integral_const_mul]
    conv_lhs => rw [hhaar, integral_smul_measure, smul_eq_mul]
    ring
  have hz : (fun x : ℝ ↦ (‖mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x‖ - 1) * ψ x) = fun _ ↦ 0 :=
    funext fun x ↦ by rw [hnm x, sub_self, zero_mul]
  refine ⟨hflux ▸ (hcont.integrable_of_hasCompactSupport hψc.deriv).integrableOn,
    hz ▸ integrableOn_zero, ?_⟩
  rw [hz, hflux, hint_eq]
  simp only [integral_zero]
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let a : ℝ := -(|R| + 1); let b : ℝ := |R| + 1
  have hnot : ∀ x, x ∉ Set.Icc a b → x ∉ tsupport ψ := fun x hx hmem ↦ hx <| by
    have h1 : |x| ≤ R := by simpa [Real.dist_eq] using hR hmem
    exact ⟨by linarith [neg_abs_le x, le_abs_self R], by linarith [le_abs_self x, le_abs_self R]⟩
  have hcomp : ∀ x ∉ Set.Icc a b, deriv ψ x = 0 := fun x hx ↦
    (notMem_tsupport_iff_eventuallyEq.mp (hnot x hx)).deriv_eq.trans
      (congrFun (deriv_const' (0 : ℝ)) x)
  have hb_supp : b ∉ tsupport ψ := fun hmem ↦ by
    have h1 : |b| ≤ R := by simpa [Real.dist_eq] using hR hmem
    dsimp [b] at h1
    linarith [le_abs_self R, le_abs_self (|R| + 1)]
  have ha_supp : a ∉ tsupport ψ := fun hmem ↦ by
    have h1 : |a| ≤ R := by simpa [Real.dist_eq] using hR hmem
    dsimp [a] at h1
    linarith [le_abs_self R, neg_abs_le (-(|R| + 1))]
  have hI : ∫ y : ℝ, deriv ψ y = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by dsimp [a, b]; linarith [abs_nonneg R]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hdiff x).hasDerivAt)
        (hcont.intervalIntegrable a b),
      image_eq_zero_of_notMem_tsupport hb_supp,
      image_eq_zero_of_notMem_tsupport ha_supp,
      sub_zero]
  rw [hI, mul_zero]

end PaperLib.Analysis.NonlinearPotentialPDE
end
