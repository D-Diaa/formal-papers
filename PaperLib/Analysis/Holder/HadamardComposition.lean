/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hadamard Difference Quotients, Smooth Evaluation, and Cutoff Bounds in Hölder Spaces

This module establishes quantitative bounded Hölder space (`TauCeti.HolderSpace`) estimates for
smooth compositions, Hadamard difference quotients, directional Fréchet derivatives, and localized
cutoff products, proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.Holder.holderSpace_eval_contDiff_of_holder`: `HolderSpace` membership and
  norm bound for `p ↦ F_map (Y p)` when `F_map` is Fréchet differentiable with bounded derivative
  on a closed ball containing `Y`.
* `PaperLib.Analysis.Holder.hadamard_eval_diffQuot_holderSpace`: Hadamard integral difference
  quotient estimate in `HolderSpace` for `p ↦ h⁻¹ • (G (Y₁ p) - G (Y₂ p))` when `G` is `C²` on a
  closed ball.
* `PaperLib.Analysis.Holder.fderiv_apply_holderSpace`: `HolderSpace` membership and norm bound for
  directional Fréchet derivatives `p ↦ fderiv ℝ F_ext (Y p) v` when `F_ext` is `C²` on a closed
  ball.
* `PaperLib.Analysis.Holder.exists_fderiv_apply_closedBall_bounds`: uniform closed-ball `C²`/`C³`
  derivative bounds for difference quotients of `p ↦ fderiv ℝ F_ext (Y p) v` in finite
  dimensions.
* `PaperLib.Analysis.Holder.holder_cutoff_smul_of_bound`: global pointwise and Hölder difference
  bounds for cutoff products `p ↦ χ_s (π p) • f p` from local bounds on an enlarged ball.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, American Mathematical Society, Providence, RI, 1996, ISBN 0-8218-0569-X.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Progress in
  Nonlinear Differential Equations and Their Applications 16, Birkhäuser, Basel, 1995,
  DOI 10.1007/978-3-0348-0557-5.

## Tags

Holder space, Hadamard lemma, difference quotient, Frechet derivative, cutoff function
-/

public section

noncomputable section

open Metric Set
open TauCeti (HolderSpace)
open TauCeti.HolderSpace
open scoped NNReal

namespace PaperLib.Analysis.Holder

universe u

private lemma holderWith_of_norm_sub_le {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] {C α : ℝ≥0} {f : X → E}
    (h : ∀ p q, ‖f p - f q‖ ≤ (C : ℝ) * dist p q ^ (α : ℝ)) :
    HolderWith C α f :=
  holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun p _ q _ ↦ by
    simpa only [dist_eq_norm] using h p q

private lemma holderSpace_norm_sub_le {α : ℝ≥0} {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : HolderSpace α X E) (p q : X) :
    ‖u p - u q‖ ≤ ‖u‖ * dist p q ^ (α : ℝ) := by
  have hmem : MemHolder α (u : X → E) := by
    rw [← coe_toBoundedContinuousFunction]
    exact u.memHolder
  have h1 : ‖u p - u q‖ ≤ (nnHolderNorm α (u : X → E) : ℝ) * dist p q ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hmem.holderWith.dist_le p q
  have h2 : (nnHolderNorm α (u : X → E) : ℝ) ≤ ‖u‖ := by
    simpa only [coe_toBoundedContinuousFunction] using nnHolderNorm_le u
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))

private lemma mk_holderSpace_of_bounds {α : ℝ≥0} (hα : 0 < α) {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X → F) {C_sup C_hold : ℝ}
    (hC_sup : 0 ≤ C_sup) (hC_hold : 0 ≤ C_hold)
    (hg_sup : ∀ p, ‖g p‖ ≤ C_sup)
    (hg_hold : ∀ p q, ‖g p - g q‖ ≤ C_hold * dist p q ^ (α : ℝ)) :
    ∃ gh : HolderSpace α X F, (∀ p, gh p = g p) ∧ ‖gh‖ ≤ C_sup + C_hold := by
  let Cnn : ℝ≥0 := ⟨C_hold, hC_hold⟩
  have hhw : HolderWith Cnn α g := holderWith_of_norm_sub_le hg_hold
  have hcont : Continuous g := hhw.continuous hα
  have hmem : MemHolder α g := hhw.memHolder
  have hbdd : ∀ p q : X, dist (g p) (g q) ≤ 2 * C_sup := fun p q ↦ by
    rw [dist_eq_norm]
    calc
      ‖g p - g q‖ ≤ ‖g p‖ + ‖g q‖ := norm_sub_le _ _
      _ ≤ C_sup + C_sup := add_le_add (hg_sup p) (hg_sup q)
      _ = 2 * C_sup := (two_mul C_sup).symm
  let bcf : BoundedContinuousFunction X F :=
    BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ (2 * C_sup) hbdd
  let gh : HolderSpace α X F := ofBoundedContinuousFunction bcf hmem
  have hgh_apply : ∀ p, gh p = g p := fun p ↦ ofBoundedContinuousFunction_apply bcf hmem p
  refine ⟨gh, hgh_apply, ?_⟩
  have h_sup_norm : ‖gh.toBoundedContinuousFunction‖ ≤ C_sup :=
    (BoundedContinuousFunction.norm_le hC_sup).mpr fun p ↦ by
      rw [toBoundedContinuousFunction_apply]
      exact (hgh_apply p).symm ▸ hg_sup p
  have h_semi : (nnHolderNorm α (gh.toBoundedContinuousFunction : X → F) : ℝ) ≤ C_hold := by
    have hcoe : (gh.toBoundedContinuousFunction : X → F) = g := by
      ext p
      rw [coe_toBoundedContinuousFunction]
      exact hgh_apply p
    rw [hcoe]
    exact_mod_cast hhw.nnholderNorm_le
  rw [norm_def gh]
  exact add_le_add h_sup_norm h_semi

/-- Quantitative `HolderSpace` evaluation bound for a `C¹`/differentiable map composed with a
bounded Hölder map. -/
lemma holderSpace_eval_contDiff_of_holder {α : ℝ≥0} (hα : 0 < α)
    {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_map : E → F} {M₁ R_Y H_Y : ℝ} (hM₁ : 0 ≤ M₁) (hRY : 0 ≤ R_Y) (hHY : 0 ≤ H_Y)
    (hF_diff : ∀ q ∈ closedBall (0 : E) R_Y, DifferentiableAt ℝ F_map q)
    (hF_d1 : ∀ q ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ F_map q‖ ≤ M₁)
    (Y : X → E)
    (hY_bd : ∀ p, ‖Y p‖ ≤ R_Y)
    (hY_hold : ∀ p q, ‖Y p - Y q‖ ≤ H_Y * dist p q ^ (α : ℝ)) :
    ∃ H_hs : HolderSpace α X F,
      (∀ p, H_hs p = F_map (Y p)) ∧ ‖H_hs‖ ≤ ‖F_map 0‖ + M₁ * R_Y + M₁ * H_Y := by
  have hmvt : ∀ y₁ ∈ closedBall (0 : E) R_Y, ∀ y₂ ∈ closedBall (0 : E) R_Y,
      ‖F_map y₁ - F_map y₂‖ ≤ M₁ * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ ↦
      (convex_closedBall (0 : E) R_Y).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun q hq ↦ (hF_diff q hq).hasFDerivAt.hasFDerivWithinAt) hF_d1 hy₂ hy₁
  have h0_mem : (0 : E) ∈ closedBall (0 : E) R_Y := by
    simpa only [mem_closedBall_zero_iff, norm_zero]
  have hY_mem : ∀ p, Y p ∈ closedBall (0 : E) R_Y := fun p ↦ by
    simpa only [mem_closedBall_zero_iff] using hY_bd p
  have h_sup : ∀ p, ‖F_map (Y p)‖ ≤ ‖F_map 0‖ + M₁ * R_Y := fun p ↦ by
    calc
      ‖F_map (Y p)‖ ≤ ‖F_map 0‖ + ‖F_map (Y p) - F_map 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖F_map 0‖ + M₁ * ‖Y p - 0‖ := by
            gcongr
            exact hmvt (Y p) (hY_mem p) 0 h0_mem
      _ ≤ ‖F_map 0‖ + M₁ * R_Y := by
            rw [sub_zero]
            gcongr
            exact hY_bd p
  have h_hold : ∀ p q, ‖F_map (Y p) - F_map (Y q)‖ ≤ (M₁ * H_Y) * dist p q ^ (α : ℝ) :=
    fun p q ↦ by
      calc
        ‖F_map (Y p) - F_map (Y q)‖ ≤ M₁ * ‖Y p - Y q‖ := hmvt (Y p) (hY_mem p) (Y q) (hY_mem q)
        _ ≤ M₁ * (H_Y * dist p q ^ (α : ℝ)) := mul_le_mul_of_nonneg_left (hY_hold p q) hM₁
        _ = (M₁ * H_Y) * dist p q ^ (α : ℝ) := (mul_assoc _ _ _).symm
  simpa only [add_assoc] using
    mk_holderSpace_of_bounds hα (fun p ↦ F_map (Y p))
      (add_nonneg (norm_nonneg _) (mul_nonneg hM₁ hRY)) (mul_nonneg hM₁ hHY) h_sup h_hold

/-- Hadamard integral difference quotient estimate in `HolderSpace` for a `C²` map evaluated at
two bounded Hölder maps. -/
lemma hadamard_eval_diffQuot_holderSpace {α : ℝ≥0} (hα : 0 < α)
    {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E → F} {R_Y M₁ M₂ H_Y M_d H_d : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hHY : 0 ≤ H_Y) (hMd : 0 ≤ M_d) (hHd : 0 ≤ H_d)
    (hG_cd : ∀ y ∈ closedBall (0 : E) R_Y, ContDiffAt ℝ 2 G y)
    (hG_d1 : ∀ y ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ G y‖ ≤ M₁)
    (hG_d2 : ∀ y ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ M₂)
    (Y₁ Y₂ : X → E) {h : ℝ} (hh : h ≠ 0)
    (hY₁_bd : ∀ p, ‖Y₁ p‖ ≤ R_Y) (hY₂_bd : ∀ p, ‖Y₂ p‖ ≤ R_Y)
    (hY₁_hold : ∀ p q, ‖Y₁ p - Y₁ q‖ ≤ H_Y * dist p q ^ (α : ℝ))
    (hY₂_hold : ∀ p q, ‖Y₂ p - Y₂ q‖ ≤ H_Y * dist p q ^ (α : ℝ))
    (hd_bd : ∀ p, ‖Y₁ p - Y₂ p‖ ≤ M_d * |h|)
    (hd_hold : ∀ p q, ‖h⁻¹ • (Y₁ p - Y₂ p) - h⁻¹ • (Y₁ q - Y₂ q)‖ ≤
      H_d * dist p q ^ (α : ℝ)) :
    ∃ dg : HolderSpace α X F,
      (∀ p, dg p = h⁻¹ • (G (Y₁ p) - G (Y₂ p))) ∧
      ‖dg‖ ≤ M₁ * M_d + M₂ * M_d * H_Y + M₁ * H_d := by
  let seg (θ : ℝ) (p : X) : E := (1 - θ) • Y₂ p + θ • Y₁ p
  let Δ (p : X) : E := h⁻¹ • (Y₁ p - Y₂ p)
  have hseg_mem : ∀ θ ∈ uIcc (0 : ℝ) 1, ∀ p, seg θ p ∈ closedBall (0 : E) R_Y := by
    intro θ hθ p
    rw [uIcc_of_le (zero_le_one' ℝ)] at hθ
    rw [mem_closedBall_zero_iff]
    calc
      ‖seg θ p‖ ≤ ‖(1 - θ) • Y₂ p‖ + ‖θ • Y₁ p‖ := norm_add_le _ _
      _ = (1 - θ) * ‖Y₂ p‖ + θ * ‖Y₁ p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
              Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * R_Y + θ * R_Y :=
            add_le_add (mul_le_mul_of_nonneg_left (hY₂_bd p) (sub_nonneg.mpr hθ.2))
              (mul_le_mul_of_nonneg_left (hY₁_bd p) hθ.1)
      _ = R_Y := by ring
  have hΔ_bd : ∀ p, ‖Δ p‖ ≤ M_d := fun p ↦ by
    dsimp only [Δ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      |h|⁻¹ * ‖Y₁ p - Y₂ p‖ ≤ |h|⁻¹ * (M_d * |h|) :=
        mul_le_mul_of_nonneg_left (hd_bd p) (inv_nonneg.mpr (abs_nonneg h))
      _ = M_d := by
            rw [mul_comm M_d |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  have hseg_deriv : ∀ p θ, HasDerivAt (fun t ↦ seg t p) (Y₁ p - Y₂ p) θ := by
    intro p θ
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • Y₂ p) ((-1 : ℝ) • Y₂ p) θ :=
      ((hasDerivAt_id θ).const_sub 1).smul_const (Y₂ p)
    have h2 : HasDerivAt (fun t : ℝ ↦ t • Y₁ p) ((1 : ℝ) • Y₁ p) θ :=
      (hasDerivAt_id θ).smul_const (Y₁ p)
    convert h1.add h2 using 1
    simp only [neg_smul, one_smul]
    abel
  have h_seg_fderiv_cont : ∀ p (v : E),
      ContinuousOn (fun θ ↦ fderiv ℝ G (seg θ p) v) (uIcc 0 1) := by
    intro p v θ hθ
    have h_fderiv_cont : ContinuousAt (fderiv ℝ G) (seg θ p) :=
      ((hG_cd (seg θ p) (hseg_mem θ hθ p)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have h_seg_cont : ContinuousAt (fun t ↦ seg t p) θ := (hseg_deriv p θ).continuousAt
    have h_comp : ContinuousAt (fun t ↦ fderiv ℝ G (seg t p)) θ :=
      ContinuousAt.comp (g := fderiv ℝ G) (f := fun t ↦ seg t p) h_fderiv_cont h_seg_cont
    exact ((ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.comp h_comp).continuousWithinAt
  have h_ftc : ∀ p, G (Y₁ p) - G (Y₂ p) =
      ∫ θ in (0 : ℝ)..1, fderiv ℝ G (seg θ p) (Y₁ p - Y₂ p) := by
    intro p
    have h_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ G (seg t p)) (fderiv ℝ G (seg θ p) (Y₁ p - Y₂ p)) θ := by
      intro θ hθ
      have hG_diff : DifferentiableAt ℝ G (seg θ p) :=
        (hG_cd (seg θ p) (hseg_mem θ hθ p)).differentiableAt (by norm_num)
      exact hG_diff.hasFDerivAt.comp_hasDerivAt θ (hseg_deriv p θ)
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (h_seg_fderiv_cont p (Y₁ p - Y₂ p)).intervalIntegrable
    simpa only [seg, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] using h_int.symm
  have h_rep : ∀ p, h⁻¹ • (G (Y₁ p) - G (Y₂ p)) =
      ∫ θ in (0 : ℝ)..1, fderiv ℝ G (seg θ p) (Δ p) := by
    intro p
    rw [h_ftc p, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Δ]
    rw [ContinuousLinearMap.map_smul]
  have h_integrable : ∀ p, IntervalIntegrable (fun θ ↦ fderiv ℝ G (seg θ p) (Δ p))
      MeasureTheory.volume 0 1 := fun p ↦ (h_seg_fderiv_cont p (Δ p)).intervalIntegrable
  have h_sup : ∀ p, ‖h⁻¹ • (G (Y₁ p) - G (Y₂ p))‖ ≤ M₁ * M_d := fun p ↦ by
    rw [h_rep p]
    have h_bd : ∀ θ ∈ uIoc (0 : ℝ) 1, ‖fderiv ℝ G (seg θ p) (Δ p)‖ ≤ M₁ * M_d := fun θ hθ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hG_d1 _ (hseg_mem θ (uIoc_subset_uIcc hθ) p)) (hΔ_bd p) (norm_nonneg _) hM₁)
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h_bd
  have h_fderiv_mvt : ∀ y₁ ∈ closedBall (0 : E) R_Y, ∀ y₂ ∈ closedBall (0 : E) R_Y,
      ‖fderiv ℝ G y₁ - fderiv ℝ G y₂‖ ≤ M₂ * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦
    (convex_closedBall (0 : E) R_Y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (((hG_cd y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      hG_d2 hy₂ hy₁
  have h_hold : ∀ p q, ‖h⁻¹ • (G (Y₁ p) - G (Y₂ p)) - h⁻¹ • (G (Y₁ q) - G (Y₂ q))‖ ≤
      (M₂ * M_d * H_Y + M₁ * H_d) * dist p q ^ (α : ℝ) := fun p q ↦ by
    rw [h_rep p, h_rep q, ← intervalIntegral.integral_sub (h_integrable p) (h_integrable q)]
    have h_bd : ∀ θ ∈ uIoc (0 : ℝ) 1,
        ‖fderiv ℝ G (seg θ p) (Δ p) - fderiv ℝ G (seg θ q) (Δ q)‖ ≤
          (M₂ * M_d * H_Y + M₁ * H_d) * dist p q ^ (α : ℝ) := by
      intro θ hθ
      have hθ_icc : θ ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hθ
      have hθ01 : θ ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ hθ_icc
      have h_split : fderiv ℝ G (seg θ p) (Δ p) - fderiv ℝ G (seg θ q) (Δ q) =
          (fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)) (Δ p) +
            fderiv ℝ G (seg θ q) (Δ p - Δ q) := by
        simp only [_root_.sub_apply, map_sub]
        abel
      have h_seg_diff : ‖seg θ p - seg θ q‖ ≤ H_Y * dist p q ^ (α : ℝ) := by
        have h_eq : seg θ p - seg θ q = (1 - θ) • (Y₂ p - Y₂ q) + θ • (Y₁ p - Y₁ q) := by
          simp only [seg, smul_sub]
          abel
        rw [h_eq]
        calc
          ‖(1 - θ) • (Y₂ p - Y₂ q) + θ • (Y₁ p - Y₁ q)‖
              ≤ ‖(1 - θ) • (Y₂ p - Y₂ q)‖ + ‖θ • (Y₁ p - Y₁ q)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖Y₂ p - Y₂ q‖ + θ * ‖Y₁ p - Y₁ q‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ01.2),
                  Real.norm_of_nonneg hθ01.1]
          _ ≤ (1 - θ) * (H_Y * dist p q ^ (α : ℝ)) + θ * (H_Y * dist p q ^ (α : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hY₂_hold p q) (sub_nonneg.mpr hθ01.2))
                  (mul_le_mul_of_nonneg_left (hY₁_hold p q) hθ01.1)
          _ = H_Y * dist p q ^ (α : ℝ) := by ring
      have h_term1 : ‖(fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)) (Δ p)‖ ≤
          M₂ * M_d * H_Y * dist p q ^ (α : ℝ) := by
        calc
          ‖(fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)) (Δ p)‖
              ≤ ‖fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)‖ * ‖Δ p‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M₂ * ‖seg θ p - seg θ q‖) * M_d :=
                mul_le_mul (h_fderiv_mvt _ (hseg_mem θ hθ_icc p) _ (hseg_mem θ hθ_icc q))
                  (hΔ_bd p) (norm_nonneg _) (mul_nonneg hM₂ (norm_nonneg _))
          _ ≤ (M₂ * (H_Y * dist p q ^ (α : ℝ))) * M_d :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_seg_diff hM₂) hMd
          _ = M₂ * M_d * H_Y * dist p q ^ (α : ℝ) := by ring
      have h_term2 : ‖fderiv ℝ G (seg θ q) (Δ p - Δ q)‖ ≤
          M₁ * H_d * dist p q ^ (α : ℝ) := by
        calc
          ‖fderiv ℝ G (seg θ q) (Δ p - Δ q)‖
              ≤ ‖fderiv ℝ G (seg θ q)‖ * ‖Δ p - Δ q‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₁ * (H_d * dist p q ^ (α : ℝ)) :=
                mul_le_mul (hG_d1 _ (hseg_mem θ hθ_icc q)) (hd_hold p q) (norm_nonneg _) hM₁
          _ = M₁ * H_d * dist p q ^ (α : ℝ) := (mul_assoc _ _ _).symm
      rw [h_split]
      calc
        ‖(fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)) (Δ p) + fderiv ℝ G (seg θ q) (Δ p - Δ q)‖
            ≤ ‖(fderiv ℝ G (seg θ p) - fderiv ℝ G (seg θ q)) (Δ p)‖ +
                ‖fderiv ℝ G (seg θ q) (Δ p - Δ q)‖ := norm_add_le _ _
        _ ≤ M₂ * M_d * H_Y * dist p q ^ (α : ℝ) + M₁ * H_d * dist p q ^ (α : ℝ) :=
              add_le_add h_term1 h_term2
        _ = (M₂ * M_d * H_Y + M₁ * H_d) * dist p q ^ (α : ℝ) := (add_mul _ _ _).symm
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h_bd
  simpa only [add_assoc] using
    mk_holderSpace_of_bounds hα (fun p ↦ h⁻¹ • (G (Y₁ p) - G (Y₂ p)))
      (mul_nonneg hM₁ hMd) (add_nonneg (mul_nonneg (mul_nonneg hM₂ hMd) hHY) (mul_nonneg hM₁ hHd))
      h_sup h_hold

/-- Quantitative `HolderSpace` bound for directional Fréchet derivatives
`p ↦ fderiv ℝ F_ext (Y p) v` when `F_ext` is `C²` on a closed ball containing `Y`. -/
lemma fderiv_apply_holderSpace {α : ℝ≥0} (hα : 0 < α)
    {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_ext : E → F} {M₂ R_Y H_Y : ℝ} (hM₂ : 0 ≤ M₂) (hRY : 0 ≤ R_Y) (hHY : 0 ≤ H_Y)
    (hF_cd : ∀ q ∈ closedBall (0 : E) R_Y, ContDiffAt ℝ 2 F_ext q)
    (hF_d2 : ∀ q ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ (fderiv ℝ F_ext) q‖ ≤ M₂)
    (Y : X → E)
    (hY_bd : ∀ p, ‖Y p‖ ≤ R_Y)
    (hY_hold : ∀ p q, ‖Y p - Y q‖ ≤ H_Y * dist p q ^ (α : ℝ)) (v : E) :
    ∃ fv : HolderSpace α X F,
      (∀ p, fv p = fderiv ℝ F_ext (Y p) v) ∧
      ‖fv‖ ≤ ‖fderiv ℝ F_ext 0 v‖ + (M₂ * ‖v‖) * R_Y + (M₂ * ‖v‖) * H_Y := by
  let F_map (z : E) : F := fderiv ℝ F_ext z v
  have h_hasFDeriv : ∀ q ∈ closedBall (0 : E) R_Y,
      HasFDerivAt F_map ((ContinuousLinearMap.apply ℝ F v).comp
        (fderiv ℝ (fderiv ℝ F_ext) q)) q := fun q hq ↦ by
    have h_diff : DifferentiableAt ℝ (fderiv ℝ F_ext) q :=
      ((hF_cd q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp q h_diff.hasFDerivAt
  have hF_diff : ∀ q ∈ closedBall (0 : E) R_Y, DifferentiableAt ℝ F_map q :=
    fun q hq ↦ (h_hasFDeriv q hq).differentiableAt
  have hF_d1 : ∀ q ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ F_map q‖ ≤ M₂ * ‖v‖ := fun q hq ↦ by
    rw [(h_hasFDeriv q hq).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂ (norm_nonneg v)) fun w ↦ ?_
    calc
      ‖((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ F_ext) q)) w‖
          = ‖(fderiv ℝ (fderiv ℝ F_ext) q w) v‖ := rfl
      _ ≤ ‖fderiv ℝ (fderiv ℝ F_ext) q w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F_ext) q‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ (M₂ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hF_d2 q hq) (norm_nonneg w)) (norm_nonneg v)
      _ = M₂ * ‖v‖ * ‖w‖ := by ring
  exact holderSpace_eval_contDiff_of_holder hα (mul_nonneg hM₂ (norm_nonneg v)) hRY hHY
    hF_diff hF_d1 Y hY_bd hY_hold

/-- Uniform closed-ball derivative bounds for difference quotients of directional Fréchet
derivatives `p ↦ fderiv ℝ F_ext (Y p) v` when `F_ext` is `C³` on a finite-dimensional closed
ball. -/
lemma exists_fderiv_apply_closedBall_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {F_ext : E → F} {R : ℝ} (hR : 0 ≤ R)
    (hF_cd : ∀ q ∈ closedBall (0 : E) R, ContDiffAt ℝ 3 F_ext q) :
    ∃ M₂ M₃ : ℝ, 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ {X : Type u} [MetricSpace X] {α : ℝ≥0}, 0 < α →
        ∀ (v : E) {H_Y M_d H_d : ℝ},
          0 ≤ H_Y → 0 ≤ M_d → 0 ≤ H_d →
          ∀ (Y₁ Y₂ : X → E) {h : ℝ}, h ≠ 0 →
          (∀ p, ‖Y₁ p‖ ≤ R) → (∀ p, ‖Y₂ p‖ ≤ R) →
          (∀ p q, ‖Y₁ p - Y₁ q‖ ≤ H_Y * dist p q ^ (α : ℝ)) →
          (∀ p q, ‖Y₂ p - Y₂ q‖ ≤ H_Y * dist p q ^ (α : ℝ)) →
          (∀ p, ‖Y₁ p - Y₂ p‖ ≤ M_d * |h|) →
          (∀ p q, ‖h⁻¹ • (Y₁ p - Y₂ p) - h⁻¹ • (Y₁ q - Y₂ q)‖ ≤
            H_d * dist p q ^ (α : ℝ)) →
          ∃ dFv : HolderSpace α X F,
            (∀ p, dFv p = h⁻¹ • (fderiv ℝ F_ext (Y₁ p) v - fderiv ℝ F_ext (Y₂ p) v)) ∧
            ‖dFv‖ ≤
              (M₂ * ‖v‖) * M_d + (M₃ * ‖v‖) * M_d * H_Y + (M₂ * ‖v‖) * H_d := by
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have h0_mem : (0 : E) ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall_zero_iff, norm_zero]
  have hne : (closedBall (0 : E) R).Nonempty := ⟨0, h0_mem⟩
  have hcd1 : ∀ q ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 (fderiv ℝ F_ext) q :=
    fun q hq ↦ (hF_cd q hq).fderiv_right (m := 2) (by norm_num)
  have hcont2 : ContinuousOn (fun q ↦ ‖fderiv ℝ (fderiv ℝ F_ext) q‖) (closedBall (0 : E) R) :=
    fun q hq ↦
      ((hcd1 q hq).fderiv_right (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  have hcont3 : ContinuousOn (fun q ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) q‖)
      (closedBall (0 : E) R) :=
    fun q hq ↦
      (((hcd1 q hq).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨q₂, hq₂_mem, hq₂_max⟩ := hK.exists_isMaxOn hne hcont2
  obtain ⟨q₃, hq₃_mem, hq₃_max⟩ := hK.exists_isMaxOn hne hcont3
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ F_ext) q₂‖
  let M₃ : ℝ := ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) q₃‖
  refine ⟨M₂, M₃, norm_nonneg _, norm_nonneg _, fun {X} _ {α} hα v {H_Y M_d H_d}
      hHY hMd hHd Y₁ Y₂ {h} hh hY₁_bd hY₂_bd hY₁_hold hY₂_hold hd_bd hd_hold ↦ ?_⟩
  let G_v (z : E) : F := fderiv ℝ F_ext z v
  have hG_cd : ∀ y ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 G_v y := fun y hy ↦
    (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp y (hcd1 y hy)
  have hG_hasFDeriv : ∀ z, DifferentiableAt ℝ (fderiv ℝ F_ext) z →
      HasFDerivAt G_v ((ContinuousLinearMap.apply ℝ F v).comp
        (fderiv ℝ (fderiv ℝ F_ext) z)) z := fun z hz ↦
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hz.hasFDerivAt
  have hG_d1 : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ G_v y‖ ≤ M₂ * ‖v‖ := fun y hy ↦ by
    have hy_diff : DifferentiableAt ℝ (fderiv ℝ F_ext) y :=
      (hcd1 y hy).differentiableAt (by norm_num)
    rw [(hG_hasFDeriv y hy_diff).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (norm_nonneg v)) fun w ↦ ?_
    calc
      ‖((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ F_ext) y)) w‖
          = ‖(fderiv ℝ (fderiv ℝ F_ext) y w) v‖ := rfl
      _ ≤ ‖fderiv ℝ (fderiv ℝ F_ext) y w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F_ext) y‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ (M₂ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hq₂_max hy) (norm_nonneg w)) (norm_nonneg v)
      _ = M₂ * ‖v‖ * ‖w‖ := by ring
  have hG_d2 : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ G_v) y‖ ≤ M₃ * ‖v‖ :=
    fun y hy ↦ by
      let evComp : (E →L[ℝ] (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F) :=
        ContinuousLinearMap.compL ℝ E (E →L[ℝ] F) F (ContinuousLinearMap.apply ℝ F v)
      have h_ev_eq : fderiv ℝ G_v =ᶠ[nhds y] fun z ↦ evComp (fderiv ℝ (fderiv ℝ F_ext) z) := by
        have h_near : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 (fderiv ℝ F_ext) z :=
          (hcd1 y hy).eventually (by simp)
        filter_upwards [h_near] with z hz
        exact (hG_hasFDeriv z (hz.differentiableAt (by norm_num))).fderiv
      have h_diff2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F_ext)) y :=
        ((hcd1 y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h_has2 : HasFDerivAt (fderiv ℝ G_v)
          (evComp.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y)) y :=
        (evComp.hasFDerivAt.comp y h_diff2.hasFDerivAt).congr_of_eventuallyEq h_ev_eq
      rw [h_has2.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg _) (norm_nonneg v)) fun w₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg v)) (norm_nonneg w₁)) fun w₂ ↦ ?_
      calc
        ‖((evComp.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y)) w₁) w₂‖
            = ‖(((fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y w₁) w₂) v)‖ := rfl
        _ ≤ ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y w₁) w₂‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y w₁‖ * ‖w₂‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ F_ext)) y‖ * ‖w₁‖) * ‖w₂‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w₂))
                (norm_nonneg v)
        _ ≤ ((M₃ * ‖w₁‖) * ‖w₂‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hq₃_max hy) (norm_nonneg w₁)) (norm_nonneg w₂))
                (norm_nonneg v)
        _ = M₃ * ‖v‖ * ‖w₁‖ * ‖w₂‖ := by ring
  exact hadamard_eval_diffQuot_holderSpace hα
    (mul_nonneg (norm_nonneg _) (norm_nonneg v)) (mul_nonneg (norm_nonneg _) (norm_nonneg v))
    hHY hMd hHd hG_cd hG_d1 hG_d2 Y₁ Y₂ hh hY₁_bd hY₂_bd hY₁_hold hY₂_hold hd_bd hd_hold

/-- Global pointwise and Hölder difference bounds for multiplication by a `HolderSpace` cutoff
supported in `closedBall x₀ r_cut` along a `1`-Lipschitz projection `π : X → Z`. -/
lemma holder_cutoff_smul_of_bound {α : ℝ≥0}
    {X Z E : Type*} [MetricSpace X] [PseudoMetricSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : X → Z} (hπ : LipschitzWith 1 π)
    (x₀ : Z) (r_cut : ℝ) {δ R_f H_f : ℝ} (hδ : 0 < δ) (hRf : 0 ≤ R_f) (hHf : 0 ≤ H_f)
    (χs_hs : HolderSpace α X ℝ) (χ_s : Z → ℝ)
    (hχ_eq : ∀ p, χs_hs p = χ_s (π p))
    (hχ_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1)
    (hχ_supp : tsupport χ_s ⊆ closedBall x₀ r_cut)
    (f : X → E)
    (hf_bd : ∀ p, π p ∈ closedBall x₀ (r_cut + δ) → ‖f p‖ ≤ R_f)
    (hf_hold : ∀ p q, dist p q < δ →
      π p ∈ closedBall x₀ (r_cut + δ) → π q ∈ closedBall x₀ (r_cut + δ) →
      ‖f p - f q‖ ≤ H_f * dist p q ^ (α : ℝ)) :
    (∀ p, ‖χ_s (π p) • f p‖ ≤ R_f) ∧
    (∀ p q, ‖χ_s (π p) • f p - χ_s (π q) • f q‖ ≤
      (2 * R_f / δ ^ (α : ℝ) + ‖χs_hs‖ * R_f + H_f) * dist p q ^ (α : ℝ)) := by
  have hχ_zero : ∀ x, x ∉ closedBall x₀ r_cut → χ_s x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem)
  have h_pt : ∀ p, ‖χ_s (π p) • f p‖ ≤ R_f := fun p ↦ by
    by_cases hp : π p ∈ closedBall x₀ r_cut
    · have hp_enlarged : π p ∈ closedBall x₀ (r_cut + δ) :=
        closedBall_subset_closedBall (by linarith) hp
      have hχ_abs : ‖χ_s (π p)‖ ≤ 1 := by
        have h01 := hχ_01 (π p)
        rw [Real.norm_of_nonneg h01.1]
        exact h01.2
      rw [norm_smul]
      simpa only [one_mul] using mul_le_mul hχ_abs (hf_bd p hp_enlarged) (norm_nonneg _) zero_le_one
    · rw [hχ_zero (π p) hp, zero_smul, norm_zero]
      exact hRf
  refine ⟨h_pt, fun p q ↦ ?_⟩
  have hC_nonneg : 0 ≤ 2 * R_f / δ ^ (α : ℝ) + ‖χs_hs‖ * R_f + H_f :=
    add_nonneg (add_nonneg (div_nonneg (mul_nonneg zero_le_two hRf)
      (Real.rpow_nonneg hδ.le _)) (mul_nonneg (norm_nonneg _) hRf)) hHf
  by_cases hdist : δ ≤ dist p q
  · have hδ_pow : δ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ.le hdist α.coe_nonneg
    have hδ_pos : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
    calc
      ‖χ_s (π p) • f p - χ_s (π q) • f q‖
          ≤ ‖χ_s (π p) • f p‖ + ‖χ_s (π q) • f q‖ := norm_sub_le _ _
      _ ≤ R_f + R_f := add_le_add (h_pt p) (h_pt q)
      _ = (2 * R_f / δ ^ (α : ℝ)) * δ ^ (α : ℝ) := by
            rw [two_mul, div_mul_cancel₀ _ hδ_pos.ne']
      _ ≤ (2 * R_f / δ ^ (α : ℝ)) * dist p q ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hδ_pow (div_nonneg (mul_nonneg zero_le_two hRf) hδ_pos.le)
      _ ≤ (2 * R_f / δ ^ (α : ℝ) + ‖χs_hs‖ * R_f + H_f) * dist p q ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
            linarith [mul_nonneg (norm_nonneg χs_hs) hRf]
  · rw [not_le] at hdist
    by_cases h_out : π p ∉ closedBall x₀ r_cut ∧ π q ∉ closedBall x₀ r_cut
    · rw [hχ_zero (π p) h_out.1, hχ_zero (π q) h_out.2, zero_smul, zero_smul, sub_zero, norm_zero]
      exact mul_nonneg hC_nonneg (Real.rpow_nonneg dist_nonneg _)
    · have h_both_enlarged : π p ∈ closedBall x₀ (r_cut + δ) ∧ π q ∈ closedBall x₀ (r_cut + δ) := by
        have hπ_dist : dist (π p) (π q) ≤ dist p q := by
          simpa only [NNReal.coe_one, one_mul] using hπ.dist_le_mul p q
        rcases not_and_or.mp h_out with hp_in | hq_in
        · rw [not_not] at hp_in
          refine ⟨closedBall_subset_closedBall (by linarith) hp_in, ?_⟩
          rw [mem_closedBall]
          calc
            dist (π q) x₀ ≤ dist (π q) (π p) + dist (π p) x₀ := dist_triangle _ _ _
            _ = dist (π p) (π q) + dist (π p) x₀ := by rw [dist_comm]
            _ ≤ dist p q + r_cut := add_le_add hπ_dist (mem_closedBall.mp hp_in)
            _ ≤ r_cut + δ := by linarith
        · rw [not_not] at hq_in
          refine ⟨?_, closedBall_subset_closedBall (by linarith) hq_in⟩
          rw [mem_closedBall]
          calc
            dist (π p) x₀ ≤ dist (π p) (π q) + dist (π q) x₀ := dist_triangle _ _ _
            _ ≤ dist p q + r_cut := add_le_add hπ_dist (mem_closedBall.mp hq_in)
            _ ≤ r_cut + δ := by linarith
      have h_split : χ_s (π p) • f p - χ_s (π q) • f q =
          (χ_s (π p) - χ_s (π q)) • f p + χ_s (π q) • (f p - f q) := by
        rw [sub_smul, smul_sub]
        abel
      have hχ_diff : ‖χ_s (π p) - χ_s (π q)‖ ≤ ‖χs_hs‖ * dist p q ^ (α : ℝ) := by
        simpa only [hχ_eq] using holderSpace_norm_sub_le χs_hs p q
      have hχ_q_abs : ‖χ_s (π q)‖ ≤ 1 := by
        have h01 := hχ_01 (π q)
        rw [Real.norm_of_nonneg h01.1]
        exact h01.2
      rw [h_split]
      calc
        ‖(χ_s (π p) - χ_s (π q)) • f p + χ_s (π q) • (f p - f q)‖
            ≤ ‖(χ_s (π p) - χ_s (π q)) • f p‖ + ‖χ_s (π q) • (f p - f q)‖ := norm_add_le _ _
        _ = ‖χ_s (π p) - χ_s (π q)‖ * ‖f p‖ + ‖χ_s (π q)‖ * ‖f p - f q‖ := by
              rw [norm_smul, norm_smul]
        _ ≤ (‖χs_hs‖ * dist p q ^ (α : ℝ)) * R_f + 1 * (H_f * dist p q ^ (α : ℝ)) :=
              add_le_add
                (mul_le_mul hχ_diff (hf_bd p h_both_enlarged.1) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
                (mul_le_mul hχ_q_abs (hf_hold p q hdist h_both_enlarged.1 h_both_enlarged.2)
                  (norm_nonneg _) zero_le_one)
        _ = (‖χs_hs‖ * R_f + H_f) * dist p q ^ (α : ℝ) := by ring
        _ ≤ (2 * R_f / δ ^ (α : ℝ) + ‖χs_hs‖ * R_f + H_f) * dist p q ^ (α : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
              linarith [div_nonneg (mul_nonneg zero_le_two hRf) (Real.rpow_nonneg hδ.le (α : ℝ))]

end PaperLib.Analysis.Holder
