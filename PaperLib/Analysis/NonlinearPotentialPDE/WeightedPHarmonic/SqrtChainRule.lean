/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

/-!
# Euclidean `W^{1,2}` Norm Chain Rule

This module proves the Euclidean $W^{1,2}$ chain rule
`Manifold.hasWeakFDerivOn_sqrt_sum_sq` for the Euclidean norm
$\sqrt{\sum_{j=0}^d u_j^2}$ of a tuple of $W^{1,2}(B_{2r}(y_0))$ functions on the smaller
ball $B_r(y_0)$, via smooth $\delta$-regularization $S_\delta(v) = \sqrt{\sum_j v_j^2 + \delta^2}$
and dominated convergence.

## Main declarations

* `Manifold.hasWeakFDerivOn_sqrt_sum_sq`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace Manifold

section SqrtSumSq

private lemma norm_inv_sqrt_sum_smul_le {d : ℕ} {s : ℝ} (hs_pos : 0 < s)
    (v : Fin (d + 1) → ℝ) (w : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)))
    (hs_ge : ∑ j, v j ^ 2 ≤ s ^ 2) :
    ‖s⁻¹ • ∑ j, v j • w j‖ ≤ ∑ j, ‖w j‖ := by
  rw [Finset.smul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs_pos]
  refine mul_le_of_le_one_left (norm_nonneg _) ((inv_mul_le_iff₀ hs_pos).mpr ?_)
  rw [mul_one, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hs_pos.le]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun m _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans hs_ge)

private lemma exists_common_subseq_ae_tuple {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d + 1)))}
    {f : ∀ _ : Fin (d + 1), ℕ → Lp ℝ 2 ν} {f₀ : ∀ _ : Fin (d + 1), Lp ℝ 2 ν}
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 (f₀ j))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ j, ∀ᵐ z ∂ν, Tendsto (fun m ↦ f j (ns m) z) atTop (𝓝 (f₀ j z)) := by
  have haux : ∀ k : ℕ, k ≤ d + 1 → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ j : Fin (d + 1), j.1 < k →
        ∀ᵐ z ∂ν, Tendsto (fun m ↦ f j (ns m) z) atTop (𝓝 (f₀ j z)) := by
    intro k hk
    induction k with
    | zero => exact ⟨id, strictMono_id, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      obtain ⟨ns₁, hns₁, hae₁⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin (d + 1) := ⟨k, hk⟩
      obtain ⟨ns₂, hns₂, hae₂⟩ :=
        (tendstoInMeasure_of_tendsto_Lp ((hf jk).comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
      refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hae₁ j hlt).mono fun z hz ↦ hz.comp hns₂.tendsto_atTop
      · have hjeq : j = jk := Fin.ext heq; subst hjeq; exact hae₂
  obtain ⟨ns, hns, hae⟩ := haux (d + 1) le_rfl
  exact ⟨ns, hns, fun j ↦ hae j j.2⟩

private lemma hasWeakFDerivOn_sqrt_sum_sq_reg {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {r : ℝ} (hr : 0 < r)
    (u : Fin (d + 1) → TauCeti.W1p volume ⟨ball y₀ (2 * r), isOpen_ball⟩ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball y₀ r, isOpen_ball⟩
    let B₂ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball y₀ (2 * r), isOpen_ball⟩
    let hB₁₂ : B₁ ≤ B₂ := SetLike.coe_subset_coe.mp (ball_subset_ball (by linarith))
    let w : Fin (d + 1) → TauCeti.W1p volume B₁ 2 := fun j ↦ TauCeti.W1p.restrictL hB₁₂ (u j)
    TauCeti.HasWeakFDerivOn volume B₁
      (fun z ↦ Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ ^ 2))
      (fun z ↦ innerSL ℝ
        ((Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ ^ 2))⁻¹ •
          ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)) := by
  intro B₁ B₂ hB₁₂ w
  have hB₁_cl : IsCompact (closure (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    change IsCompact (closure (ball y₀ r))
    rw [closure_ball y₀ hr.ne']; exact isCompact_closedBall y₀ r
  have hB₁_sub : closure (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ B₂ := by
    change closure (ball y₀ r) ⊆ ball y₀ (2 * r)
    rw [closure_ball y₀ hr.ne']; exact closedBall_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have happrox : ∀ j, ∃ φ : ℕ → 𝓓(B₂, ℝ),
      Tendsto (fun m ↦ TauCeti.W1p.restrictL hB₁₂ (TauCeti.W1p.ofTestFunctionₗ volume B₂ 2 (φ m)))
        atTop (𝓝 (w j)) := fun j ↦ by
    obtain ⟨a, ha_mem, ha⟩ := mem_closure_iff_seq_limit.mp
      (TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ ENNReal.ofNat_ne_top
        hB₁_cl hB₁_sub (u j))
    have ha_ex : ∀ m, ∃ φ : 𝓓(B₂, ℝ),
        TauCeti.W1p.restrictL hB₁₂ (TauCeti.W1p.ofTestFunctionₗ volume B₂ 2 φ) = a m :=
      fun m ↦ ha_mem m
    choose φ hφ using ha_ex
    exact ⟨φ, ha.congr fun m ↦ (hφ m).symm⟩
  choose φ hφ using happrox
  let a : Fin (d + 1) → ℕ → TauCeti.W1p volume B₁ 2 :=
    fun j m ↦ TauCeti.W1p.restrictL hB₁₂ (TauCeti.W1p.ofTestFunctionₗ volume B₂ 2 (φ j m))
  have hval_lim : ∀ j, Tendsto (fun m ↦ TauCeti.W1p.value (a j m)) atTop
      (𝓝 (TauCeti.W1p.value (w j))) := fun j ↦ by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      (TauCeti.W1p.valueL.continuous.tendsto (w j)).comp (hφ j)
  have hgrad_lim : ∀ j, Tendsto (fun m ↦ TauCeti.W1p.gradient (a j m)) atTop
      (𝓝 (TauCeti.W1p.gradient (w j))) := fun j ↦ by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL.continuous.tendsto (w j)).comp (hφ j)
  obtain ⟨ns, hns, hns_ae⟩ := exists_common_subseq_ae_tuple hval_lim
  refine ?_
  · let S : (Fin (d + 1) → ℝ) → ℝ := fun v ↦ Real.sqrt ((∑ j, v j ^ 2) + δ ^ 2)
    have hS_pos : ∀ v : Fin (d + 1) → ℝ, 0 < (∑ j, v j ^ 2) + δ ^ 2 := fun v ↦
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hδ)
    have hcoeff_bd : ∀ (v : Fin (d + 1) → ℝ) (j : Fin (d + 1)), |(S v)⁻¹ * v j| ≤ 1 := fun v j ↦ by
      rw [abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (hS_pos v)), inv_mul_le_iff₀
        (Real.sqrt_pos.mpr (hS_pos v)), mul_one, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k))
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right (sq_nonneg δ)))
    have hS_lip : ∀ v₁ v₂ : Fin (d + 1) → ℝ, |S v₁ - S v₂| ≤ ∑ j, |v₁ j - v₂ j| := fun v₁ v₂ ↦ by
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ S ((1 - s) • v₂ + s • v₁))
          (∑ j, ((S ((1 - t) • v₂ + t • v₁))⁻¹ * (((1 - t) • v₂ + t • v₁) j)) *
            (v₁ j - v₂ j)) t := fun t ↦ by
        have hsum_d : HasDerivAt (fun s : ℝ ↦ (∑ j, ((1 - s) * v₂ j + s * v₁ j) ^ 2) + δ ^ 2)
            (∑ j, 2 * ((1 - t) * v₂ j + t * v₁ j) * (v₁ j - v₂ j)) t := by
          refine HasDerivAt.add_const (δ ^ 2) (HasDerivAt.fun_sum fun j _ ↦ ?_)
          have hl : HasDerivAt (fun s : ℝ ↦ (1 - s) * v₂ j + s * v₁ j) (v₁ j - v₂ j) t :=
            ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (v₂ j)).add
              ((hasDerivAt_id t).mul_const (v₁ j))).congr_deriv (by ring)
          exact (hl.pow 2).congr_deriv (by norm_num)
        refine (hsum_d.sqrt (hS_pos _).ne').congr_deriv ?_
        dsimp only [S]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpos : (0 : ℝ) < Real.sqrt ((∑ j, ((1 - t) * v₂ j + t * v₁ j) ^ 2) + δ ^ 2) :=
          Real.sqrt_pos.mpr (hS_pos _)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hpos.ne']
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖∑ j, ((S ((1 - t) • v₂ + t • v₁))⁻¹ * (((1 - t) • v₂ + t • v₁) j)) *
            (v₁ j - v₂ j)‖ ≤ ∑ j, |v₁ j - v₂ j| := fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hcoeff_bd _ j))
      simpa [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (hd t).hasDerivWithinAt) hbd (left_mem_Icc.mpr zero_le_one)
          (right_mem_Icc.mpr zero_le_one)
    have hweak_m : ∀ i : ℕ, TauCeti.HasWeakFDerivOn volume B₁
        (fun z ↦ S (fun j ↦ TauCeti.W1p.value (a j (ns i)) z))
        (fun z ↦ innerSL ℝ ((S (fun j ↦ TauCeti.W1p.value (a j (ns i)) z))⁻¹ •
          ∑ j, TauCeti.W1p.value (a j (ns i)) z • TauCeti.W1p.gradient (a j (ns i)) z)) :=
      fun i ↦ by
        let ψ := fun j ↦ (φ j (ns i) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        have hψ_cd : ContDiff ℝ ∞ (fun z ↦ S (fun j ↦ ψ j z)) :=
          ContDiff.sqrt ((ContDiff.sum fun j _ ↦ (φ j (ns i)).contDiff.pow 2).add contDiff_const)
            fun z ↦ (hS_pos _).ne'
        have hψ_fderiv : ∀ z, HasFDerivAt (fun y ↦ S (fun j ↦ ψ j y))
            (innerSL ℝ ((S (fun j ↦ ψ j z))⁻¹ • ∑ j, ψ j z • ∇ (ψ j) z)) z := fun z ↦ by
          have hsum_fd : HasFDerivAt (fun y ↦ (∑ j, ψ j y ^ 2) + δ ^ 2)
              (innerSL ℝ (∑ j, (2 * ψ j z) • ∇ (ψ j) z)) z := by
            have h1 : HasFDerivAt (fun y ↦ (∑ j, ψ j y ^ 2) + δ ^ 2)
                (∑ j, (2 * ψ j z) • innerSL ℝ (∇ (ψ j) z)) z := by
              simpa using (HasFDerivAt.sum fun j _ ↦ by
                have hd : HasFDerivAt (ψ j) (innerSL ℝ (∇ (ψ j) z)) z :=
                  hasGradientAt_iff_hasFDerivAt.mp
                    ((φ j (ns i)).contDiff.differentiable (by simp) z).hasGradientAt
                simpa [pow_one] using hd.pow 2).add_const (δ ^ 2)
            refine h1.congr_fderiv ?_; ext u; simp
          refine ((Real.hasDerivAt_sqrt (hS_pos _).ne').comp_hasFDerivAt z hsum_fd).congr_fderiv ?_
          ext u; simp [S, Finset.mul_sum]; ring_nf
        have hcd_weak : TauCeti.HasWeakFDerivOn volume B₁ (fun z ↦ S (fun j ↦ ψ j z))
            (fun z ↦ innerSL ℝ ((S (fun j ↦ ψ j z))⁻¹ • ∑ j, ψ j z • ∇ (ψ j) z)) := by
          rw [← funext fun z ↦ (hψ_fderiv z).fderiv]
          exact TauCeti.hasWeakFDerivOn_of_differentiableOn
            (((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero).locallyIntegrable
              |>.locallyIntegrableOn _) (fun z _ ↦ (hψ_fderiv z).differentiableAt)
        have hv_ae : ∀ᵐ z ∂volume.restrict (B₁ : Set _), ∀ j,
            TauCeti.W1p.value (a j (ns i)) z = ψ j z :=
          ae_all_iff.mpr fun j ↦
            TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae hB₁₂ (φ j (ns i))
        have hg_ae : ∀ᵐ z ∂volume.restrict (B₁ : Set _), ∀ j,
            TauCeti.W1p.gradient (a j (ns i)) z = ∇ (ψ j) z :=
          ae_all_iff.mpr fun j ↦ (TauCeti.W1p.gradient_restrictL_ae hB₁₂ _).trans
            (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₁₂)
              (by rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
                  exact TauCeti.gradientTestFunctionLp_apply_ae 2 _))
        refine (hcd_weak.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [hv_ae] with z hz; congr 1; funext j; exact (hz j).symm
        · filter_upwards [hv_ae, hg_ae] with z hz hgz
          congr 1
          rw [show (fun j ↦ ψ j z) = fun j ↦ TauCeti.W1p.value (a j (ns i)) z from
            funext fun j ↦ (hz j).symm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j, hgz j]
    have hval_conv : Tendsto (fun i ↦ ∫⁻ z in (B₁ : Set _),
        ‖S (fun j ↦ TauCeti.W1p.value (a j (ns i)) z) -
          S (fun j ↦ TauCeti.W1p.value (w j) z)‖ₑ) atTop (𝓝 0) := by
      have hj_conv : ∀ j, Tendsto (fun i ↦ ∫⁻ z in (B₁ : Set _),
          ‖TauCeti.W1p.value (a j (ns i)) z - TauCeti.W1p.value (w j) z‖ₑ) atTop (𝓝 0) :=
        fun j ↦ (TauCeti.tendsto_lintegral_enorm_sub_of_tendsto_Lp (hval_lim j)).comp
          hns.tendsto_atTop
      have hsum_conv : Tendsto (fun i ↦ ∑ j, ∫⁻ z in (B₁ : Set _),
          ‖TauCeti.W1p.value (a j (ns i)) z - TauCeti.W1p.value (w j) z‖ₑ) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hj_conv j
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_conv
        (fun _ ↦ bot_le) fun i ↦ ?_
      have hsum_eq : (∑ j, ∫⁻ z in (B₁ : Set _),
            ‖TauCeti.W1p.value (a j (ns i)) z - TauCeti.W1p.value (w j) z‖ₑ) =
          ∫⁻ z in (B₁ : Set _),
            ∑ j, ‖TauCeti.W1p.value (a j (ns i)) z - TauCeti.W1p.value (w j) z‖ₑ :=
        (lintegral_finsetSum' Finset.univ fun j _ ↦
          ((Lp.aestronglyMeasurable (TauCeti.W1p.value (a j (ns i)))).sub
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (w j)))).eNorm).symm
      rw [hsum_eq]
      refine lintegral_mono fun z ↦ ?_
      have h1 := hS_lip (fun j ↦ TauCeti.W1p.value (a j (ns i)) z)
        (fun j ↦ TauCeti.W1p.value (w j) z)
      calc ‖S (fun j ↦ TauCeti.W1p.value (a j (ns i)) z) -
              S (fun j ↦ TauCeti.W1p.value (w j) z)‖ₑ
          = ENNReal.ofReal |S (fun j ↦ TauCeti.W1p.value (a j (ns i)) z) -
              S (fun j ↦ TauCeti.W1p.value (w j) z)| := by rw [← ofReal_norm, Real.norm_eq_abs]
        _ ≤ ENNReal.ofReal (∑ j, |TauCeti.W1p.value (a j (ns i)) z -
              TauCeti.W1p.value (w j) z|) := ENNReal.ofReal_le_ofReal h1
        _ = ∑ j, ‖TauCeti.W1p.value (a j (ns i)) z - TauCeti.W1p.value (w j) z‖ₑ := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]
    have hgrad_conv_j : ∀ j, Tendsto (fun i ↦ ∫⁻ z in (B₁ : Set _),
        ‖((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
            TauCeti.W1p.value (a j (ns i)) z) • TauCeti.W1p.gradient (a j (ns i)) z -
          ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ *
            TauCeti.W1p.value (w j) z) • TauCeti.W1p.gradient (w j) z‖ₑ) atTop (𝓝 0) := fun j ↦ by
      have hc_meas : ∀ i, AEStronglyMeasurable
          (fun z ↦ (S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
            TauCeti.W1p.value (a j (ns i)) z) (volume.restrict (B₁ : Set _)) := fun i ↦
        ((Real.continuous_sqrt.comp_aestronglyMeasurable
          ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (a k (ns i)))).pow 2).add
            aestronglyMeasurable_const)).inv₀).mul (Lp.aestronglyMeasurable _)
      have hc_lim : ∀ᵐ z ∂volume.restrict (B₁ : Set _),
          Tendsto (fun i ↦ (S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
            TauCeti.W1p.value (a j (ns i)) z) atTop
          (𝓝 ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ * TauCeti.W1p.value (w j) z)) := by
        filter_upwards [ae_all_iff.mpr hns_ae] with z hz
        have hSl : Tendsto (fun i ↦ S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z)) atTop
            (𝓝 (S (fun k ↦ TauCeti.W1p.value (w k) z))) :=
          (Real.continuous_sqrt.tendsto _).comp
            ((tendsto_finsetSum Finset.univ fun k _ ↦ (hz k).pow 2).add_const (δ ^ 2))
        exact (hSl.inv₀ (Real.sqrt_pos.mpr (hS_pos _)).ne').mul (hz j)
      exact TauCeti.tendsto_lintegral_enorm_smul_sub (M := 1) hc_meas
        (Lp.aestronglyMeasurable _)
        (fun i ↦ Eventually.of_forall fun z ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
          exact hcoeff_bd _ j)
        hc_lim ((Lp.memLp (TauCeti.W1p.gradient (w j))).integrable (by norm_num)).2.ne
        ((TauCeti.tendsto_lintegral_enorm_sub_of_tendsto_Lp (hgrad_lim j)).comp
          hns.tendsto_atTop)
    have hgrad_conv : Tendsto (fun i ↦ ∫⁻ z in (B₁ : Set _),
        ‖innerSL ℝ ((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ •
            ∑ j, TauCeti.W1p.value (a j (ns i)) z • TauCeti.W1p.gradient (a j (ns i)) z) -
          innerSL ℝ ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ •
            ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)‖ₑ) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hgrad_conv_j j
      rw [Finset.sum_const, smul_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ bot_le) fun i ↦ ?_
      have hsm_j : ∀ j, AEMeasurable (fun z ↦
          ‖((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
              TauCeti.W1p.value (a j (ns i)) z) • TauCeti.W1p.gradient (a j (ns i)) z -
            ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ *
              TauCeti.W1p.value (w j) z) • TauCeti.W1p.gradient (w j) z‖ₑ)
          (volume.restrict (B₁ : Set _)) := fun j ↦
        ((((Real.continuous_sqrt.comp_aestronglyMeasurable
          ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (a k (ns i)))).pow 2).add
            aestronglyMeasurable_const)).inv₀.mul
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (a j (ns i))))).smul
            (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (a j (ns i))))).sub
          (((Real.continuous_sqrt.comp_aestronglyMeasurable
            ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
              (Lp.aestronglyMeasurable (TauCeti.W1p.value (w k))).pow 2).add
              aestronglyMeasurable_const)).inv₀.mul
              (Lp.aestronglyMeasurable (TauCeti.W1p.value (w j)))).smul
              (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (w j))))).eNorm
      have hsum_eq : (∑ j, ∫⁻ z in (B₁ : Set _),
            ‖((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
                TauCeti.W1p.value (a j (ns i)) z) • TauCeti.W1p.gradient (a j (ns i)) z -
              ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ *
                TauCeti.W1p.value (w j) z) • TauCeti.W1p.gradient (w j) z‖ₑ) =
          ∫⁻ z in (B₁ : Set _), ∑ j,
            ‖((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
                TauCeti.W1p.value (a j (ns i)) z) • TauCeti.W1p.gradient (a j (ns i)) z -
              ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ *
                TauCeti.W1p.value (w j) z) • TauCeti.W1p.gradient (w j) z‖ₑ :=
        (lintegral_finsetSum' Finset.univ fun j _ ↦ hsm_j j).symm
      rw [hsum_eq]
      refine lintegral_mono fun z ↦ ?_
      rw [← map_sub, ← ofReal_norm, innerSL_apply_norm]
      have hrew : (S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ •
            (∑ j, TauCeti.W1p.value (a j (ns i)) z • TauCeti.W1p.gradient (a j (ns i)) z) -
          (S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ •
            (∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) =
          ∑ j, (((S (fun k ↦ TauCeti.W1p.value (a k (ns i)) z))⁻¹ *
              TauCeti.W1p.value (a j (ns i)) z) • TauCeti.W1p.gradient (a j (ns i)) z -
            ((S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ *
              TauCeti.W1p.value (w j) z) • TauCeti.W1p.gradient (w j) z) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, smul_smul]
      rw [hrew]
      exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ofReal_norm]
    have hw_int : IntegrableOn (fun z ↦ S (fun j ↦ TauCeti.W1p.value (w j) z)) B₁ volume := by
      have hdom : IntegrableOn (fun z ↦ δ + ∑ j, |TauCeti.W1p.value (w j) z|) B₁ volume :=
        (integrableOn_const measure_ball_lt_top.ne).add (integrable_finsetSum _ fun j _ ↦
          ((Lp.memLp (TauCeti.W1p.value (w j))).integrable (by norm_num)).abs)
      refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (w k))).pow 2).add
          aestronglyMeasurable_const)) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h0 := hS_lip (fun j ↦ TauCeti.W1p.value (w j) z) 0
      rw [show S 0 = δ by simp [S, Real.sqrt_sq hδ.le]] at h0
      simpa using sub_le_iff_le_add'.mp (le_of_abs_le h0)
    have hgw_int : IntegrableOn (fun z ↦
        (S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ •
          ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) B₁ volume := by
      have hdom : IntegrableOn (fun z ↦ ∑ j, ‖TauCeti.W1p.gradient (w j) z‖) B₁ volume :=
        integrable_finsetSum _ fun j _ ↦
          ((Lp.memLp (TauCeti.W1p.gradient (w j))).integrable (by norm_num)).norm
      have hmeas : AEStronglyMeasurable (fun z ↦
          (S (fun k ↦ TauCeti.W1p.value (w k) z))⁻¹ •
            ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)
          (volume.restrict (B₁ : Set _)) :=
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (w k))).pow 2).add
            aestronglyMeasurable_const)).inv₀.smul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (Lp.aestronglyMeasurable (TauCeti.W1p.value (w j))).smul
              (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (w j))))
      refine hdom.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
      exact norm_inv_sqrt_sum_smul_le (Real.sqrt_pos.mpr (hS_pos _)) _ _ <| by
        rw [Real.sq_sqrt (hS_pos _).le]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      hw_int.locallyIntegrableOn
      (fun v ↦ IntegrableOn.locallyIntegrableOn
        ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp ((innerSL ℝ).integrable_comp hgw_int)))
      hweak_m hval_conv hgrad_conv

/-- Pointwise Euclidean $W^{1,2}$ chain rule for $z \mapsto \sqrt{\sum_{j=0}^d u_j(z)^2}$ on
`ball y₀ r` given `u : Fin (d + 1) → W1p volume (ball y₀ (2 * r)) 2`. -/
theorem hasWeakFDerivOn_sqrt_sum_sq {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {r : ℝ} (hr : 0 < r)
    (u : Fin (d + 1) → TauCeti.W1p volume ⟨ball y₀ (2 * r), isOpen_ball⟩ 2) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball y₀ r, isOpen_ball⟩
    TauCeti.HasWeakFDerivOn volume B₁
      (fun z ↦ Real.sqrt (∑ j, TauCeti.W1p.value (u j) z ^ 2))
      (fun z ↦ innerSL ℝ (if (∑ j, TauCeti.W1p.value (u j) z ^ 2) = 0 then 0
        else (Real.sqrt (∑ j, TauCeti.W1p.value (u j) z ^ 2))⁻¹ •
          ∑ j, TauCeti.W1p.value (u j) z • TauCeti.W1p.gradient (u j) z)) := by
  intro B₁
  let B₂ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball y₀ (2 * r), isOpen_ball⟩
  have hB₁₂ : B₁ ≤ B₂ := SetLike.coe_subset_coe.mp (ball_subset_ball (by linarith))
  have : IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let w : Fin (d + 1) → TauCeti.W1p volume B₁ 2 := fun j ↦ TauCeti.W1p.restrictL hB₁₂ (u j)
  have hstep_δ : ∀ {δ : ℝ}, 0 < δ → TauCeti.HasWeakFDerivOn volume B₁
      (fun z ↦ Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ ^ 2))
      (fun z ↦ innerSL ℝ
        ((Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ ^ 2))⁻¹ •
          ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)) := fun {δ} hδ ↦
    hasWeakFDerivOn_sqrt_sum_sq_reg hr u hδ
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun z ↦ Real.sqrt (∑ j, TauCeti.W1p.value (w j) z ^ 2)
  let G₀ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ if (∑ j, TauCeti.W1p.value (w j) z ^ 2) = 0 then 0
      else (f₀ z)⁻¹ • ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z
  have hf₀_int : IntegrableOn f₀ B₁ volume := by
    have hdom : IntegrableOn (fun z ↦ ∑ j, |TauCeti.W1p.value (w j) z|) B₁ volume :=
      integrable_finsetSum _ fun j _ ↦
        ((Lp.memLp (TauCeti.W1p.value (w j))).integrable (by norm_num)).abs
    refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (w k))).pow 2))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [sq, Finset.sum_mul_sum]
    calc ∑ j, TauCeti.W1p.value (w j) z ^ 2
        = ∑ j, |TauCeti.W1p.value (w j) z| * |TauCeti.W1p.value (w j) z| :=
          Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm.trans (sq _)
      _ ≤ ∑ i, ∑ j, |TauCeti.W1p.value (w i) z| * |TauCeti.W1p.value (w j) z| :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun j ↦ |TauCeti.W1p.value (w i) z| * |TauCeti.W1p.value (w j) z|)
            (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have hwg_meas : AEStronglyMeasurable
      (fun z ↦ ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (w j))).smul
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (w j)))
  have hG₀_meas : AEStronglyMeasurable G₀ (volume.restrict (B₁ : Set _)) := by
    have hcont_meas : AEStronglyMeasurable
        (fun z ↦ (f₀ z)⁻¹ • ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)
        (volume.restrict (B₁ : Set _)) :=
      hf₀_int.aestronglyMeasurable.inv₀.smul hwg_meas
    have hsum_sm : StronglyMeasurable (fun z ↦ ∑ j, TauCeti.W1p.value (w j) z ^ 2) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (Lp.stronglyMeasurable (TauCeti.W1p.value (w j))).pow 2
    refine (hcont_meas.indicator
      ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hsum_sm.measurable).compl).congr
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : (∑ j, TauCeti.W1p.value (w j) z ^ 2) = 0 <;> simp [G₀, hz]
  have hG₀_bd : ∀ z, ‖G₀ z‖ ≤ ∑ j, ‖TauCeti.W1p.gradient (w j) z‖ := fun z ↦ by
    dsimp only [G₀]; split_ifs with hz
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hpos : 0 < f₀ z := Real.sqrt_pos.mpr
        (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hz))
      exact norm_inv_sqrt_sum_smul_le hpos _ _
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).ge
  have hG₀_int : IntegrableOn G₀ B₁ volume :=
    (integrable_finsetSum _ fun j _ ↦
      ((Lp.memLp (TauCeti.W1p.gradient (w j))).integrable (by norm_num)).norm).mono'
      hG₀_meas (Eventually.of_forall hG₀_bd)
  have hval_δ : Tendsto (fun k ↦ ∫⁻ z in (B₁ : Set _),
      ‖Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2) - f₀ z‖ₑ) atTop (𝓝 0) := by
    have hB₁_lt : volume (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≠ ⊤ := by
      change volume (ball y₀ r) ≠ ⊤; exact measure_ball_lt_top.ne
    have hbd_lim : Tendsto (fun k ↦ ENNReal.ofReal (δ k) *
        volume (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).comp hδ_lim)
        (Or.inr hB₁_lt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd_lim
      (fun _ ↦ bot_le) fun k ↦ ?_
    rw [← setLIntegral_const (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ENNReal.ofReal (δ k))]
    refine setLIntegral_mono' measurableSet_ball fun z _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · have hle : (∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2 ≤ (f₀ z + δ k) ^ 2 := by
        have hsq : f₀ z ^ 2 = ∑ j, TauCeti.W1p.value (w j) z ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith [Real.sqrt_nonneg (∑ j, TauCeti.W1p.value (w j) z ^ 2), hδ_pos k]
      have hle_sqrt := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (hδ_pos k).le)] at hle_sqrt
      linarith
    · linarith [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (δ k)) :
        (∑ j, TauCeti.W1p.value (w j) z ^ 2) ≤ _), hδ_pos k]
  have hgrad_δ : Tendsto (fun k ↦ ∫⁻ z in (B₁ : Set _),
      ‖innerSL ℝ ((Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
          ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) -
        innerSL ℝ (G₀ z)‖ₑ) atTop (𝓝 0) := by
    let dom : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
      fun z ↦ 2 * ∑ j, ‖TauCeti.W1p.gradient (w j) z‖ₑ
    have hdom_ne : ∫⁻ z in (B₁ : Set _), dom z ≠ ⊤ := by
      dsimp only [dom]
      rw [lintegral_const_mul' _ _ (by simp),
        lintegral_finsetSum' _ fun j _ ↦ (Lp.aestronglyMeasurable _).eNorm]
      exact ENNReal.mul_ne_top (by simp) ((ENNReal.sum_lt_top.mpr fun j _ ↦
        ((Lp.memLp (TauCeti.W1p.gradient (w j))).integrable (by norm_num)).2).ne)
    have hsum_sq_meas : AEStronglyMeasurable (fun z ↦ ∑ j, TauCeti.W1p.value (w j) z ^ 2)
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (w j))).pow 2
    have hG₀_inner : AEStronglyMeasurable (fun z ↦ innerSL ℝ (G₀ z))
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
      (innerSL ℝ).continuous.comp_aestronglyMeasurable hG₀_meas
    have hmeas_k : ∀ k, AEMeasurable (fun z ↦
        ‖innerSL ℝ ((Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
            ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) -
          innerSL ℝ (G₀ z)‖ₑ) (volume.restrict (B₁ : Set _)) := fun k ↦ by
      have h1 : AEStronglyMeasurable (fun z ↦
          (Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
            ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)
          (volume.restrict (B₁ : Set _)) :=
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (hsum_sq_meas.add aestronglyMeasurable_const)).inv₀.smul hwg_meas
      exact (((innerSL ℝ).continuous.comp_aestronglyMeasurable h1).sub hG₀_inner).eNorm
    have hdom_conv : Tendsto (fun k ↦ ∫⁻ z in (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ‖innerSL ℝ ((Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
            ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) -
          innerSL ℝ (G₀ z)‖ₑ) atTop
        (𝓝 (∫⁻ _ in (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))), (0 : ℝ≥0∞))) :=
      tendsto_lintegral_of_dominated_convergence' (f := fun _ ↦ 0) dom hmeas_k
        (fun k ↦ Eventually.of_forall fun z ↦ by
          dsimp only
          rw [← map_sub, ← ofReal_norm, innerSL_apply_norm]
          have hpos_k : 0 < Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2) :=
            Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos (hδ_pos k)))
          have hb1 := norm_inv_sqrt_sum_smul_le hpos_k (fun j ↦ TauCeti.W1p.value (w j) z)
            (fun j ↦ TauCeti.W1p.gradient (w j) z) <| by
              rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))]
              exact le_add_of_nonneg_right (sq_nonneg _)
          have htri : ‖(Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
                (∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) - G₀ z‖ ≤
              2 * ∑ j, ‖TauCeti.W1p.gradient (w j) z‖ :=
            (norm_sub_le _ _).trans (by linarith [hG₀_bd z])
          exact (ENNReal.ofReal_le_ofReal htri).trans_eq <| by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [ofReal_norm])
        hdom_ne (Eventually.of_forall fun z ↦ by
          simp_rw [← map_sub, ← ofReal_norm, innerSL_apply_norm]
          by_cases hz : (∑ j, TauCeti.W1p.value (w j) z ^ 2) = 0
          · have hj0 : ∀ j, TauCeti.W1p.value (w j) z = 0 := fun j ↦
              sq_eq_zero_iff.mp (le_antisymm
                ((Finset.single_le_sum (f := fun m ↦ TauCeti.W1p.value (w m) z ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hz)
                (sq_nonneg _))
            simp [G₀, hj0]
          · have hpos : 0 < f₀ z := Real.sqrt_pos.mpr
              (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hz))
            have hsq_lim : Tendsto (fun k ↦ (∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2)
                atTop (𝓝 (f₀ z ^ 2)) := by
              dsimp only [f₀]
              rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              have hadd := (tendsto_const_nhds (x := ∑ j, TauCeti.W1p.value (w j) z ^ 2)).add
                (by simpa only [zero_pow two_ne_zero] using hδ_lim.pow 2)
              rwa [add_zero] at hadd
            have hlim_inv : Tendsto
                (fun k ↦ (Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹)
                atTop (𝓝 (f₀ z)⁻¹) :=
              Filter.Tendsto.inv₀ (by
                have hrt := (Real.continuous_sqrt.tendsto (f₀ z ^ 2)).comp hsq_lim
                rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at hrt) hpos.ne'
            have hG₀_val : G₀ z = (f₀ z)⁻¹ •
                ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z := by
              simp only [G₀, hz, ↓reduceIte]
            have hdiff_lim : Tendsto (fun k ↦
                (Real.sqrt ((∑ j, TauCeti.W1p.value (w j) z ^ 2) + δ k ^ 2))⁻¹ •
                  (∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) -
                G₀ z) atTop (𝓝 0) := by
              rw [hG₀_val, ← sub_self ((f₀ z)⁻¹ •
                ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z)]
              exact (hlim_inv.smul_const _).sub_const _
            have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp
              (tendsto_norm_zero.comp hdiff_lim)
            rwa [ENNReal.ofReal_zero] at hlim)
    simpa only [lintegral_zero] using hdom_conv
  have hw_weak := TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (W := fun z ↦ innerSL ℝ (G₀ z))
    hf₀_int.locallyIntegrableOn
    (fun v ↦ IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      ((innerSL ℝ).integrable_comp hG₀_int)))
    (fun k ↦ hstep_δ (hδ_pos k)) hval_δ hgrad_δ
  refine (hw_weak.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_all_iff.mpr fun j ↦ TauCeti.W1p.value_restrictL_ae hB₁₂ (u j)] with z hz
    dsimp only [f₀]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
  · filter_upwards [ae_all_iff.mpr fun j ↦ TauCeti.W1p.value_restrictL_ae hB₁₂ (u j),
      ae_all_iff.mpr fun j ↦ TauCeti.W1p.gradient_restrictL_ae hB₁₂ (u j)] with z hz hgz
    have h_val : ∀ j, TauCeti.W1p.value (w j) z = TauCeti.W1p.value (u j) z := hz
    have h_grad : ∀ j, TauCeti.W1p.gradient (w j) z = TauCeti.W1p.gradient (u j) z := hgz
    have hsum_eq : (∑ j, TauCeti.W1p.value (w j) z ^ 2) = ∑ j, TauCeti.W1p.value (u j) z ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (h_val j)
    have hvec_eq : (∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z) =
        ∑ j, TauCeti.W1p.value (u j) z • TauCeti.W1p.gradient (u j) z :=
      Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· • ·) (h_val j) (h_grad j)
    refine congrArg (innerSL ℝ) ?_
    by_cases hzu : (∑ j, TauCeti.W1p.value (u j) z ^ 2) = 0
    · have hzw : (∑ j, TauCeti.W1p.value (w j) z ^ 2) = 0 := hsum_eq.trans hzu
      simp only [G₀, hzw, hzu, ↓reduceIte]
    · have hzw : (∑ j, TauCeti.W1p.value (w j) z ^ 2) ≠ 0 := by rwa [hsum_eq]
      simp only [G₀, f₀, hzu, ↓reduceIte, hsum_eq, hvec_eq]

end SqrtSumSq

end Manifold

end
