/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
public import PaperLib.Probability.SDE.PenalizedSemigroupEst

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ParabolicDirichlet.CylinderSchauder
import PaperLib.Analysis.ParabolicDirichlet.LeviSeed

/-!
# Deterministic Parabolic `C^{2, γ}` Increment and Good-Step Remainder Bounds

This module proves deterministic increment and second-order Taylor remainder bounds for elements
of `TauCeti.ParabolicC2HolderSpace` and applies them to bound the pathwise one-step Feynman–Kac
remainder of the discounted penalized semigroup value `penalizedVal Q b k m t φ` on steps where
a continuous trajectory solves the localized drift integral equation.

## Main results

* `PaperLib.ProbabilityTheory.good_step_pointwise_error`: deterministic pointwise bound on the
  one-step discounted increment minus its first- and second-order spatial differential martingale
  terms for a classical backward penalized parabolic solution.

## References

* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York (1975), Ch. 6.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam (1989), Ch. IV & Ch. VI.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti
  TauCeti.PDE TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Parabolic `C^{2, γ}` Increment Bounds -/

section ParabolicIncrements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_timeDerivL_space_sub_le {γ : ℝ≥0} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (s : Icc a b) (z₁ z₀ : E) :
    |timeDerivL U (slabMk z₁ s) - timeDerivL U (slabMk z₀ s)| ≤
      ‖timeDerivL U‖ * ‖z₁ - z₀‖ ^ (γ : ℝ) := by
  have hhol := (timeDerivL U).holderWith_nnnorm (slabMk z₁ s) (slabMk z₀ s)
  have hed : edist (slabMk z₁ s) (slabMk z₀ s) = edist z₁ z₀ := by
    rw [edist_slabMk, edist_self, ENNReal.zero_rpow_of_pos (by norm_num), add_zero]
  rw [hed, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg γ),
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hhol
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp hhol
  simpa only [coe_nnNorm] using hreal

private lemma abs_timeDerivL_time_sub_le {γ : ℝ≥0} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (z : E) (s₁ s₀ : Icc a b) :
    |timeDerivL U (slabMk z s₁) - timeDerivL U (slabMk z s₀)| ≤
      ‖timeDerivL U‖ * |s₁.1 - s₀.1| ^ ((γ : ℝ) / 2) := by
  have hhol := (timeDerivL U).holderWith_nnnorm (slabMk z s₁) (slabMk z s₀)
  rw [edist_slabMk_same_space_rpow, edist_dist, edist_dist, dist_eq_norm, Real.norm_eq_abs,
    Subtype.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hhol
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))).mp hhol
  simpa only [coe_nnNorm] using hreal

private lemma abs_time_inc_sub_deriv_le {γ : ℝ≥0} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (z : E) {s₀ s₁ : Icc a b} (hs : s₀.1 ≤ s₁.1) :
    |U (slabMk z s₁) - U (slabMk z s₀) - (s₁.1 - s₀.1) * timeDerivL U (slabMk z s₀)| ≤
      ‖timeDerivL U‖ * (s₁.1 - s₀.1) ^ (1 + (γ : ℝ) / 2) := by
  let c : ℝ := timeDerivL U (slabMk z s₀)
  let g : ℝ → ℝ := fun τ ↦ timeExtension hab.le U z τ - τ * c
  let g' : ℝ → ℝ := fun τ ↦
    timeDerivL U (slabMk z (Set.projIcc a b hab.le τ)) - c
  have hsub : Icc s₀.1 s₁.1 ⊆ Icc a b := Icc_subset_Icc s₀.2.1 s₁.2.2
  have hderiv : ∀ τ ∈ Icc s₀.1 s₁.1, HasDerivWithinAt g (g' τ) (Icc s₀.1 s₁.1) τ := by
    intro τ hτ
    have hτ_ab : τ ∈ Icc a b := hsub hτ
    have hd1 : HasDerivWithinAt (timeExtension hab.le U z)
        (timeDerivL U (slabMk z (Set.projIcc a b hab.le τ))) (Icc s₀.1 s₁.1) τ := by
      rw [Set.projIcc_of_mem hab.le hτ_ab]
      exact (U.hasTimeDerivWithinAt z ⟨τ, hτ_ab⟩).mono hsub
    have hd2 : HasDerivWithinAt (fun τ' : ℝ ↦ τ' * c) c (Icc s₀.1 s₁.1) τ := by
      simpa using ((hasDerivAt_id τ).mul_const c).hasDerivWithinAt
    exact hd1.sub hd2
  have hbd : ∀ τ ∈ Icc s₀.1 s₁.1,
      ‖g' τ‖ ≤ ‖timeDerivL U‖ * (s₁.1 - s₀.1) ^ ((γ : ℝ) / 2) := by
    intro τ hτ
    have hτ_ab : τ ∈ Icc a b := hsub hτ
    dsimp only [g', c]
    rw [Set.projIcc_of_mem hab.le hτ_ab, Real.norm_eq_abs]
    refine (abs_timeDerivL_time_sub_le U z ⟨τ, hτ_ab⟩ s₀).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : |τ - s₀.1| ≤ s₁.1 - s₀.1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      linarith only [hτ.2]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
  have hmvt := (convex_Icc s₀.1 s₁.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
  have hdiff : g s₁.1 - g s₀.1 =
      U (slabMk z s₁) - U (slabMk z s₀) - (s₁.1 - s₀.1) * timeDerivL U (slabMk z s₀) := by
    dsimp only [g, c]
    rw [timeExtension_of_mem hab.le U z s₁, timeExtension_of_mem hab.le U z s₀]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)] at hmvt
  refine hmvt.trans_eq ?_
  rcases eq_or_lt_of_le (sub_nonneg.mpr hs) with heq | hpos
  · rw [← heq, mul_zero, Real.zero_rpow (by positivity), mul_zero]
  · rw [mul_assoc, Real.rpow_add hpos, Real.rpow_one, mul_comm (s₁.1 - s₀.1)]

private lemma abs_space_inc_taylor_le {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (s : Icc a b) (z v : E) :
    |U (slabMk (z + v) s) - U (slabMk z s) - spatialFDerivL U (slabMk z s) v -
        (1 / 2 : ℝ) * spatialSecondFDerivL U (slabMk z s) v v| ≤
      ‖spatialSecondFDerivL U‖ * ‖v‖ ^ (2 + (γ : ℝ)) := by
  let f : E → ℝ := fun y ↦ U (slabMk y s)
  have hdiff1 : Differentiable ℝ f := fun y ↦ (U.hasSpatialFDerivAt s y).differentiableAt
  have hf1 : fderiv ℝ f = fun y ↦ spatialFDerivL U (slabMk y s) := funext (U.fderiv_eq s)
  have hdiff2 : Differentiable ℝ (fderiv ℝ f) := by
    rw [hf1]
    exact fun y ↦ (U.hasSpatialSecondFDerivAt s y).differentiableAt
  have hf2 : fderiv ℝ (fderiv ℝ f) = fun y ↦ spatialSecondFDerivL U (slabMk y s) :=
    funext (U.fderiv_fderiv_eq s)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := by
    rw [hf2]
    exact (spatialSecondFDerivL U).continuous.comp
      (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ f) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_fderiv]
    exact ⟨hdiff2, fun h ↦ by simp at h, contDiff_zero.mpr hc2⟩
  have hcd2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_fderiv]
    exact ⟨hdiff1, fun h ↦ by simp at h, hcd1⟩
  have hhol : ∀ x y : E,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        ‖spatialSecondFDerivL U‖ * ‖x - y‖ ^ (γ : ℝ) := fun x y ↦ by
    rw [hf2]
    have h := (spatialSecondFDerivL U).holderWith_nnnorm (slabMk x s) (slabMk y s)
    have hed : edist (slabMk x s) (slabMk y s) = edist x y := by
      rw [edist_slabMk, edist_self, ENNReal.zero_rpow_of_pos (by norm_num), add_zero]
    rw [hed, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg γ),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp h
    simpa only [coe_nnNorm] using hreal
  have htay := taylor_two_holder_remainder hcd2 (norm_nonneg _) hγ hhol z v
  simpa only [f, U.fderiv_eq, U.fderiv_fderiv_eq] using htay

private lemma abs_space_inc_le {γ : ℝ≥0} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (s : Icc a b) (z₁ z₀ : E) :
    |U (slabMk z₁ s) - U (slabMk z₀ s)| ≤ ‖spatialFDerivL U‖ * ‖z₁ - z₀‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y : E ↦ U (slabMk y s))
    (f' := fun y : E ↦ spatialFDerivL U (slabMk y s))
    (fun y _ ↦ (U.hasSpatialFDerivAt s y).hasFDerivWithinAt)
    (fun y _ ↦ BoundedContinuousFunction.norm_coe_le_norm (spatialFDerivL U) (slabMk y s))
    convex_univ (mem_univ z₀) (mem_univ z₁)
  simpa only [Real.norm_eq_abs] using h

end ParabolicIncrements

/-! ### 2. Deterministic Good-Step Feynman–Kac Remainder Bound -/

section GoodStepError

private lemma norm_add_sq_pow4_bounds {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 ∧ a ^ 4 ≤ 8 * b ^ 4 + 8 * c ^ 4 := by
  have hsq : a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by
    have h1 : a ^ 2 ≤ (b + c) ^ 2 := pow_le_pow_left₀ ha hab 2
    have h2 : 0 ≤ (b - c) ^ 2 := sq_nonneg (b - c)
    linarith only [h1, h2]
  have hp4 : a ^ 4 ≤ 8 * b ^ 4 + 8 * c ^ 4 := by
    have h1 : (a ^ 2) ^ 2 ≤ (2 * b ^ 2 + 2 * c ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg a) hsq 2
    have h2 : 0 ≤ (2 * b ^ 2 - 2 * c ^ 2) ^ 2 := sq_nonneg (2 * b ^ 2 - 2 * c ^ 2)
    have h3 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    linarith only [h1, h2, h3]
  exact ⟨hsq, hp4⟩

private lemma good_step_drift_remainder_le {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {α M L_k : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (k : ℕ)
    (hα0 : 0 < α) (hLk : 0 ≤ L_k)
    (hg0 : IsGlobalDriftPot α M L_k 0 (localizedDrift Q b k) 0)
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ < s₁)
    {x w : ℝ≥0 → EuclideanSpace ℝ ι} (hx_cont : Continuous x) {S_val : ℝ}
    (hX_inc_bd : ∀ r ∈ Icc s₀ s₁, ‖x r - x s₀‖ ≤ S_val + M * ((s₁ : ℝ) - (s₀ : ℝ)))
    (hsde_s1 : x s₁ - x s₀ = (w s₁ - w s₀) +
      ∫ u in (s₀ : ℝ)..(s₁ : ℝ), localizedDrift Q b k u (x u.toNNReal)) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    ‖(x s₁ - x s₀) - (w s₁ - w s₀) - h • localizedDrift Q b k (s₀ : ℝ) (x s₀)‖ ≤
      L_k * h * (S_val + M * h + h ^ α) := by
  intro h
  have hh_pos : 0 < h := sub_pos.mpr (by exact_mod_cast hs₀₁)
  obtain ⟨_, _, _, _, _, _, hb_sp, hb_tm, _, _, _⟩ := isGlobalDriftPot_iff.mp hg0
  have hbk_cont : Continuous (fun u : ℝ ↦ localizedDrift Q b k u (x u.toNNReal)) := by
    change Continuous (Function.uncurry (localizedDrift Q b k) ∘ fun u : ℝ ↦ (u, x u.toNNReal))
    exact hg0.continuous_drift.comp (continuous_id.prodMk (hx_cont.comp continuous_real_toNNReal))
  set b₀ : EuclideanSpace ℝ ι := localizedDrift Q b k (s₀ : ℝ) (x s₀)
  have hRb_int : (x s₁ - x s₀) - (w s₁ - w s₀) - h • b₀ =
      ∫ u in (s₀ : ℝ)..(s₁ : ℝ), (localizedDrift Q b k u (x u.toNNReal) - b₀) := by
    rw [intervalIntegral.integral_sub (hbk_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    dsimp only [h]; rw [hsde_s1]; abel
  rw [hRb_int]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L_k * (S_val + M * h + h ^ α)) (a := (s₀ : ℝ)) (b := (s₁ : ℝ))
    (f := fun u ↦ localizedDrift Q b k u (x u.toNNReal) - b₀) fun u hu ↦ by
      rw [uIoc_of_le (by exact_mod_cast hs₀₁.le)] at hu
      have hu_nn : 0 ≤ u := (NNReal.coe_nonneg s₀).trans hu.1.le
      have hu_mem : u.toNNReal ∈ Icc s₀ s₁ :=
        ⟨(Real.le_toNNReal_iff_coe_le hu_nn).mpr hu.1.le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
      have hsplit : localizedDrift Q b k u (x u.toNNReal) - b₀ =
          (localizedDrift Q b k u (x u.toNNReal) - localizedDrift Q b k u (x s₀)) +
          (localizedDrift Q b k u (x s₀) - localizedDrift Q b k (s₀ : ℝ) (x s₀)) := by
        dsimp only [b₀]; abel
      rw [hsplit]
      have hsp := (hb_sp u (x u.toNNReal) (x s₀)).trans
        (mul_le_mul_of_nonneg_left (hX_inc_bd u.toNNReal hu_mem) hLk)
      have htm := (hb_tm u (s₀ : ℝ) (x s₀)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
          (show |u - (s₀ : ℝ)| ≤ h by
            rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]; linarith only [hu.2]) hα0.le) hLk)
      have hring : L_k * (S_val + M * h) + L_k * h ^ α = L_k * (S_val + M * h + h ^ α) := by ring
      exact (norm_add_le _ _).trans (by linarith only [hsp, htm, hring])
  rw [abs_of_pos hh_pos] at h1
  exact h1.trans_eq (by ring)

private lemma good_step_pot_remainder_le {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {α M L_k : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (k m : ℕ)
    (hα0 : 0 < α)
    (hg1 : IsGlobalDriftPot α M (max L_k 1) 1 (localizedDrift Q b k)
      (fun r w ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r w))
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ < s₁)
    {x : ℝ≥0 → EuclideanSpace ℝ ι} (hx_cont : Continuous x) {S_val : ℝ}
    (hX_inc_bd : ∀ r ∈ Icc s₀ s₁, ‖x r - x s₀‖ ≤ S_val + M * ((s₁ : ℝ) - (s₀ : ℝ))) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    let I_V : ℝ := (m : ℝ) * ∫ r in (s₀ : ℝ)..(s₁ : ℝ), killingProfile Q k r (x r.toNNReal)
    (0 ≤ I_V ∧ I_V ≤ (m : ℝ) * h) ∧
    |I_V - h * ((m : ℝ) * killingProfile Q k (s₀ : ℝ) (x s₀))| ≤
      (m : ℝ) * h * max L_k 1 * (S_val + M * h + h ^ α) ∧
    Real.exp (-((m : ℝ) * ∫ r in (0 : ℝ)..(s₁ : ℝ), killingProfile Q k r (x r.toNNReal))) =
      Real.exp (-((m : ℝ) * ∫ r in (0 : ℝ)..(s₀ : ℝ), killingProfile Q k r (x r.toNNReal))) *
        Real.exp (-I_V) := by
  intro h I_V
  have hh_pos : 0 < h := sub_pos.mpr (by exact_mod_cast hs₀₁)
  have hV_bd : ∀ r z, 0 ≤ killingProfile Q k r z ∧ killingProfile Q k r z ≤ 1 := fun r z ↦ by
    simpa only [Nat.cast_one, one_mul] using (isGlobalDriftPot_iff.mp hg1).2.2.2.2.2.2.2.2.1 r z
  have hV_sp : ∀ r z₁ z₂,
      |killingProfile Q k r z₁ - killingProfile Q k r z₂| ≤ max L_k 1 * ‖z₁ - z₂‖ :=
    fun r z₁ z₂ ↦ by
      simpa only [Nat.cast_one, one_mul] using
        (isGlobalDriftPot_iff.mp hg1).2.2.2.2.2.2.2.2.2.1 r z₁ z₂
  have hV_tm : ∀ r₁ r₂ z,
      |killingProfile Q k r₁ z - killingProfile Q k r₂ z| ≤ max L_k 1 * |r₁ - r₂| ^ α :=
    fun r₁ r₂ z ↦ by
      simpa only [Nat.cast_one, one_mul] using
        (isGlobalDriftPot_iff.mp hg1).2.2.2.2.2.2.2.2.2.2 r₁ r₂ z
  have hV_cont : Continuous (Function.uncurry (killingProfile Q k)) := by
    have heq : Function.uncurry (killingProfile Q k) =
        Function.uncurry (fun r z ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r z) := by
      ext ⟨r, z⟩; simp
    rw [heq]; exact hg1.continuous_pot
  have hV_path_cont : Continuous (fun r : ℝ ↦ killingProfile Q k r (x r.toNNReal)) := by
    change Continuous (Function.uncurry (killingProfile Q k) ∘ fun r : ℝ ↦ (r, x r.toNNReal))
    exact hV_cont.comp (continuous_id.prodMk (hx_cont.comp continuous_real_toNNReal))
  refine ⟨⟨mul_nonneg (Nat.cast_nonneg m)
      (intervalIntegral.integral_nonneg (by exact_mod_cast hs₀₁.le) fun r _ ↦ (hV_bd r _).1), ?_⟩,
    ?_, ?_⟩
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) (by exact_mod_cast hs₀₁.le)
      (hV_path_cont.intervalIntegrable _ _) intervalIntegrable_const
      fun r _ ↦ (hV_bd r (x r.toNNReal)).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  · have hRV_eq : I_V - h * ((m : ℝ) * killingProfile Q k (s₀ : ℝ) (x s₀)) =
        (m : ℝ) * ∫ r in (s₀ : ℝ)..(s₁ : ℝ),
          (killingProfile Q k r (x r.toNNReal) - killingProfile Q k (s₀ : ℝ) (x s₀)) := by
      rw [intervalIntegral.integral_sub (hV_path_cont.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I_V, h]; ring
    rw [hRV_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := max L_k 1 * (S_val + M * h + h ^ α)) (a := (s₀ : ℝ)) (b := (s₁ : ℝ))
      (f := fun r ↦ killingProfile Q k r (x r.toNNReal) - killingProfile Q k (s₀ : ℝ) (x s₀))
      fun r hr ↦ by
        rw [uIoc_of_le (by exact_mod_cast hs₀₁.le)] at hr
        have hr_nn : 0 ≤ r := (NNReal.coe_nonneg s₀).trans hr.1.le
        have hr_mem : r.toNNReal ∈ Icc s₀ s₁ :=
          ⟨(Real.le_toNNReal_iff_coe_le hr_nn).mpr hr.1.le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
        rw [Real.norm_eq_abs]
        have hsp := (hV_sp r (x r.toNNReal) (x s₀)).trans
          (mul_le_mul_of_nonneg_left (hX_inc_bd r.toNNReal hr_mem) (le_max_of_le_right zero_le_one))
        have htm := (hV_tm r (s₀ : ℝ) (x s₀)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
            (show |r - (s₀ : ℝ)| ≤ h by
              rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]; linarith only [hr.2]) hα0.le)
            (le_max_of_le_right zero_le_one))
        have htri := abs_sub_le (killingProfile Q k r (x r.toNNReal))
          (killingProfile Q k r (x s₀)) (killingProfile Q k (s₀ : ℝ) (x s₀))
        have hring : max L_k 1 * (S_val + M * h) + max L_k 1 * h ^ α =
            max L_k 1 * (S_val + M * h + h ^ α) := by ring
        linarith only [htri, hsp, htm, hring]
    rw [Real.norm_eq_abs, abs_of_pos hh_pos] at h1
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)).trans_eq (by ring)
  · rw [← Real.exp_add]
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hV_path_cont.intervalIntegrable (μ := volume) (0 : ℝ) (s₀ : ℝ))
      (hV_path_cont.intervalIntegrable (μ := volume) (s₀ : ℝ) (s₁ : ℝ))
    dsimp only [I_V]
    rw [← hadd]; ring

private lemma good_step_algebra_ident
    {E0 u₀ u₁ u₁₀ IV h V₀ RV dt₀ dt₁ d1B d1b d1X d2B d2X tr2 T7 : ℝ}
    (hlin : d1X = d1B + h * d1b + T7)
    (hpde : dt₀ + (1 / 2 : ℝ) * tr2 + d1b - V₀ * u₀ = 0)
    (hRV : RV = IV - h * V₀) :
    E0 * Real.exp (-IV) * u₁ - E0 * u₀ -
      E0 * (d1B + (1 / 2 : ℝ) * (d2B - h * tr2)) =
    E0 * ((Real.exp (-IV) - 1 + IV) * u₁ +
      (-(IV * (u₁ - u₀))) +
      (-(RV * u₀)) +
      (u₁ - u₁₀ - h * dt₁) +
      (h * (dt₁ - dt₀)) +
      (u₁₀ - u₀ - d1X - (1 / 2 : ℝ) * d2X) +
      T7 +
      ((1 / 2 : ℝ) * (d2X - d2B))) := by
  have hD : h * (dt₀ + (1 / 2 : ℝ) * tr2 + d1b - V₀ * u₀) = 0 := by rw [hpde, mul_zero]
  have hinner : Real.exp (-IV) * u₁ - u₀ - (d1B + (1 / 2 : ℝ) * (d2B - h * tr2)) =
      (Real.exp (-IV) - 1 + IV) * u₁ +
        (-(IV * (u₁ - u₀))) +
        (-(RV * u₀)) +
        (u₁ - u₁₀ - h * dt₁) +
        (h * (dt₁ - dt₀)) +
        (u₁₀ - u₀ - d1X - (1 / 2 : ℝ) * d2X) +
        T7 +
        ((1 / 2 : ℝ) * (d2X - d2B)) := by
    rw [hlin, hRV]
    linarith only [hD]
  rw [← hinner]
  ring

private lemma good_step_T2_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ≥0} (hγ_pos : 0 < (γ : ℝ)) {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) {s₀ s₁ : Icc a b} (hs : s₀.1 < s₁.1)
    (hh_le1 : s₁.1 - s₀.1 ≤ 1) (x₀ x₁ : E) {I_V mh S_val M : ℝ}
    (hIV0 : 0 ≤ I_V) (hIV_le : I_V ≤ mh) (hmh : 0 ≤ mh)
    (hΔX : ‖x₁ - x₀‖ ≤ S_val + M * (s₁.1 - s₀.1)) :
    |-(I_V * (U (slabMk x₁ s₁) - U (slabMk x₀ s₀)))| ≤
      mh * (2 * ‖timeDerivL U‖ * (s₁.1 - s₀.1) +
        ‖spatialFDerivL U‖ * (S_val + M * (s₁.1 - s₀.1))) := by
  set h : ℝ := s₁.1 - s₀.1
  have hh_pos : 0 < h := sub_pos.mpr hs
  rw [abs_neg, abs_mul, abs_of_nonneg hIV0]
  have hT4 := abs_time_inc_sub_deriv_le U x₁ hs.le
  have htime : |U (slabMk x₁ s₁) - U (slabMk x₁ s₀)| ≤ 2 * ‖timeDerivL U‖ * h := by
    have htd : |timeDerivL U (slabMk x₁ s₀)| ≤ ‖timeDerivL U‖ := by
      rw [← Real.norm_eq_abs]; exact HolderSpace.norm_apply_le (timeDerivL U) _
    have hpow : h ^ (1 + (γ : ℝ) / 2) ≤ h := by
      have := Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1
        (show (1 : ℝ) ≤ 1 + (γ : ℝ) / 2 by linarith only [hγ_pos])
      rwa [Real.rpow_one] at this
    have htri := abs_add_le
      (U (slabMk x₁ s₁) - U (slabMk x₁ s₀) - h * timeDerivL U (slabMk x₁ s₀))
      (h * timeDerivL U (slabMk x₁ s₀))
    have heq : (U (slabMk x₁ s₁) - U (slabMk x₁ s₀) - h * timeDerivL U (slabMk x₁ s₀)) +
        h * timeDerivL U (slabMk x₁ s₀) = U (slabMk x₁ s₁) - U (slabMk x₁ s₀) := by ring
    rw [heq, abs_mul, abs_of_pos hh_pos] at htri
    have hmul1 : ‖timeDerivL U‖ * h ^ (1 + (γ : ℝ) / 2) ≤ ‖timeDerivL U‖ * h :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    have hmul2 : h * |timeDerivL U (slabMk x₁ s₀)| ≤ h * ‖timeDerivL U‖ :=
      mul_le_mul_of_nonneg_left htd hh_pos.le
    linarith only [htri, hT4, hmul1, hmul2]
  have hspace : |U (slabMk x₁ s₀) - U (slabMk x₀ s₀)| ≤ ‖spatialFDerivL U‖ * (S_val + M * h) :=
    (abs_space_inc_le U s₀ x₁ x₀).trans (mul_le_mul_of_nonneg_left hΔX (norm_nonneg _))
  have hu_diff : |U (slabMk x₁ s₁) - U (slabMk x₀ s₀)| ≤
      2 * ‖timeDerivL U‖ * h + ‖spatialFDerivL U‖ * (S_val + M * h) := by
    linarith only [abs_sub_le (U (slabMk x₁ s₁)) (U (slabMk x₁ s₀)) (U (slabMk x₀ s₀)),
      htime, hspace]
  exact mul_le_mul hIV_le hu_diff (abs_nonneg _) hmh

private lemma good_step_T5_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ≥0} (hγ_pos : 0 < (γ : ℝ)) (hγ_le2 : (γ : ℝ) ≤ 2)
    {a b : ℝ} {hab : a < b} (U : ParabolicC2HolderSpace γ E ℝ hab) (s₀ : Icc a b)
    (x₀ x₁ ΔB : E) {h M : ℝ} (hh_pos : 0 < h)
    (hΔX_sq : ‖x₁ - x₀‖ ^ 2 ≤ 2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2) :
    |h * (timeDerivL U (slabMk x₁ s₀) - timeDerivL U (slabMk x₀ s₀))| ≤
      ‖timeDerivL U‖ * (h ^ (1 + (γ : ℝ) / 2) +
        h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2)) := by
  rw [abs_mul, abs_of_pos hh_pos]
  have h1 := abs_timeDerivL_space_sub_le U s₀ x₁ x₀
  have h2 := rpow_le_of_le_two (norm_nonneg (x₁ - x₀)) hh_pos hγ_pos hγ_le2
  have h3 : h * (h ^ ((γ : ℝ) / 2) + h ^ ((γ : ℝ) / 2 - 1) * ‖x₁ - x₀‖ ^ 2) =
      h ^ (1 + (γ : ℝ) / 2) + h ^ ((γ : ℝ) / 2) * ‖x₁ - x₀‖ ^ 2 := by
    rw [mul_add, ← mul_assoc]
    have ha1 : h * h ^ ((γ : ℝ) / 2) = h ^ (1 + (γ : ℝ) / 2) := by
      rw [Real.rpow_add hh_pos, Real.rpow_one]
    have ha2 : h * h ^ ((γ : ℝ) / 2 - 1) = h ^ ((γ : ℝ) / 2) := by
      calc
        h * h ^ ((γ : ℝ) / 2 - 1) = h ^ (1 : ℝ) * h ^ ((γ : ℝ) / 2 - 1) := by rw [Real.rpow_one]
        _ = h ^ (1 + ((γ : ℝ) / 2 - 1)) := (Real.rpow_add hh_pos _ _).symm
        _ = h ^ ((γ : ℝ) / 2) := by congr 1; ring
    rw [ha1, ha2]
  calc
    h * |timeDerivL U (slabMk x₁ s₀) - timeDerivL U (slabMk x₀ s₀)|
      ≤ h * (‖timeDerivL U‖ * ‖x₁ - x₀‖ ^ (γ : ℝ)) := mul_le_mul_of_nonneg_left h1 hh_pos.le
    _ = ‖timeDerivL U‖ * (h * ‖x₁ - x₀‖ ^ (γ : ℝ)) := by ring
    _ ≤ ‖timeDerivL U‖ * (h * (h ^ ((γ : ℝ) / 2) + h ^ ((γ : ℝ) / 2 - 1) * ‖x₁ - x₀‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hh_pos.le) (norm_nonneg _)
    _ = ‖timeDerivL U‖ * (h ^ (1 + (γ : ℝ) / 2) + h ^ ((γ : ℝ) / 2) * ‖x₁ - x₀‖ ^ 2) := by rw [h3]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔX_sq (Real.rpow_nonneg hh_pos.le _)))
      (norm_nonneg _)

private lemma good_step_T8_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ≥0} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace γ E ℝ hab) (s₀ : Icc a b) (x₀ ΔX ΔB : E) {h M S_val : ℝ}
    (hh_pos : 0 < h) (hM_nn : 0 ≤ M) (hΔX_sub_ΔB : ‖ΔX - ΔB‖ ≤ M * h)
    (hΔX_normS : ‖ΔX‖ ≤ S_val + M * h) (hB_le_S : ‖ΔB‖ ≤ S_val) :
    |(1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk x₀ s₀) ΔX ΔX -
        spatialSecondFDerivL U (slabMk x₀ s₀) ΔB ΔB)| ≤
      ‖spatialSecondFDerivL U‖ * M * h * (S_val + M * h) := by
  set N_2 : ℝ := ‖spatialSecondFDerivL U‖
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbil : spatialSecondFDerivL U (slabMk x₀ s₀) ΔX ΔX -
      spatialSecondFDerivL U (slabMk x₀ s₀) ΔB ΔB =
      spatialSecondFDerivL U (slabMk x₀ s₀) (ΔX - ΔB) ΔX +
      spatialSecondFDerivL U (slabMk x₀ s₀) ΔB (ΔX - ΔB) := by
    rw [map_sub, _root_.sub_apply, map_sub]; ring
  rw [hbil]
  have hbd2 : ∀ v w' : E, |spatialSecondFDerivL U (slabMk x₀ s₀) v w'| ≤ N_2 * ‖v‖ * ‖w'‖ :=
    fun v w' ↦ by
      rw [← Real.norm_eq_abs]
      have h1 := ContinuousLinearMap.le_opNorm (spatialSecondFDerivL U (slabMk x₀ s₀) v) w'
      have h2 := ContinuousLinearMap.le_opNorm (spatialSecondFDerivL U (slabMk x₀ s₀)) v
      exact h1.trans (mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_right
          (HolderSpace.norm_apply_le (spatialSecondFDerivL U) _) (norm_nonneg v)))
        (norm_nonneg w'))
  have htri := abs_add_le (spatialSecondFDerivL U (slabMk x₀ s₀) (ΔX - ΔB) ΔX)
    (spatialSecondFDerivL U (slabMk x₀ s₀) ΔB (ΔX - ΔB))
  have hterm1 := hbd2 (ΔX - ΔB) ΔX
  have hterm2 := hbd2 ΔB (ΔX - ΔB)
  have hN2_nn : 0 ≤ N_2 := norm_nonneg _
  have hsum_bd : N_2 * ‖ΔX - ΔB‖ * ‖ΔX‖ + N_2 * ‖ΔB‖ * ‖ΔX - ΔB‖ ≤
      N_2 * (M * h) * (2 * S_val + M * h) := by
    have heq : N_2 * ‖ΔX - ΔB‖ * ‖ΔX‖ + N_2 * ‖ΔB‖ * ‖ΔX - ΔB‖ =
        N_2 * ‖ΔX - ΔB‖ * (‖ΔX‖ + ‖ΔB‖) := by ring
    rw [heq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΔX_sub_ΔB hN2_nn)
      (by linarith only [hΔX_normS, hB_le_S])
      (add_nonneg (norm_nonneg ΔX) (norm_nonneg ΔB))
      (mul_nonneg hN2_nn (mul_nonneg hM_nn hh_pos.le))
  have hhalf : (1 / 2 : ℝ) * (N_2 * (M * h) * (2 * S_val + M * h)) ≤
      N_2 * M * h * (S_val + M * h) := by
    have hnn : 0 ≤ N_2 * M * h * (M * h) :=
      mul_nonneg (mul_nonneg (mul_nonneg hN2_nn hM_nn) hh_pos.le) (mul_nonneg hM_nn hh_pos.le)
    linarith only [hnn]
  linarith only [htri, hterm1, hterm2, hsum_bd, hhalf]

/-- Deterministic one-step Feynman–Kac remainder bound on a trajectory segment `[s₀, s₁]` where
`x` satisfies the localized drift integral equation with driving path `w` and oscillation bound
`S_val`. -/
theorem good_step_pointwise_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L L_k : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    (hLk : 0 ≤ L_k) (hg0 : IsGlobalDriftPot α M L_k 0 (localizedDrift Q b k) 0)
    (hg1 : IsGlobalDriftPot α M (max L_k 1) 1 (localizedDrift Q b k)
      (fun r w ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r w))
    {t₁ t : ℝ≥0} (ht₁0 : 0 < t₁)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    {U : ParabolicC2HolderSpace (parabolicDriftExponent α) (EuclideanSpace ℝ ι) ℝ
      (lt_trans (by norm_num) (show (0 : ℝ) < (t₁ : ℝ) by exact_mod_cast ht₁0))}
    (hU_eq : ∀ p : slab (E := EuclideanSpace ℝ ι) (-1) (t₁ : ℝ),
      U p = penalizedVal Q b k m (t : ℝ) φ p.1.time p.1.space)
    (hU_pde : ∀ (s : Icc (-1 : ℝ) (t₁ : ℝ)) (z : EuclideanSpace ℝ ι),
      timeDerivL U (slabMk z s) +
        (1 / 2 : ℝ) * ∑ i : ι, spatialSecondFDerivL U (slabMk z s)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        spatialFDerivL U (slabMk z s) (localizedDrift Q b k s.1 z) -
        (m : ℝ) * killingProfile Q k s.1 z * U (slabMk z s) = 0)
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ < s₁) (hs₁t₁ : s₁ ≤ t₁) (hh_le1 : (s₁ : ℝ) - (s₀ : ℝ) ≤ 1)
    {x : ℝ≥0 → EuclideanSpace ℝ ι} {w : ℝ≥0 → EuclideanSpace ℝ ι}
    (hx_cont : Continuous x) {S_val : ℝ}
    (hS_bd : ∀ r ∈ Icc s₀ s₁, ‖w r - w s₀‖ ≤ S_val)
    (hsde_step : ∀ r ∈ Icc s₀ s₁, x r - x s₀ = (w r - w s₀) +
      ∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (x u.toNNReal)) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    let γ : ℝ≥0 := parabolicDriftExponent α
    let s₀_I : Icc (-1 : ℝ) (t₁ : ℝ) :=
      ⟨(s₀ : ℝ), by linarith [NNReal.coe_nonneg s₀], by exact_mod_cast hs₀₁.le.trans hs₁t₁⟩
    let E0 : ℝ := Real.exp
      (-((m : ℝ) * ∫ r in (0 : ℝ)..(s₀ : ℝ), killingProfile Q k r (x r.toNNReal)))
    let E1 : ℝ := Real.exp
      (-((m : ℝ) * ∫ r in (0 : ℝ)..(s₁ : ℝ), killingProfile Q k r (x r.toNNReal)))
    let ΔB : EuclideanSpace ℝ ι := w s₁ - w s₀
    |E1 * penalizedVal Q b k m (t : ℝ) φ (s₁ : ℝ) (x s₁) -
      E0 * penalizedVal Q b k m (t : ℝ) φ (s₀ : ℝ) (x s₀) -
      E0 * (spatialFDerivL U (slabMk (x s₀) s₀_I) ΔB +
        (1 / 2 : ℝ) * (spatialSecondFDerivL U (slabMk (x s₀) s₀_I) ΔB ΔB -
          h * ∑ i : ι, spatialSecondFDerivL U (slabMk (x s₀) s₀_I)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))| ≤
      (m : ℝ) ^ 2 * h ^ 2 +
      (m : ℝ) * h * (2 * ‖timeDerivL U‖ * h + ‖spatialFDerivL U‖ * (S_val + M * h)) +
      (m : ℝ) * h * max L_k 1 * (S_val + M * h + h ^ α) +
      ‖timeDerivL U‖ * h ^ (1 + (γ : ℝ) / 2) +
      ‖timeDerivL U‖ * (h ^ (1 + (γ : ℝ) / 2) +
        h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2)) +
      ‖spatialSecondFDerivL U‖ * (h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2) +
        h ^ ((γ : ℝ) / 2 - 1) * (8 * ‖ΔB‖ ^ 4 + 8 * M ^ 4 * h ^ 4)) +
      ‖spatialFDerivL U‖ * L_k * h * (S_val + M * h + h ^ α) +
      ‖spatialSecondFDerivL U‖ * M * h * (S_val + M * h) := by
  intro h γ s₀_I E0 E1 ΔB
  have hh_pos : 0 < h := sub_pos.mpr (by exact_mod_cast hs₀₁)
  have hα0 : 0 < α := hb.1
  have hM_nn : 0 ≤ M := hb.2.2.1
  have hγ_pos : 0 < (γ : ℝ) := by exact_mod_cast parabolicDriftExponent_pos hα0
  have hγ_le2 : (γ : ℝ) ≤ 2 := (coe_parabolicDriftExponent_le_quarter α).trans (by norm_num)
  have hb_norm : ∀ r z, ‖localizedDrift Q b k r z‖ ≤ M :=
    (isGlobalDriftPot_iff.mp hg0).2.2.2.2.2.1
  have hV_nn : ∀ r z, 0 ≤ killingProfile Q k r z := fun r z ↦ by
    simpa only [Nat.cast_one, one_mul] using
      ((isGlobalDriftPot_iff.mp hg1).2.2.2.2.2.2.2.2.1 r z).1
  set N_t : ℝ := ‖timeDerivL U‖
  set N_1 : ℝ := ‖spatialFDerivL U‖
  set N_2 : ℝ := ‖spatialSecondFDerivL U‖
  set s₁_I : Icc (-1 : ℝ) (t₁ : ℝ) :=
    ⟨(s₁ : ℝ), by linarith [NNReal.coe_nonneg s₁], by exact_mod_cast hs₁t₁⟩
  have hE0_bd : 0 ≤ E0 ∧ E0 ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..(s₀ : ℝ), killingProfile Q k r (x r.toNNReal) :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg s₀) fun r _ ↦ hV_nn r _
    linarith only [mul_nonneg (Nat.cast_nonneg m) hint_nn]
  have hX_inc_bd : ∀ r ∈ Icc s₀ s₁, ‖x r - x s₀‖ ≤ S_val + M * h := fun r hr ↦ by
    rw [hsde_step r hr]
    have hint : ‖∫ u in (s₀ : ℝ)..(r : ℝ), localizedDrift Q b k u (x u.toNNReal)‖ ≤ M * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := (s₀ : ℝ)) (b := (r : ℝ))
        (f := fun u ↦ localizedDrift Q b k u (x u.toNNReal))
        fun u _ ↦ hb_norm u (x u.toNNReal)
      have h2 : |(r : ℝ) - (s₀ : ℝ)| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr.1))]
        have hr1 : (r : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hr.2
        linarith only [hr1]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_nn)
    exact (norm_add_le _ _).trans (add_le_add (hS_bd r hr) hint)
  set ΔX : EuclideanSpace ℝ ι := x s₁ - x s₀
  set b₀ : EuclideanSpace ℝ ι := localizedDrift Q b k (s₀ : ℝ) (x s₀)
  set R_b : EuclideanSpace ℝ ι := ΔX - ΔB - h • b₀
  have hΔX_sub_ΔB : ‖ΔX - ΔB‖ ≤ M * h := by
    have heq := hsde_step s₁ ⟨hs₀₁.le, le_rfl⟩
    have hdiff : ΔX - ΔB = ∫ u in (s₀ : ℝ)..(s₁ : ℝ), localizedDrift Q b k u (x u.toNNReal) := by
      dsimp only [ΔX, ΔB]; rw [heq]; abel
    rw [hdiff]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := (s₀ : ℝ)) (b := (s₁ : ℝ))
      (f := fun u ↦ localizedDrift Q b k u (x u.toNNReal)) fun u _ ↦ hb_norm u (x u.toNNReal)
    rwa [abs_of_pos hh_pos] at h1
  have hΔX_norm1 : ‖ΔX‖ ≤ ‖ΔB‖ + M * h := by
    have hsplit : ΔX = ΔB + (ΔX - ΔB) := by abel
    rw [hsplit]
    exact (norm_add_le ΔB (ΔX - ΔB)).trans (by linarith only [hΔX_sub_ΔB])
  have hΔX_normS : ‖ΔX‖ ≤ S_val + M * h := hX_inc_bd s₁ ⟨hs₀₁.le, le_rfl⟩
  obtain ⟨hΔX_sq, hΔX_p4⟩ := norm_add_sq_pow4_bounds (norm_nonneg ΔX) hΔX_norm1
  have hΔX_sq' : ‖ΔX‖ ^ 2 ≤ 2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2 := by
    have : 2 * (M * h) ^ 2 = 2 * M ^ 2 * h ^ 2 := by ring
    linarith only [hΔX_sq, this]
  have hΔX_p4' : ‖ΔX‖ ^ 4 ≤ 8 * ‖ΔB‖ ^ 4 + 8 * M ^ 4 * h ^ 4 := by
    have : 8 * (M * h) ^ 4 = 8 * M ^ 4 * h ^ 4 := by ring
    linarith only [hΔX_p4, this]
  have hRb_bd : ‖R_b‖ ≤ L_k * h * (S_val + M * h + h ^ α) :=
    good_step_drift_remainder_le k hα0 hLk hg0 hs₀₁ hx_cont hX_inc_bd
      (hsde_step s₁ ⟨hs₀₁.le, le_rfl⟩)
  set I_V : ℝ := (m : ℝ) * ∫ r in (s₀ : ℝ)..(s₁ : ℝ), killingProfile Q k r (x r.toNNReal)
  set V₀ : ℝ := (m : ℝ) * killingProfile Q k (s₀ : ℝ) (x s₀)
  set R_V : ℝ := I_V - h * V₀
  have hpot := good_step_pot_remainder_le k m hα0 hg1 hs₀₁ hx_cont hX_inc_bd
  have hIV_bd : 0 ≤ I_V ∧ I_V ≤ (m : ℝ) * h := hpot.1
  have hRV_bd : |R_V| ≤ (m : ℝ) * h * max L_k 1 * (S_val + M * h + h ^ α) := hpot.2.1
  have hE1_eq : E1 = E0 * Real.exp (-I_V) := hpot.2.2
  set u₀ : ℝ := U (slabMk (x s₀) s₀_I)
  set u₁ : ℝ := U (slabMk (x s₁) s₁_I)
  have hu₀_eq : penalizedVal Q b k m (t : ℝ) φ (s₀ : ℝ) (x s₀) = u₀ := by
    simpa only [time_slabMk, space_slabMk] using (hU_eq (slabMk (x s₀) s₀_I)).symm
  have hu₁_eq : penalizedVal Q b k m (t : ℝ) φ (s₁ : ℝ) (x s₁) = u₁ := by
    simpa only [time_slabMk, space_slabMk] using (hU_eq (slabMk (x s₁) s₁_I)).symm
  have hu₀_bd : 0 ≤ u₀ ∧ u₀ ≤ 1 := by
    rw [← hu₀_eq]; exact penalizedVal_bounds hb k m hφ_cont hφ_01 _ _
  have hu₁_bd : 0 ≤ u₁ ∧ u₁ ≤ 1 := by
    rw [← hu₁_eq]; exact penalizedVal_bounds hb k m hφ_cont hφ_01 _ _
  let D1 : EuclideanSpace ℝ ι →L[ℝ] ℝ := spatialFDerivL U (slabMk (x s₀) s₀_I)
  let D2 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    spatialSecondFDerivL U (slabMk (x s₀) s₀_I)
  let dt₀ : ℝ := timeDerivL U (slabMk (x s₀) s₀_I)
  let dt₁ : ℝ := timeDerivL U (slabMk (x s₁) s₀_I)
  let u₁₀ : ℝ := U (slabMk (x s₁) s₀_I)
  set T1 : ℝ := (Real.exp (-I_V) - 1 + I_V) * u₁
  set T2 : ℝ := -(I_V * (u₁ - u₀))
  set T3 : ℝ := -(R_V * u₀)
  set T4 : ℝ := u₁ - u₁₀ - h * dt₁
  set T5 : ℝ := h * (dt₁ - dt₀)
  set T6 : ℝ := U (slabMk (x s₀ + ΔX) s₀_I) - u₀ - D1 ΔX - (1 / 2 : ℝ) * D2 ΔX ΔX
  set T7 : ℝ := D1 R_b
  set T8 : ℝ := (1 / 2 : ℝ) * (D2 ΔX ΔX - D2 ΔB ΔB)
  have hlin_ΔX : D1 ΔX = D1 ΔB + h * D1 b₀ + T7 := by
    have hΔX_eq : ΔX = ΔB + h • b₀ + R_b := by dsimp only [R_b]; abel
    conv_lhs => rw [hΔX_eq]
    rw [map_add, map_add, map_smul, smul_eq_mul]
  have hident : E1 * penalizedVal Q b k m (t : ℝ) φ (s₁ : ℝ) (x s₁) -
      E0 * penalizedVal Q b k m (t : ℝ) φ (s₀ : ℝ) (x s₀) -
      E0 * (D1 ΔB + (1 / 2 : ℝ) * (D2 ΔB ΔB -
          h * ∑ i : ι, D2 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) =
      E0 * (T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8) := by
    rw [hE1_eq, hu₁_eq, hu₀_eq]
    have hpde := hU_pde s₀_I (x s₀)
    have hadd_x : x s₀ + ΔX = x s₁ := by dsimp only [ΔX]; abel
    have hT6' : T6 = u₁₀ - u₀ - D1 ΔX - (1 / 2 : ℝ) * D2 ΔX ΔX := by
      dsimp only [T6, u₁₀]; rw [hadd_x]
    rw [hT6']
    exact good_step_algebra_ident (u₁₀ := u₁₀) (V₀ := V₀) (dt₀ := dt₀) (dt₁ := dt₁)
      hlin_ΔX hpde rfl
  rw [hident, abs_mul, abs_of_nonneg hE0_bd.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hE0_bd.2).trans ?_
  have hT1 : |T1| ≤ (m : ℝ) ^ 2 * h ^ 2 := by
    dsimp only [T1]; rw [abs_mul, abs_of_nonneg hu₁_bd.1]
    have hsub : Real.exp (-I_V) - 1 + I_V = Real.exp (-I_V) - (1 - I_V) := by ring
    rw [hsub]
    have h1 := (abs_exp_neg_sub_one_add_le hIV_bd.1).trans
      (pow_le_pow_left₀ hIV_bd.1 hIV_bd.2 2)
    have h2 : ((m : ℝ) * h) ^ 2 = (m : ℝ) ^ 2 * h ^ 2 := by ring
    exact (mul_le_of_le_one_right (abs_nonneg _) hu₁_bd.2).trans (h1.trans_eq h2)
  have hT4 : |T4| ≤ N_t * h ^ (1 + (γ : ℝ) / 2) :=
    abs_time_inc_sub_deriv_le U (x s₁) (s₀ := s₀_I) (s₁ := s₁_I)
      (NNReal.coe_le_coe.mpr hs₀₁.le)
  have hT2 : |T2| ≤ (m : ℝ) * h * (2 * N_t * h + N_1 * (S_val + M * h)) :=
    good_step_T2_bound hγ_pos U (NNReal.coe_lt_coe.mpr hs₀₁) hh_le1 (x s₀) (x s₁)
      hIV_bd.1 hIV_bd.2 (mul_nonneg (Nat.cast_nonneg m) hh_pos.le) hΔX_normS
  have hT3 : |T3| ≤ (m : ℝ) * h * max L_k 1 * (S_val + M * h + h ^ α) := by
    dsimp only [T3]; rw [abs_neg, abs_mul, abs_of_nonneg hu₀_bd.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu₀_bd.2).trans hRV_bd
  have hT5 : |T5| ≤ N_t * (h ^ (1 + (γ : ℝ) / 2) +
      h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2)) :=
    good_step_T5_bound hγ_pos hγ_le2 U s₀_I (x s₀) (x s₁) ΔB hh_pos hΔX_sq'
  have hT6 : |T6| ≤ N_2 * (h ^ ((γ : ℝ) / 2) * (2 * ‖ΔB‖ ^ 2 + 2 * M ^ 2 * h ^ 2) +
      h ^ ((γ : ℝ) / 2 - 1) * (8 * ‖ΔB‖ ^ 4 + 8 * M ^ 4 * h ^ 4)) := by
    have h1 := abs_space_inc_taylor_le hγ_pos U s₀_I (x s₀) ΔX
    have h2 := rpow_two_add_le (norm_nonneg ΔX) hh_pos hγ_pos hγ_le2
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (add_le_add
        (mul_le_mul_of_nonneg_left hΔX_sq' (Real.rpow_nonneg hh_pos.le _))
        (mul_le_mul_of_nonneg_left hΔX_p4' (Real.rpow_nonneg hh_pos.le _))))
      (norm_nonneg _))
  have hT7 : |T7| ≤ N_1 * L_k * h * (S_val + M * h + h ^ α) := by
    dsimp only [T7]; rw [← Real.norm_eq_abs]
    have h1 := (ContinuousLinearMap.le_opNorm D1 R_b).trans
      (mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_coe_le_norm (spatialFDerivL U) _) (norm_nonneg _))
    exact (h1.trans (mul_le_mul_of_nonneg_left hRb_bd (norm_nonneg _))).trans_eq (by ring)
  have hT8 : |T8| ≤ N_2 * M * h * (S_val + M * h) :=
    good_step_T8_bound U s₀_I (x s₀) ΔX ΔB hh_pos hM_nn hΔX_sub_ΔB hΔX_normS
      (hS_bd s₁ ⟨hs₀₁.le, le_rfl⟩)
  exact (abs_add_le _ T8).trans (add_le_add ((abs_add_le _ T7).trans (add_le_add
    ((abs_add_le _ T6).trans (add_le_add ((abs_add_le _ T5).trans (add_le_add
    ((abs_add_le _ T4).trans (add_le_add ((abs_add_le _ T3).trans (add_le_add
    ((abs_add_le T1 T2).trans (add_le_add hT1 hT2)) hT3)) hT4)) hT5)) hT6)) hT7)) hT8)

end GoodStepError

end PaperLib.ProbabilityTheory
