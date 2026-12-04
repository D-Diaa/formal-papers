/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockIBP

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Complex Block Integration by Parts

Provides `setIntegral_mul_neg_blockDivRig_complex`, the complex-valued extension of
`BlockIBP.setIntegral_mul_neg_blockDivRig`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-- Complex-valued unwalled divergence `∑_j (φ'(u_j) + φ(u_j) * blockScore0 y u j)`. -/
@[expose] def blockDiv0Complex {N a K : ℕ} (y : BlockExt N a K → ℝ) (φ φ' : ℝ → ℂ)
    (u : Fin K → ℝ) : ℂ :=
  ∑ j : Fin K, (φ' (u j) + φ (u j) * (blockScore0 y u j : ℂ))

/-- Complex-valued wall divergence `∑_j φ(u_j) * blockScoreWall h Δ₀ u j`. -/
@[expose] def blockDivWallComplex {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (φ : ℝ → ℂ)
    (u : Fin K → ℝ) : ℂ :=
  ∑ j : Fin K, φ (u j) * (blockScoreWall h Δ₀ u j : ℂ)

/-- Complex-valued full divergence `blockDiv0Complex + blockDivWallComplex`. -/
@[expose] def blockDivRigComplex {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℂ) (u : Fin K → ℝ) : ℂ :=
  blockDiv0Complex y φ φ' u + blockDivWallComplex h Δ₀ φ u

theorem blockDiv0Complex_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (φ φ' : ℝ → ℂ)
    (u : Fin K → ℝ) :
    blockDiv0Complex y φ φ' u = ∑ j : Fin K, (φ' (u j) + φ (u j) * (blockScore0 y u j : ℂ)) :=
  rfl

theorem blockDivWallComplex_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (φ : ℝ → ℂ)
    (u : Fin K → ℝ) :
    blockDivWallComplex h Δ₀ φ u = ∑ j : Fin K, φ (u j) * (blockScoreWall h Δ₀ u j : ℂ) :=
  rfl

theorem blockDivRigComplex_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℂ) (u : Fin K → ℝ) :
    blockDivRigComplex h Δ₀ y φ φ' u =
      blockDiv0Complex y φ φ' u + blockDivWallComplex h Δ₀ φ u :=
  rfl

@[simp] theorem blockDiv0Complex_zero {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    blockDiv0Complex y (fun _ ↦ 0) (fun _ ↦ 0) u = 0 := by
  simp [blockDiv0Complex]

@[simp] theorem blockDivWallComplex_zero {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (u : Fin K → ℝ) :
    blockDivWallComplex h Δ₀ (fun _ ↦ 0) u = 0 := by
  simp [blockDivWallComplex]

@[simp] theorem blockDivRigComplex_zero {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    blockDivRigComplex h Δ₀ y (fun _ ↦ 0) (fun _ ↦ 0) u = 0 := by
  simp [blockDivRigComplex]

theorem blockDivRigComplex_eq_re_add_im {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (φ φ' : ℝ → ℂ) (u : Fin K → ℝ) :
    blockDivRigComplex h Δ₀ y φ φ' u =
      (blockDivRig h Δ₀ y (fun t ↦ (φ t).re) (fun t ↦ (φ' t).re) u : ℂ) + Complex.I *
        (blockDivRig h Δ₀ y (fun t ↦ (φ t).im) (fun t ↦ (φ' t).im) u : ℂ) := by
  rw [blockDivRigComplex, blockDiv0Complex, blockDivWallComplex,
    blockDivRig_def, blockDiv0_def, blockDivWall_def,
    blockDivRig_def, blockDiv0_def, blockDivWall_def]
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re, Finset.sum_add_distrib]
  · simp [Complex.add_im, Complex.mul_im, Finset.sum_add_distrib]

private lemma integrableOn_real_mul_neg_blockDivRig {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ') :
    IntegrableOn (fun u ↦ F u * (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) *
        wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  obtain ⟨MF, hMF⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn hF_cont
  have hMφ : ∃ M₀ ≥ (0 : ℝ), ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → |φ t| ≤ M₀ := by
    cases K with
    | zero => exact ⟨0, le_rfl, fun k ↦ Fin.elim0 k⟩
    | succ n =>
      have hfin : ∀ k : Fin (n + 1), ∃ M : ℝ, ∀ t ∈ Icc
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀), |φ t| ≤ M := fun k ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
        exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
      choose M hM using hfin
      refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max (M k) 0),
        le_trans (le_max_right _ _)
          (Finset.le_sup' (fun k : Fin (n + 1) ↦ max (M k) 0) (Finset.mem_univ 0)),
        fun k t ht ↦ ?_⟩
      have hm := abs_lt.mp ht
      exact (hM k t ⟨by linarith, by linarith⟩).trans
        ((le_max_left _ _).trans (Finset.le_sup' (fun k ↦ max (M k) 0) (Finset.mem_univ k)))
  have hMφ' : ∃ M₁ ≥ (0 : ℝ), ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → |φ' t| ≤ M₁ := by
    cases K with
    | zero => exact ⟨0, le_rfl, fun k ↦ Fin.elim0 k⟩
    | succ n =>
      have hfin : ∀ k : Fin (n + 1), ∃ M : ℝ, ∀ t ∈ Icc
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀), |φ' t| ≤ M := fun k ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont.continuousOn
        exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
      choose M hM using hfin
      refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max (M k) 0),
        le_trans (le_max_right _ _)
          (Finset.le_sup' (fun k : Fin (n + 1) ↦ max (M k) 0) (Finset.mem_univ 0)),
        fun k t ht ↦ ?_⟩
      have hm := abs_lt.mp ht
      exact (hM k t ⟨by linarith, by linarith⟩).trans
        ((le_max_left _ _).trans (Finset.le_sup' (fun k ↦ max (M k) 0) (Finset.mem_univ k)))
  rcases hMφ with ⟨M₀, hM₀, hφ_bd⟩
  rcases hMφ' with ⟨M₁, hM₁, hφ'_bd⟩
  have hdiv := integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy
    hφ_cont.measurable hφ'_cont.measurable hM₀ hM₁ hφ_bd hφ'_bd
  have hrew : (fun u ↦ F u * (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) *
        wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ (-F u) * (blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
        wallBlockWeight ha hN Δ₀ y u) := funext fun u ↦ by ring
  rw [hrew]
  refine Integrable.mono' (hdiv.norm.const_mul (max MF 0))
    ((hF_cont.neg.aestronglyMeasurable (measurableSet_closedBox _ _ _)).mul
      hdiv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedBox _ _ _)] with u hu
  rw [norm_mul, Real.norm_eq_abs, abs_neg]
  have h := hMF u hu
  rw [Real.norm_eq_abs] at h
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)

private lemma integrableOn_real_grad_mul_wallBlockWeight {N a K : ℕ}
    (ha : 1 ≤ a) (hN : a + K < N) {Δ₀ : ℝ} (_hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ}
    (_hy : y ∈ extWeylChamber N a K) {dF : Fin K → (Fin K → ℝ) → ℝ}
    (hdF_cont : ∀ k : Fin K, ContinuousOn (dF k)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) :
    IntegrableOn (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have hrew : (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ ∑ k : Fin K, dF k u * φ (u k) * wallBlockWeight ha hN Δ₀ y u :=
    funext fun u ↦ Finset.sum_mul _ _ _
  rw [hrew]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hcont : ContinuousOn (fun u ↦ dF k u * φ (u k) * wallBlockWeight ha hN Δ₀ y u) box :=
    ((hdF_cont k).mul (hφ_cont.comp (continuous_apply k)).continuousOn).mul
      (continuous_wallBlockWeight ha hN Δ₀ y).continuousOn
  exact hcont.integrableOn_compact (isCompact_closedBox K _ _)

private lemma setIntegral_ofReal_add_I_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) :
    ∫ x in s, ((f x : ℂ) + Complex.I * (g x : ℂ)) ∂μ =
      ((∫ x in s, f x ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x in s, g x ∂μ : ℝ) : ℂ) := by
  have hfC : IntegrableOn (fun x ↦ (f x : ℂ)) s μ := hf.ofReal
  have hgC : IntegrableOn (fun x ↦ Complex.I * (g x : ℂ)) s μ := hg.ofReal.const_mul Complex.I
  have hof : ∀ h : α → ℝ, IntegrableOn h s μ →
      ∫ x in s, (h x : ℂ) ∂μ = ((∫ x in s, h x ∂μ : ℝ) : ℂ) := fun h hh ↦ by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hh
  rw [integral_add hfC hgC, hof f hf, integral_const_mul, hof g hg]

/-- **Complex Block Integration by Parts** on `closedBox K yL yR`. -/
theorem setIntegral_mul_neg_blockDivRig_complex {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℂ} {dF : Fin K → (Fin K → ℝ) → ℂ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hF_deriv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun s : ℝ ↦ F (Function.update u k s)) (dF k u) (u k))
    (hdF_cont : ∀ k : Fin K, ContinuousOn (dF k)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) :
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      F u * (-blockDivRigComplex (le_of_lt hN) Δ₀ y φ φ' u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ) =
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (∑ k : Fin K, dF k u * φ (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ) := by
  let Fre : (Fin K → ℝ) → ℝ := fun u ↦ (F u).re
  let Fim : (Fin K → ℝ) → ℝ := fun u ↦ (F u).im
  let dFre : Fin K → (Fin K → ℝ) → ℝ := fun k u ↦ (dF k u).re
  let dFim : Fin K → (Fin K → ℝ) → ℝ := fun k u ↦ (dF k u).im
  let φre : ℝ → ℝ := fun t ↦ (φ t).re
  let φim : ℝ → ℝ := fun t ↦ (φ t).im
  let φ're : ℝ → ℝ := fun t ↦ (φ' t).re
  let φ'im : ℝ → ℝ := fun t ↦ (φ' t).im
  have hFre_cont : ContinuousOn Fre _ := Complex.continuous_re.comp_continuousOn hF_cont
  have hFim_cont : ContinuousOn Fim _ := Complex.continuous_im.comp_continuousOn hF_cont
  have hdFre_cont : ∀ k, ContinuousOn (dFre k) _ := fun k ↦
    Complex.continuous_re.comp_continuousOn (hdF_cont k)
  have hdFim_cont : ∀ k, ContinuousOn (dFim k) _ := fun k ↦
    Complex.continuous_im.comp_continuousOn (hdF_cont k)
  have hFre_d : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun s : ℝ ↦ Fre (Function.update u k s)) (dFre k u) (u k) := fun u hu k ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (u k) (hF_deriv u hu k)
  have hFim_d : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun s : ℝ ↦ Fim (Function.update u k s)) (dFim k u) (u k) := fun u hu k ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (u k) (hF_deriv u hu k)
  have hφre_cont : Continuous φre := Complex.continuous_re.comp hφ_cont
  have hφim_cont : Continuous φim := Complex.continuous_im.comp hφ_cont
  have hφ're_cont : Continuous φ're := Complex.continuous_re.comp hφ'_cont
  have hφ'im_cont : Continuous φ'im := Complex.continuous_im.comp hφ'_cont
  have hφre_d : ∀ t, HasDerivAt φre (φ're t) t := fun t ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have hφim_d : ∀ t, HasDerivAt φim (φ'im t) t := fun t ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have h1 := setIntegral_mul_neg_blockDivRig ha hN hΔ hy hFre_cont hFre_d hdFre_cont
    hφre_cont.measurable hφ're_cont.measurable (fun _ ↦ hφre_cont.continuousOn)
    (fun _ t _ ↦ hφre_d t) (fun _ ↦ hφ're_cont.continuousOn)
  have h2 := setIntegral_mul_neg_blockDivRig ha hN hΔ hy hFim_cont hFim_d hdFim_cont
    hφim_cont.measurable hφ'im_cont.measurable (fun _ ↦ hφim_cont.continuousOn)
    (fun _ t _ ↦ hφim_d t) (fun _ ↦ hφ'im_cont.continuousOn)
  have h3 := setIntegral_mul_neg_blockDivRig ha hN hΔ hy hFre_cont hFre_d hdFre_cont
    hφim_cont.measurable hφ'im_cont.measurable (fun _ ↦ hφim_cont.continuousOn)
    (fun _ t _ ↦ hφim_d t) (fun _ ↦ hφ'im_cont.continuousOn)
  have h4 := setIntegral_mul_neg_blockDivRig ha hN hΔ hy hFim_cont hFim_d hdFim_cont
    hφre_cont.measurable hφ're_cont.measurable (fun _ ↦ hφre_cont.continuousOn)
    (fun _ t _ ↦ hφre_d t) (fun _ ↦ hφ're_cont.continuousOn)
  have hiL1 := integrableOn_real_mul_neg_blockDivRig ha hN hΔ hy hFre_cont hφre_cont hφ're_cont
  have hiL2 := integrableOn_real_mul_neg_blockDivRig ha hN hΔ hy hFim_cont hφim_cont hφ'im_cont
  have hiL3 := integrableOn_real_mul_neg_blockDivRig ha hN hΔ hy hFre_cont hφim_cont hφ'im_cont
  have hiL4 := integrableOn_real_mul_neg_blockDivRig ha hN hΔ hy hFim_cont hφre_cont hφ're_cont
  have hiR1 := integrableOn_real_grad_mul_wallBlockWeight ha hN hΔ hy hdFre_cont hφre_cont
  have hiR2 := integrableOn_real_grad_mul_wallBlockWeight ha hN hΔ hy hdFim_cont hφim_cont
  have hiR3 := integrableOn_real_grad_mul_wallBlockWeight ha hN hΔ hy hdFre_cont hφim_cont
  have hiR4 := integrableOn_real_grad_mul_wallBlockWeight ha hN hΔ hy hdFim_cont hφre_cont
  have hLHS_eq : (fun u ↦ F u * (-blockDivRigComplex (le_of_lt hN) Δ₀ y φ φ' u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
      fun u ↦ (((Fre u * (-blockDivRig (le_of_lt hN) Δ₀ y φre φ're u) *
          wallBlockWeight ha hN Δ₀ y u -
          Fim u * (-blockDivRig (le_of_lt hN) Δ₀ y φim φ'im u) *
          wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ) +
        Complex.I * ((Fre u * (-blockDivRig (le_of_lt hN) Δ₀ y φim φ'im u) *
          wallBlockWeight ha hN Δ₀ y u +
          Fim u * (-blockDivRig (le_of_lt hN) Δ₀ y φre φ're u) *
          wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ)) := by
    funext u; rw [blockDivRigComplex_eq_re_add_im]
    apply Complex.ext <;> simp [Fre, Fim, φre, φim, φ're, φ'im] <;> ring
  have hRHS_eq : (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
      fun u ↦ ((((∑ k : Fin K, dFre k u * φre (u k)) * wallBlockWeight ha hN Δ₀ y u -
          (∑ k : Fin K, dFim k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ) +
        Complex.I * (((∑ k : Fin K, dFre k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u +
          (∑ k : Fin K, dFim k u * φre (u k)) *
            wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ)) := by
    funext u
    have hre : ((∑ k : Fin K, dF k u * φ (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ)).re =
        (∑ k : Fin K, dFre k u * φre (u k)) * wallBlockWeight ha hN Δ₀ y u -
          (∑ k : Fin K, dFim k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Finset.sum_mul, ← Finset.sum_sub_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [dFre, dFim, φre, φim]; ring
    have him : ((∑ k : Fin K, dF k u * φ (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ)).im =
        (∑ k : Fin K, dFre k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u +
          (∑ k : Fin K, dFim k u * φre (u k)) * wallBlockWeight ha hN Δ₀ y u := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Finset.sum_mul, ← Finset.sum_add_distrib, Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [dFre, dFim, φre, φim]; ring
    apply Complex.ext
    · simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im] using hre
    · simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re] using him
  have hiL12 : IntegrableOn (fun u ↦
      Fre u * (-blockDivRig (le_of_lt hN) Δ₀ y φre φ're u) * wallBlockWeight ha hN Δ₀ y u -
      Fim u * (-blockDivRig (le_of_lt hN) Δ₀ y φim φ'im u) * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := hiL1.sub hiL2
  have hiL34 : IntegrableOn (fun u ↦
      Fre u * (-blockDivRig (le_of_lt hN) Δ₀ y φim φ'im u) * wallBlockWeight ha hN Δ₀ y u +
      Fim u * (-blockDivRig (le_of_lt hN) Δ₀ y φre φ're u) * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := hiL3.add hiL4
  have hiR12 : IntegrableOn (fun u ↦
      (∑ k : Fin K, dFre k u * φre (u k)) * wallBlockWeight ha hN Δ₀ y u -
      (∑ k : Fin K, dFim k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := hiR1.sub hiR2
  have hiR34 : IntegrableOn (fun u ↦
      (∑ k : Fin K, dFre k u * φim (u k)) * wallBlockWeight ha hN Δ₀ y u +
      (∑ k : Fin K, dFim k u * φre (u k)) * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := hiR3.add hiR4
  rw [show ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        F u * (-blockDivRigComplex (le_of_lt hN) Δ₀ y φ φ' u) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ) = _ from
      by rw [hLHS_eq, setIntegral_ofReal_add_I_mul hiL12 hiL34],
    show ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        (∑ k : Fin K, dF k u * φ (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ) = _ from
      by rw [hRHS_eq, setIntegral_ofReal_add_I_mul hiR12 hiR34]]
  rw [integral_sub hiL1 hiL2, integral_add hiL3 hiL4,
    integral_sub hiR1 hiR2, integral_add hiR3 hiR4, h1, h2, h3, h4]

end ProbabilityTheory
