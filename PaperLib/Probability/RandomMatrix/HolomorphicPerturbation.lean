/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.HolomorphicEigenvalue

import PaperLib.Analysis.Calculus.IteratedDifferentiable

/-!
# Holomorphic Level-Repulsion Perturbation and Higher-Derivative Bounds

This module develops a textbook-general perturbation theory for the holomorphic continuation
`holomorphicEigenvalueQ` of the level-repulsion functional `eigenvalueQ` along linear matrix
pencils `H₀ + s • V`, together with arbitrary-order `C^n` derivative bounds for cutoff-localized
and coupled multivariate eigenvalue observables. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Probability.RandomMatrix.holomorphicEigenvalueQ_eq_diffIntegral_add_sum`: exact
  contour-splitting identity decomposing `holomorphicEigenvalueQ` into a resolvent-difference
  contour integral and a shifted unperturbed spectral sum.
* `PaperLib.Probability.RandomMatrix.holomorphicEigenvalueQ_diffContOnCl`: holomorphicity and
  boundary continuity of `holomorphicEigenvalueQ` on any strictly smaller disc `ball 0 T₁`
  (`0 < T₁ < T₀`).
* `PaperLib.Probability.RandomMatrix.norm_holomorphicEigenvalueQ_le` and
  `PaperLib.Probability.RandomMatrix.norm_holomorphicEigenvalueQ_le_small`: quantitative
  perturbation bounds for `‖holomorphicEigenvalueQ H₀ V c r s‖` in terms of `‖s‖`, resolvent
  bounds, and `eigenvalueQ H₀ hH₀ α`.
* `PaperLib.Probability.RandomMatrix.holomorphicEigenvalueQ_ofReal`: real-axis identification
  of `holomorphicEigenvalueQ` with `eigenvalueQ` on `Set.Icc (-T₀) T₀`.
* `PaperLib.Probability.RandomMatrix.active_branch_eigenvalue_and_Q_deriv_bounds`: arbitrary-order
  `C^n` regularity and Cauchy derivative bounds for rescaled isolated eigenvalues and normalized
  level-repulsion functionals.
* `PaperLib.Probability.RandomMatrix.inactive_branch_not_simple_or_Q_gt_on_Ioo` and
  `PaperLib.Probability.RandomMatrix.eigenvalueQCutoff_eq_zero_on_Ioo_of_inactive`: contour-
  perturbation reversal lemma and identical vanishing of `eigenvalueQCutoff` in the inactive
  branch.
* `PaperLib.Probability.RandomMatrix.exists_deriv_bound_cutoff_observable_poly`,
  `PaperLib.Probability.RandomMatrix.exists_deriv_bound_cutoff_observable`, and
  `PaperLib.Probability.RandomMatrix.exists_deriv_bound_coupled_observable_poly`: unified
  arbitrary-order `C^n` derivative bounds with polynomial dependence on the number of tracked
  eigenvalues for cutoff-localized and coupled observables.
-/

noncomputable section

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Complex Matrix Metric MeasureTheory Topology ProbabilityTheory

namespace PaperLib.Probability.RandomMatrix

/-! ### Contour Splitting, Holomorphicity, and Quantitative Perturbation Bounds -/

section ContourPerturbation

/-- Exact contour-splitting formula decomposing `holomorphicEigenvalueQ` on `closedBall 0 T₀` into
a resolvent-difference contour integral plus a shifted unperturbed spectral sum. -/
public theorem holomorphicEigenvalueQ_eq_diffIntegral_add_sum {m : ℕ}
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {r T₀ : ℝ} (hr : 0 < r)
    (hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere (hH₀.eigenvalues₀ α : ℂ) r,
      IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hgap : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      (hH₀.eigenvalues₀ β : ℂ) ∉ closedBall (hH₀.eigenvalues₀ α : ℂ) r)
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) T₀)
    (hu : holomorphicEigenvalue H₀ V (hH₀.eigenvalues₀ α : ℂ) r s ∈
      ball (hH₀.eigenvalues₀ α : ℂ) r) :
    holomorphicEigenvalueQ H₀ V (hH₀.eigenvalues₀ α : ℂ) r s =
      ((m : ℂ) ^ 2)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((hH₀.eigenvalues₀ α : ℂ), r),
          (z - holomorphicEigenvalue H₀ V (hH₀.eigenvalues₀ α : ℂ) r s) ^ (-2 : ℤ) *
            ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)) +
      ((m : ℂ) ^ 2)⁻¹ * ∑ β ∈ Finset.univ.erase α,
        (((hH₀.eigenvalues₀ β : ℂ) -
          holomorphicEigenvalue H₀ V (hH₀.eigenvalues₀ α : ℂ) r s) ^ 2)⁻¹ := by
  set c : ℂ := (hH₀.eigenvalues₀ α : ℂ)
  set u : ℂ := holomorphicEigenvalue H₀ V c r s
  have hT₀_nn : 0 ≤ T₀ := (norm_nonneg s).trans (mem_closedBall_zero_iff.mp hs)
  have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) T₀ := mem_closedBall_self hT₀_nn
  have hz_ne_u (z : ℂ) (hz : z ∈ sphere c r) : z - u ≠ 0 := by
    intro h0
    have hzu : z = u := sub_eq_zero.mp h0
    have hlt : ‖u - c‖ < r := mem_ball_iff_norm.mp hu
    have heq : ‖z - c‖ = r := mem_sphere_iff_norm.mp hz
    rw [hzu] at heq
    linarith
  have hz_not_spec (z : ℂ) (hz : z ∈ sphere c r) : z ∉ spectrum ℂ H₀ := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
    have hunit : IsUnit (H₀ - z • 1) := by
      simpa using hU_prod ((0 : ℂ), z) ⟨h0_cb, hz⟩
    have hneg := hunit.neg
    rw [neg_sub] at hneg
    exact hneg
  have hpow_cont : ContinuousOn (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ)) (sphere c r) := fun z hz ↦
    ((continuousAt_id.sub continuousAt_const).zpow₀ (-2)
      (Or.inl (hz_ne_u z hz))).continuousWithinAt
  have htr_s : ContinuousOn (fun z : ℂ ↦ (H₀ + s • V - z • 1)⁻¹.trace) (sphere c r) :=
    continuousOn_perturbed_resolvent_trace_slice hU_prod fun z hz ↦ ⟨hs, hz⟩
  have htr_0 : ContinuousOn (fun z : ℂ ↦ (H₀ - z • 1)⁻¹.trace) (sphere c r) := by
    simpa using continuousOn_perturbed_resolvent_trace_slice hU_prod fun z hz ↦ ⟨h0_cb, hz⟩
  have hci_diff : CircleIntegrable
      (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) *
        ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)) c r :=
    (hpow_cont.mul (htr_s.sub htr_0)).circleIntegrable hr.le
  have hci_0 : CircleIntegrable
      (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * (H₀ - z • 1)⁻¹.trace) c r :=
    (hpow_cont.mul htr_0).circleIntegrable hr.le
  have hadd_fn : (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * (H₀ + s • V - z • 1)⁻¹.trace) =
      (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) *
        ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace) +
        (z - u) ^ (-2 : ℤ) * (H₀ - z • 1)⁻¹.trace) := by
    ext z; ring
  have hterm0 : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(c, r), (z - u) ^ (-2 : ℤ) * (H₀ - z • 1)⁻¹.trace =
      ∑ β ∈ Finset.univ.erase α, (((hH₀.eigenvalues₀ β : ℂ) - u) ^ 2)⁻¹ := by
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * (H₀ - z • 1)⁻¹.trace)
        (fun z : ℂ ↦ ∑ β : Fin (Fintype.card (Fin m)),
          (z - u) ^ (-2 : ℤ) * ((hH₀.eigenvalues₀ β : ℂ) - z)⁻¹) (sphere c r) := by
      intro z hz
      dsimp only
      rw [trace_inv_sub_smul_one_eigenvalues₀ hH₀ (hz_not_spec z hz), Finset.mul_sum]
    have hci_β (β : Fin (Fintype.card (Fin m))) :
        CircleIntegrable
          (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * ((hH₀.eigenvalues₀ β : ℂ) - z)⁻¹) c r := by
      refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
      have hne2 : (hH₀.eigenvalues₀ β : ℂ) - z ≠ 0 := by
        intro h0
        have hz_eq : z = (hH₀.eigenvalues₀ β : ℂ) := (sub_eq_zero.mp h0).symm
        by_cases hβα : β = α
        · subst hβα
          rw [hz_eq] at hz
          change (hH₀.eigenvalues₀ β : ℂ) ∈ sphere (hH₀.eigenvalues₀ β : ℂ) r at hz
          rw [mem_sphere_iff_norm, sub_self, norm_zero] at hz
          linarith
        · exact hgap β hβα (hz_eq ▸ sphere_subset_closedBall hz)
      exact (((continuousAt_id.sub continuousAt_const).zpow₀ (-2)
        (Or.inl (hz_ne_u z hz))).mul
        ((continuousAt_const.sub continuousAt_id).inv₀ hne2)).continuousWithinAt
    rw [circleIntegral.integral_congr hr.le hcongr,
      circleIntegral.integral_fun_sum fun β _ ↦ hci_β β, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_mem_ball hr hu (mem_ball_self hr),
      zero_add]
    exact Finset.sum_congr rfl fun β hβ ↦
      two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_notMem_closedBall hr hu
        (hgap β (Finset.ne_of_mem_erase hβ))
  rw [holomorphicEigenvalueQ_def]
  change ((m : ℂ) ^ 2)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(c, r), (z - u) ^ (-2 : ℤ) * (H₀ + s • V - z • 1)⁻¹.trace) = _
  rw [hadd_fn, circleIntegral.integral_add hci_diff hci_0, smul_add, mul_add, hterm0]

/-- Holomorphicity on `ball 0 T₁` and continuity on `closedBall 0 T₁` of `holomorphicEigenvalueQ`
for any `0 < T₁ < T₀`. -/
public theorem holomorphicEigenvalueQ_diffContOnCl {m : ℕ}
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} {c : ℂ} {r T₀ T₁ K_R ρ : ℝ}
    (hr : 0 < r) (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T₀)
    (hKR : 0 < K_R) (hT₀_KR : T₀ ≤ (4 * K_R)⁻¹)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hlam_dc : DiffContOnCl ℂ (holomorphicEigenvalue H₀ V c r) (ball (0 : ℂ) T₀))
    (hlam_bnd : ∀ s ∈ closedBall (0 : ℂ) T₀,
      ‖holomorphicEigenvalue H₀ V c r s - c‖ ≤ ρ * r)
    (hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r,
      IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hR₀_bnd : ∀ z ∈ sphere c r, ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R) :
    DiffContOnCl ℂ (holomorphicEigenvalueQ H₀ V c r) (ball (0 : ℂ) T₁) := by
  have hT₀_pos : 0 < T₀ := hT₁_pos.trans hT₁_lt
  have hgap_T : 0 < T₀ - T₁ := sub_pos.mpr hT₁_lt
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hT₁_sub : closedBall (0 : ℂ) T₁ ⊆ ball (0 : ℂ) T₀ := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hs).trans_lt hT₁_lt
  have hU₀ (z : ℂ) (hz : z ∈ sphere c r) : IsUnit (H₀ - z • 1) := by
    simpa using hU_prod ((0 : ℂ), z) ⟨mem_closedBall_self hT₀_pos.le, hz⟩
  have hz_sub_lam_ge (s : ℂ) (hs : s ∈ closedBall (0 : ℂ) T₀) (z : ℂ) (hz : z ∈ sphere c r) :
      (1 - ρ) * r ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ := by
    have h1 := hlam_bnd s hs
    have hzc : ‖z - c‖ = r := mem_sphere_iff_norm.mp hz
    have htri : ‖z - c‖ ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ +
        ‖holomorphicEigenvalue H₀ V c r s - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - holomorphicEigenvalue H₀ V c r s)
        (holomorphicEigenvalue H₀ V c r s - c)
    linarith
  have hz_sub_lam_ne (s : ℂ) (hs : s ∈ closedBall (0 : ℂ) T₀) (z : ℂ) (hz : z ∈ sphere c r) :
      z - holomorphicEigenvalue H₀ V c r s ≠ 0 := by
    intro h0
    have hge := hz_sub_lam_ge s hs z hz
    rw [h0, norm_zero] at hge
    have hpos : 0 < (1 - ρ) * r := mul_pos h1mρ hr
    linarith
  have hlam_deriv_bnd : ∀ s ∈ ball (0 : ℂ) T₁,
      ‖deriv (holomorphicEigenvalue H₀ V c r) s‖ ≤ (ρ * r) / (T₀ - T₁) := fun s hs ↦ by
    have hsub_b : ball s (T₀ - T₁) ⊆ ball (0 : ℂ) T₀ := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have h1 : ‖w - s‖ < T₀ - T₁ := mem_ball_iff_norm.mp hw
      have h2 : ‖s‖ < T₁ := mem_ball_zero_iff.mp hs
      calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ < (T₀ - T₁) + T₁ := by linarith
        _ = T₀ := by ring
    have hsub_sph : sphere s (T₀ - T₁) ⊆ closedBall (0 : ℂ) T₀ := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖w - s‖ = T₀ - T₁ := mem_sphere_iff_norm.mp hw
      have h2 : ‖s‖ < T₁ := mem_ball_zero_iff.mp hs
      calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ (T₀ - T₁) + T₁ := by linarith
        _ = T₀ := by ring
    have hshifted : DiffContOnCl ℂ (fun w ↦ holomorphicEigenvalue H₀ V c r w - c)
        (ball s (T₀ - T₁)) := (hlam_dc.sub diffContOnCl_const).mono hsub_b
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
      hgap_T hshifted (fun w hw ↦ hlam_bnd w (hsub_sph hw))
    simpa [iteratedDeriv_one, deriv_sub_const] using h1
  set C_lam' : ℝ := (ρ * r) / (T₀ - T₁)
  set C_f' : ℝ := 2 * (((1 - ρ) * r) ^ 3)⁻¹ * C_lam' * (2 * (m : ℝ) * K_R) +
    (((1 - ρ) * r) ^ 2)⁻¹ * (8 * (m : ℝ) * K_R ^ 2)
  have hlam_cont_T₁ : ContinuousOn (holomorphicEigenvalue H₀ V c r) (closedBall (0 : ℂ) T₁) :=
    (hlam_dc.differentiableOn.mono hT₁_sub).continuousOn
  have hf_cont : ContinuousOn
      (fun p : ℂ × ℂ ↦ (p.2 - holomorphicEigenvalue H₀ V c r p.1) ^ (-2 : ℤ) *
        (H₀ + p.1 • V - p.2 • 1)⁻¹.trace)
      (closedBall (0 : ℂ) T₁ ×ˢ sphere c r) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ ↦ p.2 - holomorphicEigenvalue H₀ V c r p.1)
        (closedBall (0 : ℂ) T₁ ×ˢ sphere c r) :=
      continuous_snd.continuousOn.sub
        (hlam_cont_T₁.comp continuous_fst.continuousOn fun p hp ↦ hp.1)
    have hpow : ContinuousOn
        (fun p : ℂ × ℂ ↦ (p.2 - holomorphicEigenvalue H₀ V c r p.1) ^ (-2 : ℤ))
        (closedBall (0 : ℂ) T₁ ×ˢ sphere c r) := fun p hp ↦
      (h1 p hp).zpow₀ (-2)
        (Or.inl (hz_sub_lam_ne p.1 (ball_subset_closedBall (hT₁_sub hp.1)) p.2 hp.2))
    have htr : ContinuousOn (fun p : ℂ × ℂ ↦ (H₀ + p.1 • V - p.2 • 1)⁻¹.trace)
        (closedBall (0 : ℂ) T₁ ×ˢ sphere c r) :=
      (continuousOn_perturbed_resolvent_trace hU_prod).mono fun p hp ↦
        ⟨ball_subset_closedBall (hT₁_sub hp.1), hp.2⟩
    exact hpow.mul htr
  let f' : ℂ → ℂ → ℂ := fun s z ↦
    (2 * (z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ) *
      deriv (holomorphicEigenvalue H₀ V c r) s) * (H₀ + s • V - z • 1)⁻¹.trace +
    (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
      (-((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace)
  have hdc := diffContOnCl_two_pi_i_inv_circleIntegral_param (c := c) (r := r) (T₀ := T₁)
    (C_der := C_f') hr hT₁_pos
    (f := fun s z ↦ (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
      (H₀ + s • V - z • 1)⁻¹.trace)
    (f' := f') hf_cont
    (fun s hs z hz ↦ by
      have hs0 : s ∈ ball (0 : ℂ) T₀ := hT₁_sub (ball_subset_closedBall hs)
      have hlam_d : HasDerivAt (holomorphicEigenvalue H₀ V c r)
          (deriv (holomorphicEigenvalue H₀ V c r) s) s :=
        (hlam_dc.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hs0)).hasDerivAt
      have hsub_d : HasDerivAt (fun w ↦ z - holomorphicEigenvalue H₀ V c r w)
          (-deriv (holomorphicEigenvalue H₀ V c r) s) s := hlam_d.const_sub z
      have hne := hz_sub_lam_ne s (ball_subset_closedBall hs0) z hz
      have hpow_d : HasDerivAt (fun w ↦ (z - holomorphicEigenvalue H₀ V c r w) ^ (-2 : ℤ))
          (2 * (z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ) *
            deriv (holomorphicEigenvalue H₀ V c r) s) s := by
        have h1 := (hasDerivAt_zpow (-2 : ℤ) (z - holomorphicEigenvalue H₀ V c r s)
          (Or.inl hne)).comp s hsub_d
        have hd_eq : (↑(-2 : ℤ) : ℂ) * (z - holomorphicEigenvalue H₀ V c r s) ^ ((-2 : ℤ) - 1) *
            -deriv (holomorphicEigenvalue H₀ V c r) s =
            2 * (z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ) *
            deriv (holomorphicEigenvalue H₀ V c r) s := by
          rw [show (-2 : ℤ) - 1 = -3 by norm_num, Int.cast_neg, Int.cast_ofNat]
          ring
        rw [hd_eq] at h1
        exact h1
      have hs_lt : ‖s‖ < (4 * K_R)⁻¹ := (mem_ball_zero_iff.mp hs0).trans_le hT₀_KR
      have htr_d := hasDerivAt_trace_perturbed_resolvent (hU₀ z hz) hKR (hR₀_bnd z hz) hV hs_lt
      exact hpow_d.mul htr_d)
    (fun s hs ↦ by
      have hs_cb : s ∈ closedBall (0 : ℂ) T₀ :=
        ball_subset_closedBall (hT₁_sub (ball_subset_closedBall hs))
      have htr_c : ContinuousOn (fun z : ℂ ↦ (H₀ + s • V - z • 1)⁻¹.trace) (sphere c r) :=
        continuousOn_perturbed_resolvent_trace_slice hU_prod fun z hz ↦ ⟨hs_cb, hz⟩
      have hp3 : ContinuousOn (fun z : ℂ ↦ (z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ))
          (sphere c r) := fun z hz ↦
        ((continuousAt_id.sub continuousAt_const).zpow₀ (-3)
          (Or.inl (hz_sub_lam_ne s hs_cb z hz))).continuousWithinAt
      have hp2 : ContinuousOn (fun z : ℂ ↦ (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ))
          (sphere c r) := fun z hz ↦
        ((continuousAt_id.sub continuousAt_const).zpow₀ (-2)
          (Or.inl (hz_sub_lam_ne s hs_cb z hz))).continuousWithinAt
      exact ((continuousOn_const.mul hp3).mul continuousOn_const).mul htr_c |>.add
        (hp2.mul (continuousOn_deriv_trace_perturbed_resolvent hU_prod
          fun z hz ↦ ⟨hs_cb, hz⟩).neg))
    (fun s hs z hz ↦ by
      have hs0 : s ∈ ball (0 : ℂ) T₀ := hT₁_sub (ball_subset_closedBall hs)
      have hs_cb : s ∈ closedBall (0 : ℂ) T₀ := ball_subset_closedBall hs0
      have hs_le : ‖s‖ ≤ (4 * K_R)⁻¹ := (mem_closedBall_zero_iff.mp hs_cb).trans hT₀_KR
      have hge := hz_sub_lam_ge s hs_cb z hz
      have hp3 : ‖(z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ)‖ ≤
          (((1 - ρ) * r) ^ 3)⁻¹ := by
        rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
          norm_inv, norm_pow]
        have hcb : ((1 - ρ) * r) ^ 3 ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ ^ 3 := by gcongr
        exact inv_anti₀ (by positivity) hcb
      have hp2 : ‖(z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ)‖ ≤
          (((1 - ρ) * r) ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
          norm_inv, norm_pow]
        have hsq : ((1 - ρ) * r) ^ 2 ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ ^ 2 := by gcongr
        exact inv_anti₀ (by positivity) hsq
      have htr_bnd : ‖(H₀ + s • V - z • 1)⁻¹.trace‖ ≤ 2 * (m : ℝ) * K_R := by
        rw [Matrix.trace]
        calc ‖∑ a : Fin m, (H₀ + s • V - z • 1)⁻¹ a a‖
            ≤ ∑ a : Fin m, ‖(H₀ + s • V - z • 1)⁻¹ a a‖ := norm_sum_le _ _
          _ ≤ ∑ _a : Fin m, (2 * K_R) := Finset.sum_le_sum fun a _ ↦
              norm_perturbed_resolvent_apply_le (hU₀ z hz) hKR (hR₀_bnd z hz) hV hs_le a a
          _ = 2 * (m : ℝ) * K_R := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hd_tr := norm_deriv_trace_perturbed_resolvent_le (hU₀ z hz) hKR (hR₀_bnd z hz) hV hs_le
      have hdl := hlam_deriv_bnd s hs
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        have h1 : 2 * ‖(z - holomorphicEigenvalue H₀ V c r s) ^ (-3 : ℤ)‖ *
            ‖deriv (holomorphicEigenvalue H₀ V c r) s‖ ≤
            2 * (((1 - ρ) * r) ^ 3)⁻¹ * C_lam' := by gcongr
        exact mul_le_mul h1 htr_bnd (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul hp2 hd_tr (norm_nonneg _) (by positivity))
  have hfun : holomorphicEigenvalueQ H₀ V c r = fun s : ℂ ↦
      ((m : ℂ) ^ 2)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
          (H₀ + s • V - z • 1)⁻¹.trace) := by
    funext s; exact holomorphicEigenvalueQ_def H₀ V c r s
  rw [hfun]
  exact ⟨(differentiableOn_const _).mul hdc.differentiableOn,
    continuousOn_const.mul hdc.continuousOn⟩

/-- Quantitative perturbation bound for `‖holomorphicEigenvalueQ H₀ V c r s‖` on `closedBall 0 T₀`
in terms of `‖s‖`, the squared-resolvent entry bound `K_R2`, and `eigenvalueQ H₀ hH₀ α`. -/
public theorem norm_holomorphicEigenvalueQ_le {m : ℕ} (hm : 1 ≤ m)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {r T₀ K_R K_R2 ρ : ℝ}
    (hr : 0 < r) (hKR : 0 < K_R) (hKR2 : 0 ≤ K_R2) (hT₀_KR : T₀ ≤ (4 * K_R)⁻¹)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere (hH₀.eigenvalues₀ α : ℂ) r,
      IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hR₀_bnd : ∀ z ∈ sphere (hH₀.eigenvalues₀ α : ℂ) r, ∀ a b : Fin m,
      ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hR₀_sq_bnd : ∀ z ∈ sphere (hH₀.eigenvalues₀ α : ℂ) r, ∀ a b : Fin m,
      ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ K_R2)
    (hgap : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      2 * r ≤ |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α|)
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) T₀)
    (hlam_bnd : ‖holomorphicEigenvalue H₀ V (hH₀.eigenvalues₀ α : ℂ) r s -
      (hH₀.eigenvalues₀ α : ℂ)‖ ≤ ρ * r) :
    ‖holomorphicEigenvalueQ H₀ V (hH₀.eigenvalues₀ α : ℂ) r s‖ ≤
      4 * ‖s‖ * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
        (1 - ρ / 2)⁻¹ ^ 2 * eigenvalueQ H₀ hH₀ α := by
  set c : ℂ := (hH₀.eigenvalues₀ α : ℂ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have h1mρ2 : 0 < 1 - ρ / 2 := by linarith
  have hT₀_nn : 0 ≤ T₀ := (norm_nonneg s).trans (mem_closedBall_zero_iff.mp hs)
  have hs_KR : ‖s‖ ≤ (4 * K_R)⁻¹ := (mem_closedBall_zero_iff.mp hs).trans hT₀_KR
  have hU₀ (z : ℂ) (hz : z ∈ sphere c r) : IsUnit (H₀ - z • 1) := by
    simpa using hU_prod ((0 : ℂ), z) ⟨mem_closedBall_self hT₀_nn, hz⟩
  have hgap_out : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      (hH₀.eigenvalues₀ β : ℂ) ∉ closedBall c r := fun β hβα hcb ↦ by
    have hle := mem_closedBall_iff_norm.mp hcb
    dsimp only [c] at hle
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hle
    linarith [hgap β hβα]
  have hu_ball : holomorphicEigenvalue H₀ V c r s ∈ ball c r := by
    rw [mem_ball_iff_norm]
    calc ‖holomorphicEigenvalue H₀ V c r s - c‖ ≤ ρ * r := hlam_bnd
      _ < 1 * r := mul_lt_mul_of_pos_right hρ_lt hr
      _ = r := one_mul r
  rw [holomorphicEigenvalueQ_eq_diffIntegral_add_sum hH₀ hr hU_prod hgap_out hs hu_ball]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Difference integral term.
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hpt : ∀ z ∈ sphere c r,
        ‖(z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
          ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)‖ ≤
          (((1 - ρ) * r) ^ 2)⁻¹ * (4 * ‖s‖ * K_R2) := fun z hz ↦ by
      rw [norm_mul]
      have hge : (1 - ρ) * r ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ := by
        have hzc : ‖z - c‖ = r := mem_sphere_iff_norm.mp hz
        have htri : ‖z - c‖ ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ +
            ‖holomorphicEigenvalue H₀ V c r s - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - holomorphicEigenvalue H₀ V c r s)
            (holomorphicEigenvalue H₀ V c r s - c)
        linarith
      have h1 : ‖(z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ)‖ ≤
          (((1 - ρ) * r) ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
          norm_inv, norm_pow]
        have hsq : ((1 - ρ) * r) ^ 2 ≤ ‖z - holomorphicEigenvalue H₀ V c r s‖ ^ 2 := by gcongr
        exact inv_anti₀ (by positivity) hsq
      have h2 := norm_trace_perturbed_resolvent_sub_le (hU₀ z hz) hKR hKR2
        (hR₀_bnd z hz) (hR₀_sq_bnd z hz) hV hs_KR
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hint := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
    field_simp [hm_pos.ne', hr.ne', h1mρ.ne']
  · -- Shifted unperturbed spectral sum term.
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum : ‖∑ β ∈ Finset.univ.erase α,
          (((hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s) ^ 2)⁻¹‖ ≤
        (1 - ρ / 2)⁻¹ ^ 2 * ∑ β ∈ Finset.univ.erase α,
          ((hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
      have hβα : β ≠ α := Finset.ne_of_mem_erase hβ
      have hgap_β := hgap β hβα
      have hdist_ge : (1 - ρ / 2) * |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| ≤
          ‖(hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s‖ := by
        have htri : ‖(hH₀.eigenvalues₀ β : ℂ) - c‖ ≤
            ‖(hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s‖ +
            ‖holomorphicEigenvalue H₀ V c r s - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            ((hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s)
            (holomorphicEigenvalue H₀ V c r s - c)
        have hnorm_c : ‖(hH₀.eigenvalues₀ β : ℂ) - c‖ =
            |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| := by
          dsimp only [c]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_c] at htri
        have hρ_gap : ρ * r ≤ (ρ / 2) * |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| := by
          have : ρ * (2 * r) ≤ ρ * |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| :=
            mul_le_mul_of_nonneg_left hgap_β hρ_nn
          linarith
        linarith
      have hpos_gap : 0 < |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| := by linarith
      rw [norm_inv, norm_pow]
      have hsq : ((1 - ρ / 2) * |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α|) ^ 2 ≤
          ‖(hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s‖ ^ 2 := by gcongr
      refine (inv_anti₀ (by positivity) hsq).trans_eq ?_
      rw [mul_pow, sq_abs, mul_inv, inv_pow]
    calc ((m : ℝ) ^ 2)⁻¹ * ‖∑ β ∈ Finset.univ.erase α,
            (((hH₀.eigenvalues₀ β : ℂ) - holomorphicEigenvalue H₀ V c r s) ^ 2)⁻¹‖
        ≤ ((m : ℝ) ^ 2)⁻¹ * ((1 - ρ / 2)⁻¹ ^ 2 * ∑ β ∈ Finset.univ.erase α,
            ((hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2)⁻¹) := by gcongr
      _ = (1 - ρ / 2)⁻¹ ^ 2 * eigenvalueQ H₀ hH₀ α := by rw [eigenvalueQ_eq]; ring

/-- Small-disc uniform specialization of `norm_holomorphicEigenvalueQ_le` on
`closedBall 0 s_max` (`s_max ≤ T₀`). -/
public theorem norm_holomorphicEigenvalueQ_le_small {m : ℕ} (hm : 1 ≤ m)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {r T₀ s_max K_R K_R2 ρ : ℝ}
    (hr : 0 < r) (hs_max : s_max ≤ T₀)
    (hKR : 0 < K_R) (hKR2 : 0 ≤ K_R2) (hT₀_KR : T₀ ≤ (4 * K_R)⁻¹)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere (hH₀.eigenvalues₀ α : ℂ) r,
      IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hR₀_bnd : ∀ z ∈ sphere (hH₀.eigenvalues₀ α : ℂ) r, ∀ a b : Fin m,
      ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hR₀_sq_bnd : ∀ z ∈ sphere (hH₀.eigenvalues₀ α : ℂ) r, ∀ a b : Fin m,
      ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ K_R2)
    (hgap : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      2 * r ≤ |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α|)
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) s_max)
    (hlam_bnd : ‖holomorphicEigenvalue H₀ V (hH₀.eigenvalues₀ α : ℂ) r s -
      (hH₀.eigenvalues₀ α : ℂ)‖ ≤ ρ * r) :
    ‖holomorphicEigenvalueQ H₀ V (hH₀.eigenvalues₀ α : ℂ) r s‖ ≤
      4 * s_max * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
        (1 - ρ / 2)⁻¹ ^ 2 * eigenvalueQ H₀ hH₀ α := by
  have hs_le : ‖s‖ ≤ s_max := mem_closedBall_zero_iff.mp hs
  have hs_T₀ : s ∈ closedBall (0 : ℂ) T₀ := mem_closedBall_zero_iff.mpr (hs_le.trans hs_max)
  have h1 := norm_holomorphicEigenvalueQ_le hm hH₀ hr hKR hKR2 hT₀_KR hρ_nn hρ_lt hV hU_prod
    hR₀_bnd hR₀_sq_bnd hgap hs_T₀ hlam_bnd
  exact h1.trans (by gcongr)

/-- Real-axis identification of `holomorphicEigenvalueQ` with `eigenvalueQ` on
`Set.Icc (-T₀) T₀`. -/
public theorem holomorphicEigenvalueQ_ofReal {m : ℕ}
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {c : ℂ} {r T₀ : ℝ} (hr : 0 < r)
    (hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r, IsUnit (H₀ + p.1 • V - p.2 • 1))
    {t : ℝ} (ht : t ∈ Set.Icc (-T₀) T₀)
    (hlam_real : holomorphicEigenvalue H₀ V c r (t : ℂ) =
      ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ α : ℂ))
    (hα_in : ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ α : ℂ) ∈ ball c r)
    (hβ_out : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ β : ℂ) ∉ closedBall c r) :
    holomorphicEigenvalueQ H₀ V c r (t : ℂ) =
      (eigenvalueQ (H₀ + (t : ℂ) • V)
        (isHermitian_add_ofReal_smul hH₀ hV_herm t) α : ℂ) := by
  set hHt := isHermitian_add_ofReal_smul hH₀ hV_herm t
  have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) T₀ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
  have hz_ns (z : ℂ) (hz : z ∈ sphere c r) : z ∉ spectrum ℂ (H₀ + (t : ℂ) • V) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
    have hneg := (hU_prod ((t : ℂ), z) ⟨ht_cb, hz⟩).neg
    rw [neg_sub] at hneg
    exact hneg
  rw [holomorphicEigenvalueQ_def, hlam_real]
  have hcongr : Set.EqOn
      (fun z : ℂ ↦ (z - (hHt.eigenvalues₀ α : ℂ)) ^ (-2 : ℤ) *
        (H₀ + (t : ℂ) • V - z • 1)⁻¹.trace)
      (fun z : ℂ ↦ ∑ β : Fin (Fintype.card (Fin m)),
        (z - (hHt.eigenvalues₀ α : ℂ)) ^ (-2 : ℤ) * ((hHt.eigenvalues₀ β : ℂ) - z)⁻¹)
      (sphere c r) := fun z hz ↦ by
    dsimp only
    rw [trace_inv_sub_smul_one_eigenvalues₀ hHt (hz_ns z hz), Finset.mul_sum]
  have hci_β (β : Fin (Fintype.card (Fin m))) :
      CircleIntegrable
        (fun z : ℂ ↦ (z - (hHt.eigenvalues₀ α : ℂ)) ^ (-2 : ℤ) *
          ((hHt.eigenvalues₀ β : ℂ) - z)⁻¹) c r := by
    refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
    have hne1 : z - (hHt.eigenvalues₀ α : ℂ) ≠ 0 := by
      intro h0
      have hzeq : z = (hHt.eigenvalues₀ α : ℂ) := sub_eq_zero.mp h0
      have hlt : ‖(hHt.eigenvalues₀ α : ℂ) - c‖ < r := mem_ball_iff_norm.mp hα_in
      have heq : ‖z - c‖ = r := mem_sphere_iff_norm.mp hz
      rw [hzeq] at heq
      linarith
    have hne2 : (hHt.eigenvalues₀ β : ℂ) - z ≠ 0 := by
      intro h0
      have hzeq : z = (hHt.eigenvalues₀ β : ℂ) := (sub_eq_zero.mp h0).symm
      by_cases hβα : β = α
      · subst hβα
        exact hne1 (sub_eq_zero.mpr hzeq)
      · exact hβ_out β hβα (hzeq ▸ sphere_subset_closedBall hz)
    exact (((continuousAt_id.sub continuousAt_const).zpow₀ (-2) (Or.inl hne1)).mul
      ((continuousAt_const.sub continuousAt_id).inv₀ hne2)).continuousWithinAt
  rw [circleIntegral.integral_congr hr.le hcongr,
    circleIntegral.integral_fun_sum fun β _ ↦ hci_β β, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_mem_ball hr hα_in hα_in, zero_add]
  have hsum_eq : ∑ β ∈ Finset.univ.erase α,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
        (z - (hHt.eigenvalues₀ α : ℂ)) ^ (-2 : ℤ) * ((hHt.eigenvalues₀ β : ℂ) - z)⁻¹ =
      ∑ β ∈ Finset.univ.erase α,
        (((hHt.eigenvalues₀ β : ℂ) - (hHt.eigenvalues₀ α : ℂ)) ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun β hβ ↦
      two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_notMem_closedBall hr hα_in
        (hβ_out β (Finset.ne_of_mem_erase hβ))
  rw [hsum_eq, eigenvalueQ_eq]
  push_cast
  rfl

end ContourPerturbation

/-! ### Active-Branch Cauchy Estimates and Inactive-Branch Reversal -/

section BranchBounds

/-- Active-branch `C^n` regularity and Cauchy derivative bounds at `t` for the rescaled eigenvalue
`s ↦ κ * (λ_α(H₀ + s • V) - γ)` and the normalized level-repulsion functional
`s ↦ Q_α(H₀ + s • V) / B`. -/
public theorem active_branch_eigenvalue_and_Q_deriv_bounds {m : ℕ}
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {c : ℂ} {r R_lam R_Q r_c M_lam M_Q κ B : ℝ}
    (n : ℕ) (hrc : 0 < r_c) (hκ : 0 ≤ κ) (hB : 0 < B)
    (hlam_dc : DiffContOnCl ℂ (holomorphicEigenvalue H₀ V c r) (ball (0 : ℂ) R_lam))
    (hlam_bnd : ∀ z ∈ closedBall (0 : ℂ) R_lam,
      ‖holomorphicEigenvalue H₀ V c r z - c‖ ≤ M_lam)
    (hlam_real : ∀ s ∈ Set.Ioo (-R_lam) R_lam,
      holomorphicEigenvalue H₀ V c r (s : ℂ) =
        ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α : ℂ))
    (hQ_dc : DiffContOnCl ℂ (holomorphicEigenvalueQ H₀ V c r) (ball (0 : ℂ) R_Q))
    (hQ_bnd : ∀ z ∈ closedBall (0 : ℂ) R_Q,
      ‖holomorphicEigenvalueQ H₀ V c r z‖ ≤ M_Q)
    (hQ_real : ∀ s ∈ Set.Ioo (-R_Q) R_Q,
      holomorphicEigenvalueQ H₀ V c r (s : ℂ) =
        (eigenvalueQ (H₀ + (s : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm s) α : ℂ))
    (γ : ℝ) {t : ℝ} (ht_lam : |t| + r_c ≤ R_lam) (ht_Q : |t| + r_c ≤ R_Q) :
    ContDiffAt ℝ (n : WithTop ℕ∞)
        (fun s : ℝ ↦ κ * ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α - γ)) t ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ n →
        |iteratedDeriv d (fun s : ℝ ↦ κ *
          ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α - γ)) t| ≤
          (d.factorial : ℝ) * (κ * M_lam) * (r_c⁻¹) ^ d) ∧
      ContDiffAt ℝ (n : WithTop ℕ∞)
        (fun s : ℝ ↦ eigenvalueQ (H₀ + (s : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm s) α / B) t ∧
      (∀ d : ℕ, d ≤ n →
        |iteratedDeriv d (fun s : ℝ ↦ eigenvalueQ (H₀ + (s : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm s) α / B) t| ≤
          (d.factorial : ℝ) * (M_Q / B) * (r_c⁻¹) ^ d) := by
  have ht_lt_lam : |t| < R_lam := by linarith
  have ht_lt_Q : |t| < R_Q := by linarith
  have hIoo_lam : Set.Ioo (-R_lam) R_lam ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp ht_lt_lam).1], (abs_lt.mp ht_lt_lam).2⟩
  have hIoo_Q : Set.Ioo (-R_Q) R_Q ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp ht_lt_Q).1], (abs_lt.mp ht_lt_Q).2⟩
  let f_lam : ℂ → ℂ := fun z ↦ (κ : ℂ) * (holomorphicEigenvalue H₀ V c r z - c)
  have hf_lam_dc : DiffContOnCl ℂ f_lam (ball (0 : ℂ) R_lam) :=
    ⟨(differentiableOn_const _).mul (hlam_dc.sub diffContOnCl_const).differentiableOn,
      continuousOn_const.mul (hlam_dc.sub diffContOnCl_const).continuousOn⟩
  have hf_lam_bnd : ∀ z ∈ closedBall (0 : ℂ) R_lam, ‖f_lam z‖ ≤ κ * M_lam := fun z hz ↦ by
    dsimp only [f_lam]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hlam_bnd z hz) hκ
  have hev_lam : (fun s : ℝ ↦ κ *
      ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α - γ)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ κ * (c.re - γ) + (f_lam (s : ℂ)).re := by
    filter_upwards [hIoo_lam] with s hs
    dsimp only [f_lam]
    simp only [hlam_real s hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero]
    ring
  let f_Q : ℂ → ℂ := fun z ↦ (B : ℂ)⁻¹ * holomorphicEigenvalueQ H₀ V c r z
  have hf_Q_dc : DiffContOnCl ℂ f_Q (ball (0 : ℂ) R_Q) :=
    ⟨(differentiableOn_const _).mul hQ_dc.differentiableOn,
      continuousOn_const.mul hQ_dc.continuousOn⟩
  have hf_Q_bnd : ∀ z ∈ closedBall (0 : ℂ) R_Q, ‖f_Q z‖ ≤ M_Q / B := fun z hz ↦ by
    dsimp only [f_Q]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hQ_bnd z hz) (inv_nonneg.mpr hB.le)
  have hev_Q : (fun s : ℝ ↦ eigenvalueQ (H₀ + (s : ℂ) • V)
      (isHermitian_add_ofReal_smul hH₀ hV_herm s) α / B) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (f_Q (s : ℂ)).re := by
    filter_upwards [hIoo_Q] with s hs
    dsimp only [f_Q]
    rw [hQ_real s hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
      div_eq_inv_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcd := contDiffAt_re_of_differentiableOn hf_lam_dc.differentiableOn ht_lt_lam n
    exact (contDiffAt_const.add hcd).congr_of_eventuallyEq hev_lam
  · intro d hd1 _
    rw [hev_lam.iteratedDeriv_eq d, iteratedDeriv_const_add (by omega)]
    exact abs_iteratedDeriv_re_le_of_diffContOnCl d hrc ht_lam hf_lam_dc hf_lam_bnd
  · have hcd := contDiffAt_re_of_differentiableOn hf_Q_dc.differentiableOn ht_lt_Q n
    exact hcd.congr_of_eventuallyEq hev_Q
  · intro d _
    rw [hev_Q.iteratedDeriv_eq d]
    exact abs_iteratedDeriv_re_le_of_diffContOnCl d hrc ht_Q hf_Q_dc hf_Q_bnd

/-- General contour-perturbation reversal lemma: if `H₀` fails `(simple ∧ Q ≤ B_act)` at `α`,
the perturbation budget at scale `T ≤ T₀` satisfies
`4 * T * K_R2 / ((1 - ρ)^2 * r * m^2) + (1 - ρ / 2)⁻¹ ^ 2 * B_cut ≤ B_act`, and any simple
perturbed point `H_t = H₀ + t • V` with `Q_α(H_t) ≤ B_cut` admits the backward contour-resolvent
bounds and spectral isolation back to `H₀`, then at `t ∈ Ioo (-T) T` either `λ_α(H_t)` is not
simple or `B_cut < Q_α(H_t)`. -/
public theorem inactive_branch_not_simple_or_Q_gt_on_Ioo {m : ℕ} (hm : 1 ≤ m)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {r T T₀ K_R K_R2 ρ B_cut B_act : ℝ}
    (hr : 0 < r) (hT_le : T ≤ T₀) (hKR : 0 < K_R) (hKR2 : 0 ≤ K_R2)
    (hT₀_KR : T₀ ≤ (4 * K_R)⁻¹) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hB_budget : 4 * T * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
      (1 - ρ / 2)⁻¹ ^ 2 * B_cut ≤ B_act)
    (hinactive : ¬ ((∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
        hH₀.eigenvalues₀ β ≠ hH₀.eigenvalues₀ α) ∧
      eigenvalueQ H₀ hH₀ α ≤ B_act))
    {t : ℝ} (ht : t ∈ Set.Ioo (-T) T)
    (hpert :
      (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
          (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ β ≠
            (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ α) →
        eigenvalueQ (H₀ + (t : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm t) α ≤ B_cut →
        let Ht := H₀ + (t : ℂ) • V
        let hHt := isHermitian_add_ofReal_smul hH₀ hV_herm t
        let c_t : ℂ := (hHt.eigenvalues₀ α : ℂ)
        (∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c_t r, IsUnit (Ht + p.1 • V - p.2 • 1)) ∧
          (∀ z ∈ sphere c_t r, ∀ a b : Fin m, ‖(Ht - z • 1)⁻¹ a b‖ ≤ K_R) ∧
          (∀ z ∈ sphere c_t r, ∀ a b : Fin m, ‖((Ht - z • 1)⁻¹ * (Ht - z • 1)⁻¹) a b‖ ≤ K_R2) ∧
          (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            2 * r ≤ |hHt.eigenvalues₀ β - hHt.eigenvalues₀ α|) ∧
          ‖holomorphicEigenvalue Ht V c_t r ((-t : ℝ) : ℂ) - c_t‖ ≤ ρ * r ∧
          holomorphicEigenvalue Ht V c_t r ((-t : ℝ) : ℂ) = (hH₀.eigenvalues₀ α : ℂ) ∧
          (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            (hH₀.eigenvalues₀ β : ℂ) ∉ closedBall c_t r)) :
    let hHt : (H₀ + (t : ℂ) • V).IsHermitian :=
      isHermitian_add_ofReal_smul hH₀ hV_herm t
    ¬ (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
        hHt.eigenvalues₀ β ≠ hHt.eigenvalues₀ α) ∨
      B_cut < eigenvalueQ (H₀ + (t : ℂ) • V) hHt α := by
  intro hHt
  set Ht : Matrix (Fin m) (Fin m) ℂ := H₀ + (t : ℂ) • V
  set c_t : ℂ := (hHt.eigenvalues₀ α : ℂ)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hsimple_t, hQ_t⟩
  obtain ⟨hU_prod, hR_bnd, hR_sq_bnd, hgap, hlam_bnd, hlam_back, hβ_out⟩ :=
    hpert hsimple_t hQ_t
  have ht_abs : |t| ≤ T := (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩).le
  have hneg_t_Icc : -t ∈ Set.Icc (-T₀) T₀ := by
    rw [Set.mem_Icc]
    have h1 := abs_le.mp (ht_abs.trans hT_le)
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hneg_t_cb : ((-t : ℝ) : ℂ) ∈ closedBall (0 : ℂ) T₀ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact ht_abs.trans hT_le
  have hback : Ht + ((-t : ℝ) : ℂ) • V = H₀ := by
    dsimp only [Ht]; push_cast; simp [neg_smul]
  have hback_ev (γ : Fin (Fintype.card (Fin m))) :
      (isHermitian_add_ofReal_smul hHt hV_herm (-t)).eigenvalues₀ γ = hH₀.eigenvalues₀ γ := by
    congr 1
  have hα_in : (hH₀.eigenvalues₀ α : ℂ) ∈ ball c_t r := by
    rw [mem_ball_iff_norm, ← hlam_back]
    calc ‖holomorphicEigenvalue Ht V c_t r ((-t : ℝ) : ℂ) - c_t‖ ≤ ρ * r := hlam_bnd
      _ < 1 * r := mul_lt_mul_of_pos_right hρ_lt hr
      _ = r := one_mul r
  have hsimple_H₀ : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hH₀.eigenvalues₀ β ≠ hH₀.eigenvalues₀ α := fun β hβα heq ↦
    hβ_out β hβα (by rw [heq]; exact ball_subset_closedBall hα_in)
  have hQ_back_real := holomorphicEigenvalueQ_ofReal hHt hV_herm hr hU_prod hneg_t_Icc
    (by rw [hback_ev α]; exact hlam_back)
    (by rw [hback_ev α]; exact hα_in)
    (fun β hβα ↦ by rw [hback_ev β]; exact hβ_out β hβα)
  have hQ_eq : eigenvalueQ (Ht + ((-t : ℝ) : ℂ) • V)
      (isHermitian_add_ofReal_smul hHt hV_herm (-t)) α = eigenvalueQ H₀ hH₀ α := by
    simp only [eigenvalueQ_eq]
    congr 1
    exact Finset.sum_congr rfl fun β _ ↦ by rw [hback_ev β, hback_ev α]
  have hQ_norm := norm_holomorphicEigenvalueQ_le hm hHt hr hKR hKR2 hT₀_KR hρ_nn hρ_lt hV
    hU_prod hR_bnd hR_sq_bnd hgap hneg_t_cb hlam_bnd
  rw [hQ_back_real, hQ_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (eigenvalueQ_nonneg H₀ hH₀ α), Complex.norm_real, Real.norm_eq_abs,
    abs_neg] at hQ_norm
  have hQ_H₀ : eigenvalueQ H₀ hH₀ α ≤ B_act := by
    have hstep : 4 * |t| * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
        (1 - ρ / 2)⁻¹ ^ 2 * eigenvalueQ Ht hHt α ≤
        4 * T * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
        (1 - ρ / 2)⁻¹ ^ 2 * B_cut := by gcongr
    exact hQ_norm.trans (hstep.trans hB_budget)
  exact hinactive ⟨hsimple_H₀, hQ_H₀⟩

/-- Identical vanishing of `eigenvalueQCutoff (H₀ + t • V) hHt α B_off` on `Ioo (-T) T` in the
inactive branch whenever `0 < B_off` and `2 * B_off ≤ B_cut`. -/
public theorem eigenvalueQCutoff_eq_zero_on_Ioo_of_inactive {m : ℕ} (hm : 1 ≤ m)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian)
    {α : Fin (Fintype.card (Fin m))} {r T T₀ K_R K_R2 ρ B_off B_cut B_act : ℝ}
    (hr : 0 < r) (hT_le : T ≤ T₀) (hKR : 0 < K_R) (hKR2 : 0 ≤ K_R2)
    (hT₀_KR : T₀ ≤ (4 * K_R)⁻¹) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hB_off : 0 < B_off) (hB_off_le : 2 * B_off ≤ B_cut)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hB_budget : 4 * T * K_R2 / ((1 - ρ) ^ 2 * r * (m : ℝ) ^ 2) +
      (1 - ρ / 2)⁻¹ ^ 2 * B_cut ≤ B_act)
    (hinactive : ¬ ((∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
        hH₀.eigenvalues₀ β ≠ hH₀.eigenvalues₀ α) ∧
      eigenvalueQ H₀ hH₀ α ≤ B_act))
    {t : ℝ} (ht : t ∈ Set.Ioo (-T) T)
    (hpert :
      (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
          (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ β ≠
            (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ α) →
        eigenvalueQ (H₀ + (t : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm t) α ≤ B_cut →
        let Ht := H₀ + (t : ℂ) • V
        let hHt := isHermitian_add_ofReal_smul hH₀ hV_herm t
        let c_t : ℂ := (hHt.eigenvalues₀ α : ℂ)
        (∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c_t r, IsUnit (Ht + p.1 • V - p.2 • 1)) ∧
          (∀ z ∈ sphere c_t r, ∀ a b : Fin m, ‖(Ht - z • 1)⁻¹ a b‖ ≤ K_R) ∧
          (∀ z ∈ sphere c_t r, ∀ a b : Fin m, ‖((Ht - z • 1)⁻¹ * (Ht - z • 1)⁻¹) a b‖ ≤ K_R2) ∧
          (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            2 * r ≤ |hHt.eigenvalues₀ β - hHt.eigenvalues₀ α|) ∧
          ‖holomorphicEigenvalue Ht V c_t r ((-t : ℝ) : ℂ) - c_t‖ ≤ ρ * r ∧
          holomorphicEigenvalue Ht V c_t r ((-t : ℝ) : ℂ) = (hH₀.eigenvalues₀ α : ℂ) ∧
          (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            (hH₀.eigenvalues₀ β : ℂ) ∉ closedBall c_t r)) :
    eigenvalueQCutoff (H₀ + (t : ℂ) • V)
      (isHermitian_add_ofReal_smul hH₀ hV_herm t) α B_off = 0 := by
  rcases inactive_branch_not_simple_or_Q_gt_on_Ioo hm hH₀ hV_herm hr hT_le hKR hKR2 hT₀_KR
      hρ_nn hρ_lt hV hB_budget hinactive ht hpert with hnot_simple | hQgt
  · push Not at hnot_simple
    exact eigenvalueQCutoff_eq_zero_of_collision _ _ hnot_simple
  · exact eigenvalueQCutoff_eq_zero_of_ge _ hB_off (hB_off_le.trans hQgt.le)

end BranchBounds

/-! ### Unified Higher-Derivative Bounds for Cutoff-Localized and Coupled Observables -/

section MasterDerivativeBounds

private lemma contDiffAt_finset_prod {ι : Type*} {n : WithTop ℕ∞} {f : ι → ℝ → ℝ} {t : ℝ}
    (s : Finset ι) (hf : ∀ r ∈ s, ContDiffAt ℝ n (f r) t) :
    ContDiffAt ℝ n (fun u ↦ ∏ r ∈ s, f r u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s' ha ih =>
    have heq : (fun u ↦ ∏ r ∈ insert a s', f r u) = fun u ↦ f a u * ∏ r ∈ s', f r u := by
      ext u; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s')).mul
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma exists_smoothCutoff_deriv_bound_upto (n : ℕ) :
    ∃ C_cut : ℝ, 1 ≤ C_cut ∧ ∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j smoothCutoff x| ≤ C_cut := by
  induction n with
  | zero =>
    obtain ⟨c0, _, hc0⟩ := exists_norm_iteratedDeriv_smoothCutoff_le 0
    refine ⟨max 1 c0, le_max_left _ _, fun j hj x ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact (by simpa [Real.norm_eq_abs] using hc0 x : |iteratedDeriv 0 smoothCutoff x| ≤ c0).trans
      (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    obtain ⟨c, _, hc⟩ := exists_norm_iteratedDeriv_smoothCutoff_le (n + 1)
    refine ⟨max C c, hC1.trans (le_max_left _ _), fun j hj x ↦ ?_⟩
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (hC j hle x).trans (le_max_left _ _)
    · exact (by simpa [Real.norm_eq_abs] using hc x :
        |iteratedDeriv (n + 1) smoothCutoff x| ≤ c).trans (le_max_right _ _)

/-- Polynomial-in-`k` arbitrary-order deterministic `C^n` derivative bound for the cutoff-localized
eigenvalue observable
`t ↦ G(κ (λ_{idx r}(H₀ + t • V) - γ r)) * ∏ r, eigenvalueQCutoff (H₀ + t • V) (idx r) B_off`
on `Set.Icc (-T_eval) T_eval`, with a constant `C_abs > 0` depending only on `n`, `C_lam`, `C_Q`. -/
public theorem exists_deriv_bound_cutoff_observable_poly (n : ℕ) {C_lam C_Q : ℝ}
    (hClam : 1 ≤ C_lam) (hCQ : 1 ≤ C_Q) :
    ∃ C_abs > (0 : ℝ),
      ∀ {k m : ℕ}, 1 ≤ k →
        ∀ {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian),
        ∀ {T_dom T_eval κ B_off A B_G : ℝ},
          0 < T_dom → 0 ≤ T_eval → T_eval < T_dom → 0 < B_off → 0 ≤ A → 0 ≤ B_G →
          ∀ (Active : Fin (Fintype.card (Fin m)) → Prop),
            (∀ α : Fin (Fintype.card (Fin m)), Active α →
              ∀ s ∈ Set.Ioo (-T_dom) T_dom,
                (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                  (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∧
                ContDiffAt ℝ (n : WithTop ℕ∞)
                  (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α) s ∧
                (∀ d : ℕ, 1 ≤ d → d ≤ n →
                  |iteratedDeriv d
                    (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α)
                    s| ≤ C_lam * A ^ d) ∧
                ContDiffAt ℝ (n : WithTop ℕ∞)
                  (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_off) s ∧
                (∀ d : ℕ, d ≤ n →
                  |iteratedDeriv d
                    (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                      (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_off) s| ≤ C_Q * A ^ d)) →
            (∀ α : Fin (Fintype.card (Fin m)), ¬ Active α →
              ∀ s ∈ Set.Ioo (-T_dom) T_dom,
                (¬ ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                      (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∨
                  2 * B_off ≤ eigenvalueQ (H₀ + (s : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s) α) →
            ∀ (idx : Fin k → Fin (Fintype.card (Fin m))) (γ : Fin k → ℝ)
              (G : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ n G →
              (∀ α : MultiIndex k, α.degree ≤ n → ∀ x, |euclidPartialDeriv α G x| ≤ B_G) →
              let f : ℝ → ℝ := fun t ↦
                G (WithLp.toLp 2 fun r : Fin k ↦
                    κ * ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ (idx r) - γ r)) *
                  ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm t) (idx r) B_off
              ∀ t ∈ Set.Icc (-T_eval) T_eval,
                ContDiffAt ℝ (n : WithTop ℕ∞) f t ∧
                  ∀ d : ℕ, d ≤ n →
                    |iteratedDeriv d f t| ≤ C_abs * (k : ℝ) ^ (2 * n) * B_G * A ^ d := by
  obtain ⟨C_cut, hCcut_ge1, hCcut⟩ := exists_smoothCutoff_deriv_bound_upto n
  set C_χ : ℝ := (2 ^ n * C_Q) ^ n * C_cut
  set C_abs : ℝ := 2 ^ n * (2 ^ n * C_lam) ^ n * C_χ ^ n
  have h2CQ_ge1 : 1 ≤ (2 : ℝ) ^ n * C_Q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hCQ
  have hCχ_ge1 : 1 ≤ C_χ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2CQ_ge1) hCcut_ge1
  have hClam_pos : 0 < C_lam := lt_of_lt_of_le zero_lt_one hClam
  have hCχ_pos : 0 < C_χ := lt_of_lt_of_le zero_lt_one hCχ_ge1
  have hCabs_pos : 0 < C_abs := by positivity
  refine ⟨C_abs, hCabs_pos, ?_⟩
  intro k m hk H₀ V hH₀ hV_herm T_dom T_eval κ B_off A B_G
    _hT_dom _hT_eval hT_lt hB_off hA hBG Active hact_br hinact_br idx γ G hG hG_bnd f t ht
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hIoo_mem : Set.Ioo (-T_dom) T_dom ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hact : ∀ r : Fin k, Active (idx r)
  · -- Active branch: all tracked coordinates and cutoffs are `C^n` on `Ioo (-T_dom) T_dom`.
    let ψ_coord : Fin k → ℝ → ℝ := fun r s ↦
      κ * ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ (idx r) - γ r)
    let q_norm : Fin k → ℝ → ℝ := fun r s ↦
      eigenvalueQ (H₀ + (s : ℂ) • V)
        (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r) / B_off
    let χ : Fin k → ℝ → ℝ := fun r s ↦
      eigenvalueQCutoff (H₀ + (s : ℂ) • V)
        (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r) B_off
    have hψ_shift (r : Fin k) : ψ_coord r = fun u : ℝ ↦
        (-(κ * γ r)) + κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ (idx r) := by
      ext u; dsimp only [ψ_coord]; ring
    have hψ_cd (r : Fin k) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (ψ_coord r) s := by
      filter_upwards [hIoo_mem] with s hs
      rw [hψ_shift r]
      exact contDiffAt_const.add (hact_br (idx r) (hact r) s hs).2.1
    have hψ_bnd (r : Fin k) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
        ∀ᶠ s in 𝓝 t, |iteratedDeriv d (ψ_coord r) s| ≤ C_lam * A ^ d := by
      filter_upwards [hIoo_mem] with s hs
      rw [hψ_shift r, iteratedDeriv_const_add (by omega)]
      exact (hact_br (idx r) (hact r) s hs).2.2.1 d hd1 hdn
    have hG_comp_cd : ContDiffAt ℝ (n : WithTop ℕ∞)
        (fun x ↦ G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) t := by
      have hψ_pt (x : ℝ) : (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x) =
          ∑ r : Fin k, ψ_coord r x • EuclideanSpace.single r (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      simp_rw [hψ_pt]
      exact hG.contDiffAt.comp t
        (ContDiffAt.sum fun r _ ↦ (hψ_cd r).self_of_nhds.smul contDiffAt_const)
    have hG_comp_bnd (j : ℕ) (hj : j ≤ n) :
        |iteratedDeriv j (fun x ↦ G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) t| ≤
          (2 ^ n * C_lam) ^ n * (k : ℝ) ^ n * B_G * A ^ j := by
      have h1 := (abs_iteratedDeriv_euclidPartialDeriv_comp_le hk hG
        (C_φ := C_lam) (B_G := B_G) (A := A) hClam hBG hA hG_bnd hψ_cd hψ_bnd
        j (0 : MultiIndex k)
          (by simp only [MultiIndex.degree_zero, zero_add]; exact hj)).self_of_nhds
      simp only [euclidPartialDeriv_zero] at h1
      refine h1.trans ?_
      have hbase_ge1 : 1 ≤ (2 : ℝ) ^ n * (k : ℝ) * C_lam :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk_ge1) hClam
      have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hj
      have hpow_le : ((2 : ℝ) ^ j * (k : ℝ) * C_lam) ^ j ≤
          (2 ^ n * C_lam) ^ n * (k : ℝ) ^ n := by
        calc ((2 : ℝ) ^ j * (k : ℝ) * C_lam) ^ j
            ≤ ((2 : ℝ) ^ n * (k : ℝ) * C_lam) ^ j := by gcongr
          _ ≤ ((2 : ℝ) ^ n * (k : ℝ) * C_lam) ^ n := pow_le_pow_right₀ hbase_ge1 hj
          _ = (2 ^ n * C_lam) ^ n * (k : ℝ) ^ n := by ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hBG) (pow_nonneg hA j)
    have hχ_eq_smooth (r : Fin k) : χ r =ᶠ[𝓝 t] fun s ↦ smoothCutoff (q_norm r s) := by
      filter_upwards [hIoo_mem] with s hs
      exact eigenvalueQCutoff_eq_of_simple _ (hact_br (idx r) (hact r) s hs).1 _
    have hq_cd (r : Fin k) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (q_norm r) s := by
      filter_upwards [hIoo_mem] with s hs
      exact (hact_br (idx r) (hact r) s hs).2.2.2.1
    have hq_bnd (r : Fin k) (d : ℕ) (_hd1 : 1 ≤ d) (hdn : d ≤ n) :
        ∀ᶠ s in 𝓝 t, |iteratedDeriv d (q_norm r) s| ≤ C_Q * A ^ d := by
      filter_upwards [hIoo_mem] with s hs
      exact (hact_br (idx r) (hact r) s hs).2.2.2.2 d hdn
    have hχ_cd (r : Fin k) : ContDiffAt ℝ (n : WithTop ℕ∞) (χ r) t :=
      ((contDiff_smoothCutoff (n := (⊤ : ℕ∞))).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top) |>.comp t (hq_cd r).self_of_nhds
        |>.congr_of_eventuallyEq (hχ_eq_smooth r))
    have hχ_val (r : Fin k) : ‖χ r t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (eigenvalueQCutoff_nonneg _ _ _ _)]
      exact eigenvalueQCutoff_le_one _ _ _ _
    have hχ_bnd (r : Fin k) (j : ℕ) (hjn : j ≤ n) :
        ‖iteratedDeriv j (χ r) t‖ ≤ C_χ * A ^ j := by
      rw [Real.norm_eq_abs]
      have h1 := (abs_iteratedDeriv_comp_le (g := smoothCutoff) (φ := q_norm r)
        (C_φ := C_Q) (C_g := C_cut) (A := A) hCQ (by linarith) hA
        (contDiff_smoothCutoff (n := (⊤ : ℕ∞))) hCcut (hq_cd r) (hq_bnd r) hjn).self_of_nhds
      rw [(hχ_eq_smooth r).iteratedDeriv_eq j]
      refine h1.trans ?_
      have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hjn
      have hpow_le : ((2 : ℝ) ^ j * C_Q) ^ j ≤ ((2 : ℝ) ^ n * C_Q) ^ n := by
        calc ((2 : ℝ) ^ j * C_Q) ^ j
            ≤ ((2 : ℝ) ^ n * C_Q) ^ j := by gcongr
          _ ≤ ((2 : ℝ) ^ n * C_Q) ^ n := pow_le_pow_right₀ h2CQ_ge1 hjn
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (by linarith)) (pow_nonneg hA j)
    have hprod_cd : ContDiffAt ℝ (n : WithTop ℕ∞) (fun u ↦ ∏ r : Fin k, χ r u) t :=
      contDiffAt_finset_prod Finset.univ fun r _ ↦ hχ_cd r
    have hprod_bnd (j : ℕ) (hj : j ≤ n) :
        |iteratedDeriv j (fun u ↦ ∏ r : Fin k, χ r u) t| ≤ C_χ ^ n * (k : ℝ) ^ n * A ^ j := by
      have h1 := PaperLib.norm_iteratedDeriv_finset_prod_le_poly (Finset.univ : Finset (Fin k))
        hCχ_ge1 hA j
        (fun r _ ↦ ((hχ_cd r).of_le (by exact_mod_cast hj)).iteratedDifferentiableAt)
        (fun r _ ↦ hχ_val r)
        (fun r _ i hi _ ↦ hχ_bnd r i (hi.trans hj))
      simp only [Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h1
      refine h1.trans ?_
      have hkC_ge1 : 1 ≤ (k : ℝ) * C_χ := one_le_mul_of_one_le_of_one_le hk_ge1 hCχ_ge1
      have hpow : ((k : ℝ) * C_χ) ^ j ≤ C_χ ^ n * (k : ℝ) ^ n := by
        calc ((k : ℝ) * C_χ) ^ j ≤ ((k : ℝ) * C_χ) ^ n := pow_le_pow_right₀ hkC_ge1 hj
          _ = C_χ ^ n * (k : ℝ) ^ n := by ring
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hA j)
    refine ⟨hG_comp_cd.mul hprod_cd, fun d hd ↦ ?_⟩
    have hf_eq : f = (fun x ↦ G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) *
        (fun u ↦ ∏ r : Fin k, χ r u) := rfl
    rw [hf_eq, iteratedDeriv_mul (hG_comp_cd.of_le (by exact_mod_cast hd))
      (hprod_cd.of_le (by exact_mod_cast hd))]
    have hsum_le :
        |∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) *
            iteratedDeriv j (fun x ↦ G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) t *
            iteratedDeriv (d - j) (fun u ↦ ∏ r : Fin k, χ r u) t| ≤
          (∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ)) *
            ((2 ^ n * C_lam) ^ n * C_χ ^ n * (k : ℝ) ^ (2 * n) * B_G * A ^ d) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hL := hG_comp_bnd j (hj_le.trans hd)
      have hR := hprod_bnd (d - j) ((Nat.sub_le d j).trans hd)
      have h1 : (d.choose j : ℝ) *
            |iteratedDeriv j (fun x ↦ G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) t| *
            |iteratedDeriv (d - j) (fun u ↦ ∏ r : Fin k, χ r u) t| ≤
          (d.choose j : ℝ) * ((2 ^ n * C_lam) ^ n * (k : ℝ) ^ n * B_G * A ^ j) *
            (C_χ ^ n * (k : ℝ) ^ n * A ^ (d - j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) hR (abs_nonneg _)
          (by positivity)
      refine h1.trans_eq ?_
      have hApow : A ^ j * A ^ (d - j) = A ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      have hkpow : (k : ℝ) ^ n * (k : ℝ) ^ n = (k : ℝ) ^ (2 * n) := by
        rw [← pow_add, two_mul]
      calc (d.choose j : ℝ) * ((2 ^ n * C_lam) ^ n * (k : ℝ) ^ n * B_G * A ^ j) *
              (C_χ ^ n * (k : ℝ) ^ n * A ^ (d - j))
          = (d.choose j : ℝ) * ((2 ^ n * C_lam) ^ n * C_χ ^ n *
              ((k : ℝ) ^ n * (k : ℝ) ^ n) * B_G * (A ^ j * A ^ (d - j))) := by ring
        _ = (d.choose j : ℝ) * ((2 ^ n * C_lam) ^ n * C_χ ^ n *
              (k : ℝ) ^ (2 * n) * B_G * A ^ d) := by rw [hApow, hkpow]
    refine hsum_le.trans ?_
    have hbinom_two : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) = (2 : ℝ) ^ d := by
      have h := add_pow (1 : ℝ) (1 : ℝ) d
      simpa [one_add_one_eq_two] using h.symm
    rw [hbinom_two]
    have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hd
    calc (2 : ℝ) ^ d * ((2 ^ n * C_lam) ^ n * C_χ ^ n * (k : ℝ) ^ (2 * n) * B_G * A ^ d)
        ≤ (2 : ℝ) ^ n * ((2 ^ n * C_lam) ^ n * C_χ ^ n * (k : ℝ) ^ (2 * n) * B_G * A ^ d) := by
          gcongr
      _ = C_abs * (k : ℝ) ^ (2 * n) * B_G * A ^ d := by dsimp only [C_abs]; ring
  · -- Inactive branch: some `r₀` is inactive, so `f = 0` on `Ioo (-T_dom) T_dom`.
    push Not at hact
    obtain ⟨r₀, hr₀⟩ := hact
    have hf_zero : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hIoo_mem] with s hs
      dsimp only [f]
      have hzero : eigenvalueQCutoff (H₀ + (s : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r₀) B_off = 0 := by
        rcases hinact_br (idx r₀) hr₀ s hs with hnot_simple | hQge
        · push Not at hnot_simple
          exact eigenvalueQCutoff_eq_zero_of_collision _ _ hnot_simple
        · exact eigenvalueQCutoff_eq_zero_of_ge _ hB_off hQge
      have hprod_zero : ∏ r : Fin k, eigenvalueQCutoff (H₀ + (s : ℂ) • V)
          (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r) B_off = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) hzero
      rw [hprod_zero, mul_zero]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hf_zero, fun d _ ↦ ?_⟩
    rw [hf_zero.iteratedDeriv_eq d, iteratedDeriv_const]
    simp only [ite_self, abs_zero]
    positivity

/-- Fixed-`k` arbitrary-order deterministic `C^n` derivative bound for the cutoff-localized
eigenvalue observable, with a constant `C_der > 0` depending only on `n`, `k`, `C_lam`, `C_Q`. -/
public theorem exists_deriv_bound_cutoff_observable (n k : ℕ) (hk : 1 ≤ k) {C_lam C_Q : ℝ}
    (hClam : 1 ≤ C_lam) (hCQ : 1 ≤ C_Q) :
    ∃ C_der > (0 : ℝ),
      ∀ {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian)
        {T_dom T_eval κ B_off A B_G : ℝ},
        0 < T_dom → 0 ≤ T_eval → T_eval < T_dom → 0 < B_off → 0 ≤ A → 0 ≤ B_G →
        ∀ (Active : Fin (Fintype.card (Fin m)) → Prop),
          (∀ α : Fin (Fintype.card (Fin m)), Active α →
            ∀ s ∈ Set.Ioo (-T_dom) T_dom,
              (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                  (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∧
              ContDiffAt ℝ (n : WithTop ℕ∞)
                (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α) s ∧
              (∀ d : ℕ, 1 ≤ d → d ≤ n →
                |iteratedDeriv d
                  (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α)
                  s| ≤ C_lam * A ^ d) ∧
              ContDiffAt ℝ (n : WithTop ℕ∞)
                (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                  (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_off) s ∧
              (∀ d : ℕ, d ≤ n →
                |iteratedDeriv d
                  (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_off) s| ≤ C_Q * A ^ d)) →
          (∀ α : Fin (Fintype.card (Fin m)), ¬ Active α →
            ∀ s ∈ Set.Ioo (-T_dom) T_dom,
              (¬ ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                  (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∨
                2 * B_off ≤ eigenvalueQ (H₀ + (s : ℂ) • V)
                  (isHermitian_add_ofReal_smul hH₀ hV_herm s) α) →
          ∀ (idx : Fin k → Fin (Fintype.card (Fin m))) (γ : Fin k → ℝ)
            (G : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ n G →
            (∀ α : MultiIndex k, α.degree ≤ n → ∀ x, |euclidPartialDeriv α G x| ≤ B_G) →
            let f : ℝ → ℝ := fun t ↦
              G (WithLp.toLp 2 fun r : Fin k ↦
                  κ * ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ (idx r) - γ r)) *
                ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • V)
                  (isHermitian_add_ofReal_smul hH₀ hV_herm t) (idx r) B_off
            ∀ t ∈ Set.Icc (-T_eval) T_eval,
              ContDiffAt ℝ (n : WithTop ℕ∞) f t ∧
                ∀ d : ℕ, d ≤ n → |iteratedDeriv d f t| ≤ C_der * B_G * A ^ d := by
  obtain ⟨C_abs, hCabs_pos, hpoly⟩ := exists_deriv_bound_cutoff_observable_poly n hClam hCQ
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨C_abs * (k : ℝ) ^ (2 * n), by positivity, ?_⟩
  intro m H₀ V hH₀ hV_herm T_dom T_eval κ B_off A B_G
    hT_dom hT_eval hT_lt hB_off hA hBG Active hact_br hinact_br idx γ G hG hG_bnd
  exact hpoly hk hH₀ hV_herm hT_dom hT_eval hT_lt hB_off hA hBG Active hact_br hinact_br
    idx γ G hG hG_bnd

/-- Polynomial-in-`k` arbitrary-order deterministic `C^n` derivative bound for a general smooth
coupled observable `G(λ, Q)` on `EuclideanSpace ℝ (Fin (k + k))` vanishing whenever
`∃ r : Fin k, B_cut < x (Fin.natAdd k r)`, guarded against eigenvalue collisions, with a constant
`C_abs > 0` depending only on `n`, `C_lam`, `C_Q`. -/
public theorem exists_deriv_bound_coupled_observable_poly (n : ℕ) {C_lam C_Q : ℝ}
    (hClam : 1 ≤ C_lam) (hCQ : 1 ≤ C_Q) :
    ∃ C_abs > (0 : ℝ),
      ∀ {k m : ℕ}, 1 ≤ k →
        ∀ {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hH₀ : H₀.IsHermitian) (hV_herm : V.IsHermitian),
        ∀ {T_dom T_eval κ B_cut A B_G : ℝ},
          0 < T_dom → 0 ≤ T_eval → T_eval < T_dom → 0 < B_cut → 0 ≤ A → 0 ≤ B_G →
          ∀ (Active : Fin (Fintype.card (Fin m)) → Prop),
            (∀ α : Fin (Fintype.card (Fin m)), Active α →
              ∀ s ∈ Set.Ioo (-T_dom) T_dom,
                (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                  (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∧
                ContDiffAt ℝ (n : WithTop ℕ∞)
                  (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α) s ∧
                (∀ d : ℕ, 1 ≤ d → d ≤ n →
                  |iteratedDeriv d
                    (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ α)
                    s| ≤ C_lam * A ^ d) ∧
                ContDiffAt ℝ (n : WithTop ℕ∞)
                  (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_cut) s ∧
                (∀ d : ℕ, d ≤ n →
                  |iteratedDeriv d
                    (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
                      (isHermitian_add_ofReal_smul hH₀ hV_herm u) α / B_cut) s| ≤ C_Q * A ^ d)) →
            (∀ α : Fin (Fintype.card (Fin m)), ¬ Active α →
              ∀ s ∈ Set.Ioo (-T_dom) T_dom,
                (¬ ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
                      (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ α) ∨
                  B_cut < eigenvalueQ (H₀ + (s : ℂ) • V)
                    (isHermitian_add_ofReal_smul hH₀ hV_herm s) α) →
            ∀ (idx : Fin k → Fin (Fintype.card (Fin m))) (γ : Fin k → ℝ)
              (G : EuclideanSpace ℝ (Fin (k + k)) → ℝ), ContDiff ℝ n G →
              (∀ x : EuclideanSpace ℝ (Fin (k + k)),
                (∃ r : Fin k, B_cut < x (Fin.natAdd k r)) → G x = 0) →
              (∀ α : MultiIndex (k + k), α.degree ≤ n → ∀ x, |euclidPartialDeriv α G x| ≤ B_G) →
              let f : ℝ → ℝ := fun t ↦
                if ∀ r : Fin k, ∀ β : Fin (Fintype.card (Fin m)), β ≠ idx r →
                    (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ β ≠
                      (isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ (idx r)
                then
                  G (WithLp.toLp 2 (Fin.addCases
                    (fun r : Fin k ↦ κ *
                      ((isHermitian_add_ofReal_smul hH₀ hV_herm t).eigenvalues₀ (idx r) - γ r))
                    (fun r : Fin k ↦ eigenvalueQ (H₀ + (t : ℂ) • V)
                      (isHermitian_add_ofReal_smul hH₀ hV_herm t) (idx r))))
                else 0
              ∀ t ∈ Set.Icc (-T_eval) T_eval,
                ContDiffAt ℝ (n : WithTop ℕ∞) f t ∧
                  ∀ d : ℕ, d ≤ n →
                    |iteratedDeriv d f t| ≤
                      C_abs * (k : ℝ) ^ n * B_G * (max 1 B_cut * A) ^ d := by
  set C_max : ℝ := max C_lam C_Q
  set C_abs : ℝ := (2 ^ (n + 1) * C_max) ^ n
  have hCmax_ge1 : 1 ≤ C_max := hClam.trans (le_max_left _ _)
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le zero_lt_one hCmax_ge1
  refine ⟨C_abs, by positivity, ?_⟩
  intro k m hk H₀ V hH₀ hV_herm T_dom T_eval κ B_cut A B_G
    _hT_dom _hT_eval hT_lt hB_cut hA hBG Active hact_br hinact_br idx γ G hG hG_supp hG_bnd f t ht
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set M : ℝ := max 1 B_cut
  set A' : ℝ := M * A
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hB_le_M : B_cut ≤ M := le_max_right _ _
  have hA'_nn : 0 ≤ A' := mul_nonneg (by linarith) hA
  have hA_le_A' : A ≤ A' := le_mul_of_one_le_left hA hM_ge1
  have hIoo_mem : Set.Ioo (-T_dom) T_dom ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hact : ∀ r : Fin k, Active (idx r)
  · -- Active branch: all eigenvalues are simple and `λ`, `Q` are `C^n` on `Ioo (-T_dom) T_dom`.
    let lam_coord : Fin k → ℝ → ℝ := fun r s ↦
      κ * ((isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ (idx r) - γ r)
    let q_norm : Fin k → ℝ → ℝ := fun r s ↦
      eigenvalueQ (H₀ + (s : ℂ) • V)
        (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r) / B_cut
    let Q_coord : Fin k → ℝ → ℝ := fun r s ↦
      eigenvalueQ (H₀ + (s : ℂ) • V)
        (isHermitian_add_ofReal_smul hH₀ hV_herm s) (idx r)
    let ψ_coord : Fin (k + k) → ℝ → ℝ := Fin.addCases lam_coord Q_coord
    have hlam_shift (r : Fin k) : lam_coord r = fun u : ℝ ↦
        (-(κ * γ r)) + κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ (idx r) := by
      ext u; dsimp only [lam_coord]; ring
    have hQ_eq (r : Fin k) : Q_coord r = fun s ↦ B_cut * q_norm r s := by
      ext s
      dsimp only [Q_coord, q_norm]
      field_simp [hB_cut.ne']
    have hf_ev : f =ᶠ[𝓝 t] fun s ↦ G (WithLp.toLp 2 fun j : Fin (k + k) ↦ ψ_coord j s) := by
      filter_upwards [hIoo_mem] with s hs
      have hsimple_s : ∀ r : Fin k, ∀ β : Fin (Fintype.card (Fin m)), β ≠ idx r →
          (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ β ≠
            (isHermitian_add_ofReal_smul hH₀ hV_herm s).eigenvalues₀ (idx r) :=
        fun r ↦ (hact_br (idx r) (hact r) s hs).1
      dsimp only [f]
      rw [ite_eq_left hsimple_s]
      congr 1
      ext j
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) j
      · simp [ψ_coord, lam_coord]
      · simp only [ψ_coord, Q_coord]
        rw [Fin.addCases_right (motive := fun _ ↦ ℝ),
          Fin.addCases_right (motive := fun _ ↦ ℝ → ℝ)]
    have hψ_cd (j : Fin (k + k)) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (ψ_coord j) s := by
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) j
      · simp only [ψ_coord, Fin.addCases_left, hlam_shift r]
        filter_upwards [hIoo_mem] with s hs
        exact contDiffAt_const.add (hact_br (idx r) (hact r) s hs).2.1
      · simp only [ψ_coord, Fin.addCases_right, hQ_eq r]
        filter_upwards [hIoo_mem] with s hs
        exact contDiffAt_const.mul (hact_br (idx r) (hact r) s hs).2.2.2.1
    have hψ_bnd (j : Fin (k + k)) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
        ∀ᶠ s in 𝓝 t, |iteratedDeriv d (ψ_coord j) s| ≤ C_max * A' ^ d := by
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) j
      · simp only [ψ_coord, Fin.addCases_left, hlam_shift r]
        filter_upwards [hIoo_mem] with s hs
        rw [iteratedDeriv_const_add (by omega)]
        have h1 := (hact_br (idx r) (hact r) s hs).2.2.1 d hd1 hdn
        calc |iteratedDeriv d
                (fun u : ℝ ↦ κ * (isHermitian_add_ofReal_smul hH₀ hV_herm u).eigenvalues₀ (idx r))
                s|
            ≤ C_lam * A ^ d := h1
          _ ≤ C_max * A' ^ d :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hA hA_le_A' d)
                (pow_nonneg hA d) hCmax_pos.le
      · simp only [ψ_coord, Fin.addCases_right, hQ_eq r]
        filter_upwards [hIoo_mem] with s hs
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hB_cut]
        have h1 := (hact_br (idx r) (hact r) s hs).2.2.2.2 d hdn
        have hB_pow : B_cut ≤ M ^ d :=
          hB_le_M.trans (by simpa [pow_one] using pow_le_pow_right₀ hM_ge1 hd1)
        calc B_cut * |iteratedDeriv d (q_norm r) s|
            ≤ B_cut * (C_Q * A ^ d) := mul_le_mul_of_nonneg_left h1 hB_cut.le
          _ ≤ M ^ d * (C_max * A ^ d) :=
              mul_le_mul hB_pow (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hA d))
                (by positivity) (by positivity)
          _ = C_max * A' ^ d := by dsimp only [A']; rw [mul_pow]; ring
    have hG_comp_cd : ContDiffAt ℝ (n : WithTop ℕ∞)
        (fun s ↦ G (WithLp.toLp 2 fun j : Fin (k + k) ↦ ψ_coord j s)) t := by
      have hψ_pt (x : ℝ) : (WithLp.toLp 2 fun j : Fin (k + k) ↦ ψ_coord j x) =
          ∑ j : Fin (k + k), ψ_coord j x • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      simp_rw [hψ_pt]
      exact hG.contDiffAt.comp t
        (ContDiffAt.sum fun j _ ↦ (hψ_cd j).self_of_nhds.smul contDiffAt_const)
    refine ⟨hG_comp_cd.congr_of_eventuallyEq hf_ev, fun d hd ↦ ?_⟩
    rw [hf_ev.iteratedDeriv_eq d]
    have hkk : 1 ≤ k + k := by omega
    have h1 := (abs_iteratedDeriv_euclidPartialDeriv_comp_le hkk hG
      (C_φ := C_max) (B_G := B_G) (A := A') hCmax_ge1 hBG hA'_nn hG_bnd hψ_cd hψ_bnd
      d (0 : MultiIndex (k + k))
        (by simp only [MultiIndex.degree_zero, zero_add]; exact hd)).self_of_nhds
    simp only [euclidPartialDeriv_zero] at h1
    refine h1.trans ?_
    have hkk_cast : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hkk_cast]
    have hbase_ge1 : 1 ≤ (2 : ℝ) ^ n * (2 * (k : ℝ)) * C_max :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)) hCmax_ge1
    have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hd
    have hpow_le : ((2 : ℝ) ^ d * (2 * (k : ℝ)) * C_max) ^ d ≤ C_abs * (k : ℝ) ^ n := by
      dsimp only [C_abs]
      calc ((2 : ℝ) ^ d * (2 * (k : ℝ)) * C_max) ^ d
          ≤ ((2 : ℝ) ^ n * (2 * (k : ℝ)) * C_max) ^ d := by gcongr
        _ ≤ ((2 : ℝ) ^ n * (2 * (k : ℝ)) * C_max) ^ n := pow_le_pow_right₀ hbase_ge1 hd
        _ = (2 ^ (n + 1) * C_max) ^ n * (k : ℝ) ^ n := by rw [pow_succ]; ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hBG) (pow_nonneg hA'_nn d)
  · -- Inactive branch: some `r₀` is inactive, so `f = 0` on `Ioo (-T_dom) T_dom`.
    push Not at hact
    obtain ⟨r₀, hr₀⟩ := hact
    have hf_zero : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hIoo_mem] with s hs
      dsimp only [f]
      rcases hinact_br (idx r₀) hr₀ s hs with hnot_simple | hQgt
      · exact ite_eq_right fun hall ↦ hnot_simple (hall r₀)
      · split_ifs
        · refine hG_supp _ ⟨r₀, ?_⟩
          simp only [Fin.addCases_right]
          exact hQgt
        · rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hf_zero, fun d _ ↦ ?_⟩
    rw [hf_zero.iteratedDeriv_eq d, iteratedDeriv_const]
    simp only [ite_self, abs_zero]
    positivity

end MasterDerivativeBounds

end PaperLib.Probability.RandomMatrix
