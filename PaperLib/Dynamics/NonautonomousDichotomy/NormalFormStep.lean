module

public import PaperLib.Dynamics.NonautonomousDichotomy.NormalFormHelpers

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Single-Step Nonautonomous Polynomial Normal-Form Elimination

This module establishes the single-step homological normal-form reduction
`Dynamics.exists_normalForm_step` for Step 2 of the nonautonomous Sternberg smooth linearization
theorem (`\label{thm:nonaut-sternberg}`), eliminating the homogeneous Taylor jet of degree `m`
(`2 ≤ m`, `m + 1 ≤ r`) at the origin without loss of spatial derivatives.

## Main declarations

- `Dynamics.exists_normalForm_step`: single-step smooth homological conjugation eliminating the
  homogeneous Taylor jet of degree `m` (`2 ≤ m`, `m + 1 ≤ r`) at the origin while preserving
  `MemExpCaratheodoryClass r`, global Lipschitz regularity, and
  `AreLocallyContDiffEquivFlows ℓ` for all `ℓ : ℕ`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

/-! ### Single-step homological normal-form elimination -/

section NormalFormStepSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma normalForm_step_deriv_rhs {m : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {R_m K_tot W_ref H_tot : ℝ → E [×m]→L[ℝ] E} {h_m : ℝ → E → E}
    (hK_eq_R : ∀ τ w, K_tot τ w = T 0 τ (R_m τ fun p ↦ T τ 0 (w p)))
    (hH_eq_W : ∀ t v, H_tot t v = T t 0 (W_ref t fun p ↦ T 0 t (v p)))
    (hh_eq : ∀ t y, h_m t y = H_tot t (fun _ ↦ y))
    {g : ℝ → E → E} (τ : ℝ) (u : E) :
    T 0 τ (g τ u - R_m τ (fun _ ↦ u) + fderiv ℝ (h_m τ) u (g τ u)) =
      T 0 τ (g τ u) - K_tot τ (fun _ ↦ T 0 τ u) +
        ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ ↦ T 0 τ u) p (T 0 τ (g τ u)) := by
  rw [map_add, map_sub]
  have hK_term : K_tot τ (fun _ : Fin m ↦ T 0 τ u) = T 0 τ (R_m τ (fun _ : Fin m ↦ u)) := by
    rw [hK_eq_R]
    congr 2; ext p; rw [hT.comp_symm_apply τ 0 u]
  have hH_term :
      ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ T 0 τ u) p (T 0 τ (g τ u)) =
        T 0 τ (fderiv ℝ (h_m τ) u (g τ u)) := by
    have hfm : h_m τ = fun y ↦ H_tot τ (fun _ : Fin m ↦ y) := funext (hh_eq τ)
    rw [hfm, fderiv_multilinear_diag, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hh_eval : H_tot τ (Function.update (fun _ : Fin m ↦ u) p (g τ u)) =
        T τ 0 (W_ref τ (Function.update (fun _ : Fin m ↦ T 0 τ u) p (T 0 τ (g τ u)))) := by
      rw [hH_eq_W]
      congr 2; ext q
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [Function.update_of_ne hqp]
    have h1 :
        (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ T 0 τ u) p (T 0 τ (g τ u)) =
          W_ref τ (Function.update (fun _ : Fin m ↦ T 0 τ u) p (T 0 τ (g τ u))) := rfl
    have h2 :
        (H_tot τ).toContinuousLinearMap (fun _ : Fin m ↦ u) p (g τ u) =
          H_tot τ (Function.update (fun _ : Fin m ↦ u) p (g τ u)) := rfl
    rw [h1, h2, hh_eval, hT.comp_symm_apply 0 τ]
  rw [hK_term, hH_term]

private lemma normalForm_step_fwd_conj {m : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {R_m K_tot W_ref H_tot : ℝ → E [×m]→L[ℝ] E} {h_m Φ_m g g_new : ℝ → E → E}
    {U_g U_new : ℝ → ℝ → E → E}
    (hW_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval W_ref a b)
    (hW_deriv : ∀ᵐ t ∂volume, HasDerivAt W_ref (-K_tot t) t)
    (hK_eq_R : ∀ τ w, K_tot τ w = T 0 τ (R_m τ fun p ↦ T τ 0 (w p)))
    (hH_eq_W : ∀ t v, H_tot t v = T t 0 (W_ref t fun p ↦ T 0 t (v p)))
    (hh_eq : ∀ t y, h_m t y = H_tot t (fun _ : Fin m ↦ y))
    (hΦ_cont : Continuous (Function.uncurry Φ_m))
    {ρ_m : ℝ} (hΦ_norm : ∀ t y, ‖Φ_m t y‖ ≤ (4 / 3 : ℝ) * ‖y‖)
    (hΦ_eq_hm : ∀ t y, ‖y‖ ≤ ρ_m / 2 → Φ_m t y = y + h_m t y)
    (hgnew_eq_on : ∀ t u, ‖u‖ ≤ ρ_m / 2 → ‖Φ_m t u‖ ≤ ρ_m / 4 →
      g_new t (Φ_m t u) = g t u - R_m t (fun _ : Fin m ↦ u) + fderiv ℝ (h_m t) u (g t u))
    (hgnew_meas : ∀ z, AEStronglyMeasurable (fun t ↦ g_new t z) volume)
    {L_new : ℝ≥0} (hgnew_lip : ∀ᵐ t ∂volume, LipschitzWith L_new (g_new t))
    (hgnew_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ g_new t 0) volume a b)
    (hUg : IsMildCaratheodoryFlow T g U_g) (hUnew : IsMildCaratheodoryFlow T g_new U_new)
    (t s : ℝ) (x : E) (htube : ∀ τ ∈ uIcc s t, U_g τ s x ∈ Metric.ball (0 : E) (ρ_m / 6)) :
    Φ_m t (U_g t s x) = U_new t s (Φ_m s x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set u : ℝ → E := fun τ ↦ U_g τ s x
  set w : ℝ → E := fun τ ↦ T 0 τ (u τ)
  set z : ℝ → E := fun τ ↦ Φ_m τ (u τ)
  set w_tilde : ℝ → E := fun τ ↦ T 0 τ (z τ)
  have hu_cont : Continuous u := hUg.isNonlinearWholeLineEvol.continuous s x
  have hw_cont : Continuous w := (flatConj_continuous_evol_snd hT 0).clm_apply hu_cont
  have hu_ball : ∀ τ ∈ uIcc s t, ‖u τ‖ ≤ ρ_m / 2 := fun τ hτ ↦ by
    have h1 : ‖u τ‖ < ρ_m / 6 := by simpa [mem_ball_zero_iff] using htube τ hτ
    have hρ_nn : 0 ≤ ρ_m := by linarith [norm_nonneg (u τ), h1]
    linarith
  have hz_ball : ∀ τ ∈ uIcc s t, ‖z τ‖ ≤ ρ_m / 4 := fun τ hτ ↦ by
    have h1 : ‖u τ‖ < ρ_m / 6 := by simpa [mem_ball_zero_iff] using htube τ hτ
    have hρ_nn : 0 ≤ ρ_m := by linarith [norm_nonneg (u τ), h1]
    calc ‖z τ‖ = ‖Φ_m τ (u τ)‖ := rfl
      _ ≤ (4 / 3 : ℝ) * ‖u τ‖ := hΦ_norm τ (u τ)
      _ ≤ (4 / 3 : ℝ) * (ρ_m / 6) := by gcongr
      _ ≤ ρ_m / 4 := by linarith
  have hT0r_g_int : ∀ τ₁ τ₂ : ℝ,
      IntervalIntegrable (fun σ ↦ T 0 σ (g σ (u σ))) volume τ₁ τ₂ := fun τ₁ τ₂ ↦ by
    have hint0 := hUg.intervalIntegrable τ₂ s x
    have heq_sub : IntervalIntegrable (fun σ ↦ T 0 τ₂ (T τ₂ σ (g σ (u σ)))) volume s τ₂ :=
      ⟨(T 0 τ₂).integrable_comp hint0.1, (T 0 τ₂).integrable_comp hint0.2⟩
    have hsτ₂ : IntervalIntegrable (fun σ ↦ T 0 σ (g σ (u σ))) volume s τ₂ :=
      heq_sub.congr (fun σ _ ↦ hT.comp_apply 0 τ₂ σ _)
    have hint1 := hUg.intervalIntegrable τ₁ s x
    have heq_sub1 : IntervalIntegrable (fun σ ↦ T 0 τ₁ (T τ₁ σ (g σ (u σ)))) volume s τ₁ :=
      ⟨(T 0 τ₁).integrable_comp hint1.1, (T 0 τ₁).integrable_comp hint1.2⟩
    have hsτ₁ : IntervalIntegrable (fun σ ↦ T 0 σ (g σ (u σ))) volume s τ₁ :=
      heq_sub1.congr (fun σ _ ↦ hT.comp_apply 0 τ₁ σ _)
    exact hsτ₁.symm.trans hsτ₂
  have hw_eq : ∀ τ : ℝ, w τ = T 0 s x + ∫ σ in s..τ, T 0 σ (g σ (u σ)) := fun τ ↦ by
    have h_u := hUg.eq_add_intervalIntegral τ s x
    change T 0 τ (U_g τ s x) = _
    rw [h_u, map_add, hT.comp_apply 0 τ s x,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (T 0 τ) (hUg.intervalIntegrable τ s x)]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply 0 τ σ _
  have hw_ac : AbsolutelyContinuousOnInterval w s t := by
    have h1 := (hT0r_g_int s t).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ T 0 s x) s t :=
      (LipschitzWith.const (T 0 s x)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (h2.add h1).congr fun τ _ ↦ (hw_eq τ).symm
  have hw_deriv : ∀ᵐ τ ∂volume, HasDerivAt w (T 0 τ (g τ (u τ))) τ := by
    have hloc : LocallyIntegrable (fun σ ↦ T 0 σ (g σ (u σ))) volume := by
      rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
      intro K _ hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      obtain ⟨a, b, hab, hKab⟩ : ∃ a b : ℝ, a ≤ b ∧ K ⊆ Icc a b :=
        ⟨sInf K, sSup K, Real.sInf_le_sSup K hK.bddBelow hK.bddAbove,
          fun y hy ↦ ⟨csInf_le hK.bddBelow hy, le_csSup hK.bddAbove hy⟩⟩
      refine IntegrableOn.mono_set ?_ hKab
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hT0r_g_int a b)
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with τ hτ
    have h1 := (hasDerivAt_const τ (T 0 s x)).add (hτ s)
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hw_eq)
  have hwtilde_eq : ∀ τ ∈ uIcc s t,
      w_tilde τ = w τ + W_ref τ (fun _ : Fin m ↦ w τ) := fun τ hτ ↦ by
    change T 0 τ (Φ_m τ (u τ)) = _
    rw [hΦ_eq_hm τ (u τ) (hu_ball τ hτ), map_add]
    congr 1
    rw [hh_eq τ (u τ), hH_eq_W, hT.comp_symm_apply 0 τ]
  have hwtilde_ac : AbsolutelyContinuousOnInterval w_tilde s t := by
    obtain ⟨B_w₀, hBw₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hw_cont.continuousOn (s := uIcc s t))
    set R_w := max B_w₀ 1
    have hRw_pos : 0 < R_w := by positivity
    have hw_le_Rw : ∀ τ ∈ uIcc s t, ‖w τ‖ ≤ R_w := fun τ hτ ↦ (hBw₀ τ hτ).trans (le_max_left _ _)
    have hW_cont : Continuous W_ref := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      exact (hW_ac (τ₀ - 1) (τ₀ + 1)).continuousOn'.continuousAt
        (uIcc_of_le (by linarith : τ₀ - 1 ≤ τ₀ + 1) ▸ Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨B_W₀, hBW₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hW_cont.continuousOn (s := uIcc s t))
    set B_W := max B_W₀ 1
    have hBW_pos : 0 < B_W := by positivity
    have hW_le : ∀ τ ∈ uIcc s t, ‖W_ref τ‖ ≤ B_W :=
      fun τ hτ ↦ (hBW₀ τ hτ).trans (le_max_left _ _)
    set L_diag : ℝ := (m : ℝ) * B_W * R_w ^ (m - 1) + 1
    have hLdiag_pos : 0 < L_diag := by positivity
    set C_ac : ℝ := max (1 + L_diag) (R_w ^ m)
    refine absolutelyContinuousOnInterval_of_dist_le_add one_pos hw_ac (hW_ac s t) (C := C_ac)
      fun τ₁ hτ₁ τ₂ hτ₂ _ ↦ ?_
    have hdiag_mv : ‖W_ref τ₁ (fun _ : Fin m ↦ w τ₁) - W_ref τ₁ (fun _ : Fin m ↦ w τ₂)‖ ≤
        L_diag * ‖w τ₁ - w τ₂‖ := by
      have hfd_le : ∀ z ∈ Metric.closedBall (0 : E) R_w,
          ‖∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ z) p‖ ≤ L_diag :=
        fun z hz ↦ by
          have hz_Rw : ‖z‖ ≤ R_w := mem_closedBall_zero_iff.mp hz
          have h1 := norm_iteratedFDeriv_multilinear_diag_le (W_ref τ₁) 1 z
          rw [norm_iteratedFDeriv_one, fderiv_multilinear_diag, Nat.descFactorial_one] at h1
          have hW1 : ‖W_ref τ₁‖ ≤ B_W := hW_le τ₁ hτ₁
          have hpow : ‖z‖ ^ (m - 1) ≤ R_w ^ (m - 1) := pow_le_pow_left₀ (norm_nonneg _) hz_Rw _
          calc ‖∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ z) p‖
            _ ≤ (m : ℝ) * ‖W_ref τ₁‖ * ‖z‖ ^ (m - 1) := h1
            _ ≤ (m : ℝ) * B_W * R_w ^ (m - 1) := by gcongr
            _ ≤ L_diag := by dsimp only [L_diag]; linarith
      exact (convex_closedBall (0 : E) R_w).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (fderiv_multilinear_diag (W_ref τ₁) z ▸
          ((contDiff_multilinear_diag (W_ref τ₁)).differentiable
            (by simp) z).hasFDerivAt).hasFDerivWithinAt)
        hfd_le
        (mem_closedBall_zero_iff.mpr (hw_le_Rw τ₂ hτ₂))
        (mem_closedBall_zero_iff.mpr (hw_le_Rw τ₁ hτ₁))
    have hW_diff : ‖W_ref τ₁ (fun _ : Fin m ↦ w τ₂) - W_ref τ₂ (fun _ : Fin m ↦ w τ₂)‖ ≤
        R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ := by
      change ‖(W_ref τ₁ - W_ref τ₂) (fun _ : Fin m ↦ w τ₂)‖ ≤ _
      calc ‖(W_ref τ₁ - W_ref τ₂) (fun _ : Fin m ↦ w τ₂)‖
        _ ≤ ‖W_ref τ₁ - W_ref τ₂‖ * ∏ _ : Fin m, ‖w τ₂‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖W_ref τ₁ - W_ref τ₂‖ * ‖w τ₂‖ ^ m := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ‖W_ref τ₁ - W_ref τ₂‖ * R_w ^ m := by gcongr; exact hw_le_Rw τ₂ hτ₂
        _ = R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ := mul_comm _ _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hwtilde_eq τ₁ hτ₁, hwtilde_eq τ₂ hτ₂]
    have hsp : (w τ₁ + W_ref τ₁ (fun _ ↦ w τ₁)) - (w τ₂ + W_ref τ₂ (fun _ ↦ w τ₂)) =
        (w τ₁ - w τ₂) + (W_ref τ₁ (fun _ ↦ w τ₁) - W_ref τ₁ (fun _ ↦ w τ₂)) +
          (W_ref τ₁ (fun _ ↦ w τ₂) - W_ref τ₂ (fun _ ↦ w τ₂)) := by abel
    rw [hsp]
    have hle1 : 1 + L_diag ≤ C_ac := le_max_left _ _
    have hle2 : R_w ^ m ≤ C_ac := le_max_right _ _
    calc ‖(w τ₁ - w τ₂) + (W_ref τ₁ (fun _ ↦ w τ₁) - W_ref τ₁ (fun _ ↦ w τ₂)) +
            (W_ref τ₁ (fun _ ↦ w τ₂) - W_ref τ₂ (fun _ ↦ w τ₂))‖
      _ ≤ ‖w τ₁ - w τ₂‖ + ‖W_ref τ₁ (fun _ ↦ w τ₁) - W_ref τ₁ (fun _ ↦ w τ₂)‖ +
            ‖W_ref τ₁ (fun _ ↦ w τ₂) - W_ref τ₂ (fun _ ↦ w τ₂)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖w τ₁ - w τ₂‖ + L_diag * ‖w τ₁ - w τ₂‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ :=
          add_le_add (add_le_add_right hdiag_mv _) hW_diff
      _ = (1 + L_diag) * ‖w τ₁ - w τ₂‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ := by ring
      _ ≤ C_ac * ‖w τ₁ - w τ₂‖ + C_ac * ‖W_ref τ₁ - W_ref τ₂‖ := by gcongr
      _ = C_ac * (‖w τ₁ - w τ₂‖ + ‖W_ref τ₁ - W_ref τ₂‖) := by ring
  have hwtilde_deriv : ∀ᵐ τ ∂volume, τ ∈ uIoc s t →
      HasDerivAt w_tilde (T 0 τ (g_new τ (z τ))) τ := by
    have hW_plus_w_deriv : ∀ᵐ τ ∂volume,
        HasDerivAt (fun r ↦ w r + W_ref r (fun _ : Fin m ↦ w r))
          (T 0 τ (g τ (u τ)) - K_tot τ (fun _ : Fin m ↦ w τ) +
            ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p
              (T 0 τ (g τ (u τ)))) τ := by
      filter_upwards [hw_deriv, hW_deriv] with τ hwτ hWτ
      have hsum := hwτ.add (hasDerivAt_multilinear_diag_comp hWτ hwτ)
      refine hsum.congr_deriv ?_
      simp only [neg_apply]
      abel
    rcases eq_or_ne s t with rfl | _
    · filter_upwards with τ hτ; simp at hτ
    have hne_st : ∀ᵐ τ ∂volume, τ ≠ s ∧ τ ≠ t := by
      have hs_ae : ∀ᵐ τ ∂volume, τ ≠ s := ae_iff.mpr (by simp [measure_singleton])
      have ht_ae : ∀ᵐ τ ∂volume, τ ≠ t := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hs_ae, ht_ae] with τ h1 h2; exact ⟨h1, h2⟩
    have h_eq_on_interior : ∀ τ ∈ Ioo (min s t) (max s t),
        (fun r ↦ w r + W_ref r (fun _ : Fin m ↦ w r)) =ᶠ[𝓝 τ] w_tilde := fun τ hτ ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
      exact (hwtilde_eq r (Ioo_subset_Icc_self hr)).symm
    filter_upwards [hW_plus_w_deriv, hne_st] with τ hWτ ⟨hτs, hτt⟩ hτ_mem
    have hτ_icc : τ ∈ uIcc s t := uIoc_subset_uIcc hτ_mem
    have hτ_min : min s t < τ := lt_of_le_of_ne hτ_icc.1 (by
      rintro rfl; exact (min_cases s t).elim (fun h ↦ hτs h.1) (fun h ↦ hτt h.1))
    have hτ_max : τ < max s t := lt_of_le_of_ne hτ_icc.2 (by
      rintro rfl
      exact (max_cases s t).elim (fun h ↦ hτs h.1) (fun h ↦ hτt h.1))
    have hderiv_simp : T 0 τ (g τ (u τ)) - K_tot τ (fun _ : Fin m ↦ w τ) +
        ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p
          (T 0 τ (g τ (u τ))) = T 0 τ (g_new τ (z τ)) := by
      dsimp only [z]
      rw [hgnew_eq_on τ (u τ) (hu_ball τ hτ_icc) (hz_ball τ hτ_icc)]
      exact (normalForm_step_deriv_rhs hT hK_eq_R hH_eq_W hh_eq τ (u τ)).symm
    exact (hWτ.congr_of_eventuallyEq (h_eq_on_interior τ ⟨hτ_min, hτ_max⟩).symm).congr_deriv
      hderiv_simp
  have hz_cont : Continuous z := hΦ_cont.comp (continuous_id.prodMk hu_cont)
  have hUnew_cont : Continuous (fun τ ↦ U_new τ s (z s)) :=
    hUnew.isNonlinearWholeLineEvol.continuous s (z s)
  have hagree_z : EqOn z (fun τ ↦ U_new τ s (z s)) (uIcc s t) := by
    refine mild_eqOn_uIcc_of_eq_of_lipschitz hT hgnew_lip hz_cont.continuousOn
      hUnew_cont.continuousOn (fun τ hτ ↦ ?_)
      (fun τ _ ↦ ⟨hUnew.intervalIntegrable τ s (z s), by
        rw [hUnew.isNonlinearWholeLineEvol.diag]; exact hUnew.eq_add_intervalIntegral τ s (z s)⟩)
      (by rw [hUnew.isNonlinearWholeLineEvol.diag]) (fun _ _ ↦ rfl)
    have hint_0 := intervalIntegrable_evol_comp_of_lipschitz hT hgnew_meas hgnew_lip hgnew_0_int
      hz_cont 0 s τ
    have hint_τ := intervalIntegrable_evol_comp_of_lipschitz hT hgnew_meas hgnew_lip hgnew_0_int
      hz_cont τ s τ
    refine ⟨hint_τ, ?_⟩
    have hwtilde_sub_ac : AbsolutelyContinuousOnInterval w_tilde s τ :=
      hwtilde_ac.mono (uIcc_subset_uIcc left_mem_uIcc hτ)
    have hwtilde_sub_deriv : ∀ᵐ σ ∂volume, σ ∈ uIoc s τ →
        HasDerivAt w_tilde (T 0 σ (g_new σ (z σ))) σ := by
      filter_upwards [hwtilde_deriv] with σ hσ hmem
      exact hσ (uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc left_mem_uIcc hτ) hmem)
    have hftc := hwtilde_sub_ac.integral_eq_sub_of_ae_hasDerivAt hwtilde_sub_deriv
    have hwtilde_τ : w_tilde τ = w_tilde s + ∫ σ in s..τ, T 0 σ (g_new σ (z σ)) :=
      eq_add_of_sub_eq' hftc.symm
    have heq_τ := congrArg (T τ 0) hwtilde_τ
    dsimp only [w_tilde] at heq_τ
    rw [hT.comp_symm_apply τ 0, map_add, hT.comp_apply τ 0 s (z s),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (T τ 0) hint_0] at heq_τ
    rw [heq_τ]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply τ 0 σ _
  simpa [z, u, hUg.isNonlinearWholeLineEvol.diag] using hagree_z right_mem_uIcc

private lemma normalForm_step_bwd_conj {m : ℕ} (hm2 : 2 ≤ m)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {R_m K_tot W_ref H_tot : ℝ → E [×m]→L[ℝ] E} {h_m Φ_inv g g_new : ℝ → E → E}
    {U_g U_new : ℝ → ℝ → E → E}
    (hW_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval W_ref a b)
    (hW_deriv : ∀ᵐ t ∂volume, HasDerivAt W_ref (-K_tot t) t)
    (hK_eq_R : ∀ τ w, K_tot τ w = T 0 τ (R_m τ fun p ↦ T τ 0 (w p)))
    (hH_eq_W : ∀ t v, H_tot t v = T t 0 (W_ref t fun p ↦ T 0 t (v p)))
    (hh_eq : ∀ t y, h_m t y = H_tot t (fun _ : Fin m ↦ y))
    {B_H ρ_m C_b1 : ℝ} (hBH_pos : 0 < B_H) (hCb1_pos : 0 < C_b1)
    (hρm_pos : 0 < ρ_m) (hρm_le_one : ρ_m ≤ 1)
    (hρm_prod : ρ_m * ((m : ℝ) * B_H + C_b1 * B_H + 1) ≤ 1 / 3)
    (hh_fderiv_le : ∀ t y, ‖fderiv ℝ (h_m t) y‖ ≤ (m : ℝ) * B_H * ‖y‖ ^ (m - 1))
    (hΦinv_cont : Continuous (Function.uncurry Φ_inv))
    (hΦinv_norm_le : ∀ t z, ‖Φ_inv t z‖ ≤ 2 * ‖z‖)
    (hy_add_hm : ∀ t z, ‖Φ_inv t z‖ ≤ ρ_m / 2 → Φ_inv t z + h_m t (Φ_inv t z) = z)
    (hgnew_eq_on : ∀ t z, ‖z‖ ≤ ρ_m / 4 → ‖Φ_inv t z‖ ≤ ρ_m / 2 →
      g_new t z = g t (Φ_inv t z) - R_m t (fun _ : Fin m ↦ Φ_inv t z) +
        fderiv ℝ (h_m t) (Φ_inv t z) (g t (Φ_inv t z)))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) volume)
    {L_g : ℝ≥0} (hg_lip : ∀ᵐ t ∂volume, LipschitzWith L_g (g t))
    (hg_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ g t 0) volume a b)
    (hUg : IsMildCaratheodoryFlow T g U_g) (hUnew : IsMildCaratheodoryFlow T g_new U_new)
    (t s : ℝ) (x : E) (htube : ∀ τ ∈ uIcc s t, U_new τ s x ∈ Metric.ball (0 : E) (ρ_m / 8)) :
    U_g t s (Φ_inv s x) = Φ_inv t (U_new t s x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set z : ℝ → E := fun τ ↦ U_new τ s x
  set y : ℝ → E := fun τ ↦ Φ_inv τ (z τ)
  set w_tilde : ℝ → E := fun τ ↦ T 0 τ (z τ)
  set w : ℝ → E := fun τ ↦ T 0 τ (y τ)
  have hz_cont : Continuous z := hUnew.isNonlinearWholeLineEvol.continuous s x
  have hy_cont : Continuous y := hΦinv_cont.comp (continuous_id.prodMk hz_cont)
  have hw_cont : Continuous w := (flatConj_continuous_evol_snd hT 0).clm_apply hy_cont
  have hz_ball : ∀ τ ∈ uIcc s t, ‖z τ‖ ≤ ρ_m / 4 := fun τ hτ ↦ by
    have h1 : ‖z τ‖ < ρ_m / 8 := by simpa [mem_ball_zero_iff] using htube τ hτ
    linarith
  have hy_ball : ∀ τ ∈ uIcc s t, ‖y τ‖ ≤ ρ_m / 2 := fun τ hτ ↦ by
    have h1 : ‖z τ‖ < ρ_m / 8 := by simpa [mem_ball_zero_iff] using htube τ hτ
    calc ‖y τ‖ = ‖Φ_inv τ (z τ)‖ := rfl
      _ ≤ 2 * ‖z τ‖ := hΦinv_norm_le τ (z τ)
      _ ≤ 2 * (ρ_m / 8) := by linarith
      _ ≤ ρ_m / 2 := by linarith
  have hw_tilde_eq_sum : ∀ τ ∈ uIcc s t,
      w τ + W_ref τ (fun _ : Fin m ↦ w τ) = w_tilde τ := fun τ hτ ↦ by
    have h1 := congrArg (T 0 τ) (hy_add_hm τ (z τ) (hy_ball τ hτ))
    rw [map_add] at h1
    have hh_eq' : T 0 τ (h_m τ (y τ)) = W_ref τ (fun _ : Fin m ↦ w τ) := by
      rw [hh_eq τ (y τ), hH_eq_W, hT.comp_symm_apply 0 τ]
    rwa [hh_eq'] at h1
  have hwtilde_eq : ∀ τ : ℝ, w_tilde τ = T 0 s x + ∫ σ in s..τ, T 0 σ (g_new σ (z σ)) :=
    fun τ ↦ by
      have h_z := hUnew.eq_add_intervalIntegral τ s x
      change T 0 τ (U_new τ s x) = _
      rw [h_z, map_add, hT.comp_apply 0 τ s x,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (T 0 τ)
          (hUnew.intervalIntegrable τ s x)]
      congr 1
      exact intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply 0 τ σ _
  have hT0r_gnew_int : ∀ τ₁ τ₂ : ℝ,
      IntervalIntegrable (fun σ ↦ T 0 σ (g_new σ (z σ))) volume τ₁ τ₂ := fun τ₁ τ₂ ↦ by
    have hint0 := hUnew.intervalIntegrable τ₂ s x
    have heq_sub : IntervalIntegrable (fun σ ↦ T 0 τ₂ (T τ₂ σ (g_new σ (z σ)))) volume s τ₂ :=
      ⟨(T 0 τ₂).integrable_comp hint0.1, (T 0 τ₂).integrable_comp hint0.2⟩
    have hsτ₂ : IntervalIntegrable (fun σ ↦ T 0 σ (g_new σ (z σ))) volume s τ₂ :=
      heq_sub.congr (fun σ _ ↦ hT.comp_apply 0 τ₂ σ _)
    have hint1 := hUnew.intervalIntegrable τ₁ s x
    have heq_sub1 : IntervalIntegrable (fun σ ↦ T 0 τ₁ (T τ₁ σ (g_new σ (z σ)))) volume s τ₁ :=
      ⟨(T 0 τ₁).integrable_comp hint1.1, (T 0 τ₁).integrable_comp hint1.2⟩
    have hsτ₁ : IntervalIntegrable (fun σ ↦ T 0 σ (g_new σ (z σ))) volume s τ₁ :=
      heq_sub1.congr (fun σ _ ↦ hT.comp_apply 0 τ₁ σ _)
    exact hsτ₁.symm.trans hsτ₂
  have hwtilde_ac : AbsolutelyContinuousOnInterval w_tilde s t := by
    have h1 := (hT0r_gnew_int s t).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ T 0 s x) s t :=
      (LipschitzWith.const (T 0 s x)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (h2.add h1).congr fun τ _ ↦ (hwtilde_eq τ).symm
  have hwtilde_deriv : ∀ᵐ τ ∂volume, HasDerivAt w_tilde (T 0 τ (g_new τ (z τ))) τ := by
    have hloc : LocallyIntegrable (fun σ ↦ T 0 σ (g_new σ (z σ))) volume := by
      rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
      intro K _ hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      obtain ⟨a, b, hab, hKab⟩ : ∃ a b : ℝ, a ≤ b ∧ K ⊆ Icc a b :=
        ⟨sInf K, sSup K, Real.sInf_le_sSup K hK.bddBelow hK.bddAbove,
          fun w₀ hw₀ ↦ ⟨csInf_le hK.bddBelow hw₀, le_csSup hK.bddAbove hw₀⟩⟩
      refine IntegrableOn.mono_set ?_ hKab
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hT0r_gnew_int a b)
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with τ hτ
    have h1 := (hasDerivAt_const τ (T 0 s x)).add (hτ s)
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hwtilde_eq)
  have hw_ac : AbsolutelyContinuousOnInterval w s t := by
    set lo := min s t
    set hi := max s t
    have h0_mem : (0 : ℝ) ∈ Icc (min 0 lo) (max 0 hi) := ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨M_T, hMT_pos, hMT⟩ := norm_evol_bounded_on_Icc hT (min 0 lo) (max 0 hi)
    obtain ⟨B_w₀, hBw₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hw_cont.continuousOn (s := uIcc s t))
    set R_w := max B_w₀ 1
    have hRw_pos : 0 < R_w := by positivity
    have hw_le_Rw : ∀ τ ∈ uIcc s t, ‖w τ‖ ≤ R_w := fun τ hτ ↦ (hBw₀ τ hτ).trans (le_max_left _ _)
    have hW_cont : Continuous W_ref := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      exact (hW_ac (τ₀ - 1) (τ₀ + 1)).continuousOn'.continuousAt
        (uIcc_of_le (by linarith : τ₀ - 1 ≤ τ₀ + 1) ▸ Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨B_W₀, hBW₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hW_cont.continuousOn (s := uIcc s t))
    set B_W := max B_W₀ 1
    have hBW_pos : 0 < B_W := by positivity
    have hW_le : ∀ τ ∈ uIcc s t, ‖W_ref τ‖ ≤ B_W := fun τ hτ ↦ (hBW₀ τ hτ).trans (le_max_left _ _)
    set C_R : ℝ := (m : ℝ) * (m - 1 : ℕ) * B_W * R_w ^ (m - 2) + 1
    have hCR_pos : 0 < C_R := by positivity
    set M_inv := (3 / 2 : ℝ) * M_T ^ 2
    have hMinv_pos : 0 < M_inv := by positivity
    have huc : UniformContinuousOn w (uIcc s t) :=
      isCompact_uIcc.uniformContinuousOn_of_continuous hw_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc
      (1 / (2 * M_inv * C_R)) (by positivity)
    refine absolutelyContinuousOnInterval_of_dist_le_add hδ_pos hwtilde_ac (hW_ac s t)
      (C := 2 * M_inv * max 1 (R_w ^ m)) fun τ₁ hτ₁ τ₂ hτ₂ hτ_dist ↦ ?_
    have hτ₁_box : τ₁ ∈ Icc (min 0 lo) (max 0 hi) :=
      ⟨(min_le_right _ _).trans hτ₁.1, hτ₁.2.trans (le_max_right _ _)⟩
    have hT0τ₁ : ‖T 0 τ₁‖ ≤ M_T := hMT 0 h0_mem τ₁ hτ₁_box
    have hTτ₁0 : ‖T τ₁ 0‖ ≤ M_T := hMT τ₁ hτ₁_box 0 h0_mem
    let L_lin : E →L[ℝ] E := ContinuousLinearMap.id ℝ E +
      ∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ w τ₁) p
    have hL_inv_bound : ∀ v : E, ‖v‖ ≤ M_inv * ‖L_lin v‖ := fun v ↦ by
      set u₀ : E := T τ₁ 0 v
      have hy₁_le : ‖y τ₁‖ ≤ ρ_m := (hy_ball τ₁ hτ₁).trans (by linarith)
      have hdh_le : ‖fderiv ℝ (h_m τ₁) (y τ₁)‖ ≤ 1 / 3 := by
        have h1 := hh_fderiv_le τ₁ (y τ₁)
        have hpow1 : ‖y τ₁‖ ^ (m - 1) ≤ ρ_m ^ (m - 1) := pow_le_pow_left₀ (norm_nonneg _) hy₁_le _
        have hpow2 : ρ_m ^ (m - 1) ≤ ρ_m :=
          (pow_le_pow_of_le_one hρm_pos.le hρm_le_one (by omega)).trans_eq (pow_one ρ_m)
        have hprod : ρ_m * ((m : ℝ) * B_H) ≤ 1 / 3 := by
          have : 0 ≤ ρ_m := hρm_pos.le
          have : 0 ≤ C_b1 * B_H := by positivity
          nlinarith [hρm_prod]
        calc ‖fderiv ℝ (h_m τ₁) (y τ₁)‖
          _ ≤ (m : ℝ) * B_H * ‖y τ₁‖ ^ (m - 1) := h1
          _ ≤ (m : ℝ) * B_H * ρ_m := by gcongr; exact hpow1.trans hpow2
          _ = ρ_m * ((m : ℝ) * B_H) := mul_comm _ _
          _ ≤ 1 / 3 := hprod
      have hconj_eq : T τ₁ 0 (L_lin v) = u₀ + fderiv ℝ (h_m τ₁) (y τ₁) u₀ := by
        dsimp only [L_lin, u₀]
        have hfm : h_m τ₁ = fun y₀ ↦ H_tot τ₁ (fun _ : Fin m ↦ y₀) := funext (hh_eq τ₁)
        rw [add_apply, ContinuousLinearMap.id_apply, map_add, sum_apply, map_sum,
          hfm, fderiv_multilinear_diag, sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hh_eval : H_tot τ₁ (Function.update (fun _ : Fin m ↦ y τ₁) p (T τ₁ 0 v)) =
            T τ₁ 0 (W_ref τ₁ (Function.update (fun _ : Fin m ↦ w τ₁) p v)) := by
          rw [hH_eq_W]
          congr 2; ext q
          by_cases hqp : q = p
          · subst hqp
            simp only [Function.update_self, hT.comp_apply 0 τ₁ 0 v, hT.diag,
              ContinuousLinearMap.id_apply]
          · simp [Function.update_of_ne hqp, w]
        exact hh_eval.symm
      have hu₀_le : ‖u₀‖ ≤ (3 / 2 : ℝ) * ‖T τ₁ 0 (L_lin v)‖ := by
        have htri :
            ‖u₀‖ - ‖fderiv ℝ (h_m τ₁) (y τ₁) u₀‖ ≤ ‖u₀ + fderiv ℝ (h_m τ₁) (y τ₁) u₀‖ := by
          simpa [sub_neg_eq_add] using norm_sub_norm_le u₀ (-fderiv ℝ (h_m τ₁) (y τ₁) u₀)
        rw [← hconj_eq] at htri
        have hle13 : ‖fderiv ℝ (h_m τ₁) (y τ₁) u₀‖ ≤ (1 / 3 : ℝ) * ‖u₀‖ :=
          ((fderiv ℝ (h_m τ₁) (y τ₁)).le_opNorm u₀).trans
            (mul_le_mul_of_nonneg_right hdh_le (norm_nonneg _))
        linarith
      calc ‖v‖ = ‖T 0 τ₁ u₀‖ := by dsimp only [u₀]; rw [hT.comp_symm_apply 0 τ₁]
        _ ≤ M_T * ‖u₀‖ := ((T 0 τ₁).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hT0τ₁ (norm_nonneg _))
        _ ≤ M_T * ((3 / 2 : ℝ) * ‖T τ₁ 0 (L_lin v)‖) := by gcongr
        _ ≤ M_T * ((3 / 2 : ℝ) * (M_T * ‖L_lin v‖)) := by
            gcongr; exact ((T τ₁ 0).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hTτ₁0 (norm_nonneg _))
        _ = M_inv * ‖L_lin v‖ := by dsimp only [M_inv]; ring
    let φ_rem : E → E := fun v ↦ W_ref τ₁ (fun _ : Fin m ↦ v) -
      (∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ w τ₁) p) v
    have hφ_fd : ∀ v : E, HasFDerivAt φ_rem
        ((∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ v) p) -
          (∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ w τ₁) p)) v :=
      fun v ↦ (fderiv_multilinear_diag (W_ref τ₁) v ▸
        ((contDiff_multilinear_diag (W_ref τ₁)).differentiable (by simp) v).hasFDerivAt).sub
        (ContinuousLinearMap.hasFDerivAt _)
    have hw_diff_small : ‖w τ₂ - w τ₁‖ < 1 / (2 * M_inv * C_R) := by
      have h1 := hδ_unif τ₁ hτ₁ τ₂ hτ₂ hτ_dist
      rwa [dist_eq_norm, norm_sub_rev] at h1
    have hφ_bound : ∀ v ∈ segment ℝ (w τ₁) (w τ₂),
        ‖(∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ v) p) -
          (∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ w τ₁) p)‖ ≤
          C_R * ‖w τ₂ - w τ₁‖ := fun v hv ↦ by
      have hconv_seg : segment ℝ (w τ₁) (w τ₂) ⊆ Metric.closedBall (0 : E) R_w :=
        (convex_closedBall (0 : E) R_w).segment_subset
          (mem_closedBall_zero_iff.mpr (hw_le_Rw τ₁ hτ₁))
          (mem_closedBall_zero_iff.mpr (hw_le_Rw τ₂ hτ₂))
      have hv_Rw : ‖v‖ ≤ R_w := mem_closedBall_zero_iff.mp (hconv_seg hv)
      have hfd2_bound : ∀ u ∈ Metric.closedBall (0 : E) R_w,
          ‖fderiv ℝ (fun x : E ↦
            ∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ x) p) u‖ ≤ C_R :=
        fun u hu ↦ by
          have hu_Rw : ‖u‖ ≤ R_w := mem_closedBall_zero_iff.mp hu
          have hrew : (fun x : E ↦
              ∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ x) p) =
              fderiv ℝ (fun x : E ↦ W_ref τ₁ (fun _ : Fin m ↦ x)) := by
            ext x w₀; simp [fderiv_multilinear_diag]
          rw [hrew, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
          have hle := norm_iteratedFDeriv_multilinear_diag_le (W_ref τ₁) 2 u
          rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm] at hle
          have hW1 : ‖W_ref τ₁‖ ≤ B_W := hW_le τ₁ hτ₁
          have hpow : ‖u‖ ^ (m - 2) ≤ R_w ^ (m - 2) := pow_le_pow_left₀ (norm_nonneg _) hu_Rw _
          calc ‖iteratedFDeriv ℝ 2 (fun x : E ↦ W_ref τ₁ (fun _ : Fin m ↦ x)) u‖
            _ ≤ ((m * (m - 1) : ℕ) : ℝ) * ‖W_ref τ₁‖ * ‖u‖ ^ (m - 2) := hle
            _ = (m : ℝ) * (m - 1 : ℕ) * ‖W_ref τ₁‖ * ‖u‖ ^ (m - 2) := by push_cast; ring
            _ ≤ (m : ℝ) * (m - 1 : ℕ) * B_W * R_w ^ (m - 2) := by gcongr
            _ ≤ C_R := by dsimp only [C_R]; linarith
      have hfd_eq : (fun x : E ↦
          ∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ x) p) =
          fderiv ℝ (fun x : E ↦ W_ref τ₁ (fun _ : Fin m ↦ x)) := by
        ext x w₀; simp [fderiv_multilinear_diag]
      have hmv := (convex_closedBall (0 : E) R_w).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ ↦ by
          have hd : Differentiable ℝ (fun x : E ↦
              ∑ p : Fin m, (W_ref τ₁).toContinuousLinearMap (fun _ : Fin m ↦ x) p) := by
            rw [hfd_eq]
            exact ((contDiff_multilinear_diag (W_ref τ₁)).fderiv_right
              (m := (1 : ℕ∞)) (by simp)).differentiable one_ne_zero
          exact (hd u).hasFDerivAt.hasFDerivWithinAt)
        hfd2_bound (mem_closedBall_zero_iff.mpr (hw_le_Rw τ₁ hτ₁))
        (mem_closedBall_zero_iff.mpr hv_Rw)
      have hvw_le : ‖v - w τ₁‖ ≤ ‖w τ₂ - w τ₁‖ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
        have heq : (a • w τ₁ + b • w τ₂) - w τ₁ = b • (w τ₂ - w τ₁) := by
          have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
          rw [ha_eq, sub_smul, one_smul, smul_sub]
          abel
        rw [heq, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact hmv.trans (mul_le_mul_of_nonneg_left hvw_le hCR_pos.le)
    have hrem_le : ‖φ_rem (w τ₂) - φ_rem (w τ₁)‖ ≤ (C_R * ‖w τ₂ - w τ₁‖) * ‖w τ₂ - w τ₁‖ :=
      (convex_segment (w τ₁) (w τ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v _ ↦ (hφ_fd v).hasFDerivWithinAt) hφ_bound
        (left_mem_segment ℝ (w τ₁) (w τ₂)) (right_mem_segment ℝ (w τ₁) (w τ₂))
    have hG_id : L_lin (w τ₂ - w τ₁) + (φ_rem (w τ₂) - φ_rem (w τ₁)) =
        (w_tilde τ₂ - w_tilde τ₁) +
          (W_ref τ₁ (fun _ : Fin m ↦ w τ₂) - W_ref τ₂ (fun _ : Fin m ↦ w τ₂)) := by
      have h1 : w τ₁ + W_ref τ₁ (fun _ : Fin m ↦ w τ₁) = w_tilde τ₁ := hw_tilde_eq_sum τ₁ hτ₁
      have h2 : w τ₂ + W_ref τ₂ (fun _ : Fin m ↦ w τ₂) = w_tilde τ₂ := hw_tilde_eq_sum τ₂ hτ₂
      dsimp only [L_lin, φ_rem]
      simp only [add_apply, ContinuousLinearMap.id_apply, map_sub]
      rw [← h1, ← h2]
      abel
    have hW_diff_le : ‖W_ref τ₁ (fun _ : Fin m ↦ w τ₂) - W_ref τ₂ (fun _ : Fin m ↦ w τ₂)‖ ≤
        R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ := by
      change ‖(W_ref τ₁ - W_ref τ₂) (fun _ : Fin m ↦ w τ₂)‖ ≤ _
      calc ‖(W_ref τ₁ - W_ref τ₂) (fun _ : Fin m ↦ w τ₂)‖
        _ ≤ ‖W_ref τ₁ - W_ref τ₂‖ * ∏ _ : Fin m, ‖w τ₂‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖W_ref τ₁ - W_ref τ₂‖ * ‖w τ₂‖ ^ m := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ‖W_ref τ₁ - W_ref τ₂‖ * R_w ^ m := by gcongr; exact hw_le_Rw τ₂ hτ₂
        _ = R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ := mul_comm _ _
    have hL_le : ‖L_lin (w τ₂ - w τ₁)‖ ≤ ‖w_tilde τ₂ - w_tilde τ₁‖ +
        R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ + (C_R * ‖w τ₂ - w τ₁‖) * ‖w τ₂ - w τ₁‖ := by
      have hsub : L_lin (w τ₂ - w τ₁) = (w_tilde τ₂ - w_tilde τ₁) +
          (W_ref τ₁ (fun _ : Fin m ↦ w τ₂) - W_ref τ₂ (fun _ : Fin m ↦ w τ₂)) -
          (φ_rem (w τ₂) - φ_rem (w τ₁)) := eq_sub_of_add_eq hG_id
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add_right hW_diff_le _)) hrem_le)
    have hhalf : M_inv * (C_R * ‖w τ₂ - w τ₁‖) ≤ 1 / 2 := by
      have hlt : M_inv * C_R * ‖w τ₂ - w τ₁‖ < M_inv * C_R * (1 / (2 * M_inv * C_R)) := by gcongr
      have heq12 : M_inv * C_R * (1 / (2 * M_inv * C_R)) = 1 / 2 := by field_simp
      linarith
    have hmain : ‖w τ₂ - w τ₁‖ ≤ M_inv * (‖w_tilde τ₂ - w_tilde τ₁‖ +
        R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖) + (1 / 2 : ℝ) * ‖w τ₂ - w τ₁‖ := by
      calc ‖w τ₂ - w τ₁‖ ≤ M_inv * ‖L_lin (w τ₂ - w τ₁)‖ := hL_inv_bound (w τ₂ - w τ₁)
        _ ≤ M_inv * (‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ +
              (C_R * ‖w τ₂ - w τ₁‖) * ‖w τ₂ - w τ₁‖) := by gcongr
        _ = M_inv * (‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖) +
              (M_inv * (C_R * ‖w τ₂ - w τ₁‖)) * ‖w τ₂ - w τ₁‖ := by ring
        _ ≤ M_inv * (‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖) +
              (1 / 2 : ℝ) * ‖w τ₂ - w τ₁‖ := by gcongr
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (w τ₁) (w τ₂),
      norm_sub_rev (w_tilde τ₁) (w_tilde τ₂)]
    have hle_max : ‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖ ≤
        max 1 (R_w ^ m) * (‖w_tilde τ₂ - w_tilde τ₁‖ + ‖W_ref τ₁ - W_ref τ₂‖) := by
      have h1 : 1 ≤ max 1 (R_w ^ m) := le_max_left _ _
      have h2 : R_w ^ m ≤ max 1 (R_w ^ m) := le_max_right _ _
      calc ‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖
        _ ≤ max 1 (R_w ^ m) * ‖w_tilde τ₂ - w_tilde τ₁‖ +
              max 1 (R_w ^ m) * ‖W_ref τ₁ - W_ref τ₂‖ :=
            add_le_add (le_mul_of_one_le_left (norm_nonneg _) h1)
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ = max 1 (R_w ^ m) * (‖w_tilde τ₂ - w_tilde τ₁‖ + ‖W_ref τ₁ - W_ref τ₂‖) := by ring
    calc ‖w τ₂ - w τ₁‖
      _ ≤ 2 * (M_inv * (‖w_tilde τ₂ - w_tilde τ₁‖ + R_w ^ m * ‖W_ref τ₁ - W_ref τ₂‖)) := by
          linarith
      _ ≤ 2 * (M_inv * (max 1 (R_w ^ m) *
            (‖w_tilde τ₂ - w_tilde τ₁‖ + ‖W_ref τ₁ - W_ref τ₂‖))) := by gcongr
      _ = 2 * M_inv * max 1 (R_w ^ m) * (‖w_tilde τ₂ - w_tilde τ₁‖ + ‖W_ref τ₁ - W_ref τ₂‖) := by
          ring
  have hw_deriv : ∀ᵐ τ ∂volume, τ ∈ uIoc s t → HasDerivAt w (T 0 τ (g τ (y τ))) τ := by
    have hw_ae_diff := hw_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hne_st : ∀ᵐ τ ∂volume, τ ≠ s ∧ τ ≠ t := by
      have hs_ae : ∀ᵐ τ ∂volume, τ ≠ s := ae_iff.mpr (by simp [measure_singleton])
      have ht_ae : ∀ᵐ τ ∂volume, τ ≠ t := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hs_ae, ht_ae] with τ h1 h2; exact ⟨h1, h2⟩
    have h_eq_on_interior : ∀ τ ∈ Ioo (min s t) (max s t),
        (fun r ↦ w r + W_ref r (fun _ : Fin m ↦ w r)) =ᶠ[𝓝 τ] w_tilde := fun τ hτ ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
      exact hw_tilde_eq_sum r (Ioo_subset_Icc_self hr)
    filter_upwards [hw_ae_diff, hW_deriv, hwtilde_deriv, hne_st]
      with τ hw_diff hWτ hwtildeτ ⟨hτs, hτt⟩ hτ_mem
    have hτ_icc : τ ∈ uIcc s t := uIoc_subset_uIcc hτ_mem
    have hτ_min : min s t < τ := lt_of_le_of_ne hτ_icc.1 (by
      rintro rfl; exact (min_cases s t).elim (fun h ↦ hτs h.1) (fun h ↦ hτt h.1))
    have hτ_max : τ < max s t := lt_of_le_of_ne hτ_icc.2 (by
      rintro rfl; exact (max_cases s t).elim (fun h ↦ hτs h.1) (fun h ↦ hτt h.1))
    have hw_dτ : HasDerivAt w (deriv w τ) τ := (hw_diff hτ_icc).hasDerivAt
    have hsum_d := hw_dτ.add (hasDerivAt_multilinear_diag_comp hWτ hw_dτ)
    have hsum_d' : HasDerivAt w_tilde
        (deriv w τ + (-K_tot τ (fun _ : Fin m ↦ w τ) +
          ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p (deriv w τ))) τ :=
      hsum_d.congr_of_eventuallyEq (h_eq_on_interior τ ⟨hτ_min, hτ_max⟩).symm
    have hvel_eq : deriv w τ + (-K_tot τ (fun _ : Fin m ↦ w τ) +
        ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p (deriv w τ)) =
        T 0 τ (g_new τ (z τ)) := hsum_d'.unique hwtildeτ
    have hgn_eq : T 0 τ (g_new τ (z τ)) = T 0 τ (g τ (y τ)) - K_tot τ (fun _ : Fin m ↦ w τ) +
        ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p
          (T 0 τ (g τ (y τ))) := by
      rw [hgnew_eq_on τ (z τ) (hz_ball τ hτ_icc) (hy_ball τ hτ_icc)]
      exact normalForm_step_deriv_rhs hT hK_eq_R hH_eq_W hh_eq τ (y τ)
    let L_τ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E +
      ∑ p : Fin m, (W_ref τ).toContinuousLinearMap (fun _ : Fin m ↦ w τ) p
    have hL_ker : LinearMap.ker (L_τ : E →ₗ[ℝ] E) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hyτ_le : ‖y τ‖ ≤ ρ_m := (hy_ball τ hτ_icc).trans (by linarith)
      have hdh_le : ‖fderiv ℝ (h_m τ) (y τ)‖ ≤ 1 / 3 := by
        have h1 := hh_fderiv_le τ (y τ)
        have hpow1 : ‖y τ‖ ^ (m - 1) ≤ ρ_m ^ (m - 1) := pow_le_pow_left₀ (norm_nonneg _) hyτ_le _
        have hpow2 : ρ_m ^ (m - 1) ≤ ρ_m :=
          (pow_le_pow_of_le_one hρm_pos.le hρm_le_one (by omega)).trans_eq (pow_one ρ_m)
        have hprod : ρ_m * ((m : ℝ) * B_H) ≤ 1 / 3 := by
          have : 0 ≤ ρ_m := hρm_pos.le
          have : 0 ≤ C_b1 * B_H := by positivity
          nlinarith [hρm_prod]
        calc ‖fderiv ℝ (h_m τ) (y τ)‖
          _ ≤ (m : ℝ) * B_H * ‖y τ‖ ^ (m - 1) := h1
          _ ≤ (m : ℝ) * B_H * ρ_m := by gcongr; exact hpow1.trans hpow2
          _ = ρ_m * ((m : ℝ) * B_H) := mul_comm _ _
          _ ≤ 1 / 3 := hprod
      have hconj_eq : T τ 0 (L_τ v) = T τ 0 v + fderiv ℝ (h_m τ) (y τ) (T τ 0 v) := by
        dsimp only [L_τ]
        have hfm : h_m τ = fun y₀ ↦ H_tot τ (fun _ : Fin m ↦ y₀) := funext (hh_eq τ)
        rw [add_apply, ContinuousLinearMap.id_apply, map_add, sum_apply, map_sum,
          hfm, fderiv_multilinear_diag, sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hh_eval : H_tot τ (Function.update (fun _ : Fin m ↦ y τ) p (T τ 0 v)) =
            T τ 0 (W_ref τ (Function.update (fun _ : Fin m ↦ w τ) p v)) := by
          rw [hH_eq_W]
          congr 2; ext q
          by_cases hqp : q = p
          · subst hqp
            simp only [Function.update_self, hT.comp_apply 0 τ 0 v, hT.diag,
              ContinuousLinearMap.id_apply]
          · simp [Function.update_of_ne hqp, w]
        exact hh_eval.symm
      change L_τ v = 0 at hv
      rw [hv, map_zero] at hconj_eq
      have hle13 : ‖fderiv ℝ (h_m τ) (y τ) (T τ 0 v)‖ ≤ (1 / 3 : ℝ) * ‖T τ 0 v‖ :=
        ((fderiv ℝ (h_m τ) (y τ)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hdh_le (norm_nonneg _))
      have hnorm_eq : ‖T τ 0 v‖ = ‖fderiv ℝ (h_m τ) (y τ) (T τ 0 v)‖ := by
        calc ‖T τ 0 v‖ = ‖-fderiv ℝ (h_m τ) (y τ) (T τ 0 v)‖ :=
              congrArg norm (eq_neg_of_add_eq_zero_left hconj_eq.symm)
          _ = ‖fderiv ℝ (h_m τ) (y τ) (T τ 0 v)‖ := norm_neg _
      have hT0_zero : T τ 0 v = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (T τ 0 v)])
      have := congrArg (T 0 τ) hT0_zero
      simpa [hT.comp_symm_apply 0 τ] using this
    have hL_diff : L_τ (deriv w τ - T 0 τ (g τ (y τ))) = 0 := by
      rw [map_sub]
      have h1 : L_τ (deriv w τ) = T 0 τ (g_new τ (z τ)) + K_tot τ (fun _ : Fin m ↦ w τ) := by
        dsimp only [L_τ]
        rw [add_apply, ContinuousLinearMap.id_apply, sum_apply, ← hvel_eq]
        abel
      have h2 : L_τ (T 0 τ (g τ (y τ))) =
          T 0 τ (g_new τ (z τ)) + K_tot τ (fun _ : Fin m ↦ w τ) := by
        dsimp only [L_τ]
        rw [add_apply, ContinuousLinearMap.id_apply, sum_apply, hgn_eq]
        abel
      rw [h1, h2, sub_self]
    have hdw : deriv w τ = T 0 τ (g τ (y τ)) := by
      have hmem : deriv w τ - T 0 τ (g τ (y τ)) ∈ LinearMap.ker (L_τ : E →ₗ[ℝ] E) := hL_diff
      rw [hL_ker, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    rwa [hdw] at hw_dτ
  have hUg_cont : Continuous (fun τ ↦ U_g τ s (y s)) :=
    hUg.isNonlinearWholeLineEvol.continuous s (y s)
  have hagree_y : EqOn (fun τ ↦ U_g τ s (y s)) y (uIcc s t) := by
    refine mild_eqOn_uIcc_of_eq_of_lipschitz hT hg_lip hUg_cont.continuousOn hy_cont.continuousOn
      (fun τ _ ↦ ⟨hUg.intervalIntegrable τ s (y s),
        by rw [hUg.isNonlinearWholeLineEvol.diag]; exact hUg.eq_add_intervalIntegral τ s (y s)⟩)
      (fun τ hτ ↦ ?_) (by rw [hUg.isNonlinearWholeLineEvol.diag]) (fun _ _ ↦ rfl)
    have hint_0 := intervalIntegrable_evol_comp_of_lipschitz hT hg_meas hg_lip hg_0_int
      hy_cont 0 s τ
    have hint_τ := intervalIntegrable_evol_comp_of_lipschitz hT hg_meas hg_lip hg_0_int
      hy_cont τ s τ
    refine ⟨hint_τ, ?_⟩
    have hw_sub_ac : AbsolutelyContinuousOnInterval w s τ :=
      hw_ac.mono (uIcc_subset_uIcc left_mem_uIcc hτ)
    have hw_sub_deriv : ∀ᵐ σ ∂volume, σ ∈ uIoc s τ → HasDerivAt w (T 0 σ (g σ (y σ))) σ := by
      filter_upwards [hw_deriv] with σ hσ hmem
      exact hσ (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hτ) hmem)
    have hftc := hw_sub_ac.integral_eq_sub_of_ae_hasDerivAt hw_sub_deriv
    have hw_τ : w τ = w s + ∫ σ in s..τ, T 0 σ (g σ (y σ)) := eq_add_of_sub_eq' hftc.symm
    have heq_τ := congrArg (T τ 0) hw_τ
    dsimp only [w] at heq_τ
    rw [hT.comp_symm_apply τ 0, map_add, hT.comp_apply τ 0 s (y s),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (T τ 0) hint_0] at heq_τ
    rw [heq_τ]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ ↦ hT.comp_apply τ 0 σ _
  simpa [y, z, hUnew.isNonlinearWholeLineEvol.diag] using hagree_y right_mem_uIcc

/-- **Single-Step Homological Normal-Form Reduction**:
given an invertible whole-line evolution family `T` with Sacker–Sell projections `Q`,
a degree `m` (`2 ≤ m`, `m + 1 ≤ r`) satisfying tuple nonresonance at every `(i, α)`,
a perturbation `g ∈ MemExpCaratheodoryClass r g` with global Lipschitz constant `L_g` a.e.
whose Taylor jets at `0` vanish a.e. for all orders `j < m`, and a mild Carathéodory flow `U_g`
for `(T, g)`, there exist a globally Lipschitz perturbation
`g_new ∈ MemExpCaratheodoryClass r g_new` whose Taylor jets at `0` vanish a.e. for all orders
`j ≤ m` and a mild Carathéodory flow `U_new` for `(T, g_new)` such that
`AreLocallyContDiffEquivFlows ℓ U_g U_new` holds for every `ℓ : ℕ`. -/
theorem exists_normalForm_step {m n r : ℕ} (hm2 : 2 ≤ m) (hmr : m + 1 ≤ r)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {Q : Fin n → ℝ → E →L[ℝ] E}
    (hQ_sum : ∀ t, ∑ i : Fin n, Q i t = ContinuousLinearMap.id ℝ E)
    (hQ_comm : ∀ i t s, (T t s).comp (Q i s) = (Q i t).comp (T t s))
    {a_end b_end : Fin n → ℝ}
    (hQ_exp : ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ i t s,
      (s ≤ t → ‖(T t s).comp (Q i s)‖ ≤ C * Real.exp ((b_end i + η) * (t - s))) ∧
      (t ≤ s → ‖(T t s).comp (Q i s)‖ ≤ C * Real.exp ((a_end i - η) * (t - s))))
    (hres : ∀ (i : Fin n) (α : Fin m → Fin n),
      b_end i < (∑ p : Fin m, a_end (α p)) ∨ (∑ p : Fin m, b_end (α p)) < a_end i)
    {g : ℝ → E → E} (hg : MemExpCaratheodoryClass r g)
    {L_g : ℝ≥0} (hg_lip : ∀ᵐ t ∂volume, LipschitzWith L_g (g t))
    (hg_jet : ∀ᵐ t ∂volume, ∀ j < m, iteratedFDeriv ℝ j (g t) 0 = 0)
    {U_g : ℝ → ℝ → E → E} (hUg : IsMildCaratheodoryFlow T g U_g) :
    ∃ (g_new : ℝ → E → E) (L_new : ℝ≥0) (U_new : ℝ → ℝ → E → E),
      MemExpCaratheodoryClass r g_new ∧
      (∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (g_new t) 0 = 0) ∧
      (∀ᵐ t ∂volume, LipschitzWith L_new (g_new t)) ∧
      IsMildCaratheodoryFlow T g_new U_new ∧
      (∀ ℓ : ℕ, AreLocallyContDiffEquivFlows ℓ U_g U_new) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨M_g, hMg_pos, hMg_bound⟩ := (memExpCaratheodoryClass_iff.mp hg).2.2.2
  have hg_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ g t x) volume :=
    hg.isCaratheodoryContDiff.aestronglyMeasurable
  have hg_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (g t) :=
    hg.isCaratheodoryContDiff.ae_contDiff
  let R_m : ℝ → E [×m]→L[ℝ] E :=
    fun t ↦ ((m.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ m (g t) 0
  have hR_meas : AEStronglyMeasurable R_m volume :=
    (aestronglyMeasurable_iteratedFDeriv_of_contDiff_ae hg_meas hg_cd
      (by omega : m ≤ r) 0).const_smul ((m.factorial : ℝ)⁻¹)
  have hR_bound : ∀ᵐ t ∂volume, ‖R_m t‖ ≤ M_g := by
    filter_upwards [hMg_bound] with t ht
    rw [show R_m t = ((m.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ m (g t) 0 from rfl,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hinv_le : (m.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast Nat.factorial_pos m)
    exact (mul_le_mul hinv_le (ht 0 m (by omega)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hR_symm : ∀ᵐ t ∂volume, ∀ (v : Fin m → E) (σ : Equiv.Perm (Fin m)),
      R_m t (v ∘ σ) = R_m t v := by
    filter_upwards [hg_cd] with t ht v σ
    have hcd : ContDiffAt ℝ (m : ℕ∞) (g t) 0 := (ht.of_le (by norm_cast; omega)).contDiffAt
    simp only [R_m, smul_apply, normFormIteratedFDeriv_comp_perm hcd v σ]
  have hblock := fun (i : Fin n) (α : Fin m → Fin n) ↦
    normFormHomOp_analytic_properties hT hQ_comm hQ_exp hR_meas hMg_pos.le hR_bound i α (hres i α)
  let K_tot : ℝ → E [×m]→L[ℝ] E := fun τ ↦ ∑ i : Fin n, ∑ α : Fin m → Fin n,
    normFormHomKernel T Q R_m i α τ
  let W_ref : ℝ → E [×m]→L[ℝ] E := fun t ↦ ∑ i : Fin n, ∑ α : Fin m → Fin n,
    normFormHomPrimitive T Q R_m a_end b_end i α t
  let H_tot : ℝ → E [×m]→L[ℝ] E := fun t ↦ ∑ i : Fin n, ∑ α : Fin m → Fin n,
    normFormHomOp T Q R_m a_end b_end i α t
  have hW_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval W_ref a b := fun a b ↦
    absolutelyContinuousOnInterval_finset_sum Finset.univ _ fun i _ ↦
      absolutelyContinuousOnInterval_finset_sum Finset.univ _ fun α _ ↦ (hblock i α).2.2.1 a b
  have hW_deriv : ∀ᵐ t ∂volume, HasDerivAt W_ref (-K_tot t) t := by
    have hae_all : ∀ᵐ t ∂volume, ∀ (i : Fin n) (α : Fin m → Fin n),
        HasDerivAt (normFormHomPrimitive T Q R_m a_end b_end i α)
          (-normFormHomKernel T Q R_m i α t) t :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun α ↦ (hblock i α).2.2.2.1
    filter_upwards [hae_all] with t ht
    have h1 : HasDerivAt (fun s ↦ ∑ i : Fin n, ∑ α : Fin m → Fin n,
        normFormHomPrimitive T Q R_m a_end b_end i α s)
        (∑ i : Fin n, ∑ α : Fin m → Fin n, -normFormHomKernel T Q R_m i α t) t := by
      have h_inner : ∀ i : Fin n, HasDerivAt
          (fun s ↦ ∑ α : Fin m → Fin n, normFormHomPrimitive T Q R_m a_end b_end i α s)
          (∑ α : Fin m → Fin n, -normFormHomKernel T Q R_m i α t) t := fun i ↦
        HasDerivAt.fun_sum fun α _ ↦ ht i α
      exact HasDerivAt.fun_sum fun i _ ↦ h_inner i
    refine h1.congr_deriv ?_
    simp only [K_tot, Finset.sum_neg_distrib]
  have hK_eq_R : ∀ τ : ℝ, ∀ w : Fin m → E,
      K_tot τ w = T 0 τ (R_m τ fun p ↦ T τ 0 (w p)) := fun τ w ↦ by
    simp only [K_tot, sum_apply]
    exact sum_normFormHomKernel_apply hQ_sum R_m τ w
  have hH_eq_W : ∀ t : ℝ, ∀ v : Fin m → E,
      H_tot t v = T t 0 (W_ref t fun p ↦ T 0 t (v p)) := fun t v ↦ by
    simp only [H_tot, W_ref, sum_apply, map_sum, normFormHomOp_apply]
  have hH_cont : Continuous H_tot := by
    classical
    have hsum1 : ∀ (i : Fin n) (s : Finset (Fin m → Fin n)),
        Continuous (fun t ↦ ∑ α ∈ s, normFormHomOp T Q R_m a_end b_end i α t) := by
      intro i s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert α s hα ih =>
          have h1 : (fun t ↦ ∑ β ∈ insert α s, normFormHomOp T Q R_m a_end b_end i β t) =
              fun t ↦ normFormHomOp T Q R_m a_end b_end i α t +
                ∑ β ∈ s, normFormHomOp T Q R_m a_end b_end i β t := by
            ext t v; simp [Finset.sum_insert hα]
          rw [h1]; exact (hblock i α).2.2.2.2.1.add ih
    have hsum2 : ∀ s : Finset (Fin n), Continuous (fun t ↦
        ∑ i ∈ s, ∑ α : Fin m → Fin n, normFormHomOp T Q R_m a_end b_end i α t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
          have h1 : (fun t ↦ ∑ j ∈ insert i s, ∑ α : Fin m → Fin n,
              normFormHomOp T Q R_m a_end b_end j α t) =
              fun t ↦ (∑ α : Fin m → Fin n, normFormHomOp T Q R_m a_end b_end i α t) +
                ∑ j ∈ s, ∑ α : Fin m → Fin n,
                  normFormHomOp T Q R_m a_end b_end j α t := by
            ext t v; simp [Finset.sum_insert hi]
          rw [h1]; exact (hsum1 i Finset.univ).add ih
    exact hsum2 Finset.univ
  have hH_bound_ex : ∃ B_H > 0, ∀ t : ℝ, ‖H_tot t‖ ≤ B_H := by
    choose C_H hCH_pos hCH_le using
      fun i : Fin n ↦ fun α : Fin m → Fin n ↦ (hblock i α).2.2.2.2.2
    refine ⟨1 + ∑ i : Fin n, ∑ α : Fin m → Fin n, C_H i α, by
      have : 0 ≤ ∑ i : Fin n, ∑ α : Fin m → Fin n, C_H i α :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun α _ ↦ (hCH_pos i α).le
      linarith, fun t ↦ ?_⟩
    calc ‖H_tot t‖
      _ ≤ ∑ i : Fin n, ‖∑ α : Fin m → Fin n,
            normFormHomOp T Q R_m a_end b_end i α t‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ α : Fin m → Fin n,
            ‖normFormHomOp T Q R_m a_end b_end i α t‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ α : Fin m → Fin n, C_H i α :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun α _ ↦ hCH_le i α t
      _ ≤ 1 + ∑ i : Fin n, ∑ α : Fin m → Fin n, C_H i α := by linarith
  obtain ⟨B_H, hBH_pos, hBH_le⟩ := hH_bound_ex
  let h_m : ℝ → E → E := fun t y ↦ H_tot t (fun _ : Fin m ↦ y)
  have hh_cont : Continuous (Function.uncurry h_m) := continuous_multilinear_diag_uncurry hH_cont
  have hh_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (h_m t) :=
    fun t ↦ contDiff_multilinear_diag (H_tot t)
  have hh_zero : ∀ t : ℝ, h_m t 0 = 0 := fun t ↦
    (H_tot t).map_coord_zero (⟨0, by omega⟩ : Fin m) rfl
  have hh_deriv_bound : ∀ (t : ℝ) (j : ℕ) (y : E),
      ‖iteratedFDeriv ℝ j (h_m t) y‖ ≤ (m.descFactorial j : ℝ) * B_H * ‖y‖ ^ (m - j) :=
    fun t j y ↦ (norm_iteratedFDeriv_multilinear_diag_le (H_tot t) j y).trans (by
      gcongr; exact hBH_le t)
  have hh_fderiv_le : ∀ t : ℝ, ∀ y : E,
      ‖fderiv ℝ (h_m t) y‖ ≤ (m : ℝ) * B_H * ‖y‖ ^ (m - 1) := fun t y ↦ by
    have h1 := hh_deriv_bound t 1 y
    rwa [norm_iteratedFDeriv_one, Nat.descFactorial_one] at h1
  obtain ⟨C_b1, hCb1_pos, hCb1_le⟩ := normFormRadialBump_exists_iteratedFDeriv_bound (E := E) 1
  let ρ_m : ℝ := min (1 / 2) (1 / (3 * ((m : ℝ) * B_H + C_b1 * B_H + 1)))
  have hρm_pos : 0 < ρ_m := lt_min (by norm_num) (by positivity)
  have hρm_le_half : ρ_m ≤ 1 / 2 := min_le_left _ _
  have hρm_le_one : ρ_m ≤ 1 := hρm_le_half.trans (by norm_num)
  have hρm_denom_pos : 0 < 3 * ((m : ℝ) * B_H + C_b1 * B_H + 1) := by positivity
  have hρm_prod : ρ_m * ((m : ℝ) * B_H + C_b1 * B_H + 1) ≤ 1 / 3 := by
    have h2 : ρ_m ≤ 1 / (3 * ((m : ℝ) * B_H + C_b1 * B_H + 1)) := min_le_right _ _
    calc ρ_m * ((m : ℝ) * B_H + C_b1 * B_H + 1)
      _ ≤ (1 / (3 * ((m : ℝ) * B_H + C_b1 * B_H + 1))) *
            ((m : ℝ) * B_H + C_b1 * B_H + 1) := by gcongr
      _ = 1 / 3 := by field_simp
  let χ_m : E → ℝ := normFormRadialBump ρ_m hρm_pos
  have hχm_cd : ContDiff ℝ (⊤ : ℕ∞) χ_m := normFormRadialBump_contDiff hρm_pos
  let ψ_m : ℝ → E → E := fun t y ↦ χ_m y • h_m t y
  have hψm_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (ψ_m t) := fun t ↦ hχm_cd.smul (hh_cd t)
  have hψm_zero : ∀ t : ℝ, ψ_m t 0 = 0 := fun t ↦ by simp [ψ_m, hh_zero t]
  have hψm_cont : Continuous (Function.uncurry ψ_m) := by
    have h1 : Continuous (fun q : ℝ × E ↦ χ_m q.2) :=
      (hχm_cd.continuous).comp continuous_snd
    exact h1.smul hh_cont
  have hψm_fderiv_le : ∀ t : ℝ, ∀ y : E, ‖fderiv ℝ (ψ_m t) y‖ ≤ 1 / 3 := fun t y ↦ by
    by_cases hy : ρ_m < ‖y‖
    · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds hy
      have hev : ψ_m t =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [hopen] with w hw
        simp [ψ_m, χ_m, normFormRadialBump_zero_of_le_norm hρm_pos hw.le]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
    · have hy_le : ‖y‖ ≤ ρ_m := not_lt.mp hy
      have hfd := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := 1)
        hχm_cd (hh_cd t) y (by simp)
      rw [norm_iteratedFDeriv_one, Finset.sum_range_succ, Finset.sum_range_one] at hfd
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at hfd
      have hsub1 : (1 - 1 : ℕ) = 0 := by omega
      rw [hsub1, norm_iteratedFDeriv_zero] at hfd
      have hχ0 : ‖χ_m y‖ ≤ 1 := normFormRadialBump_norm_le_one hρm_pos y
      have hχ1 : ‖fderiv ℝ χ_m y‖ ≤ C_b1 * ρ_m⁻¹ := by
        simpa only [norm_iteratedFDeriv_one, pow_one] using hCb1_le ρ_m hρm_pos y
      have hm_sub : 1 ≤ m - 1 := by omega
      have hpow_m1 : ‖y‖ ^ (m - 1) ≤ ρ_m ^ (m - 1) := pow_le_pow_left₀ (norm_nonneg _) hy_le _
      have hpow_m1_le : ρ_m ^ (m - 1) ≤ ρ_m :=
        (pow_le_pow_of_le_one hρm_pos.le hρm_le_one hm_sub).trans_eq (pow_one ρ_m)
      have hpow_m : ‖y‖ ^ m ≤ ρ_m ^ m := pow_le_pow_left₀ (norm_nonneg _) hy_le _
      have hpow_m_le : ρ_m ^ m ≤ ρ_m ^ 2 :=
        pow_le_pow_of_le_one hρm_pos.le hρm_le_one hm2
      have hh0 : ‖h_m t y‖ ≤ B_H * ρ_m ^ 2 := by
        have h0 := hh_deriv_bound t 0 y
        rw [norm_iteratedFDeriv_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul,
          Nat.sub_zero] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left (hpow_m.trans hpow_m_le) hBH_pos.le)
      have hh1 : ‖fderiv ℝ (h_m t) y‖ ≤ (m : ℝ) * B_H * ρ_m :=
        (hh_fderiv_le t y).trans
          (mul_le_mul_of_nonneg_left (hpow_m1.trans hpow_m1_le) (by positivity))
      have hterm1 : ‖fderiv ℝ χ_m y‖ * ‖h_m t y‖ ≤ C_b1 * B_H * ρ_m := by
        calc ‖fderiv ℝ χ_m y‖ * ‖h_m t y‖
          _ ≤ (C_b1 * ρ_m⁻¹) * (B_H * ρ_m ^ 2) :=
              mul_le_mul hχ1 hh0 (norm_nonneg _) (by positivity)
          _ = C_b1 * B_H * ρ_m := by field_simp [hρm_pos.ne']
      have hterm2 : ‖χ_m y‖ * ‖fderiv ℝ (h_m t) y‖ ≤ (m : ℝ) * B_H * ρ_m := by
        calc ‖χ_m y‖ * ‖fderiv ℝ (h_m t) y‖
          _ ≤ 1 * ((m : ℝ) * B_H * ρ_m) := mul_le_mul hχ0 hh1 (norm_nonneg _) zero_le_one
          _ = (m : ℝ) * B_H * ρ_m := one_mul _
      calc ‖fderiv ℝ (ψ_m t) y‖
        _ ≤ ‖χ_m y‖ * ‖fderiv ℝ (h_m t) y‖ + ‖fderiv ℝ χ_m y‖ * ‖h_m t y‖ := hfd
        _ ≤ (m : ℝ) * B_H * ρ_m + C_b1 * B_H * ρ_m := add_le_add hterm2 hterm1
        _ ≤ ρ_m * ((m : ℝ) * B_H + C_b1 * B_H + 1) := by
            have : 0 ≤ ρ_m := hρm_pos.le; linarith
        _ ≤ 1 / 3 := hρm_prod
  have hψm_lip : ∀ t : ℝ, LipschitzWith (1 / 3 : ℝ≥0) (ψ_m t) := fun t ↦
    normFormNearIdInv_lipschitz ((hψm_cd t).differentiable (by simp)) (hψm_fderiv_le t)
  let Φ_m : ℝ → E → E := fun t y ↦ y + ψ_m t y
  let Φ_m_inv : ℝ → E → E := fun t z ↦ normFormNearIdInv (ψ_m t) (hψm_lip t) z
  have hΦinv_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Φ_m_inv t) := fun t ↦
    normFormNearIdInv_contDiff (n := (⊤ : ℕ∞)) (by simp) (hψm_cd t) (hψm_fderiv_le t)
  have hΦinv_cont : Continuous (Function.uncurry Φ_m_inv) :=
    normFormNearIdInv_continuous_uncurry hψm_lip hψm_cont
  have hΦinv_zero : ∀ t : ℝ, Φ_m_inv t 0 = 0 := fun t ↦
    normFormNearIdInv_zero (hψm_lip t) (hψm_zero t)
  have hΦinv_norm_le : ∀ t : ℝ, ∀ z : E, ‖Φ_m_inv t z‖ ≤ 2 * ‖z‖ := fun t z ↦
    normFormNearIdInv_norm_le_two (hψm_lip t) (hψm_zero t) z
  have hψm_deriv_bound_ex : ∃ B_ψ > 0, ∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ t : ℝ, ∀ y : E,
      ‖iteratedFDeriv ℝ i (ψ_m t) y‖ ≤ B_ψ := by
    choose Cχ hCχ_pos hCχ_le using fun i : Fin (r + 1) ↦
      normFormRadialBump_exists_iteratedFDeriv_bound (E := E) i.1
    set Bχ := 1 + ∑ i : Fin (r + 1), Cχ i * (ρ_m⁻¹) ^ i.1
    have hBχ_pos : 0 < Bχ := by
      have : 0 ≤ ∑ i : Fin (r + 1), Cχ i * (ρ_m⁻¹) ^ i.1 := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hCχ_pos i).le (pow_nonneg (inv_nonneg.mpr hρm_pos.le) _)
      linarith
    set Bh := 1 + ∑ i : Fin (r + 1), (m.descFactorial i.1 : ℝ) * B_H
    have hBh_pos : 0 < Bh := by
      have : 0 ≤ ∑ i : Fin (r + 1), (m.descFactorial i.1 : ℝ) * B_H :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) hBH_pos.le
      linarith
    refine ⟨(2 : ℝ) ^ r * Bχ * Bh + 1, by positivity, fun i _ hir t y ↦ ?_⟩
    by_cases hy : ρ_m < ‖y‖
    · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds hy
      have hev : ψ_m t =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [hopen] with w hw
        simp [ψ_m, χ_m, normFormRadialBump_zero_of_le_norm hρm_pos hw.le]
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
    · have hy_le1 : ‖y‖ ≤ 1 := (not_lt.mp hy).trans hρm_le_one
      have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := i)
        hχm_cd (hh_cd t) y (by simp)
      refine hsmul.trans ?_
      have hsum_le : (∑ k ∈ Finset.range (i + 1),
          (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ_m y‖ *
            ‖iteratedFDeriv ℝ (i - k) (h_m t) y‖) ≤ (2 : ℝ) ^ r * Bχ * Bh := by
        calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
              ‖iteratedFDeriv ℝ k χ_m y‖ * ‖iteratedFDeriv ℝ (i - k) (h_m t) y‖
          _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * Bχ * Bh := by
              gcongr with k hk
              · have hk_lt : k < r + 1 := (Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hir)
                have h1 := hCχ_le ⟨k, hk_lt⟩ ρ_m hρm_pos y
                have hs := Finset.single_le_sum
                  (f := fun j : Fin (r + 1) ↦ Cχ j * (ρ_m⁻¹) ^ j.1)
                  (fun j _ ↦
                    mul_nonneg (hCχ_pos j).le (pow_nonneg (inv_nonneg.mpr hρm_pos.le) _))
                  (Finset.mem_univ (⟨k, hk_lt⟩ : Fin (r + 1)))
                exact h1.trans (by dsimp only [Bχ]; linarith)
              · have hsub_lt : i - k < r + 1 :=
                  Nat.lt_succ_of_le ((Nat.sub_le i k).trans hir)
                have h1 := hh_deriv_bound t (i - k) y
                have hpow1 : ‖y‖ ^ (m - (i - k)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy_le1
                have h2 : (m.descFactorial (i - k) : ℝ) * B_H * ‖y‖ ^ (m - (i - k)) ≤
                    (m.descFactorial (i - k) : ℝ) * B_H := by
                  simpa using mul_le_mul_of_nonneg_left hpow1 (by positivity :
                    0 ≤ (m.descFactorial (i - k) : ℝ) * B_H)
                have hs := Finset.single_le_sum
                  (f := fun j : Fin (r + 1) ↦ (m.descFactorial j.1 : ℝ) * B_H)
                  (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) hBH_pos.le)
                  (Finset.mem_univ (⟨i - k, hsub_lt⟩ : Fin (r + 1)))
                exact (h1.trans h2).trans (by dsimp only [Bh]; linarith)
          _ = (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) * Bχ * Bh := by
              simp only [Finset.sum_mul]
          _ = (2 : ℝ) ^ i * Bχ * Bh := by
              rw [show (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i by
                exact_mod_cast Nat.sum_range_choose i]
          _ ≤ (2 : ℝ) ^ r * Bχ * Bh :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hir) hBχ_pos.le) hBh_pos.le
      linarith
  obtain ⟨B_ψ, hBψ_pos, hBψ_le⟩ := hψm_deriv_bound_ex
  obtain ⟨C_inv₀, hCinv0_pos, hCinv0_le⟩ :=
    normFormNearIdInv_exists_iteratedFDeriv_bound (E := E) r B_ψ
  let C_inv : ℝ := max C_inv₀ 1
  have hCinv_ge1 : 1 ≤ C_inv := le_max_right _ _
  have hΦinv_deriv_le : ∀ t : ℝ, ∀ j, 1 ≤ j → j ≤ r → ∀ z : E,
      ‖iteratedFDeriv ℝ j (Φ_m_inv t) z‖ ≤ C_inv ^ j := fun t j hj1 hjr z ↦ by
    have h0 := hCinv0_le ((hψm_cd t).of_le (by exact_mod_cast le_top)) (hψm_fderiv_le t)
      (fun i hi1 hir y ↦ hBψ_le i hi1 hir t y) j hj1 hjr z
    exact h0.trans ((le_max_left C_inv₀ 1).trans (le_self_pow₀ hCinv_ge1 (by omega)))
  obtain ⟨hgloc_mem, hgloc_agree, _, ⟨L_gloc, hgloc_lip⟩, _⟩ :=
    memExpCaratheodoryClass_radialCutoff (by omega : 1 ≤ r) hg hρm_pos
  let g_loc : ℝ → E → E := fun t y ↦ χ_m y • g t y
  let χ_out : E → ℝ := normFormRadialBump (ρ_m / 2) (half_pos hρm_pos)
  let g_raw : ℝ → E → E :=
    fun t y ↦ g_loc t y - R_m t (fun _ ↦ y) + fderiv ℝ (h_m t) y (g_loc t y)
  let g_new : ℝ → E → E := fun t z ↦ χ_out z • g_raw t (Φ_m_inv t z)
  have hgloc_eq_on : ∀ t y, ‖y‖ ≤ ρ_m / 2 → g_loc t y = g t y := fun t y hy ↦ by
    simp [g_loc, χ_m, normFormRadialBump_one_of_mem_closedBall hρm_pos
      (mem_closedBall_zero_iff.mpr hy)]
  obtain ⟨hgnew_mem, hgnew_jet, L_new, hgnew_lip⟩ := normalForm_step_gnew_mem hm2 hmr hg hMg_pos
    hMg_bound hg_jet hgloc_mem hgloc_lip hR_meas hR_bound hR_symm (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    hH_cont hBH_pos hh_deriv_bound hρm_pos hρm_le_one hgloc_eq_on
    (fun t ↦ differentiable_id.add ((hψm_cd t).differentiable (by simp)))
    (fun t ↦ by simp [hψm_zero t])
    (fun t ↦ (hΦinv_cd t).of_le (by exact_mod_cast le_top))
    hΦinv_cont hΦinv_zero hΦinv_norm_le
    (fun t y ↦ normFormNearIdInv_apply_add (hψm_lip t) y) hCinv_ge1 hΦinv_deriv_le
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hgnew_meas : ∀ z : E, AEStronglyMeasurable (fun t ↦ g_new t z) volume :=
    hgnew_mem.isCaratheodoryContDiff.aestronglyMeasurable
  have hgnew_0_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ g_new t 0) volume a b := fun a b ↦ by
    rw [show (fun t : ℝ ↦ g_new t 0) = fun _ ↦ (0 : E) from funext hgnew_mem.apply_zero]
    exact intervalIntegrable_const
  obtain ⟨U_new, hUnew⟩ := exists_isMildCaratheodoryFlow_of_lipschitz hT hgnew_meas hgnew_lip
    hgnew_0_int
  refine ⟨g_new, L_new, U_new, hgnew_mem, hgnew_jet, hgnew_lip, hUnew, fun ℓ ↦ ?_⟩
  let p := ρ_m / 2
  let p' := ρ_m / 4
  let r₀ := ρ_m / 6
  let r' := ρ_m / 8
  have hp : 0 < p := by dsimp only [p]; positivity
  have hp' : 0 < p' := by dsimp only [p']; positivity
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀p : r₀ < p := by dsimp only [r₀, p]; linarith
  have hr' : 0 < r' := by dsimp only [r']; positivity
  have hr'p' : r' < p' := by dsimp only [r', p']; linarith
  have hΦ_lip : ∀ t : ℝ, ∀ y : E, ‖ψ_m t y‖ ≤ (1 / 3 : ℝ) * ‖y‖ := fun t y ↦ by
    simpa [dist_eq_norm, hψm_zero t] using (hψm_lip t).dist_le_mul y 0
  have hΦ_norm : ∀ t : ℝ, ∀ y : E, ‖Φ_m t y‖ ≤ (4 / 3 : ℝ) * ‖y‖ := fun t y ↦ by
    calc ‖Φ_m t y‖ = ‖y + ψ_m t y‖ := rfl
      _ ≤ ‖y‖ + ‖ψ_m t y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + (1 / 3 : ℝ) * ‖y‖ := by gcongr; exact hΦ_lip t y
      _ = (4 / 3 : ℝ) * ‖y‖ := by ring
  have hΦ_cont : Continuous (Function.uncurry Φ_m) := continuous_snd.add hψm_cont
  have hΦ_eq_hm : ∀ t y, ‖y‖ ≤ ρ_m / 2 → Φ_m t y = y + h_m t y := fun t y hy ↦ by
    simp [Φ_m, ψ_m, χ_m, normFormRadialBump_one_of_mem_closedBall hρm_pos
      (mem_closedBall_zero_iff.mpr hy)]
  have hgnew_eq_on_fwd : ∀ t u, ‖u‖ ≤ ρ_m / 2 → ‖Φ_m t u‖ ≤ ρ_m / 4 →
      g_new t (Φ_m t u) = g t u - R_m t (fun _ : Fin m ↦ u) + fderiv ℝ (h_m t) u (g t u) :=
    fun t u hu hz ↦ by
      have hχo1 : χ_out (Φ_m t u) = 1 := normFormRadialBump_one_of_mem_closedBall
        (half_pos hρm_pos) (mem_closedBall_zero_iff.mpr (by
          rwa [div_div, show (2 * 2 : ℝ) = 4 by norm_num]))
      have hinv_u : Φ_m_inv t (Φ_m t u) = u := normFormNearIdInv_apply_add (hψm_lip t) u
      simp [g_new, hχo1, hinv_u, g_raw, hgloc_eq_on t u hu]
  have hy_add_hm : ∀ t z, ‖Φ_m_inv t z‖ ≤ ρ_m / 2 → Φ_m_inv t z + h_m t (Φ_m_inv t z) = z :=
    fun t z hy ↦ by
      have h1 := normFormNearIdInv_add_apply (hψm_lip t) z
      have hχ1 : χ_m (Φ_m_inv t z) = 1 :=
        normFormRadialBump_one_of_mem_closedBall hρm_pos (mem_closedBall_zero_iff.mpr hy)
      change Φ_m_inv t z + χ_m (Φ_m_inv t z) • h_m t (Φ_m_inv t z) = z at h1
      rwa [hχ1, one_smul] at h1
  have hgnew_eq_on_bwd : ∀ t z, ‖z‖ ≤ ρ_m / 4 → ‖Φ_m_inv t z‖ ≤ ρ_m / 2 →
      g_new t z = g t (Φ_m_inv t z) - R_m t (fun _ : Fin m ↦ Φ_m_inv t z) +
        fderiv ℝ (h_m t) (Φ_m_inv t z) (g t (Φ_m_inv t z)) := fun t z hz hy ↦ by
    have hχo1 : χ_out z = 1 := normFormRadialBump_one_of_mem_closedBall
      (half_pos hρm_pos) (mem_closedBall_zero_iff.mpr (by
        rwa [div_div, show (2 * 2 : ℝ) = 4 by norm_num]))
    simp [g_new, hχo1, g_raw, hgloc_eq_on t (Φ_m_inv t z) hy]
  have hg_0_int : ∀ a b : ℝ, IntervalIntegrable (fun τ ↦ g τ 0) volume a b := fun a b ↦ by
    rw [show (fun τ : ℝ ↦ g τ 0) = fun _ ↦ (0 : E) from funext hg.apply_zero]
    exact intervalIntegrable_const
  refine ⟨p, p', r₀, r', Φ_m, Φ_m_inv, hp, hp', hr₀, hr₀p, hr', hr'p',
    hΦ_cont.continuousOn, hΦinv_cont.continuousOn,
    fun t ↦ by dsimp only [Φ_m]; simp [hψm_zero t], hΦinv_zero,
    fun t x hx ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      have := hΦ_norm t x
      dsimp only [r₀, p'] at hx ⊢; linarith,
    fun t z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      have := hΦinv_norm_le t z
      dsimp only [r', p] at hz ⊢; linarith,
    fun t ↦ (contDiff_id.add ((hψm_cd t).of_le (by exact_mod_cast le_top))).contDiffOn,
    fun t ↦ ((hΦinv_cd t).of_le (by exact_mod_cast le_top)).contDiffOn,
    fun t z _ _ ↦ normFormNearIdInv_add_apply (hψm_lip t) z,
    fun t y _ _ ↦ normFormNearIdInv_apply_add (hψm_lip t) y,
    fun t s x _ htube ↦ normalForm_step_fwd_conj hT hW_ac hW_deriv hK_eq_R hH_eq_W
      (fun _ _ ↦ rfl) hΦ_cont hΦ_norm hΦ_eq_hm hgnew_eq_on_fwd hgnew_meas hgnew_lip hgnew_0_int
      hUg hUnew t s x htube,
    fun t s x _ htube ↦ normalForm_step_bwd_conj hm2 hT hW_ac hW_deriv hK_eq_R hH_eq_W
      (fun _ _ ↦ rfl) hBH_pos hCb1_pos hρm_pos hρm_le_one hρm_prod hh_fderiv_le hΦinv_cont
      hΦinv_norm_le hy_add_hm hgnew_eq_on_bwd hg_meas hg_lip hg_0_int hUg hUnew t s x htube,
    fun ε hε ↦ ⟨(3 / 4 : ℝ) * ε, by positivity, fun t x _ hx ↦ by
      calc ‖Φ_m t x‖ ≤ (4 / 3 : ℝ) * ‖x‖ := hΦ_norm t x
        _ < (4 / 3 : ℝ) * ((3 / 4 : ℝ) * ε) := by gcongr
        _ = ε := by ring⟩,
    fun ε hε ↦ ⟨ε / 2, by positivity, fun t z _ hz ↦ by
      calc ‖Φ_m_inv t z‖ ≤ 2 * ‖z‖ := hΦinv_norm_le t z
        _ < 2 * (ε / 2) := by gcongr
        _ = ε := by ring⟩⟩

end NormalFormStepSection

end Dynamics
