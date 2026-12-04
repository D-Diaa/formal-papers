/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelPhase
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDiss
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelBound

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Uniform Velocity-Moment Propagation and Time-Uniform `L^2` Envelopes

1. Integral Gronwall inequality `gronwall_integral_exp_le` and fixed-`v` torus transport
   cancellation `integral_torus_transportOp_mul_self_eq_zero`.
2. Uniform-in-`K` weighted `velTruncPhaseNormSq` energy propagation and monotone convergence to
   fourth-order velocity moments `(1 + ‖v‖) ^ 4 * (∂^{α,β} h) ^ 2`.
3. Time-uniform `L^2(ℝ^d)` dominating envelopes `M(v)` via FTC on `(1 + ‖v‖) ^ 2 ∫_x φ ^ 2`
   and assembly of `IsGuoApproxPdeSolOn`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section VelMomHelpers

lemma gronwall_integral_exp_le {T A C₀ M : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (_hM : 0 ≤ M) {E : ℝ → ℝ} (hE_int : IntervalIntegrable E volume 0 T)
    (hE_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E t ∧ E t ≤ M)
    (hE_gron : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ C₀ + A * ∫ s in (0 : ℝ)..t, E s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ C₀ * Real.exp (A * t) := by
  by_cases hA0 : A = 0
  · subst hA0
    intro t ht
    have h0 := hE_gron t ht
    rw [zero_mul, add_zero] at h0
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0
  have hind : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      E t ≤ C₀ * (∑ k ∈ Finset.range n, (A * t) ^ k / (k.factorial : ℝ)) +
        M * ((A * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, zero_add]
      exact (hE_bd t ht).2
    | succ n ih =>
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have h_sub : IntervalIntegrable E volume 0 t := by
        refine hE_int.mono_set ?_
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right ht.2
      have hterm_cont : ∀ k : ℕ, Continuous (fun s : ℝ ↦
          C₀ * ((A * s) ^ k / (k.factorial : ℝ))) := fun k ↦
        continuous_const.mul (((continuous_const.mul continuous_id).pow k).div_const _)
      have hpow_int : ∀ k : ℕ, (∫ s in (0 : ℝ)..t, (A * s) ^ k / (k.factorial : ℝ)) =
          (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ)) := fun k ↦ by
        have h1 : (∫ s in (0 : ℝ)..t, (A * s) ^ k / (k.factorial : ℝ)) =
            (A ^ k / (k.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, s ^ k := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [mul_pow]; ring
        rw [h1, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
        push_cast
        field_simp [hA0]
        rw [mul_pow]; ring
      have hsum_prop : ∀ m : ℕ, Continuous (fun s : ℝ ↦
            ∑ k ∈ Finset.range m, (A * s) ^ k / (k.factorial : ℝ)) ∧
          (∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, (A * s) ^ k / (k.factorial : ℝ)) =
            ∑ k ∈ Finset.range m, (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ)) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact ⟨continuous_const, intervalIntegral.integral_zero⟩
        | succ m ihm =>
          have hadd_fn : (fun s : ℝ ↦
              ∑ k ∈ Finset.range (m + 1), (A * s) ^ k / (k.factorial : ℝ)) =
              fun s ↦ (∑ k ∈ Finset.range m, (A * s) ^ k / (k.factorial : ℝ)) +
                (A * s) ^ m / (m.factorial : ℝ) := by
            ext s; exact Finset.sum_range_succ _ m
          have hm_cont : Continuous (fun s : ℝ ↦ (A * s) ^ m / (m.factorial : ℝ)) :=
            ((continuous_const.mul continuous_id).pow m).div_const _
          rw [hadd_fn]
          refine ⟨ihm.1.add hm_cont, ?_⟩
          rw [intervalIntegral.integral_add (ihm.1.intervalIntegrable 0 t)
            (hm_cont.intervalIntegrable 0 t), ihm.2, hpow_int m, Finset.sum_range_succ]
      have hsum_int : IntervalIntegrable (fun s : ℝ ↦
          C₀ * ∑ k ∈ Finset.range n, (A * s) ^ k / (k.factorial : ℝ)) volume 0 t :=
        (continuous_const.mul (hsum_prop n).1).intervalIntegrable 0 t
      have hrem_int : IntervalIntegrable (fun s : ℝ ↦
          M * ((A * s) ^ n / (n.factorial : ℝ))) volume 0 t :=
        (continuous_const.mul
          (((continuous_const.mul continuous_id).pow n).div_const _)).intervalIntegrable 0 t
      have h_rhs_int : IntervalIntegrable (fun s : ℝ ↦
          C₀ * (∑ k ∈ Finset.range n, (A * s) ^ k / (k.factorial : ℝ)) +
            M * ((A * s) ^ n / (n.factorial : ℝ))) volume 0 t :=
        hsum_int.add hrem_int
      have hmono : (∫ s in (0 : ℝ)..t, E s) ≤ ∫ s in (0 : ℝ)..t,
          (C₀ * (∑ k ∈ Finset.range n, (A * s) ^ k / (k.factorial : ℝ)) +
            M * ((A * s) ^ n / (n.factorial : ℝ))) :=
        intervalIntegral.integral_mono_on ht0 h_sub h_rhs_int
          fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint_eval : (∫ s in (0 : ℝ)..t,
          (C₀ * (∑ k ∈ Finset.range n, (A * s) ^ k / (k.factorial : ℝ)) +
            M * ((A * s) ^ n / (n.factorial : ℝ)))) =
          C₀ * (∑ k ∈ Finset.range n,
            (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))) +
          M * ((A * t) ^ (n + 1) / (A * ((n + 1).factorial : ℝ))) := by
        rw [intervalIntegral.integral_add hsum_int hrem_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          (hsum_prop n).2, hpow_int n]
      have hA_cancel : ∀ k : ℕ,
          A * ((A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))) =
            (A * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k ↦ by
        field_simp [hA0]
      have hstep1 : E t ≤ C₀ + A * (C₀ * (∑ k ∈ Finset.range n,
            (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))) +
          M * ((A * t) ^ (n + 1) / (A * ((n + 1).factorial : ℝ)))) := by
        calc E t ≤ C₀ + A * ∫ s in (0 : ℝ)..t, E s := hE_gron t ht
          _ ≤ C₀ + A * ∫ s in (0 : ℝ)..t,
              (C₀ * (∑ k ∈ Finset.range n, (A * s) ^ k / (k.factorial : ℝ)) +
                M * ((A * s) ^ n / (n.factorial : ℝ))) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hmono hA) C₀
          _ = C₀ + A * (C₀ * (∑ k ∈ Finset.range n,
                (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))) +
              M * ((A * t) ^ (n + 1) / (A * ((n + 1).factorial : ℝ)))) := by
              rw [hint_eval]
      have hstep2 : C₀ + A * (C₀ * (∑ k ∈ Finset.range n,
            (A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))) +
          M * ((A * t) ^ (n + 1) / (A * ((n + 1).factorial : ℝ)))) =
          C₀ * (∑ k ∈ Finset.range (n + 1), (A * t) ^ k / (k.factorial : ℝ)) +
            M * ((A * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        have hsum_c : (∑ k ∈ Finset.range n,
            A * (C₀ * ((A * t) ^ (k + 1) / (A * ((k + 1).factorial : ℝ))))) =
            ∑ k ∈ Finset.range n, C₀ * ((A * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_left_comm, hA_cancel k]
        rw [hsum_c, ← Finset.mul_sum, ← mul_assoc A M, mul_comm A M, mul_assoc M A, hA_cancel n]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        ring
      exact hstep1.trans_eq hstep2
  intro t ht
  have hbound : ∀ n : ℕ, E t ≤ C₀ * Real.exp (A * t) +
      M * ((A * t) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hsum_le : ∑ k ∈ Finset.range n, (A * t) ^ k / (k.factorial : ℝ) ≤
        Real.exp (A * t) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hA ht.1) n
    have h1 := hind n t ht
    have h2 : C₀ * (∑ k ∈ Finset.range n, (A * t) ^ k / (k.factorial : ℝ)) ≤
        C₀ * Real.exp (A * t) := mul_le_mul_of_nonneg_left hsum_le hC₀
    linarith
  have htend : Tendsto (fun n : ℕ ↦ C₀ * Real.exp (A * t) +
      M * ((A * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 (C₀ * Real.exp (A * t))) := by
    have h0 := (Real.summable_pow_div_factorial (A * t)).tendsto_atTop_zero.const_mul M
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (.of_forall hbound)

end VelMomHelpers

section VelMomPropagation

lemma isDuhamelForcing_guoPdeRhs {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ) {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (h s) x v| ≤ C) :
    IsDuhamelForcing d T (fun s ↦ guoPdeRhs d γ b θ (h s)) := by
  have htr : IsDuhamelForcing d T (fun s ↦ -transportOp (h s)) :=
    (isDuhamelForcing_transportOp hh).neg
  have hnu : IsDuhamelForcing d T (fun s x v ↦ guoCollisionFreq d γ b v * h s x v) :=
    hh.velFun_mul (contDiff_guoCollisionFreq hγ₀ hγ₁ b)
  have hK : IsDuhamelForcing d T (fun s x v ↦ guoLinearK d γ b (h s x) v) :=
    isDuhamelForcing_guoLinearK hd hγ₀ hγ₁ hb hh hh_fin hh_bd
  have hG : IsDuhamelForcing d T (fun s x v ↦ guoGammaWith d γ b θ (h s x) (h s x) v) :=
    isDuhamelForcing_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd hh hh hh_bd hh_bd
  have heq : (fun s ↦ guoPdeRhs d γ b θ (h s)) =
      fun s x v ↦ -transportOp (h s) x v -
        (guoCollisionFreq d γ b v * h s x v - guoLinearK d γ b (h s x) v) +
        guoGammaWith d γ b θ (h s x) (h s x) v := by
    ext s x v
    have hKeq := guoLinearK_eq_nu_mul_sub_L d γ b (h s x) v
    rw [guoPdeRhs_apply]
    linarith
  rw [heq]
  exact (htr.sub (hnu.sub hK)).add hG

private lemma velRadCutoff_joint_bound {d : ℕ} {T L : ℝ} (hL : 0 < L)
    {G : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_joint : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1.1 p.2))
    (hG_supp : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ q, 2 * L < ‖q.2‖ → G s q = 0) :
    ∃ bound : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable bound (volume.prod volume) ∧
      ∀ q, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖G s q‖ ≤ bound q := by
  have hIcc_cpt : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hK_cpt : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) T)) ×ˢ
      ((Set.univ : Set (UnitAddTorus (Fin d))) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * L))) :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall 0 (2 * L)))
  obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hG_joint.continuousOn
  refine ⟨fun q ↦ max B 0 * velRadCutoff (2 * L) q.2, ?_, fun q s hs ↦ ?_⟩
  · exact integrable_of_vanish_outside_ball
      (F := fun _ v ↦ max B 0 * velRadCutoff (2 * L) v) (R0 := 2 * (2 * L))
      (continuous_const.mul ((contDiff_velRadCutoff (2 * L)).continuous.comp continuous_snd))
      fun _ v hv ↦ by simp [velRadCutoff_eq_zero (by positivity) hv.le]
  · by_cases hle : ‖q.2‖ ≤ 2 * L
    · have hq_mem : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * L) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle
      have h1 : ‖G s q‖ ≤ max B 0 :=
        (hB (⟨s, hs⟩, q) ⟨Set.mem_univ _, Set.mem_univ _, hq_mem⟩).trans (le_max_left B 0)
      simpa only [velRadCutoff_eq_one (by positivity : 0 < 2 * L) hle, mul_one] using h1
    · have h0 : ‖G s q‖ = 0 := by simp [hG_supp s hs q (not_le.mp hle)]
      rw [h0]
      exact mul_nonneg (le_max_right B 0) (velRadCutoff_nonneg _)

private lemma hasDerivWithinAt_velRadCutoff_velTruncWeight_sq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} (_hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (h s) x v| ≤ C)
    (hh_deriv : ∀ α β : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h s) x v)
        (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) x v) (Set.Icc (0 : ℝ) T) t)
    {L K : ℝ} (hL : 0 < L) (_hK : 1 ≤ K) (α β : Fin d → ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ velRadCutoff L v * velTruncWeight K v
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (W q.2) ^ 2 * phasePartialDeriv α β (h t) q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) q.1 q.2) (volume.prod volume) ∧
    HasDerivWithinAt
      (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (W q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2)
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        2 * (W q.2) ^ 2 * phasePartialDeriv α β (h t) q.1 q.2 *
          phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) q.1 q.2)
      (Set.Icc (0 : ℝ) T) t := by
  intro W
  have hrhs_df : IsDuhamelForcing d T (fun s ↦ guoPdeRhs d γ b θ (h s)) :=
    isDuhamelForcing_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd hh hh_fin hh_bd
  have hW_cont : Continuous W :=
    (contDiff_velRadCutoff L).continuous.mul (continuous_velTruncWeight K)
  have hW_supp : ∀ v : EuclideanSpace ℝ (Fin d), 2 * L < ‖v‖ → W v = 0 := fun v hv ↦ by
    simp [W, velRadCutoff_eq_zero hL hv.le]
  let F : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s q ↦
    (W q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  let F' : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s q ↦
    2 * (W q.2) ^ 2 * phasePartialDeriv α β (h s) q.1 q.2 *
      phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2
  have hF_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (F s) := fun s hs ↦ by
    have hsm : IsPhaseSmooth d 0 (phasePartialDeriv α β (h s)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β (hh.smooth s hs).of_infty
    exact ((hW_cont.comp continuous_snd).mul hsm.continuous).pow 2
  have hF'_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (F' s) := fun s hs ↦ by
    have h1 : IsPhaseSmooth d 0 (phasePartialDeriv α β (h s)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β (hh.smooth s hs).of_infty
    have h2 : IsPhaseSmooth d 0 (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s))) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β (hrhs_df.smooth s hs).of_infty
    exact (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd)).mul h1.continuous).mul
      h2.continuous)
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (F s) (volume.prod volume) := fun s hs ↦
    integrable_of_vanish_outside_ball (F := fun x v ↦ F s (x, v)) (R0 := 2 * L)
      (hF_cont s hs) fun x v hv ↦ by dsimp [F]; rw [hW_supp v hv]; ring
  have hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F s) (volume.prod volume) :=
    fun s hs ↦ (hF_int s hs).aestronglyMeasurable
  have hF'_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F' s) (volume.prod volume) :=
    fun s hs ↦ (hF'_cont s hs).aestronglyMeasurable
  have hF'_joint : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F' p.1.1 p.2) :=
    (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd.snd)).mul
      (hh.cont_deriv α β)).mul (hrhs_df.cont_deriv α β))
  obtain ⟨bound, hbound_int, hbound_pt⟩ :=
    velRadCutoff_joint_bound hL hF'_joint fun s _ q hq ↦ by simp [F', hW_supp q.2 hq]
  have hbound : ∀ᵐ q ∂(volume.prod volume),
      ∀ s ∈ Set.Icc (0 : ℝ) T, ‖F' s q‖ ≤ bound q :=
    .of_forall hbound_pt
  have hderiv : ∀ᵐ q ∂(volume.prod volume), ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ F u q) (F' s q) (Set.Icc (0 : ℝ) T) s := by
    refine .of_forall fun q s hs ↦ ?_
    have hm := (hh_deriv α β s hs q.1 q.2).const_mul (W q.2)
    have hmul := hm.mul hm
    refine (hmul.congr_of_eventuallyEq (.of_forall fun u ↦ by dsimp [F]; ring)
      (by dsimp [F]; ring)).congr_deriv ?_
    dsimp [F']; ring
  exact hasDerivWithinAt_integral_of_dominated_icc hF_meas hF_int hF'_meas hderiv
    bound hbound_int hbound ht

private lemma integral_velRadCutoff_velTruncWeight_sq_sub_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (h s) x v| ≤ C)
    (hh_deriv : ∀ α β : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h s) x v)
        (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) x v) (Set.Icc (0 : ℝ) T) t)
    {L K : ℝ} (hL : 0 < L) (hK : 1 ≤ K) (α β : Fin d → ℕ) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ velRadCutoff L v * velTruncWeight K v
    let E' : ℝ → ℝ := fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (W q.2) ^ 2 * phasePartialDeriv α β (h s) q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2
    ContinuousOn E' (Set.Icc (0 : ℝ) T) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (W q.2 * phasePartialDeriv α β (h t) q.1 q.2) ^ 2) -
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (W q.2 * phasePartialDeriv α β (h 0) q.1 q.2) ^ 2) =
        ∫ s in (0 : ℝ)..t, E' s := by
  intro W E'
  have hrhs_df : IsDuhamelForcing d T (fun s ↦ guoPdeRhs d γ b θ (h s)) :=
    isDuhamelForcing_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd hh hh_fin hh_bd
  have hW_cont : Continuous W :=
    (contDiff_velRadCutoff L).continuous.mul (continuous_velTruncWeight K)
  have hW_supp : ∀ v : EuclideanSpace ℝ (Fin d), 2 * L < ‖v‖ → W v = 0 := fun v hv ↦ by
    simp [W, velRadCutoff_eq_zero hL hv.le]
  let F' : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s q ↦
    2 * (W q.2) ^ 2 * phasePartialDeriv α β (h s) q.1 q.2 *
      phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2
  have hF'_joint : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F' p.1.1 p.2) :=
    (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd.snd)).mul
      (hh.cont_deriv α β)).mul (hrhs_df.cont_deriv α β))
  obtain ⟨bound, hbound_int, hbound_pt⟩ :=
    velRadCutoff_joint_bound hL hF'_joint fun s _ q hq ↦ by simp [F', hW_supp q.2 hq]
  have hE'_cont : ContinuousOn E' (Set.Icc (0 : ℝ) T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (μ := volume.prod volume)
      (F := fun (s : Set.Icc (0 : ℝ) T) q ↦ F' s.1 q) (bound := bound) ?_ ?_ hbound_int ?_
    · intro s
      have h1 : IsPhaseSmooth d 0 (phasePartialDeriv α β (h s.1)) :=
        IsPhaseSmooth.phasePartialDeriv_smooth α β (hh.smooth s.1 s.2).of_infty
      have h2 : IsPhaseSmooth d 0 (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s.1))) :=
        IsPhaseSmooth.phasePartialDeriv_smooth α β (hrhs_df.smooth s.1 s.2).of_infty
      exact (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd)).mul
        h1.continuous).mul h2.continuous).aestronglyMeasurable
    · exact fun s ↦ .of_forall fun q ↦ hbound_pt q s.1 s.2
    · refine .of_forall fun q ↦ ?_
      have h1 : Continuous (fun s : Set.Icc (0 : ℝ) T ↦
          phasePartialDeriv α β (h s.1) q.1 q.2) :=
        (hh.cont_deriv α β).comp
          (g := fun p : Set.Icc (0 : ℝ) T ×
              (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            phasePartialDeriv α β (h p.1.1) p.2.1 p.2.2)
          (f := fun s : Set.Icc (0 : ℝ) T ↦ (s, q))
          (continuous_id.prodMk (continuous_const (y := q)))
      have h2 : Continuous (fun s : Set.Icc (0 : ℝ) T ↦
          phasePartialDeriv α β (guoPdeRhs d γ b θ (h s.1)) q.1 q.2) :=
        (hrhs_df.cont_deriv α β).comp
          (g := fun p : Set.Icc (0 : ℝ) T ×
              (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            phasePartialDeriv α β (guoPdeRhs d γ b θ (h p.1.1)) p.2.1 p.2.2)
          (f := fun s : Set.Icc (0 : ℝ) T ↦ (s, q))
          (continuous_id.prodMk (continuous_const (y := q)))
      exact (continuous_const.mul h1).mul h2
  refine ⟨hE'_cont, fun t ht ↦ ?_⟩
  let E : ℝ → ℝ := fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    (W q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt E (E' s) (Set.Icc (0 : ℝ) T) s :=
    fun s hs ↦ (hasDerivWithinAt_velRadCutoff_velTruncWeight_sq hd hγ₀ hγ₁ hb hθ_m hθ_bd
      hT hh hh_fin hh_bd hh_deriv hL hK α β hs).2
  have hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) t) := fun s hs ↦
    (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Set.Icc_subset_Icc_right ht.2)
  have hE_diff : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt E (E' s) s := fun s hs ↦
    (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hE'_ii : IntervalIntegrable E' volume 0 t :=
    (hE'_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hE_cont hE_diff hE'_ii).symm

private lemma continuousOn_velRadCutoff_mul_sq {d : ℕ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : Continuous w)
    {L K : ℝ} (hL : 0 < L) (α β : Fin d → ℕ) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ velRadCutoff L v * velTruncWeight K v
    ContinuousOn (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      w q.2 * (W q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2) (Set.Icc (0 : ℝ) T) := by
  intro W
  have hW_cont : Continuous W :=
    (contDiff_velRadCutoff L).continuous.mul (continuous_velTruncWeight K)
  have hW_supp : ∀ v : EuclideanSpace ℝ (Fin d), 2 * L < ‖v‖ → W v = 0 := fun v hv ↦ by
    simp [W, velRadCutoff_eq_zero hL hv.le]
  let F : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun s q ↦
    w q.2 * (W q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  have hF_joint : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F p.1.1 p.2) :=
    (hw_cont.comp continuous_snd.snd).mul
      (((hW_cont.comp continuous_snd.snd).mul (hh.cont_deriv α β)).pow 2)
  obtain ⟨bound, hbound_int, hbound_pt⟩ :=
    velRadCutoff_joint_bound hL hF_joint fun s _ q hq ↦ by simp [F, hW_supp q.2 hq]
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (μ := volume.prod volume)
    (F := fun (s : Set.Icc (0 : ℝ) T) q ↦ F s.1 q) (bound := bound) ?_ ?_ hbound_int ?_
  · intro s
    have h1 : IsPhaseSmooth d 0 (phasePartialDeriv α β (h s.1)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β (hh.smooth s.1 s.2).of_infty
    exact ((hw_cont.comp continuous_snd).mul
      (((hW_cont.comp continuous_snd).mul h1.continuous).pow 2)).aestronglyMeasurable
  · exact fun s ↦ .of_forall fun q ↦ hbound_pt q s.1 s.2
  · refine .of_forall fun q ↦ ?_
    have h1 : Continuous (fun s : Set.Icc (0 : ℝ) T ↦
        phasePartialDeriv α β (h s.1) q.1 q.2) :=
      (hh.cont_deriv α β).comp
        (g := fun p : Set.Icc (0 : ℝ) T ×
            (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (h p.1.1) p.2.1 p.2.2)
        (f := fun s : Set.Icc (0 : ℝ) T ↦ (s, q))
        (continuous_id.prodMk (continuous_const (y := q)))
    exact continuous_const.mul ((continuous_const.mul h1).pow 2)

private lemma tendsto_velRadCutoff_mul_sq {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ v, 0 ≤ w v) (hw_cont : Continuous w)
    {K : ℝ} (_hK : 1 ≤ K) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H)
    {α β : Fin d → ℕ}
    (hdom : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w q.2 * (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        w q.2 * (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
          phasePartialDeriv α β H q.1 q.2) ^ 2)
      atTop (𝓝 (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        w q.2 * (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2)) := by
  have hφ_c : Continuous (Function.uncurry (phasePartialDeriv α β H)) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β hH_sm.of_infty).continuous
  refine tendsto_integral_of_dominated_convergence
    (fun q ↦ w q.2 * (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2)
    ?_ hdom ?_ ?_
  · intro n
    have hW_c : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2) :=
      ((contDiff_velRadCutoff (n + 1 : ℝ)).continuous.mul
        (continuous_velTruncWeight K)).comp continuous_snd
    exact ((hw_cont.comp continuous_snd).mul
      ((hW_c.mul hφ_c).pow 2)).aestronglyMeasurable
  · intro n
    refine .of_forall fun q ↦ ?_
    have hrc_nn : 0 ≤ velRadCutoff (n + 1 : ℝ) q.2 := velRadCutoff_nonneg q.2
    have hrc_le : velRadCutoff (n + 1 : ℝ) q.2 ≤ 1 := velRadCutoff_le_one q.2
    have hsq_nn : 0 ≤ (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
        phasePartialDeriv α β H q.1 q.2) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn q.2) hsq_nn)]
    have hfac : (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
          phasePartialDeriv α β H q.1 q.2) ^ 2 =
        (velRadCutoff (n + 1 : ℝ) q.2) ^ 2 *
          (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2 := by ring
    rw [hfac]
    have hle1 : (velRadCutoff (n + 1 : ℝ) q.2) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hrc_nn hrc_le 2
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) hle1) (hw_nn q.2)
  · refine .of_forall fun q ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖q.2‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle : ‖q.2‖ ≤ (n + 1 : ℝ) := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    dsimp only
    rw [velRadCutoff_eq_one (by positivity) hle, one_mul]

private lemma velTruncWeight_mul_sq_le_pow4 {d : ℕ} {K : ℝ} (hK_nn : 0 ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (velTruncWeight K v * y) ^ 2 ≤ K ^ 4 * y ^ 2 := by
  have hw := velTruncWeight_le_sq hK_nn v
  have hwnn := velTruncWeight_nonneg K v
  have hsq : (velTruncWeight K v) ^ 2 ≤ K ^ 4 := by
    calc (velTruncWeight K v) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ hwnn hw 2
      _ = K ^ 4 := by ring
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg y)

private lemma integrable_velTrunc_nu_sq_fixed {d : ℕ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    {K : ℝ} (hK : 1 ≤ K) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) {α β : Fin d → ℕ}
    (hnu_p : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume))
    (hν_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ guoCollisionFreq d γ b v) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume) := by
  have hK_nn : 0 ≤ K := by linarith
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hφ_cont : Continuous (Function.uncurry (phasePartialDeriv α β H)) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β hH_sm.of_infty).continuous
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume) :=
    ((hν_cont.comp continuous_snd).mul
      ((((continuous_velTruncWeight K).comp continuous_snd).mul
        hφ_cont).pow 2)).aestronglyMeasurable
  refine (hnu_p.const_mul (K ^ 4)).mono' hm (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
  calc guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2
      ≤ guoCollisionFreq d γ b q.2 *
          (K ^ 4 * (phasePartialDeriv α β H q.1 q.2) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (velTruncWeight_mul_sq_le_pow4 hK_nn q.2 _) (hν_nn q.2)
    _ = K ^ 4 * (guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv α β H q.1 q.2) ^ 2) := by ring

private lemma intervalIntegrable_velTrunc_sq_and_nu {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_nu_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s))
    (hh_nu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    {C_HM : ℝ} (_hCHM : 0 ≤ C_HM)
    (hh_hm : ∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM)
    {K : ℝ} (hK : 1 ≤ K) :
    (∀ p ∈ phaseMultiIndices d M,
      IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) volume 0 T) ∧
    IntervalIntegrable (fun s ↦ velTruncPhaseNormSq d M K (h s)) volume 0 T ∧
    (∀ p ∈ phaseMultiIndices d M,
      IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        volume 0 T) := by
  have hK_nn : 0 ≤ K := by linarith
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v :=
    guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hI_sq_ioc : ∀ p ∈ phaseMultiIndices d M,
      IntegrableOn (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        (Set.Ioc 0 T) volume := by
    intro p hp
    have hp_ord := mem_phaseMultiIndices.mp hp
    let fn : ℕ → ℝ → ℝ := fun n s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
          phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
    have hfn_cont : ∀ n, ContinuousOn (fn n) (Set.Icc 0 T) := fun n ↦ by
      have hc := continuousOn_velRadCutoff_mul_sq hh (continuous_const (y := (1 : ℝ)))
        (by positivity : 0 < (n + 1 : ℝ)) (K := K) p.1 p.2
      simpa only [one_mul] using hc
    have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) (volume.restrict (Set.Ioc 0 T)) :=
      fun n ↦ ((hfn_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        Tendsto (fun n ↦ fn n s) atTop
          (𝓝 (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hdom : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ) * (velTruncWeight K q.2 *
            phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) (volume.prod volume) :=
        (integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
          (hh.smooth s hsIcc) (hh_fin s hsIcc) hp_ord).const_mul (1 : ℝ)
      have ht := tendsto_velRadCutoff_mul_sq (fun _ ↦ zero_le_one)
        continuous_const hK (hh.smooth s hsIcc) hdom
      simpa only [one_mul] using ht
    have haes := aestronglyMeasurable_of_tendsto_ae atTop hfn_meas hlim
    refine (integrableOn_const (C := K ^ 4 * C_HM) (hs := measure_Ioc_lt_top.ne)).mono'
      haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hint_w := integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
      (hh.smooth s hsIcc) (hh_fin s hsIcc) hp_ord
    have hint_0 := integrable_sq_phasePartialDeriv_of_enorm (hh.smooth s hsIcc).of_infty
      (hh_fin s hsIcc M) hp_ord
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hmono := integral_mono hint_w (hint_0.const_mul (K ^ 4))
      (fun q ↦ velTruncWeight_mul_sq_le_pow4 hK_nn q.2 _)
    rw [integral_const_mul] at hmono
    have hle_p : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤ phaseNormSq d M (h s) := by
      rw [phaseNormSq_def]
      exact Finset.single_le_sum
        (f := fun p' : (Fin d → ℕ) × (Fin d → ℕ) ↦
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hp
    exact hmono.trans ((mul_le_mul_of_nonneg_left (hle_p.trans (hh_hm s hsIcc))
      (by positivity)))
  have hI_sq : ∀ p ∈ phaseMultiIndices d M,
      IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) volume 0 T :=
    fun p hp ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hI_sq_ioc p hp)
  have hI_sum : IntervalIntegrable (fun s ↦ velTruncPhaseNormSq d M K (h s)) volume 0 T := by
    simp_rw [velTruncPhaseNormSq_def]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (integrable_finset_sum_macro (phaseMultiIndices d M) fun p hp ↦ hI_sq_ioc p hp)
  have hI_nu : ∀ p ∈ phaseMultiIndices d M,
      IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        volume 0 T := by
    intro p hp
    let fn : ℕ → ℝ → ℝ := fun n s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (velRadCutoff (n + 1 : ℝ) q.2 *
          velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
    have hfn_cont : ∀ n, ContinuousOn (fn n) (Set.Icc 0 T) := fun n ↦
      continuousOn_velRadCutoff_mul_sq hh hν_cont (by positivity) p.1 p.2
    have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) (volume.restrict (Set.Ioc 0 T)) :=
      fun n ↦ ((hfn_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        Tendsto (fun n ↦ fn n s) atTop
          (𝓝 (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_nu_ae] with s hs hnu_s
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hdom := integrable_velTrunc_nu_sq_fixed hγ₀ hγ₁ hK (hh.smooth s hsIcc)
        (hnu_s p hp) (fun v ↦ (hν_pos v).le)
      exact tendsto_velRadCutoff_mul_sq (fun v ↦ (hν_pos v).le) hν_cont hK
        (hh.smooth s hsIcc) hdom
    have haes := aestronglyMeasurable_of_tendsto_ae atTop hfn_meas hlim
    have hnu_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hh_nu_int
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((hnu_ioc.const_mul (K ^ 4)).mono' haes ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_nu_ae] with s hs hnu_s
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hnu_p := hnu_s p hp
    have hdom_q := integrable_velTrunc_nu_sq_fixed hγ₀ hγ₁ hK (hh.smooth s hsIcc)
      hnu_p (fun v ↦ (hν_pos v).le)
    rw [Real.norm_of_nonneg (integral_nonneg fun q : UnitAddTorus (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))]
    have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 ≤
        K ^ 4 * (guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) := fun q ↦ by
      calc guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
          ≤ guoCollisionFreq d γ b q.2 *
              (K ^ 4 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (velTruncWeight_mul_sq_le_pow4 hK_nn q.2 _) (hν_pos q.2).le
        _ = K ^ 4 * (guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) := by ring
    have hmono := integral_mono hdom_q (hnu_p.const_mul (K ^ 4)) hpt
    rw [integral_const_mul] at hmono
    have hle_p : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤ phaseNuNormSq d γ b M (h s) := by
      rw [phaseNuNormSq_def]
      exact Finset.single_le_sum
        (f := fun p' : (Fin d → ℕ) × (Fin d → ℕ) ↦
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
        (fun _ _ ↦ integral_nonneg
          fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            mul_nonneg (hν_pos q.2).le (sq_nonneg _)) hp
    exact hmono.trans (mul_le_mul_of_nonneg_left hle_p (by positivity))
  exact ⟨hI_sq, hI_sum, hI_nu⟩

private lemma velTrunc_single_deriv_integral_le {d M : ℕ} (hd : 2 ≤ d)
    (hM : d + 2 ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    {R : ℝ} (hR : 0 < R) {C_HM : ℝ} (hCHM : 0 ≤ C_HM) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_nu_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s))
    (hh_nu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh_hm : ∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM) :
    ∃ C_self C_nu C_low : ℝ, 0 ≤ C_self ∧ 0 ≤ C_nu ∧ 0 ≤ C_low ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (velTruncWeight K q.2 * phasePartialDeriv α β (h t) q.1 q.2) ^ 2) +
            (∫ s in (0 : ℝ)..t, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2) ≤
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (velTruncWeight K q.2 * phasePartialDeriv α β (h 0) q.1 q.2) ^ 2) +
            C_self * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
            C_nu * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
            C_low * (∫ s in (0 : ℝ)..t,
              ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
                ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  guoCollisionFreq d γ b q.2 *
                    (velTruncWeight K q.2 *
                      phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) := by
  obtain ⟨C_self, C_nu, C_low, hCs, hCn, hCl, hbound⟩ :=
    integral_velRadCutoff_velTruncWeight_deriv_bound hd hM hγ₀ hγ₁ hb α β hαβ hR hCHM
  refine ⟨C_self, C_nu, C_low, hCs, hCn, hCl, fun {K} hK t ht ↦ ?_⟩
  have hK_nn : 0 ≤ K := by linarith
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v :=
    guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hth_bd : ∀ w : EuclideanSpace ℝ (Fin d), |thetaR γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  obtain ⟨hI_sq, hI_sum, hI_nu⟩ := intervalIntegrable_velTrunc_sq_and_nu hd hγ₀ hγ₁ hb hT
    hh hh_fin hh_nu_ae hh_nu_int hCHM hh_hm hK
  let D_inf : ℝ → ℝ := fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    guoCollisionFreq d γ b q.2 *
      (velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  let F_low : ℝ → ℝ := fun s ↦
    ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
  let RHS : ℝ → ℝ := fun s ↦
    (1 / 4 : ℝ) * D_inf s + C_self * velTruncPhaseNormSq d M K (h s) +
      C_nu * phaseNuNormSq d γ b M (h s) + C_low * F_low s
  have hD_inf_ii : IntervalIntegrable D_inf volume 0 T :=
    hI_nu (α, β) (mem_phaseMultiIndices.mpr hαβ)
  have hF_low_ii : IntervalIntegrable F_low volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (integrable_finset_sum_macro _ fun p hp ↦ ?_)
    have hpM : p ∈ phaseMultiIndices d M := (Finset.mem_filter.mp hp).1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hI_nu p hpM)
  have hsub_icc : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_right ht.2
  have hD_inf_t : IntervalIntegrable D_inf volume 0 t := hD_inf_ii.mono_set hsub_icc
  have hV_t : IntervalIntegrable (fun s ↦ velTruncPhaseNormSq d M K (h s)) volume 0 t :=
    hI_sum.mono_set hsub_icc
  have hN_t : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 t :=
    hh_nu_int.mono_set hsub_icc
  have hF_t : IntervalIntegrable F_low volume 0 t := hF_low_ii.mono_set hsub_icc
  have hRHS_t : IntervalIntegrable RHS volume 0 t :=
    (((hD_inf_t.const_mul (1 / 4 : ℝ)).add (hV_t.const_mul C_self)).add
      (hN_t.const_mul C_nu)).add (hF_t.const_mul C_low)
  have hRHS_ioc : IntegrableOn RHS (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hRHS_t
  have hnu_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), HasPhaseNuNorm d γ b M (h s) := by
    rw [ae_iff] at hh_nu_ae ⊢
    exact nonpos_iff_eq_zero.mp (hh_nu_ae ▸
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl _)
  let E_n : ℕ → ℝ → ℝ := fun n s ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
        phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  let D_n : ℕ → ℝ → ℝ := fun n s ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (velRadCutoff (n + 1 : ℝ) q.2 *
        velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  have hDn_cont : ∀ n, ContinuousOn (D_n n) (Set.Icc 0 T) := fun n ↦
    continuousOn_velRadCutoff_mul_sq hh hν_cont (by positivity) α β
  have hn_ineq : ∀ n : ℕ, E_n n t + (5 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, D_n n s ≤
      E_n n 0 + ∫ s in (0 : ℝ)..t, RHS s := fun n ↦ by
    have hL : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    obtain ⟨hE'_cont, hsub_eq⟩ :=
      integral_velRadCutoff_velTruncWeight_sq_sub_eq hd hγ₀ hγ₁ hb
        (measurable_thetaR γ R) hth_bd hT hh hh_fin hh_bd hh_deriv hL hK α β
    let E'_n : ℝ → ℝ := fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2) ^ 2 *
        phasePartialDeriv α β (h s) q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (h s)) q.1 q.2
    have hE'_t : IntervalIntegrable E'_n volume 0 t :=
      (hE'_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hDn_t : IntervalIntegrable (D_n n) volume 0 t :=
      ((hDn_cont n).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hLHS_ioc : IntegrableOn (fun s ↦ E'_n s + (5 / 4 : ℝ) * D_n n s)
        (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (hE'_t.add (hDn_t.const_mul (5 / 4 : ℝ)))
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
        E'_n s + (5 / 4 : ℝ) * D_n n s ≤ RHS s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hnu_sub] with s hs hnu_s
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hbd := hbound hL hK (hh.smooth s hsIcc) (hh_fin s hsIcc) hnu_s (hh_hm s hsIcc)
      simpa only [E'_n, D_n, RHS, D_inf, F_low, mul_assoc] using hbd
    have hmono := integral_mono_ae hLHS_ioc hRHS_ioc hae
    rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_add hE'_t (hDn_t.const_mul (5 / 4 : ℝ)),
      intervalIntegral.integral_const_mul] at hmono
    have hsub_t : E_n n t - E_n n 0 = ∫ s in (0 : ℝ)..t, E'_n s := by
      simpa only [E_n, E'_n, mul_assoc] using hsub_eq t ht
    rw [← hsub_t] at hmono
    linarith
  have hEn_lim : ∀ s ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ E_n n s) atTop
      (𝓝 (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2)) := fun s hs ↦ by
    have hdom : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) * (velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2)
        (volume.prod volume) :=
      (integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
        (hh.smooth s hs) (hh_fin s hs) hαβ).const_mul (1 : ℝ)
    have ht0 := tendsto_velRadCutoff_mul_sq (fun _ ↦ zero_le_one) continuous_const
      hK (hh.smooth s hs) hdom
    simpa only [E_n, one_mul] using ht0
  have hDn_lim_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, D_n n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, D_inf s)) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    have hdom_t : IntegrableOn (fun s ↦ K ^ 4 * phaseNuNormSq d γ b M (h s))
        (Set.Ioc 0 t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (hN_t.const_mul (K ^ 4)))
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ K ^ 4 * phaseNuNormSq d γ b M (h s)) ?_ hdom_t ?_ ?_
    · intro n
      exact ((hDn_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
          le_rfl)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hnu_sub] with s hs hnu_s
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hnu_p := hnu_s (α, β)
        (mem_phaseMultiIndices (d := d) (N := M) (p := (α, β)) |>.mpr hαβ)
      have hDn_nn : 0 ≤ D_n n s := integral_nonneg
        fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mul_nonneg (hν_pos q.2).le (sq_nonneg _)
      rw [Real.norm_of_nonneg hDn_nn]
      have hD_dom := integrable_velTrunc_nu_sq_fixed hγ₀ hγ₁ hK (hh.smooth s hsIcc)
        hnu_p (fun v ↦ (hν_pos v).le)
      have hDn_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
            phasePartialDeriv α β (h s) q.1 q.2) ^ 2) (volume.prod volume) :=
        integrable_of_vanish_outside_ball
          (F := fun x v ↦ guoCollisionFreq d γ b v *
            (velRadCutoff (n + 1 : ℝ) v * velTruncWeight K v *
              phasePartialDeriv α β (h s) x v) ^ 2)
          (R0 := 2 * (n + 1 : ℝ))
          ((hν_cont.comp continuous_snd).mul
            (((((contDiff_velRadCutoff (n + 1 : ℝ)).continuous.comp continuous_snd).mul
              ((continuous_velTruncWeight K).comp continuous_snd)).mul
                (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
                  (hh.smooth s hsIcc).of_infty).continuous).pow 2))
          fun x v hv ↦ by
            rw [velRadCutoff_eq_zero (by positivity) hv.le]; ring
      have hpt1 : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
            phasePartialDeriv α β (h s) q.1 q.2) ^ 2 ≤
          K ^ 4 * (guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α β (h s) q.1 q.2) ^ 2) := fun q ↦ by
        have hrc_nn : 0 ≤ velRadCutoff (n + 1 : ℝ) q.2 := velRadCutoff_nonneg q.2
        have hrc_le : velRadCutoff (n + 1 : ℝ) q.2 ≤ 1 := velRadCutoff_le_one q.2
        have hrc_sq : (velRadCutoff (n + 1 : ℝ) q.2) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ hrc_nn hrc_le 2
        have hw := velTruncWeight_le_sq hK_nn q.2
        have hwnn := velTruncWeight_nonneg K q.2
        have hsq : (velTruncWeight K q.2) ^ 2 ≤ K ^ 4 := by
          calc (velTruncWeight K q.2) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ hwnn hw 2
            _ = K ^ 4 := by ring
        have hfac : (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
            phasePartialDeriv α β (h s) q.1 q.2) ^ 2 ≤
            K ^ 4 * (phasePartialDeriv α β (h s) q.1 q.2) ^ 2 := by
          rw [show (velRadCutoff (n + 1 : ℝ) q.2 * velTruncWeight K q.2 *
              phasePartialDeriv α β (h s) q.1 q.2) ^ 2 =
            (velRadCutoff (n + 1 : ℝ) q.2) ^ 2 *
              ((velTruncWeight K q.2) ^ 2 *
                (phasePartialDeriv α β (h s) q.1 q.2) ^ 2) by ring]
          exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hrc_sq).trans
            (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
        calc guoCollisionFreq d γ b q.2 * (velRadCutoff (n + 1 : ℝ) q.2 *
                velTruncWeight K q.2 * phasePartialDeriv α β (h s) q.1 q.2) ^ 2
            ≤ guoCollisionFreq d γ b q.2 *
                (K ^ 4 * (phasePartialDeriv α β (h s) q.1 q.2) ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (hν_pos q.2).le
          _ = K ^ 4 * (guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv α β (h s) q.1 q.2) ^ 2) := by ring
      have hmono := integral_mono hDn_int (hnu_p.const_mul (K ^ 4)) hpt1
      rw [integral_const_mul] at hmono
      have hle_p : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α β (h s) q.1 q.2) ^ 2) ≤ phaseNuNormSq d γ b M (h s) := by
        rw [phaseNuNormSq_def]
        exact Finset.single_le_sum
          (f := fun p' : (Fin d → ℕ) × (Fin d → ℕ) ↦
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
          (fun _ _ ↦ integral_nonneg
            fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              mul_nonneg (hν_pos q.2).le (sq_nonneg _))
          (mem_phaseMultiIndices (d := d) (N := M) (p := (α, β)) |>.mpr hαβ)
      exact hmono.trans (mul_le_mul_of_nonneg_left hle_p (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hnu_sub] with s hs hnu_s
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hD_dom := integrable_velTrunc_nu_sq_fixed hγ₀ hγ₁ hK (hh.smooth s hsIcc)
        (hnu_s (α, β)
          (mem_phaseMultiIndices (d := d) (N := M) (p := (α, β)) |>.mpr hαβ))
        (fun v ↦ (hν_pos v).le)
      exact tendsto_velRadCutoff_mul_sq (fun v ↦ (hν_pos v).le) hν_cont hK
        (hh.smooth s hsIcc) hD_dom
  have hLHS_lim := (hEn_lim t ht).add (hDn_lim_int.const_mul (5 / 4 : ℝ))
  have hRHS_lim := (hEn_lim 0 (Set.left_mem_Icc.mpr hT)).add
    (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, RHS s))
  have hlim_le := le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim hn_ineq
  have hRHS_eq : (∫ s in (0 : ℝ)..t, RHS s) =
      (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..t, D_inf s) +
        C_self * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
        C_nu * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
        C_low * (∫ s in (0 : ℝ)..t, F_low s) := by
    dsimp only [RHS]
    rw [intervalIntegral.integral_add
        (((hD_inf_t.const_mul (1 / 4 : ℝ)).add (hV_t.const_mul C_self)).add
          (hN_t.const_mul C_nu)) (hF_t.const_mul C_low),
      intervalIntegral.integral_add
        ((hD_inf_t.const_mul (1 / 4 : ℝ)).add (hV_t.const_mul C_self))
        (hN_t.const_mul C_nu),
      intervalIntegral.integral_add (hD_inf_t.const_mul (1 / 4 : ℝ)) (hV_t.const_mul C_self),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hRHS_eq] at hlim_le
  linarith

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι)
    {a b : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  convert IntervalIntegrable.sum s hf using 1
  ext t; simp

lemma velTruncPhaseNormSq_uniform_gronwall {d M : ℕ} (hd : 2 ≤ d)
    (hM : d + 2 ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {C_HM : ℝ} (hCHM : 0 ≤ C_HM) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_nu_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s))
    (hh_nu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh_hm : ∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM)
    (hh0_mom : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2)
        (volume.prod volume)) :
    ∃ B_M : ℝ, 0 ≤ B_M ∧ ∀ {K : ℝ}, 1 ≤ K →
      (∀ t ∈ Set.Icc (0 : ℝ) T, velTruncPhaseNormSq d M K (h t) ≤ B_M) ∧
      (∑ p ∈ phaseMultiIndices d M,
        ∫ s in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
        B_M := by
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v :=
    guoNu_pos hd hγ₀ hγ₁ hb
  have hex : ∀ p : (Fin d → ℕ) × (Fin d → ℕ), ∃ cs cn cl : ℝ,
      0 ≤ cs ∧ 0 ≤ cn ∧ 0 ≤ cl ∧
      (p ∈ phaseMultiIndices d M → ∀ {K : ℝ}, 1 ≤ K → ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) +
          (∫ s in (0 : ℝ)..t, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2) +
          cs * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
          cn * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
          cl * (∫ s in (0 : ℝ)..t,
            ∑ r ∈ (phaseMultiIndices d M).filter (fun r ↦ ∑ i, r.2 i < ∑ i, p.2 i),
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 *
                  (velTruncWeight K q.2 * phasePartialDeriv r.1 r.2 (h s) q.1 q.2) ^ 2)) := by
    intro p
    by_cases hp : p ∈ phaseMultiIndices d M
    · obtain ⟨cs, cn, cl, hcs, hcn, hcl, hbd⟩ :=
        velTrunc_single_deriv_integral_le hd hM hγ₀ hγ₁ hb
        p.1 p.2 ((mem_phaseMultiIndices (d := d) (N := M) (p := p)).mp hp) hR hCHM hT
        hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm
      exact ⟨cs, cn, cl, hcs, hcn, hcl, fun _ ↦ hbd⟩
    · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun h' ↦ absurd h' hp⟩
  choose C_s C_n C_l hCs_nn hCn_nn hCl_nn hSingle using hex
  let S_idx := phaseMultiIndices d M
  let degβ : (Fin d → ℕ) × (Fin d → ℕ) → ℕ := fun p ↦ ∑ i, p.2 i
  let C_self_tot : ℝ := ∑ p ∈ S_idx, C_s p
  let C_nu_tot : ℝ := ∑ p ∈ S_idx, C_n p
  let C_low_tot : ℝ := ∑ p ∈ S_idx, C_l p
  have hCst_nn : 0 ≤ C_self_tot := Finset.sum_nonneg fun p _ ↦ hCs_nn p
  have hCnt_nn : 0 ≤ C_nu_tot := Finset.sum_nonneg fun p _ ↦ hCn_nn p
  have hClt_nn : 0 ≤ C_low_tot := Finset.sum_nonneg fun p _ ↦ hCl_nn p
  let δ : ℝ := min 1 (1 / (2 * (C_low_tot + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hClδ_le : C_low_tot * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (C_low_tot + 1)) := min_le_right _ _
    have h2 : C_low_tot * δ ≤ C_low_tot * (1 / (2 * (C_low_tot + 1))) :=
      mul_le_mul_of_nonneg_left h1 hClt_nn
    have hden : 0 < 2 * (C_low_tot + 1) := by positivity
    refine h2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 2)]
    linarith
  let E₀_unif : ℝ := ∑ p ∈ S_idx,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2
  have hE₀_nn : 0 ≤ E₀_unif := Finset.sum_nonneg fun p _ ↦
    integral_nonneg fun _ ↦ by positivity
  let I_N : ℝ := ∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b M (h s)
  have hN_nn : ∀ s : ℝ, 0 ≤ phaseNuNormSq d γ b M (h s) := fun s ↦ by
    rw [phaseNuNormSq_def]
    exact Finset.sum_nonneg fun p _ ↦ integral_nonneg
      fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mul_nonneg (hν_pos q.2).le (sq_nonneg _)
  have hIN_nn : 0 ≤ I_N := intervalIntegral.integral_nonneg hT fun s _ ↦ hN_nn s
  let C₀ : ℝ := E₀_unif + C_nu_tot * I_N
  let A : ℝ := C_self_tot / δ ^ M
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hA_nn : 0 ≤ A := div_nonneg hCst_nn (pow_nonneg hδ_nn M)
  let B_E : ℝ := C₀ * Real.exp (A * T)
  have hBE_nn : 0 ≤ B_E := mul_nonneg hC₀_nn (Real.exp_pos _).le
  let B_M : ℝ := (B_E + 2 * (C₀ + A * T * B_E)) / δ ^ M
  refine ⟨B_M, div_nonneg (by positivity) (pow_nonneg hδ_nn M), fun {K} hK ↦ ?_⟩
  have hK_nn : 0 ≤ K := by linarith
  obtain ⟨hI_sq, _, hI_nu⟩ := intervalIntegrable_velTrunc_sq_and_nu hd hγ₀ hγ₁ hb hT
    hh hh_fin hh_nu_ae hh_nu_int hCHM hh_hm hK
  let e_p : (Fin d → ℕ) × (Fin d → ℕ) → ℝ → ℝ := fun p s ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
  let d_p : (Fin d → ℕ) × (Fin d → ℕ) → ℝ → ℝ := fun p s ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
  have hep_nn : ∀ p s, 0 ≤ e_p p s := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdp_nn : ∀ p s, 0 ≤ d_p p s := fun _ _ ↦ integral_nonneg
    fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mul_nonneg (hν_pos q.2).le (sq_nonneg _)
  let E_K : ℝ → ℝ := fun s ↦ ∑ p ∈ S_idx, δ ^ (degβ p) * e_p p s
  let D_K : ℝ → ℝ := fun s ↦ ∑ p ∈ S_idx, δ ^ (degβ p) * d_p p s
  have hEK_int : IntervalIntegrable E_K volume 0 T :=
    intervalIntegrable_finset_sum_fun S_idx (fun p s ↦ δ ^ (degβ p) * e_p p s)
      fun p hp ↦ (hI_sq p hp).const_mul _
  have hDK_int : IntervalIntegrable D_K volume 0 T :=
    intervalIntegrable_finset_sum_fun S_idx (fun p s ↦ δ ^ (degβ p) * d_p p s)
      fun p hp ↦ (hI_nu p hp).const_mul _
  have hpow_anti : ∀ {a b : ℕ}, a ≤ b → δ ^ b ≤ δ ^ a := fun {a b} hab ↦ by
    induction hab with
    | refl => rfl
    | step _ ih => exact (mul_le_of_le_one_right (pow_nonneg hδ_nn _) hδ_le1).trans ih
  have hEK_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E_K t ∧ E_K t ≤ K ^ 4 * C_HM := by
    intro t ht
    refine ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg hδ_nn _) (hep_nn p t), ?_⟩
    have h1 : E_K t ≤ velTruncPhaseNormSq d M K (h t) := by
      rw [velTruncPhaseNormSq_def]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact mul_le_of_le_one_left (hep_nn p t) (pow_le_one₀ hδ_nn hδ_le1)
    have h2 : velTruncPhaseNormSq d M K (h t) ≤ K ^ 4 * phaseNormSq d M (h t) := by
      rw [velTruncPhaseNormSq_def, phaseNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hm_p := (mem_phaseMultiIndices (d := d) (N := M) (p := p)).mp hp
      have hint_w := integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
        (hh.smooth t ht) (hh_fin t ht) hm_p
      have hint_p := integrable_sq_phasePartialDeriv_of_enorm
        (hh.smooth t ht).of_infty (hh_fin t ht M) hm_p
      have hm := integral_mono hint_w (hint_p.const_mul (K ^ 4))
        (fun q ↦ velTruncWeight_mul_sq_le_pow4 hK_nn q.2 _)
      rwa [integral_const_mul] at hm
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hh_hm t ht) (by positivity)))
  have hEK_zero : E_K 0 ≤ E₀_unif := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have h1 : δ ^ (degβ p) * e_p p 0 ≤ e_p p 0 :=
      mul_le_of_le_one_left (hep_nn p 0) (pow_le_one₀ hδ_nn hδ_le1)
    refine h1.trans ?_
    have h0_mem := Set.left_mem_Icc.mpr hT
    have hm_p := (mem_phaseMultiIndices (d := d) (N := M) (p := p)).mp hp
    have hint_w := integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
      (hh.smooth 0 h0_mem) (hh_fin 0 h0_mem) hm_p
    refine integral_mono hint_w (hh0_mom p hp) fun q ↦ ?_
    have hw := velTruncWeight_le_one_add_norm_sq hK_nn q.2
    have hwnn := velTruncWeight_nonneg K q.2
    have hsq : (velTruncWeight K q.2) ^ 2 ≤ (1 + ‖q.2‖) ^ 4 := by
      calc (velTruncWeight K q.2) ^ 2 ≤ ((1 + ‖q.2‖) ^ 2) ^ 2 := pow_le_pow_left₀ hwnn hw 2
        _ = (1 + ‖q.2‖) ^ 4 := by ring
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hV_le_E : ∀ s : ℝ, velTruncPhaseNormSq d M K (h s) ≤ E_K s / δ ^ M := fun s ↦ by
    rw [le_div_iff₀ (pow_pos hδ_pos M), velTruncPhaseNormSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hm_p := (mem_phaseMultiIndices (d := d) (N := M) (p := p)).mp hp
    have hdeg : degβ p ≤ M := le_trans (Nat.le_add_left _ _) hm_p
    rw [mul_comm (e_p p s)]
    exact mul_le_mul_of_nonneg_right (hpow_anti hdeg) (hep_nn p s)
  have hmain_t : ∀ t ∈ Set.Icc (0 : ℝ) T,
      E_K t + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, D_K s ≤
        C₀ + A * ∫ s in (0 : ℝ)..t, E_K s := by
    intro t ht
    have hsub_icc : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
    have hdp_t : ∀ p ∈ S_idx, IntervalIntegrable (d_p p) volume 0 t :=
      fun p hp ↦ (hI_nu p hp).mono_set hsub_icc
    have hEK_t : IntervalIntegrable E_K volume 0 t := hEK_int.mono_set hsub_icc
    have hDK_t : IntervalIntegrable D_K volume 0 t := hDK_int.mono_set hsub_icc
    have hV_t : IntervalIntegrable (fun s ↦ velTruncPhaseNormSq d M K (h s)) volume 0 t := by
      simp_rw [velTruncPhaseNormSq_def]
      exact intervalIntegrable_finset_sum_fun S_idx (fun p s ↦ e_p p s)
        fun p hp ↦ (hI_sq p hp).mono_set hsub_icc
    have hN_t : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 t :=
      hh_nu_int.mono_set hsub_icc
    have hF_t : ∀ p ∈ S_idx, IntervalIntegrable (fun s ↦
        ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s) volume 0 t := fun p _ ↦
      intervalIntegrable_finset_sum_fun (S_idx.filter (fun r ↦ degβ r < degβ p))
        (fun r s ↦ d_p r s) fun r hr ↦ hdp_t r (Finset.mem_filter.mp hr).1
    have hsum := Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (hSingle p hp hK t ht) (pow_nonneg hδ_nn (degβ p))
    have hLHS_eq : (∑ p ∈ S_idx, δ ^ (degβ p) * (e_p p t + ∫ s in (0 : ℝ)..t, d_p p s)) =
        E_K t + ∫ s in (0 : ℝ)..t, D_K s := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum fun p hp ↦ (hdp_t p hp).const_mul _]
    have hV_int_le : ∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s) ≤
        (1 / δ ^ M) * ∫ s in (0 : ℝ)..t, E_K s := by
      have h1 : (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) ≤
          ∫ s in (0 : ℝ)..t, (1 / δ ^ M) * E_K s :=
        intervalIntegral.integral_mono_on ht.1 hV_t (hEK_t.const_mul _) fun s _ ↦ by
          simpa only [one_div, inv_mul_eq_div] using hV_le_E s
      rwa [intervalIntegral.integral_const_mul] at h1
    have hN_int_le : (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) ≤ I_N := by
      have hN_tT : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume t T :=
        hh_nu_int.mono_set (by
          rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht.1)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hN_t hN_tT
      have htail := intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s _ ↦ hN_nn s
      dsimp only [I_N]
      linarith
    have hlow_le : (∑ p ∈ S_idx, δ ^ (degβ p) * (C_l p * ∫ s in (0 : ℝ)..t,
          ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s)) ≤
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, D_K s := by
      have hpt : ∀ s : ℝ,
          (∑ p ∈ S_idx, C_l p * ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
            δ ^ (degβ p) * d_p r s) ≤ (1 / 2 : ℝ) * D_K s := fun s ↦ by
        have h1 : ∀ p ∈ S_idx, (∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
            δ ^ (degβ p) * d_p r s) ≤ δ * D_K s := fun p _ ↦ by
          have hterm : ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
                δ ^ (degβ p) * d_p r s ≤
              ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
                δ * (δ ^ (degβ r) * d_p r s) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hlt : degβ r < degβ p := (Finset.mem_filter.mp hr).2
            have hpow : δ ^ (degβ p) ≤ δ * δ ^ (degβ r) := by
              calc δ ^ (degβ p) ≤ δ ^ (degβ r + 1) := hpow_anti hlt
                _ = δ * δ ^ (degβ r) := by rw [pow_succ']
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow (hdp_nn r s)
          refine hterm.trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun r _ _ ↦ mul_nonneg (pow_nonneg hδ_nn _) (hdp_nn r s))
            hδ_nn
        calc ∑ p ∈ S_idx, C_l p * ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
                δ ^ (degβ p) * d_p r s
            ≤ ∑ p ∈ S_idx, C_l p * (δ * D_K s) :=
              Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (h1 p hp) (hCl_nn p)
          _ = (C_low_tot * δ) * D_K s := by rw [← Finset.sum_mul]; ring
          _ ≤ (1 / 2 : ℝ) * D_K s := mul_le_mul_of_nonneg_right hClδ_le
              (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hδ_nn _) (hdp_nn r s))
      have hterm_ii : ∀ p ∈ S_idx, IntervalIntegrable (fun s ↦ C_l p *
          ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p),
            δ ^ (degβ p) * d_p r s) volume 0 t := fun p hp ↦
        (intervalIntegrable_finset_sum_fun (S_idx.filter (fun r ↦ degβ r < degβ p))
          (fun r s ↦ δ ^ (degβ p) * d_p r s)
          fun r hr ↦ (hdp_t r (Finset.mem_filter.mp hr).1).const_mul _).const_mul (C_l p)
      have heqL : (∑ p ∈ S_idx, δ ^ (degβ p) * (C_l p * ∫ s in (0 : ℝ)..t,
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s)) =
          ∫ s in (0 : ℝ)..t, ∑ p ∈ S_idx, C_l p *
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), δ ^ (degβ p) * d_p r s := by
        rw [intervalIntegral.integral_finsetSum hterm_ii]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [heqL]
      have hmono := intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_finset_sum_fun S_idx
          (fun p s ↦ C_l p *
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), δ ^ (degβ p) * d_p r s)
          hterm_ii)
        (hDK_t.const_mul (1 / 2 : ℝ)) fun s _ ↦ hpt s
      rwa [intervalIntegral.integral_const_mul] at hmono
    have hRHS_eq : (∑ p ∈ S_idx, δ ^ (degβ p) * (e_p p 0 +
          C_s p * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
          C_n p * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
          C_l p * (∫ s in (0 : ℝ)..t,
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s))) =
        E_K 0 +
          (∑ p ∈ S_idx, δ ^ (degβ p) * C_s p) *
            (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
          (∑ p ∈ S_idx, δ ^ (degβ p) * C_n p) *
            (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
          (∑ p ∈ S_idx, δ ^ (degβ p) * (C_l p * ∫ s in (0 : ℝ)..t,
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      rfl
    have hV_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ velTruncPhaseNormSq_nonneg d M K (h s)
    have hN_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hN_nn s
    have hCs_le : ∑ p ∈ S_idx, δ ^ (degβ p) * C_s p ≤ C_self_tot :=
      Finset.sum_le_sum fun p _ ↦ mul_le_of_le_one_left (hCs_nn p) (pow_le_one₀ hδ_nn hδ_le1)
    have hCn_le : ∑ p ∈ S_idx, δ ^ (degβ p) * C_n p ≤ C_nu_tot :=
      Finset.sum_le_sum fun p _ ↦ mul_le_of_le_one_left (hCn_nn p) (pow_le_one₀ hδ_nn hδ_le1)
    have hself_term : (∑ p ∈ S_idx, δ ^ (degβ p) * C_s p) *
          (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) ≤
        A * ∫ s in (0 : ℝ)..t, E_K s := by
      calc (∑ p ∈ S_idx, δ ^ (degβ p) * C_s p) *
            (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s))
          ≤ C_self_tot * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) :=
            mul_le_mul_of_nonneg_right hCs_le hV_nonneg
        _ ≤ C_self_tot * ((1 / δ ^ M) * ∫ s in (0 : ℝ)..t, E_K s) :=
            mul_le_mul_of_nonneg_left hV_int_le hCst_nn
        _ = A * ∫ s in (0 : ℝ)..t, E_K s := by dsimp only [A]; ring
    have hnu_term : (∑ p ∈ S_idx, δ ^ (degβ p) * C_n p) *
          (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) ≤ C_nu_tot * I_N := by
      calc (∑ p ∈ S_idx, δ ^ (degβ p) * C_n p) *
            (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s))
          ≤ C_nu_tot * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) :=
            mul_le_mul_of_nonneg_right hCn_le hN_nonneg
        _ ≤ C_nu_tot * I_N := mul_le_mul_of_nonneg_left hN_int_le hCnt_nn
    change (∑ p ∈ S_idx, δ ^ (degβ p) * (e_p p t + ∫ s in (0 : ℝ)..t, d_p p s)) ≤ _
      at hsum
    change _ ≤ ∑ p ∈ S_idx, δ ^ (degβ p) * (e_p p 0 +
          C_s p * (∫ s in (0 : ℝ)..t, velTruncPhaseNormSq d M K (h s)) +
          C_n p * (∫ s in (0 : ℝ)..t, phaseNuNormSq d γ b M (h s)) +
          C_l p * (∫ s in (0 : ℝ)..t,
            ∑ r ∈ S_idx.filter (fun r ↦ degβ r < degβ p), d_p r s)) at hsum
    rw [hLHS_eq, hRHS_eq] at hsum
    linarith
  have hDK_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ∫ s in (0 : ℝ)..t, D_K s := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg hδ_nn _) (hdp_nn p s)
  have hEK_gron : ∀ t ∈ Set.Icc (0 : ℝ) T,
      E_K t ≤ C₀ + A * ∫ s in (0 : ℝ)..t, E_K s :=
    fun t ht ↦ by linarith [hmain_t t ht, hDK_nn t ht]
  have hEK_exp : ∀ t ∈ Set.Icc (0 : ℝ) T, E_K t ≤ B_E := fun t ht ↦ by
    have hgr := gronwall_integral_exp_le hT hA_nn hC₀_nn (mul_nonneg (by positivity) hCHM)
      hEK_int hEK_bd hEK_gron t ht
    exact hgr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA_nn)) hC₀_nn)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · refine (hV_le_E t).trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hδ_nn M))
    exact (hEK_exp t ht).trans
      (by linarith [hC₀_nn, hA_nn, hT, hBE_nn, mul_nonneg (mul_nonneg hA_nn hT) hBE_nn])
  · have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT
    have hEK_T := hmain_t T hT_mem
    have hEK_T_nn : 0 ≤ E_K T := (hEK_bd T hT_mem).1
    have hEK_int_le : (∫ s in (0 : ℝ)..T, E_K s) ≤ T * B_E := by
      have h1 := intervalIntegral.integral_mono_on hT hEK_int
        (intervalIntegrable_const) fun s hs ↦ hEK_exp s hs
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h1
    have hDK_T_le : ∫ s in (0 : ℝ)..T, D_K s ≤ 2 * (C₀ + A * T * B_E) := by
      have h2 := mul_le_mul_of_nonneg_left hEK_int_le hA_nn
      linarith
    have hsum_dp_le : ∑ p ∈ S_idx, ∫ s in (0 : ℝ)..T, d_p p s ≤
        (∫ s in (0 : ℝ)..T, D_K s) / δ ^ M := by
      rw [le_div_iff₀ (pow_pos hδ_pos M), Finset.sum_mul,
        intervalIntegral.integral_finsetSum fun p hp ↦ (hI_nu p hp).const_mul _]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [mul_comm _ (δ ^ M), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT ((hI_nu p hp).const_mul _)
        ((hI_nu p hp).const_mul _) fun s _ ↦ ?_
      have hm_p := (mem_phaseMultiIndices (d := d) (N := M) (p := p)).mp hp
      have hdeg : degβ p ≤ M := le_trans (Nat.le_add_left _ _) hm_p
      exact mul_le_mul_of_nonneg_right (hpow_anti hdeg) (hdp_nn p s)
    refine hsum_dp_le.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hδ_nn M))
    linarith

end VelMomPropagation

end MeasureTheory
