/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Melnikov.EnergySplitting

import PaperLib.Dynamics.Melnikov.SaddleBranch

/-!
# Planar Melnikov Theorem for Perturbed Homoclinic Orbits

This module proves the planar Melnikov homoclinic-bifurcation theorem for autonomous second-order
systems `z' = y, y' = f z + h c ε (z, y)` with a hyperbolic saddle `(z_star, 0)`, an unperturbed
homoclinic orbit `Γ` transverse to a linear Poincaré section `ℓ u = ℓ₀`, and a first-order
perturbation expansion `|h c ε u - ε * g c u| ≤ C₃ * ε ^ 2`. All results are proved unconditionally
under standard Lean axioms.

## Main results

* `PaperLib.Dynamics.exists_unperturbedHomoclinic_decay`: exponential decay at rate `ω / 2` along
  both tails `t ≥ 0` and `t ≤ 0` of an unperturbed homoclinic orbit `Γ` to `(z_star, 0)`
  transverse to a linear Poincaré section.
* `PaperLib.Dynamics.exists_perturbedHomoclinic_of_melnikov_signChange`: if
  `melnikovIntegral Γ g c_lo` and `melnikovIntegral Γ g c_hi` have opposite signs, then for all
  sufficiently small `ε > 0` there exists `c ∈ Ioo c_lo c_hi` admitting a global perturbed
  homoclinic orbit `γ_hom` `O(ε)`-close to `Γ` and exponentially decaying at rate `ω / 2`.
* `PaperLib.Dynamics.exists_perturbedHomoclinic_of_simpleZero`: if `melnikovIntegral Γ g` has a
  simple zero at `c₀ ∈ Ioo c_lo c_hi`, then there exists a parameter curve `c ε` converging to `c₀`
  at rate `O(ε)` together with global perturbed homoclinic orbits `γ_hom ε` `O(ε)`-close to `Γ`.

## References

* V. K. Melnikov, *On the stability of a center for time-periodic perturbations*, Trans. Moscow
  Math. Soc. **12** (1963), 1–57.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983, §4.5,
  ISBN 0-387-90819-6.
* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics **34**, Springer, New York, 2006, Ch. 4.

## Tags

melnikov theorem, homoclinic orbit, homoclinic bifurcation, hyperbolic saddle, planar ode
-/

public section

namespace PaperLib.Dynamics

open Filter Metric Set Topology
open _root_.Dynamics
open scoped NNReal

section PlanarMelnikov

/-- An unperturbed homoclinic orbit `Γ` to a hyperbolic saddle `(z_star, 0)` transverse to a
linear section `ℓ u = ℓ₀` decays exponentially at rate `ω / 2` in both forward and backward
time. -/
theorem exists_unperturbedHomoclinic_decay
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0) :
    ∃ C_Γ > 0, ∀ t : ℝ, ‖Γ t - (z_star, 0)‖ ≤ C_Γ * Real.exp (-(ω / 2) * |t|) := by
  let h0 : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun _ _ _ ↦ 0
  obtain ⟨_, _, _, C_s, hCs, _, _, _, _, ρ_s, hρ_s, γ_s, hs_prop, _, hs_uniq⟩ :=
    exists_perturbedStableBranch hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_top ℓ hΓ_sec hΓ_trans
      (h := h0) (c_lo := 0) (c_hi := 0) (ε_max := 1) (C₁ := 0) (C₂ := 0) (C₄ := 0)
      le_rfl zero_lt_one le_rfl le_rfl le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp [h0])
      (fun _ _ _ _ _ _ ↦ by simp [h0]) (fun _ _ _ _ _ _ _ ↦ by simp [h0])
  obtain ⟨_, _, _, C_u, hCu, _, _, _, _, ρ_u, hρ_u, γ_u, hu_prop, _, hu_uniq⟩ :=
    exists_perturbedUnstableBranch hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_bot ℓ hΓ_sec hΓ_trans
      (h := h0) (c_lo := 0) (c_hi := 0) (ε_max := 1) (C₁ := 0) (C₂ := 0) (C₄ := 0)
      le_rfl zero_lt_one le_rfl le_rfl le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp [h0])
      (fun _ _ _ _ _ _ ↦ by simp [h0]) (fun _ _ _ _ _ _ _ ↦ by simp [h0])
  have hΓ_s : ∀ t : ℝ, 0 ≤ t → Γ t = γ_s 0 0 t :=
    hs_uniq 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩ Γ
      (fun t _ ↦ by
        rw [show planarSecondOrderField f (Γ t) + (0, h0 0 0 (Γ t)) =
          planarSecondOrderField f (Γ t) by ext <;> simp [h0]]
        exact hΓ_sol t)
      hΓ_sec (fun t _ ↦ by simpa using hρ_s.le)
  have hΓ_u : ∀ t : ℝ, t ≤ 0 → Γ t = γ_u 0 0 t :=
    hu_uniq 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩ Γ
      (fun t _ ↦ by
        rw [show planarSecondOrderField f (Γ t) + (0, h0 0 0 (Γ t)) =
          planarSecondOrderField f (Γ t) by ext <;> simp [h0]]
        exact hΓ_sol t)
      hΓ_sec (fun t _ ↦ by simpa using hρ_u.le)
  refine ⟨max C_s C_u, lt_of_lt_of_le hCs (le_max_left _ _), fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, hΓ_s t ht]
    exact ((hs_prop 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩).2.2.2.1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos ht, hΓ_u t ht, show -(ω / 2) * -t = (ω / 2) * t by ring]
    exact ((hu_prop 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩).2.2.2.1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private theorem glued_homoclinic_of_energyGap_zero
    {f : ℝ → ℝ} {z_star ω C_dec C_err ε δ_E : ℝ}
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    {Γ γ_s γ_u : ℝ → ℝ × ℝ} {force : (ℝ × ℝ) → ℝ}
    (h_inj : ∀ u₁ ∈ closedBall (Γ 0) δ_E, ∀ u₂ ∈ closedBall (Γ 0) δ_E,
      ℓ u₁ = ℓ u₂ → planarEnergy f z_star u₁ = planarEnergy f z_star u₂ → u₁ = u₂)
    (hs_sol : ∀ t : ℝ, HasDerivAt γ_s (planarSecondOrderField f (γ_s t) + (0, force (γ_s t))) t)
    (hs_sec : ℓ (γ_s 0) = ℓ₀) (hs_tend : Tendsto γ_s atTop (𝓝 (z_star, 0)))
    (hs_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * t))
    (hs_err : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - Γ t‖ ≤ C_err * ε)
    (hu_sol : ∀ t : ℝ, HasDerivAt γ_u (planarSecondOrderField f (γ_u t) + (0, force (γ_u t))) t)
    (hu_sec : ℓ (γ_u 0) = ℓ₀) (hu_tend : Tendsto γ_u atBot (𝓝 (z_star, 0)))
    (hu_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - (z_star, 0)‖ ≤ C_dec * Real.exp ((ω / 2) * t))
    (hu_err : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - Γ t‖ ≤ C_err * ε)
    (h_close : C_err * ε ≤ δ_E)
    (h_gap0 : energyGap f z_star γ_u γ_s = 0) :
    ∃ γ_hom : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt γ_hom (planarSecondOrderField f (γ_hom t) + (0, force (γ_hom t))) t) ∧
      ℓ (γ_hom 0) = ℓ₀ ∧
      Tendsto γ_hom atTop (𝓝 (z_star, 0)) ∧
      Tendsto γ_hom atBot (𝓝 (z_star, 0)) ∧
      (∀ t : ℝ, ‖γ_hom t - Γ t‖ ≤ C_err * ε) ∧
      (∀ t : ℝ, ‖γ_hom t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) := by
  have hs0_mem : γ_s 0 ∈ closedBall (Γ 0) δ_E := by
    rw [mem_closedBall, dist_eq_norm]; exact (hs_err 0 le_rfl).trans h_close
  have hu0_mem : γ_u 0 ∈ closedBall (Γ 0) δ_E := by
    rw [mem_closedBall, dist_eq_norm]; exact (hu_err 0 le_rfl).trans h_close
  have hE_eq : planarEnergy f z_star (γ_u 0) = planarEnergy f z_star (γ_s 0) :=
    sub_eq_zero.1 h_gap0
  have h_match : γ_u 0 = γ_s 0 :=
    h_inj (γ_u 0) hu0_mem (γ_s 0) hs0_mem (hu_sec.trans hs_sec.symm) hE_eq
  let γ_hom : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_s t else γ_u t
  have h_eq_Ici : ∀ t ∈ Ici (0 : ℝ), γ_hom t = γ_s t := fun t ht ↦ by
    simp only [γ_hom, mem_Ici.1 ht, ↓reduceIte]
  have h_eq_Iic : ∀ t ∈ Iic (0 : ℝ), γ_hom t = γ_u t := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Iic.1 ht) with rfl | hlt
    · simp [γ_hom, h_match]
    · simp only [γ_hom, not_le.2 hlt, ↓reduceIte]
  refine ⟨γ_hom, fun t ↦ ?_, by simp [γ_hom, hs_sec], ?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hcongr : γ_hom =ᶠ[𝓝 t] γ_u :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ h_eq_Iic s (le_of_lt hs)
      have hd := (hu_sol t).congr_of_eventuallyEq hcongr
      simpa [h_eq_Iic t hlt.le] using hd
    · have hd_s : HasDerivWithinAt γ_hom
          (planarSecondOrderField f (γ_hom 0) + (0, force (γ_hom 0))) (Ici 0) 0 := by
        simpa [h_eq_Ici 0 le_rfl] using
          (hs_sol 0).hasDerivWithinAt.congr (fun s hs ↦ h_eq_Ici s hs) (h_eq_Ici 0 le_rfl)
      have hd_u : HasDerivWithinAt γ_hom
          (planarSecondOrderField f (γ_hom 0) + (0, force (γ_hom 0))) (Iic 0) 0 := by
        simpa [h_eq_Iic 0 le_rfl] using
          (hu_sol 0).hasDerivWithinAt.congr (fun s hs ↦ h_eq_Iic s hs) (h_eq_Iic 0 le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hd_u.union hd_s
    · have hcongr : γ_hom =ᶠ[𝓝 t] γ_s :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ h_eq_Ici s (le_of_lt hs)
      have hd := (hs_sol t).congr_of_eventuallyEq hcongr
      simpa [h_eq_Ici t hgt.le] using hd
  · exact hs_tend.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (h_eq_Ici t ht).symm)
  · exact hu_tend.congr' ((eventually_le_atBot 0).mono fun t ht ↦ (h_eq_Iic t ht).symm)
  · rcases le_total 0 t with ht | ht
    · rw [h_eq_Ici t ht]; exact hs_err t ht
    · rw [h_eq_Iic t ht]; exact hu_err t ht
  · rcases le_total 0 t with ht | ht
    · rw [h_eq_Ici t ht, abs_of_nonneg ht]; exact hs_dec t ht
    · rw [h_eq_Iic t ht, abs_of_nonpos ht, show -(ω / 2) * -t = (ω / 2) * t by ring]
      exact hu_dec t ht

private lemma continuousOn_energyGap_of_branches
    {f : ℝ → ℝ} (hf : Continuous f) {z_star : ℝ} {Γ : ℝ → ℝ × ℝ}
    {γ_s γ_u : ℝ → ℝ → ℝ → ℝ × ℝ}
    {c_lo c_hi a b ε R C_err_s C_err_u C_lip_s C_lip_u : ℝ}
    (ha : a ∈ Icc c_lo c_hi) (hb : b ∈ Icc c_lo c_hi) (hε : 0 ≤ ε)
    (hR_s : C_err_s * ε ≤ R) (hR_u : C_err_u * ε ≤ R)
    (hC_lip_s : 0 ≤ C_lip_s)
    (hs_err : ∀ c ∈ Icc c_lo c_hi, ‖γ_s c ε 0 - Γ 0‖ ≤ C_err_s * ε)
    (hu_err : ∀ c ∈ Icc c_lo c_hi, ‖γ_u c ε 0 - Γ 0‖ ≤ C_err_u * ε)
    (hs_lip : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi,
      ‖γ_s c' ε 0 - γ_s c'' ε 0‖ ≤ C_lip_s * ε * |c' - c''|)
    (hu_lip : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi,
      ‖γ_u c' ε 0 - γ_u c'' ε 0‖ ≤ C_lip_u * ε * |c' - c''|) :
    ContinuousOn (fun c ↦ energyGap f z_star (γ_u c ε) (γ_s c ε)) (Icc a b) := by
  let C_lip : ℝ := max C_lip_s C_lip_u
  have hC_lip_nn : 0 ≤ C_lip := le_trans hC_lip_s (le_max_left _ _)
  obtain ⟨C_E, hC_E, hE_lip⟩ := exists_lipschitz_planarEnergy_closedBall hf z_star (Γ 0) R
  rw [Metric.continuousOn_iff]
  intro c' hc' r hr
  have hden_pos : 0 < 2 * C_E * (C_lip * ε + 1) + 1 := by
    have : 0 ≤ C_lip * ε := mul_nonneg hC_lip_nn hε
    positivity
  refine ⟨r / (2 * C_E * (C_lip * ε + 1) + 1), div_pos hr hden_pos, fun c'' hc'' hdist ↦ ?_⟩
  have hc'm : c' ∈ Icc c_lo c_hi := ⟨ha.1.trans hc'.1, hc'.2.trans hb.2⟩
  have hc''m : c'' ∈ Icc c_lo c_hi := ⟨ha.1.trans hc''.1, hc''.2.trans hb.2⟩
  have hm_s' : γ_s c' ε 0 ∈ closedBall (Γ 0) R := by
    rw [mem_closedBall, dist_eq_norm]; exact (hs_err c' hc'm).trans hR_s
  have hm_s'' : γ_s c'' ε 0 ∈ closedBall (Γ 0) R := by
    rw [mem_closedBall, dist_eq_norm]; exact (hs_err c'' hc''m).trans hR_s
  have hm_u' : γ_u c' ε 0 ∈ closedBall (Γ 0) R := by
    rw [mem_closedBall, dist_eq_norm]; exact (hu_err c' hc'm).trans hR_u
  have hm_u'' : γ_u c'' ε 0 ∈ closedBall (Γ 0) R := by
    rw [mem_closedBall, dist_eq_norm]; exact (hu_err c'' hc''m).trans hR_u
  have hl_s : ‖γ_s c'' ε 0 - γ_s c' ε 0‖ ≤ C_lip * ε * |c'' - c'| :=
    (hs_lip c'' hc''m c' hc'm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
        (abs_nonneg _))
  have hl_u : ‖γ_u c'' ε 0 - γ_u c' ε 0‖ ≤ C_lip * ε * |c'' - c'| :=
    (hu_lip c'' hc''m c' hc'm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
        (abs_nonneg _))
  have hdiff_E : |energyGap f z_star (γ_u c'' ε) (γ_s c'' ε) -
      energyGap f z_star (γ_u c' ε) (γ_s c' ε)| ≤
      2 * C_E * (C_lip * ε + 1) * dist c'' c' := by
    change |(planarEnergy f z_star (γ_u c'' ε 0) - planarEnergy f z_star (γ_s c'' ε 0)) -
        (planarEnergy f z_star (γ_u c' ε 0) - planarEnergy f z_star (γ_s c' ε 0))| ≤ _
    rw [show (planarEnergy f z_star (γ_u c'' ε 0) -
        planarEnergy f z_star (γ_s c'' ε 0)) - (planarEnergy f z_star (γ_u c' ε 0) -
        planarEnergy f z_star (γ_s c' ε 0)) =
      (planarEnergy f z_star (γ_u c'' ε 0) - planarEnergy f z_star (γ_u c' ε 0)) -
        (planarEnergy f z_star (γ_s c'' ε 0) - planarEnergy f z_star (γ_s c' ε 0)) by ring]
    have h1 := (hE_lip _ hm_u'' _ hm_u').trans (mul_le_mul_of_nonneg_left hl_u hC_E.le)
    have h2 := (hE_lip _ hm_s'' _ hm_s').trans (mul_le_mul_of_nonneg_left hl_s hC_E.le)
    calc _ ≤ |planarEnergy f z_star (γ_u c'' ε 0) - planarEnergy f z_star (γ_u c' ε 0)| +
            |planarEnergy f z_star (γ_s c'' ε 0) - planarEnergy f z_star (γ_s c' ε 0)| :=
          abs_sub _ _
      _ ≤ C_E * (C_lip * ε * |c'' - c'|) + C_E * (C_lip * ε * |c'' - c'|) :=
          add_le_add h1 h2
      _ = (2 * C_E * (C_lip * ε)) * dist c'' c' := by rw [Real.dist_eq]; ring
      _ ≤ 2 * C_E * (C_lip * ε + 1) * dist c'' c' := by gcongr; linarith
  calc dist (energyGap f z_star (γ_u c'' ε) (γ_s c'' ε))
        (energyGap f z_star (γ_u c' ε) (γ_s c' ε))
      = |energyGap f z_star (γ_u c'' ε) (γ_s c'' ε) -
          energyGap f z_star (γ_u c' ε) (γ_s c' ε)| := Real.dist_eq _ _
    _ ≤ 2 * C_E * (C_lip * ε + 1) * dist c'' c' := hdiff_E
    _ < (2 * C_E * (C_lip * ε + 1) + 1) * (r / (2 * C_E * (C_lip * ε + 1) + 1)) :=
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
          (mul_lt_mul_of_pos_left hdist hden_pos)
    _ = r := mul_div_cancel₀ _ hden_pos.ne'

private lemma exists_mem_Ioo_eq_zero_of_mul_neg {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Icc a b)) (hopp : φ a * φ b < 0) :
    ∃ c ∈ Ioo a b, φ c = 0 := by
  rcases mul_neg_iff.1 hopp with ⟨hfa_pos, hfb_neg⟩ | ⟨hfa_neg, hfb_pos⟩
  · obtain ⟨c, hc_icc, hce⟩ := intermediate_value_Icc' hab hcont ⟨hfb_neg.le, hfa_pos.le⟩
    exact ⟨c, ⟨lt_of_le_of_ne hc_icc.1 fun he ↦ by rw [← he] at hce; linarith,
      lt_of_le_of_ne hc_icc.2 fun he ↦ by rw [he] at hce; linarith⟩, hce⟩
  · obtain ⟨c, hc_icc, hce⟩ := intermediate_value_Icc hab hcont ⟨hfa_neg.le, hfb_pos.le⟩
    exact ⟨c, ⟨lt_of_le_of_ne hc_icc.1 fun he ↦ by rw [← he] at hce; linarith,
      lt_of_le_of_ne hc_icc.2 fun he ↦ by rw [he] at hce; linarith⟩, hce⟩

private theorem melnikov_core_branches_and_splitting
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    {c_lo c_hi ε_max C₁ C₂ C₃ C₄ : ℝ}
    (hc : c_lo ≤ c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2) :
    ∃ ε_core > 0, ε_core ≤ ε_max ∧ ∃ C_hom > 0, ∃ C_dec > 0, ∃ C_split > 0,
      ∀ a ∈ Icc c_lo c_hi, ∀ b ∈ Icc c_lo c_hi, a ≤ b →
        ∀ ε ∈ Ioo 0 ε_core,
          melnikovIntegral Γ g a * melnikovIntegral Γ g b < 0 →
          C_split * ε < min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b| →
          ∃ c ∈ Ioo a b, ∃ γ_hom : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt γ_hom
              (planarSecondOrderField f (γ_hom t) + (0, h c ε (γ_hom t))) t) ∧
            ℓ (γ_hom 0) = ℓ₀ ∧
            Tendsto γ_hom atTop (𝓝 (z_star, 0)) ∧
            Tendsto γ_hom atBot (𝓝 (z_star, 0)) ∧
            (∀ t : ℝ, ‖γ_hom t - Γ t‖ ≤ C_hom * ε) ∧
            (∀ t : ℝ, ‖γ_hom t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) := by
  -- Step 1: Assemble unperturbed decay, perturbed branches, first-order estimates, and energy
  -- section injectivity.
  have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt
  obtain ⟨C_Γ, hC_Γ, hΓ_dec⟩ := exists_unperturbedHomoclinic_decay hf_lip hz_eq hω hf_deriv
    hΓ_sol hΓ_top hΓ_bot ℓ hΓ_sec hΓ_trans
  obtain ⟨ε_s, hε_s, hε_s_le, C_dec_s, hC_dec_s, C_err_s, hC_err_s, C_lip_s, hC_lip_s, _, _, γ_s,
      hs_prop, hs_lip, _⟩ :=
    exists_perturbedStableBranch hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_top ℓ hΓ_sec hΓ_trans
      hc hε_max hC₁ hC₂ hC₄ hh0 hhp hh_bd hh_lip hh_param
  obtain ⟨ε_u, hε_u, hε_u_le, C_dec_u, hC_dec_u, C_err_u, hC_err_u, C_lip_u, hC_lip_u, _, _, γ_u,
      hu_prop, hu_lip, _⟩ :=
    exists_perturbedUnstableBranch hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_bot ℓ hΓ_sec hΓ_trans
      hc hε_max hC₁ hC₂ hC₄ hh0 hhp hh_bd hh_lip hh_param
  obtain ⟨hg_zero, hg_bd, hg_lip, hg_param⟩ :=
    forcing_firstOrder_bounds hε_max hhp hh_bd hh_lip hh_param hh_exp
  obtain ⟨hg_int, _⟩ := melnikovIntegral_integrable_and_lipschitz hω hC_Γ.le hC₁ hC₂ hC₄
    hΓ_cont hΓ_dec hg_bd hg_lip hg_param
  obtain ⟨δ_E, hδ_E, h_inj⟩ :=
    exists_radius_eq_of_planarEnergy_eq hf_lip.continuous z_star ℓ (Γ 0) hΓ_trans
  let C_dec : ℝ := max C_Γ (max C_dec_s C_dec_u)
  have hC_dec : 0 < C_dec := lt_of_lt_of_le hC_Γ (le_max_left _ _)
  let C_hom : ℝ := max C_err_s C_err_u
  have hC_hom : 0 < C_hom := lt_of_lt_of_le hC_err_s (le_max_left _ _)
  let C_split : ℝ := 4 * C_dec * (C₃ + 2 * C₂ * C_hom) / ω
  have hC_split_pos : 0 < C_split + 1 := by positivity
  let ε_core : ℝ := min (min ε_s ε_u) (δ_E / (C_hom + 1))
  have hε_core : 0 < ε_core := lt_min (lt_min hε_s hε_u) (div_pos hδ_E (by positivity))
  have hε_core_le : ε_core ≤ ε_max :=
    (min_le_left _ _).trans ((min_le_left _ _).trans hε_s_le)
  refine ⟨ε_core, hε_core, hε_core_le, C_hom, hC_hom, C_dec, hC_dec, C_split + 1, hC_split_pos,
    fun a ha b hb hab ε hε hM_opp h_dom ↦ ?_⟩
  have hε_s_mem : ε ∈ Icc 0 ε_s :=
    ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_u_mem : ε ∈ Icc 0 ε_u :=
    ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε_max_mem : ε ∈ Icc 0 ε_max := ⟨hε.1.le, hε.2.le.trans hε_core_le⟩
  have h_close : C_hom * ε ≤ δ_E := by
    have h1 : ε ≤ δ_E / (C_hom + 1) := hε.2.le.trans (min_le_right _ _)
    calc C_hom * ε ≤ (C_hom + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
      _ ≤ (C_hom + 1) * (δ_E / (C_hom + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ_E := mul_div_cancel₀ _ (by positivity)
  -- Step 2: Establish continuity of the energy gap on `[a, b]` and the `O(ε ^ 2)` splitting bound.
  let R : ℝ := C_hom * ε_core + 1
  have h_err_s_R : C_err_s * ε ≤ R := by
    have h1 : C_err_s * ε ≤ C_hom * ε_core :=
      mul_le_mul (le_max_left _ _) hε.2.le hε.1.le hC_hom.le
    dsimp [R]; linarith
  have h_err_u_R : C_err_u * ε ≤ R := by
    have h1 : C_err_u * ε ≤ C_hom * ε_core :=
      mul_le_mul (le_max_right _ _) hε.2.le hε.1.le hC_hom.le
    dsimp [R]; linarith
  have hgap_cont : ContinuousOn (fun c ↦ energyGap f z_star (γ_u c ε) (γ_s c ε)) (Icc a b) :=
    continuousOn_energyGap_of_branches hf_lip.continuous ha hb hε.1.le h_err_s_R h_err_u_R
      hC_lip_s.le
      (fun c hc_m ↦ (hs_prop c hc_m ε hε_s_mem).2.2.2.2 0 le_rfl)
      (fun c hc_m ↦ (hu_prop c hc_m ε hε_u_mem).2.2.2.2 0 le_rfl)
      (fun c' hc'm c'' hc''m ↦ hs_lip c' hc'm c'' hc''m ε hε_s_mem 0 le_rfl)
      (fun c' hc'm c'' hc''m ↦ hu_lip c' hc'm c'' hc''m ε hε_u_mem 0 le_rfl)
  have hsplit_bd : ∀ c ∈ Icc c_lo c_hi,
      |energyGap f z_star (γ_u c ε) (γ_s c ε) - ε * melnikovIntegral Γ g c| ≤
        C_split * ε ^ 2 := fun c hc_m ↦ by
    have hsp := hs_prop c hc_m ε hε_s_mem
    have hup := hu_prop c hc_m ε hε_u_mem
    exact energyGap_splitting_estimate hf_lip.continuous hω hC_dec.le hC_hom.le hC₁ hC₂ hC₃
      hε.1.le hΓ_cont
      (fun t ↦ (hΓ_dec t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      hsp.1 hsp.2.2.1
      (fun t ht ↦ (hsp.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hsp.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
      hup.1 hup.2.2.1
      (fun t ht ↦ (hup.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hup.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
      (hh_bd c hc_m ε hε_max_mem) (hh_lip c hc_m ε hε_max_mem) (hg_zero c hc_m) (hg_lip c hc_m)
      (hh_exp c hc_m ε hε_max_mem) (hg_int c hc_m)
  -- Step 3: Transfer opposite signs of `melnikovIntegral` at `a, b` to `energyGap` and apply IVT.
  have h_opp_gap : energyGap f z_star (γ_u a ε) (γ_s a ε) *
      energyGap f z_star (γ_u b ε) (γ_s b ε) < 0 := by
    have ha_bd := hsplit_bd a ha
    have hb_bd := hsplit_bd b hb
    have hstrict : C_split * ε ^ 2 <
        ε * min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b| := by
      calc C_split * ε ^ 2 = (C_split * ε) * ε := by ring
        _ < ((C_split + 1) * ε) * ε :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) hε.1) hε.1
        _ < (min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b|) * ε :=
            mul_lt_mul_of_pos_right h_dom hε.1
        _ = ε * min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b| := by ring
    have hMa_lt := hstrict.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.1.le)
    have hMb_lt := hstrict.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.1.le)
    rcases mul_neg_iff.1 hM_opp with ⟨hMa_pos, hMb_neg⟩ | ⟨hMa_neg, hMb_pos⟩
    · have ha_pos : 0 < energyGap f z_star (γ_u a ε) (γ_s a ε) := by
        rw [abs_of_pos hMa_pos] at hMa_lt; linarith [(abs_lt.1 (ha_bd.trans_lt hMa_lt)).1]
      have hb_neg : energyGap f z_star (γ_u b ε) (γ_s b ε) < 0 := by
        rw [abs_of_neg hMb_neg] at hMb_lt; linarith [(abs_lt.1 (hb_bd.trans_lt hMb_lt)).2]
      exact mul_neg_of_pos_of_neg ha_pos hb_neg
    · have ha_neg : energyGap f z_star (γ_u a ε) (γ_s a ε) < 0 := by
        rw [abs_of_neg hMa_neg] at hMa_lt; linarith [(abs_lt.1 (ha_bd.trans_lt hMa_lt)).2]
      have hb_pos : 0 < energyGap f z_star (γ_u b ε) (γ_s b ε) := by
        rw [abs_of_pos hMb_pos] at hMb_lt; linarith [(abs_lt.1 (hb_bd.trans_lt hMb_lt)).1]
      exact mul_neg_of_neg_of_pos ha_neg hb_pos
  obtain ⟨c, hc_mem, hc_gap0⟩ := exists_mem_Ioo_eq_zero_of_mul_neg hab hgap_cont h_opp_gap
  -- Step 4: Glue `γ_u c ε` and `γ_s c ε` at the matching energy zero to form `γ_hom`.
  have hcm : c ∈ Icc c_lo c_hi := ⟨ha.1.trans hc_mem.1.le, hc_mem.2.le.trans hb.2⟩
  have hsp := hs_prop c hcm ε hε_s_mem
  have hup := hu_prop c hcm ε hε_u_mem
  obtain ⟨γ_hom, hhom_sol, hhom_sec, hhom_top, hhom_bot, hhom_err, hhom_dec⟩ :=
    glued_homoclinic_of_energyGap_zero ℓ h_inj
      hsp.1 hsp.2.1 hsp.2.2.1
      (fun t ht ↦ (hsp.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hsp.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
      hup.1 hup.2.1 hup.2.2.1
      (fun t ht ↦ (hup.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hup.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
      h_close hc_gap0
  exact ⟨c, hc_mem, γ_hom, hhom_sol, hhom_sec, hhom_top, hhom_bot, hhom_err, hhom_dec⟩

/-- **Planar Melnikov Theorem (sign-change version)**: if the improper Melnikov integral
`M(c) = ∫ (Γ t).2 * g c (Γ t) dt` changes sign across `[c_lo, c_hi]`, then for every sufficiently
small `ε > 0` there exists `c ∈ (c_lo, c_hi)` admitting a global perturbed homoclinic orbit
`γ_hom` satisfying the perturbed ODE, transverse section condition, `O(ε)` closeness to `Γ`, and
uniform rate `ω / 2` exponential decay in both time directions. -/
theorem exists_perturbedHomoclinic_of_melnikov_signChange
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    {c_lo c_hi ε_max C₁ C₂ C₃ C₄ : ℝ}
    (hc : c_lo ≤ c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2)
    (hM_sign : melnikovIntegral Γ g c_lo * melnikovIntegral Γ g c_hi < 0) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ C_hom > 0, ∃ C_dec > 0,
      ∀ ε ∈ Ioo 0 ε₀, ∃ c ∈ Ioo c_lo c_hi, ∃ γ_hom : ℝ → ℝ × ℝ,
        (∀ t : ℝ, HasDerivAt γ_hom
          (planarSecondOrderField f (γ_hom t) + (0, h c ε (γ_hom t))) t) ∧
        ℓ (γ_hom 0) = ℓ₀ ∧
        Tendsto γ_hom atTop (𝓝 (z_star, 0)) ∧
        Tendsto γ_hom atBot (𝓝 (z_star, 0)) ∧
        (∀ t : ℝ, ‖γ_hom t - Γ t‖ ≤ C_hom * ε) ∧
        (∀ t : ℝ, ‖γ_hom t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) := by
  obtain ⟨ε_core, hε_core, hε_core_le, C_hom, hC_hom, C_dec, hC_dec, C_split, hC_split_pos,
      hcore⟩ :=
    melnikov_core_branches_and_splitting hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_top hΓ_bot ℓ
      hΓ_sec hΓ_trans hc hε_max hC₁ hC₂ hC₃ hC₄ hh0 hhp hh_bd hh_lip hh_param hh_exp
  have hM_min : 0 < min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi| := by
    have h1 : melnikovIntegral Γ g c_lo ≠ 0 := fun h0 ↦ by simp [h0] at hM_sign
    have h2 : melnikovIntegral Γ g c_hi ≠ 0 := fun h0 ↦ by simp [h0] at hM_sign
    exact lt_min (abs_pos.2 h1) (abs_pos.2 h2)
  let ε₀ : ℝ := min ε_core
    ((min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi|) / (2 * C_split))
  have hε₀ : 0 < ε₀ := lt_min hε_core (div_pos hM_min (by positivity))
  refine ⟨ε₀, hε₀, (min_le_left _ _).trans hε_core_le, C_hom, hC_hom, C_dec, hC_dec,
    fun ε hε ↦ ?_⟩
  have hdom : C_split * ε <
      min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi| := by
    have h1 : ε < (min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi|) / (2 * C_split) :=
      hε.2.trans_le (min_le_right _ _)
    calc C_split * ε < C_split *
          ((min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi|) / (2 * C_split)) :=
          mul_lt_mul_of_pos_left h1 hC_split_pos
      _ = min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi| / 2 := by field_simp
      _ < min |melnikovIntegral Γ g c_lo| |melnikovIntegral Γ g c_hi| := half_lt_self hM_min
  exact hcore c_lo ⟨le_rfl, hc⟩ c_hi ⟨hc, le_rfl⟩ hc ε
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ hM_sign hdom

private lemma signChange_and_lower_bound_of_hasDerivAt_zero
    {M : ℝ → ℝ} {c_lo c_hi c₀ d : ℝ} (hc₀ : c₀ ∈ Ioo c_lo c_hi)
    (hM_zero : M c₀ = 0) (hM_deriv : HasDerivAt M d c₀) (hd : d ≠ 0) :
    ∃ δ₁ > 0, δ₁ ≤ min ((c₀ - c_lo) / 2) ((c_hi - c₀) / 2) ∧
      ∀ u : ℝ, 0 < u → u ≤ δ₁ →
        M (c₀ - u) * M (c₀ + u) < 0 ∧ (|d| / 2) * u < min |M (c₀ - u)| |M (c₀ + u)| := by
  have h_slope := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hM_deriv) (|d| / 2)
    (half_pos (abs_pos.2 hd))
  obtain ⟨δ_d, hδ_d, hball_d⟩ := Metric.mem_nhdsWithin_iff.1 h_slope
  let δ_int : ℝ := min ((c₀ - c_lo) / 2) ((c_hi - c₀) / 2)
  have hδ_int : 0 < δ_int := lt_min (half_pos (sub_pos.2 hc₀.1)) (half_pos (sub_pos.2 hc₀.2))
  let δ₁ : ℝ := min (δ_d / 2) δ_int
  refine ⟨δ₁, lt_min (half_pos hδ_d) hδ_int, min_le_right _ _, fun u hu hu_le ↦ ?_⟩
  have hplus : dist (slope M c₀ (c₀ + u)) d < |d| / 2 := by
    refine hball_d ⟨?_, by simp [hu.ne']⟩
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu]
    exact hu_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_d))
  have hminus : dist (slope M c₀ (c₀ - u)) d < |d| / 2 := by
    refine hball_d ⟨?_, by simp [hu.ne']⟩
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu]
    exact hu_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_d))
  rw [slope_def_field, add_sub_cancel_left, hM_zero, sub_zero, Real.dist_eq, abs_lt] at hplus
  rw [slope_def_field, sub_sub_cancel_left, hM_zero, sub_zero, Real.dist_eq, abs_lt] at hminus
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hp_neg : M (c₀ + u) / u < d / 2 := by linarith [hplus.2, abs_of_neg hd_neg]
    have hm_neg : M (c₀ - u) / (-u) < d / 2 := by linarith [hminus.2, abs_of_neg hd_neg]
    have hp_lt : M (c₀ + u) < (d / 2) * u := (div_lt_iff₀ hu).1 hp_neg
    have hm_gt : (-d / 2) * u < M (c₀ - u) := by
      have h1 : -(d / 2) < M (c₀ - u) / u := by
        linarith [show M (c₀ - u) / (-u) = -(M (c₀ - u) / u) by ring]
      exact ((lt_div_iff₀ hu).1 h1).trans_eq' (by ring)
    have h_mag_p : (|d| / 2) * u < |M (c₀ + u)| := by
      rw [abs_of_neg hd_neg, abs_of_neg (by nlinarith)]; linarith
    have h_mag_m : (|d| / 2) * u < |M (c₀ - u)| := by
      rw [abs_of_neg hd_neg, abs_of_pos (by nlinarith)]; linarith
    exact ⟨mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith), lt_min h_mag_m h_mag_p⟩
  · have hp_pos : d / 2 < M (c₀ + u) / u := by linarith [hplus.1, abs_of_pos hd_pos]
    have hm_pos : d / 2 < M (c₀ - u) / (-u) := by linarith [hminus.1, abs_of_pos hd_pos]
    have hp_gt : (d / 2) * u < M (c₀ + u) := (lt_div_iff₀ hu).1 hp_pos
    have hm_lt : M (c₀ - u) < (-d / 2) * u := by
      have h1 : M (c₀ - u) / u < -(d / 2) := by
        linarith [show M (c₀ - u) / (-u) = -(M (c₀ - u) / u) by ring]
      exact ((div_lt_iff₀ hu).1 h1).trans_eq (by ring)
    have h_mag_p : (|d| / 2) * u < |M (c₀ + u)| := by
      rw [abs_of_pos hd_pos, abs_of_pos (by nlinarith)]; linarith
    have h_mag_m : (|d| / 2) * u < |M (c₀ - u)| := by
      rw [abs_of_pos hd_pos, abs_of_neg (by nlinarith)]; linarith
    exact ⟨mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith), lt_min h_mag_m h_mag_p⟩

/-- **Planar Melnikov Theorem (simple-zero corollary)**: if `melnikovIntegral Γ g` vanishes at
`c₀ ∈ Ioo c_lo c_hi` with nonzero derivative `d ≠ 0`, then for all sufficiently small `ε > 0`
there exists a parameter `c ε ∈ Ioo c_lo c_hi` with `|c ε - c₀| ≤ C_param * ε` (hence
`c ε → c₀` as `ε → 0⁺`) admitting a global perturbed homoclinic orbit `γ_hom ε` `O(ε)`-close to
`Γ` and exponentially decaying at rate `ω / 2`. -/
theorem exists_perturbedHomoclinic_of_simpleZero
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_star ω : ℝ} (hz_eq : f z_star = 0) (hω : 0 < ω)
    (hf_deriv : HasStrictDerivAt f (ω ^ 2) z_star)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_star, 0)))
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_star, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    {c_lo c_hi c₀ d ε_max C₁ C₂ C₃ C₄ : ℝ}
    (hc₀ : c₀ ∈ Ioo c_lo c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_star, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2)
    (hM_zero : melnikovIntegral Γ g c₀ = 0)
    (hM_deriv : HasDerivAt (melnikovIntegral Γ g) d c₀) (hd : d ≠ 0) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ C_hom > 0, ∃ C_dec > 0, ∃ C_param > 0,
      ∃ c : ℝ → ℝ, ∃ γ_hom : ℝ → ℝ → ℝ × ℝ,
        Tendsto c (𝓝[>] 0) (𝓝 c₀) ∧
        ∀ ε ∈ Ioo 0 ε₀,
          c ε ∈ Ioo c_lo c_hi ∧
          |c ε - c₀| ≤ C_param * ε ∧
          (∀ t : ℝ, HasDerivAt (γ_hom ε)
            (planarSecondOrderField f (γ_hom ε t) + (0, h (c ε) ε (γ_hom ε t))) t) ∧
          ℓ (γ_hom ε 0) = ℓ₀ ∧
          Tendsto (γ_hom ε) atTop (𝓝 (z_star, 0)) ∧
          Tendsto (γ_hom ε) atBot (𝓝 (z_star, 0)) ∧
          (∀ t : ℝ, ‖γ_hom ε t - Γ t‖ ≤ C_hom * ε) ∧
          (∀ t : ℝ, ‖γ_hom ε t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) := by
  -- Step 1: Extract core splitting constants and linear sign-change bracket around `c₀`.
  have hc : c_lo ≤ c_hi := hc₀.1.le.trans hc₀.2.le
  obtain ⟨ε_core, hε_core, hε_core_le, C_hom, hC_hom, C_dec, hC_dec, C_split, hC_split_pos,
      hcore⟩ :=
    melnikov_core_branches_and_splitting hf_lip hz_eq hω hf_deriv hΓ_sol hΓ_top hΓ_bot ℓ
      hΓ_sec hΓ_trans hc hε_max hC₁ hC₂ hC₃ hC₄ hh0 hhp hh_bd hh_lip hh_param hh_exp
  obtain ⟨δ₁, hδ₁, hδ₁_le, h_lin_bd⟩ :=
    signChange_and_lower_bound_of_hasDerivAt_zero hc₀ hM_zero hM_deriv hd
  let C_param : ℝ := 4 * C_split / |d| + 1
  have hC_param : 0 < C_param := by positivity
  let ε₀ : ℝ := min ε_core (δ₁ / C_param)
  have hε₀ : 0 < ε₀ := lt_min hε_core (div_pos hδ₁ hC_param)
  -- Step 2: Construct `(c ε, γ_hom ε)` inside `Ioo (c₀ - C_param * ε) (c₀ + C_param * ε)`.
  have h_exists_pair : ∀ ε : ℝ, ∃ p : ℝ × (ℝ → ℝ × ℝ), ε ∈ Ioo 0 ε₀ →
      p.1 ∈ Ioo (c₀ - C_param * ε) (c₀ + C_param * ε) ∧
      (∀ t : ℝ, HasDerivAt p.2 (planarSecondOrderField f (p.2 t) + (0, h p.1 ε (p.2 t))) t) ∧
      ℓ (p.2 0) = ℓ₀ ∧
      Tendsto p.2 atTop (𝓝 (z_star, 0)) ∧
      Tendsto p.2 atBot (𝓝 (z_star, 0)) ∧
      (∀ t : ℝ, ‖p.2 t - Γ t‖ ≤ C_hom * ε) ∧
      (∀ t : ℝ, ‖p.2 t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 ε₀
    · let u := C_param * ε
      have hu_pos : 0 < u := mul_pos hC_param hε.1
      have hu_le : u ≤ δ₁ := by
        have h1 : ε < δ₁ / C_param := hε.2.trans_le (min_le_right _ _)
        exact ((mul_lt_mul_of_pos_left h1 hC_param).trans_eq (mul_div_cancel₀ _ hC_param.ne')).le
      have hu_mem_lo : c₀ - u ∈ Icc c_lo c_hi := by
        have h1 : u ≤ (c₀ - c_lo) / 2 := hu_le.trans (hδ₁_le.trans (min_le_left _ _))
        exact ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
      have hu_mem_hi : c₀ + u ∈ Icc c_lo c_hi := by
        have h1 : u ≤ (c_hi - c₀) / 2 := hu_le.trans (hδ₁_le.trans (min_le_right _ _))
        exact ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
      obtain ⟨hopp, hmag⟩ := h_lin_bd u hu_pos hu_le
      have hdom : C_split * ε <
          min |melnikovIntegral Γ g (c₀ - u)| |melnikovIntegral Γ g (c₀ + u)| := by
        have h2 : C_split * ε < (|d| / 2) * u := by
          have hd_pos : 0 < |d| := abs_pos.2 hd
          have hlt : C_split < (|d| / 2) * C_param := by
            dsimp [C_param]
            rw [mul_add, show (|d| / 2) * (4 * C_split / |d|) = 2 * C_split by field_simp; ring]
            linarith
          calc C_split * ε < ((|d| / 2) * C_param) * ε := mul_lt_mul_of_pos_right hlt hε.1
            _ = (|d| / 2) * u := by dsimp [u]; ring
        exact h2.trans hmag
      obtain ⟨c, hcm, γ_hom, hγ⟩ := hcore (c₀ - u) hu_mem_lo (c₀ + u) hu_mem_hi (by linarith) ε
        ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ hopp hdom
      exact ⟨(c, γ_hom), fun _ ↦ ⟨hcm, hγ⟩⟩
    · exact ⟨(c₀, Γ), fun hmem ↦ absurd hmem hε⟩
  -- Step 3: Select the parameter and orbit families via `Classical.choose` and verify `c ε → c₀`.
  let p : ℝ → ℝ × (ℝ → ℝ × ℝ) := fun ε ↦ Classical.choose (h_exists_pair ε)
  have hp_spec : ∀ ε ∈ Ioo 0 ε₀,
      (p ε).1 ∈ Ioo (c₀ - C_param * ε) (c₀ + C_param * ε) ∧
      (∀ t : ℝ, HasDerivAt (p ε).2
        (planarSecondOrderField f ((p ε).2 t) + (0, h (p ε).1 ε ((p ε).2 t))) t) ∧
      ℓ ((p ε).2 0) = ℓ₀ ∧
      Tendsto (p ε).2 atTop (𝓝 (z_star, 0)) ∧
      Tendsto (p ε).2 atBot (𝓝 (z_star, 0)) ∧
      (∀ t : ℝ, ‖(p ε).2 t - Γ t‖ ≤ C_hom * ε) ∧
      (∀ t : ℝ, ‖(p ε).2 t - (z_star, 0)‖ ≤ C_dec * Real.exp (-(ω / 2) * |t|)) :=
    fun ε hε ↦ Classical.choose_spec (h_exists_pair ε) hε
  let c : ℝ → ℝ := fun ε ↦ (p ε).1
  let γ_hom : ℝ → ℝ → ℝ × ℝ := fun ε ↦ (p ε).2
  refine ⟨ε₀, hε₀, (min_le_left _ _).trans hε_core_le, C_hom, hC_hom, C_dec, hC_dec, C_param,
    hC_param, c, γ_hom, ?_, fun ε hε ↦ ?_⟩
  · have h_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c ε - c₀‖ ≤ C_param * ε := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hcm := (hp_spec ε hε).1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
    have htend0 : Tendsto (fun ε : ℝ ↦ C_param * ε) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
      simpa using hid.const_mul C_param
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' h_bd htend0)
  · obtain ⟨hcm, hγp⟩ := hp_spec ε hε
    have hu_le : C_param * ε ≤ δ₁ := by
      have h1 : ε < δ₁ / C_param := hε.2.trans_le (min_le_right _ _)
      exact ((mul_lt_mul_of_pos_left h1 hC_param).trans_eq (mul_div_cancel₀ _ hC_param.ne')).le
    have hc_in : c ε ∈ Ioo c_lo c_hi := by
      have h1 : C_param * ε ≤ (c₀ - c_lo) / 2 := hu_le.trans (hδ₁_le.trans (min_le_left _ _))
      have h2 : C_param * ε ≤ (c_hi - c₀) / 2 := hu_le.trans (hδ₁_le.trans (min_le_right _ _))
      exact ⟨by linarith [hcm.1, hc₀.1], by linarith [hcm.2, hc₀.2]⟩
    have hc_dist : |c ε - c₀| ≤ C_param * ε := by
      rw [abs_le]; exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
    exact ⟨hc_in, hc_dist, hγp⟩

end PlanarMelnikov

end PaperLib.Dynamics
