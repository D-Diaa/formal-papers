/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.EscapeRate.PuncturedContraction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Punctured Spectral Approximation and Eigenvalue Survival Asymptotics

Building on `PaperLib.Dynamics.EscapeRate.PuncturedContraction`, this module carries out the
Picard contraction fixed-point construction for small-hole punctured transfer operators on primitive
finite-alphabet one-sided Markov shifts and derives general-horizon eigenvalue survival asymptotics
under standard Lean axioms:

## Main results

1. **Picard eigenpairs and escape-rate identity**:
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_punctured_eigenpair_of_small_hole`:
     for any lower spectral threshold `α₀ ∈ (0, 1)`, existence of a nonnegative `IsOneSidedHolder ρ`
     eigenfunction `g` (`∫ g dν = 1`, `scaleNorm ρ n (g - 1) ≤ R`) and eigenvalue `α ∈ [α₀, 1]`
     satisfying `|1 - α| ≤ (1 + R) * (K * ν.real H_set)`,
     `1 - α = ∫ in (discreteSurvivalSet (oneSidedMarkovShift T) H_set K)ᶜ, g ∂ν`, and
     `discreteEscapeRate ν (oneSidedMarkovShift T) H_set = -Real.log α / K` whenever
     `(puncturedTransferOp T ψ lam h H_set)^[K]` contracts `ker(ν)` sufficiently strongly in
     `scaleNorm ρ n` and `K * ν.real H_set` is sufficiently small.

2. **General-horizon boundary survival and polynomial-horizon asymptotics**:
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_punctured_eigenvalue_survival_approx`:
     asymptotic identification `((1 - α n) - ν.real S_{K n}ᶜ) / (K n * ν.real (I n)) → 0`,
     `α n → 1`, and `discreteEscapeRate ν (oneSidedMarkovShift T) (I n) = -Real.log (α n) / K n`
     for every nested shrinking hole sequence `(I n)` and every superlinear subexponential horizon
     sequence `(K n)` satisfying `K n * ν.real (I n) → 0`.
   - `PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_punctured_eigenvalue_survival_approx_pow`:
     specialization to polynomial horizons `K n = n ^ d` (`2 ≤ d`).

## References

* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms* (1975),
  Lecture Notes in Mathematics 470, Springer-Verlag, doi:10.1007/bfb0081279.
* G. Keller, *Equilibrium States in Ergodic Theory* (1998), London Mathematical Society Student
  Texts 42, Cambridge University Press, doi:10.1017/cbo9781107359987.
* G. Keller and C. Liverani, *Rare Events, Escape Rates and Quasistationarity: Some Exact
  Formulae* (2009), Journal of Statistical Physics 135, 519–534,
  doi:10.1007/s10955-009-9747-8.
* A. Ferguson and M. Pollicott, *Escape rates for Gibbs measures* (2012), Ergodic Theory and
  Dynamical Systems 32, 961–988, doi:10.1017/s0143385711000058.
-/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics
open PaperLib.Dynamics
  (normalizedTransferOp_iterate_add normalizedTransferOp_iterate_smul
    normalizedTransferOp_iterate_sub exists_holder_of_cauchy_scaleNorm
    integral_eq_of_isOneSidedHolder_of_geom_bound le_apply_of_geom_bound)
open PaperLib.Dynamics.IsRuelleGibbsEquilibrium
  (exists_normalizedTransferOp_spectral_gap measureReal_inter_preimage_shift_le
    abs_integral_puncturedTransferOp_iterate_le_of_integral_zero
    punctured_iterate_scaleNorm_contraction)

section PicardAndEigenpair

variable {β : Type*} [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  [MeasurableSingletonClass β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

private noncomputable def picardEigProxy (T : β → β → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
    (ν : Measure (OneSidedMarkovSpace T)) (K : ℕ)
    (H_set : Set (OneSidedMarkovSpace T)) (u : OneSidedMarkovSpace T → ℝ) : ℝ :=
  ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u y) x ∂ν

private noncomputable def picardStepMap (T : β → β → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ) (h : OneSidedMarkovSpace T → ℝ)
    (ν : Measure (OneSidedMarkovSpace T)) (K : ℕ)
    (H_set : Set (OneSidedMarkovSpace T)) (u : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  (picardEigProxy T ψ lam h ν K H_set u)⁻¹ *
      (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u y) x - 1

private def PicardBall (ρ : ℝ) (ν : Measure (OneSidedMarkovSpace T)) (n : ℕ) (R_rad : ℝ)
    (u : OneSidedMarkovSpace T → ℝ) : Prop :=
  IsOneSidedHolder ρ u ∧ ∫ x, u x ∂ν = 0 ∧ (∀ x, 0 ≤ 1 + u x) ∧ scaleNorm ρ n u ≤ R_rad

namespace IsRuelleGibbsEquilibrium

private lemma picardEigProxy_bounds
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {n K : ℕ} {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    {R_rad α₀ : ℝ} (hδ_lo : (K : ℝ) * ν.real H_set * (1 + R_rad) ≤ 1 - α₀)
    {u : OneSidedMarkovSpace T → ℝ} (hu : PicardBall ρ ν n R_rad u)
    (hLg_hol : IsOneSidedHolder ρ
      ((puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u y))) :
    α₀ ≤ picardEigProxy T ψ lam h ν K H_set u ∧
      picardEigProxy T ψ lam h ν K H_set u ≤ 1 ∧
      |1 - picardEigProxy T ψ lam h ν K H_set u| ≤ (K : ℝ) * ν.real H_set * (1 + R_rad) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  obtain ⟨hu_hol, hu_int, hu_nn, hu_ball⟩ := hu
  set g : OneSidedMarkovSpace T → ℝ := fun y ↦ 1 + u y
  have hg_hol : IsOneSidedHolder ρ g := (isOneSidedHolder_const H.rho_pos 1).add hu_hol
  have hg_m := hg_hol.measurable H.rho_lt_one
  have hg_sup (y : OneSidedMarkovSpace T) : |g y| ≤ 1 + R_rad := (abs_add_le 1 (u y)).trans (by
    rw [abs_one]
    exact add_le_add le_rfl ((abs_apply_le_oneSidedSupNorm hu_hol y).trans
      ((oneSidedSupNorm_le_scaleNorm H.rho_pos n u).trans hu_ball)))
  have hg_int_eq : ∫ y, g y ∂ν = 1 := by
    dsimp [g]
    rw [integral_add (integrable_const _) (hu_hol.integrable H.rho_lt_one ν),
      integral_const, probReal_univ, one_smul, hu_int, add_zero]
  have hL_int_eq : ∫ y, (normalizedTransferOp T ψ lam h)^[K] g y ∂ν = 1 :=
    (H.integral_normalizedTransferOp_iterate_eq hg_m ⟨1 + R_rad, hg_sup⟩ K).trans hg_int_eq
  have hneX : Nonempty (OneSidedMarkovSpace T) := Measure.nonempty_of_neZero ν
  have hdiff_int := H.integral_abs_sub_puncturedTransferOp_iterate_le hH_meas hg_m
    (by linarith [(abs_nonneg (g hneX.some)).trans (hg_sup hneX.some)] : 0 ≤ 1 + R_rad)
    hg_sup K
  have hLg_int : Integrable ((puncturedTransferOp T ψ lam h H_set)^[K] g) ν :=
    hLg_hol.integrable H.rho_lt_one ν
  have hnorm_int : Integrable ((normalizedTransferOp T ψ lam h)^[K] g) ν :=
    .of_bound (H.measurable_normalizedTransferOp_iterate hg_m K).aestronglyMeasurable
      (1 + R_rad) (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_normalizedTransferOp_iterate_le hg_sup K y))
  have hsub_le : |1 - picardEigProxy T ψ lam h ν K H_set u| ≤
      (K : ℝ) * ν.real H_set * (1 + R_rad) := by
    dsimp [picardEigProxy]
    rw [show (1 : ℝ) - ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x ∂ν =
        (∫ y, (normalizedTransferOp T ψ lam h)^[K] g y ∂ν) -
          ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x ∂ν by rw [hL_int_eq],
      ← integral_sub hnorm_int hLg_int]
    exact abs_integral_le_integral_abs.trans hdiff_int
  have hupper : picardEigProxy T ψ lam h ν K H_set u ≤ 1 := by
    calc picardEigProxy T ψ lam h ν K H_set u
        = ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x ∂ν := rfl
      _ ≤ ∫ y, (normalizedTransferOp T ψ lam h)^[K] g y ∂ν := by
          refine integral_mono hLg_int hnorm_int fun y ↦ ?_
          rw [puncturedTransferOp_iterate_eq hh_ne]
          exact H.normalizedTransferOp_iterate_mono (fun z ↦ by
            by_cases hz : z ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set K
            · rw [indicator_of_mem hz]
            · rw [indicator_of_notMem hz]; exact hu_nn z) K y
      _ = 1 := hL_int_eq
  exact ⟨by linarith [(abs_le.mp hsub_le).2], hupper, hsub_le⟩

omit [MeasurableSingletonClass β] in
private lemma scaleNorm_punctured_one_sub_one_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {C_wt : ℝ} (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {n K : ℕ} (hn : 1 ≤ n) {H_set : Set (OneSidedMarkovSpace T)}
    (hH_inv : ∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set)) :
    scaleNorm ρ n (fun x ↦ (puncturedTransferOp T ψ lam h H_set)^[K] (fun _ ↦ 1) x - 1) ≤
      1 + (C_wt + 2) / (1 - ρ) := by
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set L_H := puncturedTransferOp T ψ lam h H_set
  obtain ⟨hLY, _⟩ := H.lasota_yorke_and_var_punctured hC_wt hwt hn hH_inv
  obtain ⟨_, _, hL1_semi⟩ := hLY (isOneSidedHolder_const H.rho_pos 1) K
  have hL1_pt (x : OneSidedMarkovSpace T) : |L_H^[K] (fun _ ↦ 1) x - 1| ≤ 1 := by
    have h0 : 0 ≤ L_H^[K] (fun _ ↦ (1 : ℝ)) x := by
      rw [puncturedTransferOp_iterate_eq hh_ne]
      exact H.normalizedTransferOp_iterate_nonneg (fun z ↦ by
        by_cases hz : z ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set K <;> simp [hz]) K x
    have h1 := H.abs_puncturedTransferOp_iterate_le H_set zero_le_one
      (fun _ ↦ by rw [abs_one]) K x
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  have hsup1 : oneSidedSupNorm (fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hL1_pt x) zero_le_one
  have hsemi1 : oneSidedHolderSeminorm ρ (fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) =
      oneSidedHolderSeminorm ρ (L_H^[K] (fun _ ↦ 1)) := by
    have hvar_eq (m' : ℕ) : oneSidedVar m' (fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) =
        oneSidedVar m' (L_H^[K] (fun _ ↦ 1)) := by simp [oneSidedVar_def]
    simp [oneSidedHolderSeminorm_def, hvar_eq]
  rw [scaleNorm_def, hsemi1]
  have h1_sup : oneSidedSupNorm (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨_, rfl⟩; simp) zero_le_one
  rw [oneSidedHolderSeminorm_const, mul_zero, mul_zero, zero_add] at hL1_semi
  have hB_var : 0 ≤ (C_wt + 2) / (1 - ρ) :=
    div_nonneg (by linarith) (sub_nonneg.mpr H.rho_lt_one.le)
  have hB_le : (C_wt + 2) / (1 - ρ) *
      oneSidedSupNorm (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) ≤ (C_wt + 2) / (1 - ρ) := by
    nlinarith
  linarith

private lemma picardStepMap_mem_ball
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {B_var : ℝ} {n K : ℕ}
    {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    (hLY_hol : ∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f))
    (hL1_scale : scaleNorm ρ n
      (fun x ↦ (puncturedTransferOp T ψ lam h H_set)^[K] (fun _ ↦ 1) x - 1) ≤ 1 + B_var)
    {α₀ η : ℝ} (hα₀ : 0 < α₀) (hη0 : 0 ≤ η)
    (hcontr : ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] w) ∧
        scaleNorm ρ n ((puncturedTransferOp T ψ lam h H_set)^[K] w) ≤ η * scaleNorm ρ n w)
    (hδ_lo : (K : ℝ) * ν.real H_set * (1 + α₀⁻¹ * ((1 + B_var) + 1)) ≤ 1 - α₀)
    (hδ_half : (K : ℝ) * ν.real H_set * (1 + α₀⁻¹ * ((1 + B_var) + 1)) ≤ 1 / 2)
    (hη_half : η * (α₀⁻¹ * ((1 + B_var) + 1)) ≤ 1 / 2)
    {u : OneSidedMarkovSpace T → ℝ} (hu : PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) u) :
    PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) (picardStepMap T ψ lam h ν K H_set u) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set L_H := puncturedTransferOp T ψ lam h H_set
  let Λ := picardEigProxy T ψ lam h ν K H_set u
  have h1u_hol : IsOneSidedHolder ρ (fun y ↦ 1 + u y) :=
    (isOneSidedHolder_const H.rho_pos 1).add hu.1
  have hLu_hol : IsOneSidedHolder ρ (L_H^[K] (fun y ↦ 1 + u y)) := hLY_hol h1u_hol
  obtain ⟨hΛ_lo, _, hΛ_sub⟩ := picardEigProxy_bounds H hH_meas hδ_lo hu hLu_hol
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hα₀ hΛ_lo
  refine ⟨(hLu_hol.smul Λ⁻¹).sub (isOneSidedHolder_const H.rho_pos 1), ?_, ?_, ?_⟩
  · have hL_int : Integrable (L_H^[K] (fun y ↦ 1 + u y)) ν := hLu_hol.integrable H.rho_lt_one ν
    dsimp [picardStepMap]
    rw [integral_sub (hL_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, show ∫ x, L_H^[K] (fun y ↦ 1 + u y) x ∂ν = Λ
        from rfl, inv_mul_cancel₀ hΛ_pos.ne', sub_self]
  · intro x
    rw [show 1 + picardStepMap T ψ lam h ν K H_set u x =
        Λ⁻¹ * L_H^[K] (fun y ↦ 1 + u y) x from by dsimp [picardStepMap, Λ]; ring,
      puncturedTransferOp_iterate_eq hh_ne]
    exact mul_nonneg (inv_nonneg.mpr hΛ_pos.le)
      (H.normalizedTransferOp_iterate_nonneg (fun z ↦ by
        by_cases hz : z ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set K
        · rw [indicator_of_mem hz]; exact hu.2.2.1 z
        · rw [indicator_of_notMem hz]) K x)
  · have hΦ_eq : picardStepMap T ψ lam h ν K H_set u = Λ⁻¹ •
        ((fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) + (fun _ ↦ 1 - Λ) + L_H^[K] u) := funext fun x ↦ by
      have hsplit : L_H^[K] (fun y ↦ 1 + u y) x = L_H^[K] (fun _ ↦ 1) x + L_H^[K] u x := by
        rw [puncturedTransferOp_iterate_eq hh_ne, puncturedTransferOp_iterate_eq hh_ne,
          puncturedTransferOp_iterate_eq hh_ne,
          show (discreteSurvivalSet (oneSidedMarkovShift T) H_set K).indicator (fun y ↦ 1 + u y) =
              (discreteSurvivalSet (oneSidedMarkovShift T) H_set K).indicator (fun _ ↦ 1) +
                (discreteSurvivalSet (oneSidedMarkovShift T) H_set K).indicator u from
            funext fun z ↦ by
              by_cases hz : z ∈ discreteSurvivalSet (oneSidedMarkovShift T) H_set K <;> simp [hz],
          normalizedTransferOp_iterate_add hh_ne]
      dsimp [picardStepMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      change Λ⁻¹ * L_H^[K] (fun y ↦ 1 + u y) x - 1 =
        Λ⁻¹ * (L_H^[K] (fun _ ↦ 1) x - 1 + (1 - Λ) + L_H^[K] u x)
      rw [hsplit, show Λ⁻¹ * (L_H^[K] (fun _ ↦ 1) x - 1 + (1 - Λ) + L_H^[K] u x) =
          Λ⁻¹ * (L_H^[K] (fun _ ↦ 1) x + L_H^[K] u x) - Λ⁻¹ * Λ by ring,
        inv_mul_cancel₀ hΛ_pos.ne']
    have hL1_sub_hol : IsOneSidedHolder ρ (fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) :=
      (hLY_hol (isOneSidedHolder_const H.rho_pos 1)).sub (isOneSidedHolder_const H.rho_pos 1)
    obtain ⟨hLKu_hol, hLKu_le⟩ := hcontr hu.1 hu.2.1
    rw [hΦ_eq]
    refine (scaleNorm_smul_le Λ⁻¹
      ((hL1_sub_hol.add (isOneSidedHolder_const H.rho_pos (1 - Λ))).add hLKu_hol) n).trans ?_
    have hs1 :=
      scaleNorm_add_le (hL1_sub_hol.add (isOneSidedHolder_const H.rho_pos (1 - Λ))) hLKu_hol n
    have hs2 := scaleNorm_add_le hL1_sub_hol (isOneSidedHolder_const H.rho_pos (1 - Λ)) n
    have hs_c : scaleNorm ρ n (fun _ : OneSidedMarkovSpace T ↦ 1 - Λ) ≤ 1 / 2 :=
      (scaleNorm_const_le H.rho_pos n (1 - Λ)).trans (hΛ_sub.trans hδ_half)
    have hinv_le : |Λ⁻¹| ≤ α₀⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hΛ_pos)]; exact inv_anti₀ hα₀ hΛ_lo
    have hηu : η * scaleNorm ρ n u ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hu.2.2.2 hη0).trans hη_half
    calc |Λ⁻¹| * scaleNorm ρ n
            ((fun x ↦ L_H^[K] (fun _ ↦ 1) x - 1) + (fun _ ↦ 1 - Λ) + L_H^[K] u)
        ≤ α₀⁻¹ * (((1 + B_var) + 1 / 2) + 1 / 2) := by
          refine mul_le_mul hinv_le ?_ (scaleNorm_nonneg H.rho_pos n _) (inv_nonneg.mpr hα₀.le)
          exact hs1.trans (add_le_add (hs2.trans (add_le_add hL1_scale hs_c)) (hLKu_le.trans hηu))
      _ = α₀⁻¹ * ((1 + B_var) + 1) := by ring

private lemma picardStepMap_lipschitz
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {B_var : ℝ} (hB_var : 0 ≤ B_var) {n K : ℕ}
    {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    (hLY : ∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f) ∧
        oneSidedSupNorm ((puncturedTransferOp T ψ lam h H_set)^[K] f) ≤ oneSidedSupNorm f ∧
        ρ ^ n * oneSidedHolderSeminorm ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f) ≤
          ρ ^ K * (ρ ^ n * oneSidedHolderSeminorm ρ f) + B_var * oneSidedSupNorm f)
    {α₀ η : ℝ} (hα₀ : 0 < α₀)
    (hcontr : ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] w) ∧
        scaleNorm ρ n ((puncturedTransferOp T ψ lam h H_set)^[K] w) ≤ η * scaleNorm ρ n w)
    (hδ_lo : (K : ℝ) * ν.real H_set * (1 + α₀⁻¹ * ((1 + B_var) + 1)) ≤ 1 - α₀)
    (hcontr_sum : α₀⁻¹ * η +
      α₀⁻¹ ^ 2 * (1 + B_var) * (1 + α₀⁻¹ * ((1 + B_var) + 1)) * ((K : ℝ) * ν.real H_set) ≤
        1 / 2)
    {u₁ u₂ : OneSidedMarkovSpace T → ℝ}
    (hu₁ : PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) u₁)
    (hu₂ : PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) u₂) :
    scaleNorm ρ n (picardStepMap T ψ lam h ν K H_set u₁ - picardStepMap T ψ lam h ν K H_set u₂) ≤
      (1 / 2 : ℝ) * scaleNorm ρ n (u₁ - u₂) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set L_H := puncturedTransferOp T ψ lam h H_set
  let B_LY := 1 + B_var
  let R_rad := α₀⁻¹ * (B_LY + 1)
  let Λ₁ := picardEigProxy T ψ lam h ν K H_set u₁
  let Λ₂ := picardEigProxy T ψ lam h ν K H_set u₂
  have hB_LY : 1 ≤ B_LY := by dsimp [B_LY]; linarith
  obtain ⟨hL1u₁_hol, _, _⟩ := hLY ((isOneSidedHolder_const H.rho_pos 1).add hu₁.1)
  obtain ⟨hL1u₂_hol, hL1u₂_sup, hL1u₂_semi⟩ := hLY ((isOneSidedHolder_const H.rho_pos 1).add hu₂.1)
  obtain ⟨hΛ₁_lo, _, _⟩ := picardEigProxy_bounds H hH_meas hδ_lo hu₁ hL1u₁_hol
  obtain ⟨hΛ₂_lo, _, _⟩ := picardEigProxy_bounds H hH_meas hδ_lo hu₂ hL1u₂_hol
  have hΛ₁_pos : 0 < Λ₁ := lt_of_lt_of_le hα₀ hΛ₁_lo
  have hΛ₂_pos : 0 < Λ₂ := lt_of_lt_of_le hα₀ hΛ₂_lo
  have hsub_hol : IsOneSidedHolder ρ (u₁ - u₂) := hu₁.1.sub hu₂.1
  have hsub_int : ∫ x, (u₁ - u₂) x ∂ν = 0 := by
    dsimp only [Pi.sub_apply]
    rw [integral_sub (hu₁.1.integrable H.rho_lt_one ν) (hu₂.1.integrable H.rho_lt_one ν),
      hu₁.2.1, hu₂.2.1, sub_zero]
  have hLu_eq : (fun x ↦ L_H^[K] (fun y ↦ 1 + u₁ y) x - L_H^[K] (fun y ↦ 1 + u₂ y) x) =
      L_H^[K] (u₁ - u₂) := funext fun x ↦ by
    simpa [L_H] using (puncturedTransferOp_iterate_sub hh_ne H_set
      (fun y ↦ 1 + u₁ y) (fun y ↦ 1 + u₂ y) K x).symm.trans
      (congrArg (fun φ ↦ L_H^[K] φ x) (funext fun y ↦ by simp))
  have hΦ_diff_eq : picardStepMap T ψ lam h ν K H_set u₁ -
      picardStepMap T ψ lam h ν K H_set u₂ = Λ₁⁻¹ • L_H^[K] (u₁ - u₂) +
      (Λ₁⁻¹ - Λ₂⁻¹) • L_H^[K] (fun y ↦ 1 + u₂ y) := funext fun x ↦ by
    dsimp [picardStepMap, Λ₁, Λ₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : L_H^[K] (fun y ↦ 1 + u₁ y) x =
        L_H^[K] (u₁ - u₂) x + L_H^[K] (fun y ↦ 1 + u₂ y) x := by
      have hcf := congrFun hLu_eq x; linarith
    rw [h1]; ring
  obtain ⟨hLK_sub_hol, hLK_sub_le⟩ := hcontr hsub_hol hsub_int
  have hL1u₂_scale : scaleNorm ρ n (L_H^[K] (fun y ↦ 1 + u₂ y)) ≤ B_LY * (1 + R_rad) := by
    have h1u₂_scale : scaleNorm ρ n (fun y ↦ 1 + u₂ y) ≤ 1 + R_rad := by
      have hs := scaleNorm_add_le (isOneSidedHolder_const H.rho_pos (T := T) 1) hu₂.1 n
      have hs1 := (scaleNorm_const_le (T := T) H.rho_pos n 1).trans_eq abs_one
      exact hs.trans (by linarith [hu₂.2.2.2])
    have hρK : ρ ^ K ≤ 1 := pow_le_one₀ H.rho_pos.le H.rho_lt_one.le
    rw [scaleNorm_def]
    calc oneSidedSupNorm (L_H^[K] (fun y ↦ 1 + u₂ y)) +
            ρ ^ n * oneSidedHolderSeminorm ρ (L_H^[K] (fun y ↦ 1 + u₂ y))
        ≤ oneSidedSupNorm (fun y ↦ 1 + u₂ y) +
            (ρ ^ K * (ρ ^ n * oneSidedHolderSeminorm ρ (fun y ↦ 1 + u₂ y)) +
              B_var * oneSidedSupNorm (fun y ↦ 1 + u₂ y)) := add_le_add hL1u₂_sup hL1u₂_semi
      _ ≤ B_LY * oneSidedSupNorm (fun y ↦ 1 + u₂ y) +
            1 * (ρ ^ n * oneSidedHolderSeminorm ρ (fun y ↦ 1 + u₂ y)) := by
          have hm := mul_le_mul_of_nonneg_right hρK (mul_nonneg (pow_nonneg H.rho_pos.le n)
            (oneSidedHolderSeminorm_nonneg H.rho_pos (fun y ↦ 1 + u₂ y)))
          dsimp [B_LY]; rw [add_mul, one_mul]; linarith
      _ ≤ B_LY * scaleNorm ρ n (fun y ↦ 1 + u₂ y) := by
          have hm := mul_le_mul_of_nonneg_right hB_LY (mul_nonneg (pow_nonneg H.rho_pos.le n)
            (oneSidedHolderSeminorm_nonneg H.rho_pos (fun y ↦ 1 + u₂ y)))
          rw [scaleNorm_def, mul_add]; linarith
      _ ≤ B_LY * (1 + R_rad) := mul_le_mul_of_nonneg_left h1u₂_scale (by linarith)
  have hΛ_diff : |Λ₁ - Λ₂| ≤ (K : ℝ) * ν.real H_set * scaleNorm ρ n (u₁ - u₂) := by
    dsimp [Λ₁, Λ₂, picardEigProxy]
    have h1 : Integrable
        (fun x ↦ (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u₁ y) x) ν :=
      hL1u₁_hol.integrable H.rho_lt_one ν
    have h2 : Integrable
        (fun x ↦ (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u₂ y) x) ν :=
      hL1u₂_hol.integrable H.rho_lt_one ν
    rw [← integral_sub h1 h2,
      show (fun x ↦ (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u₁ y) x -
          (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + u₂ y) x) =
        L_H^[K] (u₁ - u₂) from hLu_eq]
    exact (abs_integral_puncturedTransferOp_iterate_le_of_integral_zero
        H hH_meas hsub_hol hsub_int).trans
      (mul_le_mul_of_nonneg_left (oneSidedSupNorm_le_scaleNorm H.rho_pos n _)
        (mul_nonneg (Nat.cast_nonneg K) measureReal_nonneg))
  have hinv_diff : |Λ₁⁻¹ - Λ₂⁻¹| ≤
      α₀⁻¹ ^ 2 * (K : ℝ) * ν.real H_set * scaleNorm ρ n (u₁ - u₂) := by
    have hid : Λ₁⁻¹ - Λ₂⁻¹ = (Λ₂ - Λ₁) / (Λ₁ * Λ₂) := by field_simp [hΛ₁_pos.ne', hΛ₂_pos.ne']
    rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hΛ₁_pos hΛ₂_pos), div_eq_inv_mul]
    have hinv_prod : (Λ₁ * Λ₂)⁻¹ ≤ α₀⁻¹ ^ 2 := by
      rw [sq, ← mul_inv]
      exact inv_anti₀ (mul_pos hα₀ hα₀) (mul_le_mul hΛ₁_lo hΛ₂_lo hα₀.le hΛ₁_pos.le)
    calc (Λ₁ * Λ₂)⁻¹ * |Λ₁ - Λ₂|
        ≤ α₀⁻¹ ^ 2 * ((K : ℝ) * ν.real H_set * scaleNorm ρ n (u₁ - u₂)) :=
          mul_le_mul hinv_prod hΛ_diff (abs_nonneg _) (by positivity)
      _ = α₀⁻¹ ^ 2 * (K : ℝ) * ν.real H_set * scaleNorm ρ n (u₁ - u₂) := by ring
  have hΛ₁_inv_le : |Λ₁⁻¹| ≤ α₀⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hΛ₁_pos)]; exact inv_anti₀ hα₀ hΛ₁_lo
  rw [hΦ_diff_eq]
  refine (scaleNorm_add_le (hLK_sub_hol.smul _) (hL1u₂_hol.smul _) n).trans ?_
  have ht1 := (scaleNorm_smul_le Λ₁⁻¹ hLK_sub_hol n).trans
    (mul_le_mul hΛ₁_inv_le hLK_sub_le (scaleNorm_nonneg H.rho_pos n _) (inv_nonneg.mpr hα₀.le))
  have ht2 := (scaleNorm_smul_le (Λ₁⁻¹ - Λ₂⁻¹) hL1u₂_hol n).trans
    (mul_le_mul hinv_diff hL1u₂_scale (scaleNorm_nonneg H.rho_pos n _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg K))
        measureReal_nonneg) (scaleNorm_nonneg H.rho_pos n _)))
  calc scaleNorm ρ n (Λ₁⁻¹ • L_H^[K] (u₁ - u₂)) +
          scaleNorm ρ n ((Λ₁⁻¹ - Λ₂⁻¹) • L_H^[K] (fun y ↦ 1 + u₂ y))
      ≤ α₀⁻¹ * (η * scaleNorm ρ n (u₁ - u₂)) +
          (α₀⁻¹ ^ 2 * (K : ℝ) * ν.real H_set * scaleNorm ρ n (u₁ - u₂)) *
            (B_LY * (1 + R_rad)) := add_le_add ht1 ht2
    _ = (α₀⁻¹ * η + α₀⁻¹ ^ 2 * B_LY * (1 + R_rad) * ((K : ℝ) * ν.real H_set)) *
          scaleNorm ρ n (u₁ - u₂) := by ring
    _ ≤ (1 / 2 : ℝ) * scaleNorm ρ n (u₁ - u₂) :=
        mul_le_mul_of_nonneg_right hcontr_sum (scaleNorm_nonneg H.rho_pos n _)

private lemma picardStepMap_fixed_of_tendsto
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {n K : ℕ} {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    (hLY_hol : ∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f))
    {R_rad α₀ : ℝ} (hα₀ : 0 < α₀) (hR_nn : 0 ≤ R_rad)
    (hδ_lo : (K : ℝ) * ν.real H_set * (1 + R_rad) ≤ 1 - α₀)
    (u : ℕ → OneSidedMarkovSpace T → ℝ) (uInf : OneSidedMarkovSpace T → ℝ)
    (hu_step : ∀ k, u (k + 1) = picardStepMap T ψ lam h ν K H_set (u k))
    (hu_inv : ∀ k, PicardBall ρ ν n R_rad (u k))
    (huInf_inv : PicardBall ρ ν n R_rad uInf)
    (hdist : ∀ k x, |u k x - uInf x| ≤ 2 * (1 / 2 : ℝ) ^ k * R_rad) :
    α₀ ≤ picardEigProxy T ψ lam h ν K H_set uInf ∧
      picardEigProxy T ψ lam h ν K H_set uInf ≤ 1 ∧
      |1 - picardEigProxy T ψ lam h ν K H_set uInf| ≤
        (1 + R_rad) * ((K : ℝ) * ν.real H_set) ∧
      ∀ x, (puncturedTransferOp T ψ lam h H_set)^[K] (fun y ↦ 1 + uInf y) x =
        picardEigProxy T ψ lam h ν K H_set uInf * (1 + uInf x) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set L_H := puncturedTransferOp T ψ lam h H_set
  let Λ := picardEigProxy T ψ lam h ν K H_set
  have hLuInf_hol : IsOneSidedHolder ρ (L_H^[K] (fun y ↦ 1 + uInf y)) :=
    hLY_hol ((isOneSidedHolder_const H.rho_pos 1).add huInf_inv.1)
  obtain ⟨hα_lo, hα_hi, hα_sub⟩ := picardEigProxy_bounds H hH_meas hδ_lo huInf_inv hLuInf_hol
  have hα_pos : 0 < Λ uInf := lt_of_lt_of_le hα₀ hα_lo
  have h_rate : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k * R_rad) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (2 : ℝ)).mul_const R_rad
  have hΛ_tend : Tendsto (fun k ↦ Λ (u k)) atTop (𝓝 (Λ uInf)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp h_rate).2 ε hε] with k hk
    rw [Real.dist_eq]
    have hdiff_eq : Λ (u k) - Λ uInf = ∫ x, L_H^[K] (u k - uInf) x ∂ν := by
      have hIntk : Integrable (L_H^[K] (fun y ↦ 1 + u k y)) ν :=
        (hLY_hol ((isOneSidedHolder_const H.rho_pos 1).add (hu_inv k).1)).integrable H.rho_lt_one ν
      have hIntInf : Integrable (L_H^[K] (fun y ↦ 1 + uInf y)) ν :=
        hLuInf_hol.integrable H.rho_lt_one ν
      change (∫ x, L_H^[K] (fun y ↦ 1 + u k y) x ∂ν) -
          (∫ x, L_H^[K] (fun y ↦ 1 + uInf y) x ∂ν) = _
      rw [← integral_sub hIntk hIntInf]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simpa [L_H] using (puncturedTransferOp_iterate_sub hh_ne H_set
        (fun y ↦ 1 + u k y) (fun y ↦ 1 + uInf y) K x).symm.trans
        (congrArg (fun φ ↦ L_H^[K] φ x) (funext fun y ↦ by simp))
    rw [hdiff_eq]
    have hint_k : Integrable (fun x ↦ |(u k - uInf) x|) ν :=
      ((hu_inv k).1.sub huInf_inv.1).integrable H.rho_lt_one ν |>.norm
    calc |∫ x, L_H^[K] (u k - uInf) x ∂ν|
        ≤ ∫ x, |L_H^[K] (u k - uInf) x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, |(u k - uInf) x| ∂ν :=
          H.integral_abs_puncturedTransferOp_iterate_le hH_meas
            (((hu_inv k).1.sub huInf_inv.1).measurable H.rho_lt_one)
            (B := 2 * (1 / 2 : ℝ) ^ k * R_rad)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)) hR_nn)
            (fun x ↦ hdist k x) K
      _ ≤ ∫ _, (2 * (1 / 2 : ℝ) ^ k * R_rad) ∂ν :=
          integral_mono hint_k (integrable_const _) fun x ↦ hdist k x
      _ = 2 * (1 / 2 : ℝ) ^ k * R_rad := by simp
      _ < ε := hk
  have hLK_tend (y : OneSidedMarkovSpace T) :
      Tendsto (fun k ↦ L_H^[K] (fun z ↦ 1 + u k z) y) atTop
        (𝓝 (L_H^[K] (fun z ↦ 1 + uInf z) y)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp h_rate).2 ε hε] with k hk
    rw [Real.dist_eq, show L_H^[K] (fun z ↦ 1 + u k z) y - L_H^[K] (fun z ↦ 1 + uInf z) y =
        L_H^[K] (u k - uInf) y from by
      simpa [L_H] using (puncturedTransferOp_iterate_sub hh_ne H_set
        (fun z ↦ 1 + u k z) (fun z ↦ 1 + uInf z) K y).symm.trans
        (congrArg (fun φ ↦ L_H^[K] φ y) (funext fun z ↦ by simp))]
    exact (H.abs_puncturedTransferOp_iterate_le H_set (B := 2 * (1 / 2 : ℝ) ^ k * R_rad)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)) hR_nn)
      (fun x ↦ hdist k x) K y).trans_lt hk
  have hu_tend (y : OneSidedMarkovSpace T) : Tendsto (fun k ↦ u k y) atTop (𝓝 (uInf y)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp h_rate).2 ε hε] with k hk
    rw [Real.dist_eq]; exact (hdist k y).trans_lt hk
  refine ⟨hα_lo, hα_hi, hα_sub.trans_eq (mul_comm _ _), fun x ↦ ?_⟩
  have hsucc : Tendsto (fun k ↦ u (k + 1) x) atTop (𝓝 (uInf x)) :=
    (hu_tend x).comp (tendsto_add_atTop_nat 1)
  have hΦ_tend : Tendsto (fun k ↦ picardStepMap T ψ lam h ν K H_set (u k) x) atTop
      (𝓝 (picardStepMap T ψ lam h ν K H_set uInf x)) :=
    ((hΛ_tend.inv₀ hα_pos.ne').mul (hLK_tend x)).sub tendsto_const_nhds
  rw [show (fun k ↦ u (k + 1) x) = fun k ↦ picardStepMap T ψ lam h ν K H_set (u k) x from
    funext fun k ↦ congrFun (hu_step k) x] at hsucc
  have hfix := tendsto_nhds_unique hΦ_tend hsucc
  dsimp [picardStepMap, Λ] at hfix
  have h2 : (Λ uInf)⁻¹ * L_H^[K] (fun y ↦ 1 + uInf y) x = 1 + uInf x := by linarith
  calc L_H^[K] (fun y ↦ 1 + uInf y) x
      = Λ uInf * ((Λ uInf)⁻¹ * L_H^[K] (fun y ↦ 1 + uInf y) x) := by field_simp [hα_pos.ne']
    _ = Λ uInf * (1 + uInf x) := by rw [h2]

private lemma integral_compl_survivalSet_eq_one_sub_eigval
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {K : ℕ} {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    {g : OneSidedMarkovSpace T → ℝ} (hg_hol : IsOneSidedHolder ρ g) (hg_int : ∫ x, g x ∂ν = 1)
    {α : ℝ} (heig : ∀ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x = α * g x) :
    1 - α = ∫ x in (discreteSurvivalSet (oneSidedMarkovShift T) H_set K)ᶜ, g x ∂ν := by
  have hprob_ν := H.isProbabilityMeasure_nu
  set S_K := discreteSurvivalSet (oneSidedMarkovShift T) H_set K
  have hS_meas : MeasurableSet S_K :=
    hH_meas.discreteSurvivalSet (measurable_oneSidedMarkovShift T) K
  have hg_L1 := hg_hol.integrable H.rho_lt_one ν
  have hind_m : Measurable (S_K.indicator g) := (hg_hol.measurable H.rho_lt_one).indicator hS_meas
  have hind_b : ∃ B, ∀ x, |S_K.indicator g x| ≤ B := ⟨oneSidedSupNorm g, fun x ↦ by
    by_cases hx : x ∈ S_K
    · rw [indicator_of_mem hx]; exact abs_apply_le_oneSidedSupNorm hg_hol x
    · rw [indicator_of_notMem hx, abs_zero]; exact oneSidedSupNorm_nonneg g⟩
  have h1 : α = ∫ x in S_K, g x ∂ν := by
    calc α = α * ∫ x, g x ∂ν := by rw [hg_int, mul_one]
      _ = ∫ x, α * g x ∂ν := (integral_const_mul α g).symm
      _ = ∫ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x ∂ν :=
          integral_congr_ae (.of_forall fun x ↦ (heig x).symm)
      _ = ∫ x, (normalizedTransferOp T ψ lam h)^[K] (S_K.indicator g) x ∂ν :=
          integral_congr_ae (.of_forall fun x ↦
            puncturedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne') H_set g K x)
      _ = ∫ x, S_K.indicator g x ∂ν := H.integral_normalizedTransferOp_iterate_eq hind_m hind_b K
      _ = ∫ x in S_K, g x ∂ν := integral_indicator hS_meas
  rw [← hg_int, ← integral_add_compl hS_meas hg_L1, h1]; ring

private lemma discreteEscapeRate_eq_neg_log_eigval_div_of_eigenpair
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {n K : ℕ} (hK : 1 ≤ K) {H_set : Set (OneSidedMarkovSpace T)} (hH_meas : MeasurableSet H_set)
    {η : ℝ}
    (hcontr : ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] w) ∧
        scaleNorm ρ n ((puncturedTransferOp T ψ lam h H_set)^[K] w) ≤ η * scaleNorm ρ n w)
    {R_rad α₀ : ℝ} (hα₀ : 0 < α₀)
    (hδ_ser : 2 * α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) ≤ 1 / 2)
    (hη_comb : η + (K : ℝ) * ν.real H_set * (1 + R_rad) ≤ α₀ / 2)
    {g : OneSidedMarkovSpace T → ℝ} (hg_hol : IsOneSidedHolder ρ g) (hg_int : ∫ x, g x ∂ν = 1)
    (hg_ball : scaleNorm ρ n (fun x ↦ g x - 1) ≤ R_rad)
    {α : ℝ} (hα_lo : α₀ ≤ α)
    (heig : ∀ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x = α * g x) :
    discreteEscapeRate ν (oneSidedMarkovShift T) H_set = ((-Real.log α / (K : ℝ) : ℝ) : EReal) := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set σ := oneSidedMarkovShift T
  set L_H := puncturedTransferOp T ψ lam h H_set
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀ hα_lo
  have hR_nn : 0 ≤ R_rad := (scaleNorm_nonneg H.rho_pos n _).trans hg_ball
  have hg_scale : scaleNorm ρ n g ≤ 1 + R_rad := by
    rw [show g = (fun _ ↦ (1 : ℝ)) + (fun x ↦ g x - 1) from funext fun x ↦ by simp]
    exact (scaleNorm_add_le (isOneSidedHolder_const H.rho_pos 1)
      (hg_hol.sub (isOneSidedHolder_const H.rho_pos 1)) n).trans
      (add_le_add ((scaleNorm_const_le H.rho_pos n 1).trans_eq abs_one) hg_ball)
  let seq : ℕ → ℝ × (OneSidedMarkovSpace T → ℝ) := Nat.rec (1, fun x ↦ 1 - g x) fun _ p ↦
    (α * p.1 + ∫ x, L_H^[K] p.2 x ∂ν, fun x ↦ L_H^[K] p.2 x - (∫ y, L_H^[K] p.2 y ∂ν) * g x)
  let c : ℕ → ℝ := fun q ↦ (seq q).1
  let w : ℕ → OneSidedMarkovSpace T → ℝ := fun q ↦ (seq q).2
  have hc0 : c 0 = 1 := rfl
  have hc_succ (q : ℕ) : c (q + 1) = α * c q + ∫ x, L_H^[K] (w q) x ∂ν := rfl
  have hw_succ (q : ℕ) :
      w (q + 1) = fun x ↦ L_H^[K] (w q) x - (∫ y, L_H^[K] (w q) y ∂ν) * g x := rfl
  have hseq_inv (q : ℕ) : IsOneSidedHolder ρ (w q) ∧ ∫ x, w q x ∂ν = 0 ∧
      (∀ x, L_H^[q * K] (fun _ ↦ 1) x = c q * g x + w q x) ∧
      scaleNorm ρ n (w q) ≤ (α₀ / 2) ^ q * R_rad := by
    induction q with
    | zero =>
      have hw0_hol := (isOneSidedHolder_const H.rho_pos 1).sub hg_hol
      have hw0_int : ∫ x, (1 - g x) ∂ν = 0 := by
        rw [integral_sub (integrable_const _) (hg_hol.integrable H.rho_lt_one ν),
          integral_const, probReal_univ, one_smul, hg_int, sub_self]
      have hw0_scale : scaleNorm ρ n (fun x ↦ 1 - g x) ≤ (α₀ / 2) ^ 0 * R_rad := by
        rw [pow_zero, one_mul, show (fun x ↦ 1 - g x) = (-1 : ℝ) • (fun x ↦ g x - 1) from
          funext fun x ↦ by dsimp; ring]
        exact (scaleNorm_smul_le (-1) (hg_hol.sub (isOneSidedHolder_const H.rho_pos 1)) n).trans
          (by rw [abs_neg, abs_one, one_mul]; exact hg_ball)
      exact ⟨hw0_hol, hw0_int, fun x ↦ by simp [c, w, seq], hw0_scale⟩
    | succ q ih =>
      obtain ⟨hwq_hol, hwq_int, hrep, hwq_scale⟩ := ih
      obtain ⟨hLKw_hol, hLKw_scale⟩ := hcontr hwq_hol hwq_int
      set d := ∫ x, L_H^[K] (w q) x ∂ν
      have hd_abs : |d| ≤ (K : ℝ) * ν.real H_set * scaleNorm ρ n (w q) :=
        (abs_integral_puncturedTransferOp_iterate_le_of_integral_zero H hH_meas hwq_hol
          hwq_int).trans (mul_le_mul_of_nonneg_left (oneSidedSupNorm_le_scaleNorm H.rho_pos n _)
            (mul_nonneg (Nat.cast_nonneg K) measureReal_nonneg))
      refine ⟨hLKw_hol.sub (hg_hol.smul d), ?_, ?_, ?_⟩
      · rw [hw_succ q, integral_sub (hLKw_hol.integrable H.rho_lt_one ν)
            ((hg_hol.integrable H.rho_lt_one ν).const_mul d), integral_const_mul, hg_int,
          mul_one, sub_self]
      · intro x
        rw [show (q + 1) * K = K + q * K by ring, Function.iterate_add_apply,
          show L_H^[q * K] (fun _ ↦ 1) = c q • g + w q from funext hrep,
          puncturedTransferOp_iterate_add hh_ne, puncturedTransferOp_iterate_smul hh_ne,
          heig x, hc_succ q, hw_succ q]
        dsimp [d]; ring
      · rw [hw_succ q, show (fun x ↦ L_H^[K] (w q) x - d * g x) = L_H^[K] (w q) - d • g from rfl]
        refine (scaleNorm_sub_le hLKw_hol (hg_hol.smul d) n).trans ?_
        have hs_g := (scaleNorm_smul_le d hg_hol n).trans
          (mul_le_mul_of_nonneg_left hg_scale (abs_nonneg d))
        calc scaleNorm ρ n (L_H^[K] (w q)) + scaleNorm ρ n (d • g)
            ≤ η * scaleNorm ρ n (w q) + ((K : ℝ) * ν.real H_set * scaleNorm ρ n (w q)) *
                (1 + R_rad) := add_le_add hLKw_scale
                (hs_g.trans (mul_le_mul_of_nonneg_right hd_abs (by linarith)))
          _ = (η + (K : ℝ) * ν.real H_set * (1 + R_rad)) * scaleNorm ρ n (w q) := by ring
          _ ≤ (α₀ / 2) * ((α₀ / 2) ^ q * R_rad) :=
              mul_le_mul hη_comb hwq_scale (scaleNorm_nonneg H.rho_pos n _) (by positivity)
          _ = (α₀ / 2) ^ (q + 1) * R_rad := by rw [pow_succ']; ring
  have hc_meas (q : ℕ) : c q = ν.real (discreteSurvivalSet σ H_set (q * K)) := by
    obtain ⟨hwq_hol, hwq_int, hrep, _⟩ := hseq_inv q
    have hint := H.integral_puncturedTransferOp_iterate_one hH_meas (q * K)
    rw [show ∫ y, L_H^[q * K] (fun _ ↦ 1) y ∂ν = ∫ y, (c q * g y + w q y) ∂ν from
        integral_congr_ae (.of_forall hrep),
      integral_add ((hg_hol.integrable H.rho_lt_one ν).const_mul _)
        (hwq_hol.integrable H.rho_lt_one ν),
      integral_const_mul, hg_int, mul_one, hwq_int, add_zero] at hint
    simpa [σ] using hint
  have hc_ratio (q : ℕ) :
      c q / α ^ q - 1 = ∑ i ∈ Finset.range q, α⁻¹ ^ (i + 1) * ∫ x, L_H^[K] (w i) x ∂ν := by
    induction q with
    | zero => simp [hc0]
    | succ q ih =>
      rw [Finset.sum_range_succ, ← ih, hc_succ q, pow_succ]
      simp only [inv_pow]; field_simp [hα_pos.ne']; ring
  have hd_i (i : ℕ) : |∫ x, L_H^[K] (w i) x ∂ν| ≤
      (K : ℝ) * ν.real H_set * ((α₀ / 2) ^ i * R_rad) := by
    obtain ⟨hwi_hol, hwi_int, _, hwi_scale⟩ := hseq_inv i
    exact (abs_integral_puncturedTransferOp_iterate_le_of_integral_zero H hH_meas hwi_hol
      hwi_int).trans (mul_le_mul_of_nonneg_left
        ((oneSidedSupNorm_le_scaleNorm H.rho_pos n _).trans hwi_scale)
        (mul_nonneg (Nat.cast_nonneg K) measureReal_nonneg))
  have hsum_le (q : ℕ) : |c q / α ^ q - 1| ≤ 1 / 2 := by
    rw [hc_ratio q]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hα_inv_le : α⁻¹ ≤ α₀⁻¹ := inv_anti₀ hα₀ hα_lo
    have hterm (i : ℕ) : |α⁻¹ ^ (i + 1) * ∫ x, L_H^[K] (w i) x ∂ν| ≤
        α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * (1 / 2 : ℝ) ^ i := by
      rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hα_pos) _)]
      have hpow_le : α⁻¹ ^ (i + 1) ≤ α₀⁻¹ * α₀⁻¹ ^ i := by
        rw [pow_succ']; exact mul_le_mul hα_inv_le
          (pow_le_pow_left₀ (inv_nonneg.mpr hα_pos.le) hα_inv_le i) (by positivity) (by positivity)
      calc α⁻¹ ^ (i + 1) * |∫ x, L_H^[K] (w i) x ∂ν|
          ≤ (α₀⁻¹ * α₀⁻¹ ^ i) * ((K : ℝ) * ν.real H_set * ((α₀ / 2) ^ i * R_rad)) :=
            mul_le_mul hpow_le (hd_i i) (abs_nonneg _) (by positivity)
        _ = α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * (α₀⁻¹ * (α₀ / 2)) ^ i := by
            rw [mul_pow]; ring
        _ = α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * (1 / 2 : ℝ) ^ i := by
            rw [show α₀⁻¹ * (α₀ / 2) = 1 / 2 by field_simp [hα₀.ne']]
    have hgeom : ∑ i ∈ Finset.range q, (1 / 2 : ℝ) ^ i ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := by positivity
      have h_eq : ((1 / 2 : ℝ) ^ q - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ q) := by ring
      linarith
    calc ∑ i ∈ Finset.range q, |α⁻¹ ^ (i + 1) * ∫ x, L_H^[K] (w i) x ∂ν|
        ≤ ∑ i ∈ Finset.range q, α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * ∑ i ∈ Finset.range q, (1 / 2 : ℝ) ^ i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ α₀⁻¹ * ((K : ℝ) * ν.real H_set * R_rad) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hsurv_bounds (q : ℕ) :
      (1 / 2 : ℝ) * α ^ q ≤ ν.real (discreteSurvivalSet σ H_set (q * K)) ∧
        ν.real (discreteSurvivalSet σ H_set (q * K)) ≤ (3 / 2 : ℝ) * α ^ q := by
    rw [← hc_meas q]
    have h1 := abs_le.mp (hsum_le q)
    have hαq : 0 < α ^ q := pow_pos hα_pos q
    exact ⟨by linarith [(le_div_iff₀ hαq).mp (by linarith : 1 / 2 ≤ c q / α ^ q)],
      by linarith [(div_le_iff₀ hαq).mp (by linarith : c q / α ^ q ≤ 3 / 2)]⟩
  have hlog_tend :
      Tendsto (fun q : ℕ ↦ ((1 / (q : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σ H_set (q * K))
        atTop (𝓝 (Real.log α : EReal)) := by
    let f : ℕ → ℝ := fun q ↦ (1 / (q : ℝ)) * Real.log (ν.real (discreteSurvivalSet σ H_set (q * K)))
    have hf_tend : Tendsto f atTop (𝓝 (Real.log α)) := by
      have hlo_t : Tendsto (fun q : ℕ ↦ Real.log (1 / 2) / (q : ℝ) + Real.log α)
          atTop (𝓝 (Real.log α)) := by
        simpa [zero_add] using ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop
          tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log α))
      have hhi_t : Tendsto (fun q : ℕ ↦ Real.log (3 / 2) / (q : ℝ) + Real.log α)
          atTop (𝓝 (Real.log α)) := by
        simpa [zero_add] using ((tendsto_const_nhds (x := Real.log (3 / 2))).div_atTop
          tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log α))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
        (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
      · have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hlog := Real.log_le_log (mul_pos (by norm_num) (pow_pos hα_pos q)) (hsurv_bounds q).1
        rw [Real.log_mul (by norm_num) (pow_pos hα_pos q).ne', Real.log_pow] at hlog
        calc Real.log (1 / 2) / (q : ℝ) + Real.log α
            = (1 / (q : ℝ)) * (Real.log (1 / 2) + (q : ℝ) * Real.log α) := by field_simp [hq0.ne']
          _ ≤ f q := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hq0.le)
      · have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hpos_m : 0 < ν.real (discreteSurvivalSet σ H_set (q * K)) :=
          lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hα_pos q)) (hsurv_bounds q).1
        have hlog := Real.log_le_log hpos_m (hsurv_bounds q).2
        rw [Real.log_mul (by norm_num) (pow_pos hα_pos q).ne', Real.log_pow] at hlog
        calc f q ≤ (1 / (q : ℝ)) * (Real.log (3 / 2) + (q : ℝ) * Real.log α) :=
              mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hq0.le)
          _ = Real.log (3 / 2) / (q : ℝ) + Real.log α := by field_simp [hq0.ne']
    refine (EReal.tendsto_coe.mpr hf_tend).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hpos_m : 0 < ν.real (discreteSurvivalSet σ H_set (q * K)) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hα_pos q)) (hsurv_bounds q).1
    have hne0 : ν (discreteSurvivalSet σ H_set (q * K)) ≠ 0 := by
      intro hz; simp [Measure.real, hz] at hpos_m
    rw [discreteLogSurvival_eq_coe_log hne0 (measure_ne_top ν _), ← EReal.coe_mul]
  rw [discreteEscapeRate_eq_one_div_mul_of_step hK, hlog_tend.limsup_eq,
    ← EReal.coe_neg, ← EReal.coe_mul]
  congr 1; ring

/-- Existence of a nonnegative Hölder eigenfunction `g` (`∫ g dν = 1`, `scaleNorm ρ n (g - 1) ≤ R`),
eigenvalue `α ∈ [α₀, 1]` with `|1 - α| ≤ (1 + R) * (K * ν.real H_set)`, and escape rate
`-Real.log α / K` for `puncturedTransferOp T ψ lam h H_set` at horizon `K ≥ 1` whenever the
`K`-th punctured iterate contracts `ker(ν)` sufficiently strongly and `K * ν.real H_set` is
sufficiently small. -/
public theorem exists_punctured_eigenpair_of_small_hole
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {C_wt : ℝ} (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y : OneSidedMarkovSpace T}, OneSidedAgreesUpTo k x y →
      ∑ a : β, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x -
        branchWeight T (ruelleNormalizedWeight T ψ lam h) a y| ≤ C_wt * ρ ^ k)
    {α₀ : ℝ} (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) :
    ∃ R > 0, ∃ δ₀ > 0, ∃ η₀ > 0,
      ∀ {n K : ℕ}, 1 ≤ n → 1 ≤ K →
        ∀ {H_set : Set (OneSidedMarkovSpace T)}, MeasurableSet H_set →
        (∀ u v : OneSidedMarkovSpace T, OneSidedAgreesUpTo n u v → (u ∈ H_set ↔ v ∈ H_set)) →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ η₀ → (K : ℝ) * ν.real H_set ≤ δ₀ →
        (∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
          IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] w) ∧
            scaleNorm ρ n ((puncturedTransferOp T ψ lam h H_set)^[K] w) ≤ η * scaleNorm ρ n w) →
        ∃ (g : OneSidedMarkovSpace T → ℝ) (α : ℝ),
          IsOneSidedHolder ρ g ∧
          (∀ x, 0 ≤ g x) ∧
          ∫ x, g x ∂ν = 1 ∧
          scaleNorm ρ n (fun x ↦ g x - 1) ≤ R ∧
          α₀ ≤ α ∧ α ≤ 1 ∧
          |1 - α| ≤ (1 + R) * ((K : ℝ) * ν.real H_set) ∧
          (∀ x, (puncturedTransferOp T ψ lam h H_set)^[K] g x = α * g x) ∧
          (1 - α = ∫ x in (discreteSurvivalSet (oneSidedMarkovShift T) H_set K)ᶜ, g x ∂ν) ∧
          discreteEscapeRate ν (oneSidedMarkovShift T) H_set =
            ((-Real.log α / (K : ℝ) : ℝ) : EReal) := by
  let B_var : ℝ := (C_wt + 2) / (1 - ρ)
  let B_LY : ℝ := 1 + B_var
  let R : ℝ := α₀⁻¹ * (B_LY + 1)
  have hB_var : 0 ≤ B_var := div_nonneg (by linarith) (sub_nonneg.mpr H.rho_lt_one.le)
  have hB_LY : 1 ≤ B_LY := by dsimp [B_LY]; linarith
  have hR_pos : 0 < R := mul_pos (inv_pos.mpr hα₀0) (by linarith)
  let δ₀ : ℝ := min ((1 - α₀) / (1 + R))
    (min ((α₀ / 4) / (1 + R)) (α₀ ^ 2 / (4 * B_LY * (1 + R))))
  let η₀ : ℝ := min (1 / (2 * R)) (α₀ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (div_pos (sub_pos.mpr hα₀1) (by linarith))
    (lt_min (div_pos (by linarith) (by linarith)) (div_pos (pow_pos hα₀0 2) (by positivity)))
  have hη₀_pos : 0 < η₀ := lt_min (div_pos one_pos (by linarith)) (by linarith)
  refine ⟨R, hR_pos, δ₀, hδ₀_pos, η₀, hη₀_pos, ?_⟩
  intro n K hn hK H_set hH_meas hH_inv η hη0 hη_le hδ_le hcontr
  have hprob_ν := H.isProbabilityMeasure_nu
  have hδ_lo : (K : ℝ) * ν.real H_set * (1 + R) ≤ 1 - α₀ :=
    (le_div_iff₀ (by linarith : 0 < 1 + R)).mp (hδ_le.trans (min_le_left _ _))
  have hδ_qtr : (K : ℝ) * ν.real H_set * (1 + R) ≤ α₀ / 4 :=
    (le_div_iff₀ (by linarith : 0 < 1 + R)).mp
      (hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_half : (K : ℝ) * ν.real H_set * (1 + R) ≤ 1 / 2 := hδ_qtr.trans (by linarith)
  have hδ_ser : 2 * α₀⁻¹ * ((K : ℝ) * ν.real H_set * R) ≤ 1 / 2 := by
    have hKν_nn : 0 ≤ (K : ℝ) * ν.real H_set := mul_nonneg (Nat.cast_nonneg K) measureReal_nonneg
    have hR_le : (K : ℝ) * ν.real H_set * R ≤ α₀ / 4 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hKν_nn).trans hδ_qtr
    calc 2 * α₀⁻¹ * ((K : ℝ) * ν.real H_set * R) ≤ 2 * α₀⁻¹ * (α₀ / 4) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = 1 / 2 := by field_simp [hα₀0.ne']; norm_num
  have hη_half : η * R ≤ 1 / 2 := by
    calc η * R ≤ (1 / (2 * R)) * R :=
          mul_le_mul_of_nonneg_right (hη_le.trans (min_le_left _ _)) hR_pos.le
      _ = 1 / 2 := by field_simp [hR_pos.ne']
  have hη_comb : η + (K : ℝ) * ν.real H_set * (1 + R) ≤ α₀ / 2 :=
    by linarith [hη_le.trans (min_le_right _ _)]
  have hcontr_sum : α₀⁻¹ * η + α₀⁻¹ ^ 2 * B_LY * (1 + R) * ((K : ℝ) * ν.real H_set) ≤ 1 / 2 := by
    have h1 : α₀⁻¹ * η ≤ 1 / 4 := by
      calc α₀⁻¹ * η ≤ α₀⁻¹ * (α₀ / 4) :=
            mul_le_mul_of_nonneg_left (hη_le.trans (min_le_right _ _)) (inv_nonneg.mpr hα₀0.le)
        _ = 1 / 4 := by field_simp [hα₀0.ne']
    have hδ_3 : (K : ℝ) * ν.real H_set * (4 * B_LY * (1 + R)) ≤ α₀ ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < 4 * B_LY * (1 + R))).mp
        (hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : α₀⁻¹ ^ 2 * B_LY * (1 + R) * ((K : ℝ) * ν.real H_set) ≤ 1 / 4 := by
      calc α₀⁻¹ ^ 2 * B_LY * (1 + R) * ((K : ℝ) * ν.real H_set)
          = (α₀ ^ 2)⁻¹ / 4 * ((K : ℝ) * ν.real H_set * (4 * B_LY * (1 + R))) := by ring
        _ ≤ (α₀ ^ 2)⁻¹ / 4 * α₀ ^ 2 := mul_le_mul_of_nonneg_left hδ_3 (by positivity)
        _ = 1 / 4 := by field_simp [hα₀0.ne']
    linarith
  obtain ⟨hLY, _⟩ := H.lasota_yorke_and_var_punctured hC_wt hwt hn hH_inv
  have hLY_K : ∀ {f : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ f →
      IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f) ∧
        oneSidedSupNorm ((puncturedTransferOp T ψ lam h H_set)^[K] f) ≤ oneSidedSupNorm f ∧
        ρ ^ n * oneSidedHolderSeminorm ρ ((puncturedTransferOp T ψ lam h H_set)^[K] f) ≤
          ρ ^ K * (ρ ^ n * oneSidedHolderSeminorm ρ f) + B_var * oneSidedSupNorm f :=
    fun hf ↦ hLY hf K
  have hL1_scale := scaleNorm_punctured_one_sub_one_le H hC_wt hwt hn (K := K) hH_inv
  let Φ := picardStepMap T ψ lam h ν K H_set
  let u : ℕ → OneSidedMarkovSpace T → ℝ := Nat.rec 0 fun _ f ↦ Φ f
  have hu_succ (k : ℕ) : u (k + 1) = Φ (u k) := rfl
  have hu_inv (k : ℕ) : PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) (u k) := by
    induction k with
    | zero =>
      change PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1)) (0 : OneSidedMarkovSpace T → ℝ)
      refine ⟨isOneSidedHolder_zero H.rho_pos, integral_zero _ _,
        fun _ ↦ by simp only [Pi.zero_apply, add_zero, zero_le_one], ?_⟩
      exact (scaleNorm_const_le H.rho_pos n (0 : ℝ)).trans
        (by simpa [R, B_LY, abs_zero] using hR_pos.le)
    | succ k ih =>
      rw [hu_succ]
      change PicardBall ρ ν n (α₀⁻¹ * ((1 + B_var) + 1))
        (picardStepMap T ψ lam h ν K H_set (u k))
      exact picardStepMap_mem_ball H hH_meas (fun {f} hf ↦ (hLY_K hf).1) hL1_scale
        hα₀0 hη0 hcontr hδ_lo hδ_half hη_half ih
  have hu_step (k : ℕ) : scaleNorm ρ n (u (k + 1) - u k) ≤ (1 / 2 : ℝ) ^ k * R := by
    induction k with
    | zero => rw [pow_zero, one_mul]; simpa [u] using (hu_inv 1).2.2.2
    | succ k ih =>
      have hlip := picardStepMap_lipschitz H hB_var hH_meas hLY_K hα₀0 hcontr hδ_lo hcontr_sum
        (hu_inv (k + 1)) (hu_inv k)
      change scaleNorm ρ n (Φ (u (k + 1)) - Φ (u k)) ≤ (1 / 2 : ℝ) * scaleNorm ρ n (u (k + 1) - u k)
        at hlip
      rw [← hu_succ (k + 1), ← hu_succ k] at hlip
      rw [pow_succ', mul_assoc]
      exact hlip.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  obtain ⟨uInf, huInf_hol, huInf_ball, _, hdist_raw⟩ :=
    exists_holder_of_cauchy_scaleNorm H.rho_pos n (R := R) (C := R) (q := 1 / 2)
      (by norm_num) (by norm_num) u (fun k ↦ (hu_inv k).1) (fun k ↦ (hu_inv k).2.2.2) hu_step
  have huInf_int : ∫ x, uInf x ∂ν = 0 :=
    integral_eq_of_isOneSidedHolder_of_geom_bound H.rho_lt_one (by norm_num) (by norm_num)
      u uInf (fun k ↦ (hu_inv k).1) huInf_hol hdist_raw (fun k ↦ (hu_inv k).2.1)
  have huInf_nn (x : OneSidedMarkovSpace T) : 0 ≤ 1 + uInf x := by
    have hlo := le_apply_of_geom_bound (by norm_num) (by norm_num) hdist_raw
      (c := -1) (fun k x ↦ by linarith [(hu_inv k).2.2.1 x]) x
    linarith
  have hdist (k : ℕ) (x : OneSidedMarkovSpace T) : |u k x - uInf x| ≤ 2 * (1 / 2 : ℝ) ^ k * R :=
    (hdist_raw k x).trans_eq (by norm_num)
  obtain ⟨hα_lo, hα_hi, hα_sub, heig⟩ := picardStepMap_fixed_of_tendsto H hH_meas
    (fun hf ↦ (hLY_K hf).1) hα₀0 hR_pos.le hδ_lo u uInf hu_succ hu_inv
    ⟨huInf_hol, huInf_int, huInf_nn, huInf_ball⟩ hdist
  set g : OneSidedMarkovSpace T → ℝ := fun x ↦ 1 + uInf x
  set α : ℝ := picardEigProxy T ψ lam h ν K H_set uInf
  have hg_hol : IsOneSidedHolder ρ g := (isOneSidedHolder_const H.rho_pos 1).add huInf_hol
  have hg_int : ∫ x, g x ∂ν = 1 := by
    dsimp [g]
    rw [integral_add (integrable_const _) (huInf_hol.integrable H.rho_lt_one ν),
      integral_const, probReal_univ, one_smul, huInf_int, add_zero]
  have hg_ball : scaleNorm ρ n (fun x ↦ g x - 1) ≤ R := by
    simpa [g, sub_eq_add_neg] using huInf_ball
  exact ⟨g, α, hg_hol, huInf_nn, hg_int, hg_ball, hα_lo, hα_hi, hα_sub, heig,
    integral_compl_survivalSet_eq_one_sub_eigval H hH_meas hg_hol hg_int heig,
    discreteEscapeRate_eq_neg_log_eigval_div_of_eigenpair H hK hH_meas hcontr hα₀0 hδ_ser hη_comb
      hg_hol hg_int hg_ball hα_lo heig⟩

end IsRuelleGibbsEquilibrium

end PicardAndEigenpair

section BoundarySurvivalAndMainApprox

variable {β : Type*} [Fintype β] [MeasurableSpace β] [TopologicalSpace β]
  [MeasurableSingletonClass β]
  {T : β → β → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

namespace IsRuelleGibbsEquilibrium

private lemma measureReal_compl_survivalSet_inter_preimage_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {C_kern : ℝ} (hC_kern : 0 < C_kern)
    (hkern : ∀ (k : ℕ) (w : Fin k → β) (y : OneSidedMarkovSpace T),
      (normalizedTransferOp T ψ lam h)^[k]
          ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) y ≤
        C_kern * ν.real (oneSidedCylinder T w))
    {C₀ θ₀ : ℝ}
    (hcyl_dec : ∀ (s : ℕ) (w : Fin s → β), ν.real (oneSidedCylinder T w) ≤ C₀ * θ₀ ^ s)
    {I_set : Set (OneSidedMarkovSpace T)} (hI_meas : MeasurableSet I_set)
    {z : OneSidedMarkovSpace T} {m_cyl : ℕ}
    (hsub : I_set ⊆ oneSidedCylinder T (fun j : Fin m_cyl ↦ z.1 j.1))
    {K : ℕ} (hm_le : m_cyl ≤ K) :
    ν.real ((discreteSurvivalSet (oneSidedMarkovShift T) I_set K)ᶜ ∩
        (oneSidedMarkovShift T)^[K] ⁻¹'
          (discreteSurvivalSet (oneSidedMarkovShift T) I_set K)ᶜ) ≤
      ((K : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ m_cyl + (m_cyl : ℝ)) * ν.real I_set := by
  have hprob_ν := H.isProbabilityMeasure_nu
  have hmp_ν := H.measurePreserving_oneSidedMarkovShift_nu
  set σ := oneSidedMarkovShift T
  set S_K := discreteSurvivalSet σ I_set K
  have hC₀θ_nn : 0 ≤ C₀ * θ₀ ^ m_cyl :=
    measureReal_nonneg.trans (hcyl_dec m_cyl (fun t : Fin m_cyl ↦ z.1 t.1))
  have hcov : S_Kᶜ ∩ σ^[K] ⁻¹' S_Kᶜ ⊆
      (⋃ i ∈ Finset.range (K - m_cyl), ⋃ j ∈ Finset.range K,
        (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set)) ∪
      (⋃ i ∈ Finset.Ico (K - m_cyl) K, σ^[i] ⁻¹' I_set) := by
    intro x ⟨hx1, hx2⟩
    simp only [S_K, Set.mem_preimage, mem_compl_iff, mem_discreteSurvivalSet_iff, not_forall,
      not_not] at hx1 hx2
    obtain ⟨i, hiK, hxi⟩ := hx1
    by_cases him : i < K - m_cyl
    · obtain ⟨j, hjK, hxj⟩ := hx2
      rw [← Function.iterate_add_apply, Nat.add_comm] at hxj
      exact Or.inl (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr him,
        mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjK, hxi, hxj⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt him, hiK⟩, hxi⟩)
  have hpair (i : ℕ) (hi : i < K - m_cyl) (j : ℕ) :
      ν.real (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set) ≤
        C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set := by
    have hr_ge : m_cyl ≤ K + j - i := by omega
    have hpre_eq : σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set =
        σ^[i] ⁻¹' (I_set ∩ σ^[K + j - i] ⁻¹' I_set) := by
      ext x; simp only [mem_inter_iff, Set.mem_preimage]
      rw [← Function.iterate_add_apply, show K + j - i + i = K + j by omega]
    have hmp_eq : ν.real (σ^[i] ⁻¹' (I_set ∩ σ^[K + j - i] ⁻¹' I_set)) =
        ν.real (I_set ∩ σ^[K + j - i] ⁻¹' I_set) := by
      have hm := hI_meas.inter (((measurable_oneSidedMarkovShift T).iterate (K + j - i)) hI_meas)
      rw [Measure.real_def, (hmp_ν.iterate i).measure_preimage hm.nullMeasurableSet,
        ← Measure.real_def]
    rw [hpre_eq, hmp_eq]
    have hkb := measureReal_inter_preimage_shift_le H hkern hI_meas hsub (K + j - i)
    rw [min_eq_right hr_ge] at hkb
    calc ν.real (I_set ∩ σ^[K + j - i] ⁻¹' I_set)
        ≤ C_kern * ν.real (oneSidedCylinder T (fun t : Fin m_cyl ↦ z.1 t.1)) * ν.real I_set := hkb
      _ ≤ C_kern * (C₀ * θ₀ ^ m_cyl) * ν.real I_set := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcyl_dec m_cyl _) hC_kern.le) measureReal_nonneg
      _ = C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set := by ring
  have hpart1 : ν.real (⋃ i ∈ Finset.range (K - m_cyl), ⋃ j ∈ Finset.range K,
      (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set)) ≤
      (K : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set := by
    have hcoeff_nn : 0 ≤ (K : ℝ) * (C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set) :=
      mul_nonneg (Nat.cast_nonneg K)
        (mul_nonneg (by rw [mul_assoc]; exact mul_nonneg hC_kern.le hC₀θ_nn) measureReal_nonneg)
    calc ν.real (⋃ i ∈ Finset.range (K - m_cyl), ⋃ j ∈ Finset.range K,
            (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set))
        ≤ ∑ i ∈ Finset.range (K - m_cyl),
            ν.real (⋃ j ∈ Finset.range K, (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set)) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range (K - m_cyl), ∑ j ∈ Finset.range K,
            ν.real (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range (K - m_cyl), ∑ _ ∈ Finset.range K,
            (C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set) :=
          Finset.sum_le_sum fun i hi ↦
            Finset.sum_le_sum fun j _ ↦ hpair i (Finset.mem_range.mp hi) j
      _ = ((K - m_cyl : ℕ) : ℝ) * ((K : ℝ) * (C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((K : ℝ) * (C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K m_cyl) hcoeff_nn
      _ = (K : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ m_cyl * ν.real I_set := by ring
  have hpart2 : ν.real (⋃ i ∈ Finset.Ico (K - m_cyl) K, σ^[i] ⁻¹' I_set) ≤
      (m_cyl : ℝ) * ν.real I_set := by
    calc ν.real (⋃ i ∈ Finset.Ico (K - m_cyl) K, σ^[i] ⁻¹' I_set)
        ≤ ∑ i ∈ Finset.Ico (K - m_cyl) K, ν.real (σ^[i] ⁻¹' I_set) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.Ico (K - m_cyl) K, ν.real I_set := Finset.sum_congr rfl fun i _ ↦ by
          rw [Measure.real_def, (hmp_ν.iterate i).measure_preimage hI_meas.nullMeasurableSet,
            ← Measure.real_def]
      _ = (m_cyl : ℝ) * ν.real I_set := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show K - (K - m_cyl) = m_cyl by omega]
  calc ν.real (S_Kᶜ ∩ σ^[K] ⁻¹' S_Kᶜ)
      ≤ ν.real ((⋃ i ∈ Finset.range (K - m_cyl), ⋃ j ∈ Finset.range K,
            (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set)) ∪
          (⋃ i ∈ Finset.Ico (K - m_cyl) K, σ^[i] ⁻¹' I_set)) := measureReal_mono hcov
    _ ≤ ν.real (⋃ i ∈ Finset.range (K - m_cyl), ⋃ j ∈ Finset.range K,
            (σ^[i] ⁻¹' I_set ∩ σ^[K + j] ⁻¹' I_set)) +
          ν.real (⋃ i ∈ Finset.Ico (K - m_cyl) K, σ^[i] ⁻¹' I_set) := measureReal_union_le _ _
    _ ≤ ((K : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ m_cyl + (m_cyl : ℝ)) * ν.real I_set := by linarith

private lemma abs_one_sub_eigval_sub_compl_survival_le
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    {C_rg : ℝ} (hC_rg : 0 ≤ C_rg) {θ_rg : ℝ} (hθ_rg0 : 0 < θ_rg)
    (hgap : ∀ {w : OneSidedMarkovSpace T → ℝ}, IsOneSidedHolder ρ w → ∫ x, w x ∂ν = 0 →
      ∀ k : ℕ, oneSidedSupNorm ((normalizedTransferOp T ψ lam h)^[k] w) ≤
          C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w ∧
        ∀ x : OneSidedMarkovSpace T,
          |(normalizedTransferOp T ψ lam h)^[k] w x| ≤ C_rg * θ_rg ^ k * oneSidedHolderNorm ρ w)
    {n K : ℕ} {I_set : Set (OneSidedMarkovSpace T)} (hI_meas : MeasurableSet I_set)
    {R_rad α₀ : ℝ} (hα₀ : 0 < α₀)
    {g : OneSidedMarkovSpace T → ℝ} (hg_hol : IsOneSidedHolder ρ g)
    (hg_int : ∫ x, g x ∂ν = 1) (hg_ball : scaleNorm ρ n (fun x ↦ g x - 1) ≤ R_rad)
    {α : ℝ} (hα_lo : α₀ ≤ α) (hα_hi : α ≤ 1)
    (heig : ∀ x, (puncturedTransferOp T ψ lam h I_set)^[K] g x = α * g x)
    (hsub_int : 1 - α = ∫ x in (discreteSurvivalSet (oneSidedMarkovShift T) I_set K)ᶜ, g x ∂ν) :
    let S_K := discreteSurvivalSet (oneSidedMarkovShift T) I_set K
    |(1 - α) - ν.real S_Kᶜ| ≤
      α₀⁻¹ * ((1 + R_rad) * ν.real (S_Kᶜ ∩ (oneSidedMarkovShift T)^[K] ⁻¹' S_Kᶜ) +
        (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ) * ν.real S_Kᶜ) := by
  intro S_K
  have hprob_ν := H.isProbabilityMeasure_nu
  have hh_ne : ∀ x, h x ≠ 0 := fun x ↦ (H.eigenfunc_pos x).ne'
  set σ := oneSidedMarkovShift T
  set L := normalizedTransferOp T ψ lam h
  set L_H := puncturedTransferOp T ψ lam h I_set
  have hS_meas : MeasurableSet S_K :=
    hI_meas.discreteSurvivalSet (measurable_oneSidedMarkovShift T) K
  have hg_sup (x : OneSidedMarkovSpace T) : |g x| ≤ 1 + R_rad := by
    have h1 : |g x - 1| ≤ R_rad :=
      (abs_apply_le_oneSidedSupNorm (hg_hol.sub (isOneSidedHolder_const H.rho_pos 1)) x).trans
        ((oneSidedSupNorm_le_scaleNorm H.rho_pos n _).trans hg_ball)
    calc |g x| = |1 + (g x - 1)| := by ring_nf
      _ ≤ |(1 : ℝ)| + |g x - 1| := abs_add_le 1 (g x - 1)
      _ ≤ 1 + R_rad := by rw [abs_one]; linarith
  have hw_hol : IsOneSidedHolder ρ (fun x ↦ g x - 1) :=
    hg_hol.sub (isOneSidedHolder_const H.rho_pos 1)
  have hw_int : ∫ x, (g x - 1) ∂ν = 0 := by
    rw [integral_sub (hg_hol.integrable H.rho_lt_one ν) (integrable_const _),
      hg_int, integral_const, probReal_univ, one_smul, sub_self]
  have hLw_bound (y : OneSidedMarkovSpace T) :
      |L^[K] (fun x ↦ g x - 1) y| ≤ C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad := by
    have hg1 := (hgap hw_hol hw_int K).2 y
    have hwn := (oneSidedHolderNorm_le_inv_pow_mul_scaleNorm H.rho_pos H.rho_lt_one n
      (fun x ↦ g x - 1)).trans (mul_le_mul_of_nonneg_left hg_ball (by positivity [H.rho_pos]))
    calc |L^[K] (fun x ↦ g x - 1) y|
        ≤ C_rg * θ_rg ^ K * oneSidedHolderNorm ρ (fun x ↦ g x - 1) := hg1
      _ ≤ C_rg * θ_rg ^ K * ((ρ⁻¹) ^ n * R_rad) :=
          mul_le_mul_of_nonneg_left hwn (mul_nonneg hC_rg (pow_nonneg hθ_rg0.le K))
      _ = C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad := by ring
  have hL_sub_bound (y : OneSidedMarkovSpace T) :
      |L^[K] g y - L_H^[K] g y| ≤ (1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y := by
    have hdiff : L^[K] g y - L_H^[K] g y = L^[K] (S_Kᶜ.indicator g) y := by
      rw [puncturedTransferOp_iterate_eq hh_ne]
      exact (normalizedTransferOp_iterate_sub hh_ne g (S_K.indicator g) K y).symm.trans
        (congrArg (fun φ ↦ L^[K] φ y) (funext fun x ↦ by by_cases hx : x ∈ S_K <;> simp [hx]))
    have hsmul (c : ℝ) : L^[K] (S_Kᶜ.indicator (fun _ ↦ c)) y =
        c * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y := by
      dsimp [L]
      rw [show S_Kᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ c) =
          c • S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)) from
          funext fun x ↦ by by_cases hx : x ∈ S_Kᶜ <;> simp [hx],
        normalizedTransferOp_iterate_smul hh_ne]
    rw [hdiff, abs_le]
    constructor
    · have hlo := H.normalizedTransferOp_iterate_mono
        (φ₁ := S_Kᶜ.indicator (fun _ ↦ -(1 + R_rad))) (φ₂ := S_Kᶜ.indicator g) (fun x ↦ by
          by_cases hx : x ∈ S_Kᶜ
          · rw [indicator_of_mem hx, indicator_of_mem hx]; exact neg_le_of_abs_le (hg_sup x)
          · simp [hx]) K y
      rw [hsmul (-(1 + R_rad)), neg_mul] at hlo; exact hlo
    · have hhi := H.normalizedTransferOp_iterate_mono
        (φ₁ := S_Kᶜ.indicator g) (φ₂ := S_Kᶜ.indicator (fun _ ↦ 1 + R_rad)) (fun x ↦ by
          by_cases hx : x ∈ S_Kᶜ
          · rw [indicator_of_mem hx, indicator_of_mem hx]; exact (le_abs_self _).trans (hg_sup x)
          · simp [hx]) K y
      rwa [hsmul (1 + R_rad)] at hhi
  have h1alpha_le : |1 - α| ≤ (1 + R_rad) * ν.real S_Kᶜ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα_hi), hsub_int]
    calc ∫ x in S_Kᶜ, g x ∂ν ≤ ∫ _ in S_Kᶜ, (1 + R_rad) ∂ν := setIntegral_mono_on
          (hg_hol.integrable H.rho_lt_one ν).integrableOn (integrable_const _).integrableOn
          hS_meas.compl fun x _ ↦ (le_abs_self _).trans (hg_sup x)
      _ = (1 + R_rad) * ν.real S_Kᶜ := by rw [setIntegral_const, smul_eq_mul]; ring
  have hpt (y : OneSidedMarkovSpace T) :
      |g y - 1| ≤ α₀⁻¹ * ((1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
        (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ)) := by
    have hL1 : L^[K] g y = 1 + L^[K] (fun x ↦ g x - 1) y := by
      have hsplit := normalizedTransferOp_iterate_add (ψ := ψ) (lam := lam) hh_ne (fun _ ↦ (1 : ℝ))
        (fun x ↦ g x - 1) K y
      rw [show (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) + (fun x ↦ g x - 1) = g from
        funext fun x ↦ by simp, H.normalizedTransferOp_iterate_one K y] at hsplit
      exact hsplit
    have hid : α * (g y - 1) =
        (L_H^[K] g y - L^[K] g y) + L^[K] (fun x ↦ g x - 1) y + (1 - α) := by
      have h2 := heig y; dsimp [L_H] at h2; linarith
    have habs : α * |g y - 1| ≤ (1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
        (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ) := by
      calc α * |g y - 1| = |α * (g y - 1)| := by rw [abs_mul, abs_of_pos (lt_of_lt_of_le hα₀ hα_lo)]
        _ = |(L_H^[K] g y - L^[K] g y) + L^[K] (fun x ↦ g x - 1) y + (1 - α)| := by rw [hid]
        _ ≤ |L_H^[K] g y - L^[K] g y| + |L^[K] (fun x ↦ g x - 1) y| + |1 - α| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
              C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ := by
            rw [abs_sub_comm (L_H^[K] g y)]
            exact add_le_add (add_le_add (hL_sub_bound y) (hLw_bound y)) h1alpha_le
        _ = (1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
              (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ) := by ring
    calc |g y - 1| = α₀⁻¹ * (α₀ * |g y - 1|) := by field_simp [hα₀.ne']
      _ ≤ α₀⁻¹ * (α * |g y - 1|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hα_lo (abs_nonneg _)) (inv_nonneg.mpr hα₀.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hα₀.le)
  have hind_m : Measurable (S_Kᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))) :=
    measurable_const.indicator hS_meas.compl
  have hind_b : ∃ B, ∀ x, |S_Kᶜ.indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) x| ≤ B :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ S_Kᶜ <;> simp [hx]⟩
  have hL_ind_int : Integrable (L^[K] (S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)))) ν :=
    .of_bound (H.measurable_normalizedTransferOp_iterate hind_m K).aestronglyMeasurable 1
      (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (H.abs_normalizedTransferOp_iterate_le (B := 1)
          (fun x ↦ by by_cases hx : x ∈ S_Kᶜ <;> simp [hx]) K y))
  have hadj : ∫ y in S_Kᶜ, L^[K] (S_Kᶜ.indicator (fun _ ↦ (1 : ℝ))) y ∂ν =
      ν.real (S_Kᶜ ∩ σ^[K] ⁻¹' S_Kᶜ) := by
    rw [← integral_indicator hS_meas.compl,
      show S_Kᶜ.indicator (L^[K] (S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)))) =
        fun y ↦ S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)) y * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y from
        funext fun y ↦ by by_cases hy : y ∈ S_Kᶜ <;> simp [hy],
      ← H.integral_mul_comp_shift_eq hind_m hind_m hind_b hind_b K,
      show (fun x ↦ S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x *
          S_Kᶜ.indicator (fun _ ↦ (1 : ℝ)) (σ^[K] x)) =
        (S_Kᶜ ∩ σ^[K] ⁻¹' S_Kᶜ).indicator (fun _ ↦ 1) from funext fun x ↦ by
        by_cases hx1 : x ∈ S_K <;> by_cases hx2 : σ^[K] x ∈ S_K <;> simp [hx1, hx2],
      integral_indicator_const _ (hS_meas.compl.inter
        (((measurable_oneSidedMarkovShift T).iterate K) hS_meas.compl)), smul_eq_mul, mul_one]
  have hsub_eq : (1 - α) - ν.real S_Kᶜ = ∫ y in S_Kᶜ, (g y - 1) ∂ν := by
    have hc : ∫ _ in S_Kᶜ, (1 : ℝ) ∂ν = ν.real S_Kᶜ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hsub_int, ← hc, ← integral_sub (hg_hol.integrable H.rho_lt_one ν).integrableOn
      (integrable_const _)]
  rw [hsub_eq]
  have hrhs_int : IntegrableOn (fun y ↦ α₀⁻¹ *
      ((1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
        (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ))) S_Kᶜ ν :=
    ((hL_ind_int.integrableOn.const_mul (1 + R_rad)).add (integrable_const _)).const_mul _
  calc |∫ y in S_Kᶜ, (g y - 1) ∂ν|
      ≤ ∫ y in S_Kᶜ, |g y - 1| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ y in S_Kᶜ, α₀⁻¹ * ((1 + R_rad) * L^[K] (S_Kᶜ.indicator (fun _ ↦ 1)) y +
          (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ)) ∂ν :=
        setIntegral_mono_on (hw_hol.integrable H.rho_lt_one ν).norm.integrableOn
          hrhs_int hS_meas.compl fun y _ ↦ hpt y
    _ = α₀⁻¹ * ((1 + R_rad) * ν.real (S_Kᶜ ∩ σ^[K] ⁻¹' S_Kᶜ) +
          (C_rg * θ_rg ^ K * (ρ⁻¹) ^ n * R_rad + (1 + R_rad) * ν.real S_Kᶜ) * ν.real S_Kᶜ) := by
        rw [integral_const_mul, integral_add (hL_ind_int.integrableOn.const_mul (1 + R_rad))
          (integrable_const _), integral_const_mul, hadj, setIntegral_const, smul_eq_mul]
        congr 1; ring

/-- Along any horizon sequence `K : ℕ → ℕ` growing faster than linearly (`K n / n → ∞`) and
subexponentially (`K n * θ ^ n → 0` for every `θ ∈ (0, 1)`) while satisfying the small-hole
condition `K n * ν.real (I n) → 0`, any nested shrinking hole sequence `(I n)` around `z` on a
nontrivial primitive finite-alphabet one-sided Markov shift with Ruelle–Gibbs equilibrium `ν`
admits punctured transfer eigenvalues `α n ∈ (0, 1]` satisfying `α n → 1`,
`discreteEscapeRate ν (oneSidedMarkovShift T) (I n) = -Real.log (α n) / K n`, and
`((1 - α n) - ν.real S_{K n}ᶜ) / (K n * ν.real (I n)) → 0`. -/
public theorem exists_punctured_eigenvalue_survival_approx [DecidableEq β]
    [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z)
    {K : ℕ → ℕ}
    (hK_superlinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop atTop)
    (hK_subexp : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (K n : ℝ) * θ ^ n) atTop (𝓝 0))
    (hK_small : Tendsto (fun n : ℕ ↦ (K n : ℝ) * ν.real (I n)) atTop (𝓝 0)) :
    ∃ α : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 < α n ∧ α n ≤ 1) ∧
      Tendsto α atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        discreteEscapeRate ν (oneSidedMarkovShift T) (I n) =
          ((-Real.log (α n) / (K n : ℝ) : ℝ) : EReal)) ∧
      Tendsto
        (fun n : ℕ ↦
          ((1 - α n) - ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n))ᶜ) /
            ((K n : ℝ) * ν.real (I n)))
        atTop (𝓝 0) := by
  classical
  have hprob_ν := H.isProbabilityMeasure_nu
  have hmp_ν := H.measurePreserving_oneSidedMarkovShift_nu
  have hν_gibbs := H.isOneSidedGibbsMeasure_nu hprim
  obtain ⟨C_kern, hC_kern, hkern⟩ := H.exists_cylinder_kernel_bound hprim
  obtain ⟨C₀, _, θ₀, hθ₀0, hθ₀1, hcyl_dec⟩ :=
    H.exists_cylinder_measureReal_le_pow_of_nontrivial hprim
  obtain ⟨C_wt, hC_wt, hwt⟩ := H.exists_ruelleNormalizedWeight_branch_diff_bound
  obtain ⟨C_rg, hC_rg, θ_rg, ⟨hθ_rg0, hθ_rg1⟩, hgap⟩ := exists_normalizedTransferOp_spectral_gap H
  obtain ⟨l, κ, hκ_pos, hl_ratio, hl_sub⟩ := hI.2.2.2.2.1
  obtain ⟨R, hR_pos, δ₀, hδ₀_pos, η₀, hη₀_pos, heig_fn⟩ :=
    exists_punctured_eigenpair_of_small_hole H hC_wt hwt (α₀ := 1 / 2) (by norm_num) (by norm_num)
  let B_var := (C_wt + 2) / (1 - ρ)
  let B_w := C_wt / (1 - ρ)
  have hB_var : 0 ≤ B_var := div_nonneg (by linarith) (sub_nonneg.mpr H.rho_lt_one.le)
  have hI_inv (n : ℕ) (u v : OneSidedMarkovSpace T) (huv : OneSidedAgreesUpTo n u v) :
      u ∈ I n ↔ v ∈ I n := by
    obtain ⟨S, hS⟩ := hI.1 n
    rw [hS, mem_iUnion₂, mem_iUnion₂]
    exact exists₂_congr fun w _ ↦ forall_congr' fun k ↦ by rw [huv k.1 k.2]
  let j : ℕ → ℕ := fun n ↦ K n - 3 * n
  have h3n_ev : ∀ᶠ n : ℕ in atTop, 3 * n ≤ K n := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp hK_superlinear) 3] with n hn1 hK3
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hK3
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_rg0.le hθ_rg1)).2
      (ρ / 2) (div_pos H.rho_pos two_pos)).mono fun _ h ↦ h.le)
  have hθ_pow_ev : ∀ᶠ n : ℕ in atTop, θ_rg ^ j n * (ρ⁻¹) ^ n ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_atTop.mp hK_superlinear) ((M₀ : ℝ) + 3)] with n hn1 hKM
    have hKM_nat : (M₀ + 3) * n ≤ K n := by
      have h1 : ((M₀ + 3 : ℕ) : ℝ) * (n : ℝ) ≤ (K n : ℝ) := by
        have := (le_div_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hKM; push_cast; linarith
      exact_mod_cast h1
    have hj_ge : M₀ * n ≤ j n := by dsimp [j]; rw [add_mul] at hKM_nat; omega
    have h1 : θ_rg ^ j n ≤ (θ_rg ^ M₀) ^ n :=
      (pow_le_pow_of_le_one hθ_rg0.le hθ_rg1.le hj_ge).trans_eq (pow_mul _ _ _)
    calc θ_rg ^ j n * (ρ⁻¹) ^ n
        ≤ (θ_rg ^ M₀) ^ n * (ρ⁻¹) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity [H.rho_pos])
      _ = (θ_rg ^ M₀ * ρ⁻¹) ^ n := (mul_pow _ _ _).symm
      _ ≤ (ρ / 2 * ρ⁻¹) ^ n := pow_le_pow_left₀ (by positivity [H.rho_pos])
          (mul_le_mul_of_nonneg_right (hM₀ M₀ le_rfl) (inv_nonneg.mpr H.rho_pos.le)) n
      _ = (1 / 2 : ℝ) ^ n := by rw [show ρ / 2 * ρ⁻¹ = 1 / 2 by field_simp [H.rho_pos.ne']]
  let δ : ℕ → ℝ := fun n ↦ (K n : ℝ) * ν.real (I n)
  let η₁ : ℕ → ℝ := fun n ↦ C_kern * ((j n : ℝ) * ν.real (I n) + C_rg * θ_rg ^ j n * (ρ⁻¹) ^ n) +
    (ρ ^ n + B_w * ρ ^ n) * (1 + B_var)
  let η_tot : ℕ → ℝ := fun n ↦ (1 + B_var) * η₁ n + ρ ^ n * (1 + B_var)
  have hθ_j_tend : Tendsto (fun n : ℕ ↦ θ_rg ^ j n * (ρ⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun n ↦ by positivity [H.rho_pos]) hθ_pow_ev
  have hjν_tend : Tendsto (fun n : ℕ ↦ (j n : ℝ) * ν.real (I n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK_small
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) fun n ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (K n) (3 * n)) measureReal_nonneg
  have hη₁_tend : Tendsto η₁ atTop (𝓝 0) := by
    have h1 := ((hjν_tend.add (hθ_j_tend.const_mul C_rg)).const_mul C_kern).add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one H.rho_pos.le H.rho_lt_one).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one H.rho_pos.le H.rho_lt_one).const_mul B_w)
        ).mul_const (1 + B_var))
    simpa [η₁, mul_assoc] using h1
  have hη_tot_tend : Tendsto η_tot atTop (𝓝 0) := by
    simpa [η_tot] using (hη₁_tend.const_mul (1 + B_var)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one H.rho_pos.le H.rho_lt_one).mul_const (1 + B_var))
  have hδ₀_ev : ∀ᶠ n : ℕ in atTop, δ n ≤ δ₀ :=
    ((tendsto_order.mp hK_small).2 δ₀ hδ₀_pos).mono fun _ h ↦ h.le
  have hη₀_ev : ∀ᶠ n : ℕ in atTop, η_tot n ≤ η₀ :=
    ((tendsto_order.mp hη_tot_tend).2 η₀ hη₀_pos).mono fun _ h ↦ h.le
  let Good (n : ℕ) (g : OneSidedMarkovSpace T → ℝ) (a : ℝ) : Prop :=
    IsOneSidedHolder ρ g ∧ (∀ x, 0 ≤ g x) ∧ ∫ x, g x ∂ν = 1 ∧
      scaleNorm ρ n (fun x ↦ g x - 1) ≤ R ∧ (1 / 2 : ℝ) ≤ a ∧ a ≤ 1 ∧
      |1 - a| ≤ (1 + R) * ((K n : ℝ) * ν.real (I n)) ∧
      (∀ x, (puncturedTransferOp T ψ lam h (I n))^[K n] g x = a * g x) ∧
      (1 - a = ∫ x in (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n))ᶜ, g x ∂ν) ∧
      discreteEscapeRate ν (oneSidedMarkovShift T) (I n) = ((-Real.log a / (K n : ℝ) : ℝ) : EReal)
  have hev_good : ∀ᶠ n : ℕ in atTop, ∃ (g : OneSidedMarkovSpace T → ℝ) (a : ℝ), Good n g a := by
    filter_upwards [eventually_ge_atTop 1, h3n_ev, hδ₀_ev, hη₀_ev] with n hn1 h3n hδn hηn
    have hη_nn : 0 ≤ η_tot n := by
      have h1 : 0 ≤ B_w := div_nonneg hC_wt (sub_nonneg.mpr H.rho_lt_one.le)
      have h2 : 0 ≤ η₁ n := by positivity [H.rho_pos, hθ_rg0]
      dsimp [η_tot]; positivity [H.rho_pos]
    have hcontr {w : OneSidedMarkovSpace T → ℝ} (hw : IsOneSidedHolder ρ w)
        (hw_int : ∫ x, w x ∂ν = 0) :
        IsOneSidedHolder ρ ((puncturedTransferOp T ψ lam h (I n))^[K n] w) ∧
          scaleNorm ρ n ((puncturedTransferOp T ψ lam h (I n))^[K n] w) ≤
            η_tot n * scaleNorm ρ n w := by
      rw [← Nat.add_sub_of_le h3n]
      exact punctured_iterate_scaleNorm_contraction H hprim hC_kern hkern hC_wt hwt hC_rg hθ_rg0
        hgap hn1 (j n) (hI.measurableSet n) (hI_inv n) hw hw_int
    exact heig_fn hn1 (le_trans (by omega) h3n) (hI.measurableSet n) (hI_inv n) hη_nn hηn hδn hcontr
  let g_seq (n : ℕ) : OneSidedMarkovSpace T → ℝ :=
    if hn : ∃ g a, Good n g a then Classical.choose hn else fun _ ↦ 1
  let α : ℕ → ℝ := fun n ↦
    if hn : ∃ g a, Good n g a then Classical.choose (Classical.choose_spec hn) else 1
  have hgood_ev : ∀ᶠ n : ℕ in atTop, Good n (g_seq n) (α n) := by
    filter_upwards [hev_good] with n hn
    dsimp only [g_seq, α]; split_ifs
    exact Classical.choose_spec (Classical.choose_spec hn)
  have hα_bd : ∀ᶠ n : ℕ in atTop, 0 < α n ∧ α n ≤ 1 :=
    hgood_ev.mono fun _ h ↦ ⟨lt_of_lt_of_le (by norm_num) h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hα_tend : Tendsto α atTop (𝓝 1) := by
    have h1_sub : Tendsto (fun n : ℕ ↦ 1 - α n) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa only [mul_zero] using hK_small.const_mul (1 + R))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hgood_ev.mono fun _ hn ↦ by simpa only [Real.norm_eq_abs] using hn.2.2.2.2.2.2.1))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub
  refine ⟨α, hα_bd, hα_tend, hgood_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2, ?_⟩
  have hSc_le (n : ℕ) :
      ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n))ᶜ ≤ δ n := by
    have hcov : (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n))ᶜ =
        ⋃ i ∈ Finset.range (K n), (oneSidedMarkovShift T)^[i] ⁻¹' I n := by
      ext x; simp [mem_discreteSurvivalSet_iff]
    rw [hcov]
    calc ν.real (⋃ i ∈ Finset.range (K n), (oneSidedMarkovShift T)^[i] ⁻¹' I n)
        ≤ ∑ i ∈ Finset.range (K n), ν.real ((oneSidedMarkovShift T)^[i] ⁻¹' I n) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.range (K n), ν.real (I n) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Measure.real_def,
            (hmp_ν.iterate i).measure_preimage (hI.measurableSet n).nullMeasurableSet,
            ← Measure.real_def]
      _ = δ n := by simp [δ]
  have hθκ_pos : 0 < θ₀ ^ κ := Real.rpow_pos_of_pos hθ₀0 κ
  have hθκ_lt : θ₀ ^ κ < 1 := Real.rpow_lt_one hθ₀0.le hθ₀1 hκ_pos
  have hθl_le (n : ℕ) (hn1 : 1 ≤ n) : θ₀ ^ l n ≤ (θ₀ ^ κ) ^ n := by
    have hkn : κ * (n : ℝ) ≤ (l n : ℝ) :=
      (lt_div_iff₀ (Nat.cast_pos.mpr hn1)).mp (hl_ratio n hn1).1 |>.le
    calc θ₀ ^ l n = θ₀ ^ (l n : ℝ) := (Real.rpow_natCast θ₀ (l n)).symm
      _ ≤ θ₀ ^ (κ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hθ₀0 hθ₀1.le hkn
      _ = (θ₀ ^ κ) ^ n := by rw [Real.rpow_mul hθ₀0.le, Real.rpow_natCast]
  let err₁ (n : ℕ) : ℝ :=
    2 * (1 + R) * ((K n : ℝ) * C_kern * C₀ * (θ₀ ^ κ) ^ n + (n : ℝ) / (K n : ℝ))
  let err₂ (n : ℕ) : ℝ := 2 * (C_rg * R * (1 / 2 : ℝ) ^ n + (1 + R) * δ n)
  have herr_tend : Tendsto (fun n ↦ err₁ n + err₂ n) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (K n : ℝ) * C_kern * C₀ * (θ₀ ^ κ) ^ n) atTop (𝓝 0) := by
      simpa [mul_assoc, mul_left_comm] using
        (hK_subexp (θ₀ ^ κ) ⟨hθκ_pos, hθκ_lt⟩).const_mul (C_kern * C₀)
    have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (K n : ℝ)) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hK_superlinear).congr' ?_
      filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp hK_superlinear) 1] with n hn1 hK1
      dsimp only [Function.comp_def]; rw [inv_div]
    have herr₁_tend : Tendsto err₁ atTop (𝓝 0) := by
      simpa [err₁] using (ht1.add ht2).const_mul (2 * (1 + R))
    have herr₂_tend : Tendsto err₂ atTop (𝓝 0) := by
      have ht3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (C_rg * R)
      simpa [err₂] using (ht3.add (hK_small.const_mul (1 + R))).const_mul (2 : ℝ)
    simpa using herr₁_tend.add herr₂_tend
  have hK_ge_n : ∀ᶠ n : ℕ in atTop, n ≤ K n := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp hK_superlinear) 1] with n hn1 hK1
    exact_mod_cast (by have := (le_div_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hK1; linarith :
      (n : ℝ) ≤ (K n : ℝ))
  have hnorm_bound : ∀ᶠ n : ℕ in atTop,
      |((1 - α n) - ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n))ᶜ) /
          ((K n : ℝ) * ν.real (I n))| ≤ err₁ n + err₂ n := by
    filter_upwards [eventually_ge_atTop 1, hK_ge_n, hθ_pow_ev, hgood_ev] with n hn1 hKn hθn hgood
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hK0 : (0 : ℝ) < K n := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 hKn)
    have hIn_pos : 0 < ν.real (I n) := hI.measureReal_pos_of_isOneSidedGibbsMeasure hν_gibbs n
    have hδ_pos : 0 < δ n := mul_pos hK0 hIn_pos
    rw [show ((K n : ℝ) * ν.real (I n)) = δ n from rfl, abs_div, abs_of_pos hδ_pos]
    obtain ⟨hg1, _, hg3, hg4, ha1, ha2, _, hg5, hg6, _⟩ := hgood
    set S_K := discreteSurvivalSet (oneSidedMarkovShift T) (I n) (K n)
    have hbd := abs_one_sub_eigval_sub_compl_survival_le H hC_rg hθ_rg0 hgap (hI.measurableSet n)
      (by norm_num : (0 : ℝ) < 1 / 2) hg1 hg3 hg4 ha1 ha2 hg5 hg6
    have hl_le : l n ≤ K n :=
      (by exact_mod_cast (div_le_one hn0).mp (hl_ratio n hn1).2 : l n ≤ n).trans hKn
    have hinter := measureReal_compl_survivalSet_inter_preimage_le H hC_kern hkern hcyl_dec
      (hI.measurableSet n) (hl_sub n) hl_le
    have hinter_le : ν.real (S_Kᶜ ∩ (oneSidedMarkovShift T)^[K n] ⁻¹' S_Kᶜ) ≤
        ((K n : ℝ) ^ 2 * C_kern * C₀ * (θ₀ ^ κ) ^ n + (n : ℝ)) * ν.real (I n) := by
      refine hinter.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      have hln_real : (l n : ℝ) ≤ (n : ℝ) := (div_le_one hn0).mp (hl_ratio n hn1).2
      have hC₀_nn : 0 ≤ C₀ := by
        have h0 := measureReal_nonneg.trans (hcyl_dec 0 Fin.elim0); simpa using h0
      have hpow_le : (K n : ℝ) ^ 2 * C_kern * C₀ * θ₀ ^ l n ≤
          (K n : ℝ) ^ 2 * C_kern * C₀ * (θ₀ ^ κ) ^ n :=
        mul_le_mul_of_nonneg_left (hθl_le n hn1) (by positivity)
      linarith
    have h1_div : (1 + R) * ν.real (S_Kᶜ ∩ (oneSidedMarkovShift T)^[K n] ⁻¹' S_Kᶜ) / δ n ≤
        (1 + R) * ((K n : ℝ) * C_kern * C₀ * (θ₀ ^ κ) ^ n + (n : ℝ) / (K n : ℝ)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinter_le (by linarith : 0 ≤ 1 + R)) hδ_pos.le).trans_eq ?_
      dsimp [δ]; field_simp [hK0.ne', hIn_pos.ne']
    have h2_div : (C_rg * θ_rg ^ K n * (ρ⁻¹) ^ n * R + (1 + R) * ν.real S_Kᶜ) * ν.real S_Kᶜ /
        δ n ≤ C_rg * R * (1 / 2 : ℝ) ^ n + (1 + R) * δ n := by
      have hθ_K : θ_rg ^ K n * (ρ⁻¹) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ_rg0.le hθ_rg1.le
          (Nat.sub_le (K n) (3 * n))) (by positivity [H.rho_pos])).trans hθn
      have hA_le : C_rg * θ_rg ^ K n * (ρ⁻¹) ^ n * R + (1 + R) * ν.real S_Kᶜ ≤
          C_rg * R * (1 / 2 : ℝ) ^ n + (1 + R) * δ n :=
        add_le_add (by calc C_rg * θ_rg ^ K n * (ρ⁻¹) ^ n * R
            = C_rg * R * (θ_rg ^ K n * (ρ⁻¹) ^ n) := by ring
          _ ≤ C_rg * R * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hθ_K (mul_nonneg hC_rg hR_pos.le))
          (mul_le_mul_of_nonneg_left (hSc_le n) (by linarith))
      exact (div_le_div_of_nonneg_right (mul_le_mul hA_le (hSc_le n) measureReal_nonneg
        (by positivity [hδ_pos.le])) hδ_pos.le).trans_eq (mul_div_cancel_right₀ _ hδ_pos.ne')
    calc |(1 - α n) - ν.real S_Kᶜ| / δ n
        ≤ (1 / 2 : ℝ)⁻¹ * (((1 + R) *
              ν.real (S_Kᶜ ∩ (oneSidedMarkovShift T)^[K n] ⁻¹' S_Kᶜ)) / δ n +
            ((C_rg * θ_rg ^ K n * (ρ⁻¹) ^ n * R + (1 + R) * ν.real S_Kᶜ) *
              ν.real S_Kᶜ) / δ n) := (div_le_div_of_nonneg_right hbd hδ_pos.le).trans_eq (by ring)
      _ ≤ 2 * ((1 + R) * ((K n : ℝ) * C_kern * C₀ * (θ₀ ^ κ) ^ n + (n : ℝ) / (K n : ℝ)) +
            (C_rg * R * (1 / 2 : ℝ) ^ n + (1 + R) * δ n)) := by
          have htwo : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
          rw [htwo]
          exact mul_le_mul_of_nonneg_left (add_le_add h1_div h2_div) (by norm_num)
      _ = err₁ n + err₂ n := by dsimp [err₁, err₂]; ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds herr_tend (Eventually.of_forall fun _ ↦ abs_nonneg _) hnorm_bound

/-- Polynomial-horizon specialization of
`PaperLib.Dynamics.IsRuelleGibbsEquilibrium.exists_punctured_eigenvalue_survival_approx`
along `K n = n ^ d` for any exponent `d ≥ 2`. -/
public theorem exists_punctured_eigenvalue_survival_approx_pow [DecidableEq β]
    [Nontrivial (OneSidedMarkovSpace T)]
    (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (hI : IsNestedHoleSeq T ν I z) (d : ℕ) (hd : 2 ≤ d) :
    ∃ α : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 < α n ∧ α n ≤ 1) ∧
      Tendsto α atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        discreteEscapeRate ν (oneSidedMarkovShift T) (I n) =
          ((-Real.log (α n) / ((n ^ d : ℕ) : ℝ) : ℝ) : EReal)) ∧
      Tendsto
        (fun n : ℕ ↦
          ((1 - α n) - ν.real (discreteSurvivalSet (oneSidedMarkovShift T) (I n) (n ^ d))ᶜ) /
            (((n ^ d : ℕ) : ℝ) * ν.real (I n)))
        atTop (𝓝 0) := by
  obtain ⟨c_I, _, ρ_I, hρ_I0, hρ_I1, hI_dec⟩ := hI.2.2.2.1
  have hK_superlinear : Tendsto (fun n : ℕ ↦ ((n ^ d : ℕ) : ℝ) / (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [le_div_iff₀ hn0]
    calc (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
      _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hn1) hd
      _ = ((n ^ d : ℕ) : ℝ) := by push_cast; rfl
  have hK_subexp : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ((n ^ d : ℕ) : ℝ) * θ ^ n) atTop (𝓝 0) := fun θ hθ ↦ by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one d hθ.1.le hθ.2
  have hK_small : Tendsto (fun n : ℕ ↦ ((n ^ d : ℕ) : ℝ) * ν.real (I n)) atTop (𝓝 0) := by
    have h_hi : Tendsto (fun n : ℕ ↦ c_I * ((n : ℝ) ^ d * ρ_I ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one d hρ_I0.le hρ_I1).const_mul c_I
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) fun n ↦ ?_
    calc ((n ^ d : ℕ) : ℝ) * ν.real (I n) = (n : ℝ) ^ d * ν.real (I n) := by push_cast; rfl
      _ ≤ (n : ℝ) ^ d * (c_I * ρ_I ^ n) := mul_le_mul_of_nonneg_left (hI_dec n) (by positivity)
      _ = c_I * ((n : ℝ) ^ d * ρ_I ^ n) := by ring
  exact exists_punctured_eigenvalue_survival_approx H hprim hI hK_superlinear hK_subexp hK_small

end IsRuelleGibbsEquilibrium

end BoundarySurvivalAndMainApprox

section NonVacuityWitness

example :
    ∃ (lam : ℝ) (h : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ)
      (m ν : Measure (OneSidedMarkovSpace (FullRel (Fin 2))))
      (νHat : Measure (TwoSidedMarkovSpace (FullRel (Fin 2))))
      (_ : Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))))
      (_ : (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive)
      (_ : IsRuelleGibbsEquilibrium (FullRel (Fin 2)) (1 / 2) 0 lam h m ν νHat)
      (z₀ : OneSidedMarkovSpace (FullRel (Fin 2)))
      (_ : IsNestedHoleSeq (FullRel (Fin 2)) ν
        (fun n ↦ oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z₀.1 j.1)) z₀)
      (α : ℕ → ℝ),
      (∀ᶠ n : ℕ in atTop, 0 < α n ∧ α n ≤ 1) ∧
      Tendsto α atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop,
        discreteEscapeRate ν (oneSidedMarkovShift (FullRel (Fin 2)))
            (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z₀.1 j.1)) =
          ((-Real.log (α n) / ((n ^ 3 : ℕ) : ℝ) : ℝ) : EReal)) ∧
      Tendsto
        (fun n : ℕ ↦
          ((1 - α n) - ν.real (discreteSurvivalSet (oneSidedMarkovShift (FullRel (Fin 2)))
              (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z₀.1 j.1)) (n ^ 3))ᶜ) /
            (((n ^ 3 : ℕ) : ℝ) *
              ν.real (oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z₀.1 j.1))))
        atTop (𝓝 0) := by
  classical
  have : Nonempty (Fin 2) := ⟨0⟩
  have hprim : (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  obtain ⟨lam, h, m, ν, νHat, H⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isOneSidedHolder_zero (T := FullRel (Fin 2)) (by norm_num))
  have hnt : Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) :=
    ⟨⟨⟨fun _ ↦ 0, fun _ ↦ trivial⟩, ⟨fun _ ↦ 1, fun _ ↦ trivial⟩, fun heq ↦ by
      have h0 := congrArg (fun x : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ x.1 0) heq
      simp at h0⟩⟩
  let z₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  have heq_m : bernoulliOneSidedFullFinTwo = ν :=
    (H.eq_and_pressure_eq_of_isOneSidedGibbsMeasure hprim
      isOneSidedGibbsMeasure_bernoulliOneSidedFullFinTwo).2.2
  have hI : IsNestedHoleSeq (FullRel (Fin 2)) ν
      (fun n ↦ oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z₀.1 j.1)) z₀ := by
    rw [← heq_m]; exact isNestedHoleSeq_bernoulliOneSidedFullFinTwo_cylinder z₀
  obtain ⟨α, hα_bd, hα_tend, hrate, hsurv⟩ :=
    IsRuelleGibbsEquilibrium.exists_punctured_eigenvalue_survival_approx_pow
      H hprim hI 3 (by norm_num)
  exact ⟨lam, h, m, ν, νHat, hnt, hprim, H, z₀, hI, α, hα_bd, hα_tend, hrate, hsurv⟩

end NonVacuityWitness

end PaperLib.Dynamics
