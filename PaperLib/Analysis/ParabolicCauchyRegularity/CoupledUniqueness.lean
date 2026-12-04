/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledLocalExistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of regular coupled parabolic–ODE solutions

This module proves uniqueness for coupled parabolic–ODE Cauchy problems: any two regular
solutions `(u₁, y₁)` and `(u₂, y₂)` on `[0, T)` sharing the same admissible initial data
`(u₀, y₀)` satisfy `y₁ = y₂` on `[0, T)` and `u₁ t =ᵐ[volume] u₂ t` for every `t ∈ (0, T)`.

## Main declarations

- `TauCeti.PDE.regular_parabolicODE_solution_unique_proof`: uniqueness of regular coupled
  parabolic–ODE solutions on a common horizon `[0, T)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace PaperLib.PDE
open scoped ENNReal NNReal Topology

private lemma ae_eq_of_parabolic_tendsto_left {d : ℕ}
    {a b : ℝ} (hab : a < b)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmem₁ : MemParabolicInitialSpace (u₁ b))
    (hmem₂ : MemParabolicInitialSpace (u₂ b))
    (hmem_oo₁ : ∀ s ∈ Ioo a b, MemParabolicInitialSpace (u₁ s))
    (hmem_oo₂ : ∀ s ∈ Ioo a b, MemParabolicInitialSpace (u₂ s))
    (hcont₁ : Tendsto (fun s ↦ parabolicInitialSpaceNorm (u₁ s - u₁ b)) (𝓝[<] b) (𝓝 0))
    (hcont₂ : Tendsto (fun s ↦ parabolicInitialSpaceNorm (u₂ s - u₂ b)) (𝓝[<] b) (𝓝 0))
    (hae_oo : ∀ s ∈ Ioo a b, u₁ s =ᵐ[volume] u₂ s) :
    u₁ b =ᵐ[volume] u₂ b := by
  have hzero : weightedSpaceLNorm 1 (u₁ b - u₂ b) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (weightedSpaceLNorm_nonneg _ _)
    have h1 := Metric.tendsto_nhds.mp hcont₁ (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp hcont₂ (ε / 2) (half_pos hε)
    have hev : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b ∧
        parabolicInitialSpaceNorm (u₁ s - u₁ b) < ε / 2 ∧
        parabolicInitialSpaceNorm (u₂ s - u₂ b) < ε / 2 := by
      filter_upwards [Ioo_mem_nhdsLT hab, h1, h2] with s hs hs1 hs2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at hs1 hs2
      exact ⟨hs, hs1, hs2⟩
    obtain ⟨s, hs, hs1, hs2⟩ := hev.exists
    have hsplit : u₁ b - u₂ b = (u₁ b - u₁ s) + ((u₁ s - u₂ s) + (u₂ s - u₂ b)) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hm1s := (hmem_oo₁ s hs).1
    have hm2s := (hmem_oo₂ s hs).1
    have htri1 := weightedSpaceLNorm_one_add_le (hmem₁.1.sub hm1s)
      ((hm1s.sub hm2s).add (hm2s.sub hmem₂.1))
    have htri2 := weightedSpaceLNorm_one_add_le (hm1s.sub hm2s) (hm2s.sub hmem₂.1)
    have hmid : weightedSpaceLNorm 1 (u₁ s - u₂ s) = 0 := by
      have hae0 : u₁ s - u₂ s =ᵐ[volume] 0 := (hae_oo s hs).mono fun x hx ↦ sub_eq_zero.mpr hx
      rw [weightedSpaceLNorm_congr_ae hae0, weightedSpaceLNorm_zero]
    have hneg : weightedSpaceLNorm 1 (u₁ b - u₁ s) = weightedSpaceLNorm 1 (u₁ s - u₁ b) := by
      rw [← weightedSpaceLNorm_one_neg]; congr 1; ext x; simp
    have hw1 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (u₁ s - u₁ b)).trans_lt hs1
    have hw2 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (u₂ s - u₂ b)).trans_lt hs2
    rw [hsplit]
    linarith
  have hdiff_mem : MemWeightedSpaceL 1 (u₁ b - u₂ b) := hmem₁.1.sub hmem₂.1
  have hL2_zero : lpNorm (u₁ b - u₂ b) 2 volume = 0 := by
    rw [weightedSpaceLNorm_apply] at hzero
    have h1 : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u₁ b - u₂ b) v) 1 volume :=
      ENNReal.toReal_nonneg
    have h2 : 0 ≤ lpNorm (u₁ b - u₂ b) 2 volume := ENNReal.toReal_nonneg
    linarith
  have he0 : eLpNorm (u₁ b - u₂ b) 2 volume = 0 := by
    rw [lpNorm] at hL2_zero
    exact (ENNReal.toReal_eq_zero_iff _).mp hL2_zero |>.resolve_right hdiff_mem.2.eLpNorm_lt_top.ne
  exact ((eLpNorm_eq_zero_iff two_ne_zero).mp he0).mono fun x hx ↦ sub_eq_zero.mp hx

private lemma continuousOn_odeField_of_regular {d m : ℕ}
    {U K₀ : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t₀ t₁ : ℝ} (ht₀_nn : 0 ≤ t₀) (ht₁_lt : t₁ < T)
    {L_B R_u : ℝ} (hLB0 : 0 ≤ L_B)
    (hB_Lip : ∀ u₁ u₂, MemWeightedSpaceL 1 u₁ → MemWeightedSpaceL 1 u₂ →
      weightedSpaceLNorm 1 u₁ ≤ R_u → weightedSpaceLNorm 1 u₂ ≤ R_u →
      ∀ z₁ ∈ K₀, ∀ z₂ ∈ K₀,
        ‖B u₁ z₁ - B u₂ z₂‖ ≤ L_B * (weightedSpaceLNorm 1 (u₁ - u₂) + ‖z₁ - z₂‖))
    (hyK : ∀ s ∈ Icc t₀ t₁, y s ∈ K₀)
    (hu_mem : ∀ s ∈ Icc t₀ t₁, MemWeightedSpaceL 1 (u s))
    (hu_bd : ∀ s ∈ Icc t₀ t₁, weightedSpaceLNorm 1 (u s) ≤ R_u)
    (hu_right : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u s - u t₀)) (𝓝[>] t₀) (𝓝 0)) :
    ContinuousOn (fun s ↦ B (u s) (y s)) (Icc t₀ t₁) := by
  have hsub_ico : Icc t₀ t₁ ⊆ Ico 0 T := fun s hs ↦
    ⟨ht₀_nn.trans hs.1, lt_of_le_of_lt hs.2 ht₁_lt⟩
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := hsol.continuousOn_ode.mono hsub_ico
  intro s₀ hs₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hy_lim : Tendsto (fun s ↦ ‖y s - y s₀‖) (𝓝[Icc t₀ t₁] s₀) (𝓝 0) := by
    have h := (hy_cont s₀ hs₀).tendsto
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp h
  have hu_lim : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u s - u s₀)) (𝓝[Icc t₀ t₁] s₀) (𝓝 0) := by
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_gt
    · have hIci : Icc t₀ t₁ ⊆ insert t₀ (Ioi t₀) := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr hgt
      have hsup : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u s - u t₀))
          (𝓝[insert t₀ (Ioi t₀)] t₀) (𝓝 0) := by
        rw [nhdsWithin_insert, tendsto_sup]
        refine ⟨?_, hu_right⟩
        simpa only [sub_self, weightedSpaceLNorm_zero] using
          tendsto_pure_nhds (fun s ↦ weightedSpaceLNorm 1 (u s - u t₀)) t₀
      exact hsup.mono_left (nhdsWithin_mono t₀ hIci)
    · have hs₀_oo : s₀ ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₀_nn hs₀_gt, lt_of_le_of_lt hs₀.2 ht₁_lt⟩
      have hX := (hsol.tendsto_parabolicInitialSpaceNorm_interior hs₀_oo).mono_left
        (nhdsWithin_le_nhds (s := Icc t₀ t₁))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ weightedSpaceLNorm_nonneg _ _)
        (Eventually.of_forall fun s ↦ weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm _) hX
  have hsum : Tendsto (fun s ↦ L_B * (weightedSpaceLNorm 1 (u s - u s₀) + ‖y s - y s₀‖))
      (𝓝[Icc t₀ t₁] s₀) (𝓝 0) := by
    simpa using (hu_lim.add hy_lim).const_mul L_B
  filter_upwards [Metric.tendsto_nhds.mp hsum ε hε, self_mem_nhdsWithin] with s hs hsmem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hLB0 (add_nonneg (weightedSpaceLNorm_nonneg _ _) (norm_nonneg _)))] at hs
  rw [dist_eq_norm]
  exact (hB_Lip (u s) (u s₀) (hu_mem s hsmem) (hu_mem s₀ hs₀)
    (hu_bd s hsmem) (hu_bd s₀ hs₀) (y s) (hyK s hsmem) (y s₀) (hyK s₀ hs₀)).trans_lt hs

private lemma regular_ode_integral_and_lip {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t₀ t₁ : ℝ} (ht₀_nn : 0 ≤ t₀) (ht₁_lt : t₁ < T)
    {M_B : ℝ}
    (hB_cont : ContinuousOn (fun s ↦ B (u s) (y s)) (Icc t₀ t₁))
    (hB_bd : ∀ s ∈ Icc t₀ t₁, ‖B (u s) (y s)‖ ≤ M_B) :
    (∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁, a ≤ b → y b - y a = ∫ r in a..b, B (u r) (y r)) ∧
    (∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁, ‖y a - y b‖ ≤ M_B * |a - b|) := by
  have hsub_ico : Icc t₀ t₁ ⊆ Ico 0 T := fun s hs ↦
    ⟨ht₀_nn.trans hs.1, lt_of_le_of_lt hs.2 ht₁_lt⟩
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := hsol.continuousOn_ode.mono hsub_ico
  have hftc : ∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁, a ≤ b →
      y b - y a = ∫ r in a..b, B (u r) (y r) := fun a ha b hb hab ↦ by
    have hsub : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.1 hb.2
    have hderiv : ∀ r ∈ Ioo a b, HasDerivAt y (B (u r) (y r)) r := fun r hr ↦ by
      have hr_oo : r ∈ Ioo 0 T := ⟨lt_of_le_of_lt (ht₀_nn.trans ha.1) hr.1,
        lt_of_lt_of_le hr.2 (hb.2.trans ht₁_lt.le)⟩
      have hdiff : DifferentiableAt ℝ y r :=
        (hsol.2.2.2.2.1.differentiableOn one_ne_zero r hr_oo).differentiableAt
          (isOpen_Ioo.mem_nhds hr_oo)
      rw [← hsol.2.2.2.2.2.2.1 r hr_oo]
      exact hdiff.hasDerivAt
    have hint : IntervalIntegrable (fun r ↦ B (u r) (y r)) volume a b :=
      (hB_cont.mono (uIcc_of_le hab ▸ hsub)).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hy_cont.mono hsub)
      hderiv hint).symm
  refine ⟨hftc, fun a ha b hb ↦ ?_⟩
  rcases le_total a b with hab | hba
  · rw [norm_sub_rev, hftc a ha b hb hab, abs_sub_comm]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_B) fun r hr ↦
      hB_bd r (Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hr)))
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hle
  · rw [hftc b hb a ha hba]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_B) fun r hr ↦
      hB_bd r (Icc_subset_Icc hb.1 ha.2 (Ioc_subset_Icc_self (uIoc_of_le hba ▸ hr)))
    simpa [abs_of_nonneg (sub_nonneg.mpr hba)] using hle

/-- Uniqueness of regular coupled parabolic–ODE solutions (Part 2 of
`coupled_parabolicODE_cauchy_wellPosedness`). -/
theorem regular_parabolicODE_solution_unique_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {T : ℝ} (hT : 0 < T)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol₁ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₁ y₁)
    (hsol₂ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₂ y₂) :
    (∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t) ∧ ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t := by
  have hy_eq : ∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t := by
    let S : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Ico 0 t, y₁ s = y₂ s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT.le⟩, fun s hs ↦ (not_lt_of_ge hs.1 hs.2).elim⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
    set t_star : ℝ := sSup S
    have ht_nn : 0 ≤ t_star := le_csSup hS_bdd h0S
    have ht_le : t_star ≤ T := csSup_le hS_ne fun t ht ↦ ht.1.2
    have hagree_lt : ∀ s ∈ Ico 0 t_star, y₁ s = y₂ s := fun s hs ↦ by
      obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hs.2
      exact htS.2 s ⟨hs.1, hst⟩
    suffices ht_eq : t_star = T by
      intro s hs; exact hagree_lt s (ht_eq.symm ▸ hs)
    by_contra hne
    have ht_lt : t_star < T := lt_of_le_of_ne ht_le hne
    have hy_star_eq : y₁ t_star = y₂ t_star := by
      rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
      · rw [← ht0, hsol₁.2.1, hsol₂.2.1]
      · have hcont₁ : Tendsto y₁ (𝓝[<] t_star) (𝓝 (y₁ t_star)) :=
          (hsol₁.continuousOn_ode.continuousAt
            (Ico_mem_nhds ht_pos ht_lt)).tendsto.mono_left nhdsWithin_le_nhds
        have hcont₂ : Tendsto y₂ (𝓝[<] t_star) (𝓝 (y₂ t_star)) :=
          (hsol₂.continuousOn_ode.continuousAt
            (Ico_mem_nhds ht_pos ht_lt)).tendsto.mono_left nhdsWithin_le_nhds
        have hcont₂' : Tendsto y₁ (𝓝[<] t_star) (𝓝 (y₂ t_star)) :=
          hcont₂.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
            (hagree_lt s ⟨hs.1.le, hs.2⟩).symm)
        exact tendsto_nhds_unique hcont₁ hcont₂'
    set y_star := y₁ t_star
    have hy_star_U : y_star ∈ U := hsol₁.2.2.2.1 t_star ⟨ht_nn, ht_lt⟩
    set u_star := u₁ t_star
    have hu_star_data : MemParabolicInitialSpace u_star ∧ (∀ᵐ v ∂volume, 0 ≤ u_star v) ∧
        u₁ t_star =ᵐ[volume] u₂ t_star ∧
        Tendsto (fun s ↦ weightedSpaceLNorm 1 (u₁ s - u_star)) (𝓝[>] t_star) (𝓝 0) ∧
        Tendsto (fun s ↦ weightedSpaceLNorm 1 (u₂ s - u_star)) (𝓝[>] t_star) (𝓝 0) := by
      rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
      · have hu10 : u_star = u₀ := by simp only [u_star, ← ht0, hsol₁.2.2.1]
        have hu20 : u₂ t_star = u₀ := by rw [← ht0, hsol₂.2.2.1]
        refine ⟨hu10 ▸ hinit.1, hu10 ▸ hinit.2.1,
          by change u_star =ᵐ[volume] u₂ t_star; rw [hu10, hu20], ?_, ?_⟩
        · simpa only [← ht0, hu10] using hsol₁.tendsto_weightedSpaceLNorm_zero hinit.1.1
        · simpa only [← ht0, hu10] using hsol₂.tendsto_weightedSpaceLNorm_zero hinit.1.1
      · have ht_oo : t_star ∈ Ioo 0 T := ⟨ht_pos, ht_lt⟩
        have hsol₁_m := hsol₁.mono ht_pos ht_lt.le
        have hsol₂_m := hsol₂.mono ht_pos ht_lt.le
        have hweak₂_y₁ : IsWeakParabolicDivSolutionOn t_star (fun t v ↦ A (y₁ t) v) u₂ :=
          hsol₂_m.2.2.2.2.2.2.2.2.2.2.congr_ae
            (fun s hs _ ↦ by rw [hagree_lt s ⟨hs.1.le, hs.2⟩]) (fun _ _ ↦ EventuallyEq.rfl)
        have hu_oo_ae : ∀ s ∈ Ioo 0 t_star, u₁ s =ᵐ[volume] u₂ s :=
          weak_parabolic_unique_on hsys.1 hsys.2.2.1 hsol₁_m.continuousOn_ode hsol₁_m.2.2.2.1
            hinit.1.1 (fun s hs ↦ (hsol₁_m.2.2.2.2.2.2.2.1 s hs).1)
            (fun s hs ↦ (hsol₂_m.2.2.2.2.2.2.2.1 s hs).1)
            hsol₁_m.2.2.2.2.2.2.2.2.1 hsol₂_m.2.2.2.2.2.2.2.2.1
            hsol₁_m.2.2.2.2.2.2.2.2.2.1 hsol₂_m.2.2.2.2.2.2.2.2.2.1
            hsol₁_m.2.2.2.2.2.2.2.2.2.2 hweak₂_y₁
        have hu_star_ae : u₁ t_star =ᵐ[volume] u₂ t_star :=
          ae_eq_of_parabolic_tendsto_left ht_pos
            (hsol₁.2.2.2.2.2.2.2.1 t_star ht_oo).1 (hsol₂.2.2.2.2.2.2.2.1 t_star ht_oo).1
            (fun s hs ↦ (hsol₁_m.2.2.2.2.2.2.2.1 s hs).1)
            (fun s hs ↦ (hsol₂_m.2.2.2.2.2.2.2.1 s hs).1)
            ((hsol₁.tendsto_parabolicInitialSpaceNorm_interior ht_oo).mono_left nhdsWithin_le_nhds)
            ((hsol₂.tendsto_parabolicInitialSpaceNorm_interior ht_oo).mono_left nhdsWithin_le_nhds)
            hu_oo_ae
        have ht1 : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u₁ s - u_star)) (𝓝[>] t_star) (𝓝 0) :=
          squeeze_zero' (Eventually.of_forall fun _ ↦ weightedSpaceLNorm_nonneg _ _)
            (Eventually.of_forall fun s ↦ weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm _)
            ((hsol₁.tendsto_parabolicInitialSpaceNorm_interior ht_oo).mono_left nhdsWithin_le_nhds)
        have ht2' : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u₂ s - u₂ t_star))
            (𝓝[>] t_star) (𝓝 0) :=
          squeeze_zero' (Eventually.of_forall fun _ ↦ weightedSpaceLNorm_nonneg _ _)
            (Eventually.of_forall fun s ↦ weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm _)
            ((hsol₂.tendsto_parabolicInitialSpaceNorm_interior ht_oo).mono_left nhdsWithin_le_nhds)
        have ht2 : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u₂ s - u_star)) (𝓝[>] t_star) (𝓝 0) :=
          ht2'.congr fun s ↦ weightedSpaceLNorm_congr_ae (EventuallyEq.rfl.sub hu_star_ae.symm)
        exact ⟨(hsol₁.2.2.2.2.2.2.2.1 t_star ht_oo).1, (hsol₁.2.2.2.2.2.2.2.1 t_star ht_oo).2,
          hu_star_ae, ht1, ht2⟩
    obtain ⟨hu_star_mem, hu_star_nn, hu_star_ae, hu_init₁, hu_init₂⟩ := hu_star_data
    -- Choose compact convex ball `K₀ ⊆ U` around `y_star`.
    obtain ⟨ε_U, hε_U, hball_U⟩ := Metric.isOpen_iff.mp hsys.1 y_star hy_star_U
    set r : ℝ := ε_U / 2
    have hr_pos : 0 < r := half_pos hε_U
    set K₀ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall y_star r
    have hK₀U : K₀ ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hε_U)).trans hball_U
    obtain ⟨lam, Lam, C_A, hDiff⟩ := exists_diffusionBoundsOn hsys.2.2.1 hK₀U
      (isCompact_closedBall y_star r) (convex_closedBall y_star r)
    set R_u : ℝ := weightedSpaceLNorm 1 u_star + 1
    have hRu_nn : 0 ≤ R_u := by linarith [weightedSpaceLNorm_nonneg 1 u_star]
    obtain ⟨L_B, M_B, hLB0, hMB0, hB_Lip, hB_bd⟩ :=
      exists_odeField_lipschitz_and_bound hsys.2.2.2 hK₀U (isCompact_closedBall y_star r) hRu_nn
    -- Find `δ₀ > 0` with `y₁, y₂ ∈ K₀` and `weightedSpaceLNorm 1 (uᵢ s) ≤ R_u` on `[t_*, t_*+δ₀]`.
    have hy₁_ev : ∀ᶠ s in 𝓝[>] t_star, y₁ s ∈ K₀ := by
      have hcont := hsol₁.continuousOn_ode t_star ⟨ht_nn, ht_lt⟩
      have hmono : 𝓝[>] t_star ≤ 𝓝[Ico 0 T] t_star := by
        rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT ht_lt)]
        exact nhdsWithin_mono t_star fun s hs ↦ ⟨ht_nn.trans hs.1.1.le, hs.1.2⟩
      exact (hcont.mono_left hmono) (Metric.closedBall_mem_nhds y_star hr_pos)
    have hy₂_ev : ∀ᶠ s in 𝓝[>] t_star, y₂ s ∈ K₀ := by
      have hcont := hsol₂.continuousOn_ode t_star ⟨ht_nn, ht_lt⟩
      rw [ContinuousWithinAt, ← hy_star_eq] at hcont
      have hmono : 𝓝[>] t_star ≤ 𝓝[Ico 0 T] t_star := by
        rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT ht_lt)]
        exact nhdsWithin_mono t_star fun s hs ↦ ⟨ht_nn.trans hs.1.1.le, hs.1.2⟩
      exact (hcont.mono_left hmono) (Metric.closedBall_mem_nhds y_star hr_pos)
    have hu₁_ev : ∀ᶠ s in 𝓝[>] t_star, weightedSpaceLNorm 1 (u₁ s - u_star) < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hu_init₁ 1 zero_lt_one] with s hs
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedSpaceLNorm_nonneg _ _)] at hs
    have hu₂_ev : ∀ᶠ s in 𝓝[>] t_star, weightedSpaceLNorm 1 (u₂ s - u_star) < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hu_init₂ 1 zero_lt_one] with s hs
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedSpaceLNorm_nonneg _ _)] at hs
    have hcomb_ev : ∀ᶠ s in 𝓝[>] t_star, s < T ∧ y₁ s ∈ K₀ ∧ y₂ s ∈ K₀ ∧
        weightedSpaceLNorm 1 (u₁ s - u_star) < 1 ∧ weightedSpaceLNorm 1 (u₂ s - u_star) < 1 := by
      filter_upwards [Ioo_mem_nhdsGT ht_lt, hy₁_ev, hy₂_ev, hu₁_ev, hu₂_ev]
        with s hs hy1 hy2 hu1 hu2
      exact ⟨hs.2, hy1, hy2, hu1, hu2⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hcomb_ev
    set C_stab : ℝ := L_B * (weightedFlowStabConst d lam Lam C_A 1 *
      weightedSpaceLNorm 1 u_star + 1)
    have hWstab1_nn : 0 ≤ weightedFlowStabConst d lam Lam C_A 1 :=
      weightedFlowStabConst_nonneg d hDiff.lam_pos hDiff.Lam_pos.le hDiff.C_A_nonneg zero_le_one
    have hCstab_nn : 0 ≤ C_stab :=
      mul_nonneg hLB0 (by linarith [mul_nonneg hWstab1_nn (weightedSpaceLNorm_nonneg 1 u_star)])
    set δ : ℝ := min (min (δ₀ / 2) 1) (1 / (2 * (C_stab + 1)))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_δ₀ : δ < δ₀ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_contr : δ * C_stab ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * (C_stab + 1)) := min_le_right _ _
      have h2 : δ * C_stab ≤ (1 / (2 * (C_stab + 1))) * (C_stab + 1) :=
        mul_le_mul h1 (by linarith) hCstab_nn (by positivity)
      have h3 : (1 / (2 * (C_stab + 1))) * (C_stab + 1) = 1 / 2 := by
        have : C_stab + 1 ≠ 0 := by linarith
        field_simp
      linarith
    set t₁ : ℝ := t_star + δ
    have ht_step : t_star < t₁ := by linarith
    have hstep_prop : ∀ s ∈ Ioc t_star t₁, s < T ∧ y₁ s ∈ K₀ ∧ y₂ s ∈ K₀ ∧
        weightedSpaceLNorm 1 (u₁ s - u_star) < 1 ∧ weightedSpaceLNorm 1 (u₂ s - u_star) < 1 :=
      fun s hs ↦ hδ₀ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2], hs.1⟩
    have ht₁_lt : t₁ < T := (hstep_prop t₁ (right_mem_Ioc.mpr ht_step)).1
    have hy₁K : ∀ s ∈ Icc t_star t₁, y₁ s ∈ K₀ := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact Metric.mem_closedBall_self hr_pos.le
      · exact (hstep_prop s ⟨hgt, hs.2⟩).2.1
    have hy₂K : ∀ s ∈ Icc t_star t₁, y₂ s ∈ K₀ := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [← hy_star_eq]; exact Metric.mem_closedBall_self hr_pos.le
      · exact (hstep_prop s ⟨hgt, hs.2⟩).2.2.1
    have hu₁_mem : ∀ s ∈ Icc t_star t₁, MemWeightedSpaceL 1 (u₁ s) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact hu_star_mem.1
      · exact (hsol₁.2.2.2.2.2.2.2.1 s
          ⟨lt_of_le_of_lt ht_nn hgt, lt_of_le_of_lt hs.2 ht₁_lt⟩).1.1
    have hu₂_mem : ∀ s ∈ Icc t_star t₁, MemWeightedSpaceL 1 (u₂ s) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact hu_star_mem.1.congr_ae hu_star_ae
      · exact (hsol₂.2.2.2.2.2.2.2.1 s
          ⟨lt_of_le_of_lt ht_nn hgt, lt_of_le_of_lt hs.2 ht₁_lt⟩).1.1
    have hu₁_bd : ∀ s ∈ Icc t_star t₁, weightedSpaceLNorm 1 (u₁ s) ≤ R_u := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · simp only [R_u]; linarith
      · have hsplit : u₁ s = u_star + (u₁ s - u_star) := by ext x; simp
        have htri := weightedSpaceLNorm_one_add_le hu_star_mem.1 ((hu₁_mem s hs).sub hu_star_mem.1)
        rw [← hsplit] at htri
        linarith [(hstep_prop s ⟨hgt, hs.2⟩).2.2.2.1]
    have hu₂_bd : ∀ s ∈ Icc t_star t₁, weightedSpaceLNorm 1 (u₂ s) ≤ R_u := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [weightedSpaceLNorm_congr_ae hu_star_ae.symm]; simp only [R_u]; linarith
      · have hsplit : u₂ s = u_star + (u₂ s - u_star) := by ext x; simp
        have htri := weightedSpaceLNorm_one_add_le hu_star_mem.1 ((hu₂_mem s hs).sub hu_star_mem.1)
        rw [← hsplit] at htri
        linarith [(hstep_prop s ⟨hgt, hs.2⟩).2.2.2.2]
    have hB₁_cont := continuousOn_odeField_of_regular hsol₁ ht_nn ht₁_lt hLB0 hB_Lip
      hy₁K hu₁_mem hu₁_bd hu_init₁
    have hB₂_cont := continuousOn_odeField_of_regular hsol₂ ht_nn ht₁_lt hLB0 hB_Lip
      hy₂K hu₂_mem hu₂_bd
      (hu_init₂.congr fun s ↦ weightedSpaceLNorm_congr_ae (EventuallyEq.rfl.sub hu_star_ae))
    obtain ⟨hftc₁, hy₁_Lip⟩ := regular_ode_integral_and_lip hsol₁ ht_nn ht₁_lt hB₁_cont
      (fun s hs ↦ hB_bd (u₁ s) (hu₁_mem s hs) (hu₁_bd s hs) (y₁ s) (hy₁K s hs))
    obtain ⟨hftc₂, hy₂_Lip⟩ := regular_ode_integral_and_lip hsol₂ ht_nn ht₁_lt hB₂_cont
      (fun s hs ↦ hB_bd (u₂ s) (hu₂_mem s hs) (hu₂_bd s hs) (y₂ s) (hy₂K s hs))
    -- Construct linear parabolic flows on `[t_star, t₁]` and identify them with `u₁, u₂`.
    obtain ⟨flow₁, _⟩ := exists_linearParabolicFlow hDiff hsys.1 ht_step hMB0 hy₁K hy₁_Lip
      hu_star_mem hu_star_nn
    obtain ⟨flow₂, _⟩ := exists_linearParabolicFlow hDiff hsys.1 ht_step hMB0 hy₂K hy₂_Lip
      hu_star_mem hu_star_nn
    have hident_flow : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (y : ℝ → EuclideanSpace ℝ (Fin m))
        (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
        (hyK : ∀ s ∈ Icc t_star t₁, y s ∈ K₀)
        (hu_init : Tendsto (fun s ↦ weightedSpaceLNorm 1 (u s - u_star)) (𝓝[>] t_star) (𝓝 0))
        (flow : LinearParabolicFlow A y t_star t₁ u_star),
        ∀ s ∈ Ioo t_star t₁, u s =ᵐ[volume] flow.u s := by
      intro u y hsol hyK hu_init flow s hs
      have hsub_oo : Ioo t_star t₁ ⊆ Ioo 0 T := fun r hr ↦
        ⟨lt_of_le_of_lt ht_nn hr.1, lt_of_lt_of_le hr.2 ht₁_lt.le⟩
      have hsub_ico : Ico t_star t₁ ⊆ Ico 0 T := fun r hr ↦
        ⟨ht_nn.trans hr.1, lt_of_lt_of_le hr.2 ht₁_lt.le⟩
      have hflow_cont : ∀ t₀' ∈ Ioo t_star t₁,
          Tendsto (fun r ↦ parabolicInitialSpaceENorm (flow.u r - flow.u t₀')) (𝓝 t₀') (𝓝 0) :=
        fun t₀' ht₀' ↦ by
          have hmem_ev : ∀ᶠ r in 𝓝 t₀', MemParabolicInitialSpace (flow.u r - flow.u t₀') := by
            filter_upwards [isOpen_Ioo.mem_nhds ht₀'] with r hr
            exact (flow.mem_X r (Ioo_subset_Icc_self hr)).sub
              (flow.mem_X t₀' (Ioo_subset_Icc_self ht₀'))
          have hnorm := flow.cont_X t₀' (Ioo_subset_Icc_self ht₀')
          rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀'.1 ht₀'.2)] at hnorm
          exact (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mp hnorm
      have hu_l2 : Tendsto (fun r ↦ eLpNorm (u r - u_star) 2 volume) (𝓝[>] t_star) (𝓝 0) := by
        have hmem_ev : ∀ᶠ r in 𝓝[>] t_star, MemWeightedSpaceL 1 (u r - u_star) := by
          filter_upwards [Ioo_mem_nhdsGT ht_step] with r hr
          exact (hsol.2.2.2.2.2.2.2.1 r (hsub_oo hr)).1.1.sub hu_star_mem.1
        have hen := (tendsto_weightedSpaceLNorm_nhds_zero_iff hmem_ev).mp hu_init
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hen
          (fun _ ↦ zero_le) (fun _ ↦ le_add_self)
      have hflow_l2 : Tendsto (fun r ↦ eLpNorm (flow.u r - u_star) 2 volume)
          (𝓝[>] t_star) (𝓝 0) := by
        have hmono : 𝓝[>] t_star ≤ 𝓝[Icc t_star t₁] t_star := by
          rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT ht_step)]
          exact nhdsWithin_mono t_star fun r hr ↦ Ioo_subset_Icc_self hr.1
        have hX := (flow.cont_X t_star (left_mem_Icc.mpr ht_step.le)).mono_left hmono
        rw [flow.u_init] at hX
        have hmem_ev : ∀ᶠ r in 𝓝[>] t_star, MemParabolicInitialSpace (flow.u r - u_star) := by
          filter_upwards [Ioo_mem_nhdsGT ht_step] with r hr
          exact (flow.mem_X r (Ioo_subset_Icc_self hr)).sub hu_star_mem
        have hen := (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mp hX
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hen
          (fun _ ↦ zero_le) (fun r ↦ ?_)
        classical
        dsimp only [Function.comp_apply]
        by_cases hH : MemWholeSpaceSobolevH1 (flow.u r - u_star)
        · rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hH h,
            weightedSpaceLENorm_apply]
          exact le_trans le_add_self le_self_add
        · rw [parabolicInitialSpaceENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH]
          exact le_top
      exact weak_parabolic_unique_on_Ioo hsys.1 hsys.2.2.1 (hsol.continuousOn_ode.mono hsub_ico)
        (fun r hr ↦ hK₀U (hyK r (Ico_subset_Icc_self hr))) hu_star_mem.1.2
        (fun r hr ↦ (hsol.2.2.2.2.2.2.2.1 r (hsub_oo hr)).1)
        (fun r hr ↦ flow.mem_X r (Ioo_subset_Icc_self hr))
        (fun r hr ↦ hsol.2.2.2.2.2.2.2.2.1 r (hsub_oo hr)) hflow_cont hu_l2 hflow_l2
        ((isWeakParabolicDivSolutionOn_iff_Ioo.mp hsol.2.2.2.2.2.2.2.2.2.2).mono ht_nn ht₁_lt.le)
        flow.weak_sol s hs
    have hae₁ := hident_flow u₁ y₁ hsol₁ hy₁K hu_init₁ flow₁
    have hae₂ := hident_flow u₂ y₂ hsol₂ hy₂K hu_init₂ flow₂
    -- Maximize `‖y₁ s - y₂ s‖` over `[t_star, t₁]` and apply the contraction bound.
    have hdiff_cont : ContinuousOn (fun s ↦ ‖y₁ s - y₂ s‖) (Icc t_star t₁) := by
      have hsub_ico : Icc t_star t₁ ⊆ Ico 0 T := fun s hs ↦
        ⟨ht_nn.trans hs.1, lt_of_le_of_lt hs.2 ht₁_lt⟩
      exact ((hsol₁.continuousOn_ode.mono hsub_ico).sub
        (hsol₂.continuousOn_ode.mono hsub_ico)).norm
    obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_step.le) hdiff_cont
    set D : ℝ := ‖y₁ s_max - y₂ s_max‖
    have hD_nn : 0 ≤ D := norm_nonneg _
    have hy_diff_le : ∀ s ∈ Icc t_star t₁, ‖y₁ s - y₂ s‖ ≤ D := fun s hs ↦ hs_max hs
    have hB_diff_oo : ∀ r ∈ Ioo t_star t₁,
        ‖B (u₁ r) (y₁ r) - B (u₂ r) (y₂ r)‖ ≤ C_stab * D := fun r hr ↦ by
      have hstab := linearParabolicFlow_weightedSpaceLNorm_sub_le hDiff hsys.1 ht_step hMB0 hMB0
        hy₁K hy₂K hy₁_Lip hy₂_Lip hu_star_mem hu_star_nn flow₁ flow₂ hD_nn hy_diff_le
        (Ioo_subset_Icc_self hr)
      have hcong : weightedSpaceLNorm 1 (u₁ r - u₂ r) =
          weightedSpaceLNorm 1 (flow₁.u r - flow₂.u r) :=
        weightedSpaceLNorm_congr_ae ((hae₁ r hr).sub (hae₂ r hr))
      have hwmono : weightedFlowStabConst d lam Lam C_A (t₁ - t_star) ≤
          weightedFlowStabConst d lam Lam C_A 1 := by
        have hsub_eq : t₁ - t_star = δ := by simp only [t₁]; ring
        rw [hsub_eq]
        exact weightedFlowStabConst_mono d hDiff.lam_pos hDiff.Lam_pos.le hDiff.C_A_nonneg
          hδ_pos.le hδ_le_one
      have hu_diff : weightedSpaceLNorm 1 (u₁ r - u₂ r) ≤
          weightedFlowStabConst d lam Lam C_A 1 * weightedSpaceLNorm 1 u_star * D := by
        rw [hcong]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hwmono hD_nn) (weightedSpaceLNorm_nonneg 1 u_star)
        linarith
      have hlip := hB_Lip (u₁ r) (u₂ r) (hu₁_mem r (Ioo_subset_Icc_self hr))
        (hu₂_mem r (Ioo_subset_Icc_self hr)) (hu₁_bd r (Ioo_subset_Icc_self hr))
        (hu₂_bd r (Ioo_subset_Icc_self hr)) (y₁ r) (hy₁K r (Ioo_subset_Icc_self hr))
        (y₂ r) (hy₂K r (Ioo_subset_Icc_self hr))
      calc ‖B (u₁ r) (y₁ r) - B (u₂ r) (y₂ r)‖
          ≤ L_B * (weightedFlowStabConst d lam Lam C_A 1 * weightedSpaceLNorm 1 u_star * D + D) :=
            hlip.trans (mul_le_mul_of_nonneg_left
              (add_le_add hu_diff (hy_diff_le r (Ioo_subset_Icc_self hr))) hLB0)
        _ = C_stab * D := by simp only [C_stab]; ring
    have hB_diff_cc : ∀ r ∈ Icc t_star t₁,
        ‖B (u₁ r) (y₁ r) - B (u₂ r) (y₂ r)‖ ≤ C_stab * D := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
      · have heq : B (u₁ t_star) (y₁ t_star) = B (u₂ t_star) (y₂ t_star) := by
          rw [← hy_star_eq]; exact hsys.2.2.2.congr_ae hy_star_U hu_star_ae
        rw [heq, sub_self, norm_zero]
        exact mul_nonneg hCstab_nn hD_nn
      rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
      · have hcont : ContinuousOn (fun s ↦ ‖B (u₁ s) (y₁ s) - B (u₂ s) (y₂ s)‖) (Icc t_star t₁) :=
          (hB₁_cont.sub hB₂_cont).norm
        have hmono : 𝓝[<] t₁ ≤ 𝓝[Icc t_star t₁] t₁ := by
          rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsLT ht_step)]
          exact nhdsWithin_mono t₁ fun s hs ↦ Ioo_subset_Icc_self hs.1
        have htend := (hcont t₁ (right_mem_Icc.mpr ht_step.le)).mono_left hmono
        exact le_of_tendsto htend (by
          filter_upwards [Ioo_mem_nhdsLT ht_step] with s hs; exact hB_diff_oo s hs)
      · exact hB_diff_oo r ⟨hr_gt, hr_lt⟩
    have hD_le : D ≤ (1 / 2) * D := by
      have h1 := hftc₁ t_star (left_mem_Icc.mpr ht_step.le) s_max hs_max_mem hs_max_mem.1
      have h2 := hftc₂ t_star (left_mem_Icc.mpr ht_step.le) s_max hs_max_mem hs_max_mem.1
      have hint₁ : IntervalIntegrable (fun r ↦ B (u₁ r) (y₁ r)) volume t_star s_max :=
        (hB₁_cont.mono
          (uIcc_of_le hs_max_mem.1 ▸ Icc_subset_Icc le_rfl hs_max_mem.2)).intervalIntegrable
      have hint₂ : IntervalIntegrable (fun r ↦ B (u₂ r) (y₂ r)) volume t_star s_max :=
        (hB₂_cont.mono
          (uIcc_of_le hs_max_mem.1 ▸ Icc_subset_Icc le_rfl hs_max_mem.2)).intervalIntegrable
      have hsub_eq : y₁ s_max - y₂ s_max =
          ∫ r in t_star..s_max, (B (u₁ r) (y₁ r) - B (u₂ r) (y₂ r)) := by
        have hy_eq : y₁ t_star = y₂ t_star := hy_star_eq
        rw [intervalIntegral.integral_sub hint₁ hint₂, ← h1, ← h2, hy_eq]
        abel
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_stab * D)
        fun r hr ↦ hB_diff_cc r (Icc_subset_Icc le_rfl hs_max_mem.2
          (Ioc_subset_Icc_self (uIoc_of_le hs_max_mem.1 ▸ hr)))
      rw [← hsub_eq, abs_of_nonneg (sub_nonneg.mpr hs_max_mem.1)] at hint_le
      calc D ≤ (C_stab * D) * (s_max - t_star) := hint_le
        _ ≤ (C_stab * D) * δ := mul_le_mul_of_nonneg_left
            (by linarith [hs_max_mem.2]) (mul_nonneg hCstab_nn hD_nn)
        _ = (δ * C_stab) * D := by ring
        _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hδ_contr hD_nn
    have hD_zero : D = 0 := by linarith
    have ht₁_mem_S : t₁ ∈ S := by
      refine ⟨⟨by linarith, ht₁_lt.le⟩, fun s hs ↦ ?_⟩
      rcases lt_or_ge s t_star with hlt | hge
      · exact hagree_lt s ⟨hs.1, hlt⟩
      · have h0 : ‖y₁ s - y₂ s‖ ≤ 0 := hD_zero ▸ hy_diff_le s ⟨hge, hs.2.le⟩
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hle_sup : t₁ ≤ t_star := le_csSup hS_bdd ht₁_mem_S
    linarith
  refine ⟨hy_eq, ?_⟩
  have hweak₂_y₁ : IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y₁ t) v) u₂ :=
    hsol₂.2.2.2.2.2.2.2.2.2.2.congr_ae
      (fun s hs _ ↦ by rw [hy_eq s ⟨hs.1.le, hs.2⟩]) (fun _ _ ↦ EventuallyEq.rfl)
  exact weak_parabolic_unique_on hsys.1 hsys.2.2.1 hsol₁.continuousOn_ode hsol₁.2.2.2.1
    hinit.1.1 (fun s hs ↦ (hsol₁.2.2.2.2.2.2.2.1 s hs).1)
    (fun s hs ↦ (hsol₂.2.2.2.2.2.2.2.1 s hs).1)
    hsol₁.2.2.2.2.2.2.2.2.1 hsol₂.2.2.2.2.2.2.2.2.1
    hsol₁.2.2.2.2.2.2.2.2.2.1 hsol₂.2.2.2.2.2.2.2.2.2.1
    hsol₁.2.2.2.2.2.2.2.2.2.2 hweak₂_y₁

end TauCeti.PDE
