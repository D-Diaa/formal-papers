/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicardStep

/-!
# Picard Single-Step Contraction in $H^N$ and Tame Subinterval Step Estimates

1. Time-shift closure of `IsPicardState` and weighted $\nu^{-1} L^2$ bounds for forcing
   differences `picardForcing u - picardForcing v`.
2. `exists_picard_HN_step`: ball closure and $(1/4)$ contraction in weighted $H^N$ on
   $[0, \Delta t]$.
3. `exists_picard_Hm_substep`: tame $H^m$ ($m \ge N+1$) subinterval step and difference bounds.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PicardSubHelpers

variable {d : ℕ}

private lemma guoCollisionFreq_pos_sub (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

lemma IsPicardState.shift {γ : ℝ} {b : ℝ → ℝ} {T t₀ δ : ℝ}
    (ht₀ : 0 ≤ t₀) (hδ : 0 ≤ δ) (ht₀δ : t₀ + δ ≤ T)
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) :
    IsPicardState d γ b δ (fun s ↦ u (t₀ + s)) where
  duhamel := by
    refine ⟨fun s hs ↦
      hu.duhamel.smooth (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      fun α β ↦ ?_⟩
    have hmap : Continuous (fun q : Set.Icc (0 : ℝ) δ ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ((⟨t₀ + q.1.1,
            ⟨by linarith [q.1.2.1], by linarith [q.1.2.2]⟩⟩ : Set.Icc (0 : ℝ) T),
          q.2)) :=
      (Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.comp continuous_fst)) _).prodMk
        continuous_snd
    exact (hu.duhamel.cont_deriv α β).comp hmap
  fin s hs k := hu.fin (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ k
  nu_ae m := by
    have hae : ∀ᵐ s ∂volume,
        s ∈ Set.Ioc 0 δ → HasPhaseNuNorm d γ b m (u (t₀ + s)) := by
      have h1 : ∀ᵐ r ∂volume, r ∈ Set.Ioc 0 T → HasPhaseNuNorm d γ b m (u r) := by
        simpa only [ae_restrict_iff' measurableSet_Ioc] using hu.nu_ae m
      have hmp : MeasurePreserving (fun s : ℝ ↦ t₀ + s) volume volume :=
        measurePreserving_add_left volume t₀
      filter_upwards [hmp.quasiMeasurePreserving.ae h1] with s hs hs_mem
      exact hs ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    simpa only [ae_restrict_iff' measurableSet_Ioc] using hae
  l2_bdd m := by
    obtain ⟨M, hM⟩ := hu.l2_bdd m
    exact ⟨M, fun s hs ↦ hM (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  nu_int m := by
    have hii : IntervalIntegrable (fun r ↦ phaseNuNormSq d γ b m (u r)) volume t₀
        (t₀ + δ) :=
      (hu.nu_int m).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht₀ (by linarith))
        (Set.mem_uIcc_of_le (by linarith) ht₀δ))
    have hcomp := hii.comp_add_right t₀
    simpa only [sub_self, add_sub_cancel_right, add_comm t₀] using hcomp

lemma picardForcing_wPhaseNuInv_unif {N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ C_K K_G : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ 0 ≤ C_K ∧ 0 ≤ K_G ∧
      ∀ {R : ℝ}, 0 < R → ∀ {T : ℝ}, 0 ≤ T →
      ∀ {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPicardState d γ b T u →
      ∀ {w : ℝ}, 0 < w → w ≤ w₀ →
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ∀ q ∈ phaseMultiIndices d m,
        Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
          (volume.prod volume)) ∧
      (∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2) volume 0 T) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s) ≤
          2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * wPhaseNormSq d w m (u s)) +
          2 * K_G * R ^ (2 * γ) *
            (2 * phaseNormSq d m (u s) * phaseNormSq d N (u s) +
             (phaseNormSq d (m - 1) (u s)) ^ 2)) := by
  obtain ⟨w₀, C_K, hw₀_pos, hw₀_le1, hCK_nn, hK⟩ :=
    exists_guoLinearK_wPhaseNuInv_est hd hγ₀ hγ₁ hb m hε
  obtain ⟨K_G, hKG_nn, hG⟩ := exists_phase_guoGamma_thetaR_wNuInv_ge hd hN hm hγ₀ hγ₁ hb
  refine ⟨w₀, C_K, K_G, hw₀_pos, hw₀_le1, hCK_nn, hKG_nn,
    fun {R} hR {T} hT₀ {u} hu {w} hw_pos hw_le ↦ ?_⟩
  have hw_le1 : w ≤ 1 := hw_le.trans hw₀_le1
  obtain ⟨w_u, _, _, hw_u_pos, _, _, _, hprop_u⟩ :=
    picardForcing_wPhaseNuInv_props hd hN hm hγ₀ hγ₁ hb hR hT₀ hu zero_lt_one
  refine ⟨(hprop_u hw_u_pos le_rfl).1, (hprop_u hw_u_pos le_rfl).2.1, ?_⟩
  have hth_bd : ∀ w', |thetaR (d := d) γ R w'| ≤ (1 : ℝ) := fun w' ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w')]; exact thetaR_le_one hγ₀ R w'
  have hK_df :=
    isDuhamelForcing_guoLinearK hd hγ₀ hγ₁ hb hu.duhamel hu.fin hu.unif_deriv_bound
  have hG_df := isDuhamelForcing_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
    hu.duhamel hu.duhamel hu.unif_deriv_bound hu.unif_deriv_bound
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae m] with s hs hnu_s
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
  have hK_s := hK hw_pos hw_le (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc) hnu_s
  have hG_s := hG hR (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc)
    (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc)
  have hsm_K := (hK_df.smooth s hsIcc).of_infty (k := m)
  have hsm_G := (hG_df.smooth s hsIcc).of_infty (k := m)
  have hadd := wPhaseNuInvNormSq_add_le hd hγ₀ hγ₁ hb hw_pos.le m hsm_K hsm_G hK_s.1 hG_s.1
  calc wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s)
      ≤ 2 * wPhaseNuInvNormSq d γ b w m (fun y w' ↦ guoLinearK d γ b (u s y) w') +
        2 * wPhaseNuInvNormSq d γ b w m
          (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (u s y) (u s y) w') := hadd
    _ ≤ 2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * wPhaseNormSq d w m (u s)) +
        2 * (K_G * R ^ (2 * γ) *
          (phaseNormSq d m (u s) * phaseNormSq d N (u s) +
           phaseNormSq d N (u s) * phaseNormSq d m (u s) +
           phaseNormSq d (m - 1) (u s) * phaseNormSq d (m - 1) (u s))) :=
        add_le_add (mul_le_mul_of_nonneg_left hK_s.2 zero_le_two)
          (mul_le_mul_of_nonneg_left (hG_s.2 hw_pos hw_le1) zero_le_two)
    _ = 2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * wPhaseNormSq d w m (u s)) +
        2 * K_G * R ^ (2 * γ) *
          (2 * phaseNormSq d m (u s) * phaseNormSq d N (u s) +
           (phaseNormSq d (m - 1) (u s)) ^ 2) := by ring

lemma picardForcing_sub_wPhaseNuInv_props {N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ C_K K_G : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ 0 ≤ C_K ∧ 0 ≤ K_G ∧
      ∀ {R : ℝ}, 0 < R → ∀ {T : ℝ}, 0 ≤ T →
      ∀ {u v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPicardState d γ b T u → IsPicardState d γ b T v →
      ∀ {w : ℝ}, 0 < w → w ≤ w₀ →
      let F_diff : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun s y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w'
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ∀ q ∈ phaseMultiIndices d m,
        Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2)
          (volume.prod volume)) ∧
      (∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2) volume 0 T) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        wPhaseNuInvNormSq d γ b w m (F_diff s) ≤
          4 * (ε * wPhaseNuNormSq d γ b w m (fun y w' ↦ u s y w' - v s y w') +
               C_K * wPhaseNormSq d w m (fun y w' ↦ u s y w' - v s y w')) +
          4 * K_G * R ^ (2 * γ) *
            (phaseNormSq d m (fun y w' ↦ u s y w' - v s y w') *
               (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
             phaseNormSq d N (fun y w' ↦ u s y w' - v s y w') *
               (phaseNormSq d m (u s) + phaseNormSq d m (v s)) +
             2 * phaseNormSq d (m - 1) (fun y w' ↦ u s y w' - v s y w') *
               (phaseNormSq d (m - 1) (u s) + phaseNormSq d (m - 1) (v s)))) := by
  obtain ⟨w₀, C_K, hw₀_pos, hw₀_le1, hCK_nn, hK⟩ :=
    exists_guoLinearK_wPhaseNuInv_est hd hγ₀ hγ₁ hb m hε
  obtain ⟨K_G, hKG_nn, hG⟩ := exists_phase_guoGamma_thetaR_wNuInv_ge hd hN hm hγ₀ hγ₁ hb
  refine ⟨w₀, C_K, K_G, hw₀_pos, hw₀_le1, hCK_nn, hKG_nn,
    fun {R} hR {T} hT₀ {u v} hu hv {w} hw_pos hw_le ↦ ?_⟩
  dsimp only
  have hw_le1 : w ≤ 1 := hw_le.trans hw₀_le1
  have hν_pos : ∀ z, 0 < guoCollisionFreq d γ b z :=
    guoCollisionFreq_pos_sub hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hFu_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
  have hFv_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hv
  have hF_df := hFu_df.sub hFv_df
  let F_diff : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w'
  have hsub_st := hu.sub hγ₀ hγ₁ hb hd hT₀ hv
  have hth_bd : ∀ z, |thetaR (d := d) γ R z| ≤ (1 : ℝ) := fun z ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R z)]; exact thetaR_le_one hγ₀ R z
  obtain ⟨w_u, _, _, hw_u_pos, _, _, _, hprop_u⟩ :=
    picardForcing_wPhaseNuInv_props hd hN hm hγ₀ hγ₁ hb hR hT₀ hu zero_lt_one
  obtain ⟨w_v, _, _, hw_v_pos, _, _, _, hprop_v⟩ :=
    picardForcing_wPhaseNuInv_props hd hN hm hγ₀ hγ₁ hb hR hT₀ hv zero_lt_one
  have hu_int := (hprop_u hw_u_pos le_rfl).1
  have hu_ii := (hprop_u hw_u_pos le_rfl).2.1
  have hv_int := (hprop_v hw_v_pos le_rfl).1
  have hv_ii := (hprop_v hw_v_pos le_rfl).2.1
  have hF_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ∀ q ∈ phaseMultiIndices d m,
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2)
        (volume.prod volume) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hu_int, hv_int]
      with s hs hsu hsv q hq
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    have hsm_q := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
      (hF_df.smooth s hsIcc).of_infty
    have hae : AEStronglyMeasurable
        (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2)
        (volume.prod volume) :=
      (((hν_cont.comp continuous_snd).inv₀ fun z ↦ (hν_pos z.2).ne').mul
        (hsm_q.continuous.pow 2)).aestronglyMeasurable
    refine (((hsu q hq).add (hsv q hq)).const_mul 2).mono' hae (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))]
    have hpt := congrFun (congrFun (phasePartialDeriv_sub q.1 q.2
      (hFu_df.smooth s hsIcc).of_infty (hFv_df.smooth s hsIcc).of_infty) z.1) z.2
    have hdiff_s : F_diff s = picardForcing d γ b R u s - picardForcing d γ b R v s := rfl
    rw [hdiff_s, hpt]
    dsimp only [Pi.sub_apply]
    have hinv_nn : 0 ≤ (guoCollisionFreq d γ b z.2)⁻¹ := inv_nonneg.mpr (hν_pos z.2).le
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg
      (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2 +
       phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2)]
  have hF_ii : ∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2) volume 0 T := by
    intro q hq
    let B : ℝ → ℝ := fun s ↦
      2 * (∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2) +
      2 * (∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2) ^ 2)
    have hB_ii : IntervalIntegrable B volume 0 T :=
      ((hu_ii q hq).const_mul 2).add ((hv_ii q hq).const_mul 2)
    have hsum_ii := intervalIntegrable_phase_sum_of_bound hT₀ {q} (fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one)
      (fun p s z ↦ (guoCollisionFreq d γ b z.2)⁻¹ *
        (phasePartialDeriv p.1 p.2 (F_diff s) z.1 z.2) ^ 2)
      (fun _ _ _ _ z ↦ mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))
      (fun p _ ↦ (((hν_cont.comp (continuous_snd.comp continuous_snd)).inv₀
        fun r ↦ (hν_pos r.2.2).ne').mul ((hF_df.cont_deriv p.1 p.2).pow 2)))
      (fun p hp ↦ by
        rw [Finset.mem_singleton.mp hp]
        exact hF_ae.mono fun _ h ↦ h q hq) hB_ii ?_
    · simpa only [Finset.sum_singleton, one_mul] using hsum_ii
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hu_int, hv_int] with s hs hsu hsv
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      simp only [Finset.sum_singleton, one_mul, B]
      have hmaj : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2) +
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2) ^ 2))
          (volume.prod volume) := ((hsu q hq).const_mul 2).add ((hsv q hq).const_mul 2)
      have hle_pt : ∀ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (F_diff s) z.1 z.2) ^ 2 ≤
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2) +
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2) ^ 2) := fun z ↦ by
        have hpt := congrFun (congrFun (phasePartialDeriv_sub q.1 q.2
          (hFu_df.smooth s hsIcc).of_infty (hFv_df.smooth s hsIcc).of_infty) z.1) z.2
        have hdiff_s : F_diff s = picardForcing d γ b R u s - picardForcing d γ b R v s := rfl
        rw [hdiff_s, hpt]
        dsimp only [Pi.sub_apply]
        have hinv_nn : 0 ≤ (guoCollisionFreq d γ b z.2)⁻¹ := inv_nonneg.mpr (hν_pos z.2).le
        nlinarith [sq_nonneg
          (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2 +
           phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2)]
      have hmono := integral_mono (((hsu q hq).add (hsv q hq)).const_mul 2 |>.mono'
        ((((hν_cont.comp continuous_snd).inv₀ fun z ↦ (hν_pos z.2).ne').mul
          ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
            (hF_df.smooth s hsIcc).of_infty).continuous.pow 2)).aestronglyMeasurable)
        (.of_forall fun z ↦ by
          dsimp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.inv_apply,
            Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))]
          exact (hle_pt z).trans_eq (by ring))) hmaj hle_pt
      rw [← Measure.volume_eq_prod] at hsu hsv hmaj hmono
      have h1 : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)) volume :=
        (hsu q hq).const_mul 2
      have h2 : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ((guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R v s) z.1 z.2) ^ 2)) volume :=
        (hsv q hq).const_mul 2
      refine hmono.trans_eq ?_
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  refine ⟨hF_ae, hF_ii, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae N, hv.nu_ae N,
    hu.nu_ae m, hv.nu_ae m, hsub_st.nu_ae m] with s hs hNu hNv hmu hmv hsub_nu
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
  let D : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w' ↦ u s y w' - v s y w'
  have hD_sm := hsub_st.duhamel.smooth s hsIcc
  have hD_fin := hsub_st.fin s hsIcc
  have hu_bdd := hasPhaseBoundedDerivs_of_infty (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc) 0
  have hv_bdd := hasPhaseBoundedDerivs_of_infty (hv.duhamel.smooth s hsIcc) (hv.fin s hsIcc) 0
  have hu_bdd_m :=
    hasPhaseBoundedDerivs_of_infty (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc) (2 * m)
  have hv_bdd_m :=
    hasPhaseBoundedDerivs_of_infty (hv.duhamel.smooth s hsIcc) (hv.fin s hsIcc) (2 * m)
  have hD_bdd_m := hasPhaseBoundedDerivs_of_infty hD_sm hD_fin (2 * m)
  have hK_D := hK hw_pos hw_le hD_sm hD_fin hsub_nu
  have hG_Du := hG hR hD_sm hD_fin (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc)
  have hG_vD := hG hR (hv.duhamel.smooth s hsIcc) (hv.fin s hsIcc) hD_sm hD_fin
  have hK_sm := (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hD_sm hD_fin).of_infty (k := m)
  have hDu_sm := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
    m hD_bdd_m hu_bdd_m
  have hvD_sm := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
    m hv_bdd_m hD_bdd_m
  have heq_F : F_diff s = fun x w' ↦ guoLinearK d γ b (D x) w' +
      (guoGammaWith d γ b (thetaR γ R) (D x) (u s x) w' +
       guoGammaWith d γ b (thetaR γ R) (v s x) (D x) w') := by
    ext x w'
    have hKl := guoLinearK_sub_pt hd hN hγ₀ hγ₁ hb (hu.duhamel.smooth s hsIcc)
      (hu.fin s hsIcc) hNu (hv.duhamel.smooth s hsIcc) (hv.fin s hsIcc) hNv x w'
    have hGl := guoGammaWith_sub_self hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
      hu_bdd hv_bdd x w'
    simp only [F_diff, picardForcing_apply]
    have hsub_K := hKl
    change (guoLinearK d γ b (u s x) w' + guoGammaWith d γ b (thetaR γ R) (u s x) (u s x) w') -
        (guoLinearK d γ b (v s x) w' + guoGammaWith d γ b (thetaR γ R) (v s x) (v s x) w') = _
    linarith [hKl, hGl]
  have hG2_int : ∀ q ∈ phaseMultiIndices d m,
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2
          (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w' +
            guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w') z.1 z.2) ^ 2)
        (volume.prod volume) := fun q hq ↦ by
    have hsm_q : IsPhaseSmooth d (0 : ℕ) (phasePartialDeriv q.1 q.2
        (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w' +
          guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w')) :=
      IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
        ((hDu_sm.add hvD_sm).of_le
          (by exact_mod_cast (by simpa only [zero_add] using mem_phaseMultiIndices.mp hq)))
    have hae : AEStronglyMeasurable
        (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2
            (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w' +
              guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w') z.1 z.2) ^ 2)
        (volume.prod volume) :=
      (((hν_cont.comp continuous_snd).inv₀ fun z ↦ (hν_pos z.2).ne').mul
        (hsm_q.continuous.pow 2)).aestronglyMeasurable
    refine (((hG_Du.1 q hq).add (hG_vD.1 q hq)).const_mul 2).mono' hae (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))]
    have hq_le : ((∑ i, q.1 i + ∑ i, q.2 i : ℕ) : WithTop ℕ∞) ≤ (m : ℕ) := by
      exact_mod_cast mem_phaseMultiIndices.mp hq
    have hpt := congrFun (congrFun (phasePartialDeriv_add q.1 q.2
      (hDu_sm.of_le hq_le) (hvD_sm.of_le hq_le)) z.1) z.2
    change (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2
      ((fun x v_1 ↦ guoGammaWith d γ b (thetaR γ R) (D x) (u s x) v_1) +
       (fun x v_1 ↦ guoGammaWith d γ b (thetaR γ R) (v s x) (D x) v_1)) z.1 z.2) ^ 2 ≤ _
    rw [hpt]
    dsimp only [Pi.add_apply]
    have hinv_nn : 0 ≤ (guoCollisionFreq d γ b z.2)⁻¹ := inv_nonneg.mpr (hν_pos z.2).le
    nlinarith [sq_nonneg
      (phasePartialDeriv q.1 q.2
          (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w') z.1 z.2 -
       phasePartialDeriv q.1 q.2
          (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w') z.1 z.2)]
  change wPhaseNuInvNormSq d γ b w m (F_diff s) ≤ _
  rw [heq_F]
  have h1 := wPhaseNuInvNormSq_add_le hd hγ₀ hγ₁ hb hw_pos.le m hK_sm (hDu_sm.add hvD_sm)
    hK_D.1 hG2_int
  have h2 := wPhaseNuInvNormSq_add_le hd hγ₀ hγ₁ hb hw_pos.le m hDu_sm hvD_sm
    hG_Du.1 hG_vD.1
  calc wPhaseNuInvNormSq d γ b w m (fun x w' ↦ guoLinearK d γ b (D x) w' +
        (guoGammaWith d γ b (thetaR γ R) (D x) (u s x) w' +
         guoGammaWith d γ b (thetaR γ R) (v s x) (D x) w'))
      ≤ 2 * wPhaseNuInvNormSq d γ b w m (fun y w' ↦ guoLinearK d γ b (D y) w') +
        2 * wPhaseNuInvNormSq d γ b w m
          (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w' +
            guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w') := h1
    _ ≤ 2 * (ε * wPhaseNuNormSq d γ b w m D + C_K * wPhaseNormSq d w m D) +
        2 * (2 * wPhaseNuInvNormSq d γ b w m
            (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (D y) (u s y) w') +
          2 * wPhaseNuInvNormSq d γ b w m
            (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (v s y) (D y) w')) :=
        add_le_add (mul_le_mul_of_nonneg_left hK_D.2 zero_le_two)
          (mul_le_mul_of_nonneg_left h2 zero_le_two)
    _ ≤ 4 * (ε * wPhaseNuNormSq d γ b w m D + C_K * wPhaseNormSq d w m D) +
        4 * (K_G * R ^ (2 * γ) *
            (phaseNormSq d m D * phaseNormSq d N (u s) +
             phaseNormSq d N D * phaseNormSq d m (u s) +
             phaseNormSq d (m - 1) D * phaseNormSq d (m - 1) (u s)) +
          K_G * R ^ (2 * γ) *
            (phaseNormSq d m (v s) * phaseNormSq d N D +
             phaseNormSq d N (v s) * phaseNormSq d m D +
             phaseNormSq d (m - 1) (v s) * phaseNormSq d (m - 1) D)) := by
        have hK_nn : 0 ≤ ε * wPhaseNuNormSq d γ b w m D + C_K * wPhaseNormSq d w m D :=
          add_nonneg (mul_nonneg hε.le (wPhaseNuNormSq_nonneg hd hγ₀ hγ₁ hb hw_pos.le m D))
            (mul_nonneg hCK_nn (wPhaseNormSq_nonneg hw_pos.le m D))
        linarith [hK_D.2, hG_Du.2 hw_pos hw_le1, hG_vD.2 hw_pos hw_le1]
    _ ≤ 4 * (ε * wPhaseNuNormSq d γ b w m D + C_K * wPhaseNormSq d w m D) +
        4 * K_G * R ^ (2 * γ) *
          (phaseNormSq d m D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
           phaseNormSq d N D * (phaseNormSq d m (u s) + phaseNormSq d m (v s)) +
           2 * phaseNormSq d (m - 1) D *
             (phaseNormSq d (m - 1) (u s) + phaseNormSq d (m - 1) (v s))) := by
        have h1 := phaseNormSq_nonneg d (m - 1) D
        have h2 := phaseNormSq_nonneg d (m - 1) (u s)
        have h3 := phaseNormSq_nonneg d (m - 1) (v s)
        have hKG : 0 ≤ K_G * R ^ (2 * γ) := mul_nonneg hKG_nn (Real.rpow_nonneg hR.le _)
        have h4 : 0 ≤ phaseNormSq d (m - 1) D *
            (phaseNormSq d (m - 1) (u s) + phaseNormSq d (m - 1) (v s)) :=
          mul_nonneg h1 (add_nonneg h2 h3)
        nlinarith

private lemma intervalIntegral_wPhaseNuInv_le (_hd : 2 ≤ d)
    {γ : ℝ} (_hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (_hb : IsGradCutoffProfile d b)
    {w T : ℝ} (_hw₀ : 0 ≤ w) (hT₀ : 0 ≤ T) (m : ℕ)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_ii : ∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2) volume 0 T)
    {g : ℝ → ℝ} (hg_ii : IntervalIntegrable g volume 0 T)
    (hle : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      wPhaseNuInvNormSq d γ b w m (F s) ≤ g s) :
    (∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)) ≤
      ∫ s in (0 : ℝ)..T, g s := by
  have hF_w_ii : IntervalIntegrable (fun s ↦ wPhaseNuInvNormSq d γ b w m (F s)) volume 0 T := by
    simp_rw [wPhaseNuInvNormSq_def]
    have hfun : (fun s ↦ ∑ p ∈ phaseMultiIndices d m, (w ^ ∑ i, p.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv p.1 p.2 (F s) z.1 z.2) ^ 2) =
        ∑ p ∈ phaseMultiIndices d m, fun s ↦ (w ^ ∑ i, p.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv p.1 p.2 (F s) z.1 z.2) ^ 2 := by
      ext s; simp
    rw [hfun]
    exact IntervalIntegrable.sum _ fun q hq ↦ (hF_ii q hq).const_mul _
  rw [intervalIntegral.integral_of_le hT₀, intervalIntegral.integral_of_le hT₀]
  exact setIntegral_mono_ae_restrict
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hF_w_ii)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hg_ii) hle

lemma picardStep_add_shift {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} {R T t₀ τ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : 0 ≤ τ) (ht₀τ : t₀ + τ ≤ T)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T (picardForcing d γ b R u))
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    picardStep d γ b R φ₀ u (t₀ + τ) x v =
      guoS d γ b τ (picardStep d γ b R φ₀ u t₀) x v +
        guoDuhamel d γ b (picardForcing d γ b R (fun s ↦ u (t₀ + s))) τ x v := by
  have hS : guoS d γ b (t₀ + τ) φ₀ x v = guoS d γ b τ (guoS d γ b t₀ φ₀) x v := by
    have hadd := congrFun (congrFun (guoS_add (d := d) γ b τ t₀ φ₀) x) v
    rw [add_comm τ t₀] at hadd
    exact hadd.symm
  have hD := guoDuhamel_add_shift hγ₀ hγ₁ b hF ht₀ hτ ht₀τ x v
  have hS_lin : guoS d γ b τ (picardStep d γ b R φ₀ u t₀) x v =
      guoS d γ b τ (guoS d γ b t₀ φ₀) x v +
        guoS d γ b τ (guoDuhamel d γ b (picardForcing d γ b R u) t₀) x v := by
    simp only [guoS_apply, phaseShiftFlow_apply, picardStep_apply]; ring
  have hF_sh : (fun s ↦ picardForcing d γ b R u (t₀ + s)) =
      picardForcing d γ b R (fun s ↦ u (t₀ + s)) := rfl
  rw [picardStep_apply, hS, hD, hS_lin, hF_sh]
  ring

end PicardSubHelpers

section PicardContractionAndSubstep

variable {d : ℕ}

lemma exists_picard_HN_step {N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ wN Δt B_N : ℝ, 0 < wN ∧ wN ≤ 1 ∧ 0 < Δt ∧ Δt ≤ 1 ∧ 1 ≤ B_N ∧
      ∀ {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ₀ → (∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤) →
        (∀ m : ℕ, HasPhaseNuNorm d γ b m φ₀) →
        phaseNormSq d N φ₀ ≤ M₀ →
        (∀ {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPicardState d γ b Δt u →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt, wPhaseNormSq d wN N (u t) ≤ B_N) →
          (∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (u t)) ≤ B_N →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt,
            wPhaseNormSq d wN N (picardStep d γ b R φ₀ u t) ≤ B_N) ∧
          (∫ t in (0 : ℝ)..Δt,
            wPhaseNuNormSq d γ b wN N (picardStep d γ b R φ₀ u t)) ≤ B_N) ∧
        (∀ {u v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPicardState d γ b Δt u → IsPicardState d γ b Δt v →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt, wPhaseNormSq d wN N (u t) ≤ B_N) →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt, wPhaseNormSq d wN N (v t) ≤ B_N) →
          ∀ {M_D : ℝ}, 0 ≤ M_D →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt,
            wPhaseNormSq d wN N (fun y w' ↦ u t y w' - v t y w') ≤ M_D) →
          (∫ t in (0 : ℝ)..Δt,
            wPhaseNuNormSq d γ b wN N (fun y w' ↦ u t y w' - v t y w')) ≤ M_D →
          (∀ t ∈ Set.Icc (0 : ℝ) Δt,
            wPhaseNormSq d wN N (fun y w' ↦
              picardStep d γ b R φ₀ u t y w' - picardStep d γ b R φ₀ v t y w') ≤
              (1 / 4 : ℝ) * M_D) ∧
          (∫ t in (0 : ℝ)..Δt,
            wPhaseNuNormSq d γ b wN N (fun y w' ↦
              picardStep d γ b R φ₀ u t y w' - picardStep d γ b R φ₀ v t y w')) ≤
            (1 / 4 : ℝ) * M_D) := by
  obtain ⟨CD, hCD1, hCD⟩ := exists_duhamel_wPhase_est hd hγ₀ hγ₁ hb N
  obtain ⟨CS, hCS1, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb N
  let ε : ℝ := 1 / (64 * CD)
  have hε : 0 < ε := by positivity
  obtain ⟨w₁, C_K1, K_G1, hw₁_pos, hw₁_le1, hCK1_nn, hKG1_nn, hFu⟩ :=
    picardForcing_wPhaseNuInv_unif hd hN le_rfl hγ₀ hγ₁ hb hε
  obtain ⟨w₂, C_K2, K_G2, hw₂_pos, hw₂_le1, hCK2_nn, hKG2_nn, hFsub⟩ :=
    picardForcing_sub_wPhaseNuInv_props hd hN le_rfl hγ₀ hγ₁ hb hε
  let wN : ℝ := min w₁ w₂
  have hwN_pos : 0 < wN := lt_min hw₁_pos hw₂_pos
  have hwN_le1 : wN ≤ 1 := (min_le_left _ _).trans hw₁_le1
  let B_N : ℝ := 4 * CS * M₀ + 1
  have hBN_ge1 : 1 ≤ B_N := by
    dsimp only [B_N]; linarith [mul_nonneg (by positivity : 0 ≤ 4 * CS) hM₀]
  have hBN_pos : 0 < B_N := lt_of_lt_of_le zero_lt_one hBN_ge1
  let C_K : ℝ := max C_K1 C_K2
  let K_G : ℝ := max K_G1 K_G2
  have hCK_nn : 0 ≤ C_K := le_trans hCK1_nn (le_max_left _ _)
  have hKG_nn : 0 ≤ K_G := le_trans hKG1_nn (le_max_left _ _)
  let invWN : ℝ := (wN ^ N)⁻¹
  have hinv_nn : 0 ≤ invWN := inv_nonneg.mpr (pow_nonneg hwN_pos.le _)
  let A₁ : ℝ := 4 * CD * C_K * B_N + 12 * CD * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N ^ 2
  let A₂ : ℝ := 4 * CD * C_K + 32 * CD * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  let Δt : ℝ := min 1 (min (B_N / (8 * (A₁ + 1))) (1 / (8 * (A₂ + 1))))
  have hΔt_pos : 0 < Δt := by positivity
  have hΔt_le1 : Δt ≤ 1 := min_le_left _ _
  have hΔt_A₁ : Δt * A₁ ≤ B_N / 8 := by
    have h1 : Δt ≤ B_N / (8 * (A₁ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc Δt * A₁ ≤ (B_N / (8 * (A₁ + 1))) * A₁ := mul_le_mul_of_nonneg_right h1 hA₁_nn
      _ = (B_N / 8) * (A₁ / (A₁ + 1)) := by field_simp
      _ ≤ (B_N / 8) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = B_N / 8 := mul_one _
  have hΔt_A₂ : Δt * A₂ ≤ 1 / 8 := by
    have h1 : Δt ≤ 1 / (8 * (A₂ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc Δt * A₂ ≤ (1 / (8 * (A₂ + 1))) * A₂ := mul_le_mul_of_nonneg_right h1 hA₂_nn
      _ = (1 / 8) * (A₂ / (A₂ + 1)) := by field_simp
      _ ≤ (1 / 8) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = 1 / 8 := mul_one _
  refine ⟨wN, Δt, B_N, hwN_pos, hwN_le1, hΔt_pos, hΔt_le1, hBN_ge1,
    fun {φ₀} hφ_sm hφ_fin hφ_nu hφ_bd ↦ ⟨?_, ?_⟩⟩
  · intro u hu hu_l2 hu_nu
    have hF_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
    obtain ⟨hF_ae, hF_ii, hF_bd⟩ := hFu hR hΔt_pos.le hu hwN_pos (min_le_left _ _)
    obtain ⟨hD_pt, _, _, hD_nu⟩ := hCD hwN_pos hwN_le1 hΔt_pos.le hΔt_le1 hF_df hF_ae hF_ii
    have hS_bd := hCS hwN_pos hwN_le1 hφ_sm hφ_fin (hφ_nu N)
    have hD_df := isDuhamelForcing_guoDuhamel hγ₀ hγ₁ b hΔt_pos.le hF_df
    have hS_df := isDuhamelForcing_guoS_time hγ₀ hγ₁ b hΔt_pos.le hφ_sm
    have hFu_int : (∫ s in (0 : ℝ)..Δt,
        wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s)) ≤
        (1 / (32 * CD)) * B_N + (A₁ / (2 * CD)) * Δt := by
      let g_rhs : ℝ → ℝ := fun s ↦ 2 * ε * wPhaseNuNormSq d γ b wN N (u s) +
        (2 * C_K * B_N + 6 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N ^ 2)
      have hii_nu := hu.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
        hwN_pos.le hwN_le1 N
      have hg_ii : IntervalIntegrable g_rhs volume 0 Δt :=
        (hii_nu.const_mul (2 * ε)).add intervalIntegrable_const
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 Δt)),
          wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s) ≤ g_rhs s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_bd] with s hs hs_bd
        have hsIcc : s ∈ Set.Icc (0 : ℝ) Δt := ⟨hs.1.le, hs.2⟩
        have h1 := hu_l2 s hsIcc
        have h2 : phaseNormSq d N (u s) ≤ invWN * wPhaseNormSq d wN N (u s) := by
          simpa only [invWN] using
            (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr
              (pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N (u s))
        have h3 : phaseNormSq d N (u s) ≤ invWN * B_N :=
          h2.trans (mul_le_mul_of_nonneg_left h1 hinv_nn)
        have h4 : phaseNormSq d (N - 1) (u s) ≤ invWN * B_N :=
          (phaseNormSq_mono (Nat.sub_le N 1) (u s)).trans h3
        have hsq3 : (phaseNormSq d N (u s)) ^ 2 ≤ (invWN * B_N) ^ 2 := by
          have := phaseNormSq_nonneg d N (u s); nlinarith
        have hsq4 : (phaseNormSq d (N - 1) (u s)) ^ 2 ≤ (invWN * B_N) ^ 2 := by
          have := phaseNormSq_nonneg d (N - 1) (u s); nlinarith
        have hC_le : C_K1 ≤ C_K := le_max_left _ _
        have hK_le : K_G1 ≤ K_G := le_max_left _ _
        have hw_nn := wPhaseNormSq_nonneg hwN_pos.le N (u s)
        have hR_nn : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
        have hsum_nn : 0 ≤ 2 * (phaseNormSq d N (u s)) ^ 2 +
            (phaseNormSq d (N - 1) (u s)) ^ 2 := by positivity
        calc wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s)
            ≤ 2 * (ε * wPhaseNuNormSq d γ b wN N (u s) + C_K1 * wPhaseNormSq d wN N (u s)) +
              2 * K_G1 * R ^ (2 * γ) *
                (2 * phaseNormSq d N (u s) * phaseNormSq d N (u s) +
                 (phaseNormSq d (N - 1) (u s)) ^ 2) := hs_bd
          _ ≤ 2 * (ε * wPhaseNuNormSq d γ b wN N (u s) + C_K * B_N) +
              2 * K_G * R ^ (2 * γ) * (2 * (invWN * B_N) ^ 2 + (invWN * B_N) ^ 2) := by
              have := wPhaseNormSq_nonneg hwN_pos.le N (u s)
              have := phaseNormSq_nonneg d N (u s)
              have := phaseNormSq_nonneg d (N - 1) (u s)
              rw [mul_assoc 2 (phaseNormSq d N (u s)) _, ← sq]
              gcongr
          _ = g_rhs s := by dsimp only [g_rhs]; ring
      have hint := intervalIntegral_wPhaseNuInv_le hd hγ₀ hγ₁ hb hwN_pos.le hΔt_pos.le N
        hF_ii hg_ii hle_ae
      have hg_int : (∫ s in (0 : ℝ)..Δt, g_rhs s) =
          2 * ε * (∫ s in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (u s)) +
          Δt * (2 * C_K * B_N + 6 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N ^ 2) := by
        dsimp only [g_rhs]
        rw [intervalIntegral.integral_add (hii_nu.const_mul (2 * ε)) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
      refine hint.trans (hg_int.le.trans ?_)
      have h1 : 2 * ε * (∫ s in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (u s)) ≤
          (1 / (32 * CD)) * B_N := by
        have heq : 2 * ε = 1 / (32 * CD) := by dsimp only [ε]; field_simp; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hu_nu (by positivity)
      have h2 : Δt * (2 * C_K * B_N + 6 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N ^ 2) =
          (A₁ / (2 * CD)) * Δt := by
        dsimp only [A₁]; field_simp; ring
      linarith
    have h2CD_int : 2 * CD * ∫ s in (0 : ℝ)..Δt,
        wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s) ≤ B_N / 2 := by
      have h1 : 2 * CD * ((1 / (32 * CD)) * B_N + (A₁ / (2 * CD)) * Δt) =
          B_N / 16 + Δt * A₁ := by field_simp; ring
      calc 2 * CD * ∫ s in (0 : ℝ)..Δt,
            wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s)
          ≤ 2 * CD * ((1 / (32 * CD)) * B_N + (A₁ / (2 * CD)) * Δt) :=
            mul_le_mul_of_nonneg_left hFu_int (by positivity)
        _ = B_N / 16 + Δt * A₁ := h1
        _ ≤ B_N / 16 + B_N / 8 := add_le_add le_rfl hΔt_A₁
        _ ≤ B_N / 2 := by linarith
    have hS_M₀ : 2 * CS * wPhaseNormSq d wN N φ₀ ≤ B_N / 2 := by
      have hw_le : wPhaseNormSq d wN N φ₀ ≤ M₀ :=
        (wPhaseNormSq_le_phaseNormSq hwN_pos.le hwN_le1 N φ₀).trans hφ_bd
      calc 2 * CS * wPhaseNormSq d wN N φ₀ ≤ 2 * CS * M₀ := by gcongr
        _ ≤ B_N / 2 := by dsimp only [B_N]; linarith
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hadd := wPhaseNormSq_add_le hwN_pos.le N
        (hS_df.smooth t ht).of_infty (hD_df.smooth t ht).of_infty
        (fun p hp ↦ (hS_bd.1 t ht.1 (ht.2.trans hΔt_le1)).1 p hp) (hD_pt t ht).1
      have hS_t := (hS_bd.1 t ht.1 (ht.2.trans hΔt_le1)).2.2
      have hD_t := (hD_pt t ht).2
      calc wPhaseNormSq d wN N (picardStep d γ b R φ₀ u t)
          ≤ 2 * wPhaseNormSq d wN N (guoS d γ b t φ₀) +
            2 * wPhaseNormSq d wN N (guoDuhamel d γ b (picardForcing d γ b R u) t) := hadd
        _ ≤ 2 * (CS * wPhaseNormSq d wN N φ₀) +
            2 * (CD * ∫ s in (0 : ℝ)..Δt,
              wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s)) := by gcongr
        _ = 2 * CS * wPhaseNormSq d wN N φ₀ +
            2 * CD * ∫ s in (0 : ℝ)..Δt,
              wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s) := by ring
        _ ≤ B_N / 2 + B_N / 2 := add_le_add hS_M₀ h2CD_int
        _ = B_N := by ring
    · have hS_ii := (hS_bd.2 hΔt_pos.le hΔt_le1).1
      have hS_i := (hS_bd.2 hΔt_pos.le hΔt_le1).2
      have hu_st := isPicardState_picardStep hd hN hγ₀ hγ₁ hb hR hΔt_pos.le hΔt_le1
        hφ_sm hφ_fin hφ_nu hu
      have hstep_ii := hu_st.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
        hwN_pos.le hwN_le1 N
      have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 Δt)),
          wPhaseNuNormSq d γ b wN N (picardStep d γ b R φ₀ u t) ≤
            2 * wPhaseNuNormSq d γ b wN N (guoS d γ b t φ₀) +
            2 * wPhaseNuNormSq d γ b wN N (guoDuhamel d γ b (picardForcing d γ b R u) t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, (hCD hwN_pos hwN_le1 hΔt_pos.le
          hΔt_le1 hF_df hF_ae hF_ii).2.1] with t ht ht_D
        have htIcc : t ∈ Set.Icc (0 : ℝ) Δt := ⟨ht.1.le, ht.2⟩
        have ht_S := (hS_bd.1 t ht.1.le (ht.2.trans hΔt_le1)).2.1
        exact wPhaseNuNormSq_add_le hd hγ₀ hγ₁ hb hwN_pos.le N
          (hS_df.smooth t htIcc).of_infty (hD_df.smooth t htIcc).of_infty ht_S ht_D
      have hint_mono : (∫ t in (0 : ℝ)..Δt,
          wPhaseNuNormSq d γ b wN N (picardStep d γ b R φ₀ u t)) ≤
          ∫ t in (0 : ℝ)..Δt,
            (2 * wPhaseNuNormSq d γ b wN N (guoS d γ b t φ₀) +
            2 * wPhaseNuNormSq d γ b wN N (guoDuhamel d γ b (picardForcing d γ b R u) t)) := by
        rw [intervalIntegral.integral_of_le hΔt_pos.le,
          intervalIntegral.integral_of_le hΔt_pos.le]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΔt_pos.le).mp hstep_ii)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΔt_pos.le).mp
            ((hS_ii.const_mul 2).add ((hCD hwN_pos hwN_le1 hΔt_pos.le hΔt_le1 hF_df hF_ae
              hF_ii).2.2.1.const_mul 2))) hle_ae
      have hD_ii := (hCD hwN_pos hwN_le1 hΔt_pos.le hΔt_le1 hF_df hF_ae hF_ii).2.2.1
      rw [intervalIntegral.integral_add (hS_ii.const_mul 2) (hD_ii.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
      calc (∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (picardStep d γ b R φ₀ u t))
          ≤ 2 * (∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (guoS d γ b t φ₀)) +
            2 * (∫ t in (0 : ℝ)..Δt,
              wPhaseNuNormSq d γ b wN N (guoDuhamel d γ b (picardForcing d γ b R u) t)) :=
              hint_mono
        _ ≤ 2 * (CS * wPhaseNormSq d wN N φ₀) +
            2 * (CD * ∫ s in (0 : ℝ)..Δt,
              wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s)) := by gcongr
        _ = 2 * CS * wPhaseNormSq d wN N φ₀ +
            2 * CD * ∫ s in (0 : ℝ)..Δt,
              wPhaseNuInvNormSq d γ b wN N (picardForcing d γ b R u s) := by ring
        _ ≤ B_N / 2 + B_N / 2 := add_le_add hS_M₀ h2CD_int
        _ = B_N := by ring
  · intro u v hu hv hu_l2 hv_l2 M_D hMD_nn hD_l2 hD_nu
    have hFu_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
    have hFv_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hv
    have hF_diff_df := hFu_df.sub hFv_df
    obtain ⟨hF_ae, hF_ii, hF_bd⟩ := hFsub hR hΔt_pos.le hu hv hwN_pos (min_le_right _ _)
    obtain ⟨hD_pt, _, _, hD_int_nu⟩ :=
      hCD hwN_pos hwN_le1 hΔt_pos.le hΔt_le1 hF_diff_df hF_ae hF_ii
    have hsub_st := hu.sub hγ₀ hγ₁ hb hd hΔt_pos.le hv
    have hDiff_int : (∫ s in (0 : ℝ)..Δt,
        wPhaseNuInvNormSq d γ b wN N
          (fun y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w')) ≤
        (1 / (16 * CD)) * M_D + (A₂ / CD) * M_D * Δt := by
      let g_rhs : ℝ → ℝ := fun s ↦ 4 * ε *
          wPhaseNuNormSq d γ b wN N (fun y w' ↦ u s y w' - v s y w') +
        (4 * C_K + 32 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N) * M_D
      have hii_nu := hsub_st.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
        hwN_pos.le hwN_le1 N
      have hg_ii : IntervalIntegrable g_rhs volume 0 Δt :=
        (hii_nu.const_mul (4 * ε)).add intervalIntegrable_const
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 Δt)),
          wPhaseNuInvNormSq d γ b wN N (fun y w' ↦ picardForcing d γ b R u s y w' -
            picardForcing d γ b R v s y w') ≤ g_rhs s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_bd] with s hs hs_bd
        have hsIcc : s ∈ Set.Icc (0 : ℝ) Δt := ⟨hs.1.le, hs.2⟩
        let D : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y w' ↦ u s y w' - v s y w'
        have hD_w := hD_l2 s hsIcc
        have hD_N : phaseNormSq d N D ≤ invWN * M_D := by
          have h2 : phaseNormSq d N D ≤ invWN * wPhaseNormSq d wN N D := by
            simpa only [invWN] using
              (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr
                (pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N D)
          exact h2.trans (mul_le_mul_of_nonneg_left hD_w hinv_nn)
        have hD_N1 : phaseNormSq d (N - 1) D ≤ invWN * M_D :=
          (phaseNormSq_mono (Nat.sub_le N 1) D).trans hD_N
        have hu_N : phaseNormSq d N (u s) ≤ invWN * B_N := by
          have h2 : phaseNormSq d N (u s) ≤ invWN * wPhaseNormSq d wN N (u s) := by
            simpa only [invWN] using
              (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr
                (pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N (u s))
          exact h2.trans (mul_le_mul_of_nonneg_left (hu_l2 s hsIcc) hinv_nn)
        have hv_N : phaseNormSq d N (v s) ≤ invWN * B_N := by
          have h2 : phaseNormSq d N (v s) ≤ invWN * wPhaseNormSq d wN N (v s) := by
            simpa only [invWN] using
              (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr
                (pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N (v s))
          exact h2.trans (mul_le_mul_of_nonneg_left (hv_l2 s hsIcc) hinv_nn)
        have hu_N1 : phaseNormSq d (N - 1) (u s) ≤ invWN * B_N :=
          (phaseNormSq_mono (Nat.sub_le N 1) (u s)).trans hu_N
        have hv_N1 : phaseNormSq d (N - 1) (v s) ≤ invWN * B_N :=
          (phaseNormSq_mono (Nat.sub_le N 1) (v s)).trans hv_N
        have hC_le : C_K2 ≤ C_K := le_max_right _ _
        have hK_le : K_G2 ≤ K_G := le_max_right _ _
        have hR_nn : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
        have hnl : phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
            phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
            2 * phaseNormSq d (N - 1) D *
              (phaseNormSq d (N - 1) (u s) + phaseNormSq d (N - 1) (v s)) ≤
            8 * invWN ^ 2 * B_N * M_D := by
          have h1 : phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) ≤
              (invWN * M_D) * (invWN * B_N + invWN * B_N) :=
            mul_le_mul hD_N (add_le_add hu_N hv_N)
              (add_nonneg (phaseNormSq_nonneg _ _ _) (phaseNormSq_nonneg _ _ _))
              (mul_nonneg hinv_nn hMD_nn)
          have h2 : phaseNormSq d (N - 1) D *
              (phaseNormSq d (N - 1) (u s) + phaseNormSq d (N - 1) (v s)) ≤
              (invWN * M_D) * (invWN * B_N + invWN * B_N) :=
            mul_le_mul hD_N1 (add_le_add hu_N1 hv_N1)
              (add_nonneg (phaseNormSq_nonneg _ _ _) (phaseNormSq_nonneg _ _ _))
              (mul_nonneg hinv_nn hMD_nn)
          linarith [show (invWN * M_D) * (invWN * B_N + invWN * B_N) =
            2 * invWN ^ 2 * B_N * M_D by ring]
        calc wPhaseNuInvNormSq d γ b wN N (fun y w' ↦ picardForcing d γ b R u s y w' -
              picardForcing d γ b R v s y w')
            ≤ 4 * (ε * wPhaseNuNormSq d γ b wN N D + C_K2 * wPhaseNormSq d wN N D) +
              4 * K_G2 * R ^ (2 * γ) *
                (phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
                 phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
                 2 * phaseNormSq d (N - 1) D *
                   (phaseNormSq d (N - 1) (u s) + phaseNormSq d (N - 1) (v s))) := hs_bd
          _ ≤ 4 * (ε * wPhaseNuNormSq d γ b wN N D + C_K * M_D) +
              4 * K_G * R ^ (2 * γ) * (8 * invWN ^ 2 * B_N * M_D) := by
              have hnl_nn : 0 ≤ phaseNormSq d N D *
                  (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
                  phaseNormSq d N D * (phaseNormSq d N (u s) + phaseNormSq d N (v s)) +
                  2 * phaseNormSq d (N - 1) D *
                    (phaseNormSq d (N - 1) (u s) + phaseNormSq d (N - 1) (v s)) := by
                have := phaseNormSq_nonneg d N D
                have := phaseNormSq_nonneg d N (u s)
                have := phaseNormSq_nonneg d N (v s)
                have := phaseNormSq_nonneg d (N - 1) D
                have := phaseNormSq_nonneg d (N - 1) (u s)
                have := phaseNormSq_nonneg d (N - 1) (v s)
                positivity
              have := wPhaseNormSq_nonneg hwN_pos.le N D
              gcongr
          _ = g_rhs s := by dsimp only [g_rhs]; ring
      have hint := intervalIntegral_wPhaseNuInv_le hd hγ₀ hγ₁ hb hwN_pos.le hΔt_pos.le N
        hF_ii hg_ii hle_ae
      have hg_int : (∫ s in (0 : ℝ)..Δt, g_rhs s) =
          4 * ε * (∫ s in (0 : ℝ)..Δt,
            wPhaseNuNormSq d γ b wN N (fun y w' ↦ u s y w' - v s y w')) +
          Δt * ((4 * C_K + 32 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N) * M_D) := by
        dsimp only [g_rhs]
        rw [intervalIntegral.integral_add (hii_nu.const_mul (4 * ε)) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
      refine hint.trans (hg_int.le.trans ?_)
      have h1 : 4 * ε * (∫ s in (0 : ℝ)..Δt,
          wPhaseNuNormSq d γ b wN N (fun y w' ↦ u s y w' - v s y w')) ≤
          (1 / (16 * CD)) * M_D := by
        have heq : 4 * ε = 1 / (16 * CD) := by dsimp only [ε]; field_simp; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hD_nu (by positivity)
      have h2 : Δt * ((4 * C_K + 32 * K_G * R ^ (2 * γ) * invWN ^ 2 * B_N) * M_D) =
          (A₂ / CD) * M_D * Δt := by
        dsimp only [A₂]; field_simp
      linarith
    have hCD_diff : CD * ∫ s in (0 : ℝ)..Δt,
        wPhaseNuInvNormSq d γ b wN N
          (fun y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w') ≤
        (1 / 4 : ℝ) * M_D := by
      calc CD * ∫ s in (0 : ℝ)..Δt,
            wPhaseNuInvNormSq d γ b wN N
              (fun y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w')
          ≤ CD * ((1 / (16 * CD)) * M_D + (A₂ / CD) * M_D * Δt) :=
            mul_le_mul_of_nonneg_left hDiff_int (by positivity)
        _ = (1 / 16 : ℝ) * M_D + (Δt * A₂) * M_D := by field_simp
        _ ≤ (1 / 16 : ℝ) * M_D + (1 / 8 : ℝ) * M_D := by gcongr
        _ ≤ (1 / 4 : ℝ) * M_D := by linarith
    have hstep_sub : ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ y w',
        picardStep d γ b R φ₀ u t y w' - picardStep d γ b R φ₀ v t y w' =
        guoDuhamel d γ b
          (fun s y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w')
          t y w' := fun t ht y w' ↦ by
      simp only [picardStep_apply]
      have hsub_D := guoDuhamel_sub hγ₀ hγ₁ b hFu_df hFv_df ht y w'
      linarith [hsub_D]
    have hfun_eq : ∀ t ∈ Set.Icc (0 : ℝ) Δt, (fun y w' ↦
        picardStep d γ b R φ₀ u t y w' - picardStep d γ b R φ₀ v t y w') =
        guoDuhamel d γ b
          (fun s y w' ↦ picardForcing d γ b R u s y w' - picardForcing d γ b R v s y w')
          t := fun t ht ↦ by
      ext y w'; exact hstep_sub t ht y w'
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [hfun_eq t ht]
      exact (hD_pt t ht).2.trans hCD_diff
    · have hcongr : (∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N
          (fun y w' ↦ picardStep d γ b R φ₀ u t y w' -
            picardStep d γ b R φ₀ v t y w')) =
          ∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (guoDuhamel d γ b
            (fun s y w' ↦ picardForcing d γ b R u s y w' -
              picardForcing d γ b R v s y w') t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hΔt_pos.le] at ht
          rw [hfun_eq t ht]
      rw [hcongr]
      exact hD_int_nu.trans hCD_diff

private lemma hasPhaseNuNorm_sub (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {m : ℕ}
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hh_sm : IsPhaseSmooth d ∞ h)
    (hg_nu : HasPhaseNuNorm d γ b m g) (hh_nu : HasPhaseNuNorm d γ b m h) :
    HasPhaseNuNorm d γ b m (fun x v ↦ g x v - h x v) := by
  intro p hp
  have hν_pos : ∀ z, 0 < guoCollisionFreq d γ b z :=
    guoCollisionFreq_pos_sub hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hsm_p := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
    (hg_sm.sub hh_sm).of_infty
  have hae : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (fun y w ↦ g y w - h y w) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    ((hν_cont.comp continuous_snd).mul (hsm_p.continuous.pow 2)).aestronglyMeasurable
  refine (((hg_nu p hp).add (hh_nu p hp)).const_mul 2).mono' hae (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hν_pos q.2).le (sq_nonneg _))]
  have hpt := congrFun (congrFun (phasePartialDeriv_sub p.1 p.2
    hg_sm.of_infty hh_sm.of_infty) q.1) q.2
  have hsub_eq : (fun y w ↦ g y w - h y w) = g - h := rfl
  rw [hsub_eq, hpt]
  dsimp only [Pi.sub_apply, Pi.add_apply]
  have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 := (hν_pos q.2).le
  nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 g q.1 q.2 + phasePartialDeriv p.1 p.2 h q.1 q.2)]

lemma exists_picard_Hm_substep {N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {B_N : ℝ} (hBN : 0 ≤ B_N) :
    ∃ w_m δ_m CS_m CD_m K_G : ℝ,
      0 < w_m ∧ w_m ≤ 1 ∧ 0 < δ_m ∧ δ_m ≤ 1 ∧
      1 ≤ CS_m ∧ 1 ≤ CD_m ∧ 0 ≤ K_G ∧
      ∀ {T t₀ δ : ℝ}, 0 ≤ T → T ≤ 1 → 0 ≤ t₀ → 0 ≤ δ →
        δ ≤ δ_m → t₀ + δ ≤ T →
      ∀ {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ₀ → (∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤) →
        (∀ k : ℕ, HasPhaseNuNorm d γ b k φ₀) →
        (∀ {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPicardState d γ b T u →
          HasPhaseNuNorm d γ b m (picardStep d γ b R φ₀ u t₀) →
          ∀ {B_m1 M_in : ℝ}, 0 ≤ B_m1 → 0 ≤ M_in →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d N (u (t₀ + s)) ≤ B_N) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d (m - 1) (u (t₀ + s)) ≤ B_m1) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, wPhaseNormSq d w_m m (u (t₀ + s)) ≤ M_in) →
          (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u (t₀ + s))) ≤ M_in →
          (∀ s ∈ Set.Icc (0 : ℝ) δ,
            wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u (t₀ + s)) ≤
              2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
                (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2) ∧
          (∫ s in (0 : ℝ)..δ,
            wPhaseNuNormSq d γ b w_m m (picardStep d γ b R φ₀ u (t₀ + s))) ≤
              2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
                (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2) ∧
        (∀ {u v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPicardState d γ b T u → IsPicardState d γ b T v →
          HasPhaseNuNorm d γ b m (picardStep d γ b R φ₀ u t₀) →
          HasPhaseNuNorm d γ b m (picardStep d γ b R φ₀ v t₀) →
          ∀ {B_m B_m1 M_N M_m1 M_D : ℝ},
          0 ≤ B_m → 0 ≤ B_m1 → 0 ≤ M_N → 0 ≤ M_m1 → 0 ≤ M_D →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d N (u (t₀ + s)) ≤ B_N) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d N (v (t₀ + s)) ≤ B_N) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d m (u (t₀ + s)) ≤ B_m) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d m (v (t₀ + s)) ≤ B_m) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d (m - 1) (u (t₀ + s)) ≤ B_m1) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ, phaseNormSq d (m - 1) (v (t₀ + s)) ≤ B_m1) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ,
            phaseNormSq d N (fun y w' ↦ u (t₀ + s) y w' - v (t₀ + s) y w') ≤ M_N) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ,
            phaseNormSq d (m - 1) (fun y w' ↦ u (t₀ + s) y w' - v (t₀ + s) y w') ≤ M_m1) →
          (∀ s ∈ Set.Icc (0 : ℝ) δ,
            wPhaseNormSq d w_m m (fun y w' ↦ u (t₀ + s) y w' - v (t₀ + s) y w') ≤ M_D) →
          (∫ s in (0 : ℝ)..δ,
            wPhaseNuNormSq d γ b w_m m
              (fun y w' ↦ u (t₀ + s) y w' - v (t₀ + s) y w')) ≤ M_D →
          (∀ s ∈ Set.Icc (0 : ℝ) δ,
            wPhaseNormSq d w_m m (fun y w' ↦
              picardStep d γ b R φ₀ u (t₀ + s) y w' -
                picardStep d γ b R φ₀ v (t₀ + s) y w') ≤
              2 * CS_m * wPhaseNormSq d w_m m (fun y w' ↦
                picardStep d γ b R φ₀ u t₀ y w' - picardStep d γ b R φ₀ v t₀ y w') +
                (1 / 4 : ℝ) * M_D +
                32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) ∧
          (∫ s in (0 : ℝ)..δ,
            wPhaseNuNormSq d γ b w_m m (fun y w' ↦
              picardStep d γ b R φ₀ u (t₀ + s) y w' -
                picardStep d γ b R φ₀ v (t₀ + s) y w')) ≤
              2 * CS_m * wPhaseNormSq d w_m m (fun y w' ↦
                picardStep d γ b R φ₀ u t₀ y w' - picardStep d γ b R φ₀ v t₀ y w') +
                (1 / 4 : ℝ) * M_D +
                32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) := by
  have hmN : N ≤ m := by omega
  obtain ⟨CD_m, hCD1, hCD⟩ := exists_duhamel_wPhase_est hd hγ₀ hγ₁ hb m
  obtain ⟨CS_m, hCS1, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb m
  let ε : ℝ := 1 / (64 * CD_m)
  have hε : 0 < ε := by positivity
  obtain ⟨w₁, C_K1, K_G1, hw₁_pos, hw₁_le1, hCK1_nn, hKG1_nn, hFu⟩ :=
    picardForcing_wPhaseNuInv_unif hd hN hmN hγ₀ hγ₁ hb hε
  obtain ⟨w₂, C_K2, K_G2, hw₂_pos, hw₂_le1, hCK2_nn, hKG2_nn, hFsub⟩ :=
    picardForcing_sub_wPhaseNuInv_props hd hN hmN hγ₀ hγ₁ hb hε
  let w_m : ℝ := min w₁ w₂
  have hwm_pos : 0 < w_m := lt_min hw₁_pos hw₂_pos
  have hwm_le1 : w_m ≤ 1 := (min_le_left _ _).trans hw₁_le1
  let C_K : ℝ := max C_K1 C_K2
  let K_G : ℝ := max K_G1 K_G2
  have hCK_nn : 0 ≤ C_K := le_trans hCK1_nn (le_max_left _ _)
  have hKG_nn : 0 ≤ K_G := le_trans hKG1_nn (le_max_left _ _)
  let invWm : ℝ := (w_m ^ m)⁻¹
  have hinv_nn : 0 ≤ invWm := inv_nonneg.mpr (pow_nonneg hwm_pos.le _)
  let A_m : ℝ := 4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm
  have hAm_nn : 0 ≤ A_m := by positivity
  let δ_m : ℝ := min 1 (1 / (16 * (CD_m * A_m + 1)))
  have hδm_pos : 0 < δ_m := by positivity
  have hδm_le1 : δ_m ≤ 1 := min_le_left _ _
  have hδm_Am : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ_m → δ * CD_m * A_m ≤ 1 / 16 :=
    fun {δ} hδ₀ hδ_le ↦ by
    have h1 : δ ≤ 1 / (16 * (CD_m * A_m + 1)) := hδ_le.trans (min_le_right _ _)
    calc δ * CD_m * A_m = δ * (CD_m * A_m) := by ring
      _ ≤ (1 / (16 * (CD_m * A_m + 1))) * (CD_m * A_m) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) hAm_nn)
      _ = (1 / 16) * ((CD_m * A_m) / (CD_m * A_m + 1)) := by field_simp
      _ ≤ (1 / 16) * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith [mul_nonneg (by linarith : 0 ≤ CD_m) hAm_nn])).mpr
              (by linarith))
            (by positivity)
      _ = 1 / 16 := mul_one _
  refine ⟨w_m, δ_m, CS_m, CD_m, K_G, hwm_pos, hwm_le1, hδm_pos, hδm_le1, hCS1, hCD1, hKG_nn,
    fun {T t₀ δ} hT₀ hT₁ ht₀ hδ₀ hδ_le ht₀δ {φ₀} hφ_sm hφ_fin hφ_nu ↦
      ⟨?_, ?_⟩⟩
  · intro u hu hu_t0_nu B_m1 M_in hBm1_nn hMin_nn hu_N hu_m1 hu_wm hu_nu_wm
    have hδ₁ : δ ≤ 1 := hδ_le.trans hδm_le1
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨ht₀, by linarith⟩
    let u_sh : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s ↦ u (t₀ + s)
    have hu_sh : IsPicardState d γ b δ u_sh := hu.shift ht₀ hδ₀ ht₀δ
    have hF_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
    have hF_sh_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu_sh
    obtain ⟨hF_ae, hF_ii, hF_bd⟩ := hFu hR hδ₀ hu_sh hwm_pos (min_le_left _ _)
    obtain ⟨hD_pt, hD_ae, hD_ii, hD_nu⟩ :=
      hCD hwm_pos hwm_le1 hδ₀ hδ₁ hF_sh_df hF_ae hF_ii
    have hu_step :=
      isPicardState_picardStep hd hN hγ₀ hγ₁ hb hR hT₀ hT₁ hφ_sm hφ_fin hφ_nu hu
    have hu_t0_sm := hu_step.duhamel.smooth t₀ ht₀_Icc
    have hu_t0_fin := hu_step.fin t₀ ht₀_Icc
    have hS_bd := hCS hwm_pos hwm_le1 hu_t0_sm hu_t0_fin hu_t0_nu
    have hD_df := isDuhamelForcing_guoDuhamel hγ₀ hγ₁ b hδ₀ hF_sh_df
    have hS_df := isDuhamelForcing_guoS_time hγ₀ hγ₁ b hδ₀ hu_t0_sm
    have hstep_eq : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        picardStep d γ b R φ₀ u (t₀ + s) =
        fun y w' ↦ guoS d γ b s (picardStep d γ b R φ₀ u t₀) y w' +
          guoDuhamel d γ b (picardForcing d γ b R u_sh) s y w' := fun s hs ↦ by
      ext y w'; exact picardStep_add_shift hγ₀ hγ₁ ht₀ hs.1 (by linarith [hs.2]) hF_df y w'
    have h2CD_int : 2 * CD_m * ∫ s in (0 : ℝ)..δ,
        wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s) ≤
        (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by
      let g_rhs : ℝ → ℝ := fun s ↦ 2 * ε * wPhaseNuNormSq d γ b w_m m (u_sh s) +
        ((2 * C_K + 4 * K_G * R ^ (2 * γ) * B_N * invWm) * M_in +
         2 * K_G * R ^ (2 * γ) * B_m1 ^ 2)
      have hii_nu := hu_sh.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hδ₀
        hwm_pos.le hwm_le1 m
      have hg_ii : IntervalIntegrable g_rhs volume 0 δ :=
        (hii_nu.const_mul (2 * ε)).add intervalIntegrable_const
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 δ)),
          wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s) ≤ g_rhs s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_bd] with s hs hs_bd
        have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
        have hm_le : phaseNormSq d m (u_sh s) ≤ invWm * M_in := by
          have h2 : phaseNormSq d m (u_sh s) ≤ invWm * wPhaseNormSq d w_m m (u_sh s) := by
            simpa only [invWm] using
              (le_inv_mul_iff₀ (pow_pos hwm_pos m)).mpr
                (pow_mul_phaseNormSq_le_wPhaseNormSq hwm_pos.le hwm_le1 m (u_sh s))
          exact h2.trans (mul_le_mul_of_nonneg_left (hu_wm s hsIcc) hinv_nn)
        have hN_le := hu_N s hsIcc
        have hm1_le := hu_m1 s hsIcc
        have hsq_m1 : (phaseNormSq d (m - 1) (u_sh s)) ^ 2 ≤ B_m1 ^ 2 := by
          have := phaseNormSq_nonneg d (m - 1) (u_sh s); nlinarith
        have hC_le : C_K1 ≤ C_K := le_max_left _ _
        have hK_le : K_G1 ≤ K_G := le_max_left _ _
        have hR_nn : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
        have hmul_mN : phaseNormSq d m (u_sh s) * phaseNormSq d N (u_sh s) ≤
            (invWm * M_in) * B_N :=
          mul_le_mul hm_le hN_le (phaseNormSq_nonneg _ _ _) (mul_nonneg hinv_nn hMin_nn)
        calc wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s)
            ≤ 2 * (ε * wPhaseNuNormSq d γ b w_m m (u_sh s) +
                C_K1 * wPhaseNormSq d w_m m (u_sh s)) +
              2 * K_G1 * R ^ (2 * γ) *
                (2 * phaseNormSq d m (u_sh s) * phaseNormSq d N (u_sh s) +
                 (phaseNormSq d (m - 1) (u_sh s)) ^ 2) := hs_bd
          _ ≤ 2 * (ε * wPhaseNuNormSq d γ b w_m m (u_sh s) + C_K * M_in) +
              2 * K_G * R ^ (2 * γ) * (2 * ((invWm * M_in) * B_N) + B_m1 ^ 2) := by
              have h1 := hu_wm s hsIcc
              have hsum_nn : 0 ≤ 2 * phaseNormSq d m (u_sh s) * phaseNormSq d N (u_sh s) +
                  (phaseNormSq d (m - 1) (u_sh s)) ^ 2 := by
                have := phaseNormSq_nonneg d m (u_sh s)
                have := phaseNormSq_nonneg d N (u_sh s)
                have := phaseNormSq_nonneg d (m - 1) (u_sh s)
                positivity
              have h2 : 2 * phaseNormSq d m (u_sh s) * phaseNormSq d N (u_sh s) +
                  (phaseNormSq d (m - 1) (u_sh s)) ^ 2 ≤
                  2 * ((invWm * M_in) * B_N) + B_m1 ^ 2 := by
                linarith
              have := wPhaseNormSq_nonneg hwm_pos.le m (u_sh s)
              gcongr
          _ = g_rhs s := by dsimp only [g_rhs]; ring
      have hint := intervalIntegral_wPhaseNuInv_le hd hγ₀ hγ₁ hb hwm_pos.le hδ₀
        m hF_ii hg_ii hle_ae
      have hg_int : (∫ s in (0 : ℝ)..δ, g_rhs s) =
          2 * ε * (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u_sh s)) +
          δ * ((2 * C_K + 4 * K_G * R ^ (2 * γ) * B_N * invWm) * M_in) +
          δ * (2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) := by
        dsimp only [g_rhs]
        rw [intervalIntegral.integral_add (hii_nu.const_mul (2 * ε)) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        ring
      have h1 : 2 * ε * (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u_sh s)) ≤
          (1 / (32 * CD_m)) * M_in := by
        have heq : 2 * ε = 1 / (32 * CD_m) := by dsimp only [ε]; field_simp; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hu_nu_wm (by positivity)
      have h2 : δ * ((2 * C_K + 4 * K_G * R ^ (2 * γ) * B_N * invWm) * M_in) ≤
          (1 / (32 * CD_m)) * M_in := by
        have hA : 2 * C_K + 4 * K_G * R ^ (2 * γ) * B_N * invWm = A_m / 2 := by
          dsimp only [A_m]; ring
        rw [hA]
        have hδA := hδm_Am hδ₀ hδ_le
        calc δ * ((A_m / 2) * M_in) = (δ * CD_m * A_m) / (2 * CD_m) * M_in := by
              field_simp
          _ ≤ (1 / 16) / (2 * CD_m) * M_in := by gcongr
          _ = (1 / (32 * CD_m)) * M_in := by field_simp; ring
      have h3 : δ * (2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) ≤ 2 * K_G * R ^ (2 * γ) * B_m1 ^ 2 :=
        calc δ * (2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) ≤
              1 * (2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) := by
              gcongr
          _ = 2 * K_G * R ^ (2 * γ) * B_m1 ^ 2 := one_mul _
      have hFu_le : (∫ s in (0 : ℝ)..δ,
          wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s)) ≤
          (1 / (16 * CD_m)) * M_in + 2 * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by
        calc (∫ s in (0 : ℝ)..δ,
              wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s))
            ≤ ∫ s in (0 : ℝ)..δ, g_rhs s := hint
          _ = 2 * ε * (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u_sh s)) +
              δ * ((2 * C_K + 4 * K_G * R ^ (2 * γ) * B_N * invWm) * M_in) +
              δ * (2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) := hg_int
          _ ≤ (1 / (32 * CD_m)) * M_in + (1 / (32 * CD_m)) * M_in +
              2 * K_G * R ^ (2 * γ) * B_m1 ^ 2 := add_le_add (add_le_add h1 h2) h3
          _ = (1 / (16 * CD_m)) * M_in + 2 * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by ring
      calc 2 * CD_m * ∫ s in (0 : ℝ)..δ,
            wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh s)
          ≤ 2 * CD_m * ((1 / (16 * CD_m)) * M_in + 2 * K_G * R ^ (2 * γ) * B_m1 ^ 2) :=
            mul_le_mul_of_nonneg_left hFu_le (by positivity)
        _ = (1 / 8 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by
            field_simp; ring
        _ ≤ (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by linarith
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [hstep_eq s hs]
      have hadd := wPhaseNormSq_add_le hwm_pos.le m (hS_df.smooth s hs).of_infty
        (hD_df.smooth s hs).of_infty (fun p hp ↦ (hS_bd.1 s hs.1 (hs.2.trans hδ₁)).1 p hp)
        (hD_pt s hs).1
      have hS_s := (hS_bd.1 s hs.1 (hs.2.trans hδ₁)).2.2
      have hD_s := (hD_pt s hs).2
      calc wPhaseNormSq d w_m m (fun y w' ↦
            guoS d γ b s (picardStep d γ b R φ₀ u t₀) y w' +
            guoDuhamel d γ b (picardForcing d γ b R u_sh) s y w')
          ≤ 2 * wPhaseNormSq d w_m m (guoS d γ b s (picardStep d γ b R φ₀ u t₀)) +
            2 * wPhaseNormSq d w_m m (guoDuhamel d γ b (picardForcing d γ b R u_sh) s) := hadd
        _ ≤ 2 * (CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀)) +
            2 * (CD_m * ∫ r in (0 : ℝ)..δ,
              wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh r)) := by gcongr
        _ = 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            2 * CD_m * ∫ r in (0 : ℝ)..δ,
              wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh r) := by ring
        _ ≤ 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            ((1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2) :=
            add_le_add le_rfl h2CD_int
        _ = 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by ring
    · have hS_ii := (hS_bd.2 hδ₀ hδ₁).1
      have hS_i := (hS_bd.2 hδ₀ hδ₁).2
      have hu_step_sh := hu_step.shift ht₀ hδ₀ ht₀δ
      have hstep_ii := hu_step_sh.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hδ₀
        hwm_pos.le hwm_le1 m
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 δ)),
          wPhaseNuNormSq d γ b w_m m (picardStep d γ b R φ₀ u (t₀ + s)) ≤
            2 * wPhaseNuNormSq d γ b w_m m (guoS d γ b s (picardStep d γ b R φ₀ u t₀)) +
            2 * wPhaseNuNormSq d γ b w_m m
              (guoDuhamel d γ b (picardForcing d γ b R u_sh) s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hD_ae] with s hs hs_D
        have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
        rw [hstep_eq s hsIcc]
        exact wPhaseNuNormSq_add_le hd hγ₀ hγ₁ hb hwm_pos.le m (hS_df.smooth s hsIcc).of_infty
          (hD_df.smooth s hsIcc).of_infty (hS_bd.1 s hs.1.le (hs.2.trans hδ₁)).2.1 hs_D
      have hint_mono : (∫ s in (0 : ℝ)..δ,
          wPhaseNuNormSq d γ b w_m m (picardStep d γ b R φ₀ u (t₀ + s))) ≤
          ∫ s in (0 : ℝ)..δ,
            (2 * wPhaseNuNormSq d γ b w_m m (guoS d γ b s (picardStep d γ b R φ₀ u t₀)) +
            2 * wPhaseNuNormSq d γ b w_m m
              (guoDuhamel d γ b (picardForcing d γ b R u_sh) s)) := by
        rw [intervalIntegral.integral_of_le hδ₀, intervalIntegral.integral_of_le hδ₀]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀).mp hstep_ii)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀).mp
            ((hS_ii.const_mul 2).add (hD_ii.const_mul 2))) hle_ae
      rw [intervalIntegral.integral_add (hS_ii.const_mul 2) (hD_ii.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
      calc (∫ s in (0 : ℝ)..δ,
            wPhaseNuNormSq d γ b w_m m (picardStep d γ b R φ₀ u (t₀ + s)))
          ≤ 2 * (∫ s in (0 : ℝ)..δ,
                wPhaseNuNormSq d γ b w_m m (guoS d γ b s (picardStep d γ b R φ₀ u t₀))) +
            2 * (∫ s in (0 : ℝ)..δ,
                wPhaseNuNormSq d γ b w_m m (guoDuhamel d γ b (picardForcing d γ b R u_sh) s)) :=
              hint_mono
        _ ≤ 2 * (CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀)) +
            2 * (CD_m * ∫ r in (0 : ℝ)..δ,
              wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh r)) := by gcongr
        _ = 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            2 * CD_m * ∫ r in (0 : ℝ)..δ,
              wPhaseNuInvNormSq d γ b w_m m (picardForcing d γ b R u_sh r) := by ring
        _ ≤ 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            ((1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2) :=
            add_le_add le_rfl h2CD_int
        _ = 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ u t₀) +
            (1 / 4 : ℝ) * M_in + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 := by ring
  · intro u v hu hv hu_t0_nu hv_t0_nu B_m B_m1 M_N M_m1 M_D
      hBm_nn hBm1_nn hMN_nn hMm1_nn hMD_nn hu_N hv_N hu_m hv_m hu_m1 hv_m1
      hD_N hD_m1 hD_wm hD_nu_wm
    have hδ₁ : δ ≤ 1 := hδ_le.trans hδm_le1
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨ht₀, by linarith⟩
    let u_sh : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s ↦ u (t₀ + s)
    let v_sh : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s ↦ v (t₀ + s)
    have hu_sh : IsPicardState d γ b δ u_sh := hu.shift ht₀ hδ₀ ht₀δ
    have hv_sh : IsPicardState d γ b δ v_sh := hv.shift ht₀ hδ₀ ht₀δ
    have hsub_sh : IsPicardState d γ b δ (fun s y w' ↦ u_sh s y w' - v_sh s y w') :=
      hu_sh.sub hγ₀ hγ₁ hb hd hδ₀ hv_sh
    have hFu_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
    have hFv_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hv
    have hFu_sh_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu_sh
    have hFv_sh_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hv_sh
    have hF_diff_df := hFu_sh_df.sub hFv_sh_df
    obtain ⟨hF_ae, hF_ii, hF_bd⟩ := hFsub hR hδ₀ hu_sh hv_sh hwm_pos (min_le_right _ _)
    obtain ⟨hD_pt, hD_ae, hD_ii, hD_nu⟩ :=
      hCD hwm_pos hwm_le1 hδ₀ hδ₁ hF_diff_df hF_ae hF_ii
    have hu_step :=
      isPicardState_picardStep hd hN hγ₀ hγ₁ hb hR hT₀ hT₁ hφ_sm hφ_fin hφ_nu hu
    have hv_step :=
      isPicardState_picardStep hd hN hγ₀ hγ₁ hb hR hT₀ hT₁ hφ_sm hφ_fin hφ_nu hv
    let d₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y w' ↦ picardStep d γ b R φ₀ u t₀ y w' - picardStep d γ b R φ₀ v t₀ y w'
    have hd₀_sm : IsPhaseSmooth d ∞ d₀ :=
      (hu_step.duhamel.smooth t₀ ht₀_Icc).sub (hv_step.duhamel.smooth t₀ ht₀_Icc)
    have hd₀_fin : ∀ k : ℕ, phaseSobolevENorm k d₀ < ⊤ :=
      (hu_step.sub hγ₀ hγ₁ hb hd hT₀ hv_step).fin t₀ ht₀_Icc
    have hd₀_nu : HasPhaseNuNorm d γ b m d₀ := hasPhaseNuNorm_sub hd hγ₀ hγ₁ hb
      (hu_step.duhamel.smooth t₀ ht₀_Icc) (hv_step.duhamel.smooth t₀ ht₀_Icc)
      hu_t0_nu hv_t0_nu
    have hS_bd := hCS hwm_pos hwm_le1 hd₀_sm hd₀_fin hd₀_nu
    have hD_df := isDuhamelForcing_guoDuhamel hγ₀ hγ₁ b hδ₀ hF_diff_df
    have hS_df := isDuhamelForcing_guoS_time hγ₀ hγ₁ b hδ₀ hd₀_sm
    have hdiff_eq : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        (fun y w' ↦ picardStep d γ b R φ₀ u (t₀ + s) y w' -
          picardStep d γ b R φ₀ v (t₀ + s) y w') =
        fun y w' ↦ guoS d γ b s d₀ y w' +
          guoDuhamel d γ b (fun r y w' ↦
            picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s y w' :=
      fun s hs ↦ by
        ext y w'
        have h1 := picardStep_add_shift hγ₀ hγ₁ ht₀ hs.1 (by linarith [hs.2]) (φ₀ := φ₀) hFu_df y w'
        have h2 := picardStep_add_shift hγ₀ hγ₁ ht₀ hs.1 (by linarith [hs.2]) (φ₀ := φ₀) hFv_df y w'
        have hS_sub : guoS d γ b s (picardStep d γ b R φ₀ u t₀) y w' -
            guoS d γ b s (picardStep d γ b R φ₀ v t₀) y w' = guoS d γ b s d₀ y w' := by
          simp only [guoS_apply, phaseShiftFlow_apply, d₀]; ring
        have hD_sub := guoDuhamel_sub hγ₀ hγ₁ b hFu_sh_df hFv_sh_df hs y w'
        have hD_eta : guoDuhamel d γ b (fun r y w' ↦
            picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s y w' =
          guoDuhamel d γ b (fun s x v ↦
            picardForcing d γ b R u_sh s x v - picardForcing d γ b R v_sh s x v) s y w' := rfl
        have hD_u : guoDuhamel d γ b (picardForcing d γ b R (fun s ↦ u (t₀ + s))) s y w' =
          guoDuhamel d γ b (picardForcing d γ b R u_sh) s y w' := rfl
        have hD_v : guoDuhamel d γ b (picardForcing d γ b R (fun s ↦ v (t₀ + s))) s y w' =
          guoDuhamel d γ b (picardForcing d γ b R v_sh) s y w' := rfl
        linarith [h1, h2, hS_sub, hD_sub, hD_eta, hD_u, hD_v]
    have h2CD_diff : 2 * CD_m * ∫ s in (0 : ℝ)..δ,
        wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
          picardForcing d γ b R u_sh s y w' - picardForcing d γ b R v_sh s y w') ≤
        (1 / 4 : ℝ) * M_D + 32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by
      let g_rhs : ℝ → ℝ := fun s ↦ 4 * ε *
          wPhaseNuNormSq d γ b w_m m (fun y w' ↦ u_sh s y w' - v_sh s y w') +
        ((4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm) * M_D +
          16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1))
      have hii_nu := hsub_sh.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hδ₀
        hwm_pos.le hwm_le1 m
      have hg_ii : IntervalIntegrable g_rhs volume 0 δ :=
        (hii_nu.const_mul (4 * ε)).add intervalIntegrable_const
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 δ)),
          wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦ picardForcing d γ b R u_sh s y w' -
            picardForcing d γ b R v_sh s y w') ≤ g_rhs s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hF_bd] with s hs hs_bd
        have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
        let D : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y w' ↦ u_sh s y w' - v_sh s y w'
        have hD_m : phaseNormSq d m D ≤ invWm * M_D := by
          have h2 : phaseNormSq d m D ≤ invWm * wPhaseNormSq d w_m m D := by
            simpa only [invWm] using
              (le_inv_mul_iff₀ (pow_pos hwm_pos m)).mpr
                (pow_mul_phaseNormSq_le_wPhaseNormSq hwm_pos.le hwm_le1 m D)
          exact h2.trans (mul_le_mul_of_nonneg_left (hD_wm s hsIcc) hinv_nn)
        have hu_Ns := hu_N s hsIcc
        have hv_Ns := hv_N s hsIcc
        have hu_ms := hu_m s hsIcc
        have hv_ms := hv_m s hsIcc
        have hu_m1s := hu_m1 s hsIcc
        have hv_m1s := hv_m1 s hsIcc
        have hD_Ns := hD_N s hsIcc
        have hD_m1s := hD_m1 s hsIcc
        have hC_le : C_K2 ≤ C_K := le_max_right _ _
        have hK_le : K_G2 ≤ K_G := le_max_right _ _
        have hR_nn : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
        have h1 : phaseNormSq d m D * (phaseNormSq d N (u_sh s) + phaseNormSq d N (v_sh s)) ≤
            2 * invWm * B_N * M_D := by
          have := mul_le_mul hD_m (add_le_add hu_Ns hv_Ns)
            (add_nonneg (phaseNormSq_nonneg _ _ _) (phaseNormSq_nonneg _ _ _))
            (mul_nonneg hinv_nn hMD_nn)
          linarith [show (invWm * M_D) * (B_N + B_N) = 2 * invWm * B_N * M_D by ring]
        have h2 : phaseNormSq d N D * (phaseNormSq d m (u_sh s) + phaseNormSq d m (v_sh s)) ≤
            2 * M_N * B_m := by
          have := mul_le_mul hD_Ns (add_le_add hu_ms hv_ms)
            (add_nonneg (phaseNormSq_nonneg _ _ _) (phaseNormSq_nonneg _ _ _)) hMN_nn
          linarith
        have h3 : 2 * phaseNormSq d (m - 1) D *
            (phaseNormSq d (m - 1) (u_sh s) + phaseNormSq d (m - 1) (v_sh s)) ≤
            4 * M_m1 * B_m1 := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hD_m1s zero_le_two)
            (add_le_add hu_m1s hv_m1s)
            (add_nonneg (phaseNormSq_nonneg _ _ _) (phaseNormSq_nonneg _ _ _))
            (mul_nonneg zero_le_two hMm1_nn)
          linarith
        have hnl_nn : 0 ≤ phaseNormSq d m D *
            (phaseNormSq d N (u_sh s) + phaseNormSq d N (v_sh s)) +
            phaseNormSq d N D * (phaseNormSq d m (u_sh s) + phaseNormSq d m (v_sh s)) +
            2 * phaseNormSq d (m - 1) D *
              (phaseNormSq d (m - 1) (u_sh s) + phaseNormSq d (m - 1) (v_sh s)) := by
          have := phaseNormSq_nonneg d m D
          have := phaseNormSq_nonneg d N D
          have := phaseNormSq_nonneg d (m - 1) D
          have := phaseNormSq_nonneg d N (u_sh s)
          have := phaseNormSq_nonneg d N (v_sh s)
          have := phaseNormSq_nonneg d m (u_sh s)
          have := phaseNormSq_nonneg d m (v_sh s)
          have := phaseNormSq_nonneg d (m - 1) (u_sh s)
          have := phaseNormSq_nonneg d (m - 1) (v_sh s)
          positivity
        have hnl : phaseNormSq d m D *
            (phaseNormSq d N (u_sh s) + phaseNormSq d N (v_sh s)) +
            phaseNormSq d N D * (phaseNormSq d m (u_sh s) + phaseNormSq d m (v_sh s)) +
            2 * phaseNormSq d (m - 1) D *
              (phaseNormSq d (m - 1) (u_sh s) + phaseNormSq d (m - 1) (v_sh s)) ≤
            2 * invWm * B_N * M_D + 4 * (M_N * B_m + M_m1 * B_m1) := by
          have hnn1 : 0 ≤ M_N * B_m := mul_nonneg hMN_nn hBm_nn
          linarith
        calc wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦ picardForcing d γ b R u_sh s y w' -
              picardForcing d γ b R v_sh s y w')
            ≤ 4 * (ε * wPhaseNuNormSq d γ b w_m m D + C_K2 * wPhaseNormSq d w_m m D) +
              4 * K_G2 * R ^ (2 * γ) *
                (phaseNormSq d m D * (phaseNormSq d N (u_sh s) + phaseNormSq d N (v_sh s)) +
                 phaseNormSq d N D * (phaseNormSq d m (u_sh s) + phaseNormSq d m (v_sh s)) +
                 2 * phaseNormSq d (m - 1) D *
                   (phaseNormSq d (m - 1) (u_sh s) + phaseNormSq d (m - 1) (v_sh s))) := hs_bd
          _ ≤ 4 * (ε * wPhaseNuNormSq d γ b w_m m D + C_K * M_D) +
              4 * K_G * R ^ (2 * γ) *
                (2 * invWm * B_N * M_D + 4 * (M_N * B_m + M_m1 * B_m1)) := by
              have hw := hD_wm s hsIcc
              have hw_nn := wPhaseNormSq_nonneg hwm_pos.le m D
              gcongr
          _ = g_rhs s := by dsimp only [g_rhs]; ring
      have hint := intervalIntegral_wPhaseNuInv_le hd hγ₀ hγ₁ hb hwm_pos.le hδ₀
        m hF_ii hg_ii hle_ae
      have hg_int : (∫ s in (0 : ℝ)..δ, g_rhs s) =
          4 * ε * (∫ s in (0 : ℝ)..δ,
            wPhaseNuNormSq d γ b w_m m (fun y w' ↦ u_sh s y w' - v_sh s y w')) +
          δ * ((4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm) * M_D) +
          δ * (16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) := by
        dsimp only [g_rhs]
        rw [intervalIntegral.integral_add (hii_nu.const_mul (4 * ε)) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        ring
      have h1 : 4 * ε * (∫ s in (0 : ℝ)..δ,
          wPhaseNuNormSq d γ b w_m m (fun y w' ↦ u_sh s y w' - v_sh s y w')) ≤
          (1 / (16 * CD_m)) * M_D := by
        have heq : 4 * ε = 1 / (16 * CD_m) := by dsimp only [ε]; field_simp; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hD_nu_wm (by positivity)
      have h2 : δ * ((4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm) * M_D) ≤
          (1 / (16 * CD_m)) * M_D := by
        have hA : 4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm = A_m := by
          dsimp only [A_m]
        rw [hA]
        have hδA := hδm_Am hδ₀ hδ_le
        calc δ * (A_m * M_D) = (δ * CD_m * A_m) / CD_m * M_D := by field_simp
          _ ≤ (1 / 16) / CD_m * M_D := by gcongr
          _ = (1 / (16 * CD_m)) * M_D := by field_simp
      have h3 : δ * (16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) ≤
          16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) :=
        calc δ * (16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1))
            ≤ 1 * (16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) := by
              have hnn : 0 ≤ M_N * B_m + M_m1 * B_m1 :=
                add_nonneg (mul_nonneg hMN_nn hBm_nn) (mul_nonneg hMm1_nn hBm1_nn)
              gcongr
          _ = 16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := one_mul _
      have hFu_le : (∫ s in (0 : ℝ)..δ,
          wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
            picardForcing d γ b R u_sh s y w' - picardForcing d γ b R v_sh s y w')) ≤
          (1 / (8 * CD_m)) * M_D + 16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by
        calc (∫ s in (0 : ℝ)..δ, wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh s y w' - picardForcing d γ b R v_sh s y w'))
            ≤ ∫ s in (0 : ℝ)..δ, g_rhs s := hint
          _ = 4 * ε * (∫ s in (0 : ℝ)..δ,
                wPhaseNuNormSq d γ b w_m m (fun y w' ↦ u_sh s y w' - v_sh s y w')) +
              δ * ((4 * C_K + 8 * K_G * R ^ (2 * γ) * B_N * invWm) * M_D) +
              δ * (16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) := hg_int
          _ ≤ (1 / (16 * CD_m)) * M_D + (1 / (16 * CD_m)) * M_D +
              16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) :=
              add_le_add (add_le_add h1 h2) h3
          _ = (1 / (8 * CD_m)) * M_D + 16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by
              ring
      calc 2 * CD_m * ∫ s in (0 : ℝ)..δ,
            wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh s y w' - picardForcing d γ b R v_sh s y w')
          ≤ 2 * CD_m * ((1 / (8 * CD_m)) * M_D +
              16 * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) :=
            mul_le_mul_of_nonneg_left hFu_le (by positivity)
        _ = (1 / 4 : ℝ) * M_D + 32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by
            field_simp; ring
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [hdiff_eq s hs]
      have hadd := wPhaseNormSq_add_le hwm_pos.le m (hS_df.smooth s hs).of_infty
        (hD_df.smooth s hs).of_infty (fun p hp ↦ (hS_bd.1 s hs.1 (hs.2.trans hδ₁)).1 p hp)
        (hD_pt s hs).1
      have hS_s := (hS_bd.1 s hs.1 (hs.2.trans hδ₁)).2.2
      have hD_s := (hD_pt s hs).2
      calc wPhaseNormSq d w_m m (fun y w' ↦ guoS d γ b s d₀ y w' +
            guoDuhamel d γ b (fun r y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s y w')
          ≤ 2 * wPhaseNormSq d w_m m (guoS d γ b s d₀) +
            2 * wPhaseNormSq d w_m m (guoDuhamel d γ b (fun r y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s) := hadd
        _ ≤ 2 * (CS_m * wPhaseNormSq d w_m m d₀) +
            2 * (CD_m * ∫ r in (0 : ℝ)..δ, wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w')) := by gcongr
        _ = 2 * CS_m * wPhaseNormSq d w_m m d₀ +
            2 * CD_m * ∫ r in (0 : ℝ)..δ, wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') := by ring
        _ ≤ 2 * CS_m * wPhaseNormSq d w_m m d₀ +
            ((1 / 4 : ℝ) * M_D +
              32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) :=
            add_le_add le_rfl h2CD_diff
        _ = 2 * CS_m * wPhaseNormSq d w_m m d₀ + (1 / 4 : ℝ) * M_D +
            32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by ring
    · have hS_ii := (hS_bd.2 hδ₀ hδ₁).1
      have hS_i := (hS_bd.2 hδ₀ hδ₁).2
      have hdiff_sh := (hu_step.sub hγ₀ hγ₁ hb hd hT₀ hv_step).shift ht₀ hδ₀ ht₀δ
      have hstep_ii := hdiff_sh.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hδ₀
        hwm_pos.le hwm_le1 m
      have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 δ)),
          wPhaseNuNormSq d γ b w_m m (fun y w' ↦ picardStep d γ b R φ₀ u (t₀ + s) y w' -
            picardStep d γ b R φ₀ v (t₀ + s) y w') ≤
            2 * wPhaseNuNormSq d γ b w_m m (guoS d γ b s d₀) +
            2 * wPhaseNuNormSq d γ b w_m m (guoDuhamel d γ b (fun r y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hD_ae] with s hs hs_D
        have hsIcc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
        rw [hdiff_eq s hsIcc]
        exact wPhaseNuNormSq_add_le hd hγ₀ hγ₁ hb hwm_pos.le m (hS_df.smooth s hsIcc).of_infty
          (hD_df.smooth s hsIcc).of_infty (hS_bd.1 s hs.1.le (hs.2.trans hδ₁)).2.1 hs_D
      have hint_mono : (∫ s in (0 : ℝ)..δ,
          wPhaseNuNormSq d γ b w_m m (fun y w' ↦ picardStep d γ b R φ₀ u (t₀ + s) y w' -
            picardStep d γ b R φ₀ v (t₀ + s) y w')) ≤
          ∫ s in (0 : ℝ)..δ,
            (2 * wPhaseNuNormSq d γ b w_m m (guoS d γ b s d₀) +
            2 * wPhaseNuNormSq d γ b w_m m (guoDuhamel d γ b (fun r y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s)) := by
        rw [intervalIntegral.integral_of_le hδ₀, intervalIntegral.integral_of_le hδ₀]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀).mp hstep_ii)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀).mp
            ((hS_ii.const_mul 2).add (hD_ii.const_mul 2))) hle_ae
      rw [intervalIntegral.integral_add (hS_ii.const_mul 2) (hD_ii.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
      calc (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (fun y w' ↦
            picardStep d γ b R φ₀ u (t₀ + s) y w' -
              picardStep d γ b R φ₀ v (t₀ + s) y w'))
          ≤ 2 * (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (guoS d γ b s d₀)) +
            2 * (∫ s in (0 : ℝ)..δ,
              wPhaseNuNormSq d γ b w_m m (guoDuhamel d γ b (fun r y w' ↦
                picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') s)) :=
              hint_mono
        _ ≤ 2 * (CS_m * wPhaseNormSq d w_m m d₀) +
            2 * (CD_m * ∫ r in (0 : ℝ)..δ, wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w')) := by gcongr
        _ = 2 * CS_m * wPhaseNormSq d w_m m d₀ +
            2 * CD_m * ∫ r in (0 : ℝ)..δ, wPhaseNuInvNormSq d γ b w_m m (fun y w' ↦
              picardForcing d γ b R u_sh r y w' - picardForcing d γ b R v_sh r y w') := by ring
        _ ≤ 2 * CS_m * wPhaseNormSq d w_m m d₀ +
            ((1 / 4 : ℝ) * M_D +
              32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1)) :=
            add_le_add le_rfl h2CD_diff
        _ = 2 * CS_m * wPhaseNormSq d w_m m d₀ + (1 / 4 : ℝ) * M_D +
            32 * CD_m * K_G * R ^ (2 * γ) * (M_N * B_m + M_m1 * B_m1) := by ring

end PicardContractionAndSubstep

end MeasureTheory
