/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Analysis.ODE.FilippovSignum

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Filippov Trajectory Limits under $L^1_{\mathrm{loc}}$ Convergence and Oleĭnik Control

Establishes stability of Filippov differential inclusion trajectories $\dot{z}(t) \in
[w(v(z(t)^+, t)), w(v(z(t)^-, t))]$ (and concave upper-Oleĭnik / Carathéodory ODE variants)
under $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence of jump-continuous velocity fields with
one-sided Oleĭnik bounds. Proofs combine the `ENNReal.ofReal` Fatou lower-semicontinuity
sandwich on Lipschitz trajectory velocities with two-stage spatial average limit bounds from
`PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity`.

## Main declarations

* `ConservationLaw.filippovSol_of_tendsto_l1_oleinik`,
  `ConservationLaw.filippovSol_of_tendsto_l1_oleinik_bdd`,
  `ConservationLaw.filippovSol_of_tendsto_l1_oleinik_caratheodory`,
  `ConservationLaw.filippovSol_of_tendsto_l1_oleinik_caratheodory_bdd`: Filippov and
  Carathéodory trajectory limit theorems under one-sided lower Oleĭnik bounds.
* `ConservationLaw.filippovSol_of_tendsto_l1_upper_oleinik`,
  `ConservationLaw.filippovSol_of_tendsto_l1_upper_oleinik_antitone`,
  `ConservationLaw.filippovSol_of_tendsto_l1_upper_oleinik_caratheodory`: upper-Oleĭnik
  (concave flux) variants for monotone and antitone velocity maps.
* `ConservationLaw.filippovSol_of_tendsto_l1_oleinik_witness`: dynamic moving-shock Filippov
  limit witness on `[1, 2]`.
-/

public section

noncomputable section

namespace ConservationLaw

open TauCeti.PDE ODE MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Velocity Clamping and `ENNReal` Fatou Velocity Sandwich -/

section FilippovFatouSandwich

private def clampVel (Mw y : ℝ) : ℝ := max (-Mw) (min Mw y)

private def clampMap (w : ℝ → ℝ) (M s : ℝ) : ℝ := w (clampVel M s)

private lemma clampVel_mem {Mw : ℝ} (hMw : 0 ≤ Mw) (y : ℝ) :
    clampVel Mw y ∈ Set.Icc (-Mw) Mw :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVel_eq_of_abs_le {Mw y : ℝ} (hy : |y| ≤ Mw) : clampVel Mw y = y := by
  have h := abs_le.mp hy; dsimp only [clampVel]; rw [min_eq_right h.2, max_eq_right h.1]

private lemma clampVel_neg {Mw : ℝ} (_hMw : 0 ≤ Mw) (y : ℝ) :
    clampVel Mw (-y) = -clampVel Mw y := by
  dsimp only [clampVel]; simp only [min_def, max_def]; split_ifs <;> linarith

private lemma continuous_monotone_clamp {w : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw_cont : Continuous w) (hw_mono : Monotone w) :
    let Mw : ℝ := max |w (-M)| |w M|
    Continuous (clampMap w M) ∧ Monotone (clampMap w M) ∧ 0 ≤ Mw ∧
      (∀ s, |s| ≤ M → clampMap w M s = w s) ∧ (∀ s, |clampMap w M s| ≤ Mw) := by
  intro Mw
  refine ⟨hw_cont.comp (continuous_const.max (continuous_const.min continuous_id)),
    fun _ _ hab ↦ hw_mono (max_le_max_left (-M) (min_le_min_left M hab)),
    by positivity, fun s hs ↦ by dsimp only [clampMap]; rw [clampVel_eq_of_abs_le hs], fun s ↦ ?_⟩
  have hmem := clampVel_mem hM s
  dsimp only [clampMap]; rw [abs_le]
  exact ⟨by linarith [neg_abs_le (w (-M)), le_max_left |w (-M)| |w M|, hw_mono hmem.1],
    (hw_mono hmem.2).trans ((le_abs_self (w M)).trans (le_max_right |w (-M)| |w M|))⟩

private lemma bdd_le_of_forall {u : ℕ → ℝ} {b : ℝ} (h : ∀ n, u n ≤ b) :
    atTop.IsBoundedUnder (· ≤ ·) u := ⟨b, Filter.eventually_map.mpr (Eventually.of_forall h)⟩

private lemma bdd_ge_of_forall {u : ℕ → ℝ} {a : ℝ} (h : ∀ n, a ≤ u n) :
    atTop.IsBoundedUnder (· ≥ ·) u := ⟨a, Filter.eventually_map.mpr (Eventually.of_forall h)⟩

private lemma ae_nonneg_of_forall_integral_nonneg {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume t₀ T)
    (hh_pos : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ s in a..b, h s) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), 0 ≤ h t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hT_ae : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hh_int.ae_hasDerivAt_integral, hT_ae] with t ht_diff htT ht_mem
  have hd : HasDerivAt (fun x ↦ ∫ s in t₀..x, h s) (h t) t :=
    ht_diff (by rwa [uIcc_of_le ht₀T]) t₀ left_mem_uIcc
  refine ge_of_tendsto (hd.tendsto_slope.mono_left
    (nhdsWithin_mono t (s := Ioi t) fun _ (h' : t < _) ↦ h'.ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT (ht_mem.2.lt_of_ne htT)] with x ⟨htx, hxT⟩
  rw [slope_def_field]
  have h1 := hh_int.mono_set (by
    rw [uIcc_of_le ht_mem.1, uIcc_of_le ht₀T]
    exact Set.Icc_subset_Icc_right (htx.le.trans hxT.le))
  have h2 := hh_int.mono_set (by
    rw [uIcc_of_le htx.le, uIcc_of_le ht₀T]; exact Set.Icc_subset_Icc ht_mem.1 hxT.le)
  rw [show (∫ s in t₀..x, h s) - ∫ s in t₀..t, h s = ∫ s in t..x, h s by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]]
  exact div_nonneg (hh_pos t x ht_mem.1 htx.le hxT.le) (sub_pos.mpr htx).le

private lemma intervalIntegral_sub_of_rep {t₀ T a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {z g : ℝ → ℝ} (hg : IntervalIntegrable g volume t₀ T)
    (hz : ∀ t ∈ Set.Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, g s) :
    z b - z a = ∫ s in a..b, g s := by
  have h1 : Set.uIcc t₀ a ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc_right (hab.trans hb)
  have h2 : Set.uIcc a b ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Set.Icc_subset_Icc ha hb
  rw [hz b ⟨ha.trans hab, hb⟩, hz a ⟨ha, hab.trans hb⟩, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set h1) (hg.mono_set h2),
    add_sub_cancel_left]

private lemma lintegral_ofReal_const_sub_eq {t₀ T a b Mw : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume t₀ T) (hle : ∀ s, g s ≤ Mw) :
    ∫⁻ s, ENNReal.ofReal (Mw - g s) ∂(volume.restrict (Set.Ioc a b)) =
      ENNReal.ofReal (∫ s in a..b, (Mw - g s)) := by
  have hsub : Set.uIcc a b ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Set.Icc_subset_Icc ha hb
  have hi : Integrable (fun s ↦ Mw - g s) (volume.restrict (Set.Ioc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      ((intervalIntegrable_const.sub hg).mono_set hsub)).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun s ↦ sub_nonneg.mpr (hle s)),
    ← intervalIntegral.integral_of_le hab]

private lemma filippov_fatou_upper_bound {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) (hMw : 0 ≤ Mw)
    {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ} {g_n : ℕ → ℝ → ℝ} {vel : ℝ → ℝ}
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t)))
    (hg_int : ∀ n, IntervalIntegrable (g_n n) volume t₀ T)
    (hz_rep : ∀ n, ∀ t ∈ Set.Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s)
    (hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), |g_n n t| ≤ Mw)
    (hvel_int : IntervalIntegrable vel volume t₀ T)
    (hz_rep_vel : ∀ t ∈ Set.Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, vel s)
    (hvel_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖vel t‖ ≤ Mw) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      vel t ≤ limsup (fun n ↦ clampVel Mw (g_n n t)) atTop := by
  let gClamp : ℕ → ℝ → ℝ := fun n s ↦ clampVel Mw (g_n n s)
  let gSup : ℝ → ℝ := fun s ↦ limsup (fun n ↦ gClamp n s) atTop
  have hgC_mem : ∀ n s, gClamp n s ∈ Set.Icc (-Mw) Mw := fun n s ↦ clampVel_mem hMw _
  have hgC_eq : ∀ n, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), gClamp n s = g_n n s := fun n ↦
    (hg_bd n).mono fun _ hs ↦ clampVel_eq_of_abs_le hs
  have hgC_aem : ∀ n, AEMeasurable (gClamp n) (volume.restrict (Set.Icc t₀ T)) := fun n ↦
    aemeasurable_const.max (aemeasurable_const.min
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp
        (hg_int n)).aestronglyMeasurable.aemeasurable)
  have hgSup_mem : ∀ s, gSup s ∈ Set.Icc (-Mw) Mw := fun s ↦
    ⟨le_limsup_of_le (bdd_le_of_forall fun n ↦ (hgC_mem n s).2)
        (fun _ hb ↦ by obtain ⟨n, hn⟩ := hb.exists; exact (hgC_mem n s).1.trans hn),
      limsup_le_of_le (bdd_ge_of_forall fun n ↦ (hgC_mem n s).1).isCobounded_flip
        (Eventually.of_forall fun n ↦ (hgC_mem n s).2)⟩
  have hgSup_int : IntervalIntegrable gSup volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    exact Integrable.mono' (integrableOn_const (C := Mw) isCompact_Icc.measure_lt_top.ne)
      (AEMeasurable.limsup hgC_aem).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hgSup_mem s))
  have hgC_int : ∀ n, IntervalIntegrable (gClamp n) volume t₀ T := fun n ↦
    (hg_int n).congr_ae (by
      rw [Filter.EventuallyEq, uIoc_of_le ht₀T, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hgC_eq n)] with s hs hsmem
      exact (hs (Ioc_subset_Icc_self hsmem)).symm)
  have hofReal_sup : ∀ s,
      ENNReal.ofReal (Mw - gSup s) ≤ liminf (fun n ↦ ENNReal.ofReal (Mw - gClamp n s)) atTop := by
    intro s
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := Mw)).sub ((tendsto_const_nhds (x := gSup s)).add h0)))
      (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hev := eventually_lt_of_limsup_lt (show gSup s < gSup s + ((k : ℝ) + 1)⁻¹ by linarith)
      (bdd_le_of_forall fun n ↦ (hgC_mem n s).2)
    exact le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal (by linarith))
  have hint_sup : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ s in a..b, (gSup s - vel s) := by
    intro a b ha hab hb
    let μ := volume.restrict (Set.Ioc a b)
    have hsub_ab : Set.uIcc a b ⊆ Set.uIcc t₀ T := by
      rw [uIcc_of_le hab, uIcc_of_le ht₀T]; exact Set.Icc_subset_Icc ha hb
    have hzn_sub : ∀ n, z_n n b - z_n n a = ∫ s in a..b, gClamp n s := fun n ↦
      intervalIntegral_sub_of_rep ha hab hb (hgC_int n) fun t ht ↦ by
        rw [hz_rep n t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
        have hsub : Set.uIoc t₀ t ⊆ Set.Icc t₀ T := by
          rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hgC_eq n)] with s hs hsmem
        exact (hs (hsub hsmem)).symm
    have hz_sub : z b - z a = ∫ s in a..b, vel s :=
      intervalIntegral_sub_of_rep ha hab hb hvel_int hz_rep_vel
    have hfatou : ∫⁻ s, ENNReal.ofReal (Mw - gSup s) ∂μ ≤
        liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (Mw - gClamp n s) ∂μ) atTop :=
      (lintegral_mono hofReal_sup).trans (MeasureTheory.lintegral_liminf_le' fun n ↦
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (aemeasurable_const.sub ((hgC_aem n).mono_measure
            (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) le_rfl))))
    have hRHS_lim : Tendsto (fun n ↦ ENNReal.ofReal (Mw * (b - a) - (z_n n b - z_n n a)))
        atTop (𝓝 (ENNReal.ofReal (∫ s in a..b, (Mw - vel s)))) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hvel_int.mono_set hsub_ab),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) Mw, ← hz_sub]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((hz_lim b ⟨ha.trans hab, hb⟩).sub (hz_lim a ⟨ha, hab.trans hb⟩)))
    have hfatou' : ENNReal.ofReal (∫ s in a..b, (Mw - gSup s)) ≤
        ENNReal.ofReal (∫ s in a..b, (Mw - vel s)) := by
      calc ENNReal.ofReal (∫ s in a..b, (Mw - gSup s))
          = ∫⁻ s, ENNReal.ofReal (Mw - gSup s) ∂μ :=
            (lintegral_ofReal_const_sub_eq ha hab hb hgSup_int fun s ↦ (hgSup_mem s).2).symm
        _ ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (Mw - gClamp n s) ∂μ) atTop := hfatou
        _ = liminf (fun n ↦ ENNReal.ofReal (Mw * (b - a) - (z_n n b - z_n n a))) atTop := by
            congr 1; funext n
            rw [lintegral_ofReal_const_sub_eq ha hab hb (hgC_int n) fun s ↦ (hgC_mem n s).2,
              intervalIntegral.integral_sub intervalIntegrable_const ((hgC_int n).mono_set hsub_ab),
              intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) Mw, hzn_sub n]
        _ = ENNReal.ofReal (∫ s in a..b, (Mw - vel s)) := hRHS_lim.liminf_eq
    have hvel_nn : 0 ≤ ∫ s in a..b, (Mw - vel s) := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      exact intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
        (intervalIntegrable_const.sub (hvel_int.mono_set hsub_ab))
        ((ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb) hvel_bd).mono fun s hs ↦
          by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using hs)).2])
    have hle := (ENNReal.ofReal_le_ofReal_iff hvel_nn).mp hfatou'
    have hsub_int : ∫ s in a..b, (gSup s - vel s) =
        (∫ s in a..b, (Mw - vel s)) - ∫ s in a..b, (Mw - gSup s) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_const.sub (hvel_int.mono_set hsub_ab))
        (intervalIntegrable_const.sub (hgSup_int.mono_set hsub_ab))]
      congr 1; ext s; ring
    linarith
  exact (ae_nonneg_of_forall_integral_nonneg ht₀T (hgSup_int.sub hvel_int) hint_sup).mono
    fun _ ht ↦ sub_nonneg.mp ht

private lemma filippov_fatou_vel_sandwich {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) (hMw : 0 ≤ Mw)
    {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ} {g_n : ℕ → ℝ → ℝ}
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t)))
    (hg_int : ∀ n, IntervalIntegrable (g_n n) volume t₀ T)
    (hz_rep : ∀ n, ∀ t ∈ Set.Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s)
    (hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), |g_n n t| ≤ Mw) :
    ∃ vel : ℝ → ℝ, IntervalIntegrable vel volume t₀ T ∧
      (∀ t ∈ Set.Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, vel s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        liminf (fun n ↦ g_n n t) atTop ≤ vel t ∧ vel t ≤ limsup (fun n ↦ g_n n t) atTop := by
  let Knn : ℝ≥0 := ⟨Mw, hMw⟩
  have hzn_lip : ∀ n, LipschitzOnWith Knn (z_n n) (Set.Icc t₀ T) := fun n ↦
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hg_int n) (hz_rep n)
      ((hg_bd n).mono fun t hs ↦ by change ‖g_n n t‖ ≤ Mw; rwa [Real.norm_eq_abs])
  have hz_lip : LipschitzOnWith Knn z (Set.Icc t₀ T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hz_lim s hs).dist (hz_lim t ht))
      (Eventually.of_forall fun n ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hzn_lip n)) s hs t ht)
  obtain ⟨vel, hvel_int, hz_rep_vel, hvel_ae⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn ht₀T hz_lip
  have hvel_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖vel t‖ ≤ Mw :=
    hvel_ae.mono fun _ ht ↦ ht.2
  have hae_sup := filippov_fatou_upper_bound ht₀T hMw hz_lim hg_int hz_rep hg_bd
    hvel_int hz_rep_vel hvel_bd
  have hae_inf := filippov_fatou_upper_bound ht₀T hMw (fun t ht ↦ (hz_lim t ht).neg)
    (fun n ↦ (hg_int n).neg)
    (fun n t ht ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_neg, hz_rep n t ht]; ring)
    (fun n ↦ (hg_bd n).mono fun _ hs ↦ by simpa using hs) hvel_int.neg
    (fun t ht ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_neg, hz_rep_vel t ht]; ring)
    (hvel_bd.mono fun _ ht ↦ by simpa using ht)
  refine ⟨vel, hvel_int, hz_rep_vel, ?_⟩
  filter_upwards [hae_inf, hae_sup, ae_all_iff.mpr hg_bd] with t ht_inf ht_sup ht_bd
  rw [show (fun n ↦ clampVel Mw (g_n n t)) = fun n ↦ g_n n t from
    funext fun n ↦ clampVel_eq_of_abs_le (ht_bd n)] at ht_sup
  rw [show (fun n ↦ clampVel Mw ((-g_n n) t)) = fun n ↦ -g_n n t from funext fun n ↦ by
    rw [Pi.neg_apply, clampVel_neg hMw, clampVel_eq_of_abs_le (ht_bd n)]] at ht_inf
  have hneg_lim : limsup (fun n ↦ -g_n n t) atTop ≤ -liminf (fun n ↦ g_n n t) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_lt_of_lt_liminf
      (show liminf (fun n ↦ g_n n t) atTop - ε < liminf (fun n ↦ g_n n t) atTop by linarith)
      (bdd_ge_of_forall (a := -Mw) fun n ↦ (abs_le.mp (ht_bd n)).1)
    exact limsup_le_of_le
      (bdd_ge_of_forall (a := -Mw) fun n ↦ by linarith [(abs_le.mp (ht_bd n)).2]).isCobounded_flip
      (hev.mono fun n hn ↦ by linarith)
  dsimp only [Pi.neg_apply] at ht_inf; exact ⟨by linarith, ht_sup⟩

private lemma filippovSol_of_inclusion_sandwich {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) (hMw : 0 ≤ Mw)
    {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ} {F : ℝ → ℝ → Set ℝ} {g_n : ℕ → ℝ → ℝ}
    {L_n U_n : ℝ → ℝ → ℕ → ℝ} {L U : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t)))
    (hg_int : ∀ n, IntervalIntegrable (g_n n) volume t₀ T)
    (hz_rep : ∀ n, ∀ t ∈ Set.Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s)
    (hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), |g_n n t| ≤ Mw)
    (havg : ∀ t ∈ Set.Icc t₀ T, ∀ h > 0,
      Tendsto (L_n t h) atTop (𝓝 (L t h)) ∧ Tendsto (U_n t h) atTop (𝓝 (U t h)))
    (h0 : ∀ t ∈ Set.Icc t₀ T, ∃ l₀ u₀ : ℝ,
      Tendsto (L t) (𝓝[>] 0) (𝓝 l₀) ∧ Tendsto (U t) (𝓝[>] 0) (𝓝 u₀) ∧
        Set.Icc (w l₀) (w u₀) ⊆ F t (z t))
    (hsandwich : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), t ∈ Set.Icc t₀ T →
      ∀ h > 0, ∀ n, w (L_n t h n) ≤ g_n n t ∧ g_n n t ≤ w (U_n t h n)) :
    IsNonautDiffInclusionSolOn F t₀ T z := by
  obtain ⟨vel, hvel_int, hz_rep_vel, hvel_ae⟩ :=
    filippov_fatou_vel_sandwich ht₀T hMw hz_lim hg_int hz_rep hg_bd
  refine ⟨vel, hvel_int, hz_rep_vel, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hvel_ae, hsandwich] with t ht hvel hsnd_t
  obtain ⟨l₀, u₀, hL0, hU0, hsub⟩ := h0 t ht
  have hcomp := tendsto_bounds_of_l1_avg_sandwich (fun h hh ↦ Eventually.of_forall (hsnd_t ht h hh))
    (fun h hh ↦ (hw_cont.tendsto _).comp (havg t ht h hh).1)
    (fun h hh ↦ (hw_cont.tendsto _).comp (havg t ht h hh).2)
    ((hw_cont.tendsto _).comp hL0) ((hw_cont.tendsto _).comp hU0)
  exact hsub ⟨hcomp.1.trans hvel.1, hvel.2.trans hcomp.2⟩

private lemma filippov_avg_lims {α : ℝ} {v_t : ℝ → ℝ} {v_nt : ℕ → ℝ → ℝ} {δ z_nt : ℕ → ℝ}
    {z_t : ℝ} (hv_jc : IsJumpContinuous v_t) (hvn_loc : ∀ n, LocallyIntegrable (v_nt n) volume)
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_nt n x - v_t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hz_lim : Tendsto z_nt atTop (𝓝 z_t)) {h : ℝ} (hh : 0 < h) :
    (Tendsto (fun n ↦ h⁻¹ * (∫ y in (z_nt n)..(z_nt n + h), v_nt n y) - α * h - δ n)
        atTop (𝓝 (h⁻¹ * (∫ y in z_t..(z_t + h), v_t y) - α * h)) ∧
      Tendsto (fun n ↦ h⁻¹ * (∫ y in (z_nt n - h)..(z_nt n), v_nt n y) + α * h + δ n)
        atTop (𝓝 (h⁻¹ * (∫ y in (z_t - h)..z_t, v_t y) + α * h))) ∧
    (Tendsto (fun n ↦ h⁻¹ * (∫ y in (z_nt n - h)..(z_nt n), v_nt n y) - α * h - δ n)
        atTop (𝓝 (h⁻¹ * (∫ y in (z_t - h)..z_t, v_t y) - α * h)) ∧
      Tendsto (fun n ↦ h⁻¹ * (∫ y in (z_nt n)..(z_nt n + h), v_nt n y) + α * h + δ n)
        atTop (𝓝 (h⁻¹ * (∫ y in z_t..(z_t + h), v_t y) + α * h))) := by
  have hadd := tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1 hh
    hv_jc.locallyIntegrable hvn_loc hl1 hz_lim
  have hsub := tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1 hh
    hv_jc.locallyIntegrable hvn_loc hl1 hz_lim
  exact ⟨⟨by simpa only [sub_zero] using (hadd.sub tendsto_const_nhds).sub hδ,
      by simpa only [add_zero] using (hsub.add tendsto_const_nhds).add hδ⟩,
    ⟨by simpa only [sub_zero] using (hsub.sub tendsto_const_nhds).sub hδ,
      by simpa only [add_zero] using (hadd.add tendsto_const_nhds).add hδ⟩⟩

private lemma ae_abs_le_of_tendsto_l1 {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ} {M : ℝ}
    (hu_loc : LocallyIntegrable u volume) (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hun_bd : ∀ n, ∀ᵐ y ∂volume, |u_n n y| ≤ M) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∀ᵐ y ∂volume, |u y| ≤ M := by
  have hk : ∀ k : ℕ, ∀ᵐ y ∂volume, y ∈ Set.Icc (-(k : ℝ)) k → |u y| ≤ M := fun k ↦ by
    let K : Set ℝ := Set.Icc (-(k : ℝ)) k
    have hint_pos : IntegrableOn (fun y ↦ max (|u y| - M) 0) K volume :=
      ((hu_loc.integrableOn_isCompact isCompact_Icc).norm.sub
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)).sup
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have hle_int : ∀ n, ∫ y in K, max (|u y| - M) 0 ≤ ∫ y in K, |u_n n y - u y| := fun n ↦
      integral_mono_ae hint_pos (((hun_loc n).sub hu_loc).integrableOn_isCompact isCompact_Icc).norm
        ((ae_restrict_of_ae (hun_bd n)).mono fun y hy ↦ max_le (by
          have htri := abs_sub_abs_le_abs_sub (u y) (u_n n y)
          rw [abs_sub_comm] at htri; linarith) (abs_nonneg _))
    have hint_zero : ∫ y in K, max (|u y| - M) (0 : ℝ) = 0 := le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_setIntegral_abs_sub_zero isCompact_Icc hu_loc hun_loc (hl1 K isCompact_Icc))
        (Eventually.of_forall hle_int)) (integral_nonneg fun _ ↦ le_max_right _ _)
    have hae_zero : ∀ᵐ y ∂volume.restrict K, max (|u y| - M) (0 : ℝ) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hint_pos).mp hint_zero
    rw [ae_restrict_iff' measurableSet_Icc] at hae_zero
    exact hae_zero.mono fun y hy hyK ↦ by linarith [le_max_left (|u y| - M) (0 : ℝ), hy hyK]
  filter_upwards [ae_all_iff.mpr hk] with y hy
  obtain ⟨k, hk_gt⟩ := exists_nat_gt |y|; exact hy k (abs_le.mp hk_gt.le)

private lemma ae_deriv_eq_of_ac_ode {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) {v_n : ℕ → ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_ac : ∀ n, IsAbsolutelyContinuousOn (z_n n) t₀ T)
    (hzn_ode : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv (z_n n) t = w (v_n n t (z_n n t))) :
    ∃ g_n : ℕ → ℝ → ℝ, (∀ n, IntervalIntegrable (g_n n) volume t₀ T) ∧
      (∀ n, ∀ t ∈ Set.Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s) ∧
      (∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), g_n n t = w (v_n n t (z_n n t))) ∧
      (∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), |g_n n t| ≤ Mw) := by
  choose g_n hg_int hz_rep using hzn_ac
  have hg_eq : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), g_n n t = w (v_n n t (z_n n t)) :=
    fun n ↦ (IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T (hg_int n) (hz_rep n)).mp
      ((hzn_ode n).mono fun t hode hdt ↦ by rw [← hdt.deriv, hode])
  exact ⟨g_n, hg_int, hz_rep, hg_eq, fun n ↦ (hg_eq n).mono fun _ ht ↦ ht ▸ hw_bd _⟩

end FilippovFatouSandwich

/-! ### Section 2: Filippov and Carathéodory Limit Theorems under Oleĭnik Control -/

section FilippovLimitTheorems

/-- **Filippov trajectory limit theorem under $L^1_{\mathrm{loc}}$ convergence and Oleĭnik
control**: for jump-continuous `v_n n t → v t` in `L^1_loc(ℝ)` with
`HasLowerOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n)` (`δ n → 0`) and continuous monotone
bounded `w`, any pointwise limit `z` of Filippov trajectories `z_n n` solves the limit Filippov
inclusion for `w ∘ v`. -/
theorem filippovSol_of_tendsto_l1_oleinik {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ} {δ : ℕ → ℝ}
    {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_jc : ∀ n, ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasLowerOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_sol : ∀ n, IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v_n n t) x)) (w (leftLimit (v_n n t) x))) t₀ T (z_n n))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  choose g_n hg_int hz_rep hg_mem using hzn_sol
  refine filippovSol_of_inclusion_sandwich ht₀T hMw hw_cont hz_lim hg_int hz_rep
    (fun n ↦ (hg_mem n).mono fun _ ht ↦ abs_le.mpr
      ⟨(abs_le.mp (hw_bd _)).1.trans ht.1, ht.2.trans (abs_le.mp (hw_bd _)).2⟩)
    (fun t ht _ hh ↦ (filippov_avg_lims (hv_jc t ht) (fun n ↦ (hvn_jc n t ht).locallyIntegrable)
      hδ (hl1 t ht) (hz_lim t ht) hh).1)
    (fun t ht ↦ ⟨rightLimit (v t) (z t), leftLimit (v t) (z t),
      tendsto_avg_right_sub_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht),
      tendsto_avg_left_add_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht), Subset.rfl⟩) ?_
  filter_upwards [ae_all_iff.mpr hg_mem] with t ht_mem ht _ hh n
  have hct : 0 ≤ 1 / (c * t) := by positivity [ht₀.trans_le ht.1]
  exact ⟨(hw_mono ((hvn_ol n t ht).avg_sub_le_rightLimit hct hh
      (hvn_jc n t ht).locallyIntegrable ((hvn_jc n t ht).tendsto_rightLimit (z_n n t)))).trans
      (ht_mem n).1,
    (ht_mem n).2.trans (hw_mono ((hvn_ol n t ht).leftLimit_le_avg_add hct hh
      (hvn_jc n t ht).locallyIntegrable ((hvn_jc n t ht).tendsto_leftLimit (z_n n t))))⟩

/-- Bounded-$L^\infty$-state variant of `filippovSol_of_tendsto_l1_oleinik` without requiring `w`
to be globally bounded. -/
theorem filippovSol_of_tendsto_l1_oleinik_bdd {t₀ T c M : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (hc : 0 < c) (hM : 0 ≤ M) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ} {δ : ℕ → ℝ}
    {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_jc : ∀ n, ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_bd : ∀ n, ∀ t ∈ Set.Icc t₀ T, ∀ᵐ x ∂volume, |v_n n t x| ≤ M)
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasLowerOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w)
    (hzn_sol : ∀ n, IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v_n n t) x)) (w (leftLimit (v_n n t) x))) t₀ T (z_n n))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  obtain ⟨hwC_cont, hwC_mono, hMw, _, hwC_bd⟩ := continuous_monotone_clamp hM hw_cont hw_mono
  refine (filippovSol_of_tendsto_l1_oleinik ht₀ ht₀T hc hMw hv_jc hvn_jc hvn_ol hδ hl1
    hwC_cont hwC_mono hwC_bd (fun n ↦ (hzn_sol n).mono_field fun t ht x _ hx_mem ↦ by
      have hlim := (hvn_jc n t ht).abs_limits_le_of_ae_abs_le (hvn_bd n t ht) x
      simpa only [clampMap, clampVel_eq_of_abs_le hlim.2, clampVel_eq_of_abs_le hlim.1] using
        hx_mem) hz_lim).mono_field fun t ht x _ hx_mem ↦ ?_
  have hv_bd := ae_abs_le_of_tendsto_l1 (hv_jc t ht).locallyIntegrable
    (fun n ↦ (hvn_jc n t ht).locallyIntegrable) (fun n ↦ hvn_bd n t ht) (hl1 t ht)
  have hlim := (hv_jc t ht).abs_limits_le_of_ae_abs_le hv_bd x
  simpa only [clampMap, clampVel_eq_of_abs_le hlim.2, clampVel_eq_of_abs_le hlim.1] using hx_mem

/-- Carathéodory ODE variant of `filippovSol_of_tendsto_l1_oleinik` for pointwise
`HasLowerOleinikBound` velocities solving `deriv (z_n n) t = w (v_n n t (z_n n t))` a.e. -/
theorem filippovSol_of_tendsto_l1_oleinik_caratheodory {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ}
    {δ : ℕ → ℝ} {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_loc : ∀ n, ∀ t ∈ Set.Icc t₀ T, LocallyIntegrable (v_n n t) volume)
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasLowerOleinikBound (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_ac : ∀ n, IsAbsolutelyContinuousOn (z_n n) t₀ T)
    (hzn_ode : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), deriv (z_n n) t = w (v_n n t (z_n n t)))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  obtain ⟨g_n, hg_int, hz_rep, hg_eq, hg_bd⟩ := ae_deriv_eq_of_ac_ode ht₀T hw_bd hzn_ac hzn_ode
  refine filippovSol_of_inclusion_sandwich ht₀T hMw hw_cont hz_lim hg_int hz_rep hg_bd
    (fun t ht _ hh ↦ (filippov_avg_lims (hv_jc t ht) (fun n ↦ hvn_loc n t ht)
      hδ (hl1 t ht) (hz_lim t ht) hh).1)
    (fun t ht ↦ ⟨rightLimit (v t) (z t), leftLimit (v t) (z t),
      tendsto_avg_right_sub_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht),
      tendsto_avg_left_add_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht), Subset.rfl⟩) ?_
  filter_upwards [ae_all_iff.mpr hg_eq] with t ht_eq ht _ hh n
  have hct : 0 ≤ 1 / (c * t) := by positivity [ht₀.trans_le ht.1]
  rw [ht_eq n]; exact ⟨hw_mono ((hvn_ol n t ht).avg_sub_le_apply hct hh (hvn_loc n t ht)),
    hw_mono ((hvn_ol n t ht).apply_le_avg_add hct hh (hvn_loc n t ht))⟩

/-- Bounded-state Carathéodory variant of `filippovSol_of_tendsto_l1_oleinik_caratheodory`. -/
theorem filippovSol_of_tendsto_l1_oleinik_caratheodory_bdd {t₀ T c M : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (hc : 0 < c) (hM : 0 ≤ M) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ}
    {δ : ℕ → ℝ} {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_loc : ∀ n, ∀ t ∈ Set.Icc t₀ T, LocallyIntegrable (v_n n t) volume)
    (hvn_bd : ∀ n, ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ, |v_n n t x| ≤ M)
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasLowerOleinikBound (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w)
    (hzn_ac : ∀ n, IsAbsolutelyContinuousOn (z_n n) t₀ T)
    (hzn_ode : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), deriv (z_n n) t = w (v_n n t (z_n n t)))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  obtain ⟨hwC_cont, hwC_mono, hMw, _, hwC_bd⟩ := continuous_monotone_clamp hM hw_cont hw_mono
  refine (filippovSol_of_tendsto_l1_oleinik_caratheodory ht₀ ht₀T hc hMw hv_jc hvn_loc hvn_ol
    hδ hl1 hwC_cont hwC_mono hwC_bd hzn_ac (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hzn_ode n] with t ht hode
      simpa only [clampMap, clampVel_eq_of_abs_le (hvn_bd n t ht (z_n n t))] using hode)
    hz_lim).mono_field fun t ht x _ hx_mem ↦ ?_
  have hv_bd := ae_abs_le_of_tendsto_l1 (hv_jc t ht).locallyIntegrable
    (fun n ↦ hvn_loc n t ht) (fun n ↦ Eventually.of_forall (hvn_bd n t ht)) (hl1 t ht)
  have hlim := (hv_jc t ht).abs_limits_le_of_ae_abs_le hv_bd x
  simpa only [clampMap, clampVel_eq_of_abs_le hlim.2, clampVel_eq_of_abs_le hlim.1] using hx_mem

/-- Concave (upper-Oleĭnik) Filippov trajectory limit theorem with nondecreasing `w`. -/
theorem filippovSol_of_tendsto_l1_upper_oleinik {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ} {δ : ℕ → ℝ}
    {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_jc : ∀ n, ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasUpperOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_sol : ∀ n, IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (leftLimit (v_n n t) x)) (w (rightLimit (v_n n t) x))) t₀ T (z_n n))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (leftLimit (v t) x)) (w (rightLimit (v t) x))) t₀ T z := by
  choose g_n hg_int hz_rep hg_mem using hzn_sol
  refine filippovSol_of_inclusion_sandwich ht₀T hMw hw_cont hz_lim hg_int hz_rep
    (fun n ↦ (hg_mem n).mono fun _ ht ↦ abs_le.mpr
      ⟨(abs_le.mp (hw_bd _)).1.trans ht.1, ht.2.trans (abs_le.mp (hw_bd _)).2⟩)
    (fun t ht _ hh ↦ (filippov_avg_lims (hv_jc t ht) (fun n ↦ (hvn_jc n t ht).locallyIntegrable)
      hδ (hl1 t ht) (hz_lim t ht) hh).2)
    (fun t ht ↦ ⟨leftLimit (v t) (z t), rightLimit (v t) (z t),
      by simpa only [neg_mul, ← sub_eq_add_neg] using
        tendsto_avg_left_add_nhdsGT (-(1 / (c * t))) (z t) (hv_jc t ht),
      by simpa only [neg_mul, sub_neg_eq_add] using
        tendsto_avg_right_sub_nhdsGT (-(1 / (c * t))) (z t) (hv_jc t ht), Subset.rfl⟩) ?_
  filter_upwards [ae_all_iff.mpr hg_mem] with t ht_mem ht _ hh n
  have hct : 0 ≤ 1 / (c * t) := by positivity [ht₀.trans_le ht.1]
  exact ⟨(hw_mono ((hvn_ol n t ht).avg_sub_le_leftLimit hct hh
      (hvn_jc n t ht).locallyIntegrable ((hvn_jc n t ht).tendsto_leftLimit (z_n n t)))).trans
      (ht_mem n).1,
    (ht_mem n).2.trans (hw_mono ((hvn_ol n t ht).rightLimit_le_avg_add hct hh
      (hvn_jc n t ht).locallyIntegrable ((hvn_jc n t ht).tendsto_rightLimit (z_n n t))))⟩

/-- Concave (upper-Oleĭnik) Filippov trajectory limit theorem with antitone `w`. -/
theorem filippovSol_of_tendsto_l1_upper_oleinik_antitone {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ}
    {δ : ℕ → ℝ} {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_jc : ∀ n, ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasUpperOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_anti : Antitone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_sol : ∀ n, IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v_n n t) x)) (w (leftLimit (v_n n t) x))) t₀ T (z_n n))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  have hres := filippovSol_of_tendsto_l1_oleinik
    (v := fun t x ↦ -v t x) (v_n := fun n t x ↦ -v_n n t x)
    (w := fun s ↦ w (-s)) ht₀ ht₀T hc hMw (fun t ht ↦ (hv_jc t ht).neg)
    (fun n t ht ↦ (hvn_jc n t ht).neg) (fun n t ht ↦ (hvn_ol n t ht).neg) hδ
    (fun t ht K hK ↦ (hl1 t ht K hK).congr fun n ↦ by
      rw [← eLpNorm_neg (fun x ↦ v_n n t x - v t x)]; congr 1; ext x
      dsimp only [Pi.neg_apply]; ring)
    (hw_cont.comp continuous_neg) (fun a b hab ↦ hw_anti (neg_le_neg hab))
    (fun s ↦ hw_bd (-s)) (fun n ↦ (hzn_sol n).mono_field fun t ht x _ hx ↦ by
      rwa [(hvn_jc n t ht).rightLimit_neg x, (hvn_jc n t ht).leftLimit_neg x, neg_neg, neg_neg])
    hz_lim
  exact hres.mono_field fun t ht x _ hx ↦ by
    rwa [(hv_jc t ht).rightLimit_neg x, (hv_jc t ht).leftLimit_neg x, neg_neg, neg_neg] at hx

/-- Concave Carathéodory ODE variant under pointwise `HasUpperOleinikBound (1 / (c * t))`. -/
theorem filippovSol_of_tendsto_l1_upper_oleinik_caratheodory {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ}
    {δ : ℕ → ℝ} {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Set.Icc t₀ T, IsJumpContinuous (v t))
    (hvn_loc : ∀ n, ∀ t ∈ Set.Icc t₀ T, LocallyIntegrable (v_n n t) volume)
    (hvn_ol : ∀ n, ∀ t ∈ Set.Icc t₀ T, HasUpperOleinikBound (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Set.Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_ac : ∀ n, IsAbsolutelyContinuousOn (z_n n) t₀ T)
    (hzn_ode : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), deriv (z_n n) t = w (v_n n t (z_n n t)))
    (hz_lim : ∀ t ∈ Set.Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    IsNonautDiffInclusionSolOn
      (fun t x ↦ Set.Icc (w (leftLimit (v t) x)) (w (rightLimit (v t) x))) t₀ T z := by
  obtain ⟨g_n, hg_int, hz_rep, hg_eq, hg_bd⟩ := ae_deriv_eq_of_ac_ode ht₀T hw_bd hzn_ac hzn_ode
  refine filippovSol_of_inclusion_sandwich ht₀T hMw hw_cont hz_lim hg_int hz_rep hg_bd
    (fun t ht _ hh ↦ (filippov_avg_lims (hv_jc t ht) (fun n ↦ hvn_loc n t ht)
      hδ (hl1 t ht) (hz_lim t ht) hh).2)
    (fun t ht ↦ ⟨leftLimit (v t) (z t), rightLimit (v t) (z t),
      by simpa only [neg_mul, ← sub_eq_add_neg] using
        tendsto_avg_left_add_nhdsGT (-(1 / (c * t))) (z t) (hv_jc t ht),
      by simpa only [neg_mul, sub_neg_eq_add] using
        tendsto_avg_right_sub_nhdsGT (-(1 / (c * t))) (z t) (hv_jc t ht), Subset.rfl⟩) ?_
  filter_upwards [ae_all_iff.mpr hg_eq] with t ht_eq ht _ hh n
  have hct : 0 ≤ 1 / (c * t) := by positivity [ht₀.trans_le ht.1]
  rw [ht_eq n]; exact ⟨hw_mono ((hvn_ol n t ht).avg_sub_le_apply hct hh (hvn_loc n t ht)),
    hw_mono ((hvn_ol n t ht).apply_le_avg_add hct hh (hvn_loc n t ht))⟩

end FilippovLimitTheorems

/-! ### Section 3: Dynamic Filippov Limit Witness -/

section Witnesses

/-- Dynamic Filippov limit witness for `filippovSol_of_tendsto_l1_oleinik_bdd` with shifting
jump `v_n n t x = if x < (n + 1)⁻¹ then 1 else -1` converging to `x < 0` on `[1, 2]`. -/
theorem filippovSol_of_tendsto_l1_oleinik_witness :
    let v : ℝ → ℝ → ℝ := fun _ x ↦ if x < 0 then 1 else -1
    let z : ℝ → ℝ := fun _ ↦ 0
    IsNonautDiffInclusionSolOn
        (fun t x ↦ Set.Icc (rightLimit (v t) x) (leftLimit (v t) x)) 1 2 z ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, rightLimit (v t) 0 = -1 ∧ leftLimit (v t) 0 = 1) := by
  intro v z
  let v_n : ℕ → ℝ → ℝ → ℝ := fun n _ x ↦ if x < ((n : ℝ) + 1)⁻¹ then 1 else -1
  let z_n : ℕ → ℝ → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  have hstep_ol : ∀ a : ℝ, HasLowerOleinikBound 0 (fun x ↦ if x < a then (1 : ℝ) else -1) 0 :=
    fun a x₁ x₂ hx ↦ by dsimp only; split_ifs <;> linarith
  have hstep_lim : ∀ a : ℝ, rightLimit (fun x ↦ if x < a then (1 : ℝ) else -1) a = -1 ∧
      leftLimit (fun x ↦ if x < a then (1 : ℝ) else -1) a = 1 := fun a ↦
    ⟨rightLimit_eq_of_tendsto (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
        by dsimp only; rw [ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)])),
      leftLimit_eq_of_tendsto (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
        by dsimp only; rw [ite_eq_left (mem_Iio.mp hy)]))⟩
  have hl1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0) := by
    intro t _ K _
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
    have hr_lim : Tendsto (fun n ↦ ENNReal.ofReal (2 * r n)) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (2 : ℝ))).mul h0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hr_lim
      (fun _ ↦ zero_le) fun n ↦ ?_
    let g : ℝ → ℝ := Set.indicator (Set.Ico 0 (r n)) (fun _ ↦ 2)
    have hg_int : Integrable g volume :=
      (integrableOn_const
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Ico
    have hle_pt : ∀ x, ‖v_n n t x - v t x‖ ≤ ‖g x‖ := fun x ↦ by
      dsimp only [v_n, v, g]
      by_cases hx0 : x < 0
      · rw [ite_eq_left (hx0.trans (hr_pos n)), ite_eq_left hx0,
          Set.indicator_of_notMem (show x ∉ Set.Ico 0 (r n) from fun h ↦ not_le.mpr hx0 h.1)]
        norm_num
      · have hx0' : 0 ≤ x := not_lt.mp hx0
        by_cases hxr : x < r n
        · rw [ite_eq_left hxr, ite_eq_right hx0,
            Set.indicator_of_mem (show x ∈ Set.Ico 0 (r n) from ⟨hx0', hxr⟩)]
          norm_num
        · rw [ite_eq_right hxr, ite_eq_right hx0,
            Set.indicator_of_notMem (show x ∉ Set.Ico 0 (r n) from fun h ↦ hxr h.2)]
          norm_num
    have haesm : AEStronglyMeasurable (fun x ↦ v_n n t x - v t x) volume :=
      ((hstep_ol _).isJumpContinuous.stronglyMeasurable.sub
        (hstep_ol 0).isJumpContinuous.stronglyMeasurable).aestronglyMeasurable
    have heq_g : eLpNorm g 1 volume = ENNReal.ofReal (2 * r n) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      congr 1
      have hpos : ∀ x, ‖g x‖ = g x := fun x ↦ by
        dsimp only [g, Set.indicator]; split_ifs <;> norm_num
      simp_rw [hpos]; dsimp only [g]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (hr_pos n).le), sub_zero]; ring
    exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_mono_ae (p := 1) haesm (ae_of_all _ hle_pt))).trans_eq heq_g
  refine ⟨filippovSol_of_tendsto_l1_oleinik_bdd (v := v) (v_n := v_n) (z_n := z_n) (w := id)
    zero_lt_one (by norm_num) zero_lt_one zero_le_one
    (fun t _ ↦ (hstep_ol 0).isJumpContinuous) (fun n t _ ↦ (hstep_ol _).isJumpContinuous)
    (fun n t _ ↦ Eventually.of_forall fun x ↦ by dsimp only [v_n]; split_ifs <;> norm_num)
    (fun n t ht ↦ ((hstep_ol _).mono (by positivity [ht.1]) le_rfl).hasLowerOleinikBoundAe)
    tendsto_const_nhds hl1 continuous_id monotone_id (fun n ↦ ?_)
    (fun t _ ↦ tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))),
    fun t _ ↦ hstep_lim 0⟩
  refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp [z_n], ?_⟩
  filter_upwards with t
  have hs := hstep_lim (((n : ℝ) + 1)⁻¹)
  dsimp only [z_n, id_eq]; rw [hs.1, hs.2]; exact ⟨by norm_num, by norm_num⟩

end Witnesses

end ConservationLaw
