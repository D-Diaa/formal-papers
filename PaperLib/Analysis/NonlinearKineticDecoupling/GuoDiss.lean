/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoMacroKorn

/-!
# Phase-space dissipation, dual remainder bounds, and PDE energy identities

This module defines the microscopic dissipation functional `phaseDissSq`, bounds it from below
against `phaseNuNormSq` modulo `phaseMacroNormSq`, provides Cauchy-Schwarz remainder bounds for
dual test pairings against `g - guoMacroProj d g` and `guoLinearL d γ b g`, and establishes
differentiation-under-the-integral identities for classical `H^∞` approximate solutions of the
regularized periodic Boltzmann equation.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PhaseDissipation

/-- Coercive dissipation functional matching `coercive_guoLinearL_phasePartialDeriv_torus`
for `β = 0` and `coercive_guoLinearL_phasePartialDeriv` for `|β| ≥ 1`. -/
@[expose] noncomputable def phaseDissSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∑ α ∈ torusMultiIndices d N,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (phasePartialDeriv α 0 h q.1 q.2 -
          guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) +
  (∑ p ∈ phaseMultiIndices d N,
    if 1 ≤ ∑ i, p.2 i then
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
    else 0)

lemma phaseDissSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseDissSq d γ b N h =
      (∑ α ∈ torusMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α 0 h q.1 q.2 -
              guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) +
      (∑ p ∈ phaseMultiIndices d N,
        if 1 ≤ ∑ i, p.2 i then
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
        else 0) := rfl

lemma phaseDissSq_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseDissSq d γ b N h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun q ↦
      mul_nonneg (hν_nn q.2) (sq_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ ?_)
  split_ifs
  · exact integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)
  · exact le_rfl

private lemma integral_nu_sq_le_sub_proj {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {CP : ℝ} (hCP_nn : 0 ≤ CP)
    (hCP_bd : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      guoNuNormSq d γ b (guoMacroProj d g) ≤ CP * ∫ v, (guoMacroProj d g v) ^ 2)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hsm_H : IsPhaseSmooth d 0 H)
    (hf_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) (volume.prod volume))
    (hH_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (H q.1 q.2) ^ 2) (volume.prod volume))
    (hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), guoNuMem d γ b (H x)) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) ≤
      2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
      2 * CP * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (H q.1) q.2) ^ 2) := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  have hP_sm : StronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoMacroProj d (H q.1) q.2) := by
    have hterm : ∀ j : Fin (d + 2), StronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (∫ w, H q.1 w * guoBasis d j w) * guoBasis d j q.2) := fun j ↦ by
      have hm0 : StronglyMeasurable
          (Function.uncurry (fun x w ↦ H x w * guoBasis d j w)) :=
        (hsm_H.continuous.stronglyMeasurable).mul
          ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
      have hfst : StronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ∫ w, H q.1 w * guoBasis d j w) :=
        hm0.integral_prod_right'.comp_measurable measurable_fst
      exact hfst.mul ((measurable_guoBasis d j).stronglyMeasurable.comp_measurable measurable_snd)
    have hP_eq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoMacroProj d (H q.1) q.2) =
        ∑ j : Fin (d + 2),
          fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (∫ w, H q.1 w * guoBasis d j w) * guoBasis d j q.2 := by
      ext q; rw [Finset.sum_apply]; rfl
    rw [hP_eq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ hterm j
  have hnu_sm : StronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2) :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁
      b).continuous.measurable.stronglyMeasurable).comp_measurable measurable_snd
  have hrem_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) :=
    (hnu_sm.mul ((hsm_H.continuous.stronglyMeasurable.sub hP_sm).pow 2)).aestronglyMeasurable
  have hP_nu_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) :=
    (hnu_sm.mul (hP_sm.pow 2)).aestronglyMeasurable
  have hP_sq_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) :=
    (hP_sm.pow 2).aestronglyMeasurable
  have hae_P_le : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ (guoMacroProj d (H x) v) ^ 2) volume ∧
      (∫ v, (guoMacroProj d (H x) v) ^ 2) ≤ ∫ v, (H x v) ^ 2 := by
    filter_upwards [hae_nu] with x hx
    have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb (H x)
    have hP_l2 : Integrable (fun v ↦ (guoMacroProj d (H x) v) ^ 2) volume :=
      hP_nu.mem_l2 hd hγ₀ hγ₁ hb
    have hH_l2_x : Integrable (fun v ↦ (H x v) ^ 2) volume := hx.mem_l2 hd hγ₀ hγ₁ hb
    have hsub_l2 : Integrable (fun v ↦ (H x v - guoMacroProj d (H x) v) ^ 2) volume :=
      (hx.sub hd hγ₀ hγ₁ hb hP_nu).mem_l2 hd hγ₀ hγ₁ hb
    have hcross_int :
        Integrable (fun v ↦ (H x v - guoMacroProj d (H x) v) * guoMacroProj d (H x) v) volume :=
      integrable_mul_of_sq_integrable (hx.1.sub hP_nu.1) hP_nu.1 hsub_l2 hP_l2
    have hbasis_int : ∀ j : Fin (d + 2), Integrable (fun v ↦ H x v * guoBasis d j v) volume :=
      fun j ↦ integrable_mul_of_sq_integrable hx.1
        (measurable_guoBasis d j).aestronglyMeasurable hH_l2_x
        ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb j).mem_l2 hd hγ₀ hγ₁ hb)
    have hcross0 :
        (∫ v, (H x v - guoMacroProj d (H x) v) * guoMacroProj d (H x) v) = 0 :=
      integral_sub_guoMacroProj_mul_guoMacroProj hd hbasis_int
    have h12_int :
        Integrable (fun v ↦ (H x v - guoMacroProj d (H x) v) ^ 2 +
          (guoMacroProj d (H x) v) ^ 2) volume :=
      hsub_l2.add hP_l2
    have hpyth : (∫ v, (H x v) ^ 2) =
        (∫ v, (H x v - guoMacroProj d (H x) v) ^ 2) +
          ∫ v, (guoMacroProj d (H x) v) ^ 2 := by
      have hid : (fun v ↦ (H x v) ^ 2) = fun v ↦
          ((H x v - guoMacroProj d (H x) v) ^ 2 + (guoMacroProj d (H x) v) ^ 2) +
            2 * ((H x v - guoMacroProj d (H x) v) * guoMacroProj d (H x) v) := by
        ext v; ring
      rw [hid, integral_add h12_int (hcross_int.const_mul 2),
        integral_add hsub_l2 hP_l2, integral_const_mul, hcross0, mul_zero, add_zero]
    exact ⟨hP_l2, by
      linarith [integral_nonneg (μ := volume) fun v ↦
        sq_nonneg (H x v - guoMacroProj d (H x) v)]⟩
  have hP_sq_int : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hP_sq_aem]
    refine ⟨hae_P_le.mono fun x hx ↦ hx.1, ?_⟩
    refine (hH_l2.integral_prod_left).mono' hP_sq_aem.norm.integral_prod_right' ?_
    filter_upwards [hae_P_le] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc (∫ v, ‖(guoMacroProj d (H x) v) ^ 2‖)
        = ∫ v, (guoMacroProj d (H x) v) ^ 2 :=
          integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      _ ≤ ∫ v, (H x v) ^ 2 := hx.2
  have hae_P_nu_le : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ guoCollisionFreq d γ b v * (guoMacroProj d (H x) v) ^ 2) volume ∧
      (∫ v, ‖guoCollisionFreq d γ b v * (guoMacroProj d (H x) v) ^ 2‖) ≤
        CP * ∫ v, (H x v) ^ 2 := by
    filter_upwards [hae_P_le] with x hx
    have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb (H x)
    refine ⟨hP_nu.2, ?_⟩
    have hnorm_eq :
        (∫ v, ‖guoCollisionFreq d γ b v * (guoMacroProj d (H x) v) ^ 2‖) =
        guoNuNormSq d γ b (guoMacroProj d (H x)) := by
      rw [guoNuNormSq_def]
      exact integral_congr_ae (.of_forall fun v ↦
        Real.norm_of_nonneg (mul_nonneg (hν_nn v) (sq_nonneg _)))
    rw [hnorm_eq]
    exact (hCP_bd (H x)).trans (mul_le_mul_of_nonneg_left hx.2 hCP_nn)
  have hP_nu_int : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hP_nu_aem]
    refine ⟨hae_P_nu_le.mono fun x hx ↦ hx.1, ?_⟩
    refine (hH_l2.integral_prod_left.const_mul CP).mono'
      hP_nu_aem.norm.integral_prod_right' ?_
    filter_upwards [hae_P_nu_le] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hx.2
  have hrem_int : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2)
      (volume.prod volume) := by
    refine ((hf_int.const_mul 2).add (hP_nu_int.const_mul 2)).mono' hrem_aem
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
    have hsq : (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2 ≤
        2 * (H q.1 q.2) ^ 2 + 2 * (guoMacroProj d (H q.1) q.2) ^ 2 := by
      nlinarith [sq_nonneg (H q.1 q.2 + guoMacroProj d (H q.1) q.2)]
    dsimp only [Pi.add_apply]
    calc guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2
        ≤ guoCollisionFreq d γ b q.2 *
            (2 * (H q.1 q.2) ^ 2 + 2 * (guoMacroProj d (H q.1) q.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hν_nn q.2)
      _ = 2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) := by ring
  have hf_le :
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) ≤
      2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
      2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2 := by
    have hmaj_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
          2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2))
        (volume.prod volume) :=
      (hrem_int.const_mul 2).add (hP_nu_int.const_mul 2)
    have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2 ≤
          2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) := fun q ↦ by
      have hsq : (H q.1 q.2) ^ 2 ≤
          2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2 +
            2 * (guoMacroProj d (H q.1) q.2) ^ 2 := by
        nlinarith [sq_nonneg (H q.1 q.2 - 2 * guoMacroProj d (H q.1) q.2)]
      calc guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2
          ≤ guoCollisionFreq d γ b q.2 *
              (2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2 +
                2 * (guoMacroProj d (H q.1) q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hν_nn q.2)
        _ = 2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
              2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) := by ring
    have hmono :
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) ≤
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) := by
      rw [Measure.volume_eq_prod]
      exact integral_mono hf_int hmaj_int hpt
    have hadd : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2)) =
        2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (H q.1 q.2 - guoMacroProj d (H q.1) q.2) ^ 2) +
          2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2 := by
      rw [Measure.volume_eq_prod, integral_add (hrem_int.const_mul 2) (hP_nu_int.const_mul 2),
        integral_const_mul, integral_const_mul]
    exact hmono.trans_eq hadd
  have hP_nu_le :
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) ≤
      CP * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (H q.1) q.2) ^ 2 := by
    have h1 := integral_prod (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoMacroProj d (H q.1) q.2) ^ 2) hP_nu_int
    have h2 := integral_prod (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoMacroProj d (H q.1) q.2) ^ 2) hP_sq_int
    rw [Measure.volume_eq_prod, h1, h2, ← integral_const_mul]
    refine integral_mono hP_nu_int.integral_prod_left
      (hP_sq_int.integral_prod_left.const_mul CP) fun x ↦ ?_
    exact hCP_bd (H x)
  linarith

private lemma phaseNuNormSq_alpha_zero_le {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {CP : ℝ} (hCP_nn : 0 ≤ CP)
    (hCP_bd : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      guoNuNormSq d γ b (guoMacroProj d g) ≤ CP * ∫ v, (guoMacroProj d g v) ^ 2)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h) (hh_nu : HasPhaseNuNorm d γ b N h)
    {α : Fin d → ℕ} (hα : α ∈ torusMultiIndices d N) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α 0 h q.1 q.2) ^ 2) ≤
      2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv α 0 h q.1 q.2 -
            guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) +
      2 * CP * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) := by
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ N := by
    simpa using mem_torusMultiIndices.mp hα
  have hsm_ord :
      (0 + ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i : WithTop ℕ∞) ≤ (N : ℕ) := by
    exact_mod_cast (by simpa using hα_ord : 0 + ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ N)
  exact integral_nu_sq_le_sub_proj hd hγ₀ hγ₁ hb hCP_nn hCP_bd (phasePartialDeriv α 0 h)
    (IsPhaseSmooth.phasePartialDeriv_smooth α 0 (hh_sm.of_le hsm_ord))
    (hh_nu (α, 0) (mem_phaseMultiIndices.mpr hα_ord))
    (hh_nu.integrable_sq hd hγ₀ hγ₁ hb hh_sm hα_ord)
    (hh_nu.ae_guoNuMem hh_sm hα_ord)

lemma phaseNuNormSq_le_phaseDissSq_add_phaseMacroNormSq {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ CP : ℝ, 0 ≤ CP ∧
      ∀ {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d N h → HasPhaseNuNorm d γ b N h →
        phaseNuNormSq d γ b N h ≤
          2 * phaseDissSq d γ b N h + 2 * CP * phaseMacroNormSq d N h := by
  obtain ⟨CP, hCP_nn, hCP_bd⟩ := guoNuNormSq_guoMacroProj_le_sq hd hγ₀ hγ₁ hb
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  refine ⟨CP, hCP_nn, fun {h} hh_sm hh_nu ↦ ?_⟩
  let f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsplit : phaseNuNormSq d γ b N h =
      (∑ p ∈ phaseMultiIndices d N, if ∑ i, p.2 i = 0 then f p else 0) +
      (∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0) := by
    rw [phaseNuNormSq_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ∑ i, p.2 i = 0
    · simp [hp, f]
    · have _hp' : 1 ≤ ∑ i, p.2 i := Nat.one_le_iff_ne_zero.mpr hp
      simp [hp, f]
  have hβ0_sum : (∑ p ∈ phaseMultiIndices d N, if ∑ i, p.2 i = 0 then f p else 0) =
      ∑ α ∈ torusMultiIndices d N, f (α, 0) := by
    have hfilt : (∑ p ∈ phaseMultiIndices d N, if ∑ i, p.2 i = 0 then f p else 0) =
        ∑ p ∈ (phaseMultiIndices d N).filter (fun p ↦ ∑ i, p.2 i = 0), f p := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_phaseMultiIndices] at hp
      exact mem_torusMultiIndices.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hp1_z : p₁.2 = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hp₁.2 i (Finset.mem_univ i)
      have hp2_z : p₂.2 = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hp₂.2 i (Finset.mem_univ i)
      exact Prod.ext heq (hp1_z.trans hp2_z.symm)
    · intro α hα
      refine ⟨(α, 0), ?_, rfl⟩
      rw [Finset.mem_filter, mem_phaseMultiIndices]
      refine ⟨?_, by simp⟩
      simpa using mem_torusMultiIndices.mp hα
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hp_z : p.2 = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hp.2 i (Finset.mem_univ i)
      exact congrArg f (Prod.ext rfl hp_z)
  have hsum_α : ∑ α ∈ torusMultiIndices d N, f (α, 0) ≤
      2 * (∑ α ∈ torusMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α 0 h q.1 q.2 -
              guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) +
      2 * CP * phaseMacroNormSq d N h := by
    rw [phaseMacroNormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α hα ↦
      phaseNuNormSq_alpha_zero_le hd hγ₀ hγ₁ hb hCP_nn hCP_bd hh_sm hh_nu hα
  have hsum_β : (∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0) ≤
      2 * (∑ p ∈ phaseMultiIndices d N,
        if 1 ≤ ∑ i, p.2 i then
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
        else 0) := by
    have hnn : 0 ≤ ∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0 := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      split_ifs
      · exact integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)
      · exact le_rfl
    have hle : (∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0) ≤
        2 * (∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0) := by
      linarith
    exact hle
  rw [hsplit, hβ0_sum, phaseDissSq_def]
  calc (∑ α ∈ torusMultiIndices d N, f (α, 0)) +
        (∑ p ∈ phaseMultiIndices d N, if 1 ≤ ∑ i, p.2 i then f p else 0)
      ≤ (2 * (∑ α ∈ torusMultiIndices d N,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv α 0 h q.1 q.2 -
                guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2) +
          2 * CP * phaseMacroNormSq d N h) +
        2 * (∑ p ∈ phaseMultiIndices d N,
          if 1 ≤ ∑ i, p.2 i then
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
          else 0) := add_le_add hsum_α hsum_β
    _ = _ := by ring

end PhaseDissipation

section DualRemainderBounds

lemma abs_integral_coord_mul_sub_guoMacroProj_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v)
    (k : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b g →
        Integrable (fun w ↦ w k * (g w - guoMacroProj d g w) * ζ w) volume ∧
        |∫ w, w k * (g w - guoMacroProj d g w) * ζ w| ≤
          K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w)) := by
  obtain ⟨ν₀, _, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hζ_k_meas :
      AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦ w k * ζ w) volume :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hζ_meas
  have hζ_k_l2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (w k * ζ w) ^ 2) volume := by
    have hC_nn : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hbd 0)) (qM_pos 0)
    have hbase : Integrable
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (2 * C ^ 2) * ((1 + ‖w‖ ^ 2) * qM d w))
        volume := by
      simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * C ^ 2)
    refine hbase.mono' (hζ_k_meas.pow 2) (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hwk : (w k) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by
      have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      have hwk_sq : (w k) ^ 2 ≤ ‖w‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    have hζsq : (ζ w) ^ 2 ≤ C ^ 2 * qM d w := by
      rw [← sq_abs]
      calc |ζ w| ^ 2 ≤ (C * qM d w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd w) 2
        _ = C ^ 2 * (qM d w * qM d w) := by ring
        _ ≤ C ^ 2 * (1 * qM d w) := by
          gcongr
          · exact (qM_pos w).le
          · exact qM_le_one w
        _ = C ^ 2 * qM d w := by ring
    calc (w k) ^ 2 * (ζ w) ^ 2
        ≤ (2 * (1 + ‖w‖ ^ 2)) * (C ^ 2 * qM d w) :=
          mul_le_mul hwk hζsq (sq_nonneg _) (by positivity)
      _ = (2 * C ^ 2) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
  let K : ℝ := Real.sqrt (ν₀⁻¹ * ∫ w, (w k * ζ w) ^ 2)
  refine ⟨K, Real.sqrt_nonneg _, fun {g} hg ↦ ?_⟩
  have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb g
  have hrem_nu : guoNuMem d γ b (fun w ↦ g w - guoMacroProj d g w) :=
    hg.sub hd hγ₀ hγ₁ hb hP_nu
  have hrem_l2 : Integrable (fun w ↦ (g w - guoMacroProj d g w) ^ 2) volume :=
    hrem_nu.mem_l2 hd hγ₀ hγ₁ hb
  have hint_prod : Integrable (fun w ↦ (g w - guoMacroProj d g w) * (w k * ζ w)) volume :=
    integrable_mul_of_sq_integrable hrem_nu.1 hζ_k_meas hrem_l2 hζ_k_l2
  have hint_rew : Integrable (fun w ↦ w k * (g w - guoMacroProj d g w) * ζ w) volume :=
    hint_prod.congr (.of_forall fun w ↦ by ring)
  refine ⟨hint_rew, ?_⟩
  have heq_int : (∫ w, w k * (g w - guoMacroProj d g w) * ζ w) =
      ∫ w, (g w - guoMacroProj d g w) * (w k * ζ w) :=
    integral_congr_ae (.of_forall fun w ↦ by ring)
  rw [heq_int]
  have hcs := integral_sq_mul_le hrem_l2 hζ_k_l2 hint_prod
  have hν_le : (∫ w, (g w - guoMacroProj d g w) ^ 2) ≤
      ν₀⁻¹ * guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w) := by
    rw [guoNuNormSq_def, ← integral_const_mul]
    refine integral_mono hrem_l2 (hrem_nu.2.const_mul _) fun w ↦ ?_
    have hlow : ν₀ ≤ guoCollisionFreq d γ b w := by
      have hp : 1 ≤ (1 + ‖w‖) ^ γ :=
        Real.one_le_rpow (by linarith [norm_nonneg w]) hγ₀
      calc ν₀ = ν₀ * 1 := (mul_one _).symm
        _ ≤ ν₀ * (1 + ‖w‖) ^ γ := mul_le_mul_of_nonneg_left hp hν₀.le
        _ ≤ guoCollisionFreq d γ b w := (hν_bd w).1
    have hmul := mul_le_mul_of_nonneg_right hlow (sq_nonneg (g w - guoMacroProj d g w))
    calc (g w - guoMacroProj d g w) ^ 2
        = ν₀⁻¹ * (ν₀ * (g w - guoMacroProj d g w) ^ 2) := by field_simp [hν₀.ne']
      _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b w * (g w - guoMacroProj d g w) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hν₀.le)
  have hgnn := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (fun w ↦ g w - guoMacroProj d g w)
  have hζnn : 0 ≤ ∫ w, (w k * ζ w) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_le : (∫ w, (g w - guoMacroProj d g w) * (w k * ζ w)) ^ 2 ≤
      (K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w))) ^ 2 := by
    calc (∫ w, (g w - guoMacroProj d g w) * (w k * ζ w)) ^ 2
        ≤ (∫ w, (g w - guoMacroProj d g w) ^ 2) * ∫ w, (w k * ζ w) ^ 2 := hcs
      _ ≤ (ν₀⁻¹ * guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w)) *
            ∫ w, (w k * ζ w) ^ 2 := mul_le_mul_of_nonneg_right hν_le hζnn
      _ = (K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν₀.le) hζnn),
            Real.sq_sqrt hgnn]; ring
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  calc Real.sqrt ((∫ w, (g w - guoMacroProj d g w) * (w k * ζ w)) ^ 2)
      ≤ Real.sqrt
          ((K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w))) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w)) :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma abs_integral_guoLinearL_mul_sub_proj_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b g →
        Integrable (fun w ↦ guoLinearL d γ b g w * ζ w) volume ∧
        |∫ w, guoLinearL d γ b g w * ζ w| ≤
          K * Real.sqrt (guoNuNormSq d γ b (fun w ↦ g w - guoMacroProj d g w)) := by
  obtain ⟨CL, hCL_nn, hL⟩ := abs_integral_guoLinearL_mul_le hd hγ₀ hγ₁ hb
  have hζ_nu : guoNuMem d γ b ζ := guoNuMem_of_le_qM hd hγ₀ hγ₁ hb hζ_meas hbd
  refine ⟨CL * Real.sqrt (guoNuNormSq d γ b ζ),
    mul_nonneg hCL_nn (Real.sqrt_nonneg _), fun {g} hg ↦ ?_⟩
  have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb g
  have hrem_nu : guoNuMem d γ b (fun w ↦ g w - guoMacroProj d g w) :=
    hg.sub hd hγ₀ hγ₁ hb hP_nu
  obtain ⟨hint_rem, hle_rem⟩ := hL hrem_nu hζ_nu
  have hLg_ae : guoLinearL d γ b g =ᵐ[volume]
      guoLinearL d γ b (fun w ↦ g w - guoMacroProj d g w) := by
    have hsplit : g = (fun w ↦ g w - guoMacroProj d g w) + guoMacroProj d g := by
      ext w; simp
    have hadd := guoLinearL_add_ae hd hγ₀ hγ₁ hb hrem_nu hP_nu
    have hproj := guoLinearL_guoMacroProj_ae_zero hd hγ₀ hγ₁ hb g
    filter_upwards [hadd, hproj] with w hw_add hw_proj
    change guoLinearL d γ b g w = guoLinearL d γ b (fun u ↦ g u - guoMacroProj d g u) w
    conv_lhs => rw [hsplit]
    have hproj_eq : guoLinearL d γ b (guoMacroProj d g) w = 0 := hw_proj
    linarith
  have hint_g : Integrable (fun w ↦ guoLinearL d γ b g w * ζ w) volume :=
    hint_rem.congr (hLg_ae.symm.mono fun w hw ↦ by dsimp only; rw [hw])
  have heq_int : (∫ w, guoLinearL d γ b g w * ζ w) =
      ∫ w, guoLinearL d γ b (fun u ↦ g u - guoMacroProj d g u) w * ζ w :=
    integral_congr_ae (hLg_ae.mono fun w hw ↦ by dsimp only; rw [hw])
  refine ⟨hint_g, ?_⟩
  rw [heq_int]
  calc |∫ w, guoLinearL d γ b (fun u ↦ g u - guoMacroProj d g u) w * ζ w|
      ≤ CL * Real.sqrt (guoNuNormSq d γ b (fun u ↦ g u - guoMacroProj d g u)) *
          Real.sqrt (guoNuNormSq d γ b ζ) := hle_rem
    _ = (CL * Real.sqrt (guoNuNormSq d γ b ζ)) *
          Real.sqrt (guoNuNormSq d γ b (fun u ↦ g u - guoMacroProj d g u)) := by ring

end DualRemainderBounds

section PdeSolutionAndEnergyIds

/-- Right-hand side $-v \cdot \nabla_x H - L H + \Gamma_\theta(H, H)$ of the regularized
periodic Boltzmann perturbation PDE. -/
@[expose] noncomputable def guoPdeRhs (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(transportOp H x v) - guoLinearL d γ b (H x) v +
    guoGammaWith d γ b θ (H x) (H x) v

@[simp]
lemma guoPdeRhs_apply (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoPdeRhs d γ b θ H x v =
      -(transportOp H x v) - guoLinearL d γ b (H x) v +
        guoGammaWith d γ b θ (H x) (H x) v := rfl

/-- Regular `H^∞` classical solution predicate on `[0, T]` for
$\partial_t h + v \cdot \nabla_x h + L h = \Gamma_\theta(h, h)$, equipped with quadratic velocity
moments and uniform $L^2(\mathbb{R}^d)$ dominating envelopes on `[0, T]` for differentiating
energy and macroscopic integrals under the integral sign. -/
structure IsGuoApproxPdeSolOn (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  smooth : ∀ t ∈ Set.Icc (0 : ℝ) T, IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) (h t)
  enorm_fin : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h t) < ⊤
  vel_moment : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖ ^ 2) * (phasePartialDeriv α β (h t) q.1 q.2) ^ 2) (volume.prod volume)
  deriv_and_dom : ∀ α β : Fin d → ℕ,
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h s) x v)
        (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) x v) (Set.Icc (0 : ℝ) T) t) ∧
    ∃ M : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable (fun v ↦ (M v) ^ 2) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v,
        |phasePartialDeriv α β (h s) x v| ≤ M v ∧
        |phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v| ≤ M v

lemma IsGuoApproxPdeSolOn.hasPhaseBoundedDerivs {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : ℕ) :
    HasPhaseBoundedDerivs d k (h t) :=
  hasPhaseBoundedDerivs_of_infty (hs.smooth t ht) (hs.enorm_fin t ht) k

lemma IsGuoApproxPdeSolOn.integrable_sq {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (α β : Fin d → ℕ) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β (h t) q.1 q.2) ^ 2) (volume.prod volume) := by
  have hmom := hs.vel_moment t ht α β
  have hsm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv α β (h t) q.1 q.2) ^ 2) (volume.prod volume) :=
    ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
      ((hs.smooth t ht).of_infty)).continuous.pow 2).aestronglyMeasurable
  refine hmom.mono' hsm (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ‖q.2‖, sq_nonneg (phasePartialDeriv α β (h t) q.1 q.2)]

lemma IsGuoApproxPdeSolOn.hasPhaseNuNorm {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : ℕ) :
    HasPhaseNuNorm d γ b m (h t) := by
  obtain ⟨ν₀, ν₁, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁ : 0 ≤ ν₁ := by
    have h0 := hbd 0
    have hr : (0 : ℝ) ≤ (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ γ := by positivity
    nlinarith
  intro p hp
  have hmom := hs.vel_moment t ht p.1 p.2
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hp_sm : Continuous (Function.uncurry (phasePartialDeriv p.1 p.2 (h t))) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      ((hs.smooth t ht).of_infty)).continuous
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    ((hν_cont.comp continuous_snd).mul (hp_sm.pow 2)).aestronglyMeasurable
  refine (hmom.const_mul (2 * ν₁)).mono' hm (.of_forall fun q ↦ ?_)
  have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 :=
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1
  rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
  have h1 : guoCollisionFreq d γ b q.2 ≤ ν₁ * (1 + ‖q.2‖) := by
    have hr : (1 + ‖q.2‖) ^ γ ≤ (1 + ‖q.2‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg q.2]) hγ₁
    rw [Real.rpow_one] at hr
    exact (hbd q.2).2.trans (mul_le_mul_of_nonneg_left hr hν₁)
  have h2 : 1 + ‖q.2‖ ≤ 2 * (1 + ‖q.2‖ ^ 2) := by nlinarith [sq_nonneg (‖q.2‖ - 1)]
  calc guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2
      ≤ (ν₁ * (2 * (1 + ‖q.2‖ ^ 2))) * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hν₁)) (sq_nonneg _)
    _ = 2 * ν₁ * ((1 + ‖q.2‖ ^ 2) * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) := by ring

lemma IsGuoApproxPdeSolOn.integrable_coord_mul_sq {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (α β : Fin d → ℕ) (k : Fin d) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.2 k * phasePartialDeriv α β (h t) q.1 q.2) ^ 2) (volume.prod volume) := by
  have hmom := hs.vel_moment t ht α β
  have hp_sm : Continuous (Function.uncurry (phasePartialDeriv α β (h t))) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
      ((hs.smooth t ht).of_infty)).continuous
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.2 k * phasePartialDeriv α β (h t) q.1 q.2) ^ 2) (volume.prod volume) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).mul
      hp_sm).pow 2 |>.aestronglyMeasurable
  refine hmom.mono' hm (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  have hk : (q.2 k) ^ 2 ≤ ‖q.2‖ ^ 2 := by
    have h1 := PiLp.norm_apply_le q.2 k
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (phasePartialDeriv α β (h t) q.1 q.2)]

lemma IsGuoApproxPdeSolOn.integrable_phasePartialDeriv_guoPdeRhs_sq {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    (hRhs_sm : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) (guoPdeRhs d γ b θ (h t)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (α β : Fin d → ℕ) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) q.1 q.2) ^ 2)
      (volume.prod volume) := by
  obtain ⟨_, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom α β
  have hp_sm :
      Continuous (Function.uncurry (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)))) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
      ((hRhs_sm t ht).of_infty)).continuous
  have hM_prod : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (M q.2) ^ 2)
      (volume.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod hM_l2).congr (.of_forall fun q ↦ one_mul _)
  refine hM_prod.mono' (hp_sm.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd t ht q.1 q.2).2 2

lemma hasDerivWithinAt_integral_of_dominated_icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℝ} {F F' : ℝ → Ω → ℝ}
    (hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F s) μ)
    (hF_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (F s) μ)
    (hF'_meas : ∀ t ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F' t) μ)
    (hderiv : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ F u ω) (F' s ω) (Set.Icc (0 : ℝ) T) s)
    (bound : Ω → ℝ) (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖F' s ω‖ ≤ bound ω)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (F' t) μ ∧
    HasDerivWithinAt (fun s ↦ ∫ ω, F s ω ∂μ)
      (∫ ω, F' t ω ∂μ) (Set.Icc (0 : ℝ) T) t := by
  have hF'_int : Integrable (F' t) μ :=
    hbound_int.mono' (hF'_meas t ht) (hbound.mono fun ω hω ↦ hω t ht)
  refine ⟨hF'_int, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Icc (0 : ℝ) T \ {t}] t
  have hsl_meas : ∀ᶠ s in l,
      AEStronglyMeasurable (fun ω ↦ slope (fun u ↦ F u ω) t s) μ := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    change AEStronglyMeasurable (fun ω ↦ (s - t)⁻¹ • (F s ω - F t ω)) μ
    exact ((hF_meas s hs.1).sub (hF_meas t ht)).const_smul ((s - t)⁻¹ : ℝ)
  have hsl_bd : ∀ᶠ s in l, ∀ᵐ ω ∂μ,
      ‖slope (fun u ↦ F u ω) t s‖ ≤ bound ω := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    filter_upwards [hderiv, hbound] with ω hωd hωb
    have hne : s - t ≠ 0 := sub_ne_zero.mpr (fun hst ↦ hs.2 hst)
    have hnorm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hωd hωb ht hs.1
    change ‖(s - t)⁻¹ • (F s ω - F t ω)‖ ≤ bound ω
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc |s - t|⁻¹ * ‖F s ω - F t ω‖
        ≤ |s - t|⁻¹ * (bound ω * ‖s - t‖) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg _))
      _ = bound ω := by
          rw [Real.norm_eq_abs]
          field_simp [abs_ne_zero.mpr hne]
  have hsl_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun s ↦ slope (fun u ↦ F u ω) t s) l (𝓝 (F' t ω)) := by
    filter_upwards [hderiv] with ω hωd
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hωd t ht)
  have htend := tendsto_integral_filter_of_dominated_convergence bound
    hsl_meas hsl_bd hbound_int hsl_lim
  refine htend.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  have _hint_sub : Integrable (fun ω ↦ F s ω - F t ω) μ := (hF_int s hs.1).sub (hF_int t ht)
  change ∫ ω, (s - t)⁻¹ • (F s ω - F t ω) ∂μ =
    (s - t)⁻¹ • (∫ ω, F s ω ∂μ - ∫ ω, F t ω ∂μ)
  rw [integral_smul, integral_sub (hF_int s hs.1) (hF_int t ht)]

lemma isPhaseSmooth_guoPdeRhs {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (k : ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d (k + 1 : ℕ) H) (hh_bdd : HasPhaseBoundedDerivs d (2 * k) H) :
    IsPhaseSmooth d (k : ℕ) (guoPdeRhs d γ b θ H) := by
  have h1 : IsPhaseSmooth d (k : ℕ) (transportOp H) := hh_sm.transportOp_smooth
  have h2 : IsPhaseSmooth d (k : ℕ) (fun x v ↦ guoLinearL d γ b (H x) v) :=
    isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb k hh_bdd
  have h3 : IsPhaseSmooth d (k : ℕ) (fun x v ↦ guoGammaWith d γ b θ (H x) (H x) v) :=
    isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd k hh_bdd hh_bdd
  have heq : guoPdeRhs d γ b θ H =
      ((-1 : ℝ) • transportOp H) - (fun x v ↦ guoLinearL d γ b (H x) v) +
        (fun x v ↦ guoGammaWith d γ b θ (H x) (H x) v) := by
    ext x v; simp [guoPdeRhs]
  rw [heq]
  exact ((h1.smul (-1)).sub h2).add h3

lemma phasePartialDeriv_guoPdeRhs_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (α β : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hh_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H) :
    phasePartialDeriv α β (guoPdeRhs d γ b θ H) = fun x v ↦
      -(phasePartialDeriv α β (transportOp H) x v) -
        phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v +
        phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) x v := by
  let k : ℕ := ∑ i, α i + ∑ i, β i
  have h1 : IsPhaseSmooth d (k : ℕ) (transportOp H) :=
    (hh_sm.of_infty).transportOp_smooth
  have h2 : IsPhaseSmooth d (k : ℕ) (fun x v ↦ guoLinearL d γ b (H x) v) :=
    isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb k (hh_bdd (2 * k))
  have h3 : IsPhaseSmooth d (k : ℕ) (fun x v ↦ guoGammaWith d γ b θ (H x) (H x) v) :=
    isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd k (hh_bdd (2 * k)) (hh_bdd (2 * k))
  have heq : guoPdeRhs d γ b θ H =
      ((-1 : ℝ) • transportOp H) - (fun x v ↦ guoLinearL d γ b (H x) v) +
        (fun x v ↦ guoGammaWith d γ b θ (H x) (H x) v) := by
    ext x v; simp [guoPdeRhs]
  rw [heq, phasePartialDeriv_add α β ((h1.smul (-1)).sub h2) h3,
    phasePartialDeriv_sub α β (h1.smul (-1)) h2,
    phasePartialDeriv_const_mul (-1) α β (transportOp H)]
  ext x v
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma hasDerivWithinAt_integral_phasePartialDeriv_sq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (α β : Fin d → ℕ) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * phasePartialDeriv α β (h t) q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) q.1 q.2) (volume.prod volume) ∧
    HasDerivWithinAt
      (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β (h s) q.1 q.2) ^ 2)
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        2 * phasePartialDeriv α β (h t) q.1 q.2 *
          phasePartialDeriv α β (guoPdeRhs d γ b θ (h t)) q.1 q.2)
      (Set.Icc (0 : ℝ) T) t := by
  obtain ⟨hderiv_pt, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom α β
  let k : ℕ := ∑ i, α i + ∑ i, β i
  let F : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s q ↦ (phasePartialDeriv α β (h s) q.1 q.2) ^ 2
  let F' : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s q ↦ 2 * phasePartialDeriv α β (h s) q.1 q.2 *
      phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (F s) (volume.prod volume) :=
    fun s hss ↦ hs.integrable_sq hss α β
  have hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F s) (volume.prod volume) :=
    fun s hss ↦ (hF_int s hss).aestronglyMeasurable
  have hF'_meas :
      ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F' s) (volume.prod volume) := by
    intro s hss
    have hh_c : Continuous (Function.uncurry (phasePartialDeriv α β (h s))) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
        ((hs.smooth s hss).of_infty)).continuous
    have hrhs_sm : IsPhaseSmooth d (k : ℕ) (guoPdeRhs d γ b θ (h s)) :=
      isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd k
        ((hs.smooth s hss).of_infty) (hs.hasPhaseBoundedDerivs hss (2 * k))
    have hrhs_c :
        Continuous (Function.uncurry (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)))) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
        (hrhs_sm.of_le (by
          exact_mod_cast (by simp [k] : 0 + ∑ i, α i + ∑ i, β i ≤ k)))).continuous
    exact (((continuous_const.mul hh_c).mul hrhs_c)).aestronglyMeasurable
  have hderiv : ∀ᵐ q ∂(volume.prod volume), ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ F u q) (F' s q) (Set.Icc (0 : ℝ) T) s := by
    refine .of_forall fun q s hss ↦ ?_
    have hmul : HasDerivWithinAt
        (fun u ↦ phasePartialDeriv α β (h u) q.1 q.2 *
          phasePartialDeriv α β (h u) q.1 q.2)
        (F' s q) (Set.Icc (0 : ℝ) T) s := by
      refine ((hderiv_pt s hss q.1 q.2).mul (hderiv_pt s hss q.1 q.2)).congr_deriv ?_
      dsimp only [F']; ring
    exact hmul.congr_of_eventuallyEq
      (.of_forall fun u ↦ by dsimp only [F]; rw [sq])
      (by dsimp only [F]; rw [sq])
  have hbound_int : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ 2 * (M q.2) ^ 2)
      (volume.prod volume) :=
    (((integrable_const (1 : ℝ)).mul_prod hM_l2).congr
      (.of_forall fun q ↦ one_mul _)).const_mul 2
  have hbound : ∀ᵐ q ∂(volume.prod volume), ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖F' s q‖ ≤ 2 * (M q.2) ^ 2 := by
    refine .of_forall fun q s hss ↦ ?_
    have hq := hM_bd s hss q.1 q.2
    rw [Real.norm_eq_abs, show F' s q =
        2 * (phasePartialDeriv α β (h s) q.1 q.2 *
          phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2) by ring,
      abs_mul, abs_of_nonneg zero_le_two, abs_mul]
    have hMnn : 0 ≤ M q.2 := (abs_nonneg _).trans hq.1
    nlinarith [abs_nonneg (phasePartialDeriv α β (h s) q.1 q.2),
      abs_nonneg (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) q.1 q.2)]
  exact hasDerivWithinAt_integral_of_dominated_icc hF_meas hF_int hF'_meas hderiv
    _ hbound_int hbound ht

lemma integral_phasePartialDeriv_sq_deriv_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (α β : Fin d → ℕ) :
    HasDerivWithinAt
      (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β (h s) q.1 q.2) ^ 2)
      (2 * (-(∑ i : Fin d, (β i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (α + Pi.single i 1)
              (fun k ↦ if k = i then β k - 1 else β k) (h t) q.1 q.2 *
              phasePartialDeriv α β (h t) q.1 q.2)
        - (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (h t y) w) q.1 q.2 *
              phasePartialDeriv α β (h t) q.1 q.2)
        + (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              phasePartialDeriv α β (h t) q.1 q.2)))
      (Set.Icc (0 : ℝ) T) t := by
  obtain ⟨_, hderiv⟩ := hasDerivWithinAt_integral_phasePartialDeriv_sq
    hd hγ₀ hγ₁ hb hθ_m hθ_bd hs ht α β
  let H := h t
  let Hαβ := phasePartialDeriv α β H
  let M_ord : ℕ := max (∑ i, α i + ∑ i, β i) (d + 2)
  have hH_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H := hs.smooth t ht
  have hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤ := hs.enorm_fin t ht
  have hH_nu : HasPhaseNuNorm d γ b M_ord H := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht M_ord
  have hHαβ_sm : IsPhaseSmooth d 1 Hαβ :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hH_sm.of_infty)
  have hHαβ_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Hαβ q.1 q.2) ^ 2) (volume.prod volume) := hs.integrable_sq ht α β
  have hHαβ_meas : AEStronglyMeasurable (Function.uncurry Hαβ) (volume.prod volume) :=
    hHαβ_sm.continuous.aestronglyMeasurable
  have hT_coord : ∀ i : Fin d, Integrable
      (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 i * (Hαβ p.1 p.2 * torusDeriv i Hαβ p.1 p.2)) (volume.prod volume) := by
    intro i
    have htd_eq : torusDeriv i Hαβ = phasePartialDeriv (α + Pi.single i 1) β H :=
      (phasePartialDeriv_add_single_left α β i (hH_sm.of_infty)).symm
    have htd_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (torusDeriv i Hαβ q.1 q.2) ^ 2) (volume.prod volume) := by
      rw [htd_eq]; exact hs.integrable_sq ht (α + Pi.single i 1) β
    have htd_m :
        AEStronglyMeasurable (Function.uncurry (torusDeriv i Hαβ)) (volume.prod volume) :=
      (hHαβ_sm.torusDeriv_smooth i).continuous.aestronglyMeasurable
    have hvi_l2 := hs.integrable_coord_mul_sq ht α β i
    have hvi_m : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.2 i * Hαβ q.1 q.2)
        (volume.prod volume) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).mul
        hHαβ_sm.continuous).aestronglyMeasurable
    exact (integrable_mul_of_sq_integrable hvi_m htd_m hvi_l2 htd_l2).congr
      (.of_forall fun p ↦ mul_assoc _ _ _)
  have hT_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2) (volume.prod volume) := by
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2) =
        fun q ↦ ∑ i : Fin d, q.2 i * (Hαβ q.1 q.2 * torusDeriv i Hαβ q.1 q.2) := by
      ext q; rw [transportOp_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact integrable_finset_sum_macro Finset.univ fun i _ ↦ hT_coord i
  have hT_zero : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2) = 0 :=
    integral_transportOp_mul_self_eq_zero hHαβ_sm hT_coord
  have hC_int : ∀ i : Fin d, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
          (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2)
      (volume.prod volume) := by
    intro i
    let β' : Fin d → ℕ := fun k ↦ if k = i then β k - 1 else β k
    have hm1 : AEStronglyMeasurable
        (Function.uncurry (phasePartialDeriv (α + Pi.single i 1) β' H)) (volume.prod volume) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) (α + Pi.single i 1) β'
        (hH_sm.of_infty)).continuous.aestronglyMeasurable
    have hl2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv (α + Pi.single i 1) β' H q.1 q.2) ^ 2) (volume.prod volume) :=
      hs.integrable_sq ht (α + Pi.single i 1) β'
    exact ((integrable_mul_of_sq_integrable hm1 hHαβ_meas hl2 hHαβ_l2).const_mul
        (β i : ℝ)).congr (.of_forall fun q ↦ (mul_assoc _ _ _).symm)
  have hL_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * Hαβ q.1 q.2)
      (volume.prod volume) :=
    integrable_phasePartialDeriv_guoLinearL_mul hd hγ₀ hγ₁ hb α β M_ord
      (le_max_left _ _) hH_sm hH_fin hH_nu
  have hG_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
        Hαβ q.1 q.2) (volume.prod volume) := by
    obtain ⟨_, _, hG⟩ :=
      exists_phase_guoGammaWith_H_N_const hd (le_max_right _ _) hγ₀ hγ₁ hb
    exact (hG hθ_m hθ_bd hH_sm hH_fin hH_nu hH_sm hH_fin hH_nu
      (hH_sm.of_infty) hH_nu).1 (α, β) (mem_phaseMultiIndices.mpr (le_max_left _ _))
  have hrhs_eq := phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd α β
    hH_sm (fun k ↦ hs.hasPhaseBoundedDerivs ht k)
  have htr_eq := phasePartialDeriv_transportOp α β (hH_sm.of_infty)
  have hint_eq :
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        2 * Hαβ q.1 q.2 * phasePartialDeriv α β (guoPdeRhs d γ b θ H) q.1 q.2) =
      2 * (-(∑ i : Fin d, (β i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (α + Pi.single i 1)
              (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2)
        - (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * Hαβ q.1 q.2)
        + (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
              Hαβ q.1 q.2)) := by
    have hpt : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * Hαβ q.1 q.2 * phasePartialDeriv α β (guoPdeRhs d γ b θ H) q.1 q.2) =
        fun q ↦ (2 : ℝ) * (-(transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2) +
          (-(∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
              (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2)) -
          phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * Hαβ q.1 q.2 +
          phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
            Hαβ q.1 q.2) := by
      ext q
      rw [hrhs_eq]
      dsimp only
      rw [htr_eq]
      have hsum : (∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) * Hαβ q.1 q.2 =
          ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2 :=
        Finset.sum_mul _ _ _
      have hsum2 :
          Hαβ q.1 q.2 * (∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) =
          ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2 := by
        rw [mul_comm, hsum]
      linarith [show 2 * Hαβ q.1 q.2 * (-(transportOp (phasePartialDeriv α β H) q.1 q.2 +
          ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) -
          phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 +
          phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2) =
        (2 : ℝ) * (-(transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2) -
          (Hαβ q.1 q.2 * ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) -
          phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * Hαβ q.1 q.2 +
          phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
            Hαβ q.1 q.2) by ring]
    rw [hpt, integral_const_mul]
    let fT : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ transportOp Hαβ q.1 q.2 * Hαβ q.1 q.2
    let fC : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
        (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2
    let fL : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦
        phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) q.1 q.2 * Hαβ q.1 q.2
    let fG : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
        Hαβ q.1 q.2
    have hC_sum : Integrable fC (volume.prod volume) :=
      integrable_finset_sum_macro Finset.univ fun i _ ↦ hC_int i
    have h12 : (∫ q, -fT q + -fC q - fL q + fG q) =
        (∫ q, -fT q) + (∫ q, -fC q) - (∫ q, fL q) + ∫ q, fG q := by
      have h1 : (∫ q, (-fT q + -fC q - fL q) + fG q) =
          (∫ q, -fT q + -fC q - fL q) + ∫ q, fG q :=
        integral_add ((hT_int.neg.add hC_sum.neg).sub hL_int) hG_int
      have h2 : (∫ q, (-fT q + -fC q) - fL q) =
          (∫ q, -fT q + -fC q) - ∫ q, fL q :=
        integral_sub (hT_int.neg.add hC_sum.neg) hL_int
      have h3 : (∫ q, -fT q + -fC q) = (∫ q, -fT q) + ∫ q, -fC q :=
        integral_add hT_int.neg hC_sum.neg
      rw [h1, h2, h3]
    have hC_int_eq : (∫ q, fC q) =
        ∑ i : Fin d, (β i : ℝ) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv (α + Pi.single i 1)
              (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2 := by
      change (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
          (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2) = _
      rw [Measure.volume_eq_prod, integral_finset_sum_macro
        (f := fun (i : Fin d) (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2 * Hαβ q.1 q.2)
        Finset.univ fun i _ ↦ hC_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul (β i : ℝ)]
      refine integral_congr_ae (.of_forall
        fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ by
          dsimp only; exact mul_assoc _ _ _)
    change 2 * (∫ q, -fT q + -fC q - fL q + fG q) = _
    rw [h12, integral_neg, integral_neg]
    have hT0 : (∫ q, fT q) = 0 := hT_zero
    rw [hT0, neg_zero, zero_add, hC_int_eq]
  exact hderiv.congr_deriv hint_eq

end PdeSolutionAndEnergyIds

end MeasureTheory
