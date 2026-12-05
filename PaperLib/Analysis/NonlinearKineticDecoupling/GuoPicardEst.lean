/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoOpTame

/-!
# Picard Estimates in Weighted Phase-Space Norms

Establishes velocity-derivative-weighted $H^m$, $\nu$-dissipation, and $\nu^{-1}$-dissipation
norms (`wPhaseNormSq`, `wPhaseNuNormSq`, `wPhaseNuInvNormSq`) together with comparison and
addition bounds, uniform-on-$[0, 1]$ weighted phase-space bounds for `guoS`
(`exists_guoS_wPhase_bounds`), and preservation of `IsDuhamelForcing` under `guoDuhamel`
(`isDuhamelForcing_guoDuhamel`).
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PicardWeightedEst

variable {d : ℕ}

/-- Velocity-derivative-weighted squared phase-space Sobolev norm of order `m` with weight `w`. -/
noncomputable def wPhaseNormSq (d : ℕ) (w : ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2

/-- Velocity-derivative-weighted squared $\nu$-dissipation norm of order `m` with weight `w`. -/
noncomputable def wPhaseNuNormSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (w : ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2

/-- Velocity-derivative-weighted squared `ν⁻¹`-dissipation norm of order `m` with weight `w`. -/
noncomputable def wPhaseNuInvNormSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (w : ℝ) (m : ℕ)
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 F q.1 q.2) ^ 2

@[simp]
lemma wPhaseNormSq_def (d : ℕ) (w : ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNormSq d w m H =
      ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := rfl

@[simp]
lemma wPhaseNuNormSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (w : ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNuNormSq d γ b w m H =
      ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := rfl

@[simp]
lemma wPhaseNuInvNormSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (w : ℝ) (m : ℕ)
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNuInvNormSq d γ b w m F =
      ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 F q.1 q.2) ^ 2 := rfl

private lemma guoCollisionFreq_pos_pe (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

lemma wPhaseNormSq_nonneg {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ wPhaseNormSq d w m H :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hw _)
    (integral_nonneg fun _ ↦ sq_nonneg _)

lemma wPhaseNuNormSq_nonneg (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ wPhaseNuNormSq d γ b w m H :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hw _)
    (integral_nonneg fun q ↦ mul_nonneg
      (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _))

lemma wPhaseNuInvNormSq_nonneg (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ wPhaseNuInvNormSq d γ b w m F :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hw _)
    (integral_nonneg fun q ↦ mul_nonneg
      (inv_nonneg.mpr (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb q.2).le) (sq_nonneg _))

lemma wPhaseNormSq_le_phaseNormSq {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNormSq d w m H ≤ phaseNormSq d m H := by
  rw [wPhaseNormSq, phaseNormSq_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) (pow_le_one₀ hw₀ hw₁)

lemma pow_mul_phaseNormSq_le_wPhaseNormSq {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    w ^ m * phaseNormSq d m H ≤ wPhaseNormSq d w m H := by
  rw [wPhaseNormSq, phaseNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hord : ∑ i, p.2 i ≤ m := by
    have := mem_phaseMultiIndices.mp hp
    omega
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hw₀ with rfl | hw_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∑ i, p.2 i = 0 := by omega
      simp [h0]
    · rw [zero_pow hm.ne']; exact pow_nonneg le_rfl _
  · exact pow_le_pow_of_le_one hw₀ hw₁ hord

lemma wPhaseNuNormSq_le_phaseNuNormSq (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNuNormSq d γ b w m H ≤ phaseNuNormSq d γ b m H := by
  rw [wPhaseNuNormSq, phaseNuNormSq_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact mul_le_of_le_one_left
    (integral_nonneg fun q ↦
      mul_nonneg (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _))
    (pow_le_one₀ hw₀ hw₁)

lemma pow_mul_phaseNuNormSq_le_wPhaseNuNormSq (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw₀ : 0 ≤ w)
    (hw₁ : w ≤ 1) (m : ℕ) (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    w ^ m * phaseNuNormSq d γ b m H ≤ wPhaseNuNormSq d γ b w m H := by
  rw [wPhaseNuNormSq, phaseNuNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hord : ∑ i, p.2 i ≤ m := by
    have := mem_phaseMultiIndices.mp hp
    omega
  refine mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun q ↦
      mul_nonneg (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _))
  rcases eq_or_lt_of_le hw₀ with rfl | _
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∑ i, p.2 i = 0 := by omega
      simp [h0]
    · rw [zero_pow hm.ne']; exact pow_nonneg le_rfl _
  · exact pow_le_pow_of_le_one hw₀ hw₁ hord

private lemma weighted_add_sq_le
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_nn : ∀ v, 0 ≤ ρ v)
    (hρ_cont : Continuous ρ) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_i : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2) (volume.prod volume))
    (hH_i : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) :
    (∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ρ q.2 * (phasePartialDeriv p.1 p.2 (fun x v ↦ G x v + H x v) q.1 q.2) ^ 2) ≤
      2 * (∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2) +
      2 * (∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hord := mem_phaseMultiIndices.mp hp
  have hG_p : IsPhaseSmooth d (0 + ∑ i, p.1 i + ∑ i, p.2 i : ℕ) G :=
    hG_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ m))
  have hH_p : IsPhaseSmooth d (0 + ∑ i, p.1 i + ∑ i, p.2 i : ℕ) H :=
    hH_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ m))
  have hadd : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      phasePartialDeriv p.1 p.2 (fun x v ↦ G x v + H x v) q.1 q.2 =
        phasePartialDeriv p.1 p.2 G q.1 q.2 + phasePartialDeriv p.1 p.2 H q.1 q.2 := fun q ↦
    congrFun (congrFun (phasePartialDeriv_add p.1 p.2
      (hG_sm.of_le (by exact_mod_cast hord)) (hH_sm.of_le (by exact_mod_cast hord))) q.1) q.2
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ρ q.2 * (phasePartialDeriv p.1 p.2 (fun x v ↦ G x v + H x v) q.1 q.2) ^ 2) =
      fun q ↦ ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2 +
        phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := by
    ext q; rw [hadd q]
  have hGi := hG_i p hp
  have hHi := hH_i p hp
  have hMaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 +
        ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)) (volume.prod volume) :=
    (hGi.add hHi).const_mul 2
  have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2 +
          phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 ≤
        2 * (ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 +
          ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) := fun q ↦ by
    have hρ := hρ_nn q.2
    have hsq : (phasePartialDeriv p.1 p.2 G q.1 q.2 +
          phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 ≤
        2 * ((phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 +
          (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) := by
      nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 G q.1 q.2 -
        phasePartialDeriv p.1 p.2 H q.1 q.2)]
    nlinarith
  have hAem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2 +
          phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) := by
    have hc1 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2 hG_p).continuous
    have hc2 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2 hH_p).continuous
    exact ((hρ_cont.comp continuous_snd).mul ((hc1.add hc2).pow 2)).aestronglyMeasurable
  have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2 +
        phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) :=
    hMaj.mono' hAem (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn q.2) (sq_nonneg _))]
      exact hle q)
  rw [heq]
  calc w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ρ q.2 *
        (phasePartialDeriv p.1 p.2 G q.1 q.2 + phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
      ≤ w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 +
            ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_mono hInt hMaj hle) (pow_nonneg hw _)
    _ = 2 * (w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ρ q.2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2) +
        2 * (w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ρ q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) := by
        rw [← Measure.volume_eq_prod] at hGi hHi
        rw [integral_const_mul, integral_add hGi hHi]; ring

lemma wPhaseNormSq_add_le {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2) (volume.prod volume))
    (hH_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) :
    wPhaseNormSq d w m (fun x v ↦ G x v + H x v) ≤
      2 * wPhaseNormSq d w m G + 2 * wPhaseNormSq d w m H := by
  simpa only [wPhaseNormSq, one_mul] using
    weighted_add_sq_le (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) continuous_const
      hw m hG_sm hH_sm (by simpa only [one_mul] using hG_l2)
      (by simpa only [one_mul] using hH_l2)

lemma wPhaseNuNormSq_add_le (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_nu : HasPhaseNuNorm d γ b m G) (hH_nu : HasPhaseNuNorm d γ b m H) :
    wPhaseNuNormSq d γ b w m (fun x v ↦ G x v + H x v) ≤
      2 * wPhaseNuNormSq d γ b w m G + 2 * wPhaseNuNormSq d γ b w m H := by
  simpa only [wPhaseNuNormSq] using
    weighted_add_sq_le (fun v ↦ (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb v).le)
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous hw m hG_sm hH_sm hG_nu hH_nu

lemma wPhaseNuInvNormSq_add_le (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_i : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2)
        (volume.prod volume))
    (hH_i : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
        (volume.prod volume)) :
    wPhaseNuInvNormSq d γ b w m (fun x v ↦ G x v + H x v) ≤
      2 * wPhaseNuInvNormSq d γ b w m G + 2 * wPhaseNuInvNormSq d γ b w m H := by
  simpa only [wPhaseNuInvNormSq] using
    weighted_add_sq_le (fun v ↦ inv_nonneg.mpr (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb v).le)
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        fun v ↦ (guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb v).ne')
      hw m hG_sm hH_sm hG_i hH_i

end PicardWeightedEst

section PicardGuoSBounds

variable {d : ℕ}

private lemma sq_add_list_sum_le (a : ℝ) (L : List ℝ) :
    (a + L.sum) ^ 2 ≤ (1 + (L.length : ℝ)) * (a ^ 2 + (L.map fun x ↦ x ^ 2).sum) := by
  have hsq : ∀ M : List ℝ, M.sum ^ 2 ≤ (M.length : ℝ) * (M.map fun x ↦ x ^ 2).sum := by
    intro M
    induction M with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
      rcases eq_or_ne xs.length 0 with h0 | hne
      · have hxs : xs = [] := List.length_eq_zero_iff.mp h0
        simp [hxs]
      · have hpos : (0 : ℝ) < xs.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        have hsr : Real.sqrt xs.length ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hq : 0 ≤ (Real.sqrt xs.length * x - xs.sum / Real.sqrt xs.length) ^ 2 :=
          sq_nonneg _
        rw [sub_sq, mul_pow, Real.sq_sqrt hpos.le, div_pow, Real.sq_sqrt hpos.le] at hq
        have hm : 2 * (Real.sqrt xs.length * x) * (xs.sum / Real.sqrt xs.length) =
            2 * (x * xs.sum) := by field_simp [hsr]
        rw [hm] at hq
        have hdiv : xs.sum ^ 2 / (xs.length : ℝ) ≤ (xs.map fun y ↦ y ^ 2).sum := by
          rw [div_le_iff₀ hpos, mul_comm]; exact ih
        nlinarith
  simpa [List.sum_cons, List.length_cons, List.map_cons, add_comm] using hsq (a :: L)

private lemma integrable_list_map_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (f : ι → α → ℝ)
    (hf : ∀ q ∈ L, Integrable (f q) μ) :
    Integrable (fun x ↦ (L.map fun q ↦ f q x).sum) μ := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_zero _ _ _
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf q (List.mem_cons_self ..)).add (ih fun q' hq' ↦ hf q' (List.mem_cons_of_mem _ hq'))

private lemma integral_list_map_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (f : ι → α → ℝ)
    (hf : ∀ q ∈ L, Integrable (f q) μ) :
    (∫ x, (L.map fun q ↦ f q x).sum ∂μ) = (L.map fun q ↦ ∫ x, f q x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hq := hf q (List.mem_cons_self ..)
    have hqs := integrable_list_map_sum qs f fun q' hq' ↦ hf q' (List.mem_cons_of_mem _ hq')
    rw [integral_add hq hqs, ih fun q' hq' ↦ hf q' (List.mem_cons_of_mem _ hq')]

private lemma intervalIntegral_list_map_sum {a b : ℝ} {ι : Type*}
    (L : List ι) (f : ι → ℝ → ℝ)
    (hf : ∀ q ∈ L, IntervalIntegrable (f q) volume a b) :
    (∫ t in a..b, (L.map fun q ↦ f q t).sum) = (L.map fun q ↦ ∫ t in a..b, f q t).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hqs : IntervalIntegrable (fun t ↦ (qs.map fun r ↦ f r t).sum) volume a b := by
      clear ih
      induction qs with
      | nil => simp [intervalIntegrable_const]
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons]
        exact (hf r (List.mem_cons_of_mem _ (List.mem_cons_self ..))).add
          (ihr fun u hu ↦ hf u (by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')))
    rw [intervalIntegral.integral_add (hf q (List.mem_cons_self ..)) hqs,
      ih fun q' hq' ↦ hf q' (List.mem_cons_of_mem _ hq')]

private lemma integral_time_nu_exp_mul_phase_le (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ} (hT : 0 ≤ T)
    {ψ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ψ q.1 q.2) ^ 2) (volume.prod volume))
    (hψ_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (ψ q.1 q.2) ^ 2) (volume.prod volume)) :
    IntervalIntegrable (fun τ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * Real.exp (-τ * guoCollisionFreq d γ b q.2) *
          (ψ q.1 q.2) ^ 2) volume 0 T ∧
    (∫ τ in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * Real.exp (-τ * guoCollisionFreq d γ b q.2) *
        (ψ q.1 q.2) ^ 2) ≤
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (ψ q.1 q.2) ^ 2 := by
  let ν := guoCollisionFreq d γ b
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb
  have hν_cont : Continuous ν := (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let G : ℝ → (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun τ q ↦
    ν q.2 * Real.exp (-τ * ν q.2) * (ψ q.1 q.2) ^ 2
  have hG_cont_τ : ∀ q, Continuous (fun τ ↦ G τ q) := fun q ↦
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).mul
      continuous_const
  have hG_aem : ∀ τ, AEStronglyMeasurable (G τ) (volume.prod volume) := fun τ ↦
    (((hν_cont.comp continuous_snd).mul
      (Real.continuous_exp.comp ((continuous_const (y := -τ)).mul
        (hν_cont.comp continuous_snd)))).aestronglyMeasurable).mul
      ((hψ_l2.aestronglyMeasurable).congr (.of_forall fun _ ↦ rfl))
  have hG_dom : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ᵐ q ∂(volume.prod volume),
      ‖G τ q‖ ≤ ν q.2 * (ψ q.1 q.2) ^ 2 := fun τ hτ ↦ .of_forall fun q ↦ by
    have hnn : 0 ≤ G τ q := mul_nonneg (mul_nonneg (hν_pos q.2).le (Real.exp_pos _).le)
      (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hex : Real.exp (-τ * ν q.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, (hν_pos q.2).le])
    calc ν q.2 * Real.exp (-τ * ν q.2) * (ψ q.1 q.2) ^ 2
        ≤ ν q.2 * 1 * (ψ q.1 q.2) ^ 2 := by gcongr; exact (hν_pos q.2).le
      _ = ν q.2 * (ψ q.1 q.2) ^ 2 := by ring
  have hτ_cont : ContinuousOn (fun τ ↦ ∫ q, G τ q ∂(volume.prod volume))
      (Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun q ↦ ν q.2 * (ψ q.1 q.2) ^ 2)
      (fun τ ↦ hG_aem τ.1) (fun τ ↦ hG_dom τ.1 τ.2) hψ_nu
      (.of_forall fun q ↦ (hG_cont_τ q).comp continuous_subtype_val)
  have hii : IntervalIntegrable (fun τ ↦ ∫ q, G τ q) volume 0 T := by
    simpa only [Measure.volume_eq_prod] using hτ_cont.intervalIntegrable_of_Icc hT
  refine ⟨hii, ?_⟩
  have hprod_aem : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          ν p.2.2 * Real.exp (-p.1 * ν p.2.2))
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) :=
      ((hν_cont.comp continuous_snd.snd).mul
        (Real.continuous_exp.comp
          (continuous_fst.neg.mul (hν_cont.comp continuous_snd.snd)))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (ψ p.2.1 p.2.2) ^ 2) ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) :=
      hψ_l2.aestronglyMeasurable.comp_snd
    exact h1.mul h2
  have hdom_int : Integrable
      (fun p : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ν p.2.2 * (ψ p.2.1 p.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) :=
    ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod hψ_nu).congr
      (.of_forall fun p ↦ one_mul _)
  have hprod_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
    refine hdom_int.mono' hprod_aem ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have hnn : 0 ≤ G p.1 p.2 := mul_nonneg (mul_nonneg (hν_pos p.2.2).le (Real.exp_pos _).le)
      (sq_nonneg _)
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hnn]
    have hτ₀ : 0 ≤ p.1 := hp.1.le
    have hex : Real.exp (-p.1 * ν p.2.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(hν_pos p.2.2).le])
    calc ν p.2.2 * Real.exp (-p.1 * ν p.2.2) * (ψ p.2.1 p.2.2) ^ 2
        ≤ ν p.2.2 * 1 * (ψ p.2.1 p.2.2) ^ 2 := by gcongr; exact (hν_pos p.2.2).le
      _ = ν p.2.2 * (ψ p.2.1 p.2.2) ^ 2 := by ring
  rw [intervalIntegral.integral_of_le hT, Measure.volume_eq_prod,
    integral_integral_swap hprod_int]
  have hinner : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ τ in Set.Ioc 0 T, G τ q) ≤ (ψ q.1 q.2) ^ 2 := fun q ↦ by
    have heq : (∫ τ in Set.Ioc 0 T, G τ q) =
        (ν q.2 * (ψ q.1 q.2) ^ 2) * ∫ τ in (0 : ℝ)..T, Real.exp (-ν q.2 * τ) := by
      rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      dsimp only [G]; ring_nf
    rw [heq]
    have hexp_le : (∫ τ in (0 : ℝ)..T, Real.exp (-ν q.2 * τ)) ≤ 1 / ν q.2 := by
      simpa using intervalIntegral_exp_neg_sub_left_le (hν_pos q.2) hT
    calc (ν q.2 * (ψ q.1 q.2) ^ 2) * ∫ τ in (0 : ℝ)..T, Real.exp (-ν q.2 * τ)
        ≤ (ν q.2 * (ψ q.1 q.2) ^ 2) * (1 / ν q.2) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hν_pos q.2).le (sq_nonneg _))
      _ = (ψ q.1 q.2) ^ 2 := by field_simp [(hν_pos q.2).ne']
  have hint_lhs : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∫ τ in Set.Ioc 0 T, Function.uncurry G (τ, q)) (volume.prod volume) :=
    hprod_int.integral_prod_right
  simpa only [Function.uncurry_apply_pair, Measure.volume_eq_prod] using
    integral_mono hint_lhs hψ_l2 hinner

private lemma single_deriv_guoS_wPhase_bounds (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ phaseMultiIndices d m) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧
      ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ → (∀ k : ℕ, phaseSobolevENorm k φ < ⊤) →
        HasPhaseNuNorm d γ b m φ →
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2)
            (volume.prod volume) ∧
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2)
            (volume.prod volume) ∧
          w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2 ≤
            Cp * wPhaseNormSq d w m φ) ∧
        ∀ {T : ℝ}, 0 ≤ T → T ≤ 1 →
          IntervalIntegrable (fun τ ↦
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2) volume 0 T ∧
          w ^ (∑ i, p.2 i) * ∫ τ in (0 : ℝ)..T,
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 *
                (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2 ≤
            Cp * wPhaseNormSq d w m φ := by
  obtain ⟨LT, hLT_prop, hLT_eq⟩ := phasePartialDeriv_guoS_split (d := d) hγ₀ hγ₁ b p.1 p.2
  have hC_q : ∀ q : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 ≤ τ → ∀ v,
        |velOnlyMultiDeriv q (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          C * Real.exp (-(τ * guoCollisionFreq d γ b v) / 2) := fun q ↦
    exists_velOnlyMultiDeriv_exp_neg_mul_nu_exp_half hd hγ₀ hγ₁ hb q
  choose Cq hCq_nn hCq_bd using hC_q
  let sumC : ℝ := (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum
  let Cp : ℝ := max 1 ((1 + (LT.length : ℝ)) * (1 + sumC))
  refine ⟨Cp, le_max_left _ _, fun {w} hw₀ hw₁ {φ} hφ_sm hφ_fin hφ_nu ↦ ?_⟩
  have hord := mem_phaseMultiIndices.mp hp
  let ν := guoCollisionFreq d γ b
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos_pe hd hγ₀ hγ₁ hb
  have hν_cont : Continuous ν := (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hφ_l2 : ∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv α' β' φ q.1 q.2) ^ 2) (volume.prod volume) := fun α' β' ho ↦
    integrable_sq_phasePartialDeriv_of_enorm hφ_sm.of_infty (hφ_fin m) ho
  have hφ_nu' : ∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2 * (phasePartialDeriv α' β' φ q.1 q.2) ^ 2) (volume.prod volume) :=
    fun α' β' ho ↦ hφ_nu (α', β') (mem_phaseMultiIndices.mpr ho)
  have hpt_bd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
        (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x v) ^ 2 ≤
          (1 + (LT.length : ℝ)) *
            (Real.exp (-τ * ν v) * (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x v) ^ 2 +
              (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * Real.exp (-τ * ν v) *
                (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x v) ^ 2).sum) := by
    intro τ hτ₀ hτ₁ x v
    rw [hLT_eq τ hφ_sm x v]
    have hsq := sq_add_list_sum_le
      (Real.exp (-τ * ν v) * phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x v)
      (LT.map fun q ↦ q.2.2.2.2 * τ ^ q.2.1 *
        velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-τ * ν w)) v *
        phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x v)
    rw [List.length_map, List.map_map] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · have hexp_le : (Real.exp (-τ * ν v)) ^ 2 ≤ Real.exp (-τ * ν v) := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [(hν_pos v).le])) (Real.exp_pos _).le).trans_eq
          (one_mul _)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
    · refine List.sum_le_sum fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      have hτ_pow : τ ^ q.2.1 ≤ 1 := pow_le_one₀ hτ₀ hτ₁
      have hvel := hCq_bd q.1 hτ₀ v
      have hprod_abs : |q.2.2.2.2 * τ ^ q.2.1 *
            velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-τ * ν w)) v| ≤
          |q.2.2.2.2| * (Cq q.1 * Real.exp (-(τ * ν v) / 2)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hτ₀ _)]
        calc |q.2.2.2.2| * τ ^ q.2.1 *
              |velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-τ * ν w)) v|
            ≤ |q.2.2.2.2| * 1 * (Cq q.1 * Real.exp (-(τ * ν v) / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hτ_pow (abs_nonneg _)) hvel (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = _ := by ring
      have hsq_c : (q.2.2.2.2 * τ ^ q.2.1 *
            velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-τ * ν w)) v) ^ 2 ≤
          (q.2.2.2.2 * Cq q.1) ^ 2 * Real.exp (-τ * ν v) := by
        rw [← sq_abs (q.2.2.2.2 * τ ^ q.2.1 * _)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hprod_abs 2
        have hexp2 : (Real.exp (-(τ * ν v) / 2)) ^ 2 = Real.exp (-τ * ν v) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, sq_abs, hexp2]; ring
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)).trans_eq (by ring)
  have hτ_res : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2) (volume.prod volume) ∧
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν q.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2)
        (volume.prod volume) ∧
      w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2 ≤
        Cp * wPhaseNormSq d w m φ := by
    intro τ hτ₀ hτ₁
    have hsm_τ := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      ((isPhaseSmooth_guoS hγ₀ hγ₁ b τ hφ_sm).of_infty)).continuous
    have hl2_sh : ∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phaseShiftFlow τ (phasePartialDeriv α' β' φ) q.1 q.2) ^ 2) (volume.prod volume) :=
      fun α' β' ho ↦ (integrable_phaseShiftFlow_iff (d := d) τ
        (F := fun y w' ↦ (phasePartialDeriv α' β' φ y w') ^ 2)).mpr (hφ_l2 α' β' ho)
    have hnu_sh : ∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ν q.2 * (phaseShiftFlow τ (phasePartialDeriv α' β' φ) q.1 q.2) ^ 2)
          (volume.prod volume) :=
      fun α' β' ho ↦ (integrable_velWeight_phaseShiftFlow_iff (d := d) τ
        (w := ν) (F := fun y w' ↦ (phasePartialDeriv α' β' φ y w') ^ 2)).mpr
        (hφ_nu' α' β' ho)
    have hL_l2 : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + (LT.length : ℝ)) * ((phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2)))
        (volume.prod volume) := by
      refine ((hl2_sh p.1 p.2 hord).add (integrable_list_map_sum LT _ fun q hq ↦ ?_)).const_mul _
      exact (hl2_sh q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _
    have hL_nu : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + (LT.length : ℝ)) *
          (ν x.2 * (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (ν x.2 * (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2))))
        (volume.prod volume) := by
      refine ((hnu_sh p.1 p.2 hord).add (integrable_list_map_sum LT _ fun q hq ↦ ?_)).const_mul _
      exact (hnu_sh q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _
    have hpt_l2 : ∀ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2 ≤
        (1 + (LT.length : ℝ)) * ((phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2)) := by
      intro x
      refine (hpt_bd τ hτ₀ hτ₁ x.1 x.2).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        (by positivity))
      · have hex : Real.exp (-τ * ν x.2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(hν_pos x.2).le])
        exact mul_le_of_le_one_left (sq_nonneg _) hex
      · refine List.sum_le_sum fun q _ ↦ ?_
        have hex : Real.exp (-τ * ν x.2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(hν_pos x.2).le])
        have h1 : (q.2.2.2.2 * Cq q.1) ^ 2 * Real.exp (-τ * ν x.2) ≤
            (q.2.2.2.2 * Cq q.1) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hex
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hpt_nu : ∀ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν x.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          (ν x.2 * (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (ν x.2 * (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2))) :=
      fun x ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hpt_l2 x) (hν_pos x.2).le
        refine h1.trans_eq ?_
        rw [mul_left_comm (ν x.2) (1 + (LT.length : ℝ)), mul_add]
        congr 2; rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q _ ↦ by ring)
    have hI_l2 : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2) (volume.prod volume) :=
      hL_l2.mono' (hsm_τ.pow 2).aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_l2 x)
    have hI_nu : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν x.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2)
        (volume.prod volume) :=
      hL_nu.mono' (((hν_cont.comp continuous_snd).mul (hsm_τ.pow 2)).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hν_pos x.2).le (sq_nonneg _))]
          exact hpt_nu x)
    refine ⟨hI_l2, hI_nu, ?_⟩
    have hmono := integral_mono hI_l2 hL_l2 hpt_l2
    rw [← Measure.volume_eq_prod] at hmono hL_l2
    have hsum_i : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2))
        volume := by
      simpa only [Measure.volume_eq_prod] using integrable_list_map_sum LT _ fun q hq ↦
        (hl2_sh q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _
    have hm_i : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) volume := by
      simpa only [Measure.volume_eq_prod] using hl2_sh p.1 p.2 hord
    rw [integral_const_mul, integral_add hm_i hsum_i,
      integral_list_map_sum LT _ fun q hq ↦ by
        simpa only [Measure.volume_eq_prod] using
          (hl2_sh q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _] at hmono
    have hsh_p : (∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) =
        ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 φ x.1 x.2) ^ 2 := by
      have hrew : (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) =
          fun x ↦ phaseShiftFlow τ
            (fun y w' ↦ (phasePartialDeriv p.1 p.2 φ y w') ^ 2) x.1 x.2 := by
        ext x; rfl
      rw [hrew]
      exact integral_phaseShiftFlow τ _
    have hlt_w : w ^ (∑ i, p.2 i) * (∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 φ x.1 x.2) ^ 2) ≤ wPhaseNormSq d w m φ := by
      rw [wPhaseNormSq_def]
      exact Finset.single_le_sum (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦
          w ^ (∑ i, r.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv r.1 r.2 φ q.1 q.2) ^ 2)
        (fun _ _ ↦ mul_nonneg (pow_nonneg hw₀.le _)
          (integral_nonneg fun _ ↦ sq_nonneg _)) hp
    have hsum_w : w ^ (∑ i, p.2 i) * (LT.map fun q ↦
          ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (q.2.2.2.2 * Cq q.1) ^ 2 *
              (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2).sum ≤
        sumC * wPhaseNormSq d w m φ := by
      rw [← List.sum_map_mul_left]
      have hterm : ∀ q ∈ LT, w ^ (∑ i, p.2 i) *
            ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (q.2.2.2.2 * Cq q.1) ^ 2 *
                (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2 ≤
          (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ := fun q hq ↦ by
        rw [integral_const_mul]
        have hsh_q : (∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2) =
            ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ x.1 x.2) ^ 2 := by
          have hrew : (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2) =
              fun x ↦ phaseShiftFlow τ
                (fun y w' ↦ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ y w') ^ 2) x.1 x.2 := rfl
          rw [hrew, integral_phaseShiftFlow τ _]
        rw [hsh_q]
        have hpow_le : w ^ (∑ i, p.2 i) ≤ w ^ (∑ i, q.2.2.2.1 i) :=
          pow_le_pow_of_le_one hw₀.le hw₁ (hLT_prop q hq).1.le
        have hmem_q : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
          mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
        have hsingle : w ^ (∑ i, q.2.2.2.1 i) *
              ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ x.1 x.2) ^ 2 ≤ wPhaseNormSq d w m φ := by
          rw [wPhaseNormSq_def]
          exact Finset.single_le_sum (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦
              w ^ (∑ i, r.2 i) * ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv r.1 r.2 φ q'.1 q'.2) ^ 2)
            (fun _ _ ↦ mul_nonneg (pow_nonneg hw₀.le _)
              (integral_nonneg fun _ ↦ sq_nonneg _)) hmem_q
        calc w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
              ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ x.1 x.2) ^ 2)
            = (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) *
                ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ x.1 x.2) ^ 2) := by ring
          _ ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, q.2.2.2.1 i) *
                ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ x.1 x.2) ^ 2) := by gcongr
          _ ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ := by gcongr
      calc (LT.map fun q ↦ w ^ (∑ i, p.2 i) *
              ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (q.2.2.2.2 * Cq q.1) ^ 2 *
                  (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2).sum
          ≤ (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ).sum :=
            List.sum_le_sum hterm
        _ = sumC * wPhaseNormSq d w m φ := by
            dsimp only [sumC]
            have hgen :
                ∀ L : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
                (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ).sum =
                  (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum * wPhaseNormSq d w m φ := by
              intro L
              induction L with
              | nil => simp
              | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
            exact hgen LT
    calc w ^ (∑ i, p.2 i) *
          ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2
        ≤ w ^ (∑ i, p.2 i) * ((1 + (LT.length : ℝ)) *
            ((∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) +
              (LT.map fun q ↦
                ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  (q.2.2.2.2 * Cq q.1) ^ 2 *
                    (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ)
                      x.1 x.2) ^ 2).sum)) :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hw₀.le _)
      _ = (1 + (LT.length : ℝ)) *
            (w ^ (∑ i, p.2 i) * (∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) +
              w ^ (∑ i, p.2 i) * (LT.map fun q ↦
                ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  (q.2.2.2.2 * Cq q.1) ^ 2 *
                    (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ)
                      x.1 x.2) ^ 2).sum) := by ring
      _ ≤ (1 + (LT.length : ℝ)) * (wPhaseNormSq d w m φ + sumC * wPhaseNormSq d w m φ) := by
          gcongr
          · rw [hsh_p]; exact hlt_w
      _ ≤ Cp * wPhaseNormSq d w m φ := by
          have heq : (1 + (LT.length : ℝ)) *
              (wPhaseNormSq d w m φ + sumC * wPhaseNormSq d w m φ) =
              ((1 + (LT.length : ℝ)) * (1 + sumC)) * wPhaseNormSq d w m φ := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (wPhaseNormSq_nonneg hw₀.le m φ)
  refine ⟨hτ_res, fun {T} hT₀ hT₁ ↦ ?_⟩
  have hF_const : IsDuhamelForcing d T (fun _ ↦ φ) :=
    ⟨fun _ _ ↦ hφ_sm, fun α' β' ↦
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β' hφ_sm.of_infty).continuous.comp
        continuous_snd⟩
  have hcont_S : Continuous (fun q : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv p.1 p.2 (guoS d γ b q.1.1 φ) q.2.1 q.2.2) := by
    have hgs := hF_const.guoS_param hγ₀ hγ₁ b p.1 p.2
    let z0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT₀⟩
    have hmap : Continuous (fun q : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ((q.1, z0), q.2)) :=
      (continuous_fst.prodMk (continuous_const (y := z0))).prodMk continuous_snd
    simpa only [Function.comp_def, z0, sub_zero] using hgs.comp hmap
  let f_lhs : ℝ → ℝ := fun τ ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    ν q.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2
  have hf_meas : Measurable (fun τ ↦
      ∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (ν q.2 * (phasePartialDeriv p.1 p.2
          (guoS d γ b (Set.projIcc 0 T hT₀ τ).1 φ) q.1 q.2) ^ 2)
        ∂(volume.prod volume)) := by
    have hmap : Continuous (fun q : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (Set.projIcc 0 T hT₀ q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hc : Continuous (fun q : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ν q.2.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b (Set.projIcc 0 T hT₀ q.1).1 φ)
          q.2.1 q.2.2) ^ 2) :=
      (hν_cont.comp continuous_snd.snd).mul ((hcont_S.comp hmap).pow 2)
    exact (ENNReal.continuous_ofReal.measurable.comp hc.measurable).lintegral_prod_right'
  have hf_aem : AEStronglyMeasurable f_lhs (volume.restrict (Set.Ioc 0 T)) := by
    refine hf_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ_icc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
    have hτ1 : τ ≤ 1 := hτ.2.trans hT₁
    have hInt := (hτ_res τ hτ.1.le hτ1).2.1
    have hnn : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        0 ≤ ν q.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2 := fun q ↦
      mul_nonneg (hν_pos q.2).le (sq_nonneg _)
    have hof := ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hnn)
    change (∫⁻ q, ENNReal.ofReal (ν q.2 * (phasePartialDeriv p.1 p.2
        (guoS d γ b (Set.projIcc 0 T hT₀ τ).1 φ) q.1 q.2) ^ 2)
        ∂(volume.prod volume)).toReal =
      f_lhs τ
    rw [Set.projIcc_of_mem hT₀ hτ_icc, ← hof, ENNReal.toReal_ofReal (integral_nonneg hnn)]
    rfl
  let g_rhs : ℝ → ℝ := fun τ ↦ (1 + (LT.length : ℝ)) *
    ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν q.2 * Real.exp (-τ * ν q.2) * (phasePartialDeriv p.1 p.2 φ q.1 q.2) ^ 2) +
      (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν q'.2 * Real.exp (-τ * ν q'.2) *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum)
  have hmain_ii := integral_time_nu_exp_mul_phase_le hd hγ₀ hγ₁ hb hT₀
    (hφ_l2 p.1 p.2 hord) (hφ_nu' p.1 p.2 hord)
  have hlt_ii : ∀ q ∈ LT, IntervalIntegrable (fun τ ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν q'.2 * Real.exp (-τ * ν q'.2) *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) volume 0 T ∧
      (∫ τ in (0 : ℝ)..T, (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν q'.2 * Real.exp (-τ * ν q'.2) *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) ≤
        (q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2 := fun q hq ↦ by
    have hq_le := (hLT_prop q hq).2.trans hord
    obtain ⟨h1, h2⟩ := integral_time_nu_exp_mul_phase_le hd hγ₀ hγ₁ hb hT₀
      (hφ_l2 q.2.2.1 q.2.2.2.1 hq_le) (hφ_nu' q.2.2.1 q.2.2.2.1 hq_le)
    refine ⟨h1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hg_ii : IntervalIntegrable g_rhs volume 0 T := by
    have hii_gen :
        ∀ L : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
        (∀ q ∈ L, IntervalIntegrable (fun τ ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν q'.2 * Real.exp (-τ * ν q'.2) *
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) volume 0 T) →
        IntervalIntegrable (fun τ ↦ (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν q'.2 * Real.exp (-τ * ν q'.2) *
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum) volume 0 T := by
      intro L hL
      induction L with
      | nil => simp [intervalIntegrable_const]
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hL q (List.mem_cons_self ..)).add
          (ih fun r hr ↦ hL r (List.mem_cons_of_mem _ hr))
    exact (hmain_ii.1.add (hii_gen LT fun q hq ↦ (hlt_ii q hq).1)).const_mul _
  have hf_le_g : ∀ τ ∈ Set.Icc (0 : ℝ) T, f_lhs τ ≤ g_rhs τ := fun τ hτ ↦ by
    have hτ1 : τ ≤ 1 := hτ.2.trans hT₁
    have hnu_exp : ∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m →
        Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv α' β' φ) x.1 x.2) ^ 2)
          (volume.prod volume) := fun α' β' ho ↦ by
      have hsh := (integrable_velWeight_phaseShiftFlow_iff (d := d) τ
        (w := ν) (F := fun y w' ↦ (phasePartialDeriv α' β' φ y w') ^ 2)).mpr
        (hφ_nu' α' β' ho)
      have hsm_d : IsPhaseSmooth d ∞ (phasePartialDeriv α' β' φ) := fun x₀ ↦
        contDiff_infty.mpr fun n ↦
          IsPhaseSmooth.phasePartialDeriv_smooth (k := n) α' β' hφ_sm.of_infty x₀
      have hc_sh : Continuous (Function.uncurry
          (phaseShiftFlow τ (phasePartialDeriv α' β' φ))) :=
        ((isPhaseSmooth_phaseShiftFlow τ hsm_d).of_infty (k := 0)).continuous
      refine hsh.mono' ?_ (.of_forall fun x ↦ ?_)
      · exact ((hν_cont.comp continuous_snd).mul
          (Real.continuous_exp.comp ((continuous_const (y := -τ)).mul
            (hν_cont.comp continuous_snd)))).aestronglyMeasurable.mul
          (hc_sh.pow 2).aestronglyMeasurable
      · have hnn : 0 ≤ ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv α' β' φ) x.1 x.2) ^ 2 :=
          mul_nonneg (mul_nonneg (hν_pos x.2).le (Real.exp_pos _).le) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        have hex : Real.exp (-τ * ν x.2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, (hν_pos x.2).le])
        calc ν x.2 * Real.exp (-τ * ν x.2) * _
            ≤ ν x.2 * 1 * _ := by gcongr; exact (hν_pos x.2).le
          _ = ν x.2 * phaseShiftFlow τ (fun y w' ↦
              (phasePartialDeriv α' β' φ y w') ^ 2) x.1 x.2 := by rw [mul_one]; rfl
    have hDom : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + (LT.length : ℝ)) *
          (ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (ν x.2 * Real.exp (-τ * ν x.2) *
              (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ)
                x.1 x.2) ^ 2)).sum)) (volume.prod volume) :=
      ((hnu_exp p.1 p.2 hord).add
        (integrable_list_map_sum LT _ fun q hq ↦
          (hnu_exp q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _)).const_mul _
    have hpt_ν' : ∀ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν x.2 * (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) x.1 x.2) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          (ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2 +
          (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (ν x.2 * Real.exp (-τ * ν x.2) *
              (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ)
                x.1 x.2) ^ 2)).sum) := fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hpt_bd τ hτ.1 hτ1 x.1 x.2) (hν_pos x.2).le
      refine h1.trans_eq ?_
      rw [mul_left_comm (ν x.2) (1 + (LT.length : ℝ)), mul_add]
      congr 2
      · ring
      · rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q _ ↦ by ring)
    have hmono := integral_mono (hτ_res τ hτ.1 hτ1).2.1 hDom hpt_ν'
    refine hmono.trans_eq ?_
    rw [← Measure.volume_eq_prod] at hDom ⊢
    have hsum_d_term : ∀ q ∈ LT, Integrable
        (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (q.2.2.2.2 * Cq q.1) ^ 2 * (ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2))
        volume := fun q hq ↦ by
      simpa only [Measure.volume_eq_prod] using
        (hnu_exp q.2.2.1 q.2.2.2.1 ((hLT_prop q hq).2.trans hord)).const_mul _
    have hsum_d : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          (ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2)).sum)
        volume := integrable_list_map_sum LT _ hsum_d_term
    have hm_d : Integrable (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν x.2 * Real.exp (-τ * ν x.2) *
          (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) volume := by
      simpa only [Measure.volume_eq_prod] using hnu_exp p.1 p.2 hord
    rw [integral_const_mul, integral_add hm_d hsum_d]
    have heq_main : (∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν x.2 * Real.exp (-τ * ν x.2) *
          (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) =
        ∫ x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν x.2 * Real.exp (-τ * ν x.2) * (phasePartialDeriv p.1 p.2 φ x.1 x.2) ^ 2 := by
      have hrew : (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ν x.2 * Real.exp (-τ * ν x.2) *
            (phaseShiftFlow τ (phasePartialDeriv p.1 p.2 φ) x.1 x.2) ^ 2) =
          fun x ↦ phaseShiftFlow τ (fun y w' ↦ ν w' * Real.exp (-τ * ν w') *
            (phasePartialDeriv p.1 p.2 φ y w') ^ 2) x.1 x.2 := by
        ext x; rfl
      rw [hrew, integral_phaseShiftFlow τ _]
    rw [heq_main]
    congr 2
    rw [integral_list_map_sum LT _ hsum_d_term]
    refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
    rw [integral_const_mul]
    congr 1
    have hrew : (fun x : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν x.2 * Real.exp (-τ * ν x.2) *
          (phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x.1 x.2) ^ 2) =
        fun x ↦ phaseShiftFlow τ (fun y w' ↦ ν w' * Real.exp (-τ * ν w') *
          (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ y w') ^ 2) x.1 x.2 := by
      ext x; rfl
    rw [hrew, integral_phaseShiftFlow τ _]
  have hf_ii : IntervalIntegrable f_lhs volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hg_ii).mono' hf_aem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hnn : 0 ≤ f_lhs τ := integral_nonneg fun q ↦
      mul_nonneg (hν_pos q.2).le (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact hf_le_g τ ⟨hτ.1.le, hτ.2⟩
  refine ⟨hf_ii, ?_⟩
  have hmono_τ : (∫ τ in (0 : ℝ)..T, f_lhs τ) ≤ ∫ τ in (0 : ℝ)..T, g_rhs τ :=
    intervalIntegral.integral_mono_on hT₀ hf_ii hg_ii hf_le_g
  have hg_int_le : (∫ τ in (0 : ℝ)..T, g_rhs τ) ≤
      (1 + (LT.length : ℝ)) *
        ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 φ q.1 q.2) ^ 2) +
          (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum) := by
    dsimp only [g_rhs]
    have hsum_ii : IntervalIntegrable (fun τ ↦ (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν q'.2 * Real.exp (-τ * ν q'.2) *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum) volume 0 T := by
      have hii_gen :
          ∀ L : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
          (∀ q ∈ L, IntervalIntegrable (fun τ ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ν q'.2 * Real.exp (-τ * ν q'.2) *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) volume 0 T) →
          IntervalIntegrable (fun τ ↦ (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ν q'.2 * Real.exp (-τ * ν q'.2) *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum) volume 0 T := by
        intro L hL
        induction L with
        | nil => simp [intervalIntegrable_const]
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (hL q (List.mem_cons_self ..)).add
            (ih fun r hr ↦ hL r (List.mem_cons_of_mem _ hr))
      exact hii_gen LT fun q hq ↦ (hlt_ii q hq).1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hmain_ii.1 hsum_ii,
      intervalIntegral_list_map_sum LT _ fun q hq ↦ (hlt_ii q hq).1]
    refine mul_le_mul_of_nonneg_left
      (add_le_add hmain_ii.2 (List.sum_le_sum fun q hq ↦ (hlt_ii q hq).2)) (by positivity)
  have hlt_w : w ^ (∑ i, p.2 i) *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 φ q.1 q.2) ^ 2 ≤ wPhaseNormSq d w m φ := by
    rw [wPhaseNormSq_def]
    exact Finset.single_le_sum (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦
        w ^ (∑ i, r.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv r.1 r.2 φ q.1 q.2) ^ 2)
      (fun _ _ ↦ mul_nonneg (pow_nonneg hw₀.le _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) hp
  have hsum_w : w ^ (∑ i, p.2 i) * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum ≤
      sumC * wPhaseNormSq d w m φ := by
    have hmul_eq : w ^ (∑ i, p.2 i) * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum =
        (LT.map fun q ↦ w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2)).sum := by
      have hgen :
          ∀ L : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
          w ^ (∑ i, p.2 i) * (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum =
          (L.map fun q ↦ w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons q qs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
      exact hgen LT
    rw [hmul_eq]
    have hterm : ∀ q ∈ LT, w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) ≤
        (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ := fun q hq ↦ by
      have hpow_le : w ^ (∑ i, p.2 i) ≤ w ^ (∑ i, q.2.2.2.1 i) :=
        pow_le_pow_of_le_one hw₀.le hw₁ (hLT_prop q hq).1.le
      have hmem_q : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
        mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
      have hsingle : w ^ (∑ i, q.2.2.2.1 i) *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2 ≤
          wPhaseNormSq d w m φ := by
        rw [wPhaseNormSq_def]
        exact Finset.single_le_sum (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦
            w ^ (∑ i, r.2 i) * ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv r.1 r.2 φ q'.1 q'.2) ^ 2)
          (fun _ _ ↦ mul_nonneg (pow_nonneg hw₀.le _)
            (integral_nonneg fun _ ↦ sq_nonneg _)) hmem_q
      calc w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2)
          = (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) *
              ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) := by ring
        _ ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, q.2.2.2.1 i) *
              ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2) := by gcongr
        _ ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ := by gcongr
    calc (LT.map fun q ↦ w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2)).sum
        ≤ (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ).sum :=
          List.sum_le_sum hterm
      _ = sumC * wPhaseNormSq d w m φ := by
          dsimp only [sumC]
          have hgen :
              ∀ L : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
              (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * wPhaseNormSq d w m φ).sum =
                (L.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum * wPhaseNormSq d w m φ := by
            intro L
            induction L with
            | nil => simp
            | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
          exact hgen LT
  change w ^ (∑ i, p.2 i) * ∫ τ in (0 : ℝ)..T, f_lhs τ ≤ Cp * wPhaseNormSq d w m φ
  calc w ^ (∑ i, p.2 i) * ∫ τ in (0 : ℝ)..T, f_lhs τ
      ≤ w ^ (∑ i, p.2 i) * ((1 + (LT.length : ℝ)) *
          ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv p.1 p.2 φ q.1 q.2) ^ 2) +
            (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
              ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum)) :=
        mul_le_mul_of_nonneg_left (hmono_τ.trans hg_int_le) (pow_nonneg hw₀.le _)
    _ = (1 + (LT.length : ℝ)) *
          ((w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv p.1 p.2 φ q.1 q.2) ^ 2) +
            w ^ (∑ i, p.2 i) * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
              ∫ q' : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ q'.1 q'.2) ^ 2).sum) := by ring
    _ ≤ (1 + (LT.length : ℝ)) * (wPhaseNormSq d w m φ + sumC * wPhaseNormSq d w m φ) :=
        mul_le_mul_of_nonneg_left (add_le_add hlt_w hsum_w) (by positivity)
    _ ≤ Cp * wPhaseNormSq d w m φ := by
        have heq : (1 + (LT.length : ℝ)) *
            (wPhaseNormSq d w m φ + sumC * wPhaseNormSq d w m φ) =
            ((1 + (LT.length : ℝ)) * (1 + sumC)) * wPhaseNormSq d w m φ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (wPhaseNormSq_nonneg hw₀.le m φ)

lemma exists_guoS_wPhase_bounds (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ) :
    ∃ CS : ℝ, 1 ≤ CS ∧
      ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ → (∀ k : ℕ, phaseSobolevENorm k φ < ⊤) →
        HasPhaseNuNorm d γ b m φ →
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2)
              (volume.prod volume)) ∧
          HasPhaseNuNorm d γ b m (guoS d γ b τ φ) ∧
          wPhaseNormSq d w m (guoS d γ b τ φ) ≤ CS * wPhaseNormSq d w m φ) ∧
        ∀ {T : ℝ}, 0 ≤ T → T ≤ 1 →
          IntervalIntegrable
            (fun τ ↦ wPhaseNuNormSq d γ b w m (guoS d γ b τ φ)) volume 0 T ∧
          (∫ τ in (0 : ℝ)..T, wPhaseNuNormSq d γ b w m (guoS d γ b τ φ)) ≤
            CS * wPhaseNormSq d w m φ := by
  have hsingle : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      ∃ Cp : ℝ, 1 ≤ Cp ∧ _ :=
    fun p ↦ single_deriv_guoS_wPhase_bounds hd hγ₀ hγ₁ hb m p.1 p.2
  classical
  choose Cp hCp1 hCp using hsingle
  let CS : ℝ := max 1 (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p)
  refine ⟨CS, le_max_left _ _, fun {w} hw₀ hw₁ {φ} hφ_sm hφ_fin hφ_nu ↦ ⟨?_, ?_⟩⟩
  · intro τ hτ₀ hτ₁
    refine ⟨fun p hp ↦
        ((hCp ⟨p, hp⟩ hw₀ hw₁ hφ_sm hφ_fin hφ_nu).1 τ hτ₀ hτ₁).1,
      fun p hp ↦
        ((hCp ⟨p, hp⟩ hw₀ hw₁ hφ_sm hφ_fin hφ_nu).1 τ hτ₀ hτ₁).2.1, ?_⟩
    rw [wPhaseNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d m)]
    calc ∑ p : { q // q ∈ phaseMultiIndices d m }, w ^ (∑ i, p.1.2 i) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1.1 p.1.2 (guoS d γ b τ φ) q.1 q.2) ^ 2
        ≤ ∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p * wPhaseNormSq d w m φ :=
          Finset.sum_le_sum fun p _ ↦
            ((hCp p hw₀ hw₁ hφ_sm hφ_fin hφ_nu).1 τ hτ₀ hτ₁).2.2
      _ = (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p) * wPhaseNormSq d w m φ := by
          rw [← Finset.sum_mul]
      _ ≤ CS * wPhaseNormSq d w m φ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (wPhaseNormSq_nonneg hw₀.le m φ)
  · intro T hT₀ hT₁
    have hii_p : ∀ p ∈ phaseMultiIndices d m, IntervalIntegrable (fun τ ↦
        w ^ (∑ i, p.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv p.1 p.2 (guoS d γ b τ φ) q.1 q.2) ^ 2) volume 0 T :=
      fun p hp ↦ ((hCp ⟨p, hp⟩ hw₀ hw₁ hφ_sm hφ_fin hφ_nu).2 hT₀ hT₁).1.const_mul _
    have hsum_ii : ∀ (s : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
        (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ → ℝ),
        (∀ p ∈ s, IntervalIntegrable (f p) volume 0 T) →
        IntervalIntegrable (fun τ ↦ ∑ p ∈ s, f p τ) volume 0 T ∧
          (∫ τ in (0 : ℝ)..T, ∑ p ∈ s, f p τ) =
            ∑ p ∈ s, ∫ τ in (0 : ℝ)..T, f p τ := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp [intervalIntegrable_const]
      | @insert a s ha ih =>
        obtain ⟨hi1, heq1⟩ := ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
        have ha_i := hf a (Finset.mem_insert_self a s)
        have hfun : (fun τ ↦ ∑ p ∈ insert a s, f p τ) =
            fun τ ↦ f a τ + ∑ p ∈ s, f p τ := by
          ext τ; exact Finset.sum_insert ha
        rw [hfun]
        refine ⟨ha_i.add hi1, ?_⟩
        rw [intervalIntegral.integral_add ha_i hi1, heq1, Finset.sum_insert ha]
    obtain ⟨hii, heq_int⟩ := hsum_ii (phaseMultiIndices d m) _ hii_p
    refine ⟨by simpa only [wPhaseNuNormSq_def] using hii, ?_⟩
    simp_rw [wPhaseNuNormSq_def]
    rw [heq_int, ← Finset.sum_coe_sort (phaseMultiIndices d m)]
    calc ∑ p : { q // q ∈ phaseMultiIndices d m }, ∫ τ in (0 : ℝ)..T,
          w ^ (∑ i, p.1.2 i) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p.1.1 p.1.2 (guoS d γ b τ φ) q.1 q.2) ^ 2
        = ∑ p : { q // q ∈ phaseMultiIndices d m },
            w ^ (∑ i, p.1.2 i) * ∫ τ in (0 : ℝ)..T,
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 *
                  (phasePartialDeriv p.1.1 p.1.2 (guoS d γ b τ φ) q.1 q.2) ^ 2 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact intervalIntegral.integral_const_mul _ _
      _ ≤ ∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p * wPhaseNormSq d w m φ :=
            Finset.sum_le_sum fun p _ ↦
              ((hCp p hw₀ hw₁ hφ_sm hφ_fin hφ_nu).2 hT₀ hT₁).2
      _ = (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p) * wPhaseNormSq d w m φ := by
            rw [← Finset.sum_mul]
      _ ≤ CS * wPhaseNormSq d w m φ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (wPhaseNormSq_nonneg hw₀.le m φ)

end PicardGuoSBounds

section PicardDuhamelContinuity

variable {d : ℕ}

lemma isDuhamelForcing_guoDuhamel {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) :
    IsDuhamelForcing d T (guoDuhamel d γ b F) := by
  refine ⟨fun t ht ↦ isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hF ht, fun α β ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro q₀
  let Φ : (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) →
      ℝ → ℝ := fun q s ↦
    phasePartialDeriv α β
      (guoS d γ b (q.1.1 - (Set.projIcc 0 T hT s).1) (F (Set.projIcc 0 T hT s).1))
      q.2.1 q.2.2
  have hΦ_cont : Continuous
      (fun r : (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ×
          ℝ ↦ Φ r.1 r.2) := by
    have hmap : Continuous
        (fun r : (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ×
            ℝ ↦ ((r.1.1, Set.projIcc 0 T hT r.2), r.1.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)
    exact (hF.guoS_param hγ₀ hγ₁ b α β).comp hmap
  let S : Set (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    Set.univ ×ˢ (Set.univ ×ˢ Metric.closedBall q₀.2.2 1)
  have hS_nhds : S ∈ 𝓝 q₀ := by
    let U : Set (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      Set.univ ×ˢ (Set.univ ×ˢ Metric.ball q₀.2.2 1)
    have hU_open : IsOpen U :=
      isOpen_univ.prod (isOpen_univ.prod Metric.isOpen_ball)
    have hq₀U : q₀ ∈ U := ⟨trivial, trivial, Metric.mem_ball_self zero_lt_one⟩
    exact Filter.mem_of_superset (hU_open.mem_nhds hq₀U) fun _ h ↦
      ⟨trivial, trivial, Metric.ball_subset_closedBall h.2.2⟩
  have hS_comp : IsCompact (S ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))).prod isCompact_Icc
  have hST_ne : (S ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
    ⟨(q₀, 0), ⟨trivial, trivial, Metric.mem_closedBall_self zero_le_one⟩,
      ⟨le_rfl, hT⟩⟩
  obtain ⟨rmax, _, hrmax⟩ := hS_comp.exists_isMaxOn hST_ne
    (continuous_abs.comp hΦ_cont).continuousOn
  let M : ℝ := |Φ rmax.1 rmax.2|
  let H : (Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) →
      ℝ → ℝ := fun q s ↦ if s ≤ q.1.1 then Φ q s else 0
  have hD_eq : ∀ q : Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      phasePartialDeriv α β (guoDuhamel d γ b F q.1.1) q.2.1 q.2.2 =
        ∫ s in (0 : ℝ)..T, H q s := fun q ↦ by
    rw [phasePartialDeriv_guoDuhamel_eq hγ₀ hγ₁ b hF q.1.2 α β q.2.1 q.2.2]
    have h0q : 0 ≤ q.1.1 := q.1.2.1
    have hqT : q.1.1 ≤ T := q.1.2.2
    have hΦ_ii : IntervalIntegrable (Φ q) volume 0 q.1.1 :=
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q.1.1
    have hH_ii1 : IntervalIntegrable (H q) volume 0 q.1.1 := by
      refine hΦ_ii.congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le h0q] at hs
      change Φ q s = if s ≤ q.1.1 then Φ q s else 0
      simp only [hs.2, ↓reduceIte]
    have hH_ii2 : IntervalIntegrable (H q) volume q.1.1 T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le hqT] at hs
      change (0 : ℝ) = if s ≤ q.1.1 then Φ q s else 0
      simp only [not_le_of_gt hs.1, ↓reduceIte]
    have hI1 : (∫ s in (0 : ℝ)..q.1.1, H q s) =
        ∫ s in (0 : ℝ)..q.1.1, phasePartialDeriv α β (guoS d γ b (q.1.1 - s) (F s))
          q.2.1 q.2.2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le h0q] at hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hqT⟩
      simp only [H, hs.2, ↓reduceIte, Φ, Set.projIcc_of_mem hT hsT]
    have hI2 : (∫ s in q.1.1..T, H q s) = 0 := by
      rw [intervalIntegral.integral_of_le hqT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp only [H, not_le_of_gt hs.1, ↓reduceIte]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hH_ii1 hH_ii2
    rw [hI1, hI2, add_zero] at hsplit
    exact hsplit
  have hcont_H : ContinuousWithinAt
      (fun q : Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..T, H q s) S q₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (F := H)
      (bound := fun _ ↦ M) (a := 0) (b := T) (s := S) (x₀ := q₀) ?_ ?_
      intervalIntegrable_const ?_
    · refine .of_forall fun q ↦ ?_
      have hm_phi : Measurable (Φ q) :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable
      exact (Measurable.ite measurableSet_Iic hm_phi measurable_const).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with q hq
      refine .of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le hT] at hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      by_cases hsq : s ≤ q.1.1
      · change ‖if s ≤ q.1.1 then Φ q s else 0‖ ≤ M
        simp only [hsq, ↓reduceIte, Real.norm_eq_abs]
        exact hrmax (show (q, s) ∈ S ×ˢ Set.Icc (0 : ℝ) T from ⟨hq, hsIcc⟩)
      · change ‖if s ≤ q.1.1 then Φ q s else 0‖ ≤ M
        simp only [hsq, ↓reduceIte, norm_zero]
        exact abs_nonneg _
    · have hae_ne : ∀ᵐ s ∂volume, s ≠ q₀.1.1 := ae_iff.mpr (by simp)
      filter_upwards [hae_ne] with s hs_ne _
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have h_ev : (fun q ↦ H q s) =ᶠ[𝓝 q₀] fun q ↦ Φ q s := by
          have ho : IsOpen {q : Set.Icc (0 : ℝ) T ×
              (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) | s < q.1.1} :=
            isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
          filter_upwards [ho.mem_nhds hlt] with q hq
          simp only [H, hq.le, ↓reduceIte]
        exact ((hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.congr
          h_ev.symm).continuousWithinAt
      · have h_ev : (fun q ↦ H q s) =ᶠ[𝓝 q₀] fun _ ↦ (0 : ℝ) := by
          have ho : IsOpen {q : Set.Icc (0 : ℝ) T ×
              (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) | q.1.1 < s} :=
            isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
          filter_upwards [ho.mem_nhds hgt] with q hq
          simp only [H, not_le_of_gt hq, ↓reduceIte]
        exact (continuousAt_const.congr h_ev.symm).continuousWithinAt
  exact (hcont_H.continuousAt hS_nhds).congr (.of_forall fun q ↦ (hD_eq q).symm)

end PicardDuhamelContinuity

end MeasureTheory
