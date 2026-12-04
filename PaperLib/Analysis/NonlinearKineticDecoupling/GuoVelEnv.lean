/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelMom

/-!
# Fourth Velocity Moments and Dominating Envelopes for Smooth Duhamel PDE Solutions

1. Monotone convergence (`K → ∞`) from `velTruncPhaseNormSq_uniform_gronwall` to obtain
   uniform-in-time and spacetime `(1 + ‖v‖) ^ 4` moments for `phasePartialDeriv α β (h t)`.
2. Spacetime `(1 + ‖v‖) ^ 2` weighted `L²` integrability of
   `phasePartialDeriv α β (guoPdeRhs ...)`.
3. Time-uniform `L²(ℝ^d)` dominating envelopes `M(v)` via FTC + torus Sobolev embedding and
   assembly of `IsGuoApproxPdeSolOn d γ b (thetaR γ R) T h`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section FourMomentPropagation

private lemma lintegral_ofReal_velTrunc_tendsto {d : ℕ}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_int : ∀ {K : ℝ}, 1 ≤ K →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * φ q.1 q.2) ^ 2) (volume.prod volume))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ {K : ℝ}, 1 ≤ K →
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * φ q.1 q.2) ^ 2) ≤ B) :
    (∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) ∂(volume.prod volume)) ≤
      ENNReal.ofReal B ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) ≤ B := by
  let fn : ℕ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n q ↦
    ENNReal.ofReal ((velTruncWeight (n + 1 : ℝ) q.2 * φ q.1 q.2) ^ 2)
  let F : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2)
  have hfn_meas : ∀ n : ℕ, AEMeasurable (fn n) (volume.prod volume) := fun n ↦
    (ENNReal.continuous_ofReal.comp
      ((((continuous_velTruncWeight (n + 1 : ℝ)).comp continuous_snd).mul
        hφ_cont).pow 2)).measurable.aemeasurable
  have hfn_mono : Monotone fn := fun n m hnm q ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_nn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    have hnm' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hnm
    have hw := velTruncWeight_mono hn_nn hnm' q.2
    have hwnn := velTruncWeight_nonneg (n + 1 : ℝ) q.2
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwnn hw 2) (sq_nonneg _)
  have hfn_lim : ∀ᵐ q ∂(volume.prod volume),
      Tendsto (fun n : ℕ ↦ fn n q) atTop (𝓝 (F q)) := .of_forall fun q ↦ by
    have hwt : Tendsto (fun n : ℕ ↦ velTruncWeight ((n + 1 : ℕ) : ℝ) q.2) atTop
        (𝓝 ((1 + ‖q.2‖) ^ 2)) :=
      (tendsto_velTruncWeight q.2).comp (tendsto_add_atTop_nat 1)
    have hsq : Tendsto (fun n : ℕ ↦
        (velTruncWeight (n + 1 : ℝ) q.2 * φ q.1 q.2) ^ 2) atTop
        (𝓝 (((1 + ‖q.2‖) ^ 2 * φ q.1 q.2) ^ 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hwt.mul_const (φ q.1 q.2)).pow 2
    have hpow4 : ((1 + ‖q.2‖) ^ 2 * φ q.1 q.2) ^ 2 =
        (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2 := by ring
    dsimp only [F]
    rw [← hpow4]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have htend := lintegral_tendsto_of_tendsto_of_monotone hfn_meas
    (.of_forall fun q n m hnm ↦ hfn_mono hnm q) hfn_lim
  have hle_n : ∀ n : ℕ,
      ∫⁻ q, fn n q ∂(volume.prod volume) ≤ ENNReal.ofReal B := fun n ↦ by
    have hKn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hint := hφ_int hKn
    have heq := ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)
    dsimp only [fn]
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (hB hKn)
  have hF_le : ∫⁻ q, F q ∂(volume.prod volume) ≤ ENNReal.ofReal B :=
    le_of_tendsto htend (.of_forall hle_n)
  have hF_meas : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    (((continuous_const.add (continuous_norm.comp continuous_snd)).pow 4).mul
      (hφ_cont.pow 2)).aestronglyMeasurable
  have hF_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    ⟨hF_meas, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr
      (hF_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_eq := ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun _ ↦ by positivity)
  have hInt_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖q.2‖) ^ 4 * (φ q.1 q.2) ^ 2) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn, Measure.volume_eq_prod, hint_eq]
    exact hF_le
  exact ⟨hF_le, hF_int, hInt_le⟩

lemma vel_four_moment_of_uniform_gronwall {d M : ℕ} (hd : 2 ≤ d)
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
    ∃ B_M : ℝ, 0 ≤ B_M ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ p ∈ phaseMultiIndices d M,
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)
          (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) ≤ B_M) ∧
      (∀ p ∈ phaseMultiIndices d M,
        Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (1 + ‖r.2.2‖) ^ 4 *
            (phasePartialDeriv p.1 p.2 (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2)
          ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume))) := by
  obtain ⟨B_M, hBM_nn, hBM⟩ := velTruncPhaseNormSq_uniform_gronwall hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ p ∈ phaseMultiIndices d M,
      (∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖q.2‖) ^ 4 *
            (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) ∂(volume.prod volume)) ≤
        ENNReal.ofReal B_M ∧
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)
        (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) ≤ B_M := by
    intro t ht p hp
    have hp_ord := mem_phaseMultiIndices.mp hp
    have hcont : Continuous (Function.uncurry (phasePartialDeriv p.1 p.2 (h t))) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        ((hh.smooth t ht).of_infty)).continuous
    refine lintegral_ofReal_velTrunc_tendsto hcont ?_ hBM_nn ?_
    · intro K hK
      exact integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK
        (hh.smooth t ht) (hh_fin t ht) hp_ord
    · intro K hK
      have hV := (hBM hK).1 t ht
      rw [velTruncPhaseNormSq_def] at hV
      exact (Finset.single_le_sum (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hp).trans hV
  refine ⟨B_M, hBM_nn,
    fun t ht p hp ↦ ⟨(hpt t ht p hp).2.1, (hpt t ht p hp).2.2⟩, fun p _ ↦ ?_⟩
  have hp : p ∈ phaseMultiIndices d M := ‹_›
  let F_st : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    (1 + ‖r.2.2‖) ^ 4 *
      (phasePartialDeriv p.1 p.2 (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2
  have hmap : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Set.projIcc 0 T hT r.1, r.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hF_cont : Continuous F_st :=
    (((continuous_const.add (continuous_norm.comp (continuous_snd.comp continuous_snd))).pow 4).mul
      (((hh.cont_deriv p.1 p.2).comp hmap).pow 2))
  have hF_meas : Measurable (fun r ↦ ENNReal.ofReal (F_st r)) :=
    ENNReal.continuous_ofReal.measurable.comp hF_cont.measurable
  have hprod_lt : (∫⁻ r, ENNReal.ofReal (F_st r)
      ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume))) < ⊤ := by
    rw [lintegral_prod _ hF_meas.aemeasurable]
    have houter : (∫⁻ s, ∫⁻ q, ENNReal.ofReal (F_st (s, q)) ∂(volume.prod volume)
        ∂(volume.restrict (Set.Ioc 0 T))) ≤
        ∫⁻ _, ENNReal.ofReal B_M ∂(volume.restrict (Set.Ioc 0 T)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
      have heq_q : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (F_st (s, q))) =
          fun q ↦ ENNReal.ofReal ((1 + ‖q.2‖) ^ 4 *
            (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) := by
        ext q; dsimp only [F_st]; rw [Set.projIcc_of_mem hT hsIcc]
      rw [heq_q]
      exact (hpt s hsIcc p hp).1
    refine houter.trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul hBM_nn]
    exact ENNReal.ofReal_lt_top
  exact ⟨hF_cont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr hprod_lt⟩

end FourMomentPropagation

section SpacetimePdeRhs

private lemma nu_velTrunc_mul_sq_le_pow4 {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    (hν_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ guoCollisionFreq d γ b v)
    {K : ℝ} (hK_nn : 0 ≤ K) (v : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    guoCollisionFreq d γ b v * (velTruncWeight K v * y) ^ 2 ≤
      K ^ 4 * (guoCollisionFreq d γ b v * y ^ 2) := by
  have hsq : (velTruncWeight K v * y) ^ 2 ≤ K ^ 4 * y ^ 2 := by
    rw [mul_pow]
    have hw := pow_le_pow_left₀ (velTruncWeight_nonneg K v) (velTruncWeight_le_sq hK_nn v) 2
    calc (velTruncWeight K v) ^ 2 * y ^ 2
        ≤ (K ^ 2) ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = K ^ 4 * y ^ 2 := by ring
  calc guoCollisionFreq d γ b v * (velTruncWeight K v * y) ^ 2
      ≤ guoCollisionFreq d γ b v * (K ^ 4 * y ^ 2) := mul_le_mul_of_nonneg_left hsq (hν_nn v)
    _ = K ^ 4 * (guoCollisionFreq d γ b v * y ^ 2) := by ring

private lemma intervalIntegrable_velTrunc_nu_sq_of_ae {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ} (hK : 1 ≤ K)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_nu_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s))
    (hh_nu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    {p : (Fin d → ℕ) × (Fin d → ℕ)} (hp : p ∈ phaseMultiIndices d M) :
    IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
      volume 0 T := by
  have hK_nn : 0 ≤ K := by linarith
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hdom_slice : ∀ s ∈ Set.Icc (0 : ℝ) T, HasPhaseNuNorm d γ b M (h s) →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        (volume.prod volume) := fun s hs hnu_s ↦ by
    have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv p.1 p.2 (h s)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2 (hh.smooth s hs).of_infty
    have hm_q : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        (volume.prod volume) :=
      ((hν_cont.comp continuous_snd).measurable.mul
        ((((measurable_velTruncWeight (d := d) K).comp measurable_snd).mul
          hsm_p.continuous.measurable).pow_const 2)).aestronglyMeasurable
    refine ((hnu_s p hp).const_mul (K ^ 4)).mono' hm_q (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_pos q.2).le (sq_nonneg _))]
    exact nu_velTrunc_mul_sq_le_pow4 (fun v ↦ (hν_pos v).le) hK_nn q.2 _
  let F_enn : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 *
          phasePartialDeriv p.1 p.2 (h (Set.projIcc 0 T hT s)) q.1 q.2) ^ 2)
      ∂(volume.prod volume)
  have hmap : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Set.projIcc 0 T hT r.1, r.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hm_int : Measurable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (guoCollisionFreq d γ b r.2.2 *
        (velTruncWeight K r.2.2 *
          phasePartialDeriv p.1 p.2 (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hν_cont.comp (continuous_snd.comp continuous_snd)).measurable.mul
        ((((measurable_velTruncWeight (d := d) K).comp
          (measurable_snd.comp measurable_snd)).mul
          ((hh.cont_deriv p.1 p.2).comp hmap).measurable).pow_const 2))
  have hF_meas : Measurable F_enn := hm_int.lintegral_prod_right'
  have hcongr_ae : (fun s ↦ (F_enn s).toReal) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_nu_ae] with s hs hnu_s
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hF_val : F_enn s = ENNReal.ofReal
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) := by
      have hdom_vol : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) volume := by
        rw [Measure.volume_eq_prod]; exact hdom_slice s hsIcc hnu_s
      have hlin := ofReal_integral_eq_lintegral_ofReal hdom_vol
        (.of_forall fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
      refine Eq.trans ?_ hlin.symm
      dsimp only [F_enn]
      refine lintegral_congr_ae (.of_forall fun q ↦ ?_)
      rw [Set.projIcc_of_mem hT hsIcc]
    exact (congrArg ENNReal.toReal hF_val).trans
      (ENNReal.toReal_ofReal (integral_nonneg fun q ↦
        mul_nonneg (hν_pos q.2).le (sq_nonneg _)))
  have haes : AEStronglyMeasurable (fun s ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
      (volume.restrict (Set.Ioc 0 T)) :=
    (hF_meas.ennreal_toReal.aestronglyMeasurable).congr hcongr_ae
  have hnu_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hh_nu_int
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    ((hnu_ioc.const_mul (K ^ 4)).mono' haes ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_nu_ae] with s hs hnu_s
  have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
  have hnu_p := hnu_s p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun q : UnitAddTorus (Fin d) ×
    EuclideanSpace ℝ (Fin d) ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))]
  have hmono := integral_mono (hdom_slice s hsIcc hnu_s) (hnu_p.const_mul (K ^ 4)) fun q ↦
    nu_velTrunc_mul_sq_le_pow4 (fun v ↦ (hν_pos v).le) hK_nn q.2 _
  rw [integral_const_mul] at hmono
  have hle_p : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
      phaseNuNormSq d γ b M (h s) := by
    rw [phaseNuNormSq_def]
    exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := p)
      (f := fun p' ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
      (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)) hp
  exact hmono.trans (mul_le_mul_of_nonneg_left hle_p (by positivity))

private lemma spacetime_weighted_sq_of_velTrunc_inv_nu {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hG_cont : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G p.1.1 p.2.1 p.2.2))
    {C : ℝ} (_hC_nn : 0 ≤ C)
    (hbd : ∀ n : ℕ, ∃ R_n : ℝ → ℝ,
      IntervalIntegrable R_n volume 0 T ∧ (∀ s, 0 ≤ R_n s) ∧
      (∫ s in (0 : ℝ)..T, R_n s) ≤ C ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (velTruncWeight (n + 1 : ℝ) q.2 * G s q.1 q.2) ^ 2) (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (velTruncWeight (n + 1 : ℝ) q.2 * G s q.1 q.2) ^ 2) ≤ R_n s) :
    Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖r.2.2‖) ^ 2 * (G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbdν⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let μ_st : Measure (ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    (volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)
  have hmap : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Set.projIcc 0 T hT r.1, r.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hGc : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) := hG_cont.comp hmap
  let fn : ℕ → ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun n r ↦ ENNReal.ofReal ((guoCollisionFreq d γ b r.2.2)⁻¹ *
      (velTruncWeight (n + 1 : ℝ) r.2.2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2)
  let F : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal ((guoCollisionFreq d γ b r.2.2)⁻¹ *
      ((1 + ‖r.2.2‖) ^ 2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2)
  have hm_fn : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp
      (((hν_cont.comp (continuous_snd.comp continuous_snd)).inv₀
        fun r ↦ (hν_pos r.2.2).ne').measurable.mul
        ((((measurable_velTruncWeight (d := d) (n + 1 : ℝ)).comp
          (measurable_snd.comp measurable_snd)).mul hGc.measurable).pow_const 2))
  have hfn_meas : ∀ n : ℕ, AEMeasurable (fn n) μ_st := fun n ↦ (hm_fn n).aemeasurable
  have hfn_mono : ∀ r n m, n ≤ m → fn n r ≤ fn m r := fun r n m hnm ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hnm' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hnm
    have hw := velTruncWeight_mono (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)) hnm' r.2.2
    have hw_sq : (velTruncWeight (n + 1 : ℝ) r.2.2 *
        G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2 ≤
        (velTruncWeight (m + 1 : ℝ) r.2.2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (velTruncWeight_nonneg _ _) hw 2) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hw_sq (inv_nonneg.mpr (hν_pos r.2.2).le)
  have hfn_lim : ∀ᵐ r ∂μ_st,
      Tendsto (fun n : ℕ ↦ fn n r) atTop (𝓝 (F r)) := .of_forall fun r ↦ by
    have hwt : Tendsto (fun n : ℕ ↦ velTruncWeight ((n + 1 : ℕ) : ℝ) r.2.2) atTop
        (𝓝 ((1 + ‖r.2.2‖) ^ 2)) :=
      (tendsto_velTruncWeight r.2.2).comp (tendsto_add_atTop_nat 1)
    have hsq : Tendsto (fun n : ℕ ↦ (guoCollisionFreq d γ b r.2.2)⁻¹ *
        (velTruncWeight (n + 1 : ℝ) r.2.2 *
          G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2) atTop
        (𝓝 ((guoCollisionFreq d γ b r.2.2)⁻¹ *
          ((1 + ‖r.2.2‖) ^ 2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((hwt.mul_const _).pow 2).const_mul (guoCollisionFreq d γ b r.2.2)⁻¹
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have htend := lintegral_tendsto_of_tendsto_of_monotone hfn_meas
    (.of_forall fun r n m hnm ↦ hfn_mono r n m hnm) hfn_lim
  have hle_n : ∀ n : ℕ, ∫⁻ r, fn n r ∂μ_st ≤ ENNReal.ofReal C := fun n ↦ by
    obtain ⟨R_n, hRn_ii, hRn_nn, hRn_le, hae_n⟩ := hbd n
    rw [lintegral_prod _ (hm_fn n).aemeasurable]
    have houter : (∫⁻ s, ∫⁻ q, fn n (s, q) ∂(volume.prod volume)
        ∂(volume.restrict (Set.Ioc 0 T))) ≤
        ∫⁻ s, ENNReal.ofReal (R_n s) ∂(volume.restrict (Set.Ioc 0 T)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_n] with s hs hqs
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
      have heq_q : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fn n (s, q)) =
          fun q ↦ ENNReal.ofReal ((guoCollisionFreq d γ b q.2)⁻¹ *
            (velTruncWeight (n + 1 : ℝ) q.2 * G s q.1 q.2) ^ 2) := by
        ext q; dsimp only [fn]; rw [Set.projIcc_of_mem hT hsIcc]
      rw [heq_q, ← ofReal_integral_eq_lintegral_ofReal hqs.1 (.of_forall fun q ↦
        mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hqs.2
    have hRn_ioc : IntegrableOn R_n (Set.Ioc 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hRn_ii
    have heq_Rn : (∫⁻ s, ENNReal.ofReal (R_n s) ∂(volume.restrict (Set.Ioc 0 T))) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..T, R_n s) := by
      rw [intervalIntegral.integral_of_le hT,
        ofReal_integral_eq_lintegral_ofReal hRn_ioc (.of_forall fun s ↦ hRn_nn s)]
    calc ∫⁻ s, ∫⁻ q, fn n (s, q) ∂(volume.prod volume)
          ∂(volume.restrict (Set.Ioc 0 T))
        ≤ ∫⁻ s, ENNReal.ofReal (R_n s) ∂(volume.restrict (Set.Ioc 0 T)) := houter
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..T, R_n s) := heq_Rn
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hRn_le
  have hF_lt : ∫⁻ r, F r ∂μ_st < ⊤ :=
    (le_of_tendsto htend (.of_forall hle_n)).trans_lt ENNReal.ofReal_lt_top
  let f_tgt : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    (guoCollisionFreq d γ b r.2.2)⁻¹ *
      ((1 + ‖r.2.2‖) ^ 2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2
  have hF_int : Integrable f_tgt μ_st := by
    have hm : AEStronglyMeasurable f_tgt μ_st :=
      (((hν_cont.comp (continuous_snd.comp continuous_snd)).inv₀
        fun r ↦ (hν_pos r.2.2).ne').mul
        ((((continuous_const.add
          (continuous_norm.comp (continuous_snd.comp continuous_snd))).pow 2).mul
          hGc).pow 2)).aestronglyMeasurable
    have hnn_f : ∀ᵐ r ∂μ_st, 0 ≤ f_tgt r := .of_forall fun r ↦
      mul_nonneg (inv_nonneg.mpr (hν_pos r.2.2).le) (sq_nonneg _)
    exact ⟨hm, (hasFiniteIntegral_iff_ofReal (f := f_tgt) hnn_f).mpr hF_lt⟩
  have hm_tgt : AEStronglyMeasurable
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 2 * (G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2) μ_st :=
    (((continuous_const.add
      (continuous_norm.comp (continuous_snd.comp continuous_snd))).pow 2).mul
      (hGc.pow 2)).aestronglyMeasurable
  refine (hF_int.const_mul ν₁).mono' hm_tgt (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1n : (1 : ℝ) ≤ 1 + ‖r.2.2‖ := by linarith [norm_nonneg r.2.2]
  have hν_le : guoCollisionFreq d γ b r.2.2 ≤ ν₁ * (1 + ‖r.2.2‖) ^ 2 := by
    have hpow : (1 + ‖r.2.2‖) ^ γ ≤ (1 + ‖r.2.2‖) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1n (by norm_num; linarith)
    rw [Real.rpow_natCast] at hpow
    exact (hbdν r.2.2).2.trans (mul_le_mul_of_nonneg_left hpow hν₁_pos.le)
  have hν_inv_one :
      1 ≤ ν₁ * (1 + ‖r.2.2‖) ^ 2 * (guoCollisionFreq d γ b r.2.2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (hν_pos r.2.2)]
    exact hν_le
  have hsq : ((1 + ‖r.2.2‖) ^ 2 * G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2 =
      (1 + ‖r.2.2‖) ^ 2 * ((1 + ‖r.2.2‖) ^ 2 *
        (G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2) := by ring
  calc (1 + ‖r.2.2‖) ^ 2 * (G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2
      ≤ (ν₁ * (1 + ‖r.2.2‖) ^ 2 * (guoCollisionFreq d γ b r.2.2)⁻¹) *
          ((1 + ‖r.2.2‖) ^ 2 * (G (Set.projIcc 0 T hT r.1) r.2.1 r.2.2) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hν_inv_one
    _ = ν₁ * f_tgt r := by dsimp only [f_tgt]; rw [hsq]; ring

private lemma spacetime_guoLinearK_weighted_sq_integrable {d M : ℕ} (hd : 2 ≤ d)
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
        (volume.prod volume))
    {α' β' : Fin d → ℕ} (hαβ : ∑ i, α' i + ∑ i, β' i ≤ M) :
    Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β'
        (fun y w ↦ guoLinearK d γ b (h (Set.projIcc 0 T hT r.1) y) w) r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
  obtain ⟨B_M, hBM_nn, hBM⟩ := velTruncPhaseNormSq_uniform_gronwall hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom
  obtain ⟨L_K, _, hL_K_lt, _, hL_K⟩ :=
    exists_phasePartialDeriv_guoLinearK_comm_bound hd hγ₀ hγ₁ hb β'
  obtain ⟨C_Ktop, hCKtop_nn, hCKtop⟩ :=
    exists_velTruncWeight_guoLinearK_absorb hd hγ₀ hγ₁ hb (ε := 1) one_pos
  choose C_Ksub hCKsub_nn hCKsub using
    fun t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) ↦
      exists_velTruncWeight_guoKSplit_sqrtM_deriv_absorb hd hγ₀ hγ₁ hb t.1 t.2.1
        (ε := 1) one_pos
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hDF_K := isDuhamelForcing_guoLinearK hd hγ₀ hγ₁ hb hh hh_fin hh_bd
  have hI_N_nn : 0 ≤ ∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b M (h s) :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M _
  let I_N : ℝ := ∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b M (h s)
  let C_sub_sum : ℝ := (L_K.map C_Ksub).sum
  have hCsub_nn : 0 ≤ C_sub_sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hCKsub_nn t
  let C_D : ℝ := 2 + 2 * (L_K.length : ℝ) ^ 2
  let C_A : ℝ := 2 * C_Ktop + 2 * (L_K.length : ℝ) * C_sub_sum
  let C_tot : ℝ := C_D * B_M + C_A * (I_N + T * B_M)
  have hCtot_nn : 0 ≤ C_tot := by positivity
  have hG_cont : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (h p.1.1 y) w) p.2.1 p.2.2) :=
    hDF_K.cont_deriv α' β'
  refine spacetime_weighted_sq_of_velTrunc_inv_nu hd hγ₀ hγ₁ hb hT
    (fun s y w ↦ phasePartialDeriv α' β' (fun y' w' ↦ guoLinearK d γ b (h s y') w') y w)
    hG_cont hCtot_nn ?_
  intro n
  let K : ℝ := (n + 1 : ℝ)
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hI_nu_p : ∀ p ∈ phaseMultiIndices d M,
      IntervalIntegrable (fun s ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        volume 0 T := fun p hp ↦
    intervalIntegrable_velTrunc_nu_sq_of_ae hd hγ₀ hγ₁ hb hT hK hh hh_nu_ae hh_nu_int hp
  let D_sum : ℝ → ℝ := fun s ↦ ∑ p ∈ phaseMultiIndices d M,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
  let R_n : ℝ → ℝ := fun s ↦ C_D * D_sum s + C_A * (phaseNuNormSq d γ b M (h s) + B_M)
  have hD_ii : IntervalIntegrable D_sum volume 0 T :=
    (IntervalIntegrable.sum (phaseMultiIndices d M) fun p hp ↦ hI_nu_p p hp).congr_ae
      (.of_forall fun s ↦ Finset.sum_apply s (phaseMultiIndices d M) _)
  have hRn_ii : IntervalIntegrable R_n volume 0 T :=
    (hD_ii.const_mul C_D).add ((hh_nu_int.add intervalIntegrable_const).const_mul C_A)
  have hRn_nn : ∀ s, 0 ≤ R_n s := fun s ↦ by
    have hD_nn : 0 ≤ D_sum s := Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)
    have hN_nn : 0 ≤ phaseNuNormSq d γ b M (h s) := phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M _
    positivity
  have hRn_le : (∫ s in (0 : ℝ)..T, R_n s) ≤ C_tot := by
    have h1 := (hBM hK).2
    have hD_int_eq : (∫ s in (0 : ℝ)..T, D_sum s) =
        ∑ p ∈ phaseMultiIndices d M, ∫ s in (0 : ℝ)..T,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 :=
      intervalIntegral.integral_finsetSum hI_nu_p
    rw [intervalIntegral.integral_add (hD_ii.const_mul C_D)
      ((hh_nu_int.add intervalIntegrable_const).const_mul C_A),
      intervalIntegral.integral_const_mul, hD_int_eq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hh_nu_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [C_tot, I_N]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) le_rfl
  refine ⟨R_n, hRn_ii, hRn_nn, hRn_le, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_nu_ae] with s hs hnu_s
  have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
  have hH_sm := hh.smooth s hsIcc
  have hH_fin := hh_fin s hsIcc
  have hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k (h s) :=
    fun k ↦ hasPhaseBoundedDerivs_of_infty hH_sm hH_fin k
  have hnu_sub : HasPhaseNuNorm d γ b (∑ i, α' i + ∑ i, β' i) (h s) := fun p hp ↦
    hnu_s p (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hαβ))
  have hcomm := (hL_K α' hH_sm hH_fin hnu_sub).1
  let φ := phasePartialDeriv α' β' (h s)
  have hφ_sm : IsPhaseSmooth d 1 φ :=
    IsPhaseSmooth.phasePartialDeriv_smooth α' β' hH_sm.of_infty
  have hφ_bd : HasPhaseBoundedDerivs d 0 φ := (hH_bdd _).phasePartialDeriv_bdd α' β'
  have hK_c : Continuous (Function.uncurry fun x v ↦ guoLinearK d γ b (φ x) v) :=
    (isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb 0 hφ_bd).continuous
  have hKtop_lift := phase_velTruncWeight_inv_nu_lift hd hγ₀ hγ₁ hb hK
    hK_c.aestronglyMeasurable hφ_sm.continuous
    (hnu_s (α', β') (mem_phaseMultiIndices.mpr hαβ))
    (integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hαβ)
    fun x hx_gm hx_sq ↦ by
      obtain ⟨Mg, hMg_nn, hMg⟩ := hφ_bd.2 0 0 (by simp)
      exact hCKtop hK hMg_nn
        (hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        (fun w ↦ by simpa [phasePartialDeriv_zero_zero] using hMg x w) hx_gm hx_sq
  let D_p : ((Fin d → ℕ) × (Fin d → ℕ)) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
  have hbound_p : ∀ p : (Fin d → ℕ) × (Fin d → ℕ),
      ∑ i, p.1 i + ∑ i, p.2 i ≤ M →
      D_p p ≤ D_sum s ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
        phaseNuNormSq d γ b M (h s) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤ B_M := fun p hp ↦ by
    have hd1 : D_p p ≤ D_sum s :=
      Finset.single_le_sum (s := phaseMultiIndices d M) (a := p) (f := D_p)
        (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (mem_phaseMultiIndices.mpr hp)
    have hn1 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
        phaseNuNormSq d γ b M (h s) := by
      rw [phaseNuNormSq_def]
      exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := p)
        (f := fun p' ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
        (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (mem_phaseMultiIndices.mpr hp)
    have hsq1 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤ B_M := by
      have hint_w := integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK hH_sm hH_fin hp
      have hint_0 := integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hp
      have hmono := integral_mono hint_0 hint_w fun q ↦ by
        have hw1 : (1 : ℝ) ≤ (velTruncWeight K q.2) ^ 2 :=
          one_le_pow₀ (one_le_velTruncWeight hK q.2)
        calc (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2
            = 1 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 := (one_mul _).symm
          _ ≤ (velTruncWeight K q.2) ^ 2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 :=
              mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
          _ = (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 :=
              (mul_pow _ _ _).symm
      rw [← Measure.volume_eq_prod] at hmono
      have hV : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) ≤
          velTruncPhaseNormSq d M K (h s) := by
        rw [velTruncPhaseNormSq_def]
        exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := p)
          (f := fun p' ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K q.2 * phasePartialDeriv p'.1 p'.2 (h s) q.1 q.2) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (mem_phaseMultiIndices.mpr hp)
      exact hmono.trans (hV.trans ((hBM hK).1 s hsIcc))
    exact ⟨hd1, hn1, hsq1⟩
  have hKtop_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2) ≤
      D_sum s + C_Ktop * (phaseNuNormSq d γ b M (h s) + B_M) := by
    obtain ⟨hd1, hn1, hsq1⟩ := hbound_p (α', β') hαβ
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hn1 hsq1) hCKtop_nn
    linarith [hKtop_lift.2.2]
  have hQM := hasQMDecay_sqrt_standardMaxwellian d
  have hsub_lift : ∀ t ∈ L_K,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α' t.2.2 (h s) q.1) q.2) ^ 2) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α' t.2.2 (h s) q.1) q.2) ^ 2) ≤
        D_sum s + C_Ksub t * (phaseNuNormSq d γ b M (h s) + B_M) := fun t ht ↦ by
    have hlt := hL_K_lt t ht
    have hord_t : ∑ i, α' i + ∑ i, t.2.2 i ≤ M := by omega
    let ψ := phasePartialDeriv α' t.2.2 (h s)
    have hψ_sm : IsPhaseSmooth d 0 ψ :=
      IsPhaseSmooth.phasePartialDeriv_smooth α' t.2.2 hH_sm.of_infty
    have hψ_bd : HasPhaseBoundedDerivs d 0 ψ := (hH_bdd _).phasePartialDeriv_bdd α' t.2.2
    have hsplit_c : Continuous (Function.uncurry fun x v ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (ψ x) v) :=
      continuous_guoKSplit_phase' hd hγ₀ hγ₁ hb (hQM.velOnlyMultiDeriv t.1)
        (hQM.velOnlyMultiDeriv t.2.1) hψ_bd
        (fun x ↦ hasBoundedVelDerivs_phasePartialDeriv hH_sm hH_fin α' t.2.2 x)
    have hres := phase_velTruncWeight_inv_nu_lift hd hγ₀ hγ₁ hb hK
      hsplit_c.aestronglyMeasurable
      hψ_sm.continuous (hnu_s (α', t.2.2) (mem_phaseMultiIndices.mpr hord_t))
      (integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hord_t)
      fun x hx_gm hx_sq ↦ by
        obtain ⟨Mg, hMg_nn, hMg⟩ := hψ_bd.2 0 0 (by simp)
        exact hCKsub t hK hMg_nn
          (hψ_sm.continuous.comp (continuous_const.prodMk continuous_id)).measurable
          (fun w ↦ by simpa [phasePartialDeriv_zero_zero] using hMg x w) hx_gm hx_sq
    refine ⟨hres.1, hres.2.2.trans ?_⟩
    obtain ⟨hd1, hn1, hsq1⟩ := hbound_p (α', t.2.2) hord_t
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hn1 hsq1) (hCKsub_nn t)
    linarith
  let f_top : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2
  let f_sub : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) →
      UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun t q ↦
    (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α' t.2.2 (h s) q.1) q.2) ^ 2
  have hL_list_bd : ∀ M' : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)),
      (∀ t ∈ M', Integrable (f_sub t) (volume.prod volume) ∧
        (∫ q, f_sub t q ∂(volume.prod volume)) ≤
          D_sum s + C_Ksub t * (phaseNuNormSq d γ b M (h s) + B_M)) →
      Integrable (fun q ↦ (M'.map fun t ↦ f_sub t q).sum) (volume.prod volume) ∧
      (∫ q, (M'.map fun t ↦ f_sub t q).sum ∂(volume.prod volume)) ≤
        (M'.length : ℝ) * D_sum s +
          (M'.map C_Ksub).sum * (phaseNuNormSq d γ b M (h s) + B_M) := by
    intro M' hM'
    induction M' with
    | nil =>
      refine ⟨?_, by simp⟩
      change Integrable (fun _ ↦ (0 : ℝ)) (volume.prod volume)
      exact integrable_zero _ _ _
    | cons hdM tlM ihM =>
      have hhd := hM' hdM (List.mem_cons_self ..)
      have htl := ihM fun t ht ↦ hM' t (List.mem_cons_of_mem _ ht)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      refine ⟨hhd.1.add htl.1, ?_⟩
      rw [integral_add hhd.1 htl.1]
      linarith [hhd.2, htl.2]
  have hL_res := hL_list_bd L_K fun t ht ↦ hsub_lift t ht
  have hsum_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * f_top q + 2 * (L_K.length : ℝ) * (L_K.map fun t ↦ f_sub t q).sum)
      (volume.prod volume) :=
    (hKtop_lift.1.const_mul 2).add (hL_res.1.const_mul _)
  have hdom_q : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 *
        phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (h s y) w) q.1 q.2) ^ 2 ≤
      2 * f_top q + 2 * (L_K.length : ℝ) * (L_K.map fun t ↦ f_sub t q).sum := fun q ↦ by
    rw [hcomm q.1 q.2]
    have hmul_sum : velTruncWeight K q.2 * (guoLinearK d γ b (φ q.1) q.2 +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α' t.2.2 (h s) q.1) q.2).sum) =
        velTruncWeight K q.2 * guoLinearK d γ b (φ q.1) q.2 +
          (L_K.map fun t ↦ velTruncWeight K q.2 * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α' t.2.2 (h s) q.1) q.2).sum := by
      rw [mul_add, List.sum_map_mul_left]
    have hsq_list : ∀ L : List ℝ,
        L.sum ^ 2 ≤ (L.length : ℝ) * (L.map fun x ↦ x ^ 2).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
        have h2a : 2 * a * t.sum ≤ (t.length : ℝ) * a ^ 2 + (t.map fun x ↦ x ^ 2).sum := by
          clear ih
          induction t with
          | nil => simp
          | cons b t' iht =>
            simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
            nlinarith [sq_nonneg (a - b)]
        nlinarith
    have h2 : (velTruncWeight K q.2 * (guoLinearK d γ b (φ q.1) q.2 +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α' t.2.2 (h s) q.1) q.2).sum)) ^ 2 ≤
        2 * (velTruncWeight K q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2 +
          2 * (L_K.length : ℝ) * (L_K.map fun t ↦ (velTruncWeight K q.2 * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α' t.2.2 (h s) q.1) q.2) ^ 2).sum := by
      rw [hmul_sum]
      have h_ab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      have hL := hsq_list (L_K.map fun t ↦ velTruncWeight K q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α' t.2.2 (h s) q.1) q.2)
      rw [List.length_map, List.map_map] at hL
      simp only [Function.comp_def] at hL
      exact (h_ab _ _).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring)))
    have hmul_inv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (hν_pos q.2).le)
    refine hmul_inv.trans_eq ?_
    dsimp only [f_top, f_sub]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (guoCollisionFreq d γ b q.2)⁻¹ (2 * _),
      mul_assoc (2 * (L_K.length : ℝ)), List.sum_map_mul_left]
    ring
  have hm_lhs : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 *
        phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (h s y) w) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    (((hν_cont.comp continuous_snd).inv₀ fun q ↦ (hν_pos q.2).ne').aestronglyMeasurable.mul
      ((((continuous_velTruncWeight K).comp continuous_snd).mul
        (hG_cont.comp ((continuous_const (y := (⟨s, hsIcc⟩ : Set.Icc (0 : ℝ) T))).prodMk
          continuous_id))).pow 2).aestronglyMeasurable)
  have hInt_s : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 *
        phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (h s y) w) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    hsum_int.mono' hm_lhs (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))]
      exact hdom_q q)
  refine ⟨hInt_s, ?_⟩
  have hmono_q := integral_mono hInt_s hsum_int hdom_q
  rw [← Measure.volume_eq_prod] at hmono_q hKtop_lift hL_res
  rw [integral_add (hKtop_lift.1.const_mul 2) (hL_res.1.const_mul _),
    integral_const_mul, integral_const_mul] at hmono_q
  have h1 := mul_le_mul_of_nonneg_left hKtop_le (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hL_res.2 (by positivity : 0 ≤ 2 * (L_K.length : ℝ))
  refine hmono_q.trans ((add_le_add h1 h2).trans_eq ?_)
  dsimp only [R_n, C_D, C_A, C_sub_sum]
  ring

private lemma spacetime_guoGammaWith_weighted_sq_integrable {d M : ℕ} (hd : 2 ≤ d)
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
        (volume.prod volume))
    {α' β' : Fin d → ℕ} (hαβ : ∑ i, α' i + ∑ i, β' i ≤ M) :
    Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β'
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (h (Set.projIcc 0 T hT r.1) y)
          (h (Set.projIcc 0 T hT r.1) y) w) r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
  obtain ⟨B_M, hBM_nn, hBM⟩ := velTruncPhaseNormSq_uniform_gronwall hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom
  obtain ⟨C_Γ, hCΓ_nn, hCΓ⟩ :=
    exists_velTruncWeight_guoGamma_thetaR_phase_nuInv_le hd hM hγ₀ hγ₁ hb α' β' hαβ
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hDF_Γ := isDuhamelForcing_guoGammaWith hd hγ₀ hγ₁ hb hth_m hth_bd hh hh hh_bd hh_bd
  have hG_cont : Continuous (fun p : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α' β' (fun y w ↦ guoGammaWith d γ b (thetaR γ R)
        (h p.1.1 y) (h p.1.1 y) w) p.2.1 p.2.2) :=
    hDF_Γ.cont_deriv α' β'
  let C_tot : ℝ := T * (2 * C_Γ * R ^ (2 * γ) * B_M * C_HM)
  have hCtot_nn : 0 ≤ C_tot := by positivity
  refine spacetime_weighted_sq_of_velTrunc_inv_nu hd hγ₀ hγ₁ hb hT
    (fun s y w ↦ phasePartialDeriv α' β'
      (fun y' w' ↦ guoGammaWith d γ b (thetaR γ R) (h s y') (h s y') w') y w)
    hG_cont hCtot_nn ?_
  intro n
  let K : ℝ := (n + 1 : ℝ)
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let R_n : ℝ → ℝ := fun _ ↦ 2 * C_Γ * R ^ (2 * γ) * B_M * C_HM
  refine ⟨R_n, intervalIntegrable_const, fun _ ↦ by positivity, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hΓ := hCΓ hR hK (hh.smooth s hsIcc) (hh_fin s hsIcc)
      (hh.smooth s hsIcc) (hh_fin s hsIcc)
    refine ⟨hΓ.1, hΓ.2.trans ?_⟩
    have hB := (hBM hK).1 s hsIcc
    have hH := hh_hm s hsIcc
    dsimp only [R_n]
    have hmul : C_Γ * R ^ (2 * γ) *
        (velTruncPhaseNormSq d M K (h s) * phaseNormSq d M (h s) +
          phaseNormSq d M (h s) * velTruncPhaseNormSq d M K (h s)) ≤
        C_Γ * R ^ (2 * γ) * (B_M * C_HM + C_HM * B_M) := by
      have h1 : velTruncPhaseNormSq d M K (h s) * phaseNormSq d M (h s) ≤ B_M * C_HM :=
        mul_le_mul hB hH (phaseNormSq_nonneg d M (h s)) hBM_nn
      have h2 : phaseNormSq d M (h s) * velTruncPhaseNormSq d M K (h s) ≤ C_HM * B_M :=
        mul_le_mul hH hB (velTruncPhaseNormSq_nonneg d M K (h s)) hCHM
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (mul_nonneg hCΓ_nn (Real.rpow_nonneg hR.le _))
    exact hmul.trans_eq (by ring)

private lemma six_term_sq_combine
    {w a1 a2 a3 a4 a5 a6 k1 k2 k3 k4 t1 t2 t3 t4 t5 t6 K : ℝ}
    (hk1 : k1 ≤ K / 6) (hk2 : k2 ≤ K / 6)
    (hk3 : k3 ≤ K / 6) (hk4 : k4 ≤ K / 6) (hk56 : 1 ≤ K / 6)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (ht5 : 0 ≤ t5) (ht6 : 0 ≤ t6)
    (hb1 : w ^ 2 * a1 ^ 2 ≤ k1 * t1) (hb2 : w ^ 2 * a2 ^ 2 ≤ k2 * t2)
    (hb3 : w ^ 2 * a3 ^ 2 ≤ k3 * t3) (hb4 : w ^ 2 * a4 ^ 2 ≤ k4 * t4)
    (ht5_eq : w ^ 2 * a5 ^ 2 = t5) (ht6_eq : w ^ 2 * a6 ^ 2 = t6) :
    w ^ 2 * (-(a1 + a2) - (a3 + a4 - a5) + a6) ^ 2 ≤
      K * (t1 + t2 + t3 + t4 + t5 + t6) := by
  have hid : 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) -
      (-(a1 + a2) - (a3 + a4 - a5) + a6) ^ 2 =
      (a1 - a2) ^ 2 + (a1 - a3) ^ 2 + (a1 - a4) ^ 2 + (a1 + a5) ^ 2 +
      (a1 + a6) ^ 2 + (a2 - a3) ^ 2 + (a2 - a4) ^ 2 + (a2 + a5) ^ 2 +
      (a2 + a6) ^ 2 + (a3 - a4) ^ 2 + (a3 + a5) ^ 2 + (a3 + a6) ^ 2 +
      (a4 + a5) ^ 2 + (a4 + a6) ^ 2 + (a5 - a6) ^ 2 := by ring
  have h6 : (-(a1 + a2) - (a3 + a4 - a5) + a6) ^ 2 ≤
      6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) := by
    have hnn : 0 ≤ 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) -
        (-(a1 + a2) - (a3 + a4 - a5) + a6) ^ 2 := by
      rw [hid]; positivity
    linarith only [hnn]
  have hpt : w ^ 2 * (-(a1 + a2) - (a3 + a4 - a5) + a6) ^ 2 ≤
      6 * (w ^ 2 * a1 ^ 2 + w ^ 2 * a2 ^ 2 + w ^ 2 * a3 ^ 2 +
        w ^ 2 * a4 ^ 2 + w ^ 2 * a5 ^ 2 + w ^ 2 * a6 ^ 2) :=
    (mul_le_mul_of_nonneg_left h6 (sq_nonneg w)).trans_eq (by ring)
  have hc1 := hb1.trans (mul_le_mul_of_nonneg_right hk1 ht1)
  have hc2 := hb2.trans (mul_le_mul_of_nonneg_right hk2 ht2)
  have hc3 := hb3.trans (mul_le_mul_of_nonneg_right hk3 ht3)
  have hc4 := hb4.trans (mul_le_mul_of_nonneg_right hk4 ht4)
  have hc5 : w ^ 2 * a5 ^ 2 ≤ (K / 6) * t5 := by
    rw [ht5_eq]; exact le_mul_of_one_le_left ht5 hk56
  have hc6 : w ^ 2 * a6 ^ 2 ≤ (K / 6) * t6 := by
    rw [ht6_eq]; exact le_mul_of_one_le_left ht6 hk56
  linarith only [hpt, hc1, hc2, hc3, hc4, hc5, hc6]

private lemma pde_rhs_pt_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} {α' β' : Fin d → ℕ}
    {S : Finset ((Fin d → ℕ) × (Fin d → ℕ))}
    {c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    (hS_eq : ∀ {ν H}, ContDiff ℝ ∞ ν → IsPhaseSmooth d ∞ H →
      ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
        phasePartialDeriv α' β' (fun y w ↦ ν w * H y w) x v =
          ν v * phasePartialDeriv α' β' H x v +
            ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 ν v * phasePartialDeriv α' p.2 H x v)
    {ν₁ : ℝ} (_hν₁_pos : 0 < ν₁)
    (hν_le1 : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖))
    {C_ν : (Fin d → ℕ) × (Fin d → ℕ) → ℝ} (hCν_nn : ∀ p, 0 ≤ C_ν p)
    (hCν_bd : ∀ p v,
      |velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| ≤ C_ν p * guoCollisionFreq d γ b v)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) H) x v) ^ 2 ≤
      (6 * max (max ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d))
        (max (ν₁ ^ 2)
          (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1))) *
      ((∑ i : Fin d,
          (1 + ‖v‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1) β' H x v) ^ 2) +
       (∑ i : Fin d, (1 + ‖v‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1)
         (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2) +
       ((1 + ‖v‖) ^ 4 * (phasePartialDeriv α' β' H x v) ^ 2) +
       (∑ p ∈ S, (1 + ‖v‖) ^ 4 * (phasePartialDeriv α' p.2 H x v) ^ 2) +
       ((1 + ‖v‖) ^ 2 *
         (phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (H y) w) x v) ^ 2) +
       ((1 + ‖v‖) ^ 2 * (phasePartialDeriv α' β'
         (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v) ^ 2)) := by
  have h1n : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hpde := congrFun (congrFun (phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hth_m hth_bd
    α' β' hH_sm hH_bdd) x) v
  have htr := congrFun (congrFun (phasePartialDeriv_transportOp α' β' hH_sm.of_infty) x) v
  have hL_pt : phasePartialDeriv α' β' (fun y w ↦ guoLinearL d γ b (H y) w) x v =
      guoCollisionFreq d γ b v * phasePartialDeriv α' β' H x v +
        (∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α' p.2 H x v) -
        phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (H y) w) x v := by
    have heqL : (fun y w ↦ guoLinearL d γ b (H y) w) =
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) -
          (fun y w ↦ guoLinearK d γ b (H y) w) := by
      ext y w; dsimp only [Pi.sub_apply]
      linarith [guoLinearK_eq_nu_mul_sub_L d γ b (H y) w]
    have hν_sm : IsPhaseSmooth d (∑ i, α' i + ∑ i, β' i : ℕ)
        (fun _ w ↦ guoCollisionFreq d γ b w) :=
      fun _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
        (by exact_mod_cast le_top)).comp contDiff_snd
    have h1 : IsPhaseSmooth d (∑ i, α' i + ∑ i, β' i : ℕ)
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) := hν_sm.mul hH_sm.of_infty
    have h2 : IsPhaseSmooth d (∑ i, α' i + ∑ i, β' i : ℕ)
        (fun y w ↦ guoLinearK d γ b (H y) w) :=
      (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin).of_infty
    rw [heqL, phasePartialDeriv_sub α' β' h1 h2]
    dsimp only [Pi.sub_apply]
    rw [hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hH_sm x v]
  have htr_sum : transportOp (phasePartialDeriv α' β' H) x v =
      ∑ i : Fin d, v i * phasePartialDeriv (α' + Pi.single i 1) β' H x v := by
    rw [transportOp_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← phasePartialDeriv_add_single_left_sharp α' β' i (hH_sm.of_infty)]
  rw [hpde, htr, htr_sum, hL_pt]
  let t1 := ∑ i : Fin d,
    (1 + ‖v‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1) β' H x v) ^ 2
  let t2 := ∑ i : Fin d, (1 + ‖v‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1)
    (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2
  let t3 := (1 + ‖v‖) ^ 4 * (phasePartialDeriv α' β' H x v) ^ 2
  let t4 := ∑ p ∈ S, (1 + ‖v‖) ^ 4 * (phasePartialDeriv α' p.2 H x v) ^ 2
  let t5 := (1 + ‖v‖) ^ 2 *
    (phasePartialDeriv α' β' (fun y w ↦ guoLinearK d γ b (H y) w) x v) ^ 2
  let t6 := (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' β'
    (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v) ^ 2
  let K_rhs : ℝ := 6 * max (max ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d))
    (max (ν₁ ^ 2) (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1))
  have hsq_fin : ∀ {ι : Type} (s' : Finset ι) (g : ι → ℝ),
      (∑ i ∈ s', g i) ^ 2 ≤ (s'.card : ℝ) * ∑ i ∈ s', (g i) ^ 2 := fun s' g ↦
    sq_sum_le_card_mul_sum_sq_diff s' g
  have hb1 : (1 + ‖v‖) ^ 2 *
      (∑ i : Fin d, v i * phasePartialDeriv (α' + Pi.single i 1) β' H x v) ^ 2 ≤
      (d : ℝ) * t1 := by
    have hs1 := hsq_fin Finset.univ fun i : Fin d ↦
      v i * phasePartialDeriv (α' + Pi.single i 1) β' H x v
    rw [Finset.card_univ, Fintype.card_fin] at hs1
    refine (mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm ((1 + ‖v‖) ^ 2) (d : ℝ), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [mul_pow]
    have hvi : (v i) ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
      have h1 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      calc (v i) ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ (1 + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvi (sq_nonneg _))
      (sq_nonneg _)).trans_eq (by ring)
  have hb2 : (1 + ‖v‖) ^ 2 * (∑ i : Fin d,
      (β' i : ℝ) * phasePartialDeriv (α' + Pi.single i 1)
        (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2 ≤
      ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d) * t2 := by
    have hs2 := hsq_fin Finset.univ fun i : Fin d ↦ (β' i : ℝ) *
      phasePartialDeriv (α' + Pi.single i 1) (fun k ↦ if k = i then β' k - 1 else β' k) H x v
    rw [Finset.card_univ, Fintype.card_fin] at hs2
    have h2_le4 : (1 + ‖v‖) ^ 2 ≤ (1 + ‖v‖) ^ 4 := pow_le_pow_right₀ h1n (by norm_num)
    have hsum_bd : ∑ i : Fin d, ((β' i : ℝ) * phasePartialDeriv (α' + Pi.single i 1)
        (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2 ≤
        (∑ i : Fin d, (β' i : ℝ) ^ 2) * ∑ i : Fin d, (phasePartialDeriv (α' + Pi.single i 1)
          (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j : Fin d ↦ (β' j : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg (1 + ‖v‖))
    have hm2 := mul_le_mul h2_le4 (mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg d))
      (by positivity) (by positivity)
    refine (hm1.trans hm2).trans_eq ?_
    calc (1 + ‖v‖) ^ 4 * ((d : ℝ) * ((∑ i : Fin d, (β' i : ℝ) ^ 2) *
          ∑ i : Fin d, (phasePartialDeriv (α' + Pi.single i 1)
            (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2))
        = ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d) *
            ((1 + ‖v‖) ^ 4 * ∑ i : Fin d, (phasePartialDeriv (α' + Pi.single i 1)
              (fun k ↦ if k = i then β' k - 1 else β' k) H x v) ^ 2) := by ring
      _ = ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d) * t2 := by
            dsimp only [t2]; rw [Finset.mul_sum]
  have hb3 : (1 + ‖v‖) ^ 2 *
      (guoCollisionFreq d γ b v * phasePartialDeriv α' β' H x v) ^ 2 ≤ ν₁ ^ 2 * t3 := by
    have hνsq : (guoCollisionFreq d γ b v) ^ 2 ≤ ν₁ ^ 2 * (1 + ‖v‖) ^ 2 :=
      (pow_le_pow_left₀ (guoNu_pos hd hγ₀ hγ₁ hb v).le (hν_le1 v) 2).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hνsq (sq_nonneg (phasePartialDeriv α' β' H x v)))
      (sq_nonneg (1 + ‖v‖))
    rw [mul_pow]
    exact hm.trans_eq (by dsimp only [t3]; ring)
  have hb4 : (1 + ‖v‖) ^ 2 * (∑ p ∈ S, c p *
      velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v * phasePartialDeriv α' p.2 H x v) ^ 2 ≤
      ((S.card : ℝ) * ∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) * t4 := by
    have hs4 := hsq_fin S fun p ↦ c p *
      velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v * phasePartialDeriv α' p.2 H x v
    have hterm : ∀ p ∈ S, (c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        phasePartialDeriv α' p.2 H x v) ^ 2 ≤
        (|c p| * C_ν p * ν₁) ^ 2 *
          ((1 + ‖v‖) ^ 2 * (phasePartialDeriv α' p.2 H x v) ^ 2) :=
        fun p _ ↦ by
      have hcd : |c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| ≤
          |c p| * C_ν p * ν₁ * (1 + ‖v‖) := by
        rw [abs_mul]
        calc |c p| * |velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v|
            ≤ |c p| * (C_ν p * (ν₁ * (1 + ‖v‖))) :=
              mul_le_mul_of_nonneg_left
                ((hCν_bd p v).trans (mul_le_mul_of_nonneg_left (hν_le1 v) (hCν_nn p)))
                (abs_nonneg _)
          _ = |c p| * C_ν p * ν₁ * (1 + ‖v‖) := by ring
      have hcd2 : (c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v) ^ 2 ≤
          (|c p| * C_ν p * ν₁) ^ 2 * (1 + ‖v‖) ^ 2 := by
        rw [← sq_abs (c p * _)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hcd 2).trans_eq (by ring)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hcd2 (sq_nonneg _)).trans_eq (by ring)
    have hsum4 : ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        phasePartialDeriv α' p.2 H x v) ^ 2 ≤
        (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) *
          (∑ p ∈ S, (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' p.2 H x v) ^ 2) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact Finset.single_le_sum
        (f := fun q ↦ (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' q.2 H x v) ^ 2)
        (fun _ _ ↦ by positivity) hp
    have h2_t4 : (1 + ‖v‖) ^ 2 *
        (∑ p ∈ S, (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' p.2 H x v) ^ 2) = t4 := by
      dsimp only [t4]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hm := mul_le_mul_of_nonneg_left
      (hs4.trans (mul_le_mul_of_nonneg_left hsum4 (Nat.cast_nonneg _)))
      (sq_nonneg (1 + ‖v‖))
    refine hm.trans_eq ?_
    calc (1 + ‖v‖) ^ 2 * ((S.card : ℝ) *
          ((∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) *
            ∑ p ∈ S, (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' p.2 H x v) ^ 2))
        = ((S.card : ℝ) * ∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) *
            ((1 + ‖v‖) ^ 2 *
              ∑ p ∈ S, (1 + ‖v‖) ^ 2 * (phasePartialDeriv α' p.2 H x v) ^ 2) := by ring
      _ = ((S.card : ℝ) * ∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) * t4 := by rw [h2_t4]
  have ht_nn : 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧ 0 ≤ t5 ∧ 0 ≤ t6 :=
    ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, Finset.sum_nonneg fun _ _ ↦ by positivity,
     by positivity, Finset.sum_nonneg fun _ _ ↦ by positivity, by positivity, by positivity⟩
  have hk_c : (d : ℝ) ≤ K_rhs / 6 ∧ (∑ i : Fin d, (β' i : ℝ) ^ 2) * d ≤ K_rhs / 6 ∧
      ν₁ ^ 2 ≤ K_rhs / 6 ∧
      (S.card : ℝ) * ∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2 ≤ K_rhs / 6 ∧
      1 ≤ K_rhs / 6 := by
    have hM1 := le_max_left ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d)
    have hM2 := le_max_right ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d)
    have hM3 := le_max_left (ν₁ ^ 2)
      (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1)
    have hM4 := le_max_right (ν₁ ^ 2)
      (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1)
    have hM5 := le_max_left
      ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) (1 : ℝ)
    have hM6 := le_max_right
      ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) (1 : ℝ)
    have hL := le_max_left (max ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d))
      (max (ν₁ ^ 2) (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1))
    have hR := le_max_right (max ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d))
      (max (ν₁ ^ 2) (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1))
    dsimp only [K_rhs]
    refine ⟨by linarith only [hM1, hL], by linarith only [hM2, hL],
      by linarith only [hM3, hR], by linarith only [hM4, hM5, hR],
      by linarith only [hM4, hM6, hR]⟩
  exact six_term_sq_combine hk_c.1 hk_c.2.1 hk_c.2.2.1 hk_c.2.2.2.1 hk_c.2.2.2.2
    ht_nn.1 ht_nn.2.1 ht_nn.2.2.1 ht_nn.2.2.2.1 ht_nn.2.2.2.2.1 ht_nn.2.2.2.2.2
    hb1 hb2 hb3 hb4 rfl rfl

lemma spacetime_weighted_pde_rhs_integrable {d M : ℕ} (hd : 2 ≤ d)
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
        (volume.prod volume))
    {α' β' : Fin d → ℕ} (hαβ : ∑ i, α' i + ∑ i, β' i + 1 ≤ M) :
    Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β'
        (guoPdeRhs d γ b (thetaR γ R) (h (Set.projIcc 0 T hT r.1))) r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
  have hαβM : ∑ i, α' i + ∑ i, β' i ≤ M := by omega
  obtain ⟨_, _, hC4⟩ := vel_four_moment_of_uniform_gronwall hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom
  let μ_st := (volume.restrict (Set.Ioc 0 T)).prod
    (volume.prod volume : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
  have hMom_st : ∀ p : (Fin d → ℕ) × (Fin d → ℕ), ∑ i, p.1 i + ∑ i, p.2 i ≤ M →
      Integrable (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 4 * (phasePartialDeriv p.1 p.2
          (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2) μ_st :=
    fun p hp ↦ hC4.2 p (mem_phaseMultiIndices.mpr hp)
  have hLinK_st := spacetime_guoLinearK_weighted_sq_integrable hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom hαβM
  have hGamma_st := spacetime_guoGammaWith_weighted_sq_integrable hd hM hγ₀ hγ₁ hb
    hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom hαβM
  obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α' β'
  choose C_ν hCν_nn hCν_bd using fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    exists_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb p.1
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbdν⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
  have hν_le1 : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) := fun v ↦ by
    have h1n : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
    have hpow : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ ((1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1n (by norm_num; linarith)
    rw [Real.rpow_natCast, pow_one] at hpow
    exact (hbdν v).2.trans (mul_le_mul_of_nonneg_left hpow hν₁_pos.le)
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  let T1 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    ∑ i : Fin d, (1 + ‖r.2.2‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1) β'
      (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2
  let T2 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    ∑ i : Fin d, (1 + ‖r.2.2‖) ^ 4 * (phasePartialDeriv (α' + Pi.single i 1)
      (fun k ↦ if k = i then β' k - 1 else β' k) (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2
  let T3 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    (1 + ‖r.2.2‖) ^ 4 * (phasePartialDeriv α' β' (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2
  let T4 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    ∑ p ∈ S, (1 + ‖r.2.2‖) ^ 4 *
      (phasePartialDeriv α' p.2 (h (Set.projIcc 0 T hT r.1)) r.2.1 r.2.2) ^ 2
  let T5 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β'
      (fun y w ↦ guoLinearK d γ b (h (Set.projIcc 0 T hT r.1) y) w) r.2.1 r.2.2) ^ 2
  let T6 : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
    (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β'
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R)
        (h (Set.projIcc 0 T hT r.1) y) (h (Set.projIcc 0 T hT r.1) y) w) r.2.1 r.2.2) ^ 2
  have hT1_int : Integrable T1 μ_st :=
    integrable_finset_sum_macro (Finset.univ : Finset (Fin d)) fun i _ ↦ by
      refine hMom_st (α' + Pi.single i 1, β') ?_
      have hsi : ∑ k, (α' + Pi.single i 1 : Fin d → ℕ) k = ∑ k, α' k + 1 := by
        have : (fun k : Fin d ↦ (α' + Pi.single i 1 : Fin d → ℕ) k) =
            fun k ↦ α' k + (Pi.single i 1 : Fin d → ℕ) k := rfl
        rw [this, Finset.sum_add_distrib]; simp
      change ∑ k, (α' + Pi.single i 1 : Fin d → ℕ) k + ∑ k, β' k ≤ M
      rw [hsi]; omega
  have hT2_int : Integrable T2 μ_st :=
    integrable_finset_sum_macro (Finset.univ : Finset (Fin d)) fun i _ ↦ by
      refine hMom_st (α' + Pi.single i 1, fun k ↦ if k = i then β' k - 1 else β' k) ?_
      have hsi : ∑ k, (α' + Pi.single i 1 : Fin d → ℕ) k = ∑ k, α' k + 1 := by
        have : (fun k : Fin d ↦ (α' + Pi.single i 1 : Fin d → ℕ) k) =
            fun k ↦ α' k + (Pi.single i 1 : Fin d → ℕ) k := rfl
        rw [this, Finset.sum_add_distrib]; simp
      have hsb : ∑ k, (if k = i then β' k - 1 else β' k) ≤ ∑ k, β' k :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
      change ∑ k, (α' + Pi.single i 1 : Fin d → ℕ) k +
        ∑ k, (if k = i then β' k - 1 else β' k) ≤ M
      rw [hsi]; omega
  have hT3_int : Integrable T3 μ_st := hMom_st (α', β') hαβM
  have hT4_int : Integrable T4 μ_st := integrable_finset_sum_macro S fun p hp ↦ by
    have hlt := hS_lt p hp
    refine hMom_st (α', p.2) ?_
    dsimp only; omega
  let K_rhs : ℝ := 6 * max (max ((d : ℝ) * 1) ((∑ i : Fin d, (β' i : ℝ) ^ 2) * d))
    (max (ν₁ ^ 2) (max ((S.card : ℝ) * (∑ p ∈ S, (|c p| * C_ν p * ν₁) ^ 2) + 1) 1))
  have hDom_int : Integrable (fun r ↦ K_rhs * (T1 r + T2 r + T3 r + T4 r + T5 r + T6 r)) μ_st :=
    (((((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hLinK_st).add hGamma_st).const_mul _
  have hm_lhs : AEStronglyMeasurable
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 2 * (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R)
          (h (Set.projIcc 0 T hT r.1))) r.2.1 r.2.2) ^ 2) μ_st := by
    have hDF_rhs := isDuhamelForcing_guoPdeRhs hd hγ₀ hγ₁ hb hth_m hth_bd hh hh_fin hh_bd
    have hmap : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (Set.projIcc 0 T hT r.1, r.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hc_rhs := (hDF_rhs.cont_deriv α' β').comp hmap
    have h_w : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 2) :=
      (continuous_const.add (continuous_norm.comp
        (continuous_snd.comp continuous_snd))).pow 2
    exact (h_w.mul (hc_rhs.pow 2)).aestronglyMeasurable
  refine hDom_int.mono' hm_lhs (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  let s := Set.projIcc 0 T hT r.1
  have hsIcc : (s : ℝ) ∈ Set.Icc 0 T := s.2
  have hH_sm := hh.smooth s hsIcc
  have hH_fin := hh_fin s hsIcc
  have hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k (h s) :=
    fun k ↦ hasPhaseBoundedDerivs_of_infty hH_sm hH_fin k
  exact pde_rhs_pt_bound hd hγ₀ hγ₁ hb hS_eq hν₁_pos hν_le1 hCν_nn hCν_bd
    hH_sm hH_fin hH_bdd r.2.1 r.2.2

end SpacetimePdeRhs

end MeasureTheory
