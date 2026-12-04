/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicardGamma
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPdeSol

/-!
# Picard Single-Step Map, Contraction in $H^N$, and Tame Subinterval Estimates

1. Duhamel forcing for `guoS`, velocity-moment to `HasPhaseNuNorm`, Sobolev $L^\infty$ bounds,
   time-shift identity for `guoDuhamel`, and pointwise linearity/bilinearity for `guoLinearK` and
   `guoGammaWith`.
2. `IsPicardState` closure under `picardStep`.
3. Contraction of `picardStep` in weighted $H^N$ on $[0, \Delta t]$ and tame $H^m$ ($m \ge N+1$)
   subinterval step estimates.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PicardForcingAndLinearity

variable {d : ℕ}

private lemma guoCollisionFreq_pos_ps (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

lemma isDuhamelForcing_guoS_time {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d ∞ φ) :
    IsDuhamelForcing d T (fun t x v ↦ guoS d γ b t φ x v) := by
  refine ⟨fun t _ ↦ isPhaseSmooth_guoS hγ₀ hγ₁ b t hφ, fun α β ↦ ?_⟩
  let F_const : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ φ
  have hF : IsDuhamelForcing d T F_const :=
    ⟨fun _ _ ↦ hφ, fun α' β' ↦
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β' hφ.of_infty).continuous.comp
        continuous_snd⟩
  have hgs := hF.guoS_param hγ₀ hγ₁ b α β
  let z0 : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  have hmap : Continuous (fun q : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ((q.1, z0), q.2)) :=
    (continuous_fst.prodMk (continuous_const (y := z0))).prodMk continuous_snd
  simpa only [Function.comp_def, z0, sub_zero] using hgs.comp hmap

lemma hasPhaseNuNorm_of_vel_moment (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d m H)
    (hH_mom : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖ ^ 2) * (phasePartialDeriv α β H q.1 q.2) ^ 2)
        (volume.prod volume)) :
    HasPhaseNuNorm d γ b m H := by
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbd⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  intro p hp
  have hord := mem_phaseMultiIndices.mp hp
  have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv p.1 p.2 H) :=
    IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
      (hH_sm.of_le (Nat.cast_le.mpr (by simpa only [zero_add] using hord)))
  have hae : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
      (volume.prod volume) :=
    ((hν_cont.comp continuous_snd).mul (hsm_p.continuous.pow 2)).aestronglyMeasurable
  refine ((hH_mom p.1 p.2 hord).const_mul (2 * ν₁)).mono' hae (.of_forall fun q ↦ ?_)
  have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 :=
    (guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb q.2).le
  rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
  have h1 : (1 + ‖q.2‖) ^ γ ≤ 1 + ‖q.2‖ := by
    have hge : 1 ≤ 1 + ‖q.2‖ := by linarith [norm_nonneg q.2]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hγ₁
  have h2 : 1 + ‖q.2‖ ≤ 2 * (1 + ‖q.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖q.2‖ - 1)]
  have hν_le : guoCollisionFreq d γ b q.2 ≤ 2 * ν₁ * (1 + ‖q.2‖ ^ 2) :=
    (hbd q.2).2.trans (by
      calc ν₁ * (1 + ‖q.2‖) ^ γ ≤ ν₁ * (1 + ‖q.2‖) :=
            mul_le_mul_of_nonneg_left h1 hν₁_pos.le
        _ ≤ ν₁ * (2 * (1 + ‖q.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hν₁_pos.le
        _ = 2 * ν₁ * (1 + ‖q.2‖ ^ 2) := by ring)
  calc guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
      ≤ (2 * ν₁ * (1 + ‖q.2‖ ^ 2)) * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 :=
        mul_le_mul_of_nonneg_right hν_le (sq_nonneg _)
    _ = (2 * ν₁) * ((1 + ‖q.2‖ ^ 2) * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) := by ring

lemma hasPhaseNuNorm_of_vel_four_moment (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d m H)
    (hH_mom : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β H q.1 q.2) ^ 2)
        (volume.prod volume)) :
    HasPhaseNuNorm d γ b m H := by
  refine hasPhaseNuNorm_of_vel_moment hd hγ₀ hγ₁ hb m hH_sm fun α β hord ↦ ?_
  have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv α β H) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hH_sm.of_le (Nat.cast_le.mpr (by simpa only [zero_add] using hord)))
  have hae : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖ ^ 2) * (phasePartialDeriv α β H q.1 q.2) ^ 2)
      (volume.prod volume) :=
    (((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).mul
      (hsm_p.continuous.pow 2))).aestronglyMeasurable
  refine (hH_mom α β hord).mono' hae (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  have h12 : 1 + ‖q.2‖ ^ 2 ≤ (1 + ‖q.2‖) ^ 2 := by nlinarith [norm_nonneg q.2]
  have h24 : (1 + ‖q.2‖) ^ 2 ≤ (1 + ‖q.2‖) ^ 4 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg q.2]) (by norm_num)
  exact mul_le_mul_of_nonneg_right (h12.trans h24) (sq_nonneg _)

lemma abs_phasePartialDeriv_le_of_phaseNormSq (d : ℕ)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (α β : Fin d → ℕ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    |phasePartialDeriv α β H x v| ≤
      phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ) *
        Real.sqrt (phaseNormSq d (∑ i, α i + ∑ i, β i + (d + 2)) H) := by
  let k : ℕ := ∑ i, α i + ∑ i, β i + (d + 2)
  have hD_sm : IsPhaseSmooth d (d + 2 : ℕ) (phasePartialDeriv α β H) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β hH_sm.of_infty
  have hD_l2 : ∀ q ∈ phaseMultiIndices d (d + 2),
      Integrable (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv q.1 q.2 (phasePartialDeriv α β H) r.1 r.2) ^ 2)
        (volume.prod volume) := by
    intro q hq
    have hq_ord := mem_phaseMultiIndices.mp hq
    have heq : (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv q.1 q.2 (phasePartialDeriv α β H) r.1 r.2) ^ 2) =
        fun r ↦ (phasePartialDeriv (q.1 + α) (q.2 + β) H r.1 r.2) ^ 2 := by
      ext r; rw [phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β hH_sm.of_infty]
    rw [heq]
    refine integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
      (hH_sm.of_infty (k := k)) (hH_fin k) ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, k]; omega
  have hD_fin : phaseSobolevENorm (d + 2) (phasePartialDeriv α β H) ≠ ⊤ :=
    (phaseSobolevENorm_lt_top_of_l2 hD_sm hD_l2).ne
  have hlinf := abs_le_phaseSobolevNorm (d := d) (N := d + 2) le_rfl hD_sm hD_fin x v
  have hsob := (phaseNormSq_le_phaseSobolevNorm_sq hD_sm hD_l2).2
  have hnorm_le : phaseNormSq d (d + 2) (phasePartialDeriv α β H) ≤ phaseNormSq d k H := by
    rw [phaseNormSq_def, phaseNormSq_def]
    let f : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) × (Fin d → ℕ) :=
      fun q ↦ (q.1 + α, q.2 + β)
    have hinj : Function.Injective f := by
      intro q₁ q₂ heq
      ext i
      · exact Nat.add_right_cancel (congrFun (Prod.ext_iff.mp heq).1 i)
      · exact Nat.add_right_cancel (congrFun (Prod.ext_iff.mp heq).2 i)
    have hsub : (phaseMultiIndices d (d + 2)).image f ⊆ phaseMultiIndices d k := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
      have hq_ord := mem_phaseMultiIndices.mp hq
      rw [mem_phaseMultiIndices]
      simp only [f, Pi.add_apply, Finset.sum_add_distrib, k]
      omega
    have hsum_img : ∑ q ∈ phaseMultiIndices d (d + 2),
          ∫ r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv q.1 q.2 (phasePartialDeriv α β H) r.1 r.2) ^ 2 =
        ∑ p ∈ (phaseMultiIndices d (d + 2)).image f,
          ∫ r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 H r.1 r.2) ^ 2 := by
      rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1; ext r
      rw [phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β hH_sm.of_infty]
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  calc |phasePartialDeriv α β H x v|
      ≤ phaseSobolevLinfConst d * phaseSobolevNorm (d + 2) (phasePartialDeriv α β H) := hlinf
    _ ≤ phaseSobolevLinfConst d * Real.sqrt (((phaseMultiIndices d (d + 2)).card : ℝ) *
          phaseNormSq d (d + 2) (phasePartialDeriv α β H)) :=
        mul_le_mul_of_nonneg_left hsob (phaseSobolevLinfConst_nonneg d)
    _ ≤ phaseSobolevLinfConst d * Real.sqrt (((phaseMultiIndices d (d + 2)).card : ℝ) *
          phaseNormSq d k H) := by
        gcongr; exact phaseSobolevLinfConst_nonneg d
    _ = phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ) *
          Real.sqrt (phaseNormSq d k H) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]

lemma guoS_sub (γ : ℝ) (b : ℝ → ℝ) (τ : ℝ)
    (g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    guoS d γ b τ (fun x v ↦ g x v - h x v) =
      fun x v ↦ guoS d γ b τ g x v - guoS d γ b τ h x v := by
  ext x v; simp [guoS_apply, phaseShiftFlow_apply]; ring

lemma guoDuhamel_sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) {T : ℝ}
    {F G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) (hG : IsDuhamelForcing d T G)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamel d γ b (fun s y w ↦ F s y w - G s y w) t x v =
      guoDuhamel d γ b F t x v - guoDuhamel d γ b G t x v := by
  have hcont : ∀ {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsDuhamelForcing d T H →
      IntervalIntegrable (fun s ↦ guoS d γ b (t - s) (H s) x v) volume 0 t := by
    intro H hH
    have hs := (isDuhamelForcing_guoS_slice hγ₀ hγ₁ b hH ht).cont_deriv 0 0
    simp only [phasePartialDeriv_zero_zero] at hs
    have hc : Continuous (fun s : Set.Icc (0 : ℝ) t ↦ guoS d γ b (t - s.1) (H s.1) x v) :=
      hs.comp (continuous_id.prodMk (continuous_const (y := (x, v))))
    exact (continuousOn_iff_continuous_domRestrict.mpr hc).intervalIntegrable_of_Icc ht.1
  have h1 := hcont hF
  have h2 := hcont hG
  have heq : (fun s ↦ guoS d γ b (t - s) (fun y w ↦ F s y w - G s y w) x v) =
      fun s ↦ guoS d γ b (t - s) (F s) x v - guoS d γ b (t - s) (G s) x v := by
    ext s; rw [guoS_sub]
  simp only [guoDuhamel_def, heq, intervalIntegral.integral_sub h1 h2]

lemma guoDuhamel_add_shift {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ)
    (ht₀τ : t₀ + τ ≤ T) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoDuhamel d γ b F (t₀ + τ) x v =
      guoS d γ b τ (guoDuhamel d γ b F t₀) x v +
        guoDuhamel d γ b (fun s ↦ F (t₀ + s)) τ x v := by
  have ht_mem : t₀ + τ ∈ Set.Icc (0 : ℝ) T := ⟨add_nonneg ht₀ hτ, ht₀τ⟩
  have hs := (isDuhamelForcing_guoS_slice hγ₀ hγ₁ b hF ht_mem).cont_deriv 0 0
  simp only [phasePartialDeriv_zero_zero] at hs
  have hcont_on : ContinuousOn
      (fun s ↦ guoS d γ b (t₀ + τ - s) (F s) x v) (Set.Icc 0 (t₀ + τ)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hs.comp (continuous_id.prodMk (continuous_const (y := (x, v)))))
  have hi1 : IntervalIntegrable (fun s ↦ guoS d γ b (t₀ + τ - s) (F s) x v) volume 0 t₀ :=
    (hcont_on.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht₀
  have hi2 : IntervalIntegrable
      (fun s ↦ guoS d γ b (t₀ + τ - s) (F s) x v) volume t₀ (t₀ + τ) :=
    (hcont_on.mono (Set.Icc_subset_Icc_left ht₀)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hfirst : (∫ s in (0 : ℝ)..t₀, guoS d γ b (t₀ + τ - s) (F s) x v) =
      guoS d γ b τ (guoDuhamel d γ b F t₀) x v := by
    simp only [guoS_apply, phaseShiftFlow_apply, guoDuhamel_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hadd := congrFun (congrFun (guoS_add (d := d) γ b τ (t₀ - s) (F s)) x) v
    have hsub : τ + (t₀ - s) = t₀ + τ - s := by ring
    rw [hsub] at hadd
    simpa only [guoS_apply, phaseShiftFlow_apply] using hadd.symm
  have hsecond : (∫ s in t₀..(t₀ + τ), guoS d γ b (t₀ + τ - s) (F s) x v) =
      guoDuhamel d γ b (fun s ↦ F (t₀ + s)) τ x v := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun s ↦ guoS d γ b (t₀ + τ - s) (F s) x v) t₀ (a := 0) (b := τ)
    simp only [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; ring_nf
  rw [guoDuhamel_def, ← hsplit, hfirst, hsecond]

lemma guoNuMem_neg {γ : ℝ} {b : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    guoNuMem d γ b (-h) := by
  refine ⟨hh.1.neg, hh.2.congr (.of_forall fun v ↦ ?_)⟩
  simp only [Pi.neg_apply, neg_sq]

lemma guoLinearK_sub_ae (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : guoNuMem d γ b g) (hh : guoNuMem d γ b h) :
    guoLinearK d γ b (g - h) =ᵐ[volume]
      fun v ↦ guoLinearK d γ b g v - guoLinearK d γ b h v := by
  have hadd := guoLinearK_add_ae hd hγ₀ hγ₁ hb hg (guoNuMem_neg hh)
  have hneg : ∀ v, guoLinearK d γ b (-h) v = -guoLinearK d γ b h v := fun v ↦ by
    have heq : (-h : EuclideanSpace ℝ (Fin d) → ℝ) = (-1 : ℝ) • h := by ext w; simp
    rw [heq, guoLinearK_smul]; ring
  filter_upwards [hadd] with v hv
  have hgh : g - h = g + (-h) := sub_eq_add_neg g h
  rw [hgh, hv, hneg v]; ring

private lemma phaseSobolevENorm_sub_lt_top_ps {d : ℕ} (k : ℕ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ j : ℕ, phaseSobolevENorm j g < ⊤)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ j : ℕ, phaseSobolevENorm j h < ⊤) :
    phaseSobolevENorm k (fun x v ↦ g x v - h x v) < ⊤ := by
  have hsub_fn : (fun x v ↦ g x v - h x v) = g - h := rfl
  rw [hsub_fn]
  refine phaseSobolevENorm_lt_top_of_l2 (hg_sm.sub hh_sm).of_infty fun p hp ↦ ?_
  have hord := mem_phaseMultiIndices.mp hp
  have hg2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hg_sm.of_infty (k := k)) (hg_fin k) hord
  have hh2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hh_sm.of_infty (k := k)) (hh_fin k) hord
  have hsm_p := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
    (hg_sm.sub hh_sm).of_infty
  refine ((hg2.add hh2).const_mul 2).mono'
    (hsm_p.continuous.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hpt := congrFun (congrFun (phasePartialDeriv_sub p.1 p.2 hg_sm.of_infty hh_sm.of_infty)
    q.1) q.2
  rw [Real.norm_of_nonneg (sq_nonneg _), hpt]
  dsimp only [Pi.sub_apply, Pi.add_apply]
  nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 g q.1 q.2 + phasePartialDeriv p.1 p.2 h q.1 q.2)]

lemma guoLinearK_sub_pt {N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d ∞ G) (hG_fin : ∀ k : ℕ, phaseSobolevENorm k G < ⊤)
    (hG_nu : HasPhaseNuNorm d γ b N G)
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hH_nu : HasPhaseNuNorm d γ b N H)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK d γ b (fun w ↦ G x w - H x w) v =
      guoLinearK d γ b (G x) v - guoLinearK d γ b (H x) v := by
  have h0_ord : ∑ i, (0 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i ≤ N / 2 := by simp
  have hGx_nu : guoNuMem d γ b (G x) := by
    simpa only [phasePartialDeriv_zero_zero] using
      (integral_nu_mul_sq_phasePartialDeriv_le hd hN hγ₀ hγ₁ hb hG_sm.of_infty hG_nu
        h0_ord x).1
  have hHx_nu : guoNuMem d γ b (H x) := by
    simpa only [phasePartialDeriv_zero_zero] using
      (integral_nu_mul_sq_phasePartialDeriv_le hd hN hγ₀ hγ₁ hb hH_sm.of_infty hH_nu
        h0_ord x).1
  have hae := guoLinearK_sub_ae hd hγ₀ hγ₁ hb hGx_nu hHx_nu
  have hKG : Continuous (fun w ↦ guoLinearK d γ b (G x) w) := by
    have hc := (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hG_sm hG_fin).continuous
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hc.comp (continuous_const.prodMk continuous_id)
  have hKH : Continuous (fun w ↦ guoLinearK d γ b (H x) w) := by
    have hc := (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin).continuous
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hc.comp (continuous_const.prodMk continuous_id)
  let D : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦ G y w - H y w
  have hD_sm : IsPhaseSmooth d ∞ D := hG_sm.sub hH_sm
  have hD_fin : ∀ k : ℕ, phaseSobolevENorm k D < ⊤ :=
    fun k ↦ phaseSobolevENorm_sub_lt_top_ps k hG_sm hG_fin hH_sm hH_fin
  have hKGH : Continuous (fun w ↦ guoLinearK d γ b (D x) w) := by
    have hc := (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hD_sm hD_fin).continuous
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hc.comp (continuous_const.prodMk continuous_id)
  have hD_eq : D x = G x - H x := rfl
  have heq_fun : (fun w ↦ G x w - H x w) = D x := rfl
  rw [heq_fun]
  by_contra hne
  have ho : IsOpen {w : EuclideanSpace ℝ (Fin d) |
      guoLinearK d γ b (D x) w ≠
        guoLinearK d γ b (G x) w - guoLinearK d γ b (H x) w} :=
    (isClosed_eq hKGH (hKG.sub hKH)).isOpen_compl
  have hpos := ho.measure_pos volume ⟨v, hne⟩
  have hae2 : guoLinearK d γ b (D x) =ᵐ[volume]
      fun w ↦ guoLinearK d γ b (G x) w - guoLinearK d γ b (H x) w := by
    rw [hD_eq]; exact hae
  have hzero : volume {w : EuclideanSpace ℝ (Fin d) |
      guoLinearK d γ b (D x) w ≠
        guoLinearK d γ b (G x) w - guoLinearK d γ b (H x) w} = 0 :=
    ae_iff.mp hae2
  exact hpos.ne' hzero

private lemma guoGammaPhaseShiftOp_sub_left (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ a p.1 p.2))
    (hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ b₀ p.1 p.2))
    {A₁ A₂ B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA₁ : HasPhaseBoundedDerivs d 0 A₁) (hA₂ : HasPhaseBoundedDerivs d 0 A₂)
    (hB : HasPhaseBoundedDerivs d 0 B)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (fun y w ↦ A₁ y w - A₂ y w) B x v =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A₁ B x v -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A₂ B x v := by
  have hφ_m := measurable_symCutoffProfile b
  have hφ_i := symCutoffProfile_integrableOn hb
  have hf1 := hasQMDecay_sqrt_standardMaxwellian d
  have hi1 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_m hφ_i
    hθ_m hθ_bd ha_c hb_c hf1 hA₁ hB x v
  have hi2 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_m hφ_i
    hθ_m hθ_bd ha_c hb_c hf1 hA₂ hB x v
  simp only [guoGammaPhaseShiftOp_def]
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); ring

private lemma guoGammaPhaseShiftOp_sub_right (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ a p.1 p.2))
    (hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ b₀ p.1 p.2))
    {A B₁ B₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 0 A)
    (hB₁ : HasPhaseBoundedDerivs d 0 B₁) (hB₂ : HasPhaseBoundedDerivs d 0 B₂)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A (fun y w ↦ B₁ y w - B₂ y w) x v =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B₁ x v -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B₂ x v := by
  have hφ_m := measurable_symCutoffProfile b
  have hφ_i := symCutoffProfile_integrableOn hb
  have hf1 := hasQMDecay_sqrt_standardMaxwellian d
  have hi1 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_m hφ_i
    hθ_m hθ_bd ha_c hb_c hf1 hA hB₁ x v
  have hi2 := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_m hφ_i
    hθ_m hθ_bd ha_c hb_c hf1 hA hB₂ x v
  simp only [guoGammaPhaseShiftOp_def]
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); ring

lemma guoGammaWith_sub_self (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 0 g) (hh : HasPhaseBoundedDerivs d 0 h)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ (g x) (g x) v - guoGammaWith d γ b θ (h x) (h x) v =
      guoGammaWith d γ b θ (fun w ↦ g x w - h x w) (g x) v +
        guoGammaWith d γ b θ (h x) (fun w ↦ g x w - h x w) v := by
  have hsub : HasPhaseBoundedDerivs d 0 (fun y w ↦ g y w - h y w) := by
    obtain ⟨Mg, hMg_nn, hMg⟩ := hg.2 0 0 (by simp)
    obtain ⟨Mh, hMh_nn, hMh⟩ := hh.2 0 0 (by simp)
    refine ⟨hg.1.sub hh.1, fun α β hord ↦ ?_⟩
    have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    refine ⟨Mg + Mh, add_nonneg hMg_nn hMh_nn, fun y w ↦ ?_⟩
    rw [phasePartialDeriv_zero_zero]
    rw [phasePartialDeriv_zero_zero] at hMg hMh
    exact (abs_sub _ _).trans (add_le_add (hMg y w) (hMh y w))
  simp only [guoGammaWith_def,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hg hg x v,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hh hh x v,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hsub hg x v,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hg hsub x v,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hsub hh x v,
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hh hsub x v]
  rw [guoGammaPhaseShiftOp_sub_left hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_gainShiftA d) (continuous_gainShiftB d) hg hh hg x v,
    guoGammaPhaseShiftOp_sub_left hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_lossShiftA d) (continuous_lossShiftB d) hg hh hg x v,
    guoGammaPhaseShiftOp_sub_right hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_gainShiftA d) (continuous_gainShiftB d) hg hg hh x v,
    guoGammaPhaseShiftOp_sub_right hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_lossShiftA d) (continuous_lossShiftB d) hg hg hh x v,
    guoGammaPhaseShiftOp_sub_left hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_gainShiftA d) (continuous_gainShiftB d) hg hh hh x v,
    guoGammaPhaseShiftOp_sub_left hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_lossShiftA d) (continuous_lossShiftB d) hg hh hh x v,
    guoGammaPhaseShiftOp_sub_right hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_gainShiftA d) (continuous_gainShiftB d) hh hg hh x v,
    guoGammaPhaseShiftOp_sub_right hd hγ₀ hγ₁ hb hθ_m hθ_bd
      (continuous_lossShiftA d) (continuous_lossShiftB d) hh hg hh x v]
  ring

end PicardForcingAndLinearity

section PicardStateAndClosure

variable {d : ℕ}

lemma wPhaseNormSq_one (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNormSq d 1 m H = phaseNormSq d m H := by
  simp [wPhaseNormSq_def, phaseNormSq_def]

lemma wPhaseNuNormSq_one (γ : ℝ) (b : ℝ → ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    wPhaseNuNormSq d γ b 1 m H = phaseNuNormSq d γ b m H := by
  simp [wPhaseNuNormSq_def, phaseNuNormSq_def]

lemma wPhaseNormSq_sub_le {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2) (volume.prod volume))
    (hH_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) :
    wPhaseNormSq d w m (fun x v ↦ G x v - H x v) ≤
      2 * wPhaseNormSq d w m G + 2 * wPhaseNormSq d w m H := by
  let nH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦ -H x v
  have hnH_sm : IsPhaseSmooth d m nH := hH_sm.neg
  have hderiv : ∀ p ∈ phaseMultiIndices d m, ∀ x v,
      phasePartialDeriv p.1 p.2 nH x v = -phasePartialDeriv p.1 p.2 H x v :=
    fun p _ x v ↦ congrFun (congrFun (phasePartialDeriv_neg p.1 p.2 H) x) v
  have hnH_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 nH q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦ by
    refine (hH_l2 p hp).congr (.of_forall fun q ↦ ?_)
    have hpt := hderiv p hp q.1 q.2
    dsimp only [nH] at hpt ⊢
    rw [hpt, neg_sq]
  have hwnH : wPhaseNormSq d w m nH = wPhaseNormSq d w m H := by
    simp only [wPhaseNormSq_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1; refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hpt := hderiv p hp q.1 q.2
    change (phasePartialDeriv p.1 p.2 nH q.1 q.2) ^ 2 = (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
    rw [hpt, neg_sq]
  have hsub : (fun x v ↦ G x v - H x v) = fun x v ↦ G x v + nH x v := by
    ext x v; simp [nH, sub_eq_add_neg]
  rw [hsub, ← hwnH]
  exact wPhaseNormSq_add_le hw m hG_sm hnH_sm hG_l2 hnH_l2

lemma wPhaseNuNormSq_sub_le (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {w : ℝ} (hw : 0 ≤ w) (m : ℕ)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_sm : IsPhaseSmooth d m G) (hH_sm : IsPhaseSmooth d m H)
    (hG_nu : HasPhaseNuNorm d γ b m G) (hH_nu : HasPhaseNuNorm d γ b m H) :
    wPhaseNuNormSq d γ b w m (fun x v ↦ G x v - H x v) ≤
      2 * wPhaseNuNormSq d γ b w m G + 2 * wPhaseNuNormSq d γ b w m H := by
  let nH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦ -H x v
  have hnH_sm : IsPhaseSmooth d m nH := hH_sm.neg
  have hderiv : ∀ p ∈ phaseMultiIndices d m, ∀ x v,
      phasePartialDeriv p.1 p.2 nH x v = -phasePartialDeriv p.1 p.2 H x v :=
    fun p _ x v ↦ congrFun (congrFun (phasePartialDeriv_neg p.1 p.2 H) x) v
  have hnH_nu : HasPhaseNuNorm d γ b m nH := fun p hp ↦ by
    refine (hH_nu p hp).congr (.of_forall fun q ↦ ?_)
    have hpt := hderiv p hp q.1 q.2
    change guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 =
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 nH q.1 q.2) ^ 2
    rw [hpt, neg_sq]
  have hwnH : wPhaseNuNormSq d γ b w m nH = wPhaseNuNormSq d γ b w m H := by
    simp only [wPhaseNuNormSq_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1; refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hpt := hderiv p hp q.1 q.2
    change guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 nH q.1 q.2) ^ 2 =
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
    rw [hpt, neg_sq]
  have hsub : (fun x v ↦ G x v - H x v) = fun x v ↦ G x v + nH x v := by
    ext x v; simp [nH, sub_eq_add_neg]
  rw [hsub, ← hwnH]
  exact wPhaseNuNormSq_add_le hd hγ₀ hγ₁ hb hw m hG_sm hnH_sm hG_nu hnH_nu

lemma intervalIntegrable_phase_sum_of_bound {T : ℝ} (hT : 0 ≤ T)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ p ∈ s, 0 ≤ c p)
    (g : ι → ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_nonneg : ∀ p ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z, 0 ≤ g p t z)
    (hg_cont : ∀ p ∈ s, Continuous (fun r : Set.Icc (0 : ℝ) T ×
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ g p r.1.1 r.2))
    (hg_int : ∀ p ∈ s, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (g p t) (volume.prod volume))
    {B : ℝ → ℝ} (hB_ii : IntervalIntegrable B volume 0 T)
    (hB_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      (∑ p ∈ s, c p * ∫ z, g p t z) ≤ B t) :
    IntervalIntegrable (fun t ↦ ∑ p ∈ s, c p * ∫ z, g p t z) volume 0 T := by
  classical
  have hae_p : ∀ p ∈ s, AEStronglyMeasurable
      (fun t ↦ c p * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), g p t z)
      (volume.restrict (Set.Ioc 0 T)) := fun p hp ↦ by
    have hmap : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (Set.projIcc 0 T hT r.1, r.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hcomp : Continuous (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        g p (Set.projIcc 0 T hT r.1).1 r.2) :=
      (hg_cont p hp).comp hmap
    have hmeas : Measurable (fun t : ℝ ↦
        ∫⁻ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (g p (Set.projIcc 0 T hT t).1 z) ∂(volume.prod volume)) :=
      (ENNReal.continuous_ofReal.measurable.comp hcomp.measurable).lintegral_prod_right'
    refine ((hmeas.ennreal_toReal.const_mul (c p)).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hg_int p hp] with t ht hit
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    rw [Set.projIcc_of_mem hT htIcc]
    have hof := ofReal_integral_eq_lintegral_ofReal hit (.of_forall fun z ↦
      hg_nonneg p hp t htIcc z)
    dsimp only
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ hg_nonneg p hp t htIcc z),
      Measure.volume_eq_prod]
  have hae_sum : AEStronglyMeasurable (fun t ↦ ∑ p ∈ s, c p * ∫ z, g p t z)
      (volume.restrict (Set.Ioc 0 T)) := by
    have hfun : (fun t ↦ ∑ p ∈ s, c p * ∫ z, g p t z) =
        ∑ p ∈ s, fun t ↦ c p * ∫ z, g p t z := by
      ext t; simp only [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum s fun p hp ↦ hae_p p hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hB_ii).mono' hae_sum ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hB_bd] with t ht hbd
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hnn : 0 ≤ ∑ p ∈ s, c p * ∫ z, g p t z :=
    Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hc p hp) (integral_nonneg fun z ↦ hg_nonneg p hp t htIcc z)
  rw [Real.norm_of_nonneg hnn]
  exact hbd

/-- Admissibility and regularity predicate for Picard iterates on `[0, T]`. -/
structure IsPicardState (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (T : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  duhamel : IsDuhamelForcing d T u
  fin : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (u t) < ⊤
  nu_ae : ∀ m : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b m (u t)
  l2_bdd : ∀ m : ℕ, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseNormSq d m (u t) ≤ M
  nu_int : ∀ m : ℕ, IntervalIntegrable (fun t ↦ phaseNuNormSq d γ b m (u t)) volume 0 T

lemma IsPicardState.sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (hd : 2 ≤ d)
    {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) (hv : IsPicardState d γ b T v) :
    IsPicardState d γ b T (fun t x w ↦ u t x w - v t x w) where
  duhamel := hu.duhamel.sub hv.duhamel
  fin t ht k := phaseSobolevENorm_sub_lt_top_ps k (hu.duhamel.smooth t ht) (hu.fin t ht)
    (hv.duhamel.smooth t ht) (hv.fin t ht)
  nu_ae m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae m, hv.nu_ae m]
      with t ht htu htv p hp
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hsm : IsPhaseSmooth d 0
        (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
        ((hu.duhamel.sub hv.duhamel).smooth t htIcc).of_infty
    have hν_cont : Continuous (guoCollisionFreq d γ b) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
    have hae : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w) q.1 q.2) ^ 2)
        (volume.prod volume) :=
      ((hν_cont.comp continuous_snd).mul (hsm.continuous.pow 2)).aestronglyMeasurable
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w) q.1 q.2) ^ 2) =
        fun q ↦ guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (u t) q.1 q.2 -
            phasePartialDeriv p.1 p.2 (v t) q.1 q.2) ^ 2 := by
      ext q; congr 2
      exact congrFun (congrFun (phasePartialDeriv_sub p.1 p.2
        (hu.duhamel.smooth t htIcc).of_infty (hv.duhamel.smooth t htIcc).of_infty) q.1) q.2
    refine (((htu p hp).add (htv p hp)).const_mul 2).mono' hae (.of_forall fun q ↦ ?_)
    have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 :=
      (guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb q.2).le
    have hpt := congrFun (congrFun (phasePartialDeriv_sub p.1 p.2
      (hu.duhamel.smooth t htIcc).of_infty (hv.duhamel.smooth t htIcc).of_infty) q.1) q.2
    change |guoCollisionFreq d γ b q.2 *
      (phasePartialDeriv p.1 p.2 (u t - v t) q.1 q.2) ^ 2| ≤ _
    rw [abs_of_nonneg (mul_nonneg hν_nn (sq_nonneg _)), hpt]
    dsimp only [Pi.sub_apply, Pi.add_apply]
    nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 (u t) q.1 q.2 +
      phasePartialDeriv p.1 p.2 (v t) q.1 q.2)]
  l2_bdd m := by
    obtain ⟨Mu, hMu⟩ := hu.l2_bdd m
    obtain ⟨Mv, hMv⟩ := hv.l2_bdd m
    refine ⟨2 * Mu + 2 * Mv, fun t ht ↦ ?_⟩
    have hl2 : ∀ {w : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ (w t) → (∀ k : ℕ, phaseSobolevENorm k (w t) < ⊤) →
        ∀ p ∈ phaseMultiIndices d m,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (w t) q.1 q.2) ^ 2) (volume.prod volume) :=
      fun hw_sm hw_fin p hp ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        (hw_sm.of_infty (k := m)) (hw_fin m) (mem_phaseMultiIndices.mp hp)
    rw [← wPhaseNormSq_one m (fun x w ↦ u t x w - v t x w)]
    calc wPhaseNormSq d 1 m (fun x w ↦ u t x w - v t x w)
        ≤ 2 * wPhaseNormSq d 1 m (u t) + 2 * wPhaseNormSq d 1 m (v t) :=
          wPhaseNormSq_sub_le zero_le_one m (hu.duhamel.smooth t ht).of_infty
            (hv.duhamel.smooth t ht).of_infty
            (hl2 (hu.duhamel.smooth t ht) (hu.fin t ht))
            (hl2 (hv.duhamel.smooth t ht) (hv.fin t ht))
      _ = 2 * phaseNormSq d m (u t) + 2 * phaseNormSq d m (v t) := by
          simp only [wPhaseNormSq_one]
      _ ≤ 2 * Mu + 2 * Mv := add_le_add (mul_le_mul_of_nonneg_left (hMu t ht) zero_le_two)
          (mul_le_mul_of_nonneg_left (hMv t ht) zero_le_two)
  nu_int m := by
    have hB_ii : IntervalIntegrable
        (fun t ↦ 2 * phaseNuNormSq d γ b m (u t) + 2 * phaseNuNormSq d γ b m (v t))
        volume 0 T :=
      ((hu.nu_int m).const_mul 2).add ((hv.nu_int m).const_mul 2)
    have hsub_df := hu.duhamel.sub hv.duhamel
    have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        HasPhaseNuNorm d γ b m (fun x w ↦ u t x w - v t x w) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae m, hv.nu_ae m]
        with t ht htu htv p hp
      have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
      have hsm : IsPhaseSmooth d 0
          (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w)) :=
        IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2 (hsub_df.smooth t htIcc).of_infty
      have hν_cont : Continuous (guoCollisionFreq d γ b) :=
        (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
      have hae : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w) q.1 q.2) ^ 2)
          (volume.prod volume) :=
        ((hν_cont.comp continuous_snd).mul (hsm.continuous.pow 2)).aestronglyMeasurable
      refine (((htu p hp).add (htv p hp)).const_mul 2).mono' hae (.of_forall fun q ↦ ?_)
      have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 :=
        (guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb q.2).le
      have hpt := congrFun (congrFun (phasePartialDeriv_sub p.1 p.2
        (hu.duhamel.smooth t htIcc).of_infty (hv.duhamel.smooth t htIcc).of_infty) q.1) q.2
      change |guoCollisionFreq d γ b q.2 *
        (phasePartialDeriv p.1 p.2 (u t - v t) q.1 q.2) ^ 2| ≤ _
      rw [abs_of_nonneg (mul_nonneg hν_nn (sq_nonneg _)), hpt]
      dsimp only [Pi.sub_apply, Pi.add_apply]
      nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 (u t) q.1 q.2 +
        phasePartialDeriv p.1 p.2 (v t) q.1 q.2)]
    simp_rw [phaseNuNormSq_def]
    simpa only [one_mul] using intervalIntegrable_phase_sum_of_bound hT (phaseMultiIndices d m)
      (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun p t q ↦ guoCollisionFreq d γ b q.2 *
        (phasePartialDeriv p.1 p.2 (fun x w ↦ u t x w - v t x w) q.1 q.2) ^ 2)
      (fun _ _ _ _ q ↦ mul_nonneg
        (guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _))
      (fun p _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp
        (continuous_snd.comp continuous_snd)).mul
          ((hsub_df.cont_deriv p.1 p.2).pow 2))
      (fun p hp ↦ hae_sub.mono fun t ht ↦ ht p hp) hB_ii (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae m, hv.nu_ae m]
          with t ht htu htv
        have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
        have hbd := wPhaseNuNormSq_sub_le hd hγ₀ hγ₁ hb zero_le_one m
          (hu.duhamel.smooth t htIcc).of_infty (hv.duhamel.smooth t htIcc).of_infty htu htv
        simpa only [wPhaseNuNormSq_one, phaseNuNormSq_def, one_mul] using hbd)

lemma IsPicardState.unif_deriv_bound {γ : ℝ} {b : ℝ → ℝ} {T : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (u s) x v| ≤ C := by
  obtain ⟨M, hM⟩ := hu.l2_bdd (k + (d + 2))
  let M₀ : ℝ := max 0 M
  let C : ℝ := phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ) *
    Real.sqrt M₀
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (phaseSobolevLinfConst_nonneg d) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  refine ⟨C, hC_nn, fun s hs α β hord x v ↦ ?_⟩
  have h1 := abs_phasePartialDeriv_le_of_phaseNormSq d (hu.duhamel.smooth s hs)
    (hu.fin s hs) α β x v
  have hmono : phaseNormSq d (∑ i, α i + ∑ i, β i + (d + 2)) (u s) ≤
      phaseNormSq d (k + (d + 2)) (u s) :=
    phaseNormSq_mono (Nat.add_le_add_right hord (d + 2)) (u s)
  calc |phasePartialDeriv α β (u s) x v|
      ≤ phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ) *
          Real.sqrt (phaseNormSq d (∑ i, α i + ∑ i, β i + (d + 2)) (u s)) := h1
    _ ≤ phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ) *
          Real.sqrt M₀ := by
        gcongr
        · exact mul_nonneg (phaseSobolevLinfConst_nonneg d) (Real.sqrt_nonneg _)
        · exact hmono.trans ((hM s hs).trans (le_max_right 0 M))

lemma IsPicardState.intervalIntegrable_wPhaseNuNormSq
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (hd : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (m : ℕ) :
    IntervalIntegrable (fun t ↦ wPhaseNuNormSq d γ b w m (u t)) volume 0 T := by
  simp_rw [wPhaseNuNormSq_def]
  refine intervalIntegrable_phase_sum_of_bound hT (phaseMultiIndices d m)
    (fun p ↦ w ^ (∑ i, p.2 i)) (fun _ _ ↦ pow_nonneg hw₀ _)
    (fun p t q ↦ guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (u t) q.1 q.2) ^ 2)
    (fun _ _ _ _ q ↦ mul_nonneg
      (guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _))
    (fun p _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp
      (continuous_snd.comp continuous_snd)).mul ((hu.duhamel.cont_deriv p.1 p.2).pow 2))
    (fun p hp ↦ (hu.nu_ae m).mono fun t ht ↦ ht p hp) (hu.nu_int m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  simpa only [wPhaseNuNormSq_def] using
    wPhaseNuNormSq_le_phaseNuNormSq hd hγ₀ hγ₁ hb hw₀ hw₁ m (u t)

/-- Nonlinear plus linear-gain forcing term in the Guo Picard iteration. -/
noncomputable def picardForcing (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun s x v ↦ guoLinearK d γ b (u s x) v +
    guoGammaWith d γ b (thetaR γ R) (u s x) (u s x) v

@[simp] lemma picardForcing_apply (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    picardForcing d γ b R u s x v =
      guoLinearK d γ b (u s x) v + guoGammaWith d γ b (thetaR γ R) (u s x) (u s x) v := rfl

/-- One Duhamel-Picard iteration step for the regularized Guo Boltzmann problem. -/
noncomputable def picardStep (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun t x v ↦ guoS d γ b t φ₀ x v + guoDuhamel d γ b (picardForcing d γ b R u) t x v

@[simp] lemma picardStep_apply (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    picardStep d γ b R φ₀ u t x v =
      guoS d γ b t φ₀ x v + guoDuhamel d γ b (picardForcing d γ b R u) t x v := rfl

lemma isPicardState_guoS (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : IsPhaseSmooth d ∞ φ₀) (hφ_fin : ∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤)
    (hφ_nu : ∀ m : ℕ, HasPhaseNuNorm d γ b m φ₀) :
    IsPicardState d γ b T (fun t x v ↦ guoS d γ b t φ₀ x v) where
  duhamel := isDuhamelForcing_guoS_time hγ₀ hγ₁ b hT₀ hφ_sm
  fin t ht k := by
    obtain ⟨CS, _, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb k
    have ht1 : t ≤ 1 := ht.2.trans hT₁
    have hL2 := ((hCS zero_lt_one le_rfl hφ_sm hφ_fin (hφ_nu k)).1 t ht.1 ht1).1
    exact phaseSobolevENorm_lt_top_of_l2 (isPhaseSmooth_guoS hγ₀ hγ₁ b t hφ_sm).of_infty hL2
  nu_ae m := by
    obtain ⟨CS, _, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb m
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((hCS zero_lt_one le_rfl hφ_sm hφ_fin (hφ_nu m)).1 t ht.1.le (ht.2.trans hT₁)).2.1
  l2_bdd m := by
    obtain ⟨CS, _, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb m
    refine ⟨CS * phaseNormSq d m φ₀, fun t ht ↦ ?_⟩
    have hb := ((hCS zero_lt_one le_rfl hφ_sm hφ_fin (hφ_nu m)).1 t ht.1 (ht.2.trans hT₁)).2.2
    simpa only [wPhaseNormSq_one] using hb
  nu_int m := by
    obtain ⟨CS, _, hCS⟩ := exists_guoS_wPhase_bounds hd hγ₀ hγ₁ hb m
    have hii := ((hCS zero_lt_one le_rfl hφ_sm hφ_fin (hφ_nu m)).2 hT₀ hT₁).1
    simpa only [wPhaseNuNormSq_one] using hii

lemma isDuhamelForcing_picardForcing (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (R : ℝ) {T : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) :
    IsDuhamelForcing d T (picardForcing d γ b R u) := by
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hK := isDuhamelForcing_guoLinearK hd hγ₀ hγ₁ hb hu.duhamel hu.fin hu.unif_deriv_bound
  have hG := isDuhamelForcing_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
    hu.duhamel hu.duhamel hu.unif_deriv_bound hu.unif_deriv_bound
  exact hK.add hG

lemma IsPicardState.add {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (hd : 2 ≤ d)
    {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) (hv : IsPicardState d γ b T v) :
    IsPicardState d γ b T (fun t x w ↦ u t x w + v t x w) := by
  let nv : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x w ↦ -v t x w
  have hnv : IsPicardState d γ b T nv := {
    duhamel := hv.duhamel.neg
    fin := fun t ht k ↦ by
      have h0 : IsPhaseSmooth d ∞ (fun _ _ ↦ (0 : ℝ)) := IsPhaseSmooth.const 0
      have h0_fin : ∀ j : ℕ, phaseSobolevENorm j (fun _ _ ↦ (0 : ℝ)) < ⊤ := fun j ↦ by
        refine phaseSobolevENorm_lt_top_of_l2 h0.of_infty fun p _ ↦ ?_
        have hzd : ∀ x w, phasePartialDeriv p.1 p.2 (fun (_ : UnitAddTorus (Fin d))
            (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) x w = 0 := by
          intro x w
          have hpt := congrFun (congrFun (phasePartialDeriv_neg p.1 p.2
            (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ))) x) w
          change phasePartialDeriv p.1 p.2 (fun _ _ ↦ -(0 : ℝ)) x w =
            -phasePartialDeriv p.1 p.2 (fun _ _ ↦ (0 : ℝ)) x w at hpt
          rw [neg_zero] at hpt
          linarith
        simp [hzd]
      have heq : nv t = fun x w ↦ (0 : ℝ) - v t x w := by ext x w; simp [nv]
      rw [heq]
      exact phaseSobolevENorm_sub_lt_top_ps k h0 h0_fin (hv.duhamel.smooth t ht) (hv.fin t ht)
    nu_ae := fun m ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hv.nu_ae m] with t ht htv p hp
      refine (htv p hp).congr (.of_forall fun q ↦ ?_)
      have hpt : phasePartialDeriv p.1 p.2 (nv t) q.1 q.2 =
          -phasePartialDeriv p.1 p.2 (v t) q.1 q.2 :=
        congrFun (congrFun (phasePartialDeriv_neg p.1 p.2 (v t)) q.1) q.2
      dsimp only [nv] at hpt ⊢
      rw [hpt, neg_sq]
    l2_bdd := fun m ↦ by
      obtain ⟨Mv, hMv⟩ := hv.l2_bdd m
      refine ⟨Mv, fun t ht ↦ ?_⟩
      calc phaseNormSq d m (nv t) = phaseNormSq d m (v t) := by
            simp only [phaseNormSq_def]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            refine integral_congr_ae (.of_forall fun q ↦ ?_)
            have hpt : phasePartialDeriv p.1 p.2 (nv t) q.1 q.2 =
                -phasePartialDeriv p.1 p.2 (v t) q.1 q.2 :=
              congrFun (congrFun (phasePartialDeriv_neg p.1 p.2 (v t)) q.1) q.2
            dsimp only [nv] at hpt ⊢
            rw [hpt, neg_sq]
        _ ≤ Mv := hMv t ht
    nu_int := fun m ↦ by
      refine (hv.nu_int m).congr ?_
      intro t _
      simp only [phaseNuNormSq_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      have hpt : phasePartialDeriv p.1 p.2 (nv t) q.1 q.2 =
          -phasePartialDeriv p.1 p.2 (v t) q.1 q.2 :=
        congrFun (congrFun (phasePartialDeriv_neg p.1 p.2 (v t)) q.1) q.2
      dsimp only [nv] at hpt ⊢
      rw [hpt, neg_sq]
  }
  have heq : (fun t x w ↦ u t x w + v t x w) = fun t x w ↦ u t x w - nv t x w := by
    ext t x w; simp [nv]
  rw [heq]
  exact hu.sub hγ₀ hγ₁ hb hd hT hnv

lemma exists_phase_guoGamma_thetaR_wNuInv_ge {N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume)) ∧
          ∀ {w : ℝ}, 0 < w → w ≤ 1 →
            wPhaseNuInvNormSq d γ b w m
              (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) ≤
              K * R ^ (2 * γ) *
                (phaseNormSq d m g * phaseNormSq d N h +
                 phaseNormSq d N g * phaseNormSq d m h +
                 phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · obtain ⟨K, hK_nn, hK⟩ := exists_phase_guoGamma_thetaR_HN_nuInv hd hN hγ₀ hγ₁ hb
    refine ⟨K, hK_nn, fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    obtain ⟨hi, hbd⟩ := hK hR hg_sm hg_fin hh_sm hh_fin
    refine ⟨hi, fun {w} hw₀ hw₁ ↦ ?_⟩
    have hnn1 : 0 ≤ phaseNormSq d N g * phaseNormSq d N h :=
      mul_nonneg (phaseNormSq_nonneg d N g) (phaseNormSq_nonneg d N h)
    have hnn2 : 0 ≤ phaseNormSq d (N - 1) g * phaseNormSq d (N - 1) h :=
      mul_nonneg (phaseNormSq_nonneg d (N - 1) g) (phaseNormSq_nonneg d (N - 1) h)
    have hle : K * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h ≤
        K * R ^ (2 * γ) * (phaseNormSq d N g * phaseNormSq d N h +
          phaseNormSq d N g * phaseNormSq d N h +
          phaseNormSq d (N - 1) g * phaseNormSq d (N - 1) h) := by
      rw [mul_assoc (K * R ^ (2 * γ))]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK_nn (by positivity))
    exact (hbd hw₀ hw₁).trans hle
  · exact exists_phase_guoGamma_thetaR_tame_wNuInv hd hN hlt hγ₀ hγ₁ hb

lemma picardForcing_wPhaseNuInv_props {N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (hT₀ : 0 ≤ T)
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ C_K K_G : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ 0 ≤ C_K ∧ 0 ≤ K_G ∧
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
  refine ⟨w₀, C_K, K_G, hw₀_pos, hw₀_le1, hCK_nn, hKG_nn, fun {w} hw_pos hw_le ↦ ?_⟩
  have hw_le1 : w ≤ 1 := hw_le.trans hw₀_le1
  have hF_df := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
  have hth_bd : ∀ w', |thetaR (d := d) γ R w'| ≤ (1 : ℝ) := fun w' ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w')]; exact thetaR_le_one hγ₀ R w'
  have hK_df :=
    isDuhamelForcing_guoLinearK hd hγ₀ hγ₁ hb hu.duhamel hu.fin hu.unif_deriv_bound
  have hG_df := isDuhamelForcing_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
    hu.duhamel hu.duhamel hu.unif_deriv_bound hu.unif_deriv_bound
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hae_props : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      (∀ q ∈ phaseMultiIndices d m,
        Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
          (volume.prod volume)) ∧
      wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s) ≤
        2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * wPhaseNormSq d w m (u s)) +
        2 * K_G * R ^ (2 * γ) *
          (2 * phaseNormSq d m (u s) * phaseNormSq d N (u s) +
           (phaseNormSq d (m - 1) (u s)) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.nu_ae m] with s hs hnu_s
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    have hK_s := hK hw_pos hw_le (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc) hnu_s
    have hG_s := hG hR (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc)
      (hu.duhamel.smooth s hsIcc) (hu.fin s hsIcc)
    have hsm_K := (hK_df.smooth s hsIcc).of_infty (k := m)
    have hsm_G := (hG_df.smooth s hsIcc).of_infty (k := m)
    have hF_int : ∀ q ∈ phaseMultiIndices d m,
        Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
          (volume.prod volume) := fun q hq ↦ by
      have hsm_q := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
        (hF_df.smooth s hsIcc).of_infty
      have hae : AEStronglyMeasurable
          (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
          (volume.prod volume) :=
        (((hν_cont.comp continuous_snd).inv₀ fun z ↦ (hν_pos z.2).ne').mul
          (hsm_q.continuous.pow 2)).aestronglyMeasurable
      refine (((hK_s.1 q hq).add (hG_s.1 q hq)).const_mul 2).mono' hae (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))]
      have hpt : phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2 =
          phasePartialDeriv q.1 q.2 (fun y w' ↦ guoLinearK d γ b (u s y) w') z.1 z.2 +
          phasePartialDeriv q.1 q.2
            (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (u s y) (u s y) w') z.1 z.2 :=
        congrFun (congrFun (phasePartialDeriv_add q.1 q.2
          (hK_df.smooth s hsIcc).of_infty (hG_df.smooth s hsIcc).of_infty) z.1) z.2
      rw [hpt]
      simp only [Pi.add_apply]
      have hinv_nn : 0 ≤ (guoCollisionFreq d γ b z.2)⁻¹ := inv_nonneg.mpr (hν_pos z.2).le
      nlinarith [sq_nonneg
        (phasePartialDeriv q.1 q.2 (fun y w' ↦ guoLinearK d γ b (u s y) w') z.1 z.2 -
         phasePartialDeriv q.1 q.2
           (fun y w' ↦ guoGammaWith d γ b (thetaR γ R) (u s y) (u s y) w') z.1 z.2)]
    refine ⟨hF_int, ?_⟩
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
  refine ⟨hae_props.mono fun _ h ↦ h.1, fun q hq ↦ ?_, hae_props.mono fun _ h ↦ h.2⟩
  obtain ⟨Mm, hMm⟩ := hu.l2_bdd m
  obtain ⟨MN, hMN⟩ := hu.l2_bdd N
  obtain ⟨Mm1, hMm1⟩ := hu.l2_bdd (m - 1)
  let Mm₀ : ℝ := max 0 Mm
  let MN₀ : ℝ := max 0 MN
  let Mm1₀ : ℝ := max 0 Mm1
  let C_const : ℝ := 2 * C_K * Mm₀ +
    2 * K_G * R ^ (2 * γ) * (2 * Mm₀ * MN₀ + Mm1₀ ^ 2)
  let B : ℝ → ℝ := fun s ↦
    w ^ (-(m : ℝ)) * (2 * ε * wPhaseNuNormSq d γ b w m (u s) + C_const)
  have hB_ii : IntervalIntegrable B volume 0 T := by
    have hii_nu := hu.intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hT₀ hw_pos.le hw_le1 m
    exact ((hii_nu.const_mul (2 * ε)).add (intervalIntegrable_const)).const_mul _
  have hsum_ii : IntervalIntegrable (fun s ↦
      ∑ p ∈ ({q} : Finset ((Fin d → ℕ) × (Fin d → ℕ))), (1 : ℝ) *
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv p.1 p.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2) volume 0 T := by
    refine intervalIntegrable_phase_sum_of_bound hT₀ {q} (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun p s z ↦ (guoCollisionFreq d γ b z.2)⁻¹ *
        (phasePartialDeriv p.1 p.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
      (fun _ _ _ _ z ↦ mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))
      (fun p _ ↦ (((hν_cont.comp (continuous_snd.comp continuous_snd)).inv₀
        fun r ↦ (hν_pos r.2.2).ne').mul ((hF_df.cont_deriv p.1 p.2).pow 2)))
      (fun p hp ↦ by
        rw [Finset.mem_singleton.mp hp]
        exact (hae_props.mono fun _ h ↦ h.1 q hq))
      hB_ii ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_props] with s hs hs_prop
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    simp only [Finset.sum_singleton, one_mul]
    have hpow_pos : 0 < w ^ (∑ i, q.2 i) := pow_pos hw_pos _
    have hord_q := mem_phaseMultiIndices.mp hq
    have hwm_le : w ^ m ≤ w ^ (∑ i, q.2 i) :=
      pow_le_pow_of_le_one hw_pos.le hw_le1 (by omega)
    have hsingle : w ^ (∑ i, q.2 i) *
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2 ≤
        wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s) := by
      rw [wPhaseNuInvNormSq_def]
      exact Finset.single_le_sum
        (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦ w ^ (∑ i, r.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv r.1 r.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2)
        (fun r _ ↦ mul_nonneg (pow_nonneg hw_pos.le _)
          (integral_nonneg fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))) hq
    have hwm_pos : 0 < w ^ m := pow_pos hw_pos m
    have hinv_eq : w ^ (-(m : ℝ)) = (w ^ m)⁻¹ := by
      rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast]
    have hdiv : ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2 ≤
        (w ^ m)⁻¹ * wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s) := by
      rw [← mul_le_mul_iff_right₀ hwm_pos, ← mul_assoc,
        mul_inv_cancel₀ hwm_pos.ne', one_mul]
      have hint_nn : 0 ≤ ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.1 q.2 (picardForcing d γ b R u s) z.1 z.2) ^ 2 :=
        integral_nonneg fun z ↦ mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hwm_le hint_nn).trans hsingle
    have hu_m_nn : 0 ≤ phaseNormSq d m (u s) := phaseNormSq_nonneg d m (u s)
    have hu_N_nn : 0 ≤ phaseNormSq d N (u s) := phaseNormSq_nonneg d N (u s)
    have hu_m1_nn : 0 ≤ phaseNormSq d (m - 1) (u s) := phaseNormSq_nonneg d (m - 1) (u s)
    have hw_m_le : wPhaseNormSq d w m (u s) ≤ Mm₀ :=
      (wPhaseNormSq_le_phaseNormSq hw_pos.le hw_le1 m (u s)).trans
        ((hMm s hsIcc).trans (le_max_right 0 Mm))
    have hbd_rhs : wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s) ≤
        2 * ε * wPhaseNuNormSq d γ b w m (u s) + C_const := by
      have h1 := hs_prop.2
      have hMm_s : phaseNormSq d m (u s) ≤ Mm₀ := (hMm s hsIcc).trans (le_max_right 0 Mm)
      have hMN_s : phaseNormSq d N (u s) ≤ MN₀ := (hMN s hsIcc).trans (le_max_right 0 MN)
      have hMm1_s : phaseNormSq d (m - 1) (u s) ≤ Mm1₀ :=
        (hMm1 s hsIcc).trans (le_max_right 0 Mm1)
      have hmul_MN : 2 * phaseNormSq d m (u s) * phaseNormSq d N (u s) ≤ 2 * (Mm₀ * MN₀) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hMm_s hMN_s hu_N_nn (le_max_left 0 Mm)) zero_le_two
      have hsq_m1 : (phaseNormSq d (m - 1) (u s)) ^ 2 ≤ Mm1₀ ^ 2 := by
        nlinarith [le_max_left 0 Mm1]
      calc wPhaseNuInvNormSq d γ b w m (picardForcing d γ b R u s)
          ≤ 2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * wPhaseNormSq d w m (u s)) +
            2 * K_G * R ^ (2 * γ) *
              (2 * phaseNormSq d m (u s) * phaseNormSq d N (u s) +
               (phaseNormSq d (m - 1) (u s)) ^ 2) := h1
        _ ≤ 2 * (ε * wPhaseNuNormSq d γ b w m (u s) + C_K * Mm₀) +
            2 * K_G * R ^ (2 * γ) * (2 * (Mm₀ * MN₀) + Mm1₀ ^ 2) := by gcongr
        _ = 2 * ε * wPhaseNuNormSq d γ b w m (u s) + C_const := by dsimp only [C_const]; ring
    refine hdiv.trans ?_
    dsimp only [B]
    rw [hinv_eq]
    exact mul_le_mul_of_nonneg_left hbd_rhs (inv_nonneg.mpr hwm_pos.le)
  simpa only [Finset.sum_singleton, one_mul] using hsum_ii

lemma isPicardState_picardStep {N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : IsPhaseSmooth d ∞ φ₀) (hφ_fin : ∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤)
    (hφ_nu : ∀ m : ℕ, HasPhaseNuNorm d γ b m φ₀)
    {u : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPicardState d γ b T u) :
    IsPicardState d γ b T (picardStep d γ b R φ₀ u) := by
  have hS := isPicardState_guoS hd hγ₀ hγ₁ hb hT₀ hT₁ hφ_sm hφ_fin hφ_nu
  have hF := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R hu
  have hD_m : ∀ m : ℕ, N ≤ m →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (∀ p ∈ phaseMultiIndices d m,
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2
              (guoDuhamel d γ b (picardForcing d γ b R u) t) z.1 z.2) ^ 2)
            (volume.prod volume)) ∧
        phaseNormSq d m (guoDuhamel d γ b (picardForcing d γ b R u) t) ≤
          (Classical.choose (exists_duhamel_wPhase_est hd hγ₀ hγ₁ hb m)) *
            ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b 1 m (picardForcing d γ b R u s)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        HasPhaseNuNorm d γ b m (guoDuhamel d γ b (picardForcing d γ b R u) t)) ∧
      IntervalIntegrable
        (fun t ↦ phaseNuNormSq d γ b m (guoDuhamel d γ b (picardForcing d γ b R u) t))
        volume 0 T := by
    intro m hm
    obtain ⟨w₀, C_K, K_G, hw₀_pos, hw₀_le1, _, _, hprop⟩ :=
      picardForcing_wPhaseNuInv_props hd hN hm hγ₀ hγ₁ hb hR hT₀ hu zero_lt_one
    obtain ⟨hae_F, hii_F, _⟩ := hprop hw₀_pos le_rfl
    have hCD := Classical.choose_spec (exists_duhamel_wPhase_est hd hγ₀ hγ₁ hb m)
    obtain ⟨h1, h2, h3, _⟩ := hCD.2 zero_lt_one le_rfl hT₀ hT₁ hF hae_F hii_F
    refine ⟨fun t ht ↦ ⟨(h1 t ht).1, ?_⟩, h2, ?_⟩
    · simpa only [wPhaseNormSq_one] using (h1 t ht).2
    · simpa only [wPhaseNuNormSq_one] using h3
  have hD : IsPicardState d γ b T (guoDuhamel d γ b (picardForcing d γ b R u)) := {
    duhamel := isDuhamelForcing_guoDuhamel hγ₀ hγ₁ b hT₀ hF
    fin := fun t ht k ↦ by
      have hkN : N ≤ max N k := le_max_left N k
      have hL2 := ((hD_m (max N k) hkN).1 t ht).1
      exact phaseSobolevENorm_lt_top_of_l2
        ((isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hF ht).of_infty)
        fun p hp ↦ hL2 p (mem_phaseMultiIndices.mpr
          ((mem_phaseMultiIndices.mp hp).trans (le_max_right N k)))
    nu_ae := fun k ↦ by
      filter_upwards [(hD_m (max N k) (le_max_left N k)).2.1] with t ht p hp
      exact ht p (mem_phaseMultiIndices.mpr
        ((mem_phaseMultiIndices.mp hp).trans (le_max_right N k)))
    l2_bdd := fun k ↦ by
      let m := max N k
      obtain ⟨h1, _, _⟩ := hD_m m (le_max_left N k)
      let M := (Classical.choose (exists_duhamel_wPhase_est hd hγ₀ hγ₁ hb m)) *
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b 1 m (picardForcing d γ b R u s)
      refine ⟨M, fun t ht ↦ ?_⟩
      have hmono : phaseNormSq d k (guoDuhamel d γ b (picardForcing d γ b R u) t) ≤
          phaseNormSq d m (guoDuhamel d γ b (picardForcing d γ b R u) t) :=
        phaseNormSq_mono (le_max_right N k) (guoDuhamel d γ b (picardForcing d γ b R u) t)
      exact hmono.trans (h1 t ht).2
    nu_int := fun k ↦ by
      let m := max N k
      obtain ⟨_, hae_m, hii_m⟩ := hD_m m (le_max_left N k)
      have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v :=
        guoCollisionFreq_pos_ps hd hγ₀ hγ₁ hb
      have hν_cont : Continuous (guoCollisionFreq d γ b) :=
        (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
      have hD_df := isDuhamelForcing_guoDuhamel hγ₀ hγ₁ b hT₀ hF
      simp_rw [phaseNuNormSq_def]
      simpa only [one_mul] using intervalIntegrable_phase_sum_of_bound hT₀ (phaseMultiIndices d k)
        (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        (fun p t q ↦ guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b (picardForcing d γ b R u) t) q.1 q.2) ^ 2)
        (fun _ _ _ _ q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (fun p _ ↦ (hν_cont.comp (continuous_snd.comp continuous_snd)).mul
          ((hD_df.cont_deriv p.1 p.2).pow 2))
        (fun p hp ↦ hae_m.mono fun t ht ↦ ht p (mem_phaseMultiIndices.mpr
          ((mem_phaseMultiIndices.mp hp).trans (le_max_right N k))))
        hii_m (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
          have hle : phaseNuNormSq d γ b k (guoDuhamel d γ b (picardForcing d γ b R u) t) ≤
              phaseNuNormSq d γ b m (guoDuhamel d γ b (picardForcing d γ b R u) t) :=
            phaseNuNormSq_mono hd hγ₀ hγ₁ hb (le_max_right N k)
              (guoDuhamel d γ b (picardForcing d γ b R u) t)
          simpa only [phaseNuNormSq_def, one_mul] using hle)
  }
  exact hS.add hγ₀ hγ₁ hb hd hT₀ hD

end PicardStateAndClosure

end MeasureTheory
