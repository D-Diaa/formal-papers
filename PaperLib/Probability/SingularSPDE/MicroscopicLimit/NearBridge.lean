/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearMartingale

/-!
# Near-Stationary Martingale Bridge

Upgrades the error-vanishing and space-time regularity bounds for `patchedNearTimeInterp` to $L^2$
convergence of the drift error (`tendsto_upgraded_drift_L2_zero`), $L^1$ convergence of the
covariation error (`tendsto_upgraded_cov_L1_zero`), space-time $L^2$ lattice-box estimates
(`near_Z'_L2_bounds`), a jointly measurable grid realization (`upgradedGridVal`,
`patchedNearTimeInterpUpgraded`), and $L^2$ convergence of `sheLinearMartingale` to
`rescaledHeatMartBox` (`tendsto_sheLinearMartingale_sub_rescaledHeatMartBox_L2`).
All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.MicroscopicLimit.tendsto_upgraded_drift_L2_zero`
* `PaperLib.ProbabilityTheory.MicroscopicLimit.tendsto_upgraded_cov_L1_zero`
* `PaperLib.ProbabilityTheory.MicroscopicLimit.near_Z'_L2_bounds`
* `PaperLib.ProbabilityTheory.MicroscopicLimit.upgradedGridVal`
* `PaperLib.ProbabilityTheory.MicroscopicLimit.patchedNearTimeInterpUpgraded`
* `tendsto_sheLinearMartingale_sub_rescaledHeatMartBox_L2`
-/

public section

open Filter MeasureTheory Set Real ProbabilityTheory ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction
namespace PaperLib.ProbabilityTheory.MicroscopicLimit
section NearErrorConvergence

private lemma measureReal_mono_ae_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma z_rpow4_bd_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {K₀ κ₂ C₂ : ℝ} (hK₀ : 1 ≤ K₀) (hκ₂ : 0 ≤ κ₂) (hC₂ : 0 ≤ C₂)
    (hM4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * r) x om| ^ (2 * 2)) μ ∧
      ∫ om, |Z ((N : ℝ) ^ 2 * r) x om| ^ (2 * 2) ∂μ ≤
        C₂ * Real.exp (2 * ((2 : ℕ) : ℝ) * κ₂ * |(x : ℝ)| / (N : ℝ)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) {x : ℤ}
    (hx : |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ)) :
    Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤
      C₂ * Real.exp (4 * κ₂ * (K₀ + 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hU.good_null
  have hae : (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) =ᵐ[μ]
      fun om ↦ |Z ((N : ℝ) ^ 2 * r) x om| ^ 4 :=
    hgood.mono fun om hom ↦ by dsimp only; rw [hU.Z'_eq _ _ om hom]
  have hm := hM4 r hr x
  have hi : Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ :=
    hm.1.congr hae.symm
  have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hxR : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := by
    rw [← Int.cast_abs]
    have hx' : ((|x| : ℤ) : ℝ) ≤ (Nat.ceil (K₀ * (N : ℝ)) : ℝ) + 2 := by
      exact_mod_cast hx
    linarith
  have hxN : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 :=
    (div_le_iff₀ hN_pos).mpr (by nlinarith)
  have hexp : 2 * ((2 : ℕ) : ℝ) * κ₂ * |(x : ℝ)| / (N : ℝ) ≤
      4 * κ₂ * (K₀ + 3) := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
    calc 4 * κ₂ * |(x : ℝ)| / (N : ℝ)
        = 4 * κ₂ * (|(x : ℝ)| / (N : ℝ)) := by ring
      _ ≤ 4 * κ₂ * (K₀ + 3) := by gcongr
  refine ⟨hi, (integral_congr_ae hae).trans_le ?_⟩
  have h4m := hm.2
  rw [show 2 * 2 = 4 by norm_num] at h4m
  exact h4m.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC₂)

/-- $L^2(P_N)$ convergence to $0$ of the upgraded microscopic drift error pairing on $[0, T]$. -/
lemma tendsto_upgraded_drift_L2_zero {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)} {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N : ℕ ↦ ∫ om, |∫ r in (0 : ℝ)..t,
      microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N)
      atTop (𝓝 0) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨κ₂, hκ₂, C₂, hC₂, hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  let Y : ∀ N, Ω N → ℝ := fun N om ↦
    ∫ r in (0 : ℝ)..t, microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
  let X : ∀ N, Ω N → ℝ := fun N om ↦ Y N om ^ 2
  have hX_bd : ∀ᶠ N in atTop,
      AEMeasurable (X N) (P N) ∧ Integrable (fun om ↦ |X N om| ^ 2) (P N) ∧
      ∫ om, |X N om| ^ 2 ∂P N ≤ ((C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4) := by
    filter_upwards [hU_ev, hM4_ev] with N ⟨hN, hU⟩ hM4
    have hZ'_p4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
        |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4) (P N) ∧
        ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂P N ≤ C_p4 :=
      fun _ hr _ hx ↦ z_rpow4_bd_of_upgraded hN hU hK₀ hκ₂ hC₂ hM4 hr hx
    have hdr := driftPairing_L4_le_of_upgraded hN hCD hT hU hK₀ hC₀
      (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCp4 hZ'_p4 ht
    have hX4 : (fun om ↦ |X N om| ^ 2) = fun om ↦ |Y N om| ^ 4 := by
      ext om; dsimp only [X]
      rw [abs_of_nonneg (sq_nonneg (Y N om)), ← sq_abs (Y N om), ← pow_mul]
    exact ⟨hdr.1.pow_const 2, by rw [hX4]; exact hdr.2.1, by rw [hX4]; exact hdr.2.2⟩
  have hX_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |X N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hvan := hErr.drift_vanish φ hφ hsupp (√δ) (Real.sqrt_pos.mpr hδ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvan
    filter_upwards [hU_ev] with N ⟨_, hU⟩
    have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
    have hD_ae : ∀ᵐ om ∂P N, ∀ τ x, D' N τ x om = D N τ x om :=
      hgood.mono fun om h τ x ↦ hU.D'_eq τ x om h
    refine measureReal_mono_ae_aux ?_
    filter_upwards [hD_ae] with om hom hlt
    have hlt' : δ < Y N om ^ 2 := by
      simpa only [mem_ofPred_eq, X, abs_of_nonneg (sq_nonneg (Y N om))] using hlt
    have hsq : √δ < |Y N om| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hδ.le hlt'
    have heq_D : Y N om = ∫ r in (0 : ℝ)..t,
        microscopicDriftPairing N φ (fun x ↦ D N ((N : ℝ) ^ 2 * r) x om) := by
      dsimp only [Y]; congr 1; ext r; congr 1; ext x; exact hom _ x
    exact ⟨t, ht, by simpa only [heq_D] using hsq⟩
  have hlim := tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd
    (hX_bd.mono fun _ h ↦ h.1) hX_prob (by positivity) (hX_bd.mono fun _ h ↦ h.2)
  refine hlim.congr fun N ↦ integral_congr_ae (.of_forall fun om ↦ ?_)
  dsimp only [X]; rw [abs_of_nonneg (sq_nonneg _), sq_abs]

/-- $L^1(P_N)$ convergence to $0$ of the upgraded microscopic covariation error pairing on
$[0, T]$. -/
lemma tendsto_upgraded_cov_L1_zero {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)} {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N : ℕ ↦ ∫ om, |∫ r in (0 : ℝ)..t,
      microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)| ∂P N)
      atTop (𝓝 0) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨κ₂, hκ₂, C₂, hC₂, hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂ * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  let Y : ∀ N, Ω N → ℝ := fun N om ↦ ∫ r in (0 : ℝ)..t,
    microscopicCovErrorPairing N φ (fun x y ↦ E' N ((N : ℝ) ^ 2 * r) x y om)
  have hY_bd : ∀ᶠ N in atTop,
      AEMeasurable (Y N) (P N) ∧ Integrable (fun om ↦ |Y N om| ^ 2) (P N) ∧
      ∫ om, |Y N om| ^ 2 ∂P N ≤
        ((C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4) := by
    filter_upwards [hU_ev, hM4_ev] with N ⟨hN, hU⟩ hM4
    exact covErrorPairing_L2_le_of_upgraded hN hCE hT hU hK₀ hC₀
      (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCp4
      (fun _ hr _ hx ↦ z_rpow4_bd_of_upgraded hN hU hK₀ hκ₂ hC₂ hM4 hr hx) ht
  have hY_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |Y N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hvan := hErr.cov_vanish φ hφ hsupp δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvan
    filter_upwards [hU_ev] with N ⟨_, hU⟩
    have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
    have hE_ae : ∀ᵐ om ∂P N, ∀ τ x y, E' N τ x y om = E N τ x y om :=
      hgood.mono fun om h τ x y ↦ hU.E'_eq τ x y om h
    refine measureReal_mono_ae_aux ?_
    filter_upwards [hE_ae] with om hom hlt
    have heq_E : Y N om = ∫ r in (0 : ℝ)..t,
        microscopicCovErrorPairing N φ (fun x y ↦ E N ((N : ℝ) ^ 2 * r) x y om) := by
      dsimp only [Y]; congr 1; ext r; congr 1; ext x y; exact hom _ x y
    exact ⟨t, ht, by simpa only [heq_E] using hlt⟩
  exact tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd
    (hY_bd.mono fun _ h ↦ h.1) hY_prob (by positivity) (hY_bd.mono fun _ h ↦ h.2)

end NearErrorConvergence

section NearMartingaleProximity

private lemma aemeasurable_Z'_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : ℤ) :
    AEMeasurable (fun om ↦ Z' ((N : ℝ) ^ 2 * r) x om) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
  exact ((hU.Z'_sm _ hrN x).measurable.mono (𝒢.le _) le_rfl).aemeasurable

private lemma eLpNorm_ofReal_eq_ofReal_rpow_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ om, |f om| ^ p ∂μ) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hf_int : Integrable (fun om ↦ |f om| ^ p) μ := by
    have h1 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have hEq : ∫⁻ om, ‖f om‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ om, |f om| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all μ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun om ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hEq, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]

private lemma integral_sq_transfer_rpow_box {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {p K₀ κ B : ℝ} (hp : 2 ≤ p)
    (_hK₀ : 0 ≤ K₀) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    {Good : Set Ω} (hG_null : μ Goodᶜ = 0)
    {f g : Ω → ℝ} (hg_m : AEMeasurable g μ)
    (heq : ∀ om ∈ Good, f om = g om)
    (hfp : Integrable (fun om ↦ |f om| ^ p) μ)
    {x : ℤ} (hx : x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2))
    (hf_bd : ∫ om, |f om| ^ p ∂μ ≤ B * Real.exp (p * κ * |(x : ℝ)| / (N : ℝ))) :
    Integrable (fun om ↦ |g om| ^ 2) μ ∧
      ∫ om, |g om| ^ 2 ∂μ ≤ B ^ (2 / p) * Real.exp (2 * κ * (K₀ + 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hG_null
  have hae : f =ᵐ[μ] g := hgood.mono heq
  have haep : (fun om ↦ |f om| ^ p) =ᵐ[μ] fun om ↦ |g om| ^ p :=
    hae.mono fun om hom ↦ by dsimp only; rw [hom]
  have hgp : Integrable (fun om ↦ |g om| ^ p) μ := hfp.congr haep
  have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
  have hx_abs : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := by
    have h1 : -((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
    have h2 : (x : ℝ) ≤ ((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) := by exact_mod_cast hx.2
    push_cast at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxN : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := (div_le_iff₀ hN_pos).mpr (by nlinarith)
  have hexp : p * κ * |(x : ℝ)| / (N : ℝ) ≤ p * κ * (K₀ + 3) := by
    calc p * κ * |(x : ℝ)| / (N : ℝ) = p * κ * (|(x : ℝ)| / (N : ℝ)) := by ring
      _ ≤ p * κ * (K₀ + 3) := by gcongr
  have hp_bd : ∫ om, |g om| ^ p ∂μ ≤ B * Real.exp (p * κ * (K₀ + 3)) :=
    (integral_congr_ae haep.symm).trans_le
      (hf_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB))
  have hg_memp : MemLp g (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hg_m.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
    simpa only [Real.norm_eq_abs] using hgp
  have hg_mem2 : MemLp g (ENNReal.ofReal 2) μ :=
    hg_memp.mono_exponent (ENNReal.ofReal_le_ofReal hp)
  have hg2_int : Integrable (fun om ↦ |g om| ^ 2) μ := by
    have hg_mem2' : MemLp g 2 μ := by simpa [ENNReal.ofReal_ofNat] using hg_mem2
    simpa only [sq_abs] using hg_mem2'.integrable_sq
  have hle_eLp : eLpNorm g (ENNReal.ofReal 2) μ ≤ eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp)
  rw [eLpNorm_ofReal_eq_ofReal_rpow_aux two_pos hg_mem2,
    eLpNorm_ofReal_eq_ofReal_rpow_aux hp_pos hg_memp] at hle_eLp
  have h2_nn : 0 ≤ (∫ om, |g om| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2) _
  have hp_nn : 0 ≤ (∫ om, |g om| ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  have hle_real : (∫ om, |g om| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      (B * Real.exp (p * κ * (K₀ + 3))) ^ (1 / p) :=
    ((ENNReal.ofReal_le_ofReal_iff hp_nn).mp hle_eLp).trans
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hp_bd
        (by positivity))
  have h2_sq := Real.rpow_le_rpow h2_nn hle_real (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : ((∫ om, |g om| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) =
      ∫ om, |g om| ^ 2 ∂μ := by
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2),
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
    exact integral_congr_ae (.of_forall fun _ ↦ Real.rpow_two _)
  have hrhs : ((B * Real.exp (p * κ * (K₀ + 3))) ^ (1 / p)) ^ (2 : ℝ) =
      B ^ (2 / p) * Real.exp (2 * κ * (K₀ + 3)) := by
    rw [← Real.rpow_mul (mul_nonneg hB (Real.exp_pos _).le),
      show (1 / p) * (2 : ℝ) = 2 / p by ring,
      Real.mul_rpow hB (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp [hp_pos.ne']
  exact ⟨hg2_int, (hlhs.symm.trans_le h2_sq).trans_eq hrhs⟩

/-- Uniform $O(1)$ bound on the rescaled discrete Laplacian
$N^2 \Delta_{\mathrm{disc}}(\varphi(\cdot / N))$ of a $C^2$ test function $\varphi$ with bounded
second derivative. -/
lemma discreteLaplacian_phi_abs_le {φ : ℝ → ℝ} {C₂ : ℝ} (_hC₂ : 0 ≤ C₂)
    (hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧
      HasDerivAt (deriv φ) (deriv (deriv φ) z) z)
    (hbd2 : ∀ z : ℝ, |deriv (deriv φ) z| ≤ C₂) {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    |(N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x| ≤
      2 * C₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := (N : ℝ)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr hN_pos
  let x₀ : ℝ := (x : ℝ) / (N : ℝ)
  have hcont_f : ContinuousOn φ (Icc x₀ (x₀ + h)) :=
    fun z _ ↦ (hda z).1.continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn φ (Icc (x₀ - h) x₀) :=
    fun z _ ↦ (hda z).1.continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith)
    hcont_f fun z _ ↦ (hda z).1
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith)
    hcont_f' fun z _ ↦ (hda z).1
  have hc_lt : c₂ < c₁ := hc₂_mem.2.trans hc₁_mem.1
  have hcont_df : ContinuousOn (deriv φ) (Icc c₂ c₁) :=
    fun z _ ↦ (hda z).2.continuousAt.continuousWithinAt
  obtain ⟨c₃, _, hc₃_eq⟩ := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hc_lt
    hcont_df fun z _ ↦ (hda z).2
  have hdiff1 : φ (x₀ + h) - φ x₀ = h * deriv φ c₁ := by
    have h1 := (eq_div_iff (by linarith : x₀ + h - x₀ ≠ 0)).mp hc₁_eq; linarith
  have hdiff2 : φ x₀ - φ (x₀ - h) = h * deriv φ c₂ := by
    have h2 := (eq_div_iff (by linarith : x₀ - (x₀ - h) ≠ 0)).mp hc₂_eq; linarith
  have hdiff3 : deriv φ c₁ - deriv φ c₂ = (c₁ - c₂) * deriv (deriv φ) c₃ := by
    have h3 := (eq_div_iff (sub_pos.mpr hc_lt).ne').mp hc₃_eq; linarith
  have hc_sub : c₁ - c₂ ≤ 2 * h := by linarith [hc₁_mem.2, hc₂_mem.1]
  have ha : ((x + 1 : ℤ) : ℝ) / (N : ℝ) = x₀ + h := by push_cast; dsimp only [x₀, h]; ring
  have hb : ((x - 1 : ℤ) : ℝ) / (N : ℝ) = x₀ - h := by push_cast; dsimp only [x₀, h]; ring
  have hlap_eq : DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x =
      h * ((c₁ - c₂) * deriv (deriv φ) c₃) := by
    rw [DiscreteHeat.discreteLaplacian_def, ha, hb]
    calc φ (x₀ + h) + φ (x₀ - h) - 2 * φ x₀ =
          (φ (x₀ + h) - φ x₀) - (φ x₀ - φ (x₀ - h)) := by ring
      _ = h * deriv φ c₁ - h * deriv φ c₂ := by rw [hdiff1, hdiff2]
      _ = h * ((c₁ - c₂) * deriv (deriv φ) c₃) := by rw [← mul_sub, hdiff3]
  rw [hlap_eq, abs_mul, abs_of_pos (sq_pos_of_pos hN_pos), abs_mul, abs_mul,
    abs_of_pos hh_pos, abs_of_pos (sub_pos.mpr hc_lt)]
  have hc2_div : (N : ℝ) ^ 2 * (h * ((c₁ - c₂) * |deriv (deriv φ) c₃|)) ≤
      (N : ℝ) ^ 2 * (h * ((2 * h) * C₂)) := by gcongr; exact hbd2 c₃
  have h2C : (N : ℝ) ^ 2 * (h * ((2 * h) * C₂)) = 2 * C₂ := by
    dsimp only [h]; field_simp [hN_pos.ne']
  exact hc2_div.trans_eq h2C

/-- Time-linearly interpolated grid value of upgraded lattice field `Z'` on a uniform `M`-step
time mesh of `[0, T]`. -/
@[expose] noncomputable def upgradedGridVal {Ω : Type*} (T : ℝ) (N M : ℕ)
    (Z' : ℝ → ℤ → Ω → ℝ) (r : ℝ) (x : ℤ) (om : Ω) : ℝ :=
  ∑ k : Fin (M + 1),
    hatWeight 0 T M k.1 r * Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) x om

/-- Joint space-time-sample measurability of `upgradedGridVal` on `[0, T] × Ω` for any step count
`M ≥ 1`. -/
lemma upgradedGridVal_joint_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 ≤ T) {N M : ℕ} (hM : 1 ≤ M) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (x : ℤ) :
    Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ upgradedGridVal T N M Z' p.1.1 x p.2) := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hw : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ hatWeight 0 T M k.1 p.1.1) :=
    ((continuous_hatWeight 0 T M k.1).comp continuous_subtype_val).measurable.comp
      measurable_fst
  have hk_mem : (N : ℝ) ^ 2 * timeGridPt 0 T M k.1 ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
    have ht := timeGridPt_mem_Icc hT hM (Nat.le_of_lt_succ k.2)
    exact ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  exact hw.mul
    (((hU.Z'_sm _ hk_mem x).measurable.mono (𝒢.le _) le_rfl).comp measurable_snd)

/-- Continuity in time on `[0, T]` of `upgradedGridVal` for every spatial site `x` and sample `om`.
-/
lemma upgradedGridVal_continuous {Ω : Type*} {T : ℝ} {N M : ℕ} (Z' : ℝ → ℤ → Ω → ℝ)
    (x : ℤ) (om : Ω) :
    Continuous (fun r : Icc (0 : ℝ) T ↦ upgradedGridVal T N M Z' r.1 x om) :=
  continuous_finset_sum_c Finset.univ _ fun k _ ↦
    ((continuous_hatWeight 0 T M k.1).comp continuous_subtype_val).mul continuous_const

/-- Commutation of `piecewiseTimeInterp 0 T M` with `spatialLinearInterp N` via
`upgradedGridVal`. -/
lemma piecewiseTimeInterp_spatialLinearInterp_eq_gridVal {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (Z' : ℝ → ℤ → Ω → ℝ) (om : Ω) (r : Icc (0 : ℝ) T) :
    piecewiseTimeInterp 0 T M
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) r =
      spatialLinearInterp N (upgradedGridVal T N M Z' r.1 · om) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc hT hM r.2
  rw [piecewiseTimeInterp_eq_of_mem_Icc hT hM _ hj hr_cell]
  ext y
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, smul_eq_mul, spatialLinearInterp_apply_of_ne_zero hN0,
    spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
  have hsum_eq : ∀ z : ℤ, upgradedGridVal T N M Z' r.1 z om =
      (1 - (r.1 - timeGridPt 0 T M j) / ((T - 0) / (M : ℝ))) *
        Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M j) z om +
      ((r.1 - timeGridPt 0 T M j) / ((T - 0) / (M : ℝ))) *
        Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) z om := fun z ↦ by
    have hp := piecewiseTimeInterp_apply_of_mem_Icc hT hM
      (fun k ↦ ContinuousMap.const ℝ (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) z om))
      hj hr_cell 0
    rw [piecewiseTimeInterp_apply] at hp
    dsimp only [upgradedGridVal]
    simpa only [ContinuousMap.const_apply] using hp
  rw [hsum_eq _, hsum_eq _]; ring

/-- Measurability of the upgraded patched time-interpolated process on `[0, T]` as a
`C([0, T], C(ℝ, ℝ))`-valued random variable. -/
lemma measurable_patchedNearTimeInterp_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hT : 0 ≤ T) (N₀ : ℕ) :
    Measurable (fun om ↦
      if N₀ ≤ N then
        piecewiseTimeInterp 0 T (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om))
      else 0) := by
  by_cases hN : N₀ ≤ N
  · simp only [hN, ↓reduceIte]
    let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
    refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    change Measurable (fun om ↦ piecewiseTimeInterp 0 T (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) t x)
    simp_rw [piecewiseTimeInterp_apply]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
    by_cases hN0 : N = 0
    · subst hN0; simp [measurable_const]
    · simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
      have htk : (N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1 ∈
          Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
        have ht := timeGridPt_mem_Icc hT (by omega : 1 ≤ N ^ 3 + 1) (Nat.le_of_lt_succ k.2)
        exact ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
      have hZm : ∀ z : ℤ, Measurable (fun om ↦
          Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) z om) := fun z ↦
        (hU.Z'_sm _ htk z).measurable.mono (𝒢.le _) le_rfl
      exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
  · simp only [hN, ↓reduceIte]; exact measurable_const

/-- Uniform-in-`N` $L^2$ moment, nearest-neighbor spatial increment, and short-step temporal
increment bounds for the upgraded field `Z'` on compact lattice boxes. -/
lemma near_Z'_L2_bounds {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    ∃ (C_val C_sp C_tm : ℝ), 0 ≤ C_val ∧ 0 ≤ C_sp ∧ 0 ≤ C_tm ∧
      ∀ᶠ N : ℕ in atTop,
        1 ≤ N ∧
        (∀ r ∈ Icc (0 : ℝ) T,
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N) ∧
          ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂P N ≤ C_val) ∧
        (∀ r ∈ Icc (0 : ℝ) T,
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
          Integrable (fun om ↦
            |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om - Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N) ∧
          ∫ om,
              |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om - Z' N ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂P N ≤
            C_sp * (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
          r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
          ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
            Integrable (fun om ↦
              |Z' N ((N : ℝ) ^ 2 * r₂) x om - Z' N ((N : ℝ) ^ 2 * r₁) x om| ^ 2) (P N) ∧
            ∫ om,
                |Z' N ((N : ℝ) ^ 2 * r₂) x om - Z' N ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂P N ≤
              C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨κ, A_sp, A_tm, B_tm, C_32, hκ, hAsp, hAtm, hBtm, hC32, hSpTm_ev⟩ :=
    eventually_nearStationary_spaceTime_bounds hα hT hSemi hMom hInit
  let C_val : ℝ := C_32 ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 3))
  let C_sp : ℝ := (2 * A_sp) ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 4))
  let C_tm : ℝ := (A_tm * T ^ 4 + B_tm) ^ (1 / 16 : ℝ) * Real.exp (2 * κ * (K₀ + 3))
  refine ⟨C_val, C_sp, C_tm, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hU_ev, hSpTm_ev] with N ⟨hN, hU⟩ ⟨_, h_val, h_sp, h_tm⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgood : ∀ᵐ om ∂P N, om ∈ Good N := mem_ae_iff.mpr hU.good_null
  have hbox_abs : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := fun x hx ↦ by
    have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
    have h1 : -((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast hx.1
    have h2 : (x : ℝ) ≤ ((Nat.ceil (K₀ * (N : ℝ)) + 2 : ℕ) : ℝ) := by
      exact_mod_cast hx.2
    push_cast at h1 h2
    have hx_abs : |(x : ℝ)| ≤ K₀ * (N : ℝ) + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
  refine ⟨hN, fun r hr x hx ↦ ?_, fun r hr x hx ↦ ?_,
      fun r₁ r₂ hr1 hr12 hr2 hdt x hx ↦ ?_⟩
  · have htr := integral_sq_transfer_rpow_box hN (p := 32) (by norm_num) (by positivity) hκ hC32
      hU.good_null (f := fun om ↦ Z N ((N : ℝ) ^ 2 * r) x om)
      (aemeasurable_Z'_of_upgraded hU hr x)
      (fun om hom ↦ (hU.Z'_eq _ _ om hom).symm)
      (by simpa only [Real.rpow_ofNat] using (h_val r hr x).1) hx
      (by simpa only [Real.rpow_ofNat] using (h_val r hr x).2)
    simpa only [show (2 : ℝ) / 32 = 1 / 16 by norm_num] using htr
  · have hm_g : AEMeasurable
        (fun om ↦ Z' N ((N : ℝ) ^ 2 * r) (x + 1) om - Z' N ((N : ℝ) ^ 2 * r) x om) (P N) :=
      (aemeasurable_Z'_of_upgraded hU hr (x + 1)).sub (aemeasurable_Z'_of_upgraded hU hr x)
    have hae : (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) (x + 1) om -
          Z N ((N : ℝ) ^ 2 * r) x om| ^ 32) =ᵐ[P N]
        fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
          Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32 :=
      hgood.mono fun om hom ↦ by
        dsimp only; rw [hU.Z'_eq _ _ om hom, hU.Z'_eq _ _ om hom]
    have hg32 : Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
        Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32) (P N) := (h_sp r hr x (x + 1)).1.congr hae
    have hdiff_id : |((x + 1 : ℤ) : ℝ) - (x : ℝ)| = 1 := by
      push_cast; norm_num
    have hxp1_N : |((x + 1 : ℤ) : ℝ)| / (N : ℝ) ≤ K₀ + 4 := by
      have htri : |((x + 1 : ℤ) : ℝ)| ≤ |(x : ℝ)| + 1 := by
        push_cast; exact (abs_add_le (x : ℝ) 1).trans_eq (by norm_num)
      calc |((x + 1 : ℤ) : ℝ)| / (N : ℝ)
          ≤ (|(x : ℝ)| + 1) / (N : ℝ) := div_le_div_of_nonneg_right htri hN_pos.le
        _ = |(x : ℝ)| / (N : ℝ) + (N : ℝ)⁻¹ := by ring
        _ ≤ (K₀ + 3) + 1 := add_le_add (hbox_abs x hx) (inv_le_one_of_one_le₀ hN_ge1)
        _ = K₀ + 4 := by ring
    have hexp_sum : Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) ≤
        2 * Real.exp (32 * κ * (K₀ + 4)) := by
      have hx_N : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 4 := (hbox_abs x hx).trans (by linarith)
      have h1 : 32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ) ≤ 32 * κ * (K₀ + 4) := by
        calc 32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)
            = 32 * κ * (|((x + 1 : ℤ) : ℝ)| / (N : ℝ)) := by ring
          _ ≤ 32 * κ * (K₀ + 4) := by gcongr
      have h2 : 32 * κ * |(x : ℝ)| / (N : ℝ) ≤ 32 * κ * (K₀ + 4) := by
        calc 32 * κ * |(x : ℝ)| / (N : ℝ)
            = 32 * κ * (|(x : ℝ)| / (N : ℝ)) := by ring
          _ ≤ 32 * κ * (K₀ + 4) := by gcongr
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    let B : ℝ := 2 * A_sp * ((N : ℝ) ^ (-8 : ℝ)) * Real.exp (32 * κ * (K₀ + 4))
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have h32_bd : ∫ om, |Z' N ((N : ℝ) ^ 2 * r) (x + 1) om -
        Z' N ((N : ℝ) ^ 2 * r) x om| ^ 32 ∂P N ≤ B := by
      refine (integral_congr_ae hae.symm).trans_le ((h_sp r hr x (x + 1)).2.trans ?_)
      rw [hdiff_id, one_div, inv_pow, ← Real.rpow_natCast (N : ℝ) 8,
        ← Real.rpow_neg hN_pos.le]
      calc A_sp * (N : ℝ) ^ (-((8 : ℕ) : ℝ)) *
            (Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
              Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))
          ≤ A_sp * (N : ℝ) ^ (-((8 : ℕ) : ℝ)) * (2 * Real.exp (32 * κ * (K₀ + 4))) := by
            refine mul_le_mul_of_nonneg_left hexp_sum (by positivity)
        _ = B := by
          rw [show -((8 : ℕ) : ℝ) = (-8 : ℝ) by norm_num]; dsimp only [B]; ring
    have h2 := integral_sq_le_of_integral_pow32 hm_g hg32 hB h32_bd
    refine ⟨h2.1, h2.2.trans_eq ?_⟩
    have hB_eq : B = (2 * A_sp * Real.exp (32 * κ * (K₀ + 4))) * (N : ℝ) ^ (-8 : ℝ) := by
      dsimp only [B]; ring
    have hexp16 : (Real.exp (32 * κ * (K₀ + 4))) ^ (1 / 16 : ℝ) =
        Real.exp (2 * κ * (K₀ + 4)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    rw [hB_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hN_pos.le, Real.mul_rpow (by positivity) (by positivity),
      hexp16, show (-8 : ℝ) * (1 / 16 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  · have hsp : A_tm * (r₂ - r₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹ ≤
        (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹ := by
      have hpow4 : (r₂ - r₁) ^ 4 ≤ T ^ 4 * ((N : ℝ) ^ 12)⁻¹ := by
        calc (r₂ - r₁) ^ 4
            ≤ (T / ((N : ℝ) ^ 3)) ^ 4 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hr12) hdt 4
          _ = T ^ 4 * ((N : ℝ) ^ 12)⁻¹ := by ring
      have h13 : ((N : ℝ) ^ 13)⁻¹ ≤ ((N : ℝ) ^ 12)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hN_ge1 (by omega : 12 ≤ 13))
      calc A_tm * (r₂ - r₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹
          ≤ A_tm * (T ^ 4 * ((N : ℝ) ^ 12)⁻¹) + B_tm * ((N : ℝ) ^ 12)⁻¹ := by gcongr
        _ = (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹ := by ring
    have h2 := integral_sq_transfer_rpow_box hN (p := 32) (by norm_num) (by positivity) hκ
      (by positivity : 0 ≤ (A_tm * T ^ 4 + B_tm) * ((N : ℝ) ^ 12)⁻¹) hU.good_null
      (f := fun om ↦ Z N ((N : ℝ) ^ 2 * r₂) x om - Z N ((N : ℝ) ^ 2 * r₁) x om)
      ((aemeasurable_Z'_of_upgraded hU ⟨hr1.trans hr12, hr2⟩ x).sub
        (aemeasurable_Z'_of_upgraded hU ⟨hr1, hr12.trans hr2⟩ x))
      (fun om hom ↦ by
        rw [Pi.sub_apply, hU.Z'_eq _ _ om hom, hU.Z'_eq _ _ om hom])
      (by simpa only [Real.rpow_ofNat] using (h_tm r₁ r₂ hr1 hr12 hr2 x).1) hx
      (by simpa only [Real.rpow_ofNat] using ((h_tm r₁ r₂ hr1 hr12 hr2 x).2.trans
        (mul_le_mul_of_nonneg_right hsp (Real.exp_pos _).le)))
    rw [show (2 : ℝ) / 32 = 1 / 16 by norm_num] at h2
    refine ⟨h2.1, h2.2.trans_eq ?_⟩
    have hrp : (((N : ℝ) ^ 12)⁻¹) ^ (1 / 16 : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) 12, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), hrp]
    dsimp only [C_tm]; ring

/-- $L^2(\mu)$ proximity between the time-grid linear interpolation `upgradedGridVal` on the
$N^3 + 1$ mesh and the continuous-time field `Z'`. -/
lemma Z'Grid_sub_Z'_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {C_tm : ℝ} (_hCtm : 0 ≤ C_tm) (x : ℤ)
    (h_tm : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
      Integrable (fun om ↦
        |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂μ ≤
        C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    Integrable (fun om ↦
      |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
    ∫ om, |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤
      4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hM : 1 ≤ N ^ 3 + 1 := by omega
  obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc hT hM hr
  let t₁ := timeGridPt 0 T (N ^ 3 + 1) j
  let t₂ := timeGridPt 0 T (N ^ 3 + 1) (j + 1)
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) T := timeGridPt_mem_Icc hT.le hM (by omega)
  have ht₂_mem : t₂ ∈ Icc (0 : ℝ) T := timeGridPt_mem_Icc hT.le hM (by omega)
  have hgap : t₂ - t₁ ≤ T / ((N : ℝ) ^ 3) := by
    dsimp only [t₁, t₂]; rw [timeGridPt_sub_timeGridPt, sub_zero]; push_cast
    rw [show ((j : ℝ) + 1 - (j : ℝ)) * (T / ((N : ℝ) ^ 3 + 1)) =
      T / ((N : ℝ) ^ 3 + 1) by ring]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_le_div_of_nonneg_left hT.le (pow_pos hN_pos 3) (by linarith)
  have hpt_eq : ∀ om : Ω, upgradedGridVal T N (N ^ 3 + 1) Z' r x om =
      (1 - (r - t₁) / ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ))) * Z' ((N : ℝ) ^ 2 * t₁) x om +
      ((r - t₁) / ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ))) * Z' ((N : ℝ) ^ 2 * t₂) x om :=
    fun om ↦ by
      have hp := piecewiseTimeInterp_apply_of_mem_Icc hT hM
        (fun k ↦ ContinuousMap.const ℝ
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) x om)) hj
        (t := ⟨r, hr⟩) hr_cell 0
      rw [piecewiseTimeInterp_apply] at hp; dsimp only [upgradedGridVal]
      simpa only [ContinuousMap.const_apply] using hp
  have hh_pos : 0 < (T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hT) (by positivity)
  have ht_gap : t₂ - t₁ = (T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ) := by
    dsimp only [t₁, t₂]; rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hθ_nn : 0 ≤ (r - t₁) / ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hr_cell.1) hh_pos.le
  have hθ_le : (r - t₁) / ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hh_pos]; linarith [hr_cell.2, ht_gap]
  have hpt_bd : ∀ om : Ω,
      |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ≤
        2 * |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| ^ 2 +
        2 * |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 := fun om ↦ by
    let θ := (r - t₁) / ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ))
    have hsub : upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om =
        (1 - θ) * (Z' ((N : ℝ) ^ 2 * t₁) x om - Z' ((N : ℝ) ^ 2 * r) x om) +
        θ * (Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om) := by
      rw [hpt_eq om]; ring
    have htri : |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ≤
        |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| +
        |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| := by
      rw [hsub]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_le), abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      · rw [abs_mul, abs_of_nonneg hθ_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ_le
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) htri 2,
      sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| -
        |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om|)]
  have hm_grid : AEMeasurable (fun om ↦ upgradedGridVal T N (N ^ 3 + 1) Z' r x om) μ :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (aemeasurable_Z'_of_upgraded hU
      (timeGridPt_mem_Icc hT.le hM (Nat.le_of_lt_succ k.2)) x).const_mul _
  have hm_diff : AEStronglyMeasurable (fun om ↦
      |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      (hm_grid.sub (aemeasurable_Z'_of_upgraded hU hr x))).pow_const 2).aestronglyMeasurable
  have hb1 := h_tm t₁ r ht₁_mem.1 hr_cell.1 hr.2 (by linarith [hr_cell.2, hgap])
  have hb2 := h_tm r t₂ hr.1 hr_cell.2 ht₂_mem.2 (by linarith [hr_cell.1, hgap])
  have hmaj : Integrable (fun om ↦
      2 * |Z' ((N : ℝ) ^ 2 * r) x om - Z' ((N : ℝ) ^ 2 * t₁) x om| ^ 2 +
      2 * |Z' ((N : ℝ) ^ 2 * t₂) x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    (hb1.1.const_mul 2).add (hb2.1.const_mul 2)
  have hint : Integrable (fun om ↦
      |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    hmaj.mono' hm_diff (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd om)
  refine ⟨hint, (integral_mono hint hmaj hpt_bd).trans ?_⟩
  rw [integral_add (hb1.1.const_mul 2) (hb2.1.const_mul 2),
    integral_const_mul, integral_const_mul]
  linarith [hb1.2, hb2.2]

/-- Uniform $L^2(\mu)$ moment bound for `upgradedGridVal` on the $N^3 + 1$ mesh. -/
lemma upgradedGridVal_L2_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {C_val C_tm : ℝ} (_hCval : 0 ≤ C_val) (hCtm : 0 ≤ C_tm) (x : ℤ)
    (h_val : ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤ C_val)
    (h_tm : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      r₂ - r₁ ≤ T / ((N : ℝ) ^ 3) →
      Integrable (fun om ↦
        |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r₂) x om - Z' ((N : ℝ) ^ 2 * r₁) x om| ^ 2 ∂μ ≤
        C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    Integrable (fun om ↦ |upgradedGridVal T N (N ^ 3 + 1) Z' r x om| ^ 2) μ ∧
    ∫ om, |upgradedGridVal T N (N ^ 3 + 1) Z' r x om| ^ 2 ∂μ ≤ 2 * C_val + 8 * C_tm := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd := Z'Grid_sub_Z'_L2_le hT hN hU hCtm x h_tm hr
  have hv := h_val r hr
  have hm_grid : AEMeasurable (fun om ↦ upgradedGridVal T N (N ^ 3 + 1) Z' r x om) μ :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦
      (aemeasurable_Z'_of_upgraded hU (timeGridPt_mem_Icc hT.le (by omega)
        (Nat.le_of_lt_succ k.2)) x).const_mul _
  have hm_sq : AEStronglyMeasurable
      (fun om ↦ |upgradedGridVal T N (N ^ 3 + 1) Z' r x om| ^ 2) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hm_grid).pow_const 2).aestronglyMeasurable
  have hpt : ∀ om, |upgradedGridVal T N (N ^ 3 + 1) Z' r x om| ^ 2 ≤
      2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
      2 * |upgradedGridVal T N (N ^ 3 + 1) Z' r x om -
        Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 := fun om ↦ by
    have htri : |upgradedGridVal T N (N ^ 3 + 1) Z' r x om| ≤ |Z' ((N : ℝ) ^ 2 * r) x om| +
        |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| := by
      have hid := abs_add_le (Z' ((N : ℝ) ^ 2 * r) x om)
        (upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om)
      simpa only [add_sub_cancel] using hid
    have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
    nlinarith only [hpow, sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om| -
      |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om|)]
  have hmaj : Integrable (fun om ↦ 2 * |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 +
      2 * |upgradedGridVal T N (N ^ 3 + 1) Z' r x om - Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ :=
    (hv.1.const_mul 2).add (hd.1.const_mul 2)
  have hint := hmaj.mono' hm_sq (.of_forall fun om ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
  have hrp_le1 : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  refine ⟨hint, (integral_mono hint hmaj hpt).trans ?_⟩
  rw [integral_add (hv.1.const_mul 2) (hd.1.const_mul 2),
    integral_const_mul, integral_const_mul]
  nlinarith [hv.2, hd.2, mul_le_mul_of_nonneg_left hrp_le1 hCtm]

/-- Time-interpolated upgraded continuous path realization of `Z'`. -/
@[expose] noncomputable def patchedNearTimeInterpUpgraded {Ω : Type*} (T : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) (N₀ N : ℕ) (om : Ω) : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
  if N₀ ≤ N then
    piecewiseTimeInterp 0 T (N ^ 3 + 1)
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om))
  else 0

/-- `patchedNearTimeInterpUpgraded` vanishes below the cutoff $N_0$. -/
@[simp] lemma patchedNearTimeInterpUpgraded_of_not_le {Ω : Type*} (T : ℝ)
    (Z' : ℝ → ℤ → Ω → ℝ) {N₀ N : ℕ} (hN : ¬ N₀ ≤ N) (om : Ω) :
    patchedNearTimeInterpUpgraded T Z' N₀ N om = 0 := by
  simp [patchedNearTimeInterpUpgraded, hN]

/-- `upgradedGridVal` vanishes identically for the zero lattice field. -/
@[simp] lemma upgradedGridVal_zero {Ω : Type*} (T : ℝ) (N M : ℕ) (r : ℝ) (x : ℤ) (om : Ω) :
    upgradedGridVal (Ω := Ω) T N M 0 r x om = 0 := by
  simp [upgradedGridVal]

/-- Almost-sure equality between `patchedNearTimeInterpUpgraded` and `patchedNearTimeInterp`. -/
lemma patchedNearTimeInterpUpgraded_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (Z_seq : ℕ → ℝ → ℤ → Ω → ℝ) (hZN : Z_seq N = Z) (N₀ : ℕ) :
    patchedNearTimeInterpUpgraded T Z' N₀ N =ᵐ[μ] patchedNearTimeInterp T Z_seq N₀ N := by
  have hgood : ∀ᵐ om ∂μ, om ∈ Good := mem_ae_iff.mpr hU.good_null
  filter_upwards [hgood] with om hom
  rw [patchedNearTimeInterp_def]
  dsimp only [patchedNearTimeInterpUpgraded]
  split_ifs with hN
  · congr 1; funext k; congr 1; funext x; rw [hZN]; exact hU.Z'_eq _ x om hom
  · rfl

private lemma integral_finsetSum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hmain : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ μ, by simp⟩
    | @insert i s hi ih =>
      have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      obtain ⟨hfs, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      refine ⟨(hfi.add hfs).congr (.of_forall fun a ↦ by simp [Finset.sum_insert hi]), ?_⟩
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hfi hfs, hsum]
  exact hmain.2

private lemma lineSpatialPairing_piecewiseTimeInterp {Ω : Type*} {T : ℝ} (_hT : 0 < T)
    {N M : ℕ} (Z' : ℝ → ℤ → Ω → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) (r : Icc (0 : ℝ) T) (om : Ω) :
    lineSpatialPairing (piecewiseTimeInterp 0 T M
      (fun k ↦ spatialLinearInterp N
        (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) r) ψ =
      ∑ k : Fin (M + 1), hatWeight 0 T M k.1 r.1 *
        lineSpatialPairing (spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) ψ := by
  let f : Fin (M + 1) → C(ℝ, ℝ) := fun k ↦
    spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)
  have hint : ∀ k : Fin (M + 1),
      Integrable (fun y : ℝ ↦ hatWeight 0 T M k.1 r.1 * (f k y * ψ y)) volume :=
    fun k ↦ (((f k).continuous.mul hψ).const_mul _).integrable_of_hasCompactSupport
      (hsupp.mul_left.mul_left)
  have hpt : (fun y : ℝ ↦ piecewiseTimeInterp 0 T M f r y * ψ y) =
      fun y : ℝ ↦ ∑ k : Fin (M + 1),
        hatWeight 0 T M k.1 r.1 * (f k y * ψ y) := by
    ext y
    rw [piecewiseTimeInterp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [lineSpatialPairing_def, hpt, integral_finsetSum_c _ _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, lineSpatialPairing_def]

private lemma lineSpatialPairing_cadlag_grid {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N M : ℕ} (Z' : ℝ → ℤ → Ω → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) (om : Ω) :
    IsCadlag (fun r : Icc (0 : ℝ) T ↦
      lineSpatialPairing (piecewiseTimeInterp 0 T M
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) r) ψ) := by
  have heq : (fun r : Icc (0 : ℝ) T ↦
      lineSpatialPairing (piecewiseTimeInterp 0 T M
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) r) ψ) =
      fun r : Icc (0 : ℝ) T ↦ ∑ k : Fin (M + 1),
        hatWeight 0 T M k.1 r.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) ψ := by
    ext r; exact lineSpatialPairing_piecewiseTimeInterp hT Z' ψ hψ hsupp r om
  rw [heq]
  exact Continuous.isCadlag (continuous_finset_sum_c Finset.univ _ fun k _ ↦
    ((continuous_hatWeight 0 T M k.1).comp continuous_subtype_val).mul continuous_const)

private lemma lineSpatialPairing_joint_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
      lineSpatialPairing (piecewiseTimeInterp 0 T M
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · p.2)) p.1) ψ) := by
  have heq : (fun p : Icc (0 : ℝ) T × Ω ↦
      lineSpatialPairing (piecewiseTimeInterp 0 T M
        (fun k ↦ spatialLinearInterp N
          (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · p.2)) p.1) ψ) =
      fun p : Icc (0 : ℝ) T × Ω ↦ ∑ k : Fin (M + 1),
        hatWeight 0 T M k.1 p.1.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · p.2)) ψ := by
    ext p; exact lineSpatialPairing_piecewiseTimeInterp hT Z' ψ hψ hsupp p.1 p.2
  rw [heq]
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hw : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
      hatWeight 0 T M k.1 p.1.1) :=
    ((continuous_hatWeight 0 T M k.1).comp continuous_subtype_val).measurable.comp
      measurable_fst
  have hm_f : Measurable (fun om ↦ spatialLinearInterp N
      (Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) · om)) := by
    refine ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    have hN0 : N ≠ 0 := by omega
    simp_rw [spatialLinearInterp_apply_of_ne_zero hN0]
    have htk : (N : ℝ) ^ 2 * timeGridPt 0 T M k.1 ∈
        Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := by
      have ht := timeGridPt_mem_Icc hT.le hM (Nat.le_of_lt_succ k.2)
      exact ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    have hZm : ∀ z : ℤ, Measurable (fun om ↦
        Z' ((N : ℝ) ^ 2 * timeGridPt 0 T M k.1) z om) := fun z ↦
      (hU.Z'_sm _ htk z).measurable.mono (𝒢.le _) le_rfl
    exact ((hZm _).const_mul _).add ((hZm _).const_mul _)
  have hc_mp : Continuous (fun f : C(ℝ, ℝ) ↦ lineSpatialPairing f ψ) := by
    have hconst : Continuous (fun f : C(ℝ, ℝ) ↦ ContinuousMap.const Unit f) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact (continuous_lineSpatialPairing_eval (X := Unit) () hψ hsupp).comp hconst
  exact hw.mul ((hc_mp.measurable.comp hm_f).comp measurable_snd)

/-- Lattice-box $L^2(\mu)$ sum bound restricted to sites inside the box
`DiscreteHeat.latticeBox (Nat.ceil (K₀ * N) + 2)`. -/
lemma abs_sum_latticeBox_L2_le_of_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C_p2 : ℝ} (hK₀ : 1 ≤ K₀)
    (hCp2 : 0 ≤ C_p2) {u : ℤ → Ω → ℝ}
    (hum : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      AEMeasurable (u x) μ)
    (hu2 : ∀ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Integrable (fun om ↦ |u x om| ^ 2) μ ∧ ∫ om, |u x om| ^ 2 ∂μ ≤ C_p2) :
    Integrable (fun om ↦
      ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), |u x om|) μ ∧
    Integrable (fun om ↦
      (∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), |u x om|) ^ 2) μ ∧
    ∫ om,
      (∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), |u x om|) ^ 2 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p2 := by
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let v : ℤ → Ω → ℝ := fun x om ↦ if x ∈ DiscreteHeat.latticeBox L then u x om else 0
  have hv := abs_sum_latticeBox_L2_le hN hK₀ hCp2 (u := v)
    (fun x ↦ by
      by_cases hx : x ∈ DiscreteHeat.latticeBox L
      · simp only [v, hx, ↓reduceIte]; exact hum x hx
      · simp only [v, hx, ↓reduceIte]; exact aemeasurable_const)
    (fun x ↦ by
      by_cases hx : x ∈ DiscreteHeat.latticeBox L
      · simp only [v, hx, ↓reduceIte]; exact hu2 x hx
      · simp only [v, hx, ↓reduceIte, abs_zero, zero_pow two_ne_zero]
        exact ⟨integrable_zero _ _ _, by simp [hCp2]⟩)
  have heq : (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |v x om|) =
      fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |u x om| := by
    ext om; exact Finset.sum_congr rfl fun x hx ↦ by simp only [v, hx, ↓reduceIte]
  have heq2 : (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |v x om|) ^ 2) =
      fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 := by
    ext om; rw [congr_fun heq om]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [L, heq] using hv.1
  · simpa only [L, heq2] using hv.2.1
  · simpa only [L, heq2] using hv.2.2

/-- $L^2(P_N)$ convergence to $0$ of the difference between `sheLinearMartingale` on
`patchedNearTimeInterpUpgraded` and the rescaled discrete box martingale `rescaledHeatMartBox`. -/
lemma tendsto_sheLinearMartingale_sub_rescaledHeatMartBox_L2
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    (N₀ : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      (∀ z : ℝ, K₀ ≤ |z| → φ z = 0 ∧ deriv (deriv φ) z = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Tendsto (fun N : ℕ ↦ ∫ om,
          (sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ t om -
            rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) ^ 2 ∂P N)
          atTop (𝓝 0) := by
  obtain ⟨K₀, C₃, hK₀, hC₃, hout₂, hderiv2⟩ :=
    abs_lineSpatialPairing_deriv2_sub_discreteLaplacian_le hφ hsupp
  obtain ⟨_, C₀, C₁, C₂, _, _, hC₀, hC₁, hC₂, _, _, hda, hbd, h0lip, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_val, C_sp, C_tm, hCval, _, hCtm, hZ'_L2⟩ :=
    near_Z'_L2_bounds hα hT hSemi hMom hInit Good Z' D' E' hU_ev hK₀
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have hsupp2 : HasCompactSupport (deriv (deriv φ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
      fun z hz ↦ by
        rw [mem_Icc]; by_contra! hnot
        have hlt : K₀ ≤ |z| := by
          rcases lt_or_ge z (-K₀) with h | h
          · exact le_trans (by linarith) (neg_le_abs z)
          · exact le_trans (by linarith [hnot h]) (le_abs_self z)
        exact hz (hout₂ z hlt).2
  refine ⟨K₀, hK₀, hout₂, fun t ht ↦ ?_⟩
  have hdrift := tendsto_upgraded_drift_L2_zero hT hMom hErr hCD Good Z' D' E' hU_ev hφ hsupp ht
  let C_grid : ℝ := 2 * C_val + 8 * C_tm
  let A_lin : ℝ := (2 * C₁ * (2 * K₀ + 7)) ^ 2 * C_grid
  let B_lin : ℝ := (C₀ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)
  let A_lap : ℝ := (|α| / 2 * T) ^ 2 * (2 * ((3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid +
    (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)))
  have hA_lin : 0 ≤ A_lin := by dsimp only [A_lin, C_grid]; positivity
  have hB_lin : 0 ≤ B_lin := by dsimp only [B_lin]; positivity
  have hA_lap : 0 ≤ A_lap := by dsimp only [A_lap, C_grid]; positivity
  obtain ⟨κ₂, hκ₂, C₂', hC₂', hM4_ev⟩ := hMom 2 (by omega)
  let C_p4 : ℝ := C₂' * Real.exp (4 * κ₂ * (K₀ + 3))
  have hCp4 : 0 ≤ C_p4 := by dsimp only [C_p4]; positivity
  have h_pt : ∀ᶠ N : ℕ in atTop,
      Integrable (fun om ↦
        (sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) ^ 2) (P N) ∧
      ∫ om, (sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) ^ 2 ∂P N ≤
        4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * (A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        4 * ∫ om, |∫ r in (0 : ℝ)..t,
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N := by
    filter_upwards [eventually_ge_atTop N₀, hU_ev, hZ'_L2, hM4_ev] with N hN₀ ⟨hN, hU⟩
      ⟨_, h_val, _, h_tm⟩ hM4
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    let grid : ℝ → ℤ → Ω N → ℝ := upgradedGridVal T N (N ^ 3 + 1) (Z' N)
    let Z'c : Ω N → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
      patchedNearTimeInterpUpgraded T (Z' N) N₀ N
    have hZ'c_eq : ∀ om (r : Icc (0 : ℝ) T), Z'c om r =
        spatialLinearInterp N (grid r.1 · om) := fun om r ↦ by
      dsimp only [Z'c, patchedNearTimeInterpUpgraded, grid]
      rw [ite_eq_left hN₀]
      exact piecewiseTimeInterp_spatialLinearInterp_eq_gridVal hT hN (by omega) (Z' N) om r
    have hZ'c_m : Measurable Z'c := measurable_patchedNearTimeInterp_upgraded hU hT.le N₀
    have hm_grid_pt : ∀ (s : Icc (0 : ℝ) T) (x : ℤ),
        AEMeasurable (fun om ↦ grid s.1 x om) (P N) :=
      fun s x ↦
      Finset.aemeasurable_fun_sum _ fun k _ ↦
        (aemeasurable_Z'_of_upgraded hU
          (timeGridPt_mem_Icc hT.le (by omega) (Nat.le_of_lt_succ k.2)) x).const_mul _
    have hlin_pt : ∀ (s : Icc (0 : ℝ) T),
        Integrable (fun om ↦ (lineSpatialPairing (Z'c om s) φ -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om) ^ 2) (P N) ∧
        ∫ om, (lineSpatialPairing (Z'c om s) φ -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om) ^ 2 ∂P N ≤
          2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ))) := fun s ↦ by
      let f₁ : Ω N → ℝ := fun om ↦ lineSpatialPairing (Z'c om s) φ -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
          φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * s.1) x om
      have hm_f1 : AEMeasurable f₁ (P N) :=
        (((continuous_lineSpatialPairing_eval s hφ.continuous hsupp).measurable.comp
          hZ'c_m).aemeasurable).sub ((Finset.aemeasurable_fun_sum _ fun x _ ↦
            (aemeasurable_Z'_of_upgraded hU s.2 x).const_mul _).const_mul _)
      have hgrid_bd := abs_sum_latticeBox_L2_le_of_mem hN hK₀ (by positivity : 0 ≤ C_grid)
        (fun x _ ↦ hm_grid_pt s x)
        (fun x hx ↦ upgradedGridVal_L2_le hT hN hU hCval hCtm x (h_val · · x hx)
          (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) s.2)
      have hdiff_bd := abs_sum_latticeBox_L2_le_of_mem hN hK₀
        (by positivity : 0 ≤ 4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
        (fun x _ ↦ (hm_grid_pt s x).sub (aemeasurable_Z'_of_upgraded hU s.2 x))
        (fun x hx ↦ Z'Grid_sub_Z'_L2_le hT hN hU hCtm x
          (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) s.2)
      let c₁ : ℝ := 2 * C₁ * ((N : ℝ) ^ 2)⁻¹
      let c₂ : ℝ := C₀ * (N : ℝ)⁻¹
      have hpt : ∀ om : Ω N, f₁ om ^ 2 ≤
          2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2) := fun om ↦ by
        have hsli := abs_lineSpatialPairing_spatialLinearInterp_sub_le hK₀ hC₁ hφ.continuous
          (fun z hz ↦ (hout₂ z hz).1) h0lip hN (grid s.1 · om)
        rw [← hZ'c_eq om s] at hsli
        have hsum_bd : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              φ ((x : ℝ) / (N : ℝ)) * (grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om)| ≤
            c₂ * ∑ x ∈ DiscreteHeat.latticeBox L,
              |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
          dsimp only [c₂]; rw [mul_comm C₀ (N : ℝ)⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr hN_pos.le)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hbd _).1) (abs_nonneg _)
        have hsplit : f₁ om =
            (lineSpatialPairing (Z'c om s) φ - (N : ℝ)⁻¹ *
              ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * grid s.1 x om) +
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) *
              (grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om) := by
          dsimp only [f₁]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
        have htri : |f₁ om| ≤ c₁ * (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) +
            c₂ * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) := by
          rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hsli hsum_bd)
        have hpow := (sq_abs (f₁ om)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) htri 2)
        let u₁ : ℝ := c₁ * ∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|
        let u₂ : ℝ := c₂ * ∑ x ∈ DiscreteHeat.latticeBox L,
          |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|
        have hid : 2 * u₁ ^ 2 + 2 * u₂ ^ 2 - (u₁ + u₂) ^ 2 = (u₁ - u₂) ^ 2 := by ring
        linarith only [hpow, sq_nonneg (u₁ - u₂), hid]
      have hmaj : Integrable (fun om ↦
          2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2)) (P N) :=
        ((hgrid_bd.2.1.const_mul _).const_mul 2).add
          ((hdiff_bd.2.1.const_mul _).const_mul 2)
      have hint : Integrable (fun om ↦ f₁ om ^ 2) (P N) :=
        hmaj.mono' (hm_f1.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
      have h1i : Integrable (fun om ↦ 2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om|) ^ 2)) (P N) :=
        (hgrid_bd.2.1.const_mul (c₁ ^ 2)).const_mul 2
      have h2i : Integrable (fun om ↦ 2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2)) (P N) :=
        (hdiff_bd.2.1.const_mul (c₂ ^ 2)).const_mul 2
      have h_add : ∫ om, (2 * (c₁ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) ^ 2) +
          2 * (c₂ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2)) ∂P N =
          2 * (c₁ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) ^ 2 ∂P N) +
          2 * (c₂ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2 ∂P N) := by
        rw [integral_add h1i h2i, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
      have h_mono := (integral_mono hint hmaj hpt).trans_eq h_add
      refine ⟨hint, h_mono.trans ?_⟩
      have h1 : c₁ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |grid s.1 x om|) ^ 2 ∂P N ≤
          c₁ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) :=
        mul_le_mul_of_nonneg_left hgrid_bd.2.2 (by positivity)
      have hc1 : c₁ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) =
          A_lin * ((N : ℝ) ^ 2)⁻¹ := by dsimp only [c₁, A_lin]; field_simp [hN_pos.ne']
      have h2' : c₂ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
            |grid s.1 x om - Z' N ((N : ℝ) ^ 2 * s.1) x om|) ^ 2 ∂P N ≤
          c₂ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
            (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdiff_bd.2.2 (by positivity)
      have hc2 : c₂ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
            (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) =
          B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [c₂, B_lin]; field_simp [hN_pos.ne']
      linarith only [h1, hc1, h2', hc2]
    let F_lap : ℝ → Ω N → ℝ := fun r om ↦
      (if hr : r ∈ Icc (0 : ℝ) T then
        lineSpatialPairing (Z'c om ⟨r, hr⟩) (deriv (deriv φ)) else 0) -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          Z' N ((N : ℝ) ^ 2 * r) x om
    have hFlap_jm : Measurable (fun p : Icc (0 : ℝ) T × Ω N ↦ F_lap p.1.1 p.2) := by
      have h_eq : (fun p : Icc (0 : ℝ) T × Ω N ↦ F_lap p.1.1 p.2) =
          fun p : Icc (0 : ℝ) T × Ω N ↦
            lineSpatialPairing (piecewiseTimeInterp 0 T (N ^ 3 + 1)
              (fun k ↦ spatialLinearInterp N
                (Z' N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · p.2)) p.1)
              (deriv (deriv φ)) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2 := by
        ext ⟨r, om⟩
        dsimp only [F_lap, Z'c, patchedNearTimeInterpUpgraded]
        rw [dite_eq_left r.2, ite_eq_left hN₀]
      rw [h_eq]
      have hm1 := lineSpatialPairing_joint_measurable hT hN (by omega : 1 ≤ N ^ 3 + 1) hU
        (deriv (deriv φ)) h2.continuous hsupp2
      have hscale : Measurable (fun p : Icc (0 : ℝ) T × Ω N ↦
          ((⟨(N : ℝ) ^ 2 * p.1.1, mul_nonneg (sq_nonneg _) p.1.2.1,
            mul_le_mul_of_nonneg_left p.1.2.2 (sq_nonneg _)⟩ :
            Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)), p.2)) := by
        have hc : Continuous (fun r : Icc (0 : ℝ) T ↦
            (⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) r.2.1,
              mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩ :
              Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
          (continuous_const.mul continuous_subtype_val).subtype_mk _
        exact (hc.measurable.comp measurable_fst).prodMk measurable_snd
      have hm2 : Measurable (fun p : Icc (0 : ℝ) T × Ω N ↦
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * p.1.1) x p.2) :=
        (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
          ((jointMeasurable_Z'_of_upgraded hU (by positivity) le_rfl le_rfl x).comp
            hscale)).const_mul _
      exact hm1.sub hm2
    have hFlap_cad : ∀ om, IsCadlag (fun r : Icc (0 : ℝ) T ↦ F_lap r.1 om) := fun om ↦ by
      have heq : (fun r : Icc (0 : ℝ) T ↦ F_lap r.1 om) =
          fun r : Icc (0 : ℝ) T ↦
            lineSpatialPairing (piecewiseTimeInterp 0 T (N ^ 3 + 1)
              (fun k ↦ spatialLinearInterp N
                (Z' N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) r)
              (deriv (deriv φ)) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * r.1) x om := by
        ext r; dsimp only [F_lap, Z'c, patchedNearTimeInterpUpgraded]
        rw [dite_eq_left r.2, ite_eq_left hN₀]
      rw [heq]
      refine (lineSpatialPairing_cadlag_grid hT (Z' N) _ h2.continuous hsupp2 om).sub ?_
      exact isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
        isCadlag_const_mul _ (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
          (fun u ↦ Z' N u x om) (hU.Z'_cad om x)))
    have hFlap_L2 : ∀ r ∈ Icc (0 : ℝ) T,
        Integrable (fun om ↦ |F_lap r om| ^ 2) (P N) ∧
        ∫ om, |F_lap r om| ^ 2 ∂P N ≤
          2 * ((3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ +
            (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) :=
      fun r hr ↦ by
        have hm_F : AEMeasurable (F_lap r) (P N) :=
          (hFlap_jm.comp
            ((measurable_const (a := (⟨r, hr⟩ : Icc 0 T))).prodMk measurable_id)).aemeasurable
        have hgrid_bd := abs_sum_latticeBox_L2_le_of_mem hN hK₀ (by positivity : 0 ≤ C_grid)
          (fun x _ ↦ hm_grid_pt ⟨r, hr⟩ x)
          (fun x hx ↦ upgradedGridVal_L2_le hT hN hU hCval hCtm x (h_val · · x hx)
            (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr)
        have hdiff_bd := abs_sum_latticeBox_L2_le_of_mem hN hK₀
          (by positivity : 0 ≤ 4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))
          (fun x _ ↦ (hm_grid_pt ⟨r, hr⟩ x).sub (aemeasurable_Z'_of_upgraded hU hr x))
          (fun x hx ↦ Z'Grid_sub_Z'_L2_le hT hN hU hCtm x
            (fun r₁ r₂ h1 h12 h2 hd ↦ h_tm r₁ r₂ h1 h12 h2 hd x hx) hr)
        let c₃ : ℝ := 3 * C₃ * ((N : ℝ) ^ 2)⁻¹
        let c₄ : ℝ := 2 * C₂ * (N : ℝ)⁻¹
        have hpt : ∀ om : Ω N, |F_lap r om| ^ 2 ≤
            2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2) :=
          fun om ↦ by
            have hd2 := hderiv2 hN (grid r · om)
            rw [← hZ'c_eq om ⟨r, hr⟩] at hd2
            have hsum2 : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                  ((N : ℝ) ^ 2 *
                    DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                    (grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om)| ≤
                c₄ * ∑ x ∈ DiscreteHeat.latticeBox L,
                  |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om| := by
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
              dsimp only [c₄]; rw [mul_comm (2 * C₂) (N : ℝ)⁻¹, mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                (inv_nonneg.mpr hN_pos.le)
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (discreteLaplacian_phi_abs_le hC₂ (fun z ↦ ⟨(hda z).1, (hda z).2.1⟩)
                  (fun z ↦ (hbd z).2.2.1) hN x)
                (abs_nonneg _)
            have hsplit : F_lap r om =
                (lineSpatialPairing (Z'c om ⟨r, hr⟩) (deriv (deriv φ)) -
                  (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                    ((N : ℝ) ^ 2 *
                      DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                      grid r x om) +
                (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
                  ((N : ℝ) ^ 2 *
                    DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                    (grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om) := by
              dsimp only [F_lap]; rw [dite_eq_left hr]
              simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
            have htri : |F_lap r om| ≤ c₃ * (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) +
                c₄ * (∑ x ∈ DiscreteHeat.latticeBox L,
                  |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) := by
              rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hd2 hsum2)
            have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
            have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
              have hid : 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by ring
              linarith only [sq_nonneg (a - b), hid]
            refine hpow.trans ((h2ab _ _).trans_eq ?_)
            ring
        have hmaj : Integrable (fun om ↦
            2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2)) (P N) :=
          ((hgrid_bd.2.1.const_mul _).const_mul 2).add
            ((hdiff_bd.2.1.const_mul _).const_mul 2)
        have hint : Integrable (fun om ↦ |F_lap r om| ^ 2) (P N) :=
          hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hm_F).pow_const 2
            ).aestronglyMeasurable (.of_forall fun om ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
        have h1i : Integrable (fun om ↦ 2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om|) ^ 2)) (P N) :=
          (hgrid_bd.2.1.const_mul (c₃ ^ 2)).const_mul 2
        have h2i : Integrable (fun om ↦ 2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2)) (P N) :=
          (hdiff_bd.2.1.const_mul (c₄ ^ 2)).const_mul 2
        have h_add : ∫ om, (2 * (c₃ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) ^ 2) +
            2 * (c₄ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2)) ∂P N =
            2 * (c₃ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) ^ 2 ∂P N) +
            2 * (c₄ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2 ∂P N) := by
          rw [integral_add h1i h2i, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul]
        have h_mono := (integral_mono hint hmaj hpt).trans_eq h_add
        refine ⟨hint, h_mono.trans ?_⟩
        have h1_le : c₃ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |grid r x om|) ^ 2 ∂P N ≤
            (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hgrid_bd.2.2 (by positivity : 0 ≤ c₃ ^ 2)
          have heq : c₃ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_grid) =
              (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid * ((N : ℝ) ^ 2)⁻¹ := by
            dsimp only [c₃]; field_simp [hN_pos.ne']
          dsimp only [L] at h1
          exact h1.trans_eq heq
        have h2_le : c₄ ^ 2 * ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L,
              |grid r x om - Z' N ((N : ℝ) ^ 2 * r) x om|) ^ 2 ∂P N ≤
            (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hdiff_bd.2.2 (by positivity : 0 ≤ c₄ ^ 2)
          have heq : c₄ ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 *
                (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ)))) =
              (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
            dsimp only [c₄]; field_simp [hN_pos.ne']
          dsimp only [L] at h1
          exact h1.trans_eq heq
        dsimp only [L] at h1_le h2_le
        linarith only [h1_le, h2_le]
    have hlap_int := measurable_and_integral_intervalIntegral_sq_le hT.le hFlap_jm hFlap_cad
      (by positivity) hFlap_L2 ht
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have ht_bd := hlin_pt ⟨t, ht⟩
    have h0_bd := hlin_pt ⟨0, h0_mem⟩
    have hdrift_N : Integrable (fun om ↦ |∫ r in (0 : ℝ)..t,
          microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2) (P N) := by
      have hZ'_p4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
          |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
          Integrable (fun om ↦ |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4) (P N) ∧
          ∫ om, |Z' N ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂P N ≤ C_p4 :=
        fun _ hr _ hx ↦ z_rpow4_bd_of_upgraded hN hU hK₀ hκ₂ hC₂' hM4 hr hx
      have hdr := driftPairing_L4_le_of_upgraded hN hCD hT hU hK₀ hC₀
        (fun z hz ↦ (hout₂ z hz).1) (fun z ↦ (hbd z).1) hCp4 hZ'_p4 ht
      let Y : Ω N → ℝ := fun om ↦ ∫ r in (0 : ℝ)..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
      have hmaj : Integrable (fun om ↦ 1 + |Y om| ^ 4) (P N) :=
        (integrable_const _).add hdr.2.1
      refine hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hdr.1).pow_const 2
        ).aestronglyMeasurable (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hid : 1 + |Y om| ^ 4 - |Y om| ^ 2 = (|Y om| ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by ring
      linarith only [sq_nonneg (|Y om| ^ 2 - 1 / 2), hid]
    let D₁ : Ω N → ℝ := fun om ↦ lineSpatialPairing (Z'c om ⟨t, ht⟩) φ -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * t) x om
    let D₂ : Ω N → ℝ := fun om ↦ lineSpatialPairing (Z'c om ⟨0, h0_mem⟩) φ -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z' N ((N : ℝ) ^ 2 * 0) x om
    let D₃ : Ω N → ℝ := fun om ↦ (α / 2) * ∫ r in (0 : ℝ)..t, F_lap r om
    let D₄ : Ω N → ℝ := fun om ↦ ∫ r in (0 : ℝ)..t,
      microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)
    have hD_eq : ∀ om, sheLinearMartingale α Z'c φ t om -
        rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om =
        D₁ om - D₂ om - D₃ om + D₄ om := fun om ↦ by
      have hdecomp := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀
        (fun z hz ↦ (hout₂ z hz).1) ht om
      rw [sheLinearMartingale_of_mem α Z'c φ ht om]
      have hii1 : IntervalIntegrable (fun r ↦
          lineSpatialPairing (if hr : r ∈ Icc (0 : ℝ) T then Z'c om ⟨r, hr⟩ else 0)
            (deriv (deriv φ))) volume 0 t := by
        have hcad_p := lineSpatialPairing_cadlag_grid hT (N := N) (M := N ^ 3 + 1) (Z' N) _
          h2.continuous hsupp2 om
        have hc_eq : (fun r : Icc (0 : ℝ) T ↦
            lineSpatialPairing (if hr : r.1 ∈ Icc (0 : ℝ) T then Z'c om ⟨r.1, hr⟩ else 0)
              (deriv (deriv φ))) = fun r : Icc (0 : ℝ) T ↦
            lineSpatialPairing (piecewiseTimeInterp 0 T (N ^ 3 + 1)
              (fun k ↦ spatialLinearInterp N
                (Z' N ((N : ℝ) ^ 2 * timeGridPt 0 T (N ^ 3 + 1) k.1) · om)) r)
              (deriv (deriv φ)) := by
          ext r; dsimp only [Z'c, patchedNearTimeInterpUpgraded]
          rw [dite_eq_left r.2, ite_eq_left hN₀]
        rw [← hc_eq] at hcad_p
        exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad_p h0_mem ht
      have hii2 : IntervalIntegrable (fun r ↦ (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' N ((N : ℝ) ^ 2 * r) x om) volume 0 t := by
        have hcad2 : IsCadlag (fun r : Icc (0 : ℝ) T ↦ (N : ℝ)⁻¹ *
            ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                Z' N ((N : ℝ) ^ 2 * r.1) x om) :=
          isCadlag_const_mul _ (isCadlag_finset_sum _ fun x _ ↦
            isCadlag_const_mul _ (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl
              (fun u ↦ Z' N u x om) (hU.Z'_cad om x)))
        exact DiscreteHeat.intervalIntegrable_of_isCadlag hcad2 h0_mem ht
      have hFlap_int : D₃ om = (α / 2) *
          ((∫ r in (0 : ℝ)..t, lineSpatialPairing
            (if hr : r ∈ Icc (0 : ℝ) T then Z'c om ⟨r, hr⟩ else 0) (deriv (deriv φ))) -
          ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 *
              DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
              Z' N ((N : ℝ) ^ 2 * r) x om) := by
        dsimp only [D₃, F_lap]
        rw [← intervalIntegral.integral_sub hii1 hii2]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
        simp only [hrT, ↓reduceDIte]
      rw [hdecomp, hFlap_int]; dsimp only [D₁, D₂, D₄]; rw [mul_zero]; ring
    have hD3_int : Integrable (fun om ↦ D₃ om ^ 2) (P N) := by
      have heq : (fun om ↦ D₃ om ^ 2) =
          fun om ↦ (α / 2) ^ 2 * (∫ r in (0 : ℝ)..t, F_lap r om) ^ 2 := by
        ext om; dsimp only [D₃]; ring
      rw [heq]; exact hlap_int.2.1.const_mul _
    have hD4_int : Integrable (fun om ↦ D₄ om ^ 2) (P N) := by
      simpa only [sq_abs] using hdrift_N
    have hsq4 : ∀ a b c d : ℝ,
        (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d ↦ by
      have hid : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a - b - c + d) ^ 2 =
          2 * (a + b) ^ 2 + 2 * (c + d) ^ 2 + (a - b + c - d) ^ 2 := by ring
      linarith only [sq_nonneg (a + b), sq_nonneg (c + d), sq_nonneg (a - b + c - d), hid]
    have hpt_bd : ∀ om, (sheLinearMartingale α Z'c φ t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) ^ 2 ≤
        4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2) := fun om ↦ by
      rw [hD_eq om]; exact hsq4 _ _ _ _
    have hm_diff : AEMeasurable (fun om ↦
        sheLinearMartingale α Z'c φ t om -
          rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) (P N) :=
      ((continuous_sheLinearMartingale α hφ hsupp ht).measurable.comp
        (measurable_patchedNearTimeInterp_upgraded hU hT.le N₀)).aemeasurable.sub
        ((rescaledHeatMartBox_memLp_and_martingale hU φ K₀).1
          t ht).aestronglyMeasurable.aemeasurable
    have hD1_int : Integrable (fun om ↦ D₁ om ^ 2) (P N) := ht_bd.1
    have hD2_int : Integrable (fun om ↦ D₂ om ^ 2) (P N) := h0_bd.1
    have hmaj : Integrable (fun om ↦
        4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2)) (P N) :=
      (((hD1_int.add hD2_int).add hD3_int).add hD4_int).const_mul 4
    have hint : Integrable (fun om ↦ (sheLinearMartingale α Z'c φ t om -
        rescaledHeatMartBox α N φ K₀ (Z' N) (D' N) t om) ^ 2) (P N) :=
      hmaj.mono' (hm_diff.pow_const 2).aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd om)
    have h_int_bd := integral_mono hint hmaj hpt_bd
    have h_cm : ∫ om, 4 * (D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2 + D₄ om ^ 2) ∂P N =
        4 * ((∫ om, D₁ om ^ 2 ∂P N + ∫ om, D₂ om ^ 2 ∂P N) +
          ∫ om, D₃ om ^ 2 ∂P N + ∫ om, D₄ om ^ 2 ∂P N) := by
      rw [integral_const_mul, integral_add (μ := P N)
        (f := fun om ↦ D₁ om ^ 2 + D₂ om ^ 2 + D₃ om ^ 2) (g := fun om ↦ D₄ om ^ 2)
        ((hD1_int.add hD2_int).add hD3_int) hD4_int,
        integral_add (μ := P N)
          (f := fun om ↦ D₁ om ^ 2 + D₂ om ^ 2) (g := fun om ↦ D₃ om ^ 2)
          (hD1_int.add hD2_int) hD3_int,
        integral_add (μ := P N) (f := fun om ↦ D₁ om ^ 2) (g := fun om ↦ D₂ om ^ 2)
        hD1_int hD2_int]
    have hD3_bd : ∫ om, D₃ om ^ 2 ∂P N ≤
        A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have heq : (fun om ↦ D₃ om ^ 2) =
          fun om ↦ (α / 2) ^ 2 * (∫ r in (0 : ℝ)..t, F_lap r om) ^ 2 := by
        ext om; dsimp only [D₃]; ring
      rw [heq, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hlap_int.2.2 (sq_nonneg (α / 2))
      rw [sub_zero] at h1
      let x₁ : ℝ := (3 * C₃ * (2 * K₀ + 7)) ^ 2 * C_grid
      let x₂ : ℝ := (2 * C₂ * (2 * K₀ + 7)) ^ 2 * (4 * C_tm)
      let a : ℝ := ((N : ℝ) ^ 2)⁻¹
      let b : ℝ := (N : ℝ) ^ (-(3 / 4 : ℝ))
      have hcross : x₁ * a + x₂ * b ≤ (x₁ + x₂) * (a + b) := by
        have hdiff :
            (x₁ + x₂) * (a + b) - (x₁ * a + x₂ * b) = x₁ * b + x₂ * a := by ring
        linarith only [mul_nonneg (by dsimp only [x₁]; positivity : 0 ≤ x₁)
          (by dsimp only [b]; positivity : 0 ≤ b),
          mul_nonneg (by dsimp only [x₂]; positivity : 0 ≤ x₂)
          (by dsimp only [a]; positivity : 0 ≤ a), hdiff]
      have hsq_eq : (α / 2) ^ 2 = (|α| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      have houter : (α / 2) ^ 2 * (T ^ 2 * (2 * (x₁ * a + x₂ * b))) ≤
          (|α| / 2 * T) ^ 2 * (2 * ((x₁ + x₂) * (a + b))) := by
        rw [hsq_eq, mul_pow]
        have hmul := mul_le_mul_of_nonneg_left hcross
          (by positivity : 0 ≤ (|α| / 2) ^ 2 * T ^ 2 * 2)
        linarith only [hmul]
      exact h1.trans ((le_of_eq (by dsimp only [x₁, x₂, a, b]; ring)).trans
        (houter.trans_eq (by dsimp only [A_lap, x₁, x₂, a, b]; ring)))
    have hD4_eq : ∫ om, D₄ om ^ 2 ∂P N = ∫ om, |∫ r in (0 : ℝ)..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N :=
      integral_congr_ae (.of_forall fun om ↦ by dsimp only [D₄]; rw [sq_abs])
    refine ⟨hint, ?_⟩
    linarith only [h_int_bd, h_cm, ht_bd.2, h0_bd.2, hD3_bd, hD4_eq]
  have hinv2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hrp34 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop
  have h_rhs : Tendsto (fun N : ℕ ↦
      4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * (2 * (A_lin * ((N : ℝ) ^ 2)⁻¹ + B_lin * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * (A_lap * (((N : ℝ) ^ 2)⁻¹ + (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
      4 * ∫ om, |∫ r in (0 : ℝ)..t,
        microscopicDriftPairing N φ (fun x ↦ D' N ((N : ℝ) ^ 2 * r) x om)| ^ 2 ∂P N)
      atTop (𝓝 0) := by
    have h0 := ((((hinv2.const_mul A_lin).add (hrp34.const_mul B_lin)).const_mul 2).const_mul 4).add
      ((((hinv2.const_mul A_lin).add (hrp34.const_mul B_lin)).const_mul 2).const_mul 4) |>.add
      (((hinv2.add hrp34).const_mul A_lap).const_mul 4) |>.add (hdrift.const_mul 4)
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
    (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (h_pt.mono fun _ h ↦ h.2)
end NearMartingaleProximity
end PaperLib.ProbabilityTheory.MicroscopicLimit
