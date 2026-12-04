module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes2D.EnergyUniqueness

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Strong `H¹` Existence and Feedback Uniqueness for 2D Periodic Navier--Stokes

Global-in-time existence and uniqueness of strong `H¹` solutions on arbitrary `[0, T]` (`0 ≤ T`)
for the 2D incompressible periodic Navier--Stokes equations on `Ω = ∏ (0, L_j)` with an optional
bounded real-preserving linear feedback operator `K : L² →L[ℂ] L²`.

## Main declarations

* `PeriodicNavierStokes2D.StrongNSSol2D.eqOn_of_same_feedback_data`: uniqueness with feedback.
* `PeriodicNavierStokes2D.exists_strongNSSol2D_feedback`: global strong `H¹` existence with
  bounded real-preserving linear feedback `K`.
* `PeriodicNavierStokes2D.exists_strongNSSol2D`: global strong `H¹` existence (`K = 0`).

All results use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology PaperLib.PeriodicBox
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes2D

section FeedbackUniqueness

private abbrev VF (L : Fin 2 → ℝ) (s : ℝ) := PeriodicVecField2D L s
private abbrev GP (L : Fin 2 → ℝ) (s : ℝ) (N : ℕ) := galerkinProj2D L s N
private abbrev LP (L : Fin 2 → ℝ) (s : ℝ) := lerayProj2D L s
private abbrev VC (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) := vecConvect2D L hL
private abbrev CL (L : Fin 2 → ℝ) := ladyzhenskayaConst L
private abbrev μI (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
private abbrev incl01 {L : Fin 2 → ℝ} : VF L 1 →L[ℂ] VF L 0 := inclusionVec2D (by norm_num)
private abbrev incl12 {L : Fin 2 → ℝ} : VF L 2 →L[ℂ] VF L 1 := inclusionVec2D (by norm_num)
private abbrev incl02 {L : Fin 2 → ℝ} : VF L 2 →L[ℂ] VF L 0 := inclusionVec2D (by norm_num)
private abbrev inclM10 {L : Fin 2 → ℝ} : VF L 0 →L[ℂ] VF L (-1) := inclusionVec2D (by norm_num)
private abbrev lap0CLM2D (L : Fin 2 → ℝ) : VF L 2 →L[ℂ] VF L 0 :=
  (vecNegLaplacian2D L 0).comp (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2))
private abbrev lift01 (L : Fin 2 → ℝ) (N : ℕ) : VF L 0 →L[ℂ] VF L 1 := galerkinLift2D L 0 1 N
private abbrev lift12 (L : Fin 2 → ℝ) (N : ℕ) : VF L 1 →L[ℂ] VF L 2 := galerkinLift2D L 1 2 N

variable {L : Fin 2 → ℝ}

private lemma norm_lap0CLM2D_le (v : VF L 2) : ‖lap0CLM2D L v‖ ≤ ‖v‖ :=
  (norm_vecNegLaplacian2D_le L 0 _).trans (norm_inclusionVec2D_le _ v)
private lemma young_sq {a b c : ℝ} (hc : 0 < c) : 2 * (a * b) ≤ c * a ^ 2 + b ^ 2 / c := by
  have : 0 ≤ (c * a - b) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have : (c * a - b) ^ 2 / c = c * a ^ 2 - 2 * (a * b) + b ^ 2 / c := by field_simp [hc.ne']; ring
  linarith
private lemma sq_sub_le_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
private lemma re_inner_comm {s : ℝ} (a b : VF L s) : (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]
private lemma re_inner_le_mul {s : ℝ} (a b : VF L s) : |(⟪a, b⟫_ℂ).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
private lemma re_inner_neg_K_le (K : VF L 0 →L[ℂ] VF L 0) (a : VF L 0) :
    -(⟪a, K a⟫_ℂ).re ≤ ‖K‖ * ‖a‖ ^ 2 := by
  have := (neg_le_abs _).trans (re_inner_le_mul a (K a))
  nlinarith [mul_le_mul_of_nonneg_left (K.le_opNorm a) (norm_nonneg a)]
private lemma norm_K_incl01_sq_le (K : VF L 0 →L[ℂ] VF L 0) (u : VF L 1) {M : ℝ} (hM : ‖u‖ ≤ M) :
    ‖K (incl01 u)‖ ^ 2 ≤ ‖K‖ ^ 2 * M ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_inclusionVec2D_le _ u).trans hM) (norm_nonneg K))) 2).trans_eq (mul_pow _ _ 2)
private lemma two_weakConvect_le {hL : ∀ j, 0 < L j} {ν : ℝ} (hν : 0 < ν) (w u : VF L 1) :
    2 * weakConvectForm2D L hL w w u ≤
      ν * (‖incl01 w‖ ^ 2 + vecGradNormSq2D w) + (CL L ^ 2 * ‖u‖ ^ 2 / ν) * ‖incl01 w‖ ^ 2 := by
  have hb := (le_abs_self _).trans (abs_weakConvectForm2D_le L hL w w u)
  rw [mul_assoc (CL L), Real.mul_self_sqrt (by positivity)] at hb
  have := young_sq (a := ‖w‖) (b := CL L * ‖incl01 w‖ * ‖u‖) hν
  have := norm_sq_h1_eq_l2_add_grad w
  have : (CL L * ‖incl01 w‖ * ‖u‖) ^ 2 / ν = (CL L ^ 2 * ‖u‖ ^ 2 / ν) * ‖incl01 w‖ ^ 2 := by ring
  nlinarith
private lemma mem_modeBox_of_le (k : Fin 2 → ℤ) {N : ℕ}
    (hN : 2 * max (k 0).natAbs (k 1).natAbs ≤ N) : k ∈ modeBox 2 N := mem_modeBox.2 fun j ↦ by
  have h1 : (k j).natAbs ≤ max (k 0).natAbs (k 1).natAbs := by
    fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hj := h1.trans ((Nat.mul_div_right _ zero_lt_two).symm.le.trans (Nat.div_le_div_right hN))
  rw [← Int.natCast_natAbs]; exact_mod_cast hj
private def vecCoeffCLM2D (L : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) : VF L s →L[ℂ] ℂ :=
  (coeffCLM L s k).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev L s) i)
private lemma vecCoeffCLM2D_apply (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) (u : VF L s) :
    vecCoeffCLM2D L s i k u = (u i).coeff k := by simp [vecCoeffCLM2D]
private lemma norm_vecCoeff2D_div (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) (u : VF L s) :
    ‖(u i).coeff k‖ ≤ (normWeight L s k)⁻¹ * ‖u‖ := by
  have hw := normWeight_pos L s k; rw [← inv_mul_cancel_left₀ hw.ne' ‖(u i).coeff k‖]
  exact mul_le_mul_of_nonneg_left ((norm_coeff_le (u i) k).trans (PiLp.norm_apply_le u i))
    (inv_nonneg.2 hw.le)
private lemma ii_of_icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {T s t : ℝ}
    (hg : IntegrableOn g (Icc 0 T) volume) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))
private lemma int_le_icc {g : ℝ → ℝ} {T t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (hnn : ∀ x, 0 ≤ g x) (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in Icc 0 T, g s := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set hg (Eventually.of_forall hnn)
    (Eventually.of_forall fun _ h ↦ ⟨h.1.le, h.2.trans ht.2⟩)
private lemma aem_cont {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
  hg.aestronglyMeasurable measurableSet_Icc
private lemma sq_int_cont {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc a b) volume :=
  (hg.norm.pow 2).integrableOn_Icc
private lemma aem_clm {r : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : VF L r →L[ℂ] F) {u : ℝ → VF L r} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    AEStronglyMeasurable (fun s ↦ M (u s)) (volume.restrict (Icc a b)) :=
  aem_cont (M.continuous.comp_continuousOn hu)
private lemma sq_int_clm {r s : ℝ} (M : VF L r →L[ℂ] VF L s) {u : ℝ → VF L r} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) : IntegrableOn (fun t ↦ ‖M (u t)‖ ^ 2) (Icc a b) volume :=
  sq_int_cont (M.continuous.comp_continuousOn hu)
private lemma int_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) volume) : IntegrableOn g (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).add hi).mono' hm
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t‖ - 1)])
private lemma int_sq_sub {E : Type*} [NormedAddCommGroup E] {a b : ℝ → E} {S : Set ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) S volume)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) S volume) :
    IntegrableOn (fun t ↦ ‖a t - b t‖ ^ 2) S volume :=
  ((hai.const_mul 2).add (hbi.const_mul 2)).mono' ((ha.sub hb).norm.pow 2) <|
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_le_two_sq (a t) (b t)
private lemma aem_sq_le {r s : ℝ} (M : VF L r →L[ℂ] VF L s) (hM : ∀ x, ‖M x‖ ≤ ‖x‖)
    {u : ℝ → VF L r} {S : Set ℝ} (hm : AEStronglyMeasurable u (volume.restrict S))
    (hi : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) S volume) :
    AEStronglyMeasurable (fun t ↦ M (u t)) (volume.restrict S) ∧
    IntegrableOn (fun t ↦ ‖M (u t)‖ ^ 2) S volume :=
  ⟨M.continuous.comp_aestronglyMeasurable hm, hi.mono'
    ((M.continuous.comp_aestronglyMeasurable hm).norm.pow 2) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)⟩
private lemma int_re_inner {s' : ℝ} {S : Set ℝ} {a b : ℝ → VF L s'}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun τ ↦ ‖a τ‖ ^ 2) S volume)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun τ ↦ ‖b τ‖ ^ 2) S volume) :
    IntegrableOn (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) S volume :=
  (hai.add hbi).mono'
    ((Complex.reCLM.continuous.comp continuous_inner).comp_aestronglyMeasurable (ha.prodMk hb))
    (Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [re_inner_le_mul (a τ) (b τ), sq_nonneg (‖a τ‖ - ‖b τ‖)])
private lemma l2_energy_of_eq0 {T : ℝ} (hT : 0 ≤ T) {u : ℝ → VF L 1} {g : ℝ → VF L 0}
    (hc : ContinuousOn u (Icc 0 T)) (hgm : AEStronglyMeasurable g (μI T))
    (hgs : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, incl01 (u t) = incl01 (u 0) + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Icc 0 T, ‖incl01 (u t)‖ ^ 2 = ‖incl01 (u 0)‖ ^ 2 +
      2 * ∫ s in (0 : ℝ)..t, (⟪incl01 (u s), g s⟫_ℂ).re := by
  have hlm := (lions_magenes_L2_2D (u := fun t ↦ incl01 (u t)) (g := fun s ↦ inclM10 (g s))
    hT (incl01.continuous.comp_continuousOn hc)
    (Eventually.of_forall fun t ↦ (hasH1Reg2D_iff _).2 ⟨u t, rfl⟩)
    ((aem_cont hc).congr (Eventually.of_forall fun _ ↦ (toH1_inclusionVec _).symm))
    ((sq_int_cont hc).congr (Eventually.of_forall fun _ ↦ by simp))
    (inclM10.continuous.comp_aestronglyMeasurable hgm)
    (aem_sq_le inclM10 (norm_inclusionVec2D_le _) hgm hgs).2 fun t ht ↦ by
      have h1 := congrArg inclM10 (heq t ht)
      rw [map_add, ← inclM10.intervalIntegral_comp_comm
        (ii_of_icc (int_of_sq hgm hgs) (left_mem_Icc.2 hT) ht ht.1)] at h1; exact h1).1
  exact fun t ht ↦ by
    simpa only [toH1_inclusionVec, dualPairH1_inclusionVec_left, re_inner_comm] using hlm t ht
private lemma feedback_forcing_sq_int {T : ℝ} (K : VF L 0 →L[ℂ] VF L 0) {f : ℝ → VF L 0}
    {u : ℝ → VF L 1} (hfm : AEStronglyMeasurable f (μI T))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hu_m : AEStronglyMeasurable u (μI T)) (hu_bd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) :
    AEStronglyMeasurable (fun t ↦ f t - K (incl01 (u t))) (μI T) ∧
    IntegrableOn (fun t ↦ ‖f t - K (incl01 (u t))‖ ^ 2) (Icc 0 T) volume := by
  obtain ⟨M, hM⟩ := hu_bd; have hKm := (K.comp incl01).continuous.comp_aestronglyMeasurable hu_m
  refine ⟨hfm.sub hKm, int_sq_sub hfm hfi hKm <|
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := ‖K‖ ^ 2 * (max M 0) ^ 2)).mono'
      (hKm.norm.pow 2) ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_K_incl01_sq_le K (u t) ((hM t ht).trans (le_max_left M 0)))⟩
private lemma gronwall_const {T C k : ℝ} {φ : ℝ → ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hφ : ContinuousOn φ (Icc 0 T)) (hle : ∀ t ∈ Icc 0 T, φ t ≤ C + ∫ s in (0 : ℝ)..t, k * φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C * Real.exp (k * T) := fun t ht ↦ by
  have h1 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := k)) (Eventually.of_forall fun _ ↦ hk)
    hle t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hk)) hC)

/-- **2D Strong `H¹` Uniqueness with Linear Feedback**: any two strong `H¹` solutions on `[0, T]`
with viscosity `ν > 0`, identical initial datum `u₀`, identical forcing `f ∈ L²(0, T; L²)`, and the
same bounded linear feedback operator `K : L² →L[ℂ] L²` coincide on `[0, T]`. -/
theorem StrongNSSol2D.eqOn_of_same_feedback_data
    {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ} (hν : 0 < ν)
    (K : PeriodicVecField2D L 0 →L[ℂ] PeriodicVecField2D L 0)
    {u₀ : PeriodicVecField2D L 1} {f : ℝ → PeriodicVecField2D L 0}
    {u₁ u₂ : ℝ → PeriodicVecField2D L 1}
    (h₁ : StrongNSSol2D L hL ν T u₀
      (fun t ↦ f t - K (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u₁ t))) u₁)
    (h₂ : StrongNSSol2D L hL ν T u₀
      (fun t ↦ f t - K (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u₂ t))) u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) : EqOn u₁ u₂ (Icc 0 T) := by
  obtain ⟨hT, hu10, _, hc1, _, _, _, _⟩ := (strongNSSol2D_iff ..).1 h₁
  obtain ⟨_, hu20, _, hc2, _, _, _, _⟩ := (strongNSSol2D_iff ..).1 h₂
  have hf1 := feedback_forcing_sq_int K hfm hfi (aem_cont hc1)
    (isCompact_Icc.exists_bound_of_continuousOn hc1)
  have hf2 := feedback_forcing_sq_int K hfm hfi (aem_cont hc2)
    (isCompact_Icc.exists_bound_of_continuousOn hc2)
  have hdiff := h₁.diff_l2_energy_eq h₂ hf1.1 hf1.2 hf2.1 hf2.2
  let e t := u₁ t - u₂ t; let e₀ t := incl01 (e t)
  let df τ := (f τ - K (incl01 (u₁ τ))) - (f τ - K (incl01 (u₂ τ)))
  have he_c : ContinuousOn e (Icc 0 T) := hc1.sub hc2
  have he0_c : ContinuousOn (fun t ↦ ‖e₀ t‖ ^ 2) (Icc 0 T) :=
    (incl01.continuous.comp_continuousOn he_c).norm.pow 2
  let k τ := ν + 2 * ‖K‖ + CL L ^ 2 * ‖u₁ τ‖ ^ 2 / ν
  have hk_c : ContinuousOn k (Icc 0 T) :=
    continuousOn_const.add ((continuousOn_const.mul (hc1.norm.pow 2)).div_const ν)
  have hfd (τ : ℝ) : df τ = -K (e₀ τ) := by dsimp only [df, e₀, e]; rw [map_sub, map_sub]; abel
  have hgrad_c : ContinuousOn (fun τ ↦ vecGradNormSq2D (e τ)) (Icc 0 T) :=
    (show (fun τ ↦ vecGradNormSq2D (e τ)) = fun τ ↦ ‖e τ‖ ^ 2 - ‖e₀ τ‖ ^ 2 from
      funext fun τ ↦ by linarith [norm_sq_h1_eq_l2_add_grad (e τ)]) ▸ (he_c.norm.pow 2).sub he0_c
  have hK_c : ContinuousOn (fun τ ↦ (⟪e₀ τ, df τ⟫_ℂ).re) (Icc 0 T) := by
    simp_rw [hfd, inner_neg_right, Complex.neg_re]
    exact (Complex.reCLM.continuous.comp_continuousOn ((incl01.continuous.comp_continuousOn
      he_c).inner ((K.comp incl01).continuous.comp_continuousOn he_c))).neg
  have hconv_c : ContinuousOn (fun τ ↦ weakConvectForm2D L hL (e τ) (e τ) (u₁ τ)) (Icc 0 T) := by
    simp_rw [weakConvectForm2D_def]
    refine (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_).neg
    exact Complex.reCLM.continuous.comp_continuousOn
      ((((mulH1ToL2 L hL).isBoundedBilinearMap.continuous.comp_continuousOn
        (((PiLp.continuous_apply 2 _ j).comp_continuousOn he_c).prodMk
          ((PiLp.continuous_apply 2 _ i).comp_continuousOn he_c)))).inner
        (((partialDeriv2D L j 0).continuous.comp (inclusion (by norm_num : (0 : ℝ) + 1 ≤
          1)).continuous).comp_continuousOn ((PiLp.continuous_apply 2 _ i).comp_continuousOn hc1)))
  have hgron : ∀ t ∈ Icc 0 T, ‖e₀ t‖ ^ 2 ≤ 0 + ∫ τ in (0 : ℝ)..t, k τ * ‖e₀ τ‖ ^ 2 := by
    intro t ht; have h0T := left_mem_Icc.2 hT; have hbal := hdiff.1 0 h0T t ht ht.1
    have he00 : ‖e₀ 0‖ ^ 2 = 0 := by simp [e₀, e, hu10, hu20]
    have hbd (τ : ℝ) (_ : τ ∈ Icc 0 t) : 2 * (-ν * vecGradNormSq2D (e τ) + (⟪e₀ τ, df τ⟫_ℂ).re +
        weakConvectForm2D L hL (e τ) (e τ) (u₁ τ)) ≤ k τ * ‖e₀ τ‖ ^ 2 := by
      rw [hfd τ, inner_neg_right, Complex.neg_re]
      have := re_inner_neg_K_le K (e₀ τ); have := two_weakConvect_le (hL := hL) hν (e τ) (u₁ τ)
      have : k τ * ‖e₀ τ‖ ^ 2 = ν * ‖e₀ τ‖ ^ 2 + 2 * ‖K‖ * ‖e₀ τ‖ ^ 2 +
          (CL L ^ 2 * ‖u₁ τ‖ ^ 2 / ν) * ‖e₀ τ‖ ^ 2 := by dsimp only [k]; ring
      nlinarith [vecGradNormSq2D_nonneg (e τ)]
    have hmono := intervalIntegral.integral_mono_on ht.1 (ii_of_icc
      ((((continuousOn_const.mul hgrad_c).add hK_c).add hconv_c).const_mul 2).integrableOn_Icc
      h0T ht ht.1) (ii_of_icc (hk_c.mul he0_c).integrableOn_Icc h0T ht ht.1) hbd
    rw [intervalIntegral.integral_const_mul] at hmono
    dsimp only [Pi.add_apply, Pi.mul_apply] at hmono
    change ‖e₀ t‖ ^ 2 = ‖e₀ 0‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, (-ν * vecGradNormSq2D (e τ) +
      (⟪e₀ τ, df τ⟫_ℂ).re + weakConvectForm2D L hL (e τ) (e τ) (u₁ τ)) at hbal; linarith
  have hgw := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 he0_c hk_c.integrableOn_Icc
    (Eventually.of_forall fun _ ↦ by dsimp only [k]; positivity) hgron
  intro t ht; have h0 : ‖e₀ t‖ ^ 2 ≤ 0 := by simpa only [zero_mul] using hgw t ht
  exact sub_eq_zero.1 (inclusionVec2D_injective (by norm_num : (0 : ℝ) ≤ 1)
    (by rw [map_zero]; exact norm_eq_zero.1 (by nlinarith [norm_nonneg (e₀ t)])))
end FeedbackUniqueness

/-! ### 2. Radial Clamp, Spectral Reconstruction, and Lions--Magenes `H¹` Continuity -/

section ClampAndContinuity
variable {L : Fin 2 → ℝ}
private lemma sol_real {s : ℝ} {u : VF L s} (h : IsSolenoidal2D u) :
    IsRealVec2D u := ((isSolenoidal2D_iff _).1 h).1
private lemma sol_mean {s : ℝ} {u : VF L s} (h : IsSolenoidal2D u) :
    IsZeroMeanVec2D u := ((isSolenoidal2D_iff _).1 h).2.1
private lemma sol_div {s : ℝ} {u : VF L s} (h : IsSolenoidal2D u) :
    IsDivFreeCoeff2D u := ((isSolenoidal2D_iff _).1 h).2.2
private lemma galerkinProj2D_galerkinLift2D (L : Fin 2 → ℝ) (r s : ℝ) (N : ℕ) (u : VF L r) :
    GP L s N (galerkinLift2D L r s N u) = galerkinLift2D L r s N u :=
  vecField2D_ext fun _ k ↦ by by_cases hk : k ∈ modeBox 2 N <;> simp [hk]
private def clampBall2D (R : ℝ) (v : VF L 1) : VF L 1 := if R ≤ 0 then 0 else (R / max R ‖v‖) • v
private lemma clampBall2D_zero (R : ℝ) : clampBall2D (L := L) R 0 = 0 := by
  dsimp only [clampBall2D]; split_ifs <;> simp
private lemma clampBall2D_eq_self {R : ℝ} (hR : 0 < R) {v : VF L 1} (hv : ‖v‖ ≤ R) :
    clampBall2D R v = v := by
  dsimp only [clampBall2D]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hR),
    max_eq_left hv, div_self hR.ne', one_smul]
private lemma norm_clampBall2D_le {R : ℝ} (hR : 0 ≤ R) (v : VF L 1) : ‖clampBall2D R v‖ ≤ R := by
  dsimp only [clampBall2D]; split_ifs with h
  · simpa using hR
  · push Not at h; have hm : 0 < max R ‖v‖ := lt_of_lt_of_le h (le_max_left R ‖v‖)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right R ‖v‖) h.le
private lemma norm_clampBall2D_sub_le (R : ℝ) (v₁ v₂ : VF L 1) :
    ‖clampBall2D R v₁ - clampBall2D R v₂‖ ≤ 2 * ‖v₁ - v₂‖ := by
  dsimp only [clampBall2D]; split_ifs with h
  · simp [mul_nonneg zero_le_two (norm_nonneg _)]
  · push Not at h; set m₁ := max R ‖v₁‖; set m₂ := max R ‖v₂‖
    have hm₁ : 0 < m₁ := lt_of_lt_of_le h (le_max_left _ _)
    have hm₂ : 0 < m₂ := lt_of_lt_of_le h (le_max_left _ _); set c₁ := R / m₁; set c₂ := R / m₂
    have hdiff_c : |c₁ - c₂| * ‖v₂‖ ≤ ‖v₁ - v₂‖ := by
      have heq : c₁ - c₂ = R * (m₂ - m₁) / (m₁ * m₂) := by
        dsimp only [c₁, c₂]; field_simp [hm₁.ne', hm₂.ne']
      rw [heq, abs_div, abs_mul, abs_of_pos h, abs_of_pos (mul_pos hm₁ hm₂)]
      have hmax : |m₂ - m₁| ≤ ‖v₁ - v₂‖ := (abs_le.2 ⟨by
          have := max_le ((le_max_left R ‖v₂‖).trans (le_add_of_nonneg_right (abs_nonneg _)))
            (show ‖v₁‖ ≤ m₂ + |‖v₂‖ - ‖v₁‖| by
              linarith [le_max_right R ‖v₂‖, neg_le_abs (‖v₂‖ - ‖v₁‖)]); linarith, by
          have := max_le ((le_max_left R ‖v₁‖).trans (le_add_of_nonneg_right (abs_nonneg _)))
            (show ‖v₂‖ ≤ m₁ + |‖v₂‖ - ‖v₁‖| by
              linarith [le_max_right R ‖v₁‖, le_abs_self (‖v₂‖ - ‖v₁‖)]); linarith⟩).trans
        (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le v₁ v₂)
      have hfrac : R * ‖v₂‖ / (m₁ * m₂) ≤ 1 := (div_le_one (mul_pos hm₁ hm₂)).2
        (mul_le_mul (le_max_left R ‖v₁‖) (le_max_right R ‖v₂‖) (norm_nonneg v₂) hm₁.le)
      rw [show R * |m₂ - m₁| / (m₁ * m₂) * ‖v₂‖ = (R * ‖v₂‖ / (m₁ * m₂)) * |m₂ - m₁| by ring]
      exact (mul_le_mul hfrac hmax (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [show c₁ • v₁ - c₂ • v₂ = c₁ • (v₁ - v₂) + (c₁ - c₂) • v₂ by rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg h.le hm₁.le), Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right ((div_le_one hm₁).2 (le_max_left _ _))
      (norm_nonneg (v₁ - v₂))]
private lemma continuous_clampBall2D (R : ℝ) : Continuous (clampBall2D (L := L) R) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun v₁ v₂ ↦ by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using norm_clampBall2D_sub_le R v₁ v₂).continuous
private lemma isSolenoidal2D_clampBall2D (R : ℝ) {v : VF L 1} (hv : IsSolenoidal2D v) :
    IsSolenoidal2D (clampBall2D R v) := by
  dsimp only [clampBall2D]; split_ifs; exacts [isSolenoidal2D_zero, hv.smul_real _]
private lemma clampBall2D_eq_real_smul (R : ℝ) (v : VF L 1) :
    ∃ c : ℝ, clampBall2D R v = (c : ℂ) • v := by
  dsimp only [clampBall2D]; split_ifs; exacts [⟨0, by simp⟩, ⟨R / max R ‖v‖, rfl⟩]
private lemma exists_vecField2D_of_box_bound {r s : ℝ} (hrs : r ≤ s) (w : VF L r) {B : ℝ}
    (hbd : ∀ K : ℕ, ∑ k ∈ modeBox 2 K, boxVol L * (1 + freqSq L k) ^ s *
      (‖(w 0).coeff k‖ ^ 2 + ‖(w 1).coeff k‖ ^ 2) ≤ B) :
    ∃ v : VF L s, inclusionVec2D hrs v = w ∧ ‖v‖ ^ 2 ≤ B := by
  let a k := boxVol L * (1 + freqSq L k) ^ s * (‖(w 0).coeff k‖ ^ 2 + ‖(w 1).coeff k‖ ^ 2)
  have ha_nn k : 0 ≤ a k := mul_nonneg (mul_nonneg (boxVol_pos L).le
    (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)) (by positivity)
  have hfin (F : Finset (Fin 2 → ℤ)) : ∑ k ∈ F, a k ≤ B := by
    let M : ℕ := F.sup fun k ↦ max (k 0).natAbs (k 1).natAbs
    have hsub : F ⊆ modeBox 2 (2 * M) := fun k hk ↦ mem_modeBox_of_le k <| Nat.mul_le_mul_left 2
      (Finset.le_sup (f := fun k : Fin 2 → ℤ ↦ max (k 0).natAbs (k 1).natAbs) hk)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ ha_nn k).trans (hbd (2 * M))
  have ha_sum : Summable a := summable_of_sum_le ha_nn hfin
  have hmem (i : Fin 2) : Memℓp (fun k ↦ normWeight L s k • (w i).coeff k) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine ha_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (normWeight_nonneg L s k), mul_pow, normWeight_sq, a]
    have hi_le : ‖(w i).coeff k‖ ^ 2 ≤ ‖(w 0).coeff k‖ ^ 2 + ‖(w 1).coeff k‖ ^ 2 := by
      fin_cases i <;> [exact le_add_of_nonneg_right (sq_nonneg _);
        exact le_add_of_nonneg_left (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hi_le
      (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s))
  let v : VF L s := WithLp.toLp 2 fun i ↦ ⟨(w i).coeff, hmem i⟩
  exact ⟨v, vecField2D_ext fun _ _ ↦ by simp [v],
    (hasSum_vec2D_norm_sq v).tsum_eq ▸ ha_sum.tsum_le_of_sum_le hfin⟩
private def vecBasis2D (L : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) : VF L s :=
  WithLp.toLp 2 fun j ↦ if j = i then single L s k 1 else 0
private lemma galerkinProj2D_eq_sum_basis (s : ℝ) (N : ℕ) (u : VF L s) :
    GP L s N u = ∑ k ∈ modeBox 2 N,
      (((u 0).coeff k) • vecBasis2D L s 0 k + ((u 1).coeff k) • vecBasis2D L s 1 k) := by
  refine vecField2D_ext fun i k ↦ ?_
  have hsum_apply (S : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → VF L s) :
      ((∑ m ∈ S, F m) i).coeff k = ∑ m ∈ S, ((F m) i).coeff k := by
    induction S using Finset.cons_induction with | empty => simp | cons a S ha ih => simp
  rw [galerkinProj2D_coeff, hsum_apply]
  by_cases hk : k ∈ modeBox 2 N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k
      (fun m _ hm ↦ by fin_cases i <;> simp [vecBasis2D, Ne.symm hm]) (fun h ↦ absurd hk h)]
    fin_cases i <;> simp [vecBasis2D]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact (Finset.sum_eq_zero fun m hm ↦ by
      have hne : k ≠ m := fun h ↦ hk (h ▸ hm); fin_cases i <;> simp [vecBasis2D, hne]).symm
private lemma aestronglyMeasurable_of_vecCoeff2D {s : ℝ} {μ : Measure ℝ} {u : ℝ → VF L s}
    (h : ∀ i : Fin 2, ∀ k : Fin 2 → ℤ, AEStronglyMeasurable (fun t ↦ ((u t) i).coeff k) μ) :
    AEStronglyMeasurable u μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t ↦ GP L s N (u t))
    (fun N ↦ ?_) (Eventually.of_forall fun t ↦ tendsto_galerkinProj2D L s (u t))
  simp_rw [galerkinProj2D_eq_sum_basis]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    ((h 0 k).smul aestronglyMeasurable_const).add ((h 1 k).smul aestronglyMeasurable_const)
private lemma norm_sq_galerkinProj2D (s : ℝ) (N : ℕ) (u : VF L s) :
    ‖GP L s N u‖ ^ 2 = ∑ k ∈ modeBox 2 N, boxVol L * (1 + freqSq L k) ^ s *
      (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) := by
  rw [← (hasSum_vec2D_norm_sq _).tsum_eq, tsum_eq_sum (s := modeBox 2 N) (fun k hk ↦ by simp [hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
private lemma norm_sq_galerkinProj2D_sub_le {s : ℝ} {N M : ℕ} (hNM : N ≤ M) (u : VF L s) :
    ‖GP L s M u - GP L s N u‖ ^ 2 = ‖GP L s M u‖ ^ 2 - ‖GP L s N u‖ ^ 2 ∧
    ‖GP L s M u - GP L s N u‖ ^ 2 ≤ ‖u - GP L s N u‖ ^ 2 := by
  have hsub : modeBox 2 N ⊆ modeBox 2 M := modeBox_mono hNM; let d := GP L s M u - GP L s N u
  let t (v : VF L s) (k : Fin 2 → ℤ) :=
    boxVol L * (1 + freqSq L k) ^ s * (‖(v 0).coeff k‖ ^ 2 + ‖(v 1).coeff k‖ ^ 2)
  refine ⟨?_, ?_⟩
  · rw [norm_sq_galerkinProj2D, norm_sq_galerkinProj2D, ← (hasSum_vec2D_norm_sq d).tsum_eq,
      tsum_eq_sum (s := modeBox 2 M) (fun k hk ↦ by
        simp [d, hk, show k ∉ modeBox 2 N from fun h ↦ hk (hsub h)])]
    have h1 := Finset.sum_sdiff hsub (f := t u); have h2 := Finset.sum_sdiff hsub (f := t d)
    have h0 : ∑ k ∈ modeBox 2 N, t d k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      simp [t, d, hk, hsub hk]
    have hd : ∑ k ∈ modeBox 2 M \ modeBox 2 N, t d k = ∑ k ∈ modeBox 2 M \ modeBox 2 N, t u k :=
      Finset.sum_congr rfl fun k hk ↦ by
        obtain ⟨hkm, hkn⟩ := Finset.mem_sdiff.1 hk; simp [t, d, hkm, hkn]
    change ∑ k ∈ modeBox 2 M, t d k = (∑ k ∈ modeBox 2 M, t u k) - ∑ k ∈ modeBox 2 N, t u k
    linarith
  · refine hasSum_le (fun k ↦ ?_) (hasSum_vec2D_norm_sq _) (hasSum_vec2D_norm_sq _)
    have hw : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
      mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)
    simp only [PiLp.sub_apply, sub_coeff, galerkinProj2D_coeff]
    by_cases hkn : k ∈ modeBox 2 N
    · simp [hkn, hsub hkn]
    · by_cases hkm : k ∈ modeBox 2 M
      · simp [hkn, hkm]
      · simp only [hkn, hkm, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, MulZeroClass.mul_zero, sub_zero]; positivity
private lemma norm_sub_galerkinProj2D_le (s : ℝ) (N : ℕ) (u : VF L s) : ‖u - GP L s N u‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, galerkinProj2D_apply]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_le L s N (u 0)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_le L s N (u 1)) 2)
private lemma single_mode_norm_sq_sub_2D {T : ℝ} (hT : 0 ≤ T) {c h : ℝ → ℂ}
    (hh : IntegrableOn h (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, c t = c 0 + ∫ τ in (0 : ℝ)..t, h τ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖c t‖ ^ 2 - ‖c 0‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, (starRingEnd ℂ (c τ) * h τ).re := by
  have hL (F : ℂ →L[ℝ] ℝ) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (F.integrable_comp hh)).2 fun r hr ↦ by
        simpa only [map_add, F.intervalIntegral_comp_comm
          (ii_of_icc hh (left_mem_Icc.2 hT) hr hr.1)] using congrArg F (heq r hr)
  have hre := hL Complex.reCLM; have him := hL Complex.imCLM
  let Φ : ℝ → ℝ := (fun r ↦ (c r).re) * (fun r ↦ (c r).re) + (fun r ↦ (c r).im) * (fun r ↦ (c r).im)
  have hΦ r : Φ r = ‖c r‖ ^ 2 := by simp [Φ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hΦ_t : AbsolutelyContinuousOnInterval Φ 0 t := ((hre.1.mul hre.1).add (him.1.mul him.1)).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  rw [← hΦ t, ← hΦ 0, ← hΦ_t.integral_eq_sub_of_ae_hasDerivAt
    (V := fun τ ↦ 2 * (starRingEnd ℂ (c τ) * h τ).re) (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hre.2,
        (ae_restrict_iff' measurableSet_Icc).1 him.2] with τ hdre hdim hτ
      rw [uIoc_of_le ht.1] at hτ; have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      exact (((hdre hτT).mul (hdre hτT)).add ((hdim hτT).mul (hdim hτT))).congr_deriv (by
        simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]; ring)), intervalIntegral.integral_const_mul]
private lemma lions_magenes_H1_continuousOn_2D {T M : ℝ} (hT : 0 ≤ T) {u : ℝ → VF L 1}
    {g : ℝ → VF L 0} (hM : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) (hh2 : ∀ᵐ t ∂μI T, HasH2Reg2D (u t))
    (hmeas_u : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (μI T))
    (hint_u : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hmeas_g : AEStronglyMeasurable g (μI T))
    (hint_g : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc 0 T) volume)
    (heq : ∀ i k, ∀ t ∈ Icc 0 T,
      ((u t) i).coeff k = ((u 0) i).coeff k + ∫ s in (0 : ℝ)..t, ((g s) i).coeff k) :
    ContinuousOn u (Icc 0 T) := by
  have hg_int := int_of_sq hmeas_g hint_g; have h0T := left_mem_Icc.2 hT
  let u2 τ := toH2 (u τ); let wt k := boxVol L * (1 + freqSq L k)
  have hgk i k : IntegrableOn (fun τ ↦ ((g τ) i).coeff k) (Icc 0 T) volume :=
    ((vecCoeffCLM2D L 0 i k).integrable_comp hg_int).congr
      (Eventually.of_forall fun _ ↦ vecCoeffCLM2D_apply 0 i k _)
  have hmode_c i k : ContinuousOn (fun t ↦ ((u t) i).coeff k) (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hgk i k)
    rw [uIcc_of_le hT] at hp; exact (continuousOn_const.add hp).congr fun t ht ↦ heq i k t ht
  have hprod i k : IntegrableOn
      (fun τ ↦ (starRingEnd ℂ (((u τ) i).coeff k) * ((g τ) i).coeff k).re) (Icc 0 T) volume :=
    ((hgk i k).norm.const_mul ((normWeight L 1 k)⁻¹ * max M 0)).mono'
      (Complex.reCLM.continuous.comp_aestronglyMeasurable
        ((aem_cont (Complex.conjCLE.continuous.comp_continuousOn (hmode_c i k))).mul
          (hgk i k).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])).trans <|
          mul_le_mul_of_nonneg_right ((norm_vecCoeff2D_div 1 i k (u τ)).trans
            (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0))
              (inv_nonneg.2 (normWeight_pos L 1 k).le))) (norm_nonneg _))
  let F1 (N : ℕ) (τ : ℝ) : ℝ :=
    (⟪GP L 0 N (incl02 (u2 τ)), g τ⟫_ℂ).re + (⟪GP L 0 N (lap0CLM2D L (u2 τ)), g τ⟫_ℂ).re
  have hF1_int (N : ℕ) : IntegrableOn (F1 N) (Icc 0 T) volume := by
    have h1 := aem_sq_le ((GP L 0 N).comp incl02)
      (fun x ↦ (norm_galerkinProj2D_le L 0 N _).trans (norm_inclusionVec2D_le _ x)) hmeas_u hint_u
    have h2 := aem_sq_le ((GP L 0 N).comp (lap0CLM2D L))
      (fun x ↦ (norm_galerkinProj2D_le L 0 N _).trans (norm_lap0CLM2D_le x)) hmeas_u hint_u
    exact (int_re_inner h1.1 h1.2 hmeas_g hint_g).add (int_re_inner h2.1 h2.2 hmeas_g hint_g)
  have hF1_eq (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖GP L 1 N (u t)‖ ^ 2 - ‖GP L 1 N (u 0)‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, F1 N τ := by
    rw [norm_sq_galerkinProj2D, norm_sq_galerkinProj2D, ← Finset.sum_sub_distrib]
    have hterm (k : Fin 2 → ℤ) : boxVol L * (1 + freqSq L k) ^ (1 : ℝ) *
        (‖((u t) 0).coeff k‖ ^ 2 + ‖((u t) 1).coeff k‖ ^ 2) -
        boxVol L * (1 + freqSq L k) ^ (1 : ℝ) *
        (‖((u 0) 0).coeff k‖ ^ 2 + ‖((u 0) 1).coeff k‖ ^ 2) = 2 * ∫ τ in (0 : ℝ)..t, wt k *
          ((starRingEnd ℂ (((u τ) 0).coeff k) * ((g τ) 0).coeff k).re +
            (starRingEnd ℂ (((u τ) 1).coeff k) * ((g τ) 1).coeff k).re) := by
      rw [Real.rpow_one, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (ii_of_icc (hprod 0 k) h0T ht ht.1) (ii_of_icc (hprod 1 k) h0T ht ht.1)]
      linear_combination wt k * single_mode_norm_sq_sub_2D hT (hgk 0 k) (heq 0 k) ht +
        wt k * single_mode_norm_sq_sub_2D hT (hgk 1 k) (heq 1 k) ht
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦
      ((ii_of_icc (hprod 0 k) h0T ht ht.1).add (ii_of_icc (hprod 1 k) h0T ht ht.1)).const_mul _]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with τ hτ hmem
    rw [uIoc_of_le ht.1] at hmem; have hreg := hτ ⟨hmem.1.le, hmem.2.trans ht.2⟩
    have hre_proj (a : VF L 0) : (⟪GP L 0 N a, g τ⟫_ℂ).re = ∑ k ∈ modeBox 2 N, boxVol L *
        ((starRingEnd ℂ ((a 0).coeff k) * ((g τ) 0).coeff k).re +
          (starRingEnd ℂ ((a 1).coeff k) * ((g τ) 1).coeff k).re) := by
      have h := (Complex.reCLM.hasSum (hasSum_vec2D_inner (GP L 0 N a) (g τ))).unique <|
        hasSum_sum_of_ne_finset_zero (s := modeBox 2 N) fun k hk ↦ by simp [hk]
      rw [Complex.reCLM_apply] at h; rw [h]; exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [Real.rpow_zero, mul_one, Complex.reCLM_apply, galerkinProj2D_coeff, hk,
          ↓reduceIte, Complex.re_ofReal_mul, Complex.add_re]
    dsimp only [F1]; rw [hre_proj, hre_proj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [u2, wt, ContinuousLinearMap.comp_apply, inclusionVec2D_apply, inclusion_coeff,
        vecNegLaplacian2D_coeff, toH2_coeff hreg, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.re_ofReal_mul]; ring
  let tail (N : ℕ) (τ : ℝ) : ℝ := 2 * (‖u2 τ - GP L 2 N (u2 τ)‖ ^ 2 + ‖g τ - GP L 0 N (g τ)‖ ^ 2)
  have htail_bd N τ : ‖tail N τ‖ ≤ 2 * ‖u2 τ‖ ^ 2 + 2 * ‖g τ‖ ^ 2 := by
    dsimp only [tail]; rw [Real.norm_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_galerkinProj2D_le 2 N (u2 τ)) 2,
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_galerkinProj2D_le 0 N (g τ)) 2]
  have htail_int N : IntegrableOn (tail N) (Icc 0 T) volume :=
    ((hint_u.const_mul 2).add (hint_g.const_mul 2)).mono'
      ((((((ContinuousLinearMap.id ℂ _ - GP L 2 N).continuous.comp_aestronglyMeasurable
        hmeas_u).norm.pow 2).add (((ContinuousLinearMap.id ℂ _ -
          GP L 0 N).continuous.comp_aestronglyMeasurable hmeas_g).norm.pow 2)).const_mul 2))
      (Eventually.of_forall (htail_bd N))
  have htail_tend : Tendsto (fun N ↦ ∫ τ in Icc 0 T, tail N τ) atTop (𝓝 0) := by
    have ht0 := tendsto_integral_of_dominated_convergence (F := tail)
      (bound := fun τ ↦ 2 * ‖u2 τ‖ ^ 2 + 2 * ‖g τ‖ ^ 2) (fun N ↦ (htail_int N).aestronglyMeasurable)
      ((hint_u.const_mul 2).add (hint_g.const_mul 2)) (fun N ↦ Eventually.of_forall (htail_bd N))
      (Eventually.of_forall fun τ ↦ by
        have h1 : Tendsto (fun N ↦ ‖u2 τ - GP L 2 N (u2 τ)‖ ^ 2) atTop (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := u2 τ)).sub
            (tendsto_galerkinProj2D L 2 (u2 τ))).norm).pow 2
        have h2 : Tendsto (fun N ↦ ‖g τ - GP L 0 N (g τ)‖ ^ 2) atTop (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := g τ)).sub
            (tendsto_galerkinProj2D L 0 (g τ))).norm).pow 2
        simpa using (h1.add h2).const_mul 2)
    rwa [integral_zero] at ht0
  have hbound (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t - GP L 1 N (u t)‖ ^ 2 ≤
      ‖u 0 - GP L 1 N (u 0)‖ ^ 2 + ∫ τ in Icc 0 T, tail N τ := by
    refine le_of_tendsto ((((tendsto_galerkinProj2D L 1 (u t)).sub tendsto_const_nhds).norm).pow 2)
      (eventually_atTop.2 ⟨N, fun M hNM ↦ ?_⟩)
    let Q {s' : ℝ} (w : VF L s') := GP L s' M w - GP L s' N w
    have hQi (v : VF L 2) : Q (incl02 v) = incl02 (Q v) := vecField2D_ext fun _ _ ↦ by simp [Q]
    have hQl (v : VF L 2) : Q (lap0CLM2D L v) = lap0CLM2D L (Q v) := vecField2D_ext fun _ _ ↦ by
      simp only [Q, PiLp.sub_apply, sub_coeff, galerkinProj2D_coeff,
        ContinuousLinearMap.comp_apply, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
        inclusion_coeff]; split_ifs <;> ring
    have hQ_inner (a b : VF L 0) : ⟪Q a, b⟫_ℂ = ⟪Q a, Q b⟫_ℂ := by
      have hQp : Q (Q a) = Q a := vecField2D_ext fun _ k ↦ by
        simp only [Q, PiLp.sub_apply, sub_coeff, galerkinProj2D_coeff]
        by_cases hkn : k ∈ modeBox 2 N
        · simp [hkn, modeBox_mono hNM hkn]
        · by_cases hkm : k ∈ modeBox 2 M <;> simp [hkn, hkm]
      conv_lhs => rw [← hQp]; change ⟪GP L 0 M (Q a) - GP L 0 N (Q a), b⟫_ℂ
      rw [inner_sub_left, inner_galerkinProj2D_left, inner_galerkinProj2D_left, ← inner_sub_right]
    have habsJ τ : |2 * (F1 M τ - F1 N τ)| ≤ tail N τ := by
      have hsub : F1 M τ - F1 N τ =
          (⟪incl02 (Q (u2 τ)), Q (g τ)⟫_ℂ).re + (⟪lap0CLM2D L (Q (u2 τ)), Q (g τ)⟫_ℂ).re := by
        rw [← hQi, ← hQl, ← hQ_inner, ← hQ_inner]
        simp only [F1, Q, inner_sub_left, Complex.sub_re]; ring
      rw [abs_mul, abs_of_nonneg zero_le_two, hsub]
      have := (abs_add_le _ _).trans (add_le_add
        ((re_inner_le_mul (incl02 (Q (u2 τ))) (Q (g τ))).trans
          (mul_le_mul_of_nonneg_right (norm_inclusionVec2D_le _ _) (norm_nonneg _)))
        ((re_inner_le_mul (lap0CLM2D L (Q (u2 τ))) (Q (g τ))).trans
          (mul_le_mul_of_nonneg_right (norm_lap0CLM2D_le _) (norm_nonneg _))))
      dsimp only [tail]; nlinarith [sq_nonneg (‖Q (u2 τ)‖ - ‖Q (g τ)‖),
        (norm_sq_galerkinProj2D_sub_le hNM (u2 τ)).2, (norm_sq_galerkinProj2D_sub_le hNM (g τ)).2]
    have hdiff_eq : ‖Q (u t)‖ ^ 2 - ‖Q (u 0)‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, (F1 M τ - F1 N τ) := by
      rw [(norm_sq_galerkinProj2D_sub_le hNM (u t)).1, (norm_sq_galerkinProj2D_sub_le hNM (u 0)).1,
        intervalIntegral.integral_sub (ii_of_icc (hF1_int M) h0T ht ht.1)
          (ii_of_icc (hF1_int N) h0T ht ht.1)]; linarith [hF1_eq M ht, hF1_eq N ht]
    have hint_le : 2 * ∫ τ in (0 : ℝ)..t, (F1 M τ - F1 N τ) ≤ ∫ τ in Icc 0 T, tail N τ := by
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_mono_on ht.1
        (((ii_of_icc (hF1_int M) h0T ht ht.1).sub (ii_of_icc (hF1_int N) h0T ht ht.1)).const_mul 2)
        (ii_of_icc (htail_int N) h0T ht ht.1) fun τ _ ↦ (le_abs_self _).trans (habsJ τ)).trans
        (int_le_icc (htail_int N) (fun _ ↦ by positivity) ht)
    linarith [(norm_sq_galerkinProj2D_sub_le hNM (u 0)).2]
  have hunif : TendstoUniformlyOn (fun N t ↦ GP L 1 N (u t)) u atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have h0 : Tendsto (fun N ↦ ‖u 0 - GP L 1 N (u 0)‖ ^ 2 + ∫ τ in Icc 0 T, tail N τ) atTop (𝓝 0) :=
      by simpa using ((((tendsto_const_nhds (x := u 0)).sub
        (tendsto_galerkinProj2D L 1 (u 0))).norm).pow 2).add htail_tend
    filter_upwards [(tendsto_order.1 h0).2 (ε ^ 2) (sq_pos_of_pos hε)] with N hN t ht
    rw [dist_eq_norm]; nlinarith [norm_nonneg (u t - GP L 1 N (u t)), (hbound N t ht).trans_lt hN]
  refine hunif.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
  simp_rw [galerkinProj2D_eq_sum_basis]
  exact continuousOn_finsetSum _ fun k _ ↦
    ((hmode_c 0 k).smul continuousOn_const).add ((hmode_c 1 k).smul continuousOn_const)
end ClampAndContinuity
section GalerkinExistence
variable {L : Fin 2 → ℝ}

private lemma re_inner_neg_nu_lap {ν : ℝ} {w : VF L 1} {v : VF L 2} (hw : incl12 v = w) :
    (⟪incl01 w, -(ν : ℂ) • lap0CLM2D L v⟫_ℂ).re = -ν * vecGradNormSq2D w := by
  have h02 : incl01 w = incl02 v := by rw [← hw, inclusionVec2D_comp]
  rw [inner_smul_right, show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    re_inner_comm, h02]
  dsimp only [lap0CLM2D, ContinuousLinearMap.comp_apply]
  rw [re_inner_vecNegLaplacian2D_eq_gradNormSq, hw]
private lemma convect_clamp_eq {hL : ∀ j, 0 < L j} (R : ℝ) (N : ℕ) (v : VF L 1) :
    ∃ c : ℝ, VC L hL (clampBall2D R v) (lift12 L N (clampBall2D R v)) =
      ((c * c : ℝ) : ℂ) • VC L hL v (lift12 L N v) := by
  obtain ⟨c, hc⟩ := clampBall2D_eq_real_smul R v; refine ⟨c, ?_⟩
  dsimp only [VC]
  rw [hc, map_smul, vecConvect2D_smul_left, vecConvect2D_smul_right, smul_smul]; push_cast; rfl
private def galerkinRHS2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (K : VF L 0 →L[ℂ] VF L 0) (R : ℝ) (N : ℕ) (f : ℝ → VF L 0) (t : ℝ) (v : VF L 1) : VF L 1 :=
  let vN := GP L 1 N v; let cN := clampBall2D R vN
  lift01 L N (LP L 0 (-(ν : ℂ) • lap0CLM2D L (lift12 L N vN) -
    VC L hL cN (lift12 L N cN) + (f t - K (incl01 vN))))
private def galerkinSubspace2D (L : Fin 2 → ℝ) (N : ℕ) : Submodule ℝ (VF L 1) where
  carrier := {v | GP L 1 N v = v ∧ IsSolenoidal2D v}
  add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨by rw [map_add, a1, b1], a2.add b2⟩
  zero_mem' := ⟨map_zero _, isSolenoidal2D_zero⟩
  smul_mem' := fun r v ⟨a1, a2⟩ ↦
    ⟨by rw [show r • v = (r : ℂ) • v from rfl, map_smul, a1], a2.smul_real r⟩
private lemma isClosed_galerkinSubspace2D (L : Fin 2 → ℝ) (N : ℕ) :
    IsClosed (galerkinSubspace2D L N : Set (VF L 1)) := by
  let c := vecCoeffCLM2D L 1
  rw [show (galerkinSubspace2D L N : Set (VF L 1)) = {v | GP L 1 N v = v} ∩
      ((⋂ i, ⋂ k, {v | c i (-k) v = starRingEnd ℂ (c i k v)}) ∩
      (({v | c 0 0 v = 0} ∩ {v | c 1 0 v = 0}) ∩
      (⋂ k, {v | (freq L k 0 : ℂ) * c 0 k v + (freq L k 1 : ℂ) * c 1 k v = 0}))) by
    ext v; simp [galerkinSubspace2D, c, vecCoeffCLM2D_apply]]
  exact (isClosed_eq (GP L 1 N).continuous continuous_id).inter <|
    (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_eq (c i (-k)).continuous
      (Complex.conjCLE.continuous.comp (c i k).continuous)).inter <|
    ((isClosed_eq (c 0 0).continuous continuous_const).inter
      (isClosed_eq (c 1 0).continuous continuous_const)).inter <|
    isClosed_iInter fun k ↦ isClosed_eq ((continuous_const.mul (c 0 k).continuous).add
      (continuous_const.mul (c 1 k).continuous)) continuous_const
private lemma galerkinRHS2D_mem_subspace (hL : ∀ j, 0 < L j) {ν R : ℝ} (K : VF L 0 →L[ℂ] VF L 0)
    (hK_real : ∀ v, IsRealVec2D v → IsRealVec2D (K v)) (N : ℕ) {w : VF L 0} (hw : IsRealVec2D w)
    {v : VF L 1} (hv : v ∈ galerkinSubspace2D L N) :
    galerkinRHS2D L hL ν K R N (fun _ ↦ w) 0 v ∈ galerkinSubspace2D L N := by
  have hvN := isSolenoidal2D_galerkinProj2D L 1 N hv.2; have hcl := isSolenoidal2D_clampBall2D R hvN
  have hlap : IsRealVec2D (-(ν : ℂ) • lap0CLM2D L (lift12 L N (GP L 1 N v))) := by
    rw [show -(ν : ℂ) • lap0CLM2D L (lift12 L N (GP L 1 N v)) =
        (-ν : ℝ) • lap0CLM2D L (lift12 L N (GP L 1 N v)) from vecField2D_ext fun _ _ ↦ by simp]
    exact (isRealVec_vecNegLaplacian2D L 0
      ((sol_real (isSolenoidal2D_galerkinLift2D L 1 2 N hvN)).inclusionVec _)).smul_real (-ν)
  exact ⟨galerkinProj2D_galerkinLift2D L 0 1 N _,
    isSolenoidal2D_galerkinLift2D L 0 1 N (isSolenoidal2D_lerayProj2D L 0
      ((hlap.sub (isRealVec_vecConvect2D L hL (sol_real hcl)
        (sol_real (isSolenoidal2D_galerkinLift2D L 1 2 N hcl)))).add
        (hw.sub (hK_real _ ((sol_real hvN).inclusionVec _)))))⟩
private lemma galerkinRHS2D_lipschitz (hL : ∀ j, 0 < L j) {ν R : ℝ} (hR : 0 ≤ R)
    (K : VF L 0 →L[ℂ] VF L 0) (N : ℕ) (f : ℝ → VF L 0) (t : ℝ) (v₁ v₂ : VF L 1) :
    ‖galerkinRHS2D L hL ν K R N f t v₁ - galerkinRHS2D L hL ν K R N f t v₂‖ ≤
      (galerkinLiftBound L 0 1 N * ((|ν| + 4 * CL L * R) * galerkinLiftBound L 1 2 N + ‖K‖)) *
      ‖v₁ - v₂‖ := by
  set C0 := galerkinLiftBound L 0 1 N; have hC0 := galerkinLiftBound_nonneg L 0 1 N
  set C1 := galerkinLiftBound L 1 2 N; have hC1 := galerkinLiftBound_nonneg L 1 2 N
  set CL := CL L; have hCL := ladyzhenskayaConst_nonneg L; set w₁ := GP L 1 N v₁
  set w₂ := GP L 1 N v₂; set c₁ := clampBall2D R w₁; set c₂ := clampBall2D R w₂
  rw [show galerkinRHS2D L hL ν K R N f t v₁ - galerkinRHS2D L hL ν K R N f t v₂ =
      lift01 L N (LP L 0 (-(ν : ℂ) • lap0CLM2D L (lift12 L N (w₁ - w₂)) -
        (VC L hL (c₁ - c₂) (lift12 L N c₁) + VC L hL c₂ (lift12 L N (c₁ - c₂))) -
        K (incl01 (w₁ - w₂)))) by
    dsimp only [galerkinRHS2D, VC]; rw [← map_sub, ← map_sub]; congr 2
    rw [map_sub, map_sub, smul_sub, vecConvect2D_sub_left, map_sub, vecConvect2D_sub_right,
      map_sub, map_sub]; abel]
  have hw : ‖w₁ - w₂‖ ≤ ‖v₁ - v₂‖ := by rw [← map_sub]; exact norm_galerkinProj2D_le L 1 N _
  have hc : ‖c₁ - c₂‖ ≤ 2 * ‖v₁ - v₂‖ :=
    (norm_clampBall2D_sub_le R w₁ w₂).trans (mul_le_mul_of_nonneg_left hw zero_le_two)
  have hcv (a b : VF L 1) {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
      ‖VC L hL a (lift12 L N b)‖ ≤ CL * A * (C1 * B) :=
    (norm_vecConvect2D_le L hL a _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha hCL)
      ((norm_galerkinLift2D_le L 1 2 N b).trans (mul_le_mul_of_nonneg_left hb hC1))
      (norm_nonneg _) (mul_nonneg hCL ((norm_nonneg a).trans ha)))
  have h1 : ‖-(ν : ℂ) • lap0CLM2D L (lift12 L N (w₁ - w₂))‖ ≤ |ν| * C1 * ‖v₁ - v₂‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_lap0CLM2D_le _).trans <|
      (norm_galerkinLift2D_le L 1 2 N _).trans (mul_le_mul_of_nonneg_left hw hC1)) (abs_nonneg ν)
  have h2 := hcv (c₁ - c₂) c₁ hc (norm_clampBall2D_le hR w₁)
  have h3 := hcv c₂ (c₁ - c₂) (norm_clampBall2D_le hR w₂) hc
  have h4 : ‖K (incl01 (w₁ - w₂))‖ ≤ ‖K‖ * ‖v₁ - v₂‖ :=
    (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_inclusionVec2D_le _ _).trans hw)
      (norm_nonneg K))
  have htot := (norm_galerkinLift2D_le L 0 1 N _).trans <| mul_le_mul_of_nonneg_left
    ((norm_lerayProj2D_le L 0 _).trans <| (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h1
        ((norm_add_le _ _).trans (add_le_add h2 h3)))) h4)) hC0
  have : C0 * (|ν| * C1 * ‖v₁ - v₂‖ + (CL * (2 * ‖v₁ - v₂‖) * (C1 * R) +
      CL * R * (C1 * (2 * ‖v₁ - v₂‖))) + ‖K‖ * ‖v₁ - v₂‖) =
      (C0 * ((|ν| + 4 * CL * R) * C1 + ‖K‖)) * ‖v₁ - v₂‖ := by ring
  linarith
private structure GalerkinSol2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (K : VF L 0 →L[ℂ] VF L 0) (R B₂ : ℝ) (u₀ : VF L 1) (f : ℝ → VF L 0) (N : ℕ) where
  u : ℝ → VF L 1
  cont : ContinuousOn u (Icc 0 T)
  init : u 0 = GP L 1 N u₀
  eq : ∀ t ∈ Icc 0 T, u t = GP L 1 N u₀ + ∫ s in (0 : ℝ)..t, galerkinRHS2D L hL ν K R N f s (u s)
  int : IntegrableOn (fun s ↦ galerkinRHS2D L hL ν K R N f s (u s)) (Icc 0 T) volume
  proj : ∀ t ∈ Icc 0 T, GP L 1 N (u t) = u t
  sol : ∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)
  h2 : ∀ t ∈ Icc 0 T, HasH2Reg2D (u t) ∧ toH2 (u t) = lift12 L N (u t)
  rhs : ∀ t ∈ Icc 0 T, incl01 (galerkinRHS2D L hL ν K R N f t (u t)) =
    GP L 0 N (nsRHS2D L hL ν (fun s ↦ f s - K (incl01 (u s))) u t)
  lt : ∀ t ∈ Icc 0 T, ‖u t‖ < R
  h2Int : ∫ s in Icc 0 T, ‖lift12 L N (u s)‖ ^ 2 ≤ B₂
private lemma galerkin_priori2D (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (K : VF L 0 →L[ℂ] VF L 0) (hK_real : ∀ v, IsRealVec2D v → IsRealVec2D (K v)) {u₀ : VF L 1}
    (hu₀ : IsSolenoidal2D u₀) {f : ℝ → VF L 0} (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (μI T))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ R > 0, ∃ B₂ ≥ 0, ∀ N, Nonempty (GalerkinSol2D L hL ν T K R B₂ u₀ f N) := by
  set M_f := ∫ s in Icc 0 T, ‖f s‖ ^ 2; set B₀ := (‖u₀‖ ^ 2 + M_f) * Real.exp ((1 + 2 * ‖K‖) * T)
  set B_grad := ‖u₀‖ ^ 2 + (2 / ν) * M_f + (2 / ν) * ‖K‖ ^ 2 * B₀ * T
  set R := Real.sqrt (B₀ + B_grad) + 1; set B₂ := (1 + (stokesLambdaOne2D L)⁻¹) ^ 2 * (B_grad / ν)
  have hMf_nn : 0 ≤ M_f := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (add_nonneg (sq_nonneg _) hMf_nn) (Real.exp_pos _).le
  have hBg_nn : 0 ≤ B_grad := by positivity
  have hR_pos : 0 < R := by linarith [Real.sqrt_nonneg (B₀ + B_grad)]
  refine ⟨R, hR_pos, B₂, by positivity, fun N ↦ ?_⟩
  let _ : CompleteSpace (galerkinSubspace2D L N) :=
    (isClosed_galerkinSubspace2D L N).completeSpace_coe
  let f' (t : ℝ) := if t ∈ Icc 0 T then f t else 0
  have hf'_r (t : ℝ) : IsRealVec2D (f' t) := by
    dsimp only [f']; split_ifs with ht; exacts [hf_real t ht, isRealVec2D_zero]
  let rhs := galerkinRHS2D L hL ν K R N
  let F (t : ℝ) (v : galerkinSubspace2D L N) : galerkinSubspace2D L N :=
    ⟨rhs f' t v.1, galerkinRHS2D_mem_subspace hL K hK_real N (hf'_r t) v.2⟩
  set Lip : ℝ := galerkinLiftBound L 0 1 N *
    ((|ν| + 4 * CL L * R) * galerkinLiftBound L 1 2 N + ‖K‖)
  have hLip_nn : 0 ≤ Lip := by
    have := galerkinLiftBound_nonneg L 0 1 N; have := galerkinLiftBound_nonneg L 1 2 N
    have := ladyzhenskayaConst_nonneg L; positivity
  have hae := ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc
  have hCar : ODE.IsCaratheodoryLipschitzOn F 0 T (fun _ ↦ Lip) := by
    have h0v : IntegrableOn (fun t ↦ (F t 0).1) (Icc 0 T) volume :=
      (((lift01 L N).comp (LP L 0)).integrable_comp (int_of_sq hfm hfi)).congr
        (hae.mono fun t ht ↦ by
          dsimp only [F, rhs, galerkinRHS2D, f']
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; simp [clampBall2D_zero])
    let c0 (v : galerkinSubspace2D L N) : VF L 1 := lift01 L N (LP L 0 (-(ν : ℂ) •
      lap0CLM2D L (lift12 L N (GP L 1 N v.1)) - VC L hL (clampBall2D R (GP L 1 N v.1))
        (lift12 L N (clampBall2D R (GP L 1 N v.1))) - K (incl01 (GP L 1 N v.1))))
    refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hLip_nn,
      fun v ↦ Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 <|
        ((aestronglyMeasurable_const (b := c0 v)).add
          (((lift01 L N).comp (LP L 0)).continuous.comp_aestronglyMeasurable hfm)).congr
          (hae.mono fun t ht ↦ by
            dsimp only [Pi.add_apply, ContinuousLinearMap.comp_apply, F, c0, rhs, galerkinRHS2D, f']
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ← map_add, ← map_add]; congr 2; abel),
      ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 h0v.aestronglyMeasurable,
        h0v.hasFiniteIntegral⟩,
      Eventually.of_forall fun t v₁ v₂ ↦ galerkinRHS2D_lipschitz hL hR_pos.le K N f' t v₁.1 v₂.1⟩
  let u₀N : galerkinSubspace2D L N :=
    ⟨GP L 1 N u₀, galerkinProj2D_idem L 1 N u₀, isSolenoidal2D_galerkinProj2D L 1 N hu₀⟩
  let uS := hCar.forwardSol u₀N; have huS_c := hCar.continuousOn_forwardSol u₀N
  have huS_i := hCar.integrableOn_comp huS_c
  let u t := (uS t).1; let v t := lift12 L N (u t); let lv s := lap0CLM2D L (v s)
  let cu s := clampBall2D R (u s); let gN s := incl01 (rhs f s (u s))
  have hcont : ContinuousOn u (Icc 0 T) := continuous_subtype_val.comp_continuousOn huS_c
  have hv_cont : ContinuousOn v (Icc 0 T) := (lift12 L N).continuous.comp_continuousOn hcont
  let valCLM : galerkinSubspace2D L N →L[ℝ] VF L 1 :=
    (galerkinSubspace2D L N).subtype.mkContinuous 1 fun _ ↦ by rw [one_mul]; rfl
  have hint : IntegrableOn (fun s ↦ rhs f s (u s)) (Icc 0 T) volume :=
    (valCLM.integrable_comp huS_i).congr (hae.mono fun s hs ↦ by
      change rhs f' s (u s) = _; dsimp only [rhs, galerkinRHS2D, f']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h])
  have heq : ∀ t ∈ Icc 0 T, u t = GP L 1 N u₀ + ∫ s in (0 : ℝ)..t, rhs f s (u s) := fun t ht ↦ by
    have h1 := congrArg valCLM (hCar.forwardSol_eq_add_intervalIntegral u₀N t ht)
    rw [map_add, ← valCLM.intervalIntegral_comp_comm
      (ii_of_icc huS_i (left_mem_Icc.2 hT.le) ht ht.1)] at h1
    change u t = GP L 1 N u₀ + ∫ s in (0 : ℝ)..t, rhs f' s (u s) at h1
    rw [h1]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp only [rhs, galerkinRHS2D, f']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1, hs.2.trans ht.2⟩ h]
  have hu0 : u 0 = GP L 1 N u₀ := congrArg Subtype.val (hCar.forwardSol_initial u₀N)
  have hh2 (t : ℝ) : HasH2Reg2D (u t) ∧ toH2 (u t) = v t := by
    have hi : incl12 (v t) = u t := by
      rw [inclusionVec_galerkinLift2D, galerkinLift2D_same]; exact (uS t).2.1
    exact ⟨(hasH2Reg2D_iff _).2 ⟨v t, hi⟩, inclusionVec2D_injective (by norm_num : (1 : ℝ) ≤ 2)
      (by rw [inclusionVec_toH2 ((hasH2Reg2D_iff _).2 ⟨_, hi⟩), hi])⟩
  have hgN_eq s : gN s = GP L 0 N (LP L 0 (-(ν : ℂ) • lv s - VC L hL (cu s) (lift12 L N (cu s)) +
      (f s - K (incl01 (u s))))) := by
    dsimp only [gN, rhs, galerkinRHS2D, lv, cu, v]
    rw [inclusionVec_galerkinLift2D, galerkinLift2D_same, (uS s).2.1]
  have hgN_m := (incl01.integrable_comp hint).aestronglyMeasurable
  have hgN_sq : IntegrableOn (fun s ↦ ‖gN s‖ ^ 2) (Icc 0 T) volume := by
    let P := (GP L 0 N).comp (LP L 0)
    let A s := -(ν : ℂ) • lv s - VC L hL (cu s) (lift12 L N (cu s)) - K (incl01 (u s))
    have hcl_c := (continuous_clampBall2D R).comp_continuousOn hcont
    have hA_c : ContinuousOn A (Icc 0 T) :=
      (((lap0CLM2D L).continuous.comp_continuousOn hv_cont).const_smul (-(ν : ℂ))).sub
        ((continuous_vecConvect2D L hL).comp_continuousOn
          (hcl_c.prodMk ((lift12 L N).continuous.comp_continuousOn hcl_c))) |>.sub
        ((K.comp incl01).continuous.comp_continuousOn hcont)
    have hP x : ‖P x‖ ≤ ‖x‖ := (norm_galerkinProj2D_le L 0 N _).trans (norm_lerayProj2D_le L 0 x)
    have hPf := aem_sq_le P hP hfm hfi
    have hPA := aem_sq_le P hP (aem_cont hA_c) (sq_int_cont hA_c)
    exact (int_sq_sub hPA.1 hPA.2 hPf.1.neg (by simpa only [Pi.neg_apply, norm_neg] using hPf.2))
      |>.congr (Eventually.of_forall fun s ↦ by
        dsimp only [Pi.neg_apply]; rw [sub_neg_eq_add, hgN_eq s]; congr 2
        dsimp only [P, A, ContinuousLinearMap.comp_apply]; rw [← map_add, ← map_add]; congr 2; abel)
  have heq0 : ∀ t ∈ Icc 0 T, incl01 (u t) = incl01 (u 0) + ∫ s in (0 : ℝ)..t, gN s := fun t ht ↦ by
    have h1 := congrArg incl01 (heq t ht)
    rw [map_add, ← incl01.intervalIntegral_comp_comm
      (ii_of_icc hint (left_mem_Icc.2 hT.le) ht ht.1), ← hu0] at h1; exact h1
  have hlm_L2 := l2_energy_of_eq0 hT.le hcont hgN_m hgN_sq heq0
  have hlm_H1 := (lions_magenes_H1_2D (u := u) (g := gN) hT.le hcont
    (Eventually.of_forall fun t ↦ (hh2 t).1)
    ((aem_cont hv_cont).congr (Eventually.of_forall fun t ↦ (hh2 t).2.symm))
    ((sq_int_cont hv_cont).congr (Eventually.of_forall fun t ↦ by dsimp only; rw [(hh2 t).2]))
    hgN_m hgN_sq heq0).1
  have hL2_inner s : (⟪incl01 (u s), gN s⟫_ℂ).re = -ν * vecGradNormSq2D (u s) +
      (⟪incl01 (u s), f s - K (incl01 (u s))⟫_ℂ).re := by
    have hpu : GP L 0 N (incl01 (u s)) = incl01 (u s) := by
      rw [← inclusionVec_galerkinProj2D, (uS s).2.1]
    have hsol0 := (uS s).2.2.inclusionVec (by norm_num : (0 : ℝ) ≤ 1)
    have huv : incl12 (v s) = u s := by rw [← (hh2 s).2, inclusionVec_toH2 (hh2 s).1]
    obtain ⟨c, hc⟩ := convect_clamp_eq (hL := hL) R N (u s)
    have hconv0 : (⟪incl01 (u s), VC L hL (cu s) (lift12 L N (cu s))⟫_ℂ).re = 0 := by
      dsimp only [cu]; rw [hc, inner_smul_right, Complex.re_ofReal_mul, re_inner_comm,
        show incl01 (u s) = incl02 (v s) by rw [← huv, inclusionVec2D_comp],
        re_inner_vecConvect2D_self L hL (sol_real (uS s).2.2) (sol_div (uS s).2.2) (v s), mul_zero]
    rw [hgN_eq s, ← inner_galerkinProj2D_left, hpu, re_inner_comm,
      re_inner_lerayProj2D_eq L 0 _ (sol_mean hsol0) (sol_div hsol0), re_inner_comm,
      inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, re_inner_neg_nu_lap huv,
      hconv0, sub_zero]
  have hH1_inner s : (⟪lv s, gN s⟫_ℂ).re = -ν * ‖lv s‖ ^ 2 +
      (⟪lv s, f s - K (incl01 (u s))⟫_ℂ).re := by
    have hpl : GP L 0 N (lv s) = lv s := vecField2D_ext fun _ _ ↦ by
      simp only [galerkinProj2D_coeff, lv, ContinuousLinearMap.comp_apply, vecNegLaplacian2D_coeff,
        inclusionVec2D_apply, inclusion_coeff, v, galerkinLift2D_coeff]; split_ifs <;> simp
    have hvs := isSolenoidal2D_galerkinLift2D L 1 2 N (uS s).2.2
    obtain ⟨c, hc⟩ := convect_clamp_eq (hL := hL) R N (u s)
    have hconv0 : (⟪lv s, VC L hL (cu s) (lift12 L N (cu s))⟫_ℂ).re = 0 := by
      dsimp only [cu]; rw [hc, inner_smul_right, Complex.re_ofReal_mul, re_inner_comm]
      have huv : u s = incl12 (v s) := by rw [← (hh2 s).2, inclusionVec_toH2 (hh2 s).1]
      change c * c * (⟪VC L hL (u s) (v s), lv s⟫_ℂ).re = 0
      rw [huv]; dsimp only [lv, lap0CLM2D, ContinuousLinearMap.comp_apply]
      rw [re_inner_vecConvect2D_negLaplacian_eq_zero L hL (sol_real hvs) (sol_div hvs), mul_zero]
    have hvisc : (⟪lv s, -(ν : ℂ) • lv s⟫_ℂ).re = -ν * ‖lv s‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    have hlr : (⟪LP L 0 (-(ν : ℂ) • lv s - VC L hL (cu s) (lift12 L N (cu s)) +
          (f s - K (incl01 (u s)))), lv s⟫_ℂ).re = (⟪-(ν : ℂ) • lv s -
          VC L hL (cu s) (lift12 L N (cu s)) + (f s - K (incl01 (u s))), lv s⟫_ℂ).re :=
      re_inner_lerayProj2D_eq L 0 _ (isZeroMeanVec_vecNegLaplacian2D L 0 _)
        (isDivFreeCoeff_vecNegLaplacian2D L 0 ((sol_div hvs).inclusionVec _))
    rw [hgN_eq s, ← inner_galerkinProj2D_left, hpl, re_inner_comm, hlr, re_inner_comm,
      inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, hvisc, hconv0, sub_zero]
  have hL2_bd : ∀ t ∈ Icc 0 T, ‖incl01 (u t)‖ ^ 2 ≤ B₀ := gronwall_const (by positivity)
    (by positivity) ((incl01.continuous.comp_continuousOn hcont).norm.pow 2) fun t ht ↦ by
    have h0T := left_mem_Icc.2 hT.le; have he := hlm_L2 t ht; have hi_f := ii_of_icc hfi h0T ht ht.1
    have hi_u := (ii_of_icc (sq_int_clm incl01 hcont) h0T ht ht.1).const_mul (1 + 2 * ‖K‖)
    have hpt s (_ : s ∈ Icc 0 t) :
        2 * (⟪incl01 (u s), gN s⟫_ℂ).re ≤ ‖f s‖ ^ 2 + (1 + 2 * ‖K‖) * ‖incl01 (u s)‖ ^ 2 := by
      rw [hL2_inner s, inner_sub_right, Complex.sub_re]
      have := (le_abs_self _).trans (re_inner_le_mul (incl01 (u s)) (f s))
      have := re_inner_neg_K_le K (incl01 (u s))
      nlinarith [mul_nonneg hν.le (vecGradNormSq2D_nonneg (u s)),
        sq_nonneg (‖incl01 (u s)‖ - ‖f s‖)]
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((ii_of_icc (int_re_inner (aem_clm incl01 hcont) (sq_int_clm incl01 hcont) hgN_m hgN_sq)
        h0T ht ht.1).const_mul 2) (hi_f.add hi_u) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_f hi_u] at hmono
    have hu0_le : ‖incl01 (u 0)‖ ^ 2 ≤ ‖u₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (hu0 ▸ (norm_inclusionVec2D_le _ _).trans (norm_galerkinProj2D_le L 1 N u₀)) 2
    have hf_le := int_le_icc hfi (fun _ ↦ sq_nonneg _) ht; linarith
  have hH1_bd : ∀ t ∈ Icc 0 T,
      vecGradNormSq2D (u t) + ν * ∫ s in (0 : ℝ)..t, ‖lv s‖ ^ 2 ≤ B_grad := fun t ht ↦ by
    have h0T := left_mem_Icc.2 hT.le
    have he' : vecGradNormSq2D (u t) = vecGradNormSq2D (u 0) +
        2 * ∫ s in (0 : ℝ)..t, (⟪lv s, gN s⟫_ℂ).re := by
      rw [hlm_H1 t ht]; congr 2; exact intervalIntegral.integral_congr fun s _ ↦ by
        change (⟪lap0CLM2D L (toH2 (u s)), gN s⟫_ℂ).re = _; rw [(hh2 s).2]
    have hpt s (hs : s ∈ Icc 0 t) : 2 * (⟪lv s, gN s⟫_ℂ).re ≤
        -ν * ‖lv s‖ ^ 2 + (2 / ν) * ‖f s‖ ^ 2 + (2 / ν) * ‖K‖ ^ 2 * B₀ := by
      rw [hH1_inner s]
      have := (le_abs_self _).trans (re_inner_le_mul (lv s) (f s - K (incl01 (u s))))
      have := young_sq (a := ‖lv s‖) (b := ‖f s - K (incl01 (u s))‖) hν
      have hKsq : ‖K (incl01 (u s))‖ ^ 2 ≤ ‖K‖ ^ 2 * B₀ :=
        (pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2).trans <| by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hL2_bd s ⟨hs.1, hs.2.trans ht.2⟩) (sq_nonneg _)
      have := div_le_div_of_nonneg_right (show ‖f s - K (incl01 (u s))‖ ^ 2 ≤
        2 * ‖f s‖ ^ 2 + 2 * ‖K‖ ^ 2 * B₀ by linarith [sq_sub_le_two_sq (f s) (K (incl01 (u s)))])
        hν.le
      have : (2 * ‖f s‖ ^ 2 + 2 * ‖K‖ ^ 2 * B₀) / ν =
          (2 / ν) * ‖f s‖ ^ 2 + (2 / ν) * ‖K‖ ^ 2 * B₀ := by ring
      linarith
    have hi_lap := (ii_of_icc (sq_int_clm (lap0CLM2D L) hv_cont) h0T ht ht.1).const_mul (-ν)
    have hi_f := (ii_of_icc hfi h0T ht ht.1).const_mul (2 / ν)
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((ii_of_icc (int_re_inner (aem_clm (lap0CLM2D L) hv_cont) (sq_int_clm (lap0CLM2D L) hv_cont)
        hgN_m hgN_sq) h0T ht ht.1).const_mul 2) ((hi_lap.add hi_f).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi_lap.add hi_f) intervalIntegrable_const,
      intervalIntegral.integral_add hi_lap hi_f, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hmono
    have hgrad0 : vecGradNormSq2D (u 0) ≤ ‖u₀‖ ^ 2 := by
      have := norm_sq_h1_eq_l2_add_grad (u 0)
      have : ‖u 0‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hu0 ▸ norm_galerkinProj2D_le L 1 N u₀) 2
      linarith [sq_nonneg ‖incl01 (u 0)‖]
    have hf_le := int_le_icc hfi (fun _ ↦ sq_nonneg _) ht
    have ht_le : t * ((2 / ν) * ‖K‖ ^ 2 * B₀) ≤ (2 / ν) * ‖K‖ ^ 2 * B₀ * T := by
      rw [mul_comm t]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hν.le]
  have hlt : ∀ t ∈ Icc 0 T, ‖u t‖ < R := fun t ht ↦ by
    have hsq : ‖u t‖ ^ 2 ≤ B₀ + B_grad := by
      have := hL2_bd t ht; have := hH1_bd t ht
      have : 0 ≤ ν * ∫ s in (0 : ℝ)..t, ‖lv s‖ ^ 2 :=
        mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      linarith [norm_sq_h1_eq_l2_add_grad (u t)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_lt (by linarith)
  have hB2 : ∫ s in Icc 0 T, ‖v s‖ ^ 2 ≤ B₂ := by
    have hT_bd := hH1_bd T (right_mem_Icc.2 hT.le)
    rw [intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc (f := fun s ↦ ‖lv s‖ ^ 2)] at hT_bd
    have hlap_int : ∫ s in Icc 0 T, ‖lv s‖ ^ 2 ≤ B_grad / ν := by
      rw [le_div_iff₀ hν]; linarith [vecGradNormSq2D_nonneg (u T)]
    have hmono := integral_mono (sq_int_cont hv_cont)
      ((sq_int_clm (lap0CLM2D L) hv_cont).const_mul ((1 + (stokesLambdaOne2D L)⁻¹) ^ 2)) fun s ↦
        norm_sq_h2_le_of_isZeroMeanVec2D
          (sol_mean (isSolenoidal2D_galerkinLift2D L 1 2 N (uS s).2.2))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hlap_int (sq_nonneg _))
  have hrhs : ∀ t ∈ Icc 0 T, incl01 (rhs f t (u t)) =
      GP L 0 N (nsRHS2D L hL ν (fun s ↦ f s - K (incl01 (u s))) u t) := fun t ht ↦ by
    have hlap_lr : LP L 0 (-(ν : ℂ) • lv t) = -(ν : ℂ) • lv t := by
      rw [map_smul]; congr 1
      exact lerayProj2D_eq_self L 0 (isZeroMeanVec_vecNegLaplacian2D L 0 _)
        (isDivFreeCoeff_vecNegLaplacian2D L 0
          ((sol_div (isSolenoidal2D_galerkinLift2D L 1 2 N (uS t).2.2)).inclusionVec _))
    change gN t = _; rw [hgN_eq t]; dsimp only [cu]
    rw [clampBall2D_eq_self hR_pos (hlt t ht).le, nsRHS2D_def, (hh2 t).2]
    congr 1; rw [map_add, map_sub, hlap_lr]; rfl
  exact ⟨⟨u, hcont, hu0, heq, hint, fun t _ ↦ (uS t).2.1, fun t _ ↦ (uS t).2.2,
    fun t _ ↦ hh2 t, hrhs, hlt, hB2⟩⟩
private lemma GalerkinSol2D.nsRHS_sq {hL : ∀ j, 0 < L j} {ν T : ℝ} {K : VF L 0 →L[ℂ] VF L 0}
    {R B₂ : ℝ} {u₀ : VF L 1} {f : ℝ → VF L 0} {N : ℕ} (sN : GalerkinSol2D L hL ν T K R B₂ u₀ f N)
    (hfm : AEStronglyMeasurable f (μI T))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    AEStronglyMeasurable (nsRHS2D L hL ν (fun s ↦ f s - K (incl01 (sN.u s))) sN.u) (μI T) ∧
    IntegrableOn (fun s ↦ ‖nsRHS2D L hL ν (fun s ↦ f s - K (incl01 (sN.u s))) sN.u s‖ ^ 2)
      (Icc 0 T) volume := by
  have hfK := feedback_forcing_sq_int K hfm hfi (aem_cont sN.cont) ⟨R, fun s hs ↦ (sN.lt s hs).le⟩
  have hae := ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc
  exact nsRHS2D_sq_integrableOn hL (fun s hs ↦ (sN.lt s hs).le) (aem_cont sN.cont)
    ((aem_clm (lift12 L N) sN.cont).congr (hae.mono fun s hs ↦ (sN.h2 s hs).2.symm))
    ((sq_int_clm (lift12 L N) sN.cont).congr (hae.mono fun s hs ↦ by
      dsimp only; rw [(sN.h2 s hs).2])) hfK.1 hfK.2

private lemma galerkin_cauchy2D {hL : ∀ j, 0 < L j} {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (K : VF L 0 →L[ℂ] VF L 0) {R B₂ : ℝ} (hR : 0 < R) (hB₂ : 0 ≤ B₂) {u₀ : VF L 1}
    {f : ℝ → VF L 0} (hfm : AEStronglyMeasurable f (μI T))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (sol : ∀ N, GalerkinSol2D L hL ν T K R B₂ u₀ f N) :
    ∃ C_c ≥ 0, ∀ {N M : ℕ}, 1 ≤ N → N ≤ M → ∀ t ∈ Icc 0 T,
      ‖incl01 ((sol N).u t - (sol M).u t)‖ ^ 2 ≤ C_c / (N : ℝ) ^ 2 := by
  set M_f := ∫ s in Icc 0 T, ‖f s‖ ^ 2
  set B_R := 3 * (ν ^ 2 + (CL L * R) ^ 2) * B₂ + 6 * M_f + 6 * ‖K‖ ^ 2 * R ^ 2 * T
  set A_c := (maxLen L / Real.pi) ^ 2 * (‖u₀‖ ^ 2 + B₂ + B_R)
  set k_c := ν + 2 * ‖K‖ + CL L ^ 2 * R ^ 2 / ν
  have hMf_nn : 0 ≤ M_f := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hLpi : 0 ≤ maxLen L / Real.pi := div_nonneg (maxLen_nonneg L) Real.pi_pos.le
  have hAc_nn : 0 ≤ A_c := by dsimp only [A_c, B_R]; positivity
  refine ⟨A_c * Real.exp (k_c * T), by positivity, fun {N M} hN1 hNM ↦ ?_⟩
  let sN := sol N; let sM := sol M
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  set α : ℝ := (maxLen L / Real.pi) ^ 2 / (N : ℝ) ^ 2
  let fN s := f s - K (incl01 (sN.u s)); let fM s := f s - K (incl01 (sM.u s))
  let RN s := nsRHS2D L hL ν fN sN.u s; let RM s := nsRHS2D L hL ν fM sM.u s
  let w s := sN.u s - sM.u s; let w₀ s := incl01 (w s)
  let vN s := lift12 L N (sN.u s); let vM s := lift12 L M (sM.u s)
  let g s := GP L 0 N (RN s) - GP L 0 M (RM s)
  have hw_c : ContinuousOn w (Icc 0 T) := sN.cont.sub sM.cont
  have hw0_c : ContinuousOn w₀ (Icc 0 T) := incl01.continuous.comp_continuousOn hw_c
  have hvN_sq := sq_int_clm (lift12 L N) sN.cont; have hvM_sq := sq_int_clm (lift12 L M) sM.cont
  obtain ⟨hNm, hNi⟩ := sN.nsRHS_sq hfm hfi; obtain ⟨hMm, hMi⟩ := sM.nsRHS_sq hfm hfi
  have hPN := aem_sq_le (GP L 0 N) (norm_galerkinProj2D_le L 0 N) hNm hNi
  have hPM := aem_sq_le (GP L 0 M) (norm_galerkinProj2D_le L 0 M) hMm hMi
  have hg_m : AEStronglyMeasurable g (μI T) := hPN.1.sub hPM.1
  have hg_sq := int_sq_sub hPN.1 hPN.2 hPM.1 hPM.2
  have heq0 : ∀ t ∈ Icc 0 T, w₀ t = w₀ 0 + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    have h0T := left_mem_Icc.2 hT.le
    have h1 := congrArg incl01 (sN.eq t ht); have h2 := congrArg incl01 (sM.eq t ht)
    rw [map_add, ← incl01.intervalIntegral_comp_comm (ii_of_icc sN.int h0T ht ht.1)] at h1
    rw [map_add, ← incl01.intervalIntegral_comp_comm (ii_of_icc sM.int h0T ht ht.1)] at h2
    have heN : ∫ s in (0 : ℝ)..t, incl01 (galerkinRHS2D L hL ν K R N f s (sN.u s)) =
        ∫ s in (0 : ℝ)..t, GP L 0 N (RN s) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact sN.rhs s ⟨hs.1, hs.2.trans ht.2⟩
    have heM : ∫ s in (0 : ℝ)..t, incl01 (galerkinRHS2D L hL ν K R M f s (sM.u s)) =
        ∫ s in (0 : ℝ)..t, GP L 0 M (RM s) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact sM.rhs s ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [w₀, w, g]; rw [map_sub, map_sub, sN.init, sM.init, h1, h2, heN, heM,
      intervalIntegral.integral_sub (ii_of_icc (int_of_sq hPN.1 hPN.2) h0T ht ht.1)
        (ii_of_icc (int_of_sq hPM.1 hPM.2) h0T ht ht.1)]; abel
  have hlm_L2 := l2_energy_of_eq0 hT.le hw_c hg_m hg_sq heq0
  have hw0_bd : ‖w₀ 0‖ ^ 2 ≤ α * ‖u₀‖ ^ 2 := by
    have h1 : ‖w₀ 0‖ ^ 2 ≤ ‖incl01 (u₀ - GP L 1 N u₀)‖ ^ 2 := by
      have heq : w₀ 0 = -(GP L 0 M (incl01 u₀) - GP L 0 N (incl01 u₀)) :=
        vecField2D_ext fun _ _ ↦ by simp [w₀, w, sN.init, sM.init]
      rw [heq, norm_neg, map_sub, inclusionVec_galerkinProj2D]
      exact (norm_sq_galerkinProj2D_sub_le hNM (incl01 u₀)).2
    have h2 := norm_sub_galerkinProj2D_le_tail (by norm_num : (0 : ℝ) ≤ 1) hN1 u₀
    rw [show (maxLen L / Real.pi) ^ (1 - 0 : ℝ) * (N : ℝ) ^ (-(1 - 0 : ℝ)) * ‖u₀‖ =
        (maxLen L / Real.pi) * ‖u₀‖ / (N : ℝ) by
      rw [sub_zero, Real.rpow_one, Real.rpow_neg_one]; ring] at h2
    exact h1.trans ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by dsimp only [α]; ring))
  have hRN_int : ∫ s in Icc 0 T, ‖RN s‖ ^ 2 ≤ B_R := by
    have hc_i : IntegrableOn (fun _ : ℝ ↦ 6 * ‖K‖ ^ 2 * R ^ 2) (Icc 0 T) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hAB : IntegrableOn (fun x ↦ 3 * (ν ^ 2 + (CL L * R) ^ 2) * ‖vN x‖ ^ 2 +
        6 * ‖f x‖ ^ 2) (Icc 0 T) volume :=
      (hvN_sq.const_mul (3 * (ν ^ 2 + (CL L * R) ^ 2))).add (hfi.const_mul 6)
    have hdom := integral_mono_ae hNi (hAB.add hc_i)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        have hbd := nsRHS2D_norm_sq_le L hL ν fN sN.u s; rw [(sN.h2 s hs).2] at hbd
        have hconv := pow_le_pow_left₀ (norm_nonneg _) ((norm_vecConvect2D_le L hL (sN.u s)
          (vN s)).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sN.lt s hs).le
            (ladyzhenskayaConst_nonneg L)) (norm_nonneg _)) 2
        have hK := norm_K_incl01_sq_le K (sN.u s) (sN.lt s hs).le
        rw [mul_pow] at hconv; dsimp only [Pi.add_apply]
        linarith [sq_sub_le_two_sq (f s) (K (incl01 (sN.u s)))])
    change _ ≤ ∫ x in Icc 0 T, (3 * (ν ^ 2 + (CL L * R) ^ 2) * ‖vN x‖ ^ 2 +
      6 * ‖f x‖ ^ 2) + 6 * ‖K‖ ^ 2 * R ^ 2 at hdom
    rw [integral_add hAB hc_i, integral_add (hvN_sq.const_mul _) (hfi.const_mul 6),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hT.le, sub_zero] at hdom
    have h1 := mul_le_mul_of_nonneg_left sN.h2Int
      (show 0 ≤ 3 * (ν ^ 2 + (CL L * R) ^ 2) by positivity)
    dsimp only [B_R, M_f]; linarith
  have hgron : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ^ 2 ≤
      A_c / (N : ℝ) ^ 2 + ∫ s in (0 : ℝ)..t, k_c * ‖w₀ s‖ ^ 2 := fun t ht ↦ by
    have h0T := left_mem_Icc.2 hT.le; have he := hlm_L2 t ht
    have hpt (s : ℝ) (hs : s ∈ Icc 0 t) :
        2 * (⟪w₀ s, g s⟫_ℂ).re ≤ k_c * ‖w₀ s‖ ^ 2 + α * (‖vM s‖ ^ 2 + ‖RN s‖ ^ 2) := by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hpwM : GP L 0 M (w₀ s) = w₀ s := vecField2D_ext fun i k ↦ by
        have h1 := congrArg (fun a : VF L 1 ↦ (a i).coeff k) (sN.proj s hsT)
        have h2 := congrArg (fun a : VF L 1 ↦ (a i).coeff k) (sM.proj s hsT)
        simp only [w₀, w, inclusionVec2D_apply, inclusion_coeff, PiLp.sub_apply, sub_coeff,
          galerkinProj2D_coeff] at h1 h2 ⊢
        by_cases hkm : k ∈ modeBox 2 M
        · simp [hkm]
        · have hkn : k ∉ modeBox 2 N := fun h ↦ hkm (modeBox_mono hNM h)
          simp only [hkm, ↓reduceIte] at h2 ⊢; simp only [hkn, ↓reduceIte] at h1
          rw [← h1, ← h2]; ring
      have hsplit : g s = GP L 0 M (RN s - RM s) - (GP L 0 M (RN s) - GP L 0 N (RN s)) := by
        dsimp only [g]; rw [map_sub]; abel
      have hdiff_bd : 2 * (⟪w₀ s, RN s - RM s⟫_ℂ).re ≤ k_c * ‖w₀ s‖ ^ 2 := by
        have hws : IsSolenoidal2D (w s) := (sN.sol s hsT).sub (sM.sol s hsT)
        have hw0s : IsSolenoidal2D (w₀ s) := hws.inclusionVec _
        have h1 : RN s - RM s = -(ν : ℂ) • lap0CLM2D L (vN s - vM s) -
            LP L 0 (VC L hL (sN.u s) (vN s) - VC L hL (sM.u s) (vM s)) + LP L 0 (-K (w₀ s)) := by
          dsimp only [RN, RM, fN, fM]
          rw [nsRHS2D_def, nsRHS2D_def, (sN.h2 s hsT).2, (sM.h2 s hsT).2]
          have hf_sub : (f s - K (incl01 (sN.u s))) - (f s - K (incl01 (sM.u s))) = -K (w₀ s) := by
            dsimp only [w₀, w]; rw [map_sub, map_sub]; abel
          change (-(ν : ℂ) • lap0CLM2D L (vN s) - LP L 0 (VC L hL (sN.u s) (vN s)) +
              LP L 0 (f s - K (incl01 (sN.u s)))) - (-(ν : ℂ) • lap0CLM2D L (vM s) -
              LP L 0 (VC L hL (sM.u s) (vM s)) + LP L 0 (f s - K (incl01 (sM.u s)))) = _
          rw [← hf_sub]; simp only [map_sub, smul_sub]; abel
        have h12 : incl12 (vN s - vM s) = w s := by
          dsimp only [vN, vM, w]; rw [map_sub, ← (sN.h2 s hsT).2, ← (sM.h2 s hsT).2,
            inclusionVec_toH2 (sN.h2 s hsT).1, inclusionVec_toH2 (sM.h2 s hsT).1]
        have hconv : -(⟪w₀ s, LP L 0 (VC L hL (sN.u s) (vN s) - VC L hL (sM.u s) (vM s))⟫_ℂ).re =
            weakConvectForm2D L hL (w s) (w s) (sN.u s) := by
          rw [re_inner_comm, re_inner_lerayProj2D_eq L 0 _ (sol_mean hw0s) (sol_div hw0s),
            inner_sub_left, Complex.sub_re,
            ← weakConvectForm2D_eq_re_inner_vecConvect2D L hL (sol_div (sN.sol s hsT)) (vN s) (w s),
            ← weakConvectForm2D_eq_re_inner_vecConvect2D L hL (sol_div (sM.sol s hsT)) (vM s) (w s)]
          dsimp only [vN, vM]; rw [← (sN.h2 s hsT).2, ← (sM.h2 s hsT).2,
            inclusionVec_toH2 (sN.h2 s hsT).1, inclusionVec_toH2 (sM.h2 s hsT).1]
          have hsp : weakConvectForm2D L hL (sN.u s) (sN.u s) (w s) -
              weakConvectForm2D L hL (sM.u s) (sM.u s) (w s) =
              weakConvectForm2D L hL (w s) (sN.u s) (w s) +
                weakConvectForm2D L hL (sM.u s) (w s) (w s) := by
            dsimp only [w]; simp only [weakConvectForm2D_sub_left, weakConvectForm2D_sub_mid]; ring
          rw [hsp, weakConvectForm2D_self L hL (sol_real (sM.sol s hsT)) (sol_div (sM.sol s hsT)),
            add_zero]
          linarith [weakConvectForm2D_skew L hL (sol_real hws) (sol_div hws) (sN.u s) (w s)]
        have hK_term : (⟪w₀ s, LP L 0 (-K (w₀ s))⟫_ℂ).re ≤ ‖K‖ * ‖w₀ s‖ ^ 2 := by
          rw [re_inner_comm, re_inner_lerayProj2D_eq L 0 _ (sol_mean hw0s) (sol_div hw0s),
            re_inner_comm, inner_neg_right, Complex.neg_re]; exact re_inner_neg_K_le K (w₀ s)
        have hconv_bd : 2 * weakConvectForm2D L hL (w s) (w s) (sN.u s) ≤
            ν * (‖w₀ s‖ ^ 2 + vecGradNormSq2D (w s)) + (CL L ^ 2 * R ^ 2 / ν) * ‖w₀ s‖ ^ 2 := by
          have h1 := two_weakConvect_le (hL := hL) hν (w s) (sN.u s)
          have h2 : ‖sN.u s‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sN.lt s hsT).le 2
          have h3 : CL L ^ 2 * ‖sN.u s‖ ^ 2 / ν ≤ CL L ^ 2 * R ^ 2 / ν :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) hν.le
          nlinarith [sq_nonneg ‖w₀ s‖]
        rw [h1, inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re,
          re_inner_neg_nu_lap h12]
        have : k_c * ‖w₀ s‖ ^ 2 = ν * ‖w₀ s‖ ^ 2 + 2 * ‖K‖ * ‖w₀ s‖ ^ 2 +
            (CL L ^ 2 * R ^ 2 / ν) * ‖w₀ s‖ ^ 2 := by dsimp only [k_c]; ring
        linarith [mul_nonneg hν.le (vecGradNormSq2D_nonneg (w s))]
      have htail_eq : GP L 0 M (w₀ s) - GP L 0 N (w₀ s) = -incl02 (vM s - GP L 2 N (vM s)) := by
        rw [hpwM]; refine vecField2D_ext fun i k ↦ ?_
        have h1 := congrArg (fun a : VF L 1 ↦ (a i).coeff k) (sN.proj s hsT)
        have h2 := congrArg (fun a : VF L 1 ↦ (a i).coeff k) (sM.proj s hsT)
        simp only [w₀, w, vM, PiLp.sub_apply, PiLp.neg_apply, sub_coeff, neg_coeff,
          galerkinProj2D_coeff, inclusionVec2D_apply, inclusion_coeff,
          galerkinLift2D_coeff] at h1 h2 ⊢
        by_cases hk : k ∈ modeBox 2 N
        · simp only [hk, ↓reduceIte, sub_self, neg_zero]
        · simp only [hk, ↓reduceIte] at h1 ⊢; rw [← h1, h2]; ring
      have htail_bd : 2 * (-(⟪w₀ s, GP L 0 M (RN s) - GP L 0 N (RN s)⟫_ℂ).re) ≤
          α * (‖vM s‖ ^ 2 + ‖RN s‖ ^ 2) := by
        rw [inner_sub_right, ← inner_galerkinProj2D_left, ← inner_galerkinProj2D_left,
          ← inner_sub_left, htail_eq, inner_neg_left, Complex.neg_re, neg_neg]
        have htn := norm_sub_galerkinProj2D_le_tail (by norm_num : (0 : ℝ) ≤ 2) hN1 (vM s)
        rw [show (maxLen L / Real.pi) ^ (2 - 0 : ℝ) * (N : ℝ) ^ (-(2 - 0 : ℝ)) * ‖vM s‖ = α * ‖vM s‖
          by dsimp [α]; rw [sub_zero, Real.rpow_two, Real.rpow_neg hNp.le, Real.rpow_two]; ring]
          at htn
        have := ((le_abs_self _).trans (re_inner_le_mul _ (RN s))).trans
          (mul_le_mul_of_nonneg_right htn (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left (show 2 * (‖vM s‖ * ‖RN s‖) ≤ ‖vM s‖ ^ 2 + ‖RN s‖ ^ 2 by
          nlinarith [sq_nonneg (‖vM s‖ - ‖RN s‖)]) (show 0 ≤ α by positivity)
        linarith
      rw [hsplit, inner_sub_right, Complex.sub_re, ← inner_galerkinProj2D_left, hpwM]; linarith
    have hi_w := (ii_of_icc (sq_int_cont hw0_c) h0T ht ht.1).const_mul k_c
    have hi_rem := (ii_of_icc (hvM_sq.add hNi) h0T ht ht.1).const_mul α
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((ii_of_icc (int_re_inner (aem_cont hw0_c) (sq_int_cont hw0_c) hg_m hg_sq) h0T ht
        ht.1).const_mul 2) (hi_w.add hi_rem) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_w hi_rem] at hmono
    dsimp only [Pi.add_apply] at hmono
    have hrem : α * ∫ s in (0 : ℝ)..t, (‖vM s‖ ^ 2 + ‖RN s‖ ^ 2) ≤ α * (B₂ + B_R) := by
      have hi := int_le_icc (hvM_sq.add hNi) (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ht
      dsimp at hi; refine mul_le_mul_of_nonneg_left (hi.trans ?_) (by positivity)
      rw [integral_add hvM_sq hNi]; linarith [sM.h2Int, hRN_int]
    have hA : α * ‖u₀‖ ^ 2 + α * (B₂ + B_R) = A_c / (N : ℝ) ^ 2 := by dsimp only [A_c, α]; ring
    change ‖w₀ t‖ ^ 2 = ‖w₀ 0‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, (⟪w₀ s, g s⟫_ℂ).re at he
    change _ ≤ (∫ s in (0 : ℝ)..t, k_c * ‖w₀ s‖ ^ 2) +
      ∫ s in (0 : ℝ)..t, α * (‖vM s‖ ^ 2 + ‖RN s‖ ^ 2) at hmono
    rw [intervalIntegral.integral_const_mul α] at hmono; linarith
  exact fun t ht ↦ (gronwall_const (by positivity) (by dsimp only [k_c]; positivity)
    (hw0_c.norm.pow 2) hgron t ht).trans_eq (by ring)
private lemma norm_coeff_leray_convect_sub_le (hL : ∀ j, 0 < L j) {R : ℝ} (hR : 0 < R)
    {u₁ u₂ : VF L 1} {v₁ v₂ : VF L 2} (hu₁ : IsDivFreeCoeff2D u₁) (hu₂ : IsDivFreeCoeff2D u₂)
    (hv₁ : incl12 v₁ = u₁) (hv₂ : incl12 v₂ = u₂) (hn₁ : ‖u₁‖ ≤ R) (hn₂ : ‖u₂‖ ≤ R) (i : Fin 2)
    (k : Fin 2 → ℤ) :
    ‖((LP L 0 (VC L hL u₁ v₁)) i).coeff k - ((LP L 0 (VC L hL u₂ v₂)) i).coeff k‖ ≤
      4 * (boxVol L)⁻¹ * CL L * R * Real.sqrt (2 * R) * normWeight L 1 k *
        Real.sqrt ‖incl01 (u₁ - u₂)‖ := by
  let B u v := LP L 0 (VC L hL u v)
  have hpart (c : ℂ) (hc : ‖c‖ = 1) : |(boxVol L : ℝ) * (starRingEnd ℂ
        (((B u₁ v₁) i).coeff k - ((B u₂ v₂) i).coeff k) * c).re| ≤
      2 * CL L * R * Real.sqrt (2 * R) * normWeight L 1 k * Real.sqrt ‖incl01 (u₁ - u₂)‖ := by
    let φ : VF L 1 := c • vecBasis2D L 1 i k; let ψ : VF L 1 := LP L 1 φ
    have hinner_eq (w : VF L 0) : (⟪LP L 0 w, incl01 φ⟫_ℂ).re =
        boxVol L * (starRingEnd ℂ (((LP L 0 w) i).coeff k) * c).re := by
      have h1 := (hasSum_vec2D_inner (LP L 0 w) (incl01 φ)).unique <|
        hasSum_sum_of_ne_finset_zero (s := {k}) fun m hm ↦ by
          have h : m ≠ k := Finset.notMem_singleton.1 hm; fin_cases i <;> simp [φ, vecBasis2D, h]
      rw [Finset.sum_singleton] at h1
      rw [show ⟪LP L 0 w, incl01 φ⟫_ℂ =
          (boxVol L : ℂ) * (starRingEnd ℂ (((LP L 0 w) i).coeff k) * c) by
        rw [h1]; fin_cases i <;> simp [φ, vecBasis2D], Complex.re_ofReal_mul]
    have hweak (u : VF L 1) (v : VF L 2) (hd : IsDivFreeCoeff2D u) (hv : incl12 v = u) :
        (⟪B u v, incl01 φ⟫_ℂ).re = weakConvectForm2D L hL u u ψ := by
      dsimp only [B]; rw [inner_lerayProj2D_left, ← inclusionVec_lerayProj2D,
        ← weakConvectForm2D_eq_re_inner_vecConvect2D L hL hd v ψ, hv]
    have hdiff : boxVol L * (starRingEnd ℂ (((B u₁ v₁) i).coeff k - ((B u₂ v₂) i).coeff k) * c).re =
        weakConvectForm2D L hL (u₁ - u₂) u₁ ψ + weakConvectForm2D L hL u₂ (u₁ - u₂) ψ := by
      have hsub := hinner_eq (VC L hL u₁ v₁); have hsub2 := hinner_eq (VC L hL u₂ v₂)
      change (⟪B u₁ v₁, incl01 φ⟫_ℂ).re = _ at hsub; change (⟪B u₂ v₂, incl01 φ⟫_ℂ).re = _ at hsub2
      rw [hweak u₁ v₁ hu₁ hv₁] at hsub; rw [hweak u₂ v₂ hu₂ hv₂] at hsub2
      rw [map_sub, sub_mul, Complex.sub_re, mul_sub, ← hsub, ← hsub2]
      simp only [weakConvectForm2D_sub_left, weakConvectForm2D_sub_mid]; ring
    have hψ_norm : ‖ψ‖ ≤ normWeight L 1 k := (norm_lerayProj2D_le L 1 φ).trans <| by
      rw [norm_smul, hc, one_mul]
      exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (normWeight_nonneg L 1 k) two_ne_zero).1 <| by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        fin_cases i <;> simp [vecBasis2D, norm_single])
    have hsq_u (u : VF L 1) (hu : ‖u‖ ≤ R) : Real.sqrt (‖incl01 u‖ * ‖u‖) ≤ R :=
      (Real.sqrt_le_sqrt (mul_le_mul ((norm_inclusionVec2D_le _ u).trans hu) hu
        (norm_nonneg u) hR.le)).trans_eq (by rw [← sq, Real.sqrt_sq hR.le])
    have hsq_d : Real.sqrt (‖incl01 (u₁ - u₂)‖ * ‖u₁ - u₂‖) ≤
        Real.sqrt (2 * R) * Real.sqrt ‖incl01 (u₁ - u₂)‖ := by
      rw [Real.sqrt_mul (norm_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ((norm_sub_le u₁ u₂).trans (by linarith))) (Real.sqrt_nonneg _)
    have hCL := ladyzhenskayaConst_nonneg L
    have hb1 := (abs_weakConvectForm2D_le L hL (u₁ - u₂) u₁ ψ).trans <|
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq_d hCL) (hsq_u u₁ hn₁)
        (Real.sqrt_nonneg _) (by positivity)) hψ_norm (norm_nonneg ψ) (by positivity)
    have hb2 := (abs_weakConvectForm2D_le L hL u₂ (u₁ - u₂) ψ).trans <|
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsq_u u₂ hn₂) hCL) hsq_d
        (Real.sqrt_nonneg _) (by positivity)) hψ_norm (norm_nonneg ψ) (by positivity)
    rw [hdiff]; exact (abs_add_le _ _).trans (by linarith)
  set z : ℂ := ((B u₁ v₁) i).coeff k - ((B u₂ v₂) i).coeff k
  have hre := hpart 1 (by simp); have him := hpart Complex.I (by simp)
  simp only [mul_one, Complex.conj_re, Complex.mul_I_re, Complex.conj_im, neg_neg] at hre him
  have hbv := boxVol_pos L; rw [abs_mul, abs_of_pos hbv] at hre him
  linarith [Complex.norm_le_abs_re_add_abs_im z, (le_inv_mul_iff₀ hbv).2 hre,
    (le_inv_mul_iff₀ hbv).2 him]
private lemma galerkin_limit2D {hL : ∀ j, 0 < L j} {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (K : VF L 0 →L[ℂ] VF L 0) {R B₂ C_c : ℝ} (hR : 0 < R) (hCc : 0 ≤ C_c) {u₀ : VF L 1}
    {f : ℝ → VF L 0} (hfm : AEStronglyMeasurable f (μI T))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (sol : ∀ N, GalerkinSol2D L hL ν T K R B₂ u₀ f N)
    (hcauchy : ∀ {N M : ℕ}, 1 ≤ N → N ≤ M → ∀ t ∈ Icc 0 T,
      ‖incl01 ((sol N).u t - (sol M).u t)‖ ^ 2 ≤ C_c / (N : ℝ) ^ 2) :
    ∃ u : ℝ → VF L 1, StrongNSSol2D L hL ν T u₀ (fun t ↦ f t - K (incl01 (u t))) u := by
  let vN (N : ℕ) (s : ℝ) := lift12 L N ((sol N).u s); let c0 := vecCoeffCLM2D L 0
  let c1 := vecCoeffCLM2D L 1
  have hu_ex {t : ℝ} (ht : t ∈ Icc 0 T) : ∃ v : VF L 1,
      Tendsto (fun N ↦ incl01 ((sol N).u t)) atTop (𝓝 (incl01 v)) ∧ ‖v‖ ≤ R := by
    have hcs : CauchySeq (fun N ↦ incl01 ((sol N).u t)) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C_c / ε)
      refine ⟨max 1 N₀, fun m hm n hn ↦ ?_⟩
      have hbd {a b : ℕ} (hab : a ≤ b) (ha : max 1 N₀ ≤ a) :
          ‖incl01 ((sol a).u t) - incl01 ((sol b).u t)‖ < ε := by
        have ha1 : 1 ≤ a := (le_max_left 1 N₀).trans ha
        have hap : (0 : ℝ) < a := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ha1)
        rw [← map_sub]; refine lt_of_pow_lt_pow_left₀ 2 hε.le <| (hcauchy ha1 hab t ht).trans_lt ?_
        have h1 := (div_lt_iff₀ hε).1 (hN₀.trans_le (Nat.cast_le.2 ((le_max_right 1 N₀).trans ha)))
        have h2 := pow_lt_pow_left₀ (by linarith : Real.sqrt C_c < ε * (a : ℝ))
          (Real.sqrt_nonneg C_c) two_ne_zero
        rw [Real.sq_sqrt hCc, mul_pow] at h2; rwa [div_lt_iff₀ (sq_pos_of_pos hap)]
      rw [dist_eq_norm]
      exact (le_total m n).elim (fun h ↦ hbd h hm) (fun h ↦ by rw [norm_sub_rev]; exact hbd h hn)
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcs
    have hwc (i : Fin 2) (k : Fin 2 → ℤ) :
        Tendsto (fun N ↦ (((sol N).u t) i).coeff k) atTop (𝓝 ((w i).coeff k)) := by
      simpa only [Function.comp_def, c0, vecCoeffCLM2D_apply, inclusionVec2D_apply, inclusion_coeff]
        using ((c0 i k).continuous.tendsto w).comp hw
    obtain ⟨v, hv, hvn⟩ := exists_vecField2D_of_box_bound (by norm_num : (0 : ℝ) ≤ 1) w (B := R ^ 2)
      fun M ↦ le_of_tendsto (tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
        (((hwc 0 k).norm.pow 2).add ((hwc 1 k).norm.pow 2))) (Eventually.of_forall fun N ↦ by
          rw [← norm_sq_galerkinProj2D 1 M ((sol N).u t)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_galerkinProj2D_le L 1 M _).trans ((sol N).lt t ht).le) 2)
    exact ⟨v, hv.symm ▸ hw, le_of_pow_le_pow_left₀ two_ne_zero hR.le hvn⟩
  let u (t : ℝ) : VF L 1 := if ht : t ∈ Icc 0 T then (hu_ex ht).choose else 0
  have hu_lim {t : ℝ} (ht : t ∈ Icc 0 T) :
      Tendsto (fun N ↦ incl01 ((sol N).u t)) atTop (𝓝 (incl01 (u t))) := by
    simp only [u, ht, ↓reduceDIte]; exact (hu_ex ht).choose_spec.1
  have hu_norm {t : ℝ} (ht : t ∈ Icc 0 T) : ‖u t‖ ≤ R := by
    simp only [u, ht, ↓reduceDIte]; exact (hu_ex ht).choose_spec.2
  have hu_rate {N : ℕ} (hN1 : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖incl01 ((sol N).u t - u t)‖ ^ 2 ≤ C_c / (N : ℝ) ^ 2 := by
    rw [map_sub]
    exact le_of_tendsto ((tendsto_const_nhds.sub (hu_lim ht)).norm.pow 2)
      (eventually_atTop.2 ⟨N, fun M hNM ↦ by rw [← map_sub]; exact hcauchy hN1 hNM t ht⟩)
  have hu_coeff {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 2) (k : Fin 2 → ℤ) :
      Tendsto (fun N ↦ (((sol N).u t) i).coeff k) atTop (𝓝 (((u t) i).coeff k)) := by
    simpa only [Function.comp_def, c0, vecCoeffCLM2D_apply, inclusionVec2D_apply, inclusion_coeff]
      using ((c0 i k).continuous.tendsto (incl01 (u t))).comp (hu_lim ht)
  have hu_zero : u 0 = u₀ := vecField2D_ext fun i k ↦ tendsto_nhds_unique
    (hu_coeff (left_mem_Icc.2 hT.le) i k) (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨2 * max (k 0).natAbs (k 1).natAbs, fun N hN ↦ by
        dsimp only; rw [(sol N).init, galerkinProj2D_coeff,
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_modeBox_of_le k hN) h]⟩))
  have hu_sol (t : ℝ) (ht : t ∈ Icc 0 T) : IsSolenoidal2D (u t) := (isSolenoidal2D_iff _).2
    ⟨(isRealVec2D_iff _).2 fun i k ↦ tendsto_nhds_unique (hu_coeff ht i (-k))
        (((Complex.conjCLE.continuous.tendsto _).comp (hu_coeff ht i k)).congr fun N ↦
          ((isRealVec2D_iff _).1 (sol_real ((sol N).sol t ht)) i k).symm),
      (isZeroMeanVec2D_iff _).2 ⟨tendsto_nhds_unique (hu_coeff ht 0 0) (tendsto_const_nhds.congr
        fun N ↦ ((isZeroMeanVec2D_iff _).1 (sol_mean ((sol N).sol t ht))).1.symm),
        tendsto_nhds_unique (hu_coeff ht 1 0) (tendsto_const_nhds.congr fun N ↦
          ((isZeroMeanVec2D_iff _).1 (sol_mean ((sol N).sol t ht))).2.symm)⟩,
      (isDivFreeCoeff2D_iff _).2 fun k ↦ tendsto_nhds_unique
        ((tendsto_const_nhds.mul (hu_coeff ht 0 k)).add (tendsto_const_nhds.mul (hu_coeff ht 1 k)))
        (tendsto_const_nhds.congr fun N ↦
          ((isDivFreeCoeff2D_iff _).1 (sol_div ((sol N).sol t ht)) k).symm)⟩
  have hu_meas : AEStronglyMeasurable u (μI T) :=
    aestronglyMeasurable_of_vecCoeff2D fun i k ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (aem_clm (c1 i k) (sol N).cont).congr
        (Eventually.of_forall fun _ ↦ vecCoeffCLM2D_apply 1 i k _))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hu_coeff hs i k)
  let SK (M : ℕ) (s : ℝ) : ℝ := ∑ k ∈ modeBox 2 M,
    boxVol L * (1 + freqSq L k) ^ (2 : ℝ) * (‖((u s) 0).coeff k‖ ^ 2 + ‖((u s) 1).coeff k‖ ^ 2)
  have hSK_meas (M : ℕ) : AEStronglyMeasurable (SK M) (μI T) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (((((c1 0 k).continuous.comp_aestronglyMeasurable hu_meas).norm.pow 2).add
        (((c1 1 k).continuous.comp_aestronglyMeasurable hu_meas).norm.pow 2)).const_mul
          (boxVol L * (1 + freqSq L k) ^ (2 : ℝ))).congr
        (Eventually.of_forall fun _ ↦ by simp [c1, vecCoeffCLM2D_apply])
  have hlint_le : (∫⁻ s in Icc 0 T, ⨆ M, ENNReal.ofReal (SK M s)) ≤ ENNReal.ofReal B₂ := by
    rw [lintegral_iSup' (fun M ↦ (hSK_meas M).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun s _ _ hNM ↦ ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum_of_subset_of_nonneg (modeBox_mono hNM) fun k _ _ ↦ mul_nonneg
          (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) 2))
          (by positivity)))]
    refine iSup_le fun M ↦ ?_
    have hgM_lim : ∀ᵐ s ∂μI T, ENNReal.ofReal (SK M s) =
        liminf (fun N ↦ ENNReal.ofReal (‖GP L 2 M (vN N s)‖ ^ 2)) atTop :=
      (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((ENNReal.continuous_ofReal.tendsto _).comp <|
          (tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
            (((hu_coeff hs 0 k).norm.pow 2).add ((hu_coeff hs 1 k).norm.pow 2))).congr fun N ↦ by
              have hci (i : Fin 2) (k : Fin 2 → ℤ) :
                  ((vN N s) i).coeff k = (((sol N).u s) i).coeff k := by
                have h1 := congrArg (fun a : VF L 1 ↦ (a i).coeff k) ((sol N).proj s hs)
                simp only [vN, galerkinLift2D_coeff, galerkinProj2D_coeff] at h1 ⊢; exact h1
              rw [norm_sq_galerkinProj2D]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [hci 0 k, hci 1 k]).liminf_eq.symm
    rw [lintegral_congr_ae hgM_lim]
    refine (lintegral_liminf_le' fun N ↦ (aem_clm ((GP L 2 M).comp (lift12 L N))
      (sol N).cont |>.norm.pow 2).aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun N ↦ ?_).frequently)
    refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_galerkinProj2D_le L 2 M (vN N s)) 2)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (sq_int_clm (lift12 L N) (sol N).cont)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sol N).h2Int
  have hu_h2 : ∀ᵐ s ∂μI T, HasH2Reg2D (u s) := by
    have hfin := ae_lt_top' (AEMeasurable.iSup fun M ↦ (hSK_meas M).aemeasurable.ennreal_ofReal)
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_restrict_mem measurableSet_Icc, hfin] with s _ hlt_s
    obtain ⟨v, hv, _⟩ := exists_vecField2D_of_box_bound (w := incl01 (u s))
      (by norm_num : (0 : ℝ) ≤ 2) (B := (⨆ M, ENNReal.ofReal (SK M s)).toReal) fun M ↦ by
        simpa only [SK, inclusionVec2D_apply, inclusion_coeff] using (ENNReal.ofReal_le_ofReal_iff
          ENNReal.toReal_nonneg).1 ((le_iSup (fun M' ↦ ENNReal.ofReal (SK M' s)) M).trans_eq
            (ENNReal.ofReal_toReal hlt_s.ne).symm)
    exact (hasH2Reg2D_iff _).2
      ⟨v, inclusionVec2D_injective (by norm_num : (0 : ℝ) ≤ 1) (by rw [inclusionVec2D_comp, hv])⟩
  have hu_toH2_meas : AEStronglyMeasurable (fun s ↦ toH2 (u s)) (μI T) :=
    aestronglyMeasurable_of_vecCoeff2D fun i k ↦
      (((c1 i k).continuous.comp_aestronglyMeasurable hu_meas).congr
        (Eventually.of_forall fun _ ↦ vecCoeffCLM2D_apply 1 i k _)).congr
        (hu_h2.mono fun _ h ↦ (toH2_coeff h i k).symm)
  have hu_toH2_int : IntegrableOn (fun s ↦ ‖toH2 (u s)‖ ^ 2) (Icc 0 T) volume :=
    ⟨hu_toH2_meas.norm.pow 2, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _),
        lintegral_congr_ae (hu_h2.mono fun s hreg ↦ by
          have hSK_eq (M : ℕ) : SK M s = ‖GP L 2 M (toH2 (u s))‖ ^ 2 := by
            rw [norm_sq_galerkinProj2D]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [toH2_coeff hreg 0 k, toH2_coeff hreg 1 k]
          exact le_antisymm (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
              ((tendsto_galerkinProj2D L 2 (toH2 (u s))).norm.pow 2))
              (Eventually.of_forall fun M ↦ by
                dsimp only [Function.comp_apply]; rw [← hSK_eq M]
                exact le_iSup (fun M' ↦ ENNReal.ofReal (SK M' s)) M))
            (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (by
              rw [hSK_eq M]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj2D_le L 2 M _) 2)))]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  let f_u (s : ℝ) := f s - K (incl01 (u s))
  let RN (N : ℕ) (s : ℝ) := nsRHS2D L hL ν (fun r ↦ f r - K (incl01 ((sol N).u r))) (sol N).u s
  let RU (s : ℝ) := nsRHS2D L hL ν f_u u s
  have hfu := feedback_forcing_sq_int K hfm hfi hu_meas ⟨R, fun _ ht ↦ hu_norm ht⟩
  obtain ⟨hgm, hgi⟩ := nsRHS2D_sq_integrableOn hL (fun _ ht ↦ hu_norm ht) hu_meas hu_toH2_meas
    hu_toH2_int hfu.1 hfu.2
  have hmode_eq : ∀ i k, ∀ t ∈ Icc 0 T,
      ((u t) i).coeff k = (u₀ i).coeff k + ∫ s in (0 : ℝ)..t, ((RU s) i).coeff k := by
    intro i k t ht; set K₀ := max 1 (2 * max (k 0).natAbs (k 1).natAbs)
    have hcoeff_eq {N : ℕ} (hN : K₀ ≤ N) :
        (((sol N).u t) i).coeff k = (u₀ i).coeff k + ∫ s in (0 : ℝ)..t, ((RN N s) i).coeff k := by
      have hkN : k ∈ modeBox 2 N := mem_modeBox_of_le k ((le_max_right 1 _).trans hN)
      have h1 := congrArg (c1 i k) ((sol N).eq t ht)
      rw [map_add, ← (c1 i k).intervalIntegral_comp_comm
        (ii_of_icc (sol N).int (left_mem_Icc.2 hT.le) ht ht.1)] at h1
      simp only [c1, vecCoeffCLM2D_apply, galerkinProj2D_coeff,
        ite_eq_left_iff.mpr fun h ↦ absurd hkN h] at h1
      rw [h1]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        have h2 := congrArg (fun a : VF L 0 ↦ (a i).coeff k) ((sol N).rhs s ⟨hs.1, hs.2.trans ht.2⟩)
        simpa only [inclusionVec2D_apply, inclusion_coeff, galerkinProj2D_coeff,
          ite_eq_left_iff.mpr fun h ↦ absurd hkN h] using h2
    have hRHS_lim : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, ((RN N s) i).coeff k) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ((RU s) i).coeff k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set w0 := normWeight L 0 k; have hw0 := normWeight_pos L 0 k
      set C_m : ℝ := 4 * (boxVol L)⁻¹ * CL L * R * Real.sqrt (2 * R) * normWeight L 1 k
      have hCm : 0 ≤ C_m := by
        have := boxVol_pos L; have := ladyzhenskayaConst_nonneg L
        have := normWeight_nonneg L 1 k; positivity
      let δ (N : ℕ) : ℝ := Real.sqrt C_c / (N : ℝ)
      let εN (N : ℕ) : ℝ := (ν * freqSq L k + ‖K‖) * w0⁻¹ * δ N + C_m * Real.sqrt (δ N)
      have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hε_lim : Tendsto (fun N ↦ εN N * T) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, add_zero, zero_mul] using
          ((hδ0.const_mul _).add
            (((Real.continuous_sqrt.tendsto 0).comp hδ0).const_mul C_m)).mul_const T
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.2 ⟨1, fun N hN1 ↦ ?_⟩) hε_lim
      have hNp : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
      obtain ⟨hgmN, hgiN⟩ := (sol N).nsRHS_sq hfm hfi
      have hgi' {G : ℝ → VF L 0} (hm : AEStronglyMeasurable G (μI T))
          (hi : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Icc 0 T) volume) :
          IntegrableOn (fun s ↦ ((G s) i).coeff k) (Icc 0 T) volume :=
        ((c0 i k).integrable_comp (int_of_sq hm hi)).congr
          (Eventually.of_forall fun _ ↦ vecCoeffCLM2D_apply 0 i k _)
      have hgiN' := hgi' hgmN hgiN; have hgiU' := hgi' hgm hgi
      rw [← intervalIntegral.integral_sub (ii_of_icc hgiN' (left_mem_Icc.2 hT.le) ht ht.1)
        (ii_of_icc hgiU' (left_mem_Icc.2 hT.le) ht ht.1)]
      have hdom : ∀ᵐ s ∂μI T, ‖((RN N s) i).coeff k - ((RU s) i).coeff k‖ ≤ εN N := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_h2] with s hs hreg
        let uN := (sol N).u s; let us := u s
        have hrt : ‖incl01 (uN - us)‖ ≤ δ N := by
          have h1 := Real.le_sqrt_of_sq_le (hu_rate hN1 hs)
          rwa [Real.sqrt_div hCc, Real.sqrt_sq hNp.le] at h1
        have hlin : ‖-(ν : ℂ) * (freqSq L k : ℂ) * ((uN i).coeff k - (us i).coeff k)‖ ≤
            ν * freqSq L k * w0⁻¹ * δ N := by
          have hcf : ‖(uN i).coeff k - (us i).coeff k‖ ≤ w0⁻¹ * ‖incl01 (uN - us)‖ := by
            simpa only [inclusionVec2D_apply, inclusion_coeff, PiLp.sub_apply, sub_coeff] using
              norm_vecCoeff2D_div 0 i k (incl01 (uN - us))
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hν.le, Real.norm_of_nonneg (freqSq_nonneg L k),
            mul_assoc (ν * freqSq L k)]
          exact mul_le_mul_of_nonneg_left (hcf.trans (mul_le_mul_of_nonneg_left hrt
            (inv_nonneg.2 hw0.le))) (mul_nonneg hν.le (freqSq_nonneg L k))
        have hfb : ‖((LP L 0 (f s - K (incl01 uN))) i).coeff k -
              ((LP L 0 (f_u s)) i).coeff k‖ ≤ ‖K‖ * w0⁻¹ * δ N := by
          have hsub : LP L 0 (f s - K (incl01 uN)) - LP L 0 (f_u s) =
              -LP L 0 (K (incl01 (uN - us))) := by
            dsimp only [f_u]; rw [← map_sub, ← map_neg]; congr 1; rw [map_sub, map_sub]; abel
          rw [← sub_coeff, ← PiLp.sub_apply, hsub, PiLp.neg_apply, neg_coeff, norm_neg]
          refine (norm_vecCoeff2D_div 0 i k _).trans ?_
          have h1 := (norm_lerayProj2D_le L 0 _).trans ((K.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hrt (norm_nonneg K)))
          linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hw0.le)]
        have hconv : ‖((LP L 0 (VC L hL uN (vN N s))) i).coeff k -
              ((LP L 0 (VC L hL us (toH2 us))) i).coeff k‖ ≤ C_m * Real.sqrt (δ N) :=
          (norm_coeff_leray_convect_sub_le hL hR (sol_div ((sol N).sol s hs))
            (sol_div (hu_sol s hs)) (by dsimp only [vN]; rw [← ((sol N).h2 s hs).2,
              inclusionVec_toH2 ((sol N).h2 s hs).1]) (inclusionVec_toH2 hreg)
            ((sol N).lt s hs).le (hu_norm hs) i k).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrt) hCm)
        have hns_eq : ((RN N s) i).coeff k - ((RU s) i).coeff k =
            -(ν : ℂ) * (freqSq L k : ℂ) * ((uN i).coeff k - (us i).coeff k) -
              (((LP L 0 (VC L hL uN (vN N s))) i).coeff k -
                ((LP L 0 (VC L hL us (toH2 us))) i).coeff k) +
              (((LP L 0 (f s - K (incl01 uN))) i).coeff k - ((LP L 0 (f_u s)) i).coeff k) := by
          have hv_c : ((vN N s) i).coeff k = (uN i).coeff k := by
            dsimp only [vN]; rw [← ((sol N).h2 s hs).2, toH2_coeff ((sol N).h2 s hs).1]
          dsimp only [RN, RU]; simp only [nsRHS2D_def, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, add_coeff, sub_coeff, smul_coeff, vecNegLaplacian2D_coeff,
            inclusionVec2D_apply, inclusion_coeff, toH2_coeff hreg, ((sol N).h2 s hs).2]
          change -↑ν * (↑(freqSq L k) * ((vN N s) i).coeff k) - _ + _ - _ = _; rw [hv_c]; ring
        rw [hns_eq]; dsimp only [εN]; linarith [(norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hlin hconv)) hfb)]
      have hm := integral_mono_ae (hgiN'.sub hgiU').norm
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := εN N)) hdom
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT.le, sub_zero,
        mul_comm T] at hm
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
        (int_le_icc (hgiN'.sub hgiU').norm (fun _ ↦ norm_nonneg _) ht).trans hm
    exact tendsto_nhds_unique (hu_coeff ht i k) ((tendsto_const_nhds.add hRHS_lim).congr'
      (eventually_atTop.2 ⟨K₀, fun N hN ↦ (hcoeff_eq hN).symm⟩))
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    lions_magenes_H1_continuousOn_2D hT.le (fun _ ht ↦ hu_norm ht) hu_h2 hu_toH2_meas hu_toH2_int
      hgm hgi (fun i k t ht ↦ by rw [hu_zero]; exact hmode_eq i k t ht)
  refine ⟨u, (strongNSSol2D_iff ..).2 ⟨hT.le, hu_zero, hu_sol, hu_cont, hu_h2, hu_toH2_meas,
    hu_toH2_int, fun t ht ↦ vecField2D_ext fun i k ↦ ?_⟩⟩
  have hcomm := (c0 i k).intervalIntegral_comp_comm
    (ii_of_icc (int_of_sq hgm hgi) (left_mem_Icc.2 hT.le) ht ht.1)
  simp only [c0, vecCoeffCLM2D_apply] at hcomm
  simpa only [PiLp.add_apply, add_coeff, inclusionVec2D_apply, inclusion_coeff, RU, f_u,
    hcomm] using hmode_eq i k t ht

/-- **Global 2D Strong `H¹` Existence with Bounded Real-Preserving Linear Feedback**: for every
rectangular periodic box `Ω = ∏ (0, L_j)`, viscosity `ν > 0`, arbitrary horizon `T ≥ 0`, bounded
real-preserving linear feedback `K : L² →L[ℂ] L²`, solenoidal initial datum `u₀ ∈ H¹(Ω)²`, and
real-valued forcing `f ∈ L²(0, T; L²(Ω)²)`, there exists a strong `H¹` solution `u` on `[0, T]`
solving `u' = -ν (-Δ u) - ℙ((u · ∇) u) + ℙ(f - K u)` with `u(0) = u₀`. -/
theorem exists_strongNSSol2D_feedback
    {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (K : PeriodicVecField2D L 0 →L[ℂ] PeriodicVecField2D L 0)
    (hK_real : ∀ v, IsRealVec2D v → IsRealVec2D (K v))
    {u₀ : PeriodicVecField2D L 1} (hu₀ : IsSolenoidal2D u₀)
    {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 1, StrongNSSol2D L hL ν T u₀
        (fun t ↦ f t - K (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t))) u := by
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨fun _ ↦ u₀, (strongNSSol2D_iff ..).2 ⟨le_rfl, rfl, fun _ _ ↦ hu₀, continuousOn_const,
      by simp, by simp, by simp [IntegrableOn], fun t ht ↦ ?_⟩⟩
    rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp
  · obtain ⟨R, hR, B₂, hB₂, hsol⟩ := galerkin_priori2D hL hν hTpos K hK_real hu₀ hf_real hfm hfi
    obtain ⟨C_c, hCc, hcauchy⟩ := galerkin_cauchy2D hν hTpos K hR hB₂ hfm hfi fun N ↦ (hsol N).some
    exact galerkin_limit2D hν hTpos K hR hCc hfm hfi (fun N ↦ (hsol N).some) hcauchy

/-- **Global 2D Strong `H¹` Existence**: for every rectangular periodic box `Ω = ∏ (0, L_j)`,
viscosity `ν > 0`, arbitrary horizon `T ≥ 0`, solenoidal initial datum `u₀ ∈ H¹(Ω)²`, and
real-valued forcing `f ∈ L²(0, T; L²(Ω)²)`, there exists a strong `H¹` 2D periodic Navier--Stokes
solution `u` on `[0, T]`. -/
theorem exists_strongNSSol2D
    {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : PeriodicVecField2D L 1} (hu₀ : IsSolenoidal2D u₀)
    {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 1, StrongNSSol2D L hL ν T u₀ f u := by
  obtain ⟨u, hu⟩ := exists_strongNSSol2D_feedback hL hν hT 0
    (fun _ _ ↦ isRealVec2D_zero) hu₀ hf_real hfm hfi
  exact ⟨u, by simpa only [zero_apply, sub_zero] using hu⟩

end GalerkinExistence

end PeriodicNavierStokes2D
