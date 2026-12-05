module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes.StrongSolution

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fourier Lions--Magenes Continuity, Energy Identities, and `L²` Uniqueness

Fourier-space Lions--Magenes continuity and energy identities for strong `H¹` solutions of 3D
incompressible periodic Navier--Stokes on `𝕋³ = (ℝ / 2πℤ)³`, together with the spectral
Navier--Stokes right-hand side `nsRHS`, exact `L²` and `H¹` energy-enstrophy balances, and `L²`
uniqueness on `[0, T]`.

## Main declarations

* `PeriodicNavierStokes.lions_magenes_H1`, `PeriodicNavierStokes.nsRHS`,
  `PeriodicNavierStokes.nsRHS_def`, `PeriodicNavierStokes.vecCoeff_nsRHS`,
  `PeriodicNavierStokes.nsRHS_norm_sq_le`, `PeriodicNavierStokes.nsRHS_sq_integrableOn`,
  `PeriodicNavierStokes.re_inner_u_nsRHS`, `PeriodicNavierStokes.re_inner_lap_nsRHS`.
* `PeriodicNavierStokes.StrongNSSol.l2_energy_eq`,
  `PeriodicNavierStokes.StrongNSSol.h1_energy_eq`.
* `PeriodicNavierStokes.re_inner_divFree_young`, `PeriodicNavierStokes.re_inner_nsRHS_diff`,
  `PeriodicNavierStokes.StrongNSSol.eqOn_of_same_data`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes

/-! ### 1. Fourier Lions--Magenes Continuity and Energy Identities -/

section LionsMagenes

private abbrev incl01 : VecSobolev 1 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev incl12 : VecSobolev 2 →L[ℂ] VecSobolev 1 := vecInclusion (by norm_num)

private abbrev incl02 : VecSobolev 2 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev lap0CLM : VecSobolev 2 →L[ℂ] VecSobolev 0 :=
  vecNegLaplacian.comp (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2))

private theorem norm_lap0_le (v : VecSobolev 2) : ‖lap0CLM v‖ ≤ ‖v‖ :=
  (norm_vecNegLaplacian_le _).trans_eq (norm_vecInclusion_of_eq (by norm_num) v)

private theorem aem_re_inner {s : ℝ} {μ : Measure ℝ} {a b : ℝ → VecSobolev s}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) μ :=
  (Complex.reCLM.continuous.comp continuous_inner).comp_aestronglyMeasurable (ha.prodMk hb)

private theorem re_inner_le_mul {s : ℝ} (a b : VecSobolev s) : |(⟪a, b⟫_ℂ).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem ii_of_icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {T s t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) : IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))

private theorem int_le_icc {g : ℝ → ℝ} {T t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (hnn : ∀ x, 0 ≤ g x) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in Icc 0 T, g s := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set hg (Eventually.of_forall hnn)
    (Eventually.of_forall fun _ h ↦ ⟨h.1.le, h.2.trans ht.2⟩)

private theorem aem_cont {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
  hg.aestronglyMeasurable measurableSet_Icc

private theorem aem_clm {r : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : VecSobolev r →L[ℂ] F) {u : ℝ → VecSobolev r} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    AEStronglyMeasurable (fun s ↦ L (u s)) (volume.restrict (Icc a b)) :=
  aem_cont (L.continuous.comp_continuousOn hu)

private theorem sq_int_clm {r s : ℝ} (L : VecSobolev r →L[ℂ] VecSobolev s) {u : ℝ → VecSobolev r}
    {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun t ↦ ‖L (u t)‖ ^ 2) (Icc a b) volume :=
  ((L.continuous.comp_continuousOn hu).norm.pow 2).integrableOn_Icc

private theorem aem_sq_le {r s : ℝ} (L : VecSobolev r →L[ℂ] VecSobolev s)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {u : ℝ → VecSobolev r} {S : Set ℝ}
    (hm : AEStronglyMeasurable u (volume.restrict S))
    (hi : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) S volume) :
    AEStronglyMeasurable (fun t ↦ L (u t)) (volume.restrict S) ∧
    IntegrableOn (fun t ↦ ‖L (u t)‖ ^ 2) S volume :=
  ⟨L.continuous.comp_aestronglyMeasurable hm, hi.mono'
    ((L.continuous.comp_aestronglyMeasurable hm).norm.pow 2) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2)⟩

private theorem int_mul_cont {k u : ℝ → ℝ} {a b : ℝ} (hk : IntegrableOn k (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) : IntegrableOn (fun s ↦ k s * u s) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono' (hk.aestronglyMeasurable.mul (aem_cont hu))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private theorem int_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) volume) : IntegrableOn g (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).add hi).mono' hm
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t‖ - 1)])

private theorem int_sq_sub {E : Type*} [NormedAddCommGroup E] {a b : ℝ → E} {S : Set ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) S)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) S) :
    IntegrableOn (fun t ↦ ‖a t - b t‖ ^ 2) S volume :=
  ((hai.const_mul 2).add (hbi.const_mul 2)).mono' ((ha.sub hb).norm.pow 2) <|
    Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a t) (b t)) 2
      nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]

private theorem ii_re_inner {s' T s t : ℝ} {a b : ℝ → VecSobolev s'} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hai : IntegrableOn (fun τ ↦ ‖a τ‖ ^ 2) (Icc 0 T) volume)
    (hb : AEStronglyMeasurable b (volume.restrict (Icc 0 T)))
    (hbi : IntegrableOn (fun τ ↦ ‖b τ‖ ^ 2) (Icc 0 T) volume) :
    IntervalIntegrable (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) volume s t := by
  have hsub := Icc_subset_Icc hs.1 ht.2; rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine ((hai.mono_set hsub).add (hbi.mono_set hsub)).mono'
    (aem_re_inner (ha.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hb.mono_measure (Measure.restrict_mono hsub le_rfl))) (Eventually.of_forall fun τ ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [re_inner_le_mul (a τ) (b τ), sq_nonneg (‖a τ‖ - ‖b τ‖)])

private theorem int_convectH1 {T M : ℝ} {u : ℝ → VecSobolev 1} {v : ℝ → VecSobolev 2}
    (hM : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) (hum : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hvm : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
    (hvi : IntegrableOn (fun τ ↦ ‖v τ‖ ^ 2) (Icc 0 T) volume) :
    IntegrableOn (fun τ ↦ ‖vecConvectH1 (u τ) (v τ)‖ ^ 2) (Icc 0 T) volume :=
  (hvi.const_mul ((3 * prodConst 1 * max M 0) ^ 2)).mono'
    ((continuous_vecConvectH1.comp_aestronglyMeasurable (hum.prodMk hvm)).norm.pow 2)
    ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
      simp only [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_vecConvectH1_le _ _).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hM τ hτ).trans (le_max_left M 0)) (mul_nonneg (by norm_num) (prodConst_nonneg 1)))
          (norm_nonneg _)) 2)

private theorem single_mode_norm_sq_sub {T : ℝ} (hT : 0 ≤ T) {c h : ℝ → ℂ}
    (hh : IntegrableOn h (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, c t = c 0 + ∫ τ in (0 : ℝ)..t, h τ) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖c t‖ ^ 2 - ‖c s‖ ^ 2 = 2 * ∫ τ in s..t, (starRingEnd ℂ (c τ) * h τ).re := by
  have hL (L : ℂ →L[ℝ] ℝ) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (L.integrable_comp hh)).2 fun t ht ↦ by
        simpa only [map_add, L.intervalIntegral_comp_comm
          (ii_of_icc hh (left_mem_Icc.2 hT) ht ht.1)] using congrArg L (heq t ht)
  have hre := hL Complex.reCLM; have him := hL Complex.imCLM
  let Φ : ℝ → ℝ := (fun r ↦ Complex.reCLM (c r)) * (fun r ↦ Complex.reCLM (c r)) +
    (fun r ↦ Complex.imCLM (c r)) * (fun r ↦ Complex.imCLM (c r))
  have hΦ (r : ℝ) : Φ r = ‖c r‖ ^ 2 := by
    simp [Φ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  intro s hs t ht hst
  have hΦ_st : AbsolutelyContinuousOnInterval Φ s t :=
    ((hre.1.mul hre.1).add (him.1.mul him.1)).mono
      (by rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc hs.1 ht.2)
  rw [← hΦ t, ← hΦ s, ← hΦ_st.integral_eq_sub_of_ae_hasDerivAt
    (V := fun τ ↦ 2 * (starRingEnd ℂ (c τ) * h τ).re) (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hre.2,
        (ae_restrict_iff' measurableSet_Icc).1 him.2] with τ hdre hdim hτ
      rw [uIoc_of_le hst] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
      exact (((hdre hτT).mul (hdre hτT)).add ((hdim hτT).mul (hdim hτT))).congr_deriv (by
        simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]; ring)), intervalIntegral.integral_const_mul]

private theorem re_inner_galerkinProj_eq (N : ℕ) (a g : VecSobolev 0) :
    (⟪galerkinProj N a, g⟫_ℂ).re = ∑ k ∈ fourierBox N, (2 * Real.pi) ^ 3 *
      ∑ i : Fin 3, (starRingEnd ℂ (vecCoeff a k i) * vecCoeff g k i).re := by
  have h := (Complex.reCLM.hasSum (hasSum_vecSobolev_inner (galerkinProj N a) g)).unique <|
    hasSum_sum_of_ne_finset_zero (s := fourierBox N) fun k hk ↦ by
      simp [show ¬ ∀ j : Fin 3, (k j).natAbs ≤ N from fun h ↦ hk (mem_fourierBox.2 h)]
  rw [Complex.reCLM_apply] at h; rw [h]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Real.rpow_zero, mul_one, Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.re_sum]
    simp [mem_fourierBox.1 hk]

private theorem galerkinProj_re_inner_H1 (N : ℕ) (v : VecSobolev 2) (g : VecSobolev 0) :
    (⟪galerkinProj N (incl02 v), g⟫_ℂ).re + (⟪galerkinProj N (lap0CLM v), g⟫_ℂ).re =
      ∑ k ∈ fourierBox N, (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) *
        ∑ i : Fin 3, (starRingEnd ℂ (vecCoeff v k i) * vecCoeff g k i).re := by
  rw [re_inner_galerkinProj_eq, re_inner_galerkinProj_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [vecInclusion_coeff, ContinuousLinearMap.comp_apply, vecCoeff_vecNegLaplacian,
    map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, ← Finset.mul_sum]; ring

private theorem box_norm_sq_sub {T M : ℝ} (hT : 0 ≤ T) {u : ℝ → VecSobolev 1}
    {g : ℝ → VecSobolev 0} (hM : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) (hg : IntegrableOn g (Icc 0 T) volume)
    (heq : ∀ k i, ∀ t ∈ Icc 0 T,
      vecCoeff (u t) k i = vecCoeff (u 0) k i + ∫ τ in (0 : ℝ)..t, vecCoeff (g τ) k i)
    (w : (Fin 3 → ℤ) → ℝ) (S : Finset (Fin 3 → ℤ)) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    (∑ k ∈ S, w k * (∑ i : Fin 3, ‖vecCoeff (u t) k i‖ ^ 2 -
        ∑ i : Fin 3, ‖vecCoeff (u s) k i‖ ^ 2)) =
      2 * ∫ τ in s..t, ∑ k ∈ S, w k *
        ∑ i : Fin 3, (starRingEnd ℂ (vecCoeff (u τ) k i) * vecCoeff (g τ) k i).re := by
  have hgk k i := integrableOn_vecCoeff hg k i
  have hprod k i : IntegrableOn
      (fun τ ↦ (starRingEnd ℂ (vecCoeff (u τ) k i) * vecCoeff (g τ) k i).re) (Icc 0 T) volume := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hgk k i)
    rw [uIcc_of_le hT] at hp
    have hc := (continuousOn_const.add hp).congr fun r hr ↦ heq k i r hr
    exact ((hgk k i).norm.const_mul ((normWeight torusSides 1 k)⁻¹ * max M 0)).mono'
      (Complex.reCLM.continuous.comp_aestronglyMeasurable
        ((aem_cont (Complex.conjCLE.continuous.comp_continuousOn hc)).mul
          (hgk k i).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])).trans <|
          mul_le_mul_of_nonneg_right ((norm_vecCoeff_div 1 k i (u τ)).trans
            (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0))
              (inv_nonneg.2 (normWeight_pos torusSides 1 k).le))) (norm_nonneg _))
  have hterm (k : Fin 3 → ℤ) :
      w k * (∑ i : Fin 3, ‖vecCoeff (u t) k i‖ ^ 2 - ∑ i : Fin 3, ‖vecCoeff (u s) k i‖ ^ 2) =
      2 * ∫ τ in s..t, w k *
        ∑ i : Fin 3, (starRingEnd ℂ (vecCoeff (u τ) k i) * vecCoeff (g τ) k i).re := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [single_mode_norm_sq_sub hT (hgk k _) (heq k _) s hs t ht hst, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦
        ii_of_icc (hprod k i) hs ht hst, intervalIntegral.integral_const_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (ii_of_icc (integrable_finsetSum _ fun i _ ↦ hprod k i) hs ht hst).const_mul (w k)]

private theorem dct_galerkin_inner {T s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) {a g : ℝ → VecSobolev 0}
    (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hai : IntegrableOn (fun τ ↦ ‖a τ‖ ^ 2) (Icc 0 T) volume)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hgi : IntegrableOn (fun τ ↦ ‖g τ‖ ^ 2) (Icc 0 T) volume) :
    Tendsto (fun N ↦ ∫ τ in s..t, (⟪galerkinProj N (a τ), g τ⟫_ℂ).re)
      atTop (𝓝 (∫ τ in s..t, (⟪a τ, g τ⟫_ℂ).re)) := by
  have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  simp_rw [intervalIntegral.integral_of_le hst]
  exact tendsto_integral_of_dominated_convergence (bound := (fun τ ↦ ‖a τ‖ ^ 2) + fun τ ↦ ‖g τ‖ ^ 2)
    (fun N ↦ aem_re_inner ((galerkinProj N).continuous.comp_aestronglyMeasurable
      (ha.mono_measure (Measure.restrict_mono hsub le_rfl)))
      (hg.mono_measure (Measure.restrict_mono hsub le_rfl)))
    ((hai.mono_set hsub).add (hgi.mono_set hsub))
    (fun N ↦ Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have := (re_inner_le_mul (galerkinProj N (a τ)) (g τ)).trans
        (mul_le_mul_of_nonneg_right (norm_galerkinProj_le N (a τ)) (norm_nonneg _))
      nlinarith [sq_nonneg (‖a τ‖ - ‖g τ‖)])
    (Eventually.of_forall fun _ ↦ (Complex.reCLM.continuous.tendsto _).comp
      ((tendsto_galerkinProj _).inner tendsto_const_nhds))

/-- **Fourier Lions--Magenes continuity and exact `L²`/`H¹` energy identities.**
Any curve `u : ℝ → VecSobolev 1` that is uniformly bounded in `H¹`, lies in `L²(0, T; H²)`, and
solves `∂_t u = g` modewise with `g ∈ L²(0, T; L²)` is strongly continuous on `[0, T]` in `H¹` and
satisfies both the exact `L²` and `H¹` energy identities on every subinterval `[s, t] ⊆ [0, T]`. -/
theorem lions_magenes_H1 {T : ℝ} (hT : 0 ≤ T) {u : ℝ → VecSobolev 1} {g : ℝ → VecSobolev 0}
    (hbd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hh2 : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg (u t))
    (hmeas_u : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)))
    (hint_u : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hmeas_g : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hint_g : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc 0 T) volume)
    (heq : ∀ (k : Fin 3 → ℤ) (i : Fin 3), ∀ t ∈ Icc 0 T,
      vecCoeff (u t) k i = vecCoeff (u 0) k i + ∫ s in (0 : ℝ)..t, vecCoeff (g s) k i) :
    ContinuousOn u (Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u t)‖ ^ 2 -
        ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u s)‖ ^ 2 =
      2 * ∫ τ in s..t, (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ), g τ⟫_ℂ).re) ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖u t‖ ^ 2 - ‖u s‖ ^ 2 =
      2 * ∫ τ in s..t,
        ((⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ), g τ⟫_ℂ).re +
          (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))),
            g τ⟫_ℂ).re)) := by
  have hg_int := int_of_sq hmeas_g hint_g; obtain ⟨M, hM⟩ := hbd
  have hI (L : VecSobolev 2 →L[ℂ] VecSobolev 0) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {s t : ℝ} (hs : s ∈ Icc 0 T)
      (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      IntervalIntegrable (fun τ ↦ (⟪L (toH2 (u τ)), g τ⟫_ℂ).re) volume s t :=
    have h := aem_sq_le L hL hmeas_u hint_u; ii_re_inner hs ht hst h.1 h.2 hmeas_g hint_g
  let F1 (N : ℕ) (τ : ℝ) : ℝ := (⟪galerkinProj N (incl02 (toH2 (u τ))), g τ⟫_ℂ).re +
    (⟪galerkinProj N (lap0CLM (toH2 (u τ))), g τ⟫_ℂ).re
  have hF1i (N : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      IntervalIntegrable (F1 N) volume s t :=
    (hI ((galerkinProj N).comp incl02) (fun _ ↦ (norm_galerkinProj_le N _).trans
      (norm_vecInclusion_le _ _)) hs ht hst).add
    (hI ((galerkinProj N).comp lap0CLM) (fun _ ↦ (norm_galerkinProj_le N _).trans
      (norm_lap0_le _)) hs ht hst)
  have hF1_eq (N : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      ‖galerkinProj N (u t)‖ ^ 2 - ‖galerkinProj N (u s)‖ ^ 2 = 2 * ∫ τ in s..t, F1 N τ := by
    simp_rw [F1, galerkinProj_re_inner_H1]; rw [norm_sq_galerkinProj, norm_sq_galerkinProj,
      ← Finset.sum_sub_distrib]; simp only [Real.rpow_one, ← mul_sub]
    rw [box_norm_sq_sub hT hM hg_int heq (fun k ↦ (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k))
      (fourierBox N) hs ht hst]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with τ hτ hmem
    rw [uIoc_of_le hst] at hmem; have hreg := hτ ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩
    exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [vecCoeff_toH2 hreg])
  have hcont : ContinuousOn u (Icc 0 T) := by
    let tail (N : ℕ) (τ : ℝ) : ℝ := 2 * (‖toH2 (u τ) - galerkinProj N (toH2 (u τ))‖ ^ 2 +
      ‖g τ - galerkinProj N (g τ)‖ ^ 2)
    have htail_bd (N : ℕ) (τ : ℝ) : ‖tail N τ‖ ≤ 2 * ‖toH2 (u τ)‖ ^ 2 + 2 * ‖g τ‖ ^ 2 := by
      dsimp only [tail]; rw [Real.norm_of_nonneg (by positivity), norm_sq_sub_galerkinProj,
        norm_sq_sub_galerkinProj]
      linarith [sq_nonneg ‖galerkinProj N (toH2 (u τ))‖, sq_nonneg ‖galerkinProj N (g τ)‖]
    have htail_int (N : ℕ) : IntegrableOn (tail N) (Icc 0 T) volume :=
      ((hint_u.const_mul 2).add (hint_g.const_mul 2)).mono'
        (((((ContinuousLinearMap.id ℂ _ - galerkinProj N).continuous.comp_aestronglyMeasurable
          hmeas_u).norm.pow 2).add (((ContinuousLinearMap.id ℂ _ -
            galerkinProj N).continuous.comp_aestronglyMeasurable hmeas_g).norm.pow 2)).const_mul 2)
        (Eventually.of_forall (htail_bd N))
    have htail_tend : Tendsto (fun N ↦ ∫ τ in Icc 0 T, tail N τ) atTop (𝓝 0) := by
      have ht0 := tendsto_integral_of_dominated_convergence (F := tail)
        (bound := fun τ ↦ 2 * ‖toH2 (u τ)‖ ^ 2 + 2 * ‖g τ‖ ^ 2)
        (fun N ↦ (htail_int N).aestronglyMeasurable) ((hint_u.const_mul 2).add (hint_g.const_mul 2))
        (fun N ↦ Eventually.of_forall (htail_bd N)) (Eventually.of_forall fun τ ↦ by
          simpa using ((tendsto_sub_galerkinProj_sq (toH2 (u τ))).add
            (tendsto_sub_galerkinProj_sq (g τ))).const_mul 2)
      rwa [integral_zero] at ht0
    have hbound (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t - galerkinProj N (u t)‖ ^ 2 ≤
        ‖u 0 - galerkinProj N (u 0)‖ ^ 2 + ∫ τ in Icc 0 T, tail N τ := by
      refine le_of_tendsto ((((tendsto_galerkinProj (u t)).sub tendsto_const_nhds).norm).pow 2)
        (eventually_atTop.2 ⟨N, fun M hNM ↦ ?_⟩)
      let Q {s' : ℝ} (w : VecSobolev s') := galerkinProj M w - galerkinProj N w
      have hQi (v : VecSobolev 2) : Q (incl02 v) = incl02 (Q v) :=
        vecSobolev_ext fun _ _ ↦ by simp [Q]
      have hQl (v : VecSobolev 2) : Q (lap0CLM v) = lap0CLM (Q v) := vecSobolev_ext fun _ _ ↦ by
        simp only [Q, vecCoeff_sub, vecCoeff_galerkinProj, ContinuousLinearMap.comp_apply,
          vecCoeff_vecNegLaplacian, vecInclusion_coeff]; split_ifs <;> ring
      have hQ_inner (a b : VecSobolev 0) : ⟪Q a, b⟫_ℂ = ⟪Q a, Q b⟫_ℂ := by
        have hQp : Q (Q a) = Q a := by
          simp [Q, map_sub, galerkinProj_comp_of_le hNM, galerkinProj_comp_of_ge hNM]
        conv_lhs =>
          rw [← hQp]; rw [show Q (Q a) = galerkinProj M (Q a) - galerkinProj N (Q a) from rfl]
        rw [inner_sub_left, inner_galerkinProj_symm, inner_galerkinProj_symm, ← inner_sub_right]
      have habsJ (τ : ℝ) : |2 * (F1 M τ - F1 N τ)| ≤ tail N τ := by
        have hsub : F1 M τ - F1 N τ = (⟪incl02 (Q (toH2 (u τ))), Q (g τ)⟫_ℂ).re +
            (⟪lap0CLM (Q (toH2 (u τ))), Q (g τ)⟫_ℂ).re := by
          rw [← hQi, ← hQl, ← hQ_inner, ← hQ_inner]
          simp only [F1, Q, inner_sub_left, Complex.sub_re]; ring
        rw [abs_mul, abs_of_nonneg zero_le_two, hsub]
        have h1 := (abs_add_le _ _).trans (add_le_add
          ((re_inner_le_mul (incl02 (Q (toH2 (u τ)))) (Q (g τ))).trans
            (mul_le_mul_of_nonneg_right (norm_vecInclusion_le _ _) (norm_nonneg _)))
          ((re_inner_le_mul (lap0CLM (Q (toH2 (u τ)))) (Q (g τ))).trans
            (mul_le_mul_of_nonneg_right (norm_lap0_le _) (norm_nonneg _))))
        dsimp only [tail]
        nlinarith [sq_nonneg (‖Q (toH2 (u τ))‖ - ‖Q (g τ)‖),
          (norm_sq_galerkinProj_sub_le hNM (toH2 (u τ))).2,
          (norm_sq_galerkinProj_sub_le hNM (g τ)).2]
      have h0M := left_mem_Icc.2 hT
      have hdiff_eq : ‖Q (u t)‖ ^ 2 - ‖Q (u 0)‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, (F1 M τ - F1 N τ) := by
        rw [(norm_sq_galerkinProj_sub_le hNM (u t)).1, (norm_sq_galerkinProj_sub_le hNM (u 0)).1,
          intervalIntegral.integral_sub (hF1i M h0M ht ht.1) (hF1i N h0M ht ht.1)]
        linarith [hF1_eq M h0M ht ht.1, hF1_eq N h0M ht ht.1]
      have hint_le : 2 * ∫ τ in (0 : ℝ)..t, (F1 M τ - F1 N τ) ≤ ∫ τ in Icc 0 T, tail N τ := by
        rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_mono_on ht.1
          (((hF1i M h0M ht ht.1).sub (hF1i N h0M ht ht.1)).const_mul 2)
          (ii_of_icc (htail_int N) h0M ht ht.1) fun τ _ ↦ (le_abs_self _).trans (habsJ τ)).trans
          (int_le_icc (htail_int N) (fun _ ↦ by positivity) ht)
      linarith [(norm_sq_galerkinProj_sub_le hNM (u 0)).2]
    have hunif : TendstoUniformlyOn (fun N t ↦ galerkinProj N (u t)) u atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have h0 : Tendsto (fun N ↦ ‖u 0 - galerkinProj N (u 0)‖ ^ 2 + ∫ τ in Icc 0 T, tail N τ)
          atTop (𝓝 0) := by simpa using (tendsto_sub_galerkinProj_sq (u 0)).add htail_tend
      filter_upwards [(tendsto_order.1 h0).2 (ε ^ 2) (sq_pos_of_pos hε)] with N hN t ht
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (u t - galerkinProj N (u t)), (hbound N t ht).trans_lt hN]
    refine hunif.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
    simp_rw [galerkinProj_eq_basis_sum]
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦ ?_
    have hp := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hT ▸ integrableOn_vecCoeff hg_int k i)
    rw [uIcc_of_le hT] at hp
    exact ((continuousOn_const.add hp).congr fun t ht ↦ heq k i t ht).smul continuousOn_const
  refine ⟨hcont, fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · have hF0 (N : ℕ) : ‖galerkinProj N (incl01 (u t))‖ ^ 2 - ‖galerkinProj N (incl01 (u s))‖ ^ 2 =
        2 * ∫ τ in s..t, (⟪galerkinProj N (incl01 (u τ)), g τ⟫_ℂ).re := by
      simp_rw [re_inner_galerkinProj_eq]; rw [norm_sq_galerkinProj, norm_sq_galerkinProj,
        ← Finset.sum_sub_distrib]
      simpa only [Real.rpow_zero, mul_one, vecInclusion_coeff, ← mul_sub] using
        box_norm_sq_sub hT hM hg_int heq (fun _ ↦ (2 * Real.pi) ^ 3) (fourierBox N) hs ht hst
    exact tendsto_nhds_unique (((tendsto_galerkinProj (incl01 (u t))).norm.pow 2).sub
        ((tendsto_galerkinProj (incl01 (u s))).norm.pow 2))
      (((dct_galerkin_inner hs ht hst (aem_clm incl01 hcont) (sq_int_clm incl01 hcont)
        hmeas_g hint_g).const_mul 2).congr fun N ↦ (hF0 N).symm)
  · have h1 := aem_sq_le incl02 (fun _ ↦ norm_vecInclusion_le _ _) hmeas_u hint_u
    have h2 := aem_sq_le lap0CLM norm_lap0_le hmeas_u hint_u
    have heq' := tendsto_nhds_unique (((tendsto_galerkinProj (u t)).norm.pow 2).sub
      ((tendsto_galerkinProj (u s)).norm.pow 2))
      ((((dct_galerkin_inner hs ht hst h1.1 h1.2 hmeas_g hint_g).add
        (dct_galerkin_inner hs ht hst h2.1 h2.2 hmeas_g hint_g)).const_mul 2).congr fun N ↦ by
          have ha : ∫ τ in s..t, F1 N τ =
              (∫ τ in s..t, (⟪galerkinProj N (incl02 (toH2 (u τ))), g τ⟫_ℂ).re) +
              (∫ τ in s..t, (⟪galerkinProj N (lap0CLM (toH2 (u τ))), g τ⟫_ℂ).re) :=
            intervalIntegral.integral_add
              (hI ((galerkinProj N).comp incl02)
                (fun _ ↦ (norm_galerkinProj_le N _).trans (norm_vecInclusion_le _ _)) hs ht hst)
              (hI ((galerkinProj N).comp lap0CLM)
                (fun _ ↦ (norm_galerkinProj_le N _).trans (norm_lap0_le _)) hs ht hst)
          rw [← ha]; exact (hF1_eq N hs ht hst).symm)
    rw [heq', ← intervalIntegral.integral_add (ii_re_inner hs ht hst h1.1 h1.2 hmeas_g hint_g)
      (ii_re_inner hs ht hst h2.1 h2.2 hmeas_g hint_g)]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with τ hτ hmem
    rw [uIoc_of_le hst] at hmem
    rw [vecInclusion_toH2_zero (hτ ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩)]; rfl

/-- Spectral Navier--Stokes right-hand side
`-(ν : ℂ) • (-Δ (toH2 (u τ))) - ℙ ((u τ · ∇)(toH2 (u τ))) + ℙ (f τ)` in `VecSobolev 0`. -/
def nsRHS (ν : ℝ) (f : ℝ → VecSobolev 0) (u : ℝ → VecSobolev 1) (τ : ℝ) : VecSobolev 0 :=
  -(ν : ℂ) • lap0CLM (toH2 (u τ)) - lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ)

theorem nsRHS_def (ν : ℝ) (f : ℝ → VecSobolev 0) (u : ℝ → VecSobolev 1) (τ : ℝ) :
    nsRHS ν f u τ =
      -(ν : ℂ) • vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))) -
        lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ) := by rfl

theorem vecCoeff_nsRHS {ν : ℝ} {f : ℝ → VecSobolev 0} {u : ℝ → VecSobolev 1} {τ : ℝ}
    (hreg : HasH2Reg (u τ)) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (nsRHS ν f u τ) k i = -(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (u τ) k i -
      vecCoeff (lerayProj (vecConvectH1 (u τ) (toH2 (u τ)))) k i +
      vecCoeff (lerayProj (f τ)) k i := by
  simp only [nsRHS, vecCoeff_add, vecCoeff_sub, vecCoeff_smul, ContinuousLinearMap.comp_apply,
    vecCoeff_vecNegLaplacian, vecInclusion_coeff, vecCoeff_toH2 hreg, mul_assoc]

theorem nsRHS_norm_sq_le (ν : ℝ) (f : ℝ → VecSobolev 0) (u : ℝ → VecSobolev 1) (τ : ℝ) :
    ‖nsRHS ν f u τ‖ ^ 2 ≤ 3 * ν ^ 2 * ‖toH2 (u τ)‖ ^ 2 +
      3 * ‖vecConvectH1 (u τ) (toH2 (u τ))‖ ^ 2 + 3 * ‖f τ‖ ^ 2 := by
  have h1 : ‖-(ν : ℂ) • lap0CLM (toH2 (u τ))‖ ≤ |ν| * ‖toH2 (u τ)‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_lap0_le _) (abs_nonneg ν)
  have hsum : ‖nsRHS ν f u τ‖ ≤ |ν| * ‖toH2 (u τ)‖ + ‖vecConvectH1 (u τ) (toH2 (u τ))‖ + ‖f τ‖ := by
    dsimp only [nsRHS]
    linarith [norm_add_le (-(ν : ℂ) • lap0CLM (toH2 (u τ)) -
      lerayProj (vecConvectH1 (u τ) (toH2 (u τ)))) (lerayProj (f τ)),
      norm_sub_le (-(ν : ℂ) • lap0CLM (toH2 (u τ))) (lerayProj (vecConvectH1 (u τ) (toH2 (u τ)))),
      norm_lerayProj_le (vecConvectH1 (u τ) (toH2 (u τ))), norm_lerayProj_le (f τ)]
  set a := |ν| * ‖toH2 (u τ)‖; set b := ‖vecConvectH1 (u τ) (toH2 (u τ))‖
  have := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have : a ^ 2 = ν ^ 2 * ‖toH2 (u τ)‖ ^ 2 := by dsimp only [a]; rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - ‖f τ‖), sq_nonneg (b - ‖f τ‖)]

theorem nsRHS_sq_integrableOn {ν T M : ℝ} {f : ℝ → VecSobolev 0} {u : ℝ → VecSobolev 1}
    (hM : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) (hum : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu2m : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)))
    (hu2i : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    AEStronglyMeasurable (nsRHS ν f u) (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ ‖nsRHS ν f u τ‖ ^ 2) (Icc 0 T) volume := by
  have hm : AEStronglyMeasurable (nsRHS ν f u) (volume.restrict (Icc 0 T)) :=
    (((lap0CLM.continuous.comp_aestronglyMeasurable hu2m).const_smul (-(ν : ℂ))).sub
      ((lerayProj.continuous.comp continuous_vecConvectH1).comp_aestronglyMeasurable
        (hum.prodMk hu2m))).add (lerayProj.continuous.comp_aestronglyMeasurable hfm)
  exact ⟨hm, (((hu2i.const_mul (3 * ν ^ 2)).add
    ((int_convectH1 hM hum hu2m hu2i).const_mul 3)).add (hfi.const_mul 3)).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact nsRHS_norm_sq_le ν f u τ)⟩

private theorem mode_eq_nsRHS {ν T : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u : ℝ → VecSobolev 1} (h : StrongNSSol ν T u₀ f u) (k : Fin 3 → ℤ) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    vecCoeff (u t) k i = vecCoeff (u 0) k i + ∫ s in (0 : ℝ)..t, vecCoeff (nsRHS ν f u s) k i := by
  obtain ⟨_, hu0, _, _, hh2, _, _, hmode⟩ := (strongNSSol_iff _ _ _ _ _).1 h
  rw [hu0, hmode k i t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; exact (vecCoeff_nsRHS (hs ⟨hmem.1.le, hmem.2.trans ht.2⟩) k i).symm

private theorem StrongNSSol.nsRHS_sq {ν T : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u : ℝ → VecSobolev 1} (h : StrongNSSol ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    (∃ M, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) ∧
    AEStronglyMeasurable (nsRHS ν f u) (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ ‖nsRHS ν f u τ‖ ^ 2) (Icc 0 T) volume := by
  obtain ⟨_, _, _, hcont, _, hmeas, hint, _⟩ := (strongNSSol_iff _ _ _ _ _).1 h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨⟨M, hM⟩, nsRHS_sq_integrableOn hM (aem_cont hcont) hmeas hint hfm hfi⟩

private theorem re_inner_u_negLap {ν : ℝ} {u : VecSobolev 1} (hreg : HasH2Reg u)
    (hdiv : IsDivFree u) :
    (⟪incl01 u, -(ν : ℂ) • lap0CLM (toH2 u)⟫_ℂ).re = -ν * ‖spectralCurl u‖ ^ 2 := by
  rw [inner_smul_right, show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]; congr 1
  dsimp only [lap0CLM, ContinuousLinearMap.comp_apply]
  rw [show incl01 u = vecInclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
        (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u)) from
      vecSobolev_ext fun _ _ ↦ by simp [vecCoeff_toH2 hreg],
    ← norm_sq_spectralCurl_eq_re_inner_vecNegLaplacian ((isDivFree_toH2 hreg hdiv).vecInclusion _),
    show spectralCurl (vecInclusion (by norm_num : (0 : ℝ) + 1 ≤ 0 + 2)
        (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u))) =
        vecInclusion (by norm_num : (0 : ℝ) + 1 - 1 ≤ 1 - 1) (spectralCurl u) from
      vecSobolev_ext fun _ i ↦ by fin_cases i <;> simp [vecCoeff_toH2 hreg],
    norm_vecInclusion_of_eq (by norm_num : (0 : ℝ) + 1 - 1 = 1 - 1)]

theorem re_inner_u_nsRHS {ν : ℝ} {u : VecSobolev 1} (hreg : HasH2Reg u)
    (hr : IsRealValued u) (hm : IsMeanZero u) (hd : IsDivFree u) (f : VecSobolev 0) :
    (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) u,
        -(ν : ℂ) • vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u)) -
          lerayProj (vecConvectH1 u (toH2 u)) + lerayProj f⟫_ℂ).re =
      -ν * ‖spectralCurl u‖ ^ 2 +
        (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) u, f⟫_ℂ).re := by
  have hm0 := hm.vecInclusion (by norm_num : (0 : ℝ) ≤ 1)
  have hd0 := hd.vecInclusion (by norm_num : (0 : ℝ) ≤ 1)
  change (⟪incl01 u, -(ν : ℂ) • lap0CLM (toH2 u) - lerayProj (vecConvectH1 u (toH2 u)) +
      lerayProj f⟫_ℂ).re = -ν * ‖spectralCurl u‖ ^ 2 + (⟪incl01 u, f⟫_ℂ).re
  rw [inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re,
    re_inner_u_negLap hreg hd, inner_lerayProj_eq_right hm0 hd0, vecInclusion_toH2_zero hreg,
    re_inner_vecConvectH1_self hr hd (toH2 u), sub_zero, ← vecInclusion_toH2_zero hreg,
    inner_lerayProj_eq_right hm0 hd0]

theorem re_inner_lap_nsRHS {ν : ℝ} {u : VecSobolev 1} (hreg : HasH2Reg u)
    (hr : IsRealValued u) (hd : IsDivFree u) (f : VecSobolev 0) :
    (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u)),
        -(ν : ℂ) • vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u)) -
          lerayProj (vecConvectH1 u (toH2 u)) + lerayProj f⟫_ℂ).re =
      -ν * ‖vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u))‖ ^ 2 +
        (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 u)),
          vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 u)))
            (toH2 u)⟫_ℂ).re +
        (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 u)), f⟫_ℂ).re := by
  change (⟪lap0CLM (toH2 u), -(ν : ℂ) • lap0CLM (toH2 u) - lerayProj (vecConvectH1 u (toH2 u)) +
      lerayProj f⟫_ℂ).re = -ν * ‖lap0CLM (toH2 u)‖ ^ 2 +
        (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 u)),
          vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 u)))
            (toH2 u)⟫_ℂ).re + (⟪lap0CLM (toH2 u), f⟫_ℂ).re
  set L := lap0CLM (toH2 u)
  have hLm : IsMeanZero L := isMeanZero_vecNegLaplacian _
  have hLd : IsDivFree L := isDivFree_vecNegLaplacian ((isDivFree_toH2 hreg hd).vecInclusion _)
  have hvisc : (⟪L, -(ν : ℂ) • L⟫_ℂ).re = -ν * ‖L‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; change (-(ν : ℂ) * ((‖L‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, hvisc,
    inner_lerayProj_eq_right hLm hLd, inner_lerayProj_eq_right hLm hLd,
    show vecConvectH1 u (toH2 u) = vecConvectH1 (incl12 (toH2 u)) (toH2 u) by
      rw [vecInclusion_toH2 hreg]]
  dsimp only [L, lap0CLM, ContinuousLinearMap.comp_apply]
  rw [re_inner_vecNegLaplacian_vecConvectH1_eq (isRealValued_toH2 hreg hr)
    (isDivFree_toH2 hreg hd)]; ring

/-- **Exact `L²` energy identity for a strong `H¹` Navier--Stokes solution**:
`‖u(t)‖_{L²}² + 2ν ∫_s^t ‖curl u(τ)‖_{L²}² dτ = ‖u(s)‖_{L²}² + 2 ∫_s^t Re ⟨u(τ), f(τ)⟩_{L²} dτ`. -/
theorem StrongNSSol.l2_energy_eq {ν T : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u : ℝ → VecSobolev 1} (h : StrongNSSol ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u t)‖ ^ 2 +
        2 * ν * (∫ τ in s..t, ‖spectralCurl (u τ)‖ ^ 2) =
      ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u s)‖ ^ 2 +
        2 * (∫ τ in s..t, (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ), f τ⟫_ℂ).re) := by
  obtain ⟨hT, _, hprop, hcont, hh2, hmeas, hint, _⟩ := (strongNSSol_iff _ _ _ _ _).1 h
  obtain ⟨hbd, hgm, hgi⟩ := h.nsRHS_sq hfm hfi
  have hlm := (lions_magenes_H1 hT hbd hh2 hmeas hint hgm hgi
    fun k i _ ht' ↦ mode_eq_nsRHS h k i ht').2.1 s hs t ht hst
  have hcg : ∫ τ in s..t, (⟪incl01 (u τ), nsRHS ν f u τ⟫_ℂ).re =
      ∫ τ in s..t, (-ν * ‖spectralCurl (u τ)‖ ^ 2 + (⟪incl01 (u τ), f τ⟫_ℂ).re) :=
    intervalIntegral.integral_congr_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with τ hτ hmem
      rw [uIoc_of_le hst] at hmem
      have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩
      obtain ⟨hr, hm, hd⟩ := hprop τ hτT
      rw [nsRHS_def]; exact re_inner_u_nsRHS (hτ hτT) hr hm hd (f τ)
  rw [hcg, intervalIntegral.integral_add
    ((ii_of_icc (sq_int_clm spectralCurl hcont) hs ht hst).const_mul _)
    (ii_re_inner hs ht hst (aem_clm incl01 hcont) (sq_int_clm incl01 hcont) hfm hfi),
    intervalIntegral.integral_const_mul] at hlm; linarith

/-- **Exact `H¹` energy-enstrophy identity for a strong `H¹` Navier--Stokes solution**:
`‖u(t)‖_{H¹}² + 2ν ∫_s^t (‖curl u‖² + ‖-Δ u‖²) = ‖u(s)‖_{H¹}² + 2 ∫_s^t Re ⟨ω, (ω · ∇) u⟩ +
2 ∫_s^t Re ⟨u, f⟩_{H¹}`. -/
theorem StrongNSSol.h1_energy_eq {ν T : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u : ℝ → VecSobolev 1} (h : StrongNSSol ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖u t‖ ^ 2 + 2 * ν * (∫ τ in s..t,
        (‖spectralCurl (u τ)‖ ^ 2 +
          ‖vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ)))‖ ^ 2)) =
      ‖u s‖ ^ 2 +
        2 * (∫ τ in s..t,
          (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 (u τ))),
            vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 (u τ))))
              (toH2 (u τ))⟫_ℂ).re) +
        2 * (∫ τ in s..t,
          ((⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ), f τ⟫_ℂ).re +
            (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))),
              f τ⟫_ℂ).re)) := by
  let S (v : VecSobolev 2) : ℝ :=
    (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl v),
      vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl v)) v⟫_ℂ).re
  obtain ⟨hT, _, hprop, hcont, hh2, hmeas, hint, _⟩ := (strongNSSol_iff _ _ _ _ _).1 h
  obtain ⟨⟨M, hM⟩, hgm, hgi⟩ := h.nsRHS_sq hfm hfi
  have hlm : ‖u t‖ ^ 2 - ‖u s‖ ^ 2 = 2 * ∫ τ in s..t,
      ((⟪incl01 (u τ), nsRHS ν f u τ⟫_ℂ).re + (⟪lap0CLM (toH2 (u τ)), nsRHS ν f u τ⟫_ℂ).re) :=
    (lions_magenes_H1 hT ⟨M, hM⟩ hh2 hmeas hint hgm hgi
      fun k i _ ht' ↦ mode_eq_nsRHS h k i ht').2.2 s hs t ht hst
  have hlap := aem_sq_le lap0CLM norm_lap0_le hmeas hint
  have hi_v : IntervalIntegrable
      (fun τ ↦ -ν * (‖spectralCurl (u τ)‖ ^ 2 + ‖lap0CLM (toH2 (u τ))‖ ^ 2)) volume s t :=
    (ii_of_icc ((sq_int_clm spectralCurl hcont).add hlap.2) hs ht hst).const_mul (-ν)
  have hi_s : IntervalIntegrable (fun τ ↦ S (toH2 (u τ))) volume s t := by
    refine (ii_re_inner hs ht hst hlap.1 hlap.2
      (continuous_vecConvectH1.comp_aestronglyMeasurable
        ((aem_cont hcont).prodMk hmeas))
      (int_convectH1 hM (aem_cont hcont) hmeas hint)).neg.congr_ae ?_
    have hsub : uIoc s t ⊆ Icc 0 T := by
      rw [uIoc_of_le hst]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hh2,
      ae_restrict_mem measurableSet_uIoc] with τ hreg hmem
    obtain ⟨hr, _, hd⟩ := hprop τ (hsub hmem)
    have he := re_inner_vecNegLaplacian_vecConvectH1_eq (isRealValued_toH2 hreg hr)
      (isDivFree_toH2 hreg hd)
    rw [vecInclusion_toH2 hreg] at he
    dsimp only [Pi.neg_apply, lap0CLM, ContinuousLinearMap.comp_apply, S]; rw [he, neg_neg]
  have hi_f := (ii_re_inner hs ht hst (aem_clm incl01 hcont) (sq_int_clm incl01 hcont)
    hfm hfi).add (ii_re_inner hs ht hst hlap.1 hlap.2 hfm hfi)
  have hcg : ∫ τ in s..t,
        ((⟪incl01 (u τ), nsRHS ν f u τ⟫_ℂ).re + (⟪lap0CLM (toH2 (u τ)), nsRHS ν f u τ⟫_ℂ).re) =
      ∫ τ in s..t, (-ν * (‖spectralCurl (u τ)‖ ^ 2 + ‖lap0CLM (toH2 (u τ))‖ ^ 2) +
        S (toH2 (u τ)) + ((⟪incl01 (u τ), f τ⟫_ℂ).re + (⟪lap0CLM (toH2 (u τ)), f τ⟫_ℂ).re)) :=
    intervalIntegral.integral_congr_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with τ hτ hmem
      rw [uIoc_of_le hst] at hmem
      have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩
      obtain ⟨hr, hm, hd⟩ := hprop τ hτT; dsimp only [S]
      have hr1 := re_inner_u_nsRHS (ν := ν) (hτ hτT) hr hm hd (f τ)
      have hr2 := re_inner_lap_nsRHS (ν := ν) (hτ hτT) hr hd (f τ)
      change (⟪incl01 (u τ), -(ν : ℂ) • lap0CLM (toH2 (u τ)) -
          lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ)⟫_ℂ).re =
        -ν * ‖spectralCurl (u τ)‖ ^ 2 + (⟪incl01 (u τ), f τ⟫_ℂ).re at hr1
      change (⟪lap0CLM (toH2 (u τ)), -(ν : ℂ) • lap0CLM (toH2 (u τ)) -
          lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ)⟫_ℂ).re =
        -ν * ‖lap0CLM (toH2 (u τ))‖ ^ 2 + S (toH2 (u τ)) + (⟪lap0CLM (toH2 (u τ)), f τ⟫_ℂ).re
        at hr2
      rw [nsRHS_def]
      change (⟪incl01 (u τ), -(ν : ℂ) • lap0CLM (toH2 (u τ)) -
          lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ)⟫_ℂ).re +
        (⟪lap0CLM (toH2 (u τ)), -(ν : ℂ) • lap0CLM (toH2 (u τ)) -
          lerayProj (vecConvectH1 (u τ) (toH2 (u τ))) + lerayProj (f τ)⟫_ℂ).re = _
      rw [hr1, hr2]; ring
  rw [hcg, intervalIntegral.integral_add (hi_v.add hi_s) hi_f,
    intervalIntegral.integral_add hi_v hi_s, intervalIntegral.integral_const_mul] at hlm
  change ‖u t‖ ^ 2 +
      2 * ν * (∫ τ in s..t, (‖spectralCurl (u τ)‖ ^ 2 + ‖lap0CLM (toH2 (u τ))‖ ^ 2)) =
    ‖u s‖ ^ 2 + 2 * (∫ τ in s..t, S (toH2 (u τ))) +
    2 * (∫ τ in s..t, ((⟪incl01 (u τ), f τ⟫_ℂ).re + (⟪lap0CLM (toH2 (u τ)), f τ⟫_ℂ).re))
  linarith

end LionsMagenes

/-! ### 2. `L²` Uniqueness of Strong `H¹` Navier--Stokes Solutions -/

section Uniqueness

theorem re_inner_divFree_young {ν : ℝ} (hν : 0 < ν) (w : VecSobolev 1)
    (hdiv : IsDivFree w) (v : VecSobolev 2) :
    2 * (-ν * ‖spectralCurl w‖ ^ 2 -
        (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w, vecConvectH1 w v⟫_ℂ).re) ≤
      (3 * embeddingConst torusSides 2 ^ 2 / (2 * ν) * ‖v‖ ^ 2) *
        ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ ^ 2 := by
  have habs := (neg_le_abs _).trans (abs_re_inner_vecConvect_divFree_le w hdiv v)
  have hne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  set A := Real.sqrt ν * ‖spectralCurl w‖ - Real.sqrt 3 * embeddingConst torusSides 2 *
    ‖incl01 w‖ * ‖v‖ / (2 * Real.sqrt ν)
  have hexp : 2 * A ^ 2 = 2 * ν * ‖spectralCurl w‖ ^ 2 +
      (3 * embeddingConst torusSides 2 ^ 2 / (2 * ν) * ‖v‖ ^ 2) * ‖incl01 w‖ ^ 2 -
      2 * (Real.sqrt 3 * embeddingConst torusSides 2 * ‖incl01 w‖ * ‖spectralCurl w‖ * ‖v‖) := by
    dsimp only [A]; field_simp [hne, hν.ne']; ring_nf
    rw [show Real.sqrt ν ^ 4 = (Real.sqrt ν ^ 2) ^ 2 by ring, Real.sq_sqrt hν.le,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; ring
  rw [vecConvectH1_def]; linarith [mul_nonneg zero_le_two (sq_nonneg A)]

theorem re_inner_nsRHS_diff {ν : ℝ} {f : ℝ → VecSobolev 0} {u₁ u₂ : ℝ → VecSobolev 1}
    {s : ℝ} (h1 : HasH2Reg (u₁ s)) (h2 : HasH2Reg (u₂ s))
    (hp1 : IsRealValued (u₁ s) ∧ IsMeanZero (u₁ s) ∧ IsDivFree (u₁ s))
    (hp2 : IsRealValued (u₂ s) ∧ IsMeanZero (u₂ s) ∧ IsDivFree (u₂ s)) :
    (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u₁ s - u₂ s),
        nsRHS ν f u₁ s - nsRHS ν f u₂ s⟫_ℂ).re =
      -ν * ‖spectralCurl (u₁ s - u₂ s)‖ ^ 2 -
        (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) (u₁ s - u₂ s),
          vecConvectH1 (u₁ s - u₂ s) (toH2 (u₂ s))⟫_ℂ).re := by
  set w := u₁ s - u₂ s; have hreg : HasH2Reg w := h1.sub h2
  have hc : vecConvectH1 (u₁ s) (toH2 (u₁ s)) - vecConvectH1 (u₂ s) (toH2 (u₂ s)) =
      vecConvectH1 w (toH2 (u₂ s)) + vecConvectH1 (u₁ s) (toH2 w) := by
    rw [toH2_sub h1 h2, vecConvectH1_sub_right, vecConvectH1_sub_left]; abel
  have hns : nsRHS ν f u₁ s - nsRHS ν f u₂ s = -(ν : ℂ) • lap0CLM (toH2 w) -
      lerayProj (vecConvectH1 w (toH2 (u₂ s)) + vecConvectH1 (u₁ s) (toH2 w)) := by
    dsimp only [nsRHS]; rw [← hc, toH2_sub h1 h2, map_sub, smul_sub, map_sub]; abel
  change (⟪incl01 (u₁ s - u₂ s), nsRHS ν f u₁ s - nsRHS ν f u₂ s⟫_ℂ).re =
    -ν * ‖spectralCurl (u₁ s - u₂ s)‖ ^ 2 -
      (⟪incl01 (u₁ s - u₂ s), vecConvectH1 (u₁ s - u₂ s) (toH2 (u₂ s))⟫_ℂ).re
  rw [hns, inner_sub_right, Complex.sub_re, re_inner_u_negLap hreg (hp1.2.2.sub hp2.2.2),
    inner_lerayProj_eq_right ((hp1.2.1.sub hp2.2.1).vecInclusion _)
      ((hp1.2.2.sub hp2.2.2).vecInclusion _),
    inner_add_right, Complex.add_re, vecInclusion_toH2_zero hreg,
    re_inner_vecConvectH1_self hp1.1 hp1.2.2 (toH2 w), add_zero, ← vecInclusion_toH2_zero hreg]

/-- **`L²` uniqueness of strong `H¹` Navier--Stokes solutions**: for `ν > 0`, any two strong `H¹`
solutions on `[0, T]` with the same initial datum `u₀` and `L²(0, T; L²)` forcing `f` coincide
everywhere on `[0, T]`. -/
theorem StrongNSSol.eqOn_of_same_data {ν T : ℝ} (hν : 0 < ν) {u₀ : VecSobolev 1}
    {f : ℝ → VecSobolev 0} {u₁ u₂ : ℝ → VecSobolev 1}
    (h₁ : StrongNSSol ν T u₀ f u₁) (h₂ : StrongNSSol ν T u₀ f u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) : EqOn u₁ u₂ (Icc 0 T) := by
  obtain ⟨hT, hu10, hp1, hc1, hh21, hm1, hi1, _⟩ := (strongNSSol_iff _ _ _ _ _).1 h₁
  obtain ⟨_, hu20, hp2, hc2, hh22, hm2, hi2, _⟩ := (strongNSSol_iff _ _ _ _ _).1 h₂
  let w (t : ℝ) := u₁ t - u₂ t; have hw0 : w 0 = 0 := by simp [w, hu10, hu20]
  have hw_c : ContinuousOn w (Icc 0 T) := hc1.sub hc2
  have hw2 := (hh21.and hh22).mono fun _ ⟨a, b⟩ ↦ toH2_sub a b
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
  obtain ⟨_, hg₁m, hg₁i⟩ := h₁.nsRHS_sq hfm hfi; obtain ⟨_, hg₂m, hg₂i⟩ := h₂.nsRHS_sq hfm hfi
  have hD_sq := int_sq_sub hg₁m hg₁i hg₂m hg₂i
  have hlm := (lions_magenes_H1 hT ⟨Mw, hMw⟩
    ((hh21.and hh22).mono fun _ ⟨a, b⟩ ↦ a.sub b)
    ((hm1.sub hm2).congr (hw2.mono fun _ h ↦ h.symm))
    ((int_sq_sub hm1 hi1 hm2 hi2).congr (hw2.mono fun _ ht ↦ by dsimp only [w]; rw [ht]))
    (hg₁m.sub hg₂m) hD_sq fun k i t ht ↦ by
      rw [show vecCoeff (w t) k i = vecCoeff (u₁ t) k i - vecCoeff (u₂ t) k i from
            vecCoeff_sub _ _ _ _,
        mode_eq_nsRHS h₁ k i ht, mode_eq_nsRHS h₂ k i ht, hu10, hu20, hw0, vecCoeff_zero,
        zero_add, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (ii_of_icc (integrableOn_vecCoeff (int_of_sq hg₁m hg₁i) k i) (left_mem_Icc.2 hT) ht ht.1)
          (ii_of_icc (integrableOn_vecCoeff (int_of_sq hg₂m hg₂i) k i)
            (left_mem_Icc.2 hT) ht ht.1)]
      exact intervalIntegral.integral_congr fun _ _ ↦ (vecCoeff_sub _ _ k i).symm).2.1
  set C_u : ℝ := 3 * embeddingConst torusSides 2 ^ 2 / (2 * ν)
  have hK : IntegrableOn (fun s ↦ C_u * ‖toH2 (u₂ s)‖ ^ 2) (Icc 0 T) volume := hi2.const_mul C_u
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := (0 : ℝ))
    (show ContinuousOn (fun t ↦ ‖incl01 (w t)‖ ^ 2) (Icc 0 T) from
      (incl01.continuous.comp_continuousOn hw_c).norm.pow 2) hK
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) fun t ht ↦ by
      have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
      have h0 := hlm 0 (left_mem_Icc.2 hT) t ht ht.1
      rw [hw0, map_zero, norm_zero, zero_pow two_ne_zero, sub_zero] at h0
      rw [h0, zero_add, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((ii_re_inner (left_mem_Icc.2 hT) ht ht.1 (aem_clm incl01 hw_c) (sq_int_clm incl01 hw_c)
          (hg₁m.sub hg₂m) hD_sq).const_mul 2)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (int_mul_cont (hK.mono_set hsub)
          ((incl01.continuous.comp_continuousOn (hw_c.mono hsub)).norm.pow 2))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub hh21,
        ae_restrict_of_ae_restrict_of_subset hsub hh22] with s hmem hs1 hs2
      dsimp only [w, Pi.sub_apply]
      rw [re_inner_nsRHS_diff (ν := ν) (f := f) hs1 hs2 (hp1 s (hsub hmem)) (hp2 s (hsub hmem))]
      exact re_inner_divFree_young hν (u₁ s - u₂ s)
        ((hp1 s (hsub hmem)).2.2.sub (hp2 s (hsub hmem)).2.2) (toH2 (u₂ s))
  intro t ht
  have hle : ‖incl01 (w t)‖ ^ 2 ≤ 0 := by simpa only [zero_mul] using hzero t ht
  exact sub_eq_zero.1 (vecInclusion_injective (by norm_num : (0 : ℝ) ≤ 1)
    ((norm_eq_zero.1 (by nlinarith [norm_nonneg (incl01 (w t))])).trans (map_zero incl01).symm))

end Uniqueness

end PeriodicNavierStokes
