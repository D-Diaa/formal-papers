/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.CoronaCauchyBeltrami.ChordArcMaximal
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalArcLength
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalBoundaryAC
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalPrawitz
import PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebiusPullback
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lavrentiev's Theorem: Conformal Derivative on Chord-Arc Domains Is Outer

This module proves Lavrentiev's theorem (Lavrentiev 1936; Jerison–Kenig 1982; Pommerenke 1992,
Ch. 7) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
for any Carathéodory–Riemann conformal Jordan parametrization $\varphi : \overline{\mathbb{D}} \to
\overline{\Omega}$ of a Jordan domain $\Omega$ bounded by a Lavrentiev (chord-arc) curve $\gamma$
on $[a, b]$, the Poisson defect of $\varphi'$ vanishes identically on $\mathbb{D}$
(`PaperLib.SmirnovDomains.poissonDefect_deriv_eq_zero_of_isLavrentievCurve`), and hence $\varphi'$
is an outer
function on $\mathbb{D}$ (`PaperLib.SmirnovDomains.isOuterFunction_deriv_of_isLavrentievCurve`).

## Main results

* `PaperLib.SmirnovDomains.poissonDefect_deriv_eq_zero_of_isLavrentievCurve`: zero Poisson
  defect of $\varphi'$ on $\mathbb{D}$ for chord-arc Jordan domains.
* `PaperLib.SmirnovDomains.isOuterFunction_deriv_of_isLavrentievCurve`: outerness of
  $\varphi'$ on $\mathbb{D}$.

## References

* M. A. Lavrentiev, "Boundary problems in the theory of univalent functions" (Russian),
  *Mat. Sb. (N.S.)* **1(43)** (1936), 815–846.
* D. S. Jerison and C. E. Kenig, "Hardy spaces, $A_\infty$, and singular integrals on
  chord-arc domains", *Math. Scand.* **50** (1982), no. 2, 221–247.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Theorem 7.11.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Normalized Möbius-pullback schlicht maps and Poisson-log algebra -/

section MoebiusPrawitzAndLog

private lemma unitCircleCurve_add_two_pi_ls (t : ℝ) :
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma periodic_unitDiscRadialLimit_ls (F : ℂ → ℂ) :
    Function.Periodic (unitDiscRadialLimit F) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiscRadialLimit_def, scaledCircleCurve_apply, ← unitCircleCurve_apply,
    unitCircleCurve_add_two_pi_ls]

private lemma one_sub_norm_sq_pos {w : ℂ} (hw : w ∈ unitDisc) : 0 < 1 - ‖w‖ ^ 2 := by
  nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]

private lemma poissonKernel_pos_of_mem {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    0 < poissonKernel w t := by
  rw [poissonKernel_def]
  have hne : Complex.exp ((t : ℂ) * Complex.I) - w ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp_ofReal_mul_I] at hnorm
    linarith [mem_unitDisc_iff.mp hw]
  exact div_pos (one_sub_norm_sq_pos hw) (sq_pos_of_pos (norm_pos_iff.mpr hne))

private lemma continuous_poissonKernel_ls {w : ℂ} (hw : w ∈ unitDisc) :
    Continuous (poissonKernel w) := by
  have hden : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := fun θ ↦ by
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
    have hn := congrArg norm h
    rw [Complex.norm_exp_ofReal_mul_I] at hn
    linarith [mem_unitDisc_iff.mp hw]
  have heq : poissonKernel w =
      fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 :=
    funext (poissonKernel_def w)
  rw [heq]
  exact continuous_const.div
    (((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp ((θ : ℂ) * Complex.I) - w).norm).pow 2) hden

private lemma periodic_poissonKernel_ls (w : ℂ) :
    Function.Periodic (poissonKernel w) (2 * Real.pi) := fun θ ↦ by
  simp only [poissonKernel_def, ← unitCircleCurve_apply, unitCircleCurve_add_two_pi_ls]

private lemma isSchlicht_moebiusNorm
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {w : ℂ} (hw : w ∈ unitDisc) :
    IsSchlicht
      (fun z ↦ (φ (unitDiscMoebiusPos w z) - φ w) / (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w)) := by
  set c : ℂ := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos hw).ne') (hφ.deriv_ne_zero hw)
  rw [isSchlicht_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp : DifferentiableOn ℂ (fun z ↦ φ (unitDiscMoebiusPos w z)) unitDisc :=
      hφ.differentiableOn.comp (differentiableOn_unitDiscMoebiusPos hw)
        (mapsTo_unitDisc_unitDiscMoebiusPos hw)
    rw [← unitDisc_eq_ball]
    exact (hcomp.sub (differentiableOn_const (φ w))).div_const c
  · intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_cl : z₁ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₁
    have hz₂_cl : z₂ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₂
    have hsub : φ (unitDiscMoebiusPos w z₁) = φ (unitDiscMoebiusPos w z₂) := by
      have h1 := congrArg (· * c) heq
      dsimp only at h1
      rw [div_mul_cancel₀ _ hc_ne, div_mul_cancel₀ _ hc_ne] at h1
      exact sub_left_injective h1
    have hm_eq := hφ.injOn_closedBall (mapsTo_closedBall_unitDiscMoebiusPos hw hz₁_cl)
      (mapsTo_closedBall_unitDiscMoebiusPos hw hz₂_cl) hsub
    exact injOn_closedBall_unitDiscMoebiusPos hw hz₁_cl hz₂_cl hm_eq
  · simp [unitDiscMoebiusPos_zero_right]
  · have hm_at : HasDerivAt (unitDiscMoebiusPos w) ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) (0 : ℂ) := by
      simpa using hasDerivAt_unitDiscMoebiusPos hw (mem_closedBall_self zero_le_one)
    have hφ_at : HasDerivAt φ (deriv φ w) w :=
      (hφ.differentiableOn.differentiableAt (isOpen_unitDisc.mem_nhds hw)).hasDerivAt
    have hφ_at' : HasDerivAt φ (deriv φ w) (unitDiscMoebiusPos w 0) := by
      simpa [unitDiscMoebiusPos_zero_right] using hφ_at
    have hcomp : HasDerivAt (fun z : ℂ ↦ φ (unitDiscMoebiusPos w z)) c (0 : ℂ) :=
      (hφ_at'.scomp (0 : ℂ) hm_at).congr_deriv (smul_eq_mul _ _)
    have hg_at : HasDerivAt (fun z ↦ (φ (unitDiscMoebiusPos w z) - φ w) / c) (c / c) 0 :=
      (hcomp.sub_const (φ w)).div_const c
    rw [div_self hc_ne] at hg_at
    exact hg_at.deriv

private lemma continuousOn_moebiusNorm
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (w : ℂ) (hw : w ∈ unitDisc) :
    ContinuousOn
      (fun z ↦ (φ (unitDiscMoebiusPos w z) - φ w) / (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w))
      (closedBall (0 : ℂ) 1) :=
  ((hφ.continuousOn_closedBall.comp (continuousOn_unitDiscMoebiusPos hw)
    (mapsTo_closedBall_unitDiscMoebiusPos hw)).sub continuousOn_const).div_const _

private lemma poissonKernel_neg_eq_div (w : ℂ) (t : ℝ) :
    poissonKernel (-w) t = (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ w * unitCircleCurve t‖ ^ 2 := by
  set ζ : ℂ := unitCircleCurve t
  have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
      Complex.ofReal_one]
  have hmul : ζ * starRingEnd ℂ (1 + starRingEnd ℂ w * ζ) = ζ + w := by
    simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc ζ * (1 + w * starRingEnd ℂ ζ)
        = ζ + w * (ζ * starRingEnd ℂ ζ) := by ring
      _ = ζ + w := by rw [hζ_conj, mul_one]
  have hnorm_eq : ‖ζ + w‖ = ‖1 + starRingEnd ℂ w * ζ‖ := by
    rw [← hmul, norm_mul, norm_unitCircleCurve, one_mul, Complex.norm_conj]
  rw [poissonKernel_def, norm_neg, sub_neg_eq_add, ← unitCircleCurve_apply, hnorm_eq]

private lemma continuous_log_poissonKernel_neg {w : ℂ} (hw : w ∈ unitDisc) :
    Continuous (fun t : ℝ ↦ Real.log (poissonKernel (-w) t)) :=
  (continuous_poissonKernel_ls (by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw)).log
    fun t ↦ (poissonKernel_pos_of_mem (by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw)
      t).ne'

private lemma intervalIntegral_log_poissonKernel_neg {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log (poissonKernel (-w) t) =
      2 * Real.pi * Real.log (1 - ‖w‖ ^ 2) := by
  have h1mw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
  have hden_ne : ∀ t : ℝ, 1 + starRingEnd ℂ w * unitCircleCurve t ≠ 0 := fun t ↦
    unitDiscMoebiusPos_denom_ne_zero hw (mem_closedBall_zero_iff.mpr (norm_unitCircleCurve t).le)
  have hpt : ∀ t : ℝ,
      Real.log (poissonKernel (-w) t) =
        Real.log (1 - ‖w‖ ^ 2) - 2 * Real.log ‖1 + starRingEnd ℂ w * unitCircleCurve t‖ := by
    intro t
    have hnorm_pos : 0 < ‖1 + starRingEnd ℂ w * unitCircleCurve t‖ := norm_pos_iff.mpr (hden_ne t)
    rw [poissonKernel_neg_eq_div, Real.log_div h1mw_pos.ne' (pow_ne_zero 2 hnorm_pos.ne'),
      Real.log_pow, Nat.cast_ofNat]
  have hcont_den : Continuous (fun t : ℝ ↦ 2 * Real.log ‖1 +
    starRingEnd ℂ w * unitCircleCurve t‖) :=
    continuous_const.mul
      ((((continuous_const.add (continuous_const.mul
        (unitCircleCurve_eq_circleMap ▸ continuous_circleMap 0 1))).norm)).log
        fun t ↦ norm_ne_zero_iff.mpr (hden_ne t))
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_den.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    circleAverage_log_norm_one_add_conj_mul hw, mul_zero, sub_zero]

private lemma intervalIntegrable_log_norm_radialLimit_comp_moebius
    {φ : ℂ → ℂ}
    (hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      volume 0 (2 * Real.pi))
    {w : ℂ} (hw : w ∈ unitDisc) :
    IntervalIntegrable (fun t ↦ Real.log ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖)
      volume 0 (2 * Real.pi) := by
  let h : ℝ → ℝ := fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖
  let g : ℝ → ℝ := fun θ ↦ poissonKernel w θ * h θ
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g, h]
    rw [periodic_poissonKernel_ls w θ, periodic_unitDiscRadialLimit_ls]
  have hg_int0 : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    have h1 := hlog.continuousOn_mul (continuous_poissonKernel_ls hw).continuousOn
    simpa only [g, h, mul_comm] using h1
  have hg_int_shift : IntervalIntegrable g volume (moebiusBoundaryAngle w 0)
      (moebiusBoundaryAngle w 0 + 2 * Real.pi) :=
    hg_per.intervalIntegrable Real.two_pi_pos.ne'
      (show IntervalIntegrable g volume 0 (0 + 2 * Real.pi) by rwa [zero_add]) _ _
  have hle_shift : moebiusBoundaryAngle w 0 ≤ moebiusBoundaryAngle w 0 + 2 * Real.pi := by
    linarith [Real.two_pi_pos]
  have hg_on : IntegrableOn g
      (Ioc (moebiusBoundaryAngle w 0) (moebiusBoundaryAngle w 0 + 2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_shift).mp hg_int_shift
  let σ : ℝ → ℝ := moebiusBoundaryAngle w
  have hσ_sm : StrictMono σ := strictMono_moebiusBoundaryAngle hw
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hσ_img : σ '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (σ 0) (σ 0 + 2 * Real.pi) := by
    have h2pi : σ (2 * Real.pi) = σ 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hσ_sm ht.1, h2pi ▸ hσ_sm.monotone ht.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (σ 0) (σ (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hσ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  rw [← hσ_img] at hg_on
  have h_pull := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
    (hσ_sm.monotone.monotoneOn _) g).mp hg_on
  have h_eq : (fun t ↦ poissonKernel (-w) t • g (σ t)) =
      fun t ↦ h (moebiusBoundaryAngle w t) := by
    ext t
    dsimp only [g, σ]
    rw [smul_eq_mul, ← mul_assoc, mul_comm (poissonKernel (-w) t),
      poissonKernel_moebiusBoundaryAngle_mul hw t, one_mul]
  rw [h_eq] at h_pull
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr h_pull

private lemma neg_poissonDefect_eq_integral_log_weight
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      volume 0 (2 * Real.pi))
    {w : ℂ} (hw : w ∈ unitDisc) :
    let c : ℂ := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w
    let v : ℝ → ℝ := fun t ↦
      ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ * poissonKernel (-w) t / ‖c‖
    IntervalIntegrable (fun t ↦ Real.log (v t)) volume 0 (2 * Real.pi) ∧
      -poissonDefect (deriv φ) w =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log (v t) := by
  intro c v
  have h1mw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  have hderiv_pos : 0 < ‖deriv φ w‖ := norm_pos_iff.mpr (hφ.deriv_ne_zero hw)
  have hc_norm : ‖c‖ = (1 - ‖w‖ ^ 2) * ‖deriv φ w‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mw_pos.le]
  have hc_pos : 0 < ‖c‖ := by rw [hc_norm]; positivity
  have hi1 := intervalIntegrable_log_norm_radialLimit_comp_moebius hlog hw
  have hi2 : IntervalIntegrable (fun t ↦ Real.log (poissonKernel (-w) t)) volume 0 (2 * Real.pi) :=
    (continuous_log_poissonKernel_neg hw).intervalIntegrable _ _
  have hae_log :
      (fun t ↦ Real.log (v t)) =ᵐ[volume]
        fun t ↦ Real.log ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ +
          Real.log (poissonKernel (-w) t) - Real.log ‖c‖ := by
    filter_upwards [ae_comp_moebiusBoundaryAngle hw (ae_unitDiscRadialLimit_deriv_ne_zero hφ)]
      with t ht
    have hnorm_pos : 0 < ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ :=
      norm_pos_iff.mpr ht
    have hpk_pos : 0 < poissonKernel (-w) t := poissonKernel_pos_of_mem hnw t
    dsimp only [v]
    rw [Real.log_div (mul_pos hnorm_pos hpk_pos).ne' hc_pos.ne',
      Real.log_mul hnorm_pos.ne' hpk_pos.ne']
  have hv_int : IntervalIntegrable (fun t ↦ Real.log (v t)) volume 0 (2 * Real.pi) :=
    ((hi1.add hi2).sub (intervalIntegrable_const (c := Real.log ‖c‖))).congr_ae
      (ae_restrict_of_ae hae_log.symm)
  refine ⟨hv_int, ?_⟩
  have hlog_c : Real.log ‖c‖ = Real.log (1 - ‖w‖ ^ 2) + Real.log ‖deriv φ w‖ := by
    rw [hc_norm, Real.log_mul h1mw_pos.ne' hderiv_pos.ne']
  have hper_log : Function.Periodic (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      (2 * Real.pi) := fun θ ↦ by dsimp only; rw [periodic_unitDiscRadialLimit_ls]
  have hpois := integral_poissonKernel_smul_eq_moebiusBoundaryAngle hw hper_log
  simp_rw [smul_eq_mul] at hpois
  have hint_eq :
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log (v t) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel w θ * Real.log ‖unitDiscRadialLimit (deriv φ) θ‖) -
          2 * Real.pi * Real.log ‖deriv φ w‖ := by
    rw [intervalIntegral.integral_congr_ae (hae_log.mono fun _ ht _ ↦ ht),
      intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      ← hpois, intervalIntegral_log_poissonKernel_neg hw, hlog_c]
    ring
  rw [poissonDefect_def, hint_eq, mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne',
    one_mul]
  ring

end MoebiusPrawitzAndLog

/-! ### 2. Chord-arc ball bound, arc-length pullback, and uniform defect bound -/

section UniformDefectBound

private lemma hausdorffMeasure_inter_ball_le_two_mul {D : ℝ} {Γ : Set ℂ}
    (hΓ_comp : IsCompact Γ) (hΓ : IsAhlforsDavidOneRegularSet D Γ) (z₀ : ℂ) {R : ℝ}
    (hR : 0 < R) :
    (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z₀ R) ≤ ENNReal.ofReal (2 * D * R) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  rcases (Γ ∩ Metric.ball z₀ R).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀Γ, hx₀B⟩
  · simp [hemp]
  by_cases hdiam : ENNReal.ofReal (2 * R) ≤ Metric.ediam Γ
  · have hsub : Γ ∩ Metric.ball z₀ R ⊆ Γ ∩ Metric.ball x₀ (2 * R) := by
      intro y ⟨hyΓ, hyB⟩
      refine ⟨hyΓ, Metric.mem_ball.mpr ?_⟩
      calc dist y x₀ ≤ dist y z₀ + dist z₀ x₀ := dist_triangle y z₀ x₀
        _ = dist y z₀ + dist x₀ z₀ := by rw [dist_comm z₀ x₀]
        _ < R + R := add_lt_add (Metric.mem_ball.mp hyB) (Metric.mem_ball.mp hx₀B)
        _ = 2 * R := by ring
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z₀ R)
        ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball x₀ (2 * R)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D * (2 * R) ^ 1) := by
          simpa [Nat.cast_one] using hΓ'.upper_bound hx₀Γ (by positivity) hdiam
      _ = ENNReal.ofReal (2 * D * R) := by ring_nf
  · have hediam_lt : Metric.ediam Γ < ⊤ :=
      lt_top_iff_ne_top.mpr (Metric.isBounded_iff_ediam_ne_top.mp hΓ_comp.isBounded)
    have hd_lt : Metric.diam Γ < 2 * R := by
      have h1 : ENNReal.ofReal (Metric.diam Γ) < ENNReal.ofReal (2 * R) := by
        rw [Metric.diam, ENNReal.ofReal_toReal hediam_lt.ne]
        exact lt_of_not_ge hdiam
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z₀ R)
        ≤ (μH[1] : Measure ℂ) Γ := measure_mono Set.inter_subset_left
      _ ≤ ENNReal.ofReal (D * Metric.diam Γ) :=
          hausdorffMeasure_le_mul_diam_of_isCompact_isAhlforsDavidOneRegularSet hΓ_comp hΓ
      _ ≤ ENNReal.ofReal (2 * D * R) := ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma integrableOn_and_integral_moebiusBoundaryAngle_indicator
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {w : ℂ} (hw : w ∈ unitDisc)
    {S : Set ℂ} (hS : MeasurableSet S) :
    let σ : ℝ → ℝ := moebiusBoundaryAngle w
    let h_S : ℝ → ℝ := fun t ↦
      ‖unitDiscRadialLimit (deriv φ) (σ t)‖ * poissonKernel (-w) t *
        S.indicator (fun _ ↦ (1 : ℝ)) (φ (unitCircleCurve (σ t)))
    IntegrableOn h_S (Ico (0 : ℝ) (2 * Real.pi)) volume ∧
      ∫ t in Ico (0 : ℝ) (2 * Real.pi), h_S t =
        ((μH[1] : Measure ℂ) (γ '' Icc a b ∩ S)).toReal := by
  intro σ h_S
  have _ : IsFiniteMeasure (arcLengthMeasure γ a b) :=
    isFiniteMeasure_arcLengthMeasure hφ.isRectifiableJordanCurve.isRectifiablePath
  let f_S : ℂ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f_S := measurable_const.indicator hS
  have hf_int : Integrable f_S (arcLengthMeasure γ a b) :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        dsimp [f_S]
        by_cases hz : z ∈ S <;> simp [hz])
  have hG_int_Icc := (integrable_arcLengthMeasure_iff_circle hφ f_S).mp hf_int
  let G_S : ℝ → ℝ := fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ * f_S (φ (unitCircleCurve θ))
  have hG_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), G_S θ =
      ((μH[1] : Measure ℂ) (γ '' Icc a b ∩ S)).toReal := by
    have h1 := integral_arcLengthMeasure_eq_circle hφ f_S
    simp only [smul_eq_mul] at h1
    rw [← h1]
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      arcLengthMeasure_eq_curveArcLengthMeasure hφ.isRectifiableJordanCurve,
      curveArcLengthMeasure_def, Measure.restrict_apply hS, inter_comm]
  have hG_per : Function.Periodic G_S (2 * Real.pi) := fun θ ↦ by
    dsimp only [G_S]
    rw [periodic_unitDiscRadialLimit_ls, unitCircleCurve_add_two_pi_ls]
  have hG_int0 : IntervalIntegrable G_S volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
      IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [G_S, smul_eq_mul] using hG_int_Icc
  have hG_int_shift : IntervalIntegrable G_S volume (σ 0) (σ 0 + 2 * Real.pi) :=
    hG_per.intervalIntegrable Real.two_pi_pos.ne'
      (show IntervalIntegrable G_S volume 0 (0 + 2 * Real.pi) by rwa [zero_add]) _ _
  have hle_shift : σ 0 ≤ σ 0 + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hG_on : IntegrableOn G_S (Ioc (σ 0) (σ 0 + 2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_shift).mp hG_int_shift
  have hG_int_shift_eq : ∫ θ in Ioc (σ 0) (σ 0 + 2 * Real.pi), G_S θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G_S θ := by
    rw [← intervalIntegral.integral_of_le hle_shift]
    simpa only [zero_add] using (hG_per.intervalIntegral_add_eq (0 : ℝ) (σ 0)).symm
  have hσ_sm : StrictMono σ := strictMono_moebiusBoundaryAngle hw
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hσ_img : σ '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (σ 0) (σ 0 + 2 * Real.pi) := by
    have h2pi : σ (2 * Real.pi) = σ 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hσ_sm ht.1, h2pi ▸ hσ_sm.monotone ht.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (σ 0) (σ (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hσ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  have h_pull_int : IntegrableOn h_S (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    have h1 := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
      (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
      (hσ_sm.monotone.monotoneOn _) G_S).mp (hσ_img ▸ hG_on)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only [h_S, G_S, f_S, smul_eq_mul]
    ring
  have h_pull_eq : ∫ t in Ioc (0 : ℝ) (2 * Real.pi), h_S t =
      ∫ θ in Ioc (σ 0) (σ 0 + 2 * Real.pi), G_S θ := by
    have h1 := integral_image_eq_integral_abs_deriv_smul
      (s := Ioc (0 : ℝ) (2 * Real.pi)) (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
      (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
      hσ_sm.injective.injOn G_S
    rw [hσ_img] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [abs_of_nonneg (poissonKernel_nonneg hnw t), smul_eq_mul]
    dsimp only [h_S, G_S, f_S]
    ring
  refine ⟨by rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact h_pull_int, ?_⟩
  rw [integral_Ico_eq_integral_Ioc, h_pull_eq, hG_int_shift_eq, hG_eq]

private lemma lavrentiev_ball_weight_bound
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {D : ℝ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hAD : IsAhlforsDavidOneRegularSet D (γ '' Icc a b))
    {w : ℂ} (hw : w ∈ unitDisc) {R : ℝ} (hR : 0 < R) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
      ‖(φ (unitDiscMoebiusPos w (unitCircleCurve t)) - φ w) /
        (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w)‖ < R}) :
    let c : ℂ := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w
    let v : ℝ → ℝ := fun t ↦
      ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ * poissonKernel (-w) t / ‖c‖
    ∫ t in E, v t ≤ 2 * D * R := by
  intro c v
  have hD_pos : 0 < D := (isAhlforsDavidOneRegularSet_iff.mp hAD).pos_constant
  have h1mw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  have hc_norm_pos : 0 < ‖c‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr h1mw_pos.ne') (hφ.deriv_ne_zero hw))
  let g : ℂ → ℂ := fun z ↦ (φ (unitDiscMoebiusPos w z) - φ w) / c
  let S : Set ℂ := Metric.ball (φ w) (R * ‖c‖)
  obtain ⟨hS_int, hS_eq⟩ := integrableOn_and_integral_moebiusBoundaryAngle_indicator hφ hw
    Metric.isOpen_ball.measurableSet
  have hE_Ico : E ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun t ht ↦ (hE_sub ht).1
  have h_eq_on : ∀ t ∈ E,
      v t = (‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ * poissonKernel (-w) t *
        S.indicator (fun _ ↦ (1 : ℝ)) (φ (unitCircleCurve (moebiusBoundaryAngle w t)))) /
          ‖c‖ := fun t ht ↦ by
    have ht_bd : ‖g (unitCircleCurve t)‖ < R := (hE_sub ht).2
    have hmem_S : φ (unitCircleCurve (moebiusBoundaryAngle w t)) ∈ S := by
      rw [unitCircleCurve_moebiusBoundaryAngle hw t, Metric.mem_ball, dist_eq_norm]
      have hmul : φ (unitDiscMoebiusPos w (unitCircleCurve t)) - φ w =
          c * g (unitCircleCurve t) := by
        dsimp only [g]
        rw [mul_div_cancel₀ _ (norm_pos_iff.mp hc_norm_pos)]
      rw [hmul, norm_mul, mul_comm ‖c‖]
      exact mul_lt_mul_of_pos_right ht_bd hc_norm_pos
    dsimp only [v]
    simp [hmem_S]
  have h_nn_num : ∀ t : ℝ,
      0 ≤ ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ * poissonKernel (-w) t *
        S.indicator (fun _ ↦ (1 : ℝ)) (φ (unitCircleCurve (moebiusBoundaryAngle w t))) :=
    fun t ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (poissonKernel_nonneg hnw t))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h_int_E : ∫ t in E, v t =
      (∫ t in E, ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ *
        poissonKernel (-w) t *
        (Metric.ball (φ w) (R * ‖c‖)).indicator (fun _ ↦ (1 : ℝ))
          (φ (unitCircleCurve (moebiusBoundaryAngle w t)))) /
          ‖c‖ := by
    rw [setIntegral_congr_fun (μ := volume) hE_meas h_eq_on, integral_div]
  have h_mono_num := setIntegral_mono_set hS_int (Eventually.of_forall h_nn_num)
    (Eventually.of_forall hE_Ico)
  rw [hS_eq] at h_mono_num
  have h_haus := hausdorffMeasure_inter_ball_le_two_mul
    hφ.isRectifiableJordanCurve.isCompact_image hAD (φ w) (mul_pos hR hc_norm_pos)
  have h_toReal : ((μH[1] : Measure ℂ) (γ '' Icc a b ∩ Metric.ball (φ w) (R * ‖c‖))).toReal ≤
      2 * D * (R * ‖c‖) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_haus).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have h_div : ((μH[1] : Measure ℂ) (γ '' Icc a b ∩ Metric.ball (φ w) (R * ‖c‖))).toReal /
      ‖c‖ ≤ 2 * D * R :=
    (div_le_iff₀ hc_norm_pos).mpr (by linarith)
  calc ∫ t in E, v t
      = (∫ t in E, ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ *
          poissonKernel (-w) t *
          (Metric.ball (φ w) (R * ‖c‖)).indicator (fun _ ↦ (1 : ℝ))
            (φ (unitCircleCurve (moebiusBoundaryAngle w t)))) / ‖c‖ := h_int_E
    _ ≤ ((μH[1] : Measure ℂ) (γ '' Icc a b ∩ Metric.ball (φ w) (R * ‖c‖))).toReal / ‖c‖ :=
        div_le_div_of_nonneg_right h_mono_num hc_norm_pos.le
    _ ≤ 2 * D * R := h_div

private lemma poissonDefect_neg_le_lavrentievLogBound
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {D : ℝ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hAD : IsAhlforsDavidOneRegularSet D (γ '' Icc a b))
    (hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      volume 0 (2 * Real.pi))
    {w : ℂ} (hw : w ∈ unitDisc) :
    -poissonDefect (deriv φ) w ≤
      (2 * Real.pi)⁻¹ * lavrentievLogBound prawitzQuarterConst (4 * D) := by
  have hD_pos : 0 < D := (isAhlforsDavidOneRegularSet_iff.mp hAD).pos_constant
  have h1mw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  set c : ℂ := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv φ w
  have hc_norm_pos : 0 < ‖c‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr h1mw_pos.ne') (hφ.deriv_ne_zero hw))
  set g : ℂ → ℂ := fun z ↦ (φ (unitDiscMoebiusPos w z) - φ w) / c
  have hg_sch : IsSchlicht g := isSchlicht_moebiusNorm hφ hw
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) := continuousOn_moebiusNorm hφ w hw
  have hg_prawitz := integral_norm_rpow_quarter_le_of_isSchlicht hg_sch hg_cont
  set v : ℝ → ℝ := fun t ↦
    ‖unitDiscRadialLimit (deriv φ) (moebiusBoundaryAngle w t)‖ * poissonKernel (-w) t / ‖c‖
  have hv_nn : ∀ t : ℝ, 0 ≤ v t := fun t ↦
    div_nonneg (mul_nonneg (norm_nonneg _) (poissonKernel_nonneg hnw t)) hc_norm_pos.le
  obtain ⟨hv_univ_int, _⟩ :=
    integrableOn_and_integral_moebiusBoundaryAngle_indicator hφ hw MeasurableSet.univ
  have hv_int : IntegrableOn v (Ico (0 : ℝ) (2 * Real.pi)) volume :=
    IntegrableOn.congr_fun (hv_univ_int.div_const ‖c‖)
      (fun t _ ↦ by dsimp only [v]; simp) measurableSet_Ico
  have hfnorm_cont : Continuous (fun t : ℝ ↦ ‖g (unitCircleCurve t)‖) :=
    (hg_cont.comp_continuous (unitCircleCurve_eq_circleMap ▸ continuous_circleMap 0 1)
      fun t ↦ mem_closedBall_zero_iff.mpr (norm_unitCircleCurve t).le).norm
  have hB0 : ∫ t in {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ‖g (unitCircleCurve t)‖ < 2}, v t ≤ 4 * D := by
    have hm : MeasurableSet {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ‖g (unitCircleCurve t)‖ < 2} :=
      measurableSet_Ico.inter (hfnorm_cont.measurable measurableSet_Iio)
    exact (lavrentiev_ball_weight_bound hφ hAD hw zero_lt_two hm Subset.rfl).trans_eq (by ring)
  have hBk : ∀ k : ℕ, 1 ≤ k →
      ∫ t in {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        2 ^ k ≤ ‖g (unitCircleCurve t)‖ ∧ ‖g (unitCircleCurve t)‖ < 2 ^ (k + 1)},
        v t ≤ (4 * D) * 2 ^ k := by
    intro k _
    have hm : MeasurableSet {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        2 ^ k ≤ ‖g (unitCircleCurve t)‖ ∧ ‖g (unitCircleCurve t)‖ < 2 ^ (k + 1)} :=
      measurableSet_Ico.inter
        ((hfnorm_cont.measurable measurableSet_Ici).inter
          (hfnorm_cont.measurable measurableSet_Iio))
    have hsub : {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        2 ^ k ≤ ‖g (unitCircleCurve t)‖ ∧ ‖g (unitCircleCurve t)‖ < 2 ^ (k + 1)} ⊆
        {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ‖g (unitCircleCurve t)‖ < 2 ^ (k + 1)} :=
      fun t ht ↦ ⟨ht.1, ht.2.2⟩
    exact (lavrentiev_ball_weight_bound hφ hAD hw (by positivity) hm hsub).trans_eq
      (by rw [pow_succ]; ring)
  obtain ⟨hposlog_int, hposlog_le⟩ :=
    integral_log_pos_le_of_dyadic_tail_bound hg_cont hg_prawitz hv_int
      (Eventually.of_forall hv_nn) (by positivity) hB0 hBk
  have hposlog_ii : IntervalIntegrable (fun t ↦ max (0 : ℝ) (Real.log (v t)))
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
      IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hposlog_int.congr_fun (fun t _ ↦ by simp [Real.posLog_def]) measurableSet_Ico
  obtain ⟨hlogv_int, hdefect_eq⟩ := neg_poissonDefect_eq_integral_log_weight hφ hlog hw
  rw [hdefect_eq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  exact (intervalIntegral.integral_mono_on Real.two_pi_pos.le hlogv_int hposlog_ii
    fun t _ ↦ le_max_right _ _).trans hposlog_le

end UniformDefectBound

/-! ### 3. Radial boundary limit zero and Lavrentiev's outer-derivative theorem -/

section LavrentievMain

private lemma ae_tendsto_poissonDefect_deriv_radial_zero
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)
      volume 0 (2 * Real.pi)) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      Tendsto (fun r : ℝ ↦ poissonDefect (deriv φ) (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have hae_lim := ae_tendsto_unitDiscRadialLimit_of_hardyOne_Icc hφ'_diff hφ'_bd
  have hae_nz : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      unitDiscRadialLimit (deriv φ) θ ≠ 0 :=
    ae_restrict_of_ae (ae_unitDiscRadialLimit_deriv_ne_zero hφ)
  have hae_stolz := ae_tendsto_poissonIntegral_diskStolzAngle hlog
  filter_upwards [hae_lim, hae_nz, hae_stolz] with θ hθ_lim hθ_nz hθ_stolz
  have hnorm_nz : ‖unitDiscRadialLimit (deriv φ) θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ_nz
  have hlog_lim : Tendsto (fun r : ℝ ↦ Real.log ‖deriv φ (scaledCircleCurve r θ)‖)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)) :=
    ((Real.continuousAt_log hnorm_nz).comp continuous_norm.continuousAt).tendsto.comp hθ_lim
  have hrad_stolz : Tendsto (fun r : ℝ ↦ scaledCircleCurve r θ) (nhdsWithin (1 : ℝ) (Iio 1))
      (𝓝[diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ)] (unitCircleCurve θ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * unitCircleCurve θ)
          (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitCircleCurve θ)) := by
        simpa only [Complex.ofReal_one, one_mul] using
          ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
            tendsto_const_nhds
      simpa only [scaledCircleCurve_apply, unitCircleCurve_apply] using h1
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 - 1 / 2 : ℝ) < 1)] with r hr
      refine radialSegment_subset_diskStolzAngle (by positivity : (0 : ℝ) < Real.pi / 4)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (norm_unitCircleCurve θ) ?_
      refine ⟨r, hr, ?_⟩
      simp only [scaledCircleCurve_apply, unitCircleCurve_apply]
  have hpois_lim : Tendsto (fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel (scaledCircleCurve r θ) t * Real.log ‖unitDiscRadialLimit (deriv φ) t‖)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (Real.log ‖unitDiscRadialLimit (deriv φ) θ‖)) := by
    have hst := (hθ_stolz (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2)
      (by norm_num)).comp hrad_stolz
    simpa only [Function.comp_def, smul_eq_mul] using hst
  simpa only [poissonDefect_def, sub_self] using hlog_lim.sub hpois_lim

/-- **Lavrentiev's Outer-Derivative Theorem (Poisson Defect Vanishing)** (under standard Lean
axioms): for any Carathéodory–Riemann conformal Jordan parametrization $\varphi :
\overline{\mathbb{D}} \to \overline{\Omega}$ of a Jordan domain $\Omega$ bounded by a Lavrentiev
(chord-arc) curve $\gamma$ on $[a, b]$, the Poisson defect `PaperLib.SmirnovDomains.poissonDefect
(deriv φ)`
vanishes identically on `unitDisc`. -/
theorem poissonDefect_deriv_eq_zero_of_isLavrentievCurve
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hγ : IsLavrentievCurve γ a b) :
    ∀ w ∈ unitDisc, poissonDefect (deriv φ) w = 0 := by
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_nz : ∀ w ∈ unitDisc, deriv φ w ≠ 0 := fun _ hw ↦ hφ.deriv_ne_zero hw
  have hφ'_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  obtain ⟨hlog, hdefect_le⟩ := poissonDefect_le_zero_of_hardyOne hφ'_diff hφ'_bd hφ'_nz
  have hharm : InnerProductSpace.HarmonicOnNhd (poissonDefect (deriv φ)) unitDisc :=
    harmonicOnNhd_poissonDefect hφ'_diff hφ'_nz hlog
  obtain ⟨D, hAD⟩ := isAhlforsDavidOneRegularSet_of_isLavrentievCurve hγ
  set B : ℝ := (2 * Real.pi)⁻¹ * lavrentievLogBound prawitzQuarterConst (4 * D)
  have hbd : ∃ B₀ : ℝ, ∀ w ∈ unitDisc, |poissonDefect (deriv φ) w| ≤ B₀ := by
    refine ⟨B, fun w hw ↦ ?_⟩
    have hle0 := hdefect_le w hw
    have hneg_le := poissonDefect_neg_le_lavrentievLogBound hφ hAD hlog hw
    rw [abs_of_nonpos hle0]
    exact hneg_le
  exact eq_zero_of_bounded_harmonicOnNhd_ae_tendsto_radial_zero hharm hbd
    (ae_tendsto_poissonDefect_deriv_radial_zero hφ hlog)

/-- **Lavrentiev's Outer-Derivative Theorem** (under standard Lean axioms): for any
Carathéodory–Riemann conformal Jordan parametrization $\varphi : \overline{\mathbb{D}} \to
\overline{\Omega}$ of a Jordan domain $\Omega$ bounded by a Lavrentiev (chord-arc) curve $\gamma$
on $[a, b]$, `deriv φ` is an outer function (`PaperLib.SmirnovDomains.IsOuterFunction`) on
`unitDisc`. -/
theorem isOuterFunction_deriv_of_isLavrentievCurve
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    (hγ : IsLavrentievCurve γ a b) :
    IsOuterFunction (deriv φ) := by
  have hφ'_diff : DifferentiableOn ℂ (deriv φ) unitDisc :=
    hφ.differentiableOn.deriv isOpen_unitDisc
  have hφ'_nz : ∀ w ∈ unitDisc, deriv φ w ≠ 0 := fun _ hw ↦ hφ.deriv_ne_zero hw
  have hφ'_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  obtain ⟨hlog, -⟩ := poissonDefect_le_zero_of_hardyOne hφ'_diff hφ'_bd hφ'_nz
  rw [isOuterFunction_iff]
  exact ⟨hφ'_diff, hφ'_nz,
    ae_tendsto_unitDiscRadialLimit_of_hardyOne_Icc hφ'_diff hφ'_bd,
    ae_restrict_of_ae (ae_unitDiscRadialLimit_deriv_ne_zero hφ),
    hlog,
    poissonDefect_deriv_eq_zero_of_isLavrentievCurve hφ hγ⟩

/-- Non-vacuity witness under standard Lean axioms: the derivative of the identity
parametrization of the unit disc is an outer function. -/
example :
    IsOuterFunction (deriv (id : ℂ → ℂ)) :=
  isOuterFunction_deriv_of_isLavrentievCurve
    isConformalJordanParametrization_unitCircleCurve_id isLavrentievCurve_unitCircleCurve

end LavrentievMain

end PaperLib.SmirnovDomains

end
