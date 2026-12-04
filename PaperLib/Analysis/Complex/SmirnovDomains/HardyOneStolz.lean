/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Nontangential Stolz Convergence (Fatou Theorem) for $H^1(\mathbb{D})$

This module proves Fatou's nontangential Stolz-angle convergence theorem for Poisson integrals of
$L^1([0, 2\pi])$ Banach-valued functions
(`PaperLib.SmirnovDomains.ae_tendsto_poissonIntegral_diskStolzAngle`) and
for functions in $H^1(\mathbb{D})$
(`PaperLib.SmirnovDomains.ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne`)
under standard Lean axioms.

## Main results

* `PaperLib.SmirnovDomains.ae_tendsto_poissonIntegral_diskStolzAngle`: Fatou's
  nontangential Stolz-angle convergence for Poisson integrals of $L^1([0, 2\pi])$ maps.
* `PaperLib.SmirnovDomains.ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne`: a.e.
  nontangential boundary limits for functions in $H^1(\mathbb{D})$.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Theorem 1.3 & Ch. 2.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Ch. 11.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

private lemma poissonKernel_eq_root_poissonKernel (w : ℂ) (θ : ℝ) :
    poissonKernel w θ = _root_.poissonKernel 0 w (circleMap 0 1 θ) := by
  rw [poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero,
    abs_one, one_pow, circleMap, zero_add, Complex.ofReal_one, one_mul]

private noncomputable def periodicExt2Pi {E : Type*} (φ : ℝ → E) (t : ℝ) : E :=
  φ (toIocMod Real.two_pi_pos 0 t)

private lemma periodicExt2Pi_periodic {E : Type*} (φ : ℝ → E) :
    Function.Periodic (periodicExt2Pi φ) (2 * Real.pi) := fun t ↦ by
  simp only [periodicExt2Pi, toIocMod, toIocDiv_add_right]
  congr 1
  simp only [add_smul, one_smul]
  ring

private lemma periodicExt2Pi_eq_self {E : Type*} (φ : ℝ → E) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
    periodicExt2Pi φ t = φ t := by
  simp only [periodicExt2Pi]
  congr 1
  exact (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa using ht)

private lemma periodicExt2Pi_eq_sub_zsmul {E : Type*} (φ : ℝ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) :
    periodicExt2Pi φ t = φ (t - (k : ℝ) * (2 * Real.pi)) := by
  have hmem : t - (k : ℝ) * (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdiv : toIocDiv Real.two_pi_pos 0 t = k :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc Real.two_pi_pos (by
      simpa only [zero_add, zsmul_eq_mul] using hmem)
  simp only [periodicExt2Pi, toIocMod, hdiv, zsmul_eq_mul]

private lemma integrableOn_periodicExt2Pi_Ioc {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hφ : IntervalIntegrable φ volume 0 (2 * Real.pi)) (k : ℤ) :
    IntegrableOn (periodicExt2Pi φ)
      (Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) volume := by
  have hshift : IntervalIntegrable (fun t : ℝ ↦ φ (t - (k : ℝ) * (2 * Real.pi))) volume
      ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
    rw [show ((k : ℝ) + 1) * (2 * Real.pi) = 2 * Real.pi + (k : ℝ) * (2 * Real.pi) by ring]
    simpa only [zero_add] using hφ.comp_sub_right ((k : ℝ) * (2 * Real.pi))
  have hle : (k : ℝ) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
    linarith [Real.two_pi_pos]
  have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hshift
  refine hIoc.congr_fun (fun t ht ↦ (periodicExt2Pi_eq_sub_zsmul φ k ht).symm) measurableSet_Ioc

private lemma locallyIntegrable_periodicExt2Pi {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hφ : IntervalIntegrable φ volume 0 (2 * Real.pi)) :
    LocallyIntegrable (periodicExt2Pi φ) volume := by
  have hcompact : ∀ K : Set ℝ, IsCompact K → IntegrableOn (periodicExt2Pi φ) K volume := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 / (2 * Real.pi))
    have hN_pos : 0 < (N : ℝ) := by
      have : 0 ≤ max R 0 / (2 * Real.pi) := div_nonneg (le_max_right _ _) Real.two_pi_pos.le
      exact this.trans_lt hN
    have hK_sub : K ⊆ ⋃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      intro x hx
      have hxR : |x| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR hx
      have hx_bd : |x| < (N : ℝ) * (2 * Real.pi) := by
        have := (div_lt_iff₀ Real.two_pi_pos).mp hN
        linarith [le_max_left R 0]
      let k : ℤ := ⌈x / (2 * Real.pi)⌉ - 1
      have hk_gt : (k : ℝ) * (2 * Real.pi) < x := by
        have h2 : (k : ℝ) < x / (2 * Real.pi) := by
          have hlt : (⌈x / (2 * Real.pi)⌉ : ℝ) - 1 < x / (2 * Real.pi) := by
            linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))]
          simpa [k] using hlt
        exact (lt_div_iff₀ Real.two_pi_pos).mp h2
      have hk_le : x ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
        have hle : x / (2 * Real.pi) ≤ (k : ℝ) + 1 := by
          dsimp [k]; push_cast; linarith [Int.le_ceil (x / (2 * Real.pi))]
        exact (div_le_iff₀ Real.two_pi_pos).mp hle
      have hk_mem : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]
        have hlt_neg : -(N : ℝ) < x / (2 * Real.pi) := by
          rw [lt_div_iff₀ Real.two_pi_pos]; linarith [(abs_lt.mp hx_bd).1]
        have hlt_pos : x / (2 * Real.pi) < (N : ℝ) := by
          rw [div_lt_iff₀ Real.two_pi_pos]; exact (abs_lt.mp hx_bd).2
        have hk1 : -(N : ℤ) ≤ k := by
          have h1 : (-(N : ℤ) : ℝ) < (⌈x / (2 * Real.pi)⌉ : ℝ) := by
            push_cast; exact hlt_neg.trans_le (Int.le_ceil _)
          have h2 : -(N : ℤ) < ⌈x / (2 * Real.pi)⌉ := by exact_mod_cast h1
          omega
        have hk2 : k ≤ (N : ℤ) := by
          have h1 : x / (2 * Real.pi) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hlt_pos.le
          have h2 : ⌈x / (2 * Real.pi)⌉ ≤ (N : ℤ) := Int.ceil_le.mpr h1
          omega
        exact ⟨hk1, hk2⟩
      exact mem_biUnion hk_mem ⟨hk_gt, hk_le⟩
    have hunion : ∀ s : Finset ℤ,
        IntegrableOn (periodicExt2Pi φ)
          (⋃ k ∈ s, Ioc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | @insert a s _ ih =>
        simpa only [Finset.set_biUnion_insert] using
          (integrableOn_periodicExt2Pi_Ioc hφ a).union ih
    exact (hunion _).mono_set hK_sub
  exact fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
    hcompact (closedBall x 1) (isCompact_closedBall x 1)⟩

private lemma poissonKernel_periodic (w : ℂ) :
    Function.Periodic (poissonKernel w) (2 * Real.pi) := fun θ ↦ by
  simp only [poissonKernel_def,
    show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma poissonKernel_diskStolz_bound {α ρ : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2))
    {θ₀ : ℝ} {w : ℂ} (hw : w ∈ diskStolzAngle α ρ (unitCircleCurve θ₀))
    (hclose : ‖w - unitCircleCurve θ₀‖ ≤ Real.cos α)
    {θ : ℝ} (hθ : θ ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    poissonKernel w θ ≤
      (2 * ((Real.pi / 2) * (1 + 4 / Real.cos α)) ^ 2) * (1 - ‖w‖) /
        ((1 - ‖w‖) ^ 2 + (θ - θ₀) ^ 2) := by
  set ξ : ℂ := unitCircleCurve θ₀
  set h : ℝ := 1 - ‖w‖
  have hw_mem := mem_diskStolzAngle_iff.mp hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_mem.1
  have hh_pos : 0 < h := sub_pos.mpr hw1
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve θ₀
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
  set u : ℂ := w / ξ
  have h1mu_norm : ‖1 - u‖ = ‖w - ξ‖ := by
    rw [show 1 - u = (ξ - w) / ξ by dsimp [u]; rw [one_sub_div hξ0], norm_div, hξ_norm,
      div_one, norm_sub_rev]
  have hre_ge : ‖w - ξ‖ * Real.cos α ≤ (1 - u).re := by
    have hcos_ge : Real.cos α ≤ Real.cos (Complex.arg (1 - u)) := by
      rw [← Real.cos_abs (Complex.arg (1 - u))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hw_mem.2.1.le.trans (hα.2.le.trans (by linarith [Real.pi_pos]))⟩
        ⟨hα.1.le, hα.2.le.trans (by linarith [Real.pi_pos])⟩ hw_mem.2.1.le
    rw [← Complex.norm_mul_cos_arg (1 - u), h1mu_norm]
    exact mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _)
  have h1mw_sq : 1 - ‖w‖ ^ 2 = 2 * (1 - u).re - ‖1 - u‖ ^ 2 := by
    rw [show ‖w‖ = ‖u‖ by rw [norm_div, hξ_norm, div_one]]
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]; ring
  have hsq_le : ‖1 - u‖ ^ 2 ≤ Real.cos α * ‖w - ξ‖ := by
    rw [h1mu_norm, sq]; exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  have hw_xi_le : ‖w - ξ‖ ≤ (2 / Real.cos α) * h := by
    have h1 : ‖w - ξ‖ * Real.cos α ≤ 1 - ‖w‖ ^ 2 := by linarith
    have h2 : 1 - ‖w‖ ^ 2 ≤ 2 * h := by dsimp [h]; nlinarith [norm_nonneg w]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcos_pos]
    linarith
  set Cα : ℝ := 2 / Real.cos α
  set K₁ : ℝ := 1 + 2 * Cα
  have hK₁_pos : 0 < K₁ := by dsimp [K₁, Cα]; positivity
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have heθ_norm : ‖eθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have heθ_h : h ≤ ‖eθ - w‖ := by
    dsimp [h]; rw [← heθ_norm]; exact norm_sub_norm_le eθ w
  have hK₁_bd : h + ‖eθ - ξ‖ ≤ K₁ * ‖eθ - w‖ := by
    by_cases hcase : 2 * ‖w - ξ‖ ≤ ‖eθ - ξ‖
    · have hhalf : ‖eθ - ξ‖ ≤ 2 * ‖eθ - w‖ := by
        have htri : ‖eθ - ξ‖ ≤ ‖eθ - w‖ + ‖w - ξ‖ := by
          have : eθ - ξ = (eθ - w) + (w - ξ) := by abel
          exact (congrArg norm this).trans_le (norm_add_le _ _)
        linarith
      have hCα_ge : 2 ≤ Cα := by
        dsimp [Cα]; exact (le_div_iff₀ hcos_pos).mpr (by linarith [Real.cos_le_one α])
      have hK₁_ge : 3 ≤ K₁ := by dsimp [K₁]; linarith
      nlinarith [norm_nonneg (eθ - w)]
    · push Not at hcase
      have hlt : ‖eθ - ξ‖ ≤ 2 * Cα * h := (hcase.le).trans (by
        have := mul_le_mul_of_nonneg_left hw_xi_le zero_le_two; linarith)
      have hmul : 2 * Cα * h ≤ 2 * Cα * ‖eθ - w‖ :=
        mul_le_mul_of_nonneg_left heθ_h (by dsimp [Cα]; positivity)
      dsimp [K₁]; linarith
  have hchord : (2 / Real.pi) * |θ - θ₀| ≤ ‖eθ - ξ‖ := by
    have hfac : eθ - ξ = ξ * (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
      simp only [eθ, ξ, unitCircleCurve_apply, mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    rw [hfac, norm_mul, hξ_norm, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs (2 * Real.sin ((θ - θ₀) / 2)), abs_mul, abs_two]
    have hjor : (2 / Real.pi) * (|θ - θ₀| / 2) ≤ Real.sin (|θ - θ₀| / 2) :=
      Real.mul_le_sin (by positivity) (by
        have : |θ - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        linarith)
    have hsin_eq : |Real.sin ((θ - θ₀) / 2)| = Real.sin (|θ - θ₀| / 2) := by
      rcases le_or_gt 0 (θ - θ₀) with hs0 | hs0
      · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [hθ.2]))]
      · rw [abs_of_neg hs0, show (θ - θ₀) / 2 = -(-(θ - θ₀) / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1]))]
    rw [hsin_eq]
    linarith
  have hpi2 : (2 / Real.pi) ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  have hsum_le : (2 / Real.pi) * (h + |θ - θ₀|) ≤ K₁ * ‖eθ - w‖ := by
    calc (2 / Real.pi) * (h + |θ - θ₀|)
        = (2 / Real.pi) * h + (2 / Real.pi) * |θ - θ₀| := by ring
      _ ≤ 1 * h + ‖eθ - ξ‖ := add_le_add (mul_le_mul_of_nonneg_right hpi2 hh_pos.le) hchord
      _ = h + ‖eθ - ξ‖ := by ring
      _ ≤ K₁ * ‖eθ - w‖ := hK₁_bd
  set A : ℝ := (Real.pi / 2) * (1 + 4 / Real.cos α)
  have hA_eq : A = (Real.pi / 2) * K₁ := by dsimp [A, K₁, Cα]; ring
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hden_ge : (h ^ 2 + (θ - θ₀) ^ 2) / A ^ 2 ≤ ‖eθ - w‖ ^ 2 := by
    have h1 : (h + |θ - θ₀|) / A ≤ ‖eθ - w‖ := by
      rw [div_le_iff₀ hA_pos, hA_eq]
      calc h + |θ - θ₀| = (Real.pi / 2) * ((2 / Real.pi) * (h + |θ - θ₀|)) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * (K₁ * ‖eθ - w‖) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ‖eθ - w‖ * (Real.pi / 2 * K₁) := by ring
    have hsq1 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow] at hsq1
    have hsq2 : h ^ 2 + (θ - θ₀) ^ 2 ≤ (h + |θ - θ₀|) ^ 2 := by
      rw [add_sq, sq_abs]
      linarith [mul_nonneg hh_pos.le (abs_nonneg (θ - θ₀))]
    exact (div_le_div_of_nonneg_right hsq2 (sq_nonneg A)).trans hsq1
  have hpos_den : 0 < h ^ 2 + (θ - θ₀) ^ 2 := by positivity
  rw [poissonKernel_def]
  calc (1 - ‖w‖ ^ 2) / ‖eθ - w‖ ^ 2
      ≤ (2 * h) / ((h ^ 2 + (θ - θ₀) ^ 2) / A ^ 2) :=
        div_le_div₀ (by positivity) (by dsimp [h]; nlinarith [norm_nonneg w])
          (div_pos hpos_den (sq_pos_of_pos hA_pos)) hden_ge
    _ = (2 * A ^ 2) * h / (h ^ 2 + (θ - θ₀) ^ 2) := by
        field_simp [hpos_den.ne', hA_pos.ne']

/-- **Fatou Stolz convergence for Poisson integrals**: for any interval-integrable function
$\varphi : \mathbb{R} \to E$ on $[0, 2\pi]$ valued in a Banach space $E$, its Poisson integral
converges nontangentially inside every unit-disc Stolz angle to $\varphi(\theta_0)$ for
almost every $\theta_0 \in [0, 2\pi]$. -/
theorem ae_tendsto_poissonIntegral_diskStolzAngle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E}
    (hφ : IntervalIntegrable φ volume 0 (2 * Real.pi)) :
    ∀ᵐ θ₀ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
        Tendsto (fun w : ℂ ↦
          (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • φ θ)
          (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀)) (𝓝 (φ θ₀)) := by
  let ψ : ℝ → E := periodicExt2Pi φ
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := periodicExt2Pi_periodic φ
  have hψ_loc : LocallyIntegrable ψ volume := locallyIntegrable_periodicExt2Pi hφ
  have hae_leb : ∀ᵐ θ₀ ∂volume,
      Tendsto (fun r : ℝ ↦ ⨍ t in closedBall θ₀ r, ‖ψ t - ψ θ₀‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hψ_loc
  have hae_Ioo : ∀ᵐ θ₀ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      θ₀ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae hae_leb, hae_Ioo] with θ₀ hleb hθ₀
  have hψθ₀ : ψ θ₀ = φ θ₀ := periodicExt2Pi_eq_self φ (Ioo_subset_Ioc_self hθ₀)
  intro α hα ρ hρ
  set ξ : ℂ := unitCircleCurve θ₀
  set Cα : ℝ := 2 * ((Real.pi / 2) * (1 + 4 / Real.cos α)) ^ 2
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
  have hCα_pos : 0 < Cα := by dsimp [Cα]; positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' : ℝ := ε / (16 * Cα + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε'_pos))
  set δ : ℝ := min (Real.pi / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hδ₀_pos)
  have hδ_pi : δ < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hball_le : ∀ {r : ℝ}, 0 < r → r ≤ δ →
      ∫ t in closedBall θ₀ r, ‖ψ t - ψ θ₀‖ ≤ 2 * r * ε' := fun {r} hr0 hrδ ↦ by
    have havg : ⨍ t in closedBall θ₀ r, ‖ψ t - ψ θ₀‖ ∂volume < ε' := hδ₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr0]
      linarith [min_le_right (Real.pi / 2) (δ₀ / 2)], hr0⟩
    rw [setAverage_eq, Measure.real_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, inv_mul_lt_iff₀ (by positivity)] at havg
    exact havg.le.trans_eq (by ring)
  have hψ_Icc : IntegrableOn (fun θ ↦ ‖ψ θ - ψ θ₀‖)
      (Icc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
    ((hψ_loc.integrableOn_isCompact isCompact_Icc).sub (integrableOn_const
      (hs := measure_Icc_lt_top.ne))).norm
  set I_tot : ℝ := ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), ‖ψ θ - ψ θ₀‖
  have hI_tot_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  set h_cut : ℝ := min (δ / 2) ((Real.pi * ε * δ ^ 2) / (Cα * (I_tot + 1)))
  have hh_cut_pos : 0 < h_cut :=
    lt_min (half_pos hδ_pos) (div_pos (by positivity) (mul_pos hCα_pos (by linarith)))
  refine ⟨min (Real.cos α) h_cut, lt_min hcos_pos hh_cut_pos, fun w hw hclose ↦ ?_⟩
  rw [Complex.dist_eq] at hclose
  rw [dist_eq_norm]
  have hw_mem := mem_diskStolzAngle_iff.mp hw
  have hw_ball : w ∈ unitDisc := unitDisc_eq_ball.symm ▸ hw_mem.1
  have hclose_cos : ‖w - ξ‖ ≤ Real.cos α := hclose.le.trans (min_le_left _ _)
  set h : ℝ := 1 - ‖w‖
  have hh_pos : 0 < h := sub_pos.mpr (mem_unitDisc_iff.mp hw_ball)
  have hh_le_cut : h < h_cut := by
    have : h ≤ ‖w - ξ‖ := by
      dsimp [h]; rw [← norm_unitCircleCurve θ₀, norm_sub_rev]; exact norm_sub_norm_le ξ w
    exact this.trans_lt (hclose.trans_le (min_le_right _ _))
  have hh_lt_delta : h < δ := hh_le_cut.trans_le ((min_le_left _ _).trans (by linarith))
  have hper_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • φ θ =
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), poissonKernel w θ • ψ θ := by
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • φ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • ψ θ := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by
        dsimp only [ψ]; rw [periodicExt2Pi_eq_self φ hθ]
    rw [hcongr]
    have hg_per : Function.Periodic (fun θ ↦ poissonKernel w θ • ψ θ) (2 * Real.pi) :=
      fun θ ↦ by simp only [hψ_per θ, poissonKernel_periodic w θ]
    simpa [show (θ₀ - Real.pi) + 2 * Real.pi = θ₀ + Real.pi by ring] using
      hg_per.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
  have hker_int : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), poissonKernel w θ =
      2 * Real.pi := by
    have h1 := (poissonKernel_periodic w).intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
    rw [zero_add, show (θ₀ - Real.pi) + 2 * Real.pi = θ₀ + Real.pi by ring] at h1
    have havg := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := 1) (w := w)
      (by simpa [abs_one] using hw_mem.1)
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_one₀ Real.two_pi_pos.ne'] at havg
    rw [← h1]
    conv_rhs => rw [havg]
    exact congrArg (fun f : ℝ → ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)
      (funext (poissonKernel_eq_root_poissonKernel w))
  have hK_cont : Continuous (poissonKernel w) := by
    rw [show poissonKernel w =
        fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 from
      funext fun θ ↦ poissonKernel_def w θ]
    refine continuous_const.div (((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I) - w).norm).pow 2) fun θ ↦ ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
    have hn := congrArg norm heq
    rw [Complex.norm_exp_ofReal_mul_I] at hn
    linarith [mem_unitDisc_iff.mp hw_ball]
  have hprod_int_Icc : IntegrableOn (fun θ ↦ poissonKernel w θ • (ψ θ - ψ θ₀))
      (Icc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume := by
    obtain ⟨MK, hMK⟩ :=
      (isCompact_Icc (a := θ₀ - Real.pi) (b := θ₀ + Real.pi)).exists_bound_of_continuousOn
        hK_cont.continuousOn
    refine (hψ_Icc.const_mul MK).mono' ?_ ((ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ ?_)
    · exact hK_cont.aestronglyMeasurable.smul
        ((hψ_loc.integrableOn_isCompact isCompact_Icc).aestronglyMeasurable.sub
          aestronglyMeasurable_const)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hMK θ hθ) (norm_nonneg _)
  have hdiff_eq :
      (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • φ θ) - φ θ₀ =
        (2 * Real.pi)⁻¹ •
          ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ • (ψ θ - ψ θ₀) := by
    have hpi_le : θ₀ - Real.pi ≤ θ₀ + Real.pi := by linarith [Real.pi_pos]
    have h1_int : IntervalIntegrable (fun θ ↦ poissonKernel w θ • ψ θ) volume
        (θ₀ - Real.pi) (θ₀ + Real.pi) := by
      have hi1 :=
        hψ_loc.integrableOn_isCompact (isCompact_Icc (a := θ₀ - Real.pi) (b := θ₀ + Real.pi))
      obtain ⟨MK, hMK⟩ :=
        (isCompact_Icc (a := θ₀ - Real.pi) (b := θ₀ + Real.pi)).exists_bound_of_continuousOn
          hK_cont.continuousOn
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi_le).mpr <|
        (hi1.norm.const_mul MK).mono' (hK_cont.aestronglyMeasurable.smul hi1.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hMK θ hθ) (norm_nonneg _))
    have h2_int : IntervalIntegrable (fun θ ↦ poissonKernel w θ • ψ θ₀) volume
        (θ₀ - Real.pi) (θ₀ + Real.pi) :=
      (hK_cont.smul continuous_const).intervalIntegrable _ _
    have hconst : (2 * Real.pi)⁻¹ • ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        poissonKernel w θ • ψ θ₀ = ψ θ₀ := by
      rw [intervalIntegral.integral_smul_const, hker_int, ← mul_smul,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    rw [hper_eq, ← hψθ₀]
    conv_lhs => rhs; rw [← hconst]
    rw [← smul_sub, show (fun θ ↦ poissonKernel w θ • (ψ θ - ψ θ₀)) =
        fun θ ↦ poissonKernel w θ • ψ θ - poissonKernel w θ • ψ θ₀ from
      funext fun θ ↦ smul_sub _ _ _]
    rw [← intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral.integral_of_le hpi_le, integral_Icc_eq_integral_Ioc]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le]
  have hnorm_bound :
      ‖∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ • (ψ θ - ψ θ₀)‖ ≤
        ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ * ‖ψ θ - ψ θ₀‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Icc
      fun θ _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hw_ball θ)]
  have hker_norm_int : IntegrableOn (fun θ ↦ poissonKernel w θ * ‖ψ θ - ψ θ₀‖)
      (Icc (θ₀ - Real.pi) (θ₀ + Real.pi)) volume :=
    IntegrableOn.congr_fun hprod_int_Icc.norm
      (fun θ _ ↦ by rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hw_ball θ)])
      measurableSet_Icc
  let S_out : Set ℝ := Icc (θ₀ - Real.pi) (θ₀ + Real.pi) \ closedBall θ₀ δ
  have hS_out_meas : MeasurableSet S_out := measurableSet_Icc.diff measurableSet_closedBall
  have hS_out_sub : S_out ⊆ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) := sdiff_subset
  have hsplit_out :
      ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ * ‖ψ θ - ψ θ₀‖ =
        (∫ θ in closedBall θ₀ δ, poissonKernel w θ * ‖ψ θ - ψ θ₀‖) +
          ∫ θ in S_out, poissonKernel w θ * ‖ψ θ - ψ θ₀‖ := by
    have hcb_sub : closedBall θ₀ δ ⊆ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) := by
      intro θ hθ
      rw [Real.closedBall_eq_Icc] at hθ
      exact ⟨by linarith [hθ.1, hδ_pi], by linarith [hθ.2, hδ_pi]⟩
    rw [← setIntegral_union (disjoint_sdiff_self_right) hS_out_meas
      (hker_norm_int.mono_set hcb_sub) (hker_norm_int.mono_set hS_out_sub),
      union_sdiff_cancel hcb_sub]
  have hout_le : ∫ θ in S_out, poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤ Real.pi * ε := by
    have hpt : ∀ θ ∈ S_out, poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤
        (Cα * h / δ ^ 2) * ‖ψ θ - ψ θ₀‖ := fun θ hθ ↦ by
      have hδ_lt : δ < |θ - θ₀| := by
        simpa only [S_out, Set.mem_sdiff, mem_closedBall, Real.dist_eq, not_le] using hθ.2
      have hker := poissonKernel_diskStolz_bound hα hw hclose_cos hθ.1
      have hden : δ ^ 2 ≤ h ^ 2 + (θ - θ₀) ^ 2 := by
        nlinarith [sq_nonneg h, sq_abs (θ - θ₀)]
      have hker' : poissonKernel w θ ≤ Cα * h / δ ^ 2 :=
        hker.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos) hden)
      exact mul_le_mul_of_nonneg_right hker' (norm_nonneg _)
    have hmono := setIntegral_mono_on (hker_norm_int.mono_set hS_out_sub)
      ((hψ_Icc.mono_set hS_out_sub).const_mul (Cα * h / δ ^ 2)) hS_out_meas hpt
    rw [integral_const_mul] at hmono
    have hsub_tot : ∫ θ in S_out, ‖ψ θ - ψ θ₀‖ ≤ I_tot :=
      setIntegral_mono_set hψ_Icc (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ hS_out_sub h)
    have hh_bd : Cα * h / δ ^ 2 * I_tot ≤ Real.pi * ε := by
      have hh2 : h ≤ (Real.pi * ε * δ ^ 2) / (Cα * (I_tot + 1)) :=
        hh_le_cut.le.trans (min_le_right _ _)
      have h1 : Cα * h / δ ^ 2 ≤ Real.pi * ε / (I_tot + 1) := by
        rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
        calc Cα * h ≤ Cα * ((Real.pi * ε * δ ^ 2) / (Cα * (I_tot + 1))) :=
              mul_le_mul_of_nonneg_left hh2 hCα_pos.le
          _ = Real.pi * ε / (I_tot + 1) * δ ^ 2 := by
              field_simp [hCα_pos.ne', (by linarith : 0 < I_tot + 1).ne']
      calc Cα * h / δ ^ 2 * I_tot
          ≤ (Real.pi * ε / (I_tot + 1)) * I_tot := mul_le_mul_of_nonneg_right h1 hI_tot_nn
        _ ≤ (Real.pi * ε / (I_tot + 1)) * (I_tot + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.pi * ε := by field_simp [(by linarith : 0 < I_tot + 1).ne']
    exact hmono.trans ((mul_le_mul_of_nonneg_left hsub_tot (by positivity)).trans hh_bd)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, δ ≤ (2 : ℝ) ^ (N + 1) * h := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (δ / h) one_lt_two
    refine ⟨N, ?_⟩
    rw [← div_le_iff₀ hh_pos]
    exact hN.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ N))
  let r_dy : ℕ → ℝ := fun k ↦ min δ ((2 : ℝ) ^ k * h)
  have hr_dy_mono : Monotone r_dy := fun j k hjk ↦ min_le_min_left δ
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hjk) hh_pos.le)
  have hr_dy_pos : ∀ k, 0 < r_dy k := fun k ↦ lt_min hδ_pos (by positivity)
  have hr_dy_le_delta : ∀ k, r_dy k ≤ δ := fun k ↦ min_le_left _ _
  have hr_dy_top : r_dy (N + 1) = δ := min_eq_left hN
  have hr_dy_zero : r_dy 0 = h := by
    dsimp [r_dy]
    simpa [pow_zero, one_mul] using hh_lt_delta.le
  have hcb_sub : ∀ k, closedBall θ₀ (r_dy k) ⊆ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) :=
    fun k θ hθ ↦ by
      rw [Real.closedBall_eq_Icc] at hθ
      exact ⟨by linarith [hθ.1, hr_dy_le_delta k, hδ_pi],
        by linarith [hθ.2, hr_dy_le_delta k, hδ_pi]⟩
  have hdy_decomp : ∀ m : ℕ,
      ∫ θ in closedBall θ₀ (r_dy m), poissonKernel w θ * ‖ψ θ - ψ θ₀‖ =
        (∫ θ in closedBall θ₀ (r_dy 0), poissonKernel w θ * ‖ψ θ - ψ θ₀‖) +
          ∑ k ∈ Finset.range m,
            ∫ θ in closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k),
              poissonKernel w θ * ‖ψ θ - ψ θ₀‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union
        disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
        (hker_norm_int.mono_set (hcb_sub m))
        (hker_norm_int.mono_set (Set.sdiff_subset.trans (hcb_sub (m + 1)))),
        union_sdiff_cancel (closedBall_subset_closedBall (hr_dy_mono (Nat.le_succ m)))]
  have h0_le :
      ∫ θ in closedBall θ₀ (r_dy 0), poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤ 2 * Cα * ε' := by
    have hpt : ∀ θ ∈ closedBall θ₀ h,
        poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤ (Cα / h) * ‖ψ θ - ψ θ₀‖ := fun θ hθ ↦ by
      have hker := poissonKernel_diskStolz_bound hα hw hclose_cos (hcb_sub 0 (hr_dy_zero ▸ hθ))
      have hden : h ^ 2 ≤ h ^ 2 + (θ - θ₀) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hker' : poissonKernel w θ ≤ Cα / h := by
        rw [show (2 * ((Real.pi / 2) * (1 + 4 / Real.cos α)) ^ 2) * (1 - ‖w‖) = Cα * h by rfl,
          show (1 - ‖w‖) ^ 2 = h ^ 2 by rfl] at hker
        exact (hker.trans (div_le_div_of_nonneg_left (by positivity)
          (sq_pos_of_pos hh_pos) hden)).trans_eq (by rw [sq, mul_div_mul_right _ _ hh_pos.ne'])
      exact mul_le_mul_of_nonneg_right hker' (norm_nonneg _)
    rw [hr_dy_zero]
    have hmono := setIntegral_mono_on (hker_norm_int.mono_set (hr_dy_zero ▸ hcb_sub 0))
      ((hψ_Icc.mono_set (hr_dy_zero ▸ hcb_sub 0)).const_mul (Cα / h))
      measurableSet_closedBall hpt
    rw [integral_const_mul] at hmono
    have hball := hball_le hh_pos hh_lt_delta.le
    calc ∫ θ in closedBall θ₀ h, poissonKernel w θ * ‖ψ θ - ψ θ₀‖
        ≤ (Cα / h) * ∫ θ in closedBall θ₀ h, ‖ψ θ - ψ θ₀‖ := hmono
      _ ≤ (Cα / h) * (2 * h * ε') := mul_le_mul_of_nonneg_left hball (by positivity)
      _ = 2 * Cα * ε' := by field_simp [hh_pos.ne']
  have hk_le : ∀ k : ℕ,
      ∫ θ in closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k),
        poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤ 4 * Cα * (2⁻¹ : ℝ) ^ k * ε' := fun k ↦ by
    by_cases hfull : δ ≤ (2 : ℝ) ^ k * h
    · have heq : r_dy (k + 1) = r_dy k := by
        dsimp [r_dy]
        rw [min_eq_left hfull, min_eq_left (hfull.trans (by
          rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) k]))]
      rw [heq, Set.sdiff_self, setIntegral_empty]
      positivity
    · push Not at hfull
      have hrk : r_dy k = (2 : ℝ) ^ k * h := min_eq_right hfull.le
      have hrk1 : r_dy (k + 1) ≤ (2 : ℝ) ^ (k + 1) * h := min_le_right _ _
      have hsub_ann : closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k) ⊆
          Icc (θ₀ - Real.pi) (θ₀ + Real.pi) := Set.sdiff_subset.trans (hcb_sub (k + 1))
      have hpt : ∀ θ ∈ closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k),
          poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤
            (Cα * h / ((2 : ℝ) ^ k * h) ^ 2) * ‖ψ θ - ψ θ₀‖ := fun θ hθ ↦ by
        have hgt : (2 : ℝ) ^ k * h < |θ - θ₀| := by
          simpa only [mem_closedBall, Real.dist_eq, not_le, hrk] using hθ.2
        have hker := poissonKernel_diskStolz_bound hα hw hclose_cos (hsub_ann hθ)
        have hden : ((2 : ℝ) ^ k * h) ^ 2 ≤ h ^ 2 + (θ - θ₀) ^ 2 :=
          ((pow_le_pow_left₀ (by positivity) hgt.le 2).trans_eq (sq_abs _)).trans
            (le_add_of_nonneg_left (sq_nonneg h))
        have hker' : poissonKernel w θ ≤ Cα * h / ((2 : ℝ) ^ k * h) ^ 2 :=
          hker.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        exact mul_le_mul_of_nonneg_right hker' (norm_nonneg _)
      have hmono := setIntegral_mono_on (hker_norm_int.mono_set hsub_ann)
        ((hψ_Icc.mono_set hsub_ann).const_mul (Cα * h / ((2 : ℝ) ^ k * h) ^ 2))
        (measurableSet_closedBall.diff measurableSet_closedBall) hpt
      rw [integral_const_mul] at hmono
      have hsub_ball : ∫ θ in closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k),
          ‖ψ θ - ψ θ₀‖ ≤ ∫ θ in closedBall θ₀ (r_dy (k + 1)), ‖ψ θ - ψ θ₀‖ :=
        setIntegral_mono_set (hψ_Icc.mono_set (hcb_sub (k + 1)))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ Set.sdiff_subset h)
      have hball := hball_le (hr_dy_pos (k + 1)) (hr_dy_le_delta (k + 1))
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      calc ∫ θ in closedBall θ₀ (r_dy (k + 1)) \ closedBall θ₀ (r_dy k),
            poissonKernel w θ * ‖ψ θ - ψ θ₀‖
          ≤ (Cα * h / ((2 : ℝ) ^ k * h) ^ 2) * (2 * r_dy (k + 1) * ε') :=
            hmono.trans (mul_le_mul_of_nonneg_left (hsub_ball.trans hball) (by positivity))
        _ ≤ (Cα * h / ((2 : ℝ) ^ k * h) ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) * h) * ε') := by gcongr
        _ = 4 * Cα * (2⁻¹ : ℝ) ^ k * ε' := by
            rw [pow_succ, mul_pow, inv_pow]
            field_simp [hh_pos.ne', h2k_ne]
            ring
  have hsum_geom : ∑ k ∈ Finset.range (N + 1), (4 * Cα * (2⁻¹ : ℝ) ^ k * ε') ≤ 8 * Cα * ε' := by
    have hgeom : ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k ≤ 2 := by
      have hid : ∀ M : ℕ, (∑ k ∈ Finset.range M, (2⁻¹ : ℝ) ^ k) * (1 - (2⁻¹ : ℝ)) =
          1 - (2⁻¹ : ℝ) ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      have h12 : (0 : ℝ) < 1 - (2⁻¹ : ℝ) := by norm_num
      linarith [hid (N + 1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (N + 1)]
    have heq_sum : ∑ k ∈ Finset.range (N + 1), (4 * Cα * (2⁻¹ : ℝ) ^ k * ε') =
        (4 * Cα * ε') * ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq_sum]
    calc (4 * Cα * ε') * ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k
        ≤ (4 * Cα * ε') * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 8 * Cα * ε' := by ring
  have hin_le : ∫ θ in closedBall θ₀ δ, poissonKernel w θ * ‖ψ θ - ψ θ₀‖ ≤
      10 * Cα * ε' := by
    rw [← hr_dy_top, hdy_decomp (N + 1)]
    linarith [h0_le, (Finset.sum_le_sum fun k _ ↦ hk_le k).trans hsum_geom]
  have htot_le : (2 * Real.pi)⁻¹ *
      ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ * ‖ψ θ - ψ θ₀‖ < ε := by
    have hpi_ge : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    have hin_lt : 10 * Cα * ε' < Real.pi * ε := by
      have h10 : 10 * Cα * ε' < ε := by
        dsimp [ε']
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        calc 10 * Cα * ε < (16 * Cα + 1) * ε := mul_lt_mul_of_pos_right (by linarith) hε
          _ = ε * (16 * Cα + 1) := mul_comm _ _
      exact h10.trans (lt_mul_of_one_lt_left hε hpi_ge)
    calc (2 * Real.pi)⁻¹ *
          ∫ θ in Icc (θ₀ - Real.pi) (θ₀ + Real.pi), poissonKernel w θ * ‖ψ θ - ψ θ₀‖
        = (2 * Real.pi)⁻¹ * ((∫ θ in closedBall θ₀ δ, poissonKernel w θ * ‖ψ θ - ψ θ₀‖) +
            ∫ θ in S_out, poissonKernel w θ * ‖ψ θ - ψ θ₀‖) := by rw [hsplit_out]
      _ ≤ (2 * Real.pi)⁻¹ * (10 * Cα * ε' + Real.pi * ε) :=
          mul_le_mul_of_nonneg_left (add_le_add hin_le hout_le) (by positivity)
      _ < (2 * Real.pi)⁻¹ * (Real.pi * ε + Real.pi * ε) :=
          mul_lt_mul_of_pos_left (by gcongr) (by positivity)
      _ = ε := by field_simp [Real.pi_ne_zero]; norm_num
  exact (mul_le_mul_of_nonneg_left hnorm_bound (by positivity)).trans_lt htot_le

/-- **Fatou's Stolz nontangential boundary theorem for $H^1(\mathbb{D})$**: every
$F \in H^1(\mathbb{D})$ on `unitDisc` converges to `unitDiscRadialLimit F θ₀` inside every
`Complex.diskStolzAngle` at `unitCircleCurve θ₀` for almost every $\theta_0 \in [0, 2\pi]$. -/
theorem ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    ∀ᵐ θ₀ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
        Tendsto F (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀))
          (𝓝 (unitDiscRadialLimit F θ₀)) := by
  have hint := intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  filter_upwards [ae_tendsto_poissonIntegral_diskStolzAngle hint] with θ₀ hθ₀ α hα ρ hρ
  refine (hθ₀ α hα ρ hρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_disc : w ∈ unitDisc := unitDisc_eq_ball.symm ▸ (mem_diskStolzAngle_iff.mp hw).1
  rw [eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd hw_disc]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

end PaperLib.SmirnovDomains
