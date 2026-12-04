/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Conformal
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import PaperLib.Analysis.Complex.UnivalentDistortion.Prawitz
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Harmonic Measure on the Riemann Sphere and Boundary Support

This umbrella module re-exports the radial/angular boundary limit, generalized Stolz angle,
Borel measurability, Lindelöf, and conformal Fatou–Riesz / Lehto–Virtanen theory from
`PaperLib.Analysis.Complex.BoundaryLimits.{Stolz, Measurable, Lindelof, Conformal}`, and
develops harmonic measure on `OnePoint ℂ` induced by a conformal map `φ : ball 0 1 → U`:

- `Complex.harmonicMeasureOfMap`: pushforward of `Complex.unitCircleMeasure` along
  `Complex.radialLimit ((↑) ∘ φ)`.
- `Complex.isProbabilityMeasure_harmonicMeasureOfMap`: probability measure property.
- `Complex.harmonicMeasureOfMap_eq_of_eqOn_const_mul`: rotation invariance of harmonic measure.
- `Complex.harmonicMeasureOfMap_eq_zero_iff_of_bijOn`,
  `Complex.harmonicMeasureOfMap_eq_one_iff_of_bijOn`,
  `Complex.exists_harmonicMeasureOfMap_eq_zero_iff`: basepoint-independence of sets of zero and
  full harmonic measure.
- `Complex.mem_support_harmonicMeasureOfMap_iff_mem_frontier`: characterization of the topological
  support of harmonic measure on `OnePoint ℂ` as `frontier ((↑) '' U)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal OnePoint Real

namespace Complex

/-! ### Private Hardy–Poisson Bridge for Boundary Support -/

section HardyPoissonBridge

private lemma ae_angle_of_ae_unitCircleMeasure {P : ℂ → Prop}
    (hae : ∀ᵐ ξ ∂unitCircleMeasure, P ξ) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))), P (circleMap 0 1 θ) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam hN_meas] at hN_zero
  have hc0 : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.two_pi_pos)
  have hpre0 : (volume.restrict (Ioc 0 (2 * π))) (unitCircleParam ⁻¹' N) = 0 :=
    (mul_eq_zero.mp hN_zero).resolve_left hc0
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ ↦ ?_) hpre0
  rw [mem_preimage, unitCircleParam_eq_circleMap]
  exact hN_sub hθ

private lemma norm_le_of_inHardySpace_two_ae_radial_limsup {η : ℂ → ℂ}
    (hη_diff : DifferentiableOn ℂ η (ball (0 : ℂ) 1)) (hη_H2 : InHardySpace 2 η)
    {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ ξ ∂unitCircleMeasure,
      ∃ L : ℝ, L ≤ M ∧ Tendsto (fun s : ℝ ↦ ‖η ((s : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 L)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖η z‖ ≤ M := by
  intro z hz
  obtain ⟨C, hC0, hC⟩ := (inHardySpace_iff_exists_bound zero_lt_two).mp hη_H2
  have hL2_int : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in Ioc (0 : ℝ) (2 * π), ‖η (circleMap 0 r θ)‖ ^ 2 ≤ C := fun r hr ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ ‖η (circleMap 0 r θ)‖ ^ 2) := by
      refine (hη_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ ?_).norm.pow 2
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
    have hi : IntegrableOn (fun θ : ℝ ↦ ‖η (circleMap 0 r θ)‖ ^ 2) (Ioc 0 (2 * π)) volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hle := hC r hr
    have hlin : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖η (circleMap 0 r θ)‖ ^ 2) =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖η (circleMap 0 r θ)‖ₑ ^ (2 : ℝ) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [← hlin, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff hC0] at hle
    exact hle
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [show M + ε = M + 2 * (ε / 2) by ring]
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set R₀ : ℝ := (‖z‖ + 1) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hR₀_gt : ‖z‖ < R₀ := by dsimp [R₀]; linarith
  have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (norm_nonneg z) hR₀_gt
  have hR₀_lt : R₀ < 1 := by dsimp [R₀]; linarith
  let r : ℕ → ℝ := fun n ↦ 1 - (1 - R₀) / (n + 2 : ℝ)
  have hr_gt : ∀ n : ℕ, R₀ < r n := fun n ↦ by
    dsimp [r]
    have h1 : (1 - R₀) / (n + 2 : ℝ) < 1 - R₀ :=
      div_lt_self (sub_pos.mpr hR₀_lt) (by linarith)
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]
    have h1 : 0 < (1 - R₀) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hR₀_lt) (by positivity)
    linarith
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ hR₀_pos.trans (hr_gt n)
  have hr_lim : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_lt⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 - R₀) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  let A : ℕ → Set ℝ := fun N ↦
    {θ ∈ Ioc (0 : ℝ) (2 * π) | ∀ n ≥ N, ‖η (circleMap 0 (r n) θ)‖ ≤ M + δ}
  let B : ℕ → Set ℝ := fun N ↦ Ioc (0 : ℝ) (2 * π) \ A N
  have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦ by
    have heq : A N = Ioc (0 : ℝ) (2 * π) ∩
        ⋂ n ∈ Ici N, {θ : ℝ | ‖η (circleMap 0 (r n) θ)‖ ≤ M + δ} := by
      ext θ; simp [A]
    rw [heq]
    refine measurableSet_Ioc.inter (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_)
    have hcont : Continuous (fun θ : ℝ ↦ ‖η (circleMap 0 (r n) θ)‖) := by
      refine (hη_diff.continuousOn.comp_continuous (continuous_circleMap 0 (r n)) fun θ ↦ ?_).norm
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr_pos n)]; exact hr_lt n
    exact (isClosed_le hcont continuous_const).measurableSet
  have hB_meas : ∀ N : ℕ, MeasurableSet (B N) := fun N ↦ measurableSet_Ioc.diff (hA_meas N)
  have hB_anti : Antitone B := fun m n hmn θ ⟨h1, h2⟩ ↦
    ⟨h1, fun hm ↦ h2 ⟨hm.1, fun k hk ↦ hm.2 k (hmn.trans hk)⟩⟩
  have hB_iInter0 : volume (⋂ N : ℕ, B N) = 0 := by
    have hae_θ := ae_angle_of_ae_unitCircleMeasure hae
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_θ
    refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae_θ)
    intro hmem
    have hθ_Ioc : θ ∈ Ioc (0 : ℝ) (2 * π) := (mem_iInter.mp hθ 0).1
    obtain ⟨L, hLM, hL_lim⟩ := hmem hθ_Ioc
    have hlim_n' : Tendsto (fun n : ℕ ↦ ‖η (circleMap 0 (r n) θ)‖) atTop (𝓝 L) := by
      have hc : (fun n : ℕ ↦ ‖η (circleMap 0 (r n) θ)‖) =
          fun n ↦ ‖η ((r n : ℂ) * circleMap 0 1 θ)‖ := by
        ext n; simp [circleMap, mul_comm]
      rw [hc]
      exact hL_lim.comp hr_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim_n'.eventually (Iio_mem_nhds (show L < M + δ by linarith)))
    exact (mem_iInter.mp hθ N).2 ⟨hθ_Ioc, fun n hn ↦ (hN n hn).le⟩
  have hB_fin : ∃ N : ℕ, volume (B N) ≠ ⊤ :=
    ⟨0, ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono sdiff_subset)⟩
  have hB_lim : Tendsto (fun N : ℕ ↦ volume (B N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti hB_fin
    rwa [hB_iInter0] at ht
  have hB_toReal_lim : Tendsto (fun N : ℕ ↦ (volume (B N)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hB_lim
  set Kz : ℝ := (1 - ‖z‖ ^ 2) / (R₀ - ‖z‖) ^ 2
  have hKz : 0 < Kz :=
    div_pos (by nlinarith [norm_nonneg z, hz1]) (sq_pos_of_pos (sub_pos.mpr hR₀_gt))
  set t : ℝ := (δ * π) / (Kz * (C + 1))
  have ht : 0 < t := div_pos (mul_pos hδ Real.pi_pos) (mul_pos hKz (by linarith))
  set A₀ : ℝ := (2 * π)⁻¹ * Kz * (2 * t)⁻¹
  have hA₀ : 0 < A₀ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((mul_zero A₀ ▸ (hB_toReal_lim.const_mul A₀)).eventually_lt_const (half_pos hδ))
  have hN_vol : A₀ * (volume (B N)).toReal < δ / 2 := hN N le_rfl
  set rN : ℝ := r N
  have hrN_gt : R₀ < rN := hr_gt N
  have hrN_lt : rN < 1 := hr_lt N
  have hrN_pos : 0 < rN := hr_pos N
  have hz_rN : z ∈ ball (0 : ℂ) rN := mem_ball_zero_iff.mpr (hR₀_gt.trans hrN_gt)
  have hdiff_rN : DiffContOnCl ℂ η (ball (0 : ℂ) rN) := by
    refine ⟨hη_diff.mono (ball_subset_ball hrN_lt.le), ?_⟩
    rw [closure_ball (0 : ℂ) hrN_pos.ne']
    exact hη_diff.continuousOn.mono (closedBall_subset_ball hrN_lt)
  have hpois := hdiff_rN.circleAverage_poissonKernel_smul hz_rN
  have hnorm_pois : ‖η z‖ ≤ (2 * π)⁻¹ *
      ∫ θ in Ioc (0 : ℝ) (2 * π),
        poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ := by
    rw [← hpois, Real.circleAverage_def, real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
      (inv_nonneg.mpr Real.two_pi_pos.le)
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hK_nn : 0 ≤ poissonKernel 0 z (circleMap 0 rN θ) := by
      refine TauCeti.poissonKernel_nonneg ?_
      rw [sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hrN_pos]
      exact (mem_ball_zero_iff.mp hz_rN).le
    change ‖poissonKernel 0 z (circleMap 0 rN θ) • η (circleMap 0 rN θ)‖ = _
    rw [norm_smul, Real.norm_of_nonneg hK_nn]
  have hK_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 rN θ)) := by
    refine (TauCeti.continuousOn_poissonKernel (c := (0 : ℂ)) (w := z) (s := sphere 0 rN)
      ?_).comp_continuous (continuous_circleMap 0 rN) fun θ ↦ ?_
    · rw [mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hz_rN).ne
    · simp [norm_circleMap_zero, abs_of_pos hrN_pos]
  have hη_cont : Continuous (fun θ : ℝ ↦ η (circleMap 0 rN θ)) :=
    hη_diff.continuousOn.comp_continuous (continuous_circleMap 0 rN) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hrN_pos]; exact hrN_lt
  have hf_int : IntegrableOn
      (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖)
      (Ioc 0 (2 * π)) volume :=
    (hK_cont.mul hη_cont.norm).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self
  have hAB_union : A N ∪ B N = Ioc 0 (2 * π) :=
    Set.union_sdiff_cancel fun _ h ↦ h.1
  have hAB_disj : Disjoint (A N) (B N) := disjoint_sdiff_self_right
  have hsplit : ∫ θ in Ioc (0 : ℝ) (2 * π),
        poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ =
      (∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖) +
      (∫ θ in B N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖) := by
    rw [← hAB_union]
    exact setIntegral_union hAB_disj (hB_meas N)
      (hf_int.mono_set (fun θ hθ ↦ hθ.1)) (hf_int.mono_set sdiff_subset)
  have hA_bound :
      ∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ ≤
        2 * π * (M + δ) := by
    have hK_int : IntegrableOn
        (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 rN θ) * (M + δ))
        (Ioc 0 (2 * π)) volume :=
      (hK_cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self
    have h1 :
        ∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ ≤
          ∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * (M + δ) := by
      refine setIntegral_mono_on (hf_int.mono_set fun θ hθ ↦ hθ.1)
        (hK_int.mono_set fun θ hθ ↦ hθ.1) (hA_meas N) fun θ hθ ↦ ?_
      have hK_nn : 0 ≤ poissonKernel 0 z (circleMap 0 rN θ) := by
        refine TauCeti.poissonKernel_nonneg ?_
        rw [sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hrN_pos]
        exact (mem_ball_zero_iff.mp hz_rN).le
      exact mul_le_mul_of_nonneg_left (hθ.2 N le_rfl) hK_nn
    have h2 :
        ∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * (M + δ) ≤
          ∫ θ in Ioc (0 : ℝ) (2 * π), poissonKernel 0 z (circleMap 0 rN θ) * (M + δ) := by
      refine setIntegral_mono_set hK_int (ae_of_all _ fun θ ↦ ?_)
        (ae_of_all _ fun _ hθ ↦ hθ.1)
      have hK_nn : 0 ≤ poissonKernel 0 z (circleMap 0 rN θ) := by
        refine TauCeti.poissonKernel_nonneg ?_
        rw [sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hrN_pos]
        exact (mem_ball_zero_iff.mp hz_rN).le
      exact mul_nonneg hK_nn (by linarith)
    have h3 :
        ∫ θ in Ioc (0 : ℝ) (2 * π), poissonKernel 0 z (circleMap 0 rN θ) * (M + δ) =
          2 * π * (M + δ) := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have havg := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := rN)
        (by simpa [abs_of_pos hrN_pos] using hz_rN)
      rw [Real.circleAverage_def, smul_eq_mul] at havg
      have hint_eq :
          ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 z (circleMap 0 rN θ) = 2 * π := by
        have := congrArg (fun x ↦ (2 * π) * x) havg
        simpa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne'] using this
      rw [hint_eq]
    exact h1.trans (h2.trans_eq h3)
  have hB_bound :
      (2 * π)⁻¹ *
          ∫ θ in B N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ ≤
        δ := by
    have hK_le : ∀ θ : ℝ, poissonKernel 0 z (circleMap 0 rN θ) ≤ Kz := fun θ ↦ by
      simp only [poissonKernel_def, sub_zero]
      rw [norm_circleMap_zero, abs_of_pos hrN_pos]
      have hden : R₀ - ‖z‖ ≤ ‖circleMap 0 rN θ - z‖ := by
        have htri := norm_sub_norm_le (circleMap 0 rN θ) z
        rw [norm_circleMap_zero, abs_of_pos hrN_pos] at htri
        linarith
      have hden_pos : 0 < R₀ - ‖z‖ := sub_pos.mpr hR₀_gt
      have hnum : rN ^ 2 - ‖z‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
      exact div_le_div₀ (by nlinarith [norm_nonneg z, hz1]) hnum (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le hden 2)
    have hsq_int : IntegrableOn (fun θ : ℝ ↦ ‖η (circleMap 0 rN θ)‖ ^ 2) (Ioc 0 (2 * π)) volume :=
      (hη_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self
    have hmaj_int : IntegrableOn
        (fun θ : ℝ ↦ Kz * ((2 * t)⁻¹ + (t / 2) * ‖η (circleMap 0 rN θ)‖ ^ 2))
        (B N) volume :=
      ((integrableOn_const (by
        have hlt : volume (B N) ≤ volume (Ioc (0 : ℝ) (2 * π)) := measure_mono sdiff_subset
        exact (lt_of_le_of_lt hlt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)).add
        ((hsq_int.mono_set sdiff_subset).const_mul (t / 2))).const_mul Kz
    have hpt : ∀ θ ∈ B N,
        poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖ ≤
          Kz * ((2 * t)⁻¹ + (t / 2) * ‖η (circleMap 0 rN θ)‖ ^ 2) := fun θ _ ↦ by
      have hK_nn : 0 ≤ poissonKernel 0 z (circleMap 0 rN θ) := by
        refine TauCeti.poissonKernel_nonneg ?_
        rw [sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hrN_pos]
        exact (mem_ball_zero_iff.mp hz_rN).le
      have hx_le : ‖η (circleMap 0 rN θ)‖ ≤ (2 * t)⁻¹ + (t / 2) * ‖η (circleMap 0 rN θ)‖ ^ 2 := by
        have hsq : 0 ≤ (1 - t * ‖η (circleMap 0 rN θ)‖) ^ 2 := sq_nonneg _
        have h2 : 2 * t * ‖η (circleMap 0 rN θ)‖ ≤ 1 + t ^ 2 * ‖η (circleMap 0 rN θ)‖ ^ 2 := by
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (mul_pos two_pos ht).le)
        field_simp [ht.ne'] at h3 ⊢
        linarith
      exact mul_le_mul (hK_le θ) hx_le (norm_nonneg _) hKz.le
    have h1 := setIntegral_mono_on (hf_int.mono_set sdiff_subset) hmaj_int (hB_meas N) hpt
    rw [integral_const_mul, integral_add
      (integrableOn_const (by
        have hlt : volume (B N) ≤ volume (Ioc (0 : ℝ) (2 * π)) := measure_mono sdiff_subset
        exact (lt_of_le_of_lt hlt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne))
      ((hsq_int.mono_set sdiff_subset).const_mul (t / 2)),
      setIntegral_const, smul_eq_mul, integral_const_mul] at h1
    have hsq_le_C :
        ∫ θ in B N, ‖η (circleMap 0 rN θ)‖ ^ 2 ≤ C := by
      have hmono := setIntegral_mono_set hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        (ae_of_all _ (sdiff_subset : B N ⊆ Ioc 0 (2 * π)))
      exact hmono.trans (hL2_int rN ⟨hrN_pos, hrN_lt⟩)
    have h2 :
        (2 * π)⁻¹ *
            (Kz * ((volume (B N)).toReal * (2 * t)⁻¹ +
              (t / 2) * ∫ θ in B N, ‖η (circleMap 0 rN θ)‖ ^ 2)) ≤
          A₀ * (volume (B N)).toReal + (2 * π)⁻¹ * Kz * (t / 2) * C := by
      have hle_sum :
          (volume (B N)).toReal * (2 * t)⁻¹ +
              (t / 2) * ∫ θ in B N, ‖η (circleMap 0 rN θ)‖ ^ 2 ≤
            (volume (B N)).toReal * (2 * t)⁻¹ + (t / 2) * C := by
        gcongr
      calc (2 * π)⁻¹ *
              (Kz * ((volume (B N)).toReal * (2 * t)⁻¹ +
                (t / 2) * ∫ θ in B N, ‖η (circleMap 0 rN θ)‖ ^ 2))
          ≤ (2 * π)⁻¹ * (Kz * ((volume (B N)).toReal * (2 * t)⁻¹ + (t / 2) * C)) := by
            gcongr
        _ = A₀ * (volume (B N)).toReal + (2 * π)⁻¹ * Kz * (t / 2) * C := by
            dsimp [A₀]; ring
    have h3 : (2 * π)⁻¹ * Kz * (t / 2) * C ≤ δ / 2 := by
      have h4 : (2 * π)⁻¹ * Kz * (t / 2) * C = (δ / 4) * (C / (C + 1)) := by
        dsimp [t]; field_simp [Real.pi_ne_zero, hKz.ne', show C + 1 ≠ 0 by linarith]; ring
      have h5 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      rw [h4]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.two_pi_pos.le)).trans
      (h2.trans (by linarith))
  calc ‖η z‖
      ≤ (2 * π)⁻¹ *
          ((∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖) +
          (∫ θ in B N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖)) := by
        rw [← hsplit]; exact hnorm_pois
    _ = (2 * π)⁻¹ *
          (∫ θ in A N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖) +
        (2 * π)⁻¹ *
          (∫ θ in B N, poissonKernel 0 z (circleMap 0 rN θ) * ‖η (circleMap 0 rN θ)‖) := by
        ring
    _ ≤ (2 * π)⁻¹ * (2 * π * (M + δ)) + δ := by gcongr
    _ = M + 2 * δ := by field_simp [Real.pi_ne_zero]; ring

end HardyPoissonBridge

/-! ### Section 4: Harmonic Measure on `OnePoint ℂ` and Its Support -/

section HarmonicMeasure

private lemma measurable_boundaryRadialExt {φ : ℂ → ℂ} (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    Measurable (fun ξ : ℂ ↦
      @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
        (radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ) ∞) :=
  measurable_radialLimit (OnePoint.continuous_coe.comp_continuousOn hφ)

/-- **Harmonic measure on `OnePoint ℂ`** induced by a map `φ : ℂ → ℂ` on the unit disc,
defined as the pushforward of normalized arc-length `Complex.unitCircleMeasure` along the radial
extension `ξ ↦ radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ` on `unitCircleSet`. -/
def harmonicMeasureOfMap (φ : ℂ → ℂ) : Measure (OnePoint ℂ) :=
  unitCircleMeasure.map (fun ξ : ℂ ↦
    @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
      (radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ) ∞)

theorem harmonicMeasureOfMap_def (φ : ℂ → ℂ) :
    harmonicMeasureOfMap φ = unitCircleMeasure.map (fun ξ : ℂ ↦
      @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
        (radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ) ∞) := rfl

/-- Evaluation of `Complex.harmonicMeasureOfMap` on a Borel set `A : Set (OnePoint ℂ)`. -/
theorem harmonicMeasureOfMap_apply {φ : ℂ → ℂ} (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    {A : Set (OnePoint ℂ)} (hA : MeasurableSet A) :
    harmonicMeasureOfMap φ A =
      unitCircleMeasure {ξ ∈ unitCircleSet |
        radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ ∈ A} := by
  rw [harmonicMeasureOfMap_def, Measure.map_apply (measurable_boundaryRadialExt hφ) hA]
  refine measure_congr (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
  rw [mem_unitCircleSet_iff] at hξ
  simp [hξ]

/-- `Complex.harmonicMeasureOfMap φ` is a probability measure whenever `φ` is continuous on
`ball 0 1`. -/
theorem isProbabilityMeasure_harmonicMeasureOfMap {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    IsProbabilityMeasure (harmonicMeasureOfMap φ) :=
  let _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  (Measure.isProbabilityMeasure_map_iff
    (measurable_boundaryRadialExt hφ).aemeasurable).mpr isProbabilityMeasure_unitCircleMeasure

private lemma unitCircleParam_periodic : Function.Periodic unitCircleParam (2 * π) := fun θ ↦ by
  rw [unitCircleParam_def, unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]
  have heq : Complex.exp (I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 * (π : ℂ)) * I = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  rw [heq, mul_one]

private def unitCircleArg (z : ℂ) : ℝ :=
  if Complex.arg z ≤ 0 then Complex.arg z + 2 * π else Complex.arg z

private lemma measurable_unitCircleArg : Measurable unitCircleArg :=
  Measurable.ite (measurableSet_le Complex.measurable_arg measurable_const)
    (Complex.measurable_arg.add measurable_const) Complex.measurable_arg

private lemma unitCircleArg_param {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * π)) :
    unitCircleArg (unitCircleParam θ) = θ := by
  rcases le_or_gt θ π with hle | hgt
  · have harg : Complex.arg (unitCircleParam θ) = θ := by
      rw [unitCircleParam_def, mul_comm, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
    simp [unitCircleArg, harg, not_le.mpr hθ.1]
  · have harg : Complex.arg (unitCircleParam θ) = θ - 2 * π := by
      rw [unitCircleParam_def, mul_comm,
        show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2]⟩]
    simp [unitCircleArg, harg, show θ - 2 * π ≤ 0 by linarith [hθ.2]]

/-- Rotation on `ℂ` by `u : Circle` preserves `unitCircleMeasure`. -/
private lemma measurePreserving_mul_circle_unitCircleMeasure (u : Circle) :
    MeasurePreserving (fun z : ℂ ↦ (u : ℂ) * z) unitCircleMeasure unitCircleMeasure := by
  have hm : Measurable (fun z : ℂ ↦ (u : ℂ) * z) := measurable_const.mul measurable_id
  refine ⟨hm, ?_⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, (u : ℂ) = unitCircleParam α := by
    refine ⟨Complex.arg (u : ℂ), ?_⟩
    rw [unitCircleParam_def, mul_comm]
    have hnorm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (u : ℂ)).symm
  ext s hs
  rw [Measure.map_apply hm hs, unitCircleMeasure_def, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.map_apply measurable_unitCircleParam (hm hs),
    Measure.map_apply measurable_unitCircleParam hs]
  congr 1
  let g : ℝ → ℝ := fun θ ↦ @ite _ (unitCircleParam θ ∈ s) (Classical.propDecidable _) 1 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurable_unitCircleParam hs) measurable_const measurable_const
  have hg_bdd : ∀ θ : ℝ, ‖g θ‖ ≤ 1 := fun θ ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bdd)).intervalIntegrable
  have hg_per : Function.Periodic g (2 * π) := fun θ ↦ by
    dsimp [g]; rw [unitCircleParam_periodic θ]
  have hl_eq : ∀ t : Set ℂ, MeasurableSet t →
      (volume.restrict (Ioc 0 (2 * π))) (unitCircleParam ⁻¹' t) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π),
          @ite _ (unitCircleParam θ ∈ t) (Classical.propDecidable _) (1 : ℝ) 0) := by
    intro t ht
    let f : ℝ → ℝ := fun θ ↦ @ite _ (unitCircleParam θ ∈ t) (Classical.propDecidable _) 1 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurable_unitCircleParam ht) measurable_const measurable_const
    have hf_int : IntegrableOn f (Ioc 0 (2 * π)) volume :=
      IntegrableOn.of_bound (measure_Ioc_lt_top (a := 0) (b := 2 * π))
        hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
          dsimp [f]; split_ifs <;> norm_num)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun θ ↦ by
        dsimp [f]; split_ifs <;> norm_num)]
    have hcongr : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (f θ) =
        ∫⁻ θ in Ioc (0 : ℝ) (2 * π), (unitCircleParam ⁻¹' t).indicator 1 θ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      dsimp [f]; by_cases hmem : unitCircleParam θ ∈ t <;> simp [hmem]
    rw [hcongr, lintegral_indicator (measurable_unitCircleParam ht)]
    simp
  rw [hl_eq _ (hm hs), hl_eq s hs]
  congr 1
  have hcomp : (fun θ : ℝ ↦
      @ite _ (unitCircleParam θ ∈ (fun z : ℂ ↦ (u : ℂ) * z) ⁻¹' s) (Classical.propDecidable _)
        (1 : ℝ) 0) = fun θ ↦ g (θ + α) := by
    ext θ
    have hmul : (u : ℂ) * unitCircleParam θ = unitCircleParam (θ + α) := by
      rw [hα, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [g]
    by_cases hmem : unitCircleParam (θ + α) ∈ s <;> simp [hmul, hmem]
  rw [hcomp, intervalIntegral.integral_comp_add_right g α]
  simpa [add_comm] using hg_per.intervalIntegral_add_eq α 0

/-- **Rotation invariance of harmonic measure**: precomposing `φ` by a rotation `z ↦ u * z`
(`u : Circle`) leaves `Complex.harmonicMeasureOfMap φ` unchanged. -/
theorem harmonicMeasureOfMap_eq_of_eqOn_const_mul {φ₁ φ₂ : ℂ → ℂ} {u : Circle}
    (hφ₂ : ContinuousOn φ₂ (ball (0 : ℂ) 1))
    (heq : EqOn φ₁ (fun z ↦ φ₂ ((u : ℂ) * z)) (ball (0 : ℂ) 1)) :
    harmonicMeasureOfMap φ₁ = harmonicMeasureOfMap φ₂ := by
  have hae : (fun ξ : ℂ ↦
        @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
          (radialLimit (fun z ↦ (φ₁ z : OnePoint ℂ)) ξ) ∞) =ᵐ[unitCircleMeasure]
      fun ξ ↦ @ite _ (((u : ℂ) * ξ) ∈ unitCircleSet) (Classical.propDecidable _)
        (radialLimit (fun z ↦ (φ₂ z : OnePoint ℂ)) ((u : ℂ) * ξ)) ∞ := by
    filter_upwards [ae_mem_unitCircleSet] with ξ hξ
    have huξ : (u : ℂ) * ξ ∈ unitCircleSet := by
      rw [mem_unitCircleSet_iff, norm_mul, Circle.norm_coe, one_mul,
        mem_unitCircleSet_iff.mp hξ]
    have hξ_norm : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
    have hlim_iff : ∀ v : OnePoint ℂ,
        HasRadialLimitAt (fun z ↦ (φ₁ z : OnePoint ℂ)) ξ v ↔
          HasRadialLimitAt (fun z ↦ (φ₂ z : OnePoint ℂ)) ((u : ℂ) * ξ) v := fun v ↦ by
      refine tendsto_congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hrz : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hξ_norm, mul_one]
        exact hr.2
      rw [heq hrz, mul_left_comm]
    simp only [hξ, huξ, ↓reduceIte]
    rw [radialLimit_def, radialLimit_def]
    classical
    split_ifs with h1 h2 h2
    · exact ((hlim_iff _).mp (Classical.choose_spec h1)).unique (Classical.choose_spec h2)
    · exact absurd ⟨_, (hlim_iff _).mp (Classical.choose_spec h1)⟩ h2
    · exact absurd ⟨_, (hlim_iff _).mpr (Classical.choose_spec h2)⟩ h1
    · rfl
  have hmap : Measure.map (fun ξ : ℂ ↦
      @ite _ (((u : ℂ) * ξ) ∈ unitCircleSet) (Classical.propDecidable _)
        (radialLimit (fun z ↦ (φ₂ z : OnePoint ℂ)) ((u : ℂ) * ξ)) ∞) unitCircleMeasure =
      Measure.map (fun ξ : ℂ ↦
        @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
          (radialLimit (fun z ↦ (φ₂ z : OnePoint ℂ)) ξ) ∞)
        (unitCircleMeasure.map (fun z : ℂ ↦ (u : ℂ) * z)) :=
    (Measure.map_map (measurable_boundaryRadialExt hφ₂)
      (measurable_const.mul measurable_id : Measurable (fun z : ℂ ↦ (u : ℂ) * z))).symm
  rw [harmonicMeasureOfMap_def, harmonicMeasureOfMap_def, Measure.map_congr hae, hmap,
    (measurePreserving_mul_circle_unitCircleMeasure u).map_eq]

private lemma unitCircleMeasure_image_unitCircleParam_eq_zero {T : Set ℝ} (hT : volume T = 0) :
    unitCircleMeasure (unitCircleParam '' T) = 0 := by
  let T' : Set ℝ := ⋃ k : ℤ, (fun x : ℝ ↦ x + (k : ℝ) * (2 * π)) '' T
  have hT'_zero : volume T' = 0 :=
    measure_iUnion_null fun k ↦ by
      rw [Set.image_add_right, measure_preimage_add_right, hT]
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hT'_zero
  have himg_sub : unitCircleParam '' T ⊆ unitCircleArg ⁻¹' (N ∩ Ioc 0 (2 * π)) := by
    rintro _ ⟨θ, hθ, rfl⟩
    let k : ℤ := -⌊θ / (2 * π)⌋
    let θ' : ℝ := θ + (k : ℝ) * (2 * π)
    have hk_eq : (k : ℝ) = -(⌊θ / (2 * π)⌋ : ℝ) := by simp [k]
    have hfl := Int.floor_le (θ / (2 * π))
    have hlt := Int.lt_floor_add_one (θ / (2 * π))
    have hθ'_nonneg : 0 ≤ θ' := by
      dsimp [θ']; rw [hk_eq]
      have h1 := mul_le_mul_of_nonneg_right hfl Real.two_pi_pos.le
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1
      linarith
    have hθ'_lt : θ' < 2 * π := by
      dsimp [θ']; rw [hk_eq]
      have h1 := mul_lt_mul_of_pos_right hlt Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1
      linarith
    have hper_k : unitCircleParam θ' = unitCircleParam θ := by
      simpa [θ', zsmul_eq_mul] using unitCircleParam_periodic.int_mul k θ
    by_cases h0 : θ' = 0
    · have h2pi : unitCircleParam (2 * π) = unitCircleParam θ := by
        rw [← hper_k, h0]
        simpa using unitCircleParam_periodic 0
      rw [mem_preimage, ← h2pi, unitCircleArg_param ⟨Real.two_pi_pos, le_rfl⟩]
      refine ⟨hN_sub (mem_iUnion.mpr ⟨k + 1, θ, hθ, ?_⟩), Real.two_pi_pos, le_rfl⟩
      have hθ0 : θ + (k : ℝ) * (2 * π) = 0 := h0
      push_cast; linarith
    · have hIoc : θ' ∈ Ioc 0 (2 * π) := ⟨lt_of_le_of_ne hθ'_nonneg (Ne.symm h0), hθ'_lt.le⟩
      rw [mem_preimage, ← hper_k, unitCircleArg_param hIoc]
      exact ⟨hN_sub (mem_iUnion.mpr ⟨k, θ, hθ, rfl⟩), hIoc⟩
  refine measure_mono_null himg_sub ?_
  have hS_meas : MeasurableSet (unitCircleArg ⁻¹' (N ∩ Ioc 0 (2 * π))) :=
    measurable_unitCircleArg (hN_meas.inter measurableSet_Ioc)
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam hS_meas,
    Measure.restrict_apply (measurable_unitCircleParam hS_meas)]
  have hpre : unitCircleParam ⁻¹' (unitCircleArg ⁻¹' (N ∩ Ioc 0 (2 * π))) ∩ Ioc 0 (2 * π) =
      N ∩ Ioc 0 (2 * π) := by
    ext θ; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [unitCircleArg_param h2] at h1,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [unitCircleArg_param h2], h2⟩⟩
  rw [hpre, show volume (N ∩ Ioc 0 (2 * π)) = 0 from measure_mono_null inter_subset_left hN_zero,
    mul_zero]

private lemma mobius_norm_eq_one_iff {u : Circle} {a : Complex.UnitDisc} {z : ℂ} :
    ‖(u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))‖ = 1 ↔ ‖z‖ = 1 := by
  rw [norm_mul, Circle.norm_coe, one_mul]
  by_cases hden : 1 - starRingEnd ℂ (a : ℂ) * z = 0
  · have hza : (starRingEnd ℂ (a : ℂ)) * z = 1 := (sub_eq_zero.mp hden).symm
    have hnorm : ‖(a : ℂ)‖ * ‖z‖ = 1 := by
      have := congrArg norm hza
      simpa [norm_mul, Complex.norm_conj] using this
    have hz_ne1 : ‖z‖ ≠ 1 := fun hz1 ↦ by
      rw [hz1, mul_one] at hnorm
      exact a.norm_lt_one.ne hnorm
    simp [hden, hz_ne1]
  · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
    have hid : ‖1 - starRingEnd ℂ (a : ℂ) * z‖ ^ 2 - ‖z - (a : ℂ)‖ ^ 2 =
        (1 - ‖(a : ℂ)‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have hre1 : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := fun w ↦ by
        rw [Complex.mul_conj']
      have hc : (((‖1 - starRingEnd ℂ (a : ℂ) * z‖ ^ 2 - ‖z - (a : ℂ)‖ ^ 2 : ℝ)) : ℂ) =
          (((1 - ‖(a : ℂ)‖ ^ 2) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
        push_cast
        rw [hre1, hre1, hre1, hre1]
        simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      exact Complex.ofReal_inj.mp hc
    have ha_pos : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)]
    constructor
    · intro h
      have h0 : (1 - ‖(a : ℂ)‖ ^ 2) * (1 - ‖z‖ ^ 2) = 0 := by rw [← hid, h, sub_self]
      have hz2 : ‖z‖ ^ 2 = 1 := by
        linarith [(mul_eq_zero.mp h0).resolve_left ha_pos.ne']
      nlinarith [norm_nonneg z]
    · intro hz1
      have h0 : ‖1 - starRingEnd ℂ (a : ℂ) * z‖ ^ 2 = ‖z - (a : ℂ)‖ ^ 2 := by
        have := hid; rw [hz1, one_pow, sub_self, mul_zero, sub_eq_zero] at this; exact this
      nlinarith [norm_nonneg (1 - starRingEnd ℂ (a : ℂ) * z), norm_nonneg (z - (a : ℂ))]

private lemma unitCircleMeasure_image_eq_zero_of_mobius {u : Circle} {a : Complex.UnitDisc}
    {S : Set ℂ} (hS : unitCircleMeasure S = 0) :
    unitCircleMeasure ((fun z : ℂ ↦
      (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) '' S) = 0 := by
  let m : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
  have hm_unit : ∀ z : ℂ, z ∈ unitCircleSet → m z ∈ unitCircleSet := fun z hz ↦
    mem_unitCircleSet_iff.mpr (mobius_norm_eq_one_iff.mpr (mem_unitCircleSet_iff.mp hz))
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null hS
  have hT_zero : volume (unitCircleParam ⁻¹' N₀ ∩ Ioc 0 (2 * π)) = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hN₀_meas,
      Measure.restrict_apply (measurable_unitCircleParam hN₀_meas)] at hN₀_zero
    have hc0 : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.two_pi_pos)
    exact (mul_eq_zero.mp hN₀_zero).resolve_left hc0
  let T : Set ℝ := unitCircleParam ⁻¹' N₀ ∩ Ioc 0 (2 * π)
  have hS_sub : (m '' S) ∩ unitCircleSet ⊆ (m ∘ unitCircleParam) '' T := by
    rintro w ⟨⟨z, hzS, rfl⟩, hw⟩
    have hz1 : ‖z‖ = 1 := mobius_norm_eq_one_iff.mp (mem_unitCircleSet_iff.mp hw)
    have hzm : z ∈ unitCircleSet := mem_unitCircleSet_iff.mpr hz1
    obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
      rw [image_circleMap_Ioc, abs_one]; exact hzm
    rw [← unitCircleParam_eq_circleMap] at hzS ⊢
    exact ⟨θ, ⟨hN₀_sub hzS, hθ⟩, rfl⟩
  let g : ℝ → ℂ := fun θ ↦ m (unitCircleParam θ)
  have hg_unit : ∀ θ : ℝ, ‖g θ‖ = 1 := fun θ ↦
    mem_unitCircleSet_iff.mp (hm_unit _ (unitCircleParam_mem_unitCircleSet θ))
  have hm_den_ne : ∀ θ : ℝ, 1 - starRingEnd ℂ (a : ℂ) * unitCircleParam θ ≠ 0 := fun θ h0 ↦ by
    have h1 : ‖starRingEnd ℂ (a : ℂ) * unitCircleParam θ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, norm_unitCircleParam, mul_one]; exact a.norm_lt_one
    have hsub : starRingEnd ℂ (a : ℂ) * unitCircleParam θ = 1 := (sub_eq_zero.mp h0).symm
    rw [hsub, norm_one] at h1; exact lt_irrefl 1 h1
  have hg_cont : Continuous g :=
    Continuous.mul continuous_const ((continuous_unitCircleParam.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul continuous_unitCircleParam)) hm_den_ne)
  have hg_diff : Differentiable ℝ g := fun θ ↦ by
    have hucp : Differentiable ℝ unitCircleParam := fun t ↦
      ((Complex.ofRealCLM.differentiableAt.mul
        (differentiableAt_const I)).cexp).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [unitCircleParam_def, mul_comm])
    have hu_c : DifferentiableAt ℝ (fun t : ℝ ↦ unitCircleParam t - (a : ℂ)) θ :=
      (hucp θ).sub (differentiableAt_const _)
    have hd_c :
        DifferentiableAt ℝ (fun t : ℝ ↦ 1 - starRingEnd ℂ (a : ℂ) * unitCircleParam t) θ :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul (hucp θ))
    exact (differentiableAt_const _).mul (hu_c.div hd_c (hm_den_ne θ))
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) 1 zero_lt_one
  have hcov : Icc (0 : ℝ) (2 * π) ⊆ ⋃ θ₀ ∈ Icc (0 : ℝ) (2 * π), ball θ₀ δ := fun θ hθ ↦
    mem_iUnion₂.mpr ⟨θ, hθ, mem_ball_self hδ⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun θ _ ↦ isOpen_ball) hcov
  have hg_ball_zero : ∀ θ₀ ∈ Icc (0 : ℝ) (2 * π),
      unitCircleMeasure (g '' (T ∩ ball θ₀ δ)) = 0 := fun θ₀ hθ₀ ↦ by
    let c : ℂ := g θ₀
    let α : ℝ → ℝ := fun θ ↦ Complex.arg c + (Complex.log (star c * g θ)).im
    have hball_slit : ∀ θ ∈ T ∩ ball θ₀ δ, star c * g θ ∈ slitPlane := fun θ hθ ↦ by
      have hθ_Icc : θ ∈ Icc (0 : ℝ) (2 * π) := Ioc_subset_Icc_self hθ.1.2
      have hdist : dist (g θ) (g θ₀) < 1 := hδ_unif θ hθ_Icc θ₀ hθ₀ hθ.2
      have hc1 : ‖c‖ = 1 := hg_unit θ₀
      have hsc : star c * c = 1 := by
        have h1 : c * starRingEnd ℂ c = ((‖c‖ : ℂ) ^ 2) := Complex.mul_conj' c
        rw [hc1, Complex.ofReal_one, one_pow, mul_comm] at h1
        exact h1
      have hball1 : ‖star c * g θ - 1‖ < 1 := by
        calc ‖star c * g θ - 1‖ = ‖star c * g θ - star c * c‖ := by rw [hsc]
          _ = ‖star c * (g θ - c)‖ := by rw [← mul_sub]
          _ = ‖star c‖ * ‖g θ - c‖ := norm_mul _ _
          _ = dist (g θ) c := by rw [norm_star, hc1, one_mul, Complex.dist_eq]
          _ < 1 := hdist
      left
      have hre : |(star c * g θ - 1).re| ≤ ‖star c * g θ - 1‖ := Complex.abs_re_le_norm _
      linarith [(abs_lt.mp (hre.trans_lt hball1)).1,
        show (star c * g θ - 1).re = (star c * g θ).re - 1 by simp]
    have hα_diff : DifferentiableOn ℝ α (T ∩ ball θ₀ δ) := fun θ hθ ↦ by
      have hlog : DifferentiableAt ℂ Complex.log (star c * g θ) :=
        Complex.differentiableAt_log (hball_slit θ hθ)
      have harg_mul : DifferentiableAt ℝ (fun t : ℝ ↦ star c * g t) θ :=
        (differentiableAt_const (star c)).mul (hg_diff θ)
      have hcomp : DifferentiableAt ℝ (Complex.log ∘ fun t : ℝ ↦ star c * g t) θ :=
        (hlog.restrictScalars ℝ).comp θ harg_mul
      exact ((differentiableAt_const (Complex.arg c)).add
        (Complex.imCLM.differentiableAt.comp θ hcomp)).differentiableWithinAt
    have hα_vol : volume (α '' (T ∩ ball θ₀ δ)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hα_diff
        (measure_mono_null inter_subset_left hT_zero)
    have hg_eq_param : g '' (T ∩ ball θ₀ δ) = unitCircleParam '' (α '' (T ∩ ball θ₀ δ)) := by
      rw [← image_comp]
      refine image_congr fun θ hθ ↦ ?_
      have hlog_exp : Complex.exp (Complex.log (star c * g θ)) = star c * g θ :=
        Complex.exp_log (slitPlane_ne_zero (hball_slit θ hθ))
      have hlog_re : (Complex.log (star c * g θ)).re = 0 := by
        rw [Complex.log_re, norm_mul, norm_star, hg_unit θ₀, hg_unit θ, mul_one, Real.log_one]
      have hlog_eq : Complex.log (star c * g θ) = ((Complex.log (star c * g θ)).im : ℂ) * I :=
        Complex.ext (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]; exact hlog_re) (by simp)
      have hprod : Complex.exp (((Complex.log (star c * g θ)).im : ℂ) * I) = star c * g θ := by
        rw [← hlog_eq, hlog_exp]
      have hc_eq : unitCircleParam (Complex.arg c) = c := by
        rw [unitCircleParam_def, mul_comm]
        have h := Complex.norm_mul_exp_arg_mul_I c
        rw [hg_unit θ₀, Complex.ofReal_one, one_mul] at h
        exact h
      have hc_mul_star : c * star c = 1 := by
        have h1 : c * starRingEnd ℂ c = ((‖c‖ : ℂ) ^ 2) := Complex.mul_conj' c
        rw [hg_unit θ₀, Complex.ofReal_one, one_pow] at h1
        exact h1
      dsimp only [Function.comp_apply, α]
      rw [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add,
        show I * (Complex.arg c : ℂ) = (Complex.arg c : ℂ) * I by ring,
        show I * ((Complex.log (star c * g θ)).im : ℂ) =
          ((Complex.log (star c * g θ)).im : ℂ) * I by ring,
        show Complex.exp ((Complex.arg c : ℂ) * I) = unitCircleParam (Complex.arg c) by
          rw [unitCircleParam_def, mul_comm],
        hc_eq, hprod, ← mul_assoc, hc_mul_star, one_mul]
    rw [hg_eq_param]
    exact unitCircleMeasure_image_unitCircleParam_eq_zero hα_vol
  have himg_union : (m ∘ unitCircleParam) '' T ⊆ ⋃ θ₀ ∈ F, g '' (T ∩ ball θ₀ δ) := by
    rintro w ⟨θ, hθT, rfl⟩
    have hθ_Icc : θ ∈ Icc (0 : ℝ) (2 * π) := Ioc_subset_Icc_self hθT.2
    obtain ⟨θ₀, hθ₀F, hθ₀_ball⟩ := mem_iUnion₂.mp (hF_cov hθ_Icc)
    exact mem_iUnion₂.mpr ⟨θ₀, hθ₀F, θ, ⟨hθT, hθ₀_ball⟩, rfl⟩
  have hmT_zero : unitCircleMeasure ((m ∘ unitCircleParam) '' T) = 0 :=
    measure_mono_null himg_union
      (measure_biUnion_null_iff hF_fin.countable |>.mpr fun θ₀ hθ₀ ↦ hg_ball_zero θ₀ (hF_sub hθ₀))
  have hmS_inter : unitCircleMeasure ((m '' S) ∩ unitCircleSet) = 0 :=
    measure_mono_null hS_sub hmT_zero
  have hmS_sub : m '' S ⊆ ((m '' S) ∩ unitCircleSet) ∪ unitCircleSetᶜ := fun w hw ↦ by
    by_cases hwu : w ∈ unitCircleSet
    · exact Or.inl ⟨hw, hwu⟩
    · exact Or.inr hwu
  exact measure_mono_null hmS_sub (measure_union_null hmS_inter (ae_iff.mp ae_mem_unitCircleSet))

private lemma harmonicMeasureOfMap_eq_zero_imp {U : Set ℂ} {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) U) (hψ_bij : BijOn ψ (ball (0 : ℂ) 1) U)
    {A : Set (OnePoint ℂ)} (hA : MeasurableSet A) (hzero : harmonicMeasureOfMap ψ A = 0) :
    harmonicMeasureOfMap φ A = 0 := by
  have hUo : IsOpen U := hφ_bij.image_eq ▸
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφ hφ_bij.injOn
  have hφ_inv_diff : DifferentiableOn ℂ (Function.invFunOn φ (ball (0 : ℂ) 1)) U := by
    have hinv := DifferentiableOn.invFunOn hφ isOpen_ball hφ_bij.injOn
    rwa [hφ_bij.image_eq] at hinv
  have hψ_inv_diff : DifferentiableOn ℂ (Function.invFunOn ψ (ball (0 : ℂ) 1)) U := by
    have hinv := DifferentiableOn.invFunOn hψ isOpen_ball hψ_bij.injOn
    rwa [hψ_bij.image_eq] at hinv
  have hφ_inv_inj : InjOn (Function.invFunOn φ (ball (0 : ℂ) 1)) U :=
    hφ_bij.surjOn.invOn_invFunOn.2.injOn
  have hψ_inv_inj : InjOn (Function.invFunOn ψ (ball (0 : ℂ) 1)) U :=
    hψ_bij.surjOn.invOn_invFunOn.2.injOn
  have hφ_inv_img : Function.invFunOn φ (ball (0 : ℂ) 1) '' U = ball (0 : ℂ) 1 := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hφ_bij.surjOn.mapsTo_invFunOn hw
    · intro hz; exact ⟨φ z, hφ_bij.mapsTo hz, hφ_bij.injOn.leftInvOn_invFunOn hz⟩
  have hψ_inv_img : Function.invFunOn ψ (ball (0 : ℂ) 1) '' U = ball (0 : ℂ) 1 := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hψ_bij.surjOn.mapsTo_invFunOn hw
    · intro hz; exact ⟨ψ z, hψ_bij.mapsTo hz, hψ_bij.injOn.leftInvOn_invFunOn hz⟩
  obtain ⟨u, a, hm_eq⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp
    hUo hφ_inv_diff hψ_inv_diff hφ_inv_inj hψ_inv_inj hφ_inv_img hψ_inv_img
  let m : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hfz : φ z ∈ U := hφ_bij.mapsTo hz
    have h1 := hm_eq hfz
    dsimp only at h1
    rw [hφ_bij.injOn.leftInvOn_invFunOn hz] at h1
    have h1' : Function.invFunOn ψ (ball (0 : ℂ) 1) (φ z) = m z := h1
    rw [← h1']
    exact hψ_bij.surjOn.mapsTo_invFunOn hfz
  have hm_comp : EqOn φ (fun z ↦ ψ (m z)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hfz : φ z ∈ U := hφ_bij.mapsTo hz
    have h1 := hm_eq hfz
    dsimp only at h1
    rw [hφ_bij.injOn.leftInvOn_invFunOn hz] at h1
    have h2 := congrArg ψ h1
    rw [hψ_bij.surjOn.rightInvOn_invFunOn hfz] at h2
    exact h2
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a
  have hae_fin := ae_finite_radialLimitAt_of_differentiableOn_injOn hφ hφ_bij.injOn
  rw [harmonicMeasureOfMap_apply hφ.continuousOn hA]
  rw [harmonicMeasureOfMap_apply hψ.continuousOn hA] at hzero
  set E : Set ℂ := {ξ ∈ unitCircleSet | radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ ∈ A}
  set B_good : Set ℂ :=
    {ξ ∈ unitCircleSet | ∃ L : ℂ, HasRadialLimitAt (fun z ↦ (φ z : OnePoint ℂ)) ξ (L : OnePoint ℂ)}
  have hB_compl0 : unitCircleMeasure B_goodᶜ = 0 := by
    rw [← mem_ae_iff]
    filter_upwards [ae_mem_unitCircleSet, hae_fin] with ξ hξ hL
    exact ⟨hξ, hL⟩
  have hmE_sub : m '' (E ∩ B_good) ⊆
      {ζ ∈ unitCircleSet | radialLimit (fun z ↦ (ψ z : OnePoint ℂ)) ζ ∈ A} := by
    rintro _ ⟨ξ, ⟨hξE, hξB⟩, rfl⟩
    have hξu : ξ ∈ unitCircleSet := hξE.1
    have hξ_norm : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξu
    have hmξu : m ξ ∈ unitCircleSet :=
      mem_unitCircleSet_iff.mpr (mobius_norm_eq_one_iff.mpr hξ_norm)
    refine ⟨hmξu, ?_⟩
    obtain ⟨L, hL⟩ := hξB.2
    have hrad_eq : radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ = (L : OnePoint ℂ) :=
      hL.radialLimit_eq
    have hφ_lim : Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L) := by
      simpa [Function.comp_def] using
        OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hL
    let γ : ℝ → ℂ := fun r ↦ m ((r : ℂ) * ξ)
    have hγ_cont : ContinuousOn γ (Ico 0 1) := by
      refine hm_diff.continuousOn.comp ?_ (fun r hr ↦ ?_)
      · exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1, hξ_norm, mul_one]; exact hr.2
    have hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1) := fun r hr ↦ by
      apply hm_maps
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1, hξ_norm, mul_one]; exact hr.2
    have hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 (m ξ)) := by
      have hne : 1 - starRingEnd ℂ (a : ℂ) * ξ ≠ 0 := fun h0 ↦ by
        have h1 : ‖starRingEnd ℂ (a : ℂ) * ξ‖ < 1 := by
          rw [norm_mul, Complex.norm_conj, hξ_norm, mul_one]; exact a.norm_lt_one
        have hsub : starRingEnd ℂ (a : ℂ) * ξ = 1 := (sub_eq_zero.mp h0).symm
        rw [hsub, norm_one] at h1; exact lt_irrefl 1 h1
      have hmc : ContinuousAt m ξ :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hne)
      have hlin : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] 1) (𝓝 ξ) := by
        have hca : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * ξ) 1 :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt
        simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
      exact hmc.tendsto.comp hlin
    have hψγ : Tendsto (ψ ∘ γ) (𝓝[<] 1) (𝓝 L) := by
      refine hφ_lim.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hrz : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1, hξ_norm, mul_one]; exact hr.2
      exact hm_comp hrz
    have hmξ_sph : m ξ ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (mem_unitCircleSet_iff.mp hmξu)
    have hψ_ang := hasAngularLimitAt_of_injOn_of_tendsto_curve hψ hψ_bij.injOn hmξ_sph
      hγ_cont hγ_maps hγ_lim hψγ
    have hψ_rad := hψ_ang.hasRadialLimitAt hmξ_sph
    rw [hψ_rad.radialLimit_eq, ← hrad_eq]
    exact hξE.2
  have hmE_zero : unitCircleMeasure (m '' (E ∩ B_good)) = 0 :=
    measure_mono_null hmE_sub hzero
  let mInv : ℂ → ℂ := fun w ↦
    ((star (u : ℂ)) : ℂ) * ((w - (-(u : ℂ) * (a : ℂ))) /
      (1 - starRingEnd ℂ (-(u : ℂ) * (a : ℂ)) * w))
  have hm_left : ∀ z ∈ unitCircleSet, mInv (m z) = z := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz
    have hden1 : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 := fun h0 ↦ by
      have h1 : ‖starRingEnd ℂ (a : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj, hz1, mul_one]; exact a.norm_lt_one
      have hsub : starRingEnd ℂ (a : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
      rw [hsub, norm_one] at h1; exact lt_irrefl 1 h1
    have hu_star : star (u : ℂ) * (u : ℂ) = 1 := by
      have h1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = ((‖(u : ℂ)‖ : ℂ) ^ 2) :=
        Complex.conj_mul' (u : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_pow] at h1
      exact h1
    dsimp only [mInv, m]
    have hconj_u : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := hu_star
    have ha_eq : 1 - starRingEnd ℂ (a : ℂ) * (a : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 : ‖starRingEnd ℂ (a : ℂ) * (a : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]; nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)]
      have hsub : starRingEnd ℂ (a : ℂ) * (a : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      rw [hsub, norm_one] at h1; exact lt_irrefl 1 h1
    have hnum_den : (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) -
        (-(u : ℂ) * (a : ℂ)) =
        ((u : ℂ) * (z * (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)))) /
          (1 - starRingEnd ℂ (a : ℂ) * z) := by
      rw [eq_div_iff hden1, sub_mul, mul_assoc (u : ℂ), div_mul_cancel₀ _ hden1]; ring
    have hden_eq : 1 - starRingEnd ℂ (-(u : ℂ) * (a : ℂ)) *
          ((u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) =
        (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z) := by
      rw [eq_div_iff hden1, sub_mul, one_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hden1]
      simp only [map_mul, map_neg]
      linear_combination starRingEnd ℂ (a : ℂ) * (z - (a : ℂ)) * hconj_u
    rw [hnum_den, hden_eq, div_div_div_cancel_right₀ hden1, mul_div_assoc,
      mul_div_assoc, div_self ha_eq, mul_one, ← mul_assoc, hu_star, one_mul]
  have hE_good_sub : E ∩ B_good ⊆ mInv '' (m '' (E ∩ B_good)) := fun ξ hξ ↦
    ⟨m ξ, ⟨ξ, hξ, rfl⟩, hm_left ξ hξ.1.1⟩
  have hna : ‖-(u : ℂ) * (a : ℂ)‖ < 1 := by
    rw [norm_mul, norm_neg, Circle.norm_coe, one_mul]; exact a.norm_lt_one
  let a' : Complex.UnitDisc := Complex.UnitDisc.mk (-(u : ℂ) * (a : ℂ)) hna
  let u' : Circle := u⁻¹
  have hmInv_eq : mInv = fun w : ℂ ↦
      (u' : ℂ) * ((w - (a' : ℂ)) / (1 - starRingEnd ℂ (a' : ℂ) * w)) := by
    ext w
    have hsu : star (u : ℂ) = (u' : ℂ) := by
      change starRingEnd ℂ (u : ℂ) = ((u⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv]
      exact (Complex.inv_eq_conj (Circle.norm_coe u)).symm
    have ha' : (a' : ℂ) = -(u : ℂ) * (a : ℂ) := rfl
    simp only [mInv, hsu, ha']
  have hmInv_zero : unitCircleMeasure (mInv '' (m '' (E ∩ B_good))) = 0 := by
    rw [hmInv_eq]
    exact unitCircleMeasure_image_eq_zero_of_mobius hmE_zero
  have hE_good_zero : unitCircleMeasure (E ∩ B_good) = 0 :=
    measure_mono_null hE_good_sub hmInv_zero
  have hE_sub : E ⊆ (E ∩ B_good) ∪ B_goodᶜ := fun ξ hξ ↦ by
    by_cases hB : ξ ∈ B_good
    · exact Or.inl ⟨hξ, hB⟩
    · exact Or.inr hB
  exact measure_mono_null hE_sub (measure_union_null hE_good_zero hB_compl0)

/-- **Basepoint independence of null sets for harmonic measure**: if `φ` and `ψ` are conformal
bijections from `ball 0 1` onto the same domain `U : Set ℂ`, then `harmonicMeasureOfMap φ` and
`harmonicMeasureOfMap ψ` have the exact same null sets in `OnePoint ℂ`. -/
theorem harmonicMeasureOfMap_eq_zero_iff_of_bijOn {U : Set ℂ} {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) U) (hψ_bij : BijOn ψ (ball (0 : ℂ) 1) U)
    (A : Set (OnePoint ℂ)) :
    harmonicMeasureOfMap φ A = 0 ↔ harmonicMeasureOfMap ψ A = 0 := by
  have hmeas : ∀ {B : Set (OnePoint ℂ)}, MeasurableSet B →
      (harmonicMeasureOfMap φ B = 0 ↔ harmonicMeasureOfMap ψ B = 0) := fun hB ↦
    ⟨fun h0 ↦ harmonicMeasureOfMap_eq_zero_imp hψ hφ hψ_bij hφ_bij hB h0,
      fun h0 ↦ harmonicMeasureOfMap_eq_zero_imp hφ hψ hφ_bij hψ_bij hB h0⟩
  constructor
  · intro hA0
    obtain ⟨B, hAB, hB_meas, hB0⟩ := exists_measurable_superset_of_null hA0
    exact measure_mono_null hAB ((hmeas hB_meas).mp hB0)
  · intro hA0
    obtain ⟨B, hAB, hB_meas, hB0⟩ := exists_measurable_superset_of_null hA0
    exact measure_mono_null hAB ((hmeas hB_meas).mpr hB0)

/-- **Basepoint independence of full-measure Borel sets for harmonic measure**. -/
theorem harmonicMeasureOfMap_eq_one_iff_of_bijOn {U : Set ℂ} {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) U) (hψ_bij : BijOn ψ (ball (0 : ℂ) 1) U)
    {A : Set (OnePoint ℂ)} (hA : MeasurableSet A) :
    harmonicMeasureOfMap φ A = 1 ↔ harmonicMeasureOfMap ψ A = 1 := by
  have _ : IsProbabilityMeasure (harmonicMeasureOfMap φ) :=
    isProbabilityMeasure_harmonicMeasureOfMap hφ.continuousOn
  have _ : IsProbabilityMeasure (harmonicMeasureOfMap ψ) :=
    isProbabilityMeasure_harmonicMeasureOfMap hψ.continuousOn
  rw [← prob_compl_eq_zero_iff hA, ← prob_compl_eq_zero_iff hA]
  exact harmonicMeasureOfMap_eq_zero_iff_of_bijOn hφ hψ hφ_bij hψ_bij Aᶜ

/-- Existence and basepoint independence of conformal harmonic measure on any proper simply
connected plane domain `U ⊊ ℂ`. -/
theorem exists_harmonicMeasureOfMap_eq_zero_iff {U : Set ℂ} (hUo : IsOpen U)
    (hUsc : IsSimplyConnected U) (hU_ne : U ≠ univ) :
    ∃ φ : ℂ → ℂ, BijOn φ (ball (0 : ℂ) 1) U ∧ DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) → BijOn ψ (ball (0 : ℂ) 1) U →
        ∀ A : Set (OnePoint ℂ),
          harmonicMeasureOfMap φ A = 0 ↔ harmonicMeasureOfMap ψ A = 0 := by
  obtain ⟨f, hfbij, hfd, hfinv_d, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hUo hUsc hU_ne
  let φ : ℂ → ℂ := Function.invFunOn f U
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) U :=
    ⟨hfbij.surjOn.mapsTo_invFunOn, hfbij.surjOn.invOn_invFunOn.2.injOn,
      fun z hz ↦ ⟨f z, hfbij.mapsTo hz, hleft hz⟩⟩
  refine ⟨φ, hφ_bij, hfinv_d, fun ψ hψ_diff hψ_bij A ↦
    harmonicMeasureOfMap_eq_zero_iff_of_bijOn hfinv_d hψ_diff hφ_bij hψ_bij A⟩

/-- **Topological support of harmonic measure on `OnePoint ℂ`**: for any conformal map
`φ : ℂ → ℂ` on `ball 0 1` with image `U = φ '' ball 0 1`, the topological support of
`harmonicMeasureOfMap φ` on `OnePoint ℂ` equals the frontier of `(↑) '' U` in `OnePoint ℂ`. -/
theorem mem_support_harmonicMeasureOfMap_iff_mem_frontier {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (v : OnePoint ℂ) :
    v ∈ (harmonicMeasureOfMap φ).support ↔
      v ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' (φ '' ball (0 : ℂ) 1)) := by
  let U : Set ℂ := φ '' ball (0 : ℂ) 1
  let Uhat : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' U
  have hUo : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφ hinj
  have hUhat_open : IsOpen Uhat := OnePoint.isOpen_image_coe.mpr hUo
  have hfront_eq : frontier Uhat = closure Uhat \ Uhat := hUhat_open.frontier_eq
  constructor
  · intro hv
    by_contra hnv
    have hcompl_open : IsOpen (frontier Uhat)ᶜ := isClosed_frontier.isOpen_compl
    have hcompl_meas : MeasurableSet (frontier Uhat)ᶜ := hcompl_open.measurableSet
    have hzero : harmonicMeasureOfMap φ (frontier Uhat)ᶜ = 0 := by
      have hae_front : ∀ᵐ ξ ∂unitCircleMeasure,
          radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ ∈ frontier Uhat := by
        filter_upwards [ae_mem_unitCircleSet,
          ae_hasRadialLimitAt_of_differentiableOn_injOn hφ hinj] with ξ hξ ⟨w, hw⟩
        rw [hfront_eq]
        have hξ1 : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
        have hrad_eq : radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ = w := hw.radialLimit_eq
        rw [hrad_eq]
        refine ⟨?_, ?_⟩
        · have h_in : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (φ ((r : ℂ) * ξ) : OnePoint ℂ) ∈ Uhat := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            refine ⟨φ ((r : ℂ) * ξ), ⟨(r : ℂ) * ξ, ?_, rfl⟩, rfl⟩
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hξ1, mul_one]
            exact hr.2
          exact mem_closure_of_tendsto hw h_in
        · rintro ⟨w₀, hw₀, rfl⟩
          obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hUo w₀ hw₀
          have hK_sub : closedBall w₀ (δ / 2) ⊆ U :=
            (closedBall_subset_ball (by linarith)).trans hball_U
          have hlim_c : Tendsto (fun r : ℝ ↦ φ ((r : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w₀) := by
            simpa [Function.comp_def] using
              OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hw
          have hrz_ball : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hξ1, mul_one]
            exact hr.2
          have hrz_lim : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] 1) (𝓝 ξ) := by
            have hca : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * ξ) 1 :=
              (Complex.continuous_ofReal.mul continuous_const).continuousAt
            simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
          have hξ_not_ball : ξ ∉ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, hξ1]; exact lt_irrefl 1
          have hev_out := TauCeti.eventually_notMem_of_tendsto_of_notMem isOpen_ball hφ hinj
            hrz_ball hrz_lim hξ_not_ball (isCompact_closedBall w₀ (δ / 2)) hK_sub
          obtain ⟨r, hr1, hr2⟩ :=
            (hev_out.and (hlim_c.eventually_mem (closedBall_mem_nhds w₀ (half_pos hδ)))).exists
          exact hr1 hr2
      rw [harmonicMeasureOfMap_apply hφ.continuousOn hcompl_meas]
      exact measure_mono_null (fun ξ hξ ↦ hξ.2) (ae_iff.mp hae_front)
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨(frontier Uhat)ᶜ, hcompl_open.mem_nhds hnv, hzero⟩) hv
  · intro hv
    by_contra hnsupp
    rw [hfront_eq] at hv
    rw [Measure.notMem_support_iff_exists] at hnsupp
    obtain ⟨V, hV_nhds, hV0⟩ := hnsupp
    obtain ⟨O, hOV, hO_open, hvO⟩ := _root_.mem_nhds_iff.mp hV_nhds
    have hO0 : harmonicMeasureOfMap φ O = 0 := measure_mono_null hOV hV0
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
      let _ : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
      SimplyConnectedSpace.ofContractible _
    cases v using OnePoint.rec with
    | coe w₀ =>
      have hw₀_notU : w₀ ∉ U := fun h ↦ hv.2 ⟨w₀, h, rfl⟩
      have hpre_open : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' O) :=
        OnePoint.isOpenEmbedding_coe.continuous.isOpen_preimage O hO_open
      obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hpre_open w₀ hvO
      have hB_open : IsOpen (((↑) : ℂ → OnePoint ℂ) '' ball w₀ δ) :=
        OnePoint.isOpen_image_coe.mpr isOpen_ball
      have hB0 : harmonicMeasureOfMap φ (((↑) : ℂ → OnePoint ℂ) '' ball w₀ δ) = 0 :=
        measure_mono_null (image_subset_iff.mpr hball_sub) hO0
      let g : ℂ → ℂ := fun z ↦ (φ z - w₀)⁻¹
      have hne : ∀ z ∈ ball (0 : ℂ) 1, φ z - w₀ ≠ 0 := fun z hz h0 ↦
        hw₀_notU ⟨z, hz, sub_eq_zero.mp h0⟩
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
        (hφ.sub_const w₀).inv hne
      have hg_inj : InjOn g (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
        hinj hz₁ hz₂ (sub_left_inj.mp (inv_inj.mp heq))
      have hg_H : InHardySpace (1 / 4) g :=
        inHardySpace_of_differentiableOn_injOn hg_diff hg_inj (by norm_num) (by norm_num)
      have hg_nz : (0 : ℂ) ∉ g '' ball (0 : ℂ) 1 := by
        rintro ⟨z, hz, hgz⟩
        exact inv_ne_zero (hne z hz) hgz
      obtain ⟨η, hη_diff, hη_pow⟩ :=
        TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball hg_diff hg_nz
          (by norm_num : (8 : ℕ) ≠ 0)
      have hη_norm_eq : ∀ z ∈ ball (0 : ℂ) 1, ‖η z‖ = ‖g z‖ ^ (1 / 8 : ℝ) := fun z hz ↦ by
        have h8 : ‖η z‖ ^ 8 = ‖g z‖ := by
          have hpow := hη_pow hz
          dsimp only at hpow
          rw [← norm_pow, hpow]
        calc ‖η z‖ = (‖η z‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul (norm_nonneg _), show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
                Real.rpow_one]
          _ = ‖g z‖ ^ (1 / 8 : ℝ) := by
              rw [show (‖η z‖ ^ (8 : ℝ)) = ‖η z‖ ^ (8 : ℕ) by norm_cast, h8]
      have hη_H2 : InHardySpace 2 η := by
        have h2eq : (2 : ℝ) * (1 / 8 : ℝ) = 1 / 4 := by norm_num
        exact (inHardySpace_iff_of_norm_eq_rpow (by norm_num) hη_norm_eq).mpr (h2eq ▸ hg_H)
      rw [harmonicMeasureOfMap_apply hφ.continuousOn hB_open.measurableSet] at hB0
      have hae_out : ∀ᵐ ξ ∂unitCircleMeasure,
          radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ ∉ ((↑) : ℂ → OnePoint ℂ) '' ball w₀ δ := by
        rw [ae_iff]
        refine measure_mono_null (fun ξ hξ ↦ ?_)
          (measure_union_null hB0 (ae_iff.mp ae_mem_unitCircleSet))
        by_cases hξu : ξ ∈ unitCircleSet
        · exact Or.inl ⟨hξu, by simpa using hξ⟩
        · exact Or.inr hξu
      have hae_η : ∀ᵐ ξ ∂unitCircleMeasure,
          ∃ L : ℝ, L ≤ δ⁻¹ ^ (1 / 8 : ℝ) ∧
            Tendsto (fun s : ℝ ↦ ‖η ((s : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 L) := by
        filter_upwards [ae_mem_unitCircleSet,
          ae_finite_radialLimitAt_of_differentiableOn_injOn hφ hinj, hae_out] with
          ξ hξ ⟨L₀, hL₀⟩ hnot
        have hrad_eq : radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ = (L₀ : OnePoint ℂ) :=
          hL₀.radialLimit_eq
        rw [hrad_eq] at hnot
        have hL₀_dist : δ ≤ ‖L₀ - w₀‖ := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨L₀, by simpa [mem_ball, Complex.dist_eq] using hlt, rfl⟩
        have hL₀_ne : L₀ - w₀ ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le hL₀_dist).ne'
        have hφ_lim : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L₀) := by
          simpa [Function.comp_def] using
            OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hL₀
        have hg_lim : Tendsto (fun s : ℝ ↦ g ((s : ℂ) * ξ)) (𝓝[<] 1) (𝓝 ((L₀ - w₀)⁻¹)) :=
          (hφ_lim.sub_const w₀).inv₀ hL₀_ne
        have hξ1 : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
        have hη_lim : Tendsto (fun s : ℝ ↦ ‖η ((s : ℂ) * ξ)‖) (𝓝[<] 1)
            (𝓝 (‖(L₀ - w₀)⁻¹‖ ^ (1 / 8 : ℝ))) := by
          have h1 : Tendsto (fun s : ℝ ↦ ‖g ((s : ℂ) * ξ)‖ ^ (1 / 8 : ℝ)) (𝓝[<] 1)
              (𝓝 (‖(L₀ - w₀)⁻¹‖ ^ (1 / 8 : ℝ))) :=
            (hg_lim.norm).rpow_const (Or.inr (by norm_num))
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
          have hsz : (s : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le, hξ1, mul_one]
            exact hs.2
          exact (hη_norm_eq _ hsz).symm
        refine ⟨‖(L₀ - w₀)⁻¹‖ ^ (1 / 8 : ℝ), ?_, hη_lim⟩
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        rw [norm_inv]
        exact inv_anti₀ hδ hL₀_dist
      have hη_le := norm_le_of_inHardySpace_two_ae_radial_limsup hη_diff hη_H2 (by positivity) hae_η
      have hUhat_sub : Uhat ⊆ (((↑) : ℂ → OnePoint ℂ) '' ball w₀ δ)ᶜ := by
        rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩ ⟨w', hw', hww'⟩
        have heq : w' = φ z := OnePoint.coe_eq_coe.mp hww'
        rw [heq] at hw'
        have hlt : ‖φ z - w₀‖ < δ := by simpa [mem_ball, Complex.dist_eq] using hw'
        have h1 : ‖g z‖ ≤ δ⁻¹ := by
          have hle8 := pow_le_pow_left₀ (norm_nonneg _) (hη_le z hz) 8
          have hrw : (δ⁻¹ ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = δ⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hδ.le)]
            norm_num
          have hpow := hη_pow hz
          dsimp only at hpow
          rw [← norm_pow, hpow, hrw] at hle8
          exact hle8
        have hinv : δ ≤ ‖φ z - w₀‖ := by
          have hpos : 0 < ‖φ z - w₀‖ := norm_pos_iff.mpr (hne z hz)
          have h2 : ‖φ z - w₀‖⁻¹ ≤ δ⁻¹ := by simpa [g, norm_inv] using h1
          exact (inv_le_inv₀ hpos hδ).mp h2
        linarith
      have hcl_sub : closure Uhat ⊆ (((↑) : ℂ → OnePoint ℂ) '' ball w₀ δ)ᶜ :=
        closure_minimal hUhat_sub hB_open.isClosed_compl
      exact hcl_sub hv.1 ⟨w₀, mem_ball_self hδ, rfl⟩
    | infty =>
      obtain ⟨w₀, hw₀_notU⟩ :=
        nonempty_compl.mpr (image_ne_univ_of_differentiableOn_injOn hφ hinj)
      have hK_comp : IsCompact ((((↑) : ℂ → OnePoint ℂ) ⁻¹' O)ᶜ) :=
        ((OnePoint.isOpen_iff_of_mem hvO).mp hO_open).2
      obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
      let R : ℝ := max R₀ 1
      have hC_sub : (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R)ᶜ ⊆ O := by
        intro x hx
        cases x using OnePoint.rec with
        | infty => exact hvO
        | coe z =>
          by_contra hzO
          have hzc : z ∈ (((↑) : ℂ → OnePoint ℂ) ⁻¹' O)ᶜ := hzO
          have hzR : z ∈ closedBall (0 : ℂ) R :=
            closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hzc)
          exact hx ⟨z, hzR, rfl⟩
      have hC_open : IsOpen (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R)ᶜ :=
        (OnePoint.isClosed_image_coe.mpr
          ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩).isOpen_compl
      have hC0 : harmonicMeasureOfMap φ (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R)ᶜ = 0 :=
        measure_mono_null hC_sub hO0
      let g : ℂ → ℂ := fun z ↦ φ z - w₀
      have hne : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := fun z hz h0 ↦
        hw₀_notU ⟨z, hz, sub_eq_zero.mp h0⟩
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hφ.sub_const w₀
      have hg_inj : InjOn g (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
        hinj hz₁ hz₂ (sub_left_inj.mp heq)
      have hg_H : InHardySpace (1 / 4) g :=
        inHardySpace_of_differentiableOn_injOn hg_diff hg_inj (by norm_num) (by norm_num)
      have hg_nz : (0 : ℂ) ∉ g '' ball (0 : ℂ) 1 := by
        rintro ⟨z, hz, hgz⟩
        exact hne z hz hgz
      obtain ⟨η, hη_diff, hη_pow⟩ :=
        TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball hg_diff hg_nz
          (by norm_num : (8 : ℕ) ≠ 0)
      have hη_norm_eq : ∀ z ∈ ball (0 : ℂ) 1, ‖η z‖ = ‖g z‖ ^ (1 / 8 : ℝ) := fun z hz ↦ by
        have h8 : ‖η z‖ ^ 8 = ‖g z‖ := by
          have hpow := hη_pow hz
          dsimp only at hpow
          rw [← norm_pow, hpow]
        calc ‖η z‖ = (‖η z‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul (norm_nonneg _), show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
                Real.rpow_one]
          _ = ‖g z‖ ^ (1 / 8 : ℝ) := by
              rw [show (‖η z‖ ^ (8 : ℝ)) = ‖η z‖ ^ (8 : ℕ) by norm_cast, h8]
      have hη_H2 : InHardySpace 2 η := by
        have h2eq : (2 : ℝ) * (1 / 8 : ℝ) = 1 / 4 := by norm_num
        exact (inHardySpace_iff_of_norm_eq_rpow (by norm_num) hη_norm_eq).mpr (h2eq ▸ hg_H)
      rw [harmonicMeasureOfMap_apply hφ.continuousOn hC_open.measurableSet] at hC0
      have hae_in : ∀ᵐ ξ ∂unitCircleMeasure,
          radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ ∈
            ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R := by
        rw [ae_iff]
        refine measure_mono_null (fun ξ hξ ↦ ?_)
          (measure_union_null hC0 (ae_iff.mp ae_mem_unitCircleSet))
        by_cases hξu : ξ ∈ unitCircleSet
        · exact Or.inl ⟨hξu, hξ⟩
        · exact Or.inr hξu
      have hae_η : ∀ᵐ ξ ∂unitCircleMeasure,
          ∃ L : ℝ, L ≤ (R + ‖w₀‖) ^ (1 / 8 : ℝ) ∧
            Tendsto (fun s : ℝ ↦ ‖η ((s : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 L) := by
        filter_upwards [ae_mem_unitCircleSet,
          ae_finite_radialLimitAt_of_differentiableOn_injOn hφ hinj, hae_in] with
          ξ hξ ⟨L₀, hL₀⟩ hin
        have hrad_eq : radialLimit (fun z ↦ (φ z : OnePoint ℂ)) ξ = (L₀ : OnePoint ℂ) :=
          hL₀.radialLimit_eq
        rw [hrad_eq] at hin
        obtain ⟨L₁, hL₁, hL_eq⟩ := hin
        have hL₀_eq : L₀ = L₁ := (OnePoint.coe_eq_coe.mp hL_eq).symm
        have hL₀_norm : ‖L₀‖ ≤ R := by
          rw [hL₀_eq]; exact mem_closedBall_zero_iff.mp hL₁
        have hφ_lim : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L₀) := by
          simpa [Function.comp_def] using
            OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hL₀
        have hg_lim : Tendsto (fun s : ℝ ↦ g ((s : ℂ) * ξ)) (𝓝[<] 1) (𝓝 (L₀ - w₀)) :=
          hφ_lim.sub_const w₀
        have hξ1 : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
        have hη_lim : Tendsto (fun s : ℝ ↦ ‖η ((s : ℂ) * ξ)‖) (𝓝[<] 1)
            (𝓝 (‖L₀ - w₀‖ ^ (1 / 8 : ℝ))) := by
          have h1 : Tendsto (fun s : ℝ ↦ ‖g ((s : ℂ) * ξ)‖ ^ (1 / 8 : ℝ)) (𝓝[<] 1)
              (𝓝 (‖L₀ - w₀‖ ^ (1 / 8 : ℝ))) :=
            (hg_lim.norm).rpow_const (Or.inr (by norm_num))
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
          have hsz : (s : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le, hξ1, mul_one]
            exact hs.2
          exact (hη_norm_eq _ hsz).symm
        refine ⟨‖L₀ - w₀‖ ^ (1 / 8 : ℝ), ?_, hη_lim⟩
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        exact (norm_sub_le L₀ w₀).trans (by linarith)
      have hη_le := norm_le_of_inHardySpace_two_ae_radial_limsup hη_diff hη_H2 (by positivity) hae_η
      have hUhat_sub : Uhat ⊆ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) (R + 2 * ‖w₀‖) := by
        rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨φ z, mem_closedBall_zero_iff.mpr ?_, rfl⟩
        have hle8 := pow_le_pow_left₀ (norm_nonneg _) (hη_le z hz) 8
        have hrw : ((R + ‖w₀‖) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = R + ‖w₀‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hpow := hη_pow hz
        dsimp only at hpow
        rw [← norm_pow, hpow, hrw] at hle8
        calc ‖φ z‖ = ‖(φ z - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖φ z - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ (R + ‖w₀‖) + ‖w₀‖ := by linarith
          _ = R + 2 * ‖w₀‖ := by ring
      have hcl_closed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) (R + 2 * ‖w₀‖)) :=
        OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      have hcl_sub := closure_minimal hUhat_sub hcl_closed
      rcases hcl_sub hv.1 with ⟨_, _, hne⟩
      exact OnePoint.coe_ne_infty _ hne

/-- Concrete support characterization for the identity map `id` on `ball 0 1`:
`supp (harmonicMeasureOfMap id) = sphere 0 1` inside `OnePoint ℂ`. -/
theorem mem_support_harmonicMeasureOfMap_id_iff (v : OnePoint ℂ) :
    v ∈ (harmonicMeasureOfMap id).support ↔
      v ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
  simpa only [image_id] using
    mem_support_harmonicMeasureOfMap_iff_mem_frontier differentiableOn_id
      (injOn_id (ball (0 : ℂ) 1)) v

/-- Positive non-vacuity witness: `(1 : OnePoint ℂ)` lies in the support of
`harmonicMeasureOfMap id`. -/
theorem one_mem_support_harmonicMeasureOfMap_id :
    ((1 : ℂ) : OnePoint ℂ) ∈ (harmonicMeasureOfMap id).support := by
  rw [mem_support_harmonicMeasureOfMap_id_iff]
  have h1 : (1 : ℂ) ∈ frontier (ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm, norm_one]
  have hemb : ((↑) : ℂ → OnePoint ℂ) '' frontier (ball (0 : ℂ) 1) ⊆
      frontier (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
    rw [isOpen_ball.frontier_eq, (OnePoint.isOpen_image_coe.mpr isOpen_ball).frontier_eq]
    rintro _ ⟨w, ⟨hw_cl, hw_not⟩, rfl⟩
    refine ⟨?_, fun ⟨u, hu, huw⟩ ↦ hw_not ((OnePoint.coe_eq_coe.mp huw) ▸ hu)⟩
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hw_cl)
  exact hemb ⟨1, h1, rfl⟩

/-- Negative witness: `(0 : OnePoint ℂ)` does not lie in the support of
`harmonicMeasureOfMap id`. -/
theorem zero_notMem_support_harmonicMeasureOfMap_id :
    ((0 : ℂ) : OnePoint ℂ) ∉ (harmonicMeasureOfMap id).support := by
  rw [mem_support_harmonicMeasureOfMap_id_iff,
    (OnePoint.isOpen_image_coe.mpr isOpen_ball).frontier_eq]
  intro ⟨_, hnot⟩
  exact hnot ⟨0, mem_ball_self one_pos, rfl⟩

end HarmonicMeasure

end Complex
