/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSLift
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic

import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Kustaanheimo–Stiefel Pullback in $W^{1,2}$

This module constructs the $W^{1,2}(B(p_0, \delta))$ pullback of a tangential weak-derivative
family `D l` under the lifted Kustaanheimo–Stiefel map `ksLift`:

1. **Radial $S^1$-invariant cutoffs and Hardy-to-$L^2$ pullback**: `radialCutoff4` with gradient
   bound `O(ε⁻¹)` on `ball 0 (2 * ε)` and `ksLift_pullback_memLp_and_bound` via the 3D Hardy
   inequality `hardy_ineq_euc3d` and coarea `integral_comp_ksLift`.
2. **Weak derivatives of the pullback (`exists_ksLift_w1p_family`)**: density of test functions in
   $W^{1,2}(\mathbb{R}^{3+d})$ yields weak $z$-derivatives
   `ksAdjoint (proj4 ·) (proj3 ∇w ∘ ksLift)`, while $S^1$-averaging `ksAvg` and chartwise descent
   `ksDescend` yield weak tangential derivatives `w_{m::l} ∘ ksLift`.

## Main declarations

* `radialCutoff4`, `exists_norm_gradient_radialCutoff4_le`, `volume_closedBall_euc4_le`,
  `volume_proj4_eq_zero`: radial cutoff and 4D volume estimates near $\{z = 0\}$.
* `ksLift_pullback_memLp_and_bound`, `integral_ksAvg_mul_eq`: pullback $L^2$ bounds and
  $S^1$-averaging integration identity.
* `exists_ksLift_w1p_family`: existence of the $W^{1,2}(B(p_0, \delta))$ pullback family `v l`.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

section KSPullback

/-- Radial $S^1$-invariant smooth cutoff on $\mathbb{R}^4$: equals `1` on `closedBall 0 ε` and
vanishes outside `ball 0 (2 * ε)`. -/
def radialCutoff4 (ε : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.smoothTransition (((2 * ε) ^ 2 - ‖z‖ ^ 2) / (3 * ε ^ 2))

lemma radialCutoff4_ksRot (ε θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    radialCutoff4 ε (ksRot θ z) = radialCutoff4 ε z := by
  simp only [radialCutoff4, norm_ksRot]

lemma radialCutoff4_one_of_le {ε : ℝ} (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : ‖z‖ ≤ ε) : radialCutoff4 ε z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg z]) hz]

lemma radialCutoff4_zero_of_le {ε : ℝ} (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : 2 * ε ≤ ‖z‖) : radialCutoff4 ε z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_nonpos_iff]
  right
  exact ⟨by nlinarith [pow_le_pow_left₀ (by positivity) hz 2], by positivity⟩

lemma contDiff_radialCutoff4 {ε : ℝ} :
    ContDiff ℝ ∞ (radialCutoff4 ε) := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦
      ((2 * ε) ^ 2 - ‖z‖ ^ 2) / (3 * ε ^ 2)) := by
    have hns : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ ‖z‖ ^ 2) := by
      have hid : ContDiff ℝ ∞ (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :=
        contDiff_id
      simpa only [id_eq, real_inner_self_eq_norm_sq] using
        (hid.inner ℝ hid : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) ↦ ⟪z, z⟫_ℝ)
    exact (contDiff_const.sub hns).div_const _
  exact Real.smoothTransition.contDiff.comp h1

lemma radialCutoff4_mem_Icc (ε : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    radialCutoff4 ε z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma exists_norm_gradient_radialCutoff4_le :
    ∃ C_rad : ℝ, 0 ≤ C_rad ∧ ∀ {ε : ℝ}, 0 < ε → ∀ z : EuclideanSpace ℝ (Fin 4),
      ‖∇ (radialCutoff4 ε) z‖ ≤ C_rad / ε := by
  have hcd1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨L₁, hL₁_bnd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcd1.continuousOn
  have hL₁ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ max L₁ 0 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have ht' : |deriv Real.smoothTransition t| ≤ L₁ := by
        simpa [Real.norm_eq_abs] using hL₁_bnd t ht
      exact ht'.trans (le_max_left L₁ 0)
    · have hd0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with ht0 | ht1
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds (lt_of_not_ge ht0)) fun s hs ↦
              Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [hev.deriv_eq, Pi.zero_def, deriv_const]
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_not_ge ht1)) fun s hs ↦
              Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
      rw [hd0, abs_zero]
      exact le_max_right L₁ 0
  let L := max L₁ 0
  have hL0 : 0 ≤ L := le_max_right L₁ 0
  refine ⟨4 * L / 3, by positivity, fun {ε} hε z ↦ ?_⟩
  by_cases hz : 2 * ε < ‖z‖
  · have hev : radialCutoff4 ε =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 4) | 2 * ε < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
        radialCutoff4_zero_of_le hε (le_of_lt hw)
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hev.fderiv_eq]
    simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity
  · push Not at hz
    have hg_cd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦
        ((2 * ε) ^ 2 - ‖w‖ ^ 2) / (3 * ε ^ 2))
        ((-(2 / (3 * ε ^ 2))) • (innerSL ℝ z)) z := by
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ (2 * ε) ^ 2 - ‖w‖ ^ 2)
          (-((2 : ℝ) • innerSL ℝ z)) z := by
        refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub ((2 * ε) ^ 2)).congr_fderiv ?_
        ext v; simp [two_smul]
      have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦
          ((2 * ε) ^ 2 - ‖w‖ ^ 2) * (3 * ε ^ 2)⁻¹)
          ((-(2 / (3 * ε ^ 2))) • (innerSL ℝ z)) z := by
        refine (h1.mul_const (3 * ε ^ 2)⁻¹).congr_fderiv ?_
        ext v; simp [div_eq_mul_inv]; ring
      simpa only [div_eq_mul_inv] using h2
    have hst : DifferentiableAt ℝ Real.smoothTransition
        (((2 * ε) ^ 2 - ‖z‖ ^ 2) / (3 * ε ^ 2)) :=
      (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
    have hfd : fderiv ℝ (radialCutoff4 ε) z =
        deriv Real.smoothTransition (((2 * ε) ^ 2 - ‖z‖ ^ 2) / (3 * ε ^ 2)) •
          ((-(2 / (3 * ε ^ 2))) • innerSL ℝ z) :=
      (hst.hasDerivAt.comp_hasFDerivAt z hg_cd).fderiv
    have h_inner_norm : ‖(innerSL ℝ z : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)‖ = ‖z‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).norm_map z
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, h_inner_norm]
    have habs : |deriv Real.smoothTransition (((2 * ε) ^ 2 - ‖z‖ ^ 2) / (3 * ε ^ 2))| ≤ L :=
      hL₁ _
    have h2 : |-(2 / (3 * ε ^ 2))| = 2 / (3 * ε ^ 2) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [h2]
    calc |deriv Real.smoothTransition _| * ((2 / (3 * ε ^ 2)) * ‖z‖)
        ≤ L * ((2 / (3 * ε ^ 2)) * (2 * ε)) := by gcongr
      _ = (4 * L / 3) / ε := by field_simp [hε.ne']; ring

lemma volume_closedBall_euc4_le {ε : ℝ} (hε : 0 < ε) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) (2 * ε)) ≤
      (2 * ε) ^ 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h := Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin 4))) 0
    (by positivity : 0 ≤ 2 * ε)
  rw [Measure.real_def, h, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← Measure.real_def]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono ball_subset_closedBall
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).measure_lt_top.ne)
    (by positivity)

lemma volume_proj4_eq_zero (d : ℕ) :
    volume {p : EuclideanSpace ℝ (Fin (4 + d)) | proj4 p = 0} = 0 := by
  have hne : (proj4CLM d).toLinearMap ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin (4 + d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) ↦
      L (pair4d (EuclideanSpace.single 0 1) 0) 0) h0
    have h1 : proj4 (pair4d (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin d))) 0 = 1 := by simp
    change proj4 _ 0 = 0 at hv
    linarith
  have hker : LinearMap.ker (proj4CLM d).toLinearMap ≠ ⊤ := fun htop ↦
    hne (LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  change volume (↑(LinearMap.ker (proj4CLM d).toLinearMap) :
    Set (EuclideanSpace ℝ (Fin (4 + d)))) = 0
  exact Measure.addHaar_submodule volume _ hker

private lemma inv_norm_le_one_add_inv_norm_sq {r : ℝ} (hr : 0 < r) :
    r⁻¹ ≤ 1 + r⁻¹ ^ 2 := by
  by_cases h1 : 1 ≤ r
  · have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith [sq_nonneg r⁻¹]
  · push Not at h1
    have : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr h1.le
    nlinarith

private lemma hardy_inv_norm_proj3_integrable {d : ℕ}
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) :
    Integrable (fun x ↦ (W1p.value w x) ^ 2 / ‖proj3 x‖) volume ∧
      ∫ x, (W1p.value w x) ^ 2 / ‖proj3 x‖ ≤
        (∫ x, (W1p.value w x) ^ 2) + 4 * ∫ x, ‖W1p.gradient w x‖ ^ 2 := by
  obtain ⟨hH_int, hH_le⟩ := hardy_ineq_euc3d w
  have hw_sq : Integrable (fun x ↦ (W1p.value w x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value w)).integrable_sq
  have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
    rw [ae_iff]; simpa using volume_proj3_eq_zero d
  have hm_inv : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖⁻¹)
      volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖(proj3CLM d) x‖) :=
      (proj3CLM d).continuous.norm
    have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖(proj3CLM d) x‖⁻¹)
        (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
      (measurable_inv.comp_aemeasurable
        hcont.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    simpa only [proj3CLM_apply] using h1
  have hv_ae_w : AEStronglyMeasurable (W1p.value w : _ → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value w)
  have hm : AEStronglyMeasurable (fun x ↦ (W1p.value w x) ^ 2 / ‖proj3 x‖) volume := by
    simp_rw [div_eq_mul_inv]
    exact (hv_ae_w.pow 2).mul hm_inv
  have hint : Integrable (fun x ↦ (W1p.value w x) ^ 2 / ‖proj3 x‖) volume := by
    refine (hw_sq.add hH_int).mono' hm ?_
    filter_upwards [hae_nz] with x hx
    have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
    calc (W1p.value w x) ^ 2 * ‖proj3 x‖⁻¹
        ≤ (W1p.value w x) ^ 2 * (1 + ‖proj3 x‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (inv_norm_le_one_add_inv_norm_sq hp) (sq_nonneg _)
      _ = (W1p.value w x) ^ 2 + (W1p.value w x) ^ 2 / ‖proj3 x‖ ^ 2 := by
          rw [div_eq_mul_inv]; ring
  refine ⟨hint, ?_⟩
  have hmono : ∫ x, (W1p.value w x) ^ 2 / ‖proj3 x‖ ≤
      ∫ x, ((W1p.value w x) ^ 2 + (W1p.value w x) ^ 2 / ‖proj3 x‖ ^ 2) := by
    refine integral_mono_ae hint (hw_sq.add hH_int) ?_
    filter_upwards [hae_nz] with x hx
    have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
    rw [div_eq_mul_inv]
    calc (W1p.value w x) ^ 2 * ‖proj3 x‖⁻¹
        ≤ (W1p.value w x) ^ 2 * (1 + ‖proj3 x‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (inv_norm_le_one_add_inv_norm_sq hp) (sq_nonneg _)
      _ = (W1p.value w x) ^ 2 + (W1p.value w x) ^ 2 / ‖proj3 x‖ ^ 2 := by
          rw [div_eq_mul_inv]; ring
  rw [integral_add hw_sq hH_int] at hmono
  linarith

lemma ksLift_pullback_memLp_and_bound {d : ℕ}
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) :
    MemLp (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ W1p.value w (ksLift p)) 2 volume ∧
    MemLp (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
      ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))) 2 volume ∧
    ∫ p : EuclideanSpace ℝ (Fin (4 + d)), (W1p.value w (ksLift p)) ^ 2 ≤
      (Real.pi / 4) * ((∫ x, (W1p.value w x) ^ 2) + 4 * ∫ x, ‖W1p.gradient w x‖ ^ 2) ∧
    ∫ p : EuclideanSpace ℝ (Fin (4 + d)),
        ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2 ≤
      Real.pi * ∫ x, ‖W1p.gradient w x‖ ^ 2 := by
  obtain ⟨hH_int, hH_le⟩ := hardy_inv_norm_proj3_integrable w
  have hv_ae : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ W1p.value w x)
      volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value w)
  have hg_ae : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ W1p.gradient w x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient w)
  have hv_lift_ae : AEStronglyMeasurable (fun p ↦ W1p.value w (ksLift p)) volume :=
    hv_ae.comp_quasiMeasurePreserving (quasiMeasurePreserving_ksLift d)
  have hg_lift_ae : AEStronglyMeasurable (fun p ↦ W1p.gradient w (ksLift p)) volume :=
    hg_ae.comp_quasiMeasurePreserving (quasiMeasurePreserving_ksLift d)
  have hfz_ae : AEStronglyMeasurable
      (fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))) volume := by
    simp_rw [ksAdjoint_def]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun a _ ↦ ?_
    have hc1 : AEStronglyMeasurable (fun p ↦ proj3 (W1p.gradient w (ksLift p)) a) volume := by
      have h1 : AEStronglyMeasurable (fun p ↦ ((proj3CLM d) (W1p.gradient w (ksLift p))) a)
          volume :=
        ((EuclideanSpace.proj a).continuous.comp
          (proj3CLM d).continuous).comp_aestronglyMeasurable hg_lift_ae
      simpa only [proj3CLM_apply] using h1
    have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ksGradRow a (proj4 p) := by
      change Continuous fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ ksGradRow a ((proj4CLM d) p)
      exact (continuous_ksGradRow a).comp (proj4CLM d).continuous
    exact hc1.smul hc2.aestronglyMeasurable
  have hv_int : Integrable (fun p ↦ (W1p.value w (ksLift p)) ^ 2) volume := by
    refine ⟨hv_lift_ae.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p ↦ ‖(W1p.value w (ksLift p)) ^ 2‖ₑ) =
        fun p ↦ ‖W1p.value w (ksLift p)‖ₑ ^ 2 := funext fun p ↦ by simp [eNorm_pow]
    rw [heq, lintegral_comp_ksLift_aemeasurable ((hv_ae.eNorm).pow_const 2)]
    have hfin : ∫⁻ x, ‖W1p.value w x‖ₑ ^ 2 / ENNReal.ofReal ‖proj3 x‖ < ⊤ := by
      have hae_eq : (fun x ↦ ‖W1p.value w x‖ₑ ^ 2 / ENNReal.ofReal ‖proj3 x‖) =ᵐ[volume]
          fun x ↦ ‖(W1p.value w x) ^ 2 / ‖proj3 x‖‖ₑ := by
        have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
          rw [ae_iff]; simpa using volume_proj3_eq_zero d
        filter_upwards [hae_nz] with x hx
        have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
        rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _),
          Real.eNorm_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_eq_mul_inv, div_eq_mul_inv,
          ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_congr_ae hae_eq]
      exact hH_int.2
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hv_memLp : MemLp (fun p ↦ W1p.value w (ksLift p)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hv_lift_ae]; exact hv_int
  have hv_bound : ∫ p, (W1p.value w (ksLift p)) ^ 2 ≤
      (Real.pi / 4) * ((∫ x, (W1p.value w x) ^ 2) + 4 * ∫ x, ‖W1p.gradient w x‖ ^ 2) := by
    have hcomp : ∫ p, (W1p.value w (ksLift p)) ^ 2 =
        (Real.pi / 4) * ∫ x, ‖proj3 x‖⁻¹ * (W1p.value w x) ^ 2 := by
      have hint_inv : Integrable
          (fun x ↦ ‖proj3 x‖⁻¹ • (W1p.value w x) ^ 2) volume :=
        hH_int.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm])
      simpa only [smul_eq_mul] using integral_comp_ksLift hint_inv
    rw [hcomp]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hH_le) (by positivity)
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [div_eq_mul_inv, mul_comm])
  have hg_sq_int : Integrable (fun x ↦ ‖W1p.gradient w x‖ ^ 2) volume := by
    have hgm : MemLp (W1p.gradient w : _ → EuclideanSpace ℝ (Fin (3 + d))) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w)
    exact hgm.norm.integrable_sq
  have hfz_sq_eq : ∀ p, ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2 =
      4 * ‖proj3 (ksLift p)‖ * ‖proj3 (W1p.gradient w (ksLift p))‖ ^ 2 := fun p ↦ by
    rw [norm_ksAdjoint, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, proj3_ksLift,
      norm_ksMap, mul_assoc]
  have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
    rw [ae_iff]; simpa using volume_proj3_eq_zero d
  have hm_proj3_norm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖)
      volume := by
    have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖(proj3CLM d) x‖)
        volume := (proj3CLM d).continuous.norm.aestronglyMeasurable
    simpa only [proj3CLM_apply] using h1
  have hm_proj3_grad : AEStronglyMeasurable
      (fun x ↦ ‖proj3 (W1p.gradient w x)‖ ^ 2) volume := by
    have h1 : AEStronglyMeasurable (fun x ↦ ‖(proj3CLM d) (W1p.gradient w x)‖ ^ 2) volume :=
      ((proj3CLM d).continuous.comp_aestronglyMeasurable hg_ae).norm.pow 2
    simpa only [proj3CLM_apply] using h1
  have hdom : Integrable (fun x ↦ ‖proj3 x‖⁻¹ •
      (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2)) volume := by
    have hm_inv : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖⁻¹)
        volume :=
      (measurable_inv.comp_aemeasurable hm_proj3_norm.aemeasurable).aestronglyMeasurable
    refine (hg_sq_int.const_mul 4).mono'
      (hm_inv.smul ((hm_proj3_norm.const_mul 4).mul hm_proj3_grad)) ?_
    filter_upwards [hae_nz] with x hx
    have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hinv : ‖proj3 x‖⁻¹ * (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2) =
        4 * ‖proj3 (W1p.gradient w x)‖ ^ 2 := by field_simp [hp.ne']
    rw [hinv]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_proj3_le _) 2) (by norm_num)
  have hfz_int : Integrable
      (fun p ↦ ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2) volume := by
    have heq_f : (fun p ↦ ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2) =
        fun p ↦ 4 * ‖proj3 (ksLift p)‖ * ‖proj3 (W1p.gradient w (ksLift p))‖ ^ 2 :=
      funext hfz_sq_eq
    rw [heq_f]
    refine ⟨((hfz_ae.norm).pow 2).congr (ae_of_all _ fun p ↦ hfz_sq_eq p), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hl : ∫⁻ p, ‖4 * ‖proj3 (ksLift p)‖ * ‖proj3 (W1p.gradient w (ksLift p))‖ ^ 2‖ₑ =
        ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ x, ‖4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2‖ₑ / ENNReal.ofReal ‖proj3 x‖ :=
      lintegral_comp_ksLift_aemeasurable ((hm_proj3_norm.const_mul 4).mul hm_proj3_grad).eNorm
    rw [hl]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hae_eq : (fun x ↦ ‖4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2‖ₑ /
          ENNReal.ofReal ‖proj3 x‖) =ᵐ[volume]
        fun x ↦ ‖‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2)‖ₑ := by
      filter_upwards [hae_nz] with x hx
      have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
      rw [smul_eq_mul, Real.eNorm_of_nonneg (by positivity),
        Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_div_of_pos hp]
      congr 1; field_simp [hp.ne']
    rw [lintegral_congr_ae hae_eq]
    exact hdom.2
  have hfz_memLp : MemLp (fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))))
      2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hfz_ae]; exact hfz_int
  have hfz_bound : ∫ p, ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2 ≤
      Real.pi * ∫ x, ‖W1p.gradient w x‖ ^ 2 := by
    have heq_f : ∫ p, ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))‖ ^ 2 =
        ∫ p, 4 * ‖proj3 (ksLift p)‖ * ‖proj3 (W1p.gradient w (ksLift p))‖ ^ 2 :=
      integral_congr_ae (ae_of_all _ hfz_sq_eq)
    rw [heq_f, integral_comp_ksLift hdom, smul_eq_mul]
    have hle_rhs : ∫ x, ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2) ≤
        4 * ∫ x, ‖W1p.gradient w x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae hdom (hg_sq_int.const_mul 4) ?_
      filter_upwards [hae_nz] with x hx
      have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
      rw [smul_eq_mul]
      have hinv : ‖proj3 x‖⁻¹ * (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2) =
          4 * ‖proj3 (W1p.gradient w x)‖ ^ 2 := by field_simp [hp.ne']
      rw [hinv]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_proj3_le _) 2)
        (by norm_num)
    calc (Real.pi / 4) * ∫ x, ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ * ‖proj3 (W1p.gradient w x)‖ ^ 2)
        ≤ (Real.pi / 4) * (4 * ∫ x, ‖W1p.gradient w x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle_rhs (by positivity)
      _ = Real.pi * ∫ x, ‖W1p.gradient w x‖ ^ 2 := by ring
  exact ⟨hv_memLp, hfz_memLp, hv_bound, hfz_bound⟩

private lemma tendsto_integral_mul_of_l2_tendsto_zero {E : Type*} [MeasurableSpace E]
    {μ : Measure E}
    {f : E → ℝ} (hf : MemLp f 2 μ) (g : ℕ → E → ℝ) (g_lim : E → ℝ)
    (hg : ∀ n, MemLp (g n) 2 μ) (hg_lim : MemLp g_lim 2 μ)
    (h_sq : Tendsto (fun n ↦ ∫ p, (g n p - g_lim p) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, f p * g n p ∂μ) atTop (𝓝 (∫ p, f p * g_lim p ∂μ)) := by
  have hsq_tend : Tendsto (fun n ↦ (∫ p, f p * g n p ∂μ - ∫ p, f p * g_lim p ∂μ) ^ 2)
      atTop (𝓝 0) := by
    have hbound : ∀ n, (∫ p, f p * g n p ∂μ - ∫ p, f p * g_lim p ∂μ) ^ 2 ≤
        (∫ p, (f p) ^ 2 ∂μ) * ∫ p, (g n p - g_lim p) ^ 2 ∂μ := fun n ↦ by
      have hdiff : ∫ p, f p * g n p ∂μ - ∫ p, f p * g_lim p ∂μ =
          ∫ p, f p * (g n p - g_lim p) ∂μ := by
        have hi1 : Integrable (fun p ↦ f p * g n p) μ := hf.integrable_mul (hg n)
        have hi2 : Integrable (fun p ↦ f p * g_lim p) μ := hf.integrable_mul hg_lim
        rw [← integral_sub hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; ring)
      rw [hdiff]
      let hh := (hg n).sub hg_lim
      let xf : E →₂[μ] ℝ := hf.toLp f
      let yh : E →₂[μ] ℝ := hh.toLp (g n - g_lim)
      have hxy : ∫ p, f p * (g n p - g_lim p) ∂μ = ⟪xf, yh⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with p hp1 hp2
        change f p * (g n p - g_lim p) = ⟪(xf : E → ℝ) p, (yh : E → ℝ) p⟫_ℝ
        rw [hp1, hp2]
        simp [Pi.sub_apply, mul_comm]
      have hxx : ∫ p, (f p) ^ 2 ∂μ = ‖xf‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℝ) xf, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with p hp1
        change (f p) ^ 2 = (⟪(xf : E → ℝ) p, (xf : E → ℝ) p⟫_ℝ)
        rw [hp1]; simp [sq]
      have hyy : ∫ p, (g n p - g_lim p) ^ 2 ∂μ = ‖yh‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℝ) yh, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hh.coeFn_toLp] with p hp2
        change (g n p - g_lim p) ^ 2 = (⟪(yh : E → ℝ) p, (yh : E → ℝ) p⟫_ℝ)
        rw [hp2]; simp [Pi.sub_apply, sq]
      rw [hxy, hxx, hyy, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm xf yh) 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h_sq.const_mul (∫ p, (f p) ^ 2 ∂μ)) (fun _ ↦ sq_nonneg _) hbound
  have hnorm : Tendsto (fun n ↦ |∫ p, f p * g n p ∂μ - ∫ p, f p * g_lim p ∂μ|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

private lemma hasWeakLineDerivOn_ksLift_zBasis4 {d : ℕ}
    (V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))))
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) (a : Fin 4) :
    HasWeakLineDerivOn volume V4 (fun p ↦ W1p.value w (ksLift p))
      (fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) a) (zBasis4 a) := by
  have hd := W1p.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (3 + d))))) (p := 2) (by simp)
  obtain ⟨φ₀, hφ₀⟩ := mem_closure_iff_seq_limit.mp (hd w)
  have hφ_lim : ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (3 + d)))), ℝ),
      Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)) atTop (𝓝 w) := by
    have : ∀ n, φ₀ n ∈ range (W1p.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) := fun n ↦ hφ₀.1 n
    choose φ hφ using this
    exact ⟨φ, by simp_rw [hφ]; exact hφ₀.2⟩
  rcases hφ_lim with ⟨φ, hφ⟩
  obtain ⟨hv_mem, hfz_mem, -, -⟩ := ksLift_pullback_memLp_and_bound w
  have hfa_mem : MemLp
      (fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) a) 2 volume :=
    hfz_mem.of_le ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
      hfz_mem.aestronglyMeasurable) (ae_of_all _ fun p ↦ PiLp.norm_apply_le _ a)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hv_mem.locallyIntegrable one_le_two).locallyIntegrableOn _,
    (hfa_mem.locallyIntegrable one_le_two).locallyIntegrableOn _, fun Ψ ↦ ?_⟩
  let err : ℕ → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2 :=
    fun n ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ n) - w
  have hf_val := (W1p.tendsto_iff_value_gradient.mp hφ).1
  have hf_grad := (W1p.tendsto_iff_value_gradient.mp hφ).2
  have hv0 : Tendsto (fun n ↦ ∫ x, (W1p.value (err n) x) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖W1p.value (err n)‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n ↦ W1p.value (err n)) atTop (𝓝 0) := by
        simpa only [err, ← W1p.valueL_apply, map_sub, sub_self] using
          hf_val.sub_const (W1p.value w)
      simpa using ((continuous_norm.tendsto _).comp h2).pow 2
    refine h1.congr fun n ↦ ?_
    rw [← W1p.integral_value_sq_eq_norm_value_sq]; simp [Opens.coe_top]
  have hg0 : Tendsto (fun n ↦ ∫ x, ‖W1p.gradient (err n) x‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖W1p.gradient (err n)‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n ↦ W1p.gradient (err n)) atTop (𝓝 0) := by
        simpa only [err, ← W1p.gradientL_apply, map_sub, sub_self] using
          hf_grad.sub_const (W1p.gradient w)
      simpa using ((continuous_norm.tendsto _).comp h2).pow 2
    refine h1.congr fun n ↦ ?_
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]; simp [Opens.coe_top]
  have hae_v : ∀ n, (fun p ↦ W1p.value (err n) (ksLift p)) =ᵐ[volume]
      fun p ↦ φ n (ksLift p) - W1p.value w (ksLift p) := fun n ↦ by
    have h1 : (W1p.value (err n) : _ → ℝ) =ᵐ[volume] fun x ↦ φ n x - W1p.value w x := by
      have hsub : W1p.value (err n) =
          W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)) - W1p.value w := by
        simp only [err, ← W1p.valueL_apply, map_sub]
      have hsub_ae := hsub ▸ Lp.coeFn_sub
        (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))) (W1p.value w)
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae
      filter_upwards [hsub_ae,
        W1p.value_ofTestFunctionₗ_top_ae (p := 2) (φ n)] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    exact (quasiMeasurePreserving_ksLift d).ae h1
  have hae_g : ∀ n, (fun p ↦ ksAdjoint (proj4 p)
      (proj3 (W1p.gradient (err n) (ksLift p))) a) =ᵐ[volume]
      fun p ↦ ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a -
        ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) a := fun n ↦ by
    have h1 : (W1p.gradient (err n) : _ → EuclideanSpace ℝ (Fin (3 + d))) =ᵐ[volume]
        fun x ↦ ∇ (φ n : _ → ℝ) x - W1p.gradient w x := by
      have hsub : W1p.gradient (err n) =
          W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)) - W1p.gradient w := by
        simp only [err, ← W1p.gradientL_apply, map_sub]
      have hsub_ae := hsub ▸ Lp.coeFn_sub
        (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))) (W1p.gradient w)
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae
      filter_upwards [hsub_ae,
        W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) (φ n)] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    filter_upwards [(quasiMeasurePreserving_ksLift d).ae h1] with p hp
    rw [hp]
    have hlin : ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p) -
        W1p.gradient w (ksLift p))) =
        ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) -
        ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) := by
      rw [← proj3CLM_apply, map_sub, proj3CLM_apply, proj3CLM_apply, ksAdjoint_sub]
    rw [hlin]; rfl
  have hΨ_ld_mem : MemLp
      (fun p ↦ lineDeriv ℝ (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) p (zBasis4 a)) 2 volume := by
    have h1 : (fun p ↦ lineDeriv ℝ (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) p (zBasis4 a)) =
        fun p ↦ fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) p (zBasis4 a) :=
      funext fun p ↦ (Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [h1]
    exact ((Ψ.contDiff.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
      continuous_const).memLp_of_hasCompactSupport
      ((Ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : _ →L[ℝ] ℝ ↦ L (zBasis4 a))
        (by simp))
  have hΨ_mem : MemLp (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) 2 volume :=
    Ψ.contDiff.continuous.memLp_of_hasCompactSupport Ψ.hasCompactSupport
  have hφ_mem : ∀ n, MemLp (fun p ↦ (φ n : _ → ℝ) (ksLift p)) 2 volume := fun n ↦
    (ksLift_pullback_memLp_and_bound (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))).1.ae_eq
      ((quasiMeasurePreserving_ksLift d).ae (W1p.value_ofTestFunctionₗ_top_ae (p := 2) (φ n)))
  have hga_mem : ∀ n, MemLp
      (fun p ↦ ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a) 2 volume := fun n ↦
    (hfa_mem.add ((ksLift_pullback_memLp_and_bound (err n)).2.1.of_le
      ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
        (ksLift_pullback_memLp_and_bound (err n)).2.1.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ PiLp.norm_apply_le
        (ksAdjoint (proj4 p) (proj3 (W1p.gradient (err n) (ksLift p)))) a))).ae_eq
      ((hae_g n).mono fun p hp ↦ by
        dsimp only; rw [Pi.add_apply]
        change (ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p)))).ofLp a +
          (ksAdjoint (proj4 p) (proj3 (W1p.gradient (err n) (ksLift p)))).ofLp a = _
        linarith)
  have hv_sq_tend : Tendsto (fun n ↦ ∫ p, (φ n (ksLift p) - W1p.value w (ksLift p)) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hv0.add (hg0.const_mul 4)).const_mul (Real.pi / 4)))
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have heq := integral_congr_ae ((hae_v n).mono fun p hp ↦ congrArg (· ^ 2) hp)
    rw [← heq]
    exact (ksLift_pullback_memLp_and_bound (err n)).2.2.1
  have hg_sq_tend : Tendsto (fun n ↦ ∫ p,
      (ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a -
        ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) a) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hg0.const_mul Real.pi)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hmem_err := (ksLift_pullback_memLp_and_bound (err n)).2.1
    have hle : ∫ p, (ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a -
          ksAdjoint (proj4 p) (proj3 (W1p.gradient w (ksLift p))) a) ^ 2 ≤
        ∫ p, ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient (err n) (ksLift p)))‖ ^ 2 := by
      have heq := integral_congr_ae ((hae_g n).mono fun p hp ↦ congrArg (· ^ 2) hp)
      rw [← heq]
      refine integral_mono (hmem_err.of_le
        ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
          hmem_err.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
            exact PiLp.norm_apply_le
              (ksAdjoint (proj4 p) (proj3 (W1p.gradient (err n) (ksLift p)))) a)).integrable_sq
        hmem_err.norm.integrable_sq fun p ↦ ?_
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ a) 2
    exact hle.trans (ksLift_pullback_memLp_and_bound (err n)).2.2.2
  have hL_n : ∀ n : ℕ,
      ∫ p, lineDeriv ℝ (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) p (zBasis4 a) *
          (φ n (ksLift p)) =
        -∫ p, Ψ p * ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a := fun n ↦ by
    have hcd : ContDiff ℝ 1 (fun p ↦ (φ n : _ → ℝ) (ksLift p)) :=
      ((φ n).contDiff.of_le (by simp)).comp ((contDiff_ksLift d).of_le (by simp))
    have hcd_deriv : Continuous fun p ↦
        lineDeriv ℝ (fun q ↦ (φ n : _ → ℝ) (ksLift q)) p (zBasis4 a) := by
      have h1 : (fun p ↦ lineDeriv ℝ (fun q ↦ (φ n : _ → ℝ) (ksLift q)) p (zBasis4 a)) =
          fun p ↦ fderiv ℝ (fun q ↦ (φ n : _ → ℝ) (ksLift q)) p (zBasis4 a) :=
        funext fun p ↦ (hcd.differentiable (by simp) p).lineDeriv_eq_fderiv
      rw [h1]
      exact (hcd.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
    have hw := (hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := V4)
      (hcd.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hcd_deriv.locallyIntegrable.locallyIntegrableOn _) fun p _ ↦ by
        have hd_p := hcd.differentiable (by simp) p
        rw [hd_p.lineDeriv_eq_fderiv]
        exact hd_p.hasFDerivAt.hasLineDerivAt
          (zBasis4 a)).integral_lineDeriv_smul_eq_neg_integral_smul Ψ
    refine hw.trans ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hdiff : DifferentiableAt ℝ (φ n : _ → ℝ) (ksLift p) :=
      (φ n).contDiff.differentiable (by simp) _
    have hdiff_c : DifferentiableAt ℝ (fun q ↦ (φ n : _ → ℝ) (ksLift q)) p :=
      hdiff.comp p ((contDiff_ksLift d).differentiable (by simp) p)
    have hld : lineDeriv ℝ (fun q ↦ (φ n : _ → ℝ) (ksLift q)) p (zBasis4 a) =
        ksAdjoint (proj4 p) (proj3 (∇ (φ n : _ → ℝ) (ksLift p))) a := by
      rw [hdiff_c.lineDeriv_eq_fderiv, ← inner_gradient_left, gradient_comp_ksLift hdiff,
        inner_pair4d_left]
      simp only [proj4_zBasis4, projY4_zBasis4, inner_zero_right, add_zero,
        EuclideanSpace.inner_basisFun_real]
    simp_rw [hld, smul_eq_mul]
  have h1 := tendsto_integral_mul_of_l2_tendsto_zero hΨ_ld_mem _ _ hφ_mem hv_mem hv_sq_tend
  have h2 := (tendsto_integral_mul_of_l2_tendsto_zero hΨ_mem _ _ hga_mem hfa_mem hg_sq_tend).neg
  have h1' := h1.congr fun n ↦ hL_n n
  simpa [smul_eq_mul] using tendsto_nhds_unique h1' h2

lemma integral_ksAvg_mul_eq {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0) {δ : ℝ}
    {F u : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hF_sub : tsupport F ⊆ ball p₀ δ)
    (hu_mem : MemLp u 2 (volume.restrict (ball p₀ δ)))
    (hu_rot : ∀ θ p, u (ksLiftRot θ p) = u p) :
    ∫ p, ksAvg F p * u p = ∫ p, F p * u p := by
  have hfix : ∀ θ : ℝ, ksLiftRot θ p₀ = p₀ := fun θ ↦ by
    rw [← pair4d_proj4_projY4 (ksLiftRot θ p₀), proj4_ksLiftRot, projY4_ksLiftRot, hp₀, map_zero,
      ← hp₀, pair4d_proj4_projY4]
  have hball_mp : ∀ θ : ℝ, MeasurePreserving (ksLiftRot θ)
      (volume.restrict (ball p₀ δ)) (volume.restrict (ball p₀ δ)) := fun θ ↦ by
    have hpre : ksLiftRot θ ⁻¹' ball p₀ δ = ball p₀ δ := by
      ext p; simp only [mem_preimage, mem_ball, dist_eq_norm]
      conv_lhs => rw [← hfix θ, ← map_sub, (ksLiftRot θ).norm_map]
    have hmp := (ksLiftRot θ).measurePreserving.restrict_preimage
      (s := ball p₀ δ) measurableSet_ball
    rwa [hpre] at hmp
  obtain ⟨hAvg_cs, hAvg_sub⟩ := tsupport_ksAvg_subset_ball hFc hp₀ hF_sub
  have hres_avg : ∫ p, ksAvg F p * u p = ∫ p in ball p₀ δ, ksAvg F p * u p := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hAvg_sub h)), zero_mul]
  have hres_F : ∫ p, F p * u p = ∫ p in ball p₀ δ, F p * u p := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hF_sub h)), zero_mul]
  rw [hres_avg, hres_F]
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn hF.continuousOn
  let K_F := max K₀ 0
  have hK_F : 0 ≤ K_F ∧ ∀ p, |F p| ≤ K_F := ⟨le_max_right K₀ 0, fun p ↦ by
    by_cases hp : p ∈ closedBall p₀ δ
    · have h1 : |F p| ≤ K₀ := by simpa [Real.norm_eq_abs] using hK₀ p hp
      exact h1.trans (le_max_left K₀ 0)
    · have hp' : p ∉ ball p₀ δ := fun h ↦ hp (ball_subset_closedBall h)
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp' (hF_sub h)), abs_zero]
      exact le_max_right K₀ 0⟩
  let μB : Measure (EuclideanSpace ℝ (Fin (4 + d))) := volume.restrict (ball p₀ δ)
  let μΘ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hμB_fin : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have hμΘ_fin : IsFiniteMeasure μΘ :=
    ⟨by simpa [μΘ, Real.volume_Ioc] using ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  let g : EuclideanSpace ℝ (Fin (4 + d)) × ℝ → ℝ := fun q ↦ F (ksLiftRot q.2 q.1) * u q.1
  have hF_rot_c : Continuous fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
      F (ksLiftRot q.2 q.1) := hF.comp contDiff_ksLiftRot_prod.continuous
  have hu_int : Integrable (fun p ↦ K_F * ‖u p‖) μB :=
    ((hu_mem.integrable one_le_two).norm).const_mul K_F
  have hg_int : Integrable g (μB.prod μΘ) := by
    refine ⟨hF_rot_c.aestronglyMeasurable.mul (hu_mem.aestronglyMeasurable.comp_fst (ν := μΘ)), ?_⟩
    have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
        (K_F * ‖u q.1‖) * (1 : ℝ)) (μB.prod μΘ) :=
      hu_int.mul_prod (integrable_const (1 : ℝ))
    exact hdom.2.mono' (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (hK_F.2 _) (abs_nonneg _))
  have hlhs : ∫ p in ball p₀ δ, ksAvg F p * u p =
      (2 * Real.pi)⁻¹ * ∫ p, ∫ θ, F (ksLiftRot θ p) * u p ∂μΘ ∂μB := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [ksAvg_def]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      mul_assoc, ← integral_mul_const]
  rw [hlhs]
  have hswap : ∫ p, ∫ θ, F (ksLiftRot θ p) * u p ∂μΘ ∂μB =
      ∫ θ, ∫ p, F (ksLiftRot θ p) * u p ∂μB ∂μΘ := by
    rw [← integral_prod (f := g) hg_int, integral_prod_symm g hg_int]
  rw [hswap]
  have hinner : ∀ θ : ℝ, ∫ p, F (ksLiftRot θ p) * u p ∂μB = ∫ p in ball p₀ δ, F p * u p :=
    fun θ ↦ by
      have heq : (fun p ↦ F (ksLiftRot θ p) * u p) =
          fun p ↦ F (ksLiftRot θ p) * u (ksLiftRot θ p) := funext fun p ↦ by rw [hu_rot θ p]
      rw [heq]
      exact (hball_mp θ).integral_comp' (f := (ksLiftRot θ).toHomeomorph.toMeasurableEquiv)
        (g := fun p ↦ F p * u p)
  simp_rw [hinner, integral_const, Measure.real_def, μΘ, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    smul_eq_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  field_simp [h2pi]

private lemma inv_norm_proj3_mul_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε) (hzero : ∀ x, ‖proj3 x‖ < ε → φ x = 0) :
    ContDiff ℝ ∞ (fun x ↦ ‖proj3 x‖⁻¹ * φ x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : ‖proj3 x‖ < ε
  · have hev : (fun y ↦ ‖proj3 y‖⁻¹ * φ y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (3 + d)) | ‖proj3 y‖ < ε} := by
        simp_rw [← proj3CLM_apply]
        exact isOpen_lt (proj3CLM d).continuous.norm continuous_const
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by simp [hzero y hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : proj3 x ≠ 0 := fun h0 ↦ hx (by simp [h0, hε])
    have hinv : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 y‖⁻¹) x := by
      simp_rw [← proj3CLM_apply]
      exact ((contDiffAt_norm ℝ (by simpa [proj3CLM_apply] using hne)).comp x
        (proj3CLM d).contDiff.contDiffAt).inv
        (by simpa [proj3CLM_apply] using norm_ne_zero_iff.mpr hne)
    exact hinv.mul hφ.contDiffAt

lemma tendsto_one_sub_radialCutoff4_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hf : Integrable (fun p ↦ f p * g p) volume)
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ p, (1 - radialCutoff4 ((1 : ℝ) / ((n : ℝ) + 2)) (proj4 p)) * f p * g p)
      atTop (𝓝 (∫ p, f p * g p)) := by
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hae_proj4 : ∀ᵐ p : EuclideanSpace ℝ (Fin (4 + d)) ∂volume, proj4 p ≠ 0 := by
    rw [ae_iff]; simpa using volume_proj4_eq_zero d
  have h_cut_lim : ∀ᵐ p : EuclideanSpace ℝ (Fin (4 + d)) ∂volume,
      Tendsto (fun n ↦ 1 - radialCutoff4 (ε n) (proj4 p)) atTop (𝓝 1) := by
    filter_upwards [hae_proj4] with p hp
    have hp_pos : 0 < ‖proj4 p‖ := norm_pos_iff.mpr hp
    have hε_tend : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
      have hfun : (fun n : ℕ ↦ 2 * ε n) = fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2) :=
        funext fun n ↦ by simp only [ε]; ring
      rw [hfun]
      exact tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_tend.eventually (eventually_le_nhds hp_pos)] with n hn
    rw [radialCutoff4_zero_of_le (hε_pos n) hn, sub_zero]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ |f p * g p|)
    (fun n ↦ (((continuous_const.sub (contDiff_radialCutoff4.continuous.comp
      (proj4CLM d).continuous)).aestronglyMeasurable.mul hf_meas).mul hg_meas))
    hf.abs (fun n ↦ ?_) ?_
  · filter_upwards with p
    have hc := radialCutoff4_mem_Icc (ε n) (proj4 p)
    have habs : |1 - radialCutoff4 (ε n) (proj4 p)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) habs
  · filter_upwards [h_cut_lim] with p hp
    simpa [ε, mul_assoc, one_div] using (hp.mul_const (f p * g p))

private lemma hasWeakLineDerivOn_ksLift_tangBasis4 {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0) {δ r_loc : ℝ}
    (hlift : ksLift '' ball p₀ δ ⊆ ball (pair3d 0 (projY4 p₀)) r_loc)
    {B2 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hsub_B2 : ball (pair3d 0 (projY4 p₀)) r_loc ⊆ B2)
    {w w_m : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2}
    {D D_m : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) B2 2}
    (hw_eq : (W1p.value w : _ → ℝ) =ᵐ[volume.restrict (ball (pair3d 0 (projY4 p₀)) r_loc)]
      W1p.value D)
    (hwm_eq : (W1p.value w_m : _ → ℝ) =ᵐ[volume.restrict (ball (pair3d 0 (projY4 p₀)) r_loc)]
      W1p.value D_m)
    (m : Fin d) (hD_wd : HasWeakLineDerivOn volume B2 (W1p.value D) (W1p.value D_m) (tangBasis m)) :
    HasWeakLineDerivOn volume ⟨ball p₀ δ, isOpen_ball⟩
      (fun p ↦ W1p.value w (ksLift p)) (fun p ↦ W1p.value w_m (ksLift p)) (tangBasis4 m) := by
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  obtain ⟨hv_mem, -, -, -⟩ := ksLift_pullback_memLp_and_bound w
  obtain ⟨hvm_mem, -, -, -⟩ := ksLift_pullback_memLp_and_bound w_m
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hv_mem.locallyIntegrable one_le_two).locallyIntegrableOn _,
    (hvm_mem.locallyIntegrable one_le_two).locallyIntegrableOn _, fun Ψ ↦ ?_⟩
  let Ψ_avg : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := ksAvg Ψ
  have hΨ_avg_cd : ContDiff ℝ ∞ Ψ_avg := contDiff_ksAvg Ψ.contDiff
  obtain ⟨hΨ_avg_cs, hΨ_avg_sub⟩ := tsupport_ksAvg_subset_ball Ψ.hasCompactSupport hp₀
    Ψ.tsupport_subset
  have hrot_w : ∀ θ p, W1p.value w (ksLift (ksLiftRot θ p)) = W1p.value w (ksLift p) :=
    fun θ p ↦ by rw [ksLift_ksLiftRot]
  have hrot_wm : ∀ θ p, W1p.value w_m (ksLift (ksLiftRot θ p)) = W1p.value w_m (ksLift p) :=
    fun θ p ↦ by rw [ksLift_ksLiftRot]
  have hΨ_ld_cd : Continuous (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) := by
    have h1 : (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) =
        fun p ↦ fderiv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) :=
      funext fun p ↦ (Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [h1]
    exact ((Ψ.contDiff.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
      continuous_const)
  have hΨ_ld_cs : HasCompactSupport (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) := by
    have h1 : (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) =
        fun p ↦ fderiv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) :=
      funext fun p ↦ (Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [h1]
    exact (Ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : _ →L[ℝ] ℝ ↦ L (tangBasis4 m))
      (by simp)
  have hΨ_ld_sub : tsupport (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) ⊆ ball p₀ δ := by
    have h1 : (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) =
        fun p ↦ fderiv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) :=
      funext fun p ↦ (Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [h1]
    exact (tsupport_fderiv_apply_subset ℝ (tangBasis4 m)).trans Ψ.tsupport_subset
  have havg_ld_eq : ∀ p, lineDeriv ℝ Ψ_avg p (tangBasis4 m) =
      ksAvg (fun q ↦ lineDeriv ℝ (Ψ : _ → ℝ) q (tangBasis4 m)) p :=
    fun p ↦ lineDeriv_ksAvg_tangBasis4 Ψ.contDiff p m
  have hlhs_avg : ∫ p, lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) * W1p.value w (ksLift p) =
      ∫ p, lineDeriv ℝ Ψ_avg p (tangBasis4 m) * W1p.value w (ksLift p) := by
    simp_rw [havg_ld_eq]
    exact (integral_ksAvg_mul_eq hp₀ hΨ_ld_cd hΨ_ld_cs hΨ_ld_sub (hv_mem.mono_measure
      Measure.restrict_le_self) hrot_w).symm
  have hrhs_avg : ∫ p, Ψ p * W1p.value w_m (ksLift p) =
      ∫ p, Ψ_avg p * W1p.value w_m (ksLift p) :=
    (integral_ksAvg_mul_eq hp₀ Ψ.contDiff.continuous Ψ.hasCompactSupport Ψ.tsupport_subset
      (hvm_mem.mono_measure Measure.restrict_le_self) hrot_wm).symm
  have hε_eq : ∀ {ε : ℝ}, 0 < ε →
      ∫ p, (1 - radialCutoff4 ε (proj4 p)) * lineDeriv ℝ Ψ_avg p (tangBasis4 m) *
          W1p.value w (ksLift p) =
        -∫ p, (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg p * W1p.value w_m (ksLift p) :=
    fun {ε} hε ↦ by
      let Φ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
        fun p ↦ (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg p
      have hΦ_cd : ContDiff ℝ ∞ Φ :=
        (contDiff_const.sub (contDiff_radialCutoff4.comp (proj4CLM d).contDiff)).mul
          hΨ_avg_cd
      have hΦ_rot : ∀ θ p, Φ (ksLiftRot θ p) = Φ p := fun θ p ↦ by
        simp only [Φ, proj4_ksLiftRot, radialCutoff4_ksRot, Ψ_avg, ksAvg_ksLiftRot]
      have hΦ_zero : ∀ p, ‖proj4 p‖ < ε → Φ p = 0 := fun p hp ↦ by
        simp only [Φ, radialCutoff4_one_of_le hε hp.le, sub_self, zero_mul]
      have hΦ_ts : tsupport Φ ⊆ ball p₀ δ :=
        (tsupport_mul_subset_right (f := fun p ↦ 1 - radialCutoff4 ε (proj4 p))
          (g := Ψ_avg)).trans hΨ_avg_sub
      have hΦ_cs : HasCompactSupport Φ := hΨ_avg_cs.mul_left
      let φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := ksDescend Φ
      have hφ_cd : ContDiff ℝ ∞ φ := contDiff_ksDescend hΦ_cd hΦ_rot hε hΦ_zero
      obtain ⟨hφ_cs, hφ_sub⟩ := tsupport_ksDescend_subset hΦ_cs hΦ_rot
        (fun p hp ↦ hΦ_zero p (by simp [hp, hε])) ((image_mono hΦ_ts).trans hlift)
      have hφ_zero : ∀ x, ‖proj3 x‖ < ε ^ 2 → φ x = 0 := fun x hx ↦ by
        by_cases hx0 : proj3 x = 0
        · simp [φ, ksDescend_of_proj3_eq_zero _ hx0]
        · obtain ⟨z, hz⟩ := ksMap_surjective (proj3 x)
          let p := pair4d z (projY x)
          have hp : ksLift p = x := by simp [p, hz, pair3d_proj]
          dsimp only [φ]
          rw [← hp, ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε]))]
          apply hΦ_zero
          simp only [p, proj4_pair4d]
          have hsq : ‖z‖ ^ 2 < ε ^ 2 := by rw [← norm_ksMap, hz]; exact hx
          nlinarith [norm_nonneg z, hε]
      let η : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦ ‖proj3 x‖⁻¹ * φ x
      have hη_cd : ContDiff ℝ ∞ η := inv_norm_proj3_mul_contDiff hφ_cd (sq_pos_of_pos hε) hφ_zero
      have hη_ts : tsupport η ⊆ ball (pair3d 0 (projY4 p₀)) r_loc :=
        (tsupport_mul_subset_right (f := fun x ↦ ‖proj3 x‖⁻¹) (g := φ)).trans hφ_sub
      have hη_cs : HasCompactSupport η := hφ_cs.mul_left
      let η_t : 𝓓(B2, ℝ) := ⟨η, hη_cd, hη_cs, hη_ts.trans hsub_B2⟩
      have hwd := hD_wd.integral_lineDeriv_smul_eq_neg_integral_smul η_t
      have hη_ld : ∀ x,
          lineDeriv ℝ η x (tangBasis m) = ‖proj3 x‖⁻¹ * lineDeriv ℝ φ x (tangBasis m) :=
        fun x ↦ by
          have hfn : (fun t : ℝ ↦ η (x + t • tangBasis m)) =
              fun t ↦ ‖proj3 x‖⁻¹ * φ (x + t • tangBasis m) := funext fun t ↦ by
            simp [η, proj3_add_smul_tangBasis]
          have hdiff : DifferentiableAt ℝ φ x := hφ_cd.differentiable (by simp) x
          have h1 : HasDerivAt (fun t : ℝ ↦ ‖proj3 x‖⁻¹ * φ (x + t • tangBasis m))
              (‖proj3 x‖⁻¹ * lineDeriv ℝ φ x (tangBasis m)) 0 := by
            rw [hdiff.lineDeriv_eq_fderiv]
            simpa using (hdiff.hasFDerivAt.hasLineDerivAt (tangBasis m)).const_mul ‖proj3 x‖⁻¹
          have h2 : HasDerivAt (fun t : ℝ ↦ η (x + t • tangBasis m))
              (lineDeriv ℝ η x (tangBasis m)) 0 := by
            have hd := hη_cd.differentiable (by simp) x
            rw [hd.lineDeriv_eq_fderiv]
            exact hd.hasFDerivAt.hasLineDerivAt (tangBasis m)
          rw [← hfn] at h1
          exact h2.unique h1
      have hφ_ld_lift : ∀ p, lineDeriv ℝ φ (ksLift p) (tangBasis m) =
          lineDeriv ℝ Φ p (tangBasis4 m) := fun p ↦ by
        have hfn : (fun t : ℝ ↦ φ (ksLift p + t • tangBasis m)) =
            fun t ↦ Φ (p + t • tangBasis4 m) := funext fun t ↦ by
          have hks : ksLift p + t • tangBasis m = ksLift (p + t • tangBasis4 m) := by
            rw [← pair3d_proj (ksLift p + t • tangBasis m)]
            have h4 : proj4 (p + t • tangBasis4 m) = proj4 p := by
              rw [← proj4CLM_apply, map_add, map_smul, proj4CLM_apply, proj4CLM_apply,
                proj4_tangBasis4, smul_zero, add_zero]
            have h3 : proj3 (ksLift p + t • tangBasis m) =
                ksMap (proj4 (p + t • tangBasis4 m)) := by
              rw [← proj3CLM_apply, map_add, map_smul, proj3CLM_apply, proj3CLM_apply,
                proj3_ksLift, proj3_tangBasis, smul_zero, add_zero, h4]
            have hY : projY (ksLift p + t • tangBasis m) = projY4 (p + t • tangBasis4 m) := by
              ext k
              have hlt : projY (ksLift p) k = projY4 p k := by rw [projY_ksLift]
              have ht4 : projY4 (tangBasis4 (d := d) m) k = if k = m then 1 else 0 := by
                simp [projY4_tangBasis4, EuclideanSpace.basisFun_apply]
              simp only [projY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tangBasis_apply, projY4_apply, Fin.natAdd_inj] at hlt ht4 ⊢
              rw [hlt, ht4]
            rw [h3, hY]; rfl
          dsimp only [φ]
          rw [hks, ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε]))]
        have h1 : HasDerivAt (fun t : ℝ ↦ φ (ksLift p + t • tangBasis m))
            (lineDeriv ℝ φ (ksLift p) (tangBasis m)) 0 := by
          have hd := hφ_cd.differentiable (by simp) (ksLift p)
          rw [hd.lineDeriv_eq_fderiv]
          exact hd.hasFDerivAt.hasLineDerivAt (tangBasis m)
        have h2 : HasDerivAt (fun t : ℝ ↦ Φ (p + t • tangBasis4 m))
            (lineDeriv ℝ Φ p (tangBasis4 m)) 0 := by
          have hd := hΦ_cd.differentiable (by simp) p
          rw [hd.lineDeriv_eq_fderiv]
          exact hd.hasFDerivAt.hasLineDerivAt (tangBasis4 m)
        rw [hfn] at h1
        exact h1.unique h2
      have hΦ_ld_eq : ∀ p, lineDeriv ℝ Φ p (tangBasis4 m) =
          (1 - radialCutoff4 ε (proj4 p)) * lineDeriv ℝ Ψ_avg p (tangBasis4 m) := fun p ↦ by
        have hfn : (fun t : ℝ ↦ Φ (p + t • tangBasis4 m)) =
            fun t ↦ (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg (p + t • tangBasis4 m) :=
          funext fun t ↦ by
            have h4 : proj4 (p + t • tangBasis4 m) = proj4 p := by
              rw [← proj4CLM_apply, map_add, map_smul, proj4CLM_apply, proj4CLM_apply,
                proj4_tangBasis4, smul_zero, add_zero]
            simp only [Φ, h4]
        have h1 : HasDerivAt (fun t : ℝ ↦ Φ (p + t • tangBasis4 m))
            (lineDeriv ℝ Φ p (tangBasis4 m)) 0 := by
          have hd := hΦ_cd.differentiable (by simp) p
          rw [hd.lineDeriv_eq_fderiv]
          exact hd.hasFDerivAt.hasLineDerivAt (tangBasis4 m)
        have h2 : HasDerivAt (fun t : ℝ ↦
            (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg (p + t • tangBasis4 m))
            ((1 - radialCutoff4 ε (proj4 p)) * lineDeriv ℝ Ψ_avg p (tangBasis4 m)) 0 := by
          have hd := hΨ_avg_cd.differentiable (by simp) p
          rw [hd.lineDeriv_eq_fderiv]
          simpa using (hd.hasFDerivAt.hasLineDerivAt (tangBasis4 m)).const_mul _
        rw [hfn] at h1
        exact h1.unique h2
      have hL_lift : ∫ p, (1 - radialCutoff4 ε (proj4 p)) * lineDeriv ℝ Ψ_avg p (tangBasis4 m) *
            W1p.value w (ksLift p) =
          (Real.pi / 4) * ∫ x, lineDeriv ℝ η x (tangBasis m) * W1p.value D x := by
        have hint_x : Integrable (fun x ↦ ‖proj3 x‖⁻¹ •
            (lineDeriv ℝ φ x (tangBasis m) * W1p.value w x)) volume := by
          have h_eq : (fun x ↦ ‖proj3 x‖⁻¹ • (lineDeriv ℝ φ x (tangBasis m) * W1p.value w x)) =
              fun x ↦ lineDeriv ℝ η x (tangBasis m) * W1p.value w x := funext fun x ↦ by
            rw [smul_eq_mul, hη_ld x]; ring
          rw [h_eq]
          have hld_cd : Continuous fun x ↦ lineDeriv ℝ η x (tangBasis m) := by
            have h1 : (fun x ↦ lineDeriv ℝ η x (tangBasis m)) =
                fun x ↦ fderiv ℝ η x (tangBasis m) :=
              funext fun x ↦ (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
            rw [h1]
            exact ((hη_cd.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
              continuous_const)
          have hld_cs : HasCompactSupport fun x ↦ lineDeriv ℝ η x (tangBasis m) := by
            have h1 : (fun x ↦ lineDeriv ℝ η x (tangBasis m)) =
                fun x ↦ fderiv ℝ η x (tangBasis m) :=
              funext fun x ↦ (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
            rw [h1]
            exact (hη_cs.fderiv ℝ).comp_left (g := fun L : _ →L[ℝ] ℝ ↦ L (tangBasis m)) (by simp)
          have hld_mem : MemLp (fun x ↦ lineDeriv ℝ η x (tangBasis m)) 2
              (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
            hld_cd.memLp_of_hasCompactSupport hld_cs
          have hw_mem2 : MemLp (W1p.value w : _ → ℝ) 2
              (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value w)
          exact hld_mem.integrable_mul hw_mem2
        have hl1 : ∫ p, (1 - radialCutoff4 ε (proj4 p)) * lineDeriv ℝ Ψ_avg p (tangBasis4 m) *
              W1p.value w (ksLift p) =
            ∫ p, lineDeriv ℝ φ (ksLift p) (tangBasis m) * W1p.value w (ksLift p) := by
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          simp only [hφ_ld_lift, hΦ_ld_eq]
        rw [hl1, integral_comp_ksLift hint_x, smul_eq_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hw_eq] with x hx
        by_cases hx_mem : x ∈ ball (pair3d 0 (projY4 p₀)) r_loc
        · rw [smul_eq_mul, ← mul_assoc, ← hη_ld x, hx hx_mem]
        · have hx_not : x ∉ tsupport η := fun h ↦ hx_mem (hη_ts h)
          have hev : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
          have hld0 : lineDeriv ℝ η x (tangBasis m) = 0 := by
            rw [(hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
          have hldφ0 : lineDeriv ℝ φ x (tangBasis m) = 0 := by
            have hevφ : φ =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx_mem (hφ_sub h))
            rw [(hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hevφ.fderiv_eq]; simp
          simp [hld0, hldφ0]
      have hR_lift : ∫ p, (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg p * W1p.value w_m (ksLift p) =
          (Real.pi / 4) * ∫ x, η x * W1p.value D_m x := by
        have hint_x : Integrable (fun x ↦ ‖proj3 x‖⁻¹ • (φ x * W1p.value w_m x)) volume := by
          have h_eq : (fun x ↦ ‖proj3 x‖⁻¹ • (φ x * W1p.value w_m x)) =
              fun x ↦ η x * W1p.value w_m x := funext fun x ↦ by simp [η, smul_eq_mul, mul_assoc]
          rw [h_eq]
          have hη_mem : MemLp η 2 (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
            hη_cd.continuous.memLp_of_hasCompactSupport hη_cs
          have hwm_mem2 : MemLp (W1p.value w_m : _ → ℝ) 2
              (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value w_m)
          exact hη_mem.integrable_mul hwm_mem2
        have hr1 : ∫ p, (1 - radialCutoff4 ε (proj4 p)) * Ψ_avg p * W1p.value w_m (ksLift p) =
            ∫ p, φ (ksLift p) * W1p.value w_m (ksLift p) := by
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          change Φ p * _ = _
          dsimp only [φ]
          rw [ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε]))]
        rw [hr1, integral_comp_ksLift hint_x, smul_eq_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hwm_eq] with x hx
        by_cases hx_mem : x ∈ ball (pair3d 0 (projY4 p₀)) r_loc
        · rw [smul_eq_mul, ← hx hx_mem]; simp [η, mul_assoc]
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx_mem (hφ_sub h))
          have hη0 : η x = 0 := by simp [η, hφ0]
          simp [hφ0, hη0]
      rw [hL_lift, hR_lift]
      have hwd' : ∫ x, lineDeriv ℝ η x (tangBasis m) * W1p.value D x =
          -∫ x, η x * W1p.value D_m x := by
        simpa [η_t, smul_eq_mul] using hwd
      rw [hwd']; ring
  have hΨ_avg_ld_mem : MemLp (fun p ↦ lineDeriv ℝ Ψ_avg p (tangBasis4 m)) 2 volume := by
    have h1 : (fun p ↦ lineDeriv ℝ Ψ_avg p (tangBasis4 m)) =
        fun p ↦ fderiv ℝ Ψ_avg p (tangBasis4 m) :=
      funext fun p ↦ (hΨ_avg_cd.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [h1]
    exact ((hΨ_avg_cd.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
      continuous_const).memLp_of_hasCompactSupport
      ((hΨ_avg_cs.fderiv ℝ).comp_left (g := fun L : _ →L[ℝ] ℝ ↦ L (tangBasis4 m)) (by simp))
  have hlhs_lim := tendsto_one_sub_radialCutoff4_mul
    (hΨ_avg_ld_mem.integrable_mul hv_mem) hΨ_avg_ld_mem.aestronglyMeasurable
    hv_mem.aestronglyMeasurable
  have hΨ_avg_mem : MemLp Ψ_avg 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
    hΨ_avg_cd.continuous.memLp_of_hasCompactSupport hΨ_avg_cs
  have hrhs_lim := (tendsto_one_sub_radialCutoff4_mul
    (hΨ_avg_mem.integrable_mul hvm_mem)
    hΨ_avg_mem.aestronglyMeasurable hvm_mem.aestronglyMeasurable).neg
  have hlhs_lim' := hlhs_lim.congr fun n ↦ hε_eq (by positivity)
  simp only [smul_eq_mul]
  rw [hlhs_avg, hrhs_avg]
  exact tendsto_nhds_unique hlhs_lim' hrhs_lim

/-- Construct the $W^{1,2}(B(p_0, \delta))$ pullback family `v l` from localized whole-space
tangential derivatives `w l`. -/
lemma exists_ksLift_w1p_family {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0) {δ r_loc : ℝ}
    (hlift : ksLift '' ball p₀ δ ⊆ ball (pair3d 0 (projY4 p₀)) r_loc)
    {B2 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hsub_B2 : ball (pair3d 0 (projY4 p₀)) r_loc ⊆ B2)
    (w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2)
    (D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) B2 2)
    (hw_eq : ∀ l, (W1p.value (w l) : _ → ℝ) =ᵐ[volume.restrict (ball (pair3d 0 (projY4 p₀)) r_loc)]
      W1p.value (D l))
    (hD_wd : ∀ l m, HasWeakLineDerivOn volume B2 (W1p.value (D l)) (W1p.value (D (m :: l)))
      (tangBasis m)) :
    ∃ v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
        ⟨ball p₀ δ, isOpen_ball⟩ 2,
      ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
          (fun p ↦ W1p.value (w l) (ksLift p)) ∧
        (W1p.gradient (v l) : _ → EuclideanSpace ℝ (Fin (4 + d))) =ᵐ[volume.restrict (ball p₀ δ)]
          (fun p ↦ pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
            (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p))) := by
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  have hsingle : ∀ l : List (Fin d), ∃ vl : W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      V4 2, (W1p.value vl : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
        (fun p ↦ W1p.value (w l) (ksLift p)) ∧
      (W1p.gradient vl : _ → EuclideanSpace ℝ (Fin (4 + d))) =ᵐ[volume.restrict (ball p₀ δ)]
        (fun p ↦ pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
          (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p))) := fun l ↦ by
    let F_val : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦ W1p.value (w l) (ksLift p)
    let F_zgrad : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin 4) :=
      fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p)))
    let F_ygrad : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p)
    let F_grad : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin (4 + d)) :=
      fun p ↦ pair4d (F_zgrad p) (F_ygrad p)
    let D_op : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin (4 + d)) →L[ℝ] ℝ :=
      fun p ↦ innerSL ℝ (F_grad p)
    have hv_mem_all := (ksLift_pullback_memLp_and_bound (w l)).1
    have hv_mem := hv_mem_all.restrict (V4 : Set _)
    have hfz_mem := (ksLift_pullback_memLp_and_bound (w l)).2.1.restrict (V4 : Set _)
    have hfy_mem : MemLp F_ygrad 2 (volume.restrict (V4 : Set _)) := by
      have hcomp : ∀ m : Fin d, MemLp (fun p ↦ W1p.value (w (m :: l)) (ksLift p)) 2
          (volume.restrict (V4 : Set _)) :=
        fun m ↦ (ksLift_pullback_memLp_and_bound (w (m :: l))).1.restrict (V4 : Set _)
      have hm_ae : AEStronglyMeasurable F_ygrad (volume.restrict (V4 : Set _)) := by
        have hsum : F_ygrad = fun p ↦ ∑ m : Fin d,
            W1p.value (w (m :: l)) (ksLift p) • EuclideanSpace.single m (1 : ℝ) := by
          ext p k
          simp [F_ygrad, Finset.sum_apply, Pi.single_apply]
        rw [hsum]
        exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun m _ ↦
          (hcomp m).aestronglyMeasurable.smul_const _
      rw [memLp_two_iff_integrable_sq_norm hm_ae]
      have heq : (fun p ↦ ‖F_ygrad p‖ ^ 2) =
          fun p ↦ ∑ m : Fin d, (W1p.value (w (m :: l)) (ksLift p)) ^ 2 := funext fun p ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [F_ygrad, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact integrable_finsetSum _ fun m _ ↦ (hcomp m).integrable_sq
    have hgrad_ae : AEStronglyMeasurable F_grad (volume.restrict (V4 : Set _)) :=
      (pair4dCLM d).continuous.comp_aestronglyMeasurable
        (hfz_mem.aestronglyMeasurable.prodMk hfy_mem.aestronglyMeasurable)
    have hgrad_mem : MemLp F_grad 2 (volume.restrict (V4 : Set _)) := by
      rw [memLp_two_iff_integrable_sq_norm hgrad_ae]
      have heq : (fun p ↦ ‖F_grad p‖ ^ 2) = fun p ↦ ‖F_zgrad p‖ ^ 2 + ‖F_ygrad p‖ ^ 2 :=
        funext fun p ↦ by simp only [F_grad, norm_sq_split4d, proj4_pair4d, projY4_pair4d]
      rw [heq]
      exact hfz_mem.norm.integrable_sq.add hfy_mem.norm.integrable_sq
    have hD_mem : MemLp D_op 2 (volume.restrict (V4 : Set _)) := by
      have h1 := ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin (4 + d)))).toContinuousLinearMap).comp_memLp' hgrad_mem
      exact h1.ae_eq (ae_of_all _ fun p ↦ by ext v; simp [D_op])
    have hWeak : HasWeakFDerivOn volume V4 F_val D_op := by
      refine (EuclideanSpace.basisFun (Fin (4 + d)) ℝ).toBasis.hasWeakFDerivOn_of_forall
        ((hv_mem_all.locallyIntegrable one_le_two).locallyIntegrableOn _) fun i ↦ ?_
      simp only [OrthonormalBasis.coe_toBasis]
      induction i using Fin.addCases with
      | left a =>
          have hcomp :
              (fun p ↦ D_op p (EuclideanSpace.basisFun (Fin (4 + d)) ℝ (Fin.castAdd d a))) =
              fun p ↦ F_zgrad p a := funext fun p ↦ by
            change ⟪F_grad p, zBasis4 a⟫_ℝ = _
            dsimp only [F_grad]
            rw [inner_pair4d_left]
            simp [EuclideanSpace.inner_single_right]
          rw [hcomp]
          exact hasWeakLineDerivOn_ksLift_zBasis4 V4 (w l) a
      | right m =>
          have hcomp :
              (fun p ↦ D_op p (EuclideanSpace.basisFun (Fin (4 + d)) ℝ (Fin.natAdd 4 m))) =
              fun p ↦ W1p.value (w (m :: l)) (ksLift p) := funext fun p ↦ by
            change ⟪F_grad p, tangBasis4 m⟫_ℝ = _
            dsimp only [F_grad]
            rw [inner_pair4d_left]
            simp [F_ygrad, EuclideanSpace.inner_single_right]
          rw [hcomp]
          exact hasWeakLineDerivOn_ksLift_tangBasis4 hp₀ hlift hsub_B2 (hw_eq l)
            (hw_eq (m :: l)) m (hD_wd l m)
    obtain ⟨vl, hvl_v, hvl_g⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hv_mem hD_mem hWeak
    refine ⟨vl, hvl_v, hvl_g.trans (ae_of_all _ fun p ↦ ?_)⟩
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (4 + d)))).injective
    ext v
    simp [D_op, F_grad, F_zgrad, F_ygrad]
  choose v hv using hsingle
  exact ⟨v, hv⟩

end KSPullback

end CoulombEigenfunction
