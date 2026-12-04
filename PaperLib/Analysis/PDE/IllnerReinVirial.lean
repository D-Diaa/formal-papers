/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.MomentPropagation

import PaperLib.Analysis.KineticTransport.NewtonianPotential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Unconditional Illner–Rein Virial Identity and Pseudoconformal Law for Vlasov–Poisson

Derivation (under standard Lean axioms) of the $d \ge 3$ Illner–Rein virial identity, $d \ge 4$
dispersive monotonicity, and $d = 4$ pseudoconformal conservation law for classical Vlasov–Poisson
solutions `IsClassicalVlasovPoissonOn d f I` from initial second-moment finiteness alone — without
any auxiliary velocity-moment, current-integrability, or velocity-derivative domination hypotheses:

1. **Field energy integrability and compact-time bounds**
   (`\label{prop:pde-illner-rein-field-energy}`): for $d \ge 3$ and $t \in I$,
   `vlasovSelfField d f t` lies in $L^2(\mathbb{R}^d)$, and $\int \|E(s)\|^2$ is uniformly bounded
   on compact subsets of $I$.
2. **Regularized Lagrangian two-particle energy differentiation**: rescaled far-field Newtonian
   kernel approximants $G_\varepsilon(z) = (1 - \chi(z/\varepsilon)) G_d(z)$ satisfy exact
   two-particle characteristic differentiation and uniform $O(\varepsilon^2)$ / $O(\varepsilon)$
   error bounds away from $s + \alpha = 0$ via the Galilean identity
   $v_1 - v_2 = (s + \alpha)^{-1}((x_1 - x_2) - (y_1 - y_2))$.
3. **Unconditional Illner–Rein virial identity, dispersive bound, and $d = 4$ conservation**
   (`\label{thm:pde-illner-rein-virial}`,
   `\label{prop:pde-illner-rein-dispersive-pseudoconformal}`): combining $M_2'(t)$ with the
   field-energy derivative for $t + \alpha \ne 0$ and a direct quadratic vanishing bound at
   $t + \alpha = 0$ proves $\frac{d}{dt}\big|_I [M_2(t) + (t + \alpha)^2\int \|E(t)\|^2] =
   (4 - d)(t + \alpha)\int \|E(t)\|^2$ at every $t \in I$, hence monotonicity for $d \ge 4$ and
   exact conservation when $d = 4$.

## Main declarations

* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.memLp_two_vlasovSelfField`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.integrable_norm_sq_vlasovSelfField`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.hasDerivWithinAt_illnerRein`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.illnerRein_energy_and_moment_bound`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.illnerRein_pseudoconformal_eq_four`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Analysis.KineticTransport
open scoped Convolution ContDiff ENNReal NNReal RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

namespace PaperLib.Analysis.PDE

open _root_.KineticTransport

private def virialFarBump (d : ℕ) : ContDiffBump (0 : Ed(d)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def smoothFarKernelUnit (d : ℕ) (w : Ed(d)) : ℝ :=
  (1 - virialFarBump d w) * TauCeti.newtonianKernel d w

private def smoothFarKernel (d : ℕ) (ε : ℝ) (z : Ed(d)) : ℝ :=
  ε ^ (2 - (d : ℝ)) * smoothFarKernelUnit d (ε⁻¹ • z)

private lemma smoothFarKernel_eq_mul_newtonianKernel {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Ed(d)) :
    smoothFarKernel d ε z = (1 - virialFarBump d (ε⁻¹ • z)) * TauCeti.newtonianKernel d z := by
  dsimp only [smoothFarKernel, smoothFarKernelUnit]
  rw [TauCeti.newtonianKernel_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, ← mul_assoc,
    mul_comm (ε ^ (2 - (d : ℝ))) _, mul_assoc, ← mul_assoc (ε ^ (2 - (d : ℝ))),
    ← Real.mul_rpow hε.le (inv_nonneg.mpr hε.le), mul_inv_cancel₀ hε.ne', Real.one_rpow, one_mul]

private lemma smoothFarKernelUnit_neg (d : ℕ) (w : Ed(d)) :
    smoothFarKernelUnit d (-w) = smoothFarKernelUnit d w := by
  dsimp only [smoothFarKernelUnit]
  rw [(virialFarBump d).neg, show -w = 0 - w by abel, TauCeti.newtonianKernel_sub_comm, sub_zero]

private lemma smoothFarKernel_neg (d : ℕ) (ε : ℝ) (z : Ed(d)) :
    smoothFarKernel d ε (-z) = smoothFarKernel d ε z := by
  dsimp only [smoothFarKernel]; rw [smul_neg, smoothFarKernelUnit_neg]

private lemma contDiff_smoothFarKernelUnit (d : ℕ) : ContDiff ℝ 1 (smoothFarKernelUnit d) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ ball (0 : Ed(d)) (1 / 4)
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    have h1 : virialFarBump d u = 1 :=
      (virialFarBump d).one_of_mem_closedBall (ball_subset_closedBall hu)
    simp [smoothFarKernelUnit, h1]
  · have hw0 : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
    exact ((contDiff_const.sub ((virialFarBump d).contDiff (n := (1 : ℕ)))).contDiffAt).mul
      ((TauCeti.contDiffAt_newtonianKernel d hw0).of_le (by simp))

private lemma contDiff_smoothFarKernel (d : ℕ) {ε : ℝ} :
    ContDiff ℝ 1 (smoothFarKernel d ε) :=
  contDiff_const.mul ((contDiff_smoothFarKernelUnit d).comp (contDiff_id.const_smul ε⁻¹))

private lemma fderiv_smoothFarKernel_neg (d : ℕ) (ε : ℝ) (z v : Ed(d)) :
    fderiv ℝ (smoothFarKernel d ε) (-z) v = -fderiv ℝ (smoothFarKernel d ε) z v := by
  have hd : HasFDerivAt (fun u : Ed(d) ↦ smoothFarKernel d ε (-u))
      ((fderiv ℝ (smoothFarKernel d ε) (-z)).comp (-ContinuousLinearMap.id ℝ Ed(d))) z :=
    ((contDiff_smoothFarKernel d).differentiable one_ne_zero (-z)).hasFDerivAt.comp z
      (hasFDerivAt_id z).neg
  have heq : (fun u : Ed(d) ↦ smoothFarKernel d ε (-u)) = smoothFarKernel d ε :=
    funext (smoothFarKernel_neg d ε)
  rw [heq] at hd
  have hf := hd.fderiv.symm
  have happ := congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L v) hf
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
  rw [neg_apply, ContinuousLinearMap.id_apply, map_neg] at happ
  linarith

private lemma smoothFarKernel_eventuallyEq_of_le_norm {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Ed(d)}
    (hz : ε ≤ ‖z‖) : smoothFarKernel d ε =ᶠ[𝓝 z] TauCeti.newtonianKernel d := by
  filter_upwards [ball_mem_nhds z (by positivity : 0 < ε / 4)] with u hu
  rw [smoothFarKernel_eq_mul_newtonianKernel hε]
  have huz : ‖u - z‖ < ε / 4 := by simpa [mem_ball, dist_eq_norm] using hu
  have hnorm_u : 3 * ε / 4 ≤ ‖u‖ := by
    have := norm_sub_norm_le z u
    rw [norm_sub_rev] at this; linarith
  have hdist : (virialFarBump d).rOut ≤ dist (ε⁻¹ • u) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    change (1 / 2 : ℝ) ≤ ε⁻¹ * ‖u‖
    rw [le_inv_mul_iff₀ hε]; linarith
  rw [(virialFarBump d).zero_of_le_dist hdist, sub_zero, one_mul]

private lemma fderiv_smoothFarKernel_of_le_norm {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {z : Ed(d)} (hz : ε ≤ ‖z‖) (w : Ed(d)) :
    fderiv ℝ (smoothFarKernel d ε) z w = -⟪newtonianForceKernel d z, w⟫ := by
  rw [(smoothFarKernel_eventuallyEq_of_le_norm hε hz).fderiv_eq,
    inner_newtonianForceKernel_eq_neg_fderiv_newtonianKernel (by omega), neg_neg]

private lemma fderiv_smoothFarKernel_self_of_le_norm {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {z : Ed(d)} (hz : ε ≤ ‖z‖) :
    fderiv ℝ (smoothFarKernel d ε) z z = -((d : ℝ) - 2) * TauCeti.newtonianKernel d z := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le hε hz
  rw [fderiv_smoothFarKernel_of_le_norm hd hε hz z, real_inner_comm, newtonianForceKernel_def,
    TauCeti.newtonianKernel_def, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ← Real.rpow_two, ← Real.rpow_add hzn, show -(d : ℝ) + 2 = 2 - d by ring]
  field_simp [hd2]

private lemma exists_smoothFarKernel_bounds {d : ℕ} (hd : 3 ≤ d) :
    ∃ M_0 L_1 L_2 : ℝ, 0 ≤ M_0 ∧ 0 ≤ L_1 ∧ 0 ≤ L_2 ∧
      (∀ ε > 0, ∀ z : Ed(d), 0 ≤ smoothFarKernel d ε z ∧
        smoothFarKernel d ε z ≤ M_0 * ε ^ (2 - (d : ℝ))) ∧
      (∀ ε > 0, ∀ z : Ed(d), ‖fderiv ℝ (smoothFarKernel d ε) z‖ ≤ L_1 * ε ^ (1 - (d : ℝ))) ∧
      (∀ ε > 0, ∀ z : Ed(d), |fderiv ℝ (smoothFarKernel d ε) z z| ≤ L_2 * ε ^ (2 - (d : ℝ))) := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
  obtain ⟨M_u, hMu⟩ := (isCompact_closedBall (0 : Ed(d)) 1).exists_bound_of_continuousOn
    (contDiff_smoothFarKernelUnit d).continuous.continuousOn
  obtain ⟨L_u, hLu⟩ := (isCompact_closedBall (0 : Ed(d)) 1).exists_bound_of_continuousOn
    ((contDiff_smoothFarKernelUnit d).continuous_fderiv one_ne_zero).continuousOn
  set c_pot : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  set c_force : ℝ := ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  have hc_pot_nn : 0 ≤ c_pot :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) hd2_nn) measureReal_nonneg)
  have hc_force_nn : 0 ≤ c_force := inv_nonneg.mpr (mul_nonneg (by linarith) measureReal_nonneg)
  set M_0 := max M_u 0 + c_pot
  set L_1 := max L_u 0 + c_force
  set L_2 := max L_u 0 + ((d : ℝ) - 2) * c_pot
  refine ⟨M_0, L_1, L_2, by positivity, by positivity, by positivity,
    fun ε hε z ↦ ⟨?_, ?_⟩, fun ε hε z ↦ ?_, fun ε hε z ↦ ?_⟩
  · rw [smoothFarKernel_eq_mul_newtonianKernel hε, TauCeti.newtonianKernel_def]
    exact mul_nonneg (sub_nonneg.mpr (virialFarBump d).le_one)
      (mul_nonneg hc_pot_nn (Real.rpow_nonneg (norm_nonneg z) _))
  · by_cases hz : ‖z‖ < ε
    · have hw : ε⁻¹ • z ∈ closedBall (0 : Ed(d)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
        exact (inv_mul_le_one₀ hε).mpr hz.le
      dsimp only [smoothFarKernel]
      calc ε ^ (2 - (d : ℝ)) * smoothFarKernelUnit d (ε⁻¹ • z)
          ≤ ε ^ (2 - (d : ℝ)) * (max M_u 0) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans
              ((Real.norm_eq_abs _ ▸ hMu _ hw).trans (le_max_left _ _)))
              (Real.rpow_nonneg hε.le _)
        _ ≤ M_0 * ε ^ (2 - (d : ℝ)) := by
            dsimp [M_0]; nlinarith [Real.rpow_nonneg hε.le (2 - (d : ℝ))]
    · have hz' : ε ≤ ‖z‖ := not_lt.mp hz
      rw [smoothFarKernel_eq_mul_newtonianKernel hε, TauCeti.newtonianKernel_def]
      have h1 : 1 - virialFarBump d (ε⁻¹ • z) ≤ 1 := sub_le_self _ (virialFarBump d).nonneg
      have hr : ‖z‖ ^ (2 - (d : ℝ)) ≤ ε ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hε hz' (by linarith)
      calc (1 - virialFarBump d (ε⁻¹ • z)) * (c_pot * ‖z‖ ^ (2 - (d : ℝ)))
          ≤ 1 * (c_pot * ε ^ (2 - (d : ℝ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left hr hc_pot_nn) (by positivity) zero_le_one
        _ ≤ M_0 * ε ^ (2 - (d : ℝ)) := by
            dsimp [M_0]; nlinarith [le_max_right M_u 0, Real.rpow_nonneg hε.le (2 - (d : ℝ))]
  · by_cases hz : ‖z‖ < ε
    · have hw : ε⁻¹ • z ∈ closedBall (0 : Ed(d)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
        exact (inv_mul_le_one₀ hε).mpr hz.le
      have hfd : HasFDerivAt (smoothFarKernel d ε) (ε ^ (2 - (d : ℝ)) •
          ((fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z)).comp
            (ε⁻¹ • ContinuousLinearMap.id ℝ Ed(d)))) z :=
        (((contDiff_smoothFarKernelUnit d).differentiable one_ne_zero (ε⁻¹ • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul ε⁻¹)).const_smul (ε ^ (2 - (d : ℝ)))
      rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
      have hop : ‖(fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z)).comp
          (ε⁻¹ • ContinuousLinearMap.id ℝ Ed(d))‖ ≤ max L_u 0 * ε⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
        exact mul_le_mul ((hLu _ hw).trans (le_max_left _ _))
          (mul_le_of_le_one_right (inv_nonneg.mpr hε.le) ContinuousLinearMap.norm_id_le)
          (by positivity) (le_max_right _ _)
      calc ε ^ (2 - (d : ℝ)) * ‖(fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z)).comp
            (ε⁻¹ • ContinuousLinearMap.id ℝ Ed(d))‖
          ≤ ε ^ (2 - (d : ℝ)) * (max L_u 0 * ε⁻¹) :=
            mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg hε.le _)
        _ = max L_u 0 * ε ^ (1 - (d : ℝ)) := by
            rw [← Real.rpow_neg_one ε, show ε ^ (2 - (d : ℝ)) * (max L_u 0 * ε ^ (-1 : ℝ)) =
              max L_u 0 * (ε ^ (2 - (d : ℝ)) * ε ^ (-1 : ℝ)) by ring, ← Real.rpow_add hε]
            congr 2; ring
        _ ≤ L_1 * ε ^ (1 - (d : ℝ)) := by
            dsimp [L_1]; nlinarith [Real.rpow_nonneg hε.le (1 - (d : ℝ))]
    · have hz' : ε ≤ ‖z‖ := not_lt.mp hz
      have hfd_eq : fderiv ℝ (smoothFarKernel d ε) z = -innerSL ℝ (newtonianForceKernel d z) := by
        ext w; simp [fderiv_smoothFarKernel_of_le_norm hd hε hz' w]
      rw [hfd_eq, norm_neg, innerSL_apply_norm, norm_newtonianForceKernel (by omega)]
      have hr : ‖z‖ ^ (1 - (d : ℝ)) ≤ ε ^ (1 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hε hz' (by linarith)
      calc c_force * ‖z‖ ^ (1 - (d : ℝ)) ≤ c_force * ε ^ (1 - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hr hc_force_nn
        _ ≤ L_1 * ε ^ (1 - (d : ℝ)) := by
            dsimp [L_1]; nlinarith [le_max_right L_u 0, Real.rpow_nonneg hε.le (1 - (d : ℝ))]
  · by_cases hz : ‖z‖ < ε
    · have hw : ε⁻¹ • z ∈ closedBall (0 : Ed(d)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
        exact (inv_mul_le_one₀ hε).mpr hz.le
      have hfd : HasFDerivAt (smoothFarKernel d ε) (ε ^ (2 - (d : ℝ)) •
          ((fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z)).comp
            (ε⁻¹ • ContinuousLinearMap.id ℝ Ed(d)))) z :=
        (((contDiff_smoothFarKernelUnit d).differentiable one_ne_zero (ε⁻¹ • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul ε⁻¹)).const_smul (ε ^ (2 - (d : ℝ)))
      rw [hfd.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hε.le _)]
      have happ : |fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z) (ε⁻¹ • z)| ≤ max L_u 0 := by
        refine ((fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z)).le_opNorm (ε⁻¹ • z)).trans ?_
        exact (mul_le_mul ((hLu _ hw).trans (le_max_left _ _)) (mem_closedBall_zero_iff.mp hw)
          (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
      calc ε ^ (2 - (d : ℝ)) * |fderiv ℝ (smoothFarKernelUnit d) (ε⁻¹ • z) (ε⁻¹ • z)|
          ≤ ε ^ (2 - (d : ℝ)) * max L_u 0 :=
            mul_le_mul_of_nonneg_left happ (Real.rpow_nonneg hε.le _)
        _ ≤ L_2 * ε ^ (2 - (d : ℝ)) := by
            dsimp [L_2]
            have : 0 ≤ ((d : ℝ) - 2) * c_pot := mul_nonneg (by linarith) hc_pot_nn
            nlinarith [Real.rpow_nonneg hε.le (2 - (d : ℝ))]
    · have hz' : ε ≤ ‖z‖ := not_lt.mp hz
      rw [fderiv_smoothFarKernel_self_of_le_norm hd hε hz', TauCeti.newtonianKernel_def,
        abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 2), abs_mul,
        abs_of_nonneg hc_pot_nn, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hr : ‖z‖ ^ (2 - (d : ℝ)) ≤ ε ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hε hz' (by linarith)
      calc ((d : ℝ) - 2) * (c_pot * ‖z‖ ^ (2 - (d : ℝ)))
          ≤ ((d : ℝ) - 2) * (c_pot * ε ^ (2 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hc_pot_nn) (by linarith)
        _ ≤ L_2 * ε ^ (2 - (d : ℝ)) := by
            dsimp [L_2]; nlinarith [le_max_right L_u 0, Real.rpow_nonneg hε.le (2 - (d : ℝ))]

private lemma integral_ball_rpow_le {d : ℕ} {s : ℝ} (hs : -(d : ℝ) < s) {ε M : ℝ} (hε : 0 < ε)
    {ρ : Ed(d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∀ y, |ρ y| ≤ M) (x : Ed(d)) :
    IntegrableOn (fun y ↦ ‖x - y‖ ^ s * |ρ y|) (ball x ε) volume ∧
      ∫ y in ball x ε, ‖x - y‖ ^ s * |ρ y| ≤
        M * ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1) / ((d : ℝ) + s)) * ε ^ ((d : ℝ) + s) := by
  have hbr := TauCeti.integrableOn_norm_sub_rpow_ball (E := Ed(d)) (mu := volume) (s := s)
    (by rw [finrank_euclideanSpace_fin]; exact hs) x (R := ε)
  have hm : AEStronglyMeasurable (fun y : Ed(d) ↦ ‖x - y‖ ^ s * |ρ y|)
      (volume.restrict (ball x ε)) :=
    ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const s
      ).aestronglyMeasurable.restrict.mul hρ_meas.norm.restrict
  have hpt : ∀ y : Ed(d), ‖x - y‖ ^ s * |ρ y| ≤ M * ‖x - y‖ ^ s := fun y ↦
    (mul_le_mul_of_nonneg_left (hρ_bdd y) (Real.rpow_nonneg (norm_nonneg _) s)).trans_eq
      (mul_comm _ _)
  have hint : IntegrableOn (fun y ↦ ‖x - y‖ ^ s * |ρ y|) (ball x ε) volume :=
    (hbr.const_mul M).mono' hm (ae_of_all _ fun y ↦
      (Real.norm_of_nonneg (by positivity)).trans_le (hpt y))
  refine ⟨hint, (setIntegral_mono_on hint (hbr.const_mul M) measurableSet_ball
    fun y _ ↦ hpt y).trans_eq ?_⟩
  rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (E := Ed(d)) (mu := volume)
    (by rw [finrank_euclideanSpace_fin]; exact hs) hε.le x, finrank_euclideanSpace_fin]; ring

private lemma integral_ball_const_le {d : ℕ} {ε c M : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    {ρ : Ed(d) → ℝ} (hρ_int : Integrable ρ volume) (hρ_bdd : ∀ y, |ρ y| ≤ M) (x : Ed(d)) :
    ∫ y in ball x ε, c * |ρ y| ≤ c * M * volume.real (ball (0 : Ed(d)) 1) * ε ^ d := by
  refine (setIntegral_mono_on (hρ_int.norm.const_mul c).integrableOn
    (integrableOn_const (C := c * M) measure_ball_lt_top.ne) measurableSet_ball
    fun y _ ↦ mul_le_mul_of_nonneg_left (hρ_bdd y) hc).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def,
    (volume : Measure Ed(d)).addHaar_ball_of_pos x hε, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _), finrank_euclideanSpace_fin, ← Measure.real_def]
  ring

private lemma integrable_newtonianKernel_mul_and_pot_le {d : ℕ} (hd : 3 ≤ d) {M : ℝ}
    {ρ : Ed(d) → ℝ} (hρ_int : Integrable ρ volume) (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_bdd : ∀ y, |ρ y| ≤ M) (x : Ed(d)) :
    Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) volume ∧
      0 ≤ -newtonianPotential d ρ x ∧
      -newtonianPotential d ρ x ≤
        ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹ *
          ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1) / 2 * M + ∫ y, ρ y) := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  set c_pot : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  have hc_pot_nn : 0 ≤ c_pot :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg)
  have hmeas_G : Measurable (TauCeti.newtonianKernel d) := by
    rw [funext (TauCeti.newtonianKernel_def d)]; fun_prop
  have h1 := integral_ball_rpow_le (s := 2 - (d : ℝ)) (by linarith) one_pos
    hρ_int.aestronglyMeasurable hρ_bdd x
  have hball : IntegrableOn (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) (ball x 1) volume :=
    (h1.1.const_mul c_pot).mono'
      (((hmeas_G.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hρ_int.aestronglyMeasurable).restrict) (ae_of_all _ fun y ↦ by
        rw [TauCeti.newtonianKernel_def, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hc_pot_nn, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc])
  have hcompl :
      IntegrableOn (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) (ball x 1)ᶜ volume := by
    refine (hρ_int.const_mul c_pot).integrableOn.mono'
      (((hmeas_G.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hρ_int.aestronglyMeasurable).restrict)
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
    have hy1 : 1 ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
    rw [TauCeti.newtonianKernel_def, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hc_pot_nn (Real.rpow_nonneg (norm_nonneg _) _)) (hρ_nn y)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ_nn y)
      (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith))) hc_pot_nn
  have hint : Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball x 1)]; exact hball.union hcompl
  refine ⟨hint, ?_, ?_⟩
  · rw [newtonianPotential_def, neg_neg, convolution_lsmul_swap]
    exact integral_nonneg fun y ↦ by
      rw [smul_eq_mul, TauCeti.newtonianKernel_def]
      exact mul_nonneg (mul_nonneg hc_pot_nn (Real.rpow_nonneg (norm_nonneg _) _)) (hρ_nn y)
  · rw [newtonianPotential_def, neg_neg, convolution_lsmul_swap]
    simp_rw [smul_eq_mul]
    rw [← integral_add_compl (s := ball x 1) measurableSet_ball hint]
    have hb_le : ∫ y in ball x 1, TauCeti.newtonianKernel d (x - y) * ρ y ≤
        c_pot * ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1) / 2 * M) := by
      refine ((setIntegral_mono_on hball (h1.1.const_mul c_pot) measurableSet_ball fun y _ ↦ ?_
        ).trans_eq (integral_const_mul _ _)).trans ?_
      · rw [TauCeti.newtonianKernel_def, mul_assoc, abs_of_nonneg (hρ_nn y)]
      · refine mul_le_mul_of_nonneg_left (h1.2.trans_eq ?_) hc_pot_nn
        rw [show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.one_rpow]; ring
    have hc_le : ∫ y in (ball x 1)ᶜ, TauCeti.newtonianKernel d (x - y) * ρ y ≤
        c_pot * ∫ y, ρ y := by
      refine ((setIntegral_mono_on hcompl (hρ_int.const_mul c_pot).integrableOn
        measurableSet_ball.compl fun y hy ↦ ?_).trans
        (setIntegral_le_integral (hρ_int.const_mul c_pot)
          (ae_of_all _ fun y ↦ mul_nonneg hc_pot_nn (hρ_nn y)))).trans_eq (integral_const_mul _ _)
      have hy1 : 1 ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
      rw [TauCeti.newtonianKernel_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ_nn y)
        (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith))) hc_pot_nn
    linarith

private lemma integrable_newtonianPotential_mul_of_nonneg {d : ℕ} (hd : 3 ≤ d) {M_ρ : ℝ}
    {ρ : Ed(d) → ℝ} (hU_cont : Continuous (newtonianPotential d ρ)) (hρ_int : Integrable ρ volume)
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_bdd : ∀ y, |ρ y| ≤ M_ρ) :
    Integrable (fun x ↦ newtonianPotential d ρ x * ρ x) volume := by
  let C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹ *
      ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1) / 2 * max M_ρ 0 + ∫ y, ρ y)
  refine hρ_int.bdd_mul (c := C) hU_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨_, hnn, hle⟩ := integrable_newtonianKernel_mul_and_pot_le hd hρ_int
    hρ_nn (fun y ↦ (hρ_bdd y).trans (le_max_left _ _)) x
  rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg hnn]
  exact hle

end PaperLib.Analysis.PDE

namespace PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn

open _root_.KineticTransport PaperLib.Analysis.PDE

variable {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}

/-- **$L^2(\mathbb{R}^d)$ finiteness of `vlasovSelfField`** for $d \ge 3$ and $t \in I$. -/
theorem memLp_two_vlasovSelfField (h : IsClassicalVlasovPoissonOn d f I) (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ I) : MemLp (vlasovSelfField d f t) 2 volume := by
  obtain ⟨M_ρ, _, hM, _⟩ :=
    h.exists_density_bounds (singleton_subset_iff.mpr ht) isCompact_singleton
  have hρ_int := h.integrable_density ht
  exact memLp_two_newtonianField hd (memLp_one_iff_integrable.mpr hρ_int)
    (memLp_top_of_bound hρ_int.aestronglyMeasurable M_ρ
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hM t (mem_singleton t) y))

/-- Integrability of `‖vlasovSelfField d f t x‖ ^ 2` for $d \ge 3$ and $t \in I$. -/
theorem integrable_norm_sq_vlasovSelfField (h : IsClassicalVlasovPoissonOn d f I) (hd : 3 ≤ d)
    {t : ℝ} (ht : t ∈ I) : Integrable (fun x : Ed(d) ↦ ‖vlasovSelfField d f t x‖ ^ 2) volume := by
  have h2 := h.memLp_two_vlasovSelfField hd ht
  exact (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2

private lemma exists_fieldEnergy_le_on_compact (h : IsClassicalVlasovPoissonOn d f I) (hd : 3 ≤ d)
    {K : Set ℝ} (hKI : K ⊆ I) (hK : IsCompact K) :
    ∃ B_E2 : ℝ, 0 ≤ B_E2 ∧ ∀ s ∈ K, ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2 ≤ B_E2 := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  obtain ⟨M_ρ, L_ρ, hM_ρ, hL_ρ⟩ := h.exists_density_bounds hKI hK
  set M₀ : ℝ := ∫ q : Ed(d) × Ed(d), f 0 q.1 q.2
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun q ↦ h.init_nonneg q.1 q.2
  set M := max M_ρ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  set c_pot : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  have hc_pot_nn : 0 ≤ c_pot :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg)
  let U_max : ℝ := c_pot * ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1) / 2 * M + M₀)
  refine ⟨U_max * M₀, by positivity, fun s hs ↦ ?_⟩
  have hsI := hKI hs
  have hρ_int := h.integrable_density hsI
  have hsymm := integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable hd
    (h.contDiff_density hsI) hρ_int (hM_ρ s hs) (hL_ρ s hs)
  have heq : ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2 =
      ∫ x : Ed(d), (-newtonianPotential d (vlasovMacroscopicDensity d f s) x) *
        vlasovMacroscopicDensity d f s x := by
    simp_rw [vlasovSelfField_apply]
    rw [← neg_eq_iff_eq_neg.mpr hsymm, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [heq]
  have hU_cont := contDiff_newtonianPotential_of_integrable hd (h.contDiff_density hsI) hρ_int
    (hM_ρ s hs) (hL_ρ s hs) |>.continuous
  have hneg_int : Integrable (fun x ↦ (-newtonianPotential d (vlasovMacroscopicDensity d f s) x) *
      vlasovMacroscopicDensity d f s x) volume :=
    (integrable_newtonianPotential_mul_of_nonneg hd hU_cont hρ_int (h.density_nonneg hsI)
      (hM_ρ s hs)).neg.congr (ae_of_all _ fun _ ↦ by simp only [Pi.neg_apply]; ring)
  refine (integral_mono hneg_int (hρ_int.const_mul U_max) fun x ↦ ?_).trans_eq ?_
  · have hle := (integrable_newtonianKernel_mul_and_pot_le hd hρ_int (h.density_nonneg hsI)
      (fun y ↦ (hM_ρ s hs y).trans (le_max_left M_ρ 0)) x).2.2
    rw [h.integral_vlasovMacroscopicDensity_eq hsI] at hle
    exact mul_le_mul_of_nonneg_right hle (h.density_nonneg hsI x)
  · rw [integral_const_mul, h.integral_vlasovMacroscopicDensity_eq hsI]

private theorem hasDerivWithinAt_fieldEnergy_away_zero (h : IsClassicalVlasovPoissonOn d f I)
    (hd : 3 ≤ d) {α t : ℝ}
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ (2 : ℝ) * f 0 p.1 p.2) volume)
    (ht : t ∈ I) (htα : t + α ≠ 0) :
    HasDerivWithinAt (fun s ↦ ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2)
      ((t + α)⁻¹ * (-((d : ℝ) - 2) * (∫ x : Ed(d), ‖vlasovSelfField d f t x‖ ^ 2) +
        2 * ∫ p : Ed(d) × Ed(d),
          ⟪p.1 - (t + α) • p.2, vlasovSelfField d f t p.1⟫ * f t p.1 p.2)) I t := by
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  set c₀ : ℝ := |t + α| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr htα)
  obtain ⟨K₁, hK₁I, htK₁, hK₁_comp, hK₁_conv, hK₁_nhds⟩ :=
    exists_compact_convex_nhdsWithin h.convex ht
  let K : Set ℝ := K₁ ∩ closedBall t c₀
  have hKI : K ⊆ I := inter_subset_left.trans hK₁I
  have htK : t ∈ K := ⟨htK₁, mem_closedBall_self hc₀_pos.le⟩
  have hK_comp : IsCompact K := hK₁_comp.inter_right isClosed_closedBall
  have hK_conv : Convex ℝ K := hK₁_conv.inter (convex_closedBall t c₀)
  have hK_nhds : K ∈ 𝓝[I] t := Filter.inter_mem hK₁_nhds
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds t hc₀_pos))
  have hrα_ge : ∀ r ∈ K, c₀ ≤ |r + α| := fun r hr ↦ by
    have hrt : |r - t| ≤ c₀ := by simpa [Real.dist_eq] using mem_closedBall.mp hr.2
    have htri : |t + α| ≤ |r + α| + |t - r| := by
      calc |t + α| = |(r + α) + (t - r)| := by ring_nf
        _ ≤ |r + α| + |t - r| := abs_add_le _ _
    rw [abs_sub_comm] at htri; dsimp [c₀] at hrt ⊢; linarith
  have hrα_ne : ∀ r ∈ K, r + α ≠ 0 := fun r hr ↦ abs_pos.mp (lt_of_lt_of_le hc₀_pos (hrα_ge r hr))
  obtain ⟨K_sup, hKsupI, h0Ksup, hKKsup, hKsup_comp, hKsup_conv⟩ :=
    exists_compact_convex_superset_zero h.zero_mem h.convex hKI hK_comp
  obtain ⟨_, C_Y, _, hCY_nn, _, hY_sub⟩ :=
    h.exists_norm_lagrangianY_sub_le α hKsupI h0Ksup hKsup_comp hKsup_conv
  obtain ⟨M_ρ, L_ρ, hM_ρ, hL_ρ⟩ := h.exists_density_bounds hKI hK_comp
  set M_ρ0 : ℝ := max M_ρ 0; have hMρ0_nn : 0 ≤ M_ρ0 := le_max_right _ _
  set M₀ : ℝ := ∫ q : Ed(d) × Ed(d), f 0 q.1 q.2
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun q ↦ h.init_nonneg q.1 q.2
  obtain ⟨S_M1, hSM1⟩ := hK_comp.exists_bound_of_continuousOn
    ((h.continuousOn_translatedMoment_of_init zero_le_one (by norm_num : (1 : ℝ) ≤ 2) hM0).mono hKI)
  set M₁_sup : ℝ := max S_M1 0; have hM₁_nn : 0 ≤ M₁_sup := le_max_right _ _
  obtain ⟨M_ker, L_ker1, L_ker2, hMk_nn, hLk1_nn, hLk2_nn, hker_val, hker_fd, hker_self⟩ :=
    exists_smoothFarKernel_bounds (d := d) hd
  let g : ℝ → ℝ := fun r ↦ ∫ x : Ed(d), ‖vlasovSelfField d f r x‖ ^ 2
  let g' : ℝ → ℝ := fun r ↦ (r + α)⁻¹ *
    (-((d : ℝ) - 2) * g r + 2 * ∫ p : Ed(d) × Ed(d),
      ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2)
  let F : ℝ → ℝ → (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → ℝ := fun ε r pq ↦
    smoothFarKernel d ε (h.charX 0 pq.1.1 pq.1.2 r - h.charX 0 pq.2.1 pq.2.2 r) *
      (f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2)
  let F' : ℝ → ℝ → (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → ℝ := fun ε r pq ↦
    fderiv ℝ (smoothFarKernel d ε) (h.charX 0 pq.1.1 pq.1.2 r - h.charX 0 pq.2.1 pq.2.2 r)
      (h.charV 0 pq.1.1 pq.1.2 r - h.charV 0 pq.2.1 pq.2.2 r) *
      (f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2)
  let g_approx : ℝ → ℝ → ℝ := fun ε r ↦ ∫ pq, F ε r pq
  let g_approx' : ℝ → ℝ → ℝ := fun ε r ↦ ∫ pq, F' ε r pq
  have hf0_prod_int : Integrable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
      f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2) volume := by
    rw [Measure.volume_eq_prod]; exact h.integrable_init.mul_prod h.integrable_init
  have hY0_int : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ * f 0 p.1 p.2) volume := by
    simpa only [zero_add, Real.rpow_one] using
      (h.integrable_translatedMoment_of_init zero_le_one (by norm_num) hM0 h.zero_mem).1
  have hw_prod_int : Integrable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
      (1 + ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖) *
        (f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (((h.integrable_init.mul_prod h.integrable_init).add
      (hY0_int.mul_prod h.integrable_init)).add (h.integrable_init.mul_prod hY0_int)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, uncurry]; ring)
  have hF_meas : ∀ ε > 0, ∀ r ∈ K, AEStronglyMeasurable (F ε r) volume := fun ε _ r hr ↦ by
    have hm1 := (h.charFlowEquiv h.zero_mem (hKI hr)).measurable
    have hX1 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charX 0 pq.1.1 pq.1.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_fst.comp (hm1.comp measurable_fst)
    have hX2 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charX 0 pq.2.1 pq.2.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_fst.comp (hm1.comp measurable_snd)
    have hf0m := (h.continuous_slice h.zero_mem).measurable
    exact (((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp (hX1.sub hX2)).mul
      ((hf0m.comp measurable_fst).mul (hf0m.comp measurable_snd))).aestronglyMeasurable
  have hfd_cont : ∀ ε : ℝ, Continuous (fun zv : Ed(d) × Ed(d) ↦
      fderiv ℝ (smoothFarKernel d ε) zv.1 zv.2) := fun ε ↦
    Continuous.clm_apply (𝕜 := ℝ)
      (((contDiff_smoothFarKernel d (ε := ε)).continuous_fderiv one_ne_zero).comp continuous_fst)
      continuous_snd
  have hF'_meas : ∀ ε > 0, ∀ r ∈ K, AEStronglyMeasurable (F' ε r) volume := fun ε _ r hr ↦ by
    have hm1 := (h.charFlowEquiv h.zero_mem (hKI hr)).measurable
    have hX1 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charX 0 pq.1.1 pq.1.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_fst.comp (hm1.comp measurable_fst)
    have hX2 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charX 0 pq.2.1 pq.2.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_fst.comp (hm1.comp measurable_snd)
    have hV1 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charV 0 pq.1.1 pq.1.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_snd.comp (hm1.comp measurable_fst)
    have hV2 : Measurable (fun pq : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) ↦
        h.charV 0 pq.2.1 pq.2.2 r) := by
      simpa only [Function.comp_def, charFlowEquiv_apply] using
        measurable_snd.comp (hm1.comp measurable_snd)
    have hf0m := (h.continuous_slice h.zero_mem).measurable
    exact (((hfd_cont ε).measurable.comp ((hX1.sub hX2).prodMk (hV1.sub hV2))).mul
      ((hf0m.comp measurable_fst).mul (hf0m.comp measurable_snd))).aestronglyMeasurable
  have hF'_dom : ∀ ε > 0, ∀ r ∈ K, ∀ pq,
      ‖F' ε r pq‖ ≤ c₀⁻¹ * (L_ker2 * ε ^ (2 - (d : ℝ)) +
        L_ker1 * ε ^ (1 - (d : ℝ)) * (2 * C_Y + 1)) *
        ((1 + ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖) *
          (f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2)) := by
    intro ε hε r hr pq
    set z := h.charX 0 pq.1.1 pq.1.2 r - h.charX 0 pq.2.1 pq.2.2 r
    set dv := h.charV 0 pq.1.1 pq.1.2 r - h.charV 0 pq.2.1 pq.2.2 r
    set dy := h.lagrangianY α pq.1 r - h.lagrangianY α pq.2 r
    have hgal : dv = (r + α)⁻¹ • (z - dy) := by
      dsimp only [z, dv, dy]; rw [lagrangianY_def, lagrangianY_def]
      rw [show (h.charX 0 pq.1.1 pq.1.2 r - h.charX 0 pq.2.1 pq.2.2 r) -
          ((h.charX 0 pq.1.1 pq.1.2 r - (r + α) • h.charV 0 pq.1.1 pq.1.2 r) -
            (h.charX 0 pq.2.1 pq.2.2 r - (r + α) • h.charV 0 pq.2.1 pq.2.2 r)) =
          (r + α) • (h.charV 0 pq.1.1 pq.1.2 r - h.charV 0 pq.2.1 pq.2.2 r) by module,
        smul_smul, inv_mul_cancel₀ (hrα_ne r hr), one_smul]
    have hdy_norm : ‖dy‖ ≤ ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖ + 2 * C_Y := by
      have h1 := hY_sub r (hKKsup hr) pq.1; have h2 := hY_sub r (hKKsup hr) pq.2
      calc ‖dy‖ = ‖((pq.1.1 - α • pq.1.2) - (pq.2.1 - α • pq.2.2)) +
              (h.lagrangianY α pq.1 r - (pq.1.1 - α • pq.1.2)) -
              (h.lagrangianY α pq.2 r - (pq.2.1 - α • pq.2.2))‖ := by dsimp [dy]; abel_nf
        _ ≤ ‖((pq.1.1 - α • pq.1.2) - (pq.2.1 - α • pq.2.2)) +
              (h.lagrangianY α pq.1 r - (pq.1.1 - α • pq.1.2))‖ +
              ‖h.lagrangianY α pq.2 r - (pq.2.1 - α • pq.2.2)‖ := norm_sub_le _ _
        _ ≤ ‖(pq.1.1 - α • pq.1.2) - (pq.2.1 - α • pq.2.2)‖ +
              ‖h.lagrangianY α pq.1 r - (pq.1.1 - α • pq.1.2)‖ +
              ‖h.lagrangianY α pq.2 r - (pq.2.1 - α • pq.2.2)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖ + C_Y + C_Y := by
            linarith [norm_sub_le (pq.1.1 - α • pq.1.2) (pq.2.1 - α • pq.2.2)]
        _ = _ := by ring
    have hfd_apply : |fderiv ℝ (smoothFarKernel d ε) z dv| ≤
        c₀⁻¹ * (L_ker2 * ε ^ (2 - (d : ℝ)) + L_ker1 * ε ^ (1 - (d : ℝ)) * (2 * C_Y + 1)) *
          (1 + ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖) := by
      rw [hgal, map_smul, smul_eq_mul, map_sub, abs_mul, abs_inv]
      have hinv : |r + α|⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos (hrα_ge r hr)
      have hsub : |fderiv ℝ (smoothFarKernel d ε) z z - fderiv ℝ (smoothFarKernel d ε) z dy| ≤
          L_ker2 * ε ^ (2 - (d : ℝ)) + L_ker1 * ε ^ (1 - (d : ℝ)) * ‖dy‖ :=
        (abs_sub _ _).trans (add_le_add (hker_self ε hε z)
          (((fderiv ℝ (smoothFarKernel d ε) z).le_opNorm dy).trans
            (mul_le_mul_of_nonneg_right (hker_fd ε hε z) (norm_nonneg dy))))
      have hlin : L_ker2 * ε ^ (2 - (d : ℝ)) + L_ker1 * ε ^ (1 - (d : ℝ)) * ‖dy‖ ≤
          (L_ker2 * ε ^ (2 - (d : ℝ)) + L_ker1 * ε ^ (1 - (d : ℝ)) * (2 * C_Y + 1)) *
            (1 + ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖) := by
        have ha : 0 ≤ L_ker2 * ε ^ (2 - (d : ℝ)) := mul_nonneg hLk2_nn (Real.rpow_nonneg hε.le _)
        have hb : 0 ≤ L_ker1 * ε ^ (1 - (d : ℝ)) := mul_nonneg hLk1_nn (Real.rpow_nonneg hε.le _)
        have hn1 : 0 ≤ ‖pq.1.1 - α • pq.1.2‖ := norm_nonneg _
        have hn2 : 0 ≤ ‖pq.2.1 - α • pq.2.2‖ := norm_nonneg _
        have hdy_mul := mul_le_mul_of_nonneg_left hdy_norm hb
        nlinarith [mul_nonneg hb hCY_nn, mul_nonneg hb hn1, mul_nonneg hb hn2,
          mul_nonneg ha hn1, mul_nonneg ha hn2]
      exact (mul_le_mul hinv (hsub.trans hlin) (abs_nonneg _) (inv_nonneg.mpr hc₀_pos.le)).trans_eq
        (mul_assoc _ _ _).symm
    have hf0_nn : 0 ≤ f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2 :=
      mul_nonneg (h.init_nonneg _ _) (h.init_nonneg _ _)
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0_nn]
    exact (mul_le_mul_of_nonneg_right hfd_apply hf0_nn).trans_eq (mul_assoc _ _ _)
  have hdiff_approx : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K,
      HasDerivWithinAt (g_approx ε) (g_approx' ε r) K r := by
    intro ε hε r hr
    have hF_int : Integrable (F ε r) volume := by
      refine (hf0_prod_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono' (hF_meas ε hε.1 r hr)
        (ae_of_all _ fun pq ↦ ?_)
      have hf0_nn : 0 ≤ f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2 :=
        mul_nonneg (h.init_nonneg _ _) (h.init_nonneg _ _)
      dsimp only [F]; rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 hf0_nn)]
      exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 hf0_nn
    refine hasDerivWithinAt_integral_of_dominated_nhdsWithin hr hK_conv self_mem_nhdsWithin
      (fun s hs ↦ hF_meas ε hε.1 s hs) hF_int (fun s hs pq ↦ hF'_dom ε hε.1 s hs pq)
      (hw_prod_int.const_mul _) (fun s hs pq ↦ ?_)
    obtain ⟨_, _, hdX1, _⟩ :=
      isVlasovCharacteristicOn_iff.mp (h.isVlasovCharacteristicOn_char h.zero_mem pq.1.1 pq.1.2)
    obtain ⟨_, _, hdX2, _⟩ :=
      isVlasovCharacteristicOn_iff.mp (h.isVlasovCharacteristicOn_char h.zero_mem pq.2.1 pq.2.2)
    have hd_sub := ((hdX1 s (hKI hs)).mono hKI).sub ((hdX2 s (hKI hs)).mono hKI)
    exact (HasFDerivAt.comp_hasDerivWithinAt s
      (((contDiff_smoothFarKernel d (ε := ε)).differentiable one_ne_zero _).hasFDerivAt)
      hd_sub).mul_const _
  have hcont_approx' : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (g_approx' ε) K := by
    intro ε hε r hr
    rw [ContinuousWithinAt]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun pq ↦ c₀⁻¹ * (L_ker2 * ε ^ (2 - (d : ℝ)) + L_ker1 * ε ^ (1 - (d : ℝ)) * (2 * C_Y + 1)) *
        ((1 + ‖pq.1.1 - α • pq.1.2‖ + ‖pq.2.1 - α • pq.2.2‖) *
          (f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2))) ?_ ?_ (hw_prod_int.const_mul _)
      (ae_of_all _ fun pq ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact hF'_meas ε hε.1 s hs
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ae_of_all _ fun pq ↦ hF'_dom ε hε.1 s hs pq
    · obtain ⟨_, _, hdX1, hdV1⟩ :=
        isVlasovCharacteristicOn_iff.mp (h.isVlasovCharacteristicOn_char h.zero_mem pq.1.1 pq.1.2)
      obtain ⟨_, _, hdX2, hdV2⟩ :=
        isVlasovCharacteristicOn_iff.mp (h.isVlasovCharacteristicOn_char h.zero_mem pq.2.1 pq.2.2)
      have hX_cont := ((hdX1 r (hKI hr)).mono hKI).continuousWithinAt.sub
        ((hdX2 r (hKI hr)).mono hKI).continuousWithinAt
      have hV_cont := ((hdV1 r (hKI hr)).mono hKI).continuousWithinAt.sub
        ((hdV2 r (hKI hr)).mono hKI).continuousWithinAt
      exact (((hfd_cont ε).continuousAt.comp_continuousWithinAt
        (hX_cont.prodMk hV_cont)).tendsto).mul_const _
  have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
  set c_pot : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  set c_force : ℝ := ((d : ℝ) * volume.real (ball (0 : Ed(d)) 1))⁻¹
  have hc_pot_nn : 0 ≤ c_pot :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) hd2_nn) measureReal_nonneg)
  have hc_force_nn : 0 ≤ c_force := inv_nonneg.mpr (mul_nonneg (by linarith) measureReal_nonneg)
  set ω_d : ℝ := volume.real (ball (0 : Ed(d)) 1); have hω_nn : 0 ≤ ω_d := measureReal_nonneg
  let C₀ : ℝ := c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2)) * M₀
  let C₁ : ℝ := c₀⁻¹ * ((L_ker2 * M_ρ0 * ω_d + ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2)))
    * M₀ + 2 * (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * M₁_sup)
  have herr₀ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K, |g_approx ε r - g r| ≤ C₀ * ε ^ 2 := by
    intro ε hε r hr
    have hrI := hKI hr; have hρ_int := h.integrable_density hrI
    have hF_int : Integrable (F ε r) volume := by
      refine (hf0_prod_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono' (hF_meas ε hε.1 r hr)
        (ae_of_all _ fun pq ↦ ?_)
      have hf0_nn : 0 ≤ f 0 pq.1.1 pq.1.2 * f 0 pq.2.1 pq.2.2 :=
        mul_nonneg (h.init_nonneg _ _) (h.init_nonneg _ _)
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 hf0_nn)]
      exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 hf0_nn
    have hg_approx_eq : g_approx ε r = ∫ x : Ed(d),
        (∫ y : Ed(d), smoothFarKernel d ε (x - y) * vlasovMacroscopicDensity d f r y) *
          vlasovMacroscopicDensity d f r x := by
      have hF_prod : Integrable (F ε r) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
      dsimp only [g_approx]
      rw [Measure.volume_eq_prod, integral_prod _ hF_prod]
      have hpush1 : ∀ p : Ed(d) × Ed(d), ∫ q : Ed(d) × Ed(d), F ε r (p, q) =
          (∫ y : Ed(d), smoothFarKernel d ε (h.charX 0 p.1 p.2 r - y) *
            vlasovMacroscopicDensity d f r y) * f 0 p.1 p.2 := fun p ↦ by
        let G₁ : Ed(d) × Ed(d) → ℝ := fun q ↦ F ε r (p, q)
        have hcomp : (fun q' : Ed(d) × Ed(d) ↦
            smoothFarKernel d ε (h.charX 0 p.1 p.2 r - q'.1) * (f 0 p.1 p.2 * f r q'.1 q'.2)) =
            fun q' ↦ G₁ (h.charFlowEquiv hrI h.zero_mem q') := by
          ext q'
          simp only [G₁, F, charFlowEquiv_apply, h.charX_comp hrI h.zero_mem hrI,
            h.charX_self hrI, ← h.eq_at_charFlow h.zero_mem hrI q'.1 q'.2]
        change ∫ q, G₁ q = _
        rw [← (h.measurePreserving_charFlowEquiv hrI h.zero_mem).integral_comp
          (h.charFlowEquiv hrI h.zero_mem).measurableEmbedding G₁, ← hcomp]
        have hq'_int : Integrable (fun q' : Ed(d) × Ed(d) ↦
            smoothFarKernel d ε (h.charX 0 p.1 p.2 r - q'.1) * f r q'.1 q'.2)
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          refine ((h.integrable_uncurry hrI).const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono'
            ((((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
              (measurable_const.sub measurable_fst)).mul
              (h.continuous_slice hrI).measurable).aestronglyMeasurable) (ae_of_all _ fun q' ↦ ?_)
          dsimp only [uncurry]
          rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 (h.nonneg hrI q'.1 q'.2))]
          exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 (h.nonneg hrI q'.1 q'.2)
        have hpull_c : (∫ q' : Ed(d) × Ed(d),
            smoothFarKernel d ε (h.charX 0 p.1 p.2 r - q'.1) * (f 0 p.1 p.2 * f r q'.1 q'.2)) =
            (∫ q' : Ed(d) × Ed(d),
              smoothFarKernel d ε (h.charX 0 p.1 p.2 r - q'.1) * f r q'.1 q'.2) * f 0 p.1 p.2 := by
          rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        rw [hpull_c]; congr 1
        rw [Measure.volume_eq_prod, integral_prod _ hq'_int]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; exact integral_const_mul _ _)
      simp_rw [hpush1]
      let H_outer : Ed(d) → ℝ := fun x ↦
        ∫ y : Ed(d), smoothFarKernel d ε (x - y) * vlasovMacroscopicDensity d f r y
      have hH_meas : Measurable H_outer :=
        (StronglyMeasurable.integral_prod_right'
          ((((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
            (measurable_fst.sub measurable_snd)).mul
            ((h.contDiff_density hrI).continuous.measurable.comp
              measurable_snd)).stronglyMeasurable)).measurable
      have hH_bdd : ∀ x : Ed(d), |H_outer x| ≤ M_ker * ε ^ (2 - (d : ℝ)) * M₀ := fun x ↦ by
        dsimp only [H_outer, M₀]
        rw [abs_of_nonneg (integral_nonneg fun y ↦
          mul_nonneg (hker_val ε hε.1 _).1 (h.density_nonneg hrI y)),
          ← h.integral_vlasovMacroscopicDensity_eq hrI, ← integral_const_mul]
        exact integral_mono ((hρ_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono'
          (((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hρ_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 (h.density_nonneg hrI y))]
              exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 (h.density_nonneg hrI y)))
          (hρ_int.const_mul _) fun y ↦ mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2
            (h.density_nonneg hrI y)
      let G₂ : Ed(d) × Ed(d) → ℝ := fun p ↦ H_outer (h.charX 0 p.1 p.2 r) * f 0 p.1 p.2
      have hcomp2 : (fun p' : Ed(d) × Ed(d) ↦ H_outer p'.1 * f r p'.1 p'.2) =
          fun p' ↦ G₂ (h.charFlowEquiv hrI h.zero_mem p') := by
        ext p'
        simp only [G₂, charFlowEquiv_apply, h.charX_comp hrI h.zero_mem hrI,
          h.charX_self hrI, ← h.eq_at_charFlow h.zero_mem hrI p'.1 p'.2]
      change ∫ p, G₂ p = _
      rw [← (h.measurePreserving_charFlowEquiv hrI h.zero_mem).integral_comp
        (h.charFlowEquiv hrI h.zero_mem).measurableEmbedding G₂, ← hcomp2]
      have hp'_int : Integrable (fun p' : Ed(d) × Ed(d) ↦ H_outer p'.1 * f r p'.1 p'.2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ((h.integrable_uncurry hrI).const_mul (M_ker * ε ^ (2 - (d : ℝ)) * M₀)).mono'
          ((hH_meas.comp measurable_fst).mul (h.continuous_slice hrI).measurable
            ).aestronglyMeasurable (ae_of_all _ fun p' ↦ by
            dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (h.nonneg hrI p'.1 p'.2)]
            exact mul_le_mul_of_nonneg_right (hH_bdd p'.1) (h.nonneg hrI p'.1 p'.2))
      rw [Measure.volume_eq_prod, integral_prod _ hp'_int]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; exact integral_const_mul _ _)
    have hsymm := integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable hd
      (h.contDiff_density hrI) hρ_int (hM_ρ r hr) (hL_ρ r hr)
    have hg_eq : g r = ∫ x : Ed(d), (-newtonianPotential d (vlasovMacroscopicDensity d f r) x) *
        vlasovMacroscopicDensity d f r x := by
      dsimp only [g]; simp_rw [vlasovSelfField_apply]
      rw [← neg_eq_iff_eq_neg.mpr hsymm, ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hg_approx_eq, hg_eq]
    have hU_cont := contDiff_newtonianPotential_of_integrable hd (h.contDiff_density hrI) hρ_int
      (hM_ρ r hr) (hL_ρ r hr) |>.continuous
    have h2_int : Integrable (fun x : Ed(d) ↦
        (-newtonianPotential d (vlasovMacroscopicDensity d f r) x) *
          vlasovMacroscopicDensity d f r x) volume :=
      (integrable_newtonianPotential_mul_of_nonneg hd hU_cont hρ_int (h.density_nonneg hrI)
        (hM_ρ r hr)).neg.congr (ae_of_all _ fun _ ↦ by simp only [Pi.neg_apply]; ring)
    have h1_int : Integrable (fun x : Ed(d) ↦
        (∫ y : Ed(d), smoothFarKernel d ε (x - y) * vlasovMacroscopicDensity d f r y) *
          vlasovMacroscopicDensity d f r x) volume := by
      refine (hρ_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)) * M₀)).mono'
        (((StronglyMeasurable.integral_prod_right'
          ((((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
            (measurable_fst.sub measurable_snd)).mul
            ((h.contDiff_density hrI).continuous.measurable.comp
              measurable_snd)).stronglyMeasurable)).measurable).aestronglyMeasurable.mul
            hρ_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun y ↦
        mul_nonneg (hker_val ε hε.1 _).1 (h.density_nonneg hrI y)) (h.density_nonneg hrI x))]
      refine mul_le_mul_of_nonneg_right ?_ (h.density_nonneg hrI x)
      dsimp only [M₀]
      rw [← h.integral_vlasovMacroscopicDensity_eq hrI, ← integral_const_mul]
      exact integral_mono ((hρ_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono'
        (((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hρ_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 (h.density_nonneg hrI y))]
            exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 (h.density_nonneg hrI y)))
        (hρ_int.const_mul _) fun y ↦ mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2
          (h.density_nonneg hrI y)
    rw [← integral_sub h1_int h2_int, ← Real.norm_eq_abs]
    have hpt_err : ∀ x : Ed(d),
        ‖(∫ y : Ed(d), smoothFarKernel d ε (x - y) * vlasovMacroscopicDensity d f r y) *
          vlasovMacroscopicDensity d f r x -
          (-newtonianPotential d (vlasovMacroscopicDensity d f r) x) *
            vlasovMacroscopicDensity d f r x‖ ≤
          (c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2)) * ε ^ 2) *
            vlasovMacroscopicDensity d f r x := fun x ↦ by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI x)]
      refine mul_le_mul_of_nonneg_right ?_ (h.density_nonneg hrI x)
      rw [newtonianPotential_def, neg_neg, convolution_lsmul_swap]
      simp_rw [smul_eq_mul]
      have hG_int := (integrable_newtonianKernel_mul_and_pot_le hd hρ_int
        (h.density_nonneg hrI) (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) x).1
      have hGε_int : Integrable (fun y ↦ smoothFarKernel d ε (x - y) *
          vlasovMacroscopicDensity d f r y) volume :=
        (hρ_int.const_mul (M_ker * ε ^ (2 - (d : ℝ)))).mono'
          (((contDiff_smoothFarKernel d (ε := ε)).continuous.measurable.comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hρ_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hker_val ε hε.1 _).1 (h.density_nonneg hrI y))]
            exact mul_le_mul_of_nonneg_right (hker_val ε hε.1 _).2 (h.density_nonneg hrI y))
      rw [← integral_sub hGε_int hG_int, ← Real.norm_eq_abs]
      have hball_eps := integral_ball_rpow_le (s := 2 - (d : ℝ)) (by linarith) hε.1
        hρ_int.aestronglyMeasurable (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) x
      have hsupp : ∀ y ∉ ball x ε, smoothFarKernel d ε (x - y) *
          vlasovMacroscopicDensity d f r y - TauCeti.newtonianKernel d (x - y) *
            vlasovMacroscopicDensity d f r y = 0 := fun y hy ↦ by
        have hy' : ε ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
        rw [(smoothFarKernel_eventuallyEq_of_le_norm hε.1 hy').eq_of_nhds, sub_self]
      have hsub0_int : Integrable (fun y ↦ smoothFarKernel d ε (x - y) *
          vlasovMacroscopicDensity d f r y - TauCeti.newtonianKernel d (x - y) *
            vlasovMacroscopicDensity d f r y) volume := hGε_int.sub hG_int
      rw [← integral_add_compl (s := ball x ε) measurableSet_ball hsub0_int,
        setIntegral_eq_zero_of_forall_eq_zero (t := (ball x ε)ᶜ) fun y hy ↦ hsupp y hy, add_zero]
      refine (norm_integral_le_of_norm_le (hball_eps.1.const_mul c_pot)
        (ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦ ?_)).trans ?_
      · have hG_nn : 0 ≤ TauCeti.newtonianKernel d (x - y) := by
          rw [TauCeti.newtonianKernel_def]
          exact mul_nonneg hc_pot_nn (Real.rpow_nonneg (norm_nonneg _) _)
        rw [← sub_mul, smoothFarKernel_eq_mul_newtonianKernel hε.1,
          show (1 - virialFarBump d (ε⁻¹ • (x - y))) * TauCeti.newtonianKernel d (x - y) -
            TauCeti.newtonianKernel d (x - y) =
            -(virialFarBump d (ε⁻¹ • (x - y)) * TauCeti.newtonianKernel d (x - y)) by ring,
          neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (virialFarBump d).nonneg hG_nn) (h.density_nonneg hrI y)),
          TauCeti.newtonianKernel_def, abs_of_nonneg (h.density_nonneg hrI y)]
        have hb1 := (virialFarBump d).le_one (x := ε⁻¹ • (x - y))
        calc virialFarBump d (ε⁻¹ • (x - y)) * (c_pot * ‖x - y‖ ^ (2 - (d : ℝ))) *
              vlasovMacroscopicDensity d f r y
            ≤ 1 * (c_pot * ‖x - y‖ ^ (2 - (d : ℝ))) * vlasovMacroscopicDensity d f r y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hb1 (by positivity)) (h.density_nonneg hrI y)
          _ = c_pot * (‖x - y‖ ^ (2 - (d : ℝ)) * vlasovMacroscopicDensity d f r y) := by ring
      · rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left hball_eps.2 hc_pot_nn).trans_eq ?_
        rw [show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.rpow_two]; dsimp [ω_d]; ring
    refine (norm_integral_le_of_norm_le (hρ_int.const_mul _) (ae_of_all _ hpt_err)).trans_eq ?_
    rw [integral_const_mul, h.integral_vlasovMacroscopicDensity_eq hrI]; dsimp [C₀]; ring
  have herr₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K, |g_approx' ε r - g' r| ≤ C₁ * ε := by
    intro ε hε r hr
    have hrI := hKI hr; have hρ_int := h.integrable_density hrI
    have hF'_int : Integrable (F' ε r) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hw_prod_int.const_mul _).mono' (hF'_meas ε hε.1 r hr)
        (ae_of_all _ fun pq ↦ hF'_dom ε hε.1 r hr pq)
    let H1 : Ed(d) → Ed(d) → ℝ := fun x y ↦ fderiv ℝ (smoothFarKernel d ε) (x - y) (x - y)
    let H2 : Ed(d) × Ed(d) → Ed(d) → ℝ := fun p y ↦
      fderiv ℝ (smoothFarKernel d ε) (p.1 - y) (p.1 - (r + α) • p.2)
    have hH1_meas : Measurable (uncurry H1) :=
      (hfd_cont ε).measurable.comp ((measurable_fst.sub measurable_snd).prodMk
        (measurable_fst.sub measurable_snd))
    have hH2_meas : Measurable (uncurry H2) :=
      (hfd_cont ε).measurable.comp (((measurable_fst.comp measurable_fst).sub
        measurable_snd).prodMk ((measurable_fst.comp measurable_fst).sub
          ((measurable_snd.comp measurable_fst).const_smul (r + α))))
    have hM1_r_int :=
      (h.integrable_translatedMoment_of_init zero_le_one (by norm_num) hM0 hrI).1
    have hM1_r : ∫ p : Ed(d) × Ed(d), ‖p.1 - (r + α) • p.2‖ * f r p.1 p.2 ≤ M₁_sup := by
      have htm := translatedMoment_eq_integral_prod (r + α) 1 hM1_r_int
      simp only [Real.rpow_one] at htm
      rw [← htm]
      exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hSM1 r hr)).trans (le_max_left _ _)
    have hscaled_eq : (r + α) * g_approx' ε r =
        (∫ x : Ed(d), (∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) *
          vlasovMacroscopicDensity d f r x) -
        2 * ∫ p : Ed(d) × Ed(d), (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) *
          f r p.1 p.2 := by
      dsimp only [g_approx']
      rw [← integral_const_mul, Measure.volume_eq_prod]
      have hF'_sc_int : Integrable (fun pq ↦ (r + α) * F' ε r pq) (volume.prod volume) :=
        hF'_int.const_mul (r + α)
      rw [integral_prod _ hF'_sc_int]
      let K_pq : (Ed(d) × Ed(d)) → (Ed(d) × Ed(d)) → ℝ := fun p' q' ↦
        (H1 p'.1 q'.1 - H2 p' q'.1 - H2 q' p'.1) * (f r p'.1 p'.2 * f r q'.1 q'.2)
      have hKpq_eq : ∀ p q : Ed(d) × Ed(d),
          (r + α) * F' ε r (p, q) =
            K_pq (h.charFlowEquiv h.zero_mem hrI p) (h.charFlowEquiv h.zero_mem hrI q) := by
        intro p q
        simp only [F', K_pq, H1, H2, charFlowEquiv_apply]
        rw [h.eq_along_charFlow h.zero_mem hrI h.zero_mem p.1 p.2,
          h.eq_along_charFlow h.zero_mem hrI h.zero_mem q.1 q.2,
          h.charX_self h.zero_mem, h.charV_self h.zero_mem,
          h.charX_self h.zero_mem, h.charV_self h.zero_mem]
        set x₁ := h.charX 0 p.1 p.2 r; set v₁ := h.charV 0 p.1 p.2 r
        have hlin : (r + α) • (v₁ - h.charV 0 q.1 q.2 r) =
            (x₁ - h.charX 0 q.1 q.2 r) - ((x₁ - (r + α) • v₁) -
              (h.charX 0 q.1 q.2 r - (r + α) • h.charV 0 q.1 q.2 r)) := by module
        have hsym : fderiv ℝ (smoothFarKernel d ε) (h.charX 0 q.1 q.2 r - x₁)
              (h.charX 0 q.1 q.2 r - (r + α) • h.charV 0 q.1 q.2 r) =
            -fderiv ℝ (smoothFarKernel d ε) (x₁ - h.charX 0 q.1 q.2 r)
              (h.charX 0 q.1 q.2 r - (r + α) • h.charV 0 q.1 q.2 r) := by
          rw [show h.charX 0 q.1 q.2 r - x₁ = -(x₁ - h.charX 0 q.1 q.2 r) by abel]
          exact fderiv_smoothFarKernel_neg d ε _ _
        have hmap := (fderiv ℝ (smoothFarKernel d ε) (x₁ - h.charX 0 q.1 q.2 r)).map_smul (r + α)
          (v₁ - h.charV 0 q.1 q.2 r)
        rw [smul_eq_mul] at hmap
        rw [← mul_assoc, ← hmap, hlin, map_sub,
          (fderiv ℝ (smoothFarKernel d ε) (x₁ - h.charX 0 q.1 q.2 r)).map_sub
            (x₁ - (r + α) • v₁), hsym]
        ring
      have hpush_inner : ∀ p : Ed(d) × Ed(d),
          ∫ q : Ed(d) × Ed(d), (r + α) * F' ε r (p, q) =
            ∫ q' : Ed(d) × Ed(d), K_pq (h.charFlowEquiv h.zero_mem hrI p) q' := fun p ↦ by
        simp_rw [hKpq_eq p]
        exact (h.measurePreserving_charFlowEquiv h.zero_mem hrI).integral_comp
          (h.charFlowEquiv h.zero_mem hrI).measurableEmbedding
          (fun q' ↦ K_pq (h.charFlowEquiv h.zero_mem hrI p) q')
      simp_rw [hpush_inner]
      have hpush_outer : (∫ p : Ed(d) × Ed(d),
            ∫ q' : Ed(d) × Ed(d), K_pq (h.charFlowEquiv h.zero_mem hrI p) q') =
          ∫ p' : Ed(d) × Ed(d), ∫ q' : Ed(d) × Ed(d), K_pq p' q' :=
        (h.measurePreserving_charFlowEquiv h.zero_mem hrI).integral_comp
          (h.charFlowEquiv h.zero_mem hrI).measurableEmbedding
          (fun p' ↦ ∫ q', K_pq p' q')
      rw [hpush_outer]
      let P_1 : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → ℝ := fun pq ↦
        H1 pq.1.1 pq.2.1 * (f r pq.1.1 pq.1.2 * f r pq.2.1 pq.2.2)
      let P_2 : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → ℝ := fun pq ↦
        H2 pq.1 pq.2.1 * (f r pq.1.1 pq.1.2 * f r pq.2.1 pq.2.2)
      let P_3 : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → ℝ := fun pq ↦
        H2 pq.2 pq.1.1 * (f r pq.1.1 pq.1.2 * f r pq.2.1 pq.2.2)
      have hf_meas := (h.continuous_slice hrI).measurable
      have hfr_int := h.integrable_uncurry hrI
      have hM1_int1 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - (r + α) • p.2‖ * f r p.1 p.2)
          volume := by simpa only [Real.rpow_one] using hM1_r_int
      have hP1_int : Integrable P_1 (volume.prod volume) := by
        refine ((hfr_int.mul_prod hfr_int).const_mul (L_ker2 * ε ^ (2 - (d : ℝ)))).mono'
          (((hH1_meas.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))).mul
            ((hf_meas.comp measurable_fst).mul
              (hf_meas.comp measurable_snd))).aestronglyMeasurable) (ae_of_all _ fun pq ↦ ?_)
        dsimp only [P_1, H1, uncurry]
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (h.nonneg hrI _ _) (h.nonneg hrI _ _))]
        exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _)
          (mul_nonneg (h.nonneg hrI _ _) (h.nonneg hrI _ _))
      have hP2_int : Integrable P_2 (volume.prod volume) := by
        refine ((hM1_int1.mul_prod hfr_int).const_mul (L_ker1 * ε ^ (1 - (d : ℝ)))).mono'
          (((hH2_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            ((hf_meas.comp measurable_fst).mul
              (hf_meas.comp measurable_snd))).aestronglyMeasurable) (ae_of_all _ fun pq ↦ ?_)
        dsimp only [P_2, H2, uncurry]
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (h.nonneg hrI _ _) (h.nonneg hrI _ _))]
        have hop := ((fderiv ℝ (smoothFarKernel d ε) (pq.1.1 - pq.2.1)).le_opNorm
          (pq.1.1 - (r + α) • pq.1.2)).trans
            (mul_le_mul_of_nonneg_right (hker_fd ε hε.1 _) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right hop
          (mul_nonneg (h.nonneg hrI _ _) (h.nonneg hrI _ _))).trans_eq (by ring)
      have hP3_eq : P_3 = fun pq ↦ P_2 (Prod.swap pq) := by
        ext ⟨p', q'⟩; dsimp only [P_3, P_2, Prod.swap]
        rw [mul_comm (f r p'.1 p'.2)]
      have hmp_swap : MeasurePreserving
          (Prod.swap : (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)) → (Ed(d) × Ed(d)) × (Ed(d) × Ed(d)))
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have hP3_int : Integrable P_3 (volume.prod volume) := by
        rw [hP3_eq]; exact hmp_swap.integrable_comp_of_integrable hP2_int
      have hK_prod_int : Integrable (uncurry K_pq) (volume.prod volume) :=
        ((hP1_int.sub hP2_int).sub hP3_int).congr (ae_of_all _ fun ⟨p', q'⟩ ↦ by
          dsimp only [uncurry, K_pq, P_1, P_2, P_3, Pi.sub_apply]; ring)
      have hP12_int : Integrable (fun pq ↦ P_1 pq - P_2 pq) (volume.prod volume) :=
        hP1_int.sub hP2_int
      change (∫ p', ∫ q', uncurry K_pq (p', q')) = _
      rw [← integral_prod (uncurry K_pq) hK_prod_int,
        show uncurry K_pq = fun pq ↦ (P_1 pq - P_2 pq) - P_3 pq from funext fun ⟨_, _⟩ ↦ by
          dsimp [uncurry, K_pq, P_1, P_2, P_3]; ring]
      dsimp only
      rw [integral_sub hP12_int hP3_int, integral_sub hP1_int hP2_int,
        show ∫ pq, P_3 pq ∂(volume.prod volume) = ∫ pq, P_2 pq ∂(volume.prod volume) from by
          rw [hP3_eq]; exact hmp_swap.integral_comp
            MeasurableEquiv.prodComm.measurableEmbedding P_2]
      have hI_P1 : ∫ pq, P_1 pq ∂(volume.prod volume) =
          ∫ x : Ed(d), (∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) *
            vlasovMacroscopicDensity d f r x := by
        rw [integral_prod _ hP1_int]
        have hinner1 : ∀ p' : Ed(d) × Ed(d), ∫ q', P_1 (p', q') =
            (∫ y : Ed(d), H1 p'.1 y * vlasovMacroscopicDensity d f r y) * f r p'.1 p'.2 := by
          intro p'
          have hq_int : Integrable (fun q' : Ed(d) × Ed(d) ↦ H1 p'.1 q'.1 * f r q'.1 q'.2)
              (volume.prod volume) := by
            rw [← Measure.volume_eq_prod]
            exact (hfr_int.const_mul (L_ker2 * ε ^ (2 - (d : ℝ)))).mono'
              (((hH1_meas.comp (measurable_const.prodMk measurable_fst)).mul
                hf_meas).aestronglyMeasurable) (ae_of_all _ fun q' ↦ by
                dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (h.nonneg hrI _ _)]
                exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _) (h.nonneg hrI _ _))
          have hc_pull : ∫ q' : Ed(d) × Ed(d), P_1 (p', q') =
              (∫ q' : Ed(d) × Ed(d), H1 p'.1 q'.1 * f r q'.1 q'.2) * f r p'.1 p'.2 := by
            rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
              dsimp [P_1]; ring)
          rw [hc_pull]; congr 1
          rw [Measure.volume_eq_prod, integral_prod _ hq_int]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)
        simp_rw [hinner1]
        have hp_int : Integrable (fun p' : Ed(d) × Ed(d) ↦
            (∫ y : Ed(d), H1 p'.1 y * vlasovMacroscopicDensity d f r y) * f r p'.1 p'.2)
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          have hH1_int_meas : Measurable (fun x : Ed(d) ↦
              ∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) :=
            (StronglyMeasurable.integral_prod_right'
              ((hH1_meas.mul ((h.contDiff_density hrI).continuous.measurable.comp
                measurable_snd)).stronglyMeasurable)).measurable
          refine (hfr_int.const_mul (L_ker2 * ε ^ (2 - (d : ℝ)) * M₀)).mono'
            (((hH1_int_meas.comp measurable_fst).mul hf_meas).aestronglyMeasurable)
            (ae_of_all _ fun p' ↦ ?_)
          dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg hrI _ _)]
          refine mul_le_mul_of_nonneg_right ?_ (h.nonneg hrI _ _)
          dsimp only [M₀]
          rw [← Real.norm_eq_abs, ← h.integral_vlasovMacroscopicDensity_eq hrI,
            ← integral_const_mul]
          exact norm_integral_le_of_norm_le (hρ_int.const_mul _) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI y)]
            exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _) (h.density_nonneg hrI y))
        rw [Measure.volume_eq_prod, integral_prod _ hp_int]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)
      have hI_P2 : ∫ pq, P_2 pq ∂(volume.prod volume) =
          ∫ p : Ed(d) × Ed(d), (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) *
            f r p.1 p.2 := by
        rw [integral_prod _ hP2_int]
        refine integral_congr_ae (ae_of_all _ fun p' ↦ ?_)
        dsimp only
        have hq_int : Integrable (fun q' : Ed(d) × Ed(d) ↦ H2 p' q'.1 * f r q'.1 q'.2)
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hfr_int.const_mul (L_ker1 * ε ^ (1 - (d : ℝ)) * ‖p'.1 - (r + α) • p'.2‖)).mono'
            (((hH2_meas.comp (measurable_const.prodMk measurable_fst)).mul
              hf_meas).aestronglyMeasurable) (ae_of_all _ fun q' ↦ by
              dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (h.nonneg hrI _ _)]
              have hop := ((fderiv ℝ (smoothFarKernel d ε) (p'.1 - q'.1)).le_opNorm
                (p'.1 - (r + α) • p'.2)).trans
                  (mul_le_mul_of_nonneg_right (hker_fd ε hε.1 _) (norm_nonneg _))
              exact mul_le_mul_of_nonneg_right hop (h.nonneg hrI _ _))
        have hc_pull : ∫ q' : Ed(d) × Ed(d), P_2 (p', q') =
            (∫ q' : Ed(d) × Ed(d), H2 p' q'.1 * f r q'.1 q'.2) * f r p'.1 p'.2 := by
          rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
            dsimp [P_2]; ring)
        rw [hc_pull]; congr 1
        rw [Measure.volume_eq_prod, integral_prod _ hq_int]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)
      rw [hI_P1, hI_P2]; ring
    have h1_diff : |(∫ x : Ed(d), (∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) *
          vlasovMacroscopicDensity d f r x) - (-((d : ℝ) - 2) * g r)| ≤
        (L_ker2 * M_ρ0 * ω_d + ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2))) * M₀ * ε := by
      have hsymm := integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable hd
        (h.contDiff_density hrI) hρ_int (hM_ρ r hr) (hL_ρ r hr)
      have hg_pot : -((d : ℝ) - 2) * g r = ∫ x : Ed(d),
          (((d : ℝ) - 2) * newtonianPotential d (vlasovMacroscopicDensity d f r) x) *
            vlasovMacroscopicDensity d f r x := by
        dsimp only [g]; simp_rw [vlasovSelfField_apply, mul_assoc, integral_const_mul]
        rw [hsymm]; ring
      rw [hg_pot]
      have hU_cont := contDiff_newtonianPotential_of_integrable hd (h.contDiff_density hrI) hρ_int
        (hM_ρ r hr) (hL_ρ r hr) |>.continuous
      have hint_a : Integrable (fun x : Ed(d) ↦
          (∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) *
            vlasovMacroscopicDensity d f r x) volume := by
        have hH1_int_meas : Measurable (fun x : Ed(d) ↦
            ∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) :=
          (StronglyMeasurable.integral_prod_right'
            ((hH1_meas.mul ((h.contDiff_density hrI).continuous.measurable.comp
              measurable_snd)).stronglyMeasurable)).measurable
        refine (hρ_int.const_mul (L_ker2 * ε ^ (2 - (d : ℝ)) * M₀)).mono'
          (hH1_int_meas.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI x)]
        refine mul_le_mul_of_nonneg_right ?_ (h.density_nonneg hrI x)
        dsimp only [M₀]
        rw [← Real.norm_eq_abs, ← h.integral_vlasovMacroscopicDensity_eq hrI, ← integral_const_mul]
        exact norm_integral_le_of_norm_le (hρ_int.const_mul _) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI y)]
          exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _) (h.density_nonneg hrI y))
      have hint_b : Integrable (fun x : Ed(d) ↦
          (((d : ℝ) - 2) * newtonianPotential d (vlasovMacroscopicDensity d f r) x) *
            vlasovMacroscopicDensity d f r x) volume :=
        ((integrable_newtonianPotential_mul_of_nonneg hd hU_cont hρ_int (h.density_nonneg hrI)
          (hM_ρ r hr)).const_mul ((d : ℝ) - 2)).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
      rw [← integral_sub hint_a hint_b, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hρ_int.const_mul
        ((L_ker2 * M_ρ0 * ω_d + ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2))) * ε))
        (ae_of_all _ fun x ↦ ?_)).trans_eq (by
          rw [integral_const_mul, h.integral_vlasovMacroscopicDensity_eq hrI]; ring)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI x)]
      refine mul_le_mul_of_nonneg_right ?_ (h.density_nonneg hrI x)
      rw [newtonianPotential_def, mul_neg, convolution_lsmul_swap, ← integral_const_mul,
        ← integral_neg]
      simp_rw [smul_eq_mul]
      have hG_int : Integrable (fun y ↦ -(((d : ℝ) - 2) * (TauCeti.newtonianKernel d (x - y) *
          vlasovMacroscopicDensity d f r y))) volume :=
        ((integrable_newtonianKernel_mul_and_pot_le hd hρ_int (h.density_nonneg hrI)
          (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) x).1.const_mul _).neg
      have hH1_int : Integrable (fun y ↦ H1 x y * vlasovMacroscopicDensity d f r y) volume :=
        (hρ_int.const_mul (L_ker2 * ε ^ (2 - (d : ℝ)))).mono'
          ((hH1_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
            hρ_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI y)]
            exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _) (h.density_nonneg hrI y))
      rw [← integral_sub hH1_int hG_int, ← Real.norm_eq_abs]
      have hsupp : ∀ y ∉ ball x ε, H1 x y * vlasovMacroscopicDensity d f r y -
          -(((d : ℝ) - 2) * (TauCeti.newtonianKernel d (x - y) *
            vlasovMacroscopicDensity d f r y)) = 0 := fun y hy ↦ by
        have hy' : ε ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
        dsimp only [H1]; rw [fderiv_smoothFarKernel_self_of_le_norm hd hε.1 hy']; ring
      have hsub1_int : Integrable (fun y ↦ H1 x y * vlasovMacroscopicDensity d f r y -
          -(((d : ℝ) - 2) * (TauCeti.newtonianKernel d (x - y) *
            vlasovMacroscopicDensity d f r y))) volume := hH1_int.sub hG_int
      rw [← integral_add_compl (s := ball x ε) measurableSet_ball hsub1_int,
        setIntegral_eq_zero_of_forall_eq_zero (t := (ball x ε)ᶜ) fun y hy ↦ hsupp y hy, add_zero]
      have hball_eps := integral_ball_rpow_le (s := 2 - (d : ℝ)) (by linarith) hε.1
        hρ_int.aestronglyMeasurable (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) x
      have hdom_ball : IntegrableOn (fun y ↦ L_ker2 * ε ^ (2 - (d : ℝ)) *
          |vlasovMacroscopicDensity d f r y| + ((d : ℝ) - 2) * c_pot *
            (‖x - y‖ ^ (2 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|)) (ball x ε) volume :=
        (hρ_int.norm.const_mul _).integrableOn.add (hball_eps.1.const_mul _)
      refine (norm_integral_le_of_norm_le hdom_ball
        (ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hker_self ε hε.1 _) (abs_nonneg _)
        · rw [abs_neg, TauCeti.newtonianKernel_def, abs_mul,
            abs_of_nonneg hd2_nn, abs_mul, abs_mul,
            abs_of_nonneg hc_pot_nn, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; ring_nf
          exact le_rfl
      · have hρ_abs1 : IntegrableOn (fun y ↦ L_ker2 * ε ^ (2 - (d : ℝ)) *
            |vlasovMacroscopicDensity d f r y|) (ball x ε) volume := by
          simpa only [Real.norm_eq_abs] using (hρ_int.norm.const_mul _).integrableOn
        rw [integral_add hρ_abs1 (hball_eps.1.const_mul _)]
        have hb1 := integral_ball_const_le hε.1
          (mul_nonneg hLk2_nn (Real.rpow_nonneg hε.1.le (2 - (d : ℝ)))) hρ_int
          (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) x
        have hb2 : ∫ y in ball x ε, ((d : ℝ) - 2) * c_pot *
            (‖x - y‖ ^ (2 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|) ≤
            ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2)) * ε ^ 2 := by
          rw [integral_const_mul]
          refine (mul_le_mul_of_nonneg_left hball_eps.2 (mul_nonneg (by linarith) hc_pot_nn)
            ).trans_eq ?_
          rw [show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.rpow_two]; dsimp [ω_d]; ring
        have hb1' : L_ker2 * ε ^ (2 - (d : ℝ)) * M_ρ0 * ω_d * ε ^ d =
            L_ker2 * M_ρ0 * ω_d * ε ^ 2 := by
          have : ε ^ (2 - (d : ℝ)) * ε ^ d = ε ^ 2 := by
            rw [← Real.rpow_natCast ε d, ← Real.rpow_add hε.1,
              show 2 - (d : ℝ) + d = 2 by ring, Real.rpow_two]
          linear_combination L_ker2 * M_ρ0 * ω_d * this
        have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
        have h1_step : (∫ y in ball x ε,
              L_ker2 * ε ^ (2 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|) +
            (∫ y in ball x ε, ((d : ℝ) - 2) * c_pot *
              (‖x - y‖ ^ (2 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|)) ≤
            (L_ker2 * M_ρ0 * ω_d + ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2))) * ε ^ 2 :=
          by linarith [hb1.trans_eq hb1', hb2]
        exact h1_step.trans (mul_le_mul_of_nonneg_left hε_sq (by positivity))
    have h2_diff : |(-2 * ∫ p : Ed(d) × Ed(d),
          (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2) -
        (2 * ∫ p : Ed(d) × Ed(d),
          ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2)| ≤
        2 * (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * M₁_sup * ε := by
      rw [show (-2 * ∫ p : Ed(d) × Ed(d),
            (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2) -
          (2 * ∫ p : Ed(d) × Ed(d),
            ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2) =
          -2 * ((∫ p : Ed(d) × Ed(d),
            (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2) +
            (∫ p : Ed(d) × Ed(d),
              ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2)) by ring,
        abs_mul, abs_neg, abs_two]
      obtain ⟨B_Er, _, hBEr⟩ := h.exists_norm_vlasovSelfField_le_on_compact
        (singleton_subset_iff.mpr hrI) isCompact_singleton
      have hf_meas := (h.continuous_slice hrI).measurable
      have hM1_int1 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - (r + α) • p.2‖ * f r p.1 p.2)
          volume := by simpa only [Real.rpow_one] using hM1_r_int
      have hint_2a : Integrable (fun p : Ed(d) × Ed(d) ↦
          (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2) volume := by
        have hH2_int_meas : Measurable (fun p : Ed(d) × Ed(d) ↦
            ∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) :=
          (StronglyMeasurable.integral_prod_right'
            ((hH2_meas.mul ((h.contDiff_density hrI).continuous.measurable.comp
              measurable_snd)).stronglyMeasurable)).measurable
        refine (hM1_int1.const_mul (L_ker1 * ε ^ (1 - (d : ℝ)) * M₀)).mono'
          (hH2_int_meas.mul hf_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg hrI _ _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg hrI _ _)
        dsimp only [M₀]
        rw [← Real.norm_eq_abs, ← h.integral_vlasovMacroscopicDensity_eq hrI,
          show L_ker1 * ε ^ (1 - (d : ℝ)) * (∫ x, vlasovMacroscopicDensity d f r x) *
            ‖p.1 - (r + α) • p.2‖ = (L_ker1 * ε ^ (1 - (d : ℝ)) * ‖p.1 - (r + α) • p.2‖) *
              ∫ x, vlasovMacroscopicDensity d f r x by ring,
          ← integral_const_mul]
        exact norm_integral_le_of_norm_le (hρ_int.const_mul _) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI y)]
          have hop := ((fderiv ℝ (smoothFarKernel d ε) (p.1 - y)).le_opNorm
            (p.1 - (r + α) • p.2)).trans
              (mul_le_mul_of_nonneg_right (hker_fd ε hε.1 _) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_right hop (h.density_nonneg hrI y))
      have hint_2b : Integrable (fun p : Ed(d) × Ed(d) ↦
          ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2) volume := by
        refine (hM1_int1.const_mul B_Er).mono'
          (((continuous_inner.measurable.comp ((measurable_fst.sub
            (measurable_snd.const_smul (r + α))).prodMk
              ((h.measurable_vlasovSelfField hrI).comp measurable_fst))).mul
              hf_meas).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg hrI _ _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg hrI _ _)
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [mul_comm B_Er]; exact mul_le_mul_of_nonneg_left
            (hBEr r (mem_singleton r) p.1) (norm_nonneg _))
      rw [← integral_add hint_2a hint_2b, ← Real.norm_eq_abs]
      have hpt_2 : ∀ p : Ed(d) × Ed(d),
          ‖(∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2 +
            ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2‖ ≤
          ((L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * ε) *
            (‖p.1 - (r + α) • p.2‖ * f r p.1 p.2) := fun p ↦ by
        rw [← add_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg hrI _ _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg hrI _ _)
        set w := p.1 - (r + α) • p.2
        have hK_int : Integrable (fun y : Ed(d) ↦
            vlasovMacroscopicDensity d f r y • newtonianForceKernel d (p.1 - y)) volume := by
          have hsp1 := integral_ball_rpow_le (s := 1 - (d : ℝ)) (by linarith) one_pos
            hρ_int.aestronglyMeasurable (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) p.1
          have hb : IntegrableOn (fun y : Ed(d) ↦
              vlasovMacroscopicDensity d f r y • newtonianForceKernel d (p.1 - y))
              (ball p.1 1) volume :=
            (hsp1.1.const_mul c_force).mono'
              ((hρ_int.aestronglyMeasurable.smul
                ((measurable_newtonianForceKernel d).comp
                  (measurable_const.sub measurable_id)).aestronglyMeasurable).restrict)
              (ae_of_all _ fun y ↦ by
                rw [norm_smul, norm_newtonianForceKernel (by omega), Real.norm_eq_abs]
                exact le_of_eq (by dsimp only [c_force]; ring))
          have hc : IntegrableOn (fun y : Ed(d) ↦
              vlasovMacroscopicDensity d f r y • newtonianForceKernel d (p.1 - y))
              (ball p.1 1)ᶜ volume :=
            (hρ_int.norm.const_mul c_force).integrableOn.mono'
              ((hρ_int.aestronglyMeasurable.smul
                ((measurable_newtonianForceKernel d).comp
                  (measurable_const.sub measurable_id)).aestronglyMeasurable).restrict)
              (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ by
                have hy1 : 1 ≤ ‖p.1 - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
                rw [norm_smul, norm_newtonianForceKernel (by omega), Real.norm_eq_abs,
                  mul_comm |vlasovMacroscopicDensity d f r y|, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
                  (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith))) hc_force_nn)
          rw [← integrableOn_univ, ← union_compl_self (ball p.1 1)]; exact hb.union hc
        have hinner_eq : ⟪w, vlasovSelfField d f r p.1⟫ =
            ∫ y : Ed(d), ⟪newtonianForceKernel d (p.1 - y), w⟫ *
              vlasovMacroscopicDensity d f r y := by
          rw [vlasovSelfField_apply, newtonianField_def]
          have hc := (innerSL ℝ w).integral_comp_comm hK_int
          simp only [innerSL_apply_apply] at hc
          refine hc.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
          dsimp only
          rw [inner_smul_right, real_inner_comm w, mul_comm]
        have hK_scal_int : Integrable (fun y : Ed(d) ↦
            ⟪newtonianForceKernel d (p.1 - y), w⟫ * vlasovMacroscopicDensity d f r y) volume := by
          have hc := (innerSL ℝ w).integrable_comp hK_int
          exact hc.congr (ae_of_all _ fun y ↦ by
            simp [real_inner_comm w, mul_comm])
        have hH2_int : Integrable (fun y : Ed(d) ↦ H2 p y *
            vlasovMacroscopicDensity d f r y) volume :=
          (hρ_int.const_mul (L_ker1 * ε ^ (1 - (d : ℝ)) * ‖w‖)).mono'
            ((hH2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
              hρ_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg hrI y)]
              have hop := ((fderiv ℝ (smoothFarKernel d ε) (p.1 - y)).le_opNorm w).trans
                (mul_le_mul_of_nonneg_right (hker_fd ε hε.1 _) (norm_nonneg w))
              exact mul_le_mul_of_nonneg_right hop (h.density_nonneg hrI y))
        rw [hinner_eq, ← integral_add hH2_int hK_scal_int, ← Real.norm_eq_abs]
        have hsupp : ∀ y ∉ ball p.1 ε, H2 p y * vlasovMacroscopicDensity d f r y +
            ⟪newtonianForceKernel d (p.1 - y), w⟫ * vlasovMacroscopicDensity d f r y = 0 :=
          fun y hy ↦ by
            have hy' : ε ≤ ‖p.1 - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
            dsimp only [H2, w]
            rw [fderiv_smoothFarKernel_of_le_norm hd hε.1 hy']; ring
        have hsum2_int : Integrable (fun y ↦ H2 p y * vlasovMacroscopicDensity d f r y +
            ⟪newtonianForceKernel d (p.1 - y), w⟫ * vlasovMacroscopicDensity d f r y) volume :=
          hH2_int.add hK_scal_int
        rw [← integral_add_compl (s := ball p.1 ε) measurableSet_ball hsum2_int,
          setIntegral_eq_zero_of_forall_eq_zero (t := (ball p.1 ε)ᶜ) hsupp, add_zero]
        have hball_eps := integral_ball_rpow_le (s := 1 - (d : ℝ)) (by linarith) hε.1
          hρ_int.aestronglyMeasurable (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) p.1
        have hdom_ball : IntegrableOn (fun y ↦
            ‖w‖ * (L_ker1 * ε ^ (1 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y| +
              c_force * (‖p.1 - y‖ ^ (1 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|)))
            (ball p.1 ε) volume :=
          ((hρ_int.norm.const_mul _).integrableOn.add (hball_eps.1.const_mul _)).const_mul ‖w‖
        refine (norm_integral_le_of_norm_le hdom_ball
          (ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦ ?_)).trans ?_
        · rw [Real.norm_eq_abs, ← add_mul, abs_mul]
          have ha : |H2 p y + ⟪newtonianForceKernel d (p.1 - y), w⟫| ≤
              ‖w‖ * (L_ker1 * ε ^ (1 - (d : ℝ)) + c_force * ‖p.1 - y‖ ^ (1 - (d : ℝ))) := by
            refine (abs_add_le _ _).trans ?_
            have h1 := ((fderiv ℝ (smoothFarKernel d ε) (p.1 - y)).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right (hker_fd ε hε.1 _) (norm_nonneg w))
            rw [Real.norm_eq_abs] at h1
            have h2 : |⟪newtonianForceKernel d (p.1 - y), w⟫| ≤
                c_force * ‖p.1 - y‖ ^ (1 - (d : ℝ)) * ‖w‖ :=
              (abs_real_inner_le_norm (newtonianForceKernel d (p.1 - y)) w).trans_eq
                (by rw [norm_newtonianForceKernel (by omega)])
            dsimp only [H2]; linarith
          exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (by ring)
        · have hρ_abs2 : IntegrableOn (fun y ↦ L_ker1 * ε ^ (1 - (d : ℝ)) *
              |vlasovMacroscopicDensity d f r y|) (ball p.1 ε) volume := by
            simpa only [Real.norm_eq_abs] using (hρ_int.norm.const_mul _).integrableOn
          rw [integral_const_mul, integral_add hρ_abs2 (hball_eps.1.const_mul _)]
          have hb1 := integral_ball_const_le hε.1
            (mul_nonneg hLk1_nn (Real.rpow_nonneg hε.1.le (1 - (d : ℝ)))) hρ_int
            (fun y ↦ (hM_ρ r hr y).trans (le_max_left M_ρ 0)) p.1
          have hb1' : L_ker1 * ε ^ (1 - (d : ℝ)) * M_ρ0 * ω_d * ε ^ d =
              L_ker1 * M_ρ0 * ω_d * ε := by
            have : ε ^ (1 - (d : ℝ)) * ε ^ d = ε := by
              rw [← Real.rpow_natCast ε d, ← Real.rpow_add hε.1,
                show 1 - (d : ℝ) + d = 1 by ring, Real.rpow_one]
            linear_combination L_ker1 * M_ρ0 * ω_d * this
          have hb2 : ∫ y in ball p.1 ε, c_force *
              (‖p.1 - y‖ ^ (1 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|) ≤
              c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1)) * ε := by
            rw [integral_const_mul]
            refine (mul_le_mul_of_nonneg_left hball_eps.2 hc_force_nn).trans_eq ?_
            rw [show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]; dsimp [ω_d]; ring
          have hsum_le : (∫ y in ball p.1 ε, L_ker1 * ε ^ (1 - (d : ℝ)) *
              |vlasovMacroscopicDensity d f r y|) + (∫ y in ball p.1 ε, c_force *
              (‖p.1 - y‖ ^ (1 - (d : ℝ)) * |vlasovMacroscopicDensity d f r y|)) ≤
              (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * ε := by
            linarith [hb1.trans_eq hb1', hb2]
          exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg w)).trans_eq (by ring)
      have hint_bound := (norm_integral_le_of_norm_le (hM1_int1.const_mul _)
        (ae_of_all _ hpt_2)).trans_eq (integral_const_mul _ _)
      have hcoeff_nn : 0 ≤ (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * ε :=
        mul_nonneg (add_nonneg (by positivity) (by positivity)) hε.1.le
      calc 2 * ‖∫ p : Ed(d) × Ed(d), (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) *
            f r p.1 p.2 + ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2‖
          ≤ 2 * ((L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * ε * M₁_sup) :=
            mul_le_mul_of_nonneg_left (hint_bound.trans (mul_le_mul_of_nonneg_left hM1_r hcoeff_nn))
              zero_le_two
        _ = 2 * (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * M₁_sup * ε := by
            ring
    have hcomb : |(r + α) * (g_approx' ε r - g' r)| ≤
        ((L_ker2 * M_ρ0 * ω_d + ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2))) * M₀ +
          2 * (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * M₁_sup) * ε := by
      have hid : (r + α) * (g_approx' ε r - g' r) =
          ((∫ x : Ed(d), (∫ y : Ed(d), H1 x y * vlasovMacroscopicDensity d f r y) *
            vlasovMacroscopicDensity d f r x) - (-((d : ℝ) - 2) * g r)) +
          ((-2 * ∫ p : Ed(d) × Ed(d),
            (∫ y : Ed(d), H2 p y * vlasovMacroscopicDensity d f r y) * f r p.1 p.2) -
            (2 * ∫ p : Ed(d) × Ed(d),
              ⟪p.1 - (r + α) • p.2, vlasovSelfField d f r p.1⟫ * f r p.1 p.2)) := by
        dsimp only [g']
        rw [mul_sub, hscaled_eq, ← mul_assoc, mul_inv_cancel₀ (hrα_ne r hr), one_mul]; ring
      rw [hid]
      exact (abs_add_le _ _).trans (by linarith [h1_diff, h2_diff])
    rw [abs_mul] at hcomb
    have hinv : |r + α|⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos (hrα_ge r hr)
    calc |g_approx' ε r - g' r|
        = |r + α|⁻¹ * (|r + α| * |g_approx' ε r - g' r|) := by
          rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (hrα_ne r hr)), one_mul]
      _ ≤ c₀⁻¹ * (((L_ker2 * M_ρ0 * ω_d +
            ((d : ℝ) - 2) * c_pot * (M_ρ0 * ((d : ℝ) * ω_d / 2))) * M₀ +
          2 * (L_ker1 * M_ρ0 * ω_d + c_force * (M_ρ0 * ((d : ℝ) * ω_d / 1))) * M₁_sup) * ε) :=
          mul_le_mul hinv hcomb (by positivity) (inv_nonneg.mpr hc₀_pos.le)
      _ = C₁ * ε := by dsimp [C₁]; ring
  exact hasDerivWithinAt_of_approx_hasDerivWithinAt htK hK_conv hK_nhds
    (by dsimp [C₀]; positivity) (by dsimp [C₁]; positivity)
    hdiff_approx hcont_approx' herr₀ herr₁

/-- **Unconditional Illner–Rein virial identity** (`\label{thm:pde-illner-rein-virial}`):
for $d \ge 3$, any classical Vlasov–Poisson solution $f$ on convex $I$ ($0 \in I$) with finite
initial second translated moment $M_2(0) < \infty$ satisfies
$\frac{d}{dt}\big|_I [M_2(t) + (t + \alpha)^2\int \|E(t)\|^2] = (4 - d)(t + \alpha)\int \|E(t)\|^2$
at every $t \in I$, without any auxiliary velocity-moment or current-integrability hypotheses. -/
theorem hasDerivWithinAt_illnerRein (h : IsClassicalVlasovPoissonOn d f I) (hd : 3 ≤ d)
    {α t : ℝ} (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ 2 * f 0 p.1 p.2) volume)
    (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s ↦ translatedMoment d (s + α) 2 (f s) +
        (s + α) ^ 2 * ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2)
      ((4 - (d : ℝ)) * (t + α) * ∫ x : Ed(d), ‖vlasovSelfField d f t x‖ ^ 2) I t := by
  have hM0_rpow : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ (2 : ℝ) * f 0 p.1 p.2)
      volume := hM0.congr (ae_of_all _ fun p ↦ by dsimp only; rw [Real.rpow_two])
  have hm2 := h.hasDerivWithinAt_translatedMoment_of_init le_rfl le_rfl hM0_rpow ht
  simp only [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, one_mul] at hm2
  by_cases htα : t + α = 0
  · have hE0 : HasDerivWithinAt
        (fun s ↦ (s + α) ^ 2 * ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2) 0 I t := by
      obtain ⟨K, hKI, _, hK_comp, _, hK_nhds⟩ := exists_compact_convex_nhdsWithin h.convex ht
      obtain ⟨B_E2, hBE2_nn, hBE2⟩ := h.exists_fieldEnergy_le_on_compact hd hKI hK_comp
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro δ hδ
      set η : ℝ := δ / (B_E2 + 1)
      have hη_pos : 0 < η := div_pos hδ (by linarith)
      have hU : (K ∩ ball t η) ∩ (I \ {t}) ∈ 𝓝[I \ {t}] t := Filter.inter_mem
        (nhdsWithin_mono t sdiff_subset (Filter.inter_mem hK_nhds
          (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hη_pos)))) self_mem_nhdsWithin
      filter_upwards [hU] with s hs
      have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs.2.2
      have hsa : s + α = s - t := by linarith
      rw [Real.dist_eq, sub_zero, slope_def_field, htα, zero_pow two_ne_zero, zero_mul, sub_zero,
        hsa, sq, mul_assoc, mul_div_cancel_left₀ _ hst_ne, abs_mul,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hst_lt : |s - t| < η := by simpa [Real.dist_eq] using mem_ball.mp hs.1.2
      calc |s - t| * ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2
          ≤ |s - t| * B_E2 := mul_le_mul_of_nonneg_left (hBE2 s hs.1.1) (abs_nonneg _)
        _ ≤ |s - t| * (B_E2 + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < η * (B_E2 + 1) := mul_lt_mul_of_pos_right hst_lt (by linarith)
        _ = δ := by dsimp [η]; field_simp [show (B_E2 + 1 : ℝ) ≠ 0 by linarith]
    exact (hm2.add hE0).congr_deriv (by simp [htα])
  · have hE := h.hasDerivWithinAt_fieldEnergy_away_zero hd hM0_rpow ht htα
    have ht2 : HasDerivWithinAt (fun s : ℝ ↦ (s + α) ^ 2) (2 * (t + α)) I t :=
      (((hasDerivWithinAt_id t I).add_const α).pow 2).congr_deriv (by simp)
    exact (hm2.add (ht2.mul hE)).congr_deriv (by field_simp [htα]; ring)

/-- **Dispersive monotonicity of the Illner–Rein functional**
(`\label{prop:pde-illner-rein-dispersive-pseudoconformal}`): for $d \ge 4$,
$I \subseteq [0, \infty)$, and $\alpha \ge 0$,
$M_2(t) + (t + \alpha)^2\int \|E(t)\|^2 \le M_2(0) + \alpha^2\int \|E(0)\|^2$ for every
$t \in I$. -/
theorem illnerRein_energy_and_moment_bound (h : IsClassicalVlasovPoissonOn d f I) (hd : 4 ≤ d)
    {α t : ℝ} (hα : 0 ≤ α) (hI_nn : I ⊆ Ici 0)
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ 2 * f 0 p.1 p.2) volume)
    (ht : t ∈ I) :
    let E₂₀ := translatedMoment d α 2 (f 0) + α ^ 2 * ∫ x : Ed(d), ‖vlasovSelfField d f 0 x‖ ^ 2
    translatedMoment d (t + α) 2 (f t) +
        (t + α) ^ 2 * ∫ x : Ed(d), ‖vlasovSelfField d f t x‖ ^ 2 ≤ E₂₀ ∧
      translatedMoment d (t + α) 2 (f t) ≤ E₂₀ ∧
      (0 < t + α → (∫ x : Ed(d), ‖vlasovSelfField d f t x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        Real.sqrt E₂₀ * (t + α)⁻¹) := by
  intro E₂₀
  let Φ : ℝ → ℝ := fun s ↦
    translatedMoment d (s + α) 2 (f s) + (s + α) ^ 2 * ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2
  have hΦ_le : Φ t ≤ Φ 0 := by
    rcases (hI_nn ht).eq_or_lt with rfl | ht_pos
    · exact le_rfl
    have hIcc : Icc 0 t ⊆ I := h.convex.ordConnected.out h.zero_mem ht
    have hderiv : ∀ s ∈ I, HasDerivWithinAt Φ
        ((4 - (d : ℝ)) * (s + α) * ∫ x : Ed(d), ‖vlasovSelfField d f s x‖ ^ 2) I s :=
      fun s hs ↦ h.hasDerivWithinAt_illnerRein (by omega) hM0 hs
    exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hderiv s (hIcc hs)).continuousWithinAt.mono hIcc)
      (fun s hs ↦ (hderiv s (hIcc (interior_subset hs))).mono (interior_subset.trans hIcc))
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith)
        (by have := (interior_subset hs).1; linarith)) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.le
  set E_t := ∫ x : Ed(d), ‖vlasovSelfField d f t x‖ ^ 2
  have hE_nn : 0 ≤ E_t := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_nn : 0 ≤ translatedMoment d (t + α) 2 (f t) := translatedMoment_nonneg (h.nonneg ht)
  have hE₂₀_nn : 0 ≤ E₂₀ := add_nonneg (translatedMoment_nonneg h.init_nonneg)
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hmain : translatedMoment d (t + α) 2 (f t) + (t + α) ^ 2 * E_t ≤ E₂₀ := by
    simpa only [Φ, E₂₀, E_t, zero_add] using hΦ_le
  refine ⟨hmain, by nlinarith [sq_nonneg (t + α)], fun htα ↦ ?_⟩
  have hsq : (t + α) ^ 2 * E_t ≤ E₂₀ := by linarith
  have hdiv : E_t ≤ E₂₀ / (t + α) ^ 2 := (le_div_iff₀' (sq_pos_of_pos htα)).mpr hsq
  calc E_t ^ (1 / 2 : ℝ) = Real.sqrt E_t := (Real.sqrt_eq_rpow _).symm
    _ ≤ Real.sqrt (E₂₀ / (t + α) ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = Real.sqrt E₂₀ * (t + α)⁻¹ := by
        rw [Real.sqrt_div hE₂₀_nn, Real.sqrt_sq htα.le, div_eq_mul_inv]

/-- **Exact $d = 4$ pseudoconformal conservation law**
(`\label{prop:pde-illner-rein-dispersive-pseudoconformal}`): in dimension $d = 4$,
$M_2(t) + (t + \alpha)^2\int \|E(t)\|^2 = M_2(0) + \alpha^2\int \|E(0)\|^2$ for every $t \in I$ and
every $\alpha \in \mathbb{R}$. -/
theorem illnerRein_pseudoconformal_eq_four {f : ℝ → Ed(4) → Ed(4) → ℝ}
    (h : IsClassicalVlasovPoissonOn 4 f I) {α t : ℝ}
    (hM0 : Integrable (fun p : Ed(4) × Ed(4) ↦ ‖p.1 - α • p.2‖ ^ 2 * f 0 p.1 p.2) volume)
    (ht : t ∈ I) :
    translatedMoment 4 (t + α) 2 (f t) +
        (t + α) ^ 2 * ∫ x : Ed(4), ‖vlasovSelfField 4 f t x‖ ^ 2 =
      translatedMoment 4 α 2 (f 0) + α ^ 2 * ∫ x : Ed(4), ‖vlasovSelfField 4 f 0 x‖ ^ 2 := by
  let Φ : ℝ → ℝ := fun s ↦
    translatedMoment 4 (s + α) 2 (f s) + (s + α) ^ 2 * ∫ x : Ed(4), ‖vlasovSelfField 4 f s x‖ ^ 2
  have hlip := h.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Φ) (f' := fun _ ↦ (0 : ℝ))
    (C := 0) (fun s hs ↦ (h.hasDerivWithinAt_illnerRein (by norm_num) hM0 hs).congr_deriv
      (by norm_num)) (fun _ _ ↦ by simp) h.zero_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip; simpa [Φ] using hlip

end PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn
