/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Stationary Gaussian Maxwellians

Proof under standard Lean axioms that the standard Gaussian Maxwellian $M(v) = \exp(-\|v\|^2)$ on
$\mathbb{R}^3$ (`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`) has vanishing weak
collision pairing $\langle Q_{B_{\gamma, b}}(M, M), \varphi\rangle = 0$ for every
$\varphi \in C^1_b(\mathbb{R}^3)$ and every non-cutoff (hence also every cutoff) hard-potential
kernel $(\gamma, b)$, and therefore defines a global stationary weak solution in both the cutoff
energy-preserving class and the non-cutoff conservative weak-solution class
(`\label{thm:hb-maxwellian-stationary}`).

## Main results

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionForm_gaussianMaxwellian_eq_zero`:
  $\langle Q_{B_{\gamma, b}}(M, M), \varphi\rangle = 0$ for every non-cutoff hard-potential kernel
  $(\gamma, b)$ and every $\varphi \in C^1_b(\mathbb{R}^3)$
  (`\label{thm:hb-maxwellian-stationary}`(i)).
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isWeakHomogBoltzmannSol_gaussianMaxwellian`:
  stationary weak-solution property for any non-cutoff hard-potential kernel
  (`\label{thm:hb-maxwellian-stationary}`(ii)).
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isEnergyPreservingCutoffSol_gaussianMaxwellian`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isEnergyPreservingHardSphereSol_gaussianMaxwellian`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isConservativeNonCutoffSol_gaussianMaxwellian`:
  global stationary equilibrium witnesses in all conservative cutoff and non-cutoff solution
  classes (`\label{thm:hb-maxwellian-stationary}`(ii)).

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* C. Mouhot, *Rate of Convergence to Equilibrium for the Spatially Homogeneous Boltzmann Equation
  with Hard Potentials*, Comm. Math. Phys. 261 (2006), no. 3, 629–672 (published online 2005),
  `doi:10.1007/s00220-005-1455-x`.
* G. Toscani and C. Villani, *Sharp Entropy Dissipation Bounds and Explicit Rate of Trend to
  Equilibrium for the Spatially Homogeneous Boltzmann Equation*, Comm. Math. Phys. 203 (1999),
  no. 3, 667–706, `doi:10.1007/s002200050631`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Center-of-mass homeomorphism and triple-integrand integrability -/

private def cmHomeomorph : (VelSpace3 × VelSpace3) ≃ₜ (VelSpace3 × VelSpace3) where
  toFun p := (p.1 + (2 : ℝ)⁻¹ • p.2, p.1 - (2 : ℝ)⁻¹ • p.2)
  invFun q := ((2 : ℝ)⁻¹ • (q.1 + q.2), q.1 - q.2)
  left_inv p := Prod.ext (by dsimp; module) (by dsimp; module)
  right_inv q := Prod.ext (by dsimp; module) (by dsimp; module)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_cmHomeomorph :
    MeasurePreserving cmHomeomorph (volume.prod volume) (volume.prod volume) := by
  have h_shear : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1, p.2 + (2 : ℝ)⁻¹ • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun w ↦
        (measurePreserving_add_right volume ((2 : ℝ)⁻¹ • w)).map_eq)
  have h_step1 : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1 + (2 : ℝ)⁻¹ • p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_swap.comp h_shear).comp Measure.measurePreserving_swap
  have h_step2 : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦ by
        have hmp := (measurePreserving_add_left volume v).comp
          (Measure.measurePreserving_neg volume)
        convert hmp.map_eq using 2
        funext w
        exact sub_eq_add_neg v w)
  convert h_step2.comp h_step1 using 1
  ext p : 1
  exact Prod.ext rfl (by dsimp [cmHomeomorph]; module)

private def maxwellianTripleIntegrand (γ : ℝ) (b : ℝ → ℝ) (φ : VelSpace3 → ℝ)
    (p : VelSpace3 × VelSpace3) (σ : Metric.sphere (0 : VelSpace3) 1) : ℝ :=
  sigmaFactorizedKernel γ b ‖p.1 - p.2‖ ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
    (φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1) *
    gaussianMaxwellian p.1 * gaussianMaxwellian p.2

private lemma measurable_relVelDir_uncurry :
    Measurable (fun p : VelSpace3 × VelSpace3 ↦ relVelDir p.1 p.2) := by
  simp only [relVelDir_def]
  fun_prop

private lemma measurable_maxwellianTripleIntegrand (γ : ℝ) {b : ℝ → ℝ} (hb : Measurable b)
    {φ : VelSpace3 → ℝ} (hφ : Continuous φ) :
    Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      maxwellianTripleIntegrand γ b φ z.1 z.2) := by
  have _h_r : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ) :=
    (by fun_prop : Continuous
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ ‖z.1.1 - z.1.2‖))
      |>.measurable.pow_const γ
  have h_dir : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      relVelDir z.1.1 z.1.2) :=
    measurable_relVelDir_uncurry.comp measurable_fst
  have h_g : Continuous gaussianMaxwellian := continuous_gaussianMaxwellian
  unfold maxwellianTripleIntegrand
  simp only [sigmaFactorizedKernel_def, sigmaPostVel_def]
  fun_prop

private lemma ae_inner_mem_Ioo_toSphere {n : VelSpace3} (hn : ‖n‖ = 1) :
    ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1 ∂(volume : Measure VelSpace3).toSphere,
      ⟪n, (σ : VelSpace3)⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have h_meas : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have h_map := map_inner_toSphere_velSpace3 hn
  have h_compl : ((volume : Measure VelSpace3).toSphere)
      ((fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ⟪n, (σ : VelSpace3)⟫) ⁻¹'
        (Ioo (-1 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply h_meas measurableSet_Ioo.compl, h_map]
    simp [Measure.restrict_apply measurableSet_Ioo.compl]
  exact ae_iff.mpr h_compl

private lemma rpow_one_add_le_two_mul_velPolyWeight_two {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (v vStar : VelSpace3) :
    ‖v - vStar‖ ^ (1 + γ) ≤ 2 * velPolyWeight 2 v * velPolyWeight 2 vStar := by
  set r : ℝ := ‖v - vStar‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr_pow : r ^ (1 + γ) ≤ 1 + r ^ 2 := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have h1 : r ^ (1 + γ) ≤ 1 := Real.rpow_le_one hr0 hr1 (by linarith)
      nlinarith [sq_nonneg r]
    · have h2 : r ^ (1 + γ) ≤ r ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
      rw [Real.rpow_two] at h2
      linarith
  have hr_sub : r ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
  have hr_sq : r ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖vStar‖ ^ 2 := by
    have h1 : r ^ 2 ≤ (‖v‖ + ‖vStar‖) ^ 2 := pow_le_pow_left₀ hr0 hr_sub 2
    nlinarith [sq_nonneg (‖v‖ - ‖vStar‖)]
  rw [velPolyWeight_two, velPolyWeight_two]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖vStar‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖vStar‖)]

private lemma integrable_maxwellianTripleIntegrand_slice {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ v, ‖fderiv ℝ φ v‖ ≤ L) (p : VelSpace3 × VelSpace3) :
    Integrable (fun σ ↦ maxwellianTripleIntegrand γ b φ p σ) (volume : Measure VelSpace3).toSphere ∧
      ∫ σ, ‖maxwellianTripleIntegrand γ b φ p σ‖ ∂(volume : Measure VelSpace3).toSphere ≤
        L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
          (2 * (gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
            (gaussianMaxwellian p.2 * velPolyWeight 2 p.2)) := by
  rw [isNonCutoffHardPotentialKernel_iff] at hb
  obtain ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int⟩ := hb
  have h_int_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
    exact mul_nonneg (mul_nonneg hθ.1.le (hb_nn _ hcos))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  by_cases hp : p.1 = p.2
  · have h_zero : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
        maxwellianTripleIntegrand γ b φ p σ = 0 := fun σ ↦ by
      simp [maxwellianTripleIntegrand, hp, sigmaFactorizedKernel_def, Real.zero_rpow hγ0.ne']
    refine ⟨(integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun σ ↦ (h_zero σ).symm), ?_⟩
    simp only [h_zero, norm_zero, integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL0 Real.pi_pos.le) h_int_nn)
      (mul_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (gaussianMaxwellian_nonneg p.1) (velPolyWeight_nonneg 2 p.1)))
        (mul_nonneg (gaussianMaxwellian_nonneg p.2) (velPolyWeight_nonneg 2 p.2)))
  · set n : VelSpace3 := relVelDir p.1 p.2
    have hn : ‖n‖ = 1 := norm_relVelDir hp
    set g : ℝ → ℝ := fun u ↦ Real.arccos u * b u
    have hg_meas : Measurable g := Real.continuous_arccos.measurable.mul hb_meas
    have hg_int : IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume :=
      hb_int.congr_fun (fun θ hθ ↦ by
        dsimp only [g]
        rw [Real.arccos_cos hθ.1.le hθ.2.le]) measurableSet_Ioo
    obtain ⟨hz_int, hz_eq⟩ := integrable_and_integral_toSphere_zonal hn hg_meas hg_int
    have hz_eq' : ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
        ∂(volume : Measure VelSpace3).toSphere =
        2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ := by
      rw [hz_eq, intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      dsimp only [g]
      rw [Real.arccos_cos hθ.1.le hθ.2.le]
    set C_p : ℝ := (L / 2) * ‖p.1 - p.2‖ ^ (1 + γ) *
      gaussianMaxwellian p.1 * gaussianMaxwellian p.2
    have _hCp_nn : 0 ≤ C_p :=
      mul_nonneg (mul_nonneg
        (mul_nonneg (div_nonneg hL0 zero_le_two) (Real.rpow_nonneg (norm_nonneg _) _))
        (gaussianMaxwellian_nonneg p.1)) (gaussianMaxwellian_nonneg p.2)
    have h_meas_slice : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        maxwellianTripleIntegrand γ b φ p σ) := by
      have h_phi_c : Continuous φ := hφ.1.continuous
      unfold maxwellianTripleIntegrand
      simp only [sigmaFactorizedKernel_def, sigmaPostVel_def]
      fun_prop
    have h_bound_ae : ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1
        ∂(volume : Measure VelSpace3).toSphere,
        ‖maxwellianTripleIntegrand γ b φ p σ‖ ≤ C_p * g ⟪n, (σ : VelSpace3)⟫ := by
      filter_upwards [ae_inner_mem_Ioo_toSphere hn] with σ hσ_in
      have hσ_norm : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
      have hb_pos : 0 ≤ b ⟪n, (σ : VelSpace3)⟫ := hb_nn _ hσ_in
      have _harc_nn : 0 ≤ Real.arccos ⟪n, (σ : VelSpace3)⟫ := Real.arccos_nonneg _
      have hr_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have h_lip : |φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1| ≤
          L * ((‖p.1 - p.2‖ / 2) * Real.arccos ⟪n, (σ : VelSpace3)⟫) :=
        (hφ.lipschitz_of_fderiv_bound hL _ _).trans
          (mul_le_mul_of_nonneg_left (norm_sigmaPostVel_sub_left_le p.1 p.2 hσ_norm) hL0)
      rw [Real.norm_eq_abs]
      dsimp only [maxwellianTripleIntegrand, n, g, C_p]
      rw [sigmaFactorizedKernel_def, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le γ) hb_pos),
        abs_of_pos (gaussianMaxwellian_pos p.1), abs_of_pos (gaussianMaxwellian_pos p.2)]
      calc
        ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
            |φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1| *
            gaussianMaxwellian p.1 * gaussianMaxwellian p.2
          ≤ ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
              (L * ((‖p.1 - p.2‖ / 2) * Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫)) *
              gaussianMaxwellian p.1 * gaussianMaxwellian p.2 := by
            have hm1 := gaussianMaxwellian_nonneg p.1
            have hm2 := gaussianMaxwellian_nonneg p.2
            gcongr
        _ = (L / 2) * (‖p.1 - p.2‖ ^ (1 : ℝ) * ‖p.1 - p.2‖ ^ γ) *
              gaussianMaxwellian p.1 * gaussianMaxwellian p.2 *
              (Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
                b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫) := by
            rw [Real.rpow_one]
            ring
        _ = (L / 2) * ‖p.1 - p.2‖ ^ (1 + γ) *
              gaussianMaxwellian p.1 * gaussianMaxwellian p.2 *
              (Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
                b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫) := by
            rw [← Real.rpow_add hr_pos]
    have h_dom : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ C_p * g ⟪n, (σ : VelSpace3)⟫)
        (volume : Measure VelSpace3).toSphere := hz_int.const_mul C_p
    have h_slice_int : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        maxwellianTripleIntegrand γ b φ p σ) (volume : Measure VelSpace3).toSphere :=
      h_dom.mono' h_meas_slice.aestronglyMeasurable h_bound_ae
    refine ⟨h_slice_int, ?_⟩
    calc
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          ‖maxwellianTripleIntegrand γ b φ p σ‖ ∂(volume : Measure VelSpace3).toSphere
        ≤ ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            C_p * g ⟪n, (σ : VelSpace3)⟫ ∂(volume : Measure VelSpace3).toSphere :=
          integral_mono_ae h_slice_int.norm h_dom h_bound_ae
      _ = C_p * (2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) := by
          rw [integral_const_mul, hz_eq']
      _ = L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
            (‖p.1 - p.2‖ ^ (1 + γ) * gaussianMaxwellian p.1 * gaussianMaxwellian p.2) := by
          dsimp only [C_p]
          ring
      _ ≤ L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
            (2 * (gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
              (gaussianMaxwellian p.2 * velPolyWeight 2 p.2)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg hL0 Real.pi_pos.le) h_int_nn)
          calc
            ‖p.1 - p.2‖ ^ (1 + γ) * gaussianMaxwellian p.1 * gaussianMaxwellian p.2
              ≤ (2 * velPolyWeight 2 p.1 * velPolyWeight 2 p.2) *
                  gaussianMaxwellian p.1 * gaussianMaxwellian p.2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (rpow_one_add_le_two_mul_velPolyWeight_two hγ0 hγ1 p.1 p.2)
                    (gaussianMaxwellian_nonneg p.1))
                  (gaussianMaxwellian_nonneg p.2)
            _ = 2 * (gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
                  (gaussianMaxwellian p.2 * velPolyWeight 2 p.2) := by ring

private lemma integrable_maxwellianTripleIntegrand {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      maxwellianTripleIntegrand γ b φ z.1 z.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  have h_meas := measurable_maxwellianTripleIntegrand γ hb.2.2.1 hφ.1.continuous
  rw [integrable_prod_iff h_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun p ↦
    (integrable_maxwellianTripleIntegrand_slice hb hφ hL0 hL p).1, ?_⟩
  have h_m2 : Integrable (fun v : VelSpace3 ↦ gaussianMaxwellian v * velPolyWeight 2 v) :=
    (memWeightedVelL1_iff 2 gaussianMaxwellian).mp (memWeightedVelL1_gaussianMaxwellian 2)
  have h_prod : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      (gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
        (gaussianMaxwellian p.2 * velPolyWeight 2 p.2)) (volume.prod volume) :=
    h_m2.mul_prod h_m2
  set K : ℝ := 2 * (L * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ)
  have h_dom : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      K * ((gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
        (gaussianMaxwellian p.2 * velPolyWeight 2 p.2))) (volume.prod volume) :=
    h_prod.const_mul K
  refine h_dom.mono' h_meas.aestronglyMeasurable.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_nn : 0 ≤ ∫ σ, ‖maxwellianTripleIntegrand γ b φ p σ‖
      ∂(volume : Measure VelSpace3).toSphere :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  calc
    ∫ σ, ‖maxwellianTripleIntegrand γ b φ p σ‖ ∂(volume : Measure VelSpace3).toSphere
      ≤ L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
          (2 * (gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
            (gaussianMaxwellian p.2 * velPolyWeight 2 p.2)) :=
        (integrable_maxwellianTripleIntegrand_slice hb hφ hL0 hL p).2
    _ = K * ((gaussianMaxwellian p.1 * velPolyWeight 2 p.1) *
          (gaussianMaxwellian p.2 * velPolyWeight 2 p.2)) := by
        dsimp only [K]
        ring

/-! ### 2. Spherical antisymmetry and vanishing of the Maxwellian collision form -/

private lemma maxwellianTripleIntegrand_cm_polar_antisymm (γ : ℝ) (b : ℝ → ℝ)
    (φ : VelSpace3 → ℝ) (vc : VelSpace3) {r : ℝ} (hr : 0 < r)
    (n σ : Metric.sphere (0 : VelSpace3) 1) :
    maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (σ : VelSpace3))) n =
      -maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (n : VelSpace3))) σ := by
  have hn1 : ‖(n : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere n
  have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
  set p_n : VelSpace3 × VelSpace3 := cmHomeomorph (vc, r • (n : VelSpace3))
  set p_σ : VelSpace3 × VelSpace3 := cmHomeomorph (vc, r • (σ : VelSpace3))
  have h_diff_n : p_n.1 - p_n.2 = r • (n : VelSpace3) := by
    dsimp [p_n, cmHomeomorph]
    module
  have h_diff_σ : p_σ.1 - p_σ.2 = r • (σ : VelSpace3) := by
    dsimp [p_σ, cmHomeomorph]
    module
  have h_norm_n : ‖p_n.1 - p_n.2‖ = r := by
    rw [h_diff_n, norm_smul, Real.norm_of_nonneg hr.le, hn1, mul_one]
  have h_norm_σ : ‖p_σ.1 - p_σ.2‖ = r := by
    rw [h_diff_σ, norm_smul, Real.norm_of_nonneg hr.le, hσ1, mul_one]
  have h_dir_n : relVelDir p_n.1 p_n.2 = (n : VelSpace3) := by
    rw [relVelDir_def, h_norm_n, h_diff_n, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h_dir_σ : relVelDir p_σ.1 p_σ.2 = (σ : VelSpace3) := by
    rw [relVelDir_def, h_norm_σ, h_diff_σ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h_post_n : sigmaPostVel p_n.1 p_n.2 (σ : VelSpace3) = p_σ.1 := by
    rw [sigmaPostVel_def, h_norm_n]
    dsimp [p_n, p_σ, cmHomeomorph]
    rw [div_eq_inv_mul, ← smul_smul]
    module
  have h_post_σ : sigmaPostVel p_σ.1 p_σ.2 (n : VelSpace3) = p_n.1 := by
    rw [sigmaPostVel_def, h_norm_σ]
    dsimp [p_n, p_σ, cmHomeomorph]
    rw [div_eq_inv_mul, ← smul_smul]
    module
  have h_postStar_n : sigmaPostVelStar p_n.1 p_n.2 (σ : VelSpace3) = p_σ.2 := by
    rw [sigmaPostVelStar_def, h_norm_n]
    dsimp [p_n, p_σ, cmHomeomorph]
    rw [div_eq_inv_mul, ← smul_smul]
    module
  have h_maxw : gaussianMaxwellian p_σ.1 * gaussianMaxwellian p_σ.2 =
      gaussianMaxwellian p_n.1 * gaussianMaxwellian p_n.2 := by
    have h_en := norm_sigmaPostVel_sq_add_sq_unit p_n.1 p_n.2 hσ1
    rw [h_post_n, h_postStar_n] at h_en
    simp only [gaussianMaxwellian_def, ← Real.exp_add]
    congr 1
    linarith
  dsimp only [maxwellianTripleIntegrand]
  rw [sigmaFactorizedKernel_def, sigmaFactorizedKernel_def, h_norm_n, h_norm_σ, h_dir_n, h_dir_σ,
    h_post_n, h_post_σ, real_inner_comm (n : VelSpace3) (σ : VelSpace3),
    mul_assoc _ (gaussianMaxwellian p_σ.1) (gaussianMaxwellian p_σ.2), h_maxw,
    mul_assoc _ (gaussianMaxwellian p_n.1) (gaussianMaxwellian p_n.2)]
  ring

private lemma integral_double_toSphere_antisymm
    {H : Metric.sphere (0 : VelSpace3) 1 × Metric.sphere (0 : VelSpace3) 1 → ℝ}
    (hH_int : Integrable H
      ((volume : Measure VelSpace3).toSphere.prod (volume : Measure VelSpace3).toSphere))
    (hH_anti : ∀ n σ, H (σ, n) = -H (n, σ)) :
    ∫ n, (∫ σ, H (n, σ) ∂(volume : Measure VelSpace3).toSphere)
      ∂(volume : Measure VelSpace3).toSphere = 0 := by
  set I : ℝ := ∫ n, (∫ σ, H (n, σ) ∂(volume : Measure VelSpace3).toSphere)
    ∂(volume : Measure VelSpace3).toSphere
  have h_fub : I = -I := by
    calc
      I = ∫ p, H p
          ∂((volume : Measure VelSpace3).toSphere.prod (volume : Measure VelSpace3).toSphere) :=
        (integral_prod H hH_int).symm
      _ = ∫ σ, (∫ n, H (n, σ) ∂(volume : Measure VelSpace3).toSphere)
          ∂(volume : Measure VelSpace3).toSphere :=
        integral_prod_symm H hH_int
      _ = ∫ n, (∫ σ, -H (n, σ) ∂(volume : Measure VelSpace3).toSphere)
          ∂(volume : Measure VelSpace3).toSphere :=
        integral_congr_ae (Filter.Eventually.of_forall fun n ↦
          integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ hH_anti n σ))
      _ = -I := by
        simp_rw [integral_neg]
        rfl
  linarith

private lemma integral_prod_eq_zero_of_polar_zero {S N : VelSpace3 × VelSpace3 → ℝ}
    (hS : Integrable S (volume.prod volume)) (hN : Integrable N (volume.prod volume))
    (h_vanish : ∀ (vc : VelSpace3) {r : ℝ}, 0 < r →
      Integrable (fun n : Metric.sphere (0 : VelSpace3) 1 ↦
        N (cmHomeomorph (vc, r • (n : VelSpace3)))) (volume : Measure VelSpace3).toSphere →
      ∫ n : Metric.sphere (0 : VelSpace3) 1,
        S (cmHomeomorph (vc, r • (n : VelSpace3))) ∂(volume : Measure VelSpace3).toSphere = 0) :
    ∫ p, S p ∂(volume.prod volume) = 0 := by
  rw [← measurePreserving_cmHomeomorph.integral_comp cmHomeomorph.measurableEmbedding S]
  have hS_cm : Integrable (S ∘ cmHomeomorph) (volume.prod volume) :=
    (measurePreserving_cmHomeomorph.integrable_comp_emb cmHomeomorph.measurableEmbedding).mpr hS
  have hN_cm : Integrable (N ∘ cmHomeomorph) (volume.prod volume) :=
    (measurePreserving_cmHomeomorph.integrable_comp_emb cmHomeomorph.measurableEmbedding).mpr hN
  change ∫ x, (S ∘ cmHomeomorph) x ∂(volume.prod volume) = 0
  rw [integral_prod (S ∘ cmHomeomorph) hS_cm]
  have h_ae_vc : ∀ᵐ vc : VelSpace3 ∂volume,
      Integrable (fun w : VelSpace3 ↦ S (cmHomeomorph (vc, w))) volume ∧
        Integrable (fun w : VelSpace3 ↦ N (cmHomeomorph (vc, w))) volume :=
    hS_cm.prod_right_ae.and hN_cm.prod_right_ae
  refine integral_eq_zero_of_ae (h_ae_vc.mono fun vc ⟨hw_S, hw_N⟩ ↦ ?_)
  dsimp only [Function.comp_apply, Pi.zero_apply]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hw_S]
  obtain ⟨hpol_N, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hw_N
  have h_ae_r : ∀ᵐ r : ℝ ∂volume, 0 < r →
      Integrable (fun n : Metric.sphere (0 : VelSpace3) 1 ↦
        N (cmHomeomorph (vc, r • (n : VelSpace3)))) (volume : Measure VelSpace3).toSphere :=
    (TauCeti.ae_volumeIoiPow_iff (Module.finrank ℝ VelSpace3 - 1) _).mp hpol_N.prod_left_ae
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae h_ae_r, ae_restrict_mem measurableSet_Ioi] with r hr_int hr0
  rw [h_vanish vc hr0 (hr_int hr0), smul_zero]
  rfl

private lemma measurable_cm_polar_pair (vc : VelSpace3) (r : ℝ) :
    Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 × Metric.sphere (0 : VelSpace3) 1 ↦
      (cmHomeomorph (vc, r • (p.1 : VelSpace3)), p.2)) := by
  have h1 : Continuous
      (fun p : Metric.sphere (0 : VelSpace3) 1 × Metric.sphere (0 : VelSpace3) 1 ↦
        (vc, r • (p.1 : VelSpace3))) := by fun_prop
  exact ((cmHomeomorph.continuous.comp h1).prodMk continuous_snd).measurable

private lemma sigmaWeakCollisionForm_eq_prod_integral (γ : ℝ) {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) gaussianMaxwellian φ =
      ∫ p : VelSpace3 × VelSpace3,
        (∫ σ : Metric.sphere (0 : VelSpace3) 1,
          maxwellianTripleIntegrand γ b φ p σ ∂(volume : Measure VelSpace3).toSphere)
        ∂(volume.prod volume) := by
  have hF_int := integrable_maxwellianTripleIntegrand hb hφ
  have hS_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        maxwellianTripleIntegrand γ b φ p σ ∂(volume : Measure VelSpace3).toSphere)
      (volume.prod volume) :=
    hF_int.integral_prod_left.congr (Filter.Eventually.of_forall fun p ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ rfl))
  rw [sigmaWeakCollisionForm_def, integral_prod _ hS_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ ?_)
  dsimp only
  rw [sigmaWeakCollisionKernel_def, mul_assoc, ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ by
    dsimp only [maxwellianTripleIntegrand]
    ring)

private lemma polar_double_toSphere_maxwellian_eq_zero {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ)
    (vc : VelSpace3) {r : ℝ} (hr0 : 0 < r)
    (hr_int : Integrable (fun n : Metric.sphere (0 : VelSpace3) 1 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (n : VelSpace3))) σ‖
        ∂(volume : Measure VelSpace3).toSphere)
      (volume : Measure VelSpace3).toSphere) :
    ∫ n : Metric.sphere (0 : VelSpace3) 1,
      (∫ σ : Metric.sphere (0 : VelSpace3) 1,
        maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (n : VelSpace3))) σ
        ∂(volume : Measure VelSpace3).toSphere)
      ∂(volume : Measure VelSpace3).toSphere = 0 := by
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  have hF_meas := measurable_maxwellianTripleIntegrand γ hb.2.2.1 hφ.1.continuous
  have hH_asm : AEStronglyMeasurable
      (fun p : Metric.sphere (0 : VelSpace3) 1 × Metric.sphere (0 : VelSpace3) 1 ↦
        maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (p.1 : VelSpace3))) p.2)
      ((volume : Measure VelSpace3).toSphere.prod (volume : Measure VelSpace3).toSphere) :=
    (hF_meas.comp (measurable_cm_polar_pair vc r)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun p ↦ rfl)
  have hH_int : Integrable
      (fun p : Metric.sphere (0 : VelSpace3) 1 × Metric.sphere (0 : VelSpace3) 1 ↦
        maxwellianTripleIntegrand γ b φ (cmHomeomorph (vc, r • (p.1 : VelSpace3))) p.2)
      ((volume : Measure VelSpace3).toSphere.prod (volume : Measure VelSpace3).toSphere) := by
    rw [integrable_prod_iff hH_asm]
    exact ⟨Filter.Eventually.of_forall fun n ↦
      ((integrable_maxwellianTripleIntegrand_slice hb hφ hL0 hL
        (cmHomeomorph (vc, r • (n : VelSpace3)))).1).congr
        (Filter.Eventually.of_forall fun σ ↦ rfl),
      hr_int.congr (Filter.Eventually.of_forall fun n ↦
        integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ rfl))⟩
  exact integral_double_toSphere_antisymm hH_int fun n σ ↦
    maxwellianTripleIntegrand_cm_polar_antisymm γ b φ vc hr0 n σ

/-- For every non-cutoff hard-potential kernel $(\gamma, b)$ and every
$\varphi \in C^1_b(\mathbb{R}^3)$, the weak collision pairing vanishes on the standard Gaussian
Maxwellian $M(v) = \exp(-\|v\|^2)$: $\langle Q_{B_{\gamma, b}}(M, M), \varphi\rangle = 0$. -/
theorem sigmaWeakCollisionForm_gaussianMaxwellian_eq_zero {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) gaussianMaxwellian φ = 0 := by
  have hF_int := integrable_maxwellianTripleIntegrand hb hφ
  have hS_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        maxwellianTripleIntegrand γ b φ p σ ∂(volume : Measure VelSpace3).toSphere)
      (volume.prod volume) :=
    hF_int.integral_prod_left.congr (Filter.Eventually.of_forall fun p ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ rfl))
  have hN_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖maxwellianTripleIntegrand γ b φ p σ‖ ∂(volume : Measure VelSpace3).toSphere)
      (volume.prod volume) :=
    hF_int.norm.integral_prod_left.congr (Filter.Eventually.of_forall fun p ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ rfl))
  rw [sigmaWeakCollisionForm_eq_prod_integral γ hb hφ]
  refine integral_prod_eq_zero_of_polar_zero hS_int hN_int fun vc {r} hr0 hr_int ↦ ?_
  have h_res := polar_double_toSphere_maxwellian_eq_zero hb hφ vc hr0 hr_int
  exact (integral_congr_ae (Filter.Eventually.of_forall fun n ↦
    integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ rfl))).trans h_res

/-! ### 3. Stationary global weak-solution properties of the Gaussian Maxwellian -/

/-- The time-independent Gaussian Maxwellian $f(t, v) = \exp(-\|v\|^2)$ is a global weak solution
of the spatially homogeneous Boltzmann equation for every non-cutoff hard-potential kernel
$(\gamma, b)$. -/
theorem isWeakHomogBoltzmannSol_gaussianMaxwellian {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) :
    IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) gaussianMaxwellian
      (fun _ ↦ gaussianMaxwellian) := by
  rw [isWeakHomogBoltzmannSol_iff]
  intro ψ hψ t ht
  rw [isBoundedC1TimeVel_iff] at hψ
  obtain ⟨hψ_c1, ⟨M, _, hM⟩, _, hψ_diff, hψ_dt_cont, ⟨D, _hD0, hD⟩⟩ := hψ
  have hM_int : Integrable gaussianMaxwellian :=
    (memWeightedVelL1_gaussianMaxwellian 0).integrable le_rfl
  have h_coll_zero : ∀ τ ∈ Icc (0 : ℝ) t,
      sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) gaussianMaxwellian (ψ τ) = 0 :=
    fun τ hτ ↦ sigmaWeakCollisionForm_gaussianMaxwellian_eq_zero hb (hψ_c1 τ hτ.1)
  have h_coll_int : IntervalIntegrable
      (fun τ ↦ sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) gaussianMaxwellian (ψ τ))
      volume 0 t := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ ?_
    rw [uIoc_of_le ht, mem_Ioc] at hτ
    exact (h_coll_zero τ ⟨hτ.1.le, hτ.2⟩).symm
  set μI : Measure ℝ := volume.restrict (Icc 0 t)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  have h_eq_prod : μI.prod (volume : Measure VelSpace3) =
      ((volume : Measure ℝ).prod (volume : Measure VelSpace3)).restrict
        (Icc (0 : ℝ) t ×ˢ univ) := by
    dsimp only [μI]
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure VelSpace3))]
    rw [Measure.prod_restrict]
  have h_prod_asm : AEStronglyMeasurable
      (fun p : ℝ × VelSpace3 ↦ deriv (fun r ↦ ψ r p.2) p.1 * gaussianMaxwellian p.2)
      (μI.prod volume) := by
    rw [h_eq_prod]
    have h_cont : ContinuousOn
        (fun p : ℝ × VelSpace3 ↦ deriv (fun r ↦ ψ r p.2) p.1 * gaussianMaxwellian p.2)
        (Icc (0 : ℝ) t ×ˢ univ) :=
      (hψ_dt_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).mul
        (continuous_gaussianMaxwellian.comp continuous_snd).continuousOn
    exact h_cont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have h_dom_prod : Integrable (fun p : ℝ × VelSpace3 ↦ D * gaussianMaxwellian p.2)
      (μI.prod volume) :=
    (integrable_const D).mul_prod hM_int
  have h_ae_Icc : ∀ᵐ p : ℝ × VelSpace3 ∂(μI.prod volume), p.1 ∈ Icc (0 : ℝ) t := by
    rw [h_eq_prod]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun _ hp ↦ hp.1
  have h_prod_int : Integrable
      (fun p : ℝ × VelSpace3 ↦ deriv (fun r ↦ ψ r p.2) p.1 * gaussianMaxwellian p.2)
      (μI.prod volume) := by
    refine h_dom_prod.mono' h_prod_asm (h_ae_Icc.mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianMaxwellian_pos p.2)]
    exact mul_le_mul_of_nonneg_right (hD p.1 hp.1 p.2) (gaussianMaxwellian_nonneg p.2)
  have h_dt_slice : ∀ τ ∈ Icc (0 : ℝ) t,
      Integrable (fun v ↦ deriv (fun r ↦ ψ r v) τ * gaussianMaxwellian v) := by
    intro τ hτ
    have h_cont_v : Continuous (fun v : VelSpace3 ↦ deriv (fun r ↦ ψ r v) τ) :=
      continuousOn_univ.mp <| hψ_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun v _ ↦ ⟨hτ.1, mem_univ v⟩
    exact hM_int.bdd_mul h_cont_v.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs]
        exact hD τ hτ.1 v)
  have h_dt_int : IntervalIntegrable
      (fun τ ↦ ∫ v, deriv (fun r ↦ ψ r v) τ * gaussianMaxwellian v) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact h_prod_int.integral_prod_left
  refine ⟨h_dt_slice, h_dt_int, h_coll_int, ?_⟩
  have h_coll_val : (∫ τ in (0 : ℝ)..t,
      sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) gaussianMaxwellian (ψ τ)) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ h_coll_zero τ ⟨hτ.1.le, hτ.2⟩
  rw [h_coll_val, add_zero]
  have h_fub : (∫ τ in (0 : ℝ)..t, ∫ v, deriv (fun r ↦ ψ r v) τ * gaussianMaxwellian v) =
      ∫ v, (∫ τ in (0 : ℝ)..t, deriv (fun r ↦ ψ r v) τ) * gaussianMaxwellian v := by
    rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    change (∫ τ, (∫ v, deriv (fun r ↦ ψ r v) τ * gaussianMaxwellian v) ∂μI) = _
    rw [← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [h_fub]
  have h_ftc : ∀ v : VelSpace3,
      (∫ τ in (0 : ℝ)..t, deriv (fun r ↦ ψ r v) τ) = ψ t v - ψ 0 v := by
    intro v
    have h_cont_f : ContinuousOn (fun r ↦ ψ r v) (Icc 0 t) :=
      (hψ_diff v).continuousOn.mono Icc_subset_Ici_self
    have h_deriv : ∀ τ ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun r ↦ ψ r v) (deriv (fun r ↦ ψ r v) τ) τ :=
      fun τ hτ ↦ ((hψ_diff v τ hτ.1.le).differentiableAt (Ici_mem_nhds hτ.1)).hasDerivAt
    have h_ii : IntervalIntegrable (fun τ ↦ deriv (fun r ↦ ψ r v) τ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      have h_cont_v : ContinuousOn (fun τ ↦ deriv (fun r ↦ ψ r v) τ) (Icc 0 t) :=
        hψ_dt_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun τ hτ ↦ ⟨hτ.1, mem_univ v⟩
      exact h_cont_v.integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h_cont_f h_deriv h_ii
  simp_rw [h_ftc, sub_mul]
  have h_t_int : Integrable (fun v ↦ ψ t v * gaussianMaxwellian v) :=
    hM_int.bdd_mul (hψ_c1 t ht).1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM t ht v)
  have h_0_int : Integrable (fun v ↦ ψ 0 v * gaussianMaxwellian v) :=
    hM_int.bdd_mul (hψ_c1 0 le_rfl).1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM 0 le_rfl v)
  exact (integral_sub h_t_int h_0_int).symm

/-- The stationary Gaussian Maxwellian belongs to $C([0, \infty); L^1_p(\mathbb{R}^3))$ for every
$p \in \mathbb{R}$. -/
theorem isContWeightedVelL1_gaussianMaxwellian (p : ℝ) :
    IsContWeightedVelL1 p (fun _ ↦ gaussianMaxwellian) := by
  rw [isContWeightedVelL1_iff]
  refine ⟨fun _ _ ↦ memWeightedVelL1_gaussianMaxwellian p, fun t₀ _ ↦ ?_⟩
  have h_zero : (fun _ : ℝ ↦ weightedVelL1Norm p
      (fun v ↦ gaussianMaxwellian v - gaussianMaxwellian v)) = fun _ ↦ 0 := by
    ext _
    simp [sub_self, weightedVelL1Norm_def]
  rw [h_zero]
  exact tendsto_const_nhds

/-- The stationary Gaussian Maxwellian belongs to $L^\infty([0, \infty); L^1_p(\mathbb{R}^3))$ for
every $p \in \mathbb{R}$. -/
theorem isLInftyWeightedVelL1_gaussianMaxwellian (p : ℝ) :
    IsLInftyWeightedVelL1 p (fun _ ↦ gaussianMaxwellian) :=
  ⟨weightedVelL1Norm p gaussianMaxwellian,
    (weightedVelL1Norm_gaussianMaxwellian_pos p).le,
    fun _ _ ↦ ⟨memWeightedVelL1_gaussianMaxwellian p, le_rfl⟩⟩

/-- The stationary Gaussian Maxwellian preserves kinetic energy. -/
theorem preservesVelKineticEnergy_gaussianMaxwellian :
    PreservesVelKineticEnergy gaussianMaxwellian (fun _ ↦ gaussianMaxwellian) :=
  ⟨(memWeightedVelL1_gaussianMaxwellian 2).integrable_mul_norm_sq le_rfl,
    fun _ _ ↦ ⟨(memWeightedVelL1_gaussianMaxwellian 2).integrable_mul_norm_sq le_rfl, rfl⟩⟩

/-- The stationary Gaussian Maxwellian has constant (hence nonincreasing) finite Boltzmann
entropy. -/
theorem hasNonincreasingVelEntropy_gaussianMaxwellian :
    HasNonincreasingVelEntropy gaussianMaxwellian (fun _ ↦ gaussianMaxwellian) :=
  ⟨hasFiniteVelEntropy_gaussianMaxwellian,
    fun _ _ ↦ ⟨hasFiniteVelEntropy_gaussianMaxwellian, le_rfl⟩⟩

/-- For every cutoff hard-potential kernel $(\gamma, b)$, the stationary Gaussian Maxwellian is an
energy-preserving cutoff solution. -/
theorem isEnergyPreservingCutoffSol_gaussianMaxwellian {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) :
    IsEnergyPreservingCutoffSol γ b gaussianMaxwellian (fun _ ↦ gaussianMaxwellian) :=
  ⟨fun _ _ ↦ Filter.Eventually.of_forall gaussianMaxwellian_nonneg,
    isContWeightedVelL1_gaussianMaxwellian 2,
    isWeakHomogBoltzmannSol_gaussianMaxwellian hb.toIsNonCutoffHardPotentialKernel,
    preservesVelKineticEnergy_gaussianMaxwellian⟩

/-- The stationary Gaussian Maxwellian is an energy-preserving hard-sphere solution. -/
theorem isEnergyPreservingHardSphereSol_gaussianMaxwellian :
    IsEnergyPreservingHardSphereSol gaussianMaxwellian (fun _ ↦ gaussianMaxwellian) :=
  (isEnergyPreservingCutoffSol_hardSphere_iff _ _).mp
    (isEnergyPreservingCutoffSol_gaussianMaxwellian isCutoffHardPotentialKernel_hardSphere)

/-- For every non-cutoff hard-potential kernel $(\gamma, b)$ and every $q \in \mathbb{R}$, the
stationary Gaussian Maxwellian is a conservative non-cutoff weak solution in
$L^\infty([0, \infty); L^1_q(\mathbb{R}^3))$. -/
theorem isConservativeNonCutoffSol_gaussianMaxwellian {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) (q : ℝ) :
    IsConservativeNonCutoffSol γ b q gaussianMaxwellian (fun _ ↦ gaussianMaxwellian) :=
  ⟨fun _ _ ↦ Filter.Eventually.of_forall gaussianMaxwellian_nonneg,
    isLInftyWeightedVelL1_gaussianMaxwellian q,
    isWeakHomogBoltzmannSol_gaussianMaxwellian hb,
    preservesVelKineticEnergy_gaussianMaxwellian,
    hasNonincreasingVelEntropy_gaussianMaxwellian⟩

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
