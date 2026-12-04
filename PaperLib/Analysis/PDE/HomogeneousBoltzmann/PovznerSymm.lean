/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.PovznerDiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Symmetrized Povzner Collision Inequalities

Pre- and post-collisional symmetrization of the spherical weak collision form
`PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionForm`, coordinate-free axial
reflection averaging on $S^2$, and both the truncation-uniform moment-bootstrap collision bound
and the global coercive Povzner collision bound under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionForm_symm_eq`: pre- and
  post-collisional symmetrization of $\langle Q_{B_{\gamma, b}}(u, u), \varphi\rangle$ for
  $u \in L^1_2(\mathbb{R}^3)$ and $\varphi \in C^1_b(\mathbb{R}^3)$.
* `sigmaWeakCollisionForm_povznerBoundedTest_bootstrap_le` (in
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann`): truncation-uniform inductive $L^1_q \to L^1_p$
  ($p \le q + 1$) upper bound on
  $\langle Q_{B_{\gamma, b}}(u, u), \tilde{\varphi}_{p, A}\rangle$.
* `sigmaWeakCollisionForm_povznerBoundedTest_coercive_le` (in
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann`): global coercive upper bound on
  $\langle Q_{B_{\gamma, b}}(u, u), \tilde{\varphi}_{p, A}\rangle$ across any
  $(\gamma_0, c_0, \kappa_0)$-uniformly coercive hard-potential kernel class.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces
  of infinite range*, Arch. Ration. Mech. Anal. (1983), `doi:10.1007/bf00251722`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* A. Ya. Povzner, *On the Boltzmann equation in the kinetic theory of gases*, Mat. Sb. (1962).
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Spherical linear isometries and axial reflection -/

private def sphereMeasEquivOfLIE (e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3) :
    Metric.sphere (0 : VelSpace3) 1 ≃ᵐ Metric.sphere (0 : VelSpace3) 1 where
  toFun := Subtype.map e fun x hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [e.norm_map, hx]
  invFun := Subtype.map e.symm fun x hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [e.symm.norm_map, hx]
  left_inv σ := Subtype.ext (e.symm_apply_apply σ)
  right_inv σ := Subtype.ext (e.apply_symm_apply σ)
  measurable_toFun := e.continuous.measurable.subtype_map fun x hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [e.norm_map, hx]
  measurable_invFun := e.symm.continuous.measurable.subtype_map fun x hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [e.symm.norm_map, hx]

private lemma coe_sphereMeasEquivOfLIE (e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
    (σ : Metric.sphere (0 : VelSpace3) 1) :
    ((sphereMeasEquivOfLIE e σ : Metric.sphere (0 : VelSpace3) 1) : VelSpace3) =
      e (σ : VelSpace3) := by
  simp [sphereMeasEquivOfLIE]

private lemma map_sphereMeasEquivOfLIE (e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3) :
    ((volume : Measure VelSpace3).toSphere).map (sphereMeasEquivOfLIE e) =
      (volume : Measure VelSpace3).toSphere := by
  have hfn : (sphereMeasEquivOfLIE e :
      Metric.sphere (0 : VelSpace3) 1 → Metric.sphere (0 : VelSpace3) 1) =
      Subtype.map e (fun x hx ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hx ⊢; rw [e.norm_map, hx]) := by
    funext σ
    exact Subtype.ext (coe_sphereMeasEquivOfLIE e σ)
  rw [hfn, e.map_toSphere, e.measurePreserving.map_eq]

private lemma integral_toSphere_comp_lie (e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
    (F : Metric.sphere (0 : VelSpace3) 1 → ℝ) :
    (∫ σ, F (sphereMeasEquivOfLIE e σ) ∂(volume : Measure VelSpace3).toSphere) =
      ∫ σ, F σ ∂(volume : Measure VelSpace3).toSphere := by
  rw [← integral_map_equiv (sphereMeasEquivOfLIE e) F, map_sphereMeasEquivOfLIE e]

private def axialReflLIE {n : VelSpace3} (hn : ‖n‖ = 1) : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3 where
  toFun x := (2 * ⟪n, x⟫) • n - x
  invFun x := (2 * ⟪n, x⟫) • n - x
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring
  left_inv x := by
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have h_in : ⟪n, (2 * ⟪n, x⟫) • n - x⟫ = ⟪n, x⟫ := by
      rw [inner_sub_right, inner_smul_right, hnn]; ring
    dsimp only
    rw [h_in]
    abel
  right_inv x := by
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have h_in : ⟪n, (2 * ⟪n, x⟫) • n - x⟫ = ⟪n, x⟫ := by
      rw [inner_sub_right, inner_smul_right, hnn]; ring
    dsimp only
    rw [h_in]
    abel
  norm_map' x := by
    have h_sq : ‖(2 * ⟪n, x⟫) • n - x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, inner_smul_left]
      simp only [conj_trivial]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq

private lemma axialReflLIE_apply {n : VelSpace3} (hn : ‖n‖ = 1) (x : VelSpace3) :
    axialReflLIE hn x = (2 * ⟪n, x⟫) • n - x :=
  rfl

private lemma inner_axialReflLIE_self {n : VelSpace3} (hn : ‖n‖ = 1) (x : VelSpace3) :
    ⟪n, axialReflLIE hn x⟫ = ⟪n, x⟫ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [axialReflLIE_apply, inner_sub_right, inner_smul_right, hnn]
  ring

private lemma povznerAzimuthalDev_axialRefl {v vStar : VelSpace3} (hv : v ≠ vStar)
    (σ : VelSpace3) :
    povznerAzimuthalDev v vStar (axialReflLIE (norm_relVelDir hv) σ) =
      -povznerAzimuthalDev v vStar σ := by
  set n : VelSpace3 := relVelDir v vStar
  have hn : ‖n‖ = 1 := norm_relVelDir hv
  rw [povznerAzimuthalDev_def, povznerAzimuthalDev_def]
  change (‖v - vStar‖ / 2) * ⟪v + vStar,
      axialReflLIE hn σ - ⟪n, axialReflLIE hn σ⟫ • n⟫ =
    -((‖v - vStar‖ / 2) * ⟪v + vStar, σ - ⟪n, σ⟫ • n⟫)
  rw [inner_axialReflLIE_self hn σ, axialReflLIE_apply]
  have hvec : (2 * ⟪n, σ⟫) • n - σ - ⟪n, σ⟫ • n = -(σ - ⟪n, σ⟫ • n) := by module
  rw [hvec, inner_neg_right]
  ring

/-! ### 2. Pre- and post-collisional symmetrization on $L^1_2(\mathbb{R}^3)$ -/

private lemma ae_inner_mem_Ioo_toSphere_vel {n : VelSpace3} (hn : ‖n‖ = 1) :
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

private lemma rpow_one_add_le_two_mul_velPolyWeight_two_vel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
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

private def weakTripleIntegrand (γ : ℝ) (b : ℝ → ℝ) (u φ : VelSpace3 → ℝ)
    (p : VelSpace3 × VelSpace3) (σ : Metric.sphere (0 : VelSpace3) 1) : ℝ :=
  sigmaFactorizedKernel γ b ‖p.1 - p.2‖ ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
    (φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1) *
    u p.1 * u p.2

private lemma aestronglyMeasurable_weakTripleIntegrand (γ : ℝ) {b : ℝ → ℝ} (hb : Measurable b)
    {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) {φ : VelSpace3 → ℝ} (hφ : Continuous φ) :
    AEStronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      weakTripleIntegrand γ b u φ z.1 z.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  have _h_r : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ) :=
    (by fun_prop : Continuous
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ ‖z.1.1 - z.1.2‖))
      |>.measurable.pow_const γ
  have h_dir : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      relVelDir z.1.1 z.1.2) := by
    simp only [relVelDir_def]
    fun_prop
  have h_ker : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      sigmaFactorizedKernel γ b ‖z.1.1 - z.1.2‖ ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1)) := by
    simp only [sigmaFactorizedKernel_def, sigmaPostVel_def]
    fun_prop
  have hu_prod : AEStronglyMeasurable (fun p : VelSpace3 × VelSpace3 ↦ u p.1 * u p.2)
      (volume.prod volume) :=
    ((hu.integrable zero_le_two).mul_prod (hu.integrable zero_le_two)).aestronglyMeasurable
  refine (h_ker.aestronglyMeasurable.mul (hu_prod.comp_fst)).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.mul_apply, weakTripleIntegrand]
  ring

private lemma integrable_weakTripleIntegrand_slice {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {u φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ v, ‖fderiv ℝ φ v‖ ≤ L) (p : VelSpace3 × VelSpace3) :
    Integrable (fun σ ↦ weakTripleIntegrand γ b u φ p σ) (volume : Measure VelSpace3).toSphere ∧
      ∫ σ, ‖weakTripleIntegrand γ b u φ p σ‖ ∂(volume : Measure VelSpace3).toSphere ≤
        L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
          (2 * (|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)) := by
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
        weakTripleIntegrand γ b u φ p σ = 0 := fun σ ↦ by
      simp [weakTripleIntegrand, hp, sigmaFactorizedKernel_def, Real.zero_rpow hγ0.ne']
    refine ⟨(integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun σ ↦ (h_zero σ).symm), ?_⟩
    simp only [h_zero, norm_zero, integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL0 Real.pi_pos.le) h_int_nn)
      (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg 2 p.1)))
        (mul_nonneg (abs_nonneg _) (velPolyWeight_nonneg 2 p.2)))
  · set n : VelSpace3 := relVelDir p.1 p.2
    have hn : ‖n‖ = 1 := norm_relVelDir hp
    set g : ℝ → ℝ := fun s ↦ Real.arccos s * b s
    have hg_meas : Measurable g := Real.continuous_arccos.measurable.mul hb_meas
    have hg_int : IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume :=
      hb_int.congr_fun (fun θ hθ ↦ by
        dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]) measurableSet_Ioo
    obtain ⟨hz_int, hz_eq⟩ := integrable_and_integral_toSphere_zonal hn hg_meas hg_int
    have hz_eq' : ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
        ∂(volume : Measure VelSpace3).toSphere =
        2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ := by
      rw [hz_eq, intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]
    set C_p : ℝ := (L / 2) * ‖p.1 - p.2‖ ^ (1 + γ) * |u p.1| * |u p.2|
    have h_meas_slice : Measurable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        weakTripleIntegrand γ b u φ p σ) := by
      have h_phi_c : Continuous φ := hφ.1.continuous
      unfold weakTripleIntegrand
      simp only [sigmaFactorizedKernel_def, sigmaPostVel_def]
      fun_prop
    have h_bound_ae : ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1
        ∂(volume : Measure VelSpace3).toSphere,
        ‖weakTripleIntegrand γ b u φ p σ‖ ≤ C_p * g ⟪n, (σ : VelSpace3)⟫ := by
      filter_upwards [ae_inner_mem_Ioo_toSphere_vel hn] with σ hσ_in
      have hσ_norm : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
      have hb_pos : 0 ≤ b ⟪n, (σ : VelSpace3)⟫ := hb_nn _ hσ_in
      have hr_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have h_lip : |φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1| ≤
          L * ((‖p.1 - p.2‖ / 2) * Real.arccos ⟪n, (σ : VelSpace3)⟫) :=
        (hφ.lipschitz_of_fderiv_bound hL _ _).trans
          (mul_le_mul_of_nonneg_left (norm_sigmaPostVel_sub_left_le p.1 p.2 hσ_norm) hL0)
      rw [Real.norm_eq_abs]
      dsimp only [weakTripleIntegrand, n, g, C_p]
      rw [sigmaFactorizedKernel_def, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le γ) hb_pos)]
      calc
        ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
            |φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) - φ p.1| * |u p.1| * |u p.2|
          ≤ ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
              (L * ((‖p.1 - p.2‖ / 2) * Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫)) *
              |u p.1| * |u p.2| := by gcongr
        _ = (L / 2) * (‖p.1 - p.2‖ ^ (1 : ℝ) * ‖p.1 - p.2‖ ^ γ) * |u p.1| * |u p.2| *
              (Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
                b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫) := by rw [Real.rpow_one]; ring
        _ = (L / 2) * ‖p.1 - p.2‖ ^ (1 + γ) * |u p.1| * |u p.2| *
              (Real.arccos ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
                b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫) := by rw [← Real.rpow_add hr_pos]
    have h_dom : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ C_p * g ⟪n, (σ : VelSpace3)⟫)
        (volume : Measure VelSpace3).toSphere := hz_int.const_mul C_p
    have h_slice_int : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        weakTripleIntegrand γ b u φ p σ) (volume : Measure VelSpace3).toSphere :=
      h_dom.mono' h_meas_slice.aestronglyMeasurable h_bound_ae
    refine ⟨h_slice_int, ?_⟩
    calc
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          ‖weakTripleIntegrand γ b u φ p σ‖ ∂(volume : Measure VelSpace3).toSphere
        ≤ ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            C_p * g ⟪n, (σ : VelSpace3)⟫ ∂(volume : Measure VelSpace3).toSphere :=
          integral_mono_ae h_slice_int.norm h_dom h_bound_ae
      _ = C_p * (2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) := by
          rw [integral_const_mul, hz_eq']
      _ = L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
            (‖p.1 - p.2‖ ^ (1 + γ) * |u p.1| * |u p.2|) := by dsimp only [C_p]; ring
      _ ≤ L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
            (2 * (|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg hL0 Real.pi_pos.le) h_int_nn)
          calc
            ‖p.1 - p.2‖ ^ (1 + γ) * |u p.1| * |u p.2|
              ≤ (2 * velPolyWeight 2 p.1 * velPolyWeight 2 p.2) * |u p.1| * |u p.2| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (rpow_one_add_le_two_mul_velPolyWeight_two_vel hγ0 hγ1 p.1 p.2)
                    (abs_nonneg _)) (abs_nonneg _)
            _ = 2 * (|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2) := by ring

private lemma integrable_weakTripleIntegrand {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      weakTripleIntegrand γ b u φ z.1 z.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  have h_asm := aestronglyMeasurable_weakTripleIntegrand γ hb.2.2.1 hu hφ.1.continuous
  rw [integrable_prod_iff h_asm]
  refine ⟨Filter.Eventually.of_forall fun p ↦
    (integrable_weakTripleIntegrand_slice hb hφ hL0 hL p).1, ?_⟩
  have h_prod : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      (|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)) (volume.prod volume) :=
    hu.integrable_abs.mul_prod hu.integrable_abs
  set K : ℝ := 2 * (L * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ)
  have h_dom : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      K * ((|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)))
      (volume.prod volume) := h_prod.const_mul K
  refine h_dom.mono' h_asm.norm.integral_prod_right' (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_nn : 0 ≤ ∫ σ, ‖weakTripleIntegrand γ b u φ p σ‖
      ∂(volume : Measure VelSpace3).toSphere := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  calc
    ∫ σ, ‖weakTripleIntegrand γ b u φ p σ‖ ∂(volume : Measure VelSpace3).toSphere
      ≤ L * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
          (2 * (|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)) :=
        (integrable_weakTripleIntegrand_slice hb hφ hL0 hL p).2
    _ = K * ((|u p.1| * velPolyWeight 2 p.1) * (|u p.2| * velPolyWeight 2 p.2)) := by
        dsimp only [K]; ring

private def symmKernelSlice (γ : ℝ) (b : ℝ → ℝ) (φ : VelSpace3 → ℝ)
    (p : VelSpace3 × VelSpace3) : ℝ :=
  ∫ σ : Metric.sphere (0 : VelSpace3) 1,
    sigmaFactorizedKernel γ b ‖p.1 - p.2‖ ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
      (φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) +
        φ (sigmaPostVelStar p.1 p.2 (σ : VelSpace3)) - φ p.1 - φ p.2)
    ∂(volume : Measure VelSpace3).toSphere

private lemma integrable_symmKernelSlice_integrand {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ)
    (p : VelSpace3 × VelSpace3) :
    Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      sigmaFactorizedKernel γ b ‖p.1 - p.2‖ ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
        (φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) +
          φ (sigmaPostVelStar p.1 p.2 (σ : VelSpace3)) - φ p.1 - φ p.2))
      (volume : Measure VelSpace3).toSphere := by
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  have h1 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      weakTripleIntegrand γ b (fun _ ↦ 1) φ p σ) (volume : Measure VelSpace3).toSphere :=
    (integrable_weakTripleIntegrand_slice hb hφ hL0 hL p).1
  have h2_raw : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      weakTripleIntegrand γ b (fun _ ↦ 1) φ p.swap σ) (volume : Measure VelSpace3).toSphere :=
    (integrable_weakTripleIntegrand_slice hb hφ hL0 hL p.swap).1
  have h2 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      weakTripleIntegrand γ b (fun _ ↦ 1) φ p.swap
        (sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ) σ))
      (volume : Measure VelSpace3).toSphere := by
    have hmp : MeasurePreserving (sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ))
        (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere :=
      ⟨(sphereMeasEquivOfLIE _).measurable, map_sphereMeasEquivOfLIE _⟩
    exact (hmp.integrable_comp_emb (sphereMeasEquivOfLIE _).measurableEmbedding).mpr h2_raw
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun σ ↦ ?_)
  dsimp only [Pi.add_apply, weakTripleIntegrand, Prod.swap]
  have hcoe : ((sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ) σ :
      Metric.sphere (0 : VelSpace3) 1) : VelSpace3) = -(σ : VelSpace3) := by
    rw [coe_sphereMeasEquivOfLIE]; rfl
  rw [hcoe, norm_sub_rev p.2 p.1, relVelDir_swap p.1 p.2, inner_neg_left, inner_neg_right, neg_neg,
    sigmaPostVel_swap p.1 p.2, sigmaPostVel_neg_sigma]
  ring

private lemma integrable_symmKernelSlice_mul {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    Integrable (fun p : VelSpace3 × VelSpace3 ↦ symmKernelSlice γ b φ p * u p.1 * u p.2)
      (volume.prod volume) ∧
      sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u φ =
        (1 / 2 : ℝ) * ∫ p : VelSpace3 × VelSpace3,
          symmKernelSlice γ b φ p * u p.1 * u p.2 ∂(volume.prod volume) := by
  obtain ⟨L, hL0, hL⟩ := hφ.2.2
  have hF_int := integrable_weakTripleIntegrand hb hu hφ
  set S : VelSpace3 × VelSpace3 → ℝ := fun p ↦
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      weakTripleIntegrand γ b u φ p σ ∂(volume : Measure VelSpace3).toSphere
  have hS_int : Integrable S (volume.prod volume) := hF_int.integral_prod_left
  have hS_swap_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦ S p.swap)
      (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hS_int
  have h_form_eq_S : sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u φ =
      ∫ p : VelSpace3 × VelSpace3, S p ∂(volume.prod volume) := by
    rw [sigmaWeakCollisionForm_def, integral_prod S hS_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦
      integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ ?_))
    dsimp only [S, weakTripleIntegrand]
    rw [sigmaWeakCollisionKernel_def, ← integral_mul_const, ← integral_mul_const]
  have h_swap_eq : (∫ p : VelSpace3 × VelSpace3, S p.swap ∂(volume.prod volume)) =
      ∫ p : VelSpace3 × VelSpace3, S p ∂(volume.prod volume) := by
    change ∫ p, S (MeasurableEquiv.prodComm p) ∂(volume.prod volume) = _
    exact Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding S
  have h_ptwise : ∀ p : VelSpace3 × VelSpace3,
      S p + S p.swap = symmKernelSlice γ b φ p * u p.1 * u p.2 := by
    intro p
    have h1 := (integrable_weakTripleIntegrand_slice (u := u) hb hφ hL0 hL p).1
    have h2_raw := (integrable_weakTripleIntegrand_slice (u := u) hb hφ hL0 hL p.swap).1
    have hmp : MeasurePreserving (sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ))
        (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere :=
      ⟨(sphereMeasEquivOfLIE _).measurable, map_sphereMeasEquivOfLIE _⟩
    have h2 : Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        weakTripleIntegrand γ b u φ p.swap
          (sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ) σ))
        (volume : Measure VelSpace3).toSphere :=
      (hmp.integrable_comp_emb (sphereMeasEquivOfLIE _).measurableEmbedding).mpr h2_raw
    have hS_swap_val : S p.swap = ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        weakTripleIntegrand γ b u φ p.swap
          (sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ) σ)
        ∂(volume : Measure VelSpace3).toSphere :=
      (integral_toSphere_comp_lie (LinearIsometryEquiv.neg ℝ) _).symm
    rw [hS_swap_val]
    dsimp only [S]
    rw [← integral_add h1 h2]
    unfold symmKernelSlice
    rw [← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [weakTripleIntegrand, Prod.swap]
    have hcoe : ((sphereMeasEquivOfLIE (LinearIsometryEquiv.neg ℝ) σ :
        Metric.sphere (0 : VelSpace3) 1) : VelSpace3) = -(σ : VelSpace3) := by
      rw [coe_sphereMeasEquivOfLIE]; rfl
    rw [hcoe, norm_sub_rev p.2 p.1, relVelDir_swap p.1 p.2, inner_neg_left, inner_neg_right,
      neg_neg, sigmaPostVel_swap p.1 p.2, sigmaPostVel_neg_sigma]
    ring
  have h_sum_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      symmKernelSlice γ b φ p * u p.1 * u p.2) (volume.prod volume) :=
    (hS_int.add hS_swap_int).congr (Filter.Eventually.of_forall h_ptwise)
  refine ⟨h_sum_int, ?_⟩
  have h_sum_eq : (∫ p : VelSpace3 × VelSpace3,
      symmKernelSlice γ b φ p * u p.1 * u p.2 ∂(volume.prod volume)) =
      2 * ∫ p : VelSpace3 × VelSpace3, S p ∂(volume.prod volume) := by
    have hcongr : (∫ p : VelSpace3 × VelSpace3,
        symmKernelSlice γ b φ p * u p.1 * u p.2 ∂(volume.prod volume)) =
        ∫ p : VelSpace3 × VelSpace3, (S p + S p.swap) ∂(volume.prod volume) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (h_ptwise p).symm)
    rw [hcongr, integral_add hS_int hS_swap_int, h_swap_eq, two_mul]
  rw [h_form_eq_S, h_sum_eq]
  ring

/-- Pre- and post-collisional symmetrization of the spherical weak collision pairing: for any
non-cutoff hard-potential kernel $(\gamma, b)$, profile $u \in L^1_2(\mathbb{R}^3)$, and test
function $\varphi \in C^1_b(\mathbb{R}^3)$,
$$\langle Q_{B_{\gamma, b}}(u, u), \varphi\rangle = \frac{1}{2}
\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \left(\int_{S^2}
B_{\gamma, b}(\|v - v_*\|, \langle n, \sigma\rangle)
(\varphi(v') + \varphi(v'_*) - \varphi(v) - \varphi(v_*))\,d\sigma\right)
u(v) u(v_*)\,dv\,dv_*.$$ -/
theorem sigmaWeakCollisionForm_symm_eq {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u φ =
      (1 / 2 : ℝ) * ∫ p : VelSpace3 × VelSpace3,
        (∫ σ : Metric.sphere (0 : VelSpace3) 1,
          sigmaFactorizedKernel γ b ‖p.1 - p.2‖ ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
            (φ (sigmaPostVel p.1 p.2 (σ : VelSpace3)) +
              φ (sigmaPostVelStar p.1 p.2 (σ : VelSpace3)) - φ p.1 - φ p.2)
          ∂(volume : Measure VelSpace3).toSphere) * u p.1 * u p.2 ∂(volume.prod volume) :=
  (integrable_symmKernelSlice_mul hb hu hφ).2

/-! ### 3. Axial reflection identity and Povzner collision-form inequalities -/

private def povznerAxialIntegrand (γ p A : ℝ) (b : ℝ → ℝ) (v vStar σ : VelSpace3) : ℝ :=
  ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ *
    (povznerSymmSecondDiff (povznerTruncWeight p A)
        (((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2 +
          ((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2)
        (povznerAzimuthalDev v vStar σ) +
      povznerSymmSecondDiff (povznerTruncWeight p A)
        (((1 - ⟪relVelDir v vStar, σ⟫) / 2) * ‖v‖ ^ 2 +
          ((1 + ⟪relVelDir v vStar, σ⟫) / 2) * ‖vStar‖ ^ 2)
        (povznerAzimuthalDev v vStar σ) -
      povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2)
        ((1 - ⟪relVelDir v vStar, σ⟫) / 2))

private lemma integrable_and_symmKernelSlice_povznerBoundedTest_eq {γ p A : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) (hA : 0 ≤ A)
    {v vStar : VelSpace3} (hv : v ≠ vStar) :
    Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
      povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3))
      (volume : Measure VelSpace3).toSphere ∧
    symmKernelSlice γ b (povznerBoundedTest p A) (v, vStar) =
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3)
        ∂(volume : Measure VelSpace3).toSphere := by
  set n : VelSpace3 := relVelDir v vStar
  have hn : ‖n‖ = 1 := norm_relVelDir hv
  set G : Metric.sphere (0 : VelSpace3) 1 → ℝ := fun σ ↦
    sigmaFactorizedKernel γ b ‖v - vStar‖ ⟪n, (σ : VelSpace3)⟫ *
      (povznerBoundedTest p A (sigmaPostVel v vStar (σ : VelSpace3)) +
        povznerBoundedTest p A (sigmaPostVelStar v vStar (σ : VelSpace3)) -
        povznerBoundedTest p A v - povznerBoundedTest p A vStar)
  have hG_int : Integrable G (volume : Measure VelSpace3).toSphere :=
    integrable_symmKernelSlice_integrand hb (isBoundedC1Vel_povznerBoundedTest (p := p) hA)
      (v, vStar)
  have hG_refl_int : Integrable (fun σ ↦ G (sphereMeasEquivOfLIE (axialReflLIE hn) σ))
      (volume : Measure VelSpace3).toSphere := by
    have hmp : MeasurePreserving (sphereMeasEquivOfLIE (axialReflLIE hn))
        (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere :=
      ⟨(sphereMeasEquivOfLIE _).measurable, map_sphereMeasEquivOfLIE _⟩
    exact (hmp.integrable_comp_emb (sphereMeasEquivOfLIE _).measurableEmbedding).mpr hG_int
  have h_ptwise : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
      (2 : ℝ)⁻¹ * (G σ + G (sphereMeasEquivOfLIE (axialReflLIE hn) σ)) =
        povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3) := by
    intro σ
    have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
    set σr : VelSpace3 := axialReflLIE hn (σ : VelSpace3)
    have hσr1 : ‖σr‖ = 1 := by dsimp [σr]; rw [(axialReflLIE hn).norm_map, hσ1]
    have hcoe : ((sphereMeasEquivOfLIE (axialReflLIE hn) σ :
        Metric.sphere (0 : VelSpace3) 1) : VelSpace3) = σr := coe_sphereMeasEquivOfLIE _ _
    have hc_refl : ⟪n, σr⟫ = ⟪n, (σ : VelSpace3)⟫ := inner_axialReflLIE_self hn (σ : VelSpace3)
    have h_en1 := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ1
    have h_en2 := norm_sigmaPostVel_sq_add_sq_unit v vStar hσr1
    obtain ⟨hv_sq, hvS_sq⟩ := norm_sigmaPostVel_sq_eq_mean_add_dev hv hσ1
    obtain ⟨hvr_sq, hvSr_sq⟩ := norm_sigmaPostVel_sq_eq_mean_add_dev hv hσr1
    have hdev_refl : povznerAzimuthalDev v vStar σr =
        -povznerAzimuthalDev v vStar (σ : VelSpace3) :=
      povznerAzimuthalDev_axialRefl hv (σ : VelSpace3)
    dsimp only [G, povznerAxialIntegrand, n] at hc_refl ⊢
    rw [hcoe, hc_refl]
    simp only [sigmaFactorizedKernel_def, povznerBoundedTest_def]
    have h_cancel1 :
        povznerTruncWeight p A (‖sigmaPostVel v vStar (σ : VelSpace3)‖ ^ 2) -
          (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖sigmaPostVel v vStar (σ : VelSpace3)‖ ^ 2 +
        (povznerTruncWeight p A (‖sigmaPostVelStar v vStar (σ : VelSpace3)‖ ^ 2) -
          (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖sigmaPostVelStar v vStar (σ : VelSpace3)‖ ^ 2) -
        (povznerTruncWeight p A (‖v‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖v‖ ^ 2) -
        (povznerTruncWeight p A (‖vStar‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖vStar‖ ^ 2) =
        povznerTruncWeight p A (‖sigmaPostVel v vStar (σ : VelSpace3)‖ ^ 2) +
          povznerTruncWeight p A (‖sigmaPostVelStar v vStar (σ : VelSpace3)‖ ^ 2) -
          povznerTruncWeight p A (‖v‖ ^ 2) - povznerTruncWeight p A (‖vStar‖ ^ 2) := by
      linear_combination -(p / 2) * (1 + A) ^ (p / 2 - 1) * h_en1
    have h_cancel2 :
        povznerTruncWeight p A (‖sigmaPostVel v vStar σr‖ ^ 2) -
          (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖sigmaPostVel v vStar σr‖ ^ 2 +
        (povznerTruncWeight p A (‖sigmaPostVelStar v vStar σr‖ ^ 2) -
          (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖sigmaPostVelStar v vStar σr‖ ^ 2) -
        (povznerTruncWeight p A (‖v‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖v‖ ^ 2) -
        (povznerTruncWeight p A (‖vStar‖ ^ 2) - (p / 2) * (1 + A) ^ (p / 2 - 1) * ‖vStar‖ ^ 2) =
        povznerTruncWeight p A (‖sigmaPostVel v vStar σr‖ ^ 2) +
          povznerTruncWeight p A (‖sigmaPostVelStar v vStar σr‖ ^ 2) -
          povznerTruncWeight p A (‖v‖ ^ 2) - povznerTruncWeight p A (‖vStar‖ ^ 2) := by
      linear_combination -(p / 2) * (1 + A) ^ (p / 2 - 1) * h_en2
    rw [h_cancel1, h_cancel2, hv_sq, hvS_sq, hvr_sq, hvSr_sq]
    change (2 : ℝ)⁻¹ * (_ + _) = _
    simp only [hc_refl, hdev_refl, povznerSymmSecondDiff_def, povznerMidpointDrop_def]
    have h_tau1 : 1 - (1 - ⟪relVelDir v vStar, (σ : VelSpace3)⟫) / 2 =
        (1 + ⟪relVelDir v vStar, (σ : VelSpace3)⟫) / 2 := by ring
    rw [h_tau1]
    have h_sn1 : ∀ y δ : ℝ, y + -δ = y - δ := fun y δ ↦ by ring
    have h_sn2 : ∀ y δ : ℝ, y - -δ = y + δ := fun y δ ↦ by ring
    simp only [h_sn1, h_sn2]
    ring
  refine ⟨((hG_int.add hG_refl_int).const_mul (2 : ℝ)⁻¹).congr
    (Filter.Eventually.of_forall h_ptwise), ?_⟩
  change ∫ σ, G σ ∂(volume : Measure VelSpace3).toSphere = _
  rw [← integral_congr_ae (Filter.Eventually.of_forall h_ptwise),
    integral_const_mul, integral_add hG_int hG_refl_int,
    integral_toSphere_comp_lie (axialReflLIE hn) G]
  ring

private lemma norm_sub_le_two_one_add_sq_rpow_max {v vStar : VelSpace3}
    (hxx : ‖vStar‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ‖v - vStar‖ ≤ 2 * (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hvS_le : ‖vStar‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v, norm_nonneg vStar]
  have h1 : ‖v‖ ≤ (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  linarith [norm_sub_le v vStar]

private lemma integrable_povznerTruncWeight_mul_vel {p A : ℝ} (hA : 0 ≤ A) {u : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) :
    Integrable (fun v : VelSpace3 ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v) := by
  have hc1 := isBoundedC1Vel_povznerBoundedTest (p := p) hA
  obtain ⟨M, _, hM⟩ := hc1.2.1
  have h1 : Integrable (fun v : VelSpace3 ↦ povznerBoundedTest p A v * u v) :=
    (hu.integrable zero_le_two).bdd_mul hc1.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have h2 : Integrable (fun v : VelSpace3 ↦
      (p / 2) * (1 + A) ^ (p / 2 - 1) * (‖v‖ ^ 2 * u v)) :=
    (hu.integrable_mul_norm_sq le_rfl).const_mul _
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [povznerBoundedTest_def]
  ring

private lemma ae_mul_nonneg_prod {u : VelSpace3 → ℝ} (hu_nn : 0 ≤ᵐ[volume] u) :
    ∀ᵐ z : VelSpace3 × VelSpace3 ∂(volume.prod volume), 0 ≤ u z.1 * u z.2 := by
  have h1 : ∀ᵐ z : VelSpace3 × VelSpace3 ∂(volume.prod volume), 0 ≤ u z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hu_nn
  have h2 : ∀ᵐ z : VelSpace3 × VelSpace3 ∂(volume.prod volume), 0 ≤ u z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hu_nn
  filter_upwards [h1, h2] with z hz1 hz2
  exact mul_nonneg hz1 hz2

/-- Truncation-uniform bootstrap collision-form inequality: for $q \ge 2$, $2 < p \le q + 1$
($q \ge 3$ if $p > 3$), $A \ge 1$, any non-cutoff hard-potential kernel $(\gamma, b)$, and any
a.e. nonnegative $u \in L^1_q(\mathbb{R}^3)$,
$$\langle Q_{B_{\gamma, b}}(u, u), \tilde{\varphi}_{p, A}\rangle \le
4\pi C_{\mathrm{boot}}(p) \left(\int_0^\pi \theta b(\cos\theta)\sin\theta\,d\theta\right)
\|u\|_{L^1_q} \int_{\mathbb{R}^3} \psi_{p, A}(\|v\|^2) u(v)\,dv.$$ -/
theorem sigmaWeakCollisionForm_povznerBoundedTest_bootstrap_le {q p A γ : ℝ} {b : ℝ → ℝ}
    (hq2 : 2 ≤ q) (hp2 : 2 < p) (hpq1 : p ≤ q + 1) (hq3 : 3 < p → 3 ≤ q) (hA : 1 ≤ A)
    (hb : IsNonCutoffHardPotentialKernel γ b) {u : VelSpace3 → ℝ}
    (hu_nn : 0 ≤ᵐ[volume] u) (hu_mom : MemWeightedVelL1 q u) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u (povznerBoundedTest p A) ≤
      4 * Real.pi * povznerBootstrapConst p *
        (∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ) *
        weightedVelL1Norm q u * ∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * u v := by
  have hA0 : 0 ≤ A := by linarith
  have hu_l2 : MemWeightedVelL1 2 u := hu_mom.of_le hq2
  obtain ⟨h_lhs_int, h_lhs_eq⟩ :=
    integrable_symmKernelSlice_mul hb hu_l2 (isBoundedC1Vel_povznerBoundedTest (p := p) hA0)
  rw [isNonCutoffHardPotentialKernel_iff] at hb
  obtain ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int⟩ := hb
  have hb_full : IsNonCutoffHardPotentialKernel γ b := ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int⟩
  set Ib : ℝ := ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ
  have hIb_nn : 0 ≤ Ib := by
    dsimp only [Ib]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
    exact mul_nonneg (mul_nonneg hθ.1.le (hb_nn _ hcos))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have h_slice_le : ∀ z : VelSpace3 × VelSpace3,
      symmKernelSlice γ b (povznerBoundedTest p A) z ≤
        4 * Real.pi * povznerBootstrapConst p * Ib *
          (povznerTruncWeight p A (‖z.1‖ ^ 2) * velPolyWeight q z.2 +
            povznerTruncWeight p A (‖z.2‖ ^ 2) * velPolyWeight q z.1) := by
    rintro ⟨v, vStar⟩
    have hw_nn1 : 0 ≤ povznerTruncWeight p A (‖v‖ ^ 2) :=
      le_trans (by positivity) (one_add_le_povznerTruncWeight hp2 hA0 (sq_nonneg ‖v‖))
    have hw_nn2 : 0 ≤ povznerTruncWeight p A (‖vStar‖ ^ 2) :=
      le_trans (by positivity) (one_add_le_povznerTruncWeight hp2 hA0 (sq_nonneg ‖vStar‖))
    by_cases hv : v = vStar
    · subst hv
      have hz : symmKernelSlice γ b (povznerBoundedTest p A) (v, v) = 0 := by
        simp [symmKernelSlice, sigmaFactorizedKernel_def, Real.zero_rpow hγ0.ne']
      rw [hz]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (povznerBootstrapConst_pos hp2).le) hIb_nn)
        (add_nonneg (mul_nonneg hw_nn1 (velPolyWeight_nonneg q v))
          (mul_nonneg hw_nn1 (velPolyWeight_nonneg q v)))
    · obtain ⟨h_int_lhs, h_slice_eq⟩ :=
        integrable_and_symmKernelSlice_povznerBoundedTest_eq (p := p) hb_full hA0 hv
      rw [h_slice_eq]
      set n : VelSpace3 := relVelDir v vStar
      have hn : ‖n‖ = 1 := norm_relVelDir hv
      set g : ℝ → ℝ := fun s ↦ Real.arccos s * b s
      have hg_meas : Measurable g := Real.continuous_arccos.measurable.mul hb_meas
      have hg_int : IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ)
          (Ioo 0 Real.pi) volume :=
        hb_int.congr_fun (fun θ hθ ↦ by
          dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]) measurableSet_Ioo
      obtain ⟨hz_int, hz_eq⟩ := integrable_and_integral_toSphere_zonal hn hg_meas hg_int
      have hz_eq' : ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
          ∂(volume : Measure VelSpace3).toSphere = 2 * Real.pi * Ib := by
        dsimp only [Ib]
        rw [hz_eq, intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]
      set W : ℝ := 2 * povznerBootstrapConst p *
        (povznerTruncWeight p A (‖v‖ ^ 2) * velPolyWeight q vStar +
          povznerTruncWeight p A (‖vStar‖ ^ 2) * velPolyWeight q v)
      have h_pt_ae : ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1
          ∂(volume : Measure VelSpace3).toSphere,
          povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3) ≤ W * g ⟪n, (σ : VelSpace3)⟫ := by
        filter_upwards [ae_inner_mem_Ioo_toSphere_vel hn] with σ hσ_in
        have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
        set c : ℝ := ⟪relVelDir v vStar, (σ : VelSpace3)⟫
        have hc_in : c ∈ Ioo (-1 : ℝ) 1 := hσ_in
        have hb_pos : 0 ≤ b c := hb_nn c hc_in
        set θ : ℝ := Real.arccos c
        have hθ0 : 0 < θ := Real.arccos_pos.mpr hc_in.2
        have hθpi : θ < Real.pi := Real.arccos_lt_pi.mpr hc_in.1
        obtain ⟨hd1, hd2, hd_th⟩ := abs_povznerAzimuthalDev_bounds hv hσ1
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          2 * Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) *
            Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) at hd1
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          2 * Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) *
            Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) at hd2
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          θ * Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2) at hd_th
        have hdrop_nn : 0 ≤ povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) :=
          povznerMidpointDrop_nonneg hp2 hA0 (by linarith only [hc_in.2])
            (by linarith only [hc_in.1])
        have hr_nn : 0 ≤ ‖v - vStar‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
        have hC_pos := povznerBootstrapConst_pos hp2
        have h_gain_bound :
            ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
              ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                (povznerAzimuthalDev v vStar (σ : VelSpace3)) ≤ W * θ := by
          rcases le_total (‖vStar‖ ^ 2) (‖v‖ ^ 2) with hxx | hxx
          · have hr_le := norm_sub_le_two_one_add_sq_rpow_max hxx
            have hb1 := povznerSymmSecondDiff_bootstrap_le hq2 hp2 hpq1 hq3 hA
              (sq_nonneg ‖vStar‖) hxx (by linarith only [hc_in.1]) (by linarith only [hc_in.2])
              (by ring) hθ0 hθpi hd1 hd_th (norm_nonneg _) hr_le hγ0 hγ1
            have hb2 := povznerSymmSecondDiff_bootstrap_le hq2 hp2 hpq1 hq3 hA
              (sq_nonneg ‖vStar‖) hxx (by linarith only [hc_in.2]) (by linarith only [hc_in.1])
              (by ring) hθ0 hθpi hd2 hd_th (norm_nonneg _) hr_le hγ0 hγ1
            rw [← velPolyWeight_def] at hb1 hb2
            have hY_nn : 0 ≤ povznerBootstrapConst p * θ *
                povznerTruncWeight p A (‖vStar‖ ^ 2) * velPolyWeight q v :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hθ0.le) hw_nn2)
                (velPolyWeight_nonneg q v)
            have hW_eq : W * θ =
                2 * (povznerBootstrapConst p * θ *
                  povznerTruncWeight p A (‖v‖ ^ 2) * velPolyWeight q vStar +
                  povznerBootstrapConst p * θ *
                  povznerTruncWeight p A (‖vStar‖ ^ 2) * velPolyWeight q v) := by
              dsimp only [W]; ring
            rw [hW_eq]
            linarith only [hb1, hb2, hY_nn]
          · have hr_le : ‖v - vStar‖ ≤ 2 * (1 + ‖vStar‖ ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [norm_sub_rev]; exact norm_sub_le_two_one_add_sq_rpow_max hxx
            have hd1' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                2 * Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) *
                  Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) := by
              calc |povznerAzimuthalDev v vStar (σ : VelSpace3)|
                  ≤ 2 * Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) *
                      Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) := hd1
                _ = 2 * Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) *
                      Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) := by ring
            have hd2' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                2 * Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) *
                  Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) := by
              calc |povznerAzimuthalDev v vStar (σ : VelSpace3)|
                  ≤ 2 * Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) *
                      Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) := hd2
                _ = 2 * Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) *
                      Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) := by ring
            have hd_th' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                θ * Real.sqrt (‖vStar‖ ^ 2 * ‖v‖ ^ 2) := by
              simpa only [mul_comm (‖v‖ ^ 2)] using hd_th
            have hb1 := povznerSymmSecondDiff_bootstrap_le hq2 hp2 hpq1 hq3 hA
              (sq_nonneg ‖v‖) hxx (by linarith only [hc_in.2]) (by linarith only [hc_in.1])
              (by ring) hθ0 hθpi hd1' hd_th' (norm_nonneg _) hr_le hγ0 hγ1
            have hb2 := povznerSymmSecondDiff_bootstrap_le hq2 hp2 hpq1 hq3 hA
              (sq_nonneg ‖v‖) hxx (by linarith only [hc_in.1]) (by linarith only [hc_in.2])
              (by ring) hθ0 hθpi hd2' hd_th' (norm_nonneg _) hr_le hγ0 hγ1
            rw [add_comm (((1 - c) / 2) * ‖vStar‖ ^ 2), ← velPolyWeight_def] at hb1
            rw [add_comm (((1 + c) / 2) * ‖vStar‖ ^ 2), ← velPolyWeight_def] at hb2
            have hY_nn : 0 ≤ povznerBootstrapConst p * θ *
                povznerTruncWeight p A (‖v‖ ^ 2) * velPolyWeight q vStar :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hθ0.le) hw_nn1)
                (velPolyWeight_nonneg q vStar)
            have hW_eq : W * θ =
                2 * (povznerBootstrapConst p * θ *
                  povznerTruncWeight p A (‖v‖ ^ 2) * velPolyWeight q vStar +
                  povznerBootstrapConst p * θ *
                  povznerTruncWeight p A (‖vStar‖ ^ 2) * velPolyWeight q v) := by
              dsimp only [W]; ring
            rw [hW_eq]
            linarith only [hb1, hb2, hY_nn]
        have hdrop_term_nn : 0 ≤ ‖v - vStar‖ ^ γ * b c *
            povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) :=
          mul_nonneg (mul_nonneg hr_nn hb_pos) hdrop_nn
        unfold povznerAxialIntegrand
        change ‖v - vStar‖ ^ γ * b c * (_ + _ - _) ≤ W * g ⟪n, (σ : VelSpace3)⟫
        calc
          ‖v - vStar‖ ^ γ * b c *
              (povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
                povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) -
                povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2))
            = b c * (‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
                ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3))) -
              ‖v - vStar‖ ^ γ * b c *
                povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) := by ring
          _ ≤ b c * (W * θ) - 0 :=
              sub_le_sub (mul_le_mul_of_nonneg_left h_gain_bound hb_pos) hdrop_term_nn
          _ = W * g ⟪n, (σ : VelSpace3)⟫ := by dsimp [g, θ, n, c]; ring
      calc
        (∫ σ : Metric.sphere (0 : VelSpace3) 1,
            povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3)
            ∂(volume : Measure VelSpace3).toSphere)
          ≤ ∫ σ : Metric.sphere (0 : VelSpace3) 1, W * g ⟪n, (σ : VelSpace3)⟫
              ∂(volume : Measure VelSpace3).toSphere :=
            integral_mono_ae h_int_lhs (hz_int.const_mul W) h_pt_ae
        _ = W * (2 * Real.pi * Ib) := by rw [integral_const_mul, hz_eq']
        _ = 4 * Real.pi * povznerBootstrapConst p * Ib *
              (povznerTruncWeight p A (‖v‖ ^ 2) * velPolyWeight q vStar +
                povznerTruncWeight p A (‖vStar‖ ^ 2) * velPolyWeight q v) := by
            dsimp only [W]; ring
  have h_trunc_int : Integrable (fun v ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v) :=
    integrable_povznerTruncWeight_mul_vel hA0 hu_l2
  have h_wq_int : Integrable (fun v ↦ u v * velPolyWeight q v) :=
    (memWeightedVelL1_iff q u).mp hu_mom
  set K_b : ℝ := 4 * Real.pi * povznerBootstrapConst p * Ib
  have h_rhs_prod_int : Integrable (fun z : VelSpace3 × VelSpace3 ↦
      K_b * ((povznerTruncWeight p A (‖z.1‖ ^ 2) * u z.1) * (u z.2 * velPolyWeight q z.2) +
        (u z.1 * velPolyWeight q z.1) * (povznerTruncWeight p A (‖z.2‖ ^ 2) * u z.2)))
      (volume.prod volume) :=
    ((h_trunc_int.mul_prod h_wq_int).add (h_wq_int.mul_prod h_trunc_int)).const_mul K_b
  have hu_prod_nn := ae_mul_nonneg_prod hu_nn
  have h_int_le : (∫ z : VelSpace3 × VelSpace3,
      symmKernelSlice γ b (povznerBoundedTest p A) z * u z.1 * u z.2 ∂(volume.prod volume)) ≤
      ∫ z : VelSpace3 × VelSpace3,
        K_b * ((povznerTruncWeight p A (‖z.1‖ ^ 2) * u z.1) * (u z.2 * velPolyWeight q z.2) +
          (u z.1 * velPolyWeight q z.1) * (povznerTruncWeight p A (‖z.2‖ ^ 2) * u z.2))
        ∂(volume.prod volume) := by
    refine integral_mono_ae h_lhs_int h_rhs_prod_int ?_
    filter_upwards [hu_prod_nn] with z hz_nn
    calc
      symmKernelSlice γ b (povznerBoundedTest p A) z * u z.1 * u z.2
        = symmKernelSlice γ b (povznerBoundedTest p A) z * (u z.1 * u z.2) := by ring
      _ ≤ (K_b * (povznerTruncWeight p A (‖z.1‖ ^ 2) * velPolyWeight q z.2 +
            povznerTruncWeight p A (‖z.2‖ ^ 2) * velPolyWeight q z.1)) * (u z.1 * u z.2) :=
          mul_le_mul_of_nonneg_right (h_slice_le z) hz_nn
      _ = K_b * ((povznerTruncWeight p A (‖z.1‖ ^ 2) * u z.1) * (u z.2 * velPolyWeight q z.2) +
            (u z.1 * velPolyWeight q z.1) * (povznerTruncWeight p A (‖z.2‖ ^ 2) * u z.2)) := by
          ring
  have h_wq_norm : (∫ v, u v * velPolyWeight q v) = weightedVelL1Norm q u := by
    rw [weightedVelL1Norm_def]
    exact integral_congr_ae (hu_nn.mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
  rw [h_lhs_eq]
  calc
    (1 / 2 : ℝ) * ∫ z : VelSpace3 × VelSpace3,
        symmKernelSlice γ b (povznerBoundedTest p A) z * u z.1 * u z.2 ∂(volume.prod volume)
      ≤ (1 / 2 : ℝ) * ∫ z : VelSpace3 × VelSpace3,
          K_b * ((povznerTruncWeight p A (‖z.1‖ ^ 2) * u z.1) * (u z.2 * velPolyWeight q z.2) +
            (u z.1 * velPolyWeight q z.1) * (povznerTruncWeight p A (‖z.2‖ ^ 2) * u z.2))
          ∂(volume.prod volume) := mul_le_mul_of_nonneg_left h_int_le (by positivity)
    _ = (1 / 2 : ℝ) * (K_b *
          ((∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * u v) * (∫ v, u v * velPolyWeight q v) +
            (∫ v, u v * velPolyWeight q v) * (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * u v))) := by
        rw [integral_const_mul,
          integral_add (h_trunc_int.mul_prod h_wq_int) (h_wq_int.mul_prod h_trunc_int),
          integral_prod_mul (fun v ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v)
            (fun v ↦ u v * velPolyWeight q v),
          integral_prod_mul (fun v ↦ u v * velPolyWeight q v)
            (fun v ↦ povznerTruncWeight p A (‖v‖ ^ 2) * u v)]
    _ = K_b * weightedVelL1Norm q u * ∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * u v := by
        rw [h_wq_norm]; ring

/-- Global coercive Povzner collision-form inequality across any
$(\gamma_0, c_0, \kappa_0)$-uniformly coercive hard-potential kernel class. -/
theorem sigmaWeakCollisionForm_povznerBoundedTest_coercive_le
    {γ₀ c₀ κ₀ γ p A R₀ m_lo : ℝ} {b : ℝ → ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) (hc₀ : 0 ≤ c₀) (hκ₀ : 0 ≤ κ₀) (hp2 : 2 < p)
    (hb : IsUniformCoerciveKernel γ₀ c₀ κ₀ γ b)
    (hR₀ : 1 ≤ R₀) (hA_sep : 1 + R₀ ^ 2 ≤ povznerDropRatio p * (1 + A))
    {u : VelSpace3 → ℝ} (hu_nn : 0 ≤ᵐ[volume] u) (hu_mom : MemWeightedVelL1 p u)
    (hm_lo0 : 0 ≤ m_lo) (hm_lo : m_lo ≤ ∫ vStar in Metric.closedBall (0 : VelSpace3) R₀, u vStar) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u (povznerBoundedTest p A) ≤
      4 * Real.pi * povznerSublinearConst p * c₀ * weightedVelL1Norm 2 u *
          weightedVelL1Norm (p - 2 * povznerSublinearExp p) u -
        (Real.pi / 4) * povznerDropGap p * κ₀ * m_lo *
          ((∫ v, povznerCapTest p A v * u v) -
            ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v) := by
  have hε_pos : 0 < povznerDropRatio p := povznerDropRatio_pos hp2
  have hε_16 : povznerDropRatio p ≤ 1 / 16 := povznerDropRatio_le_sixteenth p
  have hA0 : 0 ≤ A := by nlinarith
  have hu_l2 : MemWeightedVelL1 2 u := hu_mom.of_le hp2.le
  set p_sub : ℝ := p - 2 * povznerSublinearExp p
  have hp_sub_le : p_sub ≤ p := by dsimp [p_sub]; linarith [povznerSublinearExp_pos hp2]
  have hu_sub : MemWeightedVelL1 p_sub u := hu_mom.of_le hp_sub_le
  have hw_sub_eq : ∀ v : VelSpace3,
      velPolyWeight p_sub v = (1 + ‖v‖ ^ 2) ^ (p / 2 - povznerSublinearExp p) := fun v ↦ by
    rw [velPolyWeight_def]; congr 1; dsimp [p_sub]; ring
  obtain ⟨h_lhs_int, h_lhs_eq⟩ :=
    integrable_symmKernelSlice_mul hb.1 hu_l2 (isBoundedC1Vel_povznerBoundedTest (p := p) hA0)
  obtain ⟨hb_nc, hγ₀_le, hb_c0, hb_κ0⟩ := hb
  rw [isNonCutoffHardPotentialKernel_iff] at hb_nc
  obtain ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int⟩ := hb_nc
  have hb_full : IsNonCutoffHardPotentialKernel γ b := ⟨hγ0, hγ1, hb_meas, hb_nn, hb_int⟩
  set Ib : ℝ := ∫ θ in (0 : ℝ)..Real.pi, θ * b (Real.cos θ) * Real.sin θ
  -- Non-grazing zonal indicator g_lo = 1_{[-1/2, 1/2]} * b
  let g_lo : ℝ → ℝ := (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator b
  have hg_lo_meas : Measurable g_lo := hb_meas.indicator measurableSet_Icc
  have hcos_mem_iff : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Real.cos θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ↔ θ ∈ Icc (Real.pi / 3) (2 * Real.pi / 3) := by
    intro θ hθ
    have hcos1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hθ_Icc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    have hp1_Icc : Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hp2_Icc : 2 * Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [mem_Icc, mem_Icc, ← hcos2, ← hcos1,
      Real.strictAntiOn_cos.le_iff_ge hp2_Icc hθ_Icc,
      Real.strictAntiOn_cos.le_iff_ge hθ_Icc hp1_Icc, and_comm]
  have hg_lo_int : IntegrableOn (fun θ : ℝ ↦ g_lo (Real.cos θ) * Real.sin θ)
      (Ioo 0 Real.pi) volume := by
    refine (hb_int.const_mul (3 / Real.pi)).mono'
      ((hg_lo_meas.comp Real.continuous_cos.measurable).mul
        Real.continuous_sin.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos_in : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
    have hb_pos : 0 ≤ b (Real.cos θ) := hb_nn _ hcos_in
    dsimp only [g_lo]
    by_cases hc_mem : Real.cos θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [indicator_of_mem hc_mem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb_pos hsin.le)]
      have hθ_ge : Real.pi / 3 ≤ θ := ((hcos_mem_iff θ hθ).mp hc_mem).1
      have h1 : 1 ≤ (3 / Real.pi) * θ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      calc b (Real.cos θ) * Real.sin θ
          ≤ ((3 / Real.pi) * θ) * (b (Real.cos θ) * Real.sin θ) :=
            le_mul_of_one_le_left (mul_nonneg hb_pos hsin.le) h1
        _ = (3 / Real.pi) * (θ * b (Real.cos θ) * Real.sin θ) := by ring
    · rw [indicator_of_notMem hc_mem, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hθ.1.le hb_pos) hsin.le)
  have hg_lo_ge : κ₀ ≤ ∫ θ in (0 : ℝ)..Real.pi, g_lo (Real.cos θ) * Real.sin θ := by
    have h_ind_eq : ∫ θ in (0 : ℝ)..Real.pi, g_lo (Real.cos θ) * Real.sin θ =
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), b (Real.cos θ) * Real.sin θ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : Real.pi / 3 ≤ 2 * Real.pi / 3),
        ← integral_Icc_eq_integral_Ioc]
      have h_eq_on : EqOn (fun θ ↦ g_lo (Real.cos θ) * Real.sin θ)
          ((Icc (Real.pi / 3) (2 * Real.pi / 3)).indicator
            (fun θ ↦ b (Real.cos θ) * Real.sin θ)) (Ioo 0 Real.pi) := by
        intro θ hθ
        dsimp only [g_lo]
        by_cases hc : Real.cos θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
        · rw [indicator_of_mem hc, indicator_of_mem ((hcos_mem_iff θ hθ).mp hc)]
        · rw [indicator_of_notMem hc, zero_mul,
            indicator_of_notMem (mt (hcos_mem_iff θ hθ).mpr hc)]
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq_on,
        setIntegral_indicator measurableSet_Icc]
      have h_inter : Ioo (0 : ℝ) Real.pi ∩ Icc (Real.pi / 3) (2 * Real.pi / 3) =
          Icc (Real.pi / 3) (2 * Real.pi / 3) :=
        inter_eq_right.mpr fun θ hθ ↦ ⟨lt_of_lt_of_le (by positivity) hθ.1,
          lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩
      rw [h_inter]
    linarith only [hb_κ0, h_ind_eq]
  let highSet : Set VelSpace3 :=
    {v : VelSpace3 | 1 + R₀ ^ 2 ≤ povznerDropRatio p * (1 + ‖v‖ ^ 2)}
  have h_high_meas : MeasurableSet highSet :=
    isClosed_le continuous_const
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))) |>.measurableSet
  let ballR₀ : Set VelSpace3 := Metric.closedBall (0 : VelSpace3) R₀
  have h_slice_le : ∀ z : VelSpace3 × VelSpace3,
      symmKernelSlice γ b (povznerBoundedTest p A) z ≤
        4 * Real.pi * povznerSublinearConst p * c₀ *
          (velPolyWeight p_sub z.1 * velPolyWeight 2 z.2 +
            velPolyWeight p_sub z.2 * velPolyWeight 2 z.1) -
        (Real.pi / 2) * povznerDropGap p * κ₀ *
          (highSet.indicator (povznerCapTest p A) z.1 *
            ballR₀.indicator (fun _ ↦ (1 : ℝ)) z.2) := by
    rintro ⟨v, vStar⟩
    have hgap_pos : 0 < povznerDropGap p := povznerDropGap_pos hp2
    have hC_pos : 0 < povznerSublinearConst p := povznerSublinearConst_pos hp2
    by_cases hv : v = vStar
    · subst hv
      have hz : symmKernelSlice γ b (povznerBoundedTest p A) (v, v) = 0 := by
        simp [symmKernelSlice, sigmaFactorizedKernel_def, Real.zero_rpow hγ0.ne']
      have h_disj : highSet.indicator (povznerCapTest p A) v *
          ballR₀.indicator (fun _ ↦ (1 : ℝ)) v = 0 := by
        by_cases h_in : v ∈ ballR₀
        · have hvR : ‖v‖ ≤ R₀ := by
            simpa [ballR₀, Metric.mem_closedBall, dist_zero_right] using h_in
          have h_sq : ‖v‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hvR 2
          have h_not : v ∉ highSet := by
            dsimp [highSet]
            intro hh
            nlinarith [hε_16]
          rw [indicator_of_notMem h_not, zero_mul]
        · rw [indicator_of_notMem h_in, mul_zero]
      rw [hz, h_disj, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hc₀)
        (add_nonneg (mul_nonneg (velPolyWeight_nonneg _ v) (velPolyWeight_nonneg _ v))
          (mul_nonneg (velPolyWeight_nonneg _ v) (velPolyWeight_nonneg _ v)))
    · obtain ⟨h_int_lhs, h_slice_eq⟩ :=
        integrable_and_symmKernelSlice_povznerBoundedTest_eq (p := p) hb_full hA0 hv
      rw [h_slice_eq]
      set n : VelSpace3 := relVelDir v vStar
      have hn : ‖n‖ = 1 := norm_relVelDir hv
      set g : ℝ → ℝ := fun s ↦ Real.arccos s * b s
      have hg_meas : Measurable g := Real.continuous_arccos.measurable.mul hb_meas
      have hg_int : IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ)
          (Ioo 0 Real.pi) volume :=
        hb_int.congr_fun (fun θ hθ ↦ by
          dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]) measurableSet_Ioo
      obtain ⟨hz_int, hz_eq⟩ := integrable_and_integral_toSphere_zonal hn hg_meas hg_int
      have hz_eq' : ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
          ∂(volume : Measure VelSpace3).toSphere = 2 * Real.pi * Ib := by
        dsimp only [Ib]
        rw [hz_eq, intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        dsimp only [g]; rw [Real.arccos_cos hθ.1.le hθ.2.le]
      obtain ⟨hz_lo_int, hz_lo_eq⟩ :=
        integrable_and_integral_toSphere_zonal hn hg_lo_meas hg_lo_int
      set W_g : ℝ := 2 * povznerSublinearConst p *
        (velPolyWeight p_sub v * velPolyWeight 2 vStar +
          velPolyWeight p_sub vStar * velPolyWeight 2 v)
      set W_d : ℝ := (1 / 4 : ℝ) * povznerDropGap p *
        (highSet.indicator (povznerCapTest p A) v * ballR₀.indicator (fun _ ↦ (1 : ℝ)) vStar)
      have h_pt_ae : ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1
          ∂(volume : Measure VelSpace3).toSphere,
          povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3) ≤
            W_g * g ⟪n, (σ : VelSpace3)⟫ - W_d * g_lo ⟪n, (σ : VelSpace3)⟫ := by
        filter_upwards [ae_inner_mem_Ioo_toSphere_vel hn] with σ hσ_in
        have hσ1 : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
        set c : ℝ := ⟪relVelDir v vStar, (σ : VelSpace3)⟫
        have hc_in : c ∈ Ioo (-1 : ℝ) 1 := hσ_in
        have hb_pos : 0 ≤ b c := hb_nn c hc_in
        set θ : ℝ := Real.arccos c
        have hθ0 : 0 < θ := Real.arccos_pos.mpr hc_in.2
        have hθpi : θ < Real.pi := Real.arccos_lt_pi.mpr hc_in.1
        obtain ⟨hd1, hd2, hd_th⟩ := abs_povznerAzimuthalDev_bounds hv hσ1
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          2 * Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) *
            Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) at hd1
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          2 * Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) *
            Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) at hd2
        change |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
          θ * Real.sqrt (‖v‖ ^ 2 * ‖vStar‖ ^ 2) at hd_th
        have h_gain_bound :
            ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
              ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                (povznerAzimuthalDev v vStar (σ : VelSpace3)) ≤ W_g * θ := by
          rcases le_total (‖vStar‖ ^ 2) (‖v‖ ^ 2) with hxx | hxx
          · have hr_le := norm_sub_le_two_one_add_sq_rpow_max hxx
            have hs1 := povznerSymmSecondDiff_sublinear_le hp2 hA0 (sq_nonneg ‖vStar‖) hxx
              (by linarith only [hc_in.1]) (by linarith only [hc_in.2]) (by ring) hθ0 hθpi hd1 hd_th
              (norm_nonneg _) hr_le hγ0 hγ1
            have hs2 := povznerSymmSecondDiff_sublinear_le hp2 hA0 (sq_nonneg ‖vStar‖) hxx
              (by linarith only [hc_in.2]) (by linarith only [hc_in.1]) (by ring) hθ0 hθpi hd2 hd_th
              (norm_nonneg _) hr_le hγ0 hγ1
            rw [← hw_sub_eq v, ← velPolyWeight_two vStar] at hs1 hs2
            have hY_nn : 0 ≤ povznerSublinearConst p * θ *
                velPolyWeight p_sub vStar * velPolyWeight 2 v :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hθ0.le) (velPolyWeight_nonneg _ vStar))
                (velPolyWeight_nonneg _ v)
            have hW_eq : W_g * θ =
                2 * (povznerSublinearConst p * θ *
                  velPolyWeight p_sub v * velPolyWeight 2 vStar +
                  povznerSublinearConst p * θ *
                  velPolyWeight p_sub vStar * velPolyWeight 2 v) := by
              dsimp only [W_g]; ring
            rw [hW_eq]
            linarith only [hs1, hs2, hY_nn]
          · have hr_le : ‖v - vStar‖ ≤ 2 * (1 + ‖vStar‖ ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [norm_sub_rev]; exact norm_sub_le_two_one_add_sq_rpow_max hxx
            have hd1' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                2 * Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) *
                  Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) := by
              calc |povznerAzimuthalDev v vStar (σ : VelSpace3)|
                  ≤ 2 * Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) *
                      Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) := hd1
                _ = 2 * Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) *
                      Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) := by ring
            have hd2' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                2 * Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) *
                  Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) := by
              calc |povznerAzimuthalDev v vStar (σ : VelSpace3)|
                  ≤ 2 * Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) *
                      Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) := hd2
                _ = 2 * Real.sqrt (((1 + c) / 2) * ‖vStar‖ ^ 2) *
                      Real.sqrt (((1 - c) / 2) * ‖v‖ ^ 2) := by ring
            have hd_th' : |povznerAzimuthalDev v vStar (σ : VelSpace3)| ≤
                θ * Real.sqrt (‖vStar‖ ^ 2 * ‖v‖ ^ 2) := by
              simpa only [mul_comm (‖v‖ ^ 2)] using hd_th
            have hs1 := povznerSymmSecondDiff_sublinear_le hp2 hA0 (sq_nonneg ‖v‖) hxx
              (by linarith only [hc_in.2]) (by linarith only [hc_in.1]) (by ring) hθ0 hθpi
              hd1' hd_th' (norm_nonneg _) hr_le hγ0 hγ1
            have hs2 := povznerSymmSecondDiff_sublinear_le hp2 hA0 (sq_nonneg ‖v‖) hxx
              (by linarith only [hc_in.1]) (by linarith only [hc_in.2]) (by ring) hθ0 hθpi
              hd2' hd_th' (norm_nonneg _) hr_le hγ0 hγ1
            rw [add_comm (((1 - c) / 2) * ‖vStar‖ ^ 2), ← hw_sub_eq vStar,
              ← velPolyWeight_two v] at hs1
            rw [add_comm (((1 + c) / 2) * ‖vStar‖ ^ 2), ← hw_sub_eq vStar,
              ← velPolyWeight_two v] at hs2
            have hY_nn : 0 ≤ povznerSublinearConst p * θ *
                velPolyWeight p_sub v * velPolyWeight 2 vStar :=
              mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hθ0.le) (velPolyWeight_nonneg _ v))
                (velPolyWeight_nonneg _ vStar)
            have hW_eq : W_g * θ =
                2 * (povznerSublinearConst p * θ *
                  velPolyWeight p_sub v * velPolyWeight 2 vStar +
                  povznerSublinearConst p * θ *
                  velPolyWeight p_sub vStar * velPolyWeight 2 v) := by
              dsimp only [W_g]; ring
            rw [hW_eq]
            linarith only [hs1, hs2, hY_nn]
        have h_drop_lower : W_d * g_lo ⟪n, (σ : VelSpace3)⟫ ≤
            ‖v - vStar‖ ^ γ * b c *
              povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) := by
          have hdrop_nn : 0 ≤ povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) :=
            povznerMidpointDrop_nonneg hp2 hA0 (by linarith only [hc_in.2])
              (by linarith only [hc_in.1])
          have hr_nn : 0 ≤ ‖v - vStar‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
          change W_d * g_lo c ≤ _
          by_cases h_coerc : v ∈ highSet ∧ vStar ∈ ballR₀ ∧ c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
          · obtain ⟨hv_hi, hvS_in, hc_mem⟩ := h_coerc
            dsimp only [W_d, g_lo]
            rw [indicator_of_mem hv_hi, indicator_of_mem hvS_in, indicator_of_mem hc_mem, mul_one]
            have hvS_R : ‖vStar‖ ≤ R₀ := by
              simpa [ballR₀, Metric.mem_closedBall, dist_zero_right] using hvS_in
            have hvS_sq : ‖vStar‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg vStar) hvS_R 2
            have hv_hi' : 1 + R₀ ^ 2 ≤ povznerDropRatio p * (1 + ‖v‖ ^ 2) := hv_hi
            have hv_ge : 16 * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right hε_16
                (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
              linarith only [hv_hi', hm]
            have hv_norm_ge : 4 * R₀ ≤ ‖v‖ := by
              have hsq : (4 * R₀) ^ 2 ≤ ‖v‖ ^ 2 := by
                have h16 : (4 * R₀) ^ 2 = 16 * R₀ ^ 2 := by ring
                linarith only [hv_ge, h16]
              nlinarith [norm_nonneg v, hR₀, hsq]
            have hr_ge_one : 1 ≤ ‖v - vStar‖ := by
              have htri : ‖v‖ - ‖vStar‖ ≤ ‖v - vStar‖ := norm_sub_norm_le v vStar
              linarith only [htri, hv_norm_ge, hvS_R, hR₀]
            have hr_half : (1 / 2 : ℝ) ≤ ‖v - vStar‖ ^ γ := by
              have h_two_neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-γ₀) := by
                rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
                exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hγ₀1)
              have h_neg_one : (2 : ℝ) ^ (-γ₀) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith only [hγ₀])
              have h_one_pow : 1 ≤ ‖v - vStar‖ ^ γ₀ := Real.one_le_rpow hr_ge_one hγ₀.le
              have h_gam : ‖v - vStar‖ ^ γ₀ ≤ ‖v - vStar‖ ^ γ :=
                Real.rpow_le_rpow_of_exponent_le hr_ge_one hγ₀_le
              exact h_two_neg.trans (h_neg_one.trans (h_one_pow.trans h_gam))
            have hdrop_ge := povznerMidpointDrop_ge_cap (A := A) (v := v) (τ := (1 - c) / 2) hp2
              (sq_nonneg ‖vStar‖) (by linarith only [hc_mem.2]) (by linarith only [hc_mem.1])
              (by linarith only [hvS_sq, hv_hi'])
              (by linarith only [hvS_sq, hA_sep])
            have hcap_nn : 0 ≤ povznerCapTest p A v := (povznerCapTest_bounds hp2 hA0 v).1
            calc
              (1 / 4 : ℝ) * povznerDropGap p * povznerCapTest p A v * b c
                = (1 / 2 : ℝ) * b c * ((povznerDropGap p / 2) * povznerCapTest p A v) := by ring
              _ ≤ (‖v - vStar‖ ^ γ * b c) *
                    povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hr_half hb_pos) hdrop_ge
                    (mul_nonneg (by positivity) hcap_nn) (mul_nonneg hr_nn hb_pos)
          · have h_zero_lhs : W_d * g_lo c = 0 := by
              dsimp only [W_d, g_lo]
              by_cases h1 : v ∈ highSet
              · by_cases h2 : vStar ∈ ballR₀
                · have h3 : c ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun h3 ↦ h_coerc ⟨h1, h2, h3⟩
                  rw [indicator_of_notMem h3, mul_zero]
                · rw [indicator_of_notMem h2, mul_zero, mul_zero, zero_mul]
              · rw [indicator_of_notMem h1, zero_mul, mul_zero, zero_mul]
            rw [h_zero_lhs]
            exact mul_nonneg (mul_nonneg hr_nn hb_pos) hdrop_nn
        have h1 : b c * (‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
              (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
              (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
            ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
              (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
              (povznerAzimuthalDev v vStar (σ : VelSpace3))) ≤ W_g * g ⟪n, (σ : VelSpace3)⟫ := by
          calc _ ≤ b c * (W_g * θ) := mul_le_mul_of_nonneg_left h_gain_bound hb_pos
            _ = W_g * g ⟪n, (σ : VelSpace3)⟫ := by dsimp [g, θ, n, c]; ring
        unfold povznerAxialIntegrand
        change ‖v - vStar‖ ^ γ * b c * (_ + _ - _) ≤ _
        calc
          ‖v - vStar‖ ^ γ * b c *
              (povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
                povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) -
                povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2))
            = b c * (‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 + c) / 2) * ‖v‖ ^ 2 + ((1 - c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3)) +
                ‖v - vStar‖ ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A)
                  (((1 - c) / 2) * ‖v‖ ^ 2 + ((1 + c) / 2) * ‖vStar‖ ^ 2)
                  (povznerAzimuthalDev v vStar (σ : VelSpace3))) -
              ‖v - vStar‖ ^ γ * b c *
                povznerMidpointDrop p A (‖v‖ ^ 2) (‖vStar‖ ^ 2) ((1 - c) / 2) := by ring
          _ ≤ W_g * g ⟪n, (σ : VelSpace3)⟫ - W_d * g_lo ⟪n, (σ : VelSpace3)⟫ :=
              sub_le_sub h1 h_drop_lower
      have h_int_bound := integral_mono_ae h_int_lhs
        ((hz_int.const_mul W_g).sub (hz_lo_int.const_mul W_d)) h_pt_ae
      dsimp only [Pi.sub_apply] at h_int_bound
      rw [integral_sub (hz_int.const_mul W_g) (hz_lo_int.const_mul W_d),
        integral_const_mul, integral_const_mul, hz_eq', hz_lo_eq] at h_int_bound
      have hWg_nn : 0 ≤ W_g := by
        dsimp only [W_g]
        exact mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (velPolyWeight_nonneg _ v) (velPolyWeight_nonneg _ vStar))
            (mul_nonneg (velPolyWeight_nonneg _ vStar) (velPolyWeight_nonneg _ v)))
      have hWd_nn : 0 ≤ W_d := by
        dsimp only [W_d]
        exact mul_nonneg (by positivity)
          (mul_nonneg (indicator_nonneg (fun w _ ↦ (povznerCapTest_bounds hp2 hA0 w).1) v)
            (indicator_nonneg (fun _ _ ↦ zero_le_one) vStar))
      have h_gain_c0 : W_g * (2 * Real.pi * Ib) ≤ W_g * (2 * Real.pi * c₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_c0 (by positivity)) hWg_nn
      have h_drop_κ0 : W_d * (2 * Real.pi * κ₀) ≤
          W_d * (2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, g_lo (Real.cos θ) * Real.sin θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_lo_ge (by positivity)) hWd_nn
      calc
        (∫ σ : Metric.sphere (0 : VelSpace3) 1,
            povznerAxialIntegrand γ p A b v vStar (σ : VelSpace3)
            ∂(volume : Measure VelSpace3).toSphere)
          ≤ W_g * (2 * Real.pi * c₀) - W_d * (2 * Real.pi * κ₀) :=
            h_int_bound.trans (sub_le_sub h_gain_c0 h_drop_κ0)
        _ = 4 * Real.pi * povznerSublinearConst p * c₀ *
              (velPolyWeight p_sub v * velPolyWeight 2 vStar +
                velPolyWeight p_sub vStar * velPolyWeight 2 v) -
            (Real.pi / 2) * povznerDropGap p * κ₀ *
              (highSet.indicator (povznerCapTest p A) v *
                ballR₀.indicator (fun _ ↦ (1 : ℝ)) vStar) := by
            dsimp only [W_g, W_d]; ring
  -- Integrate slice inequality over ℝ³ × ℝ³
  have h_wsub_int : Integrable (fun v ↦ u v * velPolyWeight p_sub v) :=
    (memWeightedVelL1_iff p_sub u).mp hu_sub
  have h_w2_int : Integrable (fun v ↦ u v * velPolyWeight 2 v) :=
    (memWeightedVelL1_iff 2 u).mp hu_l2
  have h_cap_int : Integrable (fun v ↦ povznerCapTest p A v * u v) := by
    have hc1 := isBoundedC1Vel_povznerCapTest (p := p) hA0
    obtain ⟨M, _, hM⟩ := hc1.2.1
    exact (hu_l2.integrable zero_le_two).bdd_mul hc1.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have h_high_cap_int : Integrable (fun v ↦ highSet.indicator (povznerCapTest p A) v * u v) := by
    have h_ind_eq : (fun v ↦ highSet.indicator (povznerCapTest p A) v * u v) =
        highSet.indicator (fun v ↦ povznerCapTest p A v * u v) := by
      ext v; by_cases hv : v ∈ highSet <;> simp [hv]
    rw [h_ind_eq]
    exact h_cap_int.indicator h_high_meas
  have h_ball_u_int : Integrable (fun v ↦ ballR₀.indicator (fun _ ↦ (1 : ℝ)) v * u v) := by
    have h_ind_eq : (fun v ↦ ballR₀.indicator (fun _ ↦ (1 : ℝ)) v * u v) =
        ballR₀.indicator u := by
      ext v; by_cases hv : v ∈ ballR₀ <;> simp [hv]
    rw [h_ind_eq]
    exact (hu_l2.integrable zero_le_two).indicator measurableSet_closedBall
  set K_g : ℝ := 4 * Real.pi * povznerSublinearConst p * c₀
  set K_d : ℝ := (Real.pi / 2) * povznerDropGap p * κ₀
  have h_rhs1_int : Integrable (fun z : VelSpace3 × VelSpace3 ↦
      K_g * ((u z.1 * velPolyWeight p_sub z.1) * (u z.2 * velPolyWeight 2 z.2) +
        (u z.1 * velPolyWeight 2 z.1) * (u z.2 * velPolyWeight p_sub z.2)))
      (volume.prod volume) :=
    ((h_wsub_int.mul_prod h_w2_int).add (h_w2_int.mul_prod h_wsub_int)).const_mul K_g
  have h_rhs2_int : Integrable (fun z : VelSpace3 × VelSpace3 ↦
      K_d * ((highSet.indicator (povznerCapTest p A) z.1 * u z.1) *
        (ballR₀.indicator (fun _ ↦ (1 : ℝ)) z.2 * u z.2)))
      (volume.prod volume) :=
    (h_high_cap_int.mul_prod h_ball_u_int).const_mul K_d
  have hu_prod_nn := ae_mul_nonneg_prod hu_nn
  have h_prod_le : (∫ z : VelSpace3 × VelSpace3,
      symmKernelSlice γ b (povznerBoundedTest p A) z * u z.1 * u z.2 ∂(volume.prod volume)) ≤
      ∫ z : VelSpace3 × VelSpace3,
        (K_g * ((u z.1 * velPolyWeight p_sub z.1) * (u z.2 * velPolyWeight 2 z.2) +
            (u z.1 * velPolyWeight 2 z.1) * (u z.2 * velPolyWeight p_sub z.2)) -
          K_d * ((highSet.indicator (povznerCapTest p A) z.1 * u z.1) *
            (ballR₀.indicator (fun _ ↦ (1 : ℝ)) z.2 * u z.2)))
        ∂(volume.prod volume) := by
    refine integral_mono_ae h_lhs_int (h_rhs1_int.sub h_rhs2_int) ?_
    filter_upwards [hu_prod_nn] with z hz_nn
    calc
      symmKernelSlice γ b (povznerBoundedTest p A) z * u z.1 * u z.2
        = symmKernelSlice γ b (povznerBoundedTest p A) z * (u z.1 * u z.2) := by ring
      _ ≤ (K_g * (velPolyWeight p_sub z.1 * velPolyWeight 2 z.2 +
              velPolyWeight p_sub z.2 * velPolyWeight 2 z.1) -
            K_d * (highSet.indicator (povznerCapTest p A) z.1 *
              ballR₀.indicator (fun _ ↦ (1 : ℝ)) z.2)) * (u z.1 * u z.2) :=
          mul_le_mul_of_nonneg_right (h_slice_le z) hz_nn
      _ = K_g * ((u z.1 * velPolyWeight p_sub z.1) * (u z.2 * velPolyWeight 2 z.2) +
              (u z.1 * velPolyWeight 2 z.1) * (u z.2 * velPolyWeight p_sub z.2)) -
            K_d * ((highSet.indicator (povznerCapTest p A) z.1 * u z.1) *
              (ballR₀.indicator (fun _ ↦ (1 : ℝ)) z.2 * u z.2)) := by ring
  have h_wsub_norm : (∫ v, u v * velPolyWeight p_sub v) = weightedVelL1Norm p_sub u := by
    rw [weightedVelL1Norm_def]
    exact integral_congr_ae (hu_nn.mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
  have h_w2_norm : (∫ v, u v * velPolyWeight 2 v) = weightedVelL1Norm 2 u := by
    rw [weightedVelL1Norm_def]
    exact integral_congr_ae (hu_nn.mono fun v hv ↦ by dsimp only; rw [abs_of_nonneg hv])
  have h_ball_eq : (∫ v, ballR₀.indicator (fun _ ↦ (1 : ℝ)) v * u v) =
      ∫ v in ballR₀, u v := by
    rw [← integral_indicator (s := ballR₀) measurableSet_closedBall]
    congr 1; ext v
    by_cases hv : v ∈ ballR₀
    · rw [indicator_of_mem hv, one_mul, indicator_of_mem hv]
    · rw [indicator_of_notMem hv, zero_mul, indicator_of_notMem hv]
  have h_high_nn : 0 ≤ ∫ v, highSet.indicator (povznerCapTest p A) v * u v :=
    integral_nonneg_of_ae (hu_nn.mono fun v hv ↦
      mul_nonneg (indicator_nonneg (fun w _ ↦ (povznerCapTest_bounds hp2 hA0 w).1) v) hv)
  have h_high_ge : (∫ v, povznerCapTest p A v * u v) -
      ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * (∫ v, u v) ≤
      ∫ v, highSet.indicator (povznerCapTest p A) v * u v := by
    have hu_int : Integrable u := hu_l2.integrable zero_le_two
    set C_low : ℝ := ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2)
    have h_pt : ∀ᵐ v : VelSpace3 ∂volume,
        povznerCapTest p A v * u v - C_low * u v ≤
          highSet.indicator (povznerCapTest p A) v * u v := by
      filter_upwards [hu_nn] with v hv_nn
      by_cases hv_hi : v ∈ highSet
      · rw [indicator_of_mem hv_hi]
        have hC_nn : 0 ≤ C_low * u v := mul_nonneg (by positivity) hv_nn
        linarith only [hC_nn]
      · rw [indicator_of_notMem hv_hi, zero_mul]
        have hv_lt : 1 + ‖v‖ ^ 2 < (1 + R₀ ^ 2) / povznerDropRatio p := by
          dsimp [highSet] at hv_hi
          push Not at hv_hi
          rwa [lt_div_iff₀ hε_pos, mul_comm]
        have hcap_le : povznerCapTest p A v ≤ C_low := by
          calc povznerCapTest p A v ≤ velPolyWeight p v :=
                ((povznerCapTest_bounds hp2 hA0 v).2).trans (min_le_left _ _)
            _ = (1 + ‖v‖ ^ 2) ^ (p / 2) := velPolyWeight_def p v
            _ ≤ C_low := Real.rpow_le_rpow (by positivity) hv_lt.le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hcap_le hv_nn
        linarith only [hmul]
    have h_int_mono := integral_mono_ae (h_cap_int.sub (hu_int.const_mul C_low)) h_high_cap_int h_pt
    dsimp only [Pi.sub_apply] at h_int_mono
    rwa [integral_sub h_cap_int (hu_int.const_mul C_low), integral_const_mul] at h_int_mono
  have hKd_nn : 0 ≤ K_d := by
    dsimp only [K_d]
    exact mul_nonneg (mul_nonneg (by positivity) (povznerDropGap_pos hp2).le) hκ₀
  have h_drop_step1 : K_d * m_lo *
      ((∫ v, povznerCapTest p A v * u v) -
        ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v) ≤
      K_d * ((∫ v, highSet.indicator (povznerCapTest p A) v * u v) *
        ∫ v in ballR₀, u v) := by
    calc
      K_d * m_lo *
          ((∫ v, povznerCapTest p A v * u v) -
            ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v)
        ≤ K_d * m_lo * (∫ v, highSet.indicator (povznerCapTest p A) v * u v) :=
          mul_le_mul_of_nonneg_left h_high_ge (mul_nonneg hKd_nn hm_lo0)
      _ ≤ K_d * (∫ v in ballR₀, u v) *
            (∫ v, highSet.indicator (povznerCapTest p A) v * u v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_lo hKd_nn) h_high_nn
      _ = K_d * ((∫ v, highSet.indicator (povznerCapTest p A) v * u v) *
            ∫ v in ballR₀, u v) := by ring
  rw [h_lhs_eq]
  rw [integral_sub h_rhs1_int h_rhs2_int, integral_const_mul, integral_const_mul,
    integral_add (h_wsub_int.mul_prod h_w2_int) (h_w2_int.mul_prod h_wsub_int),
    integral_prod_mul (fun v ↦ u v * velPolyWeight p_sub v) (fun v ↦ u v * velPolyWeight 2 v),
    integral_prod_mul (fun v ↦ u v * velPolyWeight 2 v) (fun v ↦ u v * velPolyWeight p_sub v),
    integral_prod_mul (fun v ↦ highSet.indicator (povznerCapTest p A) v * u v)
      (fun v ↦ ballR₀.indicator (fun _ ↦ (1 : ℝ)) v * u v),
    h_wsub_norm, h_w2_norm, h_ball_eq] at h_prod_le
  have h_half := mul_le_mul_of_nonneg_left h_prod_le (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have h_alg : (1 / 2 : ℝ) *
      (K_g * (weightedVelL1Norm p_sub u * weightedVelL1Norm 2 u +
          weightedVelL1Norm 2 u * weightedVelL1Norm p_sub u) -
        K_d * ((∫ v, highSet.indicator (povznerCapTest p A) v * u v) * ∫ v in ballR₀, u v)) ≤
      4 * Real.pi * povznerSublinearConst p * c₀ * weightedVelL1Norm 2 u *
          weightedVelL1Norm p_sub u -
        (Real.pi / 4) * povznerDropGap p * κ₀ * m_lo *
          ((∫ v, povznerCapTest p A v * u v) -
            ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v) := by
    have h_drop_half : (Real.pi / 4) * povznerDropGap p * κ₀ * m_lo *
        ((∫ v, povznerCapTest p A v * u v) -
          ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v) ≤
        (1 / 2 : ℝ) * (K_d * ((∫ v, highSet.indicator (povznerCapTest p A) v * u v) *
          ∫ v in ballR₀, u v)) := by
      calc (Real.pi / 4) * povznerDropGap p * κ₀ * m_lo *
            ((∫ v, povznerCapTest p A v * u v) -
              ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v)
          = (1 / 2 : ℝ) * (K_d * m_lo *
              ((∫ v, povznerCapTest p A v * u v) -
                ((1 + R₀ ^ 2) / povznerDropRatio p) ^ (p / 2) * ∫ v, u v)) := by
            dsimp only [K_d]; ring
        _ ≤ (1 / 2 : ℝ) * (K_d * ((∫ v, highSet.indicator (povznerCapTest p A) v * u v) *
              ∫ v in ballR₀, u v)) :=
            mul_le_mul_of_nonneg_left h_drop_step1 (by positivity)
    have h_gain_half : (1 / 2 : ℝ) * (K_g *
        (weightedVelL1Norm p_sub u * weightedVelL1Norm 2 u +
          weightedVelL1Norm 2 u * weightedVelL1Norm p_sub u)) =
        4 * Real.pi * povznerSublinearConst p * c₀ * weightedVelL1Norm 2 u *
          weightedVelL1Norm p_sub u := by
      dsimp only [K_g]; ring
    linarith only [h_drop_half, h_gain_half]
  exact h_half.trans h_alg

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
