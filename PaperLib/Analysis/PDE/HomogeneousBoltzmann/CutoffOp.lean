/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic
public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.BiSpeciesCollision

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Bilinear Cutoff Collision Operator

Pointwise bilinear cutoff collision operators, $L^1(\mathbb{R}^3)$ integrability, sharp
$2 C_b \|u\|_{L^1_2} \|w\|_{L^1_2}$ bounds, weak pairing identities, and bilinear difference
decomposition for cutoff hard-potential kernels under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoffGainOp`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoffLossOp`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoffCollisionOp`: bilinear cutoff gain, loss, and
  collision operators.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integrable_cutoffCollisionOp`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_abs_cutoffCollisionOp_le`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_cutoffCollisionOp_mul_eq`: $L^1$ bounds and
  weak pairing identity.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoffCollisionOp_sub_self_ae`: bilinear difference
  decomposition $Q(u, u) - Q(w, w) = Q(u - w, u) + Q(w, u - w)$ almost everywhere.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff Convolution

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Bilinear cutoff collision operators and elementary bounds -/

/-- Total spherical angular mass $C_b = 2\pi \int_0^\pi b(\cos\theta)\sin\theta\,d\theta$. -/
def cutoffSphMass (b : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, b (Real.cos θ) * Real.sin θ

lemma cutoffSphMass_def (b : ℝ → ℝ) :
    cutoffSphMass b = 2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, b (Real.cos θ) * Real.sin θ := by
  rfl

lemma cutoffSphMass_nonneg {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b) :
    0 ≤ cutoffSphMass b := by
  rw [cutoffSphMass_def]
  refine mul_nonneg (by positivity) ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
  have hcos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
    rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
  exact mul_nonneg (hb.2.2.2.1 _ hcos) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

lemma norm_sub_rpow_le_velPolyWeight_two_mul {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (v vStar : VelSpace3) :
    ‖v - vStar‖ ^ γ ≤ velPolyWeight 2 v * velPolyWeight 2 vStar := by
  have h1 : ‖v - vStar‖ ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
  have hsum : ‖v - vStar‖ ≤ (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) := by
    nlinarith [sq_nonneg (‖v‖ - 1 / 2), sq_nonneg (‖vStar‖ - 1 / 2),
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖vStar‖)]
  have hge1 : 1 ≤ (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) := by
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖vStar‖]
  calc
    ‖v - vStar‖ ^ γ ≤ ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) hsum hγ0.le
    _ ≤ ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 hγ1
    _ = velPolyWeight 2 v * velPolyWeight 2 vStar := by
      rw [Real.rpow_one, velPolyWeight_two, velPolyWeight_two]

lemma norm_sub_rpow_le_velPolyWeight_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (v vStar : VelSpace3) :
    ‖v - vStar‖ ^ γ ≤ velPolyWeight 2 v + velPolyWeight γ vStar := by
  have hsub : ‖v - vStar‖ ^ γ ≤ ‖v‖ ^ γ + ‖vStar‖ ^ γ := by
    have h1 : ‖v - vStar‖ ^ γ ≤ (‖v‖ + ‖vStar‖) ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v vStar) hγ0.le
    refine h1.trans ?_
    by_cases hs : ‖v‖ + ‖vStar‖ = 0
    · have hv0 : ‖v‖ = 0 := le_antisymm (by linarith [norm_nonneg vStar]) (norm_nonneg v)
      have hvS0 : ‖vStar‖ = 0 := le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg vStar)
      rw [hs, hv0, hvS0, Real.zero_rpow hγ0.ne', add_zero]
    · have hspos : 0 < ‖v‖ + ‖vStar‖ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
      have hr1 : ‖v‖ / (‖v‖ + ‖vStar‖) ≤ (‖v‖ / (‖v‖ + ‖vStar‖)) ^ γ := by
        have hle1 : ‖v‖ / (‖v‖ + ‖vStar‖) ≤ 1 :=
          (div_le_one hspos).mpr (by linarith [norm_nonneg vStar])
        exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hle1 hγ0.le hγ1 |> fun h ↦ by
          simpa using h
      have hr2 : ‖vStar‖ / (‖v‖ + ‖vStar‖) ≤ (‖vStar‖ / (‖v‖ + ‖vStar‖)) ^ γ := by
        have hle1 : ‖vStar‖ / (‖v‖ + ‖vStar‖) ≤ 1 :=
          (div_le_one hspos).mpr (by linarith [norm_nonneg v])
        exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hle1 hγ0.le hγ1 |> fun h ↦ by
          simpa using h
      rw [Real.div_rpow (norm_nonneg _) hspos.le] at hr1 hr2
      have hsum : (1 : ℝ) ≤ (‖v‖ ^ γ + ‖vStar‖ ^ γ) / (‖v‖ + ‖vStar‖) ^ γ := by
        have h1' : ‖v‖ / (‖v‖ + ‖vStar‖) + ‖vStar‖ / (‖v‖ + ‖vStar‖) = 1 := by
          rw [← add_div, div_self hs]
        linarith [add_div (‖v‖ ^ γ) (‖vStar‖ ^ γ) ((‖v‖ + ‖vStar‖) ^ γ)]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hspos γ)).mp hsum |> fun h ↦ by linarith
  have hv_le : ‖v‖ ^ γ ≤ velPolyWeight γ v := by
    rw [velPolyWeight_def, show ‖v‖ ^ γ = (‖v‖ ^ 2) ^ (γ / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v)]; ring_nf]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  have hvS_le : ‖vStar‖ ^ γ ≤ velPolyWeight γ vStar := by
    rw [velPolyWeight_def, show ‖vStar‖ ^ γ = (‖vStar‖ ^ 2) ^ (γ / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg vStar)]; ring_nf]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  exact hsub.trans (add_le_add (hv_le.trans (velPolyWeight_mono (by linarith) v)) hvS_le)

/-- Bilinear cutoff collisional gain operator $Q^+_{\gamma, b}(u, w)$. -/
def cutoffGainOp (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) : ℝ :=
  ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
    ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
      u (sigmaPostVel v vStar (σ : VelSpace3)) * w (sigmaPostVelStar v vStar (σ : VelSpace3))
    ∂(volume : Measure VelSpace3).toSphere

/-- Bilinear cutoff collisional loss operator $Q^-_{\gamma, b}(u, w)$. -/
def cutoffLossOp (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) : ℝ :=
  u v * ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
    ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ * w vStar
    ∂(volume : Measure VelSpace3).toSphere

/-- Full bilinear cutoff Boltzmann collision operator $Q_{\gamma, b}(u, w) = Q^+ - Q^-$. -/
def cutoffCollisionOp (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) : ℝ :=
  cutoffGainOp γ b u w v - cutoffLossOp γ b u w v

lemma cutoffGainOp_def (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffGainOp γ b u w v =
      ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
          u (sigmaPostVel v vStar (σ : VelSpace3)) * w (sigmaPostVelStar v vStar (σ : VelSpace3))
        ∂(volume : Measure VelSpace3).toSphere := by rfl

lemma cutoffLossOp_def (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffLossOp γ b u w v =
      u v * ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ * w vStar
        ∂(volume : Measure VelSpace3).toSphere := by rfl

lemma cutoffCollisionOp_def (γ : ℝ) (b : ℝ → ℝ) (u w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffCollisionOp γ b u w v = cutoffGainOp γ b u w v - cutoffLossOp γ b u w v := by rfl

@[simp]
lemma cutoffGainOp_zero_left (γ : ℝ) (b : ℝ → ℝ) (w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffGainOp γ b 0 w v = 0 := by
  simp [cutoffGainOp_def]

@[simp]
lemma cutoffGainOp_zero_right (γ : ℝ) (b : ℝ → ℝ) (u : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffGainOp γ b u 0 v = 0 := by
  simp [cutoffGainOp_def]

@[simp]
lemma cutoffLossOp_zero_left (γ : ℝ) (b : ℝ → ℝ) (w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffLossOp γ b 0 w v = 0 := by
  simp [cutoffLossOp_def]

@[simp]
lemma cutoffLossOp_zero_right (γ : ℝ) (b : ℝ → ℝ) (u : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffLossOp γ b u 0 v = 0 := by
  simp [cutoffLossOp_def]

@[simp]
lemma cutoffCollisionOp_zero_left (γ : ℝ) (b : ℝ → ℝ) (w : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffCollisionOp γ b 0 w v = 0 := by
  simp [cutoffCollisionOp_def]

@[simp]
lemma cutoffCollisionOp_zero_right (γ : ℝ) (b : ℝ → ℝ) (u : VelSpace3 → ℝ) (v : VelSpace3) :
    cutoffCollisionOp γ b u 0 v = 0 := by
  simp [cutoffCollisionOp_def]

/-! ### 2. Triple integrability, $L^1$ bounds, and weak pairing -/

private lemma ae_ne_velProd :
    ∀ᵐ p : VelSpace3 × VelSpace3 ∂(volume.prod volume), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hset : {p : VelSpace3 × VelSpace3 | ¬p.1 ≠ p.2} =
      {p : VelSpace3 × VelSpace3 | p.1 = p.2} := by ext p; simp
  rw [hset]
  have hmeas : MeasurableSet {p : VelSpace3 × VelSpace3 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)).mpr ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  have hpre : Prod.mk x ⁻¹' {p : VelSpace3 × VelSpace3 | p.1 = p.2} = {x} := by
    ext y; simp [eq_comm]
  rw [hpre]
  simp

private lemma ae_inner_mem_Ioo_toSphere {n : VelSpace3} (hn : ‖n‖ = 1) :
    ∀ᵐ σ : Metric.sphere (0 : VelSpace3) 1 ∂(volume : Measure VelSpace3).toSphere,
      ⟪n, (σ : VelSpace3)⟫ ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff]
  let proj : Metric.sphere (0 : VelSpace3) 1 → ℝ := fun σ ↦ ⟪n, (σ : VelSpace3)⟫
  have hproj_meas : Measurable proj := (continuous_const.inner continuous_subtype_val).measurable
  have hset : {σ : Metric.sphere (0 : VelSpace3) 1 | ¬⟪n, (σ : VelSpace3)⟫ ∈ Ioo (-1 : ℝ) 1} =
      proj ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ := rfl
  rw [hset, ← Measure.map_apply hproj_meas measurableSet_Ioo.compl,
    map_inner_toSphere_velSpace3 hn]
  simp [Measure.restrict_apply measurableSet_Ioo.compl]

private lemma integrable_and_integral_abs_b_toSphere {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {n : VelSpace3} (hn : ‖n‖ = 1) :
    Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ b ⟪n, (σ : VelSpace3)⟫)
        (volume : Measure VelSpace3).toSphere ∧
      (∫ σ : Metric.sphere (0 : VelSpace3) 1, b ⟪n, (σ : VelSpace3)⟫
          ∂(volume : Measure VelSpace3).toSphere = cutoffSphMass b) ∧
      Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ |b ⟪n, (σ : VelSpace3)⟫|)
        (volume : Measure VelSpace3).toSphere ∧
      (∫ σ : Metric.sphere (0 : VelSpace3) 1, |b ⟪n, (σ : VelSpace3)⟫|
          ∂(volume : Measure VelSpace3).toSphere = cutoffSphMass b) := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_toSphere_zonal hn hb.2.2.1 hb.2.2.2.2.1
  have hae : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ |b ⟪n, (σ : VelSpace3)⟫|) =ᵐ[
      (volume : Measure VelSpace3).toSphere]
      fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ b ⟪n, (σ : VelSpace3)⟫ := by
    filter_upwards [ae_inner_mem_Ioo_toSphere hn] with σ hσ
    exact abs_of_nonneg (hb.2.2.2.1 _ hσ)
  exact ⟨hint, heq, hint.congr hae.symm, (integral_congr_ae hae).trans heq⟩

private lemma measurable_relVelDir_prod :
    Measurable (fun p : VelSpace3 × VelSpace3 ↦ relVelDir p.1 p.2) := by
  simp_rw [relVelDir_def]
  have hsub : Continuous (fun p : VelSpace3 × VelSpace3 ↦ p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  exact ((continuous_norm.comp hsub).measurable.inv).smul hsub.measurable

private lemma relVelDir_sigmaPostVel {v vStar σ : VelSpace3} (hne : v ≠ vStar) (hσ : ‖σ‖ = 1) :
    relVelDir (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ) = σ := by
  rw [relVelDir_def, sigmaPostVel_sub_sigmaPostVelStar, norm_smul,
    Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), one_smul]

private lemma sigmaPostVel_prePost_invol {v vStar σ : VelSpace3} (hne : v ≠ vStar) (hσ : ‖σ‖ = 1) :
    sigmaPostVel (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ) (relVelDir v vStar) = v := by
  rw [sigmaPostVel_def, sigmaPostVel_add_sigmaPostVelStar,
    norm_sigmaPostVel_sub_sigmaPostVelStar v vStar hσ, relVelDir_def, smul_smul]
  have hne' : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hcoeff : ‖v - vStar‖ / 2 * ‖v - vStar‖⁻¹ = (2 : ℝ)⁻¹ := by
    field_simp [hne']
  rw [hcoeff, ← smul_add]
  have hsum : (v + vStar) + (v - vStar) = (2 : ℝ) • v := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

private lemma sigmaPostVelStar_prePost_invol {v vStar σ : VelSpace3} (hne : v ≠ vStar)
    (hσ : ‖σ‖ = 1) :
    sigmaPostVelStar (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ)
      (relVelDir v vStar) = vStar := by
  rw [sigmaPostVelStar_def, sigmaPostVel_add_sigmaPostVelStar,
    norm_sigmaPostVel_sub_sigmaPostVelStar v vStar hσ, relVelDir_def, smul_smul]
  have hne' : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hcoeff : ‖v - vStar‖ / 2 * ‖v - vStar‖⁻¹ = (2 : ℝ)⁻¹ := by
    field_simp [hne']
  rw [hcoeff, ← smul_sub]
  have hdiff : (v + vStar) - (v - vStar) = (2 : ℝ) • vStar := by
    rw [two_smul]; abel
  rw [hdiff, smul_smul]
  norm_num

private lemma ae_sigmaPostVel_eq_of_ae_eq {u u' : VelSpace3 → ℝ} (h : u =ᵐ[volume] u') :
    ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
      u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) =
        u' (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) := by
  obtain ⟨N, hsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have h_lint :
      ∫⁻ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (biSpeciesPostVel 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) = 0 := by
    have hg : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.1) :=
      (measurable_const.indicator hNmeas).comp (measurable_fst.comp measurable_fst)
    rw [lintegral_biSpecies_prePost_involution (m₁ := 1) (m₂ := 1)
      (g := fun v _ _ ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) v) (by norm_num) hg]
    have hprod_meas : Measurable (fun z : (VelSpace3 × VelSpace3) ×
        Metric.sphere (0 : VelSpace3) 1 ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.1) :=
      (measurable_const.indicator hNmeas).comp (measurable_fst.comp measurable_fst)
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    have h_inner : ∀ p : VelSpace3 × VelSpace3,
        ∫⁻ _ : Metric.sphere (0 : VelSpace3) 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1
          ∂(volume : Measure VelSpace3).toSphere =
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          (volume : Measure VelSpace3).toSphere univ := fun _ ↦ lintegral_const _
    simp_rw [h_inner]
    have hf1 : Measurable (fun p : VelSpace3 × VelSpace3 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator hNmeas).comp measurable_fst
    rw [lintegral_mul_const _ hf1, lintegral_prod _ hf1.aemeasurable]
    have h_zero : ∫⁻ x : VelSpace3, ∫⁻ _ : VelSpace3,
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
      refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right hf1)).mpr ?_
      have haeN : ∀ᵐ x : VelSpace3, x ∉ N := by rw [ae_iff]; simpa using hNzero
      filter_upwards [haeN] with x hx
      simp [Set.indicator_of_notMem hx]
    rw [h_zero, zero_mul]
  have hmeas_post : Measurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (biSpeciesPostVel 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))) := by
    have hcont : Continuous (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) := by
      simp_rw [sigmaPostVel_def]; fun_prop
    simp_rw [biSpeciesPostVel_self_mass one_ne_zero]
    exact (measurable_const.indicator hNmeas).comp hcont.measurable
  have hae0 := (lintegral_eq_zero_iff hmeas_post).mp h_lint
  filter_upwards [hae0] with z hz
  rw [biSpeciesPostVel_self_mass one_ne_zero] at hz
  by_contra hne
  have hmem : sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3) ∈ N := hsub hne
  simp [Set.indicator_of_mem hmem] at hz

private lemma ae_sigmaPostVelStar_eq_of_ae_eq {w w' : VelSpace3 → ℝ} (h : w =ᵐ[volume] w') :
    ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
      w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) =
        w' (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) := by
  obtain ⟨N, hsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have h_lint :
      ∫⁻ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (biSpeciesPostVelStar 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) = 0 := by
    have hg : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.2) :=
      (measurable_const.indicator hNmeas).comp (measurable_snd.comp measurable_fst)
    rw [lintegral_biSpecies_prePost_involution (m₁ := 1) (m₂ := 1)
      (g := fun _ vStar _ ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) vStar) (by norm_num) hg]
    have hprod_meas : Measurable (fun z : (VelSpace3 × VelSpace3) ×
        Metric.sphere (0 : VelSpace3) 1 ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.2) :=
      (measurable_const.indicator hNmeas).comp (measurable_snd.comp measurable_fst)
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    have h_inner : ∀ p : VelSpace3 × VelSpace3,
        ∫⁻ _ : Metric.sphere (0 : VelSpace3) 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2
          ∂(volume : Measure VelSpace3).toSphere =
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
          (volume : Measure VelSpace3).toSphere univ := fun _ ↦ lintegral_const _
    simp_rw [h_inner]
    have hf2 : Measurable (fun p : VelSpace3 × VelSpace3 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) :=
      (measurable_const.indicator hNmeas).comp measurable_snd
    rw [lintegral_mul_const _ hf2, lintegral_prod _ hf2.aemeasurable]
    have h_zero : ∫⁻ _ : VelSpace3, ∫⁻ y : VelSpace3,
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
      have hy : ∫⁻ y : VelSpace3, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
        rw [lintegral_indicator hNmeas, setLIntegral_one]; exact hNzero
      simp [hy]
    rw [h_zero, zero_mul]
  have hmeas_post : Measurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦
      N.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (biSpeciesPostVelStar 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))) := by
    have hcont : Continuous (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) := by
      simp_rw [sigmaPostVelStar_def]; fun_prop
    simp_rw [biSpeciesPostVelStar_self_mass one_ne_zero]
    exact (measurable_const.indicator hNmeas).comp hcont.measurable
  have hae0 := (lintegral_eq_zero_iff hmeas_post).mp h_lint
  filter_upwards [hae0] with z hz
  rw [biSpeciesPostVelStar_self_mass one_ne_zero] at hz
  by_contra hne
  have hmem : sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3) ∈ N := hsub hne
  simp [Set.indicator_of_mem hmem] at hz

private lemma measurable_inner_relVelDir_sphere :
    Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
  continuous_inner.measurable.comp
    ((measurable_relVelDir_prod.comp measurable_fst).prodMk
      (continuous_subtype_val.measurable.comp measurable_snd))

private lemma integrable_cutoff_triple_envelope {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
          |u z.1.1| * |w z.1.2|)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
            |u z.1.1| * |w z.1.2|
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ≤
        cutoffSphMass b * weightedVelL1Norm 2 u * weightedVelL1Norm 2 w := by
  have hmeas_b : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫|) :=
    continuous_abs.measurable.comp (hb.2.2.1.comp measurable_inner_relVelDir_sphere)
  have hmeas_r : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ) :=
    ((continuous_norm.comp
      ((continuous_fst.sub continuous_snd).comp continuous_fst)).measurable).pow_const γ
  have hmeas_u : AEStronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦ |u z.1.1|)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    ((hu.aestronglyMeasurable.norm).comp_fst).comp_fst
  have hmeas_w : AEStronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦ |w z.1.2|)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    ((hw.aestronglyMeasurable.norm).comp_snd).comp_fst
  have haesm : AEStronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
          |u z.1.1| * |w z.1.2|)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    ((hmeas_r.aestronglyMeasurable.mul hmeas_b.aestronglyMeasurable).mul hmeas_u).mul hmeas_w
  have hdom : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      cutoffSphMass b * (|u p.1| * velPolyWeight 2 p.1) * (|w p.2| * velPolyWeight 2 p.2))
      (volume.prod volume) := by
    have hprod := hu.integrable_abs.mul_prod hw.integrable_abs
    simpa [mul_assoc] using hprod.const_mul (cutoffSphMass b)
  have h_ae_int : ∀ᵐ p : VelSpace3 × VelSpace3 ∂(volume.prod volume),
      Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        ‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|)
        (volume : Measure VelSpace3).toSphere := by
    filter_upwards [ae_ne_velProd] with p hp
    have hb_int := (integrable_and_integral_abs_b_toSphere hb (norm_relVelDir hp)).2.2.1
    have hrew : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        ‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|) =
        fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ (‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2|) *
          |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| := by ext σ; ring
    rw [hrew]
    exact hb_int.const_mul _
  have h_inner_eq : ∀ᵐ p : VelSpace3 × VelSpace3 ∂(volume.prod volume),
      (∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|‖
        ∂(volume : Measure VelSpace3).toSphere) =
        cutoffSphMass b * ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2| := by
    filter_upwards [ae_ne_velProd] with p hp
    have hb_eq := (integrable_and_integral_abs_b_toSphere hb (norm_relVelDir hp)).2.2.2
    have hrew : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        ‖‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|‖) =
        fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ (‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2|) *
          |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| := by
      ext σ
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    rw [hrew, integral_const_mul, hb_eq]
    ring
  have h_pt_le : ∀ p : VelSpace3 × VelSpace3,
      cutoffSphMass b * ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2| ≤
        cutoffSphMass b * (|u p.1| * velPolyWeight 2 p.1) * (|w p.2| * velPolyWeight 2 p.2) := by
    intro p
    have hr := norm_sub_rpow_le_velPolyWeight_two_mul hb.1 hb.2.1 p.1 p.2
    have hC := cutoffSphMass_nonneg hb
    calc
      cutoffSphMass b * ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2|
        = cutoffSphMass b * |u p.1| * |w p.2| * ‖p.1 - p.2‖ ^ γ := by ring
      _ ≤ cutoffSphMass b * |u p.1| * |w p.2| * (velPolyWeight 2 p.1 * velPolyWeight 2 p.2) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = cutoffSphMass b * (|u p.1| * velPolyWeight 2 p.1) *
          (|w p.2| * velPolyWeight 2 p.2) := by ring
  have h_outer_int : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|‖
        ∂(volume : Measure VelSpace3).toSphere) (volume.prod volume) := by
    refine hdom.mono' ?_ ?_
    · have hmeas_r2 : Measurable (fun p : VelSpace3 × VelSpace3 ↦ ‖p.1 - p.2‖ ^ γ) :=
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const γ
      have h' : AEStronglyMeasurable
          (fun p : VelSpace3 × VelSpace3 ↦ ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2|)
          (volume.prod volume) :=
        (hmeas_r2.aestronglyMeasurable.mul ((hu.aestronglyMeasurable.norm).comp_fst)).mul
          ((hw.aestronglyMeasurable.norm).comp_snd)
      refine (h'.const_mul (cutoffSphMass b)).congr ?_
      filter_upwards [h_inner_eq] with p hp
      rw [hp]; ring
    · filter_upwards [h_inner_eq] with p hp
      rw [hp, Real.norm_of_nonneg (by
        have hC := cutoffSphMass_nonneg hb
        positivity)]
      exact h_pt_le p
  have hint : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
        |u z.1.1| * |w z.1.2|)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    (integrable_prod_iff haesm).mpr ⟨h_ae_int, h_outer_int⟩
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have h_eq1 : (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|
        ∂(volume : Measure VelSpace3).toSphere) =ᵐ[volume.prod volume]
      fun p : VelSpace3 × VelSpace3 ↦
        cutoffSphMass b * ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2| := by
    filter_upwards [h_inner_eq] with p hp
    have hnn : ∀ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2|‖ =
        ‖p.1 - p.2‖ ^ γ * |b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| * |u p.1| * |w p.2| := fun σ ↦
      Real.norm_of_nonneg (by positivity)
    simpa only [hnn] using hp
  rw [integral_congr_ae h_eq1]
  have h_le : ∫ p : VelSpace3 × VelSpace3,
      cutoffSphMass b * ‖p.1 - p.2‖ ^ γ * |u p.1| * |w p.2| ∂(volume.prod volume) ≤
      ∫ p : VelSpace3 × VelSpace3,
        cutoffSphMass b * (|u p.1| * velPolyWeight 2 p.1) *
          (|w p.2| * velPolyWeight 2 p.2) ∂(volume.prod volume) := by
    refine integral_mono_ae (h_outer_int.congr (by
      filter_upwards [h_inner_eq] with p hp; exact hp)) hdom (Filter.Eventually.of_forall h_pt_le)
  refine h_le.trans_eq ?_
  have hrew : (fun p : VelSpace3 × VelSpace3 ↦
      cutoffSphMass b * (|u p.1| * velPolyWeight 2 p.1) *
        (|w p.2| * velPolyWeight 2 p.2)) =
      fun p ↦ cutoffSphMass b *
        ((|u p.1| * velPolyWeight 2 p.1) * (|w p.2| * velPolyWeight 2 p.2)) := by
    ext p; ring
  rw [hrew, integral_const_mul,
    integral_prod_mul (f := fun x ↦ |u x| * velPolyWeight 2 x)
      (g := fun y ↦ |w y| * velPolyWeight 2 y),
    weightedVelL1Norm_def, weightedVelL1Norm_def]
  ring

private lemma integral_cutoff_gain_prePost {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w φ : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w)
    (hφ_meas : AEStronglyMeasurable φ volume) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
          w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) * φ z.1.1)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
      Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
            w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) * φ z.1.1
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            u z.1.1 * w z.1.2 * φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  obtain ⟨u', hu'_sm, hu_ae⟩ : ∃ u' : VelSpace3 → ℝ, StronglyMeasurable u' ∧ u =ᵐ[volume] u' :=
    ⟨_, hu.aestronglyMeasurable.stronglyMeasurable_mk, hu.aestronglyMeasurable.ae_eq_mk⟩
  obtain ⟨w', hw'_sm, hw_ae⟩ : ∃ w' : VelSpace3 → ℝ, StronglyMeasurable w' ∧ w =ᵐ[volume] w' :=
    ⟨_, hw.aestronglyMeasurable.stronglyMeasurable_mk, hw.aestronglyMeasurable.ae_eq_mk⟩
  obtain ⟨φ', hφ'_sm, hφ_ae⟩ : ∃ φ' : VelSpace3 → ℝ, StronglyMeasurable φ' ∧ φ =ᵐ[volume] φ' :=
    ⟨_, hφ_meas.stronglyMeasurable_mk, hφ_meas.ae_eq_mk⟩
  let F : VelSpace3 → VelSpace3 → VelSpace3 → ℝ := fun v vStar σ ↦
    ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * u' v * w' vStar *
      φ' (sigmaPostVel v vStar σ)
  have hF_sm : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
      F z.1.1 z.1.2 z.2) := by
    have h1 : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
        ‖z.1.1 - z.1.2‖ ^ γ) :=
      ((continuous_norm.comp
        ((continuous_fst.sub continuous_snd).comp continuous_fst)).measurable).pow_const γ
    have h2 : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
        b ⟪relVelDir z.1.1 z.1.2, z.2⟫) :=
      hb.2.2.1.comp (continuous_inner.measurable.comp
        ((measurable_relVelDir_prod.comp measurable_fst).prodMk measurable_snd))
    have h3 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ u' z.1.1) :=
      hu'_sm.comp_measurable (measurable_fst.comp measurable_fst)
    have h4 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ w' z.1.2) :=
      hw'_sm.comp_measurable (measurable_snd.comp measurable_fst)
    have h5 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
        φ' (sigmaPostVel z.1.1 z.1.2 z.2)) := by
      have hcont : Continuous (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦
          sigmaPostVel z.1.1 z.1.2 z.2) := by simp_rw [sigmaPostVel_def]; fun_prop
      exact hφ'_sm.comp_measurable hcont.measurable
    exact (((h1.stronglyMeasurable.mul h2.stronglyMeasurable).mul h3).mul h4).mul h5
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0)
  have h_env := (integrable_cutoff_triple_envelope hb hu hw).1.const_mul M
  have h_ae_pre :
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))) =ᵐ[
        (volume.prod volume).prod (volume : Measure VelSpace3).toSphere]
      fun z ↦ F z.1.1 z.1.2 (z.2 : VelSpace3) := by
    have hu1 : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
        u z.1.1 = u' z.1.1 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.comp
        Measure.quasiMeasurePreserving_fst) hu_ae
    have hw1 : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
        w z.1.2 = w' z.1.2 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.comp
        Measure.quasiMeasurePreserving_fst) hw_ae
    have hφ1 := ae_sigmaPostVel_eq_of_ae_eq hφ_ae
    filter_upwards [hu1, hw1, hφ1] with z hzu hzw hzφ
    dsimp only [F]
    rw [hzu, hzw, hzφ]
  have hF_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    have hF_sm' : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
        Metric.sphere (0 : VelSpace3) 1 ↦ F z.1.1 z.1.2 (z.2 : VelSpace3)) := by
      have h1 : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
          ‖z.1.1 - z.1.2‖ ^ γ) :=
        ((continuous_norm.comp
          ((continuous_fst.sub continuous_snd).comp continuous_fst)).measurable).pow_const γ
      have h2 : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
          b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
        hb.2.2.1.comp measurable_inner_relVelDir_sphere
      have h3 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
          Metric.sphere (0 : VelSpace3) 1 ↦ u' z.1.1) :=
        hu'_sm.comp_measurable (measurable_fst.comp measurable_fst)
      have h4 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
          Metric.sphere (0 : VelSpace3) 1 ↦ w' z.1.2) :=
        hw'_sm.comp_measurable (measurable_snd.comp measurable_fst)
      have h5 : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
          Metric.sphere (0 : VelSpace3) 1 ↦ φ' (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))) := by
        have hcont : Continuous (fun z : (VelSpace3 × VelSpace3) ×
            Metric.sphere (0 : VelSpace3) 1 ↦ sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) := by
          simp_rw [sigmaPostVel_def]; fun_prop
        exact hφ'_sm.comp_measurable hcont.measurable
      exact (((h1.stronglyMeasurable.mul h2.stronglyMeasurable).mul h3).mul h4).mul h5
    refine h_env.mono' hF_sm'.aestronglyMeasurable ?_
    filter_upwards [h_ae_pre] with z hz
    rw [← hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hφle := hM (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
    have hnn : 0 ≤ ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
        |u z.1.1| * |w z.1.2| := by positivity
    calc
      ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
          |u z.1.1| * |w z.1.2| * |φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))|
        ≤ ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
          |u z.1.1| * |w z.1.2| * M := mul_le_mul_of_nonneg_left hφle hnn
      _ = M * (‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
          |u z.1.1| * |w z.1.2|) := by ring
  obtain ⟨hpost_int, hpost_eq⟩ :=
    integral_biSpecies_prePost_involution (m₁ := 1) (m₂ := 1) (by norm_num) hF_sm hF_int
  have h_ae_post :
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F (biSpeciesPostVel 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar 1 1 z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2)) =ᵐ[
        (volume.prod volume).prod (volume : Measure VelSpace3).toSphere]
      fun z ↦ ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
        w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) * φ z.1.1 := by
    have hne_ae : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere), z.1.1 ≠ z.1.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_ne_velProd
    have hu_post := ae_sigmaPostVel_eq_of_ae_eq hu_ae
    have hw_post := ae_sigmaPostVelStar_eq_of_ae_eq hw_ae
    have hφ1 : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
        φ z.1.1 = φ' z.1.1 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.comp
        Measure.quasiMeasurePreserving_fst) hφ_ae
    filter_upwards [hne_ae, hu_post, hw_post, hφ1] with z hne hzu hzw hzφ
    have hσ : ‖(z.2 : VelSpace3)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.2
    dsimp only [F]
    rw [biSpeciesPostVel_self_mass one_ne_zero, biSpeciesPostVelStar_self_mass one_ne_zero,
      norm_sigmaPostVel_sub_sigmaPostVelStar z.1.1 z.1.2 hσ,
      relVelDir_sigmaPostVel hne hσ, real_inner_comm,
      sigmaPostVel_prePost_invol hne hσ, hzu, hzw, hzφ]
  exact ⟨hpost_int.congr h_ae_post, hF_int.congr h_ae_pre.symm,
    (integral_congr_ae h_ae_post.symm).trans (hpost_eq.trans (integral_congr_ae h_ae_pre.symm))⟩

private lemma integrable_cutoff_loss_triple {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w φ : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w)
    (hφ_meas : AEStronglyMeasurable φ volume) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ z.1.1)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  have hmeas_r : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ) :=
    ((continuous_norm.comp
      ((continuous_fst.sub continuous_snd).comp continuous_fst)).measurable).pow_const γ
  have hmeas_b : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
    hb.2.2.1.comp measurable_inner_relVelDir_sphere
  have haesm : AEStronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ z.1.1)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    ((((hmeas_r.aestronglyMeasurable.mul hmeas_b.aestronglyMeasurable).mul
      (hu.aestronglyMeasurable.comp_fst.comp_fst)).mul
      (hw.aestronglyMeasurable.comp_snd.comp_fst)).mul
      (hφ_meas.comp_fst.comp_fst))
  refine ((integrable_cutoff_triple_envelope hb hu hw).1.const_mul M).mono' haesm
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hnn : 0 ≤ ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
      |u z.1.1| * |w z.1.2| := by positivity
  calc
    ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
        |u z.1.1| * |w z.1.2| * |φ z.1.1|
      ≤ ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
        |u z.1.1| * |w z.1.2| * M := mul_le_mul_of_nonneg_left (hM z.1.1) hnn
    _ = M * (‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
        |u z.1.1| * |w z.1.2|) := by ring

/-- Bilinear gain operator $Q^+_{\gamma, b}(u, w)$ is in $L^1(\mathbb{R}^3)$ with norm bounded by
$C_b \|u\|_{L^1_2} \|w\|_{L^1_2}$. -/
theorem integrable_cutoffGainOp {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {u w : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    Integrable (cutoffGainOp γ b u w) := by
  have h1 := (integral_cutoff_gain_prePost hb hu hw
    (φ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (M := 1) (fun _ ↦ by norm_num)).1
  have h2 : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ *
          u (sigmaPostVel p.1 p.2 (σ : VelSpace3)) *
          w (sigmaPostVelStar p.1 p.2 (σ : VelSpace3))
        ∂(volume : Measure VelSpace3).toSphere) (volume.prod volume) := by
    simpa only [mul_one] using h1.integral_prod_left
  exact h2.integral_prod_left

/-- Bilinear loss operator $Q^-_{\gamma, b}(u, w)$ is in $L^1(\mathbb{R}^3)$. -/
theorem integrable_cutoffLossOp {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {u w : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    Integrable (cutoffLossOp γ b u w) := by
  have h1 := integrable_cutoff_loss_triple hb hu hw
    (φ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (M := 1) (fun _ ↦ by norm_num)
  have h2 : Integrable (fun p : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖p.1 - p.2‖ ^ γ * b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ * u p.1 * w p.2
        ∂(volume : Measure VelSpace3).toSphere) (volume.prod volume) := by
    simpa only [mul_one] using h1.integral_prod_left
  have h3 := h2.integral_prod_left
  refine h3.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [cutoffLossOp]
  rw [← integral_const_mul]
  congr 1; ext vStar
  rw [← integral_const_mul]
  congr 1; ext σ; ring

/-- Full bilinear cutoff collision operator $Q_{\gamma, b}(u, w) \in L^1(\mathbb{R}^3)$. -/
theorem integrable_cutoffCollisionOp {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {u w : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    Integrable (cutoffCollisionOp γ b u w) :=
  (integrable_cutoffGainOp hb hu hw).sub (integrable_cutoffLossOp hb hu hw)

private lemma ae_nonneg_b_triple {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b) :
    ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
      0 ≤ b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ := by
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [ae_ne_velProd] with p hp
    filter_upwards [ae_inner_mem_Ioo_toSphere (norm_relVelDir hp)] with σ hσ
    exact hb.2.2.2.1 _ hσ
  · exact measurableSet_Ici.preimage (hb.2.2.1.comp measurable_inner_relVelDir_sphere)

/-- $L^1(\mathbb{R}^3)$ bound $\|Q_{\gamma, b}(u, w)\|_{L^1} \le
2 C_b \|u\|_{L^1_2} \|w\|_{L^1_2}$. -/
theorem integral_abs_cutoffCollisionOp_le {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    ∫ v, |cutoffCollisionOp γ b u w v| ≤
      2 * cutoffSphMass b * weightedVelL1Norm 2 u * weightedVelL1Norm 2 w := by
  have hu_abs : MemWeightedVelL1 2 (fun v ↦ |u v|) :=
    (memWeightedVelL1_iff 2 _).mpr hu.integrable_abs
  have hw_abs : MemWeightedVelL1 2 (fun v ↦ |w v|) :=
    (memWeightedVelL1_iff 2 _).mpr hw.integrable_abs
  have h_env := integrable_cutoff_triple_envelope hb hu hw
  have hgain_le : ∫ v, |cutoffGainOp γ b u w v| ≤
      cutoffSphMass b * weightedVelL1Norm 2 u * weightedVelL1Norm 2 w := by
    have h1 := (integral_cutoff_gain_prePost hb hu hw
      (φ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (M := 1) (fun _ ↦ by norm_num)).1
    have h1' : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        |‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
          w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3))|)
        ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
      simpa only [mul_one] using h1.abs
    have h_ae_v : ∀ᵐ v : VelSpace3,
        |cutoffGainOp γ b u w v| ≤
          ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            |‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
              u (sigmaPostVel v vStar (σ : VelSpace3)) *
              w (sigmaPostVelStar v vStar (σ : VelSpace3))|
            ∂(volume : Measure VelSpace3).toSphere := by
      have h_int_v := (h1'.integral_prod_left).prod_right_ae
      filter_upwards [h_int_v] with v hv
      dsimp only [cutoffGainOp]
      exact abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hv
          (Filter.Eventually.of_forall fun vStar ↦ abs_integral_le_integral_abs))
    have h_le1 : ∫ v, |cutoffGainOp γ b u w v| ≤
        ∫ v, ∫ vStar, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          |‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
            u (sigmaPostVel v vStar (σ : VelSpace3)) *
            w (sigmaPostVelStar v vStar (σ : VelSpace3))|
          ∂(volume : Measure VelSpace3).toSphere :=
      integral_mono_ae (integrable_cutoffGainOp hb hu hw).abs
        (h1'.integral_prod_left).integral_prod_left h_ae_v
    have h_eq1 :
        ∫ v, ∫ vStar, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          |‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, (σ : VelSpace3)⟫ *
            u (sigmaPostVel v vStar (σ : VelSpace3)) *
            w (sigmaPostVelStar v vStar (σ : VelSpace3))|
          ∂(volume : Measure VelSpace3).toSphere =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          |‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
            w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3))|
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
      rw [integral_prod _ h1', integral_prod _ h1'.integral_prod_left]
    have h_eq2 :
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          |‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) *
            w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3))|
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            |u (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))| *
            |w (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3))| * 1
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_b_triple hb] with z hz
      rw [mul_one, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg hz]
    have h_eq3 := (integral_cutoff_gain_prePost hb hu_abs hw_abs
      (φ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (M := 1) (fun _ ↦ by norm_num)).2.2
    have h_eq4 :
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            |u z.1.1| * |w z.1.2| * 1
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
            |u z.1.1| * |w z.1.2|
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_b_triple hb] with z hz
      rw [mul_one, abs_of_nonneg hz]
    exact h_le1.trans_eq (h_eq1.trans (h_eq2.trans (h_eq3.trans h_eq4))) |>.trans h_env.2
  have hloss_le : ∫ v, |cutoffLossOp γ b u w v| ≤
      cutoffSphMass b * weightedVelL1Norm 2 u * weightedVelL1Norm 2 w := by
    have h_ae_v : ∀ᵐ v : VelSpace3,
        |cutoffLossOp γ b u w v| ≤
          ∫ vStar : VelSpace3, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
            ‖v - vStar‖ ^ γ * |b ⟪relVelDir v vStar, (σ : VelSpace3)⟫| * |u v| * |w vStar|
            ∂(volume : Measure VelSpace3).toSphere := by
      have h_int_v := (h_env.1.integral_prod_left).prod_right_ae
      filter_upwards [h_int_v] with v hv
      dsimp only [cutoffLossOp]
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hv
          (Filter.Eventually.of_forall fun vStar ↦ ?_))
      dsimp only
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans_eq ?_
      congr 1; ext σ
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      ring
    have h_le1 : ∫ v, |cutoffLossOp γ b u w v| ≤
        ∫ v, ∫ vStar, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          ‖v - vStar‖ ^ γ * |b ⟪relVelDir v vStar, (σ : VelSpace3)⟫| * |u v| * |w vStar|
          ∂(volume : Measure VelSpace3).toSphere :=
      integral_mono_ae (integrable_cutoffLossOp hb hu hw).abs
        (h_env.1.integral_prod_left).integral_prod_left h_ae_v
    have h_eq1 :
        ∫ v, ∫ vStar, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          ‖v - vStar‖ ^ γ * |b ⟪relVelDir v vStar, (σ : VelSpace3)⟫| * |u v| * |w vStar|
          ∂(volume : Measure VelSpace3).toSphere =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * |b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| *
            |u z.1.1| * |w z.1.2|
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
      rw [integral_prod _ h_env.1, integral_prod _ h_env.1.integral_prod_left]
    exact h_le1.trans_eq h_eq1 |>.trans h_env.2
  have htri : ∫ v, |cutoffCollisionOp γ b u w v| ≤
      (∫ v, |cutoffGainOp γ b u w v|) + ∫ v, |cutoffLossOp γ b u w v| := by
    rw [← integral_add (integrable_cutoffGainOp hb hu hw).abs
      (integrable_cutoffLossOp hb hu hw).abs]
    refine integral_mono (integrable_cutoffCollisionOp hb hu hw).abs
      ((integrable_cutoffGainOp hb hu hw).abs.add
        (integrable_cutoffLossOp hb hu hw).abs) fun v ↦ ?_
    exact abs_sub _ _
  linarith

/-- Weak pairing identity for the bilinear cutoff collision operator: for any bounded
a.e.-strongly-measurable $\varphi$,
$\int Q_{\gamma, b}(u, w)\,\varphi = \iiint \|v - v_*\|^\gamma b(\langle n, \sigma\rangle)
(\varphi(v') - \varphi(v)) u(v) w(v_*)\,d\sigma\,dv_*\,dv$. -/
theorem integral_cutoffCollisionOp_mul_eq {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w φ : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w)
    (hφ_meas : AEStronglyMeasurable φ volume) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    ∫ v, φ v * cutoffCollisionOp γ b u w v =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  obtain ⟨hgain_post_int, hgain_pre_int, hgain_eq⟩ :=
    integral_cutoff_gain_prePost hb hu hw hφ_meas hM
  have hloss_int := integrable_cutoff_loss_triple hb hu hw hφ_meas hM
  have hφ_gain_int : Integrable (fun v ↦ φ v * cutoffGainOp γ b u w v) :=
    (integrable_cutoffGainOp hb hu hw).bdd_mul hφ_meas
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have hφ_loss_int : Integrable (fun v ↦ φ v * cutoffLossOp γ b u w v) :=
    (integrable_cutoffLossOp hb hu hw).bdd_mul hφ_meas
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have h_gain_pair : ∫ v, φ v * cutoffGainOp γ b u w v =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3))
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    rw [← hgain_eq, integral_prod _ hgain_post_int,
      integral_prod _ hgain_post_int.integral_prod_left]
    congr 1; ext v
    dsimp only [cutoffGainOp]
    rw [← integral_const_mul]
    congr 1; ext vStar
    rw [← integral_const_mul]
    congr 1; ext σ; ring
  have h_loss_pair : ∫ v, φ v * cutoffLossOp γ b u w v =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * φ z.1.1
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    rw [integral_prod _ hloss_int, integral_prod _ hloss_int.integral_prod_left]
    congr 1; ext v
    dsimp only [cutoffLossOp]
    rw [← mul_assoc, ← integral_const_mul]
    congr 1; ext vStar
    rw [← integral_const_mul]
    congr 1; ext σ; ring
  have hsub : (fun v ↦ φ v * cutoffCollisionOp γ b u w v) =
      fun v ↦ φ v * cutoffGainOp γ b u w v - φ v * cutoffLossOp γ b u w v := by
    ext v; dsimp only [cutoffCollisionOp]; ring
  rw [hsub, integral_sub hφ_gain_int hφ_loss_int, h_gain_pair, h_loss_pair,
    ← integral_sub hgain_pre_int hloss_int]
  congr 1; ext z; ring

/-- Integrability of the triple-product weak pairing integrand for the bilinear cutoff operator. -/
theorem integrable_cutoff_triple_mul {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w φ : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w)
    (hφ_meas : AEStronglyMeasurable φ volume) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * w z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  have h1 := (integral_cutoff_gain_prePost hb hu hw hφ_meas hM).2.1
  have h2 := integrable_cutoff_loss_triple hb hu hw hφ_meas hM
  exact (h1.sub h2).congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Exact Fubini evaluation of the sphere-weighted product integral
$\iiint b(\langle n, \sigma\rangle) p(v) q(v_*)\,d\sigma\,dv_*\,dv
= C_b (\int p)(\int q)$ for any integrable functions $p, q \in L^1(\mathbb{R}^3)$. -/
theorem integral_cutoff_sphere_prod {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {p q : VelSpace3 → ℝ}
    (hp : Integrable p) (hq : Integrable q) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p z.1.1 * q z.1.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
    ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p z.1.1 * q z.1.2
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      cutoffSphMass b * (∫ v, p v) * (∫ v, q v) := by
  have hmeas_b : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
    hb.2.2.1.comp measurable_inner_relVelDir_sphere
  have haesm : AEStronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p z.1.1 * q z.1.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    (hmeas_b.aestronglyMeasurable.mul hp.aestronglyMeasurable.comp_fst.comp_fst).mul
      hq.aestronglyMeasurable.comp_snd.comp_fst
  have h_ae_int : ∀ᵐ x : VelSpace3 × VelSpace3 ∂(volume.prod volume),
      Integrable (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2)
        (volume : Measure VelSpace3).toSphere := by
    filter_upwards [ae_ne_velProd] with x hx
    have hbi := (integrable_and_integral_abs_b_toSphere hb (norm_relVelDir hx)).1
    exact (hbi.mul_const (p x.1)).mul_const (q x.2)
  have h_inner_norm : ∀ᵐ x : VelSpace3 × VelSpace3 ∂(volume.prod volume),
      (∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2‖
        ∂(volume : Measure VelSpace3).toSphere) =
        cutoffSphMass b * |p x.1| * |q x.2| := by
    filter_upwards [ae_ne_velProd] with x hx
    have hbeq := (integrable_and_integral_abs_b_toSphere hb (norm_relVelDir hx)).2.2.2
    have hrew : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        ‖b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2‖) =
        fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
          (|p x.1| * |q x.2|) * |b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫| := by
      ext σ; rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring
    rw [hrew, integral_const_mul, hbeq]; ring
  have h_outer : Integrable (fun x : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2‖
        ∂(volume : Measure VelSpace3).toSphere) (volume.prod volume) := by
    have hprod : Integrable (fun x : VelSpace3 × VelSpace3 ↦
        cutoffSphMass b * (|p x.1| * |q x.2|)) (volume.prod volume) :=
      (hp.abs.mul_prod hq.abs).const_mul (cutoffSphMass b)
    refine hprod.congr ?_
    filter_upwards [h_inner_norm] with x hx
    rw [hx]; ring
  have hint : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p z.1.1 * q z.1.2)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    (integrable_prod_iff haesm).mpr ⟨h_ae_int, h_outer⟩
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have h_inner_eq : (fun x : VelSpace3 × VelSpace3 ↦
      ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2
        ∂(volume : Measure VelSpace3).toSphere) =ᵐ[volume.prod volume]
      fun x : VelSpace3 × VelSpace3 ↦ cutoffSphMass b * (p x.1 * q x.2) := by
    filter_upwards [ae_ne_velProd] with x hx
    have hbeq := (integrable_and_integral_abs_b_toSphere hb (norm_relVelDir hx)).2.1
    have hrew : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ * p x.1 * q x.2) =
        fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
          (p x.1 * q x.2) * b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ := by
      ext σ; ring
    rw [hrew, integral_const_mul, hbeq]; ring
  rw [integral_congr_ae h_inner_eq, integral_const_mul, integral_prod_mul (f := p) (g := q)]
  ring

/-- Almost-everywhere nonnegativity of the angular cross-section
$b(\langle n(v, v_*), \sigma\rangle)$ on $\mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{S}^2$. -/
theorem ae_b_nonneg_triple {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b) :
    ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1
      ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere),
      0 ≤ b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ := by
  have hmeas : MeasurableSet {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
      0 ≤ b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫} :=
    measurableSet_le measurable_const (hb.2.2.1.comp measurable_inner_relVelDir_sphere)
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [ae_ne_velProd] with x hx
  filter_upwards [ae_inner_mem_Ioo_toSphere (norm_relVelDir hx)] with σ hσ
  exact hb.2.2.2.1 _ hσ

/-- Agreement of the bilinear cutoff collision operator with `sigmaWeakCollisionForm` on the
diagonal $u = w$. -/
theorem sigmaWeakCollisionForm_eq_integral_cutoffCollisionOp {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u φ : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 2 u) (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u φ =
      ∫ v, φ v * cutoffCollisionOp γ b u u v := by
  rw [integral_cutoffCollisionOp_mul_eq hb hu hu hφ_meas hM]
  have h1 := (integral_cutoff_gain_prePost hb hu hu hφ_meas hM).2.1
  have h2 := integrable_cutoff_loss_triple hb hu hu hφ_meas hM
  have hdiff : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        u z.1.1 * u z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.sub_apply]; ring)
  rw [integral_prod _ hdiff, integral_prod _ hdiff.integral_prod_left, sigmaWeakCollisionForm_def]
  congr 1; ext v; congr 1; ext vStar
  rw [sigmaWeakCollisionKernel_def, ← integral_mul_const, ← integral_mul_const]
  congr 1; ext σ
  rw [sigmaFactorizedKernel_def]
  ring

private lemma abs_normed_bump_conv_le_one (φ : ContDiffBump (0 : VelSpace3))
    {g : VelSpace3 → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ v, |g v| ≤ 1)
    (v : VelSpace3) :
    |(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) v| ≤ 1 := by
  have h_meas_sub : AEStronglyMeasurable (fun y : VelSpace3 ↦ g (v - y)) volume :=
    hg_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume v)
  have h_int_conv : Integrable (fun y : VelSpace3 ↦ φ.normed volume y * g (v - y)) := by
    simpa only [mul_comm] using (φ.integrable_normed (μ := volume)).bdd_mul h_meas_sub
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bdd (v - y))
  have h_conv_eq :
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) v =
        ∫ y, φ.normed volume y * g (v - y) := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [h_conv_eq]
  calc
    |∫ y, φ.normed volume y * g (v - y)|
        ≤ ∫ y, |φ.normed volume y * g (v - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, φ.normed volume y := by
        refine integral_mono h_int_conv.abs (φ.integrable_normed (μ := volume)) fun y ↦ ?_
        have hφ_nn : 0 ≤ φ.normed volume y := φ.nonneg_normed (μ := volume) y
        rw [abs_mul, abs_of_nonneg hφ_nn]
        exact mul_le_of_le_one_right hφ_nn (hg_bdd (v - y))
    _ = 1 := φ.integral_normed (μ := volume)

/-- If an integrable function $d \in L^1(\mathbb{R}^3)$ is orthogonal to all $\varphi \in
C^1_b(\mathbb{R}^3)$, then $d = 0$ almost everywhere. -/
lemma ae_eq_zero_of_integral_mul_isBoundedC1Vel {d : VelSpace3 → ℝ} (hd_int : Integrable d)
    (hd_orth : ∀ φ : VelSpace3 → ℝ, IsBoundedC1Vel φ → ∫ v, φ v * d v = 0) :
    d =ᵐ[volume] 0 := by
  have h_ball_zero : ∀ R : ℝ, ∫ v in Metric.closedBall (0 : VelSpace3) R, |d v| = 0 := by
    intro R
    let sgn : ℝ → ℝ := fun x ↦ if 0 ≤ x then (1 : ℝ) else -1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    let sR : VelSpace3 → ℝ := (Metric.closedBall (0 : VelSpace3) R).indicator (sgn ∘ d)
    have hsR_meas : AEStronglyMeasurable sR volume :=
      (hsgn_meas.comp_aemeasurable hd_int.aemeasurable).aestronglyMeasurable.indicator
        measurableSet_closedBall
    have hsR_bdd : ∀ v, |sR v| ≤ 1 := by
      intro v
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · simp only [sR, indicator_of_mem hv, Function.comp_apply, sgn]; split_ifs <;> norm_num
      · simp [sR, indicator_of_notMem hv]
    have hsR_int : Integrable sR volume := by
      have h_ind : Integrable ((Metric.closedBall (0 : VelSpace3) R).indicator (fun _ ↦ (1 : ℝ))) :=
        (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : VelSpace3))
          (r := R)).ne).integrable_indicator measurableSet_closedBall
      refine h_ind.mono' hsR_meas (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · rw [indicator_of_mem hv]; exact hsR_bdd v
      · simp [sR, indicator_of_notMem hv]
    have hsR_supp : HasCompactSupport sR :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : VelSpace3) R)
        support_indicator_subset
    let β : ℕ → ContDiffBump (0 : VelSpace3) := fun n ↦
      ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩
    let ψ : ℕ → VelSpace3 → ℝ := fun n ↦
      ((β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] sR)
    have hψ_c1 : ∀ n, IsBoundedC1Vel (ψ n) := fun n ↦
      isBoundedC1Vel_of_contDiff_hasCompactSupport
        ((β n).hasCompactSupport_normed.contDiff_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) ((β n).contDiff_normed (n := 1))
          hsR_int.locallyIntegrable)
        ((β n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsR_supp)
    have hψ_bdd : ∀ n v, |ψ n v| ≤ 1 :=
      fun n v ↦ abs_normed_bump_conv_le_one (β n) hsR_meas hsR_bdd v
    have hψ_ae : ∀ᵐ v ∂volume, Tendsto (fun n ↦ ψ n v) atTop (𝓝 (sR v)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        (by simpa [β] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (Filter.Eventually.of_forall fun n ↦ by
          dsimp only [β]
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hn.ne']; exact le_rfl)
        hsR_int.locallyIntegrable
    have h_lim : Tendsto (fun n ↦ ∫ v, ψ n v * d v) atTop (𝓝 (∫ v, sR v * d v)) :=
      tendsto_integral_of_dominated_convergence (fun v ↦ |d v|)
        (fun n ↦ (hψ_c1 n).1.continuous.aestronglyMeasurable.mul hd_int.aestronglyMeasurable)
        hd_int.abs
        (fun n ↦ Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bdd n v))
        (hψ_ae.mono fun v hv ↦ hv.mul_const (d v))
    have h_target : (∫ v, sR v * d v) = ∫ v in Metric.closedBall (0 : VelSpace3) R, |d v| := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext v
      by_cases hv : v ∈ Metric.closedBall (0 : VelSpace3) R
      · simp only [sR, indicator_of_mem hv, Function.comp_apply, sgn]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; ring
      · simp [sR, indicator_of_notMem hv]
    rw [← h_target]
    exact tendsto_nhds_unique h_lim
      (tendsto_const_nhds.congr fun n ↦ (hd_orth (ψ n) (hψ_c1 n)).symm)
  have h_abs_zero : ∫ v, |d v| = 0 := by
    have h_union : (⋃ n : ℕ, Metric.closedBall (0 : VelSpace3) (n : ℝ)) = univ := by
      ext v
      simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖v‖
    have h_tendsto : Tendsto (fun n : ℕ ↦ ∫ v in Metric.closedBall (0 : VelSpace3) (n : ℝ), |d v|)
        atTop (𝓝 (∫ v in univ, |d v|)) := by
      rw [← h_union]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_closedBall)
        (fun m n hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
        hd_int.abs.integrableOn
    rw [← setIntegral_univ]
    exact tendsto_nhds_unique h_tendsto (tendsto_const_nhds.congr fun n ↦ (h_ball_zero n).symm)
  have h_abs_ae : (fun v ↦ |d v|) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦ abs_nonneg _)
      hd_int.abs).mp h_abs_zero
  filter_upwards [h_abs_ae] with v hv
  exact abs_eq_zero.mp hv

lemma cutoffCollisionOp_sub_self_ae {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {u w : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u) (hw : MemWeightedVelL1 2 w) :
    (fun v ↦ cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) =ᵐ[volume]
      fun v ↦ cutoffCollisionOp γ b (fun x ↦ u x - w x) u v +
        cutoffCollisionOp γ b w (fun x ↦ u x - w x) v := by
  have hsub : MemWeightedVelL1 2 (fun x ↦ u x - w x) := by
    rw [memWeightedVelL1_iff]
    refine (((memWeightedVelL1_iff 2 u).mp hu).sub ((memWeightedVelL1_iff 2 w).mp hw)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
  have hd_int : Integrable (fun v ↦ (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) -
      (cutoffCollisionOp γ b (fun x ↦ u x - w x) u v +
        cutoffCollisionOp γ b w (fun x ↦ u x - w x) v)) :=
    ((integrable_cutoffCollisionOp hb hu hu).sub (integrable_cutoffCollisionOp hb hw hw)).sub
      ((integrable_cutoffCollisionOp hb hsub hu).add (integrable_cutoffCollisionOp hb hw hsub))
  have hd0 : (fun v ↦ (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) -
      (cutoffCollisionOp γ b (fun x ↦ u x - w x) u v +
        cutoffCollisionOp γ b w (fun x ↦ u x - w x) v)) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_mul_isBoundedC1Vel hd_int fun φ hφ ↦ ?_
    obtain ⟨M, _, hM⟩ := hφ.2.1
    have hφm : AEStronglyMeasurable φ volume := hφ.1.continuous.aestronglyMeasurable
    have hbdd : ∀ {g : VelSpace3 → ℝ}, Integrable g → Integrable (fun v ↦ φ v * g v) :=
      fun hg ↦ hg.bdd_mul hφm (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs]; exact hM v)
    let q1 : VelSpace3 → ℝ := fun v ↦ φ v * cutoffCollisionOp γ b u u v
    let q2 : VelSpace3 → ℝ := fun v ↦ φ v * cutoffCollisionOp γ b w w v
    let q3 : VelSpace3 → ℝ := fun v ↦ φ v * cutoffCollisionOp γ b (fun x ↦ u x - w x) u v
    let q4 : VelSpace3 → ℝ := fun v ↦ φ v * cutoffCollisionOp γ b w (fun x ↦ u x - w x) v
    have hq1 : Integrable q1 := hbdd (integrable_cutoffCollisionOp hb hu hu)
    have hq2 : Integrable q2 := hbdd (integrable_cutoffCollisionOp hb hw hw)
    have hq3 : Integrable q3 := hbdd (integrable_cutoffCollisionOp hb hsub hu)
    have hq4 : Integrable q4 := hbdd (integrable_cutoffCollisionOp hb hw hsub)
    have hrew : (fun v ↦ φ v * ((cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) -
        (cutoffCollisionOp γ b (fun x ↦ u x - w x) u v +
          cutoffCollisionOp γ b w (fun x ↦ u x - w x) v))) =
        fun v ↦ (q1 - q2) v - (q3 + q4) v := by
      ext v; dsimp only [Pi.sub_apply, Pi.add_apply, q1, q2, q3, q4]; ring
    rw [hrew, integral_sub (hq1.sub hq2) (hq3.add hq4)]
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [integral_sub hq1 hq2, integral_add hq3 hq4]
    dsimp only [q1, q2, q3, q4]
    rw [integral_cutoffCollisionOp_mul_eq hb hu hu hφm hM,
      integral_cutoffCollisionOp_mul_eq hb hw hw hφm hM,
      integral_cutoffCollisionOp_mul_eq hb hsub hu hφm hM,
      integral_cutoffCollisionOp_mul_eq hb hw hsub hφm hM]
    let g_of : (VelSpace3 → ℝ) → (VelSpace3 → ℝ) →
        (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ :=
      fun a c z ↦ ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        a z.1.1 * c z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1)
    have hint_f : ∀ {a c : VelSpace3 → ℝ}, MemWeightedVelL1 2 a → MemWeightedVelL1 2 c →
        Integrable (g_of a c)
          ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := fun ha hc ↦
      ((integral_cutoff_gain_prePost hb ha hc hφm hM).2.1.sub
        (integrable_cutoff_loss_triple hb ha hc hφm hM)).congr
        (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply, g_of]; ring)
    change (∫ z, g_of u u z ∂_ - ∫ z, g_of w w z ∂_) -
      (∫ z, g_of (fun x ↦ u x - w x) u z ∂_ + ∫ z, g_of w (fun x ↦ u x - w x) z ∂_) = 0
    rw [← integral_sub (hint_f hu hu) (hint_f hw hw),
      ← integral_add (hint_f hsub hu) (hint_f hw hsub)]
    change (∫ z, (g_of u u - g_of w w) z ∂_) -
      (∫ z, (g_of (fun x ↦ u x - w x) u + g_of w (fun x ↦ u x - w x)) z ∂_) = 0
    rw [← integral_sub ((hint_f hu hu).sub (hint_f hw hw))
      ((hint_f hsub hu).add (hint_f hw hsub))]
    calc
      ∫ z, ((g_of u u - g_of w w) z -
          (g_of (fun x ↦ u x - w x) u + g_of w (fun x ↦ u x - w x)) z)
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere)
        = ∫ _ : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1, (0 : ℝ)
            ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
            dsimp only [Pi.sub_apply, Pi.add_apply, g_of]; ring)
      _ = 0 := integral_zero _ _
  filter_upwards [hd0] with v hv
  exact sub_eq_zero.mp hv

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
