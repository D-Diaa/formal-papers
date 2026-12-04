/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffMild

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Povzner
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Cutoff Moment Preliminaries & First Gain

Angular non-degeneracy, lower mass ball bounds, symmetrized cutoff collision forms,
post-collisional separation, 1D convex/concave power gaps, truncated-integral slice extraction,
and the first instantaneous moment gain $L^1_2 \to L^1_{2 + \gamma/2}$ for nonnegative
kinetic-energy-preserving weak solutions of the spatially homogeneous 3D Boltzmann equation with
any cutoff hard-potential kernel $(\gamma, b)$ ($\gamma \in (0, 1]$), proved under standard Lean
axioms.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.exists_angular_window_of_isCutoff`: extracts a
  non-degenerate angular window $|{\cos\theta}| \le 1 - \eta$ on which
  $\int_0^\pi b(\cos\theta)\sin\theta\,d\theta > 0$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.closedBall_mass_ge_half`: Markov-type lower bound
  $\int_{\|v\| \le R_0} u(v)\,dv \ge M_0 / 2$ for nonnegative $u \in L^1_2(\mathbb{R}^3)$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.sigmaWeakCollisionForm_cutoff_symm_eq`:
  symmetrized weak collision pairing for cutoff hard-potential kernels.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoff_postVel_separation`: kinematic separation
  of post-collisional velocities for large $v$, bounded $v_*$, and bounded deflection angle.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.exists_memWeightedVelL1_of_trunc_integral_bound`:
  extracts a time slice in $L^1_s(\mathbb{R}^3)$ from uniform-in-cutoff integrated moment bounds.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.exists_memWeightedVelL1_two_add_half_gamma`:
  existence of arbitrarily small positive times $t_1 \in (0, T_0)$ with
  $f(t_1) \in L^1_{2 + \gamma/2}(\mathbb{R}^3)$.

## References

* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. 123 (1993), 387–404, `doi:10.1007/bf00375586`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* B. Wennberg, *Entropy dissipation and moment production for the Boltzmann equation*,
  J. Statist. Phys. 86 (1997), no. 5–6, 1053–1066, `doi:10.1007/bf02183613`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Angular non-degeneracy window, lower mass ball, and symmetrized form -/

/-- Any cutoff hard-potential angular kernel `b` has strictly positive mass on some non-degenerate
angular window `|cos θ| ≤ 1 - η` with `η ∈ (0, 1/2)`. -/
lemma exists_angular_window_of_isCutoff {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2),
      0 < ∫ θ in (0 : ℝ)..Real.pi,
        (if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0) := by
  have hb_meas : Measurable b := hb.2.2.1
  have hb_nn : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ b u := hb.2.2.2.1
  have hb_int :
      IntegrableOn (fun θ : ℝ ↦ b (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume :=
    hb.2.2.2.2.1
  have hb_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ := hb.2.2.2.2.2
  by_contra hnone
  push Not at hnone
  have hzero : ∀ n : ℕ, ∫ θ in Ioo (0 : ℝ) Real.pi,
      (if |Real.cos θ| ≤ 1 - ((n : ℝ) + 3)⁻¹ then
        (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ else 0) ≤ 0 := by
    intro n
    set η : ℝ := ((n : ℝ) + 3)⁻¹
    have hη_mem : η ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨by positivity, ?_⟩
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle0 := hnone η hη_mem
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at hle0
    have hs : MeasurableSet {θ : ℝ | |Real.cos θ| ≤ 1 - η} :=
      measurableSet_le (continuous_abs.measurable.comp Real.continuous_cos.measurable)
        measurable_const
    have hint1 : IntegrableOn (fun θ : ℝ ↦
        if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0)
        (Ioo 0 Real.pi) volume := by
      have : (fun θ : ℝ ↦
            if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0) =
          {θ : ℝ | |Real.cos θ| ≤ 1 - η}.indicator
            (fun θ ↦ b (Real.cos θ) * Real.sin θ) := by
        ext θ; simp [Set.indicator]
      rw [this]; exact hb_int.indicator hs
    have hint2 : IntegrableOn (fun θ : ℝ ↦
        if |Real.cos θ| ≤ 1 - η then
          (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ else 0)
        (Ioo 0 Real.pi) volume := by
      refine hint1.mono' (((((measurable_const.sub (Real.continuous_cos.measurable.pow_const 2)).mul
        (hb_meas.comp Real.continuous_cos.measurable)).mul
        Real.continuous_sin.measurable).ite hs measurable_const).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      have hcos_mem : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
        rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
      have hb0 : 0 ≤ b (Real.cos θ) := hb_nn _ hcos_mem
      have h1c : 0 ≤ 1 - Real.cos θ ^ 2 := by nlinarith [hcos_mem.1, hcos_mem.2]
      have h1c_le : 1 - Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ)]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg hb0 hsin]
      · simp
    refine (integral_mono_ae hint2 hint1 ?_).trans hle0
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    have hcos_mem : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
      rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
    have hb0 : 0 ≤ b (Real.cos θ) := hb_nn _ hcos_mem
    split_ifs
    · have h1c_le : 1 - Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ)]
      nlinarith [mul_nonneg hb0 hsin]
    · exact le_rfl
  have hlim : Tendsto (fun n : ℕ ↦ ∫ θ in Ioo (0 : ℝ) Real.pi,
      (if |Real.cos θ| ≤ 1 - ((n : ℝ) + 3)⁻¹ then
        (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ else 0))
      atTop (𝓝 (∫ θ in Ioo (0 : ℝ) Real.pi,
        (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun θ ↦ b (Real.cos θ) * Real.sin θ) (fun n ↦ ?_) hb_int (fun n ↦ ?_) ?_
    · have hs : MeasurableSet {θ : ℝ | |Real.cos θ| ≤ 1 - ((n : ℝ) + 3)⁻¹} :=
        measurableSet_le (continuous_abs.measurable.comp Real.continuous_cos.measurable)
          measurable_const
      exact ((((measurable_const.sub (Real.continuous_cos.measurable.pow_const 2)).mul
        (hb_meas.comp Real.continuous_cos.measurable)).mul
        Real.continuous_sin.measurable).ite hs measurable_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      have hcos_mem : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
        rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
      have hb0 : 0 ≤ b (Real.cos θ) := hb_nn _ hcos_mem
      have h1c : 0 ≤ 1 - Real.cos θ ^ 2 := by nlinarith [hcos_mem.1, hcos_mem.2]
      have h1c_le : 1 - Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ)]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg hb0 hsin]
      · rw [Real.norm_eq_abs, abs_zero]; exact mul_nonneg hb0 hsin
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hcos_mem : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
        rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩
      have hgap : 0 < 1 - |Real.cos θ| := by
        have : |Real.cos θ| < 1 := abs_lt.mpr hcos_mem
        linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 - |Real.cos θ|)⁻¹
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only
      have hle : ((n : ℝ) + 3)⁻¹ ≤ 1 - |Real.cos θ| := by
        have h1 : (1 - |Real.cos θ|)⁻¹ < (n : ℝ) + 3 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact (inv_le_comm₀ (by positivity) hgap).mpr h1.le
      exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot (by linarith)).elim).symm
  have hle_lim : ∫ θ in Ioo (0 : ℝ) Real.pi,
      (1 - Real.cos θ ^ 2) * b (Real.cos θ) * Real.sin θ ≤ 0 :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hzero)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at hb_pos
  linarith

/-- Spherical integral of a cutoff angular kernel on the window `|⟪n, σ⟫| ≤ 1 - η`. -/
lemma integral_toSphere_window_eq {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {η : ℝ} {n : VelSpace3} (hn : ‖n‖ = 1) :
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        (if |⟪n, (σ : VelSpace3)⟫| ≤ 1 - η then b ⟪n, (σ : VelSpace3)⟫ else 0)
        ∂(volume : Measure VelSpace3).toSphere =
      2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
        (if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0) := by
  let g : ℝ → ℝ := fun u ↦ if |u| ≤ 1 - η then b u else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      hb.2.2.1 measurable_const
  have hg_int :
      IntegrableOn (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) (Ioo 0 Real.pi) volume := by
    have hs : MeasurableSet {θ : ℝ | |Real.cos θ| ≤ 1 - η} :=
      measurableSet_le (continuous_abs.measurable.comp Real.continuous_cos.measurable)
        measurable_const
    have : (fun θ : ℝ ↦ g (Real.cos θ) * Real.sin θ) =
        {θ : ℝ | |Real.cos θ| ≤ 1 - η}.indicator
          (fun θ ↦ b (Real.cos θ) * Real.sin θ) := by
      ext θ; dsimp only [g]; by_cases h : |Real.cos θ| ≤ 1 - η <;> simp [Set.indicator, h]
    rw [this]; exact hb.2.2.2.2.1.indicator hs
  have hzon := (integrable_and_integral_toSphere_zonal hn hg_meas hg_int).2
  change ∫ σ : Metric.sphere (0 : VelSpace3) 1, g ⟪n, (σ : VelSpace3)⟫
      ∂(volume : Measure VelSpace3).toSphere = _
  rw [hzon]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    by_cases h : |Real.cos θ| ≤ 1 - η <;> simp [g, h]

/-- Markov-type lower bound: at least half the mass of a nonnegative `u ∈ L^1_2(ℝ³)` lies in
the closed ball of radius `max 1 √(2 E₀ / M₀)`. -/
lemma closedBall_mass_ge_half {M₀ E₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    {u : VelSpace3 → ℝ} (hu_nn : 0 ≤ᵐ[volume] u) (hu_l2 : MemWeightedVelL1 2 u)
    (hu_mass : ∫ v, u v = M₀) (hu_kin : velKineticEnergy u = E₀) :
    M₀ / 2 ≤
      ∫ v in Metric.closedBall (0 : VelSpace3) (max 1 (Real.sqrt (2 * E₀ / M₀))), u v := by
  set R₀ : ℝ := max 1 (Real.sqrt (2 * E₀ / M₀))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_sq : 2 * E₀ / M₀ ≤ R₀ ^ 2 := by
    calc 2 * E₀ / M₀ = (Real.sqrt (2 * E₀ / M₀)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ R₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hu_int : Integrable u := hu_l2.integrable zero_le_two
  have hnorm_int : Integrable (fun v ↦ ‖v‖ ^ 2 * u v) := by
    refine hu_l2.integrable_abs.mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), velPolyWeight_two, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsplit :=
    integral_add_compl (measurableSet_closedBall (x := (0 : VelSpace3)) (ε := R₀)) hu_int
  have htail : ∫ v in (Metric.closedBall (0 : VelSpace3) R₀)ᶜ, u v ≤ E₀ / R₀ ^ 2 := by
    have h1 : ∫ v in (Metric.closedBall (0 : VelSpace3) R₀)ᶜ, u v ≤
        ∫ v in (Metric.closedBall (0 : VelSpace3) R₀)ᶜ, (‖v‖ ^ 2 / R₀ ^ 2) * u v := by
      refine integral_mono_ae hu_int.integrableOn
        ((hnorm_int.div_const (R₀ ^ 2)).congr (Filter.Eventually.of_forall fun v ↦ by
          ring)).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
        ae_restrict_of_ae hu_nn] with v hv hnn
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
      have hge1 : 1 ≤ ‖v‖ ^ 2 / R₀ ^ 2 :=
        (one_le_div (pow_pos hR₀_pos 2)).mpr (pow_le_pow_left₀ hR₀_pos.le hv.le 2)
      exact le_mul_of_one_le_left hnn hge1
    have h2 :
        ∫ v in (Metric.closedBall (0 : VelSpace3) R₀)ᶜ, (‖v‖ ^ 2 / R₀ ^ 2) * u v ≤
        ∫ v, (‖v‖ ^ 2 / R₀ ^ 2) * u v := by
      refine setIntegral_le_integral
        ((hnorm_int.div_const (R₀ ^ 2)).congr (Filter.Eventually.of_forall fun v ↦ by ring)) ?_
      filter_upwards [hu_nn] with v hnn
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hnn
    have h3 : ∫ v, (‖v‖ ^ 2 / R₀ ^ 2) * u v = E₀ / R₀ ^ 2 := by
      rw [← hu_kin, velKineticEnergy_def, ← integral_div]
      congr 1; ext v; ring
    exact (h1.trans h2).trans_eq h3
  have hER : E₀ / R₀ ^ 2 ≤ M₀ / 2 := by
    rw [div_le_iff₀ (pow_pos hR₀_pos 2)]
    have h1 : 2 * E₀ ≤ R₀ ^ 2 * M₀ := by
      have := (div_le_iff₀ hM₀).mp hR₀_sq
      linarith
    linarith
  linarith

private lemma measurePreserving_exchange_triple_mom :
    MeasurePreserving
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ((z.1.2, z.1.1),
          (⟨-(z.2 : VelSpace3), by
            simpa only [mem_sphere_zero_iff_norm, norm_neg] using z.2.2⟩ :
            Metric.sphere (0 : VelSpace3) 1)))
      (((volume : Measure VelSpace3).prod volume).prod (volume : Measure VelSpace3).toSphere)
      (((volume : Measure VelSpace3).prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  let e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3 := LinearIsometryEquiv.neg ℝ
  have hfn : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (⟨-(σ : VelSpace3), by
          simpa only [mem_sphere_zero_iff_norm, norm_neg] using σ.2⟩ :
          Metric.sphere (0 : VelSpace3) 1)) =
      Subtype.map e (fun x hx ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hx ⊢; rw [e.norm_map, hx]) := by
    funext σ; exact Subtype.ext rfl
  have hneg : MeasurePreserving
      (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (⟨-(σ : VelSpace3), by
          simpa only [mem_sphere_zero_iff_norm, norm_neg] using σ.2⟩ :
          Metric.sphere (0 : VelSpace3) 1))
      (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere := by
    rw [hfn]
    refine ⟨e.continuous.measurable.subtype_map _, ?_⟩
    rw [e.map_toSphere, e.measurePreserving.map_eq]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure VelSpace3))
    (ν := (volume : Measure VelSpace3))).prod hneg

/-- Symmetrized triple-integral representation of `sigmaWeakCollisionForm` for cutoff
hard-potential kernels. -/
lemma sigmaWeakCollisionForm_cutoff_symm_eq {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 2 u)
    {φ : VelSpace3 → ℝ} (hφ : IsBoundedC1Vel φ) :
    sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u φ =
      (1 / 2 : ℝ) * ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 *
          (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
            φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) -
            φ z.1.1 - φ z.1.2)
        ∂(((volume : Measure VelSpace3).prod volume).prod
          (volume : Measure VelSpace3).toSphere) := by
  obtain ⟨M, _, hM⟩ := hφ.2.1
  have hφ_meas : AEStronglyMeasurable φ volume := hφ.1.continuous.aestronglyMeasurable
  set μ := ((volume : Measure VelSpace3).prod (volume : Measure VelSpace3)).prod
    (volume : Measure VelSpace3).toSphere
  have h1 := integrable_cutoff_triple_mul hb hu hu hφ_meas hM
  have hexch_int :
      Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * u z.1.1 * u z.1.2 *
        (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2)) μ := by
    refine (measurePreserving_exchange_triple_mom.integrable_comp_of_integrable h1).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    have hsp : sigmaPostVel z.1.2 z.1.1 (-(z.2 : VelSpace3)) =
        sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3) := by
      rw [sigmaPostVel_def, sigmaPostVelStar_def, add_comm z.1.2 z.1.1, norm_sub_rev, smul_neg,
        ← sub_eq_add_neg]
    rw [norm_sub_rev, relVelDir_swap, inner_neg_left, inner_neg_right, neg_neg, hsp]
    ring
  have hexch_eq : ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 *
          (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2) ∂μ := by
    let e_exch : ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) ≃ᵐ
        ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) :=
      { toFun := fun z ↦ ((z.1.2, z.1.1),
          ⟨-(z.2 : VelSpace3), by
            simpa only [mem_sphere_zero_iff_norm, norm_neg] using z.2.2⟩)
        invFun := fun z ↦ ((z.1.2, z.1.1),
          ⟨-(z.2 : VelSpace3), by
            simpa only [mem_sphere_zero_iff_norm, norm_neg] using z.2.2⟩)
        left_inv := fun ⟨⟨a, b⟩, ⟨σ, hσ⟩⟩ ↦ by simp
        right_inv := fun ⟨⟨a, b⟩, ⟨σ, hσ⟩⟩ ↦ by simp
        measurable_toFun := measurePreserving_exchange_triple_mom.measurable
        measurable_invFun := measurePreserving_exchange_triple_mom.measurable }
    rw [← measurePreserving_exchange_triple_mom.integral_comp e_exch.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    have hsp : sigmaPostVel z.1.2 z.1.1 (-(z.2 : VelSpace3)) =
        sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3) := by
      rw [sigmaPostVel_def, sigmaPostVelStar_def, add_comm z.1.2 z.1.1, norm_sub_rev, smul_neg,
        ← sub_eq_add_neg]
    rw [norm_sub_rev, relVelDir_swap, inner_neg_left, inner_neg_right, neg_neg, hsp]
    ring
  rw [sigmaWeakCollisionForm_eq_integral_cutoffCollisionOp hb hu hφ_meas hM,
    integral_cutoffCollisionOp_mul_eq hb hu hu hφ_meas hM]
  have havg : ∫ z, ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        u z.1.1 * u z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ =
      (1 / 2 : ℝ) *
        ((∫ z, ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ) +
        (∫ z, ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 *
          (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2) ∂μ)) := by
    rw [← hexch_eq]; ring
  rw [havg, ← integral_add h1 hexch_int]
  congr 1; congr 1; ext z; ring

/-! ### 2. Shared post-collisional kinematic separation and 1D power gap lemmas -/

/-- Post-collisional kinematic separation: when `‖v‖` is large compared to `R₀`, `‖vStar‖ ≤ R₀`,
and `|⟪relVelDir v vStar, σ⟫| ≤ 1 - η`, both post-collisional energies lie strictly inside the
interior of `(0, ‖v‖^2 + ‖vStar‖^2)` and `‖v - vStar‖^γ ≥ (1/4) (1 + ‖v‖^2)^(γ/2)`. -/
lemma cutoff_postVel_separation {γ η R₀ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hR₀ : 1 ≤ R₀) (hM : 16 / (η / 8) ^ 2 ≤ M)
    {v vStar σ : VelSpace3} (hσ : ‖σ‖ = 1) (hvStar : ‖vStar‖ ≤ R₀)
    (hv_big : M * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2)
    (hcos : |⟪relVelDir v vStar, σ⟫| ≤ 1 - η) :
    v ≠ vStar ∧
    (1 / 4 : ℝ) * (1 + ‖v‖ ^ 2) ^ (γ / 2) ≤ ‖v - vStar‖ ^ γ ∧
    (2 * (η / 8)) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤ 1 + ‖sigmaPostVel v vStar σ‖ ^ 2 ∧
    1 + ‖sigmaPostVel v vStar σ‖ ^ 2 ≤ (1 - 3 * (η / 8)) * (1 + ‖v‖ ^ 2) ∧
    (2 * (η / 8)) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤ 1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 ∧
    1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 ≤ (1 - 3 * (η / 8)) * (1 + ‖v‖ ^ 2) := by
  set β : ℝ := η / 8
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 16 := by dsimp only [β]; linarith
  have hM_big : 4096 ≤ M := by
    have h1 : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0.le hβ1.le 2
    have h2 : (4096 : ℝ) ≤ 16 / β ^ 2 := by
      rw [le_div_iff₀ (pow_pos hβ0 2)]
      linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4096 by norm_num)]
    linarith
  have hM0 : 0 < M := by linarith
  have hR_sq : 1 + ‖vStar‖ ^ 2 ≤ 1 + R₀ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hvStar 2]
  have hratio : 1 + ‖vStar‖ ^ 2 ≤ (1 / M) * (1 + ‖v‖ ^ 2) := by
    have h1 : M * (1 + ‖vStar‖ ^ 2) ≤ 1 + ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hR_sq hM0.le).trans hv_big
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hM0]; linarith
  have hinvM : 1 / M ≤ β / 2 := by
    rw [div_le_div_iff₀ hM0 zero_lt_two]
    have h1 : 2 ≤ 16 / β := by
      rw [le_div_iff₀ hβ0]; linarith
    have h2 : 16 / β = β * (16 / β ^ 2) := by field_simp [hβ0.ne']
    have h3 : β * (16 / β ^ 2) ≤ β * M := mul_le_mul_of_nonneg_left hM hβ0.le
    linarith
  have hsqrtM : 2 / Real.sqrt M ≤ β / 2 := by
    have hsq : (4 / β) ^ 2 ≤ M := by
      have : (4 / β) ^ 2 = 16 / β ^ 2 := by ring
      linarith
    have hle : 4 / β ≤ Real.sqrt M :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hM0) zero_lt_two]
    have h1 := mul_le_mul_of_nonneg_left hle hβ0.le
    have hbb : β * (4 / β) = 4 := mul_div_cancel₀ 4 hβ0.ne'
    linarith
  have h1R : 2 ≤ 1 + R₀ ^ 2 := by
    have : 1 ≤ R₀ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hR₀ 2
    linarith
  have hv_sq_big : 8191 ≤ ‖v‖ ^ 2 := by
    have : 4096 * 2 ≤ M * (1 + R₀ ^ 2) :=
      mul_le_mul hM_big h1R zero_le_two hM0.le
    linarith
  have hv_gt : 2 * ‖vStar‖ < ‖v‖ := by
    have h1 : 4 * ‖vStar‖ ^ 2 < ‖v‖ ^ 2 := by
      have h2 : 4096 * (1 + ‖vStar‖ ^ 2) ≤ 1 + ‖v‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hM_big (by positivity)).trans
          ((mul_le_mul_of_nonneg_left hR_sq hM0.le).trans hv_big)
      linarith [sq_nonneg ‖vStar‖]
    have h2 : (2 * ‖vStar‖) ^ 2 < ‖v‖ ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have h3 := pow_le_pow_left₀ (norm_nonneg v) hle 2
    linarith
  have hne : v ≠ vStar := by
    intro heq; rw [heq] at hv_gt; linarith [norm_nonneg vStar]
  have hrel_lb : (1 / 4 : ℝ) * (1 + ‖v‖ ^ 2) ^ (γ / 2) ≤ ‖v - vStar‖ ^ γ := by
    have hsub : ‖v‖ / 2 ≤ ‖v - vStar‖ := by linarith [norm_sub_norm_le v vStar]
    have hv_sq_ge : (1 / 2 : ℝ) * (1 + ‖v‖ ^ 2) ≤ ‖v‖ ^ 2 := by linarith
    have hsq8 : (1 / 8 : ℝ) * (1 + ‖v‖ ^ 2) ≤ ‖v - vStar‖ ^ 2 := by
      have h1 : (‖v‖ / 2) ^ 2 ≤ ‖v - vStar‖ ^ 2 := pow_le_pow_left₀ (by positivity) hsub 2
      have h2 : (‖v‖ / 2) ^ 2 = ‖v‖ ^ 2 / 4 := by ring
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hsq8 (show 0 ≤ γ / 2 by positivity)
    have hpow_rhs : (‖v - vStar‖ ^ 2) ^ (γ / 2) = ‖v - vStar‖ ^ γ := by
      rw [← Real.rpow_natCast ‖v - vStar‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [Real.mul_rpow (by positivity) (by positivity), hpow_rhs] at hpow
    have h8_ge : (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) ^ (γ / 2) := by
      calc (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (1 / 8 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
        _ ≤ (1 / 8 : ℝ) ^ (γ / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_right h8_ge (by positivity)).trans hpow
  obtain ⟨hp1, hp2⟩ := norm_sigmaPostVel_sq_eq_mean_add_dev hne hσ
  obtain ⟨hD1, _, _⟩ := abs_povznerAzimuthalDev_bounds hne hσ
  set c : ℝ := ⟪relVelDir v vStar, σ⟫
  set D : ℝ := povznerAzimuthalDev v vStar σ
  have hc_le : |c| ≤ 1 - 8 * β := by dsimp only [c, β]; linarith
  have hc_bounds := abs_le.mp hc_le
  have hD_le : |D| ≤ (β / 2) * (1 + ‖v‖ ^ 2) := by
    have h1 : |D| ≤ 2 * Real.sqrt ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) := by
      have ha : ((1 + c) / 2) * ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show (1 + c) / 2 ≤ 1 by linarith) (sq_nonneg ‖v‖)
        linarith
      have hb' : ((1 - c) / 2) * ‖vStar‖ ^ 2 ≤ 1 + ‖vStar‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show (1 - c) / 2 ≤ 1 by linarith) (sq_nonneg ‖vStar‖)
        linarith
      calc |D| ≤ 2 * Real.sqrt (((1 + c) / 2) * ‖v‖ ^ 2) *
            Real.sqrt (((1 - c) / 2) * ‖vStar‖ ^ 2) := hD1
        _ ≤ 2 * Real.sqrt (1 + ‖v‖ ^ 2) * Real.sqrt (1 + ‖vStar‖ ^ 2) := by gcongr
        _ = 2 * Real.sqrt ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have h2 : (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) ≤ (1 / M) * (1 + ‖v‖ ^ 2) ^ 2 := by
      calc (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)
          ≤ (1 + ‖v‖ ^ 2) * ((1 / M) * (1 + ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (1 / M) * (1 + ‖v‖ ^ 2) ^ 2 := by ring
    calc |D| ≤ 2 * Real.sqrt ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) := h1
      _ ≤ 2 * Real.sqrt ((1 / M) * (1 + ‖v‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) zero_le_two
      _ = (2 / Real.sqrt M) * (1 + ‖v‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), one_div, Real.sqrt_inv]
          ring
      _ ≤ (β / 2) * (1 + ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrtM (by positivity)
  have hD_bounds := abs_le.mp hD_le
  have hs_star : 1 + ‖vStar‖ ^ 2 ≤ (β / 2) * (1 + ‖v‖ ^ 2) :=
    hratio.trans (mul_le_mul_of_nonneg_right hinvM (by positivity))
  have hpost_ub : ∀ x c' : ℝ, c' ≤ 1 - 8 * β → -1 ≤ c' →
      x ≤ ((1 + c') / 2) * ‖v‖ ^ 2 + ((1 - c') / 2) * ‖vStar‖ ^ 2 + (β / 2) * (1 + ‖v‖ ^ 2) →
      1 + x ≤ (1 - 3 * β) * (1 + ‖v‖ ^ 2) := fun x c' hc_hi hc_lo hx ↦ by
    have hterm1 : ((1 + c') / 2) * ‖v‖ ^ 2 ≤ (1 - 4 * β) * (1 + ‖v‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (show (1 + c') / 2 ≤ 1 - 4 * β by linarith) (sq_nonneg ‖v‖)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hterm2 : ((1 - c') / 2) * ‖vStar‖ ^ 2 ≤ ‖vStar‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (show (1 - c') / 2 ≤ 1 by linarith) (sq_nonneg ‖vStar‖)
    linarith
  have h1p : 1 + ‖sigmaPostVel v vStar σ‖ ^ 2 ≤ (1 - 3 * β) * (1 + ‖v‖ ^ 2) :=
    hpost_ub _ c (by linarith) (by linarith) (by linarith [hp1])
  have h2p : 1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 ≤ (1 - 3 * β) * (1 + ‖v‖ ^ 2) :=
    hpost_ub _ (-c) (by linarith) (by linarith) (by linarith [hp2])
  have hsum := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
  have hS0_le : (1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2) ≤ (3 / 2 : ℝ) * (1 + ‖v‖ ^ 2) := by
    have : 1 + ‖vStar‖ ^ 2 ≤ (1 / 2 : ℝ) * (1 + ‖v‖ ^ 2) :=
      hs_star.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    linarith
  have hexp : (1 - 3 * β) * (1 + ‖v‖ ^ 2) = (1 + ‖v‖ ^ 2) - 3 * β * (1 + ‖v‖ ^ 2) := by ring
  have h1lo : (2 * β) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤
      1 + ‖sigmaPostVel v vStar σ‖ ^ 2 := by
    have h1 : (2 * β) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤ 3 * β * (1 + ‖v‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hS0_le (by linarith)).trans_eq (by ring)
    linarith [h1, h2p, hexp, hsum, sq_nonneg ‖vStar‖]
  have h2lo : (2 * β) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤
      1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 := by
    have h1 : (2 * β) * ((1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)) ≤ 3 * β * (1 + ‖v‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hS0_le (by linarith)).trans_eq (by ring)
    linarith [h1, h1p, hexp, hsum, sq_nonneg ‖vStar‖]
  exact ⟨hne, hrel_lb, h1lo, h1p, h2lo, h2p⟩

private lemma rpow_add_rpow_concave_gap {r a t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (ht1 : a ≤ t) (ht2 : t ≤ 1 - a) :
    a ^ r + (1 - a) ^ r ≤ t ^ r + (1 - t) ^ r ∧ 1 < a ^ r + (1 - a) ^ r := by
  have h1 : 1 < a ^ r + (1 - a) ^ r := by
    have ha_lt1 : a < 1 := by linarith
    have h1a_pos : 0 < 1 - a := by linarith
    have h1a_lt1 : 1 - a < 1 := by linarith
    have hp1 : a < a ^ r := by simpa using Real.rpow_lt_rpow_of_exponent_gt ha0 ha_lt1 hr1
    have hp2 : 1 - a < (1 - a) ^ r := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt h1a_pos h1a_lt1 hr1
    linarith
  refine ⟨?_, h1⟩
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ r) := Real.concaveOn_rpow hr0.le hr1.le
  by_cases ha_eq : a = 1 / 2
  · have ht_eq : t = 1 / 2 := by linarith
    rw [ha_eq, ht_eq]
  · have hden_pos : 0 < 1 - 2 * a := by
      have : a < 1 / 2 := lt_of_le_of_ne ha1 ha_eq
      linarith
    set lam : ℝ := (1 - a - t) / (1 - 2 * a)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden_pos.le
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hden_pos]; linarith
    have hlam_mul : lam * (1 - 2 * a) = 1 - a - t := div_mul_cancel₀ _ hden_pos.ne'
    have ht_comb : lam * a + (1 - lam) * (1 - a) = t := by linarith
    have h1t_comb : (1 - lam) * a + lam * (1 - a) = 1 - t := by linarith
    have h1a_mem : 1 - a ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hc1 := hconc.2 (Set.mem_Ici.mpr ha0.le) h1a_mem hlam0 hlam1 (add_sub_cancel lam 1)
    have hc2 := hconc.2 (Set.mem_Ici.mpr ha0.le) h1a_mem hlam1 hlam0 (sub_add_cancel 1 lam)
    simp only [smul_eq_mul] at hc1 hc2
    rw [ht_comb] at hc1; rw [h1t_comb] at hc2
    linarith

/-! ### 3. Step 1: Concave $C^1_b$ test weight and existence of $L^1_{2 + \gamma/2}$ slice -/

private def concaveWeight (r ε s : ℝ) : ℝ :=
  (1 + s) ^ r / (1 + ε * (1 + s) ^ r)

private lemma hasDerivAt_concaveWeight {r ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    HasDerivAt (concaveWeight r ε)
      (r * (1 + s) ^ (r - 1) / (1 + ε * (1 + s) ^ r) ^ 2) s := by
  have h1s : 0 < 1 + s := by linarith
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r) (r * (1 + s) ^ (r - 1)) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    simpa [mul_one] using h1.rpow_const (Or.inl h1s.ne')
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * (1 + x) ^ r)
      (ε * (r * (1 + s) ^ (r - 1))) s := by
    simpa using (hpow.const_mul ε).const_add 1
  have hden_ne : 1 + ε * (1 + s) ^ r ≠ 0 := by positivity
  have hdiv := hpow.div hden hden_ne
  have halg : (r * (1 + s) ^ (r - 1) * (1 + ε * (1 + s) ^ r) -
      (1 + s) ^ r * (ε * (r * (1 + s) ^ (r - 1)))) / (1 + ε * (1 + s) ^ r) ^ 2 =
      r * (1 + s) ^ (r - 1) / (1 + ε * (1 + s) ^ r) ^ 2 := by ring
  rw [halg] at hdiv
  exact hdiv

private lemma isBoundedC1Vel_concaveWeight {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    IsBoundedC1Vel (fun v : VelSpace3 ↦ concaveWeight r ε (‖v‖ ^ 2)) := by
  have h1_smooth : ContDiff ℝ 1 (fun v : VelSpace3 ↦ (1 + ‖v‖ ^ 2) ^ r) :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun v ↦ by positivity)
  have hden_smooth : ContDiff ℝ 1 (fun v : VelSpace3 ↦ 1 + ε * (1 + ‖v‖ ^ 2) ^ r) :=
    contDiff_const.add (contDiff_const.mul h1_smooth)
  have hsmooth : ContDiff ℝ 1 (fun v : VelSpace3 ↦ concaveWeight r ε (‖v‖ ^ 2)) :=
    h1_smooth.div hden_smooth fun v ↦ by positivity
  refine ⟨hsmooth, ⟨ε⁻¹, by positivity, fun v ↦ ?_⟩, ⟨2 / ε ^ 2, by positivity, fun v ↦ ?_⟩⟩
  · dsimp only [concaveWeight]
    have hnn : 0 ≤ (1 + ‖v‖ ^ 2) ^ r / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) := by positivity
    rw [abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
    have h1 : ε⁻¹ * (ε * (1 + ‖v‖ ^ 2) ^ r) = (1 + ‖v‖ ^ 2) ^ r := by
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    nlinarith [show 0 ≤ ε⁻¹ by positivity]
  · have hd1 : HasFDerivAt (fun x : VelSpace3 ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
      convert (hasStrictFDerivAt_norm_sq v).hasFDerivAt using 1
      ext w; simp [two_smul]
    have hd2 := (hasDerivAt_concaveWeight (r := r) hε (sq_nonneg ‖v‖)).comp_hasFDerivAt v hd1
    change ‖fderiv ℝ (concaveWeight r ε ∘ fun x : VelSpace3 ↦ ‖x‖ ^ 2) v‖ ≤ 2 / ε ^ 2
    rw [hd2.fderiv]
    have hnorm : ‖(r * (1 + ‖v‖ ^ 2) ^ (r - 1) / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ^ 2) •
        ((2 : ℝ) • innerSL ℝ v)‖ ≤ 2 / ε ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_eq_abs, abs_of_nonneg zero_le_two, innerSL_apply_norm]
      have h1s : 1 ≤ 1 + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
      have hv_le : ‖v‖ ≤ (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
          _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hnum : r * (1 + ‖v‖ ^ 2) ^ (r - 1) * (2 * ‖v‖) ≤ 2 * (1 + ‖v‖ ^ 2) ^ (2 * r) := by
        have hp : (1 + ‖v‖ ^ 2) ^ (r - 1) * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ) =
            (1 + ‖v‖ ^ 2) ^ (r - 1 / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hle_exp : (1 + ‖v‖ ^ 2) ^ (r - 1 / 2) ≤ (1 + ‖v‖ ^ 2) ^ (2 * r) :=
          Real.rpow_le_rpow_of_exponent_le h1s (by linarith)
        calc r * (1 + ‖v‖ ^ 2) ^ (r - 1) * (2 * ‖v‖)
            ≤ 1 * (1 + ‖v‖ ^ 2) ^ (r - 1) * (2 * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
          _ = 2 * ((1 + ‖v‖ ^ 2) ^ (r - 1) * (1 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (1 + ‖v‖ ^ 2) ^ (r - 1 / 2) := by rw [hp]
          _ ≤ 2 * (1 + ‖v‖ ^ 2) ^ (2 * r) := mul_le_mul_of_nonneg_left hle_exp zero_le_two
      have hden : ε ^ 2 * (1 + ‖v‖ ^ 2) ^ (2 * r) ≤ (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ^ 2 := by
        have hpow2 : ((1 + ‖v‖ ^ 2) ^ r) ^ 2 = (1 + ‖v‖ ^ 2) ^ (2 * r) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
        nlinarith [show 0 ≤ ε * (1 + ‖v‖ ^ 2) ^ r by positivity]
      have hden_pos : 0 < (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ^ 2 := by positivity
      calc r * (1 + ‖v‖ ^ 2) ^ (r - 1) / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ^ 2 * (2 * ‖v‖)
          = r * (1 + ‖v‖ ^ 2) ^ (r - 1) * (2 * ‖v‖) / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ^ 2 := by ring
        _ ≤ 2 * (1 + ‖v‖ ^ 2) ^ (2 * r) / (ε ^ 2 * (1 + ‖v‖ ^ 2) ^ (2 * r)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 / ε ^ 2 := by field_simp [(by positivity : (1 + ‖v‖ ^ 2) ^ (2 * r) ≠ 0)]
    simpa using hnorm

private lemma concaveWeight_coll_lower {r ε s sStar s' sStar' : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε)
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) (hs' : 0 ≤ s') (hsStar' : 0 ≤ sStar')
    (hsum : s' + sStar' = s + sStar) :
    -((1 + min s sStar) ^ r) ≤
      concaveWeight r ε s' + concaveWeight r ε sStar' -
        concaveWeight r ε s - concaveWeight r ε sStar := by
  let g : ℝ → ℝ := fun u ↦ r * (1 + u) ^ (r - 1) / (1 + ε * (1 + u) ^ r) ^ 2
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    refine ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl h1u.ne'))).div ((continuousAt_const.add (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1u.ne')))).pow 2)
      (by dsimp; positivity)).continuousWithinAt
  have hg_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g b ≤ g a := fun {a b} ha hab ↦ by
    dsimp only [g]
    have h1a : 0 < 1 + a := by linarith
    have h1b : 0 < 1 + b := by linarith
    have hnum : r * (1 + b) ^ (r - 1) ≤ r * (1 + a) ^ (r - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos h1a (by linarith) (by linarith)) hr0.le
    have hpow : (1 + a) ^ r ≤ (1 + b) ^ r :=
      Real.rpow_le_rpow h1a.le (by linarith) hr0.le
    have hden : (1 + ε * (1 + a) ^ r) ^ 2 ≤ (1 + ε * (1 + b) ^ r) ^ 2 := by
      have : 1 + ε * (1 + a) ^ r ≤ 1 + ε * (1 + b) ^ r := by nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hftc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      concaveWeight r ε b - concaveWeight r ε a = ∫ u in a..b, g u := fun {a b} ha hab ↦ by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le hab] at hu
      exact hasDerivAt_concaveWeight hε (ha.trans hu.1)
    · exact (hg_cont.mono fun u (hu : u ∈ Icc a b) ↦ ha.trans hu.1).intervalIntegrable_of_Icc hab
  have hsubadd : concaveWeight r ε (s' + sStar') + concaveWeight r ε 0 ≤
      concaveWeight r ε s' + concaveWeight r ε sStar' := by
    have h1 := hftc hsStar' (show sStar' ≤ s' + sStar' by linarith)
    have h2 := hftc le_rfl hs'
    have hshift : ∫ u in sStar'..(s' + sStar'), g u = ∫ u in (0 : ℝ)..s', g (u + sStar') := by
      have h := (intervalIntegral.integral_comp_add_right g sStar' (a := 0) (b := s')).symm
      rw [zero_add] at h
      exact h
    have hint1 : IntervalIntegrable (fun u ↦ g (u + sStar')) volume 0 s' := by
      have hc : ContinuousOn (fun u ↦ g (u + sStar')) (Icc 0 s') :=
        hg_cont.comp (continuous_id.add continuous_const).continuousOn
          fun u (hu : u ∈ Icc 0 s') ↦ show 0 ≤ u + sStar' by linarith [hu.1]
      exact hc.intervalIntegrable_of_Icc hs'
    have hint2 : IntervalIntegrable g volume 0 s' :=
      (hg_cont.mono fun u (hu : u ∈ Icc 0 s') ↦ hu.1).intervalIntegrable_of_Icc hs'
    have hmono := intervalIntegral.integral_mono_on hs' hint1 hint2 fun u hu ↦
      hg_anti hu.1 (by linarith)
    linarith
  have hmono_w : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → concaveWeight r ε a ≤ concaveWeight r ε b :=
    fun {a b} ha hab ↦ by
      have h1 := hftc ha hab
      have hnn : 0 ≤ ∫ u in a..b, g u :=
        intervalIntegral.integral_nonneg hab fun u hu ↦ by
          dsimp only [g]
          have h1u : 0 < 1 + u := by linarith [hu.1]
          positivity
      linarith
  have hmax : concaveWeight r ε (max s sStar) ≤ concaveWeight r ε (s' + sStar') :=
    hmono_w (le_max_of_le_left hs) (by rw [hsum]; exact max_le (by linarith) (by linarith))
  have hw0 : 0 ≤ concaveWeight r ε 0 := by dsimp only [concaveWeight]; positivity
  have hmin : concaveWeight r ε (min s sStar) ≤ (1 + min s sStar) ^ r := by
    dsimp only [concaveWeight]
    have h1 : 1 ≤ 1 + ε * (1 + min s sStar) ^ r := by
      have : 0 ≤ min s sStar := le_min hs hsStar
      have : 0 ≤ ε * (1 + min s sStar) ^ r := by positivity
      linarith
    exact div_le_self (by have : 0 ≤ min s sStar := le_min hs hsStar; positivity) h1
  have hsum_mm : concaveWeight r ε s + concaveWeight r ε sStar =
      concaveWeight r ε (max s sStar) + concaveWeight r ε (min s sStar) := by
    rcases le_total s sStar with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  linarith

/-- Extracting a finite-moment time slice `t₁ ∈ (a, b)` from a uniform-in-cutoff integrated bound
on `∫_a^b ∫_{L ≤ 1 + ‖v‖^2 ≤ 1 + n} velPolyWeight s v * f τ v dv dτ ≤ C`. -/
lemma exists_memWeightedVelL1_of_trunc_integral_bound {a b s L C : ℝ} (hab : a < b)
    (hs : 0 ≤ s) (hL : 0 ≤ L) (_hC : 0 ≤ C) {f : ℝ → VelSpace3 → ℝ}
    (hf_nn : ∀ t ∈ Icc a b, 0 ≤ᵐ[volume] f t)
    (hf_L1 : ∀ t ∈ Icc a b, Integrable (f t) volume)
    (hcont : ∀ n : ℕ, ContinuousOn (fun τ ↦ ∫ v,
      (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then
        velPolyWeight s v else 0) * f τ v) (Icc a b))
    (hbound : ∀ n : ℕ, (∫ τ in a..b, ∫ v,
      (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then
        velPolyWeight s v else 0) * f τ v) ≤ C) :
    ∃ t₁ ∈ Ioo a b, MemWeightedVelL1 s (f t₁) := by
  let w_n : ℕ → VelSpace3 → ℝ := fun n v ↦
    if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then velPolyWeight s v else 0
  let I_n : ℕ → ℝ → ℝ := fun n τ ↦ ∫ v, w_n n v * f τ v
  have hw_meas : ∀ n : ℕ, Measurable (w_n n) := fun n ↦ by
    have hs1 : MeasurableSet {v : VelSpace3 | L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ)} :=
      (measurableSet_le measurable_const
        (measurable_const.add (continuous_norm.measurable.pow_const 2))).inter
      (measurableSet_le
        (measurable_const.add (continuous_norm.measurable.pow_const 2)) measurable_const)
    exact (continuous_velPolyWeight s).measurable.ite hs1 measurable_const
  have hw_le : ∀ (n : ℕ) (v : VelSpace3), 0 ≤ w_n n v ∧ w_n n v ≤ (1 + (n : ℝ)) ^ (s / 2) := by
    intro n v; dsimp only [w_n]; split_ifs with h
    · refine ⟨(velPolyWeight_pos s v).le, ?_⟩
      rw [velPolyWeight_def]
      exact Real.rpow_le_rpow (by positivity) h.2 (by positivity)
    · exact ⟨le_rfl, by positivity⟩
  have h_int : ∀ (n : ℕ) {τ : ℝ}, τ ∈ Icc a b → Integrable (fun v ↦ w_n n v * f τ v) := by
    intro n τ hτ
    exact (hf_L1 τ hτ).bdd_mul (hw_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_le n v).1]; exact (hw_le n v).2)
  have hI_nn : ∀ (n : ℕ) {τ : ℝ}, τ ∈ Icc a b → 0 ≤ I_n n τ := fun n {τ} hτ ↦
    integral_nonneg_of_ae ((hf_nn τ hτ).mono fun v hv ↦ mul_nonneg (hw_le n v).1 hv)
  have hI_mono : ∀ {τ : ℝ}, τ ∈ Icc a b → Monotone (fun n ↦ ENNReal.ofReal (I_n n τ)) := by
    intro τ hτ m n hmn
    refine ENNReal.ofReal_le_ofReal (integral_mono_ae (h_int m hτ) (h_int n hτ) ?_)
    filter_upwards [hf_nn τ hτ] with v hv
    refine mul_le_mul_of_nonneg_right ?_ hv
    dsimp only [w_n]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, h1.2.trans (by gcongr)⟩
    · exact (velPolyWeight_pos s v).le
    · exact le_rfl
  have hmeas_n : ∀ n : ℕ,
      AEMeasurable (fun τ ↦ ENNReal.ofReal (I_n n τ)) (volume.restrict (Ioo a b)) := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hcont n).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have hmono_ae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      Monotone (fun n ↦ ENNReal.ofReal (I_n n τ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ hI_mono (Ioo_subset_Icc_self hτ)
  have hsup_le : (∫⁻ τ in Ioo a b, ⨆ n, ENNReal.ofReal (I_n n τ)) ≤ ENNReal.ofReal C := by
    rw [lintegral_iSup' hmeas_n hmono_ae]
    refine iSup_le fun n ↦ ?_
    have hint_oo : IntegrableOn (I_n n) (Ioo a b) volume :=
      (hcont n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn_oo : 0 ≤ᵐ[volume.restrict (Ioo a b)] I_n n :=
      (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ hI_nn n (Ioo_subset_Icc_self hτ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlt_top_ae : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (⨆ n, ENNReal.ofReal (I_n n τ)) < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup hmeas_n) (lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top).ne
  have hex : ∃ t₁ ∈ Ioo a b, (⨆ n, ENNReal.ofReal (I_n n t₁)) < ⊤ := by
    by_contra hnone
    push Not at hnone
    have hnull : volume.restrict (Ioo a b) {τ | ¬ (⨆ n, ENNReal.ofReal (I_n n τ)) < ⊤} = 0 :=
      ae_iff.mp hlt_top_ae
    have hsub : Ioo a b ⊆ {τ | ¬ (⨆ n, ENNReal.ofReal (I_n n τ)) < ⊤} := fun τ hτ ↦ by
      simpa [not_lt] using hnone τ hτ
    have hvol0 : volume (Ioo a b) = 0 := by
      have := measure_mono_null hsub hnull
      simpa [Measure.restrict_apply measurableSet_Ioo] using this
    rw [Real.volume_Ioo] at hvol0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0
  obtain ⟨t₁, ht₁, ht₁_top⟩ := hex
  have ht₁_Icc : t₁ ∈ Icc a b := Ioo_subset_Icc_self ht₁
  refine ⟨t₁, ht₁, ?_⟩
  rw [memWeightedVelL1_iff]
  have hf_meas : AEStronglyMeasurable (f t₁) volume := (hf_L1 t₁ ht₁_Icc).aestronglyMeasurable
  refine ⟨hf_meas.mul (continuous_velPolyWeight s).aestronglyMeasurable, ?_⟩
  -- Compare with truncated lintegral + bounded lower region
  let g_n : ℕ → VelSpace3 → ENNReal := fun n v ↦ ENNReal.ofReal (w_n n v * |f t₁ v|)
  have hg_meas : ∀ n : ℕ, AEMeasurable (g_n n) volume := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hw_meas n).aemeasurable.mul hf_meas.aemeasurable.norm)
  have hg_mono : ∀ᵐ v ∂(volume : Measure VelSpace3), Monotone (fun n ↦ g_n n v) :=
    Filter.Eventually.of_forall fun v m n hmn ↦ by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      dsimp only [w_n]; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨h1.1, h1.2.trans (by gcongr)⟩
      · exact (velPolyWeight_pos s v).le
      · exact le_rfl
  have hg_lint : ∀ n : ℕ, ∫⁻ v, g_n n v = ENNReal.ofReal (I_n n t₁) := fun n ↦ by
    have hae : (fun v ↦ g_n n v) =ᵐ[volume] (fun v ↦ ENNReal.ofReal (w_n n v * f t₁ v)) :=
      (hf_nn t₁ ht₁_Icc).mono fun v hv ↦ by dsimp only [g_n]; rw [abs_of_nonneg hv]
    rw [lintegral_congr_ae hae]
    exact (ofReal_integral_eq_lintegral_ofReal (h_int n ht₁_Icc)
      ((hf_nn t₁ ht₁_Icc).mono fun v hv ↦ mul_nonneg (hw_le n v).1 hv)).symm
  have hsup_pt : ∀ v : VelSpace3,
      ENNReal.ofReal ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|) ≤
        ⨆ n, g_n n v := fun v ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (‖v‖ ^ 2)
    refine le_trans ?_ (le_iSup (fun k ↦ g_n k v) n)
    dsimp only [g_n, w_n]
    have hle : 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) := by linarith
    by_cases hL_v : L ≤ 1 + ‖v‖ ^ 2 <;> simp [hL_v, hle]
  have htail_lt :
      ∫⁻ v, ENNReal.ofReal ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|) < ⊤ := by
    calc ∫⁻ v, ENNReal.ofReal ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|)
        ≤ ∫⁻ v, ⨆ n, g_n n v := lintegral_mono hsup_pt
      _ = ⨆ n, ∫⁻ v, g_n n v := lintegral_iSup' hg_meas hg_mono
      _ = ⨆ n, ENNReal.ofReal (I_n n t₁) := by simp_rw [hg_lint]
      _ < ⊤ := ht₁_top
  have hlow_lt : ∫⁻ v, ENNReal.ofReal ((1 + L) ^ (s / 2) * |f t₁ v|) < ⊤ := by
    have hint_low : Integrable (fun v ↦ (1 + L) ^ (s / 2) * |f t₁ v|) :=
      (hf_L1 t₁ ht₁_Icc).abs.const_mul ((1 + L) ^ (s / 2))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_low
      (Filter.Eventually.of_forall fun v ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [HasFiniteIntegral]
  have hpt_enorm : ∀ v : VelSpace3,
      ‖f t₁ v * velPolyWeight s v‖ₑ ≤
        ENNReal.ofReal ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|) +
        ENNReal.ofReal ((1 + L) ^ (s / 2) * |f t₁ v|) := fun v ↦ by
    have hnn1 : 0 ≤ (if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v| :=
      mul_nonneg (ite_nonneg (velPolyWeight_pos s v).le le_rfl) (abs_nonneg _)
    have hnn2 : 0 ≤ (1 + L) ^ (s / 2) * |f t₁ v| := by positivity
    rw [← ENNReal.ofReal_add hnn1 hnn2,
      Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos s v).le, mul_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hL_v
    · linarith [show 0 ≤ (1 + L) ^ (s / 2) * |f t₁ v| by positivity]
    · rw [zero_mul, zero_add]
      have h1 : velPolyWeight s v ≤ (1 + L) ^ (s / 2) := by
        rw [velPolyWeight_def]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  calc ∫⁻ v, ‖f t₁ v * velPolyWeight s v‖ₑ
      ≤ ∫⁻ v, (ENNReal.ofReal
          ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|) +
          ENNReal.ofReal ((1 + L) ^ (s / 2) * |f t₁ v|)) := lintegral_mono hpt_enorm
    _ = (∫⁻ v, ENNReal.ofReal
          ((if L ≤ 1 + ‖v‖ ^ 2 then velPolyWeight s v else 0) * |f t₁ v|)) +
        (∫⁻ v, ENNReal.ofReal ((1 + L) ^ (s / 2) * |f t₁ v|)) := by
          refine lintegral_add_left' ?_ _
          have hs_L : MeasurableSet {v : VelSpace3 | L ≤ 1 + ‖v‖ ^ 2} :=
            measurableSet_le measurable_const
              (measurable_const.add (continuous_norm.measurable.pow_const 2))
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            (((continuous_velPolyWeight s).measurable.ite hs_L
              measurable_const).aemeasurable.mul hf_meas.aemeasurable.norm)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨htail_lt, hlow_lt⟩

private lemma concaveWeight_good_region_lower {γ η R₀ M₁ A ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hR₀_ge1 : 1 ≤ R₀) (hM₁_sep : 16 / (η / 8) ^ 2 ≤ M₁)
    (hM₁_gap : (1 / M₁) ^ (1 - γ / 4) ≤
      ((2 * (η / 8)) ^ (1 - γ / 4) + (1 - 2 * (η / 8)) ^ (1 - γ / 4) - 1) / 4)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ (((2 * (η / 8)) ^ (1 - γ / 4) + (1 - 2 * (η / 8)) ^ (1 - γ / 4) - 1) / 4) /
      (2 + A + R₀ ^ 2) ^ (1 - γ / 4))
    {v vStar σ : VelSpace3} (hσ : ‖σ‖ = 1)
    (hv_lo : M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2) (hv_hi : 1 + ‖v‖ ^ 2 ≤ 1 + A)
    (hvStar : ‖vStar‖ ≤ R₀) (hcos : |⟪relVelDir v vStar, σ⟫| ≤ 1 - η) :
    (((2 * (η / 8)) ^ (1 - γ / 4) + (1 - 2 * (η / 8)) ^ (1 - γ / 4) - 1) / 16) *
        velPolyWeight (2 + γ / 2) v ≤
      ‖v - vStar‖ ^ γ *
        (concaveWeight (1 - γ / 4) ε (‖sigmaPostVel v vStar σ‖ ^ 2) +
          concaveWeight (1 - γ / 4) ε (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
          concaveWeight (1 - γ / 4) ε (‖v‖ ^ 2) -
          concaveWeight (1 - γ / 4) ε (‖vStar‖ ^ 2)) := by
  set r : ℝ := 1 - γ / 4
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  set β : ℝ := η / 8
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 16 := by dsimp only [β]; linarith
  set θ_r : ℝ := (2 * β) ^ r + (1 - 2 * β) ^ r - 1
  have hθr_pos : 0 < θ_r := by
    have h := (rpow_add_rpow_concave_gap hr0 hr1 (a := 2 * β) (t := 2 * β) (by linarith)
      (by linarith) le_rfl (by linarith)).2
    dsimp only [θ_r]; linarith
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) hM₁_sep
  have hsum_sq := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
  obtain ⟨_, hrel_lb, h1lo, _, h2lo, _⟩ :=
    cutoff_postVel_separation hγ0 hγ1 hη0 hη1 hR₀_ge1 hM₁_sep hσ hvStar hv_lo hcos
  set S₀ : ℝ := (1 + ‖v‖ ^ 2) + (1 + ‖vStar‖ ^ 2)
  have hS₀_pos : 0 < S₀ := by dsimp only [S₀]; positivity
  have hS₀_sum : (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) +
      (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) = S₀ := by dsimp only [S₀]; linarith
  set t : ℝ := (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) / S₀
  have ht1 : 2 * β ≤ t := (le_div_iff₀ hS₀_pos).mpr h1lo
  have h1t_eq : 1 - t = (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) / S₀ := by
    have hne := hS₀_pos.ne'; dsimp only [t]; field_simp; linarith
  have ht2 : t ≤ 1 - 2 * β := by
    have h1t : 2 * β ≤ 1 - t := by rw [h1t_eq]; exact (le_div_iff₀ hS₀_pos).mpr h2lo
    linarith
  have hgap := (rpow_add_rpow_concave_gap hr0 hr1 (a := 2 * β) (t := t)
    (by linarith) (by linarith) ht1 ht2).1
  have hsum_r : (1 + θ_r) * (1 + ‖v‖ ^ 2) ^ r ≤
      (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) ^ r +
        (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) ^ r := by
    have hS₀_ge : 1 + ‖v‖ ^ 2 ≤ S₀ := by dsimp only [S₀]; linarith [sq_nonneg ‖vStar‖]
    have h1 : 1 + ‖sigmaPostVel v vStar σ‖ ^ 2 = t * S₀ := (div_mul_cancel₀ _ hS₀_pos.ne').symm
    have h2 : 1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 = (1 - t) * S₀ := by
      rw [h1t_eq, div_mul_cancel₀ _ hS₀_pos.ne']
    have hl : (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) ^ r +
        (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) ^ r = (t ^ r + (1 - t) ^ r) * S₀ ^ r := by
      rw [h1, h2, Real.mul_rpow (by linarith) hS₀_pos.le,
        Real.mul_rpow (by linarith) hS₀_pos.le]; ring
    rw [hl]
    exact mul_le_mul (by dsimp only [θ_r]; linarith)
      (Real.rpow_le_rpow (by positivity) hS₀_ge hr0.le) (by positivity) (by linarith)
  have hε_bound : ∀ u : ℝ, 0 ≤ u → 1 + u ≤ 2 + A + R₀ ^ 2 → ε * (1 + u) ^ r ≤ θ_r / 4 :=
    fun u hu hle ↦ by
      have h2 : (1 + u) ^ r ≤ (2 + A + R₀ ^ 2) ^ r :=
        Real.rpow_le_rpow (by positivity) hle hr0.le
      have hA0 : 0 < 2 + A + R₀ ^ 2 := by nlinarith [sq_nonneg ‖v‖, hv_hi, sq_nonneg R₀]
      calc ε * (1 + u) ^ r ≤ ((θ_r / 4) / (2 + A + R₀ ^ 2) ^ r) * (2 + A + R₀ ^ 2) ^ r :=
            mul_le_mul hε_le h2 (by positivity) (by positivity)
        _ = θ_r / 4 := div_mul_cancel₀ _ (by positivity)
  have hvS_sq : ‖vStar‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvStar 2
  have hden1 : 1 + ε * (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) ^ r ≤ 1 + θ_r / 4 := by
    have hle : 1 + ‖sigmaPostVel v vStar σ‖ ^ 2 ≤ 2 + A + R₀ ^ 2 := by
      linarith [hsum_sq, hv_hi, hvS_sq, sq_nonneg ‖sigmaPostVelStar v vStar σ‖]
    linarith [hε_bound _ (sq_nonneg _) hle]
  have hden2 : 1 + ε * (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) ^ r ≤ 1 + θ_r / 4 := by
    have hle : 1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 ≤ 2 + A + R₀ ^ 2 := by
      linarith [hsum_sq, hv_hi, hvS_sq, sq_nonneg ‖sigmaPostVel v vStar σ‖]
    linarith [hε_bound _ (sq_nonneg _) hle]
  have hφ_post : ((1 + θ_r) / (1 + θ_r / 4)) * (1 + ‖v‖ ^ 2) ^ r ≤
      concaveWeight r ε (‖sigmaPostVel v vStar σ‖ ^ 2) +
        concaveWeight r ε (‖sigmaPostVelStar v vStar σ‖ ^ 2) := by
    dsimp only [concaveWeight]
    have h1 := div_le_div_of_nonneg_left
      (show 0 ≤ (1 + ‖sigmaPostVel v vStar σ‖ ^ 2) ^ r by positivity) (by positivity) hden1
    have h2 := div_le_div_of_nonneg_left
      (show 0 ≤ (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) ^ r by positivity) (by positivity) hden2
    rw [show ((1 + θ_r) / (1 + θ_r / 4)) * (1 + ‖v‖ ^ 2) ^ r =
      ((1 + θ_r) * (1 + ‖v‖ ^ 2) ^ r) / (1 + θ_r / 4) by ring]
    calc ((1 + θ_r) * (1 + ‖v‖ ^ 2) ^ r) / (1 + θ_r / 4)
        ≤ ((1 + ‖sigmaPostVel v vStar σ‖ ^ 2) ^ r +
            (1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2) ^ r) / (1 + θ_r / 4) :=
          div_le_div_of_nonneg_right hsum_r (by positivity)
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add h1 h2
  have hφ_pre : concaveWeight r ε (‖v‖ ^ 2) + concaveWeight r ε (‖vStar‖ ^ 2) ≤
      (1 + θ_r / 4) * (1 + ‖v‖ ^ 2) ^ r := by
    dsimp only [concaveWeight]
    have h1 : (1 + ‖v‖ ^ 2) ^ r / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ≤ (1 + ‖v‖ ^ 2) ^ r :=
      div_le_self (by positivity) (by linarith [show 0 ≤ ε * (1 + ‖v‖ ^ 2) ^ r by positivity])
    have h2 : (1 + ‖vStar‖ ^ 2) ^ r / (1 + ε * (1 + ‖vStar‖ ^ 2) ^ r) ≤ (1 + ‖vStar‖ ^ 2) ^ r :=
      div_le_self (by positivity) (by linarith [show 0 ≤ ε * (1 + ‖vStar‖ ^ 2) ^ r by positivity])
    have h3 : (1 + ‖vStar‖ ^ 2) ^ r ≤ (θ_r / 4) * (1 + ‖v‖ ^ 2) ^ r := by
      have hvS_le : 1 + ‖vStar‖ ^ 2 ≤ (1 / M₁) * (1 + ‖v‖ ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM₁_pos]
        have := mul_le_mul_of_nonneg_left (show 1 + ‖vStar‖ ^ 2 ≤ 1 + R₀ ^ 2 by linarith [hvS_sq])
          hM₁_pos.le
        linarith
      calc (1 + ‖vStar‖ ^ 2) ^ r ≤ ((1 / M₁) * (1 + ‖v‖ ^ 2)) ^ r :=
            Real.rpow_le_rpow (by positivity) hvS_le hr0.le
        _ = (1 / M₁) ^ r * (1 + ‖v‖ ^ 2) ^ r := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (θ_r / 4) * (1 + ‖v‖ ^ 2) ^ r := mul_le_mul_of_nonneg_right hM₁_gap (by positivity)
    linarith
  have hθr_le1 : θ_r ≤ 1 := by
    have h1 : (2 * β) ^ r ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hr0.le
    have h2 : (1 - 2 * β) ^ r ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hr0.le
    dsimp only [θ_r]; linarith
  have hfrac : θ_r / 4 ≤ (1 + θ_r) / (1 + θ_r / 4) - (1 + θ_r / 4) := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have hsq : θ_r * θ_r ≤ θ_r := by simpa using mul_le_mul_of_nonneg_left hθr_le1 hθr_pos.le
    linarith
  have hΔφ : (θ_r / 4) * (1 + ‖v‖ ^ 2) ^ r ≤
      concaveWeight r ε (‖sigmaPostVel v vStar σ‖ ^ 2) +
        concaveWeight r ε (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
        concaveWeight r ε (‖v‖ ^ 2) - concaveWeight r ε (‖vStar‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ (1 + ‖v‖ ^ 2) ^ r by positivity)
    linarith
  have hpow : (1 + ‖v‖ ^ 2) ^ (γ / 2) * (1 + ‖v‖ ^ 2) ^ r = velPolyWeight (2 + γ / 2) v := by
    rw [velPolyWeight_def, ← Real.rpow_add (by positivity)]; congr 1; dsimp only [r]; ring
  calc (θ_r / 16) * velPolyWeight (2 + γ / 2) v
      = ((1 / 4 : ℝ) * (1 + ‖v‖ ^ 2) ^ (γ / 2)) * ((θ_r / 4) * (1 + ‖v‖ ^ 2) ^ r) := by
        rw [← hpow]; ring
    _ ≤ ‖v - vStar‖ ^ γ * (concaveWeight r ε (‖sigmaPostVel v vStar σ‖ ^ 2) +
          concaveWeight r ε (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
          concaveWeight r ε (‖v‖ ^ 2) - concaveWeight r ε (‖vStar‖ ^ 2)) :=
        mul_le_mul hrel_lb hΔφ (by positivity) (by positivity)

private lemma concaveWeight_collisionForm_lower {γ η M₀ E₀ M₁ A ε : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) (hM₁_sep : 16 / (η / 8) ^ 2 ≤ M₁)
    (hM₁_gap : (1 / M₁) ^ (1 - γ / 4) ≤
      ((2 * (η / 8)) ^ (1 - γ / 4) + (1 - 2 * (η / 8)) ^ (1 - γ / 4) - 1) / 4)
    (hA : 0 ≤ A) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (((2 * (η / 8)) ^ (1 - γ / 4) + (1 - 2 * (η / 8)) ^ (1 - γ / 4) - 1) / 4) /
      (2 + A + (max 1 (Real.sqrt (2 * E₀ / M₀))) ^ 2) ^ (1 - γ / 4))
    {u : VelSpace3 → ℝ} (hu_nn : 0 ≤ᵐ[volume] u) (hu_l2 : MemWeightedVelL1 2 u)
    (hu_mass : ∫ v, u v = M₀) (hu_kin : velKineticEnergy u = E₀) :
    let R₀ := max 1 (Real.sqrt (2 * E₀ / M₀))
    let r := 1 - γ / 4
    let θ_r := (2 * (η / 8)) ^ r + (1 - 2 * (η / 8)) ^ r - 1
    let κ := 2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
      (if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0)
    ((1 / 2 : ℝ) * ((θ_r / 4) * (1 / 4 : ℝ)) * (M₀ / 2) * κ) *
        (∫ v, (if M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
          velPolyWeight (2 + γ / 2) v else 0) * u v) -
        cutoffSphMass b * (M₀ + E₀) ^ 2 ≤
      sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u
        (fun v ↦ concaveWeight r ε (‖v‖ ^ 2)) := by
  intro R₀ r θ_r κ
  have hγ0 : 0 < γ := hb.1
  have hγ1 : γ ≤ 1 := hb.2.1
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  set β : ℝ := η / 8
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 16 := by dsimp only [β]; linarith
  have hθr_pos : 0 < θ_r := by
    have h := (rpow_add_rpow_concave_gap hr0 hr1 (a := 2 * β) (t := 2 * β) (by linarith)
      (by linarith) le_rfl (by linarith)).2
    dsimp only [θ_r, β]; linarith
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hnorm2 : weightedVelL1Norm 2 u = M₀ + E₀ := by
    rw [weightedVelL1Norm_def, ← hu_mass, ← hu_kin, velKineticEnergy_def]
    have h1 : ∫ v, |u v| * velPolyWeight 2 v = ∫ v, (u v + ‖v‖ ^ 2 * u v) := by
      refine integral_congr_ae (hu_nn.mono fun v hv ↦ ?_)
      dsimp only; rw [abs_of_nonneg hv, velPolyWeight_two]; ring
    have hnorm_int : Integrable (fun v ↦ ‖v‖ ^ 2 * u v) := by
      refine hu_l2.integrable_abs.mono'
        ((continuous_norm.pow 2).aestronglyMeasurable.mul
          (hu_l2.integrable zero_le_two).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), velPolyWeight_two, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [h1, integral_add (hu_l2.integrable zero_le_two) hnorm_int]
  let φ : VelSpace3 → ℝ := fun v ↦ concaveWeight r ε (‖v‖ ^ 2)
  have hφ_c1 : IsBoundedC1Vel φ := isBoundedC1Vel_concaveWeight hr0 hr1 hε_pos
  rw [sigmaWeakCollisionForm_cutoff_symm_eq hb hu_l2 hφ_c1]
  set μ := ((volume : Measure VelSpace3).prod (volume : Measure VelSpace3)).prod
    (volume : Measure VelSpace3).toSphere
  let g_good : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ := fun z ↦
    if M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
        ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η then
      (θ_r / 16) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        (velPolyWeight (2 + γ / 2) z.1.1 * u z.1.1) * u z.1.2
    else 0
  let g_bad : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ := fun z ↦
    2 * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
      (|u z.1.1| * velPolyWeight 2 z.1.1) * (|u z.1.2| * velPolyWeight 2 z.1.2)
  have hbad_pair := integral_cutoff_sphere_prod hb hu_l2.integrable_abs hu_l2.integrable_abs
  have hbad_int : Integrable g_bad μ := by
    simpa only [g_bad, mul_assoc] using hbad_pair.1.const_mul 2
  have hbad_eq : ∫ z, g_bad z ∂μ = 2 * cutoffSphMass b * (M₀ + E₀) ^ 2 := by
    have h1 : ∫ z, g_bad z ∂μ = 2 * ∫ z, b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        (|u z.1.1| * velPolyWeight 2 z.1.1) * (|u z.1.2| * velPolyWeight 2 z.1.2) ∂μ := by
      rw [← integral_const_mul]; congr 1; ext z; dsimp only [g_bad]; ring
    rw [h1, hbad_pair.2, ← weightedVelL1Norm_def, hnorm2]; ring
  let p_v : VelSpace3 → ℝ := fun v ↦
    (if M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
      velPolyWeight (2 + γ / 2) v else 0) * u v
  let q_v : VelSpace3 → ℝ := fun vStar ↦ (if ‖vStar‖ ≤ R₀ then (1 : ℝ) else 0) * u vStar
  have hp_int : Integrable p_v := by
    refine (hu_l2.integrable zero_le_two).abs.const_mul ((1 + A) ^ (1 + γ / 4))
      |>.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
    · have hs : MeasurableSet {v : VelSpace3 | M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧
          1 + ‖v‖ ^ 2 ≤ 1 + A} :=
        (measurableSet_le measurable_const
          (measurable_const.add (continuous_norm.measurable.pow_const 2))).inter
        (measurableSet_le (measurable_const.add (continuous_norm.measurable.pow_const 2))
          measurable_const)
      exact ((continuous_velPolyWeight _).measurable.ite hs measurable_const).aestronglyMeasurable
        |>.mul (hu_l2.integrable zero_le_two).aestronglyMeasurable
    · dsimp only [p_v]; split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ v).le]
        have hle : velPolyWeight (2 + γ / 2) v ≤ (1 + A) ^ (1 + γ / 4) := by
          rw [velPolyWeight_def, show (2 + γ / 2) / 2 = 1 + γ / 4 by ring]
          exact Real.rpow_le_rpow (by positivity) h.2 (by positivity)
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      · rw [zero_mul, Real.norm_eq_abs, abs_zero]; positivity
  have hq_int : Integrable q_v := by
    refine (hu_l2.integrable zero_le_two).abs.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
    · exact (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_const measurable_const).aestronglyMeasurable.mul
        (hu_l2.integrable zero_le_two).aestronglyMeasurable
    · dsimp only [q_v]; split_ifs <;> simp [abs_nonneg]
  have hgood_dom : Integrable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        (θ_r / 16) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          |p_v z.1.1| * |q_v z.1.2|) μ := by
    simpa only [mul_assoc] using
      (integral_cutoff_sphere_prod hb hp_int.abs hq_int.abs).1.const_mul (θ_r / 16)
  have hgood_int : Integrable g_good μ := by
    refine hgood_dom.mono' ?_ ?_
    · have hnorm1 : Measurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            1 + ‖z.1.1‖ ^ 2) :=
        measurable_const.add
          ((continuous_norm.comp (continuous_fst.comp continuous_fst)).measurable.pow_const 2)
      have hnorm2 : Measurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ ‖z.1.2‖) :=
        (continuous_norm.comp (continuous_snd.comp continuous_fst)).measurable
      have hdir : Measurable (fun p : VelSpace3 × VelSpace3 ↦ relVelDir p.1 p.2) := by
        simp only [relVelDir_def]; fun_prop
      have hrel_m : Measurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
        continuous_inner.measurable.comp
          ((hdir.comp measurable_fst).prodMk
            (continuous_subtype_val.measurable.comp measurable_snd))
      have hs_good : MeasurableSet
          {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
            M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
            ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η} :=
        (measurableSet_le measurable_const hnorm1).inter
          ((measurableSet_le hnorm1 measurable_const).inter
            ((measurableSet_le hnorm2 measurable_const).inter
              (measurableSet_le (continuous_abs.measurable.comp hrel_m) measurable_const)))
      have hb_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) μ :=
        (hb.2.2.1.comp hrel_m).aestronglyMeasurable
      have hu_m : AEStronglyMeasurable u volume :=
        (hu_l2.integrable zero_le_two).aestronglyMeasurable
      have hu1_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.1) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
      have hu2_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.2) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
      have hw_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            velPolyWeight (2 + γ / 2) z.1.1) μ :=
        ((continuous_velPolyWeight _).comp
          (continuous_fst.comp continuous_fst)).aestronglyMeasurable
      have hraw := (((aestronglyMeasurable_const (b := θ_r / 16)).mul hb_m).mul
        (hw_m.mul hu1_m)).mul hu2_m
      let s_good : Set ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) :=
        {z | M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
          ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η}
      have heq : g_good = s_good.indicator (fun z ↦
          (θ_r / 16) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            (velPolyWeight (2 + γ / 2) z.1.1 * u z.1.1) * u z.1.2) := by
        ext z; dsimp only [g_good, s_good]; simp [Set.indicator]
      rw [heq]; exact hraw.indicator hs_good
    · filter_upwards [ae_b_nonneg_triple hb] with z hbz
      dsimp only [g_good, p_v, q_v]
      by_cases h : M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
          ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η
      · simp only [h, and_self, ite_true, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ θ_r / 16 by positivity), abs_of_nonneg hbz, le_refl]
      · simp only [h, ite_false, Real.norm_eq_abs, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hbz) (abs_nonneg _)) (abs_nonneg _)
  have hgood_eq : ∫ z, g_good z ∂μ = (θ_r / 16) * κ * (∫ v, p_v v) *
      (∫ vStar in Metric.closedBall (0 : VelSpace3) R₀, u vStar) := by
    rw [integral_prod _ hgood_int]
    have hinner : ∀ p : VelSpace3 × VelSpace3,
        (∫ σ : Metric.sphere (0 : VelSpace3) 1, g_good (p, σ)
          ∂(volume : Measure VelSpace3).toSphere) = (θ_r / 16) * κ * p_v p.1 * q_v p.2 := by
      intro p
      by_cases hp_cond : M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖p.1‖ ^ 2 ∧ 1 + ‖p.1‖ ^ 2 ≤ 1 + A ∧ ‖p.2‖ ≤ R₀
      · have hne : p.1 ≠ p.2 := by
          have h4096 : (4096 : ℝ) ≤ M₁ := by
            have : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hβ0.le hβ1.le 2
            have : (4096 : ℝ) ≤ 16 / β ^ 2 := by
              rw [le_div_iff₀ (pow_pos hβ0 2)]
              linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 4096 by norm_num)]
            linarith
          have h1 : 4 * ‖p.2‖ ^ 2 < ‖p.1‖ ^ 2 := by
            have hR : 1 + ‖p.2‖ ^ 2 ≤ 1 + R₀ ^ 2 := by
              linarith [pow_le_pow_left₀ (norm_nonneg _) hp_cond.2.2 2]
            have h2 := (mul_le_mul_of_nonneg_right h4096 (by positivity)).trans
              ((mul_le_mul_of_nonneg_left hR (by linarith)).trans hp_cond.1)
            linarith [sq_nonneg ‖p.2‖]
          intro heq; rw [heq] at h1; linarith [sq_nonneg ‖p.2‖]
        have hfn_eq : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ g_good (p, σ)) =
            fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ ((θ_r / 16) * p_v p.1 * q_v p.2) *
              (if |⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫| ≤ 1 - η then
                b ⟪relVelDir p.1 p.2, (σ : VelSpace3)⟫ else 0) := by
          ext σ; dsimp only [g_good, p_v, q_v]
          simp only [hp_cond.1, hp_cond.2.1, hp_cond.2.2, and_self, ite_true, true_and, one_mul]
          split_ifs <;> ring
        rw [hfn_eq, integral_const_mul, integral_toSphere_window_eq hb (norm_relVelDir hne)]
        dsimp only [κ]; ring
      · have h0 : ∀ σ : Metric.sphere (0 : VelSpace3) 1, g_good (p, σ) = 0 := fun σ ↦ by
          dsimp only [g_good]
          exact ite_eq_right_iff.mpr fun h ↦ (hp_cond ⟨h.1, h.2.1, h.2.2.1⟩).elim
        have hr0' : p_v p.1 * q_v p.2 = 0 := by
          dsimp only [p_v, q_v]; split_ifs with h1 h2
          · exact (hp_cond ⟨h1.1, h1.2, h2⟩).elim
          · ring
          · ring
          · ring
        simp [h0, mul_assoc, hr0']
    simp_rw [hinner]
    have hconst : (fun p : VelSpace3 × VelSpace3 ↦ (θ_r / 16) * κ * p_v p.1 * q_v p.2) =
        fun p ↦ ((θ_r / 16) * κ) * (p_v p.1 * q_v p.2) := by ext p; ring
    rw [hconst, integral_const_mul, integral_prod_mul p_v q_v]
    have hq_ball : ∫ vStar, q_v vStar =
        ∫ vStar in Metric.closedBall (0 : VelSpace3) R₀, u vStar := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext vStar; dsimp only [q_v]
      by_cases h : ‖vStar‖ ≤ R₀ <;>
        simp [Set.indicator, Metric.mem_closedBall, dist_zero_right, h]
    rw [hq_ball]; ring
  have hcoll_int : Integrable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          u z.1.1 * u z.1.2 *
          (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
            φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1 - φ z.1.2)) μ := by
    obtain ⟨M, _, hM⟩ := hφ_c1.2.1
    have h1 := integrable_cutoff_triple_mul hb hu_l2 hu_l2
      hφ_c1.1.continuous.aestronglyMeasurable hM
    have h2 : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * u z.1.1 * u z.1.2 *
          (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2)) μ := by
      refine (measurePreserving_exchange_triple_mom.integrable_comp_of_integrable h1).congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply]
      have hsp : sigmaPostVel z.1.2 z.1.1 (-(z.2 : VelSpace3)) =
          sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3) := by
        rw [sigmaPostVel_def, sigmaPostVelStar_def, add_comm z.1.2 z.1.1, norm_sub_rev,
          smul_neg, ← sub_eq_add_neg]
      rw [norm_sub_rev, relVelDir_swap, inner_neg_left, inner_neg_right, neg_neg, hsp]; ring
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply]; ring)
  have hu1_nn : ∀ᵐ z ∂μ, 0 ≤ u z.1.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae hu_nn
  have hu2_nn : ∀ᵐ z ∂μ, 0 ≤ u z.1.2 :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae hu_nn
  have hpt : ∀ᵐ z ∂μ, g_good z - g_bad z ≤
      ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * u z.1.1 * u z.1.2 *
        (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
          φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1 - φ z.1.2) := by
    filter_upwards [ae_b_nonneg_triple hb, hu1_nn, hu2_nn] with z hbz hu1 hu2
    set v := z.1.1; set vStar := z.1.2; set σ : VelSpace3 := (z.2 : VelSpace3)
    have hσ : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.2
    have hsum_sq := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
    have hbad_nn : 0 ≤ g_bad z := by
      dsimp only [g_bad]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hbz)
        (mul_nonneg (abs_nonneg _) (velPolyWeight_pos 2 _).le))
        (mul_nonneg (abs_nonneg _) (velPolyWeight_pos 2 _).le)
    by_cases hgood : M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A ∧
        ‖vStar‖ ≤ R₀ ∧ |⟪relVelDir v vStar, σ⟫| ≤ 1 - η
    · have hprod := concaveWeight_good_region_lower hγ0 hγ1 hη0 hη1 hR₀_ge1 hM₁_sep hM₁_gap
        hε_pos hε_le hσ hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
      have hgg : g_good z = (θ_r / 16) * b ⟪relVelDir v vStar, σ⟫ *
          (velPolyWeight (2 + γ / 2) v * u v) * u vStar := by
        dsimp only [g_good]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hgood).elim
      rw [hgg]
      have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hbz hu1) hu2)
      dsimp only [φ]; linarith
    · have hgg0 : g_good z = 0 := by
        dsimp only [g_good]; exact ite_eq_right_iff.mpr fun h ↦ (hgood h).elim
      rw [hgg0, zero_sub]
      have hlow := concaveWeight_coll_lower hr0 hr1 hε_pos (sq_nonneg ‖v‖) (sq_nonneg ‖vStar‖)
        (sq_nonneg _) (sq_nonneg _) hsum_sq
      have hrel_ub : ‖v - vStar‖ ^ γ * (1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2)) ^ r ≤
          2 * velPolyWeight 2 v * velPolyWeight 2 vStar := by
        have hr1' : ‖v - vStar‖ ^ γ ≤ 2 * (1 + max (‖v‖ ^ 2) (‖vStar‖ ^ 2)) := by
          have h1 := norm_sub_rpow_le_velPolyWeight_add hγ0 hγ1 v vStar
          have h2 : velPolyWeight γ vStar ≤ velPolyWeight 2 vStar :=
            velPolyWeight_mono (by linarith) vStar
          rw [velPolyWeight_two] at h1 h2
          linarith [le_max_left (‖v‖ ^ 2) (‖vStar‖ ^ 2), le_max_right (‖v‖ ^ 2) (‖vStar‖ ^ 2)]
        have hr2' : (1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2)) ^ r ≤ 1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2) := by
          have h1 : 1 ≤ 1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2) := by
            linarith [le_min (sq_nonneg ‖v‖) (sq_nonneg ‖vStar‖)]
          simpa using Real.rpow_le_rpow_of_exponent_le h1 hr1.le
        have hprod_mm : (1 + max (‖v‖ ^ 2) (‖vStar‖ ^ 2)) * (1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2)) =
            velPolyWeight 2 v * velPolyWeight 2 vStar := by
          rw [velPolyWeight_two, velPolyWeight_two]
          rcases le_total (‖v‖ ^ 2) (‖vStar‖ ^ 2) with h | h
          · rw [max_eq_right h, min_eq_left h, mul_comm]
          · rw [max_eq_left h, min_eq_right h]
        calc ‖v - vStar‖ ^ γ * (1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2)) ^ r
            ≤ (2 * (1 + max (‖v‖ ^ 2) (‖vStar‖ ^ 2))) * (1 + min (‖v‖ ^ 2) (‖vStar‖ ^ 2)) :=
              mul_le_mul hr1' hr2' (by positivity) (by positivity)
          _ = 2 * velPolyWeight 2 v * velPolyWeight 2 vStar := by
              rw [mul_assoc, hprod_mm, ← mul_assoc]
      have h1 : -(2 * velPolyWeight 2 v * velPolyWeight 2 vStar) ≤
          ‖v - vStar‖ ^ γ *
            (φ (sigmaPostVel v vStar σ) + φ (sigmaPostVelStar v vStar σ) - φ v - φ vStar) := by
        have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ ‖v - vStar‖ ^ γ by positivity)
        dsimp only [φ]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hbz hu1) hu2)
      dsimp only [g_bad]; rw [abs_of_nonneg hu1, abs_of_nonneg hu2]; linarith
  have hmono := integral_mono_ae (hgood_int.sub hbad_int) hcoll_int hpt
  change ∫ z, (g_good z - g_bad z) ∂μ ≤ _ at hmono
  rw [integral_sub hgood_int hbad_int, hgood_eq, hbad_eq] at hmono
  have hball := closedBall_mass_ge_half hM₀ hE₀ hu_nn hu_l2 hu_mass hu_kin
  have hI_nn : 0 ≤ ∫ v, p_v v := integral_nonneg_of_ae (hu_nn.mono fun v hv ↦
    mul_nonneg (ite_nonneg (velPolyWeight_pos _ v).le le_rfl) hv)
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ]
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
    split_ifs
    · exact mul_nonneg (hb.2.2.2.1 _ (by rw [← image_cos_Ioo_pi]; exact ⟨θ, hθ, rfl⟩))
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    · exact le_rfl
  have hprod_lb : ((1 / 2 : ℝ) * ((θ_r / 4) * (1 / 4 : ℝ)) * (M₀ / 2) * κ) * (∫ v, p_v v) ≤
      (1 / 2 : ℝ) * ((θ_r / 16) * κ * (∫ v, p_v v) *
        ∫ vStar in Metric.closedBall (0 : VelSpace3) R₀, u vStar) := by
    have := mul_le_mul_of_nonneg_left hball
      (show 0 ≤ (1 / 2 : ℝ) * ((θ_r / 16) * κ * ∫ v, p_v v) by positivity)
    linarith
  linarith

/-- First instantaneous moment gain: for any cutoff hard-potential energy-preserving weak
solution with strictly positive initial mass and any `T₀ > 0`, there exists `t₁ ∈ (0, T₀)` with
`f t₁ ∈ L^1_{2 + γ/2}(ℝ³)`. -/
theorem exists_memWeightedVelL1_two_add_half_gamma {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (_hf₀_mom : MemWeightedVelL1 2 f₀) (hf₀_mass : 0 < ∫ v, f₀ v)
    {f : ℝ → VelSpace3 → ℝ} (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hf_cont : IsContWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ t₁ ∈ Ioo (0 : ℝ) T₀, MemWeightedVelL1 (2 + γ / 2) (f t₁) := by
  have hγ0 : 0 < γ := hb.1
  have hγ1 : γ ≤ 1 := hb.2.1
  set r : ℝ := 1 - γ / 4
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨η, ⟨hη0, hη1⟩, hκ_pos⟩ := exists_angular_window_of_isCutoff hb
  set κ : ℝ := 2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
    (if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0)
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  set β : ℝ := η / 8
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 16 := by dsimp only [β]; linarith
  set θ_r : ℝ := (2 * β) ^ r + (1 - 2 * β) ^ r - 1
  have hθr_pos : 0 < θ_r := by
    have h := (rpow_add_rpow_concave_gap hr0 hr1 (a := 2 * β) (t := 2 * β) (by linarith)
      (by linarith) le_rfl (by linarith)).2
    dsimp only [θ_r]; linarith
  set M₀ : ℝ := ∫ v, f₀ v
  set E₀ : ℝ := velKineticEnergy f₀
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp only [E₀]; rw [velKineticEnergy_def]
    exact integral_nonneg_of_ae (hf₀_nn.mono fun v hv ↦ mul_nonneg (sq_nonneg ‖v‖) hv)
  set R₀ : ℝ := max 1 (Real.sqrt (2 * E₀ / M₀))
  set M₁ : ℝ := max (16 / β ^ 2) ((4 / θ_r) ^ (1 / r) + 1)
  have hM₁_sep : 16 / β ^ 2 ≤ M₁ := le_max_left _ _
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) hM₁_sep
  have hM₁_gap : (1 / M₁) ^ r ≤ θ_r / 4 := by
    have h1 : (4 / θ_r) ^ (1 / r) ≤ M₁ := by
      have : (4 / θ_r) ^ (1 / r) + 1 ≤ M₁ := le_max_right _ _; linarith
    have h2 : 4 / θ_r ≤ M₁ ^ r := by
      calc 4 / θ_r = ((4 / θ_r) ^ (1 / r)) ^ r := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
        _ ≤ M₁ ^ r := Real.rpow_le_rpow (by positivity) h1 hr0.le
    rw [one_div, Real.inv_rpow hM₁_pos.le, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact h2
  have hnorm2_eq : ∀ τ ≥ (0 : ℝ), weightedVelL1Norm 2 (f τ) = M₀ + E₀ := fun τ hτ ↦ by
    have hmass := integral_eq_of_isWeakHomogBoltzmannSol hf_sol hτ
    have hkin := (hf_kin.2 τ hτ).2
    dsimp only [M₀, E₀]; rw [weightedVelL1Norm_def, ← hmass, ← hkin, velKineticEnergy_def]
    have h1 : ∫ v, |f τ v| * velPolyWeight 2 v = ∫ v, (f τ v + ‖v‖ ^ 2 * f τ v) := by
      refine integral_congr_ae ((hf_nn τ hτ).mono fun v hv ↦ ?_)
      dsimp only; rw [abs_of_nonneg hv, velPolyWeight_two]; ring
    rw [h1, integral_add ((hf_cont.1 τ hτ).integrable zero_le_two)
      ((hf_kin.2 τ hτ).1.congr (Filter.Eventually.of_forall fun v ↦ rfl))]
  let I_n : ℕ → ℝ → ℝ := fun n τ ↦
    ∫ v, (if M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then
      velPolyWeight (2 + γ / 2) v else 0) * f τ v
  have hI_cont : ∀ n : ℕ, ContinuousOn (I_n n) (Ici 0) := by
    intro n τ₀ hτ₀
    rw [Metric.continuousWithinAt_iff]; intro δ hδ
    set C_n : ℝ := (1 + (n : ℝ)) ^ (1 + γ / 4)
    have hCn_pos : 0 < C_n := by dsimp only [C_n]; positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_cont.2 τ₀ hτ₀)
      (δ / C_n) (div_pos hδ hCn_pos)
    refine ⟨δ₁, hδ₁, fun τ hτ hdist ↦ ?_⟩
    have h1' := h1 hτ hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at h1'
    let w_n : VelSpace3 → ℝ := fun v ↦
      if M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then
        velPolyWeight (2 + γ / 2) v else 0
    have hw_meas : Measurable w_n :=
      Measurable.ite
        ((measurableSet_le measurable_const
            (measurable_const.add (continuous_norm.measurable.pow_const 2))).inter
          (measurableSet_le
            (measurable_const.add (continuous_norm.measurable.pow_const 2)) measurable_const))
        (continuous_velPolyWeight _).measurable measurable_const
    have hw_le : ∀ v, 0 ≤ w_n v ∧ w_n v ≤ C_n := fun v ↦ by
      dsimp only [w_n, C_n]; split_ifs with h
      · refine ⟨(velPolyWeight_pos _ v).le, ?_⟩
        rw [velPolyWeight_def, show (2 + γ / 2) / 2 = 1 + γ / 4 by ring]
        exact Real.rpow_le_rpow (by positivity) h.2 (by positivity)
      · exact ⟨le_rfl, hCn_pos.le⟩
    have hint : ∀ s ≥ (0 : ℝ), Integrable (fun v ↦ w_n v * f s v) := fun s hs ↦
      ((hf_cont.1 s hs).integrable zero_le_two).bdd_mul hw_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_le v).1]; exact (hw_le v).2)
    have hdiff : |I_n n τ - I_n n τ₀| ≤ C_n * weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) := by
      dsimp only [I_n]; rw [← integral_sub (hint τ hτ) (hint τ₀ hτ₀), weightedVelL1Norm_def]
      calc |∫ v, (w_n v * f τ v - w_n v * f τ₀ v)|
          ≤ ∫ v, |w_n v * f τ v - w_n v * f τ₀ v| := abs_integral_le_integral_abs
        _ ≤ ∫ v, C_n * (|f τ v - f τ₀ v| * velPolyWeight 2 v) := by
            have hsub_mem : MemWeightedVelL1 2 (fun v ↦ f τ v - f τ₀ v) := by
              rw [memWeightedVelL1_iff]
              exact (((memWeightedVelL1_iff 2 (f τ)).mp (hf_cont.1 τ hτ)).sub
                ((memWeightedVelL1_iff 2 (f τ₀)).mp (hf_cont.1 τ₀ hτ₀))).congr
                (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
            refine integral_mono_ae ((hint τ hτ).sub (hint τ₀ hτ₀)).abs
              (hsub_mem.integrable_abs.const_mul C_n) (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (hw_le v).1]
            exact mul_le_mul (hw_le v).2
              (le_mul_of_one_le_right (abs_nonneg _) (one_le_velPolyWeight zero_le_two v))
              (abs_nonneg _) hCn_pos.le
        _ = C_n * ∫ v, |f τ v - f τ₀ v| * velPolyWeight 2 v := integral_const_mul _ _
    rw [Real.dist_eq]
    calc |I_n n τ - I_n n τ₀| ≤ C_n * weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) := hdiff
      _ < C_n * (δ / C_n) := mul_lt_mul_of_pos_left h1' hCn_pos
      _ = δ := mul_div_cancel₀ δ hCn_pos.ne'
  set c_coerc : ℝ := (1 / 2 : ℝ) * ((θ_r / 4) * (1 / 4 : ℝ)) * (M₀ / 2) * κ
  have hc_coerc_pos : 0 < c_coerc := by dsimp only [c_coerc]; positivity
  set C_rhs : ℝ := (M₀ + E₀) + cutoffSphMass b * (M₀ + E₀) ^ 2 * T₀
  have hC_rhs_nn : 0 ≤ C_rhs := by
    dsimp only [C_rhs]; have := cutoffSphMass_nonneg hb; positivity
  have hI_int_bound : ∀ n : ℕ, ∫ τ in (0 : ℝ)..T₀, I_n n τ ≤ C_rhs / c_coerc := by
    intro n
    set A : ℝ := (n : ℝ)
    set ε : ℝ := min 1 ((θ_r / 4) / (2 + A + R₀ ^ 2) ^ r)
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    let φ : VelSpace3 → ℝ := fun v ↦ concaveWeight r ε (‖v‖ ^ 2)
    have hφ_c1 : IsBoundedC1Vel φ := isBoundedC1Vel_concaveWeight hr0 hr1 hε_pos
    have hweak := hf_sol.eval_time_independent hφ_c1 hT₀.le
    have hQ_lb : ∀ τ ≥ (0 : ℝ), c_coerc * I_n n τ - cutoffSphMass b * (M₀ + E₀) ^ 2 ≤
        sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) φ := fun τ hτ ↦
      concaveWeight_collisionForm_lower hb hη0 hη1 hf₀_mass hE₀_nn hM₁_sep hM₁_gap
        (Nat.cast_nonneg n) hε_pos (min_le_right _ _) (hf_nn τ hτ) (hf_cont.1 τ hτ)
        (integral_eq_of_isWeakHomogBoltzmannSol hf_sol hτ) (hf_kin.2 τ hτ).2
    have hI_int : IntervalIntegrable (I_n n) volume 0 T₀ :=
      ((hI_cont n).mono fun x (hx : x ∈ Icc 0 T₀) ↦ hx.1).intervalIntegrable_of_Icc hT₀.le
    have hmono_t := intervalIntegral.integral_mono_on hT₀.le
      ((hI_int.const_mul c_coerc).sub intervalIntegrable_const) hweak.1 (fun τ hτ ↦ hQ_lb τ hτ.1)
    rw [intervalIntegral.integral_sub (hI_int.const_mul c_coerc) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, ← hweak.2] at hmono_t
    have hφ_le_w2 : ∀ v, 0 ≤ φ v ∧ φ v ≤ velPolyWeight 2 v := fun v ↦ by
      dsimp only [φ, concaveWeight]; refine ⟨by positivity, ?_⟩
      have h1 : (1 + ‖v‖ ^ 2) ^ r / (1 + ε * (1 + ‖v‖ ^ 2) ^ r) ≤ (1 + ‖v‖ ^ 2) ^ r :=
        div_le_self (by positivity) (by linarith [show 0 ≤ ε * (1 + ‖v‖ ^ 2) ^ r by positivity])
      have h2 : (1 + ‖v‖ ^ 2) ^ r ≤ 1 + ‖v‖ ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) hr1.le
      rw [velPolyWeight_two]; linarith
    have hφ_T₀_le : ∫ v, φ v * f T₀ v ≤ M₀ + E₀ := by
      have hi1 : Integrable (fun v ↦ φ v * f T₀ v) := by
        obtain ⟨M, _, hM⟩ := hφ_c1.2.1
        exact ((hf_cont.1 T₀ hT₀.le).integrable zero_le_two).bdd_mul
          hφ_c1.1.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
      calc ∫ v, φ v * f T₀ v ≤ ∫ v, |f T₀ v| * velPolyWeight 2 v := by
            refine integral_mono_ae hi1 (hf_cont.1 T₀ hT₀.le).integrable_abs ?_
            filter_upwards [hf_nn T₀ hT₀.le] with v hv
            rw [abs_of_nonneg hv, mul_comm]
            exact mul_le_mul_of_nonneg_left (hφ_le_w2 v).2 hv
        _ = M₀ + E₀ := by rw [← weightedVelL1Norm_def, hnorm2_eq T₀ hT₀.le]
    have hφ_0_nn : 0 ≤ ∫ v, φ v * f₀ v :=
      integral_nonneg_of_ae (hf₀_nn.mono fun v hv ↦ mul_nonneg (hφ_le_w2 v).1 hv)
    rw [le_div_iff₀' hc_coerc_pos]; dsimp only [C_rhs]; linarith
  exact exists_memWeightedVelL1_of_trunc_integral_bound hT₀ (by positivity) (by positivity)
    (div_nonneg hC_rhs_nn hc_coerc_pos.le) (fun τ hτ ↦ hf_nn τ hτ.1)
    (fun τ hτ ↦ (hf_cont.1 τ hτ.1).integrable zero_le_two)
    (fun n ↦ (hI_cont n).mono fun τ (hτ : τ ∈ Icc 0 T₀) ↦ hτ.1) hI_int_bound

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
