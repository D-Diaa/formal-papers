/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.OneDimViscosity
public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.ZkbOneDim
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.ParabolicViscosity.OneDimComparison
import PaperLib.Analysis.PorousMedium.FiltrationScheme1D
import PaperLib.Analysis.PorousMedium.FiltrationSemigroup1D
import PaperLib.Analysis.PorousMedium.FiltrationUniqueness1D
import PaperLib.Analysis.PorousMedium.SineBasis1D
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Distributional-to-Viscosity Correspondence for the 1D Filtration Equation

Complete proof under standard Lean axioms of the general one-dimensional
distributional-to-viscosity correspondence:

1. **Smooth Approximation Helpers**: mollification of a nondecreasing `Ψ ∈ C¹(ℝ)` with
   `Ψ 0 = 0` by shrinking normalized bumps produces nondecreasing `Ψ_k ∈ C^∞(ℝ)` with
   `Ψ_k 0 = 0` such that `Ψ_k → Ψ` pointwise and `Ψ_k' → Ψ'` locally uniformly on `ℝ`;
   cutoff-and-mollification of any nonnegative `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)` produces
   nonnegative `u₀_k ∈ C_c^∞(ℝ)` converging to `u₀` in `L¹(ℝ)` with the same
   `L^∞` bound.
2. **General Correspondence (`\label{t.id}`)**: combining smooth-data viscosity identification
   (`filtration_visc_of_smooth`), Bénilan–Crandall `C([0, T]; L¹(ℝ))` stability
   (`filtration_benilan_crandall_1D`), Crandall–Lions viscosity stability
   (`isParabolicViscositySubsol1D_of_tendstoLocallyUniformly`,
   `isParabolicViscositySupersol1D_of_tendstoLocallyUniformly`), and 1D parabolic comparison
   uniqueness (`parabolic_viscosity_uniqueness_1D`) proves that for any nondecreasing
   `Ψ ∈ C¹(ℝ)` with `Ψ 0 = 0`, any nonnegative `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)`, and any
   `T > 0`, the spatial antiderivative `v(x, t) = ∫_{-∞}^x u(y, t) dy` of the unique
   distributional solution `u` of `u_t - (Ψ(u))_{xx} = 0` is the unique bounded uniformly
   continuous viscosity solution of `v_t - Ψ'(v_x) v_{xx} = 0` with initial datum
   `v₀(x) = ∫_{-∞}^x u₀(y) dy`.
3. **Porous Medium / Parabolic `p`-Laplace Corollary (`\label{c.id}`)**: specializes to
   `Ψ(r) = (1 / 2) * |r|^m * r` (`m > 0`), showing that any distributional solution `u` of
   `u_t - (1 / 2) (u^(m + 1))_{xx} = 0` with nonnegative `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)` is a.e.
   nonnegative and its spatial antiderivative `v(x, t) = ∫_{-∞}^x u(y, t) dy` is the unique
   bounded uniformly continuous viscosity solution of `v_t - ((m + 1) / 2) |v_x|^m v_{xx} = 0`.
4. **Positive and Negative Witnesses**: concrete positive witnesses for `\label{t.id}` and
   `\label{c.id}` together with a negative witness showing monotonicity of `Ψ` cannot be dropped
   for degenerate ellipticity.

## Main declarations

- `PorousMedium.filtration_antideriv_isParabolicViscositySol1D`: Theorem `\label{t.id}` —
  distributional-to-viscosity correspondence and uniqueness for `Ψ ∈ C¹(ℝ)` nondecreasing with
  `Ψ 0 = 0` and nonnegative `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)`.
- `PorousMedium.pme_antideriv_isParabolicViscositySol1D`,
  `PorousMedium.pme_nonneg_antideriv_isParabolicViscositySol1D`: Corollary `\label{c.id}` — porous
  medium distributional solution to parabolic `p`-Laplace viscosity solution correspondence for
  `m > 0`.
- `PorousMedium.filtration_antideriv_zero_witness`,
  `PorousMedium.pme_antideriv_zkb_witness`,
  `PorousMedium.not_degenerateElliptic_of_neg_deriv`: positive and negative witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Smooth Approximation of `Ψ` and Initial Data `u₀` -/

section SmoothApprox

private lemma exists_smooth_approx_psi {Ψ : ℝ → ℝ} (hΨ0 : Ψ 0 = 0)
    (hΨ_cd : ContDiff ℝ 1 Ψ) (hΨ_mono : Monotone Ψ) :
    ∃ Ψs : ℕ → ℝ → ℝ,
      (∀ k, Ψs k 0 = 0) ∧
      (∀ k, ContDiff ℝ ∞ (Ψs k)) ∧
      (∀ k, Monotone (Ψs k)) ∧
      (∀ r, Tendsto (fun k ↦ Ψs k r) atTop (𝓝 (Ψ r))) ∧
      TendstoLocallyUniformly (fun k r ↦ deriv (Ψs k) r) (deriv Ψ) atTop := by
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let base : ℕ → ℝ → ℝ :=
    fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ
  let Ψs : ℕ → ℝ → ℝ := fun k r ↦ base k r - base k 0
  have hΨ_cont : Continuous Ψ := hΨ_cd.continuous
  have hdΨ_cont : Continuous (deriv Ψ) := hΨ_cd.continuous_deriv le_rfl
  have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hbase_cd : ∀ k, ContDiff ℝ ∞ (base k) := fun k ↦
    ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (μ := volume))
      hΨ_cont.locallyIntegrable
  have hbase_mono : ∀ k, Monotone (base k) := fun k a b hab ↦ by
    have hca := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
      (hΨ_cont.locallyIntegrable (μ := volume)) a
    have hcb := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
      (hΨ_cont.locallyIntegrable (μ := volume)) b
    dsimp only [base]
    rw [convolution_def, convolution_def]
    refine integral_mono hca.integrable hcb.integrable fun t ↦ ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hΨ_mono (by linarith)) ((ρ k).nonneg_normed t)
  have hbase_tend : ∀ r, Tendsto (fun k ↦ base k r) atTop (𝓝 (Ψ r)) := fun r ↦
    ContDiffBump.convolution_tendsto_right_of_continuous hρ_tend hΨ_cont r
  have hbase_deriv : ∀ k r,
      deriv (base k) r =
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv Ψ) r :=
    fun k r ↦ by
    have hca :
        ConvolutionExists ((ρ k).normed volume) Ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left_of_continuous_right
        (ContinuousLinearMap.lsmul ℝ ℝ)
        ((ρ k).integrable_normed (μ := volume)).locallyIntegrable hΨ_cont
    have hhas : HasDerivAt (base k)
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv Ψ) r) r := by
      have hsupp : ∀ y, (ρ k).rOut < |y| → (ρ k).normed volume y = 0 := fun y hy ↦ by
        apply Function.notMem_support.mp
        rw [(ρ k).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact not_lt.mpr hy.le
      set R : ℝ := (ρ k).rOut + 1
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc (a := r - R - 1) (b := r + R + 1)).exists_bound_of_continuousOn
          hdΨ_cont.continuousOn
      have hmeas : ∀ᶠ x in 𝓝 r,
          AEStronglyMeasurable (fun t ↦ (ρ k).normed volume t * Ψ (x - t)) volume :=
        Eventually.of_forall fun x ↦
          (((ρ k).continuous_normed (μ := volume)).mul
            (hΨ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      have hint_x : Integrable (fun t ↦ (ρ k).normed volume t * Ψ (r - t)) volume := by
        simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hca r).integrable
      have hmeas' :
          AEStronglyMeasurable (fun t ↦ (ρ k).normed volume t * deriv Ψ (r - t)) volume :=
        (((ρ k).continuous_normed (μ := volume)).mul
          (hdΨ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      have hdom_bd : ∀ᵐ t : ℝ, ∀ x ∈ Metric.ball r 1,
          ‖(ρ k).normed volume t * deriv Ψ (x - t)‖ ≤ (ρ k).normed volume t * max B 0 :=
        Eventually.of_forall fun t x hx ↦ by
          by_cases ht : |t| ≤ (ρ k).rOut
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ k).nonneg_normed t)]
            have hmem : x - t ∈ Set.Icc (r - R - 1) (r + R + 1) := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
              rw [abs_le] at ht
              exact ⟨by linarith, by linarith⟩
            have hbt : |deriv Ψ (x - t)| ≤ max B 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hB (x - t) hmem) (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left hbt ((ρ k).nonneg_normed t)
          · push Not at ht
            rw [hsupp t ht, zero_mul, norm_zero, zero_mul]
      have hderiv_pt : ∀ᵐ t : ℝ, ∀ x ∈ Metric.ball r 1,
          HasDerivAt (fun x' ↦ (ρ k).normed volume t * Ψ (x' - t))
            ((ρ k).normed volume t * deriv Ψ (x - t)) x :=
        Eventually.of_forall fun t x _ ↦ by
          have h1 : HasDerivAt (fun x' ↦ Ψ (x' - t)) (deriv Ψ (x - t)) x := by
            have hsub : HasDerivAt (fun x' : ℝ ↦ x' - t) 1 x := (hasDerivAt_id x).sub_const t
            have hcomp := (hΨ_cd.differentiable one_ne_zero (x - t)).hasDerivAt.comp x hsub
            exact hcomp.congr_deriv (by ring)
          exact h1.const_mul ((ρ k).normed volume t)
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds r zero_lt_one) hmeas hint_x hmeas' hdom_bd
        (((ρ k).integrable_normed (μ := volume)).mul_const (max B 0)) hderiv_pt
      have hfeq : base k = fun x ↦ ∫ t : ℝ, (ρ k).normed volume t * Ψ (x - t) := by
        funext x; simp [base, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hconv_eq :
          ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv Ψ) r =
            ∫ t : ℝ, (ρ k).normed volume t * deriv Ψ (r - t) := by
        simp [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [hfeq, hconv_eq]
      exact hdom.2
    exact hhas.deriv
  refine ⟨Ψs, fun k ↦ sub_self _, fun k ↦ (hbase_cd k).sub contDiff_const,
    fun k a b hab ↦ sub_le_sub_right (hbase_mono k hab) _, fun r ↦ ?_, ?_⟩
  · have h1 := (hbase_tend r).sub (hbase_tend 0)
    rwa [hΨ0, sub_zero] at h1
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have hcomp : IsCompact (Metric.cthickening 1 K) := hK.cthickening
    have huc : UniformContinuousOn (deriv Ψ) (Metric.thickening 1 K) :=
      (hcomp.uniformContinuousOn_of_continuous hdΨ_cont.continuousOn).mono
        (Metric.thickening_subset_cthickening_of_le le_rfl K)
    have ht := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume)
      hρ_tend zero_lt_one huc hdΨ_cont.aestronglyMeasurable
    refine ht.congr (Eventually.of_forall fun k r _ ↦ ?_)
    have hsub : deriv (Ψs k) r = deriv (base k) r := deriv_sub_const (base k 0)
    dsimp only
    rw [hsub, hbase_deriv k r]

private lemma integrable_normed_convolution_sub_le (ρ : ContDiffBump (0 : ℝ))
    {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ∧
      ∫ x : ℝ, |(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ≤
        ∫ x : ℝ, |f x| := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ρ.normed volume p.2 * |f (p.1 - p.2)|)
      (volume.prod volume) := by
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ ρ.normed volume p.2 * |f p.1|)
        (volume.prod volume) := by
      simpa [mul_comm] using hf.abs.mul_prod (ρ.integrable_normed (μ := volume))
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) :=
      measurePreserving_sub_prod volume volume
    exact hmp.integrable_comp_of_integrable hcomp
  have hpt : ∀ x : ℝ,
      |(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ≤
        ∫ t : ℝ, ρ.normed volume t * |f (x - t)| := fun x ↦ by
    rw [convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    calc |∫ t : ℝ, ρ.normed volume t * f (x - t)|
        ≤ ∫ t : ℝ, |ρ.normed volume t * f (x - t)| := abs_integral_le_integral_abs
      _ = ∫ t : ℝ, ρ.normed volume t * |f (x - t)| :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed t)])
  have hcont : Continuous (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    (ρ.hasCompactSupport_normed (μ := volume)).continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume)) hf.locallyIntegrable
  have hint : Integrable (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    hprod.integral_prod_left.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x : ℝ, |(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x|
      ≤ ∫ x : ℝ, ∫ t : ℝ, ρ.normed volume t * |f (x - t)| :=
        integral_mono hint.abs hprod.integral_prod_left hpt
    _ = ∫ t : ℝ, ∫ x : ℝ, ρ.normed volume t * |f (x - t)| := integral_integral_swap hprod
    _ = ∫ t : ℝ, ρ.normed volume t * ∫ x : ℝ, |f (x - t)| :=
        integral_congr_ae (Eventually.of_forall fun t ↦ integral_const_mul _ _)
    _ = ∫ t : ℝ, ρ.normed volume t * ∫ x : ℝ, |f x| :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only; rw [MeasureTheory.integral_sub_right_eq_self (fun x ↦ |f x|) t])
    _ = ∫ x : ℝ, |f x| := by rw [integral_mul_const, ρ.integral_normed, one_mul]

private lemma exists_smooth_approx_u0 {u₀ : ℝ → ℝ} (hu₀_int : Integrable u₀)
    (hu₀_nn : ∀ᵐ x, 0 ≤ u₀ x) {M : ℝ} (hM : 0 ≤ M)
    (hu₀_le : ∀ᵐ x, u₀ x ≤ M) :
    ∃ u₀s : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (u₀s k)) ∧
      (∀ k x, 0 ≤ u₀s k x) ∧
      (∀ k x, u₀s k x ≤ M) ∧
      (∀ k, ∃ R > 0, ∀ x, R ≤ |x| → u₀s k x = 0) ∧
      Tendsto (fun k ↦ ∫ x : ℝ, |u₀s k x - u₀ x|) atTop (𝓝 0) := by
  let w : ℝ → ℝ := fun x ↦ min M (max 0 (u₀ x))
  have hw_ae : w =ᵐ[volume] u₀ := by
    filter_upwards [hu₀_nn, hu₀_le] with x h1 h2
    dsimp only [w]
    rw [max_eq_right h1, min_eq_right h2]
  have hw_int : Integrable w := hu₀_int.congr hw_ae.symm
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ le_min hM (le_max_left 0 (u₀ x))
  have hw_le : ∀ x, w x ≤ M := fun x ↦ min_le_left M _
  let cut : ℕ → ℝ → ℝ := fun k x ↦ smoothCutoff ((k : ℝ) + 1) x * w x
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let u₀s : ℕ → ℝ → ℝ :=
    fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cut k
  have hcut_int : ∀ k, Integrable (cut k) := fun k ↦ by
    refine hw_int.mono'
      (((contDiff_smoothCutoff ((k : ℝ) + 1)).continuous.aestronglyMeasurable).mul
        hw_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (smoothCutoff_nonneg ((k : ℝ) + 1) x), abs_of_nonneg (hw_nn x)]
    exact mul_le_of_le_one_left (hw_nn x) (smoothCutoff_le_one ((k : ℝ) + 1) x)
  have hcut_supp :
      ∀ (k : ℕ) (x : ℝ), 2 * ((k : ℝ) + 1) ≤ |x| → cut k x = 0 := fun k x hx ↦ by
    dsimp only [cut]
    rw [smoothCutoff_eq_zero_of_two_mul_le (by positivity) hx, zero_mul]
  have hcut_nn : ∀ k x, 0 ≤ cut k x := fun k x ↦
    mul_nonneg (smoothCutoff_nonneg ((k : ℝ) + 1) x) (hw_nn x)
  have hcut_le : ∀ k x, cut k x ≤ M := fun k x ↦
    (mul_le_of_le_one_left (hw_nn x) (smoothCutoff_le_one ((k : ℝ) + 1) x)).trans (hw_le x)
  have hu₀s_cd : ∀ k, ContDiff ℝ ∞ (u₀s k) := fun k ↦
    ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (μ := volume))
      (hcut_int k).locallyIntegrable
  have hu₀s_mem : ∀ k x, u₀s k x ∈ Set.Icc 0 M := fun k x ↦
    ContDiffBump.normed_convolution_mem_Icc (ρ k) (hcut_int k).locallyIntegrable
      (fun y ↦ ⟨hcut_nn k y, hcut_le k y⟩) x
  have hu₀s_supp : ∀ k, ∃ R > 0, ∀ x, R ≤ |x| → u₀s k x = 0 := fun k ↦ by
    have hrOut_pos : 0 < (ρ k).rOut := (ρ k).rOut_pos
    refine ⟨2 * ((k : ℝ) + 1) + (ρ k).rOut + 1, by positivity, fun x hx ↦ ?_⟩
    by_contra hne
    have hmem : x ∈ tsupport (u₀s k) := subset_tsupport _ (Function.mem_support.mpr hne)
    have hsub := ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (ρ k)
      (g := cut k) hmem
    rcases Set.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ha
    have hb_le : |b| ≤ 2 * ((k : ℝ) + 1) := by
      have hsub_cut :
          tsupport (cut k) ⊆ Set.Icc (-(2 * ((k : ℝ) + 1))) (2 * ((k : ℝ) + 1)) :=
        closure_minimal (fun y hy ↦ by
          by_contra hn
          have hge : 2 * ((k : ℝ) + 1) ≤ |y| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
            rcases hn with h | h
            · exact le_trans (by linarith) (neg_le_abs y)
            · exact le_trans (by linarith) (le_abs_self y)
          exact Function.mem_support.mp hy (hcut_supp k y hge)) isClosed_Icc
      exact abs_le.mpr (hsub_cut hb)
    linarith [abs_add_le a b]
  have hcut_tend : Tendsto (fun k ↦ ∫ x : ℝ, |cut k x - w x|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |w x|)
      (fun k ↦ ((hcut_int k).sub hw_int).abs.aestronglyMeasurable) (hw_int.abs.const_mul 2)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      calc |cut k x - w x| ≤ |cut k x| + |w x| := abs_sub _ _
        _ ≤ |w x| + |w x| := by
            rw [abs_of_nonneg (hcut_nn k x), abs_of_nonneg (hw_nn x)]
            have hle1 : cut k x ≤ w x :=
              mul_le_of_le_one_left (hw_nn x) (smoothCutoff_le_one ((k : ℝ) + 1) x)
            linarith
        _ = 2 * |w x| := by ring
    · obtain ⟨K, hK⟩ := exists_nat_gt |x|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      have hxle : |x| ≤ (k : ℝ) + 1 :=
        hK.le.trans (by exact_mod_cast (Nat.le_succ_of_le hk))
      dsimp only [cut]
      rw [smoothCutoff_eq_one_of_abs_le (by positivity) hxle, one_mul, sub_self, abs_zero]
  have hconv_w_tend : Tendsto
      (fun k ↦ ∫ x : ℝ,
        |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x|)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg_supp, hg_err, hg_cont, hg_int⟩ :=
      Integrable.exists_hasCompactSupport_integral_sub_le hw_int (ε := ε / 4) (by positivity)
    have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
    obtain ⟨Rg, hRg0, hRg⟩ : ∃ R > 0, ∀ x, R ≤ |x| → g x = 0 := by
      obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max R 0 + 1, by positivity, fun x hx ↦ ?_⟩
      by_contra hne
      have hmem := hR (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      linarith [le_max_left R 0]
    have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking zero_lt_one
    have hg_unif := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend hg_uc
    set L : ℝ := 2 * (Rg + 2)
    have hL : 0 < L := by positivity
    filter_upwards [(Metric.tendstoUniformly_iff.mp hg_unif) (ε / (4 * L)) (by positivity),
      hρ_tend.eventually (Iio_mem_nhds zero_lt_one)] with k hk hk1
    have hconv_g_supp : ∀ x, Rg + 1 ≤ |x| →
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x = 0 :=
      fun x hx ↦ by
        have hgx : g x = 0 := hRg x (by linarith)
        have hcgx :
            ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
          by_contra hne
          have hmem := ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (ρ k)
            (g := g) (subset_tsupport _ (Function.mem_support.mpr hne))
          rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, rfl⟩
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ha
          have hb_le : |b| ≤ Rg := by
            have hsub : tsupport g ⊆ Set.Icc (-Rg) Rg :=
              closure_minimal (fun y hy ↦ by
                by_contra hn
                have hge : Rg ≤ |y| := by
                  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
                  rcases hn with h | h
                  · exact le_trans (by linarith) (neg_le_abs y)
                  · exact le_trans (by linarith) (le_abs_self y)
                exact Function.mem_support.mp hy (hRg y hge)) isClosed_Icc
            exact abs_le.mpr (hsub hb)
          have hlt : |a| < 1 := ha.trans_lt hk1
          linarith [abs_add_le a b]
        rw [hcgx, hgx, sub_zero]
    have hg_L1 : ∫ x : ℝ,
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| ≤
        ε / 4 := by
      have hsub_int : Integrable (fun x ↦
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) :=
        ((integrable_normed_convolution_sub_le (ρ k) hg_int).1.sub hg_int).abs
      have heq_set : ∫ x : ℝ,
            |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| =
          ∫ x in Set.Icc (-(Rg + 2)) (Rg + 2),
            |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hge : Rg + 1 ≤ |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans (by linarith) (le_abs_self x)
        rw [hconv_g_supp x hge, abs_zero]
      rw [heq_set]
      calc ∫ x in Set.Icc (-(Rg + 2)) (Rg + 2),
              |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|
          ≤ ∫ _ in Set.Icc (-(Rg + 2)) (Rg + 2), ε / (4 * L) := by
            refine setIntegral_mono_on hsub_int.integrableOn
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ ?_
            have hkx := hk x
            rw [Real.dist_eq, abs_sub_comm] at hkx
            exact hkx.le
        _ = (ε / (4 * L)) * (2 * (Rg + 2)) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
        _ = ε / 4 := by dsimp only [L]; field_simp [hL.ne']
    have hlin : ∀ x,
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x =
          ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x -
            ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x :=
      fun x ↦ by
      have hw_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
        hw_int.locallyIntegrable x
      have hg_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
        hg_int.locallyIntegrable x
      rw [convolution_def, convolution_def, convolution_def]
      simp_rw [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
      exact integral_sub hw_ex.integrable hg_ex.integrable
    have hwg_conv := (integrable_normed_convolution_sub_le (ρ k) (hw_int.sub hg_int)).2
    have hwg_int := (integrable_normed_convolution_sub_le (ρ k) (hw_int.sub hg_int)).1
    have htri : ∫ x : ℝ,
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x| ≤
        (∫ x : ℝ,
            |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x|) +
        (∫ x : ℝ,
            |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) +
        ∫ x : ℝ, |w x - g x| := by
      have hi1 := hwg_int.abs
      have hi2 : Integrable (fun a ↦
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) a - g a|) :=
        ((integrable_normed_convolution_sub_le (ρ k) hg_int).1.sub hg_int).abs
      have hi3 : Integrable (fun a ↦ |w a - g a|) := (hw_int.sub hg_int).abs
      have hiL : Integrable (fun a ↦
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) a - w a|) :=
        ((integrable_normed_convolution_sub_le (ρ k) hw_int).1.sub hw_int).abs
      have h12 : Integrable (fun x ↦
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| +
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) :=
        hi1.add hi2
      have h12_eq :
          ∫ x : ℝ,
              (|((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| +
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) =
            (∫ x : ℝ,
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x|) +
              ∫ x : ℝ,
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| :=
        integral_add hi1 hi2
      have h123_eq :
          ∫ x : ℝ,
              ((|((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| +
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) +
              |w x - g x|) =
            (∫ x : ℝ,
                (|((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| +
                  |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
                    g x|)) +
              ∫ x : ℝ, |w x - g x| :=
        integral_add h12 hi3
      calc ∫ x : ℝ,
              |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x|
          ≤ ∫ x : ℝ,
              ((|((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| +
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) +
              |w x - g x|) := by
            refine integral_mono hiL (h12.add hi3) fun x ↦ ?_
            dsimp only
            rw [hlin x]
            have h1 := abs_sub_le
              (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x)
              (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) (w x)
            have h2 := abs_sub_le
              (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
              (g x) (w x)
            rw [abs_sub_comm (g x) (w x)] at h2
            linarith
        _ = (∫ x : ℝ,
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x|) +
              (∫ x : ℝ,
                |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) +
              ∫ x : ℝ, |w x - g x| := by
            rw [h123_eq, h12_eq]
    have hwg_err : ∫ x : ℝ, |w x - g x| ≤ ε / 4 := by
      simpa only [Real.norm_eq_abs] using hg_err
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hwg_conv' : ∫ x : ℝ,
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (w - g)) x| ≤
        ε / 4 :=
      hwg_conv.trans (by simpa [Pi.sub_apply] using hwg_err)
    linarith
  refine ⟨u₀s, hu₀s_cd, fun k x ↦ (hu₀s_mem k x).1, fun k x ↦ (hu₀s_mem k x).2,
    hu₀s_supp, ?_⟩
  refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (by simpa using hcut_tend.add hconv_w_tend)
  have hu₀s_int : Integrable (u₀s k) :=
    (integrable_normed_convolution_sub_le (ρ k) (hcut_int k)).1
  have hcw_int :
      Integrable ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) :=
    (integrable_normed_convolution_sub_le (ρ k) hw_int).1
  have heq_w : ∫ x : ℝ, |u₀s k x - u₀ x| = ∫ x : ℝ, |u₀s k x - w x| :=
    integral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [heq_w]
  have hlin : ∀ x,
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (cut k - w)) x =
        u₀s k x -
          ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x := fun x ↦ by
    have hc_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
      (hcut_int k).locallyIntegrable x
    have hw_ex := ((ρ k).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).continuous_normed (μ := volume))
      hw_int.locallyIntegrable x
    dsimp only [u₀s]
    rw [convolution_def, convolution_def, convolution_def]
    simp_rw [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    exact integral_sub hc_ex.integrable hw_ex.integrable
  have htri : ∫ x : ℝ, |u₀s k x - w x| ≤
      (∫ x : ℝ,
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (cut k - w)) x|) +
      ∫ x : ℝ,
          |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x| := by
    have hi1 : Integrable (fun x ↦
        |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (cut k - w)) x|) :=
      (integrable_normed_convolution_sub_le (ρ k) ((hcut_int k).sub hw_int)).1.abs
    have hi2 : Integrable (fun x ↦
        |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x|) :=
      (hcw_int.sub hw_int).abs
    rw [← integral_add hi1 hi2]
    refine integral_mono (hu₀s_int.sub hw_int).abs (hi1.add hi2) fun x ↦ ?_
    dsimp only
    rw [hlin x]
    exact abs_sub_le (u₀s k x)
      (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x) (w x)
  have hcontr : ∫ x : ℝ,
        |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (cut k - w)) x| ≤
      ∫ x : ℝ, |cut k x - w x| := by
    simpa [Pi.sub_apply] using
      (integrable_normed_convolution_sub_le (ρ k) ((hcut_int k).sub hw_int)).2
  linarith

end SmoothApprox

/-! ### 2. General Distributional-to-Viscosity Correspondence (`\label{t.id}`) -/

section MainCorrespondence

private lemma antideriv_uniformContinuousOn {u : ℝ → ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hu_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ u x t))
    (hu_cont : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ ∫ x : ℝ, |u x t - u x t₀|) (𝓝[Set.Icc 0 T] t₀) (𝓝 0))
    (hu_bdd : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x, |u x t| ≤ M) :
    UniformContinuousOn (Function.uncurry fun x t ↦ ∫ y in Set.Iic x, u y t)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  let f : ℝ → Lp ℝ 1 (volume : Measure ℝ) :=
    fun t ↦ if ht : t ∈ Set.Icc 0 T then (memLp_one_iff_integrable.mpr (hu_int t ht)).toLp
      (fun x ↦ u x t) else 0
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := fun t₀ ht₀ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have ht := (Metric.tendsto_nhds.mp (hu_cont t₀ ht₀)) ε hε
    filter_upwards [ht, self_mem_nhdsWithin] with t ht_err ht_mem
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    have heq :
        ∫ a : ℝ, ‖((f t - f t₀ : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) a‖ =
          ∫ x : ℝ, |u x t - u x t₀| := by
      refine integral_congr_ae ?_
      have h1 := Lp.coeFn_sub (f t) (f t₀)
      have h2 : (f t : ℝ → ℝ) =ᵐ[volume] fun x ↦ u x t := by
        dsimp only [f]; split_ifs
        exact (memLp_one_iff_integrable.mpr (hu_int t ht_mem)).coeFn_toLp
      have h3 : (f t₀ : ℝ → ℝ) =ᵐ[volume] fun x ↦ u x t₀ := by
        dsimp only [f]; split_ifs
        exact (memLp_one_iff_integrable.mpr (hu_int t₀ ht₀)).coeFn_toLp
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs]
    rw [heq]
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using ht_err
  have hf_uc : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at hf_uc ⊢
  intro ε hε
  obtain ⟨δt, hδt, hδt_uc⟩ := hf_uc (ε / 2) (half_pos hε)
  set δx : ℝ := ε / (2 * (M + 1))
  have hδx : 0 < δx := by positivity
  refine ⟨min δx δt, lt_min hδx hδt,
    fun ⟨x₁, t₁⟩ h1 ⟨x₂, t₂⟩ h2 hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have htime : |(∫ y in Set.Iic x₂, u y t₁) - ∫ y in Set.Iic x₂, u y t₂| < ε / 2 := by
    have hnorm := hδt_uc t₁ h1.2 t₂ h2.2
      (by simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _))
    rw [dist_eq_norm, L1.norm_eq_integral_norm] at hnorm
    have heq :
        ∫ a : ℝ, ‖((f t₁ - f t₂ : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) a‖ =
          ∫ y : ℝ, |u y t₁ - u y t₂| := by
      refine integral_congr_ae ?_
      have hs := Lp.coeFn_sub (f t₁) (f t₂)
      have ha : (f t₁ : ℝ → ℝ) =ᵐ[volume] fun y ↦ u y t₁ := by
        dsimp only [f]; split_ifs with h
        · exact (memLp_one_iff_integrable.mpr (hu_int t₁ h1.2)).coeFn_toLp
        · exact absurd h1.2 h
      have hb : (f t₂ : ℝ → ℝ) =ᵐ[volume] fun y ↦ u y t₂ := by
        dsimp only [f]; split_ifs with h
        · exact (memLp_one_iff_integrable.mpr (hu_int t₂ h2.2)).coeFn_toLp
        · exact absurd h2.2 h
      filter_upwards [hs, ha, hb] with y hy1 hy2 hy3
      rw [hy1, Pi.sub_apply, hy2, hy3, Real.norm_eq_abs]
    rw [heq] at hnorm
    have hle : |(∫ y in Set.Iic x₂, u y t₁) - ∫ y in Set.Iic x₂, u y t₂| ≤
        ∫ y : ℝ, |u y t₁ - u y t₂| := by
      rw [← integral_sub (hu_int t₁ h1.2).integrableOn (hu_int t₂ h2.2).integrableOn]
      calc |∫ y in Set.Iic x₂, (u y t₁ - u y t₂)|
          ≤ ∫ y in Set.Iic x₂, |u y t₁ - u y t₂| := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, |u y t₁ - u y t₂| :=
            setIntegral_le_integral ((hu_int t₁ h1.2).sub (hu_int t₂ h2.2)).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact hle.trans_lt hnorm
  have hspace : |(∫ y in Set.Iic x₁, u y t₁) - ∫ y in Set.Iic x₂, u y t₁| < ε / 2 := by
    have hdiff : ∀ {a b : ℝ}, a ≤ b →
        |(∫ y in Set.Iic b, u y t₁) - ∫ y in Set.Iic a, u y t₁| ≤ M * (b - a) :=
      fun {a b} hab ↦ by
      have hset : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
      have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
      have hadd : ∫ y in Set.Iic b, u y t₁ =
          (∫ y in Set.Iic a, u y t₁) + ∫ y in Set.Ioc a b, u y t₁ := by
        rw [hset]
        exact setIntegral_union hdisj measurableSet_Ioc (hu_int t₁ h1.2).integrableOn
          (hu_int t₁ h1.2).integrableOn
      rw [hadd, add_sub_cancel_left]
      calc |∫ y in Set.Ioc a b, u y t₁|
          ≤ ∫ y in Set.Ioc a b, |u y t₁| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ioc a b, M := by
            refine setIntegral_mono_ae_restrict (hu_int t₁ h1.2).abs.integrableOn
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            exact ae_restrict_of_ae (hu_bdd t₁ h1.2)
        _ = M * (b - a) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab,
              mul_comm]
    rcases le_total x₁ x₂ with h12 | h12
    · rw [abs_sub_comm]
      have hle := hdiff h12
      have hxlt : x₂ - x₁ < δx := by
        have := hdist.1.trans_le (min_le_left _ _)
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)] at this
      calc |(∫ y in Set.Iic x₂, u y t₁) - ∫ y in Set.Iic x₁, u y t₁|
          ≤ M * (x₂ - x₁) := hle
        _ < (M + 1) * δx := by nlinarith [sub_nonneg.mpr h12]
        _ = ε / 2 := by dsimp only [δx]; field_simp [show M + 1 ≠ 0 by positivity]
    · have hle := hdiff h12
      have hxlt : x₁ - x₂ < δx := by
        have := hdist.1.trans_le (min_le_left _ _)
        rwa [abs_of_nonneg (sub_nonneg.mpr h12)] at this
      calc |(∫ y in Set.Iic x₁, u y t₁) - ∫ y in Set.Iic x₂, u y t₁|
          ≤ M * (x₁ - x₂) := hle
        _ < (M + 1) * δx := by nlinarith [sub_nonneg.mpr h12]
        _ = ε / 2 := by dsimp only [δx]; field_simp [show M + 1 ≠ 0 by positivity]
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc |(∫ y in Set.Iic x₁, u y t₁) - ∫ y in Set.Iic x₂, u y t₂|
      ≤ |(∫ y in Set.Iic x₁, u y t₁) - ∫ y in Set.Iic x₂, u y t₁| +
          |(∫ y in Set.Iic x₂, u y t₁) - ∫ y in Set.Iic x₂, u y t₂| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hspace htime
    _ = ε := add_halves ε

/-- **General Distributional-to-Viscosity Correspondence (`\label{t.id}`)**:
let `Ψ ∈ C¹(ℝ)` be nondecreasing with `Ψ 0 = 0`, let `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)` be
a.e. nonnegative, and let `u` be a distributional solution
(`IsDistributionalFiltrationSol1D Ψ u₀ u T`) on `ℝ × (0, T]` (`T > 0`). Then the
spatial antiderivative `v(x, t) = ∫_{-∞}^x u(y, t) dy` satisfies:
1. `0 ≤ v(x, t) ≤ ∫ u₀` on `ℝ × [0, T]`,
2. `v` is uniformly continuous on `ℝ × [0, T]`,
3. `v` is a viscosity solution (`TauCeti.PDE.IsParabolicViscositySol1D`) of
   `v_t - Ψ'(v_x) v_{xx} = 0` on `ℝ × (0, T]` with initial datum
   `v₀(x) = ∫_{-∞}^x u₀(y) dy`,
4. `v` is the unique bounded uniformly continuous viscosity solution of that initial value problem.
-/
theorem filtration_antideriv_isParabolicViscositySol1D {Ψ u₀ : ℝ → ℝ} (hΨ0 : Ψ 0 = 0)
    (hΨ_cd : ContDiff ℝ 1 Ψ) (hΨ_mono : Monotone Ψ)
    (hu₀_int : Integrable u₀) (hu₀_nn : ∀ᵐ x, 0 ≤ u₀ x)
    (hu₀_bdd : ∃ M : ℝ, ∀ᵐ x, |u₀ x| ≤ M) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ → ℝ} (hu_sol : IsDistributionalFiltrationSol1D Ψ u₀ u T) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let v : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Set.Iic x, u y t
    (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t ∧ v x t ≤ ∫ y, u₀ y) ∧
    UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    TauCeti.PDE.IsParabolicViscositySol1D v (fun p X ↦ -(deriv Ψ p) * X) v₀ T ∧
    (∀ w : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsParabolicViscositySol1D w (fun p X ↦ -(deriv Ψ p) * X) v₀ T →
      UniformContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T) →
      (∃ C : ℝ, ∀ x, ∀ t ∈ Set.Icc 0 T, |w x t| ≤ C) →
      ∀ x, ∀ t ∈ Set.Icc 0 T, w x t = v x t) := by
  intro v₀ v
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hu₀_le : ∀ᵐ x, u₀ x ≤ M :=
    hM₀.mono fun x hx ↦ (le_abs_self (u₀ x)).trans (hx.trans (le_max_left _ _))
  obtain ⟨Ψs, hΨs0, hΨs_cd, hΨs_mono, hΨs_pt, hΨs_d_loc⟩ :=
    exists_smooth_approx_psi hΨ0 hΨ_cd hΨ_mono
  obtain ⟨u₀s, hu₀s_cd, hu₀s_nn, hu₀s_le, hu₀s_supp, hu₀s_tend⟩ :=
    exists_smooth_approx_u0 hu₀_int hu₀_nn hM hu₀_le
  have hu₀s_int : ∀ k, Integrable (u₀s k) := fun k ↦ by
    obtain ⟨R, _, hR⟩ := hu₀s_supp k
    exact (hu₀s_cd k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun x hx ↦ by
          by_contra hn
          have hge : R ≤ |x| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
            rcases hn with h | h
            · exact le_trans (by linarith) (neg_le_abs x)
            · exact le_trans (by linarith) (le_abs_self x)
          exact Function.mem_support.mp hx (hR x hge))
  have hu₀s_bdd : ∀ k, ∃ C : ℝ, ∀ᵐ x, |u₀s k x| ≤ C := fun k ↦
    ⟨M, Eventually.of_forall fun x ↦ by
      rw [abs_of_nonneg (hu₀s_nn k x)]; exact hu₀s_le k x⟩
  let f₀s : ℕ → Lp ℝ 1 (volume : Measure ℝ) :=
    fun k ↦ (memLp_one_iff_integrable.mpr (hu₀s_int k)).toLp (u₀s k)
  let us : ℕ → ℝ → ℝ → ℝ :=
    fun k x t ↦ (filtrationSemigroup1D (Ψs k) t (f₀s k) : ℝ → ℝ) x
  let vs : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ ∫ y in Set.Iic x, us k y t
  have hus_sol : ∀ k, IsDistributionalFiltrationSol1D (Ψs k) (u₀s k) (us k) T := fun k ↦
    filtrationSemigroup1D_isDistributionalFiltrationSol1D (hΨs_cd k).continuous (hΨs_mono k) hT
      (hu₀s_int k) (hu₀s_bdd k)
  have hvs_smooth : ∀ k,
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ vs k x t ∧ vs k x t ≤ ∫ y, u₀s k y) ∧
      UniformContinuousOn (Function.uncurry (vs k)) (Set.univ ×ˢ Set.Icc 0 T) ∧
      TauCeti.PDE.IsParabolicViscositySol1D (vs k) (fun p X ↦ -(deriv (Ψs k) p) * X)
        (fun x ↦ ∫ y in Set.Iic x, u₀s k y) T := fun k ↦ by
    obtain ⟨R, hR, hRsupp⟩ := hu₀s_supp k
    exact filtration_visc_of_smooth (hΨs0 k) ((hΨs_cd k).of_le (by simp)) (hΨs_mono k) hR hT
      (hu₀s_cd k) (hu₀s_nn k) hRsupp (hus_sol k)
  have hbc := filtration_benilan_crandall_1D (fun k ↦ (hΨs_cd k).continuous) hΨs_mono
    hΨ_cd.continuous hΨ_mono hΨs_pt hu₀s_int hu₀_int hu₀s_tend hT hus_sol hu_sol
  have hv_unif : TendstoUniformlyOn (fun k q ↦ vs k q.1 q.2) (Function.uncurry v) atTop
      (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hbc ε hε] with k hk q hq
    rw [Function.uncurry_apply_pair, Real.dist_eq, abs_sub_comm]
    have hle : |vs k q.1 q.2 - v q.1 q.2| ≤ ∫ y : ℝ, |us k y q.2 - u y q.2| := by
      dsimp only [vs, v]
      rw [← integral_sub ((hus_sol k).1 q.2 hq.2).integrableOn (hu_sol.1 q.2 hq.2).integrableOn]
      calc |∫ y in Set.Iic q.1, (us k y q.2 - u y q.2)|
          ≤ ∫ y in Set.Iic q.1, |us k y q.2 - u y q.2| := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, |us k y q.2 - u y q.2| :=
            setIntegral_le_integral (((hus_sol k).1 q.2 hq.2).sub (hu_sol.1 q.2 hq.2)).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact hle.trans_lt (hk q.2 hq.2)
  have hv_bd :
      ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t ∧ v x t ≤ ∫ y, u₀ y := fun x t ht ↦ by
    have hpt : Tendsto (fun k ↦ vs k x t) atTop (𝓝 (v x t)) := by
      simpa using hv_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have hint_lim : Tendsto (fun k ↦ ∫ y, u₀s k y) atTop (𝓝 (∫ y, u₀ y)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hu₀s_tend) ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hk
      rw [Real.dist_eq, ← integral_sub (hu₀s_int k) hu₀_int]
      exact abs_integral_le_integral_abs.trans_lt hk
    exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun k ↦ ((hvs_smooth k).1 x t ht).1),
      le_of_tendsto_of_tendsto hpt hint_lim
        (Eventually.of_forall fun k ↦ ((hvs_smooth k).1 x t ht).2)⟩
  obtain ⟨Mu, hMu⟩ := hu_sol.2.2.1
  have hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) :=
    antideriv_uniformContinuousOn (le_max_right Mu 0) hu_sol.1 hu_sol.2.1
      (fun t ht ↦ (hMu t ht).mono fun _ hx ↦ hx.trans (le_max_left _ _))
  have hG_cont : Continuous (Function.uncurry fun p X : ℝ ↦ -(deriv Ψ p) * X) := by
    change Continuous (fun q : ℝ × ℝ ↦ -(deriv Ψ q.1) * q.2)
    exact ((hΨ_cd.continuous_deriv le_rfl).comp continuous_fst).neg.mul continuous_snd
  have hG_deg : TauCeti.PDE.IsDegenerateElliptic1D (fun p X : ℝ ↦ -(deriv Ψ p) * X) := by
    rw [TauCeti.PDE.isDegenerateElliptic1D_iff]
    intro p a b hab
    have hd_nn : 0 ≤ deriv Ψ p := hΨ_mono.deriv_nonneg
    nlinarith
  have hG_loc : TendstoLocallyUniformly
      (fun k (q : ℝ × ℝ) ↦ -(deriv (Ψs k) q.1) * q.2)
      (Function.uncurry fun p X : ℝ ↦ -(deriv Ψ p) * X) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    obtain ⟨BX, hBX⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max BX 0 + 1
    have hR : 0 < R := by positivity
    have hdu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hΨs_d_loc) _ hK1
    rw [Metric.tendstoUniformlyOn_iff] at hdu ⊢
    intro ε hε
    filter_upwards [hdu (ε / R) (by positivity)] with k hk q hq
    have h1 := hk q.1 ⟨q, hq, rfl⟩
    rw [Real.dist_eq] at h1 ⊢
    have hq2 : |q.2| ≤ max BX 0 := by
      have hm := hBX ⟨q, hq, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_left _ _)
    change |-(deriv Ψ q.1) * q.2 - -(deriv (Ψs k) q.1) * q.2| < ε
    rw [show -(deriv Ψ q.1) * q.2 - -(deriv (Ψs k) q.1) * q.2 =
      (deriv (Ψs k) q.1 - deriv Ψ q.1) * q.2 by ring, abs_mul, abs_sub_comm]
    calc |deriv Ψ q.1 - deriv (Ψs k) q.1| * |q.2|
        ≤ |deriv Ψ q.1 - deriv (Ψs k) q.1| * max BX 0 :=
          mul_le_mul_of_nonneg_left hq2 (abs_nonneg _)
      _ < (ε / R) * R := by
          have hnn : 0 ≤ |deriv Ψ q.1 - deriv (Ψs k) q.1| := abs_nonneg _
          have hR1 : max BX 0 < R := by dsimp only [R]; linarith
          nlinarith
      _ = ε := by field_simp [hR.ne']
  have hv_loc : TendstoLocallyUniformlyOn (fun k q ↦ vs k q.1 q.2) (Function.uncurry v) atTop
      (Set.univ ×ˢ Set.Ioc 0 T) :=
    (hv_unif.mono (Set.prod_mono_right Set.Ioc_subset_Icc_self)).tendstoLocallyUniformlyOn
  have hv_sub : TauCeti.PDE.IsParabolicViscositySubsol1D v (fun p X ↦ -(deriv Ψ p) * X) T :=
    TauCeti.PDE.isParabolicViscositySubsol1D_of_tendstoLocallyUniformly
      (fun k ↦ (TauCeti.PDE.isParabolicViscositySol1D_iff.mp (hvs_smooth k).2.2).1)
      (fun k ↦ ((hvs_smooth k).2.1.continuousOn.mono
        (Set.prod_mono_right Set.Ioc_subset_Icc_self)).upperSemicontinuousOn)
      hG_cont hv_loc hG_loc
  have hv_sup : TauCeti.PDE.IsParabolicViscositySupersol1D v (fun p X ↦ -(deriv Ψ p) * X) T :=
    TauCeti.PDE.isParabolicViscositySupersol1D_of_tendstoLocallyUniformly
      (fun k ↦ (TauCeti.PDE.isParabolicViscositySol1D_iff.mp (hvs_smooth k).2.2).2.1)
      (fun k ↦ ((hvs_smooth k).2.1.continuousOn.mono
        (Set.prod_mono_right Set.Ioc_subset_Icc_self)).lowerSemicontinuousOn)
      hG_cont hv_loc hG_loc
  have hv_init : ∀ x : ℝ,
      Tendsto (Function.uncurry v) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (x, 0)) (𝓝 (v₀ x)) :=
    fun x ↦ by
    have h0_eq : v x 0 = v₀ x := by
      dsimp only [v, v₀]
      exact integral_congr_ae (ae_restrict_of_ae (hu_sol.ae_eq_init hΨ_cd.continuous hu₀_int hT))
    have hc := hv_uc.continuousOn (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
    rwa [ContinuousWithinAt, Function.uncurry_apply_pair, h0_eq] at hc
  have hv_visc : TauCeti.PDE.IsParabolicViscositySol1D v (fun p X ↦ -(deriv Ψ p) * X) v₀ T :=
    TauCeti.PDE.isParabolicViscositySol1D_iff.mpr ⟨hv_sub, hv_sup, hv_init⟩
  refine ⟨hv_bd, hv_uc, hv_visc, fun w hw_visc hw_uc ⟨Cw, hCw⟩ x t ht ↦ ?_⟩
  refine TauCeti.PDE.parabolic_viscosity_uniqueness_1D hT.le hG_deg hG_cont hw_visc hv_visc
    hw_uc hv_uc
    ⟨max Cw (∫ y, u₀ y), fun y s hs ↦ ⟨(hCw y s hs).trans (le_max_left _ _), ?_⟩⟩
    x t ht
  rw [abs_of_nonneg (hv_bd y s hs).1]
  exact (hv_bd y s hs).2.trans (le_max_right _ _)

end MainCorrespondence

/-! ### 3. Porous Medium / Parabolic `p`-Laplace Corollary (`\label{c.id}`) -/

section PorousMediumCorollary

private lemma hasDerivAt_pmeFlux {m : ℝ} (hm : 0 < m) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) (((m + 1) / 2) * |r| ^ m) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hnhds : (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) =ᶠ[𝓝 r]
        fun s ↦ -(1 / 2 : ℝ) * (-s) ^ (m + 1) := by
      filter_upwards [isOpen_Iio.mem_nhds hr] with s (hs : s < 0)
      have hpos : 0 < -s := neg_pos.mpr hs
      rw [abs_of_neg hs, Real.rpow_add_one hpos.ne']
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (-s) ^ (m + 1))
        (((m + 1) / 2) * |r| ^ m) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (m + 1))
          ((m + 1) * (-r) ^ m * (-1)) r := by
        have hp := (Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl (neg_pos.mpr hr).ne')).comp r
          (hasDerivAt_id r).neg
        simpa [Function.comp_def, add_sub_cancel_right] using hp
      refine (h1.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      rw [abs_of_neg hr]; ring
    exact hd.congr_of_eventuallyEq hnhds
  · rw [abs_zero, Real.zero_rpow hm.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim :
        Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * |t| ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * |t| ^ m) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hm.le)
      have h0 : (1 / 2 : ℝ) * |(0 : ℝ)| ^ m = 0 := by
        rw [abs_zero, Real.zero_rpow hm.ne', mul_zero]
      exact ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))).trans_eq (by rw [h0])
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    simp only [zero_add, abs_zero, Real.zero_rpow hm.ne', mul_zero, sub_zero, smul_eq_mul]
    field_simp [ht]
  · have hnhds : (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) =ᶠ[𝓝 r]
        fun s ↦ (1 / 2 : ℝ) * s ^ (m + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
      rw [abs_of_pos hs, mul_assoc, ← Real.rpow_add_one hs.ne']
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ (m + 1))
        (((m + 1) / 2) * |r| ^ m) r := by
      have hp := Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl hr.ne')
      refine (hp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      rw [abs_of_pos hr, add_sub_cancel_right]; ring
    exact hd.congr_of_eventuallyEq hnhds

private lemma contDiff_one_pmeFlux {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ 1 (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_pmeFlux hm r).differentiableAt, ?_⟩
  have hdeq : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) =
      fun r ↦ ((m + 1) / 2) * |r| ^ m := funext fun r ↦ (hasDerivAt_pmeFlux hm r).deriv
  rw [hdeq]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hm.le)

private lemma monotone_pmeFlux {m : ℝ} (hm : 0 < m) :
    Monotone (fun s : ℝ ↦ (1 / 2 : ℝ) * |s| ^ m * s) :=
  monotone_of_deriv_nonneg (fun r ↦ (hasDerivAt_pmeFlux hm r).differentiableAt) fun r ↦ by
    rw [(hasDerivAt_pmeFlux hm r).deriv]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg r) m)

/-- **Porous Medium to Parabolic `p`-Laplace Correspondence (`\label{c.id}`)**:
for any real `m > 0`, nonnegative `u₀ ∈ L¹(ℝ) ∩ L^∞(ℝ)`, `T > 0`, and distributional
solution `u` of `u_t - (1 / 2) (|u|^m u)_{xx} = 0` on `ℝ × (0, T]` with initial datum `u₀`:
1. `u(·, t) ≥ 0` a.e. for every `t ∈ [0, T]` (so `(1/2) |u|^m u = (1/2) u^{m+1}` a.e.),
2. `v(x, t) = ∫_{-∞}^x u(y, t) dy` satisfies `0 ≤ v(x, t) ≤ ∫ u₀`,
3. `v` is uniformly continuous on `ℝ × [0, T]`,
4. `v` is the unique bounded uniformly continuous viscosity solution of the parabolic `p`-Laplace
   equation `v_t - ((m + 1) / 2) |v_x|^m v_{xx} = 0` on `ℝ × (0, T]` with initial datum
   `v₀(x) = ∫_{-∞}^x u₀(y) dy`. -/
theorem pme_antideriv_isParabolicViscositySol1D {m : ℝ} (hm : 0 < m) {u₀ : ℝ → ℝ}
    (hu₀_int : Integrable u₀) (hu₀_nn : ∀ᵐ x, 0 ≤ u₀ x)
    (hu₀_bdd : ∃ M : ℝ, ∀ᵐ x, |u₀ x| ≤ M) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ → ℝ}
    (hu_sol :
      IsDistributionalFiltrationSol1D (fun r : ℝ ↦ (1 / 2 : ℝ) * |r| ^ m * r) u₀ u T) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let v : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Set.Iic x, u y t
    let G : ℝ → ℝ → ℝ := fun p X ↦ -(((m + 1) / 2) * |p| ^ m) * X
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ x, 0 ≤ u x t) ∧
    (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t ∧ v x t ≤ ∫ y, u₀ y) ∧
    UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    TauCeti.PDE.IsParabolicViscositySol1D v G v₀ T ∧
    (∀ w : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsParabolicViscositySol1D w G v₀ T →
      UniformContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T) →
      (∃ C : ℝ, ∀ x, ∀ t ∈ Set.Icc 0 T, |w x t| ≤ C) →
      ∀ x, ∀ t ∈ Set.Icc 0 T, w x t = v x t) := by
  intro v₀ v G
  let Ψ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * |r| ^ m * r
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_one_pmeFlux hm
  have hΨ_mono : Monotone Ψ := monotone_pmeFlux hm
  have hdΨ : ∀ p, deriv Ψ p = ((m + 1) / 2) * |p| ^ m :=
    fun p ↦ (hasDerivAt_pmeFlux hm p).deriv
  have hG_eq : (fun p X : ℝ ↦ -(deriv Ψ p) * X) = G := by
    funext p X; simp [G, hdΨ p]
  have hu_nn : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x, 0 ≤ u x t := fun t ht ↦ by
    let f₀ : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hu₀_int).toLp u₀
    have heq := isDistributionalFiltrationSol1D_eq_filtrationSemigroup1D hΨ_cd.continuous hΨ_mono
      hT hu₀_int hu_sol t ht
    have hf₀_nn : ∀ᵐ x, 0 ≤ (f₀ : ℝ → ℝ) x := by
      filter_upwards [(memLp_one_iff_integrable.mpr hu₀_int).coeFn_toLp, hu₀_nn] with x h1 h2
      rwa [h1]
    have hsemi_nn := filtrationSemigroup1D_nonneg_of_nonneg hΨ_cd.continuous hΨ_mono t hf₀_nn
    filter_upwards [heq, hsemi_nn] with x h1 h2
    rwa [h1]
  have hmain := filtration_antideriv_isParabolicViscositySol1D hΨ0 hΨ_cd hΨ_mono
    hu₀_int hu₀_nn hu₀_bdd hT hu_sol
  rw [hG_eq] at hmain
  exact ⟨hu_nn, hmain⟩

/-- **Nonnegative Porous Medium to Parabolic `p`-Laplace Correspondence (`\label{c.id}`)**:
literal `\label{e.pmecor}` form for nonnegative distributional solutions `u ≥ 0` of
`u_t - (1 / 2) (u^{m + 1})_{xx} = 0` (`m > 0`). -/
theorem pme_nonneg_antideriv_isParabolicViscositySol1D {m : ℝ} (hm : 0 < m) {u₀ : ℝ → ℝ}
    (hu₀_int : Integrable u₀) (hu₀_nn : ∀ᵐ x, 0 ≤ u₀ x)
    (hu₀_bdd : ∃ M : ℝ, ∀ᵐ x, |u₀ x| ≤ M) {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ → ℝ} (hu_nn : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x, 0 ≤ u x t)
    (hu_sol :
      IsDistributionalFiltrationSol1D (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ (m + 1)) u₀ u T) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let v : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in Set.Iic x, u y t
    let G : ℝ → ℝ → ℝ := fun p X ↦ -(((m + 1) / 2) * |p| ^ m) * X
    (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t ∧ v x t ≤ ∫ y, u₀ y) ∧
    UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) ∧
    TauCeti.PDE.IsParabolicViscositySol1D v G v₀ T ∧
    (∀ w : ℝ → ℝ → ℝ,
      TauCeti.PDE.IsParabolicViscositySol1D w G v₀ T →
      UniformContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T) →
      (∃ C : ℝ, ∀ x, ∀ t ∈ Set.Icc 0 T, |w x t| ≤ C) →
      ∀ x, ∀ t ∈ Set.Icc 0 T, w x t = v x t) := by
  have hu_sol' : IsDistributionalFiltrationSol1D
      (fun r : ℝ ↦ (1 / 2 : ℝ) * |r| ^ m * r) u₀ u T := by
    refine ⟨hu_sol.1, hu_sol.2.1, hu_sol.2.2.1, fun φ hφ ↦ ?_⟩
    have hpde := hu_sol.2.2.2 φ hφ
    have heq : (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u x t * deriv (fun s ↦ φ x s) t +
            ((1 / 2 : ℝ) * |u x t| ^ m * u x t) * deriv (deriv (fun y ↦ φ y t)) x)) =
        ∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u x t * deriv (fun s ↦ φ x s) t +
            ((1 / 2 : ℝ) * (u x t) ^ (m + 1)) * deriv (deriv (fun y ↦ φ y t)) x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      refine MeasureTheory.integral_congr_ae ((hu_nn t ht).mono fun x hx ↦ ?_)
      dsimp only
      rcases eq_or_lt_of_le hx with h0 | hpos
      · rw [← h0, abs_zero, Real.zero_rpow hm.ne', Real.zero_rpow (by linarith), mul_zero,
          mul_zero]
      · rw [abs_of_pos hpos, Real.rpow_add_one hpos.ne']; ring
    rw [heq]
    exact hpde
  exact (pme_antideriv_isParabolicViscositySol1D hm hu₀_int hu₀_nn hu₀_bdd hT hu_sol').2

end PorousMediumCorollary

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `filtration_antideriv_isParabolicViscositySol1D`: for `Ψ = 0` and the
nonnegative smooth bump initial datum `u₀(x) = smoothTransition (1 - x²)`, the antiderivative
`v(x, t) = ∫_{-∞}^x u₀(y) dy` is a bounded uniformly continuous viscosity solution of
`v_t = 0` with strictly positive mass `0 < ∫ u₀`. -/
theorem filtration_antideriv_zero_witness :
    ∃ u₀ : ℝ → ℝ, 0 < ∫ y, u₀ y ∧
      TauCeti.PDE.IsParabolicViscositySol1D (fun x _ ↦ ∫ y in Set.Iic x, u₀ y)
        (fun _ _ ↦ 0) (fun x ↦ ∫ y in Set.Iic x, u₀ y) 1 := by
  obtain ⟨u₀, hpos, _, _, hvisc⟩ := filtration_visc_of_smooth_zero_nonlinearity_witness
  refine ⟨u₀, hpos, ?_⟩
  simpa [deriv_const] using hvisc

/-- Positive witness for `pme_antideriv_isParabolicViscositySol1D`: for `m = 1`, `θ = 1`, `ε = 1`,
and `T = 1`, the spatial antiderivative of the shifted ZKB profile `zkbProfile 1 1 · (t + 1)` is
the unique bounded uniformly continuous viscosity solution of `v_t - |v_x| v_{xx} = 0` on
`ℝ × (0, 1]`. -/
theorem pme_antideriv_zkb_witness :
    TauCeti.PDE.IsParabolicViscositySol1D
      (fun x t ↦ ∫ y in Set.Iic x, zkbProfile 1 1 y (t + 1))
      (fun p X ↦ -(((1 + 1 : ℝ) / 2) * |p| ^ (1 : ℝ)) * X)
      (fun x ↦ ∫ y in Set.Iic x, zkbProfile 1 1 y 1) 1 := by
  have hu₀_int : Integrable (fun x ↦ zkbProfile 1 1 x 1) :=
    integrable_zkbProfile zero_lt_one zero_lt_one zero_lt_one
  have hu₀_nn : ∀ᵐ x, 0 ≤ zkbProfile 1 1 x 1 :=
    Eventually.of_forall fun x ↦ zkbProfile_nonneg 1 1 x 1
  obtain ⟨C, _, hC⟩ :=
    zkbProfile_bounded_Ici (m := 1) (θ := 1) (ε := 1) zero_lt_one zero_lt_one
  have hu₀_bdd : ∃ M : ℝ, ∀ᵐ x, |zkbProfile 1 1 x 1| ≤ M :=
    ⟨C, Eventually.of_forall fun x ↦ hC x 1 le_rfl⟩
  have hsol := zkbProfile_isDistributionalFiltrationSol1D zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one
  exact (pme_antideriv_isParabolicViscositySol1D
    zero_lt_one hu₀_int hu₀_nn hu₀_bdd zero_lt_one hsol).2.2.2.1

/-- Negative witness showing the monotonicity hypothesis on `Ψ` cannot be dropped: for the
decreasing smooth flux `Ψ(r) = -r` (`Ψ 0 = 0`), the corresponding viscosity operator
`G(p, X) = -Ψ'(p) X = X` fails degenerate ellipticity (`TauCeti.PDE.IsDegenerateElliptic1D`). -/
theorem not_degenerateElliptic_of_neg_deriv :
    ¬ TauCeti.PDE.IsDegenerateElliptic1D
      (fun p X : ℝ ↦ -(deriv (fun r : ℝ ↦ -r) p) * X) := by
  have heq : (fun p X : ℝ ↦ -(deriv (fun r : ℝ ↦ -r) p) * X) = fun _ X ↦ X := by
    funext p X
    have hd : deriv (fun r : ℝ ↦ -r) p = -1 := by
      simp
    rw [hd]; ring
  rw [heq]
  exact TauCeti.PDE.not_isDegenerateElliptic1D_snd

end Witnesses

end PorousMedium
