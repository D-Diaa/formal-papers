/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.UniformOn
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction

/-!
# Smoothness and Fréchet Derivatives of Nemytskii Operators on `C(D, E)`

For a compact topological space `D` and a smooth map `g : E → G` (with `[ProperSpace E]`), this
module establishes `ContDiff ℝ n` (`n : ℕ`), `ContDiff ℝ ∞`, and real-analytic (`ContDiff ℝ ω`)
regularity for the Nemytskii superposition operator `u ↦ (x ↦ g (u x))` on `C(D, E)`, together with
explicit first and second Fréchet derivative formulas for `f : ℝ → ℝ`, parameter-dependent
nonlinearities `F : ℝ → ℝ → ℝ` on `ℝ × C(D, ℝ)`, `Lp ℝ 2 μ` compositions, and closed submodule
restrictions.

## Main declarations

* `ContinuousMap.nemytskiiContinuousMap`, `ContinuousMap.nemytskiiContinuousMap_def`,
  `ContinuousMap.nemytskiiContinuousMap_apply`, `ContinuousMap.pointwiseApplyCLM`,
  `ContinuousMap.pointwiseApplyCLM_apply`, `ContinuousMap.opNorm_pointwiseApplyCLM_le`.
* `ContinuousMap.contDiff_nemytskiiContinuousMap_general`,
  `ContinuousMap.contDiff_infty_nemytskiiContinuousMap_general`,
  `ContinuousMap.contDiff_top_nemytskiiContinuousMap_general`,
  `ContinuousMap.hasFDerivAt_nemytskiiContinuousMap_general`.
* `ContinuousMap.contDiff_nemytskiiContinuousMap`,
  `ContinuousMap.contDiff_infty_nemytskiiContinuousMap`,
  `ContinuousMap.contDiff_top_nemytskiiContinuousMap`,
  `ContinuousMap.hasFDerivAt_nemytskiiContinuousMap`,
  `ContinuousMap.fderiv_nemytskiiContinuousMap`,
  `ContinuousMap.fderiv_nemytskiiContinuousMap_apply`,
  `ContinuousMap.hasFDerivAt_fderiv_nemytskiiContinuousMap`,
  `ContinuousMap.fderiv_fderiv_nemytskiiContinuousMap`,
  `ContinuousMap.fderiv_fderiv_nemytskiiContinuousMap_apply`.
* `ContinuousMap.paramToProdCLM`, `ContinuousMap.paramToProdCLM_apply`,
  `ContinuousMap.contDiff_paramNemytskiiContinuousMap`,
  `ContinuousMap.contDiff_infty_paramNemytskiiContinuousMap`,
  `ContinuousMap.contDiff_top_paramNemytskiiContinuousMap`,
  `ContinuousMap.hasFDerivAt_paramNemytskiiContinuousMap`,
  `ContinuousMap.fderiv_paramNemytskiiContinuousMap_apply`,
  `ContinuousMap.fderiv_fderiv_paramNemytskiiContinuousMap_apply`.
* `ContinuousMap.contDiff_toLp_comp_nemytskiiContinuousMap`,
  `ContinuousMap.contDiff_infty_toLp_comp_nemytskiiContinuousMap`,
  `ContinuousMap.contDiff_top_toLp_comp_nemytskiiContinuousMap`,
  `ContinuousMap.hasFDerivAt_toLp_comp_nemytskiiContinuousMap`,
  `ContinuousMap.fderiv_toLp_comp_nemytskiiContinuousMap`,
  `ContinuousMap.contDiff_nemytskiiContinuousMap_submodule`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace ContinuousMap

section Definitions

variable {D E G : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace G]

/-- Nemytskii superposition map `u ↦ (x ↦ g (u x))` on `C(D, E)`. -/
def nemytskiiContinuousMap (g : E → G) (hg : Continuous g) (u : C(D, E)) : C(D, G) :=
  ContinuousMap.mk (fun x ↦ g (u x)) (hg.comp u.continuous)

/-- Definitional unfolding of `ContinuousMap.nemytskiiContinuousMap`. -/
theorem nemytskiiContinuousMap_def (g : E → G) (hg : Continuous g) (u : C(D, E)) :
    nemytskiiContinuousMap g hg u = ContinuousMap.mk (fun x ↦ g (u x)) (hg.comp u.continuous) := by
  rfl

/-- Pointwise evaluation of `ContinuousMap.nemytskiiContinuousMap`. -/
@[simp, grind =]
theorem nemytskiiContinuousMap_apply (g : E → G) (hg : Continuous g) (u : C(D, E)) (x : D) :
    nemytskiiContinuousMap g hg u x = g (u x) := by rfl

end Definitions

section PointwiseApplyCLM

variable {D E G : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise evaluation of a continuous family of bounded linear maps `Φ : C(D, E →L[ℝ] G)`
as a continuous linear map `C(D, E) →L[ℝ] C(D, G)`. -/
def pointwiseApplyCLM (Φ : C(D, E →L[ℝ] G)) : C(D, E) →L[ℝ] C(D, G) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousMap.mk (fun x ↦ Φ x (v x)) (by fun_prop)
      map_add' := fun v₁ v₂ ↦ by ext x; simp
      map_smul' := fun c v ↦ by ext x; simp }
    ‖Φ‖
    fun v ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg Φ) (norm_nonneg v))).mpr fun x ↦
      ((Φ x).le_opNorm (v x)).trans
        (mul_le_mul (Φ.norm_coe_le_norm x) (v.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

/-- Definitional unfolding of `ContinuousMap.pointwiseApplyCLM`. -/
theorem pointwiseApplyCLM_def (Φ : C(D, E →L[ℝ] G)) (v : C(D, E)) :
    pointwiseApplyCLM Φ v = ContinuousMap.mk (fun x ↦ Φ x (v x)) (by fun_prop) := by rfl

/-- Pointwise evaluation of `ContinuousMap.pointwiseApplyCLM`. -/
@[simp, grind =]
theorem pointwiseApplyCLM_apply (Φ : C(D, E →L[ℝ] G)) (v : C(D, E)) (x : D) :
    pointwiseApplyCLM Φ v x = Φ x (v x) := by rfl

/-- Operator-norm bound `‖pointwiseApplyCLM Φ‖ ≤ ‖Φ‖`. -/
theorem opNorm_pointwiseApplyCLM_le (Φ : C(D, E →L[ℝ] G)) :
    ‖pointwiseApplyCLM Φ‖ ≤ ‖Φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Φ) _

end PointwiseApplyCLM

section GeneralRegularity

variable {D E G : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Finite-order `ContDiff ℝ n` regularity (`n : ℕ`) of `nemytskiiContinuousMap` when
`[ProperSpace E]`. -/
theorem contDiff_nemytskiiContinuousMap_general [ProperSpace E] {n : ℕ} {g : E → G}
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (nemytskiiContinuousMap (D := D) g hg.continuous) := by
  let e : C(D, E) ≃ₗᵢ[ℝ] (D →ᵇ E) := ContinuousMap.linearIsometryBoundedOfCompact D E ℝ
  let eG : C(D, G) ≃ₗᵢ[ℝ] (D →ᵇ G) := ContinuousMap.linearIsometryBoundedOfCompact D G ℝ
  let Θ : (D →ᵇ E) → (D →ᵇ G) := fun f ↦
    eG (nemytskiiContinuousMap (D := D) g hg.continuous (e.symm f))
  have hcomp : nemytskiiContinuousMap (D := D) g hg.continuous =
      eG.symm.toContinuousLinearEquiv ∘ Θ ∘ e.toContinuousLinearEquiv := by
    ext u x
    change g (u x) = g (e.symm (e u) x)
    rw [e.symm_apply_apply]
  rw [hcomp]
  have hΘ : ContDiff ℝ n Θ := contDiff_iff_contDiffAt.mpr fun f₀ ↦ by
    let s : Set E := Metric.closedBall (0 : E) (‖f₀‖ + 1)
    have hus : TauCeti.UniformContDiffOn ℝ n g s :=
      hg.contDiffOn.uniformContDiffOn isOpen_univ (subset_univ s) (isCompact_closedBall _ _)
    refine BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hus one_pos
      (fun t y hy ↦ ?_) (fun f _ t ↦ ?_)
    · rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - f₀ t) + f₀ t‖ := by abel_nf
        _ ≤ ‖y - f₀ t‖ + ‖f₀ t‖ := norm_add_le _ _
        _ ≤ 1 + ‖f₀‖ := add_le_add hy.le (f₀.norm_coe_le_norm t)
        _ = ‖f₀‖ + 1 := add_comm _ _
    · rfl
  have heG : ContDiff ℝ n eG.symm.toContinuousLinearEquiv :=
    eG.symm.toContinuousLinearEquiv.contDiff
  have he : ContDiff ℝ n e.toContinuousLinearEquiv :=
    e.toContinuousLinearEquiv.contDiff
  exact heG.comp (hΘ.comp he)

/-- Smooth `ContDiff ℝ ∞` regularity of `nemytskiiContinuousMap` when `[ProperSpace E]`. -/
theorem contDiff_infty_nemytskiiContinuousMap_general [ProperSpace E] {g : E → G}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (nemytskiiContinuousMap (D := D) g hg.continuous) :=
  contDiff_infty.mpr fun n ↦ contDiff_nemytskiiContinuousMap_general (hg.of_le (by simp))

/-- First Fréchet differentiability of `nemytskiiContinuousMap` for `C¹` maps `g : E → G` when
`[ProperSpace E]`. -/
theorem hasFDerivAt_nemytskiiContinuousMap_general [ProperSpace E] {g : E → G}
    (hg : ContDiff ℝ 1 g) (u₀ : C(D, E)) :
    HasFDerivAt (nemytskiiContinuousMap (D := D) g hg.continuous)
      (pointwiseApplyCLM (nemytskiiContinuousMap (D := D) (fderiv ℝ g)
        (hg.continuous_fderiv one_ne_zero) u₀)) u₀ := by
  let e : C(D, E) ≃ₗᵢ[ℝ] (D →ᵇ E) := ContinuousMap.linearIsometryBoundedOfCompact D E ℝ
  let eG : C(D, G) ≃ₗᵢ[ℝ] (D →ᵇ G) := ContinuousMap.linearIsometryBoundedOfCompact D G ℝ
  let eL : C(D, E →L[ℝ] G) ≃ₗᵢ[ℝ] (D →ᵇ (E →L[ℝ] G)) :=
    ContinuousMap.linearIsometryBoundedOfCompact D (E →L[ℝ] G) ℝ
  let Θ : (D →ᵇ E) → (D →ᵇ G) := fun f ↦
    eG (nemytskiiContinuousMap (D := D) g hg.continuous (e.symm f))
  let ΦC : C(D, E →L[ℝ] G) :=
    nemytskiiContinuousMap (D := D) (fderiv ℝ g) (hg.continuous_fderiv one_ne_zero) u₀
  let Φ : D →ᵇ (E →L[ℝ] G) := eL ΦC
  let f₀ : D →ᵇ E := e u₀
  let s : Set E := Metric.closedBall (0 : E) (‖f₀‖ + 1)
  have hGs : ∀ x ∈ s, HasFDerivAt g (fderiv ℝ g x) x := fun x _ ↦
    ((hg.differentiable one_ne_zero) x).hasFDerivAt
  have hG' : UniformContinuousOn (fderiv ℝ g) s :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      ((hg.continuous_fderiv one_ne_zero).continuousOn)
  have hball : ∀ t : D, Metric.ball (f₀ t) 1 ⊆ s := fun t y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - f₀ t) + f₀ t‖ := by abel_nf
      _ ≤ ‖y - f₀ t‖ + ‖f₀ t‖ := norm_add_le _ _
      _ ≤ 1 + ‖f₀‖ := add_le_add hy.le (f₀.norm_coe_le_norm t)
      _ = ‖f₀‖ + 1 := add_comm _ _
  have hΘ : HasFDerivAt Θ (BoundedContinuousFunction.applyCLM Φ) f₀ :=
    BoundedContinuousFunction.hasFDerivAt_of_forall_apply_eq hGs hG' one_pos hball
      (fun _ _ _ ↦ rfl) (fun t ↦ rfl)
  have hcomp : nemytskiiContinuousMap (D := D) g hg.continuous =
      fun u ↦ eG.symm (Θ (e u)) := by
    ext u x; change g (u x) = g (e.symm (e u) x); rw [e.symm_apply_apply]
  let eL_in : C(D, E) →L[ℝ] (D →ᵇ E) := e.toLinearIsometry.toContinuousLinearMap
  let eL_out : (D →ᵇ G) →L[ℝ] C(D, G) := eG.symm.toLinearIsometry.toContinuousLinearMap
  have hL : eL_out.comp ((BoundedContinuousFunction.applyCLM Φ).comp eL_in) =
      pointwiseApplyCLM ΦC := by
    ext v x
    simp [eL_out, eL_in, BoundedContinuousFunction.applyCLM_apply, pointwiseApplyCLM_apply,
      Φ, ΦC, e, eG, eL, ContinuousMap.linearIsometryBoundedOfCompact_apply_apply,
      ContinuousMap.linearIsometryBoundedOfCompact_symm_apply]
  rw [hcomp, ← hL]
  have h_e : HasFDerivAt eL_in eL_in u₀ := eL_in.hasFDerivAt
  have h1 := hΘ.comp u₀ h_e
  have h_eG : HasFDerivAt eL_out eL_out (Θ (eL_in u₀)) := eL_out.hasFDerivAt
  exact h_eG.comp u₀ h1

private lemma perm_sum_norm_div_factorial {k : ℕ}
    (q : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) G)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) G)
    (hT : ∀ v : Fin k → E, T v = ∑ σ : Equiv.Perm (Fin k), q (fun i ↦ v (σ i))) :
    ‖(k.factorial : ℝ)⁻¹ • T‖ ≤ ‖q‖ := by
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg q) fun v ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hk_pos.le), hT v]
  have hsum : ‖∑ σ : Equiv.Perm (Fin k), q (fun i ↦ v (σ i))‖ ≤
      (k.factorial : ℝ) * (‖q‖ * ∏ i : Fin k, ‖v i‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin k), ‖q (fun i ↦ v (σ i))‖
      _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖q‖ * ∏ i : Fin k, ‖v (σ i)‖ :=
          Finset.sum_le_sum fun σ _ ↦ q.le_opNorm _
      _ = ∑ _σ : Equiv.Perm (Fin k), ‖q‖ * ∏ i : Fin k, ‖v i‖ :=
          Finset.sum_congr rfl fun σ _ ↦ by
            congr 1; exact Equiv.prod_comp σ (fun i ↦ ‖v i‖)
      _ = (k.factorial : ℝ) * (‖q‖ * ∏ i : Fin k, ‖v i‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  calc (k.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin k), q (fun i ↦ v (σ i))‖
    _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * (‖q‖ * ∏ i : Fin k, ‖v i‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)
    _ = ‖q‖ * ∏ i : Fin k, ‖v i‖ := by field_simp [hk_pos.ne']

/-- Real-analytic (`ContDiff ℝ ω`) regularity of `nemytskiiContinuousMap` when `[ProperSpace E]`
and `[CompleteSpace G]`. -/
theorem contDiff_top_nemytskiiContinuousMap_general [ProperSpace E] [CompleteSpace G]
    {g : E → G} (hg : ContDiff ℝ ω g) :
    ContDiff ℝ ω (nemytskiiContinuousMap (D := D) g hg.continuous) := by
  classical
  have hg_an : AnalyticOnNhd ℝ g Set.univ := hg.analyticOnNhd
  refine AnalyticOnNhd.contDiff fun u₀ _ ↦ ?_
  let K : Set E := Metric.closedBall (0 : E) ‖u₀‖
  have hK : IsCompact K := isCompact_closedBall (0 : E) ‖u₀‖
  have h0K : (0 : E) ∈ K := Metric.mem_closedBall_self (norm_nonneg u₀)
  have hpt : ∀ y : E, ∃ (p : FormalMultilinearSeries ℝ E G) (ρ : ℝ≥0),
      0 < ρ ∧ HasFPowerSeriesOnBall g p y (4 * (ρ : ℝ≥0∞)) := by
    intro y
    obtain ⟨p, r, hpr⟩ := hg_an y (Set.mem_univ y)
    obtain ⟨t, ht0, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min hpr.r_pos (by simp : (0 : ℝ≥0∞) < 1))
    have ht_pos : 0 < t := ENNReal.coe_pos.mp ht0
    have h4 : (4 : ℝ≥0∞) * ((t / 4 : ℝ≥0) : ℝ≥0∞) = (t : ℝ≥0∞) := by
      rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul, mul_div_cancel₀ _ (by norm_num)]
    refine ⟨p, t / 4, div_pos ht_pos (by norm_num),
      hpr.mono (ENNReal.mul_pos (by simp)
        (ENNReal.coe_pos.mpr (div_pos ht_pos (by norm_num))).ne')
        (h4.le.trans (htr.le.trans (min_le_left _ _)))⟩
  choose p ρ hρ_pos hp_ball using hpt
  have hcov : K ⊆ ⋃ y ∈ K, Metric.ball y (ρ y : ℝ) := fun z _ ↦
    Set.mem_iUnion₂.mpr ⟨z, ‹_›, Metric.mem_ball_self (NNReal.coe_pos.mpr (hρ_pos z))⟩
  obtain ⟨s, -, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball) hcov
  let sf : Finset E := hs_fin.toFinset
  have hsf_ne : sf.Nonempty := by
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs_cov h0K)
    exact ⟨y, hs_fin.mem_toFinset.2 hy⟩
  let ρ₀ : ℝ≥0 := sf.inf' hsf_ne ρ
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff hsf_ne).mpr fun y _ ↦ hρ_pos y
  have hρ₀_le : ∀ y ∈ s, ρ₀ ≤ ρ y := fun y hy ↦ Finset.inf'_le ρ (hs_fin.mem_toFinset.2 hy)
  let M_of : E → ℝ≥0 := fun y ↦
    ∑' q : Σ k l : ℕ, { t : Finset (Fin (k + l)) // t.card = l },
      ‖p y (q.1 + q.2.1)‖₊ * (ρ y) ^ q.2.1 * (2 * ρ y) ^ q.1
  let M : ℝ≥0 := sf.sup' hsf_ne M_of
  have hK_local : ∀ z ∈ K,
      (∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z‖ ≤
        (M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k) ∧
      (∀ h : E, ‖h‖₊ < 2 * ρ₀ →
        HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z) (fun _ ↦ h))
          (g (z + h))) := by
    intro z hz
    obtain ⟨y, hys, hzy⟩ := Set.mem_iUnion₂.mp (hs_cov hz)
    have hzy_nn : ‖z - y‖₊ < ρ y := by
      simpa [Metric.mem_ball, dist_eq_norm, ← coe_nnNorm] using hzy
    have hzy_lt_ball : (‖z - y‖₊ : ℝ≥0∞) < 4 * (ρ y : ℝ≥0∞) := by
      have h1 : (‖z - y‖₊ : ℝ≥0∞) < (ρ y : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hzy_nn
      have h2 : (ρ y : ℝ≥0∞) ≤ 4 * (ρ y : ℝ≥0∞) := by
        calc (ρ y : ℝ≥0∞) = 1 * (ρ y : ℝ≥0∞) := (one_mul _).symm
          _ ≤ 4 * (ρ y : ℝ≥0∞) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h1.trans_le h2
    have hq_ball : HasFPowerSeriesOnBall g ((p y).changeOrigin (z - y)) z
        (4 * (ρ y : ℝ≥0∞) - ‖z - y‖₊) := by
      simpa only [add_sub_cancel] using (hp_ball y).changeOrigin hzy_lt_ball
    have hr_sum : ((ρ y : ℝ≥0∞) + (2 * ρ y : ℝ≥0∞)) < (p y).radius := by
      have hlt : (3 : ℝ≥0∞) * (ρ y : ℝ≥0∞) < 4 * (ρ y : ℝ≥0∞) := by
        rw [← ENNReal.coe_ofNat 3, ← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
          ENNReal.coe_lt_coe]
        exact mul_lt_mul_of_pos_right (by norm_num) (hρ_pos y)
      calc (ρ y : ℝ≥0∞) + (2 * ρ y : ℝ≥0∞)
        _ = 3 * (ρ y : ℝ≥0∞) := by ring
        _ < 4 * (ρ y : ℝ≥0∞) := hlt
        _ ≤ (p y).radius := (hp_ball y).r_le
    have hsum_aux := (p y).changeOriginSeries_summable_aux₁ (r := ρ y) (r' := 2 * ρ y)
      (by simpa using hr_sum)
    have hsum_k := (NNReal.summable_sigma.1 hsum_aux).2
    constructor
    · intro k
      have hnn : ‖(p y).changeOrigin (z - y) k‖₊ * (2 * ρ₀) ^ k ≤ M := by
        have h1 : ‖(p y).changeOrigin (z - y) k‖₊ ≤
            ∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * ‖z - y‖₊ ^ t.1 :=
          (p y).nnNorm_changeOrigin_le k (hzy_lt_ball.trans_le (hp_ball y).r_le)
        have hsum_rho : Summable fun t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l } ↦
            ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 := by
          have hsk := (NNReal.summable_sigma.1 hsum_aux).1 k
          have heq : (fun t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l } ↦
              (‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 * (2 * ρ y) ^ k) * ((2 * ρ y) ^ k)⁻¹) =
              fun t ↦ ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 := funext fun t ↦ by
            rw [mul_assoc, mul_inv_cancel₀ (pow_pos (mul_pos two_pos (hρ_pos y)) k).ne', mul_one]
          rw [← heq]
          exact hsk.mul_right _
        have h2 : ∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * ‖z - y‖₊ ^ t.1 ≤
            ∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 := by
          have hle : ∀ t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * ‖z - y‖₊ ^ t.1 ≤ ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 :=
            fun t ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left' hzy_nn.le _) (by positivity)
          exact (NNReal.summable_of_le hle hsum_rho).tsum_le_tsum hle hsum_rho
        have h3 : (∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1) * (2 * ρ y) ^ k ≤ M_of y := by
          have hle := hsum_k.le_tsum k (fun _ _ ↦ by positivity)
          have htsum_eq : ∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
              ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1 * (2 * ρ y) ^ k =
              (∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
                ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1) * (2 * ρ y) ^ k :=
            hsum_rho.tsum_mul_right ((2 * ρ y) ^ k)
          rw [htsum_eq] at hle
          exact hle.trans_eq (hsum_aux.tsum_sigma' (NNReal.summable_sigma.1 hsum_aux).1).symm
        calc ‖(p y).changeOrigin (z - y) k‖₊ * (2 * ρ₀) ^ k
          _ ≤ ‖(p y).changeOrigin (z - y) k‖₊ * (2 * ρ y) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left' (mul_le_mul_of_nonneg_left (hρ₀_le y hys) two_pos.le) k)
                (by positivity)
          _ ≤ (∑' t : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
                ‖p y (k + t.1)‖₊ * (ρ y) ^ t.1) * (2 * ρ y) ^ k :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
          _ ≤ M_of y := h3
          _ ≤ M := Finset.le_sup' M_of (hs_fin.mem_toFinset.2 hys)
      have hnorm_le : ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z‖ ≤
          ‖(p y).changeOrigin (z - y) k‖ :=
        perm_sum_norm_div_factorial ((p y).changeOrigin (z - y) k) (iteratedFDeriv ℝ k g z)
          fun v ↦ hq_ball.iteratedFDeriv_eq_sum hg_an.analyticOn v
      have h2ρ₀_pos : (0 : ℝ) < (2 * (ρ₀ : ℝ)) ^ k := by positivity
      refine hnorm_le.trans ((le_div_iff₀ h2ρ₀_pos).mpr ?_)
      exact_mod_cast hnn
    · intro h hh
      have hh_ball : h ∈ Metric.eball (0 : E) (4 * (ρ y : ℝ≥0∞) - ‖z - y‖₊) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        have hlt2 : (‖h‖₊ : ℝ≥0∞) < 2 * (ρ y : ℝ≥0∞) := by
          calc (‖h‖₊ : ℝ≥0∞) < (2 * ρ₀ : ℝ≥0) := ENNReal.coe_lt_coe.mpr hh
            _ ≤ (2 * ρ y : ℝ≥0) := ENNReal.coe_le_coe.mpr
                (mul_le_mul_of_nonneg_left (hρ₀_le y hys) two_pos.le)
            _ = 2 * (ρ y : ℝ≥0∞) := by push_cast; rfl
        have hsum_le : 2 * ρ y + ρ y ≤ 4 * ρ y := by
          calc 2 * ρ y + ρ y = 3 * ρ y := by ring
            _ ≤ 4 * ρ y := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hnn_le : 2 * ρ y ≤ 4 * ρ y - ‖z - y‖₊ := by
          calc 2 * ρ y ≤ 4 * ρ y - ρ y := le_tsub_of_add_le_right hsum_le
            _ ≤ 4 * ρ y - ‖z - y‖₊ := tsub_le_tsub_left hzy_nn.le _
        have hle3 : 2 * (ρ y : ℝ≥0∞) ≤ 4 * (ρ y : ℝ≥0∞) - ‖z - y‖₊ := by
          rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul,
            ← ENNReal.coe_mul, ← ENNReal.coe_sub, ENNReal.coe_le_coe]
          exact hnn_le
        exact hlt2.trans_le hle3
      have hhas := hq_ball.hasSum hh_ball
      refine hhas.congr_fun fun k ↦ ?_
      have hterm : ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z) (fun _ ↦ h) =
          (p y).changeOrigin (z - y) k (fun _ ↦ h) := by
        rw [FunLike.coe_smul, Pi.smul_apply,
          hq_ball.iteratedFDeriv_eq_sum hg_an.analyticOn (fun _ ↦ h)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
      exact hterm
  let P_ml : (k : ℕ) → (Fin k → C(D, E)) →ₘₗ[ℝ] C(D, G) := fun k ↦
    { toFun := fun v ↦ ContinuousMap.mk
        (fun x ↦ ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x)) (fun i ↦ v i x))
        (by
          have hcont_d : Continuous (fun x : D ↦
              ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x))) :=
            ((hg.continuous_iteratedFDeriv (m := k) le_top).const_smul
              ((k.factorial : ℝ)⁻¹)).comp u₀.continuous
          have hcont_args : Continuous (fun x : D ↦ fun i : Fin k ↦ v i x) :=
            continuous_pi fun i ↦ (v i).continuous
          exact continuous_eval.comp (hcont_d.prodMk hcont_args))
      map_update_add' := fun {_} v i a b ↦ by
        ext x
        have hupd : (fun j ↦ Function.update v i (a + b) j x) =
            Function.update (fun j ↦ v j x) i (a x + b x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have hupda : (fun j ↦ Function.update v i a j x) =
            Function.update (fun j ↦ v j x) i (a x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have hupdb : (fun j ↦ Function.update v i b j x) =
            Function.update (fun j ↦ v j x) i (b x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        simp only [ContinuousMap.coe_mk, ContinuousMap.coe_add, Pi.add_apply]
        rw [hupd, hupda, hupdb, ContinuousMultilinearMap.map_update_add]
      map_update_smul' := fun {_} v i c a ↦ by
        ext x
        have hupd : (fun j ↦ Function.update v i (c • a) j x) =
            Function.update (fun j ↦ v j x) i (c • a x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have hupda : (fun j ↦ Function.update v i a j x) =
            Function.update (fun j ↦ v j x) i (a x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply]
        rw [hupd, hupda, ContinuousMultilinearMap.map_update_smul] }
  let P : FormalMultilinearSeries ℝ C(D, E) C(D, G) := fun k ↦
    (P_ml k).mkContinuous ((M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k) fun v ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun x ↦ ?_
      have hux : u₀ x ∈ K :=
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact u₀.norm_coe_le_norm x)
      have hbound := (hK_local (u₀ x) hux).1 k
      calc ‖((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x)) (fun i ↦ v i x)‖
        _ ≤ ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x)‖ * ∏ i : Fin k, ‖v i x‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ((M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k) * ∏ i : Fin k, ‖v i‖ :=
            mul_le_mul hbound (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ (v i).norm_coe_le_norm x) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (by positivity)
  have hP_rad : (ρ₀ : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound (M : ℝ) fun k ↦ ?_
    have hk_le : ‖P k‖ ≤ (M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k :=
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ by
        change ‖P_ml k v‖ ≤ _
        refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun x ↦ ?_
        have hux : u₀ x ∈ K :=
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact u₀.norm_coe_le_norm x)
        calc ‖((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x)) (fun i ↦ v i x)‖
          _ ≤ ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g (u₀ x)‖ * ∏ i : Fin k, ‖v i x‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ ((M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k) * ∏ i : Fin k, ‖v i‖ :=
              mul_le_mul ((hK_local (u₀ x) hux).1 k)
                (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (v i).norm_coe_le_norm x)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have hρ₀_ne : (ρ₀ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hρ₀_pos).ne'
    calc ‖P k‖ * (ρ₀ : ℝ) ^ k
      _ ≤ ((M : ℝ) / (2 * (ρ₀ : ℝ)) ^ k) * (ρ₀ : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = (M : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [mul_pow]; field_simp [hρ₀_ne]; rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
          (NNReal.coe_nonneg M)
      _ = M := mul_one _
  let _ : CompleteSpace C(D, G) :=
    (ContinuousMap.isometryEquivBoundedOfCompact D G).completeSpace_iff.2 inferInstance
  refine ⟨P, (ρ₀ : ℝ≥0∞) / 2, ⟨le_trans ENNReal.half_le_self hP_rad,
    ENNReal.div_pos (ENNReal.coe_pos.mpr hρ₀_pos).ne' ENNReal.ofNat_ne_top, ?_⟩⟩
  · intro v hv
    have hv_rad : v ∈ Metric.eball (0 : C(D, E)) P.radius := by
      refine Metric.mem_eball.mpr ?_
      calc edist v 0 < (ρ₀ : ℝ≥0∞) / 2 := Metric.mem_eball.mp hv
        _ ≤ (ρ₀ : ℝ≥0∞) := ENNReal.half_le_self
        _ ≤ P.radius := hP_rad
    have hP_sum : HasSum (fun k : ℕ ↦ P k fun _ ↦ v) (P.sum v) :=
      (P.summable hv_rad).hasSum
    suffices hEq : P.sum v = nemytskiiContinuousMap (D := D) g hg.continuous (u₀ + v) by
      rw [← hEq]; exact hP_sum
    ext x
    have hux : u₀ x ∈ K :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact u₀.norm_coe_le_norm x)
    have hvx_lt : ‖v x‖₊ < 2 * ρ₀ := by
      have hv_lt : (‖v‖₊ : ℝ≥0∞) < (ρ₀ : ℝ≥0∞) := by
        calc (‖v‖₊ : ℝ≥0∞) = edist v 0 := (edist_zero_right v).symm
          _ < (ρ₀ : ℝ≥0∞) / 2 := Metric.mem_eball.mp hv
          _ < (ρ₀ : ℝ≥0∞) := ENNReal.half_lt_self
            (ENNReal.coe_pos.mpr hρ₀_pos).ne' ENNReal.coe_ne_top
      have h1 : ‖v x‖₊ ≤ ‖v‖₊ := v.norm_coe_le_norm x
      have h2 : ‖v‖₊ < ρ₀ := ENNReal.coe_lt_coe.mp hv_lt
      calc ‖v x‖₊ ≤ ‖v‖₊ := h1
        _ < ρ₀ := h2
        _ = 1 * ρ₀ := (one_mul _).symm
        _ ≤ 2 * ρ₀ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h_eval := hP_sum.map (ContinuousMap.evalCLM ℝ x : C(D, G) →L[ℝ] G)
      (ContinuousMap.evalCLM ℝ x).continuous
    have h_pt := (hK_local (u₀ x) hux).2 (v x) hvx_lt
    exact h_eval.unique h_pt

end GeneralRegularity

section RealScalarNemytskii

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]

/-- Finite-order `ContDiff ℝ n` regularity (`n : ℕ`) of the Nemytskii operator `u ↦ f ∘ u` on
`C(D, ℝ)`. -/
theorem contDiff_nemytskiiContinuousMap {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n
      (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)) :=
  contDiff_nemytskiiContinuousMap_general hf

/-- Smooth `ContDiff ℝ ∞` regularity of `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem contDiff_infty_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞
      (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)) :=
  contDiff_infty_nemytskiiContinuousMap_general hf

/-- Real-analytic `ContDiff ℝ ω` regularity of `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem contDiff_top_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω
      (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)) :=
  contDiff_top_nemytskiiContinuousMap_general hf

private lemma pointwiseApplyCLM_fderiv_eq_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u₀ : C(D, ℝ)) :
    pointwiseApplyCLM (nemytskiiContinuousMap (D := D) (fderiv ℝ f)
        (hf.continuous_fderiv one_ne_zero) u₀) =
      ContinuousLinearMap.mul ℝ C(D, ℝ)
        (nemytskiiContinuousMap (D := D) (deriv f) hf.continuous_deriv_one u₀) := by
  ext v x
  simp [pointwiseApplyCLM_apply, nemytskiiContinuousMap_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, mul_comm]

/-- First Fréchet derivative of `u ↦ f ∘ u` on `C(D, ℝ)` as multiplication by `deriv f ∘ u₀`. -/
theorem hasFDerivAt_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u₀ : C(D, ℝ)) :
    HasFDerivAt
      (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))
      (ContinuousLinearMap.mul ℝ C(D, ℝ)
        (ContinuousMap.mk (fun x ↦ deriv f (u₀ x))
          (hf.continuous_deriv_one.comp u₀.continuous)))
      u₀ := by
  have h := hasFDerivAt_nemytskiiContinuousMap_general (D := D) hf u₀
  rwa [pointwiseApplyCLM_fderiv_eq_mul hf u₀] at h

/-- Explicit first Fréchet derivative formula for `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem fderiv_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u₀ v : C(D, ℝ)) :
    fderiv ℝ
        (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))
        u₀ v =
      ContinuousMap.mk (fun x ↦ deriv f (u₀ x) * v x)
        ((hf.continuous_deriv_one.comp u₀.continuous).mul v.continuous) := by
  rw [(hasFDerivAt_nemytskiiContinuousMap hf u₀).fderiv]
  ext x
  simp [ContinuousLinearMap.mul_apply']

/-- Pointwise evaluation of the first Fréchet derivative of `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem fderiv_nemytskiiContinuousMap_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (u₀ v : C(D, ℝ)) (x : D) :
    fderiv ℝ
        (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))
        u₀ v x =
      deriv f (u₀ x) * v x := by
  rw [fderiv_nemytskiiContinuousMap hf u₀ v]; rfl

/-- Second Fréchet derivative of `u ↦ f ∘ u` on `C(D, ℝ)` for `C²` maps `f : ℝ → ℝ`. -/
theorem hasFDerivAt_fderiv_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u₀ : C(D, ℝ)) :
    HasFDerivAt
      (fderiv ℝ
        (fun u : C(D, ℝ) ↦ ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)))
      ((ContinuousLinearMap.mul ℝ C(D, ℝ)).comp
        (ContinuousLinearMap.mul ℝ C(D, ℝ)
          (ContinuousMap.mk (fun x ↦ deriv (deriv f) (u₀ x))
            (hf.deriv'.continuous_deriv_one.comp u₀.continuous))))
      u₀ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hfun : fderiv ℝ (fun u : C(D, ℝ) ↦
        ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)) =
      fun u : C(D, ℝ) ↦ ContinuousLinearMap.mul ℝ C(D, ℝ)
        (ContinuousMap.mk (fun x ↦ deriv f (u x)) (hdf.continuous.comp u.continuous)) := by
    ext u v x
    rw [fderiv_nemytskiiContinuousMap_apply hf1 u v x]
    simp [ContinuousLinearMap.mul_apply']
  rw [hfun]
  exact (ContinuousLinearMap.mul ℝ C(D, ℝ)).hasFDerivAt.comp u₀
    (hasFDerivAt_nemytskiiContinuousMap hdf u₀)

/-- Explicit second Fréchet derivative formula for `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem fderiv_fderiv_nemytskiiContinuousMap {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u₀ v₁ v₂ : C(D, ℝ)) :
    fderiv ℝ
        (fderiv ℝ
          (fun u : C(D, ℝ) ↦
            ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)))
        u₀ v₁ v₂ =
      ContinuousMap.mk (fun x ↦ deriv (deriv f) (u₀ x) * v₁ x * v₂ x)
        (((hf.deriv'.continuous_deriv_one.comp u₀.continuous).mul v₁.continuous).mul
          v₂.continuous) := by
  rw [(hasFDerivAt_fderiv_nemytskiiContinuousMap hf u₀).fderiv]
  ext x
  simp [ContinuousLinearMap.mul_apply', mul_assoc]

/-- Pointwise evaluation of the second Fréchet derivative of `u ↦ f ∘ u` on `C(D, ℝ)`. -/
theorem fderiv_fderiv_nemytskiiContinuousMap_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (u₀ v₁ v₂ : C(D, ℝ)) (x : D) :
    fderiv ℝ
        (fderiv ℝ
          (fun u : C(D, ℝ) ↦
            ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)))
        u₀ v₁ v₂ x =
      deriv (deriv f) (u₀ x) * v₁ x * v₂ x := by
  rw [fderiv_fderiv_nemytskiiContinuousMap hf u₀ v₁ v₂]; rfl

end RealScalarNemytskii

section ParameterNemytskii

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]

/-- Continuous linear embedding `(lam, u) ↦ (x ↦ (lam, u x))` from `ℝ × C(D, ℝ)` into
`C(D, ℝ × ℝ)`. -/
def paramToProdCLM : ℝ × C(D, ℝ) →L[ℝ] C(D, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ ContinuousMap.mk (fun x ↦ (p.1, p.2 x))
        (continuous_const.prodMk p.2.continuous)
      map_add' := fun p₁ p₂ ↦ by ext x <;> simp
      map_smul' := fun c p ↦ by ext x <;> simp }
    1
    fun p ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun x ↦ ?_
      rw [ContinuousMap.coe_mk, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (le_trans (le_max_left _ _) le_rfl)
        (le_trans (p.2.norm_coe_le_norm x) (le_max_right _ _))

/-- Pointwise evaluation of `ContinuousMap.paramToProdCLM`. -/
@[simp, grind =]
theorem paramToProdCLM_apply (p : ℝ × C(D, ℝ)) (x : D) :
    paramToProdCLM p x = (p.1, p.2 x) := by rfl

private lemma paramNemytskii_eq_comp {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    (fun p : ℝ × C(D, ℝ) ↦
      ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
        (hF.comp (continuous_const.prodMk p.2.continuous))) =
      nemytskiiContinuousMap (D := D) (Function.uncurry F) hF ∘ paramToProdCLM := by
  ext p x; rfl

/-- Finite-order `ContDiff ℝ n` regularity (`n : ℕ`) of the parameter-dependent Nemytskii map
`(lam, u) ↦ (x ↦ F lam (u x))` on `ℝ × C(D, ℝ)`. -/
theorem contDiff_paramNemytskiiContinuousMap {n : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ n (Function.uncurry F)) :
    ContDiff ℝ n (fun p : ℝ × C(D, ℝ) ↦
      ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
        (hF.continuous.comp (continuous_const.prodMk p.2.continuous))) := by
  rw [paramNemytskii_eq_comp hF.continuous]
  exact (contDiff_nemytskiiContinuousMap_general hF).comp (paramToProdCLM (D := D)).contDiff

/-- Smooth `ContDiff ℝ ∞` regularity of `(lam, u) ↦ (x ↦ F lam (u x))` on `ℝ × C(D, ℝ)`. -/
theorem contDiff_infty_paramNemytskiiContinuousMap {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun p : ℝ × C(D, ℝ) ↦
      ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
        (hF.continuous.comp (continuous_const.prodMk p.2.continuous))) :=
  contDiff_infty.mpr fun n ↦ contDiff_paramNemytskiiContinuousMap (hF.of_le (by simp))

/-- Real-analytic `ContDiff ℝ ω` regularity of `(lam, u) ↦ (x ↦ F lam (u x))` on `ℝ × C(D, ℝ)`. -/
theorem contDiff_top_paramNemytskiiContinuousMap {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ω (Function.uncurry F)) :
    ContDiff ℝ ω (fun p : ℝ × C(D, ℝ) ↦
      ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
        (hF.continuous.comp (continuous_const.prodMk p.2.continuous))) := by
  rw [paramNemytskii_eq_comp hF.continuous]
  exact (contDiff_top_nemytskiiContinuousMap_general hF).comp (paramToProdCLM (D := D)).contDiff

/-- First Fréchet differentiability of `(lam, u) ↦ (x ↦ F lam (u x))` on `ℝ × C(D, ℝ)`. -/
theorem hasFDerivAt_paramNemytskiiContinuousMap {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (lam₀ : ℝ) (u₀ : C(D, ℝ)) :
    HasFDerivAt
      (fun p : ℝ × C(D, ℝ) ↦
        ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
          (hF.continuous.comp (continuous_const.prodMk p.2.continuous)))
      ((pointwiseApplyCLM (nemytskiiContinuousMap (D := D) (fderiv ℝ (Function.uncurry F))
        (hF.continuous_fderiv one_ne_zero) (paramToProdCLM (lam₀, u₀)))).comp paramToProdCLM)
      (lam₀, u₀) := by
  rw [paramNemytskii_eq_comp hF.continuous]
  exact (hasFDerivAt_nemytskiiContinuousMap_general hF (paramToProdCLM (lam₀, u₀))).comp
    (lam₀, u₀) paramToProdCLM.hasFDerivAt

/-- Pointwise evaluation of the first Fréchet derivative of `(lam, u) ↦ (x ↦ F lam (u x))` on
`ℝ × C(D, ℝ)` in terms of partial derivatives `∂_1 F` and `∂_2 F`. -/
theorem fderiv_paramNemytskiiContinuousMap_apply {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (lam₀ : ℝ) (u₀ : C(D, ℝ))
    (dlam : ℝ) (v : C(D, ℝ)) (x : D) :
    fderiv ℝ
        (fun p : ℝ × C(D, ℝ) ↦
          ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
            (hF.continuous.comp (continuous_const.prodMk p.2.continuous)))
        (lam₀, u₀) (dlam, v) x =
      deriv (fun t ↦ F t (u₀ x)) lam₀ * dlam + deriv (fun y ↦ F lam₀ y) (u₀ x) * v x := by
  rw [(hasFDerivAt_paramNemytskiiContinuousMap hF lam₀ u₀).fderiv]
  change fderiv ℝ (Function.uncurry F) (lam₀, u₀ x) (dlam, v x) = _
  have hd : DifferentiableAt ℝ (Function.uncurry F) (lam₀, u₀ x) :=
    hF.differentiable one_ne_zero (lam₀, u₀ x)
  have hdecomp : (dlam, v x) = dlam • (1, (0 : ℝ)) + (v x) • ((0 : ℝ), 1) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : fderiv ℝ (Function.uncurry F) (lam₀, u₀ x) (1, (0 : ℝ)) =
      deriv (fun t ↦ F t (u₀ x)) lam₀ := by
    have hline : HasDerivAt (fun t ↦ F t (u₀ x))
        (fderiv ℝ (Function.uncurry F) (lam₀, u₀ x) (1, (0 : ℝ))) lam₀ := by
      have harg : HasDerivAt (fun t : ℝ ↦ (t, u₀ x)) ((1 : ℝ), (0 : ℝ)) lam₀ :=
        (hasDerivAt_id lam₀).prodMk (hasDerivAt_const lam₀ (u₀ x))
      exact hd.hasFDerivAt.comp_hasDerivAt lam₀ harg
    exact hline.deriv.symm
  have h2 : fderiv ℝ (Function.uncurry F) (lam₀, u₀ x) ((0 : ℝ), 1) =
      deriv (fun y ↦ F lam₀ y) (u₀ x) := by
    have hline : HasDerivAt (fun y ↦ F lam₀ y)
        (fderiv ℝ (Function.uncurry F) (lam₀, u₀ x) ((0 : ℝ), 1)) (u₀ x) := by
      have harg : HasDerivAt (fun y : ℝ ↦ (lam₀, y)) ((0 : ℝ), (1 : ℝ)) (u₀ x) :=
        (hasDerivAt_const (u₀ x) lam₀).prodMk (hasDerivAt_id (u₀ x))
      exact hd.hasFDerivAt.comp_hasDerivAt (u₀ x) harg
    exact hline.deriv.symm
  rw [h1, h2]
  ring

/-- Pointwise evaluation of the second Fréchet derivative of `(lam, u) ↦ (x ↦ F lam (u x))` on
`ℝ × C(D, ℝ)` for `C²` nonlinearities `F : ℝ → ℝ → ℝ`. -/
theorem fderiv_fderiv_paramNemytskiiContinuousMap_apply {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (lam₀ : ℝ) (u₀ : C(D, ℝ))
    (dlam₁ dlam₂ : ℝ) (v₁ v₂ : C(D, ℝ)) (x : D) :
    fderiv ℝ
        (fderiv ℝ
          (fun p : ℝ × C(D, ℝ) ↦
            ContinuousMap.mk (fun x ↦ F p.1 (p.2 x))
              (hF.continuous.comp (continuous_const.prodMk p.2.continuous))))
        (lam₀, u₀) (dlam₁, v₁) (dlam₂, v₂) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (lam₀, u₀ x) (dlam₁, v₁ x) (dlam₂, v₂ x) := by
  let Φ : ℝ × C(D, ℝ) → C(D, ℝ) := fun q ↦
    ContinuousMap.mk (fun y ↦ F q.1 (q.2 y))
      (hF.continuous.comp (continuous_const.prodMk q.2.continuous))
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hfun : (fun p : ℝ × C(D, ℝ) ↦ fderiv ℝ Φ p (dlam₂, v₂)) =
      fun p : ℝ × C(D, ℝ) ↦
        ContinuousMap.mk (fun y ↦ fderiv ℝ (Function.uncurry F) (p.1, p.2 y) (dlam₂, v₂ y))
          ((((hF.continuous_fderiv (by norm_num)).comp
            (continuous_const.prodMk p.2.continuous))).clm_apply
              (continuous_const.prodMk v₂.continuous)) := by
    ext p y
    rw [(hasFDerivAt_paramNemytskiiContinuousMap hF1 p.1 p.2).fderiv]
    rfl
  have happly_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (lam₀, u₀) :=
    (((contDiff_paramNemytskiiContinuousMap hF).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero) (lam₀, u₀)
  have hline_map := happly_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (dlam₂, v₂) (lam₀, u₀))
  let ev : C(D, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have h_lhs := ev.hasFDerivAt.comp (lam₀, u₀) hline_map
  have hg : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q (dlam₂, v₂ x)) := by
    have hf' : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry F)) := hF.fderiv_right (by norm_num)
    have h_ap1 : ContDiff ℝ 1 (ContinuousLinearMap.apply ℝ ℝ (dlam₂, v₂ x)) :=
      (ContinuousLinearMap.apply ℝ ℝ (dlam₂, v₂ x)).contDiff
    exact h_ap1.comp hf'
  let pr : ℝ × C(D, ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousMap.evalCLM ℝ x)
  have h_pr : HasFDerivAt pr pr (lam₀, u₀) := pr.hasFDerivAt
  have hline_pt : HasFDerivAt
      (fun p : ℝ × C(D, ℝ) ↦ ev (fderiv ℝ Φ p (dlam₂, v₂)))
      (fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q (dlam₂, v₂ x)) (lam₀, u₀ x) ∘L pr)
      (lam₀, u₀) := by
    have heq_pt : (fun p : ℝ × C(D, ℝ) ↦ ev (fderiv ℝ Φ p (dlam₂, v₂))) =
        (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q (dlam₂, v₂ x)) ∘ pr := by
      ext p
      have hp := congrArg (fun f : (ℝ × C(D, ℝ) → C(D, ℝ)) ↦ ev (f p)) hfun
      simpa [ev, pr, ContinuousLinearMap.prodMap] using hp
    rw [heq_pt]
    exact ((hg.differentiable one_ne_zero (lam₀, u₀ x)).hasFDerivAt).comp (lam₀, u₀) h_pr
  have hderiv_eq := h_lhs.unique hline_pt
  have happ := congrArg (fun L : ℝ × C(D, ℝ) →L[ℝ] ℝ ↦ L (dlam₁, v₁)) hderiv_eq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] at happ
  change (fderiv ℝ (fderiv ℝ Φ) (lam₀, u₀) (dlam₁, v₁) (dlam₂, v₂)) x =
    fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q (dlam₂, v₂ x)) (lam₀, u₀ x)
      (dlam₁, v₁ x) at happ
  rw [happ]
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (lam₀, u₀ x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (lam₀, u₀ x)
  have hcomp_pt := hf'_diff.hasFDerivAt.clm_apply
    (hasFDerivAt_const (dlam₂, v₂ x) (lam₀, u₀ x))
  rw [hcomp_pt.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

end ParameterNemytskii

section LpAndSubmodule

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]

/-- Finite-order `ContDiff ℝ n` regularity (`n : ℕ`) of the `Lp ℝ 2 μ`-valued Nemytskii
composition `u ↦ ContinuousMap.toLp 2 μ ℝ (f ∘ u)` for a finite measure `μ` on compact `D`. -/
theorem contDiff_toLp_comp_nemytskiiContinuousMap [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : C(D, ℝ) ↦
      ContinuousMap.toLp 2 μ ℝ
        (ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))) :=
  (ContinuousMap.toLp 2 μ ℝ).contDiff.comp (contDiff_nemytskiiContinuousMap hf)

/-- Smooth `ContDiff ℝ ∞` regularity of `u ↦ ContinuousMap.toLp 2 μ ℝ (f ∘ u)`. -/
theorem contDiff_infty_toLp_comp_nemytskiiContinuousMap [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : C(D, ℝ) ↦
      ContinuousMap.toLp 2 μ ℝ
        (ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))) :=
  (ContinuousMap.toLp 2 μ ℝ).contDiff.comp (contDiff_infty_nemytskiiContinuousMap hf)

/-- Real-analytic `ContDiff ℝ ω` regularity of `u ↦ ContinuousMap.toLp 2 μ ℝ (f ∘ u)`. -/
theorem contDiff_top_toLp_comp_nemytskiiContinuousMap [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (fun u : C(D, ℝ) ↦
      ContinuousMap.toLp 2 μ ℝ
        (ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous))) :=
  (ContinuousMap.toLp 2 μ ℝ).contDiff.comp (contDiff_top_nemytskiiContinuousMap hf)

/-- First Fréchet differentiability of `u ↦ ContinuousMap.toLp 2 μ ℝ (f ∘ u)`. -/
theorem hasFDerivAt_toLp_comp_nemytskiiContinuousMap [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u₀ : C(D, ℝ)) :
    HasFDerivAt
      (fun u : C(D, ℝ) ↦
        ContinuousMap.toLp 2 μ ℝ
          (ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)))
      ((ContinuousMap.toLp 2 μ ℝ).comp
        (ContinuousLinearMap.mul ℝ C(D, ℝ)
          (ContinuousMap.mk (fun x ↦ deriv f (u₀ x))
            (hf.continuous_deriv_one.comp u₀.continuous))))
      u₀ := by
  let L : C(D, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have h := L.hasFDerivAt.comp u₀ (hasFDerivAt_nemytskiiContinuousMap hf u₀)
  exact h

/-- Explicit `Lp ℝ 2 μ` Fréchet derivative formula for `u ↦ ContinuousMap.toLp 2 μ ℝ (f ∘ u)`. -/
theorem fderiv_toLp_comp_nemytskiiContinuousMap [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u₀ v : C(D, ℝ)) :
    fderiv ℝ
        (fun u : C(D, ℝ) ↦
          ContinuousMap.toLp 2 μ ℝ
            (ContinuousMap.mk (fun x ↦ f (u x)) (hf.continuous.comp u.continuous)))
        u₀ v =
      ContinuousMap.toLp 2 μ ℝ
        (ContinuousMap.mk (fun x ↦ deriv f (u₀ x) * v x)
          ((hf.continuous_deriv_one.comp u₀.continuous).mul v.continuous)) := by
  rw [(hasFDerivAt_toLp_comp_nemytskiiContinuousMap μ hf u₀).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  congr 1

/-- Restriction of the Nemytskii operator to any linear subspace `V : Submodule ℝ C(D, ℝ)` retains
the same `ContDiff ℝ n` regularity (`n : ℕ`). -/
theorem contDiff_nemytskiiContinuousMap_submodule (V : Submodule ℝ C(D, ℝ)) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : V ↦
      ContinuousMap.mk (fun x ↦ f (u.1 x)) (hf.continuous.comp u.1.continuous)) := by
  have hbl : IsBoundedLinearMap ℝ (fun u : V ↦ (u : C(D, ℝ))) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun u ↦ by rw [one_mul]; exact le_rfl⟩⟩
  exact (contDiff_nemytskiiContinuousMap hf).comp hbl.contDiff

end LpAndSubmodule

end ContinuousMap

end
