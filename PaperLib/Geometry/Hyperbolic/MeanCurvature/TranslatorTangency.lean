/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Hyperbolic.MeanCurvature.GraphTangency
public import PaperLib.Geometry.Hyperbolic.MeanCurvature.Soliton

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Geometric Local and Global Tangency Principles for Parabolic Translators in $\mathbb{H}^3$

Geometric local and global tangency (maximum-comparison) principles for $C^2$ parabolic
$\xi$-translators in the upper half-space model `H³ = UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`
lying locally on one side of a hypersurface, together with concrete vertical-plane positive
witnesses and horosphere non-translator sharpness witnesses.

## Main declarations

* `TauCeti.UpperHalfSpace.tangency_parabolicTranslator_local_of_definingFun`,
  `TauCeti.UpperHalfSpace.tangency_parabolicTranslator_global_of_proper`: local and global
  geometric tangency principles for parabolic `ξ`-translators lying on one side.
* `TauCeti.UpperHalfSpace.verticalPlane_isParamParabolicTranslatorOn_witness`,
  `TauCeti.UpperHalfSpace.horosphere_not_isParamParabolicTranslatorOn_witness`: canonical vertical
  plane positive witness and horosphere non-translator sharpness witness.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold TauCeti.PDE WithLp
open PaperLib.Geometry.Riemannian
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.UpperHalfSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "J₃" => 𝓘(ℝ, P₃)
local notation "H³" => UpperHalfSpace ℝ²

/-! ### 3. Geometric Local and Global Tangency Principles for Parabolic Translators -/

section GeometricTangency

private lemma contDiffAt_euclideanParam_of_on {φ : ℝ² → H³} {s : Set ℝ²} {p : ℝ²}
    (hs : IsOpen s) (hp : p ∈ s) (hφ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ s) :
    ContDiffAt ℝ 2 (euclideanParam φ) p :=
  contDiffAt_euclideanParam (hφ.contMDiffAt (hs.mem_nhds hp))

private lemma range_fderiv_eq_ker_of_definingFun
    {φ₁ φ₂ : ℝ² → H³} {p₁ p₂ : ℝ²} {s₁ s₂ : Set ℝ²}
    (hs₁ : IsOpen s₁) (hp₁ : p₁ ∈ s₁) (hs₂ : IsOpen s₂) (hp₂ : p₂ ∈ s₂)
    (hφ₁ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₁ s₁) (hφ₂ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₂ s₂)
    (hnc₁ : ParametricSurface.normalCross (euclideanParam φ₁) p₁ ≠ 0)
    (hnc₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ ≠ 0)
    (heq : φ₁ p₁ = φ₂ p₂)
    {f : ℝ³ → ℝ} (hf : ContDiffAt ℝ 1 f (euclideanParam φ₂ p₂))
    (hf₂ : ∀ᶠ x in 𝓝 p₂, f (euclideanParam φ₂ x) = 0)
    (hf₁ : ∀ᶠ x in 𝓝 p₁, 0 ≤ f (euclideanParam φ₁ x))
    (hfn : fderiv ℝ f (euclideanParam φ₂ p₂)
      (ParametricSurface.unitNormal (euclideanParam φ₂) p₂) ≠ 0) :
    LinearMap.range (fderiv ℝ (euclideanParam φ₁) p₁).toLinearMap =
      LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap := by
  let y₀ := euclideanParam φ₂ p₂
  have hy₀_eq : euclideanParam φ₁ p₁ = y₀ := by simp [y₀, euclideanParam_def, heq]
  have hσ₁ := contDiffAt_euclideanParam_of_on hs₁ hp₁ hφ₁
  have hσ₂ := contDiffAt_euclideanParam_of_on hs₂ hp₂ hφ₂
  have hf_diff : DifferentiableAt ℝ f y₀ := hf.differentiableAt (by norm_num)
  have hzero₂ : f y₀ = 0 := hf₂.self_of_nhds
  have hmin₁ : IsLocalMin (f ∘ euclideanParam φ₁) p₁ := by
    filter_upwards [hf₁] with x hx
    change f (euclideanParam φ₁ p₁) ≤ f (euclideanParam φ₁ x)
    rw [hy₀_eq, hzero₂]; exact hx
  have hfd₁_zero : fderiv ℝ (f ∘ euclideanParam φ₁) p₁ = 0 := hmin₁.fderiv_eq_zero
  have hfd₂_zero : fderiv ℝ (f ∘ euclideanParam φ₂) p₂ = 0 := by
    have hev : f ∘ euclideanParam φ₂ =ᶠ[𝓝 p₂] fun _ ↦ (0 : ℝ) := hf₂
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hcomp₁ : fderiv ℝ (f ∘ euclideanParam φ₁) p₁ =
      (fderiv ℝ f y₀).comp (fderiv ℝ (euclideanParam φ₁) p₁) := by
    rw [← hy₀_eq]
    exact fderiv_comp p₁ (by rw [hy₀_eq]; exact hf_diff) (hσ₁.differentiableAt (by norm_num))
  have hcomp₂ : fderiv ℝ (f ∘ euclideanParam φ₂) p₂ =
      (fderiv ℝ f y₀).comp (fderiv ℝ (euclideanParam φ₂) p₂) :=
    fderiv_comp p₂ hf_diff (hσ₂.differentiableAt (by norm_num))
  have hsub₁ : ∀ w : ℝ², fderiv ℝ f y₀ (fderiv ℝ (euclideanParam φ₁) p₁ w) = 0 := fun w ↦ by
    have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L w) hfd₁_zero
    simpa [hcomp₁] using h
  have hsub₂ : ∀ w : ℝ², fderiv ℝ f y₀ (fderiv ℝ (euclideanParam φ₂) p₂ w) = 0 := fun w ↦ by
    have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L w) hfd₂_zero
    simpa [hcomp₂] using h
  let N₂ := ParametricSurface.unitNormal (euclideanParam φ₂) p₂
  have hN₂_orth : N₂ ∈ (LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap)ᗮ :=
    ParametricSurface.unitNormal_mem_orthogonal_range_fderiv (euclideanParam φ₂) p₂
  have hN₂_norm : ‖N₂‖ = 1 := ParametricSurface.norm_unitNormal_of_ne_zero hnc₂
  have hker : ∀ z : ℝ³, fderiv ℝ f y₀ z = 0 →
      z ∈ LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap := by
    intro z hz
    let R := LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap
    let z₀ : ℝ³ := R.starProjection z
    let z₁ : ℝ³ := Rᗮ.starProjection z
    have hdecomp : z = z₀ + z₁ :=
      congrArg (· z) (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := R))
    have hz₀_mem : z₀ ∈ R := R.starProjection_apply_mem z
    have hz₁_mem : z₁ ∈ Rᗮ := Rᗮ.starProjection_apply_mem z
    obtain ⟨w, hw⟩ := R.starProjection_apply_mem z
    have hfz₀ : fderiv ℝ f y₀ z₀ = 0 := by
      change fderiv ℝ f y₀ (R.starProjection z) = 0
      rw [← hw, ContinuousLinearMap.coe_coe]
      exact hsub₂ w
    have hfz₁ : fderiv ℝ f y₀ z₁ = 0 := by
      have hsum : fderiv ℝ f y₀ z = fderiv ℝ f y₀ z₀ + fderiv ℝ f y₀ z₁ := by
        conv_lhs => rw [hdecomp, map_add]
      linarith
    have hdim_orth : Module.finrank ℝ (Rᗮ) = 1 := by
      have hinj₂ : Injective (fderiv ℝ (euclideanParam φ₂) p₂) :=
        (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero (euclideanParam φ₂) p₂).mpr hnc₂
      have hdimR : Module.finrank ℝ R = 2 := by
        rw [LinearMap.finrank_range_of_inj hinj₂, finrank_euclideanSpace_fin]
      have hadd := R.finrank_add_finrank_orthogonal
      rw [hdimR, finrank_euclideanSpace_fin] at hadd
      omega
    have hz₁_col : z₁ = inner ℝ z₁ N₂ • N₂ :=
      TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one
        hdim_orth hN₂_orth hN₂_norm hz₁_mem
    rw [hz₁_col, map_smul, smul_eq_mul] at hfz₁
    have hinner0 : inner ℝ z₁ N₂ = 0 := (mul_eq_zero.mp hfz₁).resolve_right hfn
    have hz₁_zero : z₁ = 0 := by rw [hz₁_col, hinner0, zero_smul]
    rw [hdecomp, hz₁_zero, add_zero]
    exact hz₀_mem
  have hle : LinearMap.range (fderiv ℝ (euclideanParam φ₁) p₁).toLinearMap ≤
      LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap := by
    rintro z ⟨w, rfl⟩
    exact hker _ (hsub₁ w)
  have hinj₁ : Injective (fderiv ℝ (euclideanParam φ₁) p₁) :=
    (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero (euclideanParam φ₁) p₁).mpr hnc₁
  have hinj₂ : Injective (fderiv ℝ (euclideanParam φ₂) p₂) :=
    (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero (euclideanParam φ₂) p₂).mpr hnc₂
  have hdim_eq :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (euclideanParam φ₁) p₁).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap) := by
    rw [LinearMap.finrank_range_of_inj hinj₁, LinearMap.finrank_range_of_inj hinj₂]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

private lemma normalCross_collinear_of_range_eq {σ₁ σ₂ : ℝ² → ℝ³} {p₁ p₂ : ℝ²}
    (hnc₁ : ParametricSurface.normalCross σ₁ p₁ ≠ 0)
    (hnc₂ : ParametricSurface.normalCross σ₂ p₂ ≠ 0)
    (hrange : LinearMap.range (fderiv ℝ σ₁ p₁).toLinearMap =
      LinearMap.range (fderiv ℝ σ₂ p₂).toLinearMap) :
    ∃ c : ℝ, c ≠ 0 ∧
      ParametricSurface.normalCross σ₁ p₁ = c • ParametricSurface.normalCross σ₂ p₂ := by
  let R := LinearMap.range (fderiv ℝ σ₂ p₂).toLinearMap
  have hinj₂ : Injective (fderiv ℝ σ₂ p₂) :=
    (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero σ₂ p₂).mpr hnc₂
  have hdim_orth : Module.finrank ℝ (Rᗮ) = 1 := by
    have hdimR : Module.finrank ℝ R = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj₂, finrank_euclideanSpace_fin]
    have hadd := R.finrank_add_finrank_orthogonal
    rw [hdimR, finrank_euclideanSpace_fin] at hadd
    omega
  have hm₁ : ParametricSurface.normalCross σ₁ p₁ ∈ Rᗮ := by
    change ParametricSurface.normalCross σ₁ p₁ ∈
      (LinearMap.range (fderiv ℝ σ₂ p₂).toLinearMap)ᗮ
    rw [← hrange, Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    have hu := (Submodule.mem_orthogonal' _ _).mp
      (ParametricSurface.unitNormal_mem_orthogonal_range_fderiv σ₁ p₁) _ ⟨w, rfl⟩
    rw [ParametricSurface.unitNormal_def, real_inner_smul_left] at hu
    exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hnc₁))
  let N₂ := ParametricSurface.unitNormal σ₂ p₂
  have hN₂_mem : N₂ ∈ Rᗮ := ParametricSurface.unitNormal_mem_orthogonal_range_fderiv σ₂ p₂
  have hN₂_norm : ‖N₂‖ = 1 := ParametricSurface.norm_unitNormal_of_ne_zero hnc₂
  have hcol :=
    TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth hN₂_mem hN₂_norm hm₁
  have hN₂_eq :
      N₂ = (‖ParametricSurface.normalCross σ₂ p₂‖)⁻¹ • ParametricSurface.normalCross σ₂ p₂ :=
    ParametricSurface.unitNormal_def σ₂ p₂
  refine ⟨inner ℝ (ParametricSurface.normalCross σ₁ p₁) N₂ *
    ‖ParametricSurface.normalCross σ₂ p₂‖⁻¹, ?_, ?_⟩
  · intro hc0
    have h0 : inner ℝ (ParametricSurface.normalCross σ₁ p₁) N₂ = 0 :=
      (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr hnc₂))
    rw [h0, zero_smul] at hcol
    exact hnc₁ hcol
  · calc ParametricSurface.normalCross σ₁ p₁
        = inner ℝ (ParametricSurface.normalCross σ₁ p₁) N₂ • N₂ := hcol
      _ = (inner ℝ (ParametricSurface.normalCross σ₁ p₁) N₂ *
            ‖ParametricSurface.normalCross σ₂ p₂‖⁻¹) • ParametricSurface.normalCross σ₂ p₂ := by
          rw [hN₂_eq, smul_smul]

private lemma fderiv_coord_ne_zero_of_definingFun {φ₂ : ℝ² → H³} {p₂ : ℝ²}
    {f : ℝ³ → ℝ} (hf : ContDiffAt ℝ 1 f (euclideanParam φ₂ p₂))
    (hf₂ : ∀ᶠ x in 𝓝 p₂, f (euclideanParam φ₂ x) = 0)
    (hφ₂ : ContDiffAt ℝ 2 (euclideanParam φ₂) p₂)
    (hnc₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ ≠ 0)
    (hfn : fderiv ℝ f (euclideanParam φ₂ p₂)
      (ParametricSurface.unitNormal (euclideanParam φ₂) p₂) ≠ 0)
    {k : Fin 3} (hk : ParametricSurface.normalCross (euclideanParam φ₂) p₂ k ≠ 0) :
    fderiv ℝ f (euclideanParam φ₂ p₂) (EuclideanSpace.single k 1) ≠ 0 := by
  let y₀ := euclideanParam φ₂ p₂
  let N₂ := ParametricSurface.unitNormal (euclideanParam φ₂) p₂
  let R := LinearMap.range (fderiv ℝ (euclideanParam φ₂) p₂).toLinearMap
  have hf_diff : DifferentiableAt ℝ f y₀ := hf.differentiableAt (by norm_num)
  have hfd₂_zero : fderiv ℝ (f ∘ euclideanParam φ₂) p₂ = 0 := by
    have hev : f ∘ euclideanParam φ₂ =ᶠ[𝓝 p₂] fun _ ↦ (0 : ℝ) := hf₂
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hcomp₂ : fderiv ℝ (f ∘ euclideanParam φ₂) p₂ =
      (fderiv ℝ f y₀).comp (fderiv ℝ (euclideanParam φ₂) p₂) :=
    fderiv_comp p₂ hf_diff (hφ₂.differentiableAt (by norm_num))
  have hsub₂ : ∀ w : ℝ², fderiv ℝ f y₀ (fderiv ℝ (euclideanParam φ₂) p₂ w) = 0 := fun w ↦ by
    have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L w) hfd₂_zero
    simpa [hcomp₂] using h
  have hN₂_orth : N₂ ∈ Rᗮ :=
    ParametricSurface.unitNormal_mem_orthogonal_range_fderiv (euclideanParam φ₂) p₂
  have hN₂_norm : ‖N₂‖ = 1 := ParametricSurface.norm_unitNormal_of_ne_zero hnc₂
  have hdim_orth : Module.finrank ℝ (Rᗮ) = 1 := by
    have hinj₂ : Injective (fderiv ℝ (euclideanParam φ₂) p₂) :=
      (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero (euclideanParam φ₂) p₂).mpr hnc₂
    have hdimR : Module.finrank ℝ R = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj₂, finrank_euclideanSpace_fin]
    have hadd := R.finrank_add_finrank_orthogonal
    rw [hdimR, finrank_euclideanSpace_fin] at hadd
    omega
  let ek : ℝ³ := EuclideanSpace.single k 1
  have hek_decomp : ek = R.starProjection ek + Rᗮ.starProjection ek :=
    congrArg (· ek) (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := R))
  obtain ⟨w, hw⟩ := R.starProjection_apply_mem ek
  have hproj : Rᗮ.starProjection ek = inner ℝ (Rᗮ.starProjection ek) N₂ • N₂ :=
    TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth hN₂_orth hN₂_norm
      (Rᗮ.starProjection_apply_mem ek)
  have hinner_eq : inner ℝ (Rᗮ.starProjection ek) N₂ = N₂ k := by
    rw [Rᗮ.inner_starProjection_left_eq_right, Rᗮ.starProjection_eq_self_iff.mpr hN₂_orth]
    simp [ek, EuclideanSpace.inner_single_left]
  have hN₂k_ne : N₂ k ≠ 0 := by
    change ParametricSurface.unitNormal (euclideanParam φ₂) p₂ k ≠ 0
    rw [ParametricSurface.unitNormal_def]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hnc₂)) hk
  have hek_val : fderiv ℝ f y₀ ek = N₂ k * fderiv ℝ f y₀ N₂ := by
    conv_lhs => rw [hek_decomp, map_add, ← hw, ContinuousLinearMap.coe_coe, hsub₂ w, zero_add,
      hproj, hinner_eq, map_smul, smul_eq_mul]
  rw [hek_val]
  exact mul_ne_zero hN₂k_ne hfn

private lemma mvt_coord_order_of_definingFun {f : ℝ³ → ℝ} {y₀ : ℝ³} {δ : ℝ} (hδ : 0 < δ)
    {k : Fin 3} (hf_cd : ContDiffAt ℝ 1 f y₀)
    (hfk : fderiv ℝ f y₀ (EuclideanSpace.single k 1) ≠ 0) :
    ∃ (r : ℝ) (_ : 0 < r) (s : ℝ), s ≠ 0 ∧ r ≤ δ ∧
      ∀ (w₁ w₂ : ℝ³), w₁ ∈ ball y₀ r → w₂ ∈ ball y₀ r →
        (∃ t : ℝ, w₁ - w₂ = t • EuclideanSpace.single k 1) →
        f w₂ = 0 → 0 ≤ f w₁ →
        (0 < s → w₂ k ≤ w₁ k) ∧ (s < 0 → w₁ k ≤ w₂ k) := by
  let s := fderiv ℝ f y₀ (EuclideanSpace.single k 1)
  have hcont : ContinuousAt (fun y : ℝ³ ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) y₀ :=
    ((hf_cd.fderiv_right (m := 0) le_rfl).continuousAt).clm_apply continuousAt_const
  have hdiff_ev : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ f y :=
    (hf_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
  have hsign_ev : ∀ᶠ y in 𝓝 y₀,
      DifferentiableAt ℝ f y ∧
      (0 < s → 0 < fderiv ℝ f y (EuclideanSpace.single k 1)) ∧
      (s < 0 → fderiv ℝ f y (EuclideanSpace.single k 1) < 0) := by
    rcases lt_or_gt_of_ne hfk with hneg | hpos
    · filter_upwards [hdiff_ev, hcont.eventually (Iio_mem_nhds hneg)] with y hyd hy
      exact ⟨hyd, fun h ↦ absurd h hneg.not_gt, fun _ ↦ hy⟩
    · filter_upwards [hdiff_ev, hcont.eventually (Ioi_mem_nhds hpos)] with y hyd hy
      exact ⟨hyd, fun _ ↦ hy, fun h ↦ absurd h hpos.not_gt⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hsign_ev
  refine ⟨min r₀ δ, lt_min hr₀ hδ, s, hfk, min_le_right r₀ δ,
    fun w₁ w₂ hw₁ hw₂ ⟨t, hsub⟩ hw₂0 hw₁0 ↦ ?_⟩
  have hsub_k : w₁ k - w₂ k = t := by
    have h := congrArg (fun z : ℝ³ ↦ z k) hsub
    simpa [EuclideanSpace.single] using h
  let γ : ℝ → ℝ³ := fun τ ↦ w₂ + τ • EuclideanSpace.single k 1
  have hγ_ball : ∀ τ ∈ Icc (min 0 t) (max 0 t), γ τ ∈ ball y₀ r₀ := fun τ hτ ↦ by
    have hw₁' : w₁ ∈ ball y₀ r₀ := (Metric.ball_subset_ball (min_le_left r₀ δ)) hw₁
    have hw₂' : w₂ ∈ ball y₀ r₀ := (Metric.ball_subset_ball (min_le_left r₀ δ)) hw₂
    have hconv : Convex ℝ (ball y₀ r₀) := convex_ball y₀ r₀
    have hw₁_eq : w₂ + t • EuclideanSpace.single k 1 = w₁ := by
      rw [← hsub]; abel
    rcases le_total 0 t with ht0 | ht0
    · rw [min_eq_left ht0, max_eq_right ht0] at hτ
      have hseg : γ τ = (1 - τ / t) • w₂ + (τ / t) • w₁ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
          subst hτ0; simp [γ]
        · have hτt : (τ / t) • (t • EuclideanSpace.single k (1 : ℝ)) =
              τ • EuclideanSpace.single k (1 : ℝ) := by
            rw [smul_smul, div_mul_cancel₀ _ ht_pos.ne']
          calc w₂ + τ • EuclideanSpace.single k 1
              = w₂ + (τ / t) • (w₁ - w₂) := by rw [hsub, hτt]
            _ = (1 - τ / t) • w₂ + (τ / t) • w₁ := by module
      rw [hseg]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        subst hτ0; simpa using hw₂'
      · exact hconv hw₂' hw₁' (sub_nonneg.mpr ((div_le_one ht_pos).mpr hτ.2))
          (div_nonneg hτ.1 ht_pos.le) (by ring)
    · rw [min_eq_right ht0, max_eq_left ht0] at hτ
      have hseg : γ τ = (1 - τ / t) • w₂ + (τ / t) • w₁ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_neg
        · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
          subst hτ0; simp [γ]
        · have hτt : (τ / t) • (t • EuclideanSpace.single k (1 : ℝ)) =
              τ • EuclideanSpace.single k (1 : ℝ) := by
            rw [smul_smul, div_mul_cancel₀ _ ht_neg.ne]
          calc w₂ + τ • EuclideanSpace.single k 1
              = w₂ + (τ / t) • (w₁ - w₂) := by rw [hsub, hτt]
            _ = (1 - τ / t) • w₂ + (τ / t) • w₁ := by module
      rw [hseg]
      rcases eq_or_lt_of_le ht0 with rfl | ht_neg
      · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        subst hτ0; simpa using hw₂'
      · exact hconv hw₂' hw₁'
          (sub_nonneg.mpr (div_le_one_of_ge hτ.1 ht_neg.le))
          (div_nonneg_of_nonpos hτ.2 ht_neg.le) (by ring)
  have hderiv : ∀ τ ∈ Icc (min 0 t) (max 0 t),
      HasDerivAt (f ∘ γ) (fderiv ℝ f (γ τ) (EuclideanSpace.single k 1)) τ := fun τ hτ ↦ by
    have hγd : HasDerivAt γ (EuclideanSpace.single k 1) τ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x • EuclideanSpace.single k (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single k 1) τ :=
        (hasDerivAt_id' τ).smul_const _
      rw [one_smul] at h1
      exact h1.const_add w₂
    exact (hball (hγ_ball τ hτ)).1.hasFDerivAt.comp_hasDerivAt τ hγd
  have hγ0 : f (γ 0) = 0 := by simpa [γ] using hw₂0
  have hγt : f (γ t) = f w₁ := by
    have h : γ t = w₁ := by simp [γ, ← hsub]
    rw [h]
  refine ⟨fun hs_pos ↦ ?_, fun hs_neg ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have ht_neg : t < 0 := by linarith
    have hmvt := exists_hasDerivAt_eq_slope (f ∘ γ)
      (fun τ ↦ fderiv ℝ f (γ τ) (EuclideanSpace.single k 1)) ht_neg
      (fun τ hτ ↦ (hderiv τ (by
        rw [min_eq_right ht_neg.le, max_eq_left ht_neg.le]
        exact hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hderiv τ (by
        rw [min_eq_right ht_neg.le, max_eq_left ht_neg.le]; exact Ioo_subset_Icc_self hτ))
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_pos : 0 < fderiv ℝ f (γ c) (EuclideanSpace.single k 1) :=
      (hball (hγ_ball c (by
        rw [min_eq_right ht_neg.le, max_eq_left ht_neg.le]
        exact Ioo_subset_Icc_self hc_mem))).2.1 hs_pos
    have hslope_le : (0 - f w₁) / (0 - t) ≤ 0 := by
      rw [div_nonpos_iff]; right; exact ⟨by linarith, by linarith⟩
    change fderiv ℝ f (γ c) (EuclideanSpace.single k 1) = (f (γ 0) - f (γ t)) / (0 - t) at hc_eq
    rw [hγ0, hγt] at hc_eq
    linarith
  · by_contra hlt
    push Not at hlt
    have ht_pos : 0 < t := by linarith
    have hmvt := exists_hasDerivAt_eq_slope (f ∘ γ)
      (fun τ ↦ fderiv ℝ f (γ τ) (EuclideanSpace.single k 1)) ht_pos
      (fun τ hτ ↦ (hderiv τ (by
        rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]
        exact hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hderiv τ (by
        rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]; exact Ioo_subset_Icc_self hτ))
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_neg : fderiv ℝ f (γ c) (EuclideanSpace.single k 1) < 0 :=
      (hball (hγ_ball c (by
        rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]
        exact Ioo_subset_Icc_self hc_mem))).2.2 hs_neg
    have hslope_ge : 0 ≤ (f w₁ - 0) / (t - 0) := div_nonneg (by linarith) (by linarith)
    change fderiv ℝ f (γ c) (EuclideanSpace.single k 1) = (f (γ t) - f (γ 0)) / (t - 0) at hc_eq
    rw [hγ0, hγt] at hc_eq
    linarith

private lemma open_patch_of_graph_coincide {φ₁ φ₂ : ℝ² → H³} {p₁ p₂ : ℝ²} {s₁ s₂ : Set ℝ²}
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂)
    {proj : H³ → ℝ²} (hproj_cont : Continuous proj)
    {q₀ : ℝ²} {ε : ℝ} (hε : 0 < ε) {ψ₁ ψ₂ : ℝ² → ℝ²}
    (hψ₁_cont : ∀ q ∈ ball q₀ ε, ContinuousAt ψ₁ q)
    (hψ₂_cont : ∀ q ∈ ball q₀ ε, ContinuousAt ψ₂ q)
    (hψ₁0 : ψ₁ q₀ = p₁) (hψ₂0 : ψ₂ q₀ = p₂)
    (hproj_p₁ : proj (φ₁ p₁) = q₀) (hproj_p₂ : proj (φ₂ p₂) = q₀)
    (hφ₁_cont : ContinuousOn φ₁ s₁) (hφ₂_cont : ContinuousOn φ₂ s₂)
    (hleft₁ : ∀ᶠ x in 𝓝 p₁, ψ₁ (proj (φ₁ x)) = x)
    (hleft₂ : ∀ᶠ x in 𝓝 p₂, ψ₂ (proj (φ₂ x)) = x)
    (hright₁ : ∀ q ∈ ball q₀ ε, proj (φ₁ (ψ₁ q)) = q)
    (hright₂ : ∀ q ∈ ball q₀ ε, proj (φ₂ (ψ₂ q)) = q)
    (hp₁ : p₁ ∈ s₁) (hp₂ : p₂ ∈ s₂)
    (hcoin : ∀ q ∈ ball q₀ ε, φ₁ (ψ₁ q) = φ₂ (ψ₂ q)) :
    ∃ (U₁ : Set ℝ²) (U₂ : Set ℝ²),
      IsOpen U₁ ∧ U₁ ⊆ s₁ ∧ p₁ ∈ U₁ ∧
      IsOpen U₂ ∧ U₂ ⊆ s₂ ∧ p₂ ∈ U₂ ∧
      φ₁ '' U₁ = φ₂ '' U₂ := by
  have hev₁ : ∀ᶠ x in 𝓝 p₁, x ∈ s₁ ∧ ψ₁ (proj (φ₁ x)) = x :=
    Filter.inter_mem (hs₁.mem_nhds hp₁) hleft₁
  have hev₂ : ∀ᶠ x in 𝓝 p₂, x ∈ s₂ ∧ ψ₂ (proj (φ₂ x)) = x :=
    Filter.inter_mem (hs₂.mem_nhds hp₂) hleft₂
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hev₁
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp hev₂
  have hψ₁_nhds : ∀ᶠ q in 𝓝 q₀, ψ₁ q ∈ ball p₁ δ₁ := by
    have hcont : ContinuousAt ψ₁ q₀ := hψ₁_cont q₀ (mem_ball_self hε)
    exact hcont.tendsto.eventually (by rw [hψ₁0]; exact Metric.ball_mem_nhds p₁ hδ₁)
  have hψ₂_nhds : ∀ᶠ q in 𝓝 q₀, ψ₂ q ∈ ball p₂ δ₂ := by
    have hcont : ContinuousAt ψ₂ q₀ := hψ₂_cont q₀ (mem_ball_self hε)
    exact hcont.tendsto.eventually (by rw [hψ₂0]; exact Metric.ball_mem_nhds p₂ hδ₂)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hψ₁_nhds
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hψ₂_nhds
  let ε' := min ε (min ε₁ ε₂)
  have hε' : 0 < ε' := lt_min hε (lt_min hε₁ hε₂)
  let V := ball q₀ ε'
  have hV_sub : V ⊆ ball q₀ ε := Metric.ball_subset_ball (min_le_left _ _)
  have hV_sub₁ : V ⊆ ball q₀ ε₁ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hV_sub₂ : V ⊆ ball q₀ ε₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  let U₁ : Set ℝ² := ball p₁ δ₁ ∩ (proj ∘ φ₁) ⁻¹' V
  let U₂ : Set ℝ² := ball p₂ δ₂ ∩ (proj ∘ φ₂) ⁻¹' V
  have hU₁_open : IsOpen U₁ := by
    have hcont_on : ContinuousOn (proj ∘ φ₁) (ball p₁ δ₁) :=
      (hproj_cont.comp_continuousOn hφ₁_cont).mono fun x hx ↦ (hB₁ hx).1
    exact hcont_on.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hU₂_open : IsOpen U₂ := by
    have hcont_on : ContinuousOn (proj ∘ φ₂) (ball p₂ δ₂) :=
      (hproj_cont.comp_continuousOn hφ₂_cont).mono fun y hy ↦ (hB₂ hy).1
    exact hcont_on.isOpen_inter_preimage isOpen_ball isOpen_ball
  refine ⟨U₁, U₂, hU₁_open, fun x hx ↦ (hB₁ hx.1).1, ⟨mem_ball_self hδ₁, by simpa [V] using
    (hproj_p₁ ▸ mem_ball_self hε')⟩, hU₂_open, fun y hy ↦ (hB₂ hy.1).1,
    ⟨mem_ball_self hδ₂, by simpa [V] using (hproj_p₂ ▸ mem_ball_self hε')⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hqx : proj (φ₁ x) ∈ V := hx.2
    refine ⟨ψ₂ (proj (φ₁ x)), ⟨hball₂ (hV_sub₂ hqx), ?_⟩, ?_⟩
    · change proj (φ₂ (ψ₂ (proj (φ₁ x)))) ∈ V
      rw [hright₂ _ (hV_sub hqx)]
      exact hqx
    · rw [← hcoin _ (hV_sub hqx), (hB₁ hx.1).2]
  · rintro ⟨y, hy, rfl⟩
    have hqy : proj (φ₂ y) ∈ V := hy.2
    refine ⟨ψ₁ (proj (φ₂ y)), ⟨hball₁ (hV_sub₁ hqy), ?_⟩, ?_⟩
    · change proj (φ₁ (ψ₁ (proj (φ₂ y)))) ∈ V
      rw [hright₁ _ (hV_sub hqy)]
      exact hqy
    · rw [hcoin _ (hV_sub hqy), (hB₂ hy.1).2]

private lemma local_coincide_of_normalCross_two_ne_zero {φ₁ φ₂ : ℝ² → H³} {p₁ p₂ : ℝ²}
    {s₁ s₂ : Set ℝ²} {v : ℝ²}
    (hs₁ : IsOpen s₁) (hp₁ : p₁ ∈ s₁) (hs₂ : IsOpen s₂) (hp₂ : p₂ ∈ s₂)
    (hφ₁ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₁ s₁) (hφ₂ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₂ s₂)
    (htr₁ : IsParamParabolicTranslatorOn φ₁ v s₁) (htr₂ : IsParamParabolicTranslatorOn φ₂ v s₂)
    (heq : φ₁ p₁ = φ₂ p₂)
    (h2₁ : ParametricSurface.normalCross (euclideanParam φ₁) p₁ 2 ≠ 0)
    (h2₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ 2 ≠ 0)
    {f : ℝ³ → ℝ} (hf : ContDiffAt ℝ 1 f (euclideanParam φ₂ p₂))
    (hf₂ : ∀ᶠ x in 𝓝 p₂, f (euclideanParam φ₂ x) = 0)
    (hf₁ : ∀ᶠ x in 𝓝 p₁, 0 ≤ f (euclideanParam φ₁ x))
    (hfn : fderiv ℝ f (euclideanParam φ₂ p₂)
      (ParametricSurface.unitNormal (euclideanParam φ₂) p₂) ≠ 0) :
    ∃ (U₁ : Set ℝ²) (U₂ : Set ℝ²),
      IsOpen U₁ ∧ U₁ ⊆ s₁ ∧ p₁ ∈ U₁ ∧
      IsOpen U₂ ∧ U₂ ⊆ s₂ ∧ p₂ ∈ U₂ ∧
      φ₁ '' U₁ = φ₂ '' U₂ := by
  obtain ⟨r₁, hr₁, u₁, ψ₁, hu₁_pos, hu₁_cd, hψ₁_cd, hdet₁, hψ₁0, hφ₁ψ, hgraph₁, hleft₁⟩ :=
    exists_local_verticalGraph_of_normal_two_ne_zero (hφ₁.contMDiffAt (hs₁.mem_nhds hp₁)) h2₁
  obtain ⟨r₂, hr₂, u₂, ψ₂, hu₂_pos, hu₂_cd, hψ₂_cd, hdet₂, hψ₂0, hφ₂ψ, hgraph₂, hleft₂⟩ :=
    exists_local_verticalGraph_of_normal_two_ne_zero (hφ₂.contMDiffAt (hs₂.mem_nhds hp₂)) h2₂
  let q₀ : ℝ² := (φ₂ p₂ : P₃).fst
  have hq₀_eq : (φ₁ p₁ : P₃).fst = q₀ := by simp [q₀, heq]
  rw [hq₀_eq] at hu₁_pos hu₁_cd hψ₁_cd hdet₁ hψ₁0 hφ₁ψ hgraph₁
  change ψ₂ q₀ = p₂ at hψ₂0
  let y₀ := euclideanParam φ₂ p₂
  have hσ₂ : ContDiffAt ℝ 2 (euclideanParam φ₂) p₂ := contDiffAt_euclideanParam_of_on hs₂ hp₂ hφ₂
  have hnc₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ ≠ 0 := (htr₂ p₂ hp₂).1
  have hfk := fderiv_coord_ne_zero_of_definingFun hf hf₂ hσ₂ hnc₂ hfn h2₂
  obtain ⟨rf, hrf, sf, _, _, hmvt⟩ := mvt_coord_order_of_definingFun zero_lt_one (k := 2) hf hfk
  have hmaps₁ : ∀ᶠ q in 𝓝 q₀, ψ₁ q ∈ s₁ ∧
      f (euclideanParam φ₁ (ψ₁ q)) ≥ 0 ∧
      euclideanParam φ₁ (ψ₁ q) ∈ ball y₀ rf := by
    have hcont : ContinuousAt ψ₁ q₀ := (hψ₁_cd q₀ (mem_ball_self hr₁)).continuousAt
    have hev_s : ∀ᶠ x in 𝓝 (ψ₁ q₀), x ∈ s₁ := by rw [hψ₁0]; exact hs₁.mem_nhds hp₁
    have hev_f : ∀ᶠ x in 𝓝 (ψ₁ q₀), 0 ≤ f (euclideanParam φ₁ x) := by rw [hψ₁0]; exact hf₁
    have hcont_e : ContinuousAt (euclideanParam φ₁) (ψ₁ q₀) := by
      rw [hψ₁0]; exact (contDiffAt_euclideanParam_of_on hs₁ hp₁ hφ₁).continuousAt
    have hev_b : ∀ᶠ x in 𝓝 (ψ₁ q₀), euclideanParam φ₁ x ∈ ball y₀ rf :=
      hcont_e.tendsto.eventually (by rw [hψ₁0, show euclideanParam φ₁ p₁ = y₀ by
        simp [y₀, euclideanParam_def, heq]]; exact Metric.ball_mem_nhds y₀ hrf)
    exact (hcont.tendsto.eventually (Filter.inter_mem hev_s (Filter.inter_mem hev_f hev_b)))
  have hmaps₂ : ∀ᶠ q in 𝓝 q₀, ψ₂ q ∈ s₂ ∧
      f (euclideanParam φ₂ (ψ₂ q)) = 0 ∧
      euclideanParam φ₂ (ψ₂ q) ∈ ball y₀ rf := by
    have hcont : ContinuousAt ψ₂ q₀ := (hψ₂_cd q₀ (mem_ball_self hr₂)).continuousAt
    have hev_s : ∀ᶠ x in 𝓝 (ψ₂ q₀), x ∈ s₂ := by rw [hψ₂0]; exact hs₂.mem_nhds hp₂
    have hev_f : ∀ᶠ x in 𝓝 (ψ₂ q₀), f (euclideanParam φ₂ x) = 0 := by rw [hψ₂0]; exact hf₂
    have hcont_e : ContinuousAt (euclideanParam φ₂) (ψ₂ q₀) := by
      rw [hψ₂0]; exact hσ₂.continuousAt
    have hev_b : ∀ᶠ x in 𝓝 (ψ₂ q₀), euclideanParam φ₂ x ∈ ball y₀ rf :=
      hcont_e.tendsto.eventually (by rw [hψ₂0]; exact Metric.ball_mem_nhds y₀ hrf)
    exact (hcont.tendsto.eventually (Filter.inter_mem hev_s (Filter.inter_mem hev_f hev_b)))
  obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmaps₁ hmaps₂)
  let ε := min r₁ (min r₂ r')
  have hε : 0 < ε := lt_min hr₁ (lt_min hr₂ hr')
  let Ω := ball q₀ ε
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_conn : IsPreconnected Ω := (convex_ball q₀ ε).isPreconnected
  have hq₀_mem : q₀ ∈ Ω := mem_ball_self hε
  have hsub₁ : Ω ⊆ ball q₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub₂ : Ω ⊆ ball q₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub' : Ω ⊆ ball q₀ r' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hpar₁_re : IsParamParabolicTranslatorOn (φ₁ ∘ ψ₁) v Ω :=
    htr₁.comp_reparam (fun q hq ↦ (hball' (hsub' hq)).1.1)
      (fun q hq ↦ hφ₁ψ q (hsub₁ hq)) (fun q hq ↦ hψ₁_cd q (hsub₁ hq))
      (fun q hq ↦ hdet₁ q (hsub₁ hq))
  have hpar₂_re : IsParamParabolicTranslatorOn (φ₂ ∘ ψ₂) v Ω :=
    htr₂.comp_reparam (fun q hq ↦ (hball' (hsub' hq)).2.1)
      (fun q hq ↦ hφ₂ψ q (hsub₂ hq)) (fun q hq ↦ hψ₂_cd q (hsub₂ hq))
      (fun q hq ↦ hdet₂ q (hsub₂ hq))
  have hu₁_pos' : ∀ q ∈ Ω, 0 < u₁ q := fun q hq ↦ hu₁_pos q (hsub₁ hq)
  have hu₂_pos' : ∀ q ∈ Ω, 0 < u₂ q := fun q hq ↦ hu₂_pos q (hsub₂ hq)
  have hgraph₁_eq : EqOn (verticalGraphHyp u₁ hu₁_pos') (φ₁ ∘ ψ₁) Ω := fun q hq ↦ by
    apply ext
    rw [Function.comp_apply, hgraph₁ q (hsub₁ hq)]
    simp [verticalGraphHyp_apply, hq]
  have hgraph₂_eq : EqOn (verticalGraphHyp u₂ hu₂_pos') (φ₂ ∘ ψ₂) Ω := fun q hq ↦ by
    apply ext
    rw [Function.comp_apply, hgraph₂ q (hsub₂ hq)]
    simp [verticalGraphHyp_apply, hq]
  have hcongr_tr : ∀ {g₁ g₂ : ℝ² → H³}, EqOn g₁ g₂ Ω →
      IsParamParabolicTranslatorOn g₂ v Ω → IsParamParabolicTranslatorOn g₁ v Ω := by
    intro g₁ g₂ heq_g hg₂ q hq
    have hev_g : euclideanParam g₁ =ᶠ[𝓝 q] euclideanParam g₂ := by
      filter_upwards [hΩ_open.mem_nhds hq] with y hy
      simp [euclideanParam_def, heq_g hy]
    have hfd : fderiv ℝ (euclideanParam g₁) =ᶠ[𝓝 q] fderiv ℝ (euclideanParam g₂) := hev_g.fderiv
    have hnc_eq : ParametricSurface.normalCross (euclideanParam g₁) q =
        ParametricSurface.normalCross (euclideanParam g₂) q := by
      simp [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, hfd.eq_of_nhds]
    have hun_eq : ParametricSurface.unitNormal (euclideanParam g₁) q =
        ParametricSurface.unitNormal (euclideanParam g₂) q := by
      simp [ParametricSurface.unitNormal_def, hnc_eq]
    have hff1 : ParametricSurface.firstFundForm (euclideanParam g₁) q =
        ParametricSurface.firstFundForm (euclideanParam g₂) q := by
      ext i j
      simp [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def,
        hfd.eq_of_nhds]
    have hsd : ∀ i j, ParametricSurface.paramSecondDeriv (euclideanParam g₁) q i j =
        ParametricSurface.paramSecondDeriv (euclideanParam g₂) q i j := fun i j ↦ by
      have htan : (fun y ↦ ParametricSurface.paramTangent (euclideanParam g₁) y j) =ᶠ[𝓝 q]
          fun y ↦ ParametricSurface.paramTangent (euclideanParam g₂) y j := by
        filter_upwards [hfd] with y hy
        simp [ParametricSurface.paramTangent_def, hy]
      simp [ParametricSurface.paramSecondDeriv_def, htan.fderiv_eq]
    have hff2 : ParametricSurface.secondFundFormMat (euclideanParam g₁) q =
        ParametricSurface.secondFundFormMat (euclideanParam g₂) q := by
      ext i j; simp [ParametricSurface.secondFundFormMat_apply, hsd i j, hun_eq]
    have hmc : ParametricSurface.meanCurvature (euclideanParam g₁) q =
        ParametricSurface.meanCurvature (euclideanParam g₂) q := by
      simp [ParametricSurface.meanCurvature_def, ParametricSurface.weingartenMatrix_def, hff1, hff2]
    obtain ⟨hnc₂_q, hH₂_q⟩ := hg₂ q hq
    refine ⟨by rw [hnc_eq]; exact hnc₂_q, ?_⟩
    rw [hypParamMeanCurvature_def, hmc, hun_eq, heq_g hq]
    simpa only [hypParamMeanCurvature_def, hun_eq] using hH₂_q
  have hvg₁ : IsParamParabolicTranslatorOn (verticalGraphHyp u₁ hu₁_pos') v Ω :=
    hcongr_tr hgraph₁_eq hpar₁_re
  have hvg₂ : IsParamParabolicTranslatorOn (verticalGraphHyp u₂ hu₂_pos') v Ω :=
    hcongr_tr hgraph₂_eq hpar₂_re
  have hu_at_q₀ : u₁ q₀ = u₂ q₀ := by
    have h1 := congrArg height (hgraph₁_eq hq₀_mem)
    have h2 := congrArg height (hgraph₂_eq hq₀_mem)
    simp only [verticalGraphHyp_apply, hq₀_mem, height_mk, WithLp.toLp_snd,
      Function.comp_apply, hψ₁0] at h1
    simp only [verticalGraphHyp_apply, hq₀_mem, height_mk, WithLp.toLp_snd,
      Function.comp_apply, hψ₂0] at h2
    rw [h1, h2, heq]
  have horder_pt : ∀ q ∈ Ω,
      (0 < sf → u₂ q ≤ u₁ q) ∧ (sf < 0 → u₁ q ≤ u₂ q) := fun q hq ↦ by
    have h1 := (hball' (hsub' hq)).1
    have h2 := (hball' (hsub' hq)).2
    have hdiff_vec : euclideanParam φ₁ (ψ₁ q) - euclideanParam φ₂ (ψ₂ q) =
        (u₁ q - u₂ q) • EuclideanSpace.single (2 : Fin 3) 1 := by
      have hg1 : (φ₁ (ψ₁ q) : P₃) = toLp 2 (q, u₁ q) := hgraph₁ q (hsub₁ hq)
      have hg2 : (φ₂ (ψ₂ q) : P₃) = toLp 2 (q, u₂ q) := hgraph₂ q (hsub₂ hq)
      ext k; fin_cases k <;> simp [euclideanParam_def, hg1, hg2]
    have hm := hmvt (euclideanParam φ₁ (ψ₁ q)) (euclideanParam φ₂ (ψ₂ q))
      h1.2.2 h2.2.2 ⟨u₁ q - u₂ q, hdiff_vec⟩ h2.2.1 h1.2.1
    have hk1 : euclideanParam φ₁ (ψ₁ q) 2 = u₁ q := by
      have hg1 : (φ₁ (ψ₁ q) : P₃) = toLp 2 (q, u₁ q) := hgraph₁ q (hsub₁ hq)
      simp [euclideanParam_def, hg1]
    have hk2 : euclideanParam φ₂ (ψ₂ q) 2 = u₂ q := by
      have hg2 : (φ₂ (ψ₂ q) : P₃) = toLp 2 (q, u₂ q) := hgraph₂ q (hsub₂ hq)
      simp [euclideanParam_def, hg2]
    rw [hk1, hk2] at hm
    exact hm
  have hu_eq : EqOn u₁ u₂ Ω := by
    rcases lt_or_gt_of_ne (show sf ≠ 0 from by assumption) with hneg | hpos
    · exact tangency_verticalGraph hΩ_open hq₀_mem hΩ_conn hu₁_pos' hu₂_pos'
        (fun q hq ↦ hu₁_cd q (hsub₁ hq)) (fun q hq ↦ hu₂_cd q (hsub₂ hq))
        hvg₁ hvg₂ (fun q hq ↦ (horder_pt q hq).2 hneg) hu_at_q₀
    · exact (tangency_verticalGraph hΩ_open hq₀_mem hΩ_conn hu₂_pos' hu₁_pos'
        (fun q hq ↦ hu₂_cd q (hsub₂ hq)) (fun q hq ↦ hu₁_cd q (hsub₁ hq))
        hvg₂ hvg₁ (fun q hq ↦ (horder_pt q hq).1 hpos) hu_at_q₀.symm).symm
  have hcoin : ∀ q ∈ Ω, φ₁ (ψ₁ q) = φ₂ (ψ₂ q) := fun q hq ↦ by
    change (φ₁ ∘ ψ₁) q = (φ₂ ∘ ψ₂) q
    rw [← hgraph₁_eq hq, ← hgraph₂_eq hq]
    apply ext
    rw [verticalGraphHyp_apply u₁ hu₁_pos' hq, verticalGraphHyp_apply u₂ hu₂_pos' hq,
      coe_mk, coe_mk, hu_eq hq]
  let proj : H³ → ℝ² := fun z ↦ (z : P₃).fst
  have hproj_cont : Continuous proj :=
    (WithLp.continuous_fst 2 ℝ² ℝ).comp contMDiff_coe.continuous
  refine open_patch_of_graph_coincide hs₁ hs₂ hproj_cont hε
    (fun q hq ↦ (hψ₁_cd q (hsub₁ hq)).continuousAt)
    (fun q hq ↦ (hψ₂_cd q (hsub₂ hq)).continuousAt)
    hψ₁0 hψ₂0 hq₀_eq rfl
    (hφ₁.continuousOn.mono fun _ h ↦ h) (hφ₂.continuousOn.mono fun _ h ↦ h)
    hleft₁ hleft₂
    (fun q hq ↦ by simp [proj, hgraph₁ q (hsub₁ hq)])
    (fun q hq ↦ by simp [proj, hgraph₂ q (hsub₂ hq)])
    hp₁ hp₂ hcoin

private lemma local_coincide_of_normalCross_zero_ne_zero {φ₁ φ₂ : ℝ² → H³} {p₁ p₂ : ℝ²}
    {s₁ s₂ : Set ℝ²} {v : ℝ²}
    (hs₁ : IsOpen s₁) (hp₁ : p₁ ∈ s₁) (hs₂ : IsOpen s₂) (hp₂ : p₂ ∈ s₂)
    (hφ₁ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₁ s₁) (hφ₂ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₂ s₂)
    (htr₁ : IsParamParabolicTranslatorOn φ₁ v s₁) (htr₂ : IsParamParabolicTranslatorOn φ₂ v s₂)
    (heq : φ₁ p₁ = φ₂ p₂)
    (h0₁ : ParametricSurface.normalCross (euclideanParam φ₁) p₁ 0 ≠ 0)
    (h0₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ 0 ≠ 0)
    {f : ℝ³ → ℝ} (hf : ContDiffAt ℝ 1 f (euclideanParam φ₂ p₂))
    (hf₂ : ∀ᶠ x in 𝓝 p₂, f (euclideanParam φ₂ x) = 0)
    (hf₁ : ∀ᶠ x in 𝓝 p₁, 0 ≤ f (euclideanParam φ₁ x))
    (hfn : fderiv ℝ f (euclideanParam φ₂ p₂)
      (ParametricSurface.unitNormal (euclideanParam φ₂) p₂) ≠ 0) :
    ∃ (U₁ : Set ℝ²) (U₂ : Set ℝ²),
      IsOpen U₁ ∧ U₁ ⊆ s₁ ∧ p₁ ∈ U₁ ∧
      IsOpen U₂ ∧ U₂ ⊆ s₂ ∧ p₂ ∈ U₂ ∧
      φ₁ '' U₁ = φ₂ '' U₂ := by
  obtain ⟨r₁, hr₁, hpos₁, u₁, ψ₁, hu₁_cd, hψ₁_cd, hdet₁, hψ₁0, hφ₁ψ, hgraph₁, hleft₁⟩ :=
    exists_local_lateralGraph_of_normal_zero_ne_zero (hφ₁.contMDiffAt (hs₁.mem_nhds hp₁)) h0₁
  obtain ⟨r₂, hr₂, hpos₂, u₂, ψ₂, hu₂_cd, hψ₂_cd, hdet₂, hψ₂0, hφ₂ψ, hgraph₂, hleft₂⟩ :=
    exists_local_lateralGraph_of_normal_zero_ne_zero (hφ₂.contMDiffAt (hs₂.mem_nhds hp₂)) h0₂
  let q₀ : ℝ² := toLp 2 ![(φ₂ p₂ : P₃).fst 1, height (φ₂ p₂)]
  have hq₀_eq : toLp 2 ![(φ₁ p₁ : P₃).fst 1, height (φ₁ p₁)] = q₀ := by simp [q₀, heq]
  rw [hq₀_eq] at hpos₁ hu₁_cd hψ₁_cd hdet₁ hψ₁0 hφ₁ψ hgraph₁
  change ψ₂ q₀ = p₂ at hψ₂0
  let y₀ := euclideanParam φ₂ p₂
  have hσ₂ : ContDiffAt ℝ 2 (euclideanParam φ₂) p₂ := contDiffAt_euclideanParam_of_on hs₂ hp₂ hφ₂
  have hnc₂ : ParametricSurface.normalCross (euclideanParam φ₂) p₂ ≠ 0 := (htr₂ p₂ hp₂).1
  have hfk := fderiv_coord_ne_zero_of_definingFun hf hf₂ hσ₂ hnc₂ hfn h0₂
  obtain ⟨rf, hrf, sf, _, _, hmvt⟩ := mvt_coord_order_of_definingFun zero_lt_one (k := 0) hf hfk
  have hmaps₁ : ∀ᶠ q in 𝓝 q₀, ψ₁ q ∈ s₁ ∧
      f (euclideanParam φ₁ (ψ₁ q)) ≥ 0 ∧
      euclideanParam φ₁ (ψ₁ q) ∈ ball y₀ rf := by
    have hcont : ContinuousAt ψ₁ q₀ := (hψ₁_cd q₀ (mem_ball_self hr₁)).continuousAt
    have hev_s : ∀ᶠ x in 𝓝 (ψ₁ q₀), x ∈ s₁ := by rw [hψ₁0]; exact hs₁.mem_nhds hp₁
    have hev_f : ∀ᶠ x in 𝓝 (ψ₁ q₀), 0 ≤ f (euclideanParam φ₁ x) := by rw [hψ₁0]; exact hf₁
    have hcont_e : ContinuousAt (euclideanParam φ₁) (ψ₁ q₀) := by
      rw [hψ₁0]; exact (contDiffAt_euclideanParam_of_on hs₁ hp₁ hφ₁).continuousAt
    have hev_b : ∀ᶠ x in 𝓝 (ψ₁ q₀), euclideanParam φ₁ x ∈ ball y₀ rf :=
      hcont_e.tendsto.eventually (by rw [hψ₁0, show euclideanParam φ₁ p₁ = y₀ by
        simp [y₀, euclideanParam_def, heq]]; exact Metric.ball_mem_nhds y₀ hrf)
    exact (hcont.tendsto.eventually (Filter.inter_mem hev_s (Filter.inter_mem hev_f hev_b)))
  have hmaps₂ : ∀ᶠ q in 𝓝 q₀, ψ₂ q ∈ s₂ ∧
      f (euclideanParam φ₂ (ψ₂ q)) = 0 ∧
      euclideanParam φ₂ (ψ₂ q) ∈ ball y₀ rf := by
    have hcont : ContinuousAt ψ₂ q₀ := (hψ₂_cd q₀ (mem_ball_self hr₂)).continuousAt
    have hev_s : ∀ᶠ x in 𝓝 (ψ₂ q₀), x ∈ s₂ := by rw [hψ₂0]; exact hs₂.mem_nhds hp₂
    have hev_f : ∀ᶠ x in 𝓝 (ψ₂ q₀), f (euclideanParam φ₂ x) = 0 := by rw [hψ₂0]; exact hf₂
    have hcont_e : ContinuousAt (euclideanParam φ₂) (ψ₂ q₀) := by
      rw [hψ₂0]; exact hσ₂.continuousAt
    have hev_b : ∀ᶠ x in 𝓝 (ψ₂ q₀), euclideanParam φ₂ x ∈ ball y₀ rf :=
      hcont_e.tendsto.eventually (by rw [hψ₂0]; exact Metric.ball_mem_nhds y₀ hrf)
    exact (hcont.tendsto.eventually (Filter.inter_mem hev_s (Filter.inter_mem hev_f hev_b)))
  obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmaps₁ hmaps₂)
  let ε := min r₁ (min r₂ r')
  have hε : 0 < ε := lt_min hr₁ (lt_min hr₂ hr')
  let Ω := ball q₀ ε
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_conn : IsPreconnected Ω := (convex_ball q₀ ε).isPreconnected
  have hq₀_mem : q₀ ∈ Ω := mem_ball_self hε
  have hsub₁ : Ω ⊆ ball q₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub₂ : Ω ⊆ ball q₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub' : Ω ⊆ ball q₀ r' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hpos' : ∀ q ∈ Ω, 0 < q 1 := fun q hq ↦ hpos₁ q (hsub₁ hq)
  have hpar₁_re : IsParamParabolicTranslatorOn (φ₁ ∘ ψ₁) v Ω :=
    htr₁.comp_reparam (fun q hq ↦ (hball' (hsub' hq)).1.1)
      (fun q hq ↦ hφ₁ψ q (hsub₁ hq)) (fun q hq ↦ hψ₁_cd q (hsub₁ hq))
      (fun q hq ↦ hdet₁ q (hsub₁ hq))
  have hpar₂_re : IsParamParabolicTranslatorOn (φ₂ ∘ ψ₂) v Ω :=
    htr₂.comp_reparam (fun q hq ↦ (hball' (hsub' hq)).2.1)
      (fun q hq ↦ hφ₂ψ q (hsub₂ hq)) (fun q hq ↦ hψ₂_cd q (hsub₂ hq))
      (fun q hq ↦ hdet₂ q (hsub₂ hq))
  have hgraph₁_eq : EqOn (lateralGraphHyp u₁ hpos') (φ₁ ∘ ψ₁) Ω := fun q hq ↦ by
    apply ext
    rw [lateralGraphHyp_apply u₁ hpos' hq, coe_mk, Function.comp_apply, hgraph₁ q (hsub₁ hq)]
  have hgraph₂_eq : EqOn (lateralGraphHyp u₂ hpos') (φ₂ ∘ ψ₂) Ω := fun q hq ↦ by
    apply ext
    rw [lateralGraphHyp_apply u₂ hpos' hq, coe_mk, Function.comp_apply, hgraph₂ q (hsub₂ hq)]
  have hcongr_tr : ∀ {g₁ g₂ : ℝ² → H³}, EqOn g₁ g₂ Ω →
      IsParamParabolicTranslatorOn g₂ v Ω → IsParamParabolicTranslatorOn g₁ v Ω := by
    intro g₁ g₂ heq_g hg₂ q hq
    have hev_g : euclideanParam g₁ =ᶠ[𝓝 q] euclideanParam g₂ := by
      filter_upwards [hΩ_open.mem_nhds hq] with y hy
      simp [euclideanParam_def, heq_g hy]
    have hfd : fderiv ℝ (euclideanParam g₁) =ᶠ[𝓝 q] fderiv ℝ (euclideanParam g₂) := hev_g.fderiv
    have hnc_eq : ParametricSurface.normalCross (euclideanParam g₁) q =
        ParametricSurface.normalCross (euclideanParam g₂) q := by
      simp [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, hfd.eq_of_nhds]
    have hun_eq : ParametricSurface.unitNormal (euclideanParam g₁) q =
        ParametricSurface.unitNormal (euclideanParam g₂) q := by
      simp [ParametricSurface.unitNormal_def, hnc_eq]
    have hff1 : ParametricSurface.firstFundForm (euclideanParam g₁) q =
        ParametricSurface.firstFundForm (euclideanParam g₂) q := by
      ext i j
      simp [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def,
        hfd.eq_of_nhds]
    have hsd : ∀ i j, ParametricSurface.paramSecondDeriv (euclideanParam g₁) q i j =
        ParametricSurface.paramSecondDeriv (euclideanParam g₂) q i j := fun i j ↦ by
      have htan : (fun y ↦ ParametricSurface.paramTangent (euclideanParam g₁) y j) =ᶠ[𝓝 q]
          fun y ↦ ParametricSurface.paramTangent (euclideanParam g₂) y j := by
        filter_upwards [hfd] with y hy
        simp [ParametricSurface.paramTangent_def, hy]
      simp [ParametricSurface.paramSecondDeriv_def, htan.fderiv_eq]
    have hff2 : ParametricSurface.secondFundFormMat (euclideanParam g₁) q =
        ParametricSurface.secondFundFormMat (euclideanParam g₂) q := by
      ext i j; simp [ParametricSurface.secondFundFormMat_apply, hsd i j, hun_eq]
    have hmc : ParametricSurface.meanCurvature (euclideanParam g₁) q =
        ParametricSurface.meanCurvature (euclideanParam g₂) q := by
      simp [ParametricSurface.meanCurvature_def, ParametricSurface.weingartenMatrix_def, hff1, hff2]
    obtain ⟨hnc₂_q, hH₂_q⟩ := hg₂ q hq
    refine ⟨by rw [hnc_eq]; exact hnc₂_q, ?_⟩
    rw [hypParamMeanCurvature_def, hmc, hun_eq, heq_g hq]
    simpa only [hypParamMeanCurvature_def, hun_eq] using hH₂_q
  have hvg₁ : IsParamParabolicTranslatorOn (lateralGraphHyp u₁ hpos') v Ω :=
    hcongr_tr hgraph₁_eq hpar₁_re
  have hvg₂ : IsParamParabolicTranslatorOn (lateralGraphHyp u₂ hpos') v Ω :=
    hcongr_tr hgraph₂_eq hpar₂_re
  have hu_at_q₀ : u₁ q₀ = u₂ q₀ := by
    have h1 := congrArg (fun z : H³ ↦ (z : P₃).fst 0) (hgraph₁_eq hq₀_mem)
    have h2 := congrArg (fun z : H³ ↦ (z : P₃).fst 0) (hgraph₂_eq hq₀_mem)
    rw [lateralGraphHyp_apply u₁ hpos' hq₀_mem] at h1
    rw [lateralGraphHyp_apply u₂ hpos' hq₀_mem] at h2
    simp only [coe_mk, WithLp.toLp_fst, PiLp.toLp_apply, Matrix.cons_val_zero,
      Function.comp_apply, hψ₁0] at h1
    simp only [coe_mk, WithLp.toLp_fst, PiLp.toLp_apply, Matrix.cons_val_zero,
      Function.comp_apply, hψ₂0] at h2
    rw [h1, h2, heq]
  have horder_pt : ∀ q ∈ Ω,
      (0 < sf → u₂ q ≤ u₁ q) ∧ (sf < 0 → u₁ q ≤ u₂ q) := fun q hq ↦ by
    have h1 := (hball' (hsub' hq)).1
    have h2 := (hball' (hsub' hq)).2
    have hdiff_vec : euclideanParam φ₁ (ψ₁ q) - euclideanParam φ₂ (ψ₂ q) =
        (u₁ q - u₂ q) • EuclideanSpace.single (0 : Fin 3) 1 := by
      have hg1 : (φ₁ (ψ₁ q) : P₃) = toLp 2 (toLp 2 ![u₁ q, q 0], q 1) := hgraph₁ q (hsub₁ hq)
      have hg2 : (φ₂ (ψ₂ q) : P₃) = toLp 2 (toLp 2 ![u₂ q, q 0], q 1) := hgraph₂ q (hsub₂ hq)
      ext k; fin_cases k <;> simp [euclideanParam_def, hg1, hg2]
    have hm := hmvt (euclideanParam φ₁ (ψ₁ q)) (euclideanParam φ₂ (ψ₂ q))
      h1.2.2 h2.2.2 ⟨u₁ q - u₂ q, hdiff_vec⟩ h2.2.1 h1.2.1
    have hk1 : euclideanParam φ₁ (ψ₁ q) 0 = u₁ q := by
      have hg1 : (φ₁ (ψ₁ q) : P₃) = toLp 2 (toLp 2 ![u₁ q, q 0], q 1) := hgraph₁ q (hsub₁ hq)
      simp [euclideanParam_def, hg1]
    have hk2 : euclideanParam φ₂ (ψ₂ q) 0 = u₂ q := by
      have hg2 : (φ₂ (ψ₂ q) : P₃) = toLp 2 (toLp 2 ![u₂ q, q 0], q 1) := hgraph₂ q (hsub₂ hq)
      simp [euclideanParam_def, hg2]
    rw [hk1, hk2] at hm
    exact hm
  have hu_eq : EqOn u₁ u₂ Ω := by
    rcases lt_or_gt_of_ne (show sf ≠ 0 from by assumption) with hneg | hpos
    · exact tangency_lateralGraph hΩ_open hq₀_mem hΩ_conn hpos'
        (fun q hq ↦ hu₁_cd q (hsub₁ hq)) (fun q hq ↦ hu₂_cd q (hsub₂ hq))
        hvg₁ hvg₂ (fun q hq ↦ (horder_pt q hq).2 hneg) hu_at_q₀
    · exact (tangency_lateralGraph hΩ_open hq₀_mem hΩ_conn hpos'
        (fun q hq ↦ hu₂_cd q (hsub₂ hq)) (fun q hq ↦ hu₁_cd q (hsub₁ hq))
        hvg₂ hvg₁ (fun q hq ↦ (horder_pt q hq).1 hpos) hu_at_q₀.symm).symm
  have hcoin : ∀ q ∈ Ω, φ₁ (ψ₁ q) = φ₂ (ψ₂ q) := fun q hq ↦ by
    change (φ₁ ∘ ψ₁) q = (φ₂ ∘ ψ₂) q
    rw [← hgraph₁_eq hq, ← hgraph₂_eq hq]
    apply ext
    rw [lateralGraphHyp_apply u₁ hpos' hq, lateralGraphHyp_apply u₂ hpos' hq,
      coe_mk, coe_mk, hu_eq hq]
  let proj : H³ → ℝ² := fun z ↦ toLp 2 ![(z : P₃).fst 1, height z]
  have hproj_cont : Continuous proj := by
    have hc1 : Continuous (fun z : H³ ↦ (z : P₃).fst 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        ((WithLp.continuous_fst 2 ℝ² ℝ).comp contMDiff_coe.continuous)
    have hc2 : Continuous (height : H³ → ℝ) := by
      have h : (height : H³ → ℝ) = fun z : H³ ↦ (z : P₃).snd := funext fun z ↦ (snd_coe z).symm
      rw [h]
      exact (WithLp.continuous_snd 2 ℝ² ℝ).comp contMDiff_coe.continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun k ↦ by
        fin_cases k
        · exact hc1
        · exact hc2)
  refine open_patch_of_graph_coincide hs₁ hs₂ hproj_cont hε
    (fun q hq ↦ (hψ₁_cd q (hsub₁ hq)).continuousAt)
    (fun q hq ↦ (hψ₂_cd q (hsub₂ hq)).continuousAt)
    hψ₁0 hψ₂0 hq₀_eq rfl
    (hφ₁.continuousOn.mono fun _ h ↦ h) (hφ₂.continuousOn.mono fun _ h ↦ h)
    hleft₁ hleft₂
    (fun q hq ↦ by
      have hg1 : (φ₁ (ψ₁ q) : P₃) = toLp 2 (toLp 2 ![u₁ q, q 0], q 1) := hgraph₁ q (hsub₁ hq)
      ext k; fin_cases k
      · simp [proj, hg1]
      · simp [proj, ← snd_coe, hg1])
    (fun q hq ↦ by
      have hg2 : (φ₂ (ψ₂ q) : P₃) = toLp 2 (toLp 2 ![u₂ q, q 0], q 1) := hgraph₂ q (hsub₂ hq)
      ext k; fin_cases k
      · simp [proj, hg2]
      · simp [proj, ← snd_coe, hg2])
    hp₁ hp₂ hcoin

private def rot90Horiz : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun q := toLp 2 ![-q 1, q 0]
  invFun q := toLp 2 ![q 1, -q 0]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp ; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  norm_map' a := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (-a 1) ^ 2 + (a 0) ^ 2 = (a 0) ^ 2 + (a 1) ^ 2
    ring

private def rot90Fin3 : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun w := toLp 2 ![-w 1, w 0, w 2]
  invFun w := toLp 2 ![w 1, -w 0, w 2]
  left_inv w := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp ; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  norm_map' a := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-a 1) ^ 2 + (a 0) ^ 2 + (a 2) ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2
    ring

private lemma rot90Fin3_preserves_cross (u w : ℝ³) :
    toLp 2 (ofLp (rot90Fin3 u) ⨯₃ ofLp (rot90Fin3 w)) = rot90Fin3 (toLp 2 (ofLp u ⨯₃ ofLp w)) := by
  ext i; fin_cases i <;> simp [rot90Fin3, cross_apply] <;> ring

private lemma euclideanParam_similarity_rot90 (φ : ℝ² → H³) :
    euclideanParam (similarity 1 one_pos rot90Horiz 0 ∘ φ) = rot90Fin3 ∘ euclideanParam φ := by
  funext q; ext i
  fin_cases i <;> simp [euclideanParam_def, rot90Horiz, rot90Fin3, coe_similarity_apply]

/-- **Geometric local tangency principle for parabolic `ξ`-translators:** if two `C²` parabolic
`v`-translators `φ₁, φ₂ : ℝ² → H³` meet at `φ₁ p₁ = φ₂ p₂`, and near `φ₂ p₂` there exists a `C¹`
defining function `f : ℝ³ → ℝ` vanishing on `φ₂` near `p₂`, non-negative on `φ₁` near `p₁`, and
having nonzero derivative along the unit normal of `φ₂` at `p₂`, then `φ₁` and `φ₂` coincide on
open neighborhoods `U₁ ∋ p₁` and `U₂ ∋ p₂` (`φ₁ '' U₁ = φ₂ '' U₂`). -/
theorem tangency_parabolicTranslator_local_of_definingFun
    {φ₁ φ₂ : ℝ² → H³} {p₁ p₂ : ℝ²} {s₁ s₂ : Set ℝ²} {v : ℝ²}
    (hs₁ : IsOpen s₁) (hp₁ : p₁ ∈ s₁) (hs₂ : IsOpen s₂) (hp₂ : p₂ ∈ s₂)
    (hφ₁ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₁ s₁) (hφ₂ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₂ s₂)
    (htr₁ : IsParamParabolicTranslatorOn φ₁ v s₁) (htr₂ : IsParamParabolicTranslatorOn φ₂ v s₂)
    (heq : φ₁ p₁ = φ₂ p₂)
    {f : ℝ³ → ℝ} (hf : ContDiffAt ℝ 1 f (euclideanParam φ₂ p₂))
    (hf₂ : ∀ᶠ x in 𝓝 p₂, f (euclideanParam φ₂ x) = 0)
    (hf₁ : ∀ᶠ x in 𝓝 p₁, 0 ≤ f (euclideanParam φ₁ x))
    (hfn : fderiv ℝ f (euclideanParam φ₂ p₂)
      (ParametricSurface.unitNormal (euclideanParam φ₂) p₂) ≠ 0) :
    ∃ (U₁ : Set ℝ²) (U₂ : Set ℝ²),
      IsOpen U₁ ∧ U₁ ⊆ s₁ ∧ p₁ ∈ U₁ ∧
      IsOpen U₂ ∧ U₂ ⊆ s₂ ∧ p₂ ∈ U₂ ∧
      φ₁ '' U₁ = φ₂ '' U₂ := by
  have hnc₁ := (htr₁ p₁ hp₁).1
  have hnc₂ := (htr₂ p₂ hp₂).1
  have hrange := range_fderiv_eq_ker_of_definingFun hs₁ hp₁ hs₂ hp₂ hφ₁ hφ₂ hnc₁ hnc₂ heq hf
    hf₂ hf₁ hfn
  obtain ⟨c, hc0, hcol⟩ := normalCross_collinear_of_range_eq hnc₁ hnc₂ hrange
  by_cases h2 : ParametricSurface.normalCross (euclideanParam φ₂) p₂ 2 ≠ 0
  · have h2₁ : ParametricSurface.normalCross (euclideanParam φ₁) p₁ 2 ≠ 0 := by
      rw [hcol]; exact mul_ne_zero hc0 h2
    exact local_coincide_of_normalCross_two_ne_zero hs₁ hp₁ hs₂ hp₂ hφ₁ hφ₂ htr₁ htr₂ heq
      h2₁ h2 hf hf₂ hf₁ hfn
  · by_cases h0 : ParametricSurface.normalCross (euclideanParam φ₂) p₂ 0 ≠ 0
    · have h0₁ : ParametricSurface.normalCross (euclideanParam φ₁) p₁ 0 ≠ 0 := by
        rw [hcol]; exact mul_ne_zero hc0 h0
      exact local_coincide_of_normalCross_zero_ne_zero hs₁ hp₁ hs₂ hp₂ hφ₁ hφ₂ htr₁ htr₂ heq
        h0₁ h0 hf hf₂ hf₁ hfn
    · have h1 : ParametricSurface.normalCross (euclideanParam φ₂) p₂ 1 ≠ 0 := by
        intro h1_zero
        apply hnc₂
        ext k; fin_cases k
        · exact not_ne_iff.mp h0
        · exact h1_zero
        · exact not_ne_iff.mp h2
      let Φ := similarity 1 one_pos rot90Horiz 0
      let φ₁' := Φ ∘ φ₁
      let φ₂' := Φ ∘ φ₂
      have hΦ_cd : ContMDiff J₃ J₃ 2 (Φ : H³ → H³) := by
        rw [← Φ.coe_toDiffeomorph]; exact Φ.toDiffeomorph.contMDiff.of_le (by simp)
      have hφ₁' : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₁' s₁ := hΦ_cd.comp_contMDiffOn hφ₁
      have hφ₂' : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 φ₂' s₂ := hΦ_cd.comp_contMDiffOn hφ₂
      have htr_rot : ∀ {φ : ℝ² → H³} {s : Set ℝ²}, IsParamParabolicTranslatorOn φ v s →
          IsParamParabolicTranslatorOn (Φ ∘ φ) (rot90Horiz v) s := by
        intro φ s htr q hq
        obtain ⟨hnc_q, hH_q⟩ := htr q hq
        have heu : euclideanParam (Φ ∘ φ) = rot90Fin3 ∘ euclideanParam φ :=
          euclideanParam_similarity_rot90 φ
        rw [heu, ParametricSurface.normalCross_comp_isometry rot90Fin3 rot90Fin3_preserves_cross,
          hypParamMeanCurvature_def, heu,
          ParametricSurface.meanCurvature_comp_isometry rot90Fin3 rot90Fin3_preserves_cross,
          ParametricSurface.unitNormal_comp_isometry rot90Fin3 rot90Fin3_preserves_cross]
        refine ⟨(map_ne_zero_iff rot90Fin3 rot90Fin3.injective).mpr hnc_q, ?_⟩
        have hht : height ((Φ ∘ φ) q) = height (φ q) := by simp [Φ]
        have hun2 : rot90Fin3 (ParametricSurface.unitNormal (euclideanParam φ) q) 2 =
            ParametricSurface.unitNormal (euclideanParam φ) q 2 := rfl
        have hdot :
            rot90Fin3 (ParametricSurface.unitNormal (euclideanParam φ) q) 0 * rot90Horiz v 0 +
              rot90Fin3 (ParametricSurface.unitNormal (euclideanParam φ) q) 1 * rot90Horiz v 1 =
            ParametricSurface.unitNormal (euclideanParam φ) q 0 * v 0 +
              ParametricSurface.unitNormal (euclideanParam φ) q 1 * v 1 := by
          simp [rot90Fin3, rot90Horiz]; ring
        rw [hht, hun2, hdot]
        simpa [hypParamMeanCurvature_def] using hH_q
      have htr₁' := htr_rot htr₁
      have htr₂' := htr_rot htr₂
      have h0₂' : ParametricSurface.normalCross (euclideanParam φ₂') p₂ 0 ≠ 0 := by
        rw [euclideanParam_similarity_rot90,
          ParametricSurface.normalCross_comp_isometry rot90Fin3 rot90Fin3_preserves_cross]
        simp [rot90Fin3, h1]
      have h0₁' : ParametricSurface.normalCross (euclideanParam φ₁') p₁ 0 ≠ 0 := by
        rw [euclideanParam_similarity_rot90,
          ParametricSurface.normalCross_comp_isometry rot90Fin3 rot90Fin3_preserves_cross, hcol]
        simp [rot90Fin3, hc0, h1]
      let f' : ℝ³ → ℝ := f ∘ rot90Fin3.symm
      have hy : rot90Fin3.symm (euclideanParam φ₂' p₂) = euclideanParam φ₂ p₂ := by
        change rot90Fin3.symm (euclideanParam (Φ ∘ φ₂) p₂) = euclideanParam φ₂ p₂
        rw [euclideanParam_similarity_rot90, Function.comp_apply, rot90Fin3.symm_apply_apply]
      have hf' : ContDiffAt ℝ 1 f' (euclideanParam φ₂' p₂) :=
        ContDiffAt.comp (euclideanParam φ₂' p₂) (by rw [hy]; exact hf)
          (rot90Fin3.symm.toContinuousLinearEquiv.contDiff.contDiffAt (n := 1))
      have hf₂' : ∀ᶠ x in 𝓝 p₂, f' (euclideanParam φ₂' x) = 0 := by
        filter_upwards [hf₂] with x hx
        change f (rot90Fin3.symm (euclideanParam (Φ ∘ φ₂) x)) = 0
        rw [euclideanParam_similarity_rot90, Function.comp_apply, rot90Fin3.symm_apply_apply]
        exact hx
      have hf₁' : ∀ᶠ x in 𝓝 p₁, 0 ≤ f' (euclideanParam φ₁' x) := by
        filter_upwards [hf₁] with x hx
        change 0 ≤ f (rot90Fin3.symm (euclideanParam (Φ ∘ φ₁) x))
        rw [euclideanParam_similarity_rot90, Function.comp_apply, rot90Fin3.symm_apply_apply]
        exact hx
      have hfn' : fderiv ℝ f' (euclideanParam φ₂' p₂)
          (ParametricSurface.unitNormal (euclideanParam φ₂') p₂) ≠ 0 := by
        have heq_f : f' = f ∘ rot90Fin3.symm.toContinuousLinearEquiv := rfl
        have hy' : (rot90Fin3.symm.toContinuousLinearEquiv : ℝ³ → ℝ³) (euclideanParam φ₂' p₂) =
            euclideanParam φ₂ p₂ := hy
        rw [heq_f, fderiv_comp _ (by rw [hy']; exact hf.differentiableAt (by norm_num))
          rot90Fin3.symm.toContinuousLinearEquiv.differentiableAt,
          rot90Fin3.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv]
        change (fderiv ℝ f (rot90Fin3.symm (euclideanParam φ₂' p₂)))
          (rot90Fin3.symm (ParametricSurface.unitNormal (euclideanParam φ₂') p₂)) ≠ 0
        rw [hy, euclideanParam_similarity_rot90,
          ParametricSurface.unitNormal_comp_isometry rot90Fin3 rot90Fin3_preserves_cross,
          rot90Fin3.symm_apply_apply]
        exact hfn
      obtain ⟨U₁, U₂, hU₁o, hU₁s, hp₁U, hU₂o, hU₂s, hp₂U, him⟩ :=
        local_coincide_of_normalCross_zero_ne_zero hs₁ hp₁ hs₂ hp₂ hφ₁' hφ₂' htr₁' htr₂'
          (by simp [φ₁', φ₂', heq]) h0₁' h0₂' hf' hf₂' hf₁' hfn'
      refine ⟨U₁, U₂, hU₁o, hU₁s, hp₁U, hU₂o, hU₂s, hp₂U, ?_⟩
      ext z
      have hz := congrArg (fun S : Set H³ ↦ Φ z ∈ S) him
      simp only [Set.mem_image, φ₁', φ₂', Function.comp_apply, EquivLike.apply_eq_iff_eq] at hz
      exact iff_of_eq hz

private lemma unitNormal_ne_zero_of_normalCross_ne_zero_chart
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    (hdim : Module.finrank ℝ E_M = 2)
    {φ : M → H³} (himm : IsIsometricImmersion I_M J₃ 2 φ) (m : M) :
    ∃ (u : ℝ² → M) (s : Set ℝ²),
      IsOpen s ∧ (0 : ℝ²) ∈ s ∧ u 0 = m ∧
      ContMDiffOn 𝓘(ℝ, ℝ²) I_M 2 u s ∧
      (∀ q ∈ s, ParametricSurface.normalCross (euclideanParam (φ ∘ u)) q ≠ 0) ∧
      (∀ U : Set ℝ², IsOpen U → (0 : ℝ²) ∈ U → ∃ W : Set M, IsOpen W ∧ m ∈ W ∧ W ⊆ u '' U) := by
  let e : ℝ² ≃L[ℝ] E_M :=
    (LinearEquiv.ofFinrankEq ℝ² E_M
      (by rw [finrank_euclideanSpace_fin, hdim])).toContinuousLinearEquiv
  let ch := extChartAt I_M m
  let u : ℝ² → M := fun q ↦ ch.symm (ch m + e q)
  have hu0 : u 0 = m := by simp [u, ch, e]
  have hmem_t : ch m + e 0 ∈ ch.target := by simp [ch, e]
  have hcont_aff : Continuous (fun q : ℝ² ↦ ch m + e q) :=
    continuous_const.add e.continuous
  have hpre : (fun q : ℝ² ↦ ch m + e q) ⁻¹' ch.target ∈ 𝓝 (0 : ℝ²) :=
    hcont_aff.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := I_M) m).mem_nhds hmem_t)
  have hu_cd_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), ContMDiffAt 𝓘(ℝ, ℝ²) I_M 2 u q := by
    filter_upwards [hpre] with q hq
    have hsymm : ContMDiffAt 𝓘(ℝ, E_M) I_M 2 ch.symm (ch m + e q) :=
      (contMDiffWithinAt_extChartAt_symm_target (I := I_M) (n := 2) m hq).contMDiffAt
        ((isOpen_extChartAt_target (I := I_M) m).mem_nhds hq)
    exact hsymm.comp q ((contDiff_const.add e.contDiff).contMDiff.contMDiffAt)
  have hinj_u0 : Injective (mfderiv 𝓘(ℝ, ℝ²) I_M u 0) := by
    have hcomp_id : ch ∘ u =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ ch m + e q := by
      filter_upwards [hpre] with q hq
      exact ch.right_inv hq
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u 0 :=
      hu_cd_ev.self_of_nhds.mdifferentiableAt (by norm_num)
    have hch_md : MDifferentiableAt I_M 𝓘(ℝ, E_M) ch (u 0) := by
      rw [hu0]; exact mdifferentiableAt_extChartAt (I := I_M) (mem_chart_source H_M m)
    have hderiv_eq : fderiv ℝ (ch ∘ u) 0 = e.toContinuousLinearMap := by
      rw [hcomp_id.fderiv_eq]
      exact (e.toContinuousLinearMap.hasFDerivAt.const_add (ch m)).fderiv
    intro v₁ v₂ hv
    have h1 := congrArg (mfderiv I_M 𝓘(ℝ, E_M) ch (u 0)) hv
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp 0 hch_md hu_md, mfderiv_eq_fderiv, hderiv_eq] at h1
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ²)).injective
      (e.injective ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((ch ∘ u) 0)).symm.injective h1))
  have hnc_ev : ∀ᶠ q in 𝓝 (0 : ℝ²),
      q ∈ (fun q : ℝ² ↦ ch m + e q) ⁻¹' ch.target ∧
      ContMDiffAt 𝓘(ℝ, ℝ²) I_M 2 u q ∧
      ParametricSurface.normalCross (euclideanParam (φ ∘ u)) q ≠ 0 := by
    have hφu_cd_0 : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 (φ ∘ u) 0 :=
      (himm.contMDiff (u 0)).comp 0 hu_cd_ev.self_of_nhds
    have hσ_cd_0 : ContDiffAt ℝ 2 (euclideanParam (φ ∘ u)) 0 := contDiffAt_euclideanParam hφu_cd_0
    have hnc0 : ParametricSurface.normalCross (euclideanParam (φ ∘ u)) 0 ≠ 0 := by
      refine (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
        (euclideanParam (φ ∘ u)) 0).mp ?_
      have hφu_md := hφu_cd_0.mdifferentiableAt (by norm_num)
      have hφ_md : MDifferentiableAt I_M J₃ φ (u 0) :=
        (himm.contMDiff (u 0)).mdifferentiableAt (by norm_num)
      have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u 0 :=
        hu_cd_ev.self_of_nhds.mdifferentiableAt (by norm_num)
      have hcomp_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) (0 : ℝ²)) := fun w₁ w₂ hw ↦ by
        rw [mfderiv_comp (0 : ℝ²) hφ_md hu_md, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply] at hw
        exact hinj_u0 (himm.mfderiv_injective (u 0) hw)
      intro v₁ v₂ hv
      rw [← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₁,
        ← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₂] at hv
      exact hcomp_inj ((tangentSpaceCastModel J₃ ((φ ∘ u) 0)).injective
        (hypModelToFin3.injective hv))
    have hnc_cont : ContinuousAt (ParametricSurface.normalCross (euclideanParam (φ ∘ u))) 0 := by
      have hfd_cont : ContinuousAt (fderiv ℝ (euclideanParam (φ ∘ u))) 0 :=
        ((hσ_cd_0.fderiv_right (m := 1) le_rfl).continuousAt)
      have ht0 (i : Fin 3) : ContinuousAt
          (fun q ↦ ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 0 i) 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt.comp
          (hfd_cont.clm_apply continuousAt_const)
      have ht1 (i : Fin 3) : ContinuousAt
          (fun q ↦ ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 1 i) 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt.comp
          (hfd_cont.clm_apply continuousAt_const)
      have hcross : ContinuousAt
          (fun q ↦ ofLp (ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 0) ⨯₃
            ofLp (ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 1)) 0 :=
        continuousAt_pi.mpr fun k ↦ by
          fin_cases k <;> simp only [cross_apply, Fin.isValue] <;>
            exact ((ht0 _).mul (ht1 _)).sub ((ht0 _).mul (ht1 _))
      have hfn : ParametricSurface.normalCross (euclideanParam (φ ∘ u)) =
          fun q ↦ toLp 2 (ofLp (ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 0) ⨯₃
            ofLp (ParametricSurface.paramTangent (euclideanParam (φ ∘ u)) q 1)) :=
        funext fun q ↦ ParametricSurface.normalCross_def _ q
      rw [hfn]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp hcross
    exact Filter.inter_mem hpre (Filter.inter_mem hu_cd_ev (hnc_cont.eventually_ne hnc0))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnc_ev
  refine ⟨u, ball 0 r, isOpen_ball, mem_ball_self hr, hu0,
    fun q hq ↦ (hball hq).2.1.contMDiffWithinAt, fun q hq ↦ (hball hq).2.2, ?_⟩
  intro U hUo h0U
  refine ⟨ch.source ∩ ch ⁻¹' ((fun p : E_M ↦ e.symm (p - ch m)) ⁻¹' U),
    (continuousOn_extChartAt (I := I_M) m).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I_M) m)
      (hUo.preimage (e.symm.continuous.comp (continuous_id.sub continuous_const))),
    ⟨mem_extChartAt_source (I := I_M) m, by simpa using h0U⟩, ?_⟩
  intro m' hm'
  refine ⟨e.symm (ch m' - ch m), hm'.2, ?_⟩
  simp only [u, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  exact ch.left_inv hm'.1

/-- **Geometric global tangency principle for proper parabolic `ξ`-translators:** if `φ₁ : M₁ → H³`
and `φ₂ : M₂ → H³` are proper parabolic `v`-translators on connected boundaryless 2-manifolds that
meet at `φ₁ m₁ = φ₂ m₂`, and `φ₁` avoids an open region `U ⊆ H³` locally cut out by `{f < 0}`
around every point of `φ₂`, then `Set.range φ₁ = Set.range φ₂`. -/
theorem tangency_parabolicTranslator_global_of_proper
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [T2Space M₁] [ConnectedSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [T2Space M₂] [ConnectedSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (hdim₁ : Module.finrank ℝ E₁ = 2) (hdim₂ : Module.finrank ℝ E₂ = 2)
    {φ₁ : M₁ → H³} {φ₂ : M₂ → H³} {v : ℝ²}
    (htr₁ : IsParabolicTranslator I₁ φ₁ v) (htr₂ : IsParabolicTranslator I₂ φ₂ v)
    (hprop₁ : IsProperMap φ₁) (hprop₂ : IsProperMap φ₂)
    {m₁ : M₁} {m₂ : M₂} (heq : φ₁ m₁ = φ₂ m₂)
    {U : Set H³} (hU_open : IsOpen U) (hdisj : Disjoint (Set.range φ₁) U)
    (hloc : ∀ y : M₂, ∃ (f : ℝ³ → ℝ) (r : ℝ), 0 < r ∧
      ContDiffAt ℝ 1 f (hypModelToFin3 (φ₂ y : P₃)) ∧
      f (hypModelToFin3 (φ₂ y : P₃)) = 0 ∧
      fderiv ℝ f (hypModelToFin3 (φ₂ y : P₃)) ≠ 0 ∧
      (∀ᶠ y' in 𝓝 y, f (hypModelToFin3 (φ₂ y' : P₃)) = 0) ∧
      (∀ q : H³, dist (q : P₃) (φ₂ y : P₃) < r → f (hypModelToFin3 (q : P₃)) < 0 → q ∈ U)) :
    Set.range φ₁ = Set.range φ₂ := by
  have hlocal_pair : ∀ (x : M₁) (y : M₂), φ₁ x = φ₂ y →
      (∃ W₁ : Set M₁, IsOpen W₁ ∧ x ∈ W₁ ∧ φ₁ '' W₁ ⊆ Set.range φ₂) ∧
      (∃ W₂ : Set M₂, IsOpen W₂ ∧ y ∈ W₂ ∧ φ₂ '' W₂ ⊆ Set.range φ₁) := by
    intro x y hxy
    obtain ⟨u₁, s₁, hs₁, hp₁, hu₁0, hu₁_cd, hnc₁, hopen₁⟩ :=
      unitNormal_ne_zero_of_normalCross_ne_zero_chart hdim₁ htr₁.1 x
    obtain ⟨u₂, s₂, hs₂, hp₂, hu₂0, hu₂_cd, hnc₂, hopen₂⟩ :=
      unitNormal_ne_zero_of_normalCross_ne_zero_chart hdim₂ htr₂.1 y
    have hφu₁ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 (φ₁ ∘ u₁) s₁ :=
      (htr₁.1.contMDiff.of_le le_rfl).comp_contMDiffOn hu₁_cd
    have hφu₂ : ContMDiffOn 𝓘(ℝ, ℝ²) J₃ 2 (φ₂ ∘ u₂) s₂ :=
      (htr₂.1.contMDiff.of_le le_rfl).comp_contMDiffOn hu₂_cd
    have htr_u₁ : IsParamParabolicTranslatorOn (φ₁ ∘ u₁) v s₁ :=
      isParamParabolicTranslatorOn_of_isParabolicTranslator hdim₁ htr₁
        (fun q hq ↦ (hu₁_cd q hq).contMDiffAt (hs₁.mem_nhds hq)) hnc₁
    have htr_u₂ : IsParamParabolicTranslatorOn (φ₂ ∘ u₂) v s₂ :=
      isParamParabolicTranslatorOn_of_isParabolicTranslator hdim₂ htr₂
        (fun q hq ↦ (hu₂_cd q hq).contMDiffAt (hs₂.mem_nhds hq)) hnc₂
    obtain ⟨f, rf, hrf, hf_cd, hf_zero, hfd_ne, hf_ev₂, hf_inU⟩ := hloc y
    have hy₀ : euclideanParam (φ₂ ∘ u₂) 0 = hypModelToFin3 (φ₂ y : P₃) := by
      simp [euclideanParam_def, hu₂0]
    have hf_cd' : ContDiffAt ℝ 1 f (euclideanParam (φ₂ ∘ u₂) 0) := by rwa [hy₀]
    have hf₂' : ∀ᶠ q in 𝓝 (0 : ℝ²), f (euclideanParam (φ₂ ∘ u₂) q) = 0 :=
      (hu₂_cd.continuousOn.continuousAt (hs₂.mem_nhds hp₂)).tendsto.eventually
        (by rw [hu₂0]; exact hf_ev₂)
    have hf₁' : ∀ᶠ q in 𝓝 (0 : ℝ²), 0 ≤ f (euclideanParam (φ₁ ∘ u₁) q) := by
      have hcont : ContinuousAt (fun q : ℝ² ↦ (φ₁ (u₁ q) : P₃)) 0 :=
        contMDiff_coe.continuous.continuousAt.comp
          (htr₁.1.contMDiff.continuous.continuousAt.comp
            (hu₁_cd.continuousOn.continuousAt (hs₁.mem_nhds hp₁)))
      have h0 : (φ₁ (u₁ 0) : P₃) = (φ₂ y : P₃) := by simp [hu₁0, hxy]
      have hball : ∀ᶠ q in 𝓝 (0 : ℝ²), dist (φ₁ (u₁ q) : P₃) (φ₂ y : P₃) < rf :=
        hcont.tendsto.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ hrf)
      filter_upwards [hball] with q hq
      by_contra hlt
      push Not at hlt
      exact (Set.disjoint_left.mp (hdisj.closure_left hU_open)
        (subset_closure (Set.mem_range_self (u₁ q)))) (hf_inU (φ₁ (u₁ q)) hq hlt)
    have hfn' : fderiv ℝ f (euclideanParam (φ₂ ∘ u₂) 0)
        (ParametricSurface.unitNormal (euclideanParam (φ₂ ∘ u₂)) 0) ≠ 0 := by
      intro h0
      apply hfd_ne
      rw [← hy₀]
      let N₂ := ParametricSurface.unitNormal (euclideanParam (φ₂ ∘ u₂)) 0
      let R := LinearMap.range (fderiv ℝ (euclideanParam (φ₂ ∘ u₂)) 0).toLinearMap
      have hN₂_orth : N₂ ∈ Rᗮ :=
        ParametricSurface.unitNormal_mem_orthogonal_range_fderiv (euclideanParam (φ₂ ∘ u₂)) 0
      have hnc₂0 := hnc₂ 0 hp₂
      have hN₂_norm : ‖N₂‖ = 1 := ParametricSurface.norm_unitNormal_of_ne_zero hnc₂0
      have hdim_orth : Module.finrank ℝ (Rᗮ) = 1 := by
        have hinj₂ := (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
          (euclideanParam (φ₂ ∘ u₂)) 0).mpr hnc₂0
        have hdimR : Module.finrank ℝ R = 2 := by
          rw [LinearMap.finrank_range_of_inj hinj₂, finrank_euclideanSpace_fin]
        have hadd := R.finrank_add_finrank_orthogonal
        rw [hdimR, finrank_euclideanSpace_fin] at hadd
        omega
      have hσ₂ : ContDiffAt ℝ 2 (euclideanParam (φ₂ ∘ u₂)) 0 :=
        contDiffAt_euclideanParam_of_on hs₂ hp₂ hφu₂
      have hfd₂_zero : fderiv ℝ (f ∘ euclideanParam (φ₂ ∘ u₂)) 0 = 0 := by
        have hev : f ∘ euclideanParam (φ₂ ∘ u₂) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := hf₂'
        rw [hev.fderiv_eq, fderiv_const_apply]
      have hcomp₂ : fderiv ℝ (f ∘ euclideanParam (φ₂ ∘ u₂)) 0 =
          (fderiv ℝ f (euclideanParam (φ₂ ∘ u₂) 0)).comp
            (fderiv ℝ (euclideanParam (φ₂ ∘ u₂)) 0) :=
        fderiv_comp 0 (by rw [hy₀]; exact hf_cd.differentiableAt (by norm_num))
          (hσ₂.differentiableAt (by norm_num))
      ext w
      have hw_dec : w = R.starProjection w + Rᗮ.starProjection w :=
        congrArg (· w) (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := R))
      obtain ⟨z, hz⟩ := R.starProjection_apply_mem w
      have hproj : Rᗮ.starProjection w = inner ℝ (Rᗮ.starProjection w) N₂ • N₂ :=
        TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth hN₂_orth hN₂_norm
          (Rᗮ.starProjection_apply_mem w)
      have hz0 : fderiv ℝ f (euclideanParam (φ₂ ∘ u₂) 0) (R.starProjection w) = 0 := by
        rw [← hz]
        have hh := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L z) hfd₂_zero
        simpa [hcomp₂] using hh
      rw [hw_dec, map_add, hz0, zero_add, hproj, map_smul, smul_eq_mul, h0, mul_zero]; rfl
    obtain ⟨U₁, U₂, hU₁o, _, hp₁U, hU₂o, _, hp₂U, him⟩ :=
      tangency_parabolicTranslator_local_of_definingFun hs₁ hp₁ hs₂ hp₂ hφu₁ hφu₂ htr_u₁ htr_u₂
        (by simp [hu₁0, hu₂0, hxy]) hf_cd' hf₂' hf₁' hfn'
    obtain ⟨W₁, hW₁o, hxW₁, hW₁sub⟩ := hopen₁ U₁ hU₁o hp₁U
    obtain ⟨W₂, hW₂o, hyW₂, hW₂sub⟩ := hopen₂ U₂ hU₂o hp₂U
    refine ⟨⟨W₁, hW₁o, hxW₁, ?_⟩, ⟨W₂, hW₂o, hyW₂, ?_⟩⟩
    · calc
        φ₁ '' W₁ ⊆ φ₁ '' (u₁ '' U₁) := Set.image_mono hW₁sub
        _ = (φ₁ ∘ u₁) '' U₁ := (Set.image_comp φ₁ u₁ U₁).symm
        _ = (φ₂ ∘ u₂) '' U₂ := him
        _ = φ₂ '' (u₂ '' U₂) := Set.image_comp φ₂ u₂ U₂
        _ ⊆ Set.range φ₂ := Set.image_subset_range _ _
    · calc
        φ₂ '' W₂ ⊆ φ₂ '' (u₂ '' U₂) := Set.image_mono hW₂sub
        _ = (φ₂ ∘ u₂) '' U₂ := (Set.image_comp φ₂ u₂ U₂).symm
        _ = (φ₁ ∘ u₁) '' U₁ := him.symm
        _ = φ₁ '' (u₁ '' U₁) := Set.image_comp φ₁ u₁ U₁
        _ ⊆ Set.range φ₁ := Set.image_subset_range _ _
  have hsub₁₂ : Set.range φ₁ ⊆ Set.range φ₂ := by
    let S₁ : Set M₁ := φ₁ ⁻¹' Set.range φ₂
    have hS₁_ne : S₁.Nonempty := ⟨m₁, m₂, heq.symm⟩
    have hS₁_open : IsOpen S₁ := by
      refine isOpen_iff_mem_nhds.mpr fun x ⟨y, hy⟩ ↦ ?_
      obtain ⟨⟨W₁, hW₁o, hxW₁, hW₁sub⟩, _⟩ := hlocal_pair x y hy.symm
      exact Filter.mem_of_superset (hW₁o.mem_nhds hxW₁) fun x' hx' ↦ hW₁sub ⟨x', hx', rfl⟩
    have hS₁_closed : IsClosed S₁ := hprop₂.isClosed_range.preimage htr₁.1.contMDiff.continuous
    have hS₁_univ : S₁ = Set.univ := IsClopen.eq_univ ⟨hS₁_closed, hS₁_open⟩ hS₁_ne
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ S₁ := by rw [hS₁_univ]; trivial
    exact hx
  have hsub₂₁ : Set.range φ₂ ⊆ Set.range φ₁ := by
    let S₂ : Set M₂ := φ₂ ⁻¹' Set.range φ₁
    have hS₂_ne : S₂.Nonempty := ⟨m₂, m₁, heq⟩
    have hS₂_open : IsOpen S₂ := by
      refine isOpen_iff_mem_nhds.mpr fun y ⟨x, hx⟩ ↦ ?_
      obtain ⟨_, ⟨W₂, hW₂o, hyW₂, hW₂sub⟩⟩ := hlocal_pair x y hx
      exact Filter.mem_of_superset (hW₂o.mem_nhds hyW₂) fun y' hy' ↦ hW₂sub ⟨y', hy', rfl⟩
    have hS₂_closed : IsClosed S₂ := hprop₁.isClosed_range.preimage htr₂.1.contMDiff.continuous
    have hS₂_univ : S₂ = Set.univ := IsClopen.eq_univ ⟨hS₂_closed, hS₂_open⟩ hS₂_ne
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ S₂ := by rw [hS₂_univ]; trivial
    exact hy
  exact Set.Subset.antisymm hsub₁₂ hsub₂₁

end GeometricTangency

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma verticalPlane_height_pos (q : ℝ²) : 0 < Real.exp (q 1) := Real.exp_pos _

/-- **Positive witness:** every vertical plane `x = x₀` parametrized by `(y, t) ↦ (x₀, y, e^t)`
is a parabolic `ξ`-translator for `ξ = ∂_y` (`v = (0, 1)`), since `H = 0` and `(N^e)_1 = 0`. -/
theorem verticalPlane_isParamParabolicTranslatorOn_witness (x₀ : ℝ) :
    IsParamParabolicTranslatorOn
      (fun q : ℝ² ↦ mk (toLp 2 (toLp 2 ![x₀, q 0], Real.exp (q 1)))
        (by simpa using verticalPlane_height_pos q))
      (toLp 2 ![0, 1]) univ := by
  intro p _
  obtain ⟨hnc, hH⟩ := verticalPlane_hypParamMeanCurvature x₀ p
  refine ⟨hnc, ?_⟩
  rw [hH]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  let σ_hyp : ℝ² → H³ := fun q ↦
    mk (toLp 2 (toLp 2 ![x₀, q 0], Real.exp (q 1))) (by simpa using verticalPlane_height_pos q)
  have heu : euclideanParam σ_hyp = fun q ↦ x₀ • e0 + P0 q • e1 + Real.exp (P1 q) • e2 := by
    funext q; ext k; fin_cases k <;> simp [euclideanParam_def, σ_hyp, P0, P1, e0, e1, e2]
  have htan (i : Fin 2) :
      ParametricSurface.paramTangent (euclideanParam σ_hyp) p i =
        if i = 0 then e1 else Real.exp (p 1) • e2 := by
    have h0 := (hasFDerivAt_const (x₀ • e0) p).add ((P0.hasFDerivAt (x := p)).smul_const e1)
    have h1 := ((Real.hasDerivAt_exp (P1 p)).comp_hasFDerivAt p
      (P1.hasFDerivAt (x := p))).smul_const e2
    have hsum : HasFDerivAt (fun y ↦ x₀ • e0 + P0 y • e1 + Real.exp (P1 y) • e2)
        ((0 + P0.smulRight e1) + (Real.exp (P1 p) • P1).smulRight e2) p :=
      h0.fun_add h1
    rw [ParametricSurface.paramTangent_def, heu, hsum.fderiv]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e1, e2]
  have hnc_eq : ParametricSurface.normalCross (euclideanParam σ_hyp) p = Real.exp (p 1) • e0 := by
    rw [ParametricSurface.normalCross_def, htan 0, htan 1]
    ext k; fin_cases k <;> simp [cross_apply, e0, e1, e2]
  have hun : ParametricSurface.unitNormal (euclideanParam σ_hyp) p = e0 := by
    rw [ParametricSurface.unitNormal_def, hnc_eq, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    rw [he0_norm, mul_one, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  change (0 : ℝ) = (ParametricSurface.unitNormal (euclideanParam σ_hyp) p 0 * 0 +
      ParametricSurface.unitNormal (euclideanParam σ_hyp) p 1 * 1) / height (σ_hyp p)
  rw [hun]
  simp [e0]

/-- **Sharpness witness:** no horosphere `z = z₀` (`z₀ > 0`) is a parabolic `ξ`-translator for
any horizontal field `ξ = a ∂_x + b ∂_y`, because `H = 1` whereas `N^e = (0, 0, 1)` is
orthogonal to `ξ`. -/
theorem horosphere_not_isParamParabolicTranslatorOn_witness {z₀ : ℝ} (hz₀ : 0 < z₀) (v : ℝ²) :
    ¬ IsParamParabolicTranslatorOn
        (fun q : ℝ² ↦ mk (toLp 2 (q, z₀)) (by simpa using hz₀)) v univ := by
  intro h
  obtain ⟨_, hH⟩ := h 0 (mem_univ 0)
  obtain ⟨_, h1⟩ := horosphere_hypParamMeanCurvature hz₀ 0
  rw [h1] at hH
  let σ_hyp : ℝ² → H³ := fun q ↦ mk (toLp 2 (q, z₀)) (by simpa using hz₀)
  have heu : euclideanParam σ_hyp =
      fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0] + EuclideanSpace.single (2 : Fin 3) z₀ := by
    funext q; ext k; fin_cases k <;> simp [euclideanParam_def, σ_hyp, EuclideanSpace.single]
  have hnc0 :
      ParametricSurface.normalCross (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) 0 =
        EuclideanSpace.single (2 : Fin 3) 1 := by
    let L : ℝ² →L[ℝ] ℝ³ :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1)
    have hL : (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) = (L : ℝ² → ℝ³) := by
      funext q; ext k; fin_cases k <;> simp [L]
    have ht0 : ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) 0 0 =
        EuclideanSpace.single 0 1 := by
      rw [ParametricSurface.paramTangent_def, hL, L.hasFDerivAt.fderiv]
      ext k; fin_cases k <;> simp [L]
    have ht1 : ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) 0 1 =
        EuclideanSpace.single 1 1 := by
      rw [ParametricSurface.paramTangent_def, hL, L.hasFDerivAt.fderiv]
      ext k; fin_cases k <;> simp [L]
    rw [ParametricSurface.normalCross_def, ht0, ht1]
    ext k; fin_cases k <;> simp [cross_apply]
  have hnc : ParametricSurface.normalCross (euclideanParam σ_hyp) 0 =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [heu, ParametricSurface.normalCross_add_const, hnc0]
  have hun : ParametricSurface.unitNormal (euclideanParam σ_hyp) 0 =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [ParametricSurface.unitNormal_def, hnc]
    simp [EuclideanSpace.single]
  change (1 : ℝ) = (ParametricSurface.unitNormal (euclideanParam σ_hyp) 0 0 * v 0 +
      ParametricSurface.unitNormal (euclideanParam σ_hyp) 0 1 * v 1) / height (σ_hyp 0) at hH
  rw [hun] at hH
  simp at hH

end Witnesses

end TauCeti.UpperHalfSpace
