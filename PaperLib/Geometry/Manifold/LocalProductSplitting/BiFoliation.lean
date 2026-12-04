/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Bi-Foliation Local Product Charts

Around every point `p` of a finite-dimensional boundaryless smooth manifold `M` equipped with two
complementary `C^∞` involutive distributions `D₁` and `D₂`, there exist open connected coordinate
balls `V₁ ⊆ W₁`, `V₂ ⊆ W₂` in subspaces of dimensions `k₁`, `k₂`, an open neighborhood `U` of `p`,
and a `C^∞` diffeomorphism `Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂)` sending `p` to
`(0, 0)` that simultaneously flattens `D₁` onto `W₁ × {0}` (`LinearMap.ker (LinearMap.snd ℝ W₁ W₂)`)
and `D₂` onto `{0} × W₂` (`LinearMap.ker (LinearMap.fst ℝ W₁ W₂)`). Consequently every horizontal
slice `q₁ ↦ (Φ.symm (q₁, q₂)).1` is an integral manifold of `D₁` and every vertical slice
`q₂ ↦ (Φ.symm (q₁, q₂)).1` is an integral manifold of `D₂`.

## Main declarations

* `TauCeti.IsInvolutiveDistribution.exists_biFoliationChart`: the **bi-foliation local product
  chart theorem**, producing local product coordinates flattening a complementary pair of smooth
  involutive distributions together with their integral slices.
* `DifferentialGeometry.parabolicDist₁` (`parabolicDist₁_def`, `parabolicDist₁_apply`),
  `DifferentialGeometry.parabolicDist₂` (`parabolicDist₂_def`, `parabolicDist₂_apply`): a
  non-constant parabolic rank-`(1, 1)` pair of complementary smooth involutive distributions on
  `EuclideanSpace ℝ (Fin 2)`.
* `DifferentialGeometry.biFoliation_parabolic_euclidean_fin_two_witness`: verification of all
  hypotheses and conclusions of `TauCeti.IsInvolutiveDistribution.exists_biFoliationChart` for
  `parabolicDist₁` and `parabolicDist₂` at `0`.

## Source correspondence

* Textbook reference: J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218
  (2013), Chapter 19 (Frobenius charts for complementary involutive distributions).
-/

public section

noncomputable section

open Filter Metric Set Function Module TopologicalSpace VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace TauCeti.IsInvolutiveDistribution

section Helpers

private theorem ker_snd_comp_prodEquiv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W : Submodule ℝ E} (hKW : IsCompl K W) :
    let A : (K × W) ≃L[ℝ] E := (Submodule.prodEquivOfIsCompl K W hKW).toContinuousLinearEquiv
    LinearMap.ker ((ContinuousLinearMap.snd ℝ K W).comp
      (A.symm : E →L[ℝ] K × W) : E →ₗ[ℝ] W) = K := by
  intro A
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
  exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K W hKW (x := v)

private theorem finrank_compl_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W : Submodule ℝ E} (hKW : IsCompl K W) {k k' : ℕ}
    (hK : Module.finrank ℝ K = k) (hsum : k + k' = Module.finrank ℝ E) :
    Module.finrank ℝ W = k' := by
  have h := Submodule.finrank_add_eq_of_isCompl hKW
  rw [hK] at h
  omega

private theorem isConnected_opens_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℝ} (hr : 0 < r) :
    IsConnected ((⟨Metric.ball (0 : W) r, Metric.isOpen_ball⟩ : Opens W) : Set W) :=
  ((convex_ball (0 : W) r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩).isConnected

end Helpers

section BiFoliation

open TauCeti.Manifold

private theorem mfderiv_proj_sub_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {φ : PartialEquiv M E} {K W : Submodule ℝ E} (hKW : IsCompl K W)
    (hφ_open : IsOpen φ.source) (hφ_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source)
    (hφ_flat : ∀ z ∈ φ.source, (D z).map (mfderiv I 𝓘(ℝ, E) φ z).toLinearMap = K)
    (hφ_inj : ∀ z ∈ φ.source, Injective (mfderiv I 𝓘(ℝ, E) φ z))
    (p : M) {z : M} (hz : z ∈ φ.source) (v : TangentSpace I z) :
    let π : E →L[ℝ] W := (ContinuousLinearMap.snd ℝ K W).comp
      ((Submodule.prodEquivOfIsCompl K W hKW).toContinuousLinearEquiv.symm : E →L[ℝ] K × W)
    mfderiv I 𝓘(ℝ, W) (fun x ↦ π (φ x - φ p)) z v = 0 ↔ v ∈ D z := by
  intro π
  have hker : LinearMap.ker (π : E →ₗ[ℝ] W) = K := ker_snd_comp_prodEquiv_symm hKW
  have hdφ : MDifferentiableAt I 𝓘(ℝ, E) φ z :=
    (hφ_sm.contMDiffAt (hφ_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hT : HasFDerivAt (fun w : E ↦ π (w - φ p)) π (φ z) := by
    have hs : HasFDerivAt (fun w : E ↦ w - φ p) (ContinuousLinearMap.id ℝ E) (φ z) :=
      (hasFDerivAt_id (φ z)).sub_const (φ p)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using π.hasFDerivAt.comp (φ z) hs
  have hdψ : mvfderiv I (fun x ↦ π (φ x - φ p)) z v = π (mvfderiv I φ z v) := by
    rw [show (fun x ↦ π (φ x - φ p)) = (fun w : E ↦ π (w - φ p)) ∘ φ from rfl,
      mvfderiv_comp_apply_of_differentiableAt hT.differentiableAt hdφ v, hT.fderiv]
  have hflat : (D z).map (mvfderiv I φ z).toLinearMap = K := by
    rw [Submodule.map_mvfderiv_eq_map_mfderiv]
    exact hφ_flat z hz
  have hinj : Injective (mvfderiv I φ z) := injective_mvfderiv_iff.mpr (hφ_inj z hz)
  have hzero : mfderiv I 𝓘(ℝ, W) (fun x ↦ π (φ x - φ p)) z v = 0 ↔
      mvfderiv I (fun x ↦ π (φ x - φ p)) z v = 0 := by
    rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) (π (φ z - φ p))).map_eq_zero_iff]
    rfl
  rw [hzero, hdψ]
  have hmemK : π (mvfderiv I φ z v) = 0 ↔ mvfderiv I φ z v ∈ K := by
    rw [← hker]
    exact LinearMap.mem_ker.symm
  rw [hmemK, ← hflat, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ hinj heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

private theorem biFoliation_differential_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    {φ₁ φ₂ : PartialEquiv M E} {K₁ K₂ W₁ W₂ : Submodule ℝ E}
    (hKW₁ : IsCompl K₁ W₂) (hKW₂ : IsCompl K₂ W₁)
    (hφ₁_open : IsOpen φ₁.source) (hφ₂_open : IsOpen φ₂.source)
    (hφ₁_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ φ₁ φ₁.source)
    (hφ₂_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ φ₂ φ₂.source)
    (hφ₁_flat : ∀ z ∈ φ₁.source, (D₁ z).map (mfderiv I 𝓘(ℝ, E) φ₁ z).toLinearMap = K₁)
    (hφ₂_flat : ∀ z ∈ φ₂.source, (D₂ z).map (mfderiv I 𝓘(ℝ, E) φ₂ z).toLinearMap = K₂)
    (hφ₁_inj : ∀ z ∈ φ₁.source, Injective (mfderiv I 𝓘(ℝ, E) φ₁ z))
    (hφ₂_inj : ∀ z ∈ φ₂.source, Injective (mfderiv I 𝓘(ℝ, E) φ₂ z))
    (hcompl : ∀ x, IsCompl (D₁ x) (D₂ x))
    (p : M)
    (hdim₁ : ∀ z, Module.finrank ℝ (D₁ z) = Module.finrank ℝ W₁)
    (hdim₂ : ∀ z, Module.finrank ℝ (D₂ z) = Module.finrank ℝ W₂) :
    let π₁ : E →L[ℝ] W₂ := (ContinuousLinearMap.snd ℝ K₁ W₂).comp
      ((Submodule.prodEquivOfIsCompl K₁ W₂ hKW₁).toContinuousLinearEquiv.symm : E →L[ℝ] K₁ × W₂)
    let π₂ : E →L[ℝ] W₁ := (ContinuousLinearMap.snd ℝ K₂ W₁).comp
      ((Submodule.prodEquivOfIsCompl K₂ W₁ hKW₂).toContinuousLinearEquiv.symm : E →L[ℝ] K₂ × W₁)
    let ψ₂ : M → W₁ := fun z ↦ π₂ (φ₂ z - φ₂ p)
    let ψ₁ : M → W₂ := fun z ↦ π₁ (φ₁ z - φ₁ p)
    ∀ z ∈ φ₁.source ∩ φ₂.source,
      let L : TangentSpace I z →L[ℝ] W₁ × W₂ :=
        (mfderiv I 𝓘(ℝ, W₁) ψ₂ z).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ z)
      Injective L ∧
      (D₁ z).map L.toLinearMap = LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
      (D₂ z).map L.toLinearMap = LinearMap.ker (LinearMap.fst ℝ W₁ W₂) := by
  intro π₁ π₂ ψ₂ ψ₁ z hz L
  have hmem₁ (v : TangentSpace I z) : mfderiv I 𝓘(ℝ, W₂) ψ₁ z v = 0 ↔ v ∈ D₁ z :=
    mfderiv_proj_sub_eq_zero_iff hKW₁ hφ₁_open hφ₁_sm hφ₁_flat hφ₁_inj p hz.1 v
  have hmem₂ (v : TangentSpace I z) : mfderiv I 𝓘(ℝ, W₁) ψ₂ z v = 0 ↔ v ∈ D₂ z :=
    mfderiv_proj_sub_eq_zero_iff hKW₂ hφ₂_open hφ₂_sm hφ₂_flat hφ₂_inj p hz.2 v
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv₁ : mfderiv I 𝓘(ℝ, W₁) ψ₂ z v = 0 := congrArg Prod.fst hv
    have hv₂ : mfderiv I 𝓘(ℝ, W₂) ψ₁ z v = 0 := congrArg Prod.snd hv
    have hD1v : v ∈ D₁ z := (hmem₁ v).mp hv₂
    have hD2v : v ∈ D₂ z := (hmem₂ v).mp hv₁
    exact (Submodule.disjoint_def.mp (hcompl z).disjoint) v hD1v hD2v
  refine ⟨hinj, ?_, ?_⟩
  · have hle : (D₁ z).map L.toLinearMap ≤ LinearMap.ker (LinearMap.snd ℝ W₁ W₂) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.snd_apply]
      exact (hmem₁ v).mpr hv
    have hfr_lhs : Module.finrank ℝ ((D₁ z).map L.toLinearMap) = Module.finrank ℝ W₁ :=
      (Submodule.equivMapOfInjective (L : TangentSpace I z →ₗ[ℝ] W₁ × W₂) hinj
        (D₁ z)).finrank_eq.symm.trans (hdim₁ z)
    have hfr_rhs : Module.finrank ℝ (LinearMap.ker (LinearMap.snd ℝ W₁ W₂)) =
        Module.finrank ℝ W₁ := by
      rw [← LinearMap.range_inl, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
    exact Submodule.eq_of_le_of_finrank_eq hle (hfr_lhs.trans hfr_rhs.symm)
  · have hle : (D₂ z).map L.toLinearMap ≤ LinearMap.ker (LinearMap.fst ℝ W₁ W₂) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.fst_apply]
      exact (hmem₂ v).mpr hv
    have hfr_lhs : Module.finrank ℝ ((D₂ z).map L.toLinearMap) = Module.finrank ℝ W₂ :=
      (Submodule.equivMapOfInjective (L : TangentSpace I z →ₗ[ℝ] W₁ × W₂) hinj
        (D₂ z)).finrank_eq.symm.trans (hdim₂ z)
    have hfr_rhs : Module.finrank ℝ (LinearMap.ker (LinearMap.fst ℝ W₁ W₂)) =
        Module.finrank ℝ W₂ := by
      rw [← LinearMap.range_inr, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
    exact Submodule.eq_of_le_of_finrank_eq hle (hfr_lhs.trans hfr_rhs.symm)

private theorem map_comp_tangentSpaceOpenEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {U : Opens M} (u : U) (D : Submodule ℝ (TangentSpace I u.1))
    (L : TangentSpace I u.1 →ₗ[ℝ] F) :
    D.map (L.comp (tangentSpaceOpenEquiv (I := I) u).toLinearEquiv.toLinearMap) = D.map L := by
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, h⟩
    change L (tangentSpaceOpenEquiv (I := I) u v) = y at h
    refine ⟨tangentSpaceOpenEquiv (I := I) u v, ?_, h⟩
    rw [tangentSpaceOpenEquiv_apply]
    exact hv
  · rintro ⟨v, hv, h⟩
    refine ⟨(tangentSpaceOpenEquiv (I := I) u).symm v, ?_, ?_⟩
    · rw [tangentSpaceOpenEquiv_symm_apply]
      exact hv
    · change L ((tangentSpaceOpenEquiv (I := I) u)
        ((tangentSpaceOpenEquiv (I := I) u).symm v)) = y
      rwa [ContinuousLinearEquiv.apply_symm_apply]

private theorem biFoliation_flat_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    {W₁ W₂ : Submodule ℝ E} {V₁ : Opens W₁} {V₂ : Opens W₂} {U : Opens M}
    {S : Set M} (hU : (U : Set M) ⊆ S)
    {ψ₂ : M → W₁} {ψ₁ : M → W₂}
    (hψ₂_sm : ContMDiffOn I 𝓘(ℝ, W₁) ∞ ψ₂ S)
    (hψ₁_sm : ContMDiffOn I 𝓘(ℝ, W₂) ∞ ψ₁ S)
    (hS_open : IsOpen S)
    (hdata : ∀ z ∈ S,
      let L : TangentSpace I z →L[ℝ] W₁ × W₂ :=
        (mfderiv I 𝓘(ℝ, W₁) ψ₂ z).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ z)
      (D₁ z).map L.toLinearMap = LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
      (D₂ z).map L.toLinearMap = LinearMap.ker (LinearMap.fst ℝ W₁ W₂))
    (Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂))
    (hΦ : (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) =
      fun x : U ↦ (ψ₂ x.1, ψ₁ x.1))
    (u : U) :
    (D₁ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
    (D₂ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
      LinearMap.ker (LinearMap.fst ℝ W₁ W₂) := by
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  have hΨ_sm : ContMDiffOn I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ∞ (fun z ↦ (ψ₂ z, ψ₁ z)) S :=
    hψ₂_sm.prodMk hψ₁_sm
  have hderiv_eq :
      mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u =
      ((mfderiv I 𝓘(ℝ, W₁) ψ₂ u.1).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ u.1)).comp
        (tangentSpaceOpenEquiv (I := I) u).toContinuousLinearMap := by
    rw [hΦ]
    have hcomp := mfderiv_comp u
      ((hΨ_sm.contMDiffAt (hS_open.mem_nhds (hU u.2))).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    change mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ((fun z ↦ (ψ₂ z, ψ₁ z)) ∘ Subtype.val) u = _
    rw [hcomp, mfderiv_subtype_val]
    have hψ₂_at : MDifferentiableAt I 𝓘(ℝ, W₁) ψ₂ u.1 :=
      (hψ₂_sm.contMDiffAt (hS_open.mem_nhds (hU u.2))).mdifferentiableAt (by simp)
    have hψ₁_at : MDifferentiableAt I 𝓘(ℝ, W₂) ψ₁ u.1 :=
      (hψ₁_sm.contMDiffAt (hS_open.mem_nhds (hU u.2))).mdifferentiableAt (by simp)
    rw [mfderiv_prodMk hψ₂_at hψ₁_at]
    rfl
  have hdat := hdata u.1 (hU u.2)
  refine ⟨?_, ?_⟩
  · rw [hderiv_eq]
    exact (map_comp_tangentSpaceOpenEquiv u (D₁ u.1)
      ((mfderiv I 𝓘(ℝ, W₁) ψ₂ u.1).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ u.1)).toLinearMap).trans
      hdat.1
  · rw [hderiv_eq]
    exact (map_comp_tangentSpaceOpenEquiv u (D₂ u.1)
      ((mfderiv I 𝓘(ℝ, W₁) ψ₂ u.1).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ u.1)).toLinearMap).trans
      hdat.2

private theorem injective_mfderiv_prod_opens_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {W₁ W₂ : Submodule ℝ E} {V₁ : Opens W₁} {V₂ : Opens W₂} {U : Opens M}
    (Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂)) (u : U) :
    Injective (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u) := by
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  let πΦ : U → W₁ × W₂ := fun x ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))
  let inc : V₁ × V₂ → W₁ × W₂ := Prod.map Subtype.val Subtype.val
  have hcomp_id : inc ∘ Φ = πΦ := rfl
  have hinc : ContMDiff (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ∞ inc :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)
  rw [show (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) = πΦ from rfl, ← hcomp_id,
    mfderiv_comp u (hinc.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)]
  have hinc_inj : Injective (mfderiv (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) inc (Φ u)) := by
    intro a b hab
    have hd_prod :
        mfderiv (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) inc (Φ u) =
        (mfderiv 𝓘(ℝ, W₁) 𝓘(ℝ, W₁) Subtype.val (Φ u).1).prodMap
          (mfderiv 𝓘(ℝ, W₂) 𝓘(ℝ, W₂) Subtype.val (Φ u).2) :=
      mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    rw [hd_prod, mfderiv_subtype_val, mfderiv_subtype_val] at hab
    have h₁ : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, W₁)) (Φ u).1) a.1 =
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, W₁)) (Φ u).1) b.1 := congrArg Prod.fst hab
    have h₂ : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, W₂)) (Φ u).2) a.2 =
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, W₂)) (Φ u).2) b.2 := congrArg Prod.snd hab
    exact Prod.ext ((tangentSpaceOpenEquiv _).injective h₁)
      ((tangentSpaceOpenEquiv _).injective h₂)
  exact hinc_inj.comp (Φ.isInvertible_mfderiv (by simp)).injective

private theorem isIntegralManifold_biFoliation_slice_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {W₁ W₂ : Submodule ℝ E} {V₁ : Opens W₁} {V₂ : Opens W₂} {U : Opens M}
    {W : Submodule ℝ E} {V : Opens W}
    (hV : Nonempty V) (Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂))
    {K_prod : Submodule ℝ (W₁ × W₂)}
    (hflat : ∀ u : U,
      (D u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap = K_prod)
    (ι : V → V₁ × V₂) (hι_sm : ContMDiff 𝓘(ℝ, W) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ∞ ι)
    (hι_inj : ∀ q : V, Injective (mfderiv 𝓘(ℝ, W) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun q' : V ↦ (((ι q').1 : W₁), ((ι q').2 : W₂))) q))
    (hι_range : ∀ q : V, LinearMap.range (mfderiv 𝓘(ℝ, W) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun q' : V ↦ (((ι q').1 : W₁), ((ι q').2 : W₂))) q).toLinearMap = K_prod) :
    IsIntegralManifold 𝓘(ℝ, W) ∞ D (fun q : V ↦ (Φ.symm (ι q)).1) := by
  let _ : FiniteDimensional ℝ W := FiniteDimensional.finiteDimensional_submodule W
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  let σ : V → U := fun q ↦ Φ.symm (ι q)
  have hσ_sm : ContMDiff 𝓘(ℝ, W) I ∞ σ := Φ.symm.contMDiff.comp hι_sm
  have hval_sm : ContMDiff 𝓘(ℝ, W) I ∞ (Subtype.val ∘ σ) := contMDiff_subtype_val.comp hσ_sm
  let πΦ : U → W₁ × W₂ := fun x ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))
  have hπΦ_sm : ContMDiff I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ∞ πΦ :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp Φ.contMDiff)).prodMk
      (contMDiff_subtype_val.comp (contMDiff_snd.comp Φ.contMDiff))
  let ι₀ : V → W₁ × W₂ := fun q' ↦ (((ι q').1 : W₁), ((ι q').2 : W₂))
  have hcomp_eq : πΦ ∘ σ = ι₀ := by
    funext q
    simp only [Function.comp_apply, πΦ, σ, ι₀, Φ.apply_symm_apply]
  have hderiv_comp (q : V) :
      (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)).comp (mfderiv 𝓘(ℝ, W) I σ q) =
        mfderiv 𝓘(ℝ, W) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ι₀ q := by
    have hc := mfderiv_comp q (hπΦ_sm.mdifferentiable (by simp) _)
      (hσ_sm.mdifferentiable (by simp) _)
    rw [← hc, hcomp_eq]
  have hσ_inj (q : V) : Injective (mfderiv 𝓘(ℝ, W) I σ q) := by
    intro v w hvw
    have hv := congrArg (fun L ↦ L v) (hderiv_comp q)
    have hw := congrArg (fun L ↦ L w) (hderiv_comp q)
    exact hι_inj q (hv.symm.trans ((congrArg
      (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)) hvw).trans hw))
  have hval_inj (q : V) : Injective (mfderiv 𝓘(ℝ, W) I (Subtype.val ∘ σ) q) := by
    intro v w hvw
    apply hσ_inj q
    have h1 := mfderiv_subtype_val_comp_apply (I := I) (J := 𝓘(ℝ, W)) (U := U) (f := σ)
      (x := q) v
    have h2 := mfderiv_subtype_val_comp_apply (I := I) (J := 𝓘(ℝ, W)) (U := U) (f := σ)
      (x := q) w
    rw [hvw] at h1
    exact h1.symm.trans h2
  refine isIntegralManifold_iff.mpr
    ⟨hV, hval_sm.isImmersion_of_injective_mfderiv (by simp) hval_inj, fun q ↦ ?_⟩
  let dπ : TangentSpace I (σ q).1 →L[ℝ] TangentSpace (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) (πΦ (σ q)) :=
    (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)).comp
      (tangentSpaceOpenEquiv (I := I) (σ q)).symm.toContinuousLinearMap
  have hdπ_inj : Injective dπ :=
    (injective_mfderiv_prod_opens_comp Φ (σ q)).comp
      (tangentSpaceOpenEquiv (I := I) (σ q)).symm.injective
  have hrange_val : LinearMap.range (mfderiv 𝓘(ℝ, W) I (Subtype.val ∘ σ) q).toLinearMap =
      (LinearMap.range (mfderiv 𝓘(ℝ, W) I σ q).toLinearMap).map
        (tangentSpaceOpenEquiv (I := I) (σ q)).toLinearEquiv.toLinearMap :=
    range_mfderiv_subtype_val_comp q
  have hmap_eq :
      (LinearMap.range (mfderiv 𝓘(ℝ, W) I σ q).toLinearMap).map
        (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)).toLinearMap = K_prod := by
    rw [← LinearMap.range_comp, ← ContinuousLinearMap.toLinearMap_comp, hderiv_comp q]
    exact hι_range q
  have hrange_σ :
      (LinearMap.range (mfderiv 𝓘(ℝ, W) I σ q).toLinearMap).map
        (tangentSpaceOpenEquiv (I := I) (σ q)).toLinearEquiv.toLinearMap = D (σ q).1 := by
    apply Submodule.map_injective_of_injective hdπ_inj
    have hdπ_comp :
        ((LinearMap.range (mfderiv 𝓘(ℝ, W) I σ q).toLinearMap).map
          (tangentSpaceOpenEquiv (I := I) (σ q)).toLinearEquiv.toLinearMap).map
          dπ.toLinearMap =
        (LinearMap.range (mfderiv 𝓘(ℝ, W) I σ q).toLinearMap).map
          (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)).toLinearMap := by
      rw [← Submodule.map_comp]
      congr 1
      refine LinearMap.ext fun v ↦ ?_
      change mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)
        ((tangentSpaceOpenEquiv (I := I) (σ q)).symm
          ((tangentSpaceOpenEquiv (I := I) (σ q)) v)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    have hdπ_flat :
        (D (σ q).1).map dπ.toLinearMap =
          (D (σ q).1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) πΦ (σ q)).toLinearMap := by
      ext y
      simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, dπ,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        tangentSpaceOpenEquiv_symm_apply]
      rfl
    rw [hdπ_comp, hmap_eq, hdπ_flat, ← hflat (σ q)]
  exact hrange_val.trans hrange_σ

private theorem isIntegralManifold_biFoliation_slice_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₁ : Π x : M, Submodule ℝ (TangentSpace I x)}
    {W₁ W₂ : Submodule ℝ E} {V₁ : Opens W₁} {V₂ : Opens W₂} {U : Opens M}
    (hV₁ : Nonempty V₁) (Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂))
    (hflat : ∀ u : U,
      (D₁ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
        LinearMap.ker (LinearMap.snd ℝ W₁ W₂))
    (q₂ : V₂) :
    IsIntegralManifold 𝓘(ℝ, W₁) ∞ D₁ (fun q₁ : V₁ ↦ (Φ.symm (q₁, q₂)).1) := by
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  have hderiv (q₁ : V₁) (v : TangentSpace 𝓘(ℝ, W₁) q₁) :
      (mfderiv 𝓘(ℝ, W₁) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun q₁' : V₁ ↦ ((q₁' : W₁), (q₂ : W₂))) q₁ v : W₁ × W₂) = ((v : W₁), (0 : W₂)) := by
    have h₁ := ((contMDiff_subtype_val (I := 𝓘(ℝ, W₁)) (U := V₁) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt.congr_mfderiv (mfderiv_subtype_val q₁)
    have h₂ : HasMFDerivAt 𝓘(ℝ, W₁) 𝓘(ℝ, W₂) (fun _ : V₁ ↦ (q₂ : W₂)) q₁ 0 :=
      hasMFDerivAt_const (q₂ : W₂) q₁
    have hprod := (h₁.prodMk h₂).mfderiv
    refine Prod.ext ((congrArg (fun M : TangentSpace 𝓘(ℝ, W₁) q₁ →L[ℝ]
        TangentSpace 𝓘(ℝ, W₁) (q₁ : W₁) × TangentSpace 𝓘(ℝ, W₂) (q₂ : W₂) ↦ (M v).1)
      hprod).trans (tangentSpaceOpenEquiv_apply q₁ v)) ?_
    exact congrArg (fun M : TangentSpace 𝓘(ℝ, W₁) q₁ →L[ℝ]
        TangentSpace 𝓘(ℝ, W₁) (q₁ : W₁) × TangentSpace 𝓘(ℝ, W₂) (q₂ : W₂) ↦ (M v).2) hprod
  refine isIntegralManifold_biFoliation_slice_aux hV₁ Φ hflat (fun q₁ ↦ (q₁, q₂))
    (contMDiff_id.prodMk contMDiff_const)
    (fun q₁ v w hvw ↦ congrArg Prod.fst ((hderiv q₁ v).symm.trans (hvw.trans (hderiv q₁ w))))
    (fun q₁ ↦ ?_)
  symm
  apply Submodule.ext
  rintro ⟨w₁, w₂⟩
  change LinearMap.snd ℝ W₁ W₂ (w₁, w₂) = 0 ↔
    ∃ v, (mfderiv 𝓘(ℝ, W₁) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun q₁' : V₁ ↦ ((q₁' : W₁), (q₂ : W₂))) q₁ v : W₁ × W₂) = (w₁, w₂)
  rw [LinearMap.snd_apply]
  exact ⟨fun hw₂ ↦ ⟨(w₁ : TangentSpace 𝓘(ℝ, W₁) q₁),
      (hderiv q₁ w₁).trans (Prod.ext rfl hw₂.symm)⟩,
    fun ⟨v, hv⟩ ↦ (congrArg Prod.snd ((hderiv q₁ v).symm.trans hv)).symm⟩

private theorem isIntegralManifold_biFoliation_slice_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    {W₁ W₂ : Submodule ℝ E} {V₁ : Opens W₁} {V₂ : Opens W₂} {U : Opens M}
    (hV₂ : Nonempty V₂) (Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂))
    (hflat : ∀ u : U,
      (D₂ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
        LinearMap.ker (LinearMap.fst ℝ W₁ W₂))
    (q₁ : V₁) :
    IsIntegralManifold 𝓘(ℝ, W₂) ∞ D₂ (fun q₂ : V₂ ↦ (Φ.symm (q₁, q₂)).1) := by
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  have hderiv (q₂ : V₂) (v : TangentSpace 𝓘(ℝ, W₂) q₂) :
      (mfderiv 𝓘(ℝ, W₂) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
        (fun q₂' : V₂ ↦ ((q₁ : W₁), (q₂' : W₂))) q₂ v : W₁ × W₂) = ((0 : W₁), (v : W₂)) := by
    have h₂ := ((contMDiff_subtype_val (I := 𝓘(ℝ, W₂)) (U := V₂) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt.congr_mfderiv (mfderiv_subtype_val q₂)
    have h₁ : HasMFDerivAt 𝓘(ℝ, W₂) 𝓘(ℝ, W₁) (fun _ : V₂ ↦ (q₁ : W₁)) q₂ 0 :=
      hasMFDerivAt_const (q₁ : W₁) q₂
    have hprod := (h₁.prodMk h₂).mfderiv
    refine Prod.ext (congrArg (fun M : TangentSpace 𝓘(ℝ, W₂) q₂ →L[ℝ]
        TangentSpace 𝓘(ℝ, W₁) (q₁ : W₁) × TangentSpace 𝓘(ℝ, W₂) (q₂ : W₂) ↦ (M v).1) hprod) ?_
    exact (congrArg (fun M : TangentSpace 𝓘(ℝ, W₂) q₂ →L[ℝ]
        TangentSpace 𝓘(ℝ, W₁) (q₁ : W₁) × TangentSpace 𝓘(ℝ, W₂) (q₂ : W₂) ↦ (M v).2)
      hprod).trans (tangentSpaceOpenEquiv_apply q₂ v)
  refine isIntegralManifold_biFoliation_slice_aux hV₂ Φ hflat (fun q₂ ↦ (q₁, q₂))
    (contMDiff_const.prodMk contMDiff_id)
    (fun q₂ v w hvw ↦ congrArg Prod.snd ((hderiv q₂ v).symm.trans (hvw.trans (hderiv q₂ w))))
    (fun q₂ ↦ ?_)
  symm
  apply Submodule.ext
  rintro ⟨w₁, w₂⟩
  change LinearMap.fst ℝ W₁ W₂ (w₁, w₂) = 0 ↔
    ∃ v, (mfderiv 𝓘(ℝ, W₂) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
      (fun q₂' : V₂ ↦ ((q₁ : W₁), (q₂' : W₂))) q₂ v : W₁ × W₂) = (w₁, w₂)
  rw [LinearMap.fst_apply]
  exact ⟨fun hw₁ ↦ ⟨(w₂ : TangentSpace 𝓘(ℝ, W₂) q₂),
      (hderiv q₂ w₂).trans (Prod.ext hw₁.symm rfl)⟩,
    fun ⟨v, hv⟩ ↦ (congrArg Prod.fst ((hderiv q₂ v).symm.trans hv)).symm⟩

private theorem biFoliation_exists_diffeomorph_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    {W₁ W₂ : Submodule ℝ E}
    (hsum_k : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = Module.finrank ℝ E)
    {S₀ : Set M} (hS₀_open : IsOpen S₀) (p : M) (hpS₀ : p ∈ S₀)
    {ψ₂ : M → W₁} {ψ₁ : M → W₂} (hψ₂_p : ψ₂ p = 0) (hψ₁_p : ψ₁ p = 0)
    (hψ₂_sm : ContMDiffOn I 𝓘(ℝ, W₁) ∞ ψ₂ S₀)
    (hψ₁_sm : ContMDiffOn I 𝓘(ℝ, W₂) ∞ ψ₁ S₀)
    (hdata : ∀ z ∈ S₀,
      let L : TangentSpace I z →L[ℝ] W₁ × W₂ :=
        (mfderiv I 𝓘(ℝ, W₁) ψ₂ z).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ z)
      Injective L ∧
      (D₁ z).map L.toLinearMap = LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
      (D₂ z).map L.toLinearMap = LinearMap.ker (LinearMap.fst ℝ W₁ W₂)) :
    ∃ (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
      (U : TopologicalSpace.Opens M) (hpU : p ∈ U),
      let V₁ : TopologicalSpace.Opens W₁ := ⟨Metric.ball 0 r₁, Metric.isOpen_ball⟩
      let V₂ : TopologicalSpace.Opens W₂ := ⟨Metric.ball 0 r₂, Metric.isOpen_ball⟩
      ∃ Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂),
        Φ ⟨p, hpU⟩ = (⟨0, Metric.mem_ball_self hr₁⟩, ⟨0, Metric.mem_ball_self hr₂⟩) ∧
        ∀ u : U,
          (D₁ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
            LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
          (D₂ u.1).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) u).toLinearMap =
            LinearMap.ker (LinearMap.fst ℝ W₁ W₂) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  let Ψ : M → W₁ × W₂ := fun z ↦ (ψ₂ z, ψ₁ z)
  have hΨ_sm_space : ContMDiffOn I 𝓘(ℝ, W₁ × W₂) ∞ Ψ S₀ := by
    have hsum : (fun z ↦ ContinuousLinearMap.inl ℝ W₁ W₂ (ψ₂ z) +
        ContinuousLinearMap.inr ℝ W₁ W₂ (ψ₁ z)) = Ψ := by
      funext z
      ext <;> simp [Ψ]
    rw [← hsum]
    exact ((ContinuousLinearMap.inl ℝ W₁ W₂).contDiff.contMDiff.comp_contMDiffOn
        hψ₂_sm).add
      ((ContinuousLinearMap.inr ℝ W₁ W₂).contDiff.contMDiff.comp_contMDiffOn
        hψ₁_sm)
  let χ := extChartAt I p
  let S : Set M := χ.source ∩ S₀
  have hS_open : IsOpen S := (isOpen_extChartAt_source p).inter hS₀_open
  have hpS : p ∈ S := ⟨mem_extChartAt_source p, hpS₀⟩
  let T : Set E := χ.target ∩ χ.symm ⁻¹' S
  have hT_open : IsOpen T :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hS_open
  have hxpT : χ p ∈ T := ⟨mem_extChartAt_target p, by simpa [χ] using hpS⟩
  let g : E → W₁ × W₂ := Ψ ∘ χ.symm
  have hg_sm : ContDiffOn ℝ ∞ g T := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hΨ_sm_space.comp (contMDiffOn_extChartAt_symm p |>.mono inter_subset_left)
      fun e he ↦ he.2.2
  have hχ_symm_inj : Function.Injective (mfderiv 𝓘(ℝ, E) I χ.symm (χ p)) := by
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p)
      (mem_extChartAt_target p)
    rw [I.range_eq_univ, mfderivWithin_univ] at hinv
    exact hinv.injective
  have hdg_inj : Injective (fderiv ℝ g (χ p)) := by
    have hχ_at : MDifferentiableAt 𝓘(ℝ, E) I χ.symm (χ p) :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))).mdifferentiableAt
        (by simp)
    have hleft_p : χ.symm (χ p) = p := χ.left_inv (mem_extChartAt_source p)
    have hψ₂_at : MDifferentiableAt I 𝓘(ℝ, W₁) ψ₂ (χ.symm (χ p)) := by
      rw [hleft_p]
      exact (hψ₂_sm.contMDiffAt (hS₀_open.mem_nhds hpS₀)).mdifferentiableAt (by simp)
    have hψ₁_at : MDifferentiableAt I 𝓘(ℝ, W₂) ψ₁ (χ.symm (χ p)) := by
      rw [hleft_p]
      exact (hψ₁_sm.contMDiffAt (hS₀_open.mem_nhds hpS₀)).mdifferentiableAt (by simp)
    have hg₁ : HasFDerivAt (ψ₂ ∘ χ.symm)
        ((mfderiv I 𝓘(ℝ, W₁) ψ₂ (χ.symm (χ p))).comp (mfderiv 𝓘(ℝ, E) I χ.symm (χ p)))
        (χ p) :=
      (hψ₂_at.hasMFDerivAt.comp (χ p) hχ_at.hasMFDerivAt).hasFDerivAt
    have hg₂ : HasFDerivAt (ψ₁ ∘ χ.symm)
        ((mfderiv I 𝓘(ℝ, W₂) ψ₁ (χ.symm (χ p))).comp (mfderiv 𝓘(ℝ, E) I χ.symm (χ p)))
        (χ p) :=
      (hψ₁_at.hasMFDerivAt.comp (χ p) hχ_at.hasMFDerivAt).hasFDerivAt
    have hg_prod := hg₁.prodMk hg₂
    have hg_eq : (fun x ↦ ((ψ₂ ∘ χ.symm) x, (ψ₁ ∘ χ.symm) x)) = g := rfl
    rw [hg_eq] at hg_prod
    rw [hg_prod.fderiv, hleft_p]
    intro v w hvw
    have hv := (hdata p hpS₀).1
    have hvw' : ((mfderiv I 𝓘(ℝ, W₁) ψ₂ p).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ p))
        (mfderiv 𝓘(ℝ, E) I χ.symm (χ p) v) =
        ((mfderiv I 𝓘(ℝ, W₁) ψ₂ p).prod (mfderiv I 𝓘(ℝ, W₂) ψ₁ p))
        (mfderiv 𝓘(ℝ, E) I χ.symm (χ p) w) :=
      Prod.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw)
    exact hχ_symm_inj (hv hvw')
  have hdim_EW : Module.finrank ℝ E = Module.finrank ℝ (W₁ × W₂) := by
    rw [Module.finrank_prod, hsum_k]
  let L_equiv : E ≃L[ℝ] W₁ × W₂ :=
    (LinearEquiv.ofBijective (fderiv ℝ g (χ p) : E →ₗ[ℝ] W₁ × W₂)
      ⟨hdg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_EW).1 hdg_inj⟩
      ).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ_coe, hxpΘ, hΘ_sub, hΘ_symm_sm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_sm hT_open hxpT (by simp)
      (ContinuousLinearMap.ext fun _ ↦ rfl : (L_equiv : E →L[ℝ] W₁ × W₂) = fderiv ℝ g (χ p))
  have hΘ_p : Θ (χ p) = ((0 : W₁), (0 : W₂)) := by
    rw [hΘ_coe]
    simp only [g, Function.comp_apply, χ, extChartAt_to_inv, Ψ, hψ₂_p, hψ₁_p]
  have h0_target : ((0 : W₁), (0 : W₂)) ∈ Θ.target := by
    rw [← hΘ_p]
    exact Θ.map_source hxpΘ
  have hnhds : Θ.target ∈ 𝓝 ((0 : W₁), (0 : W₂)) := Θ.open_target.mem_nhds h0_target
  obtain ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, hball⟩ :=
    ((Metric.nhds_basis_ball (x := (0 : W₁))).prod_nhds
      (Metric.nhds_basis_ball (x := (0 : W₂)))).mem_iff.mp hnhds
  let V₁ : Opens W₁ := ⟨Metric.ball 0 r₁, Metric.isOpen_ball⟩
  let V₂ : Opens W₂ := ⟨Metric.ball 0 r₂, Metric.isOpen_ball⟩
  let B : Set (W₁ × W₂) := (V₁ : Set W₁) ×ˢ (V₂ : Set W₂)
  have hB_open : IsOpen B := V₁.isOpen.prod V₂.isOpen
  have hB_sub : B ⊆ Θ.target := hball
  let U_set : Set M := χ.source ∩ χ ⁻¹' (Θ.source ∩ Θ ⁻¹' B)
  have hU_open : IsOpen U_set :=
    isOpen_extChartAt_preimage' p (Θ.isOpen_inter_preimage hB_open)
  have hpU : p ∈ U_set := by
    refine ⟨mem_extChartAt_source p, hxpΘ, ?_⟩
    change Θ (χ p) ∈ B
    rw [hΘ_p]
    exact ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩
  let U : Opens M := ⟨U_set, hU_open⟩
  have hU_sub_S₀ : (U : Set M) ⊆ S₀ := fun z hz ↦ by
    have hχzT : χ z ∈ T := hΘ_sub hz.2.1
    have hinv : χ.symm (χ z) = z := χ.left_inv hz.1
    simpa [hinv] using hχzT.2.2
  have hΨ_eq_Θ (z : M) (hz : z ∈ U_set) : Ψ z = Θ (χ z) := by
    rw [hΘ_coe]
    simp only [g, Function.comp_apply, χ.left_inv hz.1]
  have hΨ_mem_B (z : M) (hz : z ∈ U_set) : Ψ z ∈ B := by
    rw [hΨ_eq_Θ z hz]
    exact hz.2.2
  let toFun : U → V₁ × V₂ := fun u ↦
    (⟨(Ψ u.1).1, (hΨ_mem_B u.1 u.2).1⟩, ⟨(Ψ u.1).2, (hΨ_mem_B u.1 u.2).2⟩)
  have hinv_mem (q : V₁ × V₂) : χ.symm (Θ.symm ((q.1 : W₁), (q.2 : W₂))) ∈ U_set := by
    have hqB : ((q.1 : W₁), (q.2 : W₂)) ∈ B := ⟨q.1.2, q.2.2⟩
    have hqT : ((q.1 : W₁), (q.2 : W₂)) ∈ Θ.target := hB_sub hqB
    have heΘ : Θ.symm ((q.1 : W₁), (q.2 : W₂)) ∈ Θ.source := Θ.map_target hqT
    have heT : Θ.symm ((q.1 : W₁), (q.2 : W₂)) ∈ T := hΘ_sub heΘ
    have hmem_src : χ.symm (Θ.symm ((q.1 : W₁), (q.2 : W₂))) ∈ χ.source :=
      χ.map_target heT.1
    refine ⟨hmem_src, ?_, ?_⟩
    · rw [χ.right_inv heT.1]
      exact heΘ
    · change Θ (χ (χ.symm (Θ.symm ((q.1 : W₁), (q.2 : W₂))))) ∈ B
      rw [χ.right_inv heT.1, Θ.right_inv hqT]
      exact hqB
  let invFun : V₁ × V₂ → U := fun q ↦
    ⟨χ.symm (Θ.symm ((q.1 : W₁), (q.2 : W₂))), hinv_mem q⟩
  have hleft : LeftInverse invFun toFun := fun u ↦ by
    apply Subtype.ext
    change χ.symm (Θ.symm (Ψ u.1)) = u.1
    rw [hΨ_eq_Θ u.1 u.2, Θ.left_inv u.2.2.1, χ.left_inv u.2.1]
  have hright : RightInverse invFun toFun := fun q ↦ by
    have hqB : ((q.1 : W₁), (q.2 : W₂)) ∈ B := ⟨q.1.2, q.2.2⟩
    have hqT : ((q.1 : W₁), (q.2 : W₂)) ∈ Θ.target := hB_sub hqB
    have hΨ_eq : Ψ (χ.symm (Θ.symm ((q.1 : W₁), (q.2 : W₂)))) =
        ((q.1 : W₁), (q.2 : W₂)) := by
      change g (Θ.symm ((q.1 : W₁), (q.2 : W₂))) = _
      rw [← hΘ_coe, Θ.right_inv hqT]
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst hΨ_eq
    · exact congrArg Prod.snd hΨ_eq
  have htoFun_sm : ContMDiff I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) ∞ toFun := by
    refine ContMDiff.prodMk ?_ ?_
    · rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
      exact (hψ₂_sm.mono hU_sub_S₀).comp_contMDiff contMDiff_subtype_val fun u ↦ u.2
    · rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
      exact (hψ₁_sm.mono hU_sub_S₀).comp_contMDiff contMDiff_subtype_val fun u ↦ u.2
  have hinvFun_sm : ContMDiff (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) I ∞ invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    have hpair_sm : ContMDiff (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)) 𝓘(ℝ, W₁ × W₂) ∞
        (fun q : V₁ × V₂ ↦ ((q.1 : W₁), (q.2 : W₂))) := by
      have hsum : (fun q : V₁ × V₂ ↦ ContinuousLinearMap.inl ℝ W₁ W₂ (q.1 : W₁) +
          ContinuousLinearMap.inr ℝ W₁ W₂ (q.2 : W₂)) =
          fun q : V₁ × V₂ ↦ ((q.1 : W₁), (q.2 : W₂)) := by
        funext q
        ext <;> simp
      rw [← hsum]
      exact ((ContinuousLinearMap.inl ℝ W₁ W₂).contDiff.contMDiff.comp
          (contMDiff_subtype_val.comp contMDiff_fst)).add
        ((ContinuousLinearMap.inr ℝ W₁ W₂).contDiff.contMDiff.comp
          (contMDiff_subtype_val.comp contMDiff_snd))
    have hΘ_inv_sm : ContMDiffOn 𝓘(ℝ, W₁ × W₂) 𝓘(ℝ, E) ∞ Θ.symm Θ.target :=
      contMDiffOn_iff_contDiffOn.mpr hΘ_symm_sm
    refine (contMDiffOn_extChartAt_symm p).comp_contMDiff
      (hΘ_inv_sm.comp_contMDiff hpair_sm fun q ↦ hB_sub ⟨q.1.2, q.2.2⟩)
      fun q ↦ (hΘ_sub (Θ.map_target (hB_sub ⟨q.1.2, q.2.2⟩))).1
  let Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := htoFun_sm
      contMDiff_invFun := hinvFun_sm }
  have hΦ_eq : (fun x : U ↦ (((Φ x).1 : W₁), ((Φ x).2 : W₂))) =
      fun x : U ↦ (ψ₂ x.1, ψ₁ x.1) := rfl
  refine ⟨r₁, r₂, hr₁, hr₂, U, hpU, Φ, ?_, fun u ↦ ?_⟩
  · apply Prod.ext <;> apply Subtype.ext
    · exact hψ₂_p
    · exact hψ₁_p
  · exact biFoliation_flat_of_eq hU_sub_S₀ hψ₂_sm hψ₁_sm hS₀_open
      (fun z hz ↦ ⟨(hdata z hz).2.1, (hdata z hz).2.2⟩) Φ hΦ_eq u

/-- **Bi-foliation local product chart theorem.** Given two `C^∞` involutive distributions `D₁` and
`D₂` of constant ranks `k₁` and `k₂` that split the tangent bundle `T M = D₁ ⊕ D₂` everywhere on a
finite-dimensional boundaryless smooth manifold `M`, around every point `p : M` there exist:
- finite-dimensional subspaces `W₁, W₂ ≤ E` of dimensions `k₁, k₂`,
- open connected balls `V₁ = B(0, r₁) ⊆ W₁` and `V₂ = B(0, r₂) ⊆ W₂` (`0 < r₁, r₂`),
- an open neighborhood `U` of `p` in `M`, and
- a `C^∞` diffeomorphism `Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂)` sending `⟨p, _⟩` to
  `(⟨0, _⟩, ⟨0, _⟩)`,
such that `dΦ` carries `D₁` onto `ker (snd : W₁ × W₂ → W₂)` and `D₂` onto
`ker (fst : W₁ × W₂ → W₁)` throughout `U`, and every horizontal slice `q₁ ↦ (Φ.symm (q₁, q₂)).1`
is an integral manifold of `D₁` while every vertical slice `q₂ ↦ (Φ.symm (q₁, q₂)).1` is an
integral manifold of `D₂`.

Hausdorffness (`T2Space M`) is not needed for this local coordinate construction. -/
theorem exists_biFoliationChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k₁ k₂ : ℕ} {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hinv₁ : IsInvolutiveDistribution I D₁) (hinv₂ : IsInvolutiveDistribution I D₂)
    (hD₁ : IsContMDiffDistribution I ∞ k₁ D₁) (hD₂ : IsContMDiffDistribution I ∞ k₂ D₂)
    (hcompl : ∀ x, IsCompl (D₁ x) (D₂ x)) (p : M) :
    ∃ (W₁ W₂ : Submodule ℝ E) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
      (U : TopologicalSpace.Opens M) (hpU : p ∈ U),
      Module.finrank ℝ W₁ = k₁ ∧ Module.finrank ℝ W₂ = k₂ ∧
      let V₁ : TopologicalSpace.Opens W₁ := ⟨Metric.ball 0 r₁, Metric.isOpen_ball⟩
      let V₂ : TopologicalSpace.Opens W₂ := ⟨Metric.ball 0 r₂, Metric.isOpen_ball⟩
      IsConnected (V₁ : Set W₁) ∧ IsConnected (V₂ : Set W₂) ∧
      ∃ Φ : U ≃ₘ⟮I, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂),
        Φ ⟨p, hpU⟩ = (⟨0, Metric.mem_ball_self hr₁⟩, ⟨0, Metric.mem_ball_self hr₂⟩) ∧
        (∀ (q₁ : V₁) (q₂ : V₂),
          let y : M := (Φ.symm (q₁, q₂)).1
          (D₁ y).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun u : U ↦ (((Φ u).1 : W₁), ((Φ u).2 : W₂)))
            (Φ.symm (q₁, q₂))).toLinearMap =
            LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
          (D₂ y).map (mfderiv I (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun u : U ↦ (((Φ u).1 : W₁), ((Φ u).2 : W₂)))
            (Φ.symm (q₁, q₂))).toLinearMap =
            LinearMap.ker (LinearMap.fst ℝ W₁ W₂)) ∧
        (∀ q₂ : V₂, IsIntegralManifold 𝓘(ℝ, W₁) ∞ D₁
          fun q₁ : V₁ ↦ (Φ.symm (q₁, q₂)).1) ∧
        (∀ q₁ : V₁, IsIntegralManifold 𝓘(ℝ, W₂) ∞ D₂
          fun q₂ : V₂ ↦ (Φ.symm (q₁, q₂)).1) := by
  have hD₁_m : IsContMDiffDistribution I (⊤ : ℕ∞) k₁ D₁ := hD₁
  have hD₂_m : IsContMDiffDistribution I (⊤ : ℕ∞) k₂ D₂ := hD₂
  have hmn : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by simp
  obtain ⟨φ₁, K₁, hφ₁_open, hp₁, hk₁, hφ₁_sm, hφ₁_flat, hφ₁_inj⟩ :=
    hinv₁.exists_flatChart_extend (m := ⊤) le_top hmn hD₁_m
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  obtain ⟨φ₂, K₂, hφ₂_open, hp₂, hk₂, hφ₂_sm, hφ₂_flat, hφ₂_inj⟩ :=
    hinv₂.exists_flatChart_extend (m := ⊤) le_top hmn hD₂_m
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  obtain ⟨W₂, hKW₁⟩ := K₁.exists_isCompl
  obtain ⟨W₁, hKW₂⟩ := K₂.exists_isCompl
  have hsum_k : k₁ + k₂ = Module.finrank ℝ E := by
    have h := Submodule.finrank_add_eq_of_isCompl (hcompl p)
    rw [hD₁.finrank_eq p, hD₂.finrank_eq p, finrank_tangentSpace] at h
    exact h
  have hW₁_rank : Module.finrank ℝ W₁ = k₁ :=
    finrank_compl_eq hKW₂ hk₂ (by rw [add_comm]; exact hsum_k)
  have hW₂_rank : Module.finrank ℝ W₂ = k₂ :=
    finrank_compl_eq hKW₁ hk₁ hsum_k
  let _ : FiniteDimensional ℝ W₁ := FiniteDimensional.finiteDimensional_submodule W₁
  let _ : FiniteDimensional ℝ W₂ := FiniteDimensional.finiteDimensional_submodule W₂
  let π₁ : E →L[ℝ] W₂ := (ContinuousLinearMap.snd ℝ K₁ W₂).comp
    ((Submodule.prodEquivOfIsCompl K₁ W₂ hKW₁).toContinuousLinearEquiv.symm : E →L[ℝ] K₁ × W₂)
  let π₂ : E →L[ℝ] W₁ := (ContinuousLinearMap.snd ℝ K₂ W₁).comp
    ((Submodule.prodEquivOfIsCompl K₂ W₁ hKW₂).toContinuousLinearEquiv.symm : E →L[ℝ] K₂ × W₁)
  let ψ₂ : M → W₁ := fun z ↦ π₂ (φ₂ z - φ₂ p)
  let ψ₁ : M → W₂ := fun z ↦ π₁ (φ₁ z - φ₁ p)
  have hT₁_cd : ContDiff ℝ ∞ (fun v : E ↦ π₁ (v - φ₁ p)) :=
    π₁.contDiff.comp (contDiff_id.sub contDiff_const)
  have hT₂_cd : ContDiff ℝ ∞ (fun v : E ↦ π₂ (v - φ₂ p)) :=
    π₂.contDiff.comp (contDiff_id.sub contDiff_const)
  have hψ₂_sm : ContMDiffOn I 𝓘(ℝ, W₁) ∞ ψ₂ (φ₁.source ∩ φ₂.source) :=
    (hT₂_cd.contMDiff.comp_contMDiffOn (by simpa using hφ₂_sm)).mono inter_subset_right
  have hψ₁_sm : ContMDiffOn I 𝓘(ℝ, W₂) ∞ ψ₁ (φ₁.source ∩ φ₂.source) :=
    (hT₁_cd.contMDiff.comp_contMDiffOn (by simpa using hφ₁_sm)).mono inter_subset_left
  have hdiff_data := biFoliation_differential_data hKW₁ hKW₂ hφ₁_open hφ₂_open
    (by simpa using hφ₁_sm) (by simpa using hφ₂_sm) hφ₁_flat hφ₂_flat hφ₁_inj hφ₂_inj
    hcompl p (fun z ↦ by rw [hD₁.finrank_eq z, hW₁_rank])
    (fun z ↦ by rw [hD₂.finrank_eq z, hW₂_rank])
  obtain ⟨r₁, r₂, hr₁, hr₂, U, hpU, Φ, hΦ_p, hflat_u⟩ :=
    biFoliation_exists_diffeomorph_local
      (by rw [hW₁_rank, hW₂_rank, hsum_k])
      (hφ₁_open.inter hφ₂_open) p ⟨hp₁, hp₂⟩
      (by simp [ψ₂]) (by simp [ψ₁]) hψ₂_sm hψ₁_sm hdiff_data
  refine ⟨W₁, W₂, r₁, r₂, hr₁, hr₂, U, hpU, hW₁_rank, hW₂_rank,
    isConnected_opens_ball hr₁, isConnected_opens_ball hr₂, Φ, hΦ_p, ?_, ?_, ?_⟩
  · intro q₁ q₂
    exact hflat_u (Φ.symm (q₁, q₂))
  · exact isIntegralManifold_biFoliation_slice_left ⟨⟨0, Metric.mem_ball_self hr₁⟩⟩ Φ
      (fun u ↦ (hflat_u u).1)
  · exact isIntegralManifold_biFoliation_slice_right ⟨⟨0, Metric.mem_ball_self hr₂⟩⟩ Φ
      (fun u ↦ (hflat_u u).2)

end BiFoliation

end TauCeti.IsInvolutiveDistribution

namespace DifferentialGeometry

section Witness

/-- The first parabolic distribution `D₁(x, y) = span{(1, x)}` on `EuclideanSpace ℝ (Fin 2)`. -/
def parabolicDist₁ (p : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℝ (TangentSpace (𝓡 2) p) :=
  Submodule.span ℝ {((!₂[1, p 0] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)}

theorem parabolicDist₁_def :
    parabolicDist₁ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      Submodule.span ℝ {((!₂[1, p 0] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)} := by
  rfl

@[simp, grind =]
theorem parabolicDist₁_apply (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicDist₁ p =
      Submodule.span ℝ {((!₂[1, p 0] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)} := by
  rfl

/-- The vertical distribution `D₂(x, y) = span{(0, 1)}` on `EuclideanSpace ℝ (Fin 2)`. -/
def parabolicDist₂ (p : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℝ (TangentSpace (𝓡 2) p) :=
  Submodule.span ℝ {((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)}

theorem parabolicDist₂_def :
    parabolicDist₂ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      Submodule.span ℝ {((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)} := by
  rfl

@[simp, grind =]
theorem parabolicDist₂_apply (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicDist₂ p =
      Submodule.span ℝ {((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) p)} := by
  rfl

private def parabolicFrame₁ :
    Fin 1 → Π p : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) p :=
  fun _ p ↦ (!₂[1, p 0] : EuclideanSpace ℝ (Fin 2))

private def parabolicFrame₂ :
    Fin 1 → Π p : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) p :=
  fun _ _ ↦ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

private theorem isDistributionFrameOn_parabolicFrame₁ :
    IsDistributionFrameOn (𝓡 2) ∞ parabolicDist₁ parabolicFrame₁ univ := by
  refine ⟨fun i ↦ ?_, fun {p} _ ↦ ?_, fun {p} _ ↦ ?_⟩
  · rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    refine (contDiff_euclidean.mpr fun j ↦ ?_).contDiffOn
    fin_cases j
    · simpa [parabolicFrame₁] using contDiff_const
    · simpa [parabolicFrame₁] using
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  · refine linearIndependent_unique_iff.mpr fun h0 ↦ ?_
    change (!₂[1, p 0] : EuclideanSpace ℝ (Fin 2)) = 0 at h0
    have h10 : (1 : ℝ) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    exact one_ne_zero h10
  · have h : Submodule.span ℝ
        (Set.range fun _ : Fin 1 ↦ (!₂[1, p 0] : EuclideanSpace ℝ (Fin 2))) =
        Submodule.span ℝ {(!₂[1, p 0] : EuclideanSpace ℝ (Fin 2))} := by
      rw [Set.range_const]
    exact h

private theorem isDistributionFrameOn_parabolicFrame₂ :
    IsDistributionFrameOn (𝓡 2) ∞ parabolicDist₂ parabolicFrame₂ univ := by
  refine ⟨fun i ↦ ?_, fun {p} _ ↦ ?_, fun {p} _ ↦ ?_⟩
  · rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact contDiffOn_const
  · refine linearIndependent_unique_iff.mpr fun h0 ↦ ?_
    change (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0 at h0
    have h10 : (1 : ℝ) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    exact one_ne_zero h10
  · have h : Submodule.span ℝ
        (Set.range fun _ : Fin 1 ↦ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) =
        Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))} := by
      rw [Set.range_const]
    exact h

/-- A non-constant parabolic rank-`(1, 1)` complementary bi-foliation witness on
`EuclideanSpace ℝ (Fin 2)`: `D₁(x, y) = span{(1, x)}` and `D₂(x, y) = span{(0, 1)}` satisfy
all smoothness, involutivity, and complementarity hypotheses of
`TauCeti.IsInvolutiveDistribution.exists_biFoliationChart`, yielding a smooth local product chart
at `0`. -/
theorem biFoliation_parabolic_euclidean_fin_two_witness :
    IsContMDiffDistribution (𝓡 2) ∞ 1 parabolicDist₁ ∧
    IsContMDiffDistribution (𝓡 2) ∞ 1 parabolicDist₂ ∧
    IsInvolutiveDistribution (𝓡 2) parabolicDist₁ ∧
    IsInvolutiveDistribution (𝓡 2) parabolicDist₂ ∧
    (∀ x, IsCompl (parabolicDist₁ x) (parabolicDist₂ x)) ∧
    ∃ (W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (r₁ r₂ : ℝ)
      (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
      (U : Opens (EuclideanSpace ℝ (Fin 2))) (hpU : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U),
      Module.finrank ℝ W₁ = 1 ∧ Module.finrank ℝ W₂ = 1 ∧
      let V₁ : Opens W₁ := ⟨Metric.ball 0 r₁, Metric.isOpen_ball⟩
      let V₂ : Opens W₂ := ⟨Metric.ball 0 r₂, Metric.isOpen_ball⟩
      IsConnected (V₁ : Set W₁) ∧ IsConnected (V₂ : Set W₂) ∧
      ∃ Φ : U ≃ₘ⟮𝓡 2, 𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂)⟯ (V₁ × V₂),
        Φ ⟨0, hpU⟩ = (⟨0, Metric.mem_ball_self hr₁⟩, ⟨0, Metric.mem_ball_self hr₂⟩) ∧
        (∀ (q₁ : V₁) (q₂ : V₂),
          let y : EuclideanSpace ℝ (Fin 2) := (Φ.symm (q₁, q₂)).1
          (parabolicDist₁ y).map (mfderiv (𝓡 2) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun u : U ↦ (((Φ u).1 : W₁), ((Φ u).2 : W₂)))
            (Φ.symm (q₁, q₂))).toLinearMap =
            LinearMap.ker (LinearMap.snd ℝ W₁ W₂) ∧
          (parabolicDist₂ y).map (mfderiv (𝓡 2) (𝓘(ℝ, W₁).prod 𝓘(ℝ, W₂))
            (fun u : U ↦ (((Φ u).1 : W₁), ((Φ u).2 : W₂)))
            (Φ.symm (q₁, q₂))).toLinearMap =
            LinearMap.ker (LinearMap.fst ℝ W₁ W₂)) ∧
        (∀ q₂ : V₂, IsIntegralManifold 𝓘(ℝ, W₁) ∞ parabolicDist₁
          fun q₁ : V₁ ↦ (Φ.symm (q₁, q₂)).1) ∧
        (∀ q₁ : V₁, IsIntegralManifold 𝓘(ℝ, W₂) ∞ parabolicDist₂
          fun q₂ : V₂ ↦ (Φ.symm (q₁, q₂)).1) := by
  have hD₁ : IsContMDiffDistribution (𝓡 2) ∞ 1 parabolicDist₁ :=
    isDistributionFrameOn_parabolicFrame₁.isContMDiffDistribution
  have hD₂ : IsContMDiffDistribution (𝓡 2) ∞ 1 parabolicDist₂ :=
    isDistributionFrameOn_parabolicFrame₂.isContMDiffDistribution
  have hinv₁ : IsInvolutiveDistribution (𝓡 2) parabolicDist₁ := by
    rw [isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    have hcoeff (Z : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) y)
        (hZD : ∀ y ∈ U, Z y ∈ parabolicDist₁ y) (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ U) :
        Z y = (proj₀ (NormedSpace.fromTangentSpace y (Z y))) • parabolicFrame₁ 0 y := by
      have hz : NormedSpace.fromTangentSpace y (Z y) ∈
          Submodule.span ℝ {(!₂[1, y 0] : EuclideanSpace ℝ (Fin 2))} := hZD y hy
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, hc⟩ := hz
      have hc0 : c = proj₀ (NormedSpace.fromTangentSpace y (Z y)) := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
        simpa [proj₀] using h0
      have hz_eq : NormedSpace.fromTangentSpace y (Z y) =
          (proj₀ (NormedSpace.fromTangentSpace y (Z y))) •
            (!₂[1, y 0] : EuclideanSpace ℝ (Fin 2)) :=
        hc.symm.trans (by rw [hc0])
      exact (NormedSpace.fromTangentSpace y).injective hz_eq
    have hV_eq : V =ᶠ[𝓝 x]
        ((fun y ↦ proj₀ (NormedSpace.fromTangentSpace y (V y))) • parabolicFrame₁ 0) :=
      eventually_of_mem (hU.mem_nhds hx) (hcoeff V hVD)
    have hW_eq : W =ᶠ[𝓝 x]
        ((fun y ↦ proj₀ (NormedSpace.fromTangentSpace y (W y))) • parabolicFrame₁ 0) :=
      eventually_of_mem (hU.mem_nhds hx) (hcoeff W hWD)
    have hV_diff : DifferentiableAt ℝ V x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
        ((hV x hx).mdifferentiableAt (hU.mem_nhds hx))
    have hW_diff : DifferentiableAt ℝ W x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
        ((hW x hx).mdifferentiableAt (hU.mem_nhds hx))
    rw [hV_eq.mlieBracket_vectorField_eq hW_eq]
    have hf : MDiffAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        proj₀ (NormedSpace.fromTangentSpace y (V y))) x :=
      (proj₀.differentiableAt.comp x hV_diff).mdifferentiableAt
    have hg : MDiffAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        proj₀ (NormedSpace.fromTangentSpace y (W y))) x :=
      (proj₀.differentiableAt.comp x hW_diff).mdifferentiableAt
    have hX : MDiffAt (T% (parabolicFrame₁ 0)) x :=
      (isDistributionFrameOn_parabolicFrame₁.contMDiffOn 0).mdifferentiableOn
        (by simp) x (mem_univ x) |>.mdifferentiableAt univ_mem
    have hsum := mlieBracket_sum_smul_mem (I := 𝓡 2) (X := parabolicFrame₁) (x := x)
      (D := parabolicDist₁ x) (s := Finset.univ)
      (fun _ _ ↦ hX)
      (fun i _ ↦ by rw [Fin.eq_zero i]; exact Submodule.subset_span rfl)
      (fun i _ j _ ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j, mlieBracket_self]
        exact Submodule.zero_mem _)
      (fun _ _ ↦ hf) (fun _ _ ↦ hg)
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hsum
  have hinv₂ : IsInvolutiveDistribution (𝓡 2) parabolicDist₂ := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))}
    have hconst : parabolicDist₂ = fun _ : EuclideanSpace ℝ (Fin 2) ↦ S := rfl
    rw [hconst]
    exact isInvolutiveDistribution_const S.isClosed_of_finiteDimensional
  have hcompl : ∀ x, IsCompl (parabolicDist₁ x) (parabolicDist₂ x) := fun x ↦ by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro v ⟨hv₁, hv₂⟩
      let v' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
      have hv₁' : v' ∈ Submodule.span ℝ {(!₂[1, x 0] : EuclideanSpace ℝ (Fin 2))} := hv₁
      have hv₂' : v' ∈ Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))} := hv₂
      rw [Submodule.mem_span_singleton] at hv₁' hv₂'
      obtain ⟨a, ha⟩ := hv₁'
      obtain ⟨b, hb⟩ := hv₂'
      have h0 : a = 0 := by
        have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (ha.trans hb.symm)
        simpa using h
      subst h0
      exact (NormedSpace.fromTangentSpace x).injective (by simpa [v'] using ha.symm)
    · rw [eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      let v' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
      refine ⟨(v' 0) • (!₂[1, x 0] : EuclideanSpace ℝ (Fin 2)), ?_,
        (v' 1 - v' 0 * x 0) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · change ((v' 0) • (!₂[1, x 0] : EuclideanSpace ℝ (Fin 2)) +
            (v' 1 - v' 0 * x 0) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) = v'
        ext i
        fin_cases i <;> simp
  exact ⟨hD₁, hD₂, hinv₁, hinv₂, hcompl,
    hinv₁.exists_biFoliationChart hinv₂ hD₁ hD₂ hcompl 0⟩

end Witness

end DifferentialGeometry
