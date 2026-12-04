/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticResolvent
public import PaperLib.Geometry.IndexTheory.EllipticLef.SobolevTrace
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# McKean–Singer / Atiyah–Bott Supertrace Identity

This module establishes the spectral supertrace identity for powers of the elliptic resolvents
`R_{V,ε} = (I + ε^{2d} D* D)^{-1}` and `R_{W,ε} = (I + ε^{2d} D D*)^{-1}` coupled with geometric
pullback endomorphisms `(Tpos, Tneg)` intertwining `D`:
1. `pullbackOp_comp_resolventPowLift_add`, Hilbert–Schmidt and trace-class regularity of
   `Tpos ∘ R_{V,ε}^N` and `Tneg ∘ R_{W,ε}^N` for arbitrary `N = (N₁ + N₂) + N₃` with `N₁, N₂, N₃`
   clearing the Sobolev threshold `finrank ℝ E < 2 * (2d * Nᵢ)`.
2. Compactness, self-adjointness, and smoothness of all eigenfunctions of `resolventOp`.
3. Mode-by-mode spectral cancellation of nonzero eigenvalues between `V` and `W`, reducing the
   supertrace to the harmonic spaces `laplacianKer OV LV` and `laplacianKer OW LW`.
4. Exact identification of the harmonic supertrace with the real Lefschetz supertrace
   `tr(Tpos | ker D) - tr(Tneg | coker D)`, together with the chartwise integral representation
   of each individual trace for arbitrary Sobolev-admissible powers `(N₁ + N₂) + N₃`.
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Topology
open Bundle MeasureTheory Metric ContinuousLinearMap TauCeti

namespace PaperLib.Geometry.IndexTheory

public section

private theorem operatorTrace_comp_starProjection_idem {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (K : Submodule ℂ H')
    [FiniteDimensional ℂ K] [K.HasOrthogonalProjection] (T : H' →L[ℂ] H') :
    (T ∘L K.starProjection).operatorTrace =
      ((K.starProjection ∘L T) ∘L K.starProjection).operatorTrace := by
  have hP_idem : K.starProjection ∘L K.starProjection = K.starProjection := by
    ext1 u
    exact Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem u)
  have hP_hs : K.starProjection.IsHilbertSchmidt := by
    have hP_fac : K.starProjection = K.subtypeL ∘L K.orthogonalProjectionOnto := by
      ext1 u; exact K.starProjection_apply u
    rw [hP_fac]
    exact (isHilbertSchmidt_of_finiteDimensional K.subtypeL).comp_right _
  have h1 : T ∘L K.starProjection = (T ∘L K.starProjection) ∘L K.starProjection := by
    rw [comp_assoc, hP_idem]
  rw [h1, (hP_hs.comp_left T).operatorTrace_comp_comm hP_hs, ← comp_assoc]

private theorem operatorTrace_split_starProjection {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (K : Submodule ℂ H')
    [K.HasOrthogonalProjection] (T : H' →L[ℂ] H')
    (h1 : (T ∘L K.starProjection) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule)
    (h2 : (T ∘L (ContinuousLinearMap.id ℂ H' - K.starProjection)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule) :
    T.operatorTrace = (T ∘L K.starProjection).operatorTrace +
      (T ∘L (ContinuousLinearMap.id ℂ H' - K.starProjection)).operatorTrace := by
  have hsplit : T = T ∘L K.starProjection +
      T ∘L (ContinuousLinearMap.id ℂ H' - K.starProjection) := by
    ext1 u
    simp only [add_apply, comp_apply, sub_apply, id_apply, map_sub, add_sub_cancel]
  conv_lhs => rw [hsplit]
  exact operatorTrace_add_of_mem_traceClass h1 h2

private theorem operatorTrace_sub_starProjection_eq_of_basis
    {HV HW ιV ιK : Type*} [NormedAddCommGroup HV] [InnerProductSpace ℂ HV] [CompleteSpace HV]
    [NormedAddCommGroup HW] [InnerProductSpace ℂ HW] [CompleteSpace HW]
    (KV : Submodule ℂ HV) [KV.HasOrthogonalProjection]
    (KW : Submodule ℂ HW) [KW.HasOrthogonalProjection]
    (TV : HV →L[ℂ] HV) (TW : HW →L[ℂ] HW)
    (hTV : (TV ∘L (ContinuousLinearMap.id ℂ HV - KV.starProjection)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule)
    (hTW : (TW ∘L (ContinuousLinearMap.id ℂ HW - KW.starProjection)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule)
    (bV : HilbertBasis ιV ℂ HV) (PosSet : Set ιV) (bW : HilbertBasis (ιK ⊕ PosSet) ℂ HW)
    (hbV_ker : ∀ x : ιV, x ∉ PosSet → bV x ∈ KV) (hbV_orth : ∀ x : PosSet, bV x.1 ∈ KVᗮ)
    (hbW_ker : ∀ j : ιK, bW (Sum.inl j) ∈ KW) (hbW_orth : ∀ x : PosSet, bW (Sum.inr x) ∈ KWᗮ)
    (hmode : ∀ x : PosSet,
      inner ℂ (bV x.1) (TV (bV x.1)) = inner ℂ (bW (Sum.inr x)) (TW (bW (Sum.inr x)))) :
    (TV ∘L (ContinuousLinearMap.id ℂ HV - KV.starProjection)).operatorTrace =
      (TW ∘L (ContinuousLinearMap.id ℂ HW - KW.starProjection)).operatorTrace := by
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTV bV,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTW bW]
  have htsumV : (∑' x : ιV, inner ℂ (bV x)
        ((TV ∘L (ContinuousLinearMap.id ℂ HV - KV.starProjection)) (bV x))) =
      ∑' x : PosSet, inner ℂ (bV x.1)
        ((TV ∘L (ContinuousLinearMap.id ℂ HV - KV.starProjection)) (bV x.1)) := by
    symm
    refine tsum_subtype_eq_of_support_subset (f := fun x : ιV ↦ inner ℂ (bV x)
        ((TV ∘L (ContinuousLinearMap.id ℂ HV - KV.starProjection)) (bV x)))
      (s := PosSet) fun x hx ↦ ?_
    by_contra hnot
    have hfix := Submodule.starProjection_eq_self_iff.mpr (hbV_ker x hnot)
    exact hx (by simp only [comp_apply, sub_apply, id_apply, hfix, sub_self, map_zero,
      inner_zero_right])
  have htsumW : (∑' z : ιK ⊕ PosSet, inner ℂ (bW z)
        ((TW ∘L (ContinuousLinearMap.id ℂ HW - KW.starProjection)) (bW z))) =
      ∑' x : PosSet, inner ℂ (bW (Sum.inr x))
        ((TW ∘L (ContinuousLinearMap.id ℂ HW - KW.starProjection)) (bW (Sum.inr x))) := by
    symm
    refine Sum.inr_injective.tsum_eq (f := fun z : ιK ⊕ PosSet ↦ inner ℂ (bW z)
      ((TW ∘L (ContinuousLinearMap.id ℂ HW - KW.starProjection)) (bW z))) fun z hz ↦ ?_
    rcases z with j | x
    · exfalso
      have hfix := Submodule.starProjection_eq_self_iff.mpr (hbW_ker j)
      exact hz (by simp only [comp_apply, sub_apply, id_apply, hfix, sub_self, map_zero,
        inner_zero_right])
    · exact ⟨x, rfl⟩
  rw [htsumV, htsumW]
  refine tsum_congr fun x ↦ ?_
  have horthV : KV.starProjection (bV x.1) = 0 := by
    have h3 := Submodule.sub_mem KVᗮ (hbV_orth x) (KV.sub_starProjection_mem_orthogonal (bV x.1))
    rw [sub_sub_cancel] at h3
    exact inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp h3 _ (KV.starProjection_apply_mem _))
  have horthW : KW.starProjection (bW (Sum.inr x)) = 0 := by
    have h3 := Submodule.sub_mem KWᗮ (hbW_orth x)
      (KW.sub_starProjection_mem_orthogonal (bW (Sum.inr x)))
    rw [sub_sub_cancel] at h3
    exact inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp h3 _ (KW.starProjection_apply_mem _))
  simp only [comp_apply, sub_apply, id_apply, horthV, horthW, sub_zero]
  exact hmode x

section EllipticSupertrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

omit [BoundarylessManifold I M] in
/-- Compatibility of `pullbackOp` with global Sobolev inclusions. -/
theorem pullbackOp_globalInclusion (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k₁ k₂ : ℤ}
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₁ : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₂ : ℝ))
    (h : k₁ ≤ k₂) :
    pullbackOp O T φ hT hf hk₂ =
      pullbackOp O T φ hT hf hk₁ ∘L globalInclusion O h := by
  refine globalSobolev_clm_ext O fun s ↦ ?_
  rw [comp_apply, globalInclusion_chartEmbedGlobal, pullbackOp_chartEmbedGlobal,
    pullbackOp_chartEmbedGlobal]

section ResolventOps

variable (O : OrthoFrame A F V) {d : ℕ}
  (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
  (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
    ξ ≠ 0 → v ≠ 0 →
    0 < (-1 : ℝ) ^ d * O.fiberInner x
      (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
  (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
    A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
      A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
  (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
    0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))

/-- Additivity compatibility between `resolventPowLift` and `resolventPowOp`. -/
theorem globalInclusion_resolventPowLift_add (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N₁ N₂ : ℕ) :
    globalInclusion O (Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) (Nat.le_add_right N₁ N₂))) ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂) =
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₁ ∘L
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ := by
  ext1 u
  refine globalInclusion_injective O (Int.natCast_nonneg ((d + d) * N₁)) ?_
  simp only [comp_apply]
  rw [globalInclusion_comp]
  have hL : globalInclusion O (Int.natCast_nonneg ((d + d) * (N₁ + N₂)))
      (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂) u) =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂) u :=
    congrArg (fun T ↦ T u) (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)).symm
  have hR : globalInclusion O (Int.natCast_nonneg ((d + d) * N₁))
      (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₁
        (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ u)) =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₁
        (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ u) :=
    congrArg (fun T ↦ T (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ u))
      (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε N₁).symm
  rw [hL, hR, resolventPowOp_add, comp_apply]

/-- Factorization `T ∘ R^{N₁ + N₂} = (T ∘ R^{N₁}) ∘ R^{N₂}` on `GlobalSobolev O 0`. -/
theorem pullbackOp_comp_resolventPowLift_add
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N₁ N₂ : ℕ)
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
    (hk₁₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * (N₁ + N₂) : ℕ) : ℤ) : ℝ)) :
    pullbackOp O T φ hT hf hk₁₂ ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂) =
      (pullbackOp O T φ hT hf hk₁ ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₁) ∘L
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ := by
  have hle : (((d + d) * N₁ : ℕ) : ℤ) ≤ (((d + d) * (N₁ + N₂) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) (Nat.le_add_right N₁ N₂))
  rw [pullbackOp_globalInclusion O T φ hT hf hk₁ hk₁₂ hle, comp_assoc,
    globalInclusion_resolventPowLift_add O L hL_pos hL_symm hL_nonneg hd hε N₁ N₂, ← comp_assoc]

/-- Self-adjointness of `resolventPowOp` as a continuous linear map. -/
theorem resolventPowOp_adjoint (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N).adjoint =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N := by
  ext1 u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [adjoint_inner_left, inner_resolventPowOp_symm]

/-- `resolventPowOp ... N` is Hilbert–Schmidt whenever `finrank ℝ E < 2 * ((2d) * N)`. -/
theorem isHilbertSchmidt_resolventPowOp (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ)) :
    (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N).IsHilbertSchmidt := by
  rw [resolventPowOp_eq]
  exact isHilbertSchmidt_of_comp_globalInclusion O hk
    (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N)

/-- `pullbackOp ∘L resolventPowLift ... (N₁ + N₂)` is Hilbert–Schmidt when both `N₁` and `N₂`
clear the Sobolev threshold. -/
theorem isHilbertSchmidt_pullbackOp_comp_resolventPowLift
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N₁ N₂ : ℕ)
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₂ : ℕ) : ℤ) : ℝ))
    (hk₁₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * (N₁ + N₂) : ℕ) : ℤ) : ℝ)) :
    (pullbackOp O T φ hT hf hk₁₂ ∘L
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)).IsHilbertSchmidt := by
  rw [pullbackOp_comp_resolventPowLift_add O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
    N₁ N₂ hk₁ hk₁₂]
  exact (isHilbertSchmidt_resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₂ hk₂).comp_left _

omit [BoundarylessManifold I M] in
private theorem pullbackResolvent_integral_congr {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    {k₁ k₂ k₁' k₂' : ℤ}
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₁ : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₂ : ℝ))
    (hk₁' : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₁' : ℝ))
    (hk₂' : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k₂' : ℝ))
    (L₁ : H' →L[ℂ] GlobalSobolev O k₁) (L₂ : H' →L[ℂ] GlobalSobolev O k₂)
    (L₁' : H' →L[ℂ] GlobalSobolev O k₁') (L₂' : H' →L[ℂ] GlobalSobolev O k₂')
    (h₁ : ∀ i y, evRecover O hk₁ i y ∘L L₁ = evRecover O hk₁' i y ∘L L₁')
    (h₂ : ∀ j x, evRecover O hk₂ j x ∘L L₂ = evRecover O hk₂' j x ∘L L₂') :
    (∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
      (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
        ∑ j : Fin A.m,
          (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) *
              LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                ((liftMatCLM O φ i j (A.csymm i y) ∘L
                  (evRecover O hk₂ j (A.cmap j x) ∘L L₂) ∘L
                  (evRecover O hk₁ i y ∘L L₁).adjoint).toLinearMap))
            (f (A.csymm i y))) =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m,
            (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                  ((liftMatCLM O φ i j (A.csymm i y) ∘L
                    (evRecover O hk₂' j (A.cmap j x) ∘L L₂') ∘L
                    (evRecover O hk₁' i y ∘L L₁').adjoint).toLinearMap))
              (f (A.csymm i y)) := by
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  refine congrArg ((((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) * ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases hdom : f (A.csymm i y) ∈ A.dom j
  · simp only [Set.indicator_of_mem hdom, h₁ i y, h₂ j (A.cmap j (f (A.csymm i y)))]
  · simp only [Set.indicator_of_notMem hdom]

private theorem resolventPowOp_eq_comp_globalInclusion (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {M N : ℕ} (hle : M ≤ N) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N =
      globalInclusion O (Int.natCast_nonneg ((d + d) * M)) ∘L
        (globalInclusion O (Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) hle)) ∘L
          resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N) := by
  ext1 u
  simp only [comp_apply]
  rw [globalInclusion_comp]
  exact congrArg (fun S ↦ S u) (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε N)

section PullbackIntegral

variable (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
  (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
  (hf : Continuous f) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N₁ N₂ N₃ : ℕ)
  (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
    2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
  (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
    2 * ((((d + d) * N₂ : ℕ) : ℤ) : ℝ))
  (hk₃ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
    2 * ((((d + d) * N₃ : ℕ) : ℤ) : ℝ))
  (hk₁₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
    2 * ((((d + d) * (N₁ + N₂) : ℕ) : ℤ) : ℝ))
  (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
    2 * ((((d + d) * ((N₁ + N₂) + N₃) : ℕ) : ℤ) : ℝ))

include hk₁ hk₂ hk₃ in
private theorem operatorTrace_pullbackResolvent_comm :
    (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ((resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₃).adjoint ∘L
        (pullbackOp O T φ hT hf hk₁₂ ∘L
          resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂))).operatorTrace := by
  rw [pullbackOp_comp_resolventPowLift_add O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
    (N₁ + N₂) N₃ hk₁₂ hkN, resolventPowOp_adjoint O L hL_pos hL_symm hL_nonneg hd hε N₃]
  exact (isHilbertSchmidt_pullbackOp_comp_resolventPowLift O L hL_pos hL_symm hL_nonneg T φ hT hf
    hd hε N₁ N₂ hk₁ hk₂ hk₁₂).operatorTrace_comp_comm
    (isHilbertSchmidt_resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₃ hk₃)

include hk₁ hk₂ in
private theorem operatorTrace_pullbackResolvent_of_le (hle : N₃ ≤ N₁ + N₂) :
    (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m, (A.dom j).indicator (fun x ↦ (((A.γ j x) ^ 2 : ℝ) : ℂ) *
            LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              ((liftMatCLM O φ i j (A.csymm i y) ∘L (evRecover O hk₁₂ j (A.cmap j x) ∘L
                  resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)) ∘L
                (evRecover O hk₃ i y ∘L
                  resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₃).adjoint).toLinearMap))
            (f (A.csymm i y)) := by
  have hkle : (((d + d) * N₃ : ℕ) : ℤ) ≤ (((d + d) * (N₁ + N₂) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) hle)
  let L₁₂ := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)
  let L₃ := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₃
  let L₂' := globalInclusion O hkle ∘L L₁₂
  have hT_eq : pullbackOp O T φ hT hf hk₁₂ ∘L L₁₂ = pullbackOp O T φ hT hf hk₃ ∘L L₂' := by
    dsimp only [L₂']; rw [pullbackOp_globalInclusion O T φ hT hf hk₃ hk₁₂ hkle, comp_assoc]
  have hT₂' : (pullbackOp O T φ hT hf hk₃ ∘L L₂').IsHilbertSchmidt :=
    hT_eq ▸ isHilbertSchmidt_pullbackOp_comp_resolventPowLift O L hL_pos hL_symm hL_nonneg T φ
      hT hf hd hε N₁ N₂ hk₁ hk₂ hk₁₂
  have hL : (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ((globalInclusion O (Int.natCast_nonneg ((d + d) * N₃)) ∘L L₃).adjoint ∘L
        (pullbackOp O T φ hT hf hk₃ ∘L L₂')).operatorTrace :=
    (operatorTrace_pullbackResolvent_comm O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
      N₁ N₂ N₃ hk₁ hk₂ hk₃ hk₁₂ hkN).trans
    (congrArg ContinuousLinearMap.operatorTrace (congrArg₂ ContinuousLinearMap.comp
      (congrArg ContinuousLinearMap.adjoint
        (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε N₃)) hT_eq))
  refine hL.trans ((operatorTrace_pullbackOp_comp_eq_integral O T φ hT hf hk₃ L₃ L₂' hT₂').trans
    (pullbackResolvent_integral_congr O φ hk₃ hk₃ hk₃ hk₁₂ L₃ L₂' L₃ L₁₂
      (fun _ _ ↦ rfl) fun j x ↦ ?_))
  ext1 u; exact evRecover_globalInclusion O hk₃ hkle j x (L₁₂ u)

include hk₁ hk₂ in
private theorem operatorTrace_pullbackResolvent_of_ge (hle : N₁ + N₂ ≤ N₃) :
    (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m, (A.dom j).indicator (fun x ↦ (((A.γ j x) ^ 2 : ℝ) : ℂ) *
            LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              ((liftMatCLM O φ i j (A.csymm i y) ∘L (evRecover O hk₁₂ j (A.cmap j x) ∘L
                  resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)) ∘L
                (evRecover O hk₃ i y ∘L
                  resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₃).adjoint).toLinearMap))
            (f (A.csymm i y)) := by
  have hkle : (((d + d) * (N₁ + N₂) : ℕ) : ℤ) ≤ (((d + d) * N₃ : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) hle)
  let L₁₂ := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)
  let L₃ := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₃
  let L₁' := globalInclusion O hkle ∘L L₃
  have hT₁₂ := isHilbertSchmidt_pullbackOp_comp_resolventPowLift O L hL_pos hL_symm hL_nonneg T φ
    hT hf hd hε N₁ N₂ hk₁ hk₂ hk₁₂
  have hL : (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ((globalInclusion O (Int.natCast_nonneg ((d + d) * (N₁ + N₂))) ∘L L₁').adjoint ∘L
        (pullbackOp O T φ hT hf hk₁₂ ∘L L₁₂)).operatorTrace :=
    (operatorTrace_pullbackResolvent_comm O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
      N₁ N₂ N₃ hk₁ hk₂ hk₃ hk₁₂ hkN).trans
    (congrArg ContinuousLinearMap.operatorTrace (congrArg₂ ContinuousLinearMap.comp
      (congrArg ContinuousLinearMap.adjoint
        (resolventPowOp_eq_comp_globalInclusion O L hL_pos hL_symm hL_nonneg hd hε hle)) rfl))
  refine hL.trans ((operatorTrace_pullbackOp_comp_eq_integral O T φ hT hf hk₁₂ L₁' L₁₂ hT₁₂).trans
    (pullbackResolvent_integral_congr O φ hk₁₂ hk₁₂ hk₃ hk₁₂ L₁' L₁₂ L₃ L₁₂
      (fun i y ↦ ?_) fun _ _ ↦ rfl))
  ext1 u; exact evRecover_globalInclusion O hk₁₂ hkle i y (L₃ u)

include hk₁ hk₂ in
/-- Chartwise integral formula for the trace of
`pullbackOp ∘L resolventPowLift ... ((N₁ + N₂) + N₃)` whenever `N₁`, `N₂`, and `N₃` clear the
Sobolev regularity threshold `finrank ℝ E < 2 * ((2d) * Nᵢ)`. -/
theorem operatorTrace_pullbackResolvent_eq_integral :
    (pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)).operatorTrace =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m,
            (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                  ((liftMatCLM O φ i j (A.csymm i y) ∘L
                    (evRecover O hk₁₂ j (A.cmap j x) ∘L
                      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N₁ + N₂)) ∘L
                    (evRecover O hk₃ i y ∘L
                      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N₃).adjoint).toLinearMap))
              (f (A.csymm i y)) := by
  rcases le_total N₃ (N₁ + N₂) with hle | hle
  · exact operatorTrace_pullbackResolvent_of_le O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
      N₁ N₂ N₃ hk₁ hk₂ hk₃ hk₁₂ hkN hle
  · exact operatorTrace_pullbackResolvent_of_ge O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
      N₁ N₂ N₃ hk₁ hk₂ hk₃ hk₁₂ hkN hle

end PullbackIntegral

/-! ### Compactness and Smooth Eigenfunctions of `resolventOp` -/

private theorem resolventOp_eq_resolventPowOp_one (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    resolventOp O L hL_pos hL_symm hL_nonneg hε =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε 1 := by
  rw [resolventPowOp_succ, resolventPowOp_zero, comp_id]

private theorem isCompactOperator_resolventOp (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    IsCompactOperator (resolventOp O L hL_pos hL_symm hL_nonneg hε) := by
  rw [resolventOp_eq_resolventPowOp_one O L hL_pos hL_symm hL_nonneg hd hε, resolventPowOp_eq]
  have hlt : (0 : ℤ) < (((d + d) * 1 : ℕ) : ℤ) := by omega
  exact (isCompactOperator_globalInclusion O hlt).comp_clm
    (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε 1)

private theorem resolventOp_injective (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (resolventOp O L hL_pos hL_symm hL_nonneg hε) := by
  intro u₁ u₂ h
  have hcompat : ∀ u : GlobalSobolev O 0,
      globalInclusion O (Int.natCast_nonneg ((d + d) + 0))
          ((resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).symm u) =
        resolventOp O L hL_pos hL_symm hL_nonneg hε u := fun u ↦ by
    simpa only [globalInclusion_self] using
      resolventStepEquiv_symm_compat O L hL_pos hL_symm hL_nonneg hd hε 0 u
  rw [← hcompat u₁, ← hcompat u₂] at h
  exact (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).symm.injective
    (globalInclusion_injective O (Int.natCast_nonneg ((d + d) + 0)) h)

private theorem resolventPow_smooth_eigen (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {s : ComplexPair (Cₛ^∞⟮I; F, V⟯)} {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : ComplexPair.map L.1 s = (lam : ℂ) • s) :
    let r : ℝ := (1 + ε ^ (2 * d) * lam)⁻¹
    resolventOp O L hL_pos hL_symm hL_nonneg hε (chartEmbedGlobal O 0 s) =
        (r : ℂ) • chartEmbedGlobal O 0 s ∧
      ∀ N : ℕ,
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N (chartEmbedGlobal O 0 s) =
            ((r ^ N : ℝ) : ℂ) • chartEmbedGlobal O 0 s ∧
          resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N (chartEmbedGlobal O 0 s) =
            ((r ^ N : ℝ) : ℂ) • chartEmbedGlobal O (((d + d) * N : ℕ) : ℤ) s := by
  intro r
  have hdenom : 0 < 1 + ε ^ (2 * d) * lam := by positivity
  have hR1 : resolventOp O L hL_pos hL_symm hL_nonneg hε (chartEmbedGlobal O 0 s) =
      (r : ℂ) • chartEmbedGlobal O 0 s := by
    have hstep : resolventStepOp O L ε 0
        ((r : ℂ) • chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) = chartEmbedGlobal O 0 s := by
      have hlin : s + (((ε ^ (2 * d) : ℝ) : ℂ) * (lam : ℂ)) • s =
          (1 + ((ε ^ (2 * d) : ℝ) : ℂ) * (lam : ℂ)) • s := by
        rw [add_smul, one_smul]
      rw [map_smul, resolventStepOp_zero_chartEmbedGlobal, hs, smul_smul, hlin,
        map_smul, smul_smul]
      have hmul : (r : ℂ) * (1 + ((ε ^ (2 * d) : ℝ) : ℂ) * (lam : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hdenom.ne', Complex.ofReal_one]
      rw [hmul, one_smul]
    have hsymm : (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).symm
        (chartEmbedGlobal O 0 s) = (r : ℂ) • chartEmbedGlobal O (((d + d) + 0 : ℕ) : ℤ) s := by
      apply (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, resolventStepEquiv_apply]
      exact hstep.symm
    have hcompat := resolventStepEquiv_symm_compat O L hL_pos hL_symm hL_nonneg hd hε 0
      (chartEmbedGlobal O 0 s)
    rw [globalInclusion_self, hsymm, map_smul, globalInclusion_chartEmbedGlobal] at hcompat
    exact hcompat.symm
  refine ⟨hR1, fun N ↦ ?_⟩
  have hpow : resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N (chartEmbedGlobal O 0 s) =
      ((r ^ N : ℝ) : ℂ) • chartEmbedGlobal O 0 s := by
    induction N with
    | zero =>
      rw [resolventPowOp_zero, id_apply, pow_zero, Complex.ofReal_one, one_smul]
    | succ N ih =>
      rw [resolventPowOp_succ, comp_apply, ih, map_smul, hR1, smul_smul, ← Complex.ofReal_mul,
        pow_succ]
  refine ⟨hpow, ?_⟩
  refine globalInclusion_injective O (Int.natCast_nonneg ((d + d) * N)) ?_
  rw [map_smul, globalInclusion_chartEmbedGlobal, ← hpow, resolventPowOp_eq, comp_apply]

private theorem resolventOp_eigen_real_bounds (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {u : GlobalSobolev O 0} {ν : ℂ} (hν0 : ν ≠ 0) (hu : ‖u‖ = 1)
    (hev : resolventOp O L hL_pos hL_symm hL_nonneg hε u = ν • u) :
    ν = (ν.re : ℂ) ∧ 0 < ν.re ∧ ν.re ≤ 1 := by
  have hreal : ν = (ν.re : ℂ) := by
    have hsym := inner_resolventOp_symm O L hL_pos hL_symm hL_nonneg hε u u
    rw [hev, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hsym
    simp only [one_pow, map_one, mul_one] at hsym
    exact (Complex.conj_eq_iff_re.mp hsym).symm
  set r : ℝ := ν.re
  have hr_ne : r ≠ 0 := fun hr0 ↦ hν0 (by rw [hreal, hr0, Complex.ofReal_zero])
  have hev_r : resolventOp O L hL_pos hL_symm hL_nonneg hε u = (r : ℂ) • u := by
    rw [← hreal]; exact hev
  let v : GlobalSobolev O (((d + d) + 0 : ℕ) : ℤ) :=
    (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).symm u
  have hv_inc : globalInclusion O (Int.natCast_nonneg (d + d)) v = (r : ℂ) • u := by
    have hcompat := resolventStepEquiv_symm_compat O L hL_pos hL_symm hL_nonneg hd hε 0 u
    rw [globalInclusion_self] at hcompat
    exact hcompat.trans hev_r
  have hv_step : resolventStepOp O L ε 0 v = u := by
    have h := (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).apply_symm_apply u
    rw [resolventStepEquiv_apply] at h
    exact h
  set q : ℝ :=
    (inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) v) (laplacianOp O L 0 v)).re
  have hinner_eq : r = r ^ 2 + ε ^ (2 * d) * q := by
    have h1 : inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) v)
        (resolventStepOp O L ε 0 v) = (r : ℂ) := by
      rw [hv_inc, hv_step, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hu]
      simp
    have h2 : inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) v)
        (resolventStepOp O L ε 0 v) =
        ((r ^ 2 : ℝ) : ℂ) + ((ε ^ (2 * d) : ℝ) : ℂ) *
          inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) v) (laplacianOp O L 0 v) := by
      rw [resolventStepOp_zero_apply, inner_add_right, inner_smul_right]
      congr 1
      rw [hv_inc, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, hu]
      simp [sq]
    have hre := congrArg Complex.re (h1.symm.trans h2)
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have hnn : 0 ≤ q := re_inner_laplacianOp_nonneg O L hL_nonneg v
  have hr_pos : 0 < r := by
    have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have hεp : 0 < ε ^ (2 * d) := pow_pos hε (2 * d)
    linarith [mul_nonneg hεp.le hnn]
  have hr_le : r ≤ 1 := by
    have hεp : 0 < ε ^ (2 * d) := pow_pos hε (2 * d)
    have hle : r ^ 2 ≤ r := by linarith [mul_nonneg hεp.le hnn]
    exact le_of_mul_le_mul_right (by linarith [sq r]) hr_pos
  exact ⟨hreal, hr_pos, hr_le⟩

private theorem resolventOp_eigen_smooth (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {u : GlobalSobolev O 0} {r : ℝ} (hr_pos : 0 < r)
    (hev_r : resolventOp O L hL_pos hL_symm hL_nonneg hε u = (r : ℂ) • u) :
    ∃ s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartEmbedGlobal O 0 s = u ∧
        ComplexPair.map L.1 s = ((((r⁻¹ - 1) / ε ^ (2 * d) : ℝ) : ℂ)) • s := by
  have hpow : ∀ k : ℕ, resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε k u =
      ((r ^ k : ℝ) : ℂ) • u := by
    intro k
    induction k with
    | zero => rw [resolventPowOp_zero, id_apply, pow_zero, Complex.ofReal_one, one_smul]
    | succ k ih =>
      rw [resolventPowOp_succ, comp_apply, ih, map_smul, hev_r, smul_smul, ← Complex.ofReal_mul,
        pow_succ]
  have hlift : ∀ k : ℕ, ∃ uk : GlobalSobolev O (k : ℤ),
      globalInclusion O (Int.natCast_nonneg k) uk = u := by
    intro k
    have hkle : (k : ℤ) ≤ (((d + d) * k : ℕ) : ℤ) := Int.ofNat_le.mpr (by nlinarith)
    refine ⟨(((r ^ k)⁻¹ : ℝ) : ℂ) • globalInclusion O hkle
      (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε k u), ?_⟩
    rw [map_smul, globalInclusion_comp]
    have heq : globalInclusion O (Int.natCast_nonneg ((d + d) * k))
        (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε k u) =
        resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε k u :=
      congrArg (fun T ↦ T u) (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε k).symm
    rw [heq, hpow k, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos hr_pos k).ne',
      Complex.ofReal_one, one_smul]
  obtain ⟨s, hs_emb, -⟩ := exists_chartEmbedGlobal_of_forall_mem_globalSobolev O u hlift
  let v : GlobalSobolev O (((d + d) + 0 : ℕ) : ℤ) :=
    (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).symm u
  have hv_inc : globalInclusion O (Int.natCast_nonneg (d + d)) v = (r : ℂ) • u := by
    have hcompat := resolventStepEquiv_symm_compat O L hL_pos hL_symm hL_nonneg hd hε 0 u
    rw [globalInclusion_self] at hcompat
    exact hcompat.trans hev_r
  have hv_step : resolventStepOp O L ε 0 v = u := by
    have h := (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε 0).apply_symm_apply u
    rw [resolventStepEquiv_apply] at h
    exact h
  have hv_eq : v = (r : ℂ) • chartEmbedGlobal O ((d + d : ℕ) : ℤ) s := by
    refine globalInclusion_injective O (Int.natCast_nonneg (d + d)) ?_
    rw [hv_inc, map_smul, globalInclusion_chartEmbedGlobal, hs_emb]
  refine ⟨s, hs_emb, ?_⟩
  have hstep_s := hv_step
  rw [hv_eq, map_smul, resolventStepOp_zero_chartEmbedGlobal, ← hs_emb, ← map_smul] at hstep_s
  have hraw := chartEmbedGlobal_injective O 0 hstep_s
  have hraw2 : s + ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map L.1 s = ((r⁻¹ : ℝ) : ℂ) • s := by
    have h1 := congrArg (fun x ↦ ((r⁻¹ : ℝ) : ℂ) • x) hraw
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one,
      one_smul] at h1
    exact h1
  have hsub : ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map L.1 s = (((r⁻¹ - 1 : ℝ) : ℂ)) • s := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← hraw2, add_sub_cancel_left]
  have hεne : (ε ^ (2 * d) : ℝ) ≠ 0 := (pow_pos hε (2 * d)).ne'
  have hdiv := congrArg (fun x ↦ (((ε ^ (2 * d))⁻¹ : ℝ) : ℂ) • x) hsub
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hεne, Complex.ofReal_one, one_smul,
    smul_smul, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv] at hdiv
  exact hdiv

private theorem exists_smooth_eigenvector_of_resolventOp (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {u : GlobalSobolev O 0} {ν : ℂ} (hν0 : ν ≠ 0) (hu : ‖u‖ = 1)
    (hev : resolventOp O L hL_pos hL_symm hL_nonneg hε u = ν • u) :
    ν = (ν.re : ℂ) ∧ 0 < ν.re ∧ ν.re ≤ 1 ∧
      (∃ s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
        chartEmbedGlobal O 0 s = u ∧
          ComplexPair.map L.1 s = ((((ν.re)⁻¹ - 1) / ε ^ (2 * d) : ℝ) : ℂ) • s) ∧
      (ν.re = 1 ↔ u ∈ laplacianKer O L) ∧
      (ν.re < 1 → u ∈ (laplacianKer O L)ᗮ) := by
  obtain ⟨hreal, hr_pos, hr_le⟩ :=
    resolventOp_eigen_real_bounds O L hL_pos hL_symm hL_nonneg hd hε hν0 hu hev
  have hev_r : resolventOp O L hL_pos hL_symm hL_nonneg hε u = (ν.re : ℂ) • u := by
    rw [← hreal]; exact hev
  obtain ⟨s, hs_emb, hs_eig⟩ :=
    resolventOp_eigen_smooth O L hL_pos hL_symm hL_nonneg hd hε hr_pos hev_r
  have hker_iff : ν.re = 1 ↔ u ∈ laplacianKer O L := by
    constructor
    · intro hr1
      have hLs0 : ComplexPair.map L.1 s = 0 := by
        rw [hs_eig, hr1, inv_one, sub_self, zero_div, Complex.ofReal_zero, zero_smul]
      rw [mem_laplacianKer_iff, ← hs_emb, diffOpSobolev_chartEmbedGlobal, hLs0, map_zero]
    · intro huk
      have hfix := resolventOp_of_mem_ker O L hL_pos hL_symm hL_nonneg hε huk
      rw [hev_r] at hfix
      have hsub : (((ν.re - 1 : ℝ) : ℂ)) • u = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, hfix, sub_self]
      have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
      rcases smul_eq_zero.mp hsub with hc | h0
      · linarith [Complex.ofReal_eq_zero.mp hc]
      · exact absurd h0 hu0
  have horth : ν.re < 1 → u ∈ (laplacianKer O L)ᗮ := by
    intro hrlt
    rw [Submodule.mem_orthogonal]
    intro k hk
    have h1 : inner ℂ k u = (ν.re : ℂ) * inner ℂ k u := by
      calc inner ℂ k u = inner ℂ (resolventOp O L hL_pos hL_symm hL_nonneg hε k) u := by
              rw [resolventOp_of_mem_ker O L hL_pos hL_symm hL_nonneg hε hk]
        _ = inner ℂ k (resolventOp O L hL_pos hL_symm hL_nonneg hε u) :=
              inner_resolventOp_symm O L hL_pos hL_symm hL_nonneg hε k u
        _ = (ν.re : ℂ) * inner ℂ k u := by rw [hev_r, inner_smul_right]
    have h2 : (((1 - ν.re : ℝ) : ℂ)) * inner ℂ k u = 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
  exact ⟨hreal, hr_pos, hr_le, ⟨s, hs_emb, hs_eig⟩, hker_iff, horth⟩

private theorem pullbackOp_resolventPowLift_comp_mem_traceClass
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (φ : ∀ x, V (f x) →ₗ[ℝ] V x)
    (hT : ∀ s x, T s x = φ x (s (f x))) (hf : Continuous f) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (N₁ N₂ N₃ : ℕ)
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₂ : ℕ) : ℤ) : ℝ))
    (hk₃ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₃ : ℕ) : ℤ) : ℝ))
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * ((N₁ + N₂) + N₃) : ℕ) : ℤ) : ℝ))
    (Q : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0) :
    ((pullbackOp O T φ hT hf hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε ((N₁ + N₂) + N₃)) ∘L Q) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule := by
  have hk₁₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * (N₁ + N₂) : ℕ) : ℤ) : ℝ) :=
    hk₁.trans_le (by
      have hle : (d + d) * N₁ ≤ (d + d) * (N₁ + N₂) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hleR : (((d + d) * N₁ : ℕ) : ℝ) ≤ (((d + d) * (N₁ + N₂) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa using mul_le_mul_of_nonneg_left hleR (by norm_num : (0 : ℝ) ≤ 2))
  have hfac := pullbackOp_comp_resolventPowLift_add O L hL_pos hL_symm hL_nonneg T φ hT hf hd hε
    (N₁ + N₂) N₃ hk₁₂ hkN
  rw [hfac, comp_assoc]
  exact (isHilbertSchmidt_pullbackOp_comp_resolventPowLift O L hL_pos hL_symm hL_nonneg T φ hT hf
    hd hε N₁ N₂ hk₁ hk₂ hk₁₂).comp_mem_traceClass
    ((isHilbertSchmidt_resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N₃ hk₃).comp_right Q)

end ResolventOps

/-! ### Spectral Cancellation of Nonzero Modes -/

omit [BoundarylessManifold I M] in
private theorem inner_chartEmbedGlobal_D_apply (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s₁ s₂ : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    inner ℂ (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s₁))
        (chartEmbedGlobal OW 0 (ComplexPair.map D.1 s₂)) =
      inner ℂ (chartEmbedGlobal OV 0 (ComplexPair.map (laplacianV OV OW D).1 s₁))
        (chartEmbedGlobal OV 0 s₂) := by
  have h := inner_diffOpSobolev_formalAdjoint OV OW D
    (chartEmbedGlobal OV (d : ℤ) s₂) (chartEmbedGlobal OW (d : ℤ) (ComplexPair.map D.1 s₁))
  simp only [diffOpSobolev_chartEmbedGlobal, globalInclusion_chartEmbedGlobal] at h
  have hLV : ComplexPair.map (formalAdjointOp OV OW D).1 (ComplexPair.map D.1 s₁) =
      ComplexPair.map (laplacianV OV OW D).1 s₁ := by
    refine ComplexPair.ext ?_ ?_ <;>
      simp [ComplexPair.map_re, ComplexPair.map_im, laplacianV_coe]
  rw [hLV] at h
  have hconj := congrArg (starRingEnd ℂ) h
  simpa only [inner_conj_symm] using hconj

section SupertraceDecomp

variable (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
  (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
  (hD : IsEllipticDifferentialOperator D) (hd : 0 < d)

include hd in
private theorem eigen_W_mode_props {ε : ℝ} (hε : 0 < ε)
    {sV : ComplexPair (Cₛ^∞⟮I; F, V⟯)} {lam : ℝ} (hlam : 0 < lam)
    (heig : ComplexPair.map (laplacianV OV OW D).1 sV = (lam : ℂ) • sV) :
    let LW := laplacianW OV OW D
    let sW : ComplexPair (Cₛ^∞⟮I; G, W⟯) :=
      (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 sV
    ComplexPair.map LW.1 sW = (lam : ℂ) • sW ∧
      resolventOp OW LW (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
        (laplacianW_nonneg OV OW D) hε (chartEmbedGlobal OW 0 sW) =
        (((1 + ε ^ (2 * d) * lam)⁻¹ : ℝ) : ℂ) • chartEmbedGlobal OW 0 sW ∧
      chartEmbedGlobal OW 0 sW ∈ (laplacianKer OW LW)ᗮ := by
  intro LW sW
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  have hsW_eig : ComplexPair.map LW.1 sW = (lam : ℂ) • sW := by
    have hLW_D : ComplexPair.map LW.1 (ComplexPair.map D.1 sV) =
        ComplexPair.map D.1 (ComplexPair.map (laplacianV OV OW D).1 sV) := by
      refine ComplexPair.ext ?_ ?_ <;>
        simp [LW, ComplexPair.map_re, ComplexPair.map_im, laplacianV_coe, laplacianW_coe]
    dsimp only [sW]
    rw [map_smul, hLW_D, heig, map_smul, smul_comm]
  have hfVec_eig := (resolventPow_smooth_eigen OW LW hWpos hWsym hWnn hd hε hlam.le hsW_eig).1
  refine ⟨hsW_eig, hfVec_eig, ?_⟩
  rw [Submodule.mem_orthogonal]
  intro k hk
  set r : ℝ := (1 + ε ^ (2 * d) * lam)⁻¹
  have hrlt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos (pow_pos hε (2 * d)) hlam])
  have h1 : inner ℂ k (chartEmbedGlobal OW 0 sW) =
      (r : ℂ) * inner ℂ k (chartEmbedGlobal OW 0 sW) := by
    calc inner ℂ k (chartEmbedGlobal OW 0 sW)
        = inner ℂ (resolventOp OW LW hWpos hWsym hWnn hε k) (chartEmbedGlobal OW 0 sW) := by
            rw [resolventOp_of_mem_ker OW LW hWpos hWsym hWnn hε hk]
      _ = inner ℂ k (resolventOp OW LW hWpos hWsym hWnn hε (chartEmbedGlobal OW 0 sW)) :=
            inner_resolventOp_symm OW LW hWpos hWsym hWnn hε k _
      _ = (r : ℂ) * inner ℂ k (chartEmbedGlobal OW 0 sW) := by rw [hfVec_eig, inner_smul_right]
  have h2 : (((1 - r : ℝ) : ℂ)) * inner ℂ k (chartEmbedGlobal OW 0 sW) = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))

omit [BoundarylessManifold I M] in
private theorem eigen_W_inner_eq {s₁ s₂ : ComplexPair (Cₛ^∞⟮I; F, V⟯)} {lam₁ lam₂ : ℝ}
    (heig₁ : ComplexPair.map (laplacianV OV OW D).1 s₁ = (lam₁ : ℂ) • s₁) :
    inner ℂ (chartEmbedGlobal OW 0 ((((Real.sqrt lam₁)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 s₁))
        (chartEmbedGlobal OW 0 ((((Real.sqrt lam₂)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 s₂)) =
      ((((Real.sqrt lam₁)⁻¹ * (Real.sqrt lam₂)⁻¹ * lam₁ : ℝ) : ℂ)) *
        inner ℂ (chartEmbedGlobal OV 0 s₁) (chartEmbedGlobal OV 0 s₂) := by
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_chartEmbedGlobal_D_apply OV OW D, heig₁, map_smul, inner_smul_left, Complex.conj_ofReal]
  simp only [← mul_assoc, ← Complex.ofReal_mul]

private theorem resolventOp_mem_ker_of_formalAdjoint_eq_zero {ε : ℝ} (hε : 0 < ε)
    (w : GlobalSobolev OW 0) :
    let LW := laplacianW OV OW D
    let hWpos := laplacianW_pos OV OW D hD
    let hWsym := atlasIntegral_laplacianW_symm OV OW D
    let hWnn := laplacianW_nonneg OV OW D
    let vw : GlobalSobolev OW (((d + d) + 0 : ℕ) : ℤ) :=
      (resolventStepEquiv OW LW hWpos hWsym hWnn hd hε 0).symm w
    let vwd : GlobalSobolev OW (d : ℤ) :=
      globalInclusion OW (by omega : (d : ℤ) ≤ ((d + d : ℕ) : ℤ)) vw
    globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
        (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) vwd) = 0 →
      resolventOp OW LW hWpos hWsym hWnn hε w ∈ laplacianKer OW LW := by
  intro LW hWpos hWsym hWnn vw vwd hz₀_zero
  have hvw_inc : globalInclusion OW (Int.natCast_nonneg (d + d)) vw =
      resolventOp OW LW hWpos hWsym hWnn hε w := by
    have h := resolventStepEquiv_symm_compat OW LW hWpos hWsym hWnn hd hε 0 w
    rw [globalInclusion_self] at h
    exact h
  have hDadj_vwd : lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) vwd = 0 :=
    globalInclusion_injective OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
      (by rw [map_zero]; exact hz₀_zero)
  have hDadj_vw : lefDiffOpSob OW OV (formalAdjointOp OV OW D) ((d + d : ℕ) : ℤ) vw = 0 := by
    refine globalInclusion_injective OV
      (by omega : (d : ℤ) - (d : ℤ) ≤ ((d + d : ℕ) : ℤ) - (d : ℤ)) ?_
    rw [map_zero]
    have hcomm_inc := congrArg (fun T ↦ T vw)
      (globalInclusion_comp_diffOpSobolev OW OV (formalAdjointOp OV OW D)
        (by omega : (d : ℤ) ≤ ((d + d : ℕ) : ℤ)))
    simpa only [comp_apply, vwd, hDadj_vwd] using hcomm_inc
  have hLW_vw : lefDiffOpSob OW OW LW ((d + d : ℕ) : ℤ) vw = 0 := by
    have hLW_eq : LW = ⟨D.1.comp (formalAdjointOp OV OW D).1,
        comp_mem_differentialOperators D.2 (formalAdjointOp OV OW D).2⟩ := by
      apply Subtype.ext
      exact laplacianW_coe OV OW D
    have hcomp := congrArg (fun T ↦ T vw)
      (diffOpSobolev_comp OW OV OW (formalAdjointOp OV OW D) D ((d + d : ℕ) : ℤ))
    simp only [comp_apply, hDadj_vw, map_zero] at hcomp
    rw [hLW_eq]
    exact globalInclusion_injective OW
      (by omega : ((d + d : ℕ) : ℤ) - (d : ℤ) - (d : ℤ) ≤ ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))
      (by rw [map_zero]; exact hcomp.symm)
  rw [mem_laplacianKer_iff, ← hvw_inc]
  have hcomm_inc := congrArg (fun T ↦ T vw)
    (globalInclusion_comp_diffOpSobolev OW OW LW (Int.natCast_nonneg (d + d)))
  simp only [comp_apply, hLW_vw, map_zero] at hcomm_inc
  exact hcomm_inc.symm

include hD hd in
private theorem eigen_W_ortho_eq_bot {ε : ℝ} (hε : 0 < ε)
    {ιV : Type*} (bV : HilbertBasis ιV ℂ (GlobalSobolev OV 0))
    (rV : ιV → ℝ) (secV : ιV → ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (hrV_pos : ∀ x, 0 < rV x) (hrV_le : ∀ x, rV x ≤ 1)
    (hsecV_emb : ∀ x, chartEmbedGlobal OV 0 (secV x) = bV x)
    (hsecV_eig : ∀ x, ComplexPair.map (laplacianV OV OW D).1 (secV x) =
      ((((rV x)⁻¹ - 1) / ε ^ (2 * d) : ℝ) : ℂ) • secV x)
    (w : GlobalSobolev OW 0)
    (hw_ker : w ∈ (laplacianKer OW (laplacianW OV OW D))ᗮ)
    (hw_pos : ∀ x : {x : ιV | rV x < 1},
      inner ℂ (chartEmbedGlobal OW 0
        ((((Real.sqrt (((rV x.1)⁻¹ - 1) / ε ^ (2 * d)))⁻¹ : ℝ) : ℂ) •
          ComplexPair.map D.1 (secV x.1))) w = 0) :
    w = 0 := by
  let LW := laplacianW OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  let R_W := resolventOp OW LW hWpos hWsym hWnn hε
  let vw : GlobalSobolev OW (((d + d) + 0 : ℕ) : ℤ) :=
    (resolventStepEquiv OW LW hWpos hWsym hWnn hd hε 0).symm w
  have hvw_inc : globalInclusion OW (Int.natCast_nonneg (d + d)) vw = R_W w := by
    have h := resolventStepEquiv_symm_compat OW LW hWpos hWsym hWnn hd hε 0 w
    rw [globalInclusion_self] at h
    exact h
  let vwd : GlobalSobolev OW (d : ℤ) :=
    globalInclusion OW (by omega : (d : ℤ) ≤ ((d + d : ℕ) : ℤ)) vw
  let z₀ : GlobalSobolev OV 0 :=
    globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
      (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) vwd)
  have hz₀_zero : z₀ = 0 := by
    apply bV.repr.injective
    ext x
    rw [map_zero, bV.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
    have hinner_z : inner ℂ (bV x) z₀ =
        inner ℂ (chartEmbedGlobal OW 0 (ComplexPair.map D.1 (secV x))) (R_W w) := by
      rw [← hsecV_emb x, ← globalInclusion_chartEmbedGlobal OV (Int.natCast_nonneg d) (secV x),
        show inner ℂ (globalInclusion OV (Int.natCast_nonneg d)
            (chartEmbedGlobal OV (d : ℤ) (secV x))) z₀ =
          inner ℂ (globalInclusion OW (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
            (lefDiffOpSob OV OW D (d : ℤ) (chartEmbedGlobal OV (d : ℤ) (secV x))))
            (globalInclusion OW (Int.natCast_nonneg d) vwd) from
          (inner_diffOpSobolev_formalAdjoint OV OW D
            (chartEmbedGlobal OV (d : ℤ) (secV x)) vwd).symm]
      rw [diffOpSobolev_chartEmbedGlobal, globalInclusion_chartEmbedGlobal]
      congr 1
      dsimp only [vwd]
      rw [globalInclusion_comp, hvw_inc]
    rw [hinner_z]
    by_cases hlt : rV x < 1
    · let lam : ℝ := ((rV x)⁻¹ - 1) / ε ^ (2 * d)
      have hlam_pos : 0 < lam := div_pos (by linarith [(one_lt_inv₀ (hrV_pos x)).mpr hlt])
        (pow_pos hε (2 * d))
      have hprop := eigen_W_mode_props OV OW D hD hd hε hlam_pos (hsecV_eig x)
      let fVecx := chartEmbedGlobal OW 0
        ((((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 (secV x))
      have hDs : chartEmbedGlobal OW 0 (ComplexPair.map D.1 (secV x)) =
          ((Real.sqrt lam : ℝ) : ℂ) • fVecx := by
        dsimp only [fVecx]
        rw [map_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam_pos).ne', Complex.ofReal_one, one_smul]
      rw [hDs, inner_smul_left, Complex.conj_ofReal,
        ← inner_resolventOp_symm OW LW hWpos hWsym hWnn hε, hprop.2.1, inner_smul_left,
        Complex.conj_ofReal, hw_pos ⟨x, hlt⟩, mul_zero, mul_zero]
    · have hr1 : rV x = 1 := le_antisymm (hrV_le x) (not_lt.mp hlt)
      have hLV0 : ComplexPair.map (laplacianV OV OW D).1 (secV x) = 0 := by
        rw [hsecV_eig x, hr1, inv_one, sub_self, zero_div, Complex.ofReal_zero, zero_smul]
      have hD0 : ComplexPair.map D.1 (secV x) = 0 := by
        refine ComplexPair.ext ?_ ?_
        · exact (laplacianV_apply_eq_zero_iff OV OW D (secV x).re).mp
            (congrArg ComplexPair.re hLV0)
        · exact (laplacianV_apply_eq_zero_iff OV OW D (secV x).im).mp
            (congrArg ComplexPair.im hLV0)
      rw [hD0, map_zero, inner_zero_left]
  have hRW_ker : R_W w ∈ laplacianKer OW LW :=
    resolventOp_mem_ker_of_formalAdjoint_eq_zero OV OW D hD hd hε w hz₀_zero
  have hRW_orth : R_W w ∈ (laplacianKer OW LW)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← inner_resolventOp_symm OW LW hWpos hWsym hWnn hε,
      resolventOp_of_mem_ker OW LW hWpos hWsym hWnn hε hk]
    exact (Submodule.mem_orthogonal _ _).mp hw_ker k hk
  have hRW0 : R_W w = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hRW_orth _ hRW_ker)
  exact resolventOp_injective OW LW hWpos hWsym hWnn hd hε (by rw [map_zero]; exact hRW0)

private theorem eigen_mode_inner_eq {ε : ℝ} (hε : 0 < ε)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hf : Continuous f) (N : ℕ)
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ))
    {sV : ComplexPair (Cₛ^∞⟮I; F, V⟯)} {lam : ℝ} (hlam : 0 < lam)
    (heig : ComplexPair.map (laplacianV OV OW D).1 sV = (lam : ℂ) • sV) :
    inner ℂ (chartEmbedGlobal OV 0 sV)
        ((pullbackOp OV Tpos φV hTpos hf hkN ∘L
          resolventPowLift OV (laplacianV OV OW D) (laplacianV_pos OV OW D hD)
            (atlasIntegral_laplacianV_symm OV OW D) (laplacianV_nonneg OV OW D) hd hε N)
          (chartEmbedGlobal OV 0 sV)) =
      inner ℂ (chartEmbedGlobal OW 0
          ((((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 sV))
        ((pullbackOp OW Tneg φW hTneg hf hkN ∘L
          resolventPowLift OW (laplacianW OV OW D) (laplacianW_pos OV OW D hD)
            (atlasIntegral_laplacianW_symm OV OW D) (laplacianW_nonneg OV OW D) hd hε N)
          (chartEmbedGlobal OW 0
            ((((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 sV))) := by
  let LV := laplacianV OV OW D
  let LW := laplacianW OV OW D
  let sW : ComplexPair (Cₛ^∞⟮I; G, W⟯) :=
    (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • ComplexPair.map D.1 sV
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hVnn := laplacianV_nonneg OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  have hsW_eig := (eigen_W_mode_props OV OW D hD hd hε hlam heig).1
  have hVlift := ((resolventPow_smooth_eigen OV LV hVpos hVsym hVnn hd hε hlam.le heig).2 N).2
  have hWlift := ((resolventPow_smooth_eigen OW LW hWpos hWsym hWnn hd hε hlam.le hsW_eig).2 N).2
  have hL : (pullbackOp OV Tpos φV hTpos hf hkN ∘L
        resolventPowLift OV LV hVpos hVsym hVnn hd hε N) (chartEmbedGlobal OV 0 sV) =
      ((((1 + ε ^ (2 * d) * lam)⁻¹ ^ N : ℝ) : ℂ)) •
        chartEmbedGlobal OV 0 (ComplexPair.map Tpos sV) := by
    rw [comp_apply, hVlift, map_smul, pullbackOp_chartEmbedGlobal]
  have hR : (pullbackOp OW Tneg φW hTneg hf hkN ∘L
        resolventPowLift OW LW hWpos hWsym hWnn hd hε N) (chartEmbedGlobal OW 0 sW) =
      ((((1 + ε ^ (2 * d) * lam)⁻¹ ^ N : ℝ) : ℂ)) •
        chartEmbedGlobal OW 0 (ComplexPair.map Tneg sW) := by
    rw [comp_apply, hWlift, map_smul, pullbackOp_chartEmbedGlobal]
  rw [hL, hR, inner_smul_right, inner_smul_right]
  congr 1
  dsimp only [sW]
  rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hTD : ComplexPair.map Tneg (ComplexPair.map D.1 sV) =
      ComplexPair.map D.1 (ComplexPair.map Tpos sV) := by
    refine ComplexPair.ext ?_ ?_
    · exact LinearMap.congr_fun hcomm sV.re
    · exact LinearMap.congr_fun hcomm sV.im
  rw [hTD, inner_chartEmbedGlobal_D_apply OV OW D, heig, map_smul, inner_smul_left,
    Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hsq : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * lam = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le, inv_mul_cancel₀ hlam.ne']
  rw [hsq, Complex.ofReal_one, one_mul]

private theorem exists_hilbertBasis_sum_subspace {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (K : Submodule ℂ H') [FiniteDimensional ℂ K]
    {ι : Type*} (fVec : ι → H')
    (hf_orth : ∀ x, fVec x ∈ Kᗮ)
    (hf_on : Orthonormal ℂ fVec)
    (hcomp : ∀ w : H', w ∈ Kᗮ → (∀ x, inner ℂ (fVec x) w = 0) → w = 0) :
    ∃ bW : HilbertBasis (Fin (Module.finrank ℂ K) ⊕ ι) ℂ H',
      (∀ j, bW (Sum.inl j) ∈ K) ∧
      (∀ x, bW (Sum.inr x) = fVec x ∧ bW (Sum.inr x) ∈ Kᗮ) := by
  classical
  let eK := stdOrthonormalBasis ℂ K
  let wVec : Fin (Module.finrank ℂ K) ⊕ ι → H' := Sum.elim (fun j ↦ (eK j : H')) fVec
  have hwVec_on : Orthonormal ℂ wVec := by
    rw [orthonormal_iff_ite]
    rintro (j₁ | x₁) (j₂ | x₂)
    · simp only [wVec, Sum.elim_inl, Sum.inl.injEq]
      exact (orthonormal_iff_ite.mp eK.orthonormal) j₁ j₂
    · simp only [wVec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal _ _).mp (hf_orth x₂) _ (eK j₁).2
    · simp only [wVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp (hf_orth x₁) _ (eK j₂).2, map_zero]
    · simp only [wVec, Sum.elim_inr, Sum.inr.injEq]
      exact (orthonormal_iff_ite.mp hf_on) x₁ x₂
  have hwVec_complete : (Submodule.span ℂ (Set.range wVec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_ker : w ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro k hk
      have hk_eq : k = ∑ j, inner ℂ (eK j) ⟨k, hk⟩ • (eK j : H') := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, eK.repr_apply_apply] using
          congrArg Subtype.val (eK.sum_repr ⟨k, hk⟩).symm
      rw [hk_eq, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : inner ℂ (eK j : H') w = 0 :=
        (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
      rw [inner_smul_left, hj0, mul_zero]
    exact hcomp w hw_ker fun x ↦
      (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨Sum.inr x, rfl⟩)
  let bW := HilbertBasis.mkOfOrthogonalEqBot hwVec_on hwVec_complete
  refine ⟨bW, fun j ↦ ?_, fun x ↦ ?_⟩
  · have h : bW (Sum.inl j) = (eK j : H') := by
      simpa only [bW, wVec, Sum.elim_inl] using
        congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hwVec_on hwVec_complete) (Sum.inl j)
    rw [h]; exact (eK j).2
  · have h : bW (Sum.inr x) = fVec x := by
      simpa only [bW, wVec, Sum.elim_inr] using
        congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hwVec_on hwVec_complete) (Sum.inr x)
    exact ⟨h, by rw [h]; exact hf_orth x⟩

include hD hd in
private theorem exists_W_hilbertBasis {ε : ℝ} (hε : 0 < ε)
    {ιV : Type*} (bV : HilbertBasis ιV ℂ (GlobalSobolev OV 0))
    (rV : ιV → ℝ) (secV : ιV → ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (hrV_pos : ∀ x, 0 < rV x) (hrV_le : ∀ x, rV x ≤ 1)
    (hsecV_emb : ∀ x, chartEmbedGlobal OV 0 (secV x) = bV x)
    (hsecV_eig : ∀ x, ComplexPair.map (laplacianV OV OW D).1 (secV x) =
      ((((rV x)⁻¹ - 1) / ε ^ (2 * d) : ℝ) : ℂ) • secV x) :
    let LW := laplacianW OV OW D
    let PosSet : Set ιV := {x : ιV | rV x < 1}
    let fVec : PosSet → GlobalSobolev OW 0 := fun x ↦
      chartEmbedGlobal OW 0
        ((((Real.sqrt (((rV x.1)⁻¹ - 1) / ε ^ (2 * d)))⁻¹ : ℝ) : ℂ) •
          ComplexPair.map D.1 (secV x.1))
    ∃ (ιK : Type) (bW : HilbertBasis (ιK ⊕ PosSet) ℂ (GlobalSobolev OW 0)),
      (∀ j : ιK, bW (Sum.inl j) ∈ laplacianKer OW LW) ∧
      (∀ x : PosSet, bW (Sum.inr x) = fVec x ∧ bW (Sum.inr x) ∈ (laplacianKer OW LW)ᗮ) := by
  classical
  intro LW PosSet fVec
  have hWpos := laplacianW_pos OV OW D hD
  have hlamV_pos : ∀ x : PosSet, 0 < ((rV x.1)⁻¹ - 1) / ε ^ (2 * d) := fun x ↦
    div_pos (by linarith [(one_lt_inv₀ (hrV_pos x.1)).mpr x.2]) (pow_pos hε (2 * d))
  have hfVec_orth_ker : ∀ x : PosSet, fVec x ∈ (laplacianKer OW LW)ᗮ := fun x ↦
    (eigen_W_mode_props OV OW D hD hd hε (hlamV_pos x) (hsecV_eig x.1)).2.2
  have hfVec_on : Orthonormal ℂ fVec := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [eigen_W_inner_eq OV OW D (hsecV_eig x.1), hsecV_emb x.1, hsecV_emb y.1]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, bV.orthonormal.1 x.1, one_pow, map_one,
        mul_one]
      have hsq : (Real.sqrt (((rV x.1)⁻¹ - 1) / ε ^ (2 * d)))⁻¹ *
          (Real.sqrt (((rV x.1)⁻¹ - 1) / ε ^ (2 * d)))⁻¹ *
          (((rV x.1)⁻¹ - 1) / ε ^ (2 * d)) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hlamV_pos x).le, inv_mul_cancel₀ (hlamV_pos x).ne']
      rw [hsq, Complex.ofReal_one]
    · simp only [hxy, ↓reduceIte, bV.orthonormal.2 (fun h ↦ hxy (Subtype.ext h)), mul_zero]
  let _ : FiniteDimensional ℂ (laplacianKer OW LW) := finiteDimensional_laplacianKer OW LW hWpos hd
  obtain ⟨bW, h1, h2⟩ := exists_hilbertBasis_sum_subspace (laplacianKer OW LW) fVec
    hfVec_orth_ker hfVec_on (fun w hw_ker hw_pos ↦
      eigen_W_ortho_eq_bot OV OW D hD hd hε bV rV secV hrV_pos hrV_le hsecV_emb hsecV_eig
        w hw_ker hw_pos)
  exact ⟨Fin (Module.finrank ℂ (laplacianKer OW LW)), bW, h1, h2⟩

private theorem operatorTrace_sub_starProjection_eq {ε : ℝ} (hε : 0 < ε)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hf : Continuous f) (N₁ N₂ N₃ : ℕ)
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₂ : ℕ) : ℤ) : ℝ))
    (hk₃ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₃ : ℕ) : ℤ) : ℝ))
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * ((N₁ + N₂) + N₃) : ℕ) : ℤ) : ℝ)) :
    let LV := laplacianV OV OW D
    let LW := laplacianW OV OW D
    let TV_R := pullbackOp OV Tpos φV hTpos hf hkN ∘L
      resolventPowLift OV LV (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
        (laplacianV_nonneg OV OW D) hd hε ((N₁ + N₂) + N₃)
    let TW_R := pullbackOp OW Tneg φW hTneg hf hkN ∘L
      resolventPowLift OW LW (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
        (laplacianW_nonneg OV OW D) hd hε ((N₁ + N₂) + N₃)
    (TV_R ∘L (ContinuousLinearMap.id ℂ _ - (laplacianKer OV LV).starProjection)).operatorTrace =
      (TW_R ∘L
        (ContinuousLinearMap.id ℂ _ - (laplacianKer OW LW).starProjection)).operatorTrace := by
  intro LV LW TV_R TW_R
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hVnn := laplacianV_nonneg OV OW D
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  have hTV_tc := pullbackOp_resolventPowLift_comp_mem_traceClass OV LV hVpos hVsym hVnn Tpos φV
    hTpos hf hd hε N₁ N₂ N₃ hk₁ hk₂ hk₃ hkN
    (ContinuousLinearMap.id ℂ _ - (laplacianKer OV LV).starProjection)
  have hTW_tc := pullbackOp_resolventPowLift_comp_mem_traceClass OW LW hWpos hWsym hWnn Tneg φW
    hTneg hf hd hε N₁ N₂ N₃ hk₁ hk₂ hk₃ hkN
    (ContinuousLinearMap.id ℂ _ - (laplacianKer OW LW).starProjection)
  have hRV_ker : LinearMap.ker
      (resolventOp OV LV hVpos hVsym hVnn hε : GlobalSobolev OV 0 →ₗ[ℂ] GlobalSobolev OV 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (resolventOp_injective OV LV hVpos hVsym hVnn hd hε)
  obtain ⟨sV, bV, nuV, hbV, hnuV0, hevV⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_resolventOp OV LV hVpos hVsym hVnn hd hε)
      (fun u v ↦ inner_resolventOp_symm OV LV hVpos hVsym hVnn hε u v) hRV_ker
  have hspecV : ∀ x : sV,
      nuV x = ((nuV x).re : ℂ) ∧ 0 < (nuV x).re ∧ (nuV x).re ≤ 1 ∧
        (∃ s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
          chartEmbedGlobal OV 0 s = bV x ∧
            ComplexPair.map LV.1 s = ((((nuV x).re⁻¹ - 1) / ε ^ (2 * d) : ℝ) : ℂ) • s) ∧
        ((nuV x).re = 1 ↔ bV x ∈ laplacianKer OV LV) ∧
        ((nuV x).re < 1 → bV x ∈ (laplacianKer OV LV)ᗮ) := fun x ↦ by
    have hbx : bV x = (x : GlobalSobolev OV 0) := congrFun hbV x
    rw [hbx]
    refine exists_smooth_eigenvector_of_resolventOp OV LV hVpos hVsym hVnn hd hε (hnuV0 x)
      (by rw [← hbx]; exact bV.orthonormal.1 x) ?_
    exact Module.End.mem_eigenspace_iff.mp (hevV x).1
  choose secV hsecV_emb hsecV_eig using fun x : sV ↦ (hspecV x).2.2.2.1
  let rV : sV → ℝ := fun x ↦ (nuV x).re
  let PosSet : Set sV := {x : sV | rV x < 1}
  obtain ⟨ιK, bW, hbW_ker, hbW_pos⟩ := exists_W_hilbertBasis OV OW D hD hd hε bV rV secV
    (fun x ↦ (hspecV x).2.1) (fun x ↦ (hspecV x).2.2.1) hsecV_emb hsecV_eig
  refine operatorTrace_sub_starProjection_eq_of_basis (laplacianKer OV LV) (laplacianKer OW LW)
    TV_R TW_R hTV_tc hTW_tc bV PosSet bW
    (fun x hnot ↦ (hspecV x).2.2.2.2.1.mp (le_antisymm (hspecV x).2.2.1 (not_lt.mp hnot)))
    (fun x ↦ (hspecV x.1).2.2.2.2.2 x.2) hbW_ker (fun x ↦ (hbW_pos x).2) fun x ↦ ?_
  rw [(hbW_pos x).1, ← hsecV_emb x.1]
  have hlam : 0 < ((rV x.1)⁻¹ - 1) / ε ^ (2 * d) :=
    div_pos (by linarith [(one_lt_inv₀ (hspecV x.1).2.1).mpr x.2]) (pow_pos hε (2 * d))
  exact eigen_mode_inner_eq OV OW D hD hd hε Tpos Tneg hcomm φV φW hTpos hTneg hf
    ((N₁ + N₂) + N₃) hkN hlam (hsecV_eig x.1)

/-! ### Harmonic Kernel and Cokernel Projection Traces -/

include hD in
private def kerComplexEquivLaplacianKer :
    LinearMap.ker (ComplexPair.map D.1) ≃ₗ[ℂ] laplacianKer OV (laplacianV OV OW D) :=
  let toMap : LinearMap.ker (ComplexPair.map D.1) →ₗ[ℂ] laplacianKer OV (laplacianV OV OW D) :=
    { toFun s := ⟨chartEmbedGlobal OV 0 s.1, by
        have hLV0 : ComplexPair.map (laplacianV OV OW D).1 s.1 = 0 := by
          refine ComplexPair.ext ?_ ?_
          · exact (laplacianV_apply_eq_zero_iff OV OW D s.1.re).mpr
              (congrArg ComplexPair.re (LinearMap.mem_ker.mp s.2))
          · exact (laplacianV_apply_eq_zero_iff OV OW D s.1.im).mpr
              (congrArg ComplexPair.im (LinearMap.mem_ker.mp s.2))
        rw [mem_laplacianKer_iff, diffOpSobolev_chartEmbedGlobal, hLV0, map_zero]⟩
      map_add' s₁ s₂ := by
        ext1
        exact map_add (chartEmbedGlobal OV 0) s₁.1 s₂.1
      map_smul' c s := by
        ext1
        exact map_smul (chartEmbedGlobal OV 0) c s.1 }
  LinearEquiv.ofBijective toMap
    ⟨fun s₁ s₂ h ↦ Subtype.ext (chartEmbedGlobal_injective OV 0 (congrArg Subtype.val h)),
     fun u ↦ by
       obtain ⟨s, ⟨hs1, hs2⟩, -⟩ :=
         exists_chartEmbedGlobal_of_mem_laplacianKer OV (laplacianV OV OW D)
           (laplacianV_pos OV OW D hD) u.2
       have hD0 : ComplexPair.map D.1 s = 0 := by
         refine ComplexPair.ext ?_ ?_
         · exact (laplacianV_apply_eq_zero_iff OV OW D s.re).mp (congrArg ComplexPair.re hs2)
         · exact (laplacianV_apply_eq_zero_iff OV OW D s.im).mp (congrArg ComplexPair.im hs2)
       exact ⟨⟨s, hD0⟩, Subtype.ext hs1⟩⟩

private theorem operatorTrace_comp_starProjection_ker {ε : ℝ} (hε : 0 < ε)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (hTpos : ∀ s x, Tpos s x = φV x (s (f x)))
    (hf : Continuous f) (N : ℕ)
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ)) :
    let LV := laplacianV OV OW D
    let TV_R := pullbackOp OV Tpos φV hTpos hf hkN ∘L
      resolventPowLift OV LV (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
        (laplacianV_nonneg OV OW D) hd hε N
    let _ : FiniteDimensional ℝ (LinearMap.ker D.1) := finiteDimensional_ker_elliptic OV OW D hD hd
    (TV_R ∘L (laplacianKer OV LV).starProjection).operatorTrace =
      (LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) : ℂ) := by
  intro LV TV_R _
  have hVpos := laplacianV_pos OV OW D hD
  have hVsym := atlasIntegral_laplacianV_symm OV OW D
  have hVnn := laplacianV_nonneg OV OW D
  let _ : FiniteDimensional ℂ (laplacianKer OV LV) := finiteDimensional_laplacianKer OV LV hVpos hd
  have hkerC : ∀ s ∈ LinearMap.ker (ComplexPair.map D.1),
      ComplexPair.map Tpos s ∈ LinearMap.ker (ComplexPair.map D.1) := by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    refine ComplexPair.ext ?_ ?_
    · have h1 := LinearMap.congr_fun hcomm s.re
      simp only [LinearMap.comp_apply] at h1
      have hsre : D.1 s.re = 0 := by simpa [ComplexPair.map_re] using congrArg ComplexPair.re hs
      rw [ComplexPair.map_re, ComplexPair.map_re, ← h1, hsre, map_zero]; rfl
    · have h1 := LinearMap.congr_fun hcomm s.im
      simp only [LinearMap.comp_apply] at h1
      have hsim : D.1 s.im = 0 := by simpa [ComplexPair.map_im] using congrArg ComplexPair.im hs
      rw [ComplexPair.map_im, ComplexPair.map_im, ← h1, hsim, map_zero]; rfl
  let eKer := kerComplexEquivLaplacianKer OV OW D hD
  let A_K : laplacianKer OV LV →ₗ[ℂ] laplacianKer OV LV :=
    eKer.conj ((ComplexPair.map Tpos).restrict hkerC)
  have hAK : ∀ u : laplacianKer OV LV, (A_K u : GlobalSobolev OV 0) = TV_R u := by
    intro u
    obtain ⟨s, rfl⟩ := eKer.surjective u
    have hLV0 : ComplexPair.map LV.1 s.1 = 0 := by
      refine ComplexPair.ext ?_ ?_
      · exact (laplacianV_apply_eq_zero_iff OV OW D s.1.re).mpr
          (congrArg ComplexPair.re (LinearMap.mem_ker.mp s.2))
      · exact (laplacianV_apply_eq_zero_iff OV OW D s.1.im).mpr
          (congrArg ComplexPair.im (LinearMap.mem_ker.mp s.2))
    have hlift := ((resolventPow_smooth_eigen OV LV hVpos hVsym hVnn hd hε
      (le_refl (0 : ℝ)) (by rw [Complex.ofReal_zero, zero_smul]; exact hLV0)).2 N).2
    simp only [mul_zero, add_zero, inv_one, one_pow, Complex.ofReal_one, one_smul] at hlift
    have hA_val : (A_K (eKer s) : GlobalSobolev OV 0) =
        chartEmbedGlobal OV 0 (ComplexPair.map Tpos s.1) := by
      have h1 : A_K (eKer s) = eKer (((ComplexPair.map Tpos).restrict hkerC) s) :=
        congrArg eKer (congrArg ((ComplexPair.map Tpos).restrict hkerC) (eKer.symm_apply_apply s))
      rw [h1]
      rfl
    rw [hA_val]
    dsimp only [TV_R]
    change _ = pullbackOp OV Tpos φV hTpos hf hkN
      (resolventPowLift OV LV hVpos hVsym hVnn hd hε N (chartEmbedGlobal OV 0 s.1))
    rw [hlift, pullbackOp_chartEmbedGlobal]
  rw [operatorTrace_comp_starProjection_eq_trace (laplacianKer OV LV) TV_R A_K hAK]
  let _ : FiniteDimensional ℂ (LinearMap.ker (ComplexPair.map D.1)) := eKer.symm.finiteDimensional
  rw [LinearMap.trace_conj' ((ComplexPair.map Tpos).restrict hkerC) eKer]
  exact ComplexPair.trace_restrict_map_ker D.1 Tpos (mapsTo_ker_of_comm hcomm) hkerC

private def laplacianKerWEquivKerAdj :
    laplacianKer OW (laplacianW OV OW D) ≃ₗ[ℂ]
      ComplexPair (LinearMap.ker (formalAdjointOp OV OW D).1) :=
  let LW := laplacianW OV OW D
  let hWpos := laplacianW_pos OV OW D hD
  LinearEquiv.ofBijective
    { toFun u :=
        let s := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u.2).choose
        have hs := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u.2).choose_spec.1
        ⟨⟨s.re, (laplacianW_apply_eq_zero_iff OV OW D s.re).mp (congrArg ComplexPair.re hs.2)⟩,
         ⟨s.im, (laplacianW_apply_eq_zero_iff OV OW D s.im).mp (congrArg ComplexPair.im hs.2)⟩⟩
      map_add' u₁ u₂ := by
        let s₁ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₁.2).choose
        let s₂ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₂.2).choose
        have hs₁ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₁.2).choose_spec.1
        have hs₂ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₂.2).choose_spec.1
        have h12 := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
          (u₁ + u₂).2).choose_spec.2 (s₁ + s₂) ⟨by rw [map_add, hs₁.1, hs₂.1]; rfl,
            by rw [map_add, hs₁.2, hs₂.2, add_zero]⟩
        exact ComplexPair.ext (Subtype.ext (congrArg ComplexPair.re h12.symm))
          (Subtype.ext (congrArg ComplexPair.im h12.symm))
      map_smul' c u := by
        let s := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u.2).choose
        have hs := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u.2).choose_spec.1
        have hc := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
          (c • u).2).choose_spec.2 (c • s) ⟨by rw [map_smul, hs.1]; rfl,
            by rw [map_smul, hs.2, smul_zero]⟩
        exact ComplexPair.ext (Subtype.ext (congrArg ComplexPair.re hc.symm))
          (Subtype.ext (congrArg ComplexPair.im hc.symm)) }
    ⟨fun u₁ u₂ h ↦ by
       have hs₁ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₁.2).choose_spec.1
       have hs₂ := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₂.2).choose_spec.1
       have heq : (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₁.2).choose =
           (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u₂.2).choose :=
         ComplexPair.ext (congrArg Subtype.val (congrArg ComplexPair.re h))
           (congrArg Subtype.val (congrArg ComplexPair.im h))
       exact Subtype.ext (by rw [← hs₁.1, ← hs₂.1, heq]),
     fun p ↦ by
       let s : ComplexPair (Cₛ^∞⟮I; G, W⟯) := ⟨p.re.1, p.im.1⟩
       have hLW0 : ComplexPair.map LW.1 s = 0 :=
         ComplexPair.ext ((laplacianW_apply_eq_zero_iff OV OW D p.re.1).mpr p.re.2)
           ((laplacianW_apply_eq_zero_iff OV OW D p.im.1).mpr p.im.2)
       have hu_mem : chartEmbedGlobal OW 0 s ∈ laplacianKer OW LW := by
         rw [mem_laplacianKer_iff, diffOpSobolev_chartEmbedGlobal, hLW0, map_zero]
       refine ⟨⟨chartEmbedGlobal OW 0 s, hu_mem⟩, ?_⟩
       have huniq := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
         hu_mem).choose_spec.2 s ⟨rfl, hLW0⟩
       exact ComplexPair.ext (Subtype.ext (congrArg ComplexPair.re huniq.symm))
         (Subtype.ext (congrArg ComplexPair.im huniq.symm))⟩

private def laplacianKerWEquivCoker :
    laplacianKer OW (laplacianW OV OW D) ≃ₗ[ℂ]
      ComplexPair (Cₛ^∞⟮I; G, W⟯) ⧸ LinearMap.range (ComplexPair.map D.1) :=
  let eHodgeC : ComplexPair (LinearMap.ker (formalAdjointOp OV OW D).1) ≃ₗ[ℂ]
      ComplexPair (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
    { toFun := ComplexPair.map (hodgeCokerEquiv OV OW D hD hd).toLinearMap
      invFun := ComplexPair.map (hodgeCokerEquiv OV OW D hD hd).symm.toLinearMap
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      left_inv := fun _ ↦ ComplexPair.ext ((hodgeCokerEquiv OV OW D hD hd).symm_apply_apply _)
        ((hodgeCokerEquiv OV OW D hD hd).symm_apply_apply _)
      right_inv := fun _ ↦ ComplexPair.ext ((hodgeCokerEquiv OV OW D hD hd).apply_symm_apply _)
        ((hodgeCokerEquiv OV OW D hD hd).apply_symm_apply _) }
  ((laplacianKerWEquivKerAdj OV OW D hD).trans eHodgeC).trans (ComplexPair.cokerEquiv D.1).symm

private theorem laplacianKerWEquivCoker_emb (s : ComplexPair (Cₛ^∞⟮I; G, W⟯))
    (hu : chartEmbedGlobal OW 0 s ∈ laplacianKer OW (laplacianW OV OW D)) :
    laplacianKerWEquivCoker OV OW D hD hd ⟨chartEmbedGlobal OW 0 s, hu⟩ =
      Submodule.Quotient.mk s := by
  let LW := laplacianW OV OW D
  have hLW0 : ComplexPair.map LW.1 s = 0 := by
    apply chartEmbedGlobal_injective OW (0 - ((d + d : ℕ) : ℤ))
    rw [← diffOpSobolev_chartEmbedGlobal, map_zero]
    exact (mem_laplacianKer_iff OW LW).mp hu
  have huniq := (exists_chartEmbedGlobal_of_mem_laplacianKer OW LW (laplacianW_pos OV OW D hD)
    hu).choose_spec.2 s ⟨rfl, hLW0⟩
  apply (ComplexPair.cokerEquiv D.1).injective
  dsimp only [laplacianKerWEquivCoker]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
  refine ComplexPair.ext ?_ ?_
  · change hodgeCokerEquiv OV OW D hD hd _ = Submodule.Quotient.mk s.re
    rw [hodgeCokerEquiv_apply]
    exact congrArg Submodule.Quotient.mk (congrArg ComplexPair.re huniq.symm)
  · change hodgeCokerEquiv OV OW D hD hd _ = Submodule.Quotient.mk s.im
    rw [hodgeCokerEquiv_apply]
    exact congrArg Submodule.Quotient.mk (congrArg ComplexPair.im huniq.symm)

private theorem cokerMap_eq_proj_pullback {ε : ℝ} (hε : 0 < ε)
    (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hrangeC : ∀ w ∈ LinearMap.range (ComplexPair.map D.1),
      ComplexPair.map Tneg w ∈ LinearMap.range (ComplexPair.map D.1))
    (φW : ∀ x, W (f x) →ₗ[ℝ] W x) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hf : Continuous f) (N : ℕ)
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ))
    (u : laplacianKer OW (laplacianW OV OW D)) :
    let LW := laplacianW OV OW D
    let TW_R := pullbackOp OW Tneg φW hTneg hf hkN ∘L
      resolventPowLift OW LW (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
        (laplacianW_nonneg OV OW D) hd hε N
    let eCoker := laplacianKerWEquivCoker OV OW D hD hd
    let A_W : laplacianKer OW LW →ₗ[ℂ] laplacianKer OW LW :=
      eCoker.symm.conj
        (Submodule.mapQ (LinearMap.range (ComplexPair.map D.1))
          (LinearMap.range (ComplexPair.map D.1)) (ComplexPair.map Tneg) hrangeC)
    (A_W u : GlobalSobolev OW 0) = ((laplacianKer OW LW).starProjection ∘L TW_R) u := by
  intro LW TW_R eCoker A_W
  have hWpos := laplacianW_pos OV OW D hD
  have hWsym := atlasIntegral_laplacianW_symm OV OW D
  have hWnn := laplacianW_nonneg OV OW D
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos u.2
  have hlift := ((resolventPow_smooth_eigen OW LW hWpos hWsym hWnn hd hε
    (le_refl (0 : ℝ)) (by rw [Complex.ofReal_zero, zero_smul]; exact hs2)).2 N).2
  simp only [mul_zero, add_zero, inv_one, one_pow, Complex.ofReal_one, one_smul] at hlift
  have hTWu : TW_R u = chartEmbedGlobal OW 0 (ComplexPair.map Tneg s) := by
    dsimp only [TW_R]
    rw [comp_apply, ← hs1, hlift, pullbackOp_chartEmbedGlobal]
  obtain ⟨sk, ⟨hsk1, -⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer OW LW hWpos
    ((laplacianKer OW LW).starProjection_apply_mem
      (chartEmbedGlobal OW 0 (ComplexPair.map Tneg s)))
  obtain ⟨sg, hsg, -⟩ := exists_chartEmbedGlobal_greenOp OW LW hWpos hWsym hd
    (ComplexPair.map Tneg s)
  have hsplit : ComplexPair.map Tneg s = sk + ComplexPair.map LW.1 sg := by
    apply chartEmbedGlobal_injective OW 0
    have hlap : chartEmbedGlobal OW 0 (ComplexPair.map LW.1 sg) =
        laplacianOp OW LW 0 (chartEmbedGlobal OW ((d + d : ℕ) : ℤ) sg) :=
      (laplacianOp_zero_chartEmbedGlobal OW LW sg).symm
    rw [map_add, hsk1, hlap, hsg, laplacianOp_greenOp OW LW hWpos hWsym hd, add_sub_cancel]
  have hmk_eq : Submodule.Quotient.mk (p := LinearMap.range (ComplexPair.map D.1)) sk =
      Submodule.Quotient.mk (ComplexPair.map Tneg s) := by
    rw [Submodule.Quotient.eq]
    refine ⟨-(ComplexPair.map (formalAdjointOp OV OW D).1 sg), ?_⟩
    have hLWsg : ComplexPair.map LW.1 sg =
        ComplexPair.map D.1 (ComplexPair.map (formalAdjointOp OV OW D).1 sg) := by
      refine ComplexPair.ext ?_ ?_ <;>
        simp [LW, ComplexPair.map_re, ComplexPair.map_im, laplacianW_coe]
    rw [map_neg, hsplit, hLWsg]
    abel
  have hsk_mem : chartEmbedGlobal OW 0 sk ∈ laplacianKer OW LW := by
    rw [hsk1]
    exact (laplacianKer OW LW).starProjection_apply_mem _
  have hA_eq : A_W u = ⟨chartEmbedGlobal OW 0 sk, hsk_mem⟩ := by
    apply eCoker.injective
    have hconj : eCoker (A_W u) =
        Submodule.mapQ (LinearMap.range (ComplexPair.map D.1))
          (LinearMap.range (ComplexPair.map D.1)) (ComplexPair.map Tneg) hrangeC (eCoker u) :=
      eCoker.apply_symm_apply _
    have hu_eq : u = ⟨chartEmbedGlobal OW 0 s, by rw [hs1]; exact u.2⟩ := Subtype.ext hs1.symm
    rw [hconj, hu_eq, laplacianKerWEquivCoker_emb OV OW D hD hd s _,
      laplacianKerWEquivCoker_emb OV OW D hD hd sk hsk_mem, Submodule.mapQ_apply, hmk_eq]
  rw [hA_eq]
  change chartEmbedGlobal OW 0 sk = (laplacianKer OW LW).starProjection (TW_R u)
  rw [hsk1, hTWu]

private theorem operatorTrace_comp_starProjection_coker {ε : ℝ} (hε : 0 < ε)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φW : ∀ x, W (f x) →ₗ[ℝ] W x) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hf : Continuous f) (N : ℕ)
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ)) :
    let LW := laplacianW OV OW D
    let TW_R := pullbackOp OW Tneg φW hTneg hf hkN ∘L
      resolventPowLift OW LW (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
        (laplacianW_nonneg OV OW D) hd hε N
    let _ : FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
      finiteDimensional_coker_elliptic OV OW D hD hd
    (TW_R ∘L (laplacianKer OW LW).starProjection).operatorTrace =
      (LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
        (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
          (mapsTo_range_of_comm hcomm)) : ℂ) := by
  intro LW TW_R _
  let _ : FiniteDimensional ℂ (laplacianKer OW LW) :=
    finiteDimensional_laplacianKer OW LW (laplacianW_pos OV OW D hD) hd
  let P_W := (laplacianKer OW LW).starProjection
  have htr_proj := operatorTrace_comp_starProjection_idem (laplacianKer OW LW) TW_R
  have hrangeC : ∀ w ∈ LinearMap.range (ComplexPair.map D.1),
      ComplexPair.map Tneg w ∈ LinearMap.range (ComplexPair.map D.1) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨ComplexPair.map Tpos s, ComplexPair.ext ?_ ?_⟩
    · exact (LinearMap.congr_fun hcomm s.re).symm
    · exact (LinearMap.congr_fun hcomm s.im).symm
  let eCoker := laplacianKerWEquivCoker OV OW D hD hd
  let A_W : laplacianKer OW LW →ₗ[ℂ] laplacianKer OW LW :=
    eCoker.symm.conj
      (Submodule.mapQ (LinearMap.range (ComplexPair.map D.1))
        (LinearMap.range (ComplexPair.map D.1)) (ComplexPair.map Tneg) hrangeC)
  have hAW : ∀ u : laplacianKer OW LW, (A_W u : GlobalSobolev OW 0) = (P_W ∘L TW_R) u := fun u ↦
    cokerMap_eq_proj_pullback OV OW D hD hd hε Tneg hrangeC φW hTneg hf N hkN u
  rw [htr_proj,
    operatorTrace_comp_starProjection_eq_trace (laplacianKer OW LW) (P_W ∘L TW_R) A_W hAW]
  let _ : FiniteDimensional ℂ
      (ComplexPair (Cₛ^∞⟮I; G, W⟯) ⧸ LinearMap.range (ComplexPair.map D.1)) :=
    eCoker.finiteDimensional
  rw [LinearMap.trace_conj' _ eCoker.symm]
  exact ComplexPair.trace_mapQ_map_coker D.1 Tneg (mapsTo_range_of_comm hcomm) hrangeC

end SupertraceDecomp

/-- **McKean–Singer / Atiyah–Bott supertrace identity**: for any `ε > 0` and Sobolev-admissible
powers `N₁, N₂, N₃` with `N = (N₁ + N₂) + N₃`, the supertrace
`tr(Tpos ∘ R_{V,ε}^N) - tr(Tneg ∘ R_{W,ε}^N)` is independent of `ε` and equals the complexified
elliptic Lefschetz number `tr(Tpos | ker D) - tr(Tneg | coker D)`. -/
theorem supertrace_resolventPow_eq_lefschetz (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x)))
    (hf : Continuous f) (N₁ N₂ N₃ : ℕ)
    (hk₁ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₁ : ℕ) : ℤ) : ℝ))
    (hk₂ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₂ : ℕ) : ℤ) : ℝ))
    (hk₃ : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N₃ : ℕ) : ℤ) : ℝ))
    (hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * ((N₁ + N₂) + N₃) : ℕ) : ℤ) : ℝ)) :
    let LV := laplacianV OV OW D
    let LW := laplacianW OV OW D
    let TV_R := pullbackOp OV Tpos φV hTpos hf hkN ∘L
      resolventPowLift OV LV (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
        (laplacianV_nonneg OV OW D) hd hε ((N₁ + N₂) + N₃)
    let TW_R := pullbackOp OW Tneg φW hTneg hf hkN ∘L
      resolventPowLift OW LW (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
        (laplacianW_nonneg OV OW D) hd hε ((N₁ + N₂) + N₃)
    let _ : FiniteDimensional ℝ (LinearMap.ker D.1) := finiteDimensional_ker_elliptic OV OW D hD hd
    let _ : FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
      finiteDimensional_coker_elliptic OV OW D hD hd
    TV_R.operatorTrace - TW_R.operatorTrace =
      ((LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) : ℝ) : ℂ) := by
  intro LV LW TV_R TW_R _ _
  have htcV := fun P ↦ pullbackOp_resolventPowLift_comp_mem_traceClass OV LV
    (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
    (laplacianV_nonneg OV OW D) Tpos φV hTpos hf hd hε N₁ N₂ N₃ hk₁ hk₂ hk₃ hkN P
  have htcW := fun P ↦ pullbackOp_resolventPowLift_comp_mem_traceClass OW LW
    (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
    (laplacianW_nonneg OV OW D) Tneg φW hTneg hf hd hε N₁ N₂ N₃ hk₁ hk₂ hk₃ hkN P
  have hsplitV := operatorTrace_split_starProjection (laplacianKer OV LV) TV_R (htcV _) (htcV _)
  have hsplitW := operatorTrace_split_starProjection (laplacianKer OW LW) TW_R (htcW _) (htcW _)
  have hsub := operatorTrace_sub_starProjection_eq OV OW D hD hd hε Tpos Tneg hcomm φV φW
    hTpos hTneg hf N₁ N₂ N₃ hk₁ hk₂ hk₃ hkN
  have hker := operatorTrace_comp_starProjection_ker OV OW D hD hd hε Tpos Tneg hcomm φV
    hTpos hf ((N₁ + N₂) + N₃) hkN
  have hcoker := operatorTrace_comp_starProjection_coker OV OW D hD hd hε Tpos Tneg hcomm φW
    hTneg hf ((N₁ + N₂) + N₃) hkN
  rw [hsplitV, hsplitW, hsub, add_sub_add_right_eq_sub, hker, hcoker, Complex.ofReal_sub]

end EllipticSupertrace

end
end PaperLib.Geometry.IndexTheory
