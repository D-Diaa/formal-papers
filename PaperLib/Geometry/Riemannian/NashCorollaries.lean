/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.NashEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import PaperLib.Geometry.Riemannian.GaussEquation
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Conformal

/-!
# Isometric-Embedding Transfers and Nash, Nash–Kuiper, and Hilbert Corollaries

Under standard Lean axioms, transfer infrastructure for isometric immersions, isometric
embeddings, and strictly short
embeddings (linear-isometry and orthogonal-equivalence transfers, products into `L²` and Euclidean
spaces, positive-constant metric rescaling via `TauCeti.WithMetric`, and conditional Nash,
Nash–Kuiper, and Hilbert transfer lemmas), together with two `@[megatheorem_corollary]` headline
bundles assembling the Nash–Kuiper `C¹`-vs-`C³` dichotomies and the Hilbert/Nash corollaries.

## Main declarations
- Under standard Lean axioms, transfer API (zero megatheorem axioms):
  `TauCeti.IsIsometricEmbedding.comp`, `LinearIsometry.isIsometricImmersion`,
  `LinearIsometry.isIsometricEmbedding`, `LinearIsometry.isIsometricImmersion_comp`,
  `LinearIsometry.isIsometricEmbedding_comp`, `LinearIsometry.isStrictlyShortEmbedding_comp`,
  `LinearIsometryEquiv.isIsometricImmersion_comp_iff`,
  `LinearIsometryEquiv.isIsometricEmbedding_comp_iff`,
  `LinearIsometryEquiv.isStrictlyShortEmbedding_comp_iff`,
  `TauCeti.exists_isIsometricEmbedding_innerProductSpace_of_euclideanSpace`,
  `TauCeti.exists_isIsometricImmersion_euclideanSpace_of_innerProductSpace`,
  `TauCeti.euclideanSpaceProdLinearIsometryEquiv`, `TauCeti.isIsometricEmbedding_toLp_prod`,
  `TauCeti.IsIsometricEmbedding.prod_toLp`, `TauCeti.IsIsometricEmbedding.prod_euclideanSpace`,
  `TauCeti.isIsometricImmersion_smul_sqrt_withMetric_rescale_iff`,
  `TauCeti.isIsometricEmbedding_smul_sqrt_withMetric_rescale_iff`,
  `TauCeti.nashEmbeddingDim_one`, `TauCeti.nashEmbeddingDim_two`,
  `TauCeti.add_nashEmbeddingDim_lt`.
- Under standard Lean axioms, conditional Nash, Nash–Kuiper, and Hilbert transfer lemmas (zero
  megatheorem axioms):
  `TauCeti.exists_isSmoothEmbedding_of_isIsometricEmbedding`,
  `TauCeti.exists_isIsometricEmbedding_and_pathELength_eq_of_exists`,
  `TauCeti.exists_isIsometricEmbedding_euclideanSpace_prod`,
  `TauCeti.exists_isIsometricEmbedding_one_euclideanSpace_ball_of_exists`,
  `TauCeti.exists_isIsometricEmbedding_one_innerProductSpace_of_euclideanSpace`,
  `TauCeti.exists_isClosed_isIsometricEmbedding_one_euclideanSpace_of_exists_emb`,
  `TauCeti.exists_isIsometricImmersion_one_euclideanSpace_of_exists_emb`,
  `TauCeti.flatTorusTwo_c1_vs_c3_dichotomy_of_c1`,
  `TauCeti.sphere_c1_ball_vs_c3_closedBall_of_c1`,
  `TauCeti.UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_of_le_three_of_three`,
  `TauCeti.UpperHalfSpace.not_exists_isIsometricImmersion_innerProductSpace_of_three`,
  `TauCeti.UpperHalfSpace.not_exists_isIsometricImmersion_rescaled_of_three`,
  `TauCeti.UpperHalfSpace.isometricEmbedding_dimension_dichotomy_of_hilbert_nash`.
- Headline corollary bundle (`@[megatheorem_corollary]`, pure term-mode proof):
  `TauCeti.nash_kuiper_and_hilbert_corollaries`.
-/

public section

open Bundle Manifold Metric Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold TauCeti Topology
noncomputable section

namespace TauCeti

/-! ### 1. standard Lean axioms Isometric-Embedding Transfer API -/

section CompositionAndLinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Composition of `C^r` (`1 ≤ r`) isometric embeddings into finite-dimensional boundaryless
Riemannian manifolds. -/
protected theorem IsIsometricEmbedding.comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
    [I.Boundaryless] [K.Boundaryless]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    [RiemannianBundle (fun z : P ↦ TangentSpace K z)]
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold K r P]
    {f : M → N} {g : N → P}
    (hg : IsIsometricEmbedding J K r g) (hf : IsIsometricEmbedding I J r f) (hr : 1 ≤ r) :
    IsIsometricEmbedding I K r (g ∘ f) :=
  isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨hg.isIsometricImmersion.comp hf.isIsometricImmersion hr,
      hg.isEmbedding.comp hf.isEmbedding⟩

section LinearIsometryTransfer

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

private lemma mvfderiv_linearIsometry (L : F₁ →ₗᵢ[ℝ] F₂) (x : F₁)
    (v : TangentSpace 𝓘(ℝ, F₁) x) :
    mvfderiv 𝓘(ℝ, F₁) L x v = L (NormedSpace.fromTangentSpace x v) := by
  rw [show (L : F₁ → F₂) = L.toContinuousLinearMap ∘ id from rfl,
    mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt mdifferentiableAt_id v]
  simp only [mvfderiv_apply_eq_mfderiv_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  rfl

/-- Every linear isometry between real inner product spaces (with finite-dimensional codomain)
is a `C^r` isometric immersion for every `r ≥ 1`. -/
theorem _root_.LinearIsometry.isIsometricImmersion [FiniteDimensional ℝ F₂]
    (L : F₁ →ₗᵢ[ℝ] F₂) {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsIsometricImmersion 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) r L := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv hr]
  refine ⟨L.toContinuousLinearMap.contDiff.contMDiff, fun x v w ↦ ?_⟩
  rw [inner_mfderiv_eq_inner_mvfderiv, mvfderiv_linearIsometry, mvfderiv_linearIsometry,
    L.inner_map_map]
  rfl

/-- Every linear isometry between real inner product spaces (with finite-dimensional codomain)
is a `C^r` isometric embedding for every `r ≥ 1`. -/
theorem _root_.LinearIsometry.isIsometricEmbedding [FiniteDimensional ℝ F₂]
    (L : F₁ →ₗᵢ[ℝ] F₂) {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsIsometricEmbedding 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) r L :=
  isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨L.isIsometricImmersion hr, L.isometry.isEmbedding⟩

/-- Post-composing a `C^r` (`1 ≤ r`) isometric immersion into `F₁` with a linear isometry
`L : F₁ →ₗᵢ[ℝ] F₂` yields a `C^r` isometric immersion into `F₂`. -/
theorem _root_.LinearIsometry.isIsometricImmersion_comp [FiniteDimensional ℝ F₂] [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (L : F₁ →ₗᵢ[ℝ] F₂) {f : M → F₁}
    (hf : IsIsometricImmersion I 𝓘(ℝ, F₁) r f) (hr : 1 ≤ r) :
    IsIsometricImmersion I 𝓘(ℝ, F₂) r (L ∘ f) :=
  (L.isIsometricImmersion hr).comp hf hr

/-- Post-composing a `C^r` (`1 ≤ r`) isometric embedding into `F₁` with a linear isometry
`L : F₁ →ₗᵢ[ℝ] F₂` yields a `C^r` isometric embedding into `F₂`. -/
theorem _root_.LinearIsometry.isIsometricEmbedding_comp [FiniteDimensional ℝ F₂] [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (L : F₁ →ₗᵢ[ℝ] F₂) {f : M → F₁}
    (hf : IsIsometricEmbedding I 𝓘(ℝ, F₁) r f) (hr : 1 ≤ r) :
    IsIsometricEmbedding I 𝓘(ℝ, F₂) r (L ∘ f) :=
  IsIsometricEmbedding.comp (L.isIsometricEmbedding hr) hf hr

/-- Post-composing a `C^r` (`1 ≤ r`) strictly short embedding into `F₁` with a linear isometry
`L : F₁ →ₗᵢ[ℝ] F₂` yields a `C^r` strictly short embedding into `F₂`. -/
theorem _root_.LinearIsometry.isStrictlyShortEmbedding_comp [FiniteDimensional ℝ F₂]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] (L : F₁ →ₗᵢ[ℝ] F₂) {f : M → F₁}
    (hf : IsStrictlyShortEmbedding I 𝓘(ℝ, F₁) r f) (hr : 1 ≤ r) :
    IsStrictlyShortEmbedding I 𝓘(ℝ, F₂) r (L ∘ f) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hcmd : ContMDiff I 𝓘(ℝ, F₂) r (L ∘ f) :=
    L.toContinuousLinearMap.contDiff.contMDiff.comp hf.isSmoothEmbedding.contMDiff
  have hmv (x : M) (v : TangentSpace I x) :
      mvfderiv I (L ∘ f) x v = L (mvfderiv I f x v) :=
    mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt
      (hf.isSmoothEmbedding.contMDiff.mdifferentiableAt hr0 (x := x)) v
  have hinj (x : M) : Function.Injective (mfderiv I 𝓘(ℝ, F₂) (L ∘ f) x) := by
    intro v w hvw
    have h1 : mvfderiv I (L ∘ f) x v = mvfderiv I (L ∘ f) x w := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact congrArg (NormedSpace.fromTangentSpace (L (f x))) hvw
    rw [hmv, hmv] at h1
    have h2 : mvfderiv I f x v = mvfderiv I f x w := L.injective h1
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at h2
    exact hf.isSmoothEmbedding.isImmersion.mfderiv_injective hr0 x
      ((NormedSpace.fromTangentSpace (f x)).injective h2)
  refine isStrictlyShortEmbedding_iff.mpr
    ⟨⟨hcmd.isImmersion_of_injective_mfderiv hr hinj,
      L.isometry.isEmbedding.comp hf.isSmoothEmbedding.isEmbedding⟩, fun x v hv ↦ ?_⟩
  rw [norm_mfderiv_eq_norm_mvfderiv, hmv, L.norm_map, ← norm_mfderiv_eq_norm_mvfderiv]
  exact hf.isStrictlyShortMap.norm_mfderiv_lt x hv

/-- Post-composition with a linear isometry equivalence `e : F₁ ≃ₗᵢ[ℝ] F₂` preserves and reflects
`C^r` (`1 ≤ r`) isometric immersions. -/
theorem _root_.LinearIsometryEquiv.isIsometricImmersion_comp_iff [FiniteDimensional ℝ F₁]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] (e : F₁ ≃ₗᵢ[ℝ] F₂) {f : M → F₁} (hr : 1 ≤ r) :
    IsIsometricImmersion I 𝓘(ℝ, F₂) r (e ∘ f) ↔ IsIsometricImmersion I 𝓘(ℝ, F₁) r f := by
  have : FiniteDimensional ℝ F₂ := e.toLinearEquiv.finiteDimensional
  refine ⟨fun h ↦ ?_, fun h ↦ e.toLinearIsometry.isIsometricImmersion_comp h hr⟩
  have hcomp : (⇑e.symm ∘ ⇑e ∘ f) = f := funext fun x ↦ e.symm_apply_apply (f x)
  exact hcomp ▸ e.symm.toLinearIsometry.isIsometricImmersion_comp h hr

/-- Post-composition with a linear isometry equivalence `e : F₁ ≃ₗᵢ[ℝ] F₂` preserves and reflects
`C^r` (`1 ≤ r`) isometric embeddings. -/
theorem _root_.LinearIsometryEquiv.isIsometricEmbedding_comp_iff [FiniteDimensional ℝ F₁]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] (e : F₁ ≃ₗᵢ[ℝ] F₂) {f : M → F₁} (hr : 1 ≤ r) :
    IsIsometricEmbedding I 𝓘(ℝ, F₂) r (e ∘ f) ↔ IsIsometricEmbedding I 𝓘(ℝ, F₁) r f := by
  have : FiniteDimensional ℝ F₂ := e.toLinearEquiv.finiteDimensional
  refine ⟨fun h ↦ ?_, fun h ↦ e.toLinearIsometry.isIsometricEmbedding_comp h hr⟩
  have hcomp : (⇑e.symm ∘ ⇑e ∘ f) = f := funext fun x ↦ e.symm_apply_apply (f x)
  exact hcomp ▸ e.symm.toLinearIsometry.isIsometricEmbedding_comp h hr

/-- Post-composition with a linear isometry equivalence `e : F₁ ≃ₗᵢ[ℝ] F₂` preserves and reflects
`C^r` (`1 ≤ r`) strictly short embeddings. -/
theorem _root_.LinearIsometryEquiv.isStrictlyShortEmbedding_comp_iff [FiniteDimensional ℝ F₁]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] (e : F₁ ≃ₗᵢ[ℝ] F₂) {f : M → F₁} (hr : 1 ≤ r) :
    IsStrictlyShortEmbedding I 𝓘(ℝ, F₂) r (e ∘ f) ↔ IsStrictlyShortEmbedding I 𝓘(ℝ, F₁) r f := by
  have : FiniteDimensional ℝ F₂ := e.toLinearEquiv.finiteDimensional
  refine ⟨fun h ↦ ?_, fun h ↦ e.toLinearIsometry.isStrictlyShortEmbedding_comp h hr⟩
  have hcomp : (⇑e.symm ∘ ⇑e ∘ f) = f := funext fun x ↦ e.symm_apply_apply (f x)
  exact hcomp ▸ e.symm.toLinearIsometry.isStrictlyShortEmbedding_comp h hr

end LinearIsometryTransfer

private def euclideanSpaceInclLI {n N : ℕ} (h : n ≤ N) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := euclideanSpaceIncl n N
  map_add' _ _ := by
    ext i; simp only [euclideanSpaceIncl_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext i; simp only [euclideanSpaceIncl_apply, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    change ‖euclideanSpaceIncl n N x‖ = ‖x‖
    have hsq : ‖euclideanSpaceIncl n N x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [euclideanSpaceIncl_apply] using show
          ∑ i : Fin N, ‖if hi : i.1 < n then x ⟨i.1, hi⟩ else 0‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < n),
          Finset.sum_eq_zero (s := Finset.filter (fun i : Fin N ↦ ¬i.1 < n) Finset.univ)
            fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2], add_zero]
        exact Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
          (fun j _ ↦ ⟨Fin.castLE h j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    nlinarith [norm_nonneg (euclideanSpaceIncl n N x), norm_nonneg x]

/-- Transfer a `C^r` (`1 ≤ r`) isometric embedding from `ℝ^N` into any finite-dimensional real
inner product space `F` of dimension at least `N`. -/
theorem exists_isIsometricEmbedding_innerProductSpace_of_euclideanSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] {N : ℕ} (hN : N ≤ Module.finrank ℝ F)
    (hr : 1 ≤ r)
    (h : ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) :
    ∃ f : M → F, IsIsometricEmbedding I 𝓘(ℝ, F) r f := by
  obtain ⟨f, hf⟩ := h
  let L : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ F).repr.symm.toLinearIsometry.comp (euclideanSpaceInclLI hN)
  exact ⟨L ∘ f, L.isIsometricEmbedding_comp hf hr⟩

/-- Transfer a `C^r` (`1 ≤ r`) isometric immersion into a finite-dimensional real inner product
space `F` to `ℝ^N` for any `N ≥ Module.finrank ℝ F`. -/
theorem exists_isIsometricImmersion_euclideanSpace_of_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [I.Boundaryless] {r : ℕ∞ω} [IsManifold I r M] {N : ℕ} (hN : Module.finrank ℝ F ≤ N)
    (hr : 1 ≤ r)
    (h : ∃ f : M → F, IsIsometricImmersion I 𝓘(ℝ, F) r f) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f := by
  obtain ⟨f, hf⟩ := h
  let L : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (euclideanSpaceInclLI hN).comp (stdOrthonormalBasis ℝ F).repr.toLinearIsometry
  exact ⟨L ∘ f, L.isIsometricImmersion_comp hf hr⟩

end CompositionAndLinearIsometry

section ProductTransfers

/-- The canonical linear isometry equivalence identifying the `L²` product
`WithLp 2 (ℝ^{N₁} × ℝ^{N₂})` with `ℝ^{N₁ + N₂}` via coordinate concatenation. -/
def euclideanSpaceProdLinearIsometryEquiv (N₁ N₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
  LinearEquiv.isometryOfInner
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.append (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))
      invFun := fun v ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun i : Fin N₁ ↦ v (Fin.castAdd N₂ i)),
          WithLp.toLp 2 (fun j : Fin N₂ ↦ v (Fin.natAdd N₁ j)))
      left_inv := fun p ↦ by
        apply (WithLp.ext_iff 2).mpr
        refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun j ↦ ?_)
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun v ↦ by
        refine PiLp.ext fun i ↦ ?_
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      map_add' := fun p q ↦ by
        refine PiLp.ext fun i ↦ ?_
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
          simp [Fin.append_left, Fin.append_right]
      map_smul' := fun c p ↦ by
        refine PiLp.ext fun i ↦ ?_
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
          simp [Fin.append_left, Fin.append_right] }
    fun p q ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_add, WithLp.prod_inner_apply, PiLp.inner_apply,
        PiLp.inner_apply]
      simp [Fin.append_left, Fin.append_right]

/-- Coordinate evaluation of `euclideanSpaceProdLinearIsometryEquiv` concatenates the coordinates
of the two factors via `Fin.append`. -/
@[simp, grind =]
theorem euclideanSpaceProdLinearIsometryEquiv_apply (N₁ N₂ : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))) (i : Fin (N₁ + N₂)) :
    euclideanSpaceProdLinearIsometryEquiv N₁ N₂ p i =
      Fin.append (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) i := by rfl

/-- The first factor of the inverse of `euclideanSpaceProdLinearIsometryEquiv` extracts the first
`N₁` coordinates. -/
@[simp, grind =]
theorem euclideanSpaceProdLinearIsometryEquiv_symm_fst (N₁ N₂ : ℕ)
    (v : EuclideanSpace ℝ (Fin (N₁ + N₂))) (i : Fin N₁) :
    ((euclideanSpaceProdLinearIsometryEquiv N₁ N₂).symm v).fst i = v (Fin.castAdd N₂ i) := by rfl

/-- The second factor of the inverse of `euclideanSpaceProdLinearIsometryEquiv` extracts the last
`N₂` coordinates. -/
@[simp, grind =]
theorem euclideanSpaceProdLinearIsometryEquiv_symm_snd (N₁ N₂ : ℕ)
    (v : EuclideanSpace ℝ (Fin (N₁ + N₂))) (j : Fin N₂) :
    ((euclideanSpaceProdLinearIsometryEquiv N₁ N₂).symm v).snd j = v (Fin.natAdd N₁ j) := by rfl

/-- The canonical identification `F₁ × F₂ → WithLp 2 (F₁ × F₂)` from the product Riemannian
manifold `F₁ × F₂` to the `L²` product inner product space is a `C^r` (`1 ≤ r`) isometric
embedding. -/
theorem isIsometricEmbedding_toLp_prod
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsIsometricEmbedding (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) 𝓘(ℝ, WithLp 2 (F₁ × F₂)) r
      (WithLp.toLp 2 : F₁ × F₂ → WithLp 2 (F₁ × F₂)) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  let e : (F₁ × F₂) ≃L[ℝ] WithLp 2 (F₁ × F₂) := (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm
  have hid_cmd : ContMDiff (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) 𝓘(ℝ, F₁ × F₂) r (id : F₁ × F₂ → F₁ × F₂) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  have hmv_id (p : F₁ × F₂) (v : TangentSpace (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) p) :
      mvfderiv (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) (id : F₁ × F₂ → F₁ × F₂) p v =
        (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1,
          NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
    have hmd := hid_cmd.mdifferentiableAt hr0 (x := p)
    refine Prod.ext ?_ ?_
    · change ContinuousLinearMap.fst ℝ F₁ F₂ _ = _
      rw [← mvfderiv_comp_hasFDerivAt (ContinuousLinearMap.fst ℝ F₁ F₂).hasFDerivAt hmd v,
        show (⇑(ContinuousLinearMap.fst ℝ F₁ F₂) ∘ (id : F₁ × F₂ → F₁ × F₂)) = Prod.fst from rfl,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]
      rfl
    · change ContinuousLinearMap.snd ℝ F₁ F₂ _ = _
      rw [← mvfderiv_comp_hasFDerivAt (ContinuousLinearMap.snd ℝ F₁ F₂).hasFDerivAt hmd v,
        show (⇑(ContinuousLinearMap.snd ℝ F₁ F₂) ∘ (id : F₁ × F₂ → F₁ × F₂)) = Prod.snd from rfl,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply]
      rfl
  have hmv (p : F₁ × F₂) (v : TangentSpace (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) p) :
      mvfderiv (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) (WithLp.toLp 2 : F₁ × F₂ → WithLp 2 (F₁ × F₂)) p v =
        WithLp.toLp 2
          (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1,
            NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
    have h1 : mvfderiv (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂))
        (WithLp.toLp 2 : F₁ × F₂ → WithLp 2 (F₁ × F₂)) p v =
        e (mvfderiv (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) (id : F₁ × F₂ → F₁ × F₂) p v) :=
      mvfderiv_comp_hasFDerivAt e.toContinuousLinearMap.hasFDerivAt
        (hid_cmd.mdifferentiableAt hr0 (x := p)) v
    rw [h1, hmv_id]
    rfl
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv hr]
  refine ⟨⟨e.contDiff.contMDiff.comp hid_cmd, fun p v w ↦ ?_⟩, e.toHomeomorph.isEmbedding⟩
  rw [inner_mfderiv_eq_inner_mvfderiv, hmv p v, hmv p w, WithLp.prod_inner_apply,
    Manifold.inner_tangentSpace_prod]
  rfl

section ProdEmbeddings

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  {r : ℕ∞ω} [IsManifold I₁ r M₁] [IsManifold I₂ r M₂]

/-- Product of `C^r` (`1 ≤ r`) isometric embeddings into real inner product spaces `F₁` and `F₂`,
landing in the `L²` product inner product space `WithLp 2 (F₁ × F₂)`. -/
theorem IsIsometricEmbedding.prod_toLp
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {f₁ : M₁ → F₁} {f₂ : M₂ → F₂}
    (hf₁ : IsIsometricEmbedding I₁ 𝓘(ℝ, F₁) r f₁) (hf₂ : IsIsometricEmbedding I₂ 𝓘(ℝ, F₂) r f₂)
    (hr : 1 ≤ r) :
    IsIsometricEmbedding (I₁.prod I₂) 𝓘(ℝ, WithLp 2 (F₁ × F₂)) r
      (fun p : M₁ × M₂ ↦ WithLp.toLp 2 (f₁ p.1, f₂ p.2)) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  exact IsIsometricEmbedding.comp (isIsometricEmbedding_toLp_prod hr) (hf₁.prodMap hf₂ hr0) hr

/-- Product of `C^r` (`1 ≤ r`) isometric embeddings into `ℝ^{N₁}` and `ℝ^{N₂}`, landing in
`ℝ^{N₁ + N₂}` via coordinate concatenation. -/
theorem IsIsometricEmbedding.prod_euclideanSpace
    {N₁ N₂ : ℕ} {f₁ : M₁ → EuclideanSpace ℝ (Fin N₁)} {f₂ : M₂ → EuclideanSpace ℝ (Fin N₂)}
    (hf₁ : IsIsometricEmbedding I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin N₁)) r f₁)
    (hf₂ : IsIsometricEmbedding I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin N₂)) r f₂)
    (hr : 1 ≤ r) :
    IsIsometricEmbedding (I₁.prod I₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂))) r
      (fun p : M₁ × M₂ ↦
        euclideanSpaceProdLinearIsometryEquiv N₁ N₂ (WithLp.toLp 2 (f₁ p.1, f₂ p.2))) :=
  (euclideanSpaceProdLinearIsometryEquiv N₁ N₂).toLinearIsometry.isIsometricEmbedding_comp
    (IsIsometricEmbedding.prod_toLp hf₁ hf₂ hr) hr

end ProdEmbeddings

end ProductTransfers

section MetricRescalingTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Positive constant metric rescaling (immersions).** For `c > 0` and `r ≠ 0`, rescaling the
metric `g ↦ c · g` corresponds to scaling an ambient Euclidean map by `√c`: `√c • f` is a `C^r`
isometric immersion for `c · g` iff `f` is a `C^r` isometric immersion for `g`. -/
theorem isIsometricImmersion_smul_sqrt_withMetric_rescale_iff
    {n r : ℕ∞ω} [IsManifold I r M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (hr : r ≠ 0) {f : M → F} :
    IsIsometricImmersion I 𝓘(ℝ, F) r
      (fun x : WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ↦
        Real.sqrt c • f x.ofWithMetric) ↔
      IsIsometricImmersion I 𝓘(ℝ, F) r (fun x : WithMetric g ↦ f x.ofWithMetric) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let eF : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt c) hsc.ne')
  let eFdiff : F ≃ₘ^r⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F :=
    ⟨eF.toHomeomorph, eF.contDiff.contMDiff, eF.symm.contDiff.contMDiff⟩
  let dM : WithMetric g' ≃ₘ^r⟮I, I⟯ WithMetric g := WithMetric.diffeomorphWithMetric g' g r
  have hfac : (fun x : WithMetric g' ↦ Real.sqrt c • f x.ofWithMetric) =
      ⇑eFdiff ∘ (fun y : WithMetric g ↦ f y.ofWithMetric) ∘ ⇑dM := by
    funext x
    change Real.sqrt c • f x.ofWithMetric = eF (f (dM x).ofWithMetric)
    simp [eF, dM]
  have himm_iff :
      IsImmersion I 𝓘(ℝ, F) r (fun x : WithMetric g' ↦ Real.sqrt c • f x.ofWithMetric) ↔
        IsImmersion I 𝓘(ℝ, F) r (fun y : WithMetric g ↦ f y.ofWithMetric) := by
    rw [hfac, isImmersion_diffeomorph_comp_iff eFdiff]
    refine ⟨fun h ↦ ?_, isImmersion_comp_diffeomorph dM⟩
    have hinv : ((fun y : WithMetric g ↦ f y.ofWithMetric) ∘ ⇑dM) ∘ ⇑dM.symm =
        (fun y : WithMetric g ↦ f y.ofWithMetric) := funext fun y ↦ by simp [dM]
    exact hinv ▸ isImmersion_comp_diffeomorph dM.symm h
  rw [isIsometricImmersion_iff, isIsometricImmersion_iff, himm_iff]
  refine and_congr_right fun himm_g ↦ ?_
  have hmd_f (z : M) : MDifferentiableAt I 𝓘(ℝ, F) f z :=
    (WithMetric.mdifferentiableAt_comp_ofWithMetric_iff (g := g) (u := f)
      (x := WithMetric.toWithMetric g z)).mp (himm_g.contMDiff.mdifferentiableAt hr)
  have hmv_g (y : WithMetric g) (u : TangentSpace I y) :
      mvfderiv I (fun z : WithMetric g ↦ f z.ofWithMetric) y u =
        mvfderiv I f y.ofWithMetric (mfderiv I I WithMetric.ofWithMetric y u) := by
    rw [show (fun z : WithMetric g ↦ f z.ofWithMetric) = f ∘ WithMetric.ofWithMetric from rfl,
      WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hmv_g' (x : WithMetric g') (u : TangentSpace I x) :
      mvfderiv I (fun z : WithMetric g' ↦ Real.sqrt c • f z.ofWithMetric) x u =
        Real.sqrt c • mvfderiv I f x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x u) := by
    rw [show (fun z : WithMetric g' ↦ Real.sqrt c • f z.ofWithMetric) =
        (fun t : M ↦ Real.sqrt c • f t) ∘ WithMetric.ofWithMetric from rfl,
      WithMetric.mvfderiv_comp_ofWithMetric_apply,
      show (fun t : M ↦ Real.sqrt c • f t) = ⇑eF.toContinuousLinearMap ∘ f from
        funext fun t ↦ by simp [eF],
      mvfderiv_comp_hasFDerivAt eF.toContinuousLinearMap.hasFDerivAt (hmd_f x.ofWithMetric)]
    rfl
  constructor
  · intro h y v w
    let y' : WithMetric g' := WithMetric.toWithMetric g' y.ofWithMetric
    let v' : TangentSpace I y' := mfderiv I I (WithMetric.toWithMetric g') y.ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric y v)
    let w' : TangentSpace I y' := mfderiv I I (WithMetric.toWithMetric g') y.ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric y w)
    have hy := h y' v' w'
    rw [inner_mfderiv_eq_inner_mvfderiv, hmv_g', hmv_g', real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc.le, WithMetric.inner_rescale] at hy
    dsimp only [y', v', w'] at hy
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hy
    rw [inner_mfderiv_eq_inner_mvfderiv, hmv_g, hmv_g, WithMetric.inner_def]
    exact mul_left_cancel₀ hc.ne' hy
  · intro h x v w
    let x' : WithMetric g := WithMetric.toWithMetric g x.ofWithMetric
    let v' : TangentSpace I x' := mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric x v)
    let w' : TangentSpace I x' := mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric x w)
    have hx := h x' v' w'
    rw [inner_mfderiv_eq_inner_mvfderiv, hmv_g, hmv_g, WithMetric.inner_def] at hx
    dsimp only [x', v', w'] at hx
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hx
    rw [inner_mfderiv_eq_inner_mvfderiv, hmv_g', hmv_g', real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc.le, WithMetric.inner_rescale, hx]

/-- **Positive constant metric rescaling (embeddings).** For `c > 0` and `r ≠ 0`, `√c • f` is a
`C^r` isometric embedding for the rescaled metric `c · g` iff `f` is a `C^r` isometric embedding
for `g`. -/
theorem isIsometricEmbedding_smul_sqrt_withMetric_rescale_iff
    {n r : ℕ∞ω} [IsManifold I r M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (hr : r ≠ 0) {f : M → F} :
    IsIsometricEmbedding I 𝓘(ℝ, F) r
      (fun x : WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ↦
        Real.sqrt c • f x.ofWithMetric) ↔
      IsIsometricEmbedding I 𝓘(ℝ, F) r (fun x : WithMetric g ↦ f x.ofWithMetric) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let eF : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt c) hsc.ne')
  let dM : WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ≃ₜ WithMetric g :=
    (WithMetric.homeomorph _).trans (WithMetric.homeomorph g).symm
  have hfac : (fun x : WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ↦
      Real.sqrt c • f x.ofWithMetric) =
      ⇑eF.toHomeomorph ∘ (fun y : WithMetric g ↦ f y.ofWithMetric) ∘ ⇑dM := by
    funext x; simp [eF, dM]
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_smul_sqrt_withMetric_rescale_iff g hc hr, hfac]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦
    (eF.toHomeomorph.isEmbedding.comp h).comp dM.isEmbedding⟩
  have hinv : (fun y : WithMetric g ↦ f y.ofWithMetric) =
      ⇑eF.toHomeomorph.symm ∘
        (⇑eF.toHomeomorph ∘ (fun y : WithMetric g ↦ f y.ofWithMetric) ∘ ⇑dM) ∘ ⇑dM.symm := by
    funext y
    change f y.ofWithMetric = eF.symm (eF (f (dM (dM.symm y)).ofWithMetric))
    rw [dM.apply_symm_apply, eF.symm_apply_apply]
  rw [hinv]
  exact (eF.toHomeomorph.symm.isEmbedding.comp h).comp dM.symm.isEmbedding

end MetricRescalingTransfer

section NashDimArithmetic

/-- Explicit Nash ambient dimension for `1`-manifolds: `nashEmbeddingDim 1 = 14`. -/
@[simp, grind =]
theorem nashEmbeddingDim_one : nashEmbeddingDim 1 = 14 := by
  rw [nashEmbeddingDim_def]
  norm_num

/-- Explicit Nash ambient dimension for `2`-manifolds: `nashEmbeddingDim 2 = 51`. -/
@[simp, grind =]
theorem nashEmbeddingDim_two : nashEmbeddingDim 2 = 51 := by
  rw [nashEmbeddingDim_def]
  norm_num

/-- For positive dimensions `n₁, n₂ ≥ 1`, the sum of Nash embedding dimensions is strictly smaller
than the Nash embedding dimension of `n₁ + n₂`. -/
theorem add_nashEmbeddingDim_lt {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    nashEmbeddingDim n₁ + nashEmbeddingDim n₂ < nashEmbeddingDim (n₁ + n₂) := by
  have hle (n : ℕ) (hn : 1 ≤ n) : 1 ≤ n * (n + 1) * (3 * n + 11) / 2 :=
    (Nat.le_div_iff_mul_le zero_lt_two).mpr <| calc
      1 * 2 ≤ 1 * 2 * 14 := by norm_num
      _ ≤ n * (n + 1) * (3 * n + 11) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn (by omega)) (by omega)
  rw [nashEmbeddingDim_def, nashEmbeddingDim_def, nashEmbeddingDim_def,
    max_eq_right (hle n₁ h₁), max_eq_right (hle n₂ h₂), max_eq_right (hle (n₁ + n₂) (by omega))]
  have heven (k : ℕ) : 2 ∣ k * (k + 1) * (3 * k + 11) :=
    dvd_mul_of_dvd_left (Nat.even_mul_succ_self k).two_dvd _
  obtain ⟨a, ha⟩ := heven n₁
  obtain ⟨b, hb⟩ := heven n₂
  obtain ⟨c, hc⟩ := heven (n₁ + n₂)
  rw [ha, hb, hc, Nat.mul_div_cancel_left _ zero_lt_two,
    Nat.mul_div_cancel_left _ zero_lt_two, Nat.mul_div_cancel_left _ zero_lt_two]
  have hpos : 0 < n₁ * n₂ * (9 * n₁ + 9 * n₂ + 28) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hpoly :
      (n₁ + n₂) * (n₁ + n₂ + 1) * (3 * (n₁ + n₂) + 11) =
        n₁ * (n₁ + 1) * (3 * n₁ + 11) + n₂ * (n₂ + 1) * (3 * n₂ + 11) +
          n₁ * n₂ * (9 * n₁ + 9 * n₂ + 28) := by ring
  omega

private lemma succ_le_nashEmbeddingDim_aux (n : ℕ) : n + 1 ≤ nashEmbeddingDim n := by
  rw [nashEmbeddingDim_def]
  rcases n with _ | n
  · simp
  · refine le_trans ((Nat.le_div_iff_mul_le zero_lt_two).mpr ?_) (le_max_right _ _)
    calc
      (n + 1 + 1) * 2 = 1 * (n + 1 + 1) * 2 := by ring
      _ ≤ (n + 1) * (n + 1 + 1) * (3 * (n + 1) + 11) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n))) (by omega)

end NashDimArithmetic

/-! ### 2. standard Lean axioms Conditional Nash and Nash–Kuiper Transfer Lemmas -/

private lemma one_le_top_withTop : (1 : ℕ∞ω) ≤ ∞ := by simp

private lemma secondCountable_of_compact_charted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] :
    SecondCountableTopology M := by
  have : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

private lemma isContinuousRiemannianBundle_of_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

section ConditionalNashTransfers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Any `C^r` isometric embedding into a Riemannian manifold forgets to a `C^r` smooth
embedding. -/
theorem exists_isSmoothEmbedding_of_isIsometricEmbedding
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {r : ℕ∞ω} (h : ∃ f : M → N, IsIsometricEmbedding I J r f) :
    ∃ f : M → N, Manifold.IsSmoothEmbedding I J r f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.isSmoothEmbedding⟩

/-- Upgrade any `C^r` (`1 ≤ r`) isometric embedding into a real inner product space `F` to record
preservation of curve lengths `pathELength` and the `1`-Lipschitz inequality
`edist (f x) (f y) ≤ riemannianEDist I x y`. -/
theorem exists_isIsometricEmbedding_and_pathELength_eq_of_exists
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℕ∞ω} (hr : 1 ≤ r)
    (h : ∃ f : M → F, IsIsometricEmbedding I 𝓘(ℝ, F) r f) :
    ∃ f : M → F,
      IsIsometricEmbedding I 𝓘(ℝ, F) r f ∧
      (∀ (γ : ℝ → M) (a b : ℝ), MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo a b) →
        pathELength 𝓘(ℝ, F) (f ∘ γ) a b = pathELength I γ a b) ∧
      (∀ x y : M, edist (f x) (f y) ≤ riemannianEDist I x y) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, fun _ _ _ hγ ↦ hf.isIsometricImmersion.pathELength_comp hr hγ,
    fun x y ↦ hf.isIsometricImmersion.edist_le_riemannianEDist hr x y⟩

/-- Existence of `C^r` (`1 ≤ r`) isometric embeddings of `M₁` into `ℝ^{N₁}` and `M₂` into `ℝ^{N₂}`
yields a `C^r` isometric embedding of `M₁ × M₂` into `ℝ^{N₁ + N₂}`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {r : ℕ∞ω} [IsManifold I₁ r M₁] [IsManifold I₂ r M₂] (hr : 1 ≤ r)
    {N₁ N₂ : ℕ}
    (h₁ : ∃ f₁ : M₁ → EuclideanSpace ℝ (Fin N₁),
      IsIsometricEmbedding I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin N₁)) r f₁)
    (h₂ : ∃ f₂ : M₂ → EuclideanSpace ℝ (Fin N₂),
      IsIsometricEmbedding I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin N₂)) r f₂) :
    ∃ f : M₁ × M₂ → EuclideanSpace ℝ (Fin (N₁ + N₂)),
      IsIsometricEmbedding (I₁.prod I₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N₁ + N₂))) r f := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  exact ⟨_, IsIsometricEmbedding.prod_euclideanSpace hf₁ hf₂ hr⟩

/-- Combine a `C^∞` isometric embedding of `M` into `ℝ^N` with a `C¹` small-ball isometric
embedding transfer from `C¹` smooth embeddings to obtain a `C¹` isometric embedding into the open
ball of radius `R`. -/
theorem exists_isIsometricEmbedding_one_euclideanSpace_ball_of_exists
    {N : ℕ} {R : ℝ}
    (hnash : ∃ e : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hball : ∀ {e : M → EuclideanSpace ℝ (Fin N)},
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e →
      ∃ f : M → EuclideanSpace ℝ (Fin N),
        IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
          ∀ x : M, ‖f x‖ < R) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, ‖f x‖ < R := by
  obtain ⟨e, he⟩ := hnash
  exact hball (he.of_le one_le_top_withTop).isSmoothEmbedding

end ConditionalNashTransfers

section ConditionalNashKuiperTransfers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Under standard Lean axioms, transfer of `C¹` Nash–Kuiper `C⁰`-approximation from `ℝ^(dim F)`
to an arbitrary
finite-dimensional real inner product space `F`. -/
theorem exists_isIsometricEmbedding_one_innerProductSpace_of_euclideanSpace
    [I.Boundaryless] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f₀ : M → F} (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f₀) {ε : ℝ}
    (h : ∀ {g₀ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ F))},
      IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 1 g₀ →
      ∃ g : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)),
        IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 1 g ∧
          ∀ x : M, dist (g x) (g₀ x) < ε) :
    ∃ f : M → F,
      IsIsometricEmbedding I 𝓘(ℝ, F) 1 f ∧ ∀ x : M, dist (f x) (f₀ x) < ε := by
  let e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := (stdOrthonormalBasis ℝ F).repr
  have hshort : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 1
      (e ∘ f₀) :=
    e.toLinearIsometry.isStrictlyShortEmbedding_comp hf₀ le_rfl
  obtain ⟨g, hg, hdist⟩ := h hshort
  refine ⟨e.symm ∘ g, e.symm.toLinearIsometry.isIsometricEmbedding_comp hg le_rfl, fun x ↦ ?_⟩
  simpa [Function.comp_apply, e.symm_apply_apply] using
    (e.symm.isometry.dist_eq (g x) (e (f₀ x))).trans_lt (hdist x)

/-- Under standard Lean axioms, closed-embedding upgrade on a compact manifold: any `C¹` isometric
embedding `f`
within `ε` of `f₀` in `ℝ^N` is automatically a closed topological embedding. -/
theorem exists_isClosed_isIsometricEmbedding_one_euclideanSpace_of_exists_emb
    [CompactSpace M] {N : ℕ} {f₀ : M → EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (h : ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, dist (f x) (f₀ x) < ε) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        IsClosedEmbedding f ∧ ∀ x : M, dist (f x) (f₀ x) < ε := by
  obtain ⟨f, hf, hdist⟩ := h
  exact ⟨f, hf, hf.isClosedEmbedding, hdist⟩

/-- Under standard Lean axioms, forgetful transfer from `C¹` isometric embeddings within `ε` of
`f₀` in `ℝ^N` to
`C¹` isometric immersions within `ε` of `f₀`. -/
theorem exists_isIsometricImmersion_one_euclideanSpace_of_exists_emb
    {N : ℕ} {f₀ : M → EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (h : ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, dist (f x) (f₀ x) < ε) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, dist (f x) (f₀ x) < ε := by
  obtain ⟨f, hf, hdist⟩ := h
  exact ⟨f, hf.isIsometricImmersion, hdist⟩

end ConditionalNashKuiperTransfers

section ConditionalSharpDichotomies

attribute [local instance] roundMetricCircle finrank_real_complex_fact'
  circleChartedSpaceAux instIsContMDiffRiemannianBundleCircleIso

/-- **Under standard Lean axioms, conditional sharp `C¹`-vs-`C³` dichotomy for the flat `2`-torus
in `ℝ³`**: given a
`C¹` isometric embedding `T² ↪ ℝ³`, combine it with the (under standard Lean axioms) Gauss-equation
`C³` non-immersion
obstruction for `T²` in `ℝ³`. -/
theorem flatTorusTwo_c1_vs_c3_dichotomy_of_c1
    (hc1 : ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) 1 f) :
    (∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) 1 f) ∧
    ¬ ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion ((𝓡 1).prod (𝓡 1)) (𝓡 3) 3 f :=
  ⟨hc1, not_exists_isIsometricImmersion_three_flatTorusTwo_euclideanSpace_three⟩

end ConditionalSharpDichotomies

/-- **Under standard Lean axioms, conditional sharp `C¹`-vs-`C³` small-ball dichotomy for round
`n`-spheres in
`ℝ^(n + 1)`**: for `n ≥ 2` and `R < 1`, given a `C¹` isometric embedding of `Sⁿ` into the open ball
`{v | ‖v‖ < R}`, combine it with (under standard Lean axioms) maximum-sphere curvature rigidity
showing no `C³`
isometric immersion lands in `closedBall 0 R`. -/
theorem sphere_c1_ball_vs_c3_closedBall_of_c1 {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR1 : R < 1)
    (hc1 : ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)),
      IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) 1 f ∧ ∀ x, ‖f x‖ < R) :
    (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)),
      IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) 1 f ∧
        ∀ x, f x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
    ¬ ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)),
      IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 3 f ∧
        ∀ x, f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hball⟩ := hc1
    exact ⟨f, hf, fun x ↦ by simpa [Metric.mem_ball, dist_zero_right] using hball x⟩
  · rintro ⟨f, hf, hcb⟩
    obtain ⟨p, hp⟩ := exists_one_le_norm_of_isIsometricImmersion_three_sphere hn
      (finrank_euclideanSpace_fin (n := n + 1)) hf
    have hpR : ‖f p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcb p
    linarith

/-! ### 3. standard Lean axioms Conditional Hilbert and `ℍ²` Dimension-Bracket Transfers -/

namespace UpperHalfSpace

/-- Under standard Lean axioms, dimension monotonicity for `ℍ²` non-immersion: non-existence of a
`C²` isometric
immersion `ℍ² → ℝ³` implies non-existence into `ℝ^N` for every `N ≤ 3`. -/
theorem not_exists_isIsometricImmersion_two_euclideanSpace_of_le_three_of_three
    {N : ℕ} (hN : N ≤ 3)
    (h3 : ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f) :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 f := by
  rintro ⟨f, hf⟩
  exact h3
    ⟨euclideanSpaceIncl N 3 ∘ f,
      ((isIsometricEmbedding_euclideanSpaceIncl hN).isIsometricImmersion.of_le (by simp)).comp
        hf (by norm_num)⟩

/-- Under standard Lean axioms, inner-product-space transfer for `ℍ²` non-immersion: non-existence
of a `C²` isometric
immersion `ℍ² → ℝ³` implies non-existence into any real inner product space `F` of dimension
`≤ 3`. -/
theorem not_exists_isIsometricImmersion_innerProductSpace_of_three
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F ≤ 3)
    (h3 : ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f) :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → F,
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, F) 2 f := by
  rintro ⟨f, hf⟩
  exact not_exists_isIsometricImmersion_two_euclideanSpace_of_le_three_of_three hF h3
    ⟨(stdOrthonormalBasis ℝ F).repr ∘ f,
      (stdOrthonormalBasis ℝ F).repr.toLinearIsometry.isIsometricImmersion_comp hf (by norm_num)⟩

/-- Under standard Lean axioms, positive-constant metric rescaling transfer for `ℍ²`
non-immersion: non-existence of
a `C²` isometric immersion `ℍ² → ℝ³` implies non-existence for `(ℍ², c · g)` for every `c > 0`
(constant negative curvature `-1 / c`). -/
theorem not_exists_isIsometricImmersion_rescaled_of_three
    {c : ℝ} (hc : 0 < c)
    (h3 : ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f) :
    ¬ ∃ f : WithMetric
        ((UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))).rescale
          (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f := by
  let g := UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))
  let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  rintro ⟨f, hf⟩
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let f₀ : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (Real.sqrt c)⁻¹ • f (WithMetric.toWithMetric g' x)
  have hf_eq : f = fun x : WithMetric g' ↦ Real.sqrt c • f₀ x.ofWithMetric := by
    funext x
    simp [f₀, smul_smul, mul_inv_cancel₀ hsc.ne']
  have hf₀_wm : IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 (fun x : WithMetric g ↦ f₀ x.ofWithMetric) :=
    (isIsometricImmersion_smul_sqrt_withMetric_rescale_iff g hc (by norm_num)).mp (hf_eq ▸ hf)
  let d : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ≃ₘ^2⟮
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)),
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))⟯ WithMetric g :=
    (WithMetric.diffeomorph g 2).symm
  have hf₀_imm : IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f₀ := by
    have hcomp : f₀ = (fun x : WithMetric g ↦ f₀ x.ofWithMetric) ∘ ⇑d := by
      funext x; simp [d]
    refine isIsometricImmersion_iff.mpr
      ⟨hcomp ▸ isImmersion_comp_diffeomorph d hf₀_wm.isImmersion, fun x v w ↦ ?_⟩
    let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    let x' : WithMetric g := WithMetric.toWithMetric g x
    let v' : TangentSpace J x' := mfderiv J J (WithMetric.toWithMetric g) x v
    let w' : TangentSpace J x' := mfderiv J J (WithMetric.toWithMetric g) x w
    have hx := hf₀_wm.inner_mfderiv x' v' w'
    rw [inner_mfderiv_eq_inner_mvfderiv,
      show (fun y : WithMetric g ↦ f₀ y.ofWithMetric) = f₀ ∘ WithMetric.ofWithMetric from rfl,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply,
      WithMetric.inner_def] at hx
    dsimp only [x', v', w'] at hx
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hx
    rw [inner_mfderiv_eq_inner_mvfderiv, hx, UpperHalfSpace.inner_def,
      UpperHalfSpace.riemannianMetric_inner]
  exact h3 ⟨f₀, hf₀_imm⟩

private lemma secondCountable_hyperbolicPlane :
    SecondCountableTopology (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) := by
  let eOpen : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ≃ₜ
      upperHalfSpaceOpens (EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun x ↦
        ⟨x, mem_upperHalfSpaceOpens.mpr (by rw [UpperHalfSpace.snd_coe]; exact x.height_pos)⟩
      invFun := fun p ↦ UpperHalfSpace.mk p.1 (mem_upperHalfSpaceOpens.mp p.2)
      left_inv := UpperHalfSpace.mk_coe
      right_inv := fun p ↦ Subtype.ext (UpperHalfSpace.coe_mk p.1 (mem_upperHalfSpaceOpens.mp p.2))
      continuous_toFun := UpperHalfSpace.contMDiff_coe.continuous.subtype_mk _
      continuous_invFun := by
        have hcomp :
            UpperHalfSpace.coe ∘
              (fun p : upperHalfSpaceOpens (EuclideanSpace ℝ (Fin 1)) ↦
                UpperHalfSpace.mk p.1 (mem_upperHalfSpaceOpens.mp p.2)) = Subtype.val :=
          funext fun p ↦ UpperHalfSpace.coe_mk p.1 (mem_upperHalfSpaceOpens.mp p.2)
        have hcmd : ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) ∞
            (fun p : upperHalfSpaceOpens (EuclideanSpace ℝ (Fin 1)) ↦
              UpperHalfSpace.mk p.1 (mem_upperHalfSpaceOpens.mp p.2)) :=
          UpperHalfSpace.contMDiff_coe_comp_iff.mp (by rw [hcomp]; exact contMDiff_subtype_val)
        exact hcmd.continuous }
  exact eOpen.isEmbedding.secondCountableTopology

private lemma isContMDiffRiemannianBundle_top_hyperbolicPlane :
    IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) ∞
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) x) :=
  (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) ω
    _ _).of_le le_top

/-- **Under standard Lean axioms, conditional `[4, 51]` Euclidean embedding dimension bracket for
`ℍ²`**: from
Hilbert's `C²` non-immersion in `ℝ³` and Nash's `C^∞` isometric embedding of `ℍ²` into
`ℝ^(nashEmbeddingDim 2)`, deduce that `ℍ²` admits no `C²` isometric immersion into `ℝ^N` for
`N ≤ 3` and admits a `C^∞` isometric embedding into `ℝ^N` for every `N ≥ 51`. -/
theorem isometricEmbedding_dimension_dichotomy_of_hilbert_nash
    (hhilbert : ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f)
    (hnash : ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ
          (Fin (nashEmbeddingDim (Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))))),
      IsIsometricEmbedding 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ
          (Fin (nashEmbeddingDim (Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))))))
        ∞ f) :
    (∀ N ≤ 3, ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 f) ∧
    (∀ N, 51 ≤ N →
      ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
        IsIsometricEmbedding 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f) := by
  refine ⟨fun _ hN ↦
      not_exists_isIsometricImmersion_two_euclideanSpace_of_le_three_of_three hN hhilbert,
    fun N hN ↦ ?_⟩
  have hdim : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  exact exists_isIsometricEmbedding_innerProductSpace_of_euclideanSpace
    (F := EuclideanSpace ℝ (Fin N))
    (by rw [finrank_euclideanSpace_fin, hdim, nashEmbeddingDim_two]; exact hN)
    one_le_top_withTop hnash

end UpperHalfSpace

/-! ### 4. Headline `@[megatheorem_corollary]` Bundles -/

section HeadlineCorollaries

attribute [local instance] roundMetricCircle finrank_real_complex_fact'
  circleChartedSpaceAux instIsContMDiffRiemannianBundleCircleIso

/-- **Nash–Kuiper `C¹` dichotomies, Hilbert non-immersion, `ℍ²` embedding-dimension bracket, and
Nash smooth embedding corollaries**: bundles (1) Nash–Kuiper approximation in an arbitrary
finite-dimensional real inner product space `F` with `dim M + 1 ≤ dim F`, (2) closed `C¹`
Nash–Kuiper isometric embeddings and `C¹` immersions into `ℝ^N`, (3) `C¹` isometric embeddings of
compact manifolds into arbitrarily small open balls in `ℝ^(nashEmbeddingDim (dim M))`, (4) sharp
`C¹`-vs-`C³` dichotomies for the flat `2`-torus `T² ⊂ ℝ³` and round `n`-spheres `Sⁿ ⊂ B(0, R)`
(`n ≥ 2`, `0 < R < 1`), (5) Hilbert's non-immersion of `ℍ²` into `ℝ^N` (`N ≤ 3`), into
finite-dimensional inner product spaces `F` (`dim F ≤ 3`), and for positively rescaled `(ℍ², c · g)`
into `ℝ³`, (6) the explicit `[4, 51]` Euclidean embedding dimension dichotomy for `ℍ²`, and
(7) Nash's smooth inner-product-space, `IsSmoothEmbedding`, `pathELength`/`riemannianEDist`, and
product-manifold `M₁ × M₂` corollaries. -/
@[megatheorem_corollary]
theorem nash_kuiper_and_hilbert_corollaries.{u₁, u₂, u₃, u₄, u₅, u₆} :
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
        [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        {F : Type u₄} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
        Module.finrank ℝ E + 1 ≤ Module.finrank ℝ F →
        ∀ {f₀ : M → F}, IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f₀ →
        ∀ {ε : ℝ}, 0 < ε →
        ∃ f : M → F,
          IsIsometricEmbedding I 𝓘(ℝ, F) 1 f ∧ ∀ x : M, dist (f x) (f₀ x) < ε) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
        [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        {N : ℕ}, Module.finrank ℝ E + 1 ≤ N →
        ∀ {f₀ : M → EuclideanSpace ℝ (Fin N)},
          IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀ →
        ∀ {ε : ℝ}, 0 < ε →
        ∃ f : M → EuclideanSpace ℝ (Fin N),
          IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
            IsClosedEmbedding f ∧ ∀ x : M, dist (f x) (f₀ x) < ε) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
        [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        {N : ℕ}, Module.finrank ℝ E + 1 ≤ N →
        ∀ {f₀ : M → EuclideanSpace ℝ (Fin N)},
          IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀ →
        ∀ {ε : ℝ}, 0 < ε →
        ∃ f : M → EuclideanSpace ℝ (Fin N),
          IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
            ∀ x : M, dist (f x) (f₀ x) < ε) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
        [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {R : ℝ}, 0 < R →
        ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
          IsIsometricEmbedding I
            𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) 1 f ∧
            ∀ x : M, ‖f x‖ < R) ∧
    ((∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
        IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) 1 f) ∧
      ¬ ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
        IsIsometricImmersion ((𝓡 1).prod (𝓡 1)) (𝓡 3) 3 f) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {R : ℝ}, 0 < R → R < 1 →
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1)),
        IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) 1 f ∧
          ∀ x, f x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
      ¬ ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1)),
        IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 3 f ∧
          ∀ x, f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
    (∀ {N : ℕ}, N ≤ 3 →
      ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
        IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 f) ∧
    (∀ {F : Type u₄} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F ≤ 3 →
      ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → F,
        IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          𝓘(ℝ, F) 2 f) ∧
    (∀ {c : ℝ} (hc : 0 < c),
      ¬ ∃ f : WithMetric
          ((UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))).rescale
            (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) → EuclideanSpace ℝ (Fin 3),
        IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f) ∧
    ((∀ N ≤ 3, ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
        IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 f) ∧
      (∀ N, 51 ≤ N →
        ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin N),
          IsIsometricEmbedding 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
        [SecondCountableTopology M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {F : Type u₄} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
        nashEmbeddingDim (Module.finrank ℝ E) ≤ Module.finrank ℝ F →
        ∃ f : M → F, IsIsometricEmbedding I 𝓘(ℝ, F) ∞ f) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
        [SecondCountableTopology M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)],
        ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
          Manifold.IsSmoothEmbedding I
            𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f) ∧
    (∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u₃} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
        [SecondCountableTopology M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)],
        ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
          IsIsometricEmbedding I
            𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f ∧
          (∀ (γ : ℝ → M) (a b : ℝ), MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo a b) →
            pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))))
              (f ∘ γ) a b = pathELength I γ a b) ∧
          (∀ x y : M, edist (f x) (f y) ≤ riemannianEDist I x y)) ∧
    (∀ {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
        {H₁ : Type u₂} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
        {M₁ : Type u₃} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁]
        [SecondCountableTopology M₁] [IsManifold I₁ ∞ M₁]
        [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
        [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
        {E₂ : Type u₄} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
        {H₂ : Type u₅} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
        {M₂ : Type u₆} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂]
        [SecondCountableTopology M₂] [IsManifold I₂ ∞ M₂]
        [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
        [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)],
        ∃ f : M₁ × M₂ →
            EuclideanSpace ℝ
              (Fin (nashEmbeddingDim (Module.finrank ℝ E₁) +
                nashEmbeddingDim (Module.finrank ℝ E₂))),
          IsIsometricEmbedding (I₁.prod I₂)
            𝓘(ℝ, EuclideanSpace ℝ
              (Fin (nashEmbeddingDim (Module.finrank ℝ E₁) +
                nashEmbeddingDim (Module.finrank ℝ E₂)))) ∞ f) :=
  ⟨fun hF ↦ fun hf₀ ↦ fun hε ↦
      exists_isIsometricEmbedding_one_innerProductSpace_of_euclideanSpace hf₀
        (fun hshort ↦
          exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding hF hshort hε),
    fun hN ↦ fun hf₀ ↦ fun hε ↦
      exists_isClosed_isIsometricEmbedding_one_euclideanSpace_of_exists_emb
        (exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding hN hf₀ hε),
    fun hN ↦ fun hf₀ ↦ fun hε ↦
      exists_isIsometricImmersion_one_euclideanSpace_of_exists_emb
        (exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding hN hf₀ hε),
    fun {E _ _ _ H _ I _ M _ _ _ _ _ _ _ R} hR ↦
      exists_isIsometricEmbedding_one_euclideanSpace_ball_of_exists
        (@exists_isIsometricEmbedding_euclideanSpace_nash E _ _ _ H _ I _ M _ _ _
          (secondCountable_of_compact_charted (I := I)) _ _ _)
        (fun he ↦
          @exists_isIsometricEmbedding_one_euclideanSpace_ball_of_isSmoothEmbedding
            E _ _ _ H _ I _ M _ _ _ _ _ _ (isContinuousRiemannianBundle_of_smooth (I := I))
            (nashEmbeddingDim (Module.finrank ℝ E))
            (succ_le_nashEmbeddingDim_aux (Module.finrank ℝ E)) _ he R hR),
    flatTorusTwo_c1_vs_c3_dichotomy_of_c1
      exists_isIsometricEmbedding_one_flatTorusTwo_euclideanSpace_three,
    fun {n} hn {_} hR hR1 ↦
      sphere_c1_ball_vs_c3_closedBall_of_c1 hn hR1
        (exists_isIsometricEmbedding_one_sphere_euclideanSpace_ball n hR),
    fun hN ↦
      UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_of_le_three_of_three hN
        UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three,
    fun hF ↦
      UpperHalfSpace.not_exists_isIsometricImmersion_innerProductSpace_of_three hF
        UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three,
    fun hc ↦
      UpperHalfSpace.not_exists_isIsometricImmersion_rescaled_of_three hc
        UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three,
    UpperHalfSpace.isometricEmbedding_dimension_dichotomy_of_hilbert_nash
      UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three
      (@exists_isIsometricEmbedding_euclideanSpace_nash _ _ _ _ _ _ _ _ _ _ _ _
        UpperHalfSpace.secondCountable_hyperbolicPlane _ _
        UpperHalfSpace.isContMDiffRiemannianBundle_top_hyperbolicPlane),
    fun {_ _ _ _ _ _ I _ M _ _ _ _ _ _ _ _ _ _ _} hF ↦
      exists_isIsometricEmbedding_innerProductSpace_of_euclideanSpace hF one_le_top_withTop
        (exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)),
    fun {_ _ _ _ _ _ I _ M _ _ _ _ _ _ _} ↦
      exists_isSmoothEmbedding_of_isIsometricEmbedding
        (exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)),
    fun {_ _ _ _ _ _ I _ M _ _ _ _ _ _ _} ↦
      exists_isIsometricEmbedding_and_pathELength_eq_of_exists one_le_top_withTop
        (exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)),
    fun {_ _ _ _ _ _ I₁ _ M₁ _ _ _ _ _ _ _ _ _ _ _ _ _ I₂ _ M₂ _ _ _ _ _ _ _} ↦
      exists_isIsometricEmbedding_euclideanSpace_prod one_le_top_withTop
        (exists_isIsometricEmbedding_euclideanSpace_nash (I := I₁) (M := M₁))
        (exists_isIsometricEmbedding_euclideanSpace_nash (I := I₂) (M := M₂))⟩

end HeadlineCorollaries

end TauCeti

end
