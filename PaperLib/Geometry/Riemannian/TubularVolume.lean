/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TubularVolume.NormalGeodesics
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

/-!
# Fermi Tubular Volume Formula under Constant Mean Curvature

Pure-proof under standard Lean axioms of the Fermi tubular coordinates, pointwise Jacobi
determinant ODE, and the exact
tubular volume formula for focal-free tubes around closed hypersurfaces with constant mean curvature
level sets (`-Δ s_M = (n - 1) tan s_M`), without assuming global orientability of the hypersurface.

## Main declarations

* `TauCeti.Manifold.MinimalSubmanifoldWitness`, `nonempty_minimalSubmanifoldWitness`: bundled
  compact `C^∞` minimal isometric-embedding witness for `IsClosedMinimalSubmanifold`.
* `TauCeti.Manifold.closedMinimalSubmanifoldVolume`, `_def`, `_eq_zero_of_not`, `_nonneg`,
  `_eq_of_isIsometricEmbedding`, `_pos`, `closedMinimalSubmanifoldVolume_equatorSet`,
  `closedMinimalSubmanifoldVolume_euclidean_eq_zero`: canonical intrinsic volume of a closed minimal
  submanifold, with positivity, parametrization invariance, and sphere/Euclidean witnesses.
-/

public section

universe u v

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 3. Canonical intrinsic minimal-submanifold volume -/

section MinimalSubmanifoldVolume

/-- A bundled compact `C^∞` minimal isometric-embedding parametrization witnessing
`IsClosedMinimalSubmanifold I M k S`. -/
structure MinimalSubmanifoldWitness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (k : ℕ) (S : Set M) : Type (u + 1) where
  /-- Parametrizing compact Riemannian manifold. -/
  X : Type u
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [comp : CompactSpace X]
  [ne : Nonempty X]
  [chart : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
  [man : IsManifold (𝓡 k) ∞ X]
  [riem : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
  [smooth : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
    (fun x : X ↦ TangentSpace (𝓡 k) x)]
  /-- Isometric embedding onto `S`. -/
  f : X → M
  /-- Smooth isometric embedding witness for `f`. -/
  hf : IsIsometricEmbedding (𝓡 k) I ∞ f
  /-- Image equality identifying `Set.range f` with `S`. -/
  hrange : Set.range f = S
  /-- Zero mean curvature condition at every point of `X`. -/
  hH : ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0

attribute [instance] MinimalSubmanifoldWitness.top MinimalSubmanifoldWitness.t2
  MinimalSubmanifoldWitness.comp MinimalSubmanifoldWitness.ne MinimalSubmanifoldWitness.chart
  MinimalSubmanifoldWitness.man MinimalSubmanifoldWitness.riem MinimalSubmanifoldWitness.smooth

/-- Every `IsClosedMinimalSubmanifold` admits a `MinimalSubmanifoldWitness`. -/
theorem nonempty_minimalSubmanifoldWitness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {S : Set M} (h : IsClosedMinimalSubmanifold I M k S) :
    Nonempty (MinimalSubmanifoldWitness I M k S) := by
  rcases isClosedMinimalSubmanifold_iff.mp h with ⟨X, _, _, _, _, _, _, _, _, f, hf, hrange, hH⟩
  exact ⟨⟨X, f, hf, hrange, hH⟩⟩

/-- The canonical intrinsic `k`-dimensional Riemannian volume of a closed `k`-dimensional minimal
submanifold `S ⊆ M`, defined via any compact smooth isometric parametrization when
`IsClosedMinimalSubmanifold I M k S` holds, and `0` otherwise. -/
@[expose] def closedMinimalSubmanifoldVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (k : ℕ) (S : Set M) : ℝ :=
  @dite ℝ (IsClosedMinimalSubmanifold I M k S) (Classical.propDecidable _)
    (fun h ↦
      let w := Classical.choice (nonempty_minimalSubmanifoldWitness h)
      have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
          (fun x : w.X ↦ TangentSpace (𝓡 k) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 k) (n := ∞)
      let _ : MeasurableSpace w.X := borel w.X
      have _ : BorelSpace w.X := ⟨rfl⟩
      (riemannianVolume (𝓡 k) w.X).real Set.univ)
    (fun _ ↦ 0)

/-- Definitional unfolding of `closedMinimalSubmanifoldVolume`. -/
theorem closedMinimalSubmanifoldVolume_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (k : ℕ) (S : Set M) :
    closedMinimalSubmanifoldVolume I M k S =
      @dite ℝ (IsClosedMinimalSubmanifold I M k S) (Classical.propDecidable _)
        (fun h ↦
          let w := Classical.choice (nonempty_minimalSubmanifoldWitness h)
          have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
              (fun x : w.X ↦ TangentSpace (𝓡 k) x) :=
            IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 k) (n := ∞)
          let _ : MeasurableSpace w.X := borel w.X
          have _ : BorelSpace w.X := ⟨rfl⟩
          (riemannianVolume (𝓡 k) w.X).real Set.univ)
        (fun _ ↦ 0) :=
  rfl

/-- `closedMinimalSubmanifoldVolume` vanishes when `S` is not a closed minimal submanifold. -/
theorem closedMinimalSubmanifoldVolume_eq_zero_of_not
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {S : Set M} (h : ¬ IsClosedMinimalSubmanifold I M k S) :
    closedMinimalSubmanifoldVolume I M k S = 0 := by
  rw [closedMinimalSubmanifoldVolume_def, dite_eq_right h]

/-- `closedMinimalSubmanifoldVolume` is always nonnegative. -/
theorem closedMinimalSubmanifoldVolume_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (k : ℕ) (S : Set M) :
    0 ≤ closedMinimalSubmanifoldVolume I M k S := by
  classical
  by_cases h : IsClosedMinimalSubmanifold I M k S
  · rw [closedMinimalSubmanifoldVolume_def, dite_eq_left h]
    exact measureReal_nonneg
  · rw [closedMinimalSubmanifoldVolume_eq_zero_of_not h]

/-- If `S` is a closed minimal submanifold parametrized by any compact isometric embedding
`f : X → M`, then `closedMinimalSubmanifoldVolume I M k S` equals the total Riemannian volume
of `X`. -/
theorem closedMinimalSubmanifoldVolume_eq_of_isIsometricEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {S : Set M} (hmin : IsClosedMinimalSubmanifold I M k S)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X]
    [MeasurableSpace X] [BorelSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 k) I ∞ f) (hrange : Set.range f = S) :
    closedMinimalSubmanifoldVolume I M k S = (riemannianVolume (𝓡 k) X).real Set.univ := by
  rw [closedMinimalSubmanifoldVolume_def, dite_eq_left hmin]
  let w := Classical.choice (nonempty_minimalSubmanifoldWitness hmin)
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
      (fun x : w.X ↦ TangentSpace (𝓡 k) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 k) (n := ∞)
  let _ : MeasurableSpace w.X := borel w.X; have _ : BorelSpace w.X := ⟨rfl⟩
  exact riemannianTotalVolume_eq_of_isIsometricEmbedding_range_eq (by simp)
    w.hf hf (w.hrange.trans hrange.symm)

/-- A closed minimal submanifold has strictly positive intrinsic volume. -/
theorem closedMinimalSubmanifoldVolume_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {S : Set M} (hmin : IsClosedMinimalSubmanifold I M k S) :
    0 < closedMinimalSubmanifoldVolume I M k S := by
  let w := Classical.choice (nonempty_minimalSubmanifoldWitness hmin)
  let _ : MeasurableSpace w.X := borel w.X
  have _ : BorelSpace w.X := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
      (fun x : w.X ↦ TangentSpace (𝓡 k) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 k) (n := ∞)
  rw [closedMinimalSubmanifoldVolume_eq_of_isIsometricEmbedding hmin w.hf w.hrange,
    ← TauCeti.riemannianTotalVolume_def]
  exact TauCeti.riemannianTotalVolume_pos

/-- **Positive witness.** For `1 ≤ k` and unit `v ∈ ℝ^{k+2}`, the intrinsic `k`-volume of the
equatorial sphere `equatorSet v ⊆ S^{k+1}` equals `TauCeti.roundSphereVolume k`. -/
theorem closedMinimalSubmanifoldVolume_equatorSet {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin (k + 2))} (hv : ‖v‖ = 1) :
    closedMinimalSubmanifoldVolume (𝓡 (k + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) k (equatorSet v) =
      TauCeti.roundSphereVolume k := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = (k + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmin := (isClosedConnectedMinimalSubmanifold_equatorSet hk hv).isClosedMinimalSubmanifold
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := (ℝ ∙ v)ᗮ
  have hK_dim : Module.finrank ℝ K = k + 1 := by
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ K = k + 2 at hsum
    omega
  let eK : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] K :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hK_dim)).repr.symm
  let L : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    K.subtypeₗᵢ.comp eK.toLinearIsometry
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    fun p ↦ ⟨L (p : EuclideanSpace ℝ (Fin (k + 1))), by
      rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp p.2]⟩
  have hf_cmd : ContMDiff (𝓡 k) (𝓡 (k + 1)) ∞ f :=
    ((L.toContinuousLinearMap.contDiff.comp_contMDiff contMDiff_coe_sphere).codRestrict_sphere
      (n := k + 1) fun p ↦ (f p).2).of_le le_top
  have hf_mvf (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (w : TangentSpace (𝓡 k) p) :
      mvfderiv (𝓡 (k + 1)) Subtype.val (f p) (mfderiv (𝓡 k) (𝓡 (k + 1)) f p w) =
        L (mvfderiv (𝓡 k) Subtype.val p w) := by
    rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
      (hf_cmd.mdifferentiableAt (by simp))]
    change mvfderiv (𝓡 k) (L.toContinuousLinearMap ∘ Subtype.val) p w = _
    rw [mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero) w]
    rfl
  have hf_iso : IsIsometricImmersion (𝓡 k) (𝓡 (k + 1)) ∞ f := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hf_cmd, fun p w₁ w₂ ↦ ?_⟩
    rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere,
      hf_mvf p w₁, hf_mvf p w₂, L.inner_map_map]
  have hf_emb : IsIsometricEmbedding (𝓡 k) (𝓡 (k + 1)) ∞ f :=
    isIsometricEmbedding_of_isIsometricImmersion_of_injective hf_iso fun p₁ p₂ h ↦ by
      have h1 : f p₁ = f p₂ := h
      simp only [f, Subtype.mk.injEq, L, LinearIsometry.coe_comp, Function.comp_apply,
        Submodule.coe_subtypeₗᵢ] at h1
      exact Subtype.ext (eK.injective (Subtype.ext h1))
  have hf_range : Set.range f = equatorSet v := by
    ext q
    simp only [Set.mem_range, mem_equatorSet_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eK (p : _)).2
    · intro hq
      have hqK : (q : EuclideanSpace ℝ (Fin (k + 2))) ∈ K :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hq
      let x : EuclideanSpace ℝ (Fin (k + 1)) := eK.symm ⟨(q : _), hqK⟩
      refine ⟨⟨x, by rw [mem_sphere_zero_iff_norm]; simp [x]⟩, Subtype.ext ?_⟩
      change (eK (eK.symm ⟨(q : EuclideanSpace ℝ (Fin (k + 2))), hqK⟩) :
        EuclideanSpace ℝ (Fin (k + 2))) = (q : EuclideanSpace ℝ (Fin (k + 2)))
      simp
  rw [closedMinimalSubmanifoldVolume_eq_of_isIsometricEmbedding hmin hf_emb hf_range,
    ← TauCeti.riemannianTotalVolume_def,
    TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume]

/-- **Negative witness.** No subset of Euclidean space (`ℝ²` in particular) is a closed minimal
submanifold of positive dimension, so `closedMinimalSubmanifoldVolume` vanishes on `ℝ²`. -/
theorem closedMinimalSubmanifoldVolume_euclidean_eq_zero
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (hk : 1 ≤ k) (S : Set F) :
    closedMinimalSubmanifoldVolume 𝓘(ℝ, F) F k S = 0 :=
  closedMinimalSubmanifoldVolume_eq_zero_of_not (not_isClosedMinimalSubmanifold_euclidean hk S)

end MinimalSubmanifoldVolume

end TauCeti.Manifold

end
