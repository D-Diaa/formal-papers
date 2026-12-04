/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Global Rigidity of Local Riemannian Isometries into Inner Product Spaces

This module proves the flat-target Cartan–Hadamard / Euclidean covering rigidity theorem: every
local Riemannian isometry from a connected, Hausdorff, boundaryless, geodesically complete smooth
Riemannian manifold into a finite-dimensional real inner product space is a global smooth
Riemannian isometry, together with its Hopf–Rinow complete-metric specialization and concrete
positive and sharpness witnesses in `ℝ²`.

## Main declarations

- `Manifold.bijective_of_isLocalRiemannianIsometry_innerProductSpace`: any local Riemannian
  isometry from a connected, Hausdorff, boundaryless, geodesically complete smooth Riemannian
  manifold into a finite-dimensional real inner product space is bijective.
- `Manifold.riemannianIsometryOfLocal` and
  `Manifold.coe_riemannianIsometryOfLocal`: upgrades such a local
  Riemannian isometry to a global `TauCeti.RiemannianIsometry` whose coercion is `f`.
- `Manifold.riemannianIsometryOfLocalComplete` and
  `Manifold.coe_riemannianIsometryOfLocalComplete`: metric-complete specialization via
  Hopf–Rinow (`isGeodesicallyCompleteAt_of_completeSpace`).
- `Manifold.witness_translation_riemannianIsometry_euclideanSpace`,
  `Manifold.witness_openUnitBall_not_surjective`, and
  `Manifold.witness_sumEuclidean_not_injective`: positive witness on `ℝ²` and sharpness
  counterexamples showing neither completeness nor connectedness can be dropped.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Manifold

/-! ### 1. Global rigidity for local Riemannian isometries into inner product spaces -/

section Rigidity

/-- A local Riemannian isometry from a connected, Hausdorff, boundaryless, geodesically complete
smooth Riemannian manifold `M` into a finite-dimensional real inner product space `F` is a
bijection. -/
theorem bijective_of_isLocalRiemannianIsometry_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsLocalRiemannianIsometry I 𝓘(ℝ, F) f)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Function.Bijective f := by
  obtain ⟨p₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  obtain ⟨L₀, hL₀⟩ := hf.isInvertible_mfderiv p₀
  let e₀ : F ≃L[ℝ] TangentSpace I p₀ := (ContinuousLinearEquiv.refl ℝ F).trans L₀.symm
  let σ : F → M := fun y ↦ riemannianExp I M p₀ (e₀ (y - f p₀))
  have hexp_univ : expDomain I M p₀ = univ := expDomain_eq_univ_iff.2 (hcomp p₀)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F
      (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hfs_apply (y : F) : f (σ y) = y := by
    let v : TangentSpace I p₀ := e₀ (y - f p₀)
    let γ : ℝ → M := maximalGeodesic I M p₀ v
    have hgeod_univ : geodesicInterval I M p₀ v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
    have hγ : IsGeodesicCurveOnFrom I γ univ p₀ v :=
      hgeod_univ ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p₀ v
    have hfγ : IsGeodesicCurveOnFrom 𝓘(ℝ, F) (f ∘ γ) univ (f p₀) (y - f p₀) := by
      refine ⟨hf.isGeodesicCurveOn_comp hγ.isGeodesicCurveOn, mem_univ 0, ?_⟩
      have hlift := tangentMap_curveVelocityLiftWithin (I := I) (J := 𝓘(ℝ, F)) (u := univ)
        (hf.mdifferentiableAt (γ 0))
        (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem)
        (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem).uniqueMDiffWithinAt
      have hLv : mfderiv I 𝓘(ℝ, F) f p₀ v = y - f p₀ := by
        have h1 : mfderiv I 𝓘(ℝ, F) f p₀ v = L₀ v :=
          DFunLike.congr_fun hL₀.symm v
        exact h1.trans (L₀.apply_symm_apply (y - f p₀))
      calc TotalSpace.mk' F ((f ∘ γ) 0) (curveVelocityWithin 𝓘(ℝ, F) (f ∘ γ) univ 0)
          = curveVelocityLiftWithin 𝓘(ℝ, F) (f ∘ γ) univ 0 :=
            (curveVelocityLiftWithin_apply (I := 𝓘(ℝ, F)) (f ∘ γ) univ 0).symm
        _ = tangentMap I 𝓘(ℝ, F) f (curveVelocityLiftWithin I γ univ 0) := hlift.symm
        _ = tangentMap I 𝓘(ℝ, F) f (TotalSpace.mk' E p₀ v) := by
            simpa only [curveVelocityLiftWithin_apply] using
              congrArg (tangentMap I 𝓘(ℝ, F) f) hγ.initial_eq
        _ = TotalSpace.mk' F (f p₀) (mfderiv I 𝓘(ℝ, F) f p₀ v) :=
            TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
        _ = TotalSpace.mk' F (f p₀) (y - f p₀) := by rw [hLv]
    have hline := (isGeodesicCurveOnFrom_iff_eqOn_add_smul (F := F)
      uniqueDiffOn_univ isPreconnected_univ (mem_univ 0)).1 hfγ (mem_univ (1 : ℝ))
    simpa [σ, v, γ, riemannianExp_def] using hline
  have hfs : f ∘ σ = id := funext hfs_apply
  have hσ_smooth : ContMDiff 𝓘(ℝ, F) I ∞ σ := by
    have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I p₀) I ∞ (riemannianExp I M p₀) :=
      contMDiffOn_univ.1 (hexp_univ ▸ contMDiffOn_riemannianExp (I := I) (M := M) p₀)
    have haff : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p₀) ∞
        (fun y : F ↦ e₀ (y - f p₀)) :=
      (e₀.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact hexp_sm.comp haff
  have hf_loc : IsLocalDiffeomorph I 𝓘(ℝ, F) ∞ f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) hf.isInvertible_mfderiv
  have hσ_loc : IsLocalDiffeomorph 𝓘(ℝ, F) I ∞ σ := fun y ↦ by
    have hcomp_loc : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (f ∘ σ) y := by
      rw [hfs]
      exact (Diffeomorph.refl 𝓘(ℝ, F) F ∞).isLocalDiffeomorph y
    exact hcomp_loc.of_comp_left (hf_loc (σ y)) hσ_smooth.continuous.continuousAt
  have hrange_eq : Set.range σ = {q : M | σ (f q) = q} := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨f q, hq⟩⟩
    rintro ⟨y, rfl⟩
    change σ (f (σ y)) = σ y
    rw [hfs_apply]
  have hrange_clopen : IsClopen (Set.range σ) := by
    refine ⟨?_, hσ_loc.isOpen_range⟩
    rw [hrange_eq]
    exact isClosed_eq (hσ_smooth.continuous.comp hf.contMDiff.continuous) continuous_id
  have hrange_univ : Set.range σ = univ :=
    hrange_clopen.eq_univ ⟨σ 0, 0, rfl⟩
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ⟨σ y, hfs_apply y⟩⟩
  have hinv (q : M) : σ (f q) = q := by
    have hmem : q ∈ {x : M | σ (f x) = x} := by
      rw [← hrange_eq, hrange_univ]
      exact mem_univ q
    exact hmem
  calc q₁ = σ (f q₁) := (hinv q₁).symm
    _ = σ (f q₂) := congrArg σ hq
    _ = q₂ := hinv q₂

/-- Every local Riemannian isometry from a connected, Hausdorff, boundaryless, geodesically complete
smooth Riemannian manifold `M` into a finite-dimensional real inner product space `F` is a global
smooth Riemannian isometry. -/
def riemannianIsometryOfLocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsLocalRiemannianIsometry I 𝓘(ℝ, F) f)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    RiemannianIsometry I 𝓘(ℝ, F) M F :=
  let hf_loc : IsLocalDiffeomorph I 𝓘(ℝ, F) ∞ f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) hf.isInvertible_mfderiv
  let hbij : Function.Bijective f :=
    bijective_of_isLocalRiemannianIsometry_innerProductSpace hf hcomp
  { toDiffeomorph := hf_loc.diffeomorphOfBijective hbij
    inner_mfderiv' := fun x v w ↦ by
      rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
      exact hf.inner_mfderiv x v w }

/-- The global Riemannian isometry constructed by
`riemannianIsometryOfLocal` has underlying map `f`. -/
@[simp]
theorem coe_riemannianIsometryOfLocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsLocalRiemannianIsometry I 𝓘(ℝ, F) f)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    ⇑(riemannianIsometryOfLocal hf hcomp) = f :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective
    (TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) hf.isInvertible_mfderiv)
    (bijective_of_isLocalRiemannianIsometry_innerProductSpace hf hcomp)

/-- Every local Riemannian isometry from a complete, connected, boundaryless smooth Riemannian
manifold `(M, g)` (with its induced Riemannian metric-space structure) into a finite-dimensional
real inner product space `F` is a global smooth Riemannian isometry. -/
def riemannianIsometryOfLocalComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsLocalRiemannianIsometry I 𝓘(ℝ, F) f) :
    RiemannianIsometry I 𝓘(ℝ, F) M F :=
  riemannianIsometryOfLocal hf fun p ↦
    isGeodesicallyCompleteAt_of_completeSpace (I := I) p

/-- The global Riemannian isometry constructed by
`riemannianIsometryOfLocalComplete` has underlying map `f`. -/
@[simp]
theorem coe_riemannianIsometryOfLocalComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsLocalRiemannianIsometry I 𝓘(ℝ, F) f) :
    ⇑(riemannianIsometryOfLocalComplete hf) = f :=
  coe_riemannianIsometryOfLocal hf _

end Rigidity

/-! ### 2. Positive witness and sharpness counterexamples in `ℝ²` -/

section Witnesses

private lemma isContMDiffRiemannianBundle_euclidean2 :
    IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

/-- **Positive witness**: translation by `(1, 0)` on `ℝ²` is a local Riemannian isometry on a
complete, connected, boundaryless Riemannian manifold, and therefore upgrades to a global
`RiemannianIsometry` via `riemannianIsometryOfLocalComplete`. -/
theorem witness_translation_riemannianIsometry_euclideanSpace :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Φ : RiemannianIsometry (𝓡 2) (𝓡 2)
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) f ∧
      f = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + EuclideanSpace.single 0 (1 : ℝ)) ∧
        ⇑Φ = f ∧ Function.Bijective f := by
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    isContMDiffRiemannianBundle_euclidean2
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v₀
  have hA : (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun x ↦ x + v₀ :=
    funext fun x ↦ add_comm v₀ x
  have hf : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + v₀) := by
    rw [← hA, ← AffineIsometryEquiv.coe_toRiemannianIsometry A]
    exact A.toRiemannianIsometry.isLocalRiemannianIsometry
  let Φ : RiemannianIsometry (𝓡 2) (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    riemannianIsometryOfLocalComplete hf
  have hcoe : ⇑Φ = fun x ↦ x + v₀ :=
    coe_riemannianIsometryOfLocalComplete hf
  exact ⟨fun x ↦ x + v₀, Φ, hf, rfl, hcoe, hcoe ▸ Φ.bijective⟩

/-- **Sharpness counterexample (completeness cannot be dropped)**: the inclusion of the open unit
ball `Metric.ball 0 1 ⊆ ℝ²`, equipped with the restricted Euclidean Riemannian metric, is a local
Riemannian isometry on a connected, Hausdorff, boundaryless smooth Riemannian manifold that is not
surjective (and whose domain is neither complete nor geodesically complete). -/
theorem witness_openUnitBall_not_surjective :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
    ConnectedSpace U ∧
    IsRiemannianManifold (𝓡 2) U ∧
    IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ∧
    ¬ Function.Surjective (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ∧
    ¬ CompleteSpace U ∧
    ¬ (∀ p : U, IsGeodesicallyCompleteAt (𝓡 2) U p) := by
  intro U
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    isContMDiffRiemannianBundle_euclidean2
  have hconn : ConnectedSpace U := by
    have hpath : IsPathConnected (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let _ : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hpath
    exact PathConnectedSpace.connectedSpace
  have hrm : IsRiemannianManifold (𝓡 2) U :=
    TopologicalSpace.Opens.isRiemannianManifold_of_convex U
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 2) x,
          (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓡 2) x).symm⟩
      inner_mfderiv := fun x v w ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.inner_tangentSpace_open]
        rfl }
  have hnot_surj : ¬ Function.Surjective (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) := by
    intro hsurj
    obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurj (EuclideanSpace.single 0 (2 : ℝ))
    have hxlt : ‖x‖ < 1 := by simpa [U] using hx
    have hsingle : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.single]
    have hxnorm : ‖x‖ = 2 := by
      rw [show x = EuclideanSpace.single 0 (2 : ℝ) from hxeq]
      exact hsingle
    linarith
  have hnot_comp : ¬ (∀ p : U, IsGeodesicallyCompleteAt (𝓡 2) U p) := fun hcomp ↦
    hnot_surj (bijective_of_isLocalRiemannianIsometry_innerProductSpace hloc hcomp).2
  have hnot_metric_comp : ¬ CompleteSpace U := fun hc ↦
    hnot_comp fun p ↦ isGeodesicallyCompleteAt_of_completeSpace (I := 𝓡 2) p
  exact ⟨hconn, hrm, hloc, hnot_surj, hnot_metric_comp, hnot_comp⟩

/-- **Sharpness counterexample (connectedness cannot be dropped)**: on the disjoint union `ℝ² ⊕ ℝ²`
carrying the disjoint-union flat Euclidean metric, the folding map `Sum.elim id id` is a local
Riemannian isometry on a geodesically complete, Hausdorff, boundaryless smooth Riemannian manifold
that is not injective. -/
theorem witness_sumEuclidean_not_injective :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : T2Space M) (_ : IsManifold (𝓡 2) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (f : M → EuclideanSpace ℝ (Fin 2)),
      (∀ p : M, IsGeodesicallyCompleteAt (𝓡 2) M p) ∧
        IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) f ∧
        ¬ ConnectedSpace M ∧ ¬ Function.Injective f := by
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    isContMDiffRiemannianBundle_euclidean2
  let g₂ := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x)
  let gSum := g₂.sumTangentSpace g₂
  let M := TauCeti.WithMetric gSum
  let _ : T2Space M := (TauCeti.WithMetric.homeomorph gSum).symm.t2Space
  let f₀ : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim id id
  let f : M → EuclideanSpace ℝ (Fin 2) := f₀ ∘ TauCeti.WithMetric.ofWithMetric
  have hf₀_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ f₀ := contMDiff_id.sumElim contMDiff_id
  have hf_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ f := hf₀_sm.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hmf_f₀ (q : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace (𝓡 2) q) :
      mfderiv (𝓡 2) (𝓡 2) f₀ q v = v := by
    cases q with
    | inl x =>
      have hinl_v : mfderiv (𝓡 2) (𝓡 2) (Sum.inl :
          EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) x v = v := by
        rw [mfderiv_sumInl (p := Sum.inl x)]
        rfl
      have hcomp := mfderiv_comp_apply x (hf₀_sm.mdifferentiableAt (x := Sum.inl x) (by simp))
        ((ContMDiff.inl (I := 𝓡 2) (n := ∞)).mdifferentiableAt (x := x) (by simp)) v
      rw [hinl_v] at hcomp
      rw [← hcomp]
      have hinl : f₀ ∘ (Sum.inl :
          EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) = id := rfl
      rw [hinl, mfderiv_id]
      rfl
    | inr y =>
      have hinr_v : mfderiv (𝓡 2) (𝓡 2) (Sum.inr :
          EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) y v = v := by
        rw [mfderiv_sumInr]
        rfl
      have hcomp := mfderiv_comp_apply y (hf₀_sm.mdifferentiableAt (x := Sum.inr y) (by simp))
        ((ContMDiff.inr (I := 𝓡 2) (n := ∞)).mdifferentiableAt (x := y) (by simp)) v
      rw [hinr_v] at hcomp
      rw [← hcomp]
      have hinr : f₀ ∘ (Sum.inr :
          EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) = id := rfl
      rw [hinr, mfderiv_id]
      rfl
  have hmf_f (z : M) (v : TangentSpace (𝓡 2) z) :
      mfderiv (𝓡 2) (𝓡 2) f z v = v := by
    rw [show f = f₀ ∘ TauCeti.WithMetric.ofWithMetric from rfl,
      TauCeti.WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact hmf_f₀ z.ofWithMetric v
  have hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) f :=
    { contMDiff := hf_sm
      isInvertible_mfderiv := fun z ↦
        ⟨ContinuousLinearEquiv.refl ℝ _, ContinuousLinearMap.ext fun v ↦ (hmf_f z v).symm⟩
      inner_mfderiv := fun z v w ↦ by
        rw [hmf_f z v, hmf_f z w]
        refine Eq.symm ((TauCeti.WithMetric.inner_def z v w).trans ?_)
        have hv : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric z v = v :=
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply z v
        have hw : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric z w = w :=
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply z w
        rw [hv, hw]
        cases hz : z.ofWithMetric with
        | inl x =>
          let vx : TangentSpace (𝓡 2) x := v
          let wx : TangentSpace (𝓡 2) x := w
          refine (Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inl g₂ g₂ x vx wx).trans
            ?_
          exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
            x vx wx).trans rfl
        | inr y =>
          let vy : TangentSpace (𝓡 2) y := v
          let wy : TangentSpace (𝓡 2) y := w
          refine (Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inr g₂ g₂ y vy wy).trans
            ?_
          exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
            y vy wy).trans rfl }
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt (𝓡 2) M p := fun p ↦ by
    rw [isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
    intro v
    let _ : IsManifold (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2)) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold (𝓡 2) 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
        (fun z : M ↦ TangentSpace (𝓡 2) z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    cases hp : p.ofWithMetric with
    | inl x =>
      let ι : EuclideanSpace ℝ (Fin 2) → M := TauCeti.WithMetric.toWithMetric gSum ∘ Sum.inl
      have hι_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ ι :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp (ContMDiff.inl (I := 𝓡 2) (n := ∞))
      have hmf_ι (y : EuclideanSpace ℝ (Fin 2)) (u : TangentSpace (𝓡 2) y) :
          mfderiv (𝓡 2) (𝓡 2) ι y u = u := by
        have hinl_u : mfderiv (𝓡 2) (𝓡 2) (Sum.inl :
            EuclideanSpace ℝ (Fin 2) →
              EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) y u = u := by
          rw [mfderiv_sumInl (p := Sum.inl y)]
          rfl
        have hto_u : mfderiv (𝓡 2) (𝓡 2) (TauCeti.WithMetric.toWithMetric gSum) (Sum.inl y) u =
            u :=
          TauCeti.WithMetric.mfderiv_toWithMetric_apply (Sum.inl y) u
        rw [show ι = TauCeti.WithMetric.toWithMetric gSum ∘ Sum.inl from rfl,
          mfderiv_comp_apply y
            (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (Sum.inl y)).mdifferentiableAt
            ((ContMDiff.inl (I := 𝓡 2) (n := ∞)).mdifferentiableAt (x := y) (by simp)),
          hinl_u, hto_u]
      have hι_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) ι :=
        { contMDiff := hι_sm
          isInvertible_mfderiv := fun y ↦
            ⟨ContinuousLinearEquiv.refl ℝ _, ContinuousLinearMap.ext fun u ↦ (hmf_ι y u).symm⟩
          inner_mfderiv := fun y u₁ u₂ ↦ by
            rw [hmf_ι y u₁, hmf_ι y u₂]
            refine (TauCeti.WithMetric.inner_def (ι y) u₁ u₂).trans ?_
            have hu₁ : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (ι y) u₁ = u₁ :=
              TauCeti.WithMetric.mfderiv_ofWithMetric_apply (ι y) u₁
            have hu₂ : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (ι y) u₂ = u₂ :=
              TauCeti.WithMetric.mfderiv_ofWithMetric_apply (ι y) u₂
            rw [hu₁, hu₂]
            refine (Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inl g₂ g₂ y u₁ u₂).trans
              ?_
            exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
              y u₁ u₂).trans rfl }
      let vx : TangentSpace (𝓡 2) x := v
      let v₀ : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x vx
      let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v₀
      have hγ₀ : IsGeodesicCurveOnFrom (𝓡 2) γ₀ univ x v₀ :=
        isGeodesicCurveOnFrom_add_smul x v₀
      have hγ_from : IsGeodesicCurveOnFrom (𝓡 2) (ι ∘ γ₀) (Ioo (-1) 2) p v := by
        refine ⟨(hι_loc.isGeodesicCurveOn_comp hγ₀.isGeodesicCurveOn).mono
          isOpen_Ioo.uniqueDiffOn (subset_univ _), ⟨by norm_num, by norm_num⟩, ?_⟩
        have htm := tangentMap_curveVelocityLiftWithin (I := 𝓡 2) (J := 𝓡 2) (u := univ)
          (hι_loc.mdifferentiableAt (γ₀ 0))
          (hγ₀.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
          uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
        have hι_p : ι x = p := by
          apply (TauCeti.WithMetric.ofWithMetric_inj).mp
          exact hp.symm
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hγ₀.initial_eq,
          curveVelocityWithin_univ] at htm
        rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
        calc TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) ((ι ∘ γ₀) 0)
              (curveVelocity (𝓡 2) (ι ∘ γ₀) 0)
            = tangentMap (𝓡 2) (𝓡 2) ι (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x v₀) :=
              htm.symm
          _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (ι x) (mfderiv (𝓡 2) (𝓡 2) ι x v₀) :=
              TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
          _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p v := by
              rw [hmf_ι x v₀]
              exact TotalSpace.ext hι_p (heq_of_eq rfl)
      exact hγ_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩
    | inr y =>
      let ι : EuclideanSpace ℝ (Fin 2) → M := TauCeti.WithMetric.toWithMetric gSum ∘ Sum.inr
      have hι_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ ι :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp (ContMDiff.inr (I := 𝓡 2) (n := ∞))
      have hmf_ι (z : EuclideanSpace ℝ (Fin 2)) (u : TangentSpace (𝓡 2) z) :
          mfderiv (𝓡 2) (𝓡 2) ι z u = u := by
        have hinr_u : mfderiv (𝓡 2) (𝓡 2) (Sum.inr :
            EuclideanSpace ℝ (Fin 2) →
              EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) z u = u := by
          rw [mfderiv_sumInr]
          rfl
        have hto_u : mfderiv (𝓡 2) (𝓡 2) (TauCeti.WithMetric.toWithMetric gSum) (Sum.inr z) u =
            u :=
          TauCeti.WithMetric.mfderiv_toWithMetric_apply (Sum.inr z) u
        rw [show ι = TauCeti.WithMetric.toWithMetric gSum ∘ Sum.inr from rfl,
          mfderiv_comp_apply z
            (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (Sum.inr z)).mdifferentiableAt
            ((ContMDiff.inr (I := 𝓡 2) (n := ∞)).mdifferentiableAt (x := z) (by simp)),
          hinr_u, hto_u]
      have hι_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) ι :=
        { contMDiff := hι_sm
          isInvertible_mfderiv := fun z ↦
            ⟨ContinuousLinearEquiv.refl ℝ _, ContinuousLinearMap.ext fun u ↦ (hmf_ι z u).symm⟩
          inner_mfderiv := fun z u₁ u₂ ↦ by
            rw [hmf_ι z u₁, hmf_ι z u₂]
            refine (TauCeti.WithMetric.inner_def (ι z) u₁ u₂).trans ?_
            have hu₁ : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (ι z) u₁ = u₁ :=
              TauCeti.WithMetric.mfderiv_ofWithMetric_apply (ι z) u₁
            have hu₂ : mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (ι z) u₂ = u₂ :=
              TauCeti.WithMetric.mfderiv_ofWithMetric_apply (ι z) u₂
            rw [hu₁, hu₂]
            refine (Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inr g₂ g₂ z u₁ u₂).trans
              ?_
            exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
              z u₁ u₂).trans rfl }
      let vy : TangentSpace (𝓡 2) y := v
      let v₀ : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace y vy
      let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y + t • v₀
      have hγ₀ : IsGeodesicCurveOnFrom (𝓡 2) γ₀ univ y v₀ :=
        isGeodesicCurveOnFrom_add_smul y v₀
      have hγ_from : IsGeodesicCurveOnFrom (𝓡 2) (ι ∘ γ₀) (Ioo (-1) 2) p v := by
        refine ⟨(hι_loc.isGeodesicCurveOn_comp hγ₀.isGeodesicCurveOn).mono
          isOpen_Ioo.uniqueDiffOn (subset_univ _), ⟨by norm_num, by norm_num⟩, ?_⟩
        have htm := tangentMap_curveVelocityLiftWithin (I := 𝓡 2) (J := 𝓡 2) (u := univ)
          (hι_loc.mdifferentiableAt (γ₀ 0))
          (hγ₀.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
          uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
        have hι_p : ι y = p := by
          apply (TauCeti.WithMetric.ofWithMetric_inj).mp
          exact hp.symm
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hγ₀.initial_eq,
          curveVelocityWithin_univ] at htm
        rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
        calc TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) ((ι ∘ γ₀) 0)
              (curveVelocity (𝓡 2) (ι ∘ γ₀) 0)
            = tangentMap (𝓡 2) (𝓡 2) ι (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y v₀) :=
              htm.symm
          _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (ι y) (mfderiv (𝓡 2) (𝓡 2) ι y v₀) :=
              TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
          _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p v := by
              rw [hmf_ι y v₀]
              exact TotalSpace.ext hι_p (heq_of_eq rfl)
      exact hγ_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩
  have hnot_conn : ¬ ConnectedSpace M := by
    intro hconn
    have hpre : IsPreconnected
        (univ : Set (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2))) := by
      rw [← (TauCeti.WithMetric.homeomorph gSum).surjective.range_eq, ← image_univ]
      exact isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph gSum).continuous.continuousOn
    have hinl_clopen : IsClopen (Set.range (Sum.inl :
        EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2))) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have hsub := hpre.subset_isClopen hinl_clopen ⟨Sum.inl 0, mem_univ _, 0, rfl⟩
    obtain ⟨x, hx⟩ := hsub (mem_univ (Sum.inr 0))
    cases hx
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have heq : f (TauCeti.WithMetric.toWithMetric gSum (Sum.inl 0)) =
        f (TauCeti.WithMetric.toWithMetric gSum (Sum.inr 0)) := rfl
    have hpt := congrArg TauCeti.WithMetric.ofWithMetric (hinj heq)
    cases hpt
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, hcomp, hloc, hnot_conn, hnot_inj⟩

end Witnesses

end Manifold

end
