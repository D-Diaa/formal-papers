/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Cork.Basic
public import PaperLib.LowDimTopology.FourManifold.FourManifoldClassification
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Exotic Spheres, Parallelizable Cobordisms, and Open Smooth-Sphere Uniqueness Conjectures

This module develops the (under standard Lean axioms) smooth-manifold infrastructure for
parallelizable manifolds, parallelizable cobordism boundaries, exotic spheres, nontrivial `bP`
spheres, very exotic spheres, and the canonical open conjectures on smooth sphere uniqueness in
dimensions `n > 4`.

## Main declarations (in `namespace PaperLib.Topology.GeometricManifolds`)

- **Smooth parallelizability**:
  - `IsParallelizableManifold`, `isParallelizableManifold_iff`,
    `IsParallelizableManifold.finrank_eq`
  - `isParallelizableManifold_euclideanSpace`, `isParallelizableManifold_closedBall`,
    `not_isParallelizableManifold_euclideanSpace_of_ne`,
    `not_isParallelizableManifold_euclideanSpace_one_two`
- **Bounding a compact smooth parallelizable manifold**:
  - `BoundsParallelizableManifold`, `boundsParallelizableManifold_iff`,
    `BoundsParallelizableManifold.of_diffeomorph`, `BoundsParallelizableManifold.congr`,
    `BoundsParallelizableManifold.compactSpace`
  - `boundsParallelizableManifold_sphere`, `not_boundsParallelizableManifold_euclideanSpace`
- **Smooth sphere uniqueness, exotic spheres, nontrivial `bP` spheres, and very exotic spheres**:
  - `HasUniqueSmoothSphereStructure`, `hasUniqueSmoothSphereStructure_iff`,
    `IsExoticSphere`, `isExoticSphere_iff`, `ExistsExoticSphere`, `existsExoticSphere_iff`,
    `IsBPSphere`, `isBPSphere_iff`, `IsVeryExoticSphere`, `isVeryExoticSphere_iff`,
    `ExistsVeryExoticSphere`, `existsVeryExoticSphere_iff`
  - `not_isExoticSphere_sphere`, `not_isBPSphere_sphere`, `not_isVeryExoticSphere_sphere`
  - `existsExoticSphere_iff_not_hasUniqueSmoothSphereStructure`,
    `hasUniqueSmoothSphereStructure_iff_not_existsExoticSphere`,
    `ExistsVeryExoticSphere.existsExoticSphere`,
    `not_hasUniqueSmoothSphereStructure_of_existsVeryExoticSphere`
  - `smoothFourDimensionalPoincareConjecture_of_hasUniqueSmoothSphereStructure_four`,
    `hasUniqueSmoothSphereStructure_four_iff_smoothFourDimensionalPoincareConjecture`
  - `hasUniqueSmoothSphereStructure_zero`, `not_existsExoticSphere_zero`,
    `not_existsVeryExoticSphere_zero`
- **Canonical open conjectures**:
  - `wangXuExceptionDims`, `wangXuOddUniqueDims`, `WangXuUniqueSmoothConjecture`,
    `wangXuUniqueSmoothConjecture_iff`, `existsExoticSphere_iff_of_wangXuUniqueSmoothConjecture`,
    `hasUniqueSmoothSphereStructure_iff_of_wangXuUniqueSmoothConjecture_odd`,
    `hasUniqueSmoothSphereStructure_iff_mem_wangXuOddUniqueDims_of_wangXu`
  - `veryExoticExceptionDims`, `wangXuExceptionDims_subset_veryExoticExceptionDims`,
    `VeryExoticSpheresConjecture`, `veryExoticSpheresConjecture_iff`,
    `existsExoticSphere_of_veryExoticSpheresConjecture`,
    `not_hasUniqueSmoothSphereStructure_of_veryExoticSpheresConjecture`
  - `not_forall_existsVeryExoticSphere_iff_notMem_veryExoticExceptionDims`,
    `not_forall_hasUniqueSmoothSphereStructure_iff_mem_wangXuExceptionDims`
-/

public section

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace PaperLib.Topology.GeometricManifolds

/-! ### Smooth Parallelizability -/

section Parallelizable

/-- A smooth (`C^∞`) manifold `M` modelled on `I : ModelWithCorners ℝ E H` is
**`d`-parallelizable** if its tangent bundle admits a global `C^∞` frame of `d` vector fields on
`Set.univ`. -/
def IsParallelizableManifold {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Prop :=
  ∃ s : Fin d → (x : M) → TangentSpace I x,
    IsLocalFrameOn I E ∞ (V := TangentSpace I) s Set.univ

/-- Characterization of `IsParallelizableManifold` via existence of a global `C^∞` frame. -/
theorem isParallelizableManifold_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsParallelizableManifold I d M ↔
      ∃ s : Fin d → (x : M) → TangentSpace I x,
        IsLocalFrameOn I E ∞ (V := TangentSpace I) s Set.univ :=
  Iff.rfl

/-- If a nonempty smooth manifold modelled on a real normed space `E` admits a global `d`-frame,
then `Module.finrank ℝ E = d`. -/
theorem IsParallelizableManifold.finrank_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type*} [Nonempty M] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (h : IsParallelizableManifold I d M) : Module.finrank ℝ E = d := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x⟩ := ‹Nonempty M›
  let b : Module.Basis (Fin d) ℝ (TangentSpace I x) := hs.toBasisAt (Set.mem_univ x)
  let e : TangentSpace I x ≃ₗ[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
  rw [← e.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Euclidean space `ℝⁿ` is smoothly `n`-parallelizable via the standard constant coordinate
vector fields. -/
theorem isParallelizableManifold_euclideanSpace (n : ℕ) :
    IsParallelizableManifold (𝓡 n) n (EuclideanSpace ℝ (Fin n)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨fun i ↦ TauCeti.constVectorField (b i), ?_⟩
  refine ⟨fun {x} _ ↦ ?_, fun {x} _ ↦ ?_, fun i ↦ ?_⟩
  · let bx := b.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
    have hfun : (fun i ↦ TauCeti.constVectorField (b i) x) = fun i ↦ bx i :=
      funext fun i ↦ TauCeti.constVectorField_apply (b i) x
    rw [hfun]
    exact bx.linearIndependent
  · let bx := b.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
    have hfun : (fun i ↦ TauCeti.constVectorField (b i) x) = fun i ↦ bx i :=
      funext fun i ↦ TauCeti.constVectorField_apply (b i) x
    rw [hfun]
    exact le_of_eq bx.span_eq.symm
  · exact (TauCeti.contMDiff_constVectorField (b i)).contMDiffOn

/-- The closed unit `n`-ball `Dⁿ` (`n ≥ 1`) is smoothly `n`-parallelizable as a manifold with
boundary modelled on `𝓡∂ n`, via pulling back the standard constant frame on `ℝⁿ` along the
inclusion `Dⁿ ↪ ℝⁿ`. -/
theorem isParallelizableManifold_closedBall (n : ℕ) [NeZero n] :
    IsParallelizableManifold (𝓡∂ n) n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let s : Fin n → (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      TangentSpace (𝓡∂ n) x :=
    fun i ↦ VectorField.mpullback (𝓡∂ n) (𝓡 n) Subtype.val (TauCeti.constVectorField (b i))
  let ex : (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      TangentSpace (𝓡∂ n) x ≃L[ℝ] TangentSpace (𝓡 n) (x : EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ (TauCeti.subtypeValClosedBallTangentEquiv (n := n) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin n))).symm
  have hmf : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      mfderiv (𝓡∂ n) (𝓡 n) Subtype.val x = (ex x).toContinuousLinearMap := by
    intro x
    ext v
    have h := DFunLike.congr_fun
      (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n) x) v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at h
    exact ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (x : EuclideanSpace ℝ (Fin n))).symm_apply_eq.mpr h).symm
  have hinv : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (mfderiv (𝓡∂ n) (𝓡 n) Subtype.val x).IsInvertible := fun x ↦ ⟨ex x, (hmf x).symm⟩
  have hs_apply : ∀ (i : Fin n) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      s i x = (TauCeti.subtypeValClosedBallTangentEquiv (n := n) x).symm (b i) := by
    intro i x
    apply (ex x).injective
    simp [s, VectorField.mpullback_apply, hmf x, ex, TauCeti.constVectorField_apply]
  refine ⟨s, ?_⟩
  refine ⟨fun {x} _ ↦ ?_, fun {x} _ ↦ ?_, fun i ↦ ?_⟩
  · let bx := b.map (TauCeti.subtypeValClosedBallTangentEquiv (n := n) x).symm.toLinearEquiv
    have hfun : (fun i ↦ s i x) = fun i ↦ bx i := funext fun i ↦ hs_apply i x
    rw [hfun]
    exact bx.linearIndependent
  · let bx := b.map (TauCeti.subtypeValClosedBallTangentEquiv (n := n) x).symm.toLinearEquiv
    have hfun : (fun i ↦ s i x) = fun i ↦ bx i := funext fun i ↦ hs_apply i x
    rw [hfun]
    exact le_of_eq bx.span_eq.symm
  · have hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun z ↦ (⟨z, TauCeti.constVectorField (b i) z⟩ :
          TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)))) :=
      TauCeti.contMDiff_constVectorField (b i)
    have hf : ContMDiff (𝓡∂ n) (𝓡 n) ω
        (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n)) :=
      TauCeti.contMDiff_subtypeVal_closedBall (n := n)
    exact (hV.mpullback_vectorField hf hinv (by simp)).contMDiffOn

/-- Dimension sharpness for parallelizability: `ℝⁿ` is not `d`-parallelizable when `n ≠ d`. -/
theorem not_isParallelizableManifold_euclideanSpace_of_ne {n d : ℕ} (h : n ≠ d) :
    ¬ IsParallelizableManifold (𝓡 n) d (EuclideanSpace ℝ (Fin n)) := fun hp ↦ by
  have hfin := hp.finrank_eq
  rw [finrank_euclideanSpace_fin] at hfin
  exact h hfin

/-- Concrete `[Nontrivial]` negative witness: `ℝ¹` is not `2`-parallelizable. -/
theorem not_isParallelizableManifold_euclideanSpace_one_two :
    ¬ IsParallelizableManifold (𝓡 1) 2 (EuclideanSpace ℝ (Fin 1)) :=
  not_isParallelizableManifold_euclideanSpace_of_ne (by decide)

end Parallelizable

/-! ### Bounding a Compact Smooth Parallelizable Manifold -/

section BoundsParallelizable

/-- A smooth (`C^∞`) `n`-manifold `M` modelled on `ℝⁿ` **bounds a smooth parallelizable
manifold** if there exists a compact Hausdorff smooth (`C^∞`) `(n + 1)`-manifold with boundary `W`
that is smoothly `(n + 1)`-parallelizable and whose smooth boundary `∂W` is `C^∞`-diffeomorphic
to `M`. -/
def BoundsParallelizableManifold (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  IsManifold (𝓡 n) ∞ M ∧
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
      let _ : IsManifold (𝓡∂ (n + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
      IsParallelizableManifold (𝓡∂ (n + 1)) (n + 1) W ∧
        Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)

/-- Characterization of `BoundsParallelizableManifold` via existence of a compact parallelizable
smooth cobordism `W` with `M ≃ₘ^∞ ∂W`. -/
theorem boundsParallelizableManifold_iff (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    BoundsParallelizableManifold n M ↔
      IsManifold (𝓡 n) ∞ M ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
          (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
          let _ : IsManifold (𝓡∂ (n + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
          IsParallelizableManifold (𝓡∂ (n + 1)) (n + 1) W ∧
            Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W) :=
  Iff.rfl

/-- Bounding a compact smooth parallelizable manifold is preserved under `C^∞` diffeomorphism. -/
theorem BoundsParallelizableManifold.of_diffeomorph {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) (h : BoundsParallelizableManifold n N) :
    BoundsParallelizableManifold n M := by
  rcases h with ⟨_, W, hTop, hT2, hComp, hChart, hMan, hPar, ⟨eW⟩⟩
  refine ⟨inferInstance, W, hTop, hT2, hComp, hChart, hMan, hPar, ?_⟩
  let _ : IsManifold (𝓡∂ (n + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨e.trans eW⟩

/-- `C^∞`-diffeomorphic manifolds bound a compact smooth parallelizable manifold if and only if
each other does. -/
theorem BoundsParallelizableManifold.congr {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    BoundsParallelizableManifold n M ↔ BoundsParallelizableManifold n N :=
  ⟨fun h ↦ h.of_diffeomorph e.symm, fun h ↦ h.of_diffeomorph e⟩

/-- Any manifold bounding a compact smooth parallelizable manifold is necessarily compact. -/
theorem BoundsParallelizableManifold.compactSpace {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h : BoundsParallelizableManifold n M) : CompactSpace M := by
  rcases h with ⟨_, W, hTop, _hT2, hComp, hChart, hMan, _, ⟨eW⟩⟩
  let _ : IsManifold (𝓡∂ (n + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hClosed : IsClosed ((𝓡∂ (n + 1)).boundary W) :=
    (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  have _ : CompactSpace ((𝓡∂ (n + 1)).boundary W) :=
    isCompact_iff_compactSpace.mp hClosed.isCompact
  exact eW.toHomeomorph.symm.compactSpace

/-- Positive geometric witness: the standard smooth `n`-sphere `Sⁿ` bounds the compact smooth
parallelizable `(n + 1)`-ball `Dⁿ⁺¹`. -/
theorem boundsParallelizableManifold_sphere (n : ℕ) :
    BoundsParallelizableManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : IsManifold (𝓡∂ (n + 1)) ∞
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    IsManifold.of_le (n := ω) (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : IsManifold (𝓡∂ (n + 1)) 1
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    IsManifold.of_le (n := ω) (by simp : (1 : ℕ∞ω) ≤ ω)
  refine ⟨inferInstance, Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isParallelizableManifold_closedBall (n + 1), ?_⟩
  let eω := TauCeti.sphereDiffeomorphBoundaryClosedBall
    (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
  exact ⟨{
    toEquiv := eω.toEquiv
    contMDiff_toFun := eω.contMDiff_toFun.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
    contMDiff_invFun := eω.contMDiff_invFun.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  }⟩

/-- Negative witness: for `n ≥ 1`, noncompact Euclidean space `ℝⁿ` does not bound any compact
smooth parallelizable `(n + 1)`-manifold. -/
theorem not_boundsParallelizableManifold_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ BoundsParallelizableManifold n (EuclideanSpace ℝ (Fin n)) := fun h ↦ by
  have hComp : CompactSpace (EuclideanSpace ℝ (Fin n)) := h.compactSpace
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  exact not_compactSpace_iff.mpr inferInstance hComp

end BoundsParallelizable

/-! ### Unique Smooth Sphere Structures, Exotic Spheres, bP Spheres, and Very Exotic Spheres -/

section ExoticSpheres

/-- The topological `n`-sphere has a **unique smooth structure** if every closed smooth (`C^∞`)
`n`-manifold homeomorphic to the standard unit `n`-sphere `Sⁿ` is smoothly diffeomorphic to `Sⁿ`.
-/
def HasUniqueSmoothSphereStructure (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Characterization of `HasUniqueSmoothSphereStructure`. -/
theorem hasUniqueSmoothSphereStructure_iff (n : ℕ) :
    HasUniqueSmoothSphereStructure n ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  Iff.rfl

/-- A smooth (`C^∞`) `n`-manifold `M` is an **exotic `n`-sphere** if it is homeomorphic to the
standard `n`-sphere `Sⁿ` yet not `C^∞`-diffeomorphic to `Sⁿ`. -/
def IsExoticSphere (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  IsManifold (𝓡 n) ∞ M ∧
    PaperLib.LowDimTopology.Cork.IsExoticPair (𝓡 n) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Characterization of `IsExoticSphere` in terms of `C^∞` manifold structure, homeomorphism, and
lack of `C^∞` diffeomorphism to `Sⁿ`. -/
theorem isExoticSphere_iff (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsExoticSphere n M ↔
      IsManifold (𝓡 n) ∞ M ∧
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
          IsEmpty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  Iff.rfl

/-- Being an exotic `n`-sphere is preserved under `C^∞` diffeomorphism. -/
theorem IsExoticSphere.of_diffeomorph {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) (h : IsExoticSphere n N) : IsExoticSphere n M :=
  ⟨inferInstance, h.2.1.map fun hN ↦ e.toHomeomorph.trans hN,
    ⟨fun eM ↦ h.2.2.false (e.symm.trans eM)⟩⟩

/-- `C^∞`-diffeomorphic manifolds are exotic `n`-spheres if and only if each other is. -/
theorem IsExoticSphere.congr {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) : IsExoticSphere n M ↔ IsExoticSphere n N :=
  ⟨fun h ↦ h.of_diffeomorph e.symm, fun h ↦ h.of_diffeomorph e⟩

/-- There exists a closed smooth exotic `n`-sphere. -/
def ExistsExoticSphere (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
    IsExoticSphere n M

/-- Characterization of `ExistsExoticSphere`. -/
theorem existsExoticSphere_iff (n : ℕ) :
    ExistsExoticSphere n ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
        IsExoticSphere n M :=
  Iff.rfl

/-- A smooth `n`-manifold `M` is a **nontrivial `bP`-sphere** (representing a non-identity exotic
element of the Kervaire–Milnor subgroup `bP_{n+1}`) if it is an exotic `n`-sphere that bounds a
compact smooth parallelizable `(n + 1)`-manifold. Note that the standard sphere `Sⁿ` lies in the
Kervaire–Milnor subgroup `bP_{n+1}` (as `∂Dⁿ⁺¹` by `boundsParallelizableManifold_sphere`), and hence
is not an `IsBPSphere` (`not_isBPSphere_sphere`). -/
def IsBPSphere (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  IsExoticSphere n M ∧ BoundsParallelizableManifold n M

/-- Characterization of `IsBPSphere`. -/
theorem isBPSphere_iff (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsBPSphere n M ↔ IsExoticSphere n M ∧ BoundsParallelizableManifold n M :=
  Iff.rfl

/-- Every nontrivial `bP`-sphere is an exotic `n`-sphere. -/
theorem IsBPSphere.isExoticSphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsBPSphere n M) :
    IsExoticSphere n M := h.1

/-- Every nontrivial `bP`-sphere bounds a compact smooth parallelizable `(n + 1)`-manifold. -/
theorem IsBPSphere.boundsParallelizableManifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsBPSphere n M) :
    BoundsParallelizableManifold n M := h.2

/-- `C^∞`-diffeomorphic manifolds are nontrivial `bP` spheres if and only if each other is. -/
theorem IsBPSphere.congr {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) : IsBPSphere n M ↔ IsBPSphere n N :=
  and_congr (IsExoticSphere.congr e) (BoundsParallelizableManifold.congr e)

/-- A smooth `n`-manifold `M` is a **very exotic `n`-sphere** (in the sense of Schultz) if it is
an exotic `n`-sphere that does not bound any compact smooth parallelizable `(n + 1)`-manifold. -/
def IsVeryExoticSphere (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  IsExoticSphere n M ∧ ¬ BoundsParallelizableManifold n M

/-- Characterization of `IsVeryExoticSphere`. -/
theorem isVeryExoticSphere_iff (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsVeryExoticSphere n M ↔ IsExoticSphere n M ∧ ¬ BoundsParallelizableManifold n M :=
  Iff.rfl

/-- Every very exotic `n`-sphere is an exotic `n`-sphere. -/
theorem IsVeryExoticSphere.isExoticSphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsVeryExoticSphere n M) :
    IsExoticSphere n M := h.1

/-- No very exotic `n`-sphere bounds a compact smooth parallelizable `(n + 1)`-manifold. -/
theorem IsVeryExoticSphere.not_boundsParallelizableManifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsVeryExoticSphere n M) :
    ¬ BoundsParallelizableManifold n M := h.2

/-- No very exotic `n`-sphere is a nontrivial `bP` sphere. -/
theorem IsVeryExoticSphere.not_isBPSphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsVeryExoticSphere n M) :
    ¬ IsBPSphere n M := fun hb ↦ h.2 hb.2

/-- `C^∞`-diffeomorphic manifolds are very exotic `n`-spheres if and only if each other is. -/
theorem IsVeryExoticSphere.congr {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) : IsVeryExoticSphere n M ↔ IsVeryExoticSphere n N :=
  and_congr (IsExoticSphere.congr e) (not_congr (BoundsParallelizableManifold.congr e))

/-- There exists a closed smooth very exotic `n`-sphere. -/
def ExistsVeryExoticSphere (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
    IsVeryExoticSphere n M

/-- Characterization of `ExistsVeryExoticSphere`. -/
theorem existsVeryExoticSphere_iff (n : ℕ) :
    ExistsVeryExoticSphere n ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
        IsVeryExoticSphere n M :=
  Iff.rfl

/-- The standard smooth `n`-sphere is not an exotic `n`-sphere. -/
theorem not_isExoticSphere_sphere (n : ℕ) :
    ¬ IsExoticSphere n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := fun h ↦
  PaperLib.LowDimTopology.Cork.IsExoticPair.not_refl (𝓡 n)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) h.2

/-- The standard smooth `n`-sphere is not a nontrivial `bP` sphere. -/
theorem not_isBPSphere_sphere (n : ℕ) :
    ¬ IsBPSphere n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ not_isExoticSphere_sphere n h.1

/-- The standard smooth `n`-sphere is not a very exotic `n`-sphere. -/
theorem not_isVeryExoticSphere_sphere (n : ℕ) :
    ¬ IsVeryExoticSphere n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ not_isExoticSphere_sphere n h.1

/-- Exotic `n`-spheres exist if and only if the `n`-sphere does not have a unique smooth
structure. -/
theorem existsExoticSphere_iff_not_hasUniqueSmoothSphereStructure (n : ℕ) :
    ExistsExoticSphere n ↔ ¬ HasUniqueSmoothSphereStructure n := by
  constructor
  · rintro ⟨M, hTop, hT2, hComp, hChart, hMan, _, hHomeo, hEmpty⟩ hUniq
    obtain ⟨e⟩ := hUniq M hHomeo
    exact hEmpty.false e
  · intro hNot
    dsimp only [HasUniqueSmoothSphereStructure] at hNot
    push Not at hNot
    rcases hNot with ⟨M, hTop, hT2, hComp, hChart, hMan, hHomeo, hEmpty⟩
    exact ⟨M, hTop, hT2, hComp, hChart, hMan, hMan, hHomeo, hEmpty⟩

/-- The `n`-sphere has a unique smooth structure if and only if no exotic `n`-sphere exists. -/
theorem hasUniqueSmoothSphereStructure_iff_not_existsExoticSphere (n : ℕ) :
    HasUniqueSmoothSphereStructure n ↔ ¬ ExistsExoticSphere n := by
  rw [existsExoticSphere_iff_not_hasUniqueSmoothSphereStructure, not_not]

/-- Existence of a very exotic `n`-sphere implies existence of an exotic `n`-sphere. -/
theorem ExistsVeryExoticSphere.existsExoticSphere {n : ℕ} (h : ExistsVeryExoticSphere n) :
    ExistsExoticSphere n := by
  rcases h with ⟨M, hTop, hT2, hComp, hChart, hMan, hVE⟩
  exact ⟨M, hTop, hT2, hComp, hChart, hMan, hVE.isExoticSphere⟩

/-- Existence of a very exotic `n`-sphere refutes smooth sphere uniqueness in dimension `n`. -/
theorem not_hasUniqueSmoothSphereStructure_of_existsVeryExoticSphere {n : ℕ}
    (h : ExistsVeryExoticSphere n) : ¬ HasUniqueSmoothSphereStructure n :=
  (existsExoticSphere_iff_not_hasUniqueSmoothSphereStructure n).mp h.existsExoticSphere

/-- Unique smooth structure on `S⁴` implies the open Smooth `4`-Dimensional Poincaré Conjecture. -/
theorem smoothFourDimensionalPoincareConjecture_of_hasUniqueSmoothSphereStructure_four
    (h : HasUniqueSmoothSphereStructure 4) :
    PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture := by
  rw [PaperLib.LowDimTopology.FourManifold.smoothFourDimensionalPoincareConjecture_def]
  intro M _ _ _ _ _ _ hHomeo
  exact h M hHomeo

/-- Unique smooth structure on `S⁴` is equivalent to the open Smooth `4`-Dimensional Poincaré
Conjecture, because any space homeomorphic to `S⁴` is automatically simply connected. -/
theorem hasUniqueSmoothSphereStructure_four_iff_smoothFourDimensionalPoincareConjecture :
    HasUniqueSmoothSphereStructure 4 ↔
      PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture := by
  refine ⟨smoothFourDimensionalPoincareConjecture_of_hasUniqueSmoothSphereStructure_four, ?_⟩
  intro hSPC M _ _ _ _ _ ⟨e⟩
  rw [PaperLib.LowDimTopology.FourManifold.smoothFourDimensionalPoincareConjecture_def] at hSPC
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by decide)
  have _ : SimplyConnectedSpace M :=
    e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  exact hSPC M ⟨e⟩

/-- Every continuous map between `0`-dimensional real manifolds modelled on `ℝ⁰` is `C^∞`, because
the model space `EuclideanSpace ℝ (Fin 0)` is a subsingleton. -/
private theorem contMDiff_of_continuous_zero {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    {f : M → N} (hf : Continuous f) : ContMDiff (𝓡 0) (𝓡 0) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  have hconst : (extChartAt (𝓡 0) (f x) ∘ f ∘ (extChartAt (𝓡 0) x).symm) = fun _ ↦ 0 :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [hconst]
  exact contDiffWithinAt_const

/-- Unconditional dimension-`0` classification: the `0`-sphere `S⁰` has a unique smooth
structure. -/
theorem hasUniqueSmoothSphereStructure_zero : HasUniqueSmoothSphereStructure 0 := by
  intro M _ _ _ _ _ ⟨e⟩
  exact ⟨{
    toEquiv := e.toEquiv
    contMDiff_toFun := contMDiff_of_continuous_zero e.continuous
    contMDiff_invFun := contMDiff_of_continuous_zero e.symm.continuous
  }⟩

/-- Unconditional dimension-`0` classification: no exotic `0`-sphere exists. -/
theorem not_existsExoticSphere_zero : ¬ ExistsExoticSphere 0 :=
  (hasUniqueSmoothSphereStructure_iff_not_existsExoticSphere 0).mp
    hasUniqueSmoothSphereStructure_zero

/-- Unconditional dimension-`0` classification: no very exotic `0`-sphere exists. -/
theorem not_existsVeryExoticSphere_zero : ¬ ExistsVeryExoticSphere 0 :=
  fun h ↦ not_existsExoticSphere_zero h.existsExoticSphere

end ExoticSpheres

/-! ### Canonical Open Conjectures on Smooth and Very Exotic Spheres -/

section OpenConjectures

/-- The five conjectural exceptional dimensions `n > 4` in which the topological `n`-sphere admits
a unique smooth structure: `{5, 6, 12, 56, 61}` (Wang–Xu). -/
@[expose]
def wangXuExceptionDims : Finset ℕ := {5, 6, 12, 56, 61}

/-- There are exactly five Wang–Xu exceptional dimensions above dimension `4`. -/
theorem card_wangXuExceptionDims : wangXuExceptionDims.card = 5 := by decide

/-- The odd dimensions in which the sphere admits a unique smooth structure: `{1, 3, 5, 61}`. -/
@[expose]
def wangXuOddUniqueDims : Finset ℕ := {1, 3, 5, 61}

/-- There are exactly four odd dimensions with a unique smooth sphere structure. -/
theorem card_wangXuOddUniqueDims : wangXuOddUniqueDims.card = 4 := by decide

/-- **Wang–Xu Smooth Sphere Uniqueness Conjecture** (open problem): for dimensions `n > 4`, the
topological `n`-sphere admits a unique smooth structure if and only if
`n ∈ {5, 6, 12, 56, 61}`. -/
def WangXuUniqueSmoothConjecture : Prop :=
  ∀ n : ℕ, 4 < n → (HasUniqueSmoothSphereStructure n ↔ n ∈ wangXuExceptionDims)

/-- Characterization of `WangXuUniqueSmoothConjecture`. -/
theorem wangXuUniqueSmoothConjecture_iff :
    WangXuUniqueSmoothConjecture ↔
      ∀ n : ℕ, 4 < n → (HasUniqueSmoothSphereStructure n ↔ n ∈ wangXuExceptionDims) :=
  Iff.rfl

/-- Conditional on `WangXuUniqueSmoothConjecture`, an exotic `n`-sphere exists for `n > 4` if and
only if `n ∉ {5, 6, 12, 56, 61}`. -/
theorem existsExoticSphere_iff_of_wangXuUniqueSmoothConjecture
    (h : WangXuUniqueSmoothConjecture) {n : ℕ} (hn : 4 < n) :
    ExistsExoticSphere n ↔ n ∉ wangXuExceptionDims := by
  rw [existsExoticSphere_iff_not_hasUniqueSmoothSphereStructure, h n hn]

/-- Conditional on `WangXuUniqueSmoothConjecture`, an odd-dimensional `n`-sphere with `n > 4`
admits a unique smooth structure if and only if `n = 5` or `n = 61`. -/
theorem hasUniqueSmoothSphereStructure_iff_of_wangXuUniqueSmoothConjecture_odd
    (h : WangXuUniqueSmoothConjecture) {n : ℕ} (hn : 4 < n) (hodd : Odd n) :
    HasUniqueSmoothSphereStructure n ↔ n = 5 ∨ n = 61 := by
  rw [h n hn]
  dsimp only [wangXuExceptionDims]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exfalso; obtain ⟨k, hk⟩ := hodd; omega
    · exfalso; obtain ⟨k, hk⟩ := hodd; omega
    · exfalso; obtain ⟨k, hk⟩ := hodd; omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Conditional on `WangXuUniqueSmoothConjecture`, for odd `n > 4`, unique smooth sphere structure
coincides with membership in `{1, 3, 5, 61}`. -/
theorem hasUniqueSmoothSphereStructure_iff_mem_wangXuOddUniqueDims_of_wangXu
    (h : WangXuUniqueSmoothConjecture) {n : ℕ} (hn : 4 < n) (hodd : Odd n) :
    HasUniqueSmoothSphereStructure n ↔ n ∈ wangXuOddUniqueDims := by
  rw [hasUniqueSmoothSphereStructure_iff_of_wangXuUniqueSmoothConjecture_odd h hn hodd]
  dsimp only [wangXuOddUniqueDims]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The nine conjectural exceptional dimensions `n > 4` in which no very exotic `n`-sphere exists
(i.e., `Θ_n / bP_{n+1} = 0`): `{5, 6, 7, 11, 12, 27, 43, 56, 61}` (Kervaire–Milnor, Wang–Xu,
Bhattacharya–Bobkova–Quigley). Note that `n = 7` is included because Kervaire–Milnor proved
`bP_8 = Θ_7` (every exotic `7`-sphere bounds a compact smooth parallelizable `8`-manifold). -/
@[expose]
def veryExoticExceptionDims : Finset ℕ := {5, 6, 7, 11, 12, 27, 43, 56, 61}

/-- There are exactly nine conjectural exceptional dimensions above dimension `4` without very
exotic spheres. -/
theorem card_veryExoticExceptionDims : veryExoticExceptionDims.card = 9 := by decide

/-- Every Wang–Xu unique-smoothness exception dimension is also a very-exotic-sphere exception
dimension. -/
theorem wangXuExceptionDims_subset_veryExoticExceptionDims :
    wangXuExceptionDims ⊆ veryExoticExceptionDims := by decide

/-- **Very Exotic Spheres Conjecture** (Bhattacharya–Bobkova–Quigley, open problem): very exotic
`n`-spheres (exotic smooth `n`-spheres not bounding any compact smooth parallelizable
`(n + 1)`-manifold) exist in every dimension `n > 4` except
`n ∈ {5, 6, 7, 11, 12, 27, 43, 56, 61}`. -/
def VeryExoticSpheresConjecture : Prop :=
  ∀ n : ℕ, 4 < n → (ExistsVeryExoticSphere n ↔ n ∉ veryExoticExceptionDims)

/-- Characterization of `VeryExoticSpheresConjecture`. -/
theorem veryExoticSpheresConjecture_iff :
    VeryExoticSpheresConjecture ↔
      ∀ n : ℕ, 4 < n → (ExistsVeryExoticSphere n ↔ n ∉ veryExoticExceptionDims) :=
  Iff.rfl

/-- Conditional on `VeryExoticSpheresConjecture`, an exotic `n`-sphere exists for every `n > 4`
outside `{5, 6, 7, 11, 12, 27, 43, 56, 61}`. -/
theorem existsExoticSphere_of_veryExoticSpheresConjecture
    (h : VeryExoticSpheresConjecture) {n : ℕ} (hn : 4 < n) (hnot : n ∉ veryExoticExceptionDims) :
    ExistsExoticSphere n :=
  ((h n hn).mpr hnot).existsExoticSphere

/-- Conditional on `VeryExoticSpheresConjecture`, the `n`-sphere does not have a unique smooth
structure for every `n > 4` outside `{5, 6, 7, 11, 12, 27, 43, 56, 61}`. -/
theorem not_hasUniqueSmoothSphereStructure_of_veryExoticSpheresConjecture
    (h : VeryExoticSpheresConjecture) {n : ℕ} (hn : 4 < n) (hnot : n ∉ veryExoticExceptionDims) :
    ¬ HasUniqueSmoothSphereStructure n :=
  not_hasUniqueSmoothSphereStructure_of_existsVeryExoticSphere ((h n hn).mpr hnot)

/-- Sharpness of the `4 < n` hypothesis in `VeryExoticSpheresConjecture`: dropping `4 < n` fails
at `n = 0`, where `0 ∉ veryExoticExceptionDims` yet no very exotic `0`-sphere exists. -/
theorem not_forall_existsVeryExoticSphere_iff_notMem_veryExoticExceptionDims :
    ¬ (∀ n : ℕ, ExistsVeryExoticSphere n ↔ n ∉ veryExoticExceptionDims) := fun h ↦
  not_existsVeryExoticSphere_zero ((h 0).mpr (by decide))

/-- Sharpness of the `4 < n` hypothesis in `WangXuUniqueSmoothConjecture`: dropping `4 < n` fails
at `n = 0`, where `S⁰` has a unique smooth structure yet `0 ∉ wangXuExceptionDims`. -/
theorem not_forall_hasUniqueSmoothSphereStructure_iff_mem_wangXuExceptionDims :
    ¬ (∀ n : ℕ, HasUniqueSmoothSphereStructure n ↔ n ∈ wangXuExceptionDims) := fun h ↦ by
  have hmem : (0 : ℕ) ∈ wangXuExceptionDims := (h 0).mp hasUniqueSmoothSphereStructure_zero
  exact absurd hmem (by decide)

end OpenConjectures

end PaperLib.Topology.GeometricManifolds
