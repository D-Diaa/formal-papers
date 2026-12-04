module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import PaperLib.Geometry.Manifold.CompactLieSlice.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import Mathlib.Geometry.Manifold.Instances.Sphere

import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import Mathlib.Algebra.Exact.Basic
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Smooth Embeddings, Normal Spaces, Compact Lie Slices, and Equivariant Flows

This module bridges smooth manifold embeddings and their normal spaces with compact Lie group
orbit slices and equivariant geometric flows, working over standard Lean axioms.

## Main Results

1. **Orbit embeddings**: `orbitEmbeddingOfProper` and `orbitEmbedding` package free proper and
   compact Lie group orbit maps `g ↦ g • x` as `TauCeti.SmoothEmbedding`, together with
   simplification lemmas for their images, tangent ranges, and identity embeddings.
2. **Normal short exact sequence**: `smoothEmbedding_normalExactSequence` establishes the short
   exact sequence `0 → T_x M → T_{f x} N → NormalSpace f x → 0` for every `C^n` (`n ≠ 0`) smooth
   embedding `f`.
3. **Equivariant isomorphism with orbit normal spaces**: `normalSpaceEquivOrbitNormal`,
   `isotropyAction_intertwines_normalClassL`, and `orbitEmbedding_normalSpace_equiv_orbitNormal`
   construct the canonical `H`-equivariant continuous linear isomorphism between `NormalSpace` and
   `Manifold.OrbitNormalSpace` whenever the tangent range coincides with the orbit tangent space.
4. **Equivariant geometric flows**: `IsEquivariantVectorField`, `equivariantFlow_smul_flowOf`,
   `equivariantFlowOrbitNormalEquiv`, and `equivariantFlow_normalVariation_invariant` show that
   complete `G`-equivariant flows commute with the group action, preserve stabilizers and orbit
   tangent spaces, induce `H`-equivariant isomorphisms of orbit normal spaces, and preserve normal
   variations of the flow velocity along `TauCeti.SmoothEmbedding.normalMap` and
   `TauCeti.SmoothEmbedding.normalSpaceEquiv`.
5. **Non-degenerate witness**: `circleOrbitInPlane_sliceNormal_witness` verifies the entire bridge
   concretely for `Circle` acting smoothly on `ℂ` at `1 : ℂ` with radial slice `t ↦ (t : ℂ)`.
-/

public section

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Function

namespace Geometry.EmbedSliceCotangentInterop

/-! ### Section 1: Orbit Embeddings and Smooth Embedding API -/

section OrbitEmbeddings

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

/-- The orbit map `g ↦ g • x` of a proper smooth Lie group action with trivial stabilizer at `x`,
packaged as a `TauCeti.SmoothEmbedding`. -/
noncomputable def orbitEmbeddingOfProper [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    TauCeti.SmoothEmbedding IG IX ∞ G X :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun g : G ↦ g • x)
    (TauCeti.isSmoothEmbedding_smul_const (I := IG) (I' := IX) hx)

/-- Evaluation of `orbitEmbeddingOfProper`. -/
@[simp]
theorem orbitEmbeddingOfProper_apply [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) :
    orbitEmbeddingOfProper IG IX G x hx g = g • x :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ g

/-- Coercion of `orbitEmbeddingOfProper` to a function. -/
@[simp]
theorem coe_orbitEmbeddingOfProper [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    ⇑(orbitEmbeddingOfProper IG IX G x hx) = fun g : G ↦ g • x :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The range of `orbitEmbeddingOfProper` is the `G`-orbit of `x`. -/
theorem range_orbitEmbeddingOfProper [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    Set.range (orbitEmbeddingOfProper IG IX G x hx) = MulAction.orbit G x := by
  ext y
  simp [MulAction.mem_orbit_iff]

/-- The tangent range of `orbitEmbeddingOfProper` at `g` equals the orbit tangent subspace at
`g • x`. -/
@[simp]
theorem orbitEmbeddingOfProper_tangentRange [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbeddingOfProper IG IX G x hx).tangentRange g hn =
      Manifold.orbitTangentSubspace IG IX G (g • x) := by
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  ext v
  rw [TauCeti.SmoothEmbedding.mem_tangentRange_iff, coe_orbitEmbeddingOfProper]
  change v ∈ LinearMap.range (mfderiv IG IX (fun h : G ↦ h • x) g).toLinearMap ↔ _
  rw [TauCeti.range_mfderiv_smul_const (I := IG) (I' := IX) x g, Manifold.orbitTangentSubspace_def]
  exact Iff.rfl

/-- The orbit map `g ↦ g • x` of a smooth compact Lie group action on a Hausdorff manifold with
trivial stabilizer at `x`, packaged as a `TauCeti.SmoothEmbedding`. -/
noncomputable def orbitEmbedding [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    TauCeti.SmoothEmbedding IG IX ∞ G X :=
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) (∞ : ℕ∞ω)
  let _ : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  orbitEmbeddingOfProper IG IX G x hx

/-- `orbitEmbedding` agrees with `orbitEmbeddingOfProper` whenever a `ProperSMul` instance is
present. -/
theorem orbitEmbedding_eq_orbitEmbeddingOfProper [CompactSpace G] [T2Space X] [ProperSMul G X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) :
    orbitEmbedding IG IX G x hx = orbitEmbeddingOfProper IG IX G x hx := by
  ext g
  simp [orbitEmbedding]

/-- Evaluation of `orbitEmbedding`. -/
@[simp]
theorem orbitEmbedding_apply [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) :
    orbitEmbedding IG IX G x hx g = g • x := by
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) (∞ : ℕ∞ω)
  let _ : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact orbitEmbeddingOfProper_apply IG IX G x hx g

/-- Coercion of `orbitEmbedding` to a function. -/
@[simp]
theorem coe_orbitEmbedding [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    ⇑(orbitEmbedding IG IX G x hx) = fun g : G ↦ g • x := by
  funext g
  exact orbitEmbedding_apply IG IX G x hx g

/-- Evaluation of the underlying continuous map of `orbitEmbedding`. -/
theorem toContinuousMap_orbitEmbedding_apply [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) :
    (orbitEmbedding IG IX G x hx).toContinuousMap g = g • x := by
  rw [TauCeti.SmoothEmbedding.toContinuousMap_apply, orbitEmbedding_apply]

/-- The range of `orbitEmbedding` is the `G`-orbit of `x`. -/
theorem range_orbitEmbedding [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) :
    Set.range (orbitEmbedding IG IX G x hx) = MulAction.orbit G x := by
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) (∞ : ℕ∞ω)
  let _ : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact range_orbitEmbeddingOfProper IG IX G x hx

/-- The tangent range of `orbitEmbedding` at `g` equals the orbit tangent subspace at `g • x`. -/
@[simp]
theorem orbitEmbedding_tangentRange [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbedding IG IX G x hx).tangentRange g hn =
      Manifold.orbitTangentSubspace IG IX G (g • x) := by
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) (∞ : ℕ∞ω)
  let _ : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact orbitEmbeddingOfProper_tangentRange IG IX G x hx g hn

/-- The tangent range of `orbitEmbedding` at the identity `1 : G` equals the orbit tangent
subspace at `x`. -/
theorem orbitEmbedding_tangentRange_one [CompactSpace G] [T2Space X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbedding IG IX G x hx).tangentRange 1 hn =
      Manifold.orbitTangentSubspace IG IX G x := by
  have h := orbitEmbedding_tangentRange IG IX G x hx 1 hn
  rwa [one_smul] at h

end OrbitEmbeddings

section IdentityEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The tangent range of the identity smooth embedding `TauCeti.SmoothEmbedding.id` is the whole
tangent space. -/
@[simp]
theorem id_tangentRange_eq_top [IsManifold I n M] (x : M) (hn : n ≠ 0) :
    (TauCeti.SmoothEmbedding.id (I := I) (n := n) (M := M)).tangentRange x hn = ⊤ := by
  ext v
  rw [TauCeti.SmoothEmbedding.mem_tangentRange_iff]
  simp only [Submodule.mem_top, iff_true]
  refine ⟨v, ?_⟩
  rw [TauCeti.SmoothEmbedding.coe_id]
  exact congrArg (fun f : E →L[𝕜] E ↦ f v) (mfderiv_id (I := I) (x := x))

/-- The normal space of the identity smooth embedding `TauCeti.SmoothEmbedding.id` is a
subsingleton. -/
theorem subsingleton_normalSpace_id [IsManifold I n M] (x : M) (hn : n ≠ 0) :
    Subsingleton ((TauCeti.SmoothEmbedding.id (I := I) (n := n) (M := M)).NormalSpace x hn) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (TauCeti.SmoothEmbedding.id (I := I) (n := n) (M := M)).normalClass_surjective
    x hn a
  obtain ⟨v, rfl⟩ := (TauCeti.SmoothEmbedding.id (I := I) (n := n) (M := M)).normalClass_surjective
    x hn b
  rw [TauCeti.SmoothEmbedding.normalClass_eq_iff, id_tangentRange_eq_top]
  exact Submodule.mem_top

end IdentityEmbedding

/-! ### Section 2: Normal Short Exact Sequence -/

section NormalExactSequence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

/-- The manifold derivative of a `C^n` (`n ≠ 0`) smooth embedding is injective at every point. -/
theorem smoothEmbedding_mfderiv_injective (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Injective (mfderiv I J (f : M → N) x) :=
  f.isImmersion.mfderiv_injective hn x

/-- Exactness at `T_{f x} N` of `T_x M → T_{f x} N → NormalSpace f x`. -/
theorem smoothEmbedding_exact_mfderiv_normalClass (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Exact (mfderiv I J (f : M → N) x).toLinearMap (f.normalClass x hn) := by
  rw [LinearMap.exact_iff, TauCeti.SmoothEmbedding.normalClass_ker]
  ext v
  simp [TauCeti.SmoothEmbedding.mem_tangentRange_iff]

/-- Exactness at `T_{f x} N` for the continuous linear normal projection `normalClassL`. -/
theorem smoothEmbedding_exact_mfderiv_normalClassL (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Exact (mfderiv I J (f : M → N) x) (f.normalClassL x hn) := by
  intro v
  rw [TauCeti.SmoothEmbedding.normalClassL_apply]
  exact smoothEmbedding_exact_mfderiv_normalClass f x hn v

/-- The continuous linear normal projection `normalClassL` is surjective. -/
theorem smoothEmbedding_normalClassL_surjective (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Surjective (f.normalClassL x hn) := by
  intro u
  obtain ⟨v, hv⟩ := f.normalClass_surjective x hn u
  exact ⟨v, by rwa [TauCeti.SmoothEmbedding.normalClassL_apply]⟩

/-- The short exact sequence `0 → T_x M → T_{f x} N → NormalSpace f x → 0` associated to any `C^n`
(`n ≠ 0`) smooth embedding `f`. -/
theorem smoothEmbedding_normalExactSequence (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Injective (mfderiv I J (f : M → N) x).toLinearMap ∧
      Function.Exact (mfderiv I J (f : M → N) x).toLinearMap (f.normalClass x hn) ∧
      Function.Surjective (f.normalClass x hn) :=
  ⟨smoothEmbedding_mfderiv_injective f x hn,
    smoothEmbedding_exact_mfderiv_normalClass f x hn,
    f.normalClass_surjective x hn⟩

/-- The continuous linear version of the normal short exact sequence
`0 → T_x M → T_{f x} N → NormalSpace f x → 0`. -/
theorem smoothEmbedding_normalExactSequenceL (f : TauCeti.SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) :
    Function.Injective (mfderiv I J (f : M → N) x) ∧
      Function.Exact (mfderiv I J (f : M → N) x) (f.normalClassL x hn) ∧
      Function.Surjective (f.normalClassL x hn) :=
  ⟨smoothEmbedding_mfderiv_injective f x hn,
    smoothEmbedding_exact_mfderiv_normalClassL f x hn,
    smoothEmbedding_normalClassL_surjective f x hn⟩

end NormalExactSequence

/-! ### Section 3: Canonical `H`-Equivariant Isomorphism `NormalSpace ≃L[ℝ] OrbitNormalSpace` -/

section NormalSpaceEquivOrbitNormal

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

section GeneralEmbedding

variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] {n : ℕ∞ω}

/-- Canonical continuous linear isomorphism between the smooth-embedding normal space
`f.NormalSpace q₀ hn` and the Lie-group orbit normal space `Manifold.OrbitNormalSpace` whenever
the tangent range of `f` at `q₀` coincides with the orbit tangent subspace at `f q₀`. -/
noncomputable def normalSpaceEquivOrbitNormal (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀)) :
    f.NormalSpace q₀ hn ≃L[ℝ] Manifold.OrbitNormalSpace IG IX G (f q₀) :=
  ((ContinuousLinearEquiv.refl ℝ (TangentSpace IX (f q₀))).quotientEquiv
      (f.tangentRange q₀ hn) (Manifold.orbitTangentSubspace IG IX G (f q₀))
      (by
        ext v
        simp [htan])).trans
    (Manifold.orbitNormalSpaceEquivQuotient IG IX G (f q₀)).symm

/-- `normalSpaceEquivOrbitNormal` sends `f.normalClass q₀ hn v` to `mkOrbitNormal (f q₀) v`. -/
@[simp]
theorem normalSpaceEquivOrbitNormal_normalClass (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (v : TangentSpace IX (f q₀)) :
    normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan (f.normalClass q₀ hn v) =
      Manifold.mkOrbitNormal IG IX G (f q₀) v := by
  rw [TauCeti.SmoothEmbedding.normalClass_def]
  change (Manifold.orbitNormalSpaceEquivQuotient IG IX G (f q₀)).symm
      (((ContinuousLinearEquiv.refl ℝ (TangentSpace IX (f q₀))).quotientEquiv
        (f.tangentRange q₀ hn) (Manifold.orbitTangentSubspace IG IX G (f q₀)) _)
        (Submodule.Quotient.mk v)) = _
  rw [ContinuousLinearEquiv.quotientEquiv_mk]
  exact Manifold.orbitNormalSpaceEquivQuotient_symm_mk IG IX G (f q₀) v

/-- `normalSpaceEquivOrbitNormal` sends `f.normalClassL q₀ hn v` to `mkOrbitNormal (f q₀) v`. -/
theorem normalSpaceEquivOrbitNormal_normalClassL (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (v : TangentSpace IX (f q₀)) :
    normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan (f.normalClassL q₀ hn v) =
      Manifold.mkOrbitNormal IG IX G (f q₀) v := by
  rw [TauCeti.SmoothEmbedding.normalClassL_apply, normalSpaceEquivOrbitNormal_normalClass]

/-- The inverse of `normalSpaceEquivOrbitNormal` sends `mkOrbitNormal (f q₀) v` to
`f.normalClass q₀ hn v`. -/
@[simp]
theorem normalSpaceEquivOrbitNormal_symm_mkOrbitNormal (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (v : TangentSpace IX (f q₀)) :
    (normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan).symm
        (Manifold.mkOrbitNormal IG IX G (f q₀) v) =
      f.normalClass q₀ hn v := by
  apply (normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, normalSpaceEquivOrbitNormal_normalClass]

/-- The continuous isotropy representation of `MulAction.stabilizer G (f q₀)` on the normal space
`f.NormalSpace q₀ hn`, induced by the tangent isotropy representation whenever `f.tangentRange`
coincides with the orbit tangent subspace. -/
noncomputable def isotropyNormalRepresentation (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀)) :
    ContRepresentation ℝ (MulAction.stabilizer G (f q₀)) (f.NormalSpace q₀ hn) :=
  (Manifold.isotropyTangentRepresentation IG IX G (f q₀)).quotient (f.tangentRange q₀ hn)
    (fun h _ hv ↦ by
      rw [htan] at hv ⊢
      exact Manifold.isotropyTangentRepresentation_mem_orbitTangentSubspace IG IX G h hv)

/-- Action of `isotropyNormalRepresentation` on `f.normalClass q₀ hn v`. -/
@[simp]
theorem isotropyNormalRepresentation_apply_normalClass (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (h : MulAction.stabilizer G (f q₀)) (v : TangentSpace IX (f q₀)) :
    isotropyNormalRepresentation IG IX G f q₀ hn htan h (f.normalClass q₀ hn v) =
      f.normalClass q₀ hn (Manifold.isotropyTangentRepresentation IG IX G (f q₀) h v) := by
  dsimp only [isotropyNormalRepresentation]
  rw [TauCeti.SmoothEmbedding.normalClass_def]
  exact ContRepresentation.quotient_apply_mk h v

/-- Action of `isotropyNormalRepresentation` on `f.normalClassL q₀ hn v`. -/
theorem isotropyNormalRepresentation_apply_normalClassL (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (h : MulAction.stabilizer G (f q₀)) (v : TangentSpace IX (f q₀)) :
    isotropyNormalRepresentation IG IX G f q₀ hn htan h (f.normalClassL q₀ hn v) =
      f.normalClassL q₀ hn (Manifold.isotropyTangentRepresentation IG IX G (f q₀) h v) := by
  rw [TauCeti.SmoothEmbedding.normalClassL_apply, TauCeti.SmoothEmbedding.normalClassL_apply,
    isotropyNormalRepresentation_apply_normalClass]

/-- The canonical isomorphism `normalSpaceEquivOrbitNormal` intertwines the isotropy tangent
action on `f.normalClassL q₀ hn` with `Manifold.normalRepresentation`. -/
theorem isotropyAction_intertwines_normalClassL (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (h : MulAction.stabilizer G (f q₀)) (v : TangentSpace IX (f q₀)) :
    normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan
        (f.normalClassL q₀ hn (Manifold.isotropyTangentRepresentation IG IX G (f q₀) h v)) =
      Manifold.normalRepresentation IG IX G (f q₀) h
        (normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan (f.normalClassL q₀ hn v)) := by
  rw [normalSpaceEquivOrbitNormal_normalClassL, normalSpaceEquivOrbitNormal_normalClassL,
    Manifold.normalRepresentation_apply, Manifold.smul_mkOrbitNormal]

/-- Scalar-action form of `isotropyAction_intertwines_normalClassL`. -/
theorem isotropyAction_intertwines_normalClassL_smul (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (h : MulAction.stabilizer G (f q₀)) (v : TangentSpace IX (f q₀)) :
    normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan
        (f.normalClassL q₀ hn (Manifold.isotropyTangentRepresentation IG IX G (f q₀) h v)) =
      h • Manifold.mkOrbitNormal IG IX G (f q₀) v := by
  rw [isotropyAction_intertwines_normalClassL, normalSpaceEquivOrbitNormal_normalClassL,
    Manifold.normalRepresentation_apply]

/-- `normalSpaceEquivOrbitNormal` promoted to an equivalence of continuous `H`-representations
between `isotropyNormalRepresentation` and `Manifold.normalRepresentation`. -/
noncomputable def normalSpaceContRepEquivOrbitNormal (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀)) :
    (isotropyNormalRepresentation IG IX G f q₀ hn htan).Equiv
      (Manifold.normalRepresentation IG IX G (f q₀)) :=
  ContRepresentation.Equiv.mk (normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan) fun h ↦ by
    ext u
    obtain ⟨v, rfl⟩ := smoothEmbedding_normalClassL_surjective f q₀ hn u
    change normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan
        (isotropyNormalRepresentation IG IX G f q₀ hn htan h (f.normalClassL q₀ hn v)) =
      Manifold.normalRepresentation IG IX G (f q₀) h
        (normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan (f.normalClassL q₀ hn v))
    rw [isotropyNormalRepresentation_apply_normalClassL, isotropyAction_intertwines_normalClassL]

/-- Evaluation of `normalSpaceContRepEquivOrbitNormal`. -/
@[simp]
theorem normalSpaceContRepEquivOrbitNormal_apply (f : TauCeti.SmoothEmbedding IQ IX n Q X)
    (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (u : f.NormalSpace q₀ hn) :
    normalSpaceContRepEquivOrbitNormal IG IX G f q₀ hn htan u =
      normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan u := by
  rfl

/-- Evaluation of the underlying `ContIntertwiningMap` of `normalSpaceContRepEquivOrbitNormal`. -/
theorem normalSpaceContRepEquivOrbitNormal_toContIntertwiningMap_apply
    (f : TauCeti.SmoothEmbedding IQ IX n Q X) (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (u : f.NormalSpace q₀ hn) :
    (normalSpaceContRepEquivOrbitNormal IG IX G f q₀ hn htan).toContIntertwiningMap u =
      normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan u := by
  rfl

/-- Continuity of the isotropy representation `isotropyNormalRepresentation` in the operator
topology when the ambient manifold is finite-dimensional. -/
theorem continuous_isotropyNormalRepresentation [FiniteDimensional ℝ EX]
    (f : TauCeti.SmoothEmbedding IQ IX n Q X) (q₀ : Q) (hn : n ≠ 0)
    (htan : f.tangentRange q₀ hn = Manifold.orbitTangentSubspace IG IX G (f q₀)) :
    Continuous (isotropyNormalRepresentation IG IX G f q₀ hn htan) := by
  let e := normalSpaceEquivOrbitNormal IG IX G f q₀ hn htan
  have heq : ⇑(isotropyNormalRepresentation IG IX G f q₀ hn htan) =
      fun h ↦ (e.symm.toContinuousLinearMap.comp
        ((Manifold.normalRepresentation IG IX G (f q₀) h).comp e.toContinuousLinearMap)) := by
    funext h
    ext u
    obtain ⟨v, rfl⟩ := smoothEmbedding_normalClassL_surjective f q₀ hn u
    change isotropyNormalRepresentation IG IX G f q₀ hn htan h (f.normalClassL q₀ hn v) =
      e.symm (Manifold.normalRepresentation IG IX G (f q₀) h (e (f.normalClassL q₀ hn v)))
    rw [isotropyNormalRepresentation_apply_normalClassL, ← isotropyAction_intertwines_normalClassL]
    exact (e.symm_apply_apply _).symm
  rw [heq]
  have hcont : Continuous (Manifold.normalRepresentation IG IX G (f q₀)) :=
    Manifold.continuous_normalRepresentation IG IX G (f q₀)
  have hpre : Continuous (fun T : Manifold.OrbitNormalSpace IG IX G (f q₀) →L[ℝ]
        Manifold.OrbitNormalSpace IG IX G (f q₀) ↦
      T.comp e.toContinuousLinearMap) :=
    (ContinuousLinearMap.precomp (Manifold.OrbitNormalSpace IG IX G (f q₀))
      e.toContinuousLinearMap).continuous
  have hpost : Continuous (fun T : f.NormalSpace q₀ hn →L[ℝ]
        Manifold.OrbitNormalSpace IG IX G (f q₀) ↦
      e.symm.toContinuousLinearMap.comp T) :=
    (ContinuousLinearMap.postcomp (f.NormalSpace q₀ hn)
      e.symm.toContinuousLinearMap).continuous
  exact hpost.comp (hpre.comp hcont)

end GeneralEmbedding

section OrbitEmbeddingNormalEquiv

variable [FiniteDimensional ℝ EG] [IG.Boundaryless] [FiniteDimensional ℝ EX] [IX.Boundaryless]

omit [CompleteSpace EX] [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [IX.Boundaryless] in
private lemma map_refl_tangentSpace_eq {x y : X}
    {P : Submodule ℝ (TangentSpace IX x)} {Q : Submodule ℝ (TangentSpace IX y)}
    (h : P = Q) :
    P.map ((ContinuousLinearEquiv.refl ℝ EX :
      TangentSpace IX x ≃L[ℝ] TangentSpace IX y).toLinearMap) = Q :=
  Submodule.ext fun v ↦
    ⟨fun ⟨w, hw, hEq⟩ ↦ hEq ▸ (h ▸ hw : w ∈ Q), fun hv ↦ ⟨v, h.symm ▸ hv, rfl⟩⟩

/-- Canonical continuous linear isomorphism between the normal space of `orbitEmbeddingOfProper` at
`g` and `Manifold.OrbitNormalSpace IG IX G (g • x)`. -/
noncomputable def orbitEmbeddingOfProperNormalSpaceEquiv [ProperSMul G X] (x : X)
    (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbeddingOfProper IG IX G x hx).NormalSpace g hn ≃L[ℝ]
      Manifold.OrbitNormalSpace IG IX G (g • x) :=
  let e : TangentSpace IX ((orbitEmbeddingOfProper IG IX G x hx) g) ≃L[ℝ]
      TangentSpace IX (g • x) := ContinuousLinearEquiv.refl ℝ EX
  (e.quotientEquiv ((orbitEmbeddingOfProper IG IX G x hx).tangentRange g hn)
      (Manifold.orbitTangentSubspace IG IX G (g • x))
      (map_refl_tangentSpace_eq IX
        (orbitEmbeddingOfProper_tangentRange IG IX G x hx g hn))).trans
    (Manifold.orbitNormalSpaceEquivQuotient IG IX G (g • x)).symm

/-- `orbitEmbeddingOfProperNormalSpaceEquiv` sends `normalClassL` to `mkOrbitNormal`. -/
theorem orbitEmbeddingOfProperNormalSpaceEquiv_normalClassL [ProperSMul G X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (v : EX) :
    orbitEmbeddingOfProperNormalSpaceEquiv IG IX G x hx g hn
        ((orbitEmbeddingOfProper IG IX G x hx).normalClassL g hn v) =
      Manifold.mkOrbitNormal IG IX G (g • x) v := by
  have hL : (orbitEmbeddingOfProper IG IX G x hx).normalClassL g hn v =
      (orbitEmbeddingOfProper IG IX G x hx).normalClass g hn v :=
    TauCeti.SmoothEmbedding.normalClassL_apply _ g hn v
  rw [hL, TauCeti.SmoothEmbedding.normalClass_def]
  let e : TangentSpace IX ((orbitEmbeddingOfProper IG IX G x hx) g) ≃L[ℝ]
      TangentSpace IX (g • x) := ContinuousLinearEquiv.refl ℝ EX
  have hq := ContinuousLinearEquiv.quotientEquiv_mk e
    ((orbitEmbeddingOfProper IG IX G x hx).tangentRange g hn)
    (Manifold.orbitTangentSubspace IG IX G (g • x))
    (map_refl_tangentSpace_eq IX (orbitEmbeddingOfProper_tangentRange IG IX G x hx g hn)) v
  exact (congrArg (Manifold.orbitNormalSpaceEquivQuotient IG IX G (g • x)).symm hq).trans
    (Manifold.orbitNormalSpaceEquivQuotient_symm_mk IG IX G (g • x) v)

/-- The inverse of `orbitEmbeddingOfProperNormalSpaceEquiv` sends `mkOrbitNormal` to
`normalClassL`. -/
theorem orbitEmbeddingOfProperNormalSpaceEquiv_symm_mkOrbitNormal [ProperSMul G X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (v : EX) :
    (orbitEmbeddingOfProperNormalSpaceEquiv IG IX G x hx g hn).symm
        (Manifold.mkOrbitNormal IG IX G (g • x) v) =
      (orbitEmbeddingOfProper IG IX G x hx).normalClassL g hn v := by
  apply (orbitEmbeddingOfProperNormalSpaceEquiv IG IX G x hx g hn).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (orbitEmbeddingOfProperNormalSpaceEquiv_normalClassL
    IG IX G x hx g hn v).symm

/-- Canonical continuous linear isomorphism between the smooth-embedding normal space of the
compact Lie orbit embedding `orbitEmbedding` at `g` and `Manifold.OrbitNormalSpace IG IX G (g • x)`.
-/
@[nolint defsWithUnderscore]
noncomputable def orbitEmbedding_normalSpace_equiv_orbitNormal [CompactSpace G] [T2Space X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbedding IG IX G x hx).NormalSpace g hn ≃L[ℝ]
      Manifold.OrbitNormalSpace IG IX G (g • x) :=
  let e : TangentSpace IX ((orbitEmbedding IG IX G x hx) g) ≃L[ℝ]
      TangentSpace IX (g • x) := ContinuousLinearEquiv.refl ℝ EX
  (e.quotientEquiv ((orbitEmbedding IG IX G x hx).tangentRange g hn)
      (Manifold.orbitTangentSubspace IG IX G (g • x))
      (map_refl_tangentSpace_eq IX (orbitEmbedding_tangentRange IG IX G x hx g hn))).trans
    (Manifold.orbitNormalSpaceEquivQuotient IG IX G (g • x)).symm

/-- `orbitEmbedding_normalSpace_equiv_orbitNormal` sends `normalClass` to `mkOrbitNormal`. -/
theorem orbitEmbedding_normalSpace_equiv_orbitNormal_normalClass [CompactSpace G] [T2Space X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (v : EX) :
    orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn
        ((orbitEmbedding IG IX G x hx).normalClass g hn v) =
      Manifold.mkOrbitNormal IG IX G (g • x) v := by
  rw [TauCeti.SmoothEmbedding.normalClass_def]
  let e : TangentSpace IX ((orbitEmbedding IG IX G x hx) g) ≃L[ℝ]
      TangentSpace IX (g • x) := ContinuousLinearEquiv.refl ℝ EX
  have hq := ContinuousLinearEquiv.quotientEquiv_mk e
    ((orbitEmbedding IG IX G x hx).tangentRange g hn)
    (Manifold.orbitTangentSubspace IG IX G (g • x))
    (map_refl_tangentSpace_eq IX (orbitEmbedding_tangentRange IG IX G x hx g hn)) v
  exact (congrArg (Manifold.orbitNormalSpaceEquivQuotient IG IX G (g • x)).symm hq).trans
    (Manifold.orbitNormalSpaceEquivQuotient_symm_mk IG IX G (g • x) v)

/-- `orbitEmbedding_normalSpace_equiv_orbitNormal` sends `normalClassL` to `mkOrbitNormal`. -/
theorem orbitEmbedding_normalSpace_equiv_orbitNormal_normalClassL [CompactSpace G] [T2Space X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (v : EX) :
    orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn
        ((orbitEmbedding IG IX G x hx).normalClassL g hn v) =
      Manifold.mkOrbitNormal IG IX G (g • x) v := by
  have hL : (orbitEmbedding IG IX G x hx).normalClassL g hn v =
      (orbitEmbedding IG IX G x hx).normalClass g hn v :=
    TauCeti.SmoothEmbedding.normalClassL_apply _ g hn v
  rw [hL]
  exact orbitEmbedding_normalSpace_equiv_orbitNormal_normalClass IG IX G x hx g hn v

/-- The inverse of `orbitEmbedding_normalSpace_equiv_orbitNormal` sends `mkOrbitNormal` to
`normalClassL`. -/
theorem orbitEmbedding_normalSpace_equiv_orbitNormal_symm_mkOrbitNormal [CompactSpace G]
    [T2Space X] (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G)
    (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) (v : EX) :
    (orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn).symm
        (Manifold.mkOrbitNormal IG IX G (g • x) v) =
      (orbitEmbedding IG IX G x hx).normalClassL g hn v := by
  apply (orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (orbitEmbedding_normalSpace_equiv_orbitNormal_normalClassL IG IX G x hx g hn v).symm

/-- Specialization of `orbitEmbedding_normalSpace_equiv_orbitNormal` at the identity `1 : G`. -/
noncomputable def orbitEmbeddingNormalSpaceEquivOne [CompactSpace G] [T2Space X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp) :
    (orbitEmbedding IG IX G x hx).NormalSpace 1 hn ≃L[ℝ]
      Manifold.OrbitNormalSpace IG IX G x :=
  let e : TangentSpace IX ((orbitEmbedding IG IX G x hx) 1) ≃L[ℝ]
      TangentSpace IX x := ContinuousLinearEquiv.refl ℝ EX
  (e.quotientEquiv ((orbitEmbedding IG IX G x hx).tangentRange 1 hn)
      (Manifold.orbitTangentSubspace IG IX G x)
      (map_refl_tangentSpace_eq IX (orbitEmbedding_tangentRange_one IG IX G x hx hn))).trans
    (Manifold.orbitNormalSpaceEquivQuotient IG IX G x).symm

/-- Evaluation of `orbitEmbeddingNormalSpaceEquivOne` on `normalClassL`. -/
theorem orbitEmbeddingNormalSpaceEquivOne_normalClassL [CompactSpace G]
    [T2Space X] (x : X) (hx : MulAction.stabilizer G x = ⊥) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (v : EX) :
    orbitEmbeddingNormalSpaceEquivOne IG IX G x hx hn
        ((orbitEmbedding IG IX G x hx).normalClassL 1 hn v) =
      Manifold.mkOrbitNormal IG IX G x v := by
  have hL : (orbitEmbedding IG IX G x hx).normalClassL 1 hn v =
      (orbitEmbedding IG IX G x hx).normalClass 1 hn v :=
    TauCeti.SmoothEmbedding.normalClassL_apply _ 1 hn v
  rw [hL, TauCeti.SmoothEmbedding.normalClass_def]
  let e : TangentSpace IX ((orbitEmbedding IG IX G x hx) 1) ≃L[ℝ]
      TangentSpace IX x := ContinuousLinearEquiv.refl ℝ EX
  have hq := ContinuousLinearEquiv.quotientEquiv_mk e
    ((orbitEmbedding IG IX G x hx).tangentRange 1 hn)
    (Manifold.orbitTangentSubspace IG IX G x)
    (map_refl_tangentSpace_eq IX (orbitEmbedding_tangentRange_one IG IX G x hx hn)) v
  exact (congrArg (Manifold.orbitNormalSpaceEquivQuotient IG IX G x).symm hq).trans
    (Manifold.orbitNormalSpaceEquivQuotient_symm_mk IG IX G x v)

/-- Specialization of `isotropyAction_intertwines_normalClassL` to `orbitEmbedding`. -/
theorem orbitEmbedding_isotropyAction_intertwines_normalClassL [CompactSpace G] [T2Space X]
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g : G) (hn : (∞ : ℕ∞ω) ≠ 0 := by simp)
    (h : MulAction.stabilizer G (g • x)) (v : EX) :
    orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn
        ((orbitEmbedding IG IX G x hx).normalClassL g hn
          (Manifold.isotropyTangentRepresentation IG IX G (g • x) h v)) =
      Manifold.normalRepresentation IG IX G (g • x) h
        (orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G x hx g hn
          ((orbitEmbedding IG IX G x hx).normalClassL g hn v)) := by
  have h1 := orbitEmbedding_normalSpace_equiv_orbitNormal_normalClassL IG IX G x hx g hn
    (Manifold.isotropyTangentRepresentation IG IX G (g • x) h v)
  have h2 := orbitEmbedding_normalSpace_equiv_orbitNormal_normalClassL IG IX G x hx g hn v
  rw [h1, h2, Manifold.normalRepresentation_apply]
  exact (Manifold.smul_mkOrbitNormal IG IX G (g • x) h v).symm

end OrbitEmbeddingNormalEquiv

end NormalSpaceEquivOrbitNormal

/-! ### Section 4: Equivariant Geometric Flows and Normal-Variation Invariance -/

section EquivariantFlows

section Predicate

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [SMul G X]

/-- A vector field `V` on a `G`-manifold `X` is `G`-equivariant if the derivative of left
translation by every `g : G` pushes `V x` forward to `V (g • x)`. -/
def IsEquivariantVectorField (V : (x : X) → TangentSpace IX x) : Prop :=
  ∀ (g : G) (x : X), mfderiv IX IX (fun y : X ↦ g • y) x (V x) = V (g • x)

/-- Unfolding lemma for `IsEquivariantVectorField`. -/
theorem isEquivariantVectorField_def (V : (x : X) → TangentSpace IX x) :
    IsEquivariantVectorField IX G V =
      ∀ (g : G) (x : X), mfderiv IX IX (fun y : X ↦ g • y) x (V x) = V (g • x) := by
  rfl

/-- Characterization of `IsEquivariantVectorField`. -/
theorem isEquivariantVectorField_iff (V : (x : X) → TangentSpace IX x) :
    IsEquivariantVectorField IX G V ↔
      ∀ (g : G) (x : X), mfderiv IX IX (fun y : X ↦ g • y) x (V x) = V (g • x) := by
  rfl

end Predicate

/-- Application of `IsEquivariantVectorField` at a group element `g` and point `x`. -/
theorem IsEquivariantVectorField.apply
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {G : Type*} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [SMul G X]
    {V : (x : X) → TangentSpace IX x}
    (hV : IsEquivariantVectorField IX G V) (g : G) (x : X) :
    mfderiv IX IX (fun y : X ↦ g • y) x (V x) = V (g • x) :=
  hV g x

section FlowDomainEquivariance

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

include IG

private lemma mem_flowDomain_smul_of_mem {V : (x : X) → TangentSpace IX x}
    (heq : IsEquivariantVectorField IX G V) {t : ℝ} {x : X}
    (ht : (t, x) ∈ TauCeti.flowDomain V) (g : G) :
    (t, g • x) ∈ TauCeti.flowDomain V := by
  rw [TauCeti.mem_flowDomain] at ht ⊢
  obtain ⟨γ, a, b, hγ, hγ0, h0, htab, _⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hsmul_diff : ∀ s ∈ Set.Ioo a b,
      MDifferentiableAt IX IX (fun y : X ↦ g • y) (γ s) := fun s _ ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) g).mdifferentiable
      (by simp)).mdifferentiableAt
  have hγ' : IsMIntegralCurveOn ((fun y : X ↦ g • y) ∘ γ) V (Set.Ioo a b) :=
    hγ.map_of_mfderiv_eq hsmul_diff fun s _ ↦ heq.apply g (γ s)
  have hγ'0 : ((fun y : X ↦ g • y) ∘ γ) 0 = g • x := by simp [hγ0]
  have hsub := hγ'.subset_maximalIntegralCurveInterval h0 hγ'0
  exact hsub htab

/-- The flow domain of a `G`-equivariant vector field is `G`-invariant. -/
theorem equivariantFlow_mem_flowDomain_smul_iff {V : (x : X) → TangentSpace IX x}
    (heq : IsEquivariantVectorField IX G V) (g : G) (t : ℝ) (x : X) :
    (t, g • x) ∈ TauCeti.flowDomain V ↔ (t, x) ∈ TauCeti.flowDomain V := by
  constructor
  · intro h
    simpa [inv_smul_smul] using mem_flowDomain_smul_of_mem IG IX G heq h g⁻¹
  · intro h
    exact mem_flowDomain_smul_of_mem IG IX G heq h g

/-- The flow of a `C^1` `G`-equivariant vector field commutes with the `G`-action. -/
theorem equivariantFlow_smul_flowOf [T2Space X] [IsManifold IX 1 X] [BoundarylessManifold IX X]
    {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (heq : IsEquivariantVectorField IX G V) (g : G) (t : ℝ) (x : X) :
    TauCeti.flowOf V t (g • x) = g • TauCeti.flowOf V t x := by
  by_cases ht : (t, x) ∈ TauCeti.flowDomain V
  · rw [TauCeti.mem_flowDomain] at ht
    obtain ⟨γ, a, b, hγ, hγ0, h0, htab, hγt⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hsmul_diff : ∀ s ∈ Set.Ioo a b,
        MDifferentiableAt IX IX (fun y : X ↦ g • y) (γ s) := fun s _ ↦
      ((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) g).mdifferentiable
        (by simp)).mdifferentiableAt
    have hγ' : IsMIntegralCurveOn ((fun y : X ↦ g • y) ∘ γ) V (Set.Ioo a b) :=
      hγ.map_of_mfderiv_eq hsmul_diff fun s _ ↦ heq.apply g (γ s)
    have hγ'0 : ((fun y : X ↦ g • y) ∘ γ) 0 = g • x := by simp [hγ0]
    have hEq := hγ'.eqOn_maximalIntegralCurve hV h0 hγ'0
    rw [TauCeti.flowOf_apply, TauCeti.flowOf_apply, hγt]
    exact hEq htab
  · have ht' : t ∉ maximalIntegralCurveInterval V x := by
      rwa [← TauCeti.mem_flowDomain]
    have hgt' : t ∉ maximalIntegralCurveInterval V (g • x) := by
      rw [← TauCeti.mem_flowDomain, equivariantFlow_mem_flowDomain_smul_iff IG IX G heq]
      exact ht
    rw [TauCeti.flowOf_apply, TauCeti.flowOf_apply,
      maximalIntegralCurve_eq_of_not_mem hgt',
      maximalIntegralCurve_eq_of_not_mem ht']

/-- The flow of a complete `C^1` `G`-equivariant vector field preserves stabilizers. -/
theorem equivariantFlow_stabilizer_eq [T2Space X] [IsManifold IX 1 X] [BoundarylessManifold IX X]
    {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) :
    MulAction.stabilizer G (TauCeti.flowOf V t x) = MulAction.stabilizer G x := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have h1 := congrArg (TauCeti.flowOf V (-t)) hg
    rw [equivariantFlow_smul_flowOf IG IX G hV heq g (-t),
      TauCeti.flowOf_neg_flowOf hV (hcomplete.mem_flowDomain t x)] at h1
    exact h1
  · intro hg
    rw [← equivariantFlow_smul_flowOf IG IX G hV heq g t x, hg]

end FlowDomainEquivariance

section FlowEquivariance

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X]
  [IsManifold IX ∞ X] [BoundarylessManifold IX X]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

omit [CompleteSpace EG] [LieGroup IG ∞ G] in
/-- The derivative of a complete `C^1` `G`-equivariant flow fixes every fundamental vector field
along the flow trajectory. -/
theorem equivariantFlow_mfderiv_fundamentalVectorField {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) (ξ : GroupLieAlgebra IG G) :
    mfderiv IX IX (TauCeti.flowOf V t) x (TauCeti.fundamentalVectorField IX ξ x) =
      TauCeti.fundamentalVectorField IX ξ (TauCeti.flowOf V t x) := by
  have hdiff : MDifferentiableAt IX IX (TauCeti.flowOf V t) x := by
    have hcont : ContMDiff IX IX 1 (TauCeti.globalFlow V hV hcomplete t) :=
      TauCeti.contMDiff_globalFlow_apply hcomplete (n := 1) le_rfl hV t
    rw [TauCeti.flowOf_eq_globalFlow (hv := hV) (hcomplete := hcomplete)]
    exact (hcont.mdifferentiable one_ne_zero).mdifferentiableAt
  have horbit : MDifferentiableAt IG IX (fun g : G ↦ g • x) 1 :=
    (((ContMDiffSMul.contMDiff_smul (I := IG) (I' := IX) (n := ∞) (G := G) (M := X)).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)).mdifferentiableAt
  exact TauCeti.mfderiv_fundamentalVectorField_of_map_smul hdiff horbit
    (fun g ↦ equivariantFlow_smul_flowOf IG IX G hV heq g t x) ξ

/-- The derivative of a complete `C^1` `G`-equivariant flow maps the orbit tangent subspace at `x`
onto the orbit tangent subspace at `flowOf V t x`. -/
theorem equivariantFlow_map_orbitTangentSubspace {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) :
    (Manifold.orbitTangentSubspace IG IX G x).map
        (mfderiv IX IX (TauCeti.flowOf V t) x).toLinearMap =
      Manifold.orbitTangentSubspace IG IX G (TauCeti.flowOf V t x) := by
  ext w
  simp only [Submodule.mem_map, Manifold.mem_orbitTangentSubspace_iff]
  constructor
  · rintro ⟨v, ⟨ξ, rfl⟩, rfl⟩
    exact ⟨ξ, (equivariantFlow_mfderiv_fundamentalVectorField IG IX G hV hcomplete heq t x ξ).symm⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨TauCeti.fundamentalVectorField IX ξ x, ⟨ξ, rfl⟩,
      equivariantFlow_mfderiv_fundamentalVectorField IG IX G hV hcomplete heq t x ξ⟩

/-- Canonical continuous linear isomorphism between orbit normal spaces induced by the time-`t`
diffeomorphism of a complete `C^1` `G`-equivariant vector field `V`. -/
noncomputable def equivariantFlowOrbitNormalEquiv {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) :
    Manifold.OrbitNormalSpace IG IX G x ≃L[ℝ]
      Manifold.OrbitNormalSpace IG IX G (TauCeti.flowOf V t x) :=
  let Φ : X ≃ₘ^(1 : ℕ∞)⟮IX, IX⟯ X := TauCeti.globalFlowDiffeomorph hcomplete le_rfl hV t
  let e : TangentSpace IX x ≃L[ℝ] TangentSpace IX (TauCeti.flowOf V t x) :=
    Φ.mfderivToContinuousLinearEquiv (by simp) x
  have he_map : (Manifold.orbitTangentSubspace IG IX G x).map e.toLinearMap =
      Manifold.orbitTangentSubspace IG IX G (TauCeti.flowOf V t x) := by
    have hcoe : (Φ : X → X) = TauCeti.flowOf V t := by
      rw [TauCeti.coe_globalFlowDiffeomorph, ← TauCeti.flowOf_eq_globalFlow]
    have hlin : e.toLinearMap = (mfderiv IX IX (TauCeti.flowOf V t) x).toLinearMap := by
      ext v
      have h1 : (Φ.mfderivToContinuousLinearEquiv (by simp) x :
          TangentSpace IX x →L[ℝ] TangentSpace IX (Φ x)) = mfderiv IX IX Φ x :=
        Φ.mfderivToContinuousLinearEquiv_coe (by simp)
      have h2 := congrArg (fun L : EX →L[ℝ] EX ↦ L v) h1
      rw [hcoe] at h2
      exact h2
    rw [hlin]
    exact equivariantFlow_map_orbitTangentSubspace IG IX G hV hcomplete heq t x
  ((Manifold.orbitNormalSpaceEquivQuotient IG IX G x).trans
    (e.quotientEquiv (Manifold.orbitTangentSubspace IG IX G x)
      (Manifold.orbitTangentSubspace IG IX G (TauCeti.flowOf V t x)) he_map)).trans
    (Manifold.orbitNormalSpaceEquivQuotient IG IX G (TauCeti.flowOf V t x)).symm

/-- Action of `equivariantFlowOrbitNormalEquiv` on `mkOrbitNormal`. -/
@[simp]
theorem equivariantFlowOrbitNormalEquiv_mkOrbitNormal {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) (v : TangentSpace IX x) :
    equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x
        (Manifold.mkOrbitNormal IG IX G x v) =
      Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t x)
        (mfderiv IX IX (TauCeti.flowOf V t) x v) := by
  let Φ : X ≃ₘ^(1 : ℕ∞)⟮IX, IX⟯ X := TauCeti.globalFlowDiffeomorph hcomplete le_rfl hV t
  have hcoe : (Φ : X → X) = TauCeti.flowOf V t := by
    rw [TauCeti.coe_globalFlowDiffeomorph, ← TauCeti.flowOf_eq_globalFlow]
  let e : TangentSpace IX x ≃L[ℝ] TangentSpace IX (TauCeti.flowOf V t x) :=
    Φ.mfderivToContinuousLinearEquiv (by simp) x
  have he_map : (Manifold.orbitTangentSubspace IG IX G x).map e.toLinearMap =
      Manifold.orbitTangentSubspace IG IX G (TauCeti.flowOf V t x) := by
    have hlin : e.toLinearMap = (mfderiv IX IX (TauCeti.flowOf V t) x).toLinearMap := by
      ext w
      have h1 : (Φ.mfderivToContinuousLinearEquiv (by simp) x :
          TangentSpace IX x →L[ℝ] TangentSpace IX (Φ x)) = mfderiv IX IX Φ x :=
        Φ.mfderivToContinuousLinearEquiv_coe (by simp)
      have h2 := congrArg (fun L : EX →L[ℝ] EX ↦ L w) h1
      rw [hcoe] at h2
      exact h2
    rw [hlin]
    exact equivariantFlow_map_orbitTangentSubspace IG IX G hV hcomplete heq t x
  dsimp only [equivariantFlowOrbitNormalEquiv]
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    Manifold.orbitNormalSpaceEquivQuotient_mkOrbitNormal]
  have hq : e.quotientEquiv (Manifold.orbitTangentSubspace IG IX G x)
      (Manifold.orbitTangentSubspace IG IX G (TauCeti.flowOf V t x)) he_map
      (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e v) :=
    ContinuousLinearEquiv.quotientEquiv_mk e _ _ he_map v
  have hstep := (congrArg (Manifold.orbitNormalSpaceEquivQuotient IG IX G
    (TauCeti.flowOf V t x)).symm hq).trans
    (Manifold.orbitNormalSpaceEquivQuotient_symm_mk IG IX G (TauCeti.flowOf V t x) (e v))
  have h1 : (Φ.mfderivToContinuousLinearEquiv (by simp) x :
      TangentSpace IX x →L[ℝ] TangentSpace IX (Φ x)) = mfderiv IX IX Φ x :=
    Φ.mfderivToContinuousLinearEquiv_coe (by simp)
  have h2 := congrArg (fun L : EX →L[ℝ] EX ↦ L v) h1
  rw [hcoe] at h2
  exact hstep.trans (congrArg (Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t x)) h2)

/-- Action of `(equivariantFlowOrbitNormalEquiv ...).symm` on `mkOrbitNormal`. -/
@[simp]
theorem equivariantFlowOrbitNormalEquiv_symm_mkOrbitNormal {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X)
    (w : TangentSpace IX (TauCeti.flowOf V t x)) :
    (equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x).symm
        (Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t x) w) =
      Manifold.mkOrbitNormal IG IX G x
        (mfderiv IX IX (TauCeti.flowOf V (-t)) (TauCeti.flowOf V t x) w) := by
  apply (equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hfwd := equivariantFlowOrbitNormalEquiv_mkOrbitNormal IG IX G hV hcomplete heq t x
    (mfderiv IX IX (TauCeti.flowOf V (-t)) (TauCeti.flowOf V t x) w)
  rw [hfwd]
  let Φ : X ≃ₘ^(1 : ℕ∞)⟮IX, IX⟯ X := TauCeti.globalFlowDiffeomorph hcomplete le_rfl hV t
  have hcoe : (Φ : X → X) = TauCeti.flowOf V t := by
    rw [TauCeti.coe_globalFlowDiffeomorph, ← TauCeti.flowOf_eq_globalFlow]
  have hsymm : (Φ.symm : X → X) = TauCeti.flowOf V (-t) := by
    funext y
    rw [TauCeti.globalFlowDiffeomorph_symm_apply, ← TauCeti.flowOf_eq_globalFlow]
  have h := Φ.mfderiv_apply_mfderiv_symm_apply (by simp) x w
  rw [hcoe, hsymm] at h
  exact congrArg (Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t x)) h.symm

/-- `equivariantFlowOrbitNormalEquiv` is `H`-equivariant for the stabilizer `H` of `x` (which
equals the stabilizer of `flowOf V t x`). -/
theorem equivariantFlowOrbitNormalEquiv_intertwines {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X)
    (h : MulAction.stabilizer G x) (u : Manifold.OrbitNormalSpace IG IX G x) :
    let h' : MulAction.stabilizer G (TauCeti.flowOf V t x) :=
      ⟨h.1, by rw [equivariantFlow_stabilizer_eq IG IX G hV hcomplete heq t x]; exact h.2⟩
    equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x (h • u) =
      h' • equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x u := by
  intro h'
  obtain ⟨v, rfl⟩ := Manifold.mkOrbitNormal_surjective IG IX G x u
  rw [Manifold.smul_mkOrbitNormal, equivariantFlowOrbitNormalEquiv_mkOrbitNormal,
    equivariantFlowOrbitNormalEquiv_mkOrbitNormal, Manifold.smul_mkOrbitNormal]
  have hdiff_flow : MDifferentiable IX IX (TauCeti.flowOf V t) := by
    rw [TauCeti.flowOf_eq_globalFlow (hv := hV) (hcomplete := hcomplete)]
    exact (TauCeti.contMDiff_globalFlow_apply hcomplete (n := 1) le_rfl hV t).mdifferentiable
      one_ne_zero
  have hdiff_smul : MDifferentiable IX IX (fun y : X ↦ (h : G) • y) :=
    (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) (h : G)).mdifferentiable
      (by simp)
  have hcomm : (TauCeti.flowOf V t) ∘ (fun y : X ↦ (h : G) • y) =
      (fun y : X ↦ (h : G) • y) ∘ (TauCeti.flowOf V t) := by
    funext y
    exact equivariantFlow_smul_flowOf IG IX G hV heq (h : G) t y
  have hderiv := congrArg (fun f : X → X ↦ mfderiv IX IX f x v) hcomm
  rw [mfderiv_comp x (hdiff_flow ((h : G) • x)) (hdiff_smul x),
    mfderiv_comp x (hdiff_smul (TauCeti.flowOf V t x)) (hdiff_flow x)] at hderiv
  have hx : (h : G) • x = x := h.2
  rw [hx] at hderiv
  have h1 : (Manifold.isotropyTangentRepresentation IG IX G x h v : EX) =
      (mfderiv IX IX (fun y : X ↦ (h : G) • y) x v : EX) :=
    Manifold.isotropyTangentRepresentation_apply_eq_mfderiv IG IX G x h v
  have h2 : (Manifold.isotropyTangentRepresentation IG IX G (TauCeti.flowOf V t x) h'
        (mfderiv IX IX (TauCeti.flowOf V t) x v) : EX) =
      (mfderiv IX IX (fun y : X ↦ (h' : G) • y) (TauCeti.flowOf V t x)
        (mfderiv IX IX (TauCeti.flowOf V t) x v) : EX) :=
    Manifold.isotropyTangentRepresentation_apply_eq_mfderiv IG IX G (TauCeti.flowOf V t x) h' _
  congr 1
  rw [h1, h2]
  exact hderiv

/-- `equivariantFlowOrbitNormalEquiv` preserves the normal class of the flow velocity `V`. -/
theorem equivariantFlowOrbitNormalEquiv_velocity {V : (x : X) → TangentSpace IX x}
    (hV : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ) (x : X) :
    equivariantFlowOrbitNormalEquiv IG IX G hV hcomplete heq t x
        (Manifold.mkOrbitNormal IG IX G x (V x)) =
      Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t x) (V (TauCeti.flowOf V t x)) := by
  rw [equivariantFlowOrbitNormalEquiv_mkOrbitNormal,
    TauCeti.mfderiv_flowOf_apply_self hV (hcomplete.mem_flowDomain t x)]

section NormalVariationInvariance

variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] {m : ℕ∞ω}

/-- Along a complete `C^n` (`1 ≤ n`) `G`-equivariant flow diffeomorphism `Φ = globalFlowDiffeomorph`
carrying an orbit-tangent embedding `f` to `g`, the smooth-embedding normal isomorphism
`f.normalSpaceEquiv g` intertwines `normalSpaceEquivOrbitNormal` with
`equivariantFlowOrbitNormalEquiv`. -/
theorem equivariantFlow_normalSpaceEquiv_intertwines {V : (x : X) → TangentSpace IX x}
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold IX (n : ℕ∞ω) X]
    (hVn : ContMDiff IX IX.tangent (n : ℕ∞ω) (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ)
    (f g : TauCeti.SmoothEmbedding IQ IX m Q X) (q₀ : Q) (hm : m ≠ 0)
    (htan_f : f.tangentRange q₀ hm = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (htan_g : g.tangentRange q₀ hm = Manifold.orbitTangentSubspace IG IX G (g q₀))
    (hcomm : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X) ∘ f =ᶠ[𝓝 q₀]
      g ∘ (_root_.id : Q → Q))
    (hinv : (mfderiv IX IX (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X)
      (f q₀)).IsInvertible)
    (hsurj : Function.Surjective (mfderiv IQ IQ (_root_.id : Q → Q) q₀))
    (u : f.NormalSpace q₀ hm) :
    let hV1 : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)) :=
      hVn.of_le (by exact_mod_cast hn)
    have hfg : TauCeti.flowOf V t (f q₀) = g q₀ := by
      have h0 : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t) (f q₀) = g q₀ :=
        hcomm.self_of_nhds
      rw [TauCeti.globalFlowDiffeomorph_apply, ← TauCeti.flowOf_eq_globalFlow] at h0
      exact h0
    normalSpaceEquivOrbitNormal IG IX G g q₀ hm htan_g
        (f.normalSpaceEquiv g hm hm hinv hsurj hcomm u) =
      hfg ▸ equivariantFlowOrbitNormalEquiv IG IX G hV1 hcomplete heq t (f q₀)
        (normalSpaceEquivOrbitNormal IG IX G f q₀ hm htan_f u) := by
  intro hV1 hfg
  obtain ⟨v, rfl⟩ := f.normalClass_surjective q₀ hm u
  rw [TauCeti.SmoothEmbedding.normalSpaceEquiv_normalClass]
  dsimp only [id_eq]
  rw [normalSpaceEquivOrbitNormal_normalClass, normalSpaceEquivOrbitNormal_normalClass,
    equivariantFlowOrbitNormalEquiv_mkOrbitNormal]
  have hcoe : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X) = TauCeti.flowOf V t := by
    rw [TauCeti.coe_globalFlowDiffeomorph, ← TauCeti.flowOf_eq_globalFlow]
  rw [hcoe]
  clear_value hfg
  generalize mfderiv IX IX (TauCeti.flowOf V t) (f q₀) v = w
  revert hfg w
  generalize TauCeti.flowOf V t (f q₀) = y
  rintro rfl w
  rfl

/-- **Normal-variation invariance under equivariant geometric flows**: for a complete `C^n`
(`1 ≤ n`) `G`-equivariant vector field `V` whose time-`t` diffeomorphism `Φ` carries an
orbit-tangent smooth embedding `f` to `g` near `q₀`, the normal class of the flow velocity `V` is
preserved under `f.normalMap g`, `f.normalSpaceEquiv g`, and `equivariantFlowOrbitNormalEquiv`,
and `normalSpaceEquivOrbitNormal` intertwines `f.normalSpaceEquiv g` with
`equivariantFlowOrbitNormalEquiv`. -/
theorem equivariantFlow_normalVariation_invariant {V : (x : X) → TangentSpace IX x}
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold IX (n : ℕ∞ω) X]
    (hVn : ContMDiff IX IX.tangent (n : ℕ∞ω) (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ)
    (f g : TauCeti.SmoothEmbedding IQ IX m Q X) (q₀ : Q) (hm : m ≠ 0)
    (htan_f : f.tangentRange q₀ hm = Manifold.orbitTangentSubspace IG IX G (f q₀))
    (htan_g : g.tangentRange q₀ hm = Manifold.orbitTangentSubspace IG IX G (g q₀))
    (hcomm : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X) ∘ f =ᶠ[𝓝 q₀]
      g ∘ (_root_.id : Q → Q))
    (hinv : (mfderiv IX IX (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X)
      (f q₀)).IsInvertible)
    (hsurj : Function.Surjective (mfderiv IQ IQ (_root_.id : Q → Q) q₀)) :
    let hV1 : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)) :=
      hVn.of_le (by exact_mod_cast hn)
    have hfg : TauCeti.flowOf V t (f q₀) = g q₀ := by
      have h0 : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t) (f q₀) = g q₀ :=
        hcomm.self_of_nhds
      rw [TauCeti.globalFlowDiffeomorph_apply, ← TauCeti.flowOf_eq_globalFlow] at h0
      exact h0
    f.normalMap g hm hm hcomm (f.normalClass q₀ hm (V (f q₀))) =
        g.normalClass q₀ hm (V (g q₀)) ∧
      f.normalSpaceEquiv g hm hm hinv hsurj hcomm (f.normalClass q₀ hm (V (f q₀))) =
        g.normalClass q₀ hm (V (g q₀)) ∧
      normalSpaceEquivOrbitNormal IG IX G g q₀ hm htan_g
          (f.normalSpaceEquiv g hm hm hinv hsurj hcomm (f.normalClassL q₀ hm (V (f q₀)))) =
        Manifold.mkOrbitNormal IG IX G (g q₀) (V (g q₀)) ∧
      equivariantFlowOrbitNormalEquiv IG IX G hV1 hcomplete heq t (f q₀)
          (Manifold.mkOrbitNormal IG IX G (f q₀) (V (f q₀))) =
        Manifold.mkOrbitNormal IG IX G (TauCeti.flowOf V t (f q₀))
          (V (TauCeti.flowOf V t (f q₀))) ∧
      (∀ u : f.NormalSpace q₀ hm,
        normalSpaceEquivOrbitNormal IG IX G g q₀ hm htan_g
            (f.normalSpaceEquiv g hm hm hinv hsurj hcomm u) =
          hfg ▸ equivariantFlowOrbitNormalEquiv IG IX G hV1 hcomplete heq t (f q₀)
            (normalSpaceEquivOrbitNormal IG IX G f q₀ hm htan_f u)) := by
  intro hV1 hfg
  have hcoe : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X) = TauCeti.flowOf V t := by
    rw [TauCeti.coe_globalFlowDiffeomorph, ← TauCeti.flowOf_eq_globalFlow]
  have hvel : mfderiv IX IX (TauCeti.flowOf V t) (f q₀) (V (f q₀)) = V (g q₀) := by
    rw [TauCeti.mfderiv_flowOf_apply_self hV1 (hcomplete.mem_flowDomain t (f q₀)), hfg]
  have hmap : f.normalMap g hm hm hcomm (f.normalClass q₀ hm (V (f q₀))) =
      g.normalClass q₀ hm (V (g q₀)) := by
    rw [TauCeti.SmoothEmbedding.normalMap_normalClass, hcoe]
    change g.normalClass q₀ hm (mfderiv IX IX (TauCeti.flowOf V t) (f q₀) (V (f q₀))) = _
    rw [hvel]
  have hequiv : f.normalSpaceEquiv g hm hm hinv hsurj hcomm (f.normalClass q₀ hm (V (f q₀))) =
      g.normalClass q₀ hm (V (g q₀)) := by
    rw [TauCeti.SmoothEmbedding.normalSpaceEquiv_normalClass, hcoe]
    change g.normalClass q₀ hm (mfderiv IX IX (TauCeti.flowOf V t) (f q₀) (V (f q₀))) = _
    rw [hvel]
  refine ⟨hmap, hequiv, ?_,
    equivariantFlowOrbitNormalEquiv_velocity IG IX G hV1 hcomplete heq t _,
    fun u ↦ equivariantFlow_normalSpaceEquiv_intertwines IG IX G hn hVn hcomplete heq t f g q₀ hm
      htan_f htan_g hcomm hinv hsurj u⟩
  rw [TauCeti.SmoothEmbedding.normalClassL_apply, hequiv, normalSpaceEquivOrbitNormal_normalClass]

end NormalVariationInvariance

/-- Specialization of `equivariantFlow_normalVariation_invariant` to compact Lie orbit embeddings
`orbitEmbedding IG IX G x hx` and `orbitEmbedding IG IX G (flowOf V t x) hx'`. -/
theorem orbitEmbedding_equivariantFlow_normalVariation_invariant
    [FiniteDimensional ℝ EG] [IG.Boundaryless] [FiniteDimensional ℝ EX] [IX.Boundaryless]
    [CompactSpace G]
    {V : (x : X) → TangentSpace IX x}
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold IX (n : ℕ∞ω) X]
    (hVn : ContMDiff IX IX.tangent (n : ℕ∞ω) (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)))
    (hcomplete : TauCeti.IsCompleteVectorField V)
    (heq : IsEquivariantVectorField IX G V) (t : ℝ)
    (x : X) (hx : MulAction.stabilizer G x = ⊥) (g₀ : G) :
    let hV1 : ContMDiff IX IX.tangent 1 (fun y : X ↦ (⟨y, V y⟩ : TangentBundle IX X)) :=
      hVn.of_le (by exact_mod_cast hn)
    let hx' : MulAction.stabilizer G (TauCeti.flowOf V t x) = ⊥ := by
      rw [equivariantFlow_stabilizer_eq IG IX G hV1 hcomplete heq t x]; exact hx
    let fx := orbitEmbedding IG IX G x hx
    let fy := orbitEmbedding IG IX G (TauCeti.flowOf V t x) hx'
    have hcomm : (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X) ∘ fx =ᶠ[𝓝 g₀]
        fy ∘ (_root_.id : G → G) :=
      Filter.Eventually.of_forall fun k ↦ by
        simp only [Function.comp_apply, id_eq, fx, fy, orbitEmbedding_apply]
        rw [TauCeti.globalFlowDiffeomorph_apply, ← TauCeti.flowOf_eq_globalFlow,
          equivariantFlow_smul_flowOf IG IX G hV1 heq]
    have hinv : (mfderiv IX IX (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t : X → X)
        (fx g₀)).IsInvertible :=
      (TauCeti.globalFlowDiffeomorph hcomplete hn hVn t).isInvertible_mfderiv
        (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn).ne')
    have hsurj : Function.Surjective (mfderiv IG IG (_root_.id : G → G) g₀) := by
      rw [mfderiv_id]; exact Function.surjective_id
    fx.normalSpaceEquiv fy (by simp) (by simp) hinv hsurj hcomm
        (fx.normalClass g₀ (by simp) (V (fx g₀))) =
      fy.normalClass g₀ (by simp) (V (fy g₀)) ∧
    orbitEmbedding_normalSpace_equiv_orbitNormal IG IX G (TauCeti.flowOf V t x) hx' g₀ (by simp)
        (fx.normalSpaceEquiv fy (by simp) (by simp) hinv hsurj hcomm
          (fx.normalClassL g₀ (by simp) (V (fx g₀)))) =
      Manifold.mkOrbitNormal IG IX G (g₀ • TauCeti.flowOf V t x)
        (V (g₀ • TauCeti.flowOf V t x)) := by
  intro hV1 hx' fx fy hcomm hinv hsurj
  have htan_f : fx.tangentRange g₀ (by simp) = Manifold.orbitTangentSubspace IG IX G (fx g₀) := by
    rw [orbitEmbedding_apply]
    exact orbitEmbedding_tangentRange IG IX G x hx g₀ (by simp)
  have htan_g : fy.tangentRange g₀ (by simp) = Manifold.orbitTangentSubspace IG IX G (fy g₀) := by
    rw [orbitEmbedding_apply]
    exact orbitEmbedding_tangentRange IG IX G (TauCeti.flowOf V t x) hx' g₀ (by simp)
  have hmain := equivariantFlow_normalVariation_invariant IG IX G hn hVn hcomplete heq t fx fy g₀
    (by simp) htan_f htan_g hcomm hinv hsurj
  refine ⟨hmain.2.1, ?_⟩
  rw [TauCeti.SmoothEmbedding.normalClassL_apply, hmain.2.1]
  have hfy : fy g₀ = g₀ • TauCeti.flowOf V t x := orbitEmbedding_apply IG IX G _ hx' g₀
  have hcls : fy.normalClass g₀ (by simp) (V (fy g₀)) =
      fy.normalClass g₀ (by simp) (V (g₀ • TauCeti.flowOf V t x)) := by
    rw [hfy]
  rw [hcls]
  exact orbitEmbedding_normalSpace_equiv_orbitNormal_normalClass IG IX G (TauCeti.flowOf V t x) hx'
    g₀ (by simp) (V (g₀ • TauCeti.flowOf V t x))

end FlowEquivariance

end EquivariantFlows

/-! ### Section 5: Non-Degenerate Concrete Witness (`Circle` Acting Smoothly on `ℂ`) -/

section CircleOrbitWitness

/-- The canonical smooth multiplication action of `Circle` on `ℂ`. -/
theorem contMDiffSMul_circle_complex :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine ⟨?_⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℂ ↦ (p.1 : ℂ)) :=
    hcoe.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℂ ↦ p.2) :=
    contMDiff_snd
  have hcomp : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℂ ↦ (p.1 : ℂ) * p.2) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (h1.prodMk_space h2)
  have hfun : (fun p : Circle × ℂ ↦ p.1 • p.2) = fun p : Circle × ℂ ↦ (p.1 : ℂ) * p.2 := by
    funext p
    rw [Circle.smul_def, smul_eq_mul]
  rwa [hfun]

/-- The stabilizer of `1 : ℂ` under the `Circle` rotation action is trivial. -/
theorem circleOrbitInPlane_stabilizer_one :
    MulAction.stabilizer Circle (1 : ℂ) = ⊥ := by
  ext c
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, Circle.smul_def, smul_eq_mul, mul_one]
  exact ⟨fun h ↦ Subtype.ext (by simpa [Circle.coe_one] using h), fun h ↦ by simp [h]⟩

/-- The orbit tangent subspace of the `Circle` action on `ℂ` at `1 : ℂ` is the orthogonal
complement `(ℝ ∙ (1 : ℂ))ᗮ` (the imaginary axis). -/
theorem circleOrbitInPlane_orbitTangentSubspace_one :
    let _ : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ := contMDiffSMul_circle_complex
    Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) =
      ((ℝ ∙ (1 : ℂ))ᗮ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) (1 : ℂ))) := by
  intro _
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let _ : LieGroup (𝓡 1) (minSmoothness ℝ 3) Circle := LieGroup.of_le (n := ∞) (by simp)
  have hfun : (fun c : Circle ↦ c • (1 : ℂ)) = ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) := by
    funext c
    simp [Circle.smul_def]
  rw [Manifold.orbitTangentSubspace_def]
  have h1 : (1 : Circle) • (1 : ℂ) = (1 : ℂ) := one_smul Circle (1 : ℂ)
  conv_lhs => rw [← h1]
  rw [← TauCeti.range_mfderiv_smul_const (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) (1 : ℂ) (1 : Circle), hfun]
  have hrange := range_mvfderiv_subtypeVal (E := ℂ) (n := 1) (1 : Circle)
  refine Submodule.ext fun (z : ℂ) ↦ ?_
  have hz := SetLike.ext_iff.mp hrange z
  simp only [mvfderiv, LinearMap.mem_range, Circle.coe_one] at hz
  change (∃ y, mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) (1 : Circle) y = z) ↔
    z ∈ (ℝ ∙ (1 : ℂ))ᗮ
  exact hz

/-- **Non-degenerate witness for the embedding / normal-space / Lie-slice bridge**:
for `Circle` acting smoothly on `ℂ` at `x = (1 : ℂ)` with radial slice `σ(t) = (t : ℂ)` at `t = 1`:
1. the stabilizer at `1 : ℂ` is trivial;
2. the range of `orbitEmbedding` is the unit circle `Metric.sphere (0 : ℂ) 1`;
3. `orbitTangentSubspace`, `OrbitNormalSpace`, and `(orbitEmbedding ...).NormalSpace` all have
   real `finrank` equal to `1`;
4. `orbitEmbedding_normalSpace_equiv_orbitNormal` sends the nonzero normal class of `1 : ℂ` to
   `mkOrbitNormal ... (1 : ℂ) ≠ 0`;
5. the radial slice `t ↦ (t : ℂ)` is complementary to the orbit tangent space at `1 : ℂ` and the
   action-slice map `(c, t) ↦ c • (t : ℂ)` is a smooth local diffeomorphism at `(1, 1)`. -/
theorem circleOrbitInPlane_sliceNormal_witness :
    let _ : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ := contMDiffSMul_circle_complex
    let emb := orbitEmbedding (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) circleOrbitInPlane_stabilizer_one
    let σ : ℝ → ℂ := fun t ↦ (t : ℂ)
    MulAction.stabilizer Circle (1 : ℂ) = ⊥ ∧
      Set.range emb = Metric.sphere (0 : ℂ) 1 ∧
      Module.finrank ℝ (Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)) = 1 ∧
      Module.finrank ℝ (Manifold.OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)) = 1 ∧
      Module.finrank ℝ (emb.NormalSpace 1 (by simp)) = 1 ∧
      emb.normalClassL 1 (by simp) (1 : ℂ) ≠ 0 ∧
      Manifold.mkOrbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) (1 : ℂ) ≠ 0 ∧
      orbitEmbedding_normalSpace_equiv_orbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
          circleOrbitInPlane_stabilizer_one 1 (by simp)
          (emb.normalClassL 1 (by simp) (1 : ℂ)) =
        Manifold.mkOrbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle ((1 : Circle) • (1 : ℂ)) (1 : ℂ) ∧
      IsCompl (Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) σ 1).toLinearMap.range ∧
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun p : Circle × ℝ ↦ p.1 • σ p.2) (1, (1 : ℝ)) := by
  intro _ emb σ
  have hrange : Set.range emb = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_range, emb, orbitEmbedding_apply, Circle.smul_def, smul_eq_mul, mul_one]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c),
      fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have htan : Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) =
      ((ℝ ∙ (1 : ℂ))ᗮ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) (1 : ℂ))) :=
    circleOrbitInPlane_orbitTangentSubspace_one
  have hspan_dim : Module.finrank ℝ (ℝ ∙ (1 : ℂ)) = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : ℂ) ≠ 0)
  have horth_sum : Module.finrank ℝ (ℝ ∙ (1 : ℂ)) + Module.finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ =
      Module.finrank ℝ ℂ :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (1 : ℂ))
  have hc : Module.finrank ℝ ℂ = 2 := finrank_real_complex_fact'.out
  have htan_dim :
      Module.finrank ℝ (Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)) = 1 := by
    rw [htan]
    change Module.finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ = 1
    omega
  have horb_norm_dim :
      Module.finrank ℝ (Manifold.OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)) = 1 := by
    have hsum := Manifold.finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace
      (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
    omega
  have hemb_norm_dim : Module.finrank ℝ (emb.NormalSpace 1 (by simp)) = 1 := by
    have he := orbitEmbeddingNormalSpaceEquivOne (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
      circleOrbitInPlane_stabilizer_one (by simp)
    rw [he.toLinearEquiv.finrank_eq, horb_norm_dim]
  have h1_not_tan : (1 : ℂ) ∉ Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) := by
    rw [htan]
    change (1 : ℂ) ∉ (ℝ ∙ (1 : ℂ))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp
  have hmk_ne : Manifold.mkOrbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) (1 : ℂ) ≠ 0 := by
    intro h0
    have hmem : (1 : ℂ) ∈ Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ) :=
      (Manifold.mkOrbitNormal_eq_zero_iff (IG := 𝓡 1) (IX := 𝓘(ℝ, ℂ)) (G := Circle)
        (x := (1 : ℂ)) (v := (1 : ℂ))).mp h0
    exact h1_not_tan hmem
  have hcls_ne : emb.normalClassL 1 (by simp) (1 : ℂ) ≠ 0 := by
    intro h0
    have h0' : emb.normalClass 1 (by simp) (1 : ℂ) = 0 := by
      rwa [TauCeti.SmoothEmbedding.normalClassL_apply emb 1 (by simp) (1 : ℂ)] at h0
    have hmem : (1 : ℂ) ∈ emb.tangentRange 1 (by simp) :=
      (TauCeti.SmoothEmbedding.normalClass_eq_zero_iff emb 1 (by simp) (1 : ℂ)).mp h0'
    rw [orbitEmbedding_tangentRange_one (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
      circleOrbitInPlane_stabilizer_one (by simp)] at hmem
    exact h1_not_tan hmem
  have hequiv_eval :
      orbitEmbedding_normalSpace_equiv_orbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
          circleOrbitInPlane_stabilizer_one 1 (by simp)
          (emb.normalClassL 1 (by simp) (1 : ℂ)) =
        Manifold.mkOrbitNormal (𝓡 1) 𝓘(ℝ, ℂ) Circle ((1 : Circle) • (1 : ℂ)) (1 : ℂ) :=
    orbitEmbedding_normalSpace_equiv_orbitNormal_normalClassL (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
      circleOrbitInPlane_stabilizer_one 1 (by simp) (1 : ℂ)
  have hσ_mfderiv : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) σ 1 = Complex.ofRealCLM :=
    (Complex.ofRealCLM.hasFDerivAt (x := (1 : ℝ))).hasMFDerivAt.mfderiv
  have hσ_range : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) σ 1).toLinearMap.range =
      ((ℝ ∙ (1 : ℂ)) : Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) (1 : ℂ))) := by
    rw [hσ_mfderiv]
    refine Submodule.ext fun (z : ℂ) ↦ ?_
    change (∃ t : ℝ, Complex.ofRealCLM t = z) ↔ z ∈ (ℝ ∙ (1 : ℂ))
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [Complex.real_smul] using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [Complex.real_smul] using ht⟩
  have hcompl : IsCompl (Manifold.orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) σ 1).toLinearMap.range := by
    rw [htan, hσ_range]
    exact (Submodule.isCompl_orthogonal (ℝ ∙ (1 : ℂ))).symm
  have hloc : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ ↦ p.1 • σ p.2) (1, (1 : ℝ)) := by
    have hσ_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ σ Set.univ :=
      (Complex.ofRealCLM.contDiff.contMDiff).contMDiffOn
    rw [TauCeti.isLocalDiffeomorphAt_smul_slice_iff hσ_smooth isOpen_univ (Set.mem_univ 1)]
    have hiso : (TauCeti.InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).isotropy
        (1 : ℂ) = ⊥ :=
      (TauCeti.isImmersion_smul_const_iff (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))).mp
        (TauCeti.isImmersion_smul_const_of_stabilizer_eq_bot (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))
          circleOrbitInPlane_stabilizer_one)
    have hσ_inj : Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) σ 1) := by
      rw [hσ_mfderiv]
      exact Complex.ofReal_injective
    refine ⟨hiso, hσ_inj, ?_⟩
    simpa [σ, Manifold.orbitTangentSubspace_def] using hcompl
  exact ⟨circleOrbitInPlane_stabilizer_one, hrange, htan_dim, horb_norm_dim, hemb_norm_dim,
    hcls_ne, hmk_ne, hequiv_eval, hcompl, hloc⟩

/-- Non-degenerate witness for `IsEquivariantVectorField`: the radial Euler vector field
`z ↦ z` on `ℂ` (which is nonzero at `1 : ℂ`) is `Circle`-equivariant. -/
theorem isEquivariantVectorField_radial_circle :
    IsEquivariantVectorField 𝓘(ℝ, ℂ) Circle (fun z : ℂ ↦ (z : TangentSpace 𝓘(ℝ, ℂ) z)) := by
  intro c z
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (c : ℂ)
  have hfun : (fun y : ℂ ↦ c • y) = (L : ℂ → ℂ) := by
    funext y
    change c • y = (c : ℂ) * y
    rw [Circle.smul_def, smul_eq_mul]
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ ↦ c • y) z = L := by
    rw [hfun]
    exact (L.hasFDerivAt (x := z)).hasMFDerivAt.mfderiv
  rw [hmf]
  change (c : ℂ) * z = c • z
  rw [Circle.smul_def, smul_eq_mul]

end CircleOrbitWitness

end Geometry.EmbedSliceCotangentInterop

end
