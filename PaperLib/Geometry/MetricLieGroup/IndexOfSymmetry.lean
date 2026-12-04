/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.MetricLieGroup.SemidirectProduct
public import PaperLib.Geometry.Riemannian.KillingFlow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
import TauCeti.Geometry.Manifold.IntegralCurve.Extension
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Killing.Converse
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.BiInvariant
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Index of symmetry on Riemannian manifolds and metric Lie groups

A smooth vector field $X$ on a Riemannian manifold $(M, g)$ is *parallel at* $p \in M$ if
$(\nabla_u X)_p = 0$ for all $u \in T_p M$. The *symmetry subspace* at $p$ is
$\mathfrak{s}(p) = \{X(p) : X \text{ is Killing and parallel at } p\} \subseteq T_p M$, with
dimension the *index of symmetry* $i_{\mathfrak{s}}(M, p) = \dim \mathfrak{s}(p)$.
On a Lie group $G$ with a left-invariant metric, $i_{\mathfrak{s}}(G, g) = i_{\mathfrak{s}}(G, 1)$
is constant, and right-invariant fields yield $\mathfrak{s}_R(G) \subseteq \mathfrak{s}(1)$ and
the *subindex of symmetry* $\dim \mathfrak{s}_R(G) \le i_{\mathfrak{s}}(G, 1)$. We also prove
completeness of Killing fields, the smooth one-parameter subgroup correspondence for
$\mathrm{Isom}(M, g)$, fixed-point Ricci invariance, and concrete witnesses.

## Main declarations

* `MetricLieGroup.IsParallelAt`, `MetricLieGroup.isParallelAt_iff_forall_vectorField`
* `MetricLieGroup.symmetrySubspace`, `MetricLieGroup.indexOfSymmetry`,
  `MetricLieGroup.symmetrySubspace_map`, `MetricLieGroup.indexOfSymmetry_map_eq`
* `MetricLieGroup.indexOfSymmetry_eq_one`, `MetricLieGroup.rightInvariantSymmetrySubspace`,
  `MetricLieGroup.subindexOfSymmetry`, `MetricLieGroup.mem_rightInvariantSymmetrySubspace_iff_lie`
* `MetricLieGroup.isCompleteVectorField_of_isKillingField`,
  `MetricLieGroup.isCompleteVectorField_of_isKillingField_of_leftInvariant`
* `MetricLieGroup.IsSmoothOneParamIsom`, `MetricLieGroup.generatorOfOneParamIsom`,
  `MetricLieGroup.isKillingField_generatorOfOneParamIsom`,
  `MetricLieGroup.isSmoothOneParamIsom_flowRiemannianIsometryHom`
* `MetricLieGroup.indexOfSymmetry_euclideanSpace_fin_three`,
  `MetricLieGroup.subindexOfSymmetry_semidirectZero`,
  `MetricLieGroup.subindexOfSymmetry_semidirectSol`

## References

* C. Olmos, S. Reggiani, and H. Tamaru, Math. Z. 277 (2014), 611–628.
* S. Reggiani, J. Geom. Anal. 20 (2010), 608–621.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018).
* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace MetricLieGroup

/-! ### 1. Parallelism at a point and the index of symmetry -/

section ParallelAndSymmetry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A vector field `X` is **parallel at** `p : M` if `(∇_u X)_p = 0` for all `u : T_p M`. -/
def IsParallelAt (X : Π x : M, TangentSpace I x) (p : M) : Prop :=
  ∀ u : TangentSpace I p, leviCivitaConnection I M X p u = 0

variable {I}

theorem isParallelAt_def (X : Π x : M, TangentSpace I x) (p : M) :
    IsParallelAt I X p = ∀ u : TangentSpace I p, leviCivitaConnection I M X p u = 0 := (rfl)

@[simp]
theorem isParallelAt_iff (X : Π x : M, TangentSpace I x) (p : M) :
    IsParallelAt I X p ↔ ∀ u : TangentSpace I p, leviCivitaConnection I M X p u = 0 := Iff.rfl

/-- `IsParallelAt I X p` holds iff `leviCivitaConnection I M X p = 0`. -/
theorem isParallelAt_iff_eq_zero (X : Π x : M, TangentSpace I x) (p : M) :
    IsParallelAt I X p ↔ leviCivitaConnection I M X p = 0 :=
  ⟨fun h ↦ ContinuousLinearMap.ext h, fun h u ↦ by rw [h, zero_apply]⟩

/-- On a Hausdorff manifold, `X` is parallel at `p` iff `∇_Y X = 0` at `p` for every smooth
vector field `Y`. -/
theorem isParallelAt_iff_forall_vectorField [T2Space M]
    (X : Π x : M, TangentSpace I x) (p : M) :
    IsParallelAt I X p ↔ ∀ Y : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% Y) → leviCivitaConnection I M X p (Y p) = 0 := by
  refine ⟨fun h Y _ ↦ h (Y p), fun h u ↦ ?_⟩
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  exact h Y hY

variable (I) in
/-- The zero vector field is parallel at every point. -/
theorem isParallelAt_zero (p : M) : IsParallelAt I (0 : Π x : M, TangentSpace I x) p :=
  (isParallelAt_iff_eq_zero _ p).2 ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero)

/-- Sum of differentiable fields parallel at `p` is parallel at `p`. -/
theorem IsParallelAt.add {X Y : Π x : M, TangentSpace I x} {p : M} (hX : IsParallelAt I X p)
    (hY : IsParallelAt I Y p) (hXd : MDiffAt (T% X) p) (hYd : MDiffAt (T% Y) p) :
    IsParallelAt I (X + Y) p := (isParallelAt_iff_eq_zero _ p).2 <| by
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hXd hYd,
    (isParallelAt_iff_eq_zero X p).1 hX, (isParallelAt_iff_eq_zero Y p).1 hY, add_zero]

/-- Scalar multiple of a differentiable field parallel at `p` is parallel at `p`. -/
theorem IsParallelAt.smul {X : Π x : M, TangentSpace I x} {p : M} (hX : IsParallelAt I X p)
    (c : ℝ) (hXd : MDiffAt (T% X) p) : IsParallelAt I (c • X) p :=
  (isParallelAt_iff_eq_zero _ p).2 <| by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hXd,
      (isParallelAt_iff_eq_zero X p).1 hX, smul_zero]

/-- Negation of a differentiable field parallel at `p` is parallel at `p`. -/
theorem IsParallelAt.neg {X : Π x : M, TangentSpace I x} {p : M} (hX : IsParallelAt I X p)
    (hXd : MDiffAt (T% X) p) : IsParallelAt I (-X) p := (isParallelAt_iff_eq_zero _ p).2 <| by
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg hXd,
    (isParallelAt_iff_eq_zero X p).1 hX, neg_zero]

/-- Difference of differentiable fields parallel at `p` is parallel at `p`. -/
theorem IsParallelAt.sub {X Y : Π x : M, TangentSpace I x} {p : M} (hX : IsParallelAt I X p)
    (hY : IsParallelAt I Y p) (hXd : MDiffAt (T% X) p) (hYd : MDiffAt (T% Y) p) :
    IsParallelAt I (X - Y) p := (isParallelAt_iff_eq_zero _ p).2 <| by
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub hXd hYd,
    (isParallelAt_iff_eq_zero X p).1 hX, (isParallelAt_iff_eq_zero Y p).1 hY, sub_zero]

section Pullback

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Pulling back a field parallel at `f x` along a local Riemannian isometry preserves
parallelism at `x`. -/
theorem IsParallelAt.mpullback {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {Y : Π y : N, TangentSpace J y} {x : M} (hYd : MDiffAt (T% Y) (f x))
    (hY : IsParallelAt J Y (f x)) : IsParallelAt I (VectorField.mpullback I J f Y) x :=
  fun v ↦ hf.mfderiv_injective x <| by
    rw [hf.mfderiv_leviCivitaConnection_mpullback hYd v, hY (mfderiv I J f x v), map_zero]

/-- Pullback along a local Riemannian isometry detects parallelism at `f x`. -/
theorem isParallelAt_mpullback_iff {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {Y : Π y : N, TangentSpace J y} {x : M} (hYd : MDiffAt (T% Y) (f x)) :
    IsParallelAt I (VectorField.mpullback I J f Y) x ↔ IsParallelAt J Y (f x) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ h.mpullback hf hYd⟩
  obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x w
  rw [← hf.mfderiv_leviCivitaConnection_mpullback hYd v, h v, map_zero]

end Pullback

variable (I) in
/-- The **symmetry subspace** at `p : M`: values `X p` of Killing fields `X` parallel at `p`. -/
def symmetrySubspace (p : M) : Submodule ℝ (TangentSpace I p) where
  carrier := {v | ∃ X : Π x : M, TangentSpace I x,
    IsKillingField I X ∧ IsParallelAt I X p ∧ X p = v}
  zero_mem' := ⟨0, isKillingField_zero, isParallelAt_zero I p, rfl⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, hXp, rfl⟩ ⟨Y, hY, hYp, rfl⟩
    exact ⟨X + Y, hX.add hY, hXp.add hYp (hX.contMDiff.mdifferentiable (by simp) p)
      (hY.contMDiff.mdifferentiable (by simp) p), rfl⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, hXp, rfl⟩
    exact ⟨c • X, hX.const_smul c, hXp.smul c (hX.contMDiff.mdifferentiable (by simp) p), rfl⟩

@[simp]
theorem mem_symmetrySubspace_iff (p : M) (v : TangentSpace I p) :
    v ∈ symmetrySubspace I p ↔
      ∃ X : Π x : M, TangentSpace I x, IsKillingField I X ∧ IsParallelAt I X p ∧ X p = v :=
  Iff.rfl

variable (I) in
/-- The **index of symmetry** of `M` at `p`: the real dimension of `symmetrySubspace I p`. -/
def indexOfSymmetry (p : M) : ℕ := Module.finrank ℝ (symmetrySubspace I p)

theorem indexOfSymmetry_def (p : M) :
    indexOfSymmetry I p = Module.finrank ℝ (symmetrySubspace I p) := (rfl)

/-- The index of symmetry at `p` is at most the dimension of `TangentSpace I p`. -/
theorem indexOfSymmetry_le_finrank (p : M) :
    indexOfSymmetry I p ≤ Module.finrank ℝ (TangentSpace I p) :=
  Submodule.finrank_le (symmetrySubspace I p)

section IsometryInvariance

variable [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem mfderiv_mem_symmetrySubspace_of_mem (Φ : RiemannianIsometry I J M N) (p : M)
    {v : TangentSpace I p} (hv : v ∈ symmetrySubspace I p) :
    mfderiv I J Φ p v ∈ symmetrySubspace J (Φ p) := by
  obtain ⟨X, hX, hXp, rfl⟩ := (mem_symmetrySubspace_iff p v).1 hv
  have hXd : MDiffAt (T% X) (Φ.symm (Φ p)) := by
    rw [Φ.symm_apply_apply p]; exact hX.contMDiff.mdifferentiable (by simp) p
  have hXp' : IsParallelAt I X (Φ.symm (Φ p)) := by rw [Φ.symm_apply_apply p]; exact hXp
  refine (mem_symmetrySubspace_iff (Φ p) _).2 ⟨VectorField.mpullback J I Φ.symm X,
    Φ.symm.isLocalRiemannianIsometry.isKillingField_mpullback hX,
    hXp'.mpullback Φ.symm.isLocalRiemannianIsometry hXd, ?_⟩
  rw [Φ.symm.isLocalRiemannianIsometry.mpullback_apply_eq_iff, Φ.symm_apply_apply p,
    Φ.coe_symm, ← Φ.coe_toDiffeomorph]
  exact (Φ.toDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp) p (X p)).symm

private theorem mem_symmetrySubspace_of_mfderiv_mem (Φ : RiemannianIsometry I J M N) (p : M)
    {v : TangentSpace I p} (hv : mfderiv I J Φ p v ∈ symmetrySubspace J (Φ p)) :
    v ∈ symmetrySubspace I p := by
  obtain ⟨Y, hY, hYp, hYv⟩ := (mem_symmetrySubspace_iff (Φ p) _).1 hv
  refine (mem_symmetrySubspace_iff p v).2 ⟨VectorField.mpullback I J Φ Y,
    Φ.isLocalRiemannianIsometry.isKillingField_mpullback hY,
    hYp.mpullback Φ.isLocalRiemannianIsometry (hY.contMDiff.mdifferentiable (by simp) (Φ p)), ?_⟩
  rwa [Φ.isLocalRiemannianIsometry.mpullback_apply_eq_iff]

/-- The differential of a smooth Riemannian isometry preserves membership in `symmetrySubspace`. -/
theorem mfderiv_mem_symmetrySubspace_iff (Φ : RiemannianIsometry I J M N) (p : M)
    (v : TangentSpace I p) :
    mfderiv I J Φ p v ∈ symmetrySubspace J (Φ p) ↔ v ∈ symmetrySubspace I p :=
  ⟨mem_symmetrySubspace_of_mfderiv_mem Φ p, mfderiv_mem_symmetrySubspace_of_mem Φ p⟩

/-- A smooth Riemannian isometry maps `symmetrySubspace I p` onto `symmetrySubspace J (Φ p)`. -/
theorem symmetrySubspace_map (Φ : RiemannianIsometry I J M N) (p : M) :
    (symmetrySubspace I p).map (mfderiv I J Φ p).toLinearMap = symmetrySubspace J (Φ p) := by
  ext w; rw [Submodule.mem_map]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (mfderiv_mem_symmetrySubspace_iff Φ p v).2 hv, fun hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective p w
  exact ⟨v, (mfderiv_mem_symmetrySubspace_iff Φ p v).1 hw, rfl⟩

/-- Smooth Riemannian isometries preserve the index of symmetry. -/
theorem indexOfSymmetry_map_eq (Φ : RiemannianIsometry I J M N) (p : M) :
    indexOfSymmetry J (Φ p) = indexOfSymmetry I p := by
  rw [indexOfSymmetry_def, indexOfSymmetry_def, ← symmetrySubspace_map Φ p]
  exact (Submodule.equivMapOfInjective (mfderiv I J Φ p).toLinearMap
    (Φ.isLocalRiemannianIsometry.mfderiv_injective p) (symmetrySubspace I p)).finrank_eq.symm

end IsometryInvariance

end ParallelAndSymmetry

/-! ### 2. Left-invariant metric Lie groups and the subindex of symmetry -/

section IsoHelpers

private theorem map_one_of_isMulHom {G G' : Type*} [Group G] [Group G'] (Φ : G → G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) : Φ 1 = 1 :=
  mul_left_cancel (a := Φ 1) <| by have h := hmul 1 1; rw [mul_one] at h; rw [← h, mul_one]

private def castTangent {F H' G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] (J : ModelWithCorners ℝ F H') [TopologicalSpace G'] [ChartedSpace H' G']
    [RiemannianBundle (fun y : G' ↦ TangentSpace J y)] {y z : G'} (h : y = z) :
    TangentSpace J y ≃ₗᵢ[ℝ] TangentSpace J z := by subst h; exact LinearIsometryEquiv.refl ℝ _

private theorem tangentSpaceCastModel_mfderiv_comp_of_eq {E H G F H' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace G']
    [ChartedSpace H' G'] {f : G → G'} {k : G → G} {x y : G} (hy : k x = y)
    (hf : MDifferentiableAt I J f y) (hk : MDifferentiableAt I I k x) (v : TangentSpace I x) :
    tangentSpaceCastModel J (f y) (mfderiv I J f y (mfderiv I I k x v)) =
      tangentSpaceCastModel J (f (k x)) (mfderiv I J (fun t ↦ f (k t)) x v) := by
  subst hy; exact congrArg (tangentSpaceCastModel J (f (k x))) (mfderiv_comp_apply x hf hk v).symm

end IsoHelpers

section LeftInvariantLieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]

variable (I G) in
/-- The **right-invariant symmetry subspace** of `G`: vectors `v ∈ T_1 G` whose right-invariant
field `mulRightInvariantVectorField v` is parallel at `1`. -/
def rightInvariantSymmetrySubspace : Submodule ℝ (TangentSpace I (1 : G)) where
  carrier := {v | IsParallelAt I (mulRightInvariantVectorField v) (1 : G)}
  zero_mem' := by
    have h0 : mulRightInvariantVectorField (0 : GroupLieAlgebra I G) = 0 := by
      simpa only [zero_smul] using mulRightInvariantVectorField_smul (I := I) (G := G) (0 : ℝ) 0
    simpa only [mem_ofPred_eq, h0] using isParallelAt_zero I (1 : G)
  add_mem' := fun {v w} hv hw ↦ by
    simpa only [mem_ofPred_eq, mulRightInvariantVectorField_add v w] using
      hv.add hw ((contMDiff_mulRightInvariantVectorField_infty v).mdifferentiable (by simp) 1)
        ((contMDiff_mulRightInvariantVectorField_infty w).mdifferentiable (by simp) 1)
  smul_mem' := fun c {v} hv ↦ by
    simpa only [mem_ofPred_eq, mulRightInvariantVectorField_smul c v] using
      hv.smul c ((contMDiff_mulRightInvariantVectorField_infty v).mdifferentiable (by simp) 1)

@[simp]
theorem mem_rightInvariantSymmetrySubspace_iff (v : TangentSpace I (1 : G)) :
    v ∈ rightInvariantSymmetrySubspace I G ↔
      IsParallelAt I (mulRightInvariantVectorField v) (1 : G) := Iff.rfl

variable (I G) in
/-- The **subindex of symmetry** of `G`: `finrank ℝ (rightInvariantSymmetrySubspace I G)`. -/
def subindexOfSymmetry : ℕ := Module.finrank ℝ (rightInvariantSymmetrySubspace I G)

theorem subindexOfSymmetry_def :
    subindexOfSymmetry I G = Module.finrank ℝ (rightInvariantSymmetrySubspace I G) := (rfl)

variable (I G) in
/-- The subindex of symmetry is at most the dimension of the Lie group. -/
theorem subindexOfSymmetry_le_finrank :
    subindexOfSymmetry I G ≤ Module.finrank ℝ (TangentSpace I (1 : G)) :=
  Submodule.finrank_le (rightInvariantSymmetrySubspace I G)

/-- At `1`, `(∇_u X_v^R)_1 = (∇_v X_u^L)_1`, since `[X_u^L, X_v^R] = 0` and `∇` is torsion-free.
-/
theorem leviCivitaConnection_mulRightInvariantVectorField_one (u v : TangentSpace I (1 : G)) :
    leviCivitaConnection I G (mulRightInvariantVectorField v) 1 u =
      leviCivitaConnection I G (mulInvariantVectorField u) 1 v := by
  have htor := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection I G)).mp
    (torsion_leviCivitaConnection_eq_zero (M := G) I)
    (mdifferentiableAt_mulInvariantVectorField u)
    ((contMDiff_mulRightInvariantVectorField_infty v).mdifferentiable (by simp) 1)
  have hcomm :
      mlieBracket I (mulInvariantVectorField u) (mulRightInvariantVectorField v) 1 = 0 := by
    rw [TauCeti.Lie.mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField u v,
      Pi.zero_apply]
  rw [hcomm, sub_eq_zero] at htor
  simpa only [mulInvariantVectorField_one, mulRightInvariantVectorField_one] using htor

section WithLeftInvariant

variable (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
  inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c)
include hL

/-- **Lie-algebraic criterion for right-invariant parallelism.** On a left-invariant metric Lie
group, `v ∈ rightInvariantSymmetrySubspace I G` iff
`⟪⁅v, u⁆, w⟫ - ⟪⁅u, w⁆, v⟫ + ⟪⁅w, v⁆, u⟫ = 0` for all `u, w ∈ T_1 G`. -/
theorem mem_rightInvariantSymmetrySubspace_iff_lie (v : TangentSpace I (1 : G)) :
    v ∈ rightInvariantSymmetrySubspace I G ↔
      ∀ u w : TangentSpace I (1 : G),
        inner ℝ ⁅v, u⁆ w - inner ℝ ⁅u, w⁆ v + inner ℝ ⁅w, v⁆ u = 0 := by
  rw [mem_rightInvariantSymmetrySubspace_iff, isParallelAt_iff]
  have hcov := isLeviCivitaConnection_leviCivitaConnection (M := G) I
  refine ⟨fun hv u w ↦ ?_, fun hlie u ↦ ext_inner_right ℝ fun w ↦ ?_⟩
  · have h1 := congrArg (fun z ↦ inner ℝ z w)
      ((leviCivitaConnection_mulRightInvariantVectorField_one u v).symm.trans (hv u))
    rw [inner_zero_left] at h1
    have hk := hcov.inner_apply_mulInvariantVectorField hL v u w 1
    simp only [mulInvariantVectorField_one] at hk; linarith
  · rw [leviCivitaConnection_mulRightInvariantVectorField_one u v, inner_zero_left]
    have hk := hcov.inner_apply_mulInvariantVectorField hL v u w 1
    simp only [mulInvariantVectorField_one] at hk; linarith [hlie u w]

/-- On an abelian Lie group with a left-invariant metric, `rightInvariantSymmetrySubspace = ⊤`. -/
theorem rightInvariantSymmetrySubspace_eq_top_of_isLieAbelian
    [IsLieAbelian (TangentSpace I (1 : G))] : rightInvariantSymmetrySubspace I G = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [mem_rightInvariantSymmetrySubspace_iff_lie hL]; intro u w; simp [trivial_lie_zero]

/-- On an abelian Lie group with a left-invariant metric, the subindex equals the dimension. -/
theorem subindexOfSymmetry_eq_finrank_of_isLieAbelian [IsLieAbelian (TangentSpace I (1 : G))] :
    subindexOfSymmetry I G = Module.finrank ℝ (TangentSpace I (1 : G)) := by
  rw [subindexOfSymmetry_def, rightInvariantSymmetrySubspace_eq_top_of_isLieAbelian hL,
    finrank_top]

/-- For an `ad`-invariant left-invariant metric, `rightInvariantSymmetrySubspace` equals the
center of the tangent Lie algebra. -/
theorem rightInvariantSymmetrySubspace_eq_center_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    rightInvariantSymmetrySubspace I G =
      (LieAlgebra.center ℝ (TangentSpace I (1 : G))).toSubmodule := by
  ext v; rw [mem_rightInvariantSymmetrySubspace_iff_lie hL, LieSubmodule.mem_toSubmodule,
    LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hv u ↦ ext_inner_right ℝ fun w ↦ ?_, fun hv u w ↦ ?_⟩
  · have h1 := had.apply_lie_cyclic ⟨fun x y ↦ real_inner_comm y x⟩ u w v
    have h2 := had.apply_lie_cyclic ⟨fun x y ↦ real_inner_comm y x⟩ w v u
    simp only [innerₗ_apply_apply] at h1 h2
    have hl := hv u w; rw [inner_zero_left, ← lie_skew u v]; rw [h1, h2] at hl
    have hvu : inner ℝ ⁅v, u⁆ w = 0 := by linarith
    rw [inner_neg_left, hvu, neg_zero]
  · have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, hv u, neg_zero]
    have hwv : ⁅w, v⁆ = 0 := hv w
    have hcyc := had.apply_lie_cyclic ⟨fun x y ↦ real_inner_comm y x⟩ u w v
    simp only [innerₗ_apply_apply, hwv, inner_zero_left] at hcyc
    rw [hvu, hwv, ← hcyc]; simp

section LeftInvariantT2

variable [T2Space G]

/-- On a left-invariant metric Lie group, `indexOfSymmetry` is constant and equals `i_s(G, 1)`. -/
theorem indexOfSymmetry_eq_one (g : G) : indexOfSymmetry I g = indexOfSymmetry I (1 : G) := by
  simpa only [TauCeti.mulLeftIsom_apply, mul_one] using
    indexOfSymmetry_map_eq (TauCeti.mulLeftIsom hL g) (1 : G)

/-- For a left-invariant metric on `G`,
`rightInvariantSymmetrySubspace I G ≤ symmetrySubspace I (1 : G)`. -/
theorem rightInvariantSymmetrySubspace_le_symmetrySubspace :
    rightInvariantSymmetrySubspace I G ≤ symmetrySubspace I (1 : G) := fun v hv ↦
  (mem_symmetrySubspace_iff 1 v).2 ⟨mulRightInvariantVectorField v,
    isKillingField_mulRightInvariantVectorField hL v, hv, mulRightInvariantVectorField_one v⟩

/-- For a left-invariant metric on `G`, `subindexOfSymmetry I G ≤ indexOfSymmetry I (1 : G)`. -/
theorem subindexOfSymmetry_le_indexOfSymmetry :
    subindexOfSymmetry I G ≤ indexOfSymmetry I (1 : G) :=
  Submodule.finrank_mono (rightInvariantSymmetrySubspace_le_symmetrySubspace hL)

/-- If every Killing field vanishing at `1` is parallel at `1`, then `symmetrySubspace I 1` equals
`rightInvariantSymmetrySubspace I G`. -/
theorem symmetrySubspace_eq_rightInvariant_of_vanishing_parallel
    (hvan : ∀ X : Π x : G, TangentSpace I x,
      IsKillingField I X → X 1 = 0 → IsParallelAt I X 1) :
    symmetrySubspace I (1 : G) = rightInvariantSymmetrySubspace I G := by
  refine le_antisymm ?_ (rightInvariantSymmetrySubspace_le_symmetrySubspace hL)
  intro v hv; obtain ⟨X, hX, hXp, rfl⟩ := (mem_symmetrySubspace_iff 1 v).1 hv
  let R := mulRightInvariantVectorField (X 1)
  have hR : IsKillingField I R := isKillingField_mulRightInvariantVectorField hL (X 1)
  have hY : IsKillingField I (X - R) := by
    simpa only [sub_eq_add_neg, ← neg_one_smul ℝ R] using hX.add (hR.const_smul (-1))
  have hYp : IsParallelAt I (X - R) 1 :=
    hvan (X - R) hY (by simp [R, mulRightInvariantVectorField_one])
  have hReq : R = X - (X - R) := by ext g; simp
  rw [mem_rightInvariantSymmetrySubspace_iff]; change IsParallelAt I R 1; rw [hReq]
  exact hXp.sub hYp (hX.contMDiff.mdifferentiable (by simp) 1)
    (hY.contMDiff.mdifferentiable (by simp) 1)

/-- Under the hypothesis of `symmetrySubspace_eq_rightInvariant_of_vanishing_parallel`, the subindex
equals the index of symmetry at `1`. -/
theorem subindexOfSymmetry_eq_indexOfSymmetry_of_vanishing_parallel
    (hvan : ∀ X : Π x : G, TangentSpace I x,
      IsKillingField I X → X 1 = 0 → IsParallelAt I X 1) :
    subindexOfSymmetry I G = indexOfSymmetry I (1 : G) := by
  rw [subindexOfSymmetry_def, indexOfSymmetry_def,
    symmetrySubspace_eq_rightInvariant_of_vanishing_parallel hL hvan]

end LeftInvariantT2

end WithLeftInvariant

section LieGroupIso

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup J ∞ G']
  [RiemannianBundle (fun y : G' ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : G' ↦ TangentSpace J y)]

/-- The differential at `1` of a smooth Riemannian Lie group isomorphism
`Φ : RiemannianIsometry I J G G'`, transported along `Φ 1 = 1` as `T_1 G ≃ₗᵢ[ℝ] T_1 G'`. -/
def lieIsoTangentEquiv (Φ : RiemannianIsometry I J G G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) :
    TangentSpace I (1 : G) ≃ₗᵢ[ℝ] TangentSpace J (1 : G') :=
  ((LinearEquiv.ofBijective (mfderiv I J Φ 1).toLinearMap
    ⟨Φ.isLocalRiemannianIsometry.mfderiv_injective 1,
      Φ.isLocalRiemannianIsometry.mfderiv_surjective 1⟩).isometryOfInner
    (Φ.inner_mfderiv 1)).trans (castTangent J (map_one_of_isMulHom Φ hmul))

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : G' ↦ TangentSpace J y)] in
private theorem mpullback_mulRightInvariantVectorField_eq (Φ : RiemannianIsometry I J G G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) (v : TangentSpace I (1 : G)) :
    VectorField.mpullback I J Φ (mulRightInvariantVectorField (lieIsoTangentEquiv Φ hmul v)) =
      mulRightInvariantVectorField v := by
  have h1 : Φ 1 = 1 := map_one_of_isMulHom Φ hmul
  have heqv : lieIsoTangentEquiv Φ hmul v = castTangent J h1 (mfderiv I J Φ 1 v) := rfl
  have hcast_mr : ∀ {a b : G'} (hab : a = b) (c : G') (u : TangentSpace J a),
      castTangent J (congrArg (· * c) hab) (mfderiv J J (· * c) a u) =
        mfderiv J J (· * c) b (castTangent J hab u) := by rintro a b rfl c u; rfl
  have hcast : ∀ {a b : G'} (hab : a = b) (u : TangentSpace J a),
      tangentSpaceCastModel J b (castTangent J hab u) = tangentSpaceCastModel J a u := by
    rintro a b rfl u; rfl
  ext g; apply Φ.isLocalRiemannianIsometry.mfderiv_injective g
  rw [Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback, mulRightInvariantVectorField_apply,
    mulRightInvariantVectorField_apply, heqv, ← hcast_mr h1 (Φ g)]
  apply (tangentSpaceCastModel J (Φ g)).injective
  have hL : MDifferentiableAt J J (fun y : G' ↦ y * Φ g) (Φ 1) :=
    (contMDiff_mul_right (n := ∞) (a := Φ g)).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt I I (fun x : G ↦ x * g) 1 :=
    (contMDiff_mul_right (n := ∞) (a := g)).mdifferentiableAt (by simp)
  have hcomp1 : tangentSpaceCastModel J (Φ 1 * Φ g)
      (mfderiv J J (fun y : G' ↦ y * Φ g) (Φ 1) (mfderiv I J Φ 1 v)) =
      tangentSpaceCastModel J (Φ 1 * Φ g) (mfderiv I J (fun x : G ↦ Φ x * Φ g) 1 v) := by
    rw [← mfderiv_comp_apply 1 hL (Φ.mdifferentiableAt 1) v]; rfl
  have hcomp2 : tangentSpaceCastModel J (Φ g) (mfderiv I J Φ g (mfderiv I I (· * g) 1 v)) =
      tangentSpaceCastModel J (Φ (1 * g)) (mfderiv I J (fun x : G ↦ Φ (x * g)) 1 v) :=
    tangentSpaceCastModel_mfderiv_comp_of_eq (f := ⇑Φ) (k := fun x : G ↦ x * g) (one_mul g)
      (Φ.mdifferentiableAt g) hR v
  have hfn : ∀ (F₁ F₂ : G → G'), F₁ = F₂ → tangentSpaceCastModel J (F₁ 1)
      (mfderiv I J F₁ 1 v) = tangentSpaceCastModel J (F₂ 1) (mfderiv I J F₂ 1 v) := by
    rintro F₁ _ rfl; rfl
  change tangentSpaceCastModel J (1 * Φ g)
      (castTangent J (congrArg (· * Φ g) h1) (mfderiv J J (· * Φ g) (Φ 1) (mfderiv I J Φ 1 v))) =
    tangentSpaceCastModel J (Φ g) (mfderiv I J Φ g (mfderiv I I (· * g) 1 v))
  rw [hcast (congrArg (· * Φ g) h1), hcomp1, hcomp2]
  exact (hfn (fun x ↦ Φ (x * g)) (fun x ↦ Φ x * Φ g) (funext fun x ↦ hmul x g)).symm

/-- A smooth Riemannian Lie group isomorphism preserves `rightInvariantSymmetrySubspace`. -/
theorem mfderiv_mem_rightInvariantSymmetrySubspace_iff (Φ : RiemannianIsometry I J G G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) (v : TangentSpace I (1 : G)) :
    lieIsoTangentEquiv Φ hmul v ∈ rightInvariantSymmetrySubspace J G' ↔
      v ∈ rightInvariantSymmetrySubspace I G := by
  have h1 : Φ 1 = 1 := map_one_of_isMulHom Φ hmul
  rw [mem_rightInvariantSymmetrySubspace_iff, mem_rightInvariantSymmetrySubspace_iff]
  have hdiff : MDiffAt (T% (mulRightInvariantVectorField (I := J) (G := G')
      (lieIsoTangentEquiv Φ hmul v))) (Φ 1) :=
    (contMDiff_mulRightInvariantVectorField_infty _).mdifferentiable (by simp) (Φ 1)
  have hpb := isParallelAt_mpullback_iff (Φ.isLocalRiemannianIsometry) hdiff
  rw [mpullback_mulRightInvariantVectorField_eq Φ hmul v, h1] at hpb; exact hpb.symm

/-- A smooth Riemannian Lie group isomorphism maps `rightInvariantSymmetrySubspace I G` onto
`rightInvariantSymmetrySubspace J G'`. -/
theorem rightInvariantSymmetrySubspace_map (Φ : RiemannianIsometry I J G G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) :
    (rightInvariantSymmetrySubspace I G).map (lieIsoTangentEquiv Φ hmul).toLinearMap =
      rightInvariantSymmetrySubspace J G' := by
  ext w; rw [Submodule.mem_map]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (mfderiv_mem_rightInvariantSymmetrySubspace_iff Φ hmul v).2 hv,
    fun hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (lieIsoTangentEquiv Φ hmul).surjective w
  exact ⟨v, (mfderiv_mem_rightInvariantSymmetrySubspace_iff Φ hmul v).1 hw, rfl⟩

/-- Smooth Riemannian Lie group isomorphisms preserve the subindex of symmetry. -/
theorem subindexOfSymmetry_map_eq (Φ : RiemannianIsometry I J G G')
    (hmul : ∀ x y : G, Φ (x * y) = Φ x * Φ y) :
    subindexOfSymmetry J G' = subindexOfSymmetry I G := by
  rw [subindexOfSymmetry_def, subindexOfSymmetry_def, ← rightInvariantSymmetrySubspace_map Φ hmul]
  exact (Submodule.equivMapOfInjective (lieIsoTangentEquiv Φ hmul).toLinearMap
    (lieIsoTangentEquiv Φ hmul).injective (rightInvariantSymmetrySubspace I G)).finrank_eq.symm

end LieGroupIso

end LeftInvariantLieGroup

/-! ### 3. Completeness of Killing fields and smooth one-parameter subgroups of isometries -/

section CompletenessAndFlows

section CompleteKilling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- On a complete Riemannian manifold, every Killing vector field is complete. -/
theorem isCompleteVectorField_of_isKillingField
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {X : Π x : M, TangentSpace I x} (hX : IsKillingField I X) : IsCompleteVectorField X := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]; intro x
  have hX1 : CMDiff 1 (T% X) := hX.contMDiff.of_le (by simp)
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval X x :=
    zero_mem_maximalIntegralCurveInterval hX1.contMDiffAt
  have hproper : ProperSpace M :=
    ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) x).out 3 2).mp ‹CompleteSpace M›
  let γ : ℝ → M := maximalIntegralCurve X x
  let J : Set ℝ := maximalIntegralCurveInterval X x
  have hγ : IsMIntegralCurveOn γ X J := isMIntegralCurveOn_maximalIntegralCurve hX1
  have hγ_eq : (fun s ↦ flowOf X s x) = γ := funext fun s ↦ flowOf_apply X s x
  have hcont_vel : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ) I 1 γ t := fun t ht ↦ by
    have h := contMDiffAt_flowOf_comp (n := (1 : ℕ∞)) le_rfl hX1
      contMDiffAt_id contMDiffAt_const (mem_flowDomain.mpr ht)
    change ContMDiffAt 𝓘(ℝ) I 1 (fun y ↦ flowOf X y x) t at h; rwa [hγ_eq] at h
  have hspeed : ∀ t ∈ J, ‖curveVelocity I γ t‖ ≤ (‖X x‖₊ : ℝ) := fun t ht ↦ by
    have hvel : curveVelocity I γ t = X (γ t) := by
      rw [← hγ_eq]; exact curveVelocity_flowOf hX1 (mem_flowDomain.mpr ht)
    rw [hvel, hX.norm_eq_of_isMIntegralCurveOn hγ
      isPreconnected_maximalIntegralCurveInterval ht h0,
      show γ 0 = x from maximalIntegralCurve_zero, coe_nnNorm]
  have hdist : ∀ t ∈ J, dist (γ t) x ≤ ‖X x‖ * |t| := fun t ht ↦ by
    have hed := IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      (K := ‖X x‖₊) ordConnected_maximalIntegralCurveInterval hcont_vel hspeed ht h0
    rw [edist_dist, edist_dist, show γ 0 = x from maximalIntegralCurve_zero, Real.dist_eq,
      sub_zero, ENNReal.coe_nnreal_eq, coe_nnNorm, ← ENNReal.ofReal_mul (norm_nonneg _)] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (abs_nonneg _))).mp hed
  have hball : ∀ a b : ℝ, a < b → Ioo a b ⊆ J → ∀ t ∈ Ioo a b,
      γ t ∈ Metric.closedBall x (‖X x‖ * (|a| + |b|) + 1) := fun a b _ hsub t ht ↦ by
    have htab : |t| ≤ |a| + |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, abs_nonneg b, ht.1],
        by linarith [le_abs_self b, abs_nonneg a, ht.2]⟩
    exact Metric.mem_closedBall.2 (calc dist (γ t) x ≤ ‖X x‖ * |t| := hdist t (hsub ht)
      _ ≤ ‖X x‖ * (|a| + |b|) := mul_le_mul_of_nonneg_left htab (norm_nonneg _)
      _ ≤ ‖X x‖ * (|a| + |b|) + 1 := by linarith)
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    have hnot := eventually_notMem_nhdsLT_maximalIntegralCurve hX1 hlub
      (isCompact_closedBall x (‖X x‖ * (|a| + |sSup J|) + 1))
    have hmem : ∀ᶠ t in nhdsWithin (sSup J) (Set.Iio (sSup J)),
        maximalIntegralCurve X x t ∈ Metric.closedBall x (‖X x‖ * (|a| + |sSup J|) + 1) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (ha.trans hb0)) fun t ht ↦
        hball a (sSup J) (ha.trans hb0) hsub t ht
    exact (hnot.and hmem).exists.elim fun _ h ↦ h.1 h.2
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    have hnot := eventually_notMem_nhdsGT_maximalIntegralCurve hX1 hglb
      (isCompact_closedBall x (‖X x‖ * (|sInf J| + |b|) + 1))
    have hmem : ∀ᶠ t in nhdsWithin (sInf J) (Set.Ioi (sInf J)),
        maximalIntegralCurve X x t ∈ Metric.closedBall x (‖X x‖ * (|sInf J| + |b|) + 1) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (ha0.trans hb)) fun t ht ↦
        hball (sInf J) b (ha0.trans hb) hsub t ht
    exact (hnot.and hmem).exists.elim fun _ h ↦ h.1 h.2
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low

/-- On a connected Lie group with a left-invariant metric, every Killing field is complete. -/
theorem isCompleteVectorField_of_isKillingField_of_leftInvariant
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [PreconnectedSpace G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c)
    {X : Π x : G, TangentSpace I x} (hX : IsKillingField I X) : IsCompleteVectorField X := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : G ↦ TangentSpace I x)
  let : MetricSpace G := TauCeti.MetricSpace.ofRiemannianMetric I G
  have : CompleteSpace G := TauCeti.completeSpace_of_inner_mulInvariantVectorField hL
  exact isCompleteVectorField_of_isKillingField hX

end CompleteKilling

section OneParamIsom

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A one-parameter subgroup `ψ : ℝ →+ Additive (Isom I M)` is **smooth** if
`(t, x) ↦ (ψ t).toMul x` is `C^∞` on `ℝ × M`. -/
def IsSmoothOneParamIsom (ψ : ℝ →+ Additive (Isom I M)) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (ψ p.1).toMul p.2)

theorem isSmoothOneParamIsom_def (ψ : ℝ →+ Additive (Isom I M)) :
    IsSmoothOneParamIsom I ψ =
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (ψ p.1).toMul p.2) := (rfl)

@[simp]
theorem isSmoothOneParamIsom_iff (ψ : ℝ →+ Additive (Isom I M)) :
    IsSmoothOneParamIsom I ψ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (ψ p.1).toMul p.2) := Iff.rfl

/-- The **infinitesimal generator** of `ψ : ℝ →+ Additive (Isom I M)`:
`x ↦ d/dt|_{t=0} ((ψ t).toMul x)`. -/
def generatorOfOneParamIsom (ψ : ℝ →+ Additive (Isom I M)) (x : M) : TangentSpace I x :=
  curveVelocity I (fun t ↦ (ψ t).toMul x) 0

theorem generatorOfOneParamIsom_def (ψ : ℝ →+ Additive (Isom I M)) :
    generatorOfOneParamIsom I ψ = fun x ↦ curveVelocity I (fun t ↦ (ψ t).toMul x) 0 := (rfl)

@[simp]
theorem generatorOfOneParamIsom_apply (ψ : ℝ →+ Additive (Isom I M)) (x : M) :
    generatorOfOneParamIsom I ψ x = curveVelocity I (fun t ↦ (ψ t).toMul x) 0 := (rfl)

/-- If a one-parameter subgroup of isometries fixes `p`, its generator vanishes at `p`. -/
theorem generatorOfOneParamIsom_apply_eq_zero_of_fix (ψ : ℝ →+ Additive (Isom I M)) {p : M}
    (hfix : ∀ t : ℝ, (ψ t).toMul p = p) : generatorOfOneParamIsom I ψ p = 0 := by
  have hconst : (fun t : ℝ ↦ (ψ t).toMul p) = fun _ ↦ p := funext hfix
  have h0 : ∀ f : ℝ → M, f = (fun _ ↦ p) → curveVelocity I f 0 = 0 := by
    rintro f rfl; simp only [curveVelocity_apply, mfderiv_const]; exact zero_apply 1
  exact h0 _ hconst

variable {I} [IsManifold I ∞ M]

/-- The infinitesimal generator of a smooth one-parameter subgroup of isometries is `C^∞`. -/
theorem contMDiff_generatorOfOneParamIsom {ψ : ℝ →+ Additive (Isom I M)}
    (hψ : IsSmoothOneParamIsom I ψ) : CMDiff ∞ (T% (generatorOfOneParamIsom I ψ)) := by
  let Γ : ℝ × M → M := fun p ↦ (ψ p.1).toMul p.2
  have hΓ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞ fun q ↦
      TotalSpace.mk' E (Γ q) (mfderiv (𝓘(ℝ, ℝ).prod I) I Γ q ((1 : ℝ), (0 : E))) :=
    contMDiff_mfderiv_apply_one_zero hψ (by simp)
  refine (hΓ.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).congr fun x ↦ ?_
  have h0x : Γ ((0 : ℝ), x) = x := by
    simp only [Γ, map_zero, toMul_zero, RiemannianIsometry.one_apply]
  have hp : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod I) (fun t : ℝ ↦ (t, x)) (0 : ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace I x)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const x (0 : ℝ))
  have hvel : generatorOfOneParamIsom I ψ x =
      mfderiv (𝓘(ℝ, ℝ).prod I) I Γ ((0 : ℝ), x) ((1 : ℝ), (0 : E)) := by
    rw [generatorOfOneParamIsom_apply, curveVelocity_apply,
      show (fun t : ℝ ↦ (ψ t).toMul x) = Γ ∘ fun t : ℝ ↦ (t, x) from rfl,
      mfderiv_comp_apply (0 : ℝ) (hψ.mdifferentiable (by simp) ((0 : ℝ), x))
        hp.mdifferentiableAt (1 : ℝ), hp.mfderiv]; rfl
  exact TotalSpace.ext h0x.symm (by dsimp only [Function.comp_def, id_eq]; exact heq_of_eq hvel)

/-- The flow of `generatorOfOneParamIsom I ψ` coincides with `ψ`. -/
theorem flowOf_generatorOfOneParamIsom [I.Boundaryless] [T2Space M]
    {ψ : ℝ →+ Additive (Isom I M)} (hψ : IsSmoothOneParamIsom I ψ) (t : ℝ) (x : M) :
    flowOf (generatorOfOneParamIsom I ψ) t x = (ψ t).toMul x := by
  let X := generatorOfOneParamIsom I ψ
  have hX1 : CMDiff 1 (T% X) := (contMDiff_generatorOfOneParamIsom hψ).of_le (by simp)
  have hcurve : IsMIntegralCurve (fun s : ℝ ↦ (ψ s).toMul x) X := fun s ↦ by
    have hshift : (fun r : ℝ ↦ (ψ (s + r)).toMul x) =
        fun r : ℝ ↦ (ψ r).toMul ((ψ s).toMul x) := funext fun r ↦ by
      rw [add_comm s r, map_add, toMul_add, RiemannianIsometry.mul_apply]
    have hdiff_s : MDifferentiableAt 𝓘(ℝ) I (fun r : ℝ ↦ (ψ r).toMul x) s :=
      (hψ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) s
    have hvel : curveVelocity I (fun r : ℝ ↦ (ψ r).toMul x) s = X ((ψ s).toMul x) := by
      have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ s + r) (0 : ℝ)
          (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id (0 : ℝ)).const_add s).hasMFDerivAt
      have hdiff_s0 : MDifferentiableAt 𝓘(ℝ) I (fun r ↦ (ψ r).toMul x) (s + 0) := by
        simpa only [add_zero] using hdiff_s
      have hcomp := hdiff_s0.hasMFDerivAt.comp 0 hadd
      have hstep : ∀ {a b : ℝ}, a = b → curveVelocity I (fun r ↦ (ψ r).toMul x) a =
          curveVelocity I (fun r ↦ (ψ r).toMul x) b := by rintro a b rfl; rfl
      have hm := congrArg
        (fun L : ℝ →L[ℝ] TangentSpace I ((ψ (s + 0)).toMul x) ↦ L (1 : ℝ)) hcomp.mfderiv
      change (mfderiv 𝓘(ℝ) I ((fun r ↦ (ψ r).toMul x) ∘ (s + ·)) 0) (1 : ℝ) =
        (mfderiv 𝓘(ℝ) I (fun r ↦ (ψ r).toMul x) (s + 0)) (1 : ℝ) at hm
      rw [← curveVelocity_apply (I := I) (γ := (fun r ↦ (ψ r).toMul x) ∘ (s + ·)) (t := 0),
        ← curveVelocity_apply (I := I) (γ := fun r ↦ (ψ r).toMul x) (t := s + 0),
        hstep (show s + (0 : ℝ) = s by simp)] at hm
      have hshift' : ((fun r : ℝ ↦ (ψ r).toMul x) ∘ (s + ·)) =
          fun r : ℝ ↦ (ψ r).toMul ((ψ s).toMul x) := hshift
      exact hm.symm.trans (by rw [hshift']; rfl)
    rw [← hvel]; exact hasMFDerivAt_curveVelocity hdiff_s
  have h0 : (ψ (0 : ℝ)).toMul x = x := by simp
  simpa only [h0] using flowOf_eq_of_isMIntegralCurve hX1 hcurve t

variable [FiniteDimensional ℝ E]

/-- The infinitesimal generator of a smooth one-parameter subgroup of isometries is Killing. -/
theorem isKillingField_generatorOfOneParamIsom [I.Boundaryless] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ψ : ℝ →+ Additive (Isom I M)} (hψ : IsSmoothOneParamIsom I ψ) :
    IsKillingField I (generatorOfOneParamIsom I ψ) := by
  refine isKillingField_of_eventually_norm_mfderiv_flowOf
    (contMDiff_generatorOfOneParamIsom hψ) fun x u ↦ Eventually.of_forall fun t ↦ ?_
  rw [show flowOf (generatorOfOneParamIsom I ψ) t = ⇑(ψ t).toMul from
    funext (flowOf_generatorOfOneParamIsom hψ t), (ψ t).toMul.norm_mfderiv]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The flow of a complete Killing field gives a smooth one-parameter subgroup of isometries. -/
theorem isSmoothOneParamIsom_flowRiemannianIsometryHom [I.Boundaryless] [T2Space M]
    {X : Π x : M, TangentSpace I x} (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) :
    IsSmoothOneParamIsom I (hX.flowRiemannianIsometryHom hcomplete) := by
  rw [isSmoothOneParamIsom_iff, show (fun p : ℝ × M ↦
      ((hX.flowRiemannianIsometryHom hcomplete p.1).toMul) p.2) = fun p : ℝ × M ↦ flowOf X p.1 p.2
      from funext fun p ↦ by simp [IsKillingField.toMul_flowRiemannianIsometryHom,
        IsKillingField.flowRiemannianIsometry_apply], ← contMDiffOn_univ,
    ← hcomplete.flowDomain_eq_univ]
  exact contMDiffOn_flowOf (n := (⊤ : ℕ∞)) (by simp) hX.contMDiff

/-- The infinitesimal generator of `hX.flowRiemannianIsometryHom hcomplete` is `X`. -/
theorem generatorOfOneParamIsom_flowRiemannianIsometryHom [I.Boundaryless] [T2Space M]
    {X : Π x : M, TangentSpace I x} (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) :
    generatorOfOneParamIsom I (hX.flowRiemannianIsometryHom hcomplete) = X := by
  ext x
  rw [generatorOfOneParamIsom_apply, show (fun t : ℝ ↦
      ((hX.flowRiemannianIsometryHom hcomplete t).toMul) x) = fun t : ℝ ↦ flowOf X t x from
      funext fun t ↦ by simp [IsKillingField.toMul_flowRiemannianIsometryHom,
        IsKillingField.flowRiemannianIsometry_apply],
    curveVelocity_flowOf (hX.contMDiff.of_le (by simp)) (hcomplete.mem_flowDomain 0 x),
    flowOf_zero]

/-- If a complete Killing field vanishes at `p`, its flow fixes `p` for all time. -/
theorem flowRiemannianIsometry_apply_eq_self_of_apply_eq_zero [I.Boundaryless] [T2Space M]
    {X : Π x : M, TangentSpace I x} (hX : IsKillingField I X)
    (hcomplete : IsCompleteVectorField X) {p : M} (hp : X p = 0) (t : ℝ) :
    hX.flowRiemannianIsometry hcomplete t p = p := by
  rw [IsKillingField.flowRiemannianIsometry_apply, flowOf_eq_globalFlow]
  exact (forall_globalFlow_eq_self_iff (v := X) (hv := hX.contMDiff.of_le (by simp))
    (hcomplete := hcomplete) p).2 hp t

/-- An isometry fixing `p` preserves the Ricci tensor at `p`. -/
theorem ricciTensor_mfderiv_of_fix [T2Space M] (Φ : Isom I M) {p : M} (hp : Φ p = p)
    (u v : TangentSpace I p) :
    (leviCivitaConnection I M).ricciTensor p (mfderiv I I Φ p u) (mfderiv I I Φ p v) =
      (leviCivitaConnection I M).ricciTensor p u v := by
  have h := Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv p u v; rwa [hp] at h

end OneParamIsom

end CompletenessAndFlows

/-! ### 4. Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- On a finite-dimensional inner product space, `symmetrySubspace` at any point is `⊤`. -/
theorem symmetrySubspace_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : F) : symmetrySubspace 𝓘(ℝ, F) p = ⊤ := by
  rw [eq_top_iff]; intro v _
  let w : F := NormedSpace.fromTangentSpace p v
  refine (mem_symmetrySubspace_iff p v).2 ⟨fun x : F ↦ (NormedSpace.fromTangentSpace x).symm w,
    isKillingField_const_innerProductSpace w, fun u ↦ ?_, by simp [w]⟩
  change (leviCivitaConnection 𝓘(ℝ, F) F (fun _ : F ↦ w) p) u = 0
  rw [leviCivitaConnection_const_model_space w p, zero_apply]

/-- On a finite-dimensional inner product space, `indexOfSymmetry` equals the dimension. -/
theorem indexOfSymmetry_innerProductSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : F) : indexOfSymmetry 𝓘(ℝ, F) p = Module.finrank ℝ F := by
  rw [indexOfSymmetry_def, symmetrySubspace_innerProductSpace p, finrank_top]
  exact (NormedSpace.fromTangentSpace p).toLinearEquiv.finrank_eq

/-- On `EuclideanSpace ℝ (Fin 3)`, the index of symmetry at the origin equals `3`. -/
theorem indexOfSymmetry_euclideanSpace_fin_three :
    indexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) = 3 := by
  rw [indexOfSymmetry_innerProductSpace, finrank_euclideanSpace_fin]

/-- On the abelian metric Lie group `SemidirectR2R 0`, the subindex of symmetry equals `3`. -/
theorem subindexOfSymmetry_semidirectZero :
    subindexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SemidirectR2R 0) = 3 := by
  have : IsLieAbelian (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (1 : SemidirectR2R 0)) :=
    ⟨SemidirectR2R.bracket_zero_matrix⟩
  rw [subindexOfSymmetry_eq_finrank_of_isLieAbelian (SemidirectR2R.inner_mulInvariantVectorField 0)]
  exact (SemidirectR2R.tangentOneIso 0).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin

/-- On `SemidirectR2R 0`, the index of symmetry at any point equals `3`. -/
theorem indexOfSymmetry_semidirectZero (g : SemidirectR2R 0) :
    indexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g = 3 := by
  rw [indexOfSymmetry_eq_one (SemidirectR2R.inner_mulInvariantVectorField 0) g]
  have hle : 3 ≤ indexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (1 : SemidirectR2R 0) :=
    subindexOfSymmetry_semidirectZero.symm.trans_le
      (subindexOfSymmetry_le_indexOfSymmetry (SemidirectR2R.inner_mulInvariantVectorField 0))
  exact le_antisymm ((indexOfSymmetry_le_finrank 1).trans_eq
    ((SemidirectR2R.tangentOneIso 0).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)) hle

/-- On the non-abelian Sol-type metric Lie group `SemidirectR2R (Matrix.diagonal ![1, -1])`,
`rightInvariantSymmetrySubspace` is `ℝ ∙ E₃`. -/
theorem rightInvariantSymmetrySubspace_semidirectSol :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    rightInvariantSymmetrySubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SemidirectR2R A) =
      Submodule.span ℝ {SemidirectR2R.stdBasis A 2} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  change rightInvariantSymmetrySubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SemidirectR2R A) =
    Submodule.span ℝ {SemidirectR2R.stdBasis A 2}
  let b := SemidirectR2R.stdBasis A
  have h01 : ⁅b 0, b 1⁆ = 0 := SemidirectR2R.bracket_e0_e1 A
  have h10 : ⁅b 1, b 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
  have h20 : ⁅b 2, b 0⁆ = b 0 := by simpa [b, A] using SemidirectR2R.bracket_e2_e0 A
  have h12 : ⁅b 1, b 2⁆ = b 1 := by simpa [b, A] using SemidirectR2R.bracket_e1_e2 A
  have h02 : ⁅b 0, b 2⁆ = -b 0 := by rw [← lie_skew, h20]
  have h21 : ⁅b 2, b 1⁆ = -b 1 := by rw [← lie_skew, h12]
  have hin : ∀ i j : Fin 3, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have he2_mem : b 2 ∈ rightInvariantSymmetrySubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (SemidirectR2R A) := by
    rw [mem_rightInvariantSymmetrySubspace_iff_lie (SemidirectR2R.inner_mulInvariantVectorField A)]
    intro u w; rw [← b.sum_repr' u, ← b.sum_repr' w]
    simp only [Fin.sum_univ_three, lie_add, add_lie, lie_smul, smul_lie, lie_self,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h01, h10,
      h20, h12, h02, h21, hin, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, zero_add,
      inner_neg_left]; ring
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he2_mem))
  intro v hv; rw [mem_rightInvariantSymmetrySubspace_iff_lie
    (SemidirectR2R.inner_mulInvariantVectorField A)] at hv
  have hrep := b.sum_repr' v; simp only [Fin.sum_univ_three] at hrep
  have hc0 : inner ℝ (b 0) v = 0 := by
    have ht := hv (b 2) (b 0); rw [← hrep] at ht
    simp only [add_lie, smul_lie, lie_add, lie_smul, lie_self, h01, h02, h12, h20, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left, hin,
      Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, zero_add] at ht; linarith
  have hc1 : inner ℝ (b 1) v = 0 := by
    have ht := hv (b 2) (b 1); rw [← hrep] at ht
    simp only [add_lie, smul_lie, lie_add, lie_smul, lie_self, h10, h02, h12, h21, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left, hin,
      Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, zero_add] at ht; linarith
  rw [← hrep, hc0, hc1, zero_smul, zero_smul, zero_add, zero_add]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- On `SemidirectR2R (Matrix.diagonal ![1, -1])`, the subindex of symmetry equals `1`. -/
theorem subindexOfSymmetry_semidirectSol :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    subindexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SemidirectR2R A) = 1 := by
  dsimp only; rw [subindexOfSymmetry_def, rightInvariantSymmetrySubspace_semidirectSol]
  exact finrank_span_singleton ((SemidirectR2R.stdBasis _).orthonormal.ne_zero 2)

/-- Non-abelian metric Lie group witness: `SemidirectR2R (Matrix.diagonal ![1, -1])` is
non-abelian (`⁅E₃, E₁⁆ = E₁ ≠ 0`), has subindex `1`, and has index of symmetry at least `1`. -/
theorem semidirectSol_nonabelian_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    ⁅SemidirectR2R.stdBasis A 2, SemidirectR2R.stdBasis A 0⁆ ≠ 0 ∧
      subindexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SemidirectR2R A) = 1 ∧
      1 ≤ indexOfSymmetry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (1 : SemidirectR2R A) := by
  dsimp only
  refine ⟨?_, subindexOfSymmetry_semidirectSol, ?_⟩
  · have hne : SemidirectR2R.stdBasis (Matrix.diagonal ![1, -1]) 0 ≠ 0 :=
      (SemidirectR2R.stdBasis _).orthonormal.ne_zero 0
    simpa [SemidirectR2R.bracket_e2_e0] using hne
  · exact subindexOfSymmetry_semidirectSol.symm.trans_le
      (subindexOfSymmetry_le_indexOfSymmetry (SemidirectR2R.inner_mulInvariantVectorField _))

end ConcreteWitnesses

end MetricLieGroup

end
