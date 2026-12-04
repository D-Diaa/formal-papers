/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Sphere.Connected

/-!
# Hypersurface Principal Curvatures and Isoparametric Hypersurfaces

Codimension-one isometric immersions (`IsHypersurfaceImmersion`), smooth unit normal vector fields
(`IsUnitNormalField`), principal curvature eigenspaces and multiplicities of the shape operator
`immersionShapeOperator`, constant principal curvatures (`HasConstantPrincipalCurvatures`),
isoparametric hypersurfaces (`IsIsoparametricHypersurfaceWith`, `IsIsoparametricHypersurface`),
spectral decomposition and ambient isometry invariance, and the concrete family of `g = 1` geodesic
hyperspheres `Sⁿ(sin s) ↪ Sⁿ⁺¹` (`1 ≤ n`, `s ∈ (0, π)`).

## Main declarations

- `Isoparametric.IsHypersurfaceImmersion`, `isHypersurfaceImmersion_iff`,
  `IsHypersurfaceImmersion.isIsometricImmersion`, `IsHypersurfaceImmersion.finrank_eq_succ`:
  codimension-one smooth isometric immersions.
- `Isoparametric.IsUnitNormalField`, `isUnitNormalField_iff`, `IsUnitNormalField.contMDiff`,
  `IsUnitNormalField.norm_eq_one`, `IsUnitNormalField.mem_orthogonal`, `IsUnitNormalField.neg`:
  smooth unit normal vector fields along a map into a Riemannian manifold.
- `Isoparametric.isSymmetric_immersionShapeOperator`,
  `Isoparametric.principalCurvatureSubspace`, `Isoparametric.principalCurvatureMult`,
  `Isoparametric.HasConstantPrincipalCurvatures`, `hasConstantPrincipalCurvatures_iff`,
  `principalCurvatureMult_eq_zero_of_ne`, `iSup_principalCurvatureSubspace_eq_top`,
  `immersionShapeOperator_eq_smul_id_of_g_eq_one`, `hasConstantPrincipalCurvatures_neg`,
  `hasConstantPrincipalCurvatures_comp_isometry`: principal curvature eigenspaces, multiplicities,
  and invariance under normal negation and ambient Riemannian isometries.
- `Isoparametric.IsIsoparametricHypersurfaceWith`, `isIsoparametricHypersurfaceWith_iff`,
  `Isoparametric.IsIsoparametricHypersurface`, `isIsoparametricHypersurface_iff`,
  `IsIsoparametricHypersurfaceWith.comp_isometry`, `IsIsoparametricHypersurface.comp_isometry`:
  isoparametric hypersurfaces and their ambient isometry invariance.
- `Isoparametric.geodesicSphereInclusion`, `Isoparametric.geodesicSphereUnitNormal`,
  `Isoparametric.isIsometricEmbedding_geodesicSphereInclusion`,
  `Isoparametric.isHypersurfaceImmersion_geodesicSphereInclusion`,
  `Isoparametric.isUnitNormalField_geodesicSphereUnitNormal`,
  `Isoparametric.immersionShapeOperator_geodesicSphereInclusion`,
  `Isoparametric.isIsoparametricHypersurfaceWith_geodesicSphere`,
  `Isoparametric.isIsoparametricHypersurface_geodesicSphere`: concrete `g = 1` geodesic
  hypersphere witness `Sⁿ(sin s) ↪ Sⁿ⁺¹` (`1 ≤ n`, `s ∈ (0, π)`) with constant principal curvature
  `cot s` of multiplicity `n`.
-/

public section

open TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Isoparametric

/-! ### 1. Codimension-one hypersurface immersions and smooth unit normal fields -/

section HypersurfaceAndNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A smooth map `φ : M → N` is a **hypersurface immersion** if it is a `C^∞` isometric immersion
of codimension one (`dim F = dim E + 1`). -/
def IsHypersurfaceImmersion (φ : M → N) : Prop :=
  IsIsometricImmersion I J ∞ φ ∧ Module.finrank ℝ F = Module.finrank ℝ E + 1

variable {I J}

@[simp, grind =] theorem isHypersurfaceImmersion_iff {φ : M → N} :
    IsHypersurfaceImmersion I J φ ↔
      IsIsometricImmersion I J ∞ φ ∧ Module.finrank ℝ F = Module.finrank ℝ E + 1 := by rfl

/-- Every hypersurface immersion is a `C^∞` isometric immersion. -/
theorem IsHypersurfaceImmersion.isIsometricImmersion {φ : M → N}
    (hφ : IsHypersurfaceImmersion I J φ) : IsIsometricImmersion I J ∞ φ := hφ.1

/-- Every hypersurface immersion has ambient model dimension `finrank ℝ E + 1`. -/
theorem IsHypersurfaceImmersion.finrank_eq_succ {φ : M → N}
    (hφ : IsHypersurfaceImmersion I J φ) : Module.finrank ℝ F = Module.finrank ℝ E + 1 := hφ.2

end HypersurfaceAndNormal

section UnitNormalField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A section `ξ` of the pullback tangent bundle `φ^* TN` is a **smooth unit normal field** along
`φ : M → N` if `φ` is continuous, `ξ` is `C^∞` as a pullback section, and pointwise `ξ x` is a
unit vector orthogonal to `dφ_x(T_x M)`. -/
def IsUnitNormalField (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x)) : Prop :=
  have _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  ∃ hφ : Continuous φ,
    let _ : TopologicalSpace (TotalSpace F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _))) :=
      Pullback.TotalSpace.topologicalSpace F (TangentSpace J : N → Type _) φ
    let _ : FiberBundle F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
      FiberBundle.pullback (F := F) (E := (TangentSpace J : N → Type _)) (⟨φ, hφ⟩ : C(M, N))
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) ∧
      ∀ x : M, ‖ξ x‖ = 1 ∧ ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ

variable {I J}

@[simp] theorem isUnitNormalField_iff {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] {φ : K} {ξ : Π x : M, TangentSpace J (φ x)} :
    have _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
    IsUnitNormalField I J (φ : M → N) ξ ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) ∧
        ∀ x : M, ‖ξ x‖ = 1 ∧ ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨map_continuous φ, h1, h2⟩⟩

/-- Smoothness of a unit normal field as a pullback section along a continuous map `φ`. -/
theorem IsUnitNormalField.contMDiff {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    {φ : K} {ξ : Π x : M, TangentSpace J (φ x)} (hξ : IsUnitNormalField I J (φ : M → N) ξ) :
    have _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) :=
  (isUnitNormalField_iff.mp hξ).1

/-- A unit normal field has pointwise norm `1`. -/
theorem IsUnitNormalField.norm_eq_one {φ : M → N} {ξ : Π x : M, TangentSpace J (φ x)}
    (hξ : IsUnitNormalField I J φ ξ) (x : M) : ‖ξ x‖ = 1 := (hξ.2.2 x).1

/-- A unit normal field is pointwise orthogonal to `range (mfderiv I J φ x)`. -/
theorem IsUnitNormalField.mem_orthogonal {φ : M → N} {ξ : Π x : M, TangentSpace J (φ x)}
    (hξ : IsUnitNormalField I J φ ξ) (x : M) :
    ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := (hξ.2.2 x).2

/-- Negating a smooth unit normal field produces a smooth unit normal field. -/
theorem IsUnitNormalField.neg
    {φ : M → N} (hφ : ContMDiff I J ∞ φ) {ξ : Π x : M, TangentSpace J (φ x)}
    (hξ : IsUnitNormalField I J φ ξ) :
    IsUnitNormalField I J φ (fun x ↦ -ξ x) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  let φm : C^∞⟮I, M; J, N⟯ := ⟨φ, hφ⟩
  have : ContMDiffVectorBundle ∞ F ((φm : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φm
  refine (isUnitNormalField_iff (φ := φm)).mpr ⟨?_, fun x ↦ ⟨by rw [norm_neg, hξ.norm_eq_one x],
    Submodule.neg_mem _ (hξ.mem_orthogonal x)⟩⟩
  exact ((isUnitNormalField_iff (φ := φm)).mp hξ).1.const_smul_section (a := (-1 : ℝ)) |>.congr
    fun y ↦ congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
      (neg_one_smul ℝ (ξ y)).symm

end UnitNormalField

/-! ### 2. Principal curvature eigenspaces, multiplicities, and isoparametric hypersurfaces -/

section PrincipalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- For a `C²` map at `x`, the shape operator `immersionShapeOperator I J φ x ν` is symmetric
with respect to the Riemannian inner product on `T_x M`. -/
theorem isSymmetric_immersionShapeOperator {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (ν : TangentSpace J (φ x)) : (immersionShapeOperator I J φ x ν).IsSymmetric :=
  fun u w ↦ inner_immersionShapeOperator_comm hφ ν u w

/-- The **principal curvature eigenspace** at `x ∈ M` for eigenvalue `lam : ℝ` of `A_{ξ x}`. -/
def principalCurvatureSubspace (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x)) (x : M)
    (lam : ℝ) : Submodule ℝ (TangentSpace I x) :=
  Module.End.eigenspace (immersionShapeOperator I J φ x (ξ x)) lam

/-- The **principal curvature multiplicity** at `x ∈ M` for eigenvalue `lam : ℝ` of `A_{ξ x}`. -/
def principalCurvatureMult (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x)) (x : M)
    (lam : ℝ) : ℕ :=
  Module.finrank ℝ (principalCurvatureSubspace I J φ ξ x lam)

/-- A map `φ : M → N` with normal field `ξ` **has constant principal curvatures** `(lam, m)` of
number `g` if the `lam i` are pairwise distinct, each `m i > 0`, the multiplicity of `lam i` as an
eigenvalue of `A_{ξ x}` is `m i` at every `x : M`, and `∑ i, m i = dim E`. -/
def HasConstantPrincipalCurvatures (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x))
    {g : ℕ} (lam : Fin g → ℝ) (m : Fin g → ℕ) : Prop :=
  Function.Injective lam ∧ (∀ i, 0 < m i) ∧
    (∀ x : M, ∀ i : Fin g, principalCurvatureMult I J φ ξ x (lam i) = m i) ∧
    (∑ i : Fin g, m i = Module.finrank ℝ E)

/-- A map `φ : M → N` is an **isoparametric hypersurface with** constant principal curvatures
`(lam, m)` if `M` is preconnected, `φ` is a hypersurface immersion, and there exists a smooth unit
normal field `ξ` along `φ` with constant principal curvatures `(lam, m)`. -/
def IsIsoparametricHypersurfaceWith (φ : M → N) {g : ℕ} (lam : Fin g → ℝ)
    (m : Fin g → ℕ) : Prop :=
  PreconnectedSpace M ∧ IsHypersurfaceImmersion I J φ ∧
    ∃ (ξ : Π x : M, TangentSpace J (φ x)),
      IsUnitNormalField I J φ ξ ∧ HasConstantPrincipalCurvatures I J φ ξ lam m

/-- A map `φ : M → N` is an **isoparametric hypersurface** if it is an isoparametric hypersurface
with some tuple `(lam, m)` of `g` constant principal curvatures and multiplicities. -/
def IsIsoparametricHypersurface (φ : M → N) : Prop :=
  ∃ (g : ℕ) (lam : Fin g → ℝ) (m : Fin g → ℕ), IsIsoparametricHypersurfaceWith I J φ lam m

variable {I J}

theorem principalCurvatureSubspace_def (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x)) (x : M)
    (lam : ℝ) : principalCurvatureSubspace I J φ ξ x lam =
      Module.End.eigenspace (immersionShapeOperator I J φ x (ξ x)) lam := by rfl

theorem principalCurvatureMult_def (φ : M → N) (ξ : Π x : M, TangentSpace J (φ x)) (x : M)
    (lam : ℝ) : principalCurvatureMult I J φ ξ x lam =
      Module.finrank ℝ (principalCurvatureSubspace I J φ ξ x lam) := by rfl

@[simp, grind =] theorem hasConstantPrincipalCurvatures_iff {φ : M → N}
    {ξ : Π x : M, TangentSpace J (φ x)} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ} :
    HasConstantPrincipalCurvatures I J φ ξ lam m ↔
      Function.Injective lam ∧ (∀ i, 0 < m i) ∧
        (∀ x : M, ∀ i : Fin g, principalCurvatureMult I J φ ξ x (lam i) = m i) ∧
        (∑ i : Fin g, m i = Module.finrank ℝ E) := by rfl

@[simp, grind =] theorem isIsoparametricHypersurfaceWith_iff {φ : M → N} {g : ℕ}
    {lam : Fin g → ℝ} {m : Fin g → ℕ} :
    IsIsoparametricHypersurfaceWith I J φ lam m ↔
      PreconnectedSpace M ∧ IsHypersurfaceImmersion I J φ ∧
        ∃ (ξ : Π x : M, TangentSpace J (φ x)),
          IsUnitNormalField I J φ ξ ∧ HasConstantPrincipalCurvatures I J φ ξ lam m := by rfl

@[simp, grind =] theorem isIsoparametricHypersurface_iff {φ : M → N} :
    IsIsoparametricHypersurface I J φ ↔
      ∃ (g : ℕ) (lam : Fin g → ℝ) (m : Fin g → ℕ),
        IsIsoparametricHypersurfaceWith I J φ lam m := by rfl

private lemma finrank_iSup_of_iSupIndep {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {W : ι → Submodule ℝ V} (hW : iSupIndep W) :
    Module.finrank ℝ (⨆ i : ι, W i : Submodule ℝ V) = ∑ i : ι, Module.finrank ℝ (W i) := by
  classical
  have hfin (s : Finset ι) :
      Module.finrank ℝ (⨆ i ∈ s, W i : Submodule ℝ V) = ∑ i ∈ s, Module.finrank ℝ (W i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.iSup_insert]
      have hdisj : Disjoint (W a) (⨆ i ∈ s, W i) := hW.disjoint_biSup has
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
      rwa [hdisj.eq_bot, finrank_bot, add_zero, ih] at hadd
  have huniv : (⨆ i : ι, W i : Submodule ℝ V) = ⨆ i ∈ Finset.univ, W i := by
    simp only [Finset.mem_univ, iSup_pos]
  rw [huniv]; exact hfin Finset.univ

/-- Under `HasConstantPrincipalCurvatures`, the principal curvature eigenspaces for `lam i` span
the entire tangent space `T_x M`. -/
theorem iSup_principalCurvatureSubspace_eq_top {φ : M → N} {ξ : Π x : M, TangentSpace J (φ x)}
    {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hconst : HasConstantPrincipalCurvatures I J φ ξ lam m) (x : M) :
    (⨆ i : Fin g, principalCurvatureSubspace I J φ ξ x (lam i)) = ⊤ := by
  have hindep : iSupIndep (fun i : Fin g ↦ principalCurvatureSubspace I J φ ξ x (lam i)) :=
    (Module.End.eigenspaces_iSupIndep (immersionShapeOperator I J φ x (ξ x))).comp hconst.1
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_iSup_of_iSupIndep hindep, TauCeti.finrank_tangentSpace (I := I) x]
  exact (Finset.sum_congr rfl fun i _ ↦ hconst.2.2.1 x i).trans hconst.2.2.2

/-- Under `HasConstantPrincipalCurvatures`, no scalar `μ` distinct from all `lam i` is an
eigenvalue of `A_{ξ x}`: its multiplicity is `0`. -/
theorem principalCurvatureMult_eq_zero_of_ne {φ : M → N} {ξ : Π x : M, TangentSpace J (φ x)}
    {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hconst : HasConstantPrincipalCurvatures I J φ ξ lam m) (x : M) {μ : ℝ}
    (hμ : ∀ i : Fin g, μ ≠ lam i) :
    principalCurvatureMult I J φ ξ x μ = 0 := by
  let S : Submodule ℝ (TangentSpace I x) :=
    ⨆ i : Fin g, principalCurvatureSubspace I J φ ξ x (lam i)
  have hS : S = ⊤ := iSup_principalCurvatureSubspace_eq_top hconst x
  have hdisj : Disjoint (principalCurvatureSubspace I J φ ξ x μ) S := by
    have hindep := Module.End.eigenspaces_iSupIndep (immersionShapeOperator I J φ x (ξ x))
    have hmem : μ ∉ Set.range lam := fun ⟨i, hi⟩ ↦ hμ i hi.symm
    have hd := hindep.disjoint_biSup hmem
    have hS_eq : (⨆ i ∈ Set.range lam, principalCurvatureSubspace I J φ ξ x i) = S :=
      iSup_range
    simp only [← principalCurvatureSubspace_def] at hd
    rwa [hS_eq] at hd
  rw [hS, disjoint_top] at hdisj
  rw [principalCurvatureMult_def, hdisj, finrank_bot]

/-- When there is a single constant principal curvature (`g = 1`), the hypersurface is totally
umbilic: `A_{ξ x} = lam 0 • id` at every point `x : M`. -/
theorem immersionShapeOperator_eq_smul_id_of_g_eq_one {φ : M → N}
    {ξ : Π x : M, TangentSpace J (φ x)} {lam : Fin 1 → ℝ} {m : Fin 1 → ℕ}
    (hconst : HasConstantPrincipalCurvatures I J φ ξ lam m) (x : M) :
    immersionShapeOperator I J φ x (ξ x) = lam 0 • LinearMap.id := by
  have htop : principalCurvatureSubspace I J φ ξ x (lam 0) = ⊤ := by
    simpa [Fin.forall_fin_one] using iSup_principalCurvatureSubspace_eq_top hconst x
  ext u
  have hu : u ∈ principalCurvatureSubspace I J φ ξ x (lam 0) := by rw [htop]; trivial
  simpa [principalCurvatureSubspace_def, Module.End.mem_eigenspace_iff] using hu

/-- Negating the normal field `ξ` negates every constant principal curvature while preserving its
multiplicity. -/
theorem hasConstantPrincipalCurvatures_neg {φ : M → N} {ξ : Π x : M, TangentSpace J (φ x)}
    {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hconst : HasConstantPrincipalCurvatures I J φ ξ lam m) :
    HasConstantPrincipalCurvatures I J φ (fun x ↦ -ξ x) (fun i ↦ -lam i) m := by
  refine ⟨fun i j hij ↦ hconst.1 (neg_inj.mp hij), hconst.2.1, fun x i ↦ ?_, hconst.2.2.2⟩
  have hsub : principalCurvatureSubspace I J φ (fun y ↦ -ξ y) x (-lam i) =
      principalCurvatureSubspace I J φ ξ x (lam i) := by
    ext u; simp only [principalCurvatureSubspace_def, Module.End.mem_eigenspace_iff,
      immersionShapeOperator_neg, LinearMap.neg_apply, neg_smul, neg_inj]
  rw [principalCurvatureMult_def, hsub]
  exact hconst.2.2.1 x i

/-! ### 3. Invariance under ambient Riemannian isometries -/

section IsometryInvariance

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ F' H''}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold J' ∞ N']
  [RiemannianBundle (fun z : N' ↦ TangentSpace J' z)]
  [IsContMDiffRiemannianBundle J' ∞ F' (fun z : N' ↦ TangentSpace J' z)]

private lemma ambientCovDerivAlong_comp_isometry
    {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x) (Ψ : RiemannianIsometry J J' N N')
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    ambientCovDerivAlong I J' (Ψ ∘ φ) V x u =
      mfderiv J J' Ψ (φ x) (ambientCovDerivAlong I J φ V x u) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J' 2 N' := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J' 1 F' (fun z : N' ↦ TangentSpace J' z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set γ := maximalGeodesic I M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hφ0 : ContMDiffAt I J 2 φ (γ 0) := by simpa [hγ0] using hφ
  have hV0 : MDiffAt (T% V) (γ 0) := by simpa [hγ0] using hV
  have hφ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J (φ ∘ γ) 0 :=
    (hφ0.mdifferentiableAt (by norm_num)).comp 0 hγ_diff
  have hV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ V (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hV0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))
  have hW_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := F) (φ ∘ γ) (fun r ↦ mfderiv I J φ (γ r) (V (γ r))) (φ (γ 0))) 0 :=
    hφ0.differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hV_coord
  have hnat := Ψ.isLocalRiemannianIsometry.mfderiv_alongCurve hφ_diff hW_coord
  have hfield_ev : (fun r ↦ mfderiv I J' (Ψ ∘ φ) (γ r) (V (γ r))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r ↦ mfderiv J J' Ψ (φ (γ r)) (mfderiv I J φ (γ r) (V (γ r)))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually
      (hφ0.eventually_mdifferentiableAt (by norm_num))] with r hr
    exact mfderiv_comp_apply (γ r) (Ψ.mdifferentiableAt (φ (γ r))) hr (V (γ r))
  rw [ambientCovDerivAlong_def, ambientCovDerivAlong_def,
    alongCurve_congr (leviCivitaConnection J' N') ((Ψ ∘ φ) ∘ γ) _ hfield_ev]
  have h0 : ∀ (y : M) (_ : y = x),
      alongCurve (leviCivitaConnection J' N') ((Ψ ∘ φ) ∘ γ)
          (fun r ↦ mfderiv J J' Ψ (φ (γ r)) (mfderiv I J φ (γ r) (V (γ r)))) 0 =
        mfderiv J J' Ψ (φ y)
          (alongCurve (leviCivitaConnection J N) (φ ∘ γ)
            (fun r ↦ mfderiv I J φ (γ r) (V (γ r))) 0) →
      alongCurve (leviCivitaConnection J' N') ((Ψ ∘ φ) ∘ γ)
          (fun r ↦ mfderiv J J' Ψ (φ (γ r)) (mfderiv I J φ (γ r) (V (γ r)))) 0 =
        mfderiv J J' Ψ (φ x)
          (alongCurve (leviCivitaConnection J N) (φ ∘ γ)
            (fun r ↦ mfderiv I J φ (γ r) (V (γ r))) 0) := by rintro y rfl h; exact h
  exact h0 (γ 0) hγ0 hnat.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ F'] [IsManifold J' ∞ N']
  [IsContMDiffRiemannianBundle J' ∞ F' (fun z : N' ↦ TangentSpace J' z)] in
private lemma mfderiv_isometry_mem_orthogonal_iff {φ : M → N} {x : M} (hφ : MDiffAt φ x)
    (Ψ : RiemannianIsometry J J' N N') (ν : TangentSpace J (φ x)) :
    mfderiv J J' Ψ (φ x) ν ∈ (LinearMap.range (mfderiv I J' (Ψ ∘ φ) x).toLinearMap)ᗮ ↔
      ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  refine ⟨fun h w ⟨u, hu⟩ ↦ ?_, fun h z ⟨u, hu⟩ ↦ ?_⟩
  · subst hu
    have h0 := h (mfderiv I J' (Ψ ∘ φ) x u) ⟨u, rfl⟩
    rwa [mfderiv_comp_apply x (Ψ.mdifferentiableAt (φ x)) hφ u, Ψ.inner_mfderiv] at h0
  · subst hu
    change inner ℝ (mfderiv I J' (Ψ ∘ φ) x u) (mfderiv J J' Ψ (φ x) ν) = 0
    rw [mfderiv_comp_apply x (Ψ.mdifferentiableAt (φ x)) hφ u, Ψ.inner_mfderiv]
    exact h _ ⟨u, rfl⟩

private lemma manifoldSecondFundamentalForm_comp_isometry
    {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (Ψ : RiemannianIsometry J J' N N') (u v : TangentSpace I x) :
    manifoldSecondFundamentalForm I J' (Ψ ∘ φ) x u v =
      mfderiv J J' Ψ (φ x) (manifoldSecondFundamentalForm I J φ x u v) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J' 2 N' := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J' 1 F' (fun z : N' ↦ TangentSpace J' z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hφd : MDiffAt φ x := hφ.mdifferentiableAt (by norm_num)
  let V := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  let A := ambientCovDerivAlong I J φ V x u
  let K := LinearMap.range (mfderiv I J φ x).toLinearMap
  let K' := LinearMap.range (mfderiv I J' (Ψ ∘ φ) x).toLinearMap
  rw [manifoldSecondFundamentalForm_def, manifoldSecondFundamentalForm_def,
    ambientCovDerivAlong_comp_isometry hφ Ψ hV u]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K'ᗮ) ?_ ?_
  · exact (mfderiv_isometry_mem_orthogonal_iff hφd Ψ _).2
      (Submodule.starProjection_apply_mem Kᗮ A)
  · intro w hw
    let e := Ψ.mfderivToLinearIsometryEquiv (φ x)
    have he_inv : mfderiv J J' Ψ (φ x) (e.symm w) = w := by
      rw [← Ψ.mfderivToLinearIsometryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
    have hmem_orth : e.symm w ∈ Kᗮ := by
      rw [← mfderiv_isometry_mem_orthogonal_iff hφd Ψ, he_inv]; exact hw
    rw [← he_inv, ← map_sub, Ψ.inner_mfderiv]
    exact Submodule.starProjection_inner_eq_zero (K := Kᗮ) A (e.symm w) hmem_orth

/-- Post-composing a `C²` map with a smooth Riemannian isometry `Ψ` leaves the shape operator
unchanged when the normal vector is pushed forward by `dΨ`. -/
theorem immersionShapeOperator_comp_isometry {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (Ψ : RiemannianIsometry J J' N N') (ν : TangentSpace J (φ x)) :
    immersionShapeOperator I J' (Ψ ∘ φ) x (mfderiv J J' Ψ (φ x) ν) =
      immersionShapeOperator I J φ x ν := by
  have hcomp2 : ContMDiffAt I J' 2 (Ψ ∘ φ) x :=
    ((Ψ.toDiffeomorph.contMDiff.of_le (by simp)) (φ x)).comp x hφ
  refine ((eq_immersionShapeOperator_iff hcomp2).2 fun u w ↦ ?_).symm
  rw [manifoldSecondFundamentalForm_comp_isometry hφ Ψ u w, Ψ.inner_mfderiv,
    inner_immersionShapeOperator_apply hφ]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J' ∞ F' (fun z : N' ↦ TangentSpace J' z)] in
/-- Post-composing a hypersurface immersion with a smooth Riemannian isometry yields a hypersurface
immersion, assuming `M` is nonempty so the ambient model dimensions match. -/
theorem IsHypersurfaceImmersion.comp_isometry [J'.Boundaryless] [J.Boundaryless] [Nonempty M]
    {φ : M → N} (hφ : IsHypersurfaceImmersion I J φ)
    (Ψ : RiemannianIsometry J J' N N') :
    IsHypersurfaceImmersion I J' (Ψ ∘ φ) := by
  refine ⟨(IsLocalRiemannianIsometry.isIsometricImmersion
    Ψ.isLocalRiemannianIsometry).comp hφ.1 (by simp), ?_⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hdim : Module.finrank ℝ F = Module.finrank ℝ F' := by
    simpa [TauCeti.finrank_tangentSpace] using
      (Ψ.mfderivToLinearIsometryEquiv (φ x)).toLinearEquiv.finrank_eq
  rw [← hdim]; exact hφ.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ F']
  [IsContMDiffRiemannianBundle J' ∞ F' (fun z : N' ↦ TangentSpace J' z)] in
/-- Pushing forward a smooth unit normal field along a smooth map `φ` via a smooth Riemannian
isometry `Ψ : N ≃ᵢ N'` yields a smooth unit normal field along `Ψ ∘ φ`. -/
theorem IsUnitNormalField.comp_isometry
    {φ : M → N} (hφ : ContMDiff I J ∞ φ) (Ψ : RiemannianIsometry J J' N N')
    {ξ : Π x : M, TangentSpace J (φ x)} (hξ : IsUnitNormalField I J φ ξ) :
    IsUnitNormalField I J' (Ψ ∘ φ) (fun x ↦ mfderiv J J' Ψ (φ x) (ξ x)) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J' 1 N' := IsManifold.of_le (n := ∞) (by simp)
  let φm : C^∞⟮I, M; J, N⟯ := ⟨φ, hφ⟩
  let ψφm : C^∞⟮I, M; J', N'⟯ := ⟨Ψ ∘ φ, Ψ.toDiffeomorph.contMDiff.comp hφ⟩
  refine (isUnitNormalField_iff (φ := ψφm)).mpr ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlift : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (φ y) (ξ y)) :=
      (Bundle.Pullback.contMDiff_lift φm φm.contMDiff).comp
        ((isUnitNormalField_iff (φ := φm)).mp hξ).1
    have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
    have htan := (Ψ.toDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hlift
    exact (Bundle.Pullback.contMDiff_iff ψφm ψφm.contMDiff
      (q := fun y ↦ TotalSpace.mk' F'
        (E := (ψφm : M → N') *ᵖ (TangentSpace J' : N' → Type _)) y
        (mfderiv J J' Ψ (φ y) (ξ y)))).mpr ⟨contMDiff_id, htan.congr fun _ ↦ rfl⟩
  · rw [Ψ.norm_mfderiv, hξ.norm_eq_one x]
  · exact (mfderiv_isometry_mem_orthogonal_iff (hφ.mdifferentiableAt (by simp)) Ψ
      (ξ x)).2 (hξ.mem_orthogonal x)

/-- Constant principal curvatures and multiplicities are preserved under post-composition by a
smooth Riemannian isometry `Ψ : N ≃ᵢ N'` with pushed-forward unit normal field `dΨ(ξ)`. -/
theorem hasConstantPrincipalCurvatures_comp_isometry
    {φ : M → N} (hφ : ContMDiff I J 2 φ) (Ψ : RiemannianIsometry J J' N N')
    {ξ : Π x : M, TangentSpace J (φ x)} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hconst : HasConstantPrincipalCurvatures I J φ ξ lam m) :
    HasConstantPrincipalCurvatures I J' (Ψ ∘ φ) (fun x ↦ mfderiv J J' Ψ (φ x) (ξ x)) lam m := by
  refine ⟨hconst.1, hconst.2.1, fun x i ↦ ?_, hconst.2.2.2⟩
  rw [principalCurvatureMult_def, principalCurvatureSubspace_def,
    immersionShapeOperator_comp_isometry (hφ x) Ψ (ξ x), ← principalCurvatureSubspace_def]
  exact hconst.2.2.1 x i

/-- Isoparametricity with prescribed `(lam, m)` is invariant under ambient Riemannian isometries
`Ψ : N ≃ᵢ N'` (assuming `Nonempty M` so the ambient model dimensions agree). -/
theorem IsIsoparametricHypersurfaceWith.comp_isometry [J.Boundaryless] [J'.Boundaryless]
    [Nonempty M] {φ : M → N} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hiso : IsIsoparametricHypersurfaceWith I J φ lam m)
    (Ψ : RiemannianIsometry J J' N N') :
    IsIsoparametricHypersurfaceWith I J' (Ψ ∘ φ) lam m := by
  rcases hiso with ⟨hconn, hhyp, ξ, hξ, hconst⟩
  exact ⟨hconn, hhyp.comp_isometry Ψ, fun x ↦ mfderiv J J' Ψ (φ x) (ξ x),
    hξ.comp_isometry hhyp.1.contMDiff Ψ,
    hasConstantPrincipalCurvatures_comp_isometry (hhyp.1.contMDiff.of_le (by simp)) Ψ hconst⟩

/-- Isoparametricity is invariant under ambient Riemannian isometries `Ψ : N ≃ᵢ N'`. -/
theorem IsIsoparametricHypersurface.comp_isometry [J.Boundaryless] [J'.Boundaryless]
    [Nonempty M] {φ : M → N} (hiso : IsIsoparametricHypersurface I J φ)
    (Ψ : RiemannianIsometry J J' N N') :
    IsIsoparametricHypersurface I J' (Ψ ∘ φ) := by
  rcases hiso with ⟨g, lam, m, h⟩
  exact ⟨g, lam, m, h.comp_isometry Ψ⟩

end IsometryInvariance

end PrincipalCurvature

/-! ### 4. Concrete non-vacuity witness: `g = 1` geodesic hyperspheres in `Sⁿ⁺¹` -/

section GeodesicSphereMetric

local instance instFactFinrankSphereSub (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactFinrankSphereAmb (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def snocCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  ((WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm.toLinearMap ∘ₗ
    { toFun := fun f ↦ Fin.snoc (α := fun _ ↦ ℝ) f 0
      map_add' := fun f g ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun r f ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp } ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap).toContinuousLinearMap

private lemma snocCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    snocCLM n x = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0) := rfl

private def lastAxisVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin (n + 1) → ℝ) 1)

private lemma inner_snocCLM_lastAxisVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (snocCLM n x) (lastAxisVec n) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp [snocCLM_apply, lastAxisVec]

private lemma inner_snocCLM_snocCLM (n : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (snocCLM n x) (snocCLM n y) = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp [snocCLM_apply]

private lemma norm_lastAxisVec_sq (n : ℕ) : ‖lastAxisVec n‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp [lastAxisVec]

private lemma inner_lastAxisVec_self (n : ℕ) : inner ℝ (lastAxisVec n) (lastAxisVec n) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_lastAxisVec_sq]

private lemma norm_sq_snocCLM_add_smul_lastAxis (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) :
    ‖snocCLM n x + c • lastAxisVec n‖ ^ 2 = ‖x‖ ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, inner_snocCLM_lastAxisVec, mul_zero, mul_zero,
    add_zero, show ‖snocCLM n x‖ ^ 2 = ‖x‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_snocCLM_snocCLM],
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_lastAxisVec_sq, mul_one]

private lemma snoc_eq_snocCLM_add (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) :
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp c) = snocCLM n x + c • lastAxisVec n := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocCLM_apply, lastAxisVec]

/-- The geodesic hypersphere inclusion `Sⁿ(sin s) ↪ Sⁿ⁺¹` (`s ∈ (0, π)`), sending a point `x` on
the unit sphere `Metric.sphere 0 1 ⊂ ℝⁿ⁺¹` (equipped with `sphereRoundMetricOfRadius (sin s)`)
to `(sin s • x, cos s) ∈ Sⁿ⁺¹ ⊂ ℝⁿ⁺²` via `Fin.snoc`. -/
def geodesicSphereInclusion (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (Real.sin s • (x : EuclideanSpace ℝ (Fin (n + 1)))).ofLp (Real.cos s)), by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [snoc_eq_snocCLM_add, norm_sq_snocCLM_add_smul_lastAxis, norm_smul,
      Real.norm_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le,
      mem_sphere_zero_iff_norm.mp x.2, mul_one, Real.sin_sq_add_cos_sq, one_pow]⟩

@[simp] theorem coe_geodesicSphereInclusion (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (geodesicSphereInclusion n s hs x : EuclideanSpace ℝ (Fin (n + 2))) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (Real.sin s • (x : EuclideanSpace ℝ (Fin (n + 1)))).ofLp (Real.cos s)) := by
  dsimp only [geodesicSphereInclusion]

private lemma coe_geodesicSphereInclusion_eq_add (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (geodesicSphereInclusion n s hs x : EuclideanSpace ℝ (Fin (n + 2))) =
      Real.sin s • snocCLM n (x : EuclideanSpace ℝ (Fin (n + 1))) + Real.cos s • lastAxisVec n := by
  rw [coe_geodesicSphereInclusion, snoc_eq_snocCLM_add, map_smul]

/-- The explicit smooth unit normal field along `geodesicSphereInclusion n s hs`, whose ambient
`ℝⁿ⁺²` vector at `p = sin s • x` (`‖p‖ = sin s`) is `(-cot s • p, sin s) = (-cos s • x, sin s)`. -/
def geodesicSphereUnitNormal (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace (𝓡 (n + 1)) (geodesicSphereInclusion n s hs x) :=
  (Real.sin s)⁻¹ • mgradient (𝓡 (n + 1))
    (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
      inner ℝ (lastAxisVec n) (q : EuclideanSpace ℝ (Fin (n + 2))))
    (geodesicSphereInclusion n s hs x)

private lemma mvfderiv_coe_geodesicSphereUnitNormal (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2)))
      (geodesicSphereInclusion n s hs x) (geodesicSphereUnitNormal n s hs x) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        ((-Real.cot s) • (Real.sin s • (x : EuclideanSpace ℝ (Fin (n + 1))))).ofLp
        (Real.sin s)) := by
  have hsin_ne : Real.sin s ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp hs).1 (Set.mem_Ioo.mp hs).2).ne'
  dsimp only [geodesicSphereUnitNormal]
  rw [map_smul, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
    coe_geodesicSphereInclusion_eq_add]
  have horth : inner ℝ (lastAxisVec n) (snocCLM n (x : EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
    rw [real_inner_comm]; exact inner_snocCLM_lastAxisVec n (x : EuclideanSpace ℝ (Fin (n + 1)))
  have hin : inner ℝ (lastAxisVec n)
      (Real.sin s • snocCLM n (x : EuclideanSpace ℝ (Fin (n + 1))) +
        Real.cos s • lastAxisVec n) = Real.cos s := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      horth, mul_zero, zero_add, inner_lastAxisVec_self, mul_one]
  have hcot : -(Real.cos s / Real.sin s) * Real.sin s = -Real.cos s := by field_simp [hsin_ne]
  rw [hin, snoc_eq_snocCLM_add, smul_smul, Real.cot_eq_cos_div_sin, hcot, map_smul]
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, snocCLM_apply, lastAxisVec,
      Fin.snoc_last, smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [show 1 - Real.cos s * Real.cos s = Real.sin s * Real.sin s by
      nlinarith [Real.sin_sq_add_cos_sq s], inv_mul_cancel_left₀ hsin_ne]
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, snocCLM_apply, lastAxisVec,
      Fin.snoc_castSucc, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, zero_sub]
    field_simp [hsin_ne]

private lemma contMDiff_geodesicSphereInclusion (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (geodesicSphereInclusion n s hs) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    Real.sin s • snocCLM n
  have hF_cd : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ L z + Real.cos s • lastAxisVec n) :=
    L.contDiff.add contDiff_const
  exact ((hF_cd.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)).congr
    fun x ↦ by
      dsimp [L]
      exact (snoc_eq_snocCLM_add n (Real.sin s • (x : EuclideanSpace ℝ (Fin (n + 1))))
        (Real.cos s)).trans (by rw [map_smul]; rfl)).codRestrict_sphere _

private lemma mvfderiv_coe_geodesicSphereInclusion (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2)))
      (geodesicSphereInclusion n s hs x)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs) x u) =
    Real.sin s • snocCLM n
      (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x u) := by
  set φ := geodesicSphereInclusion n s hs
  have hφ_md : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) φ x :=
    (contMDiff_geodesicSphereInclusion n s hs x).mdifferentiableAt (by simp)
  have hcoe2_md : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2))) (φ x) :=
    (contMDiff_coe_sphere (m := 1) (φ x)).mdifferentiableAt one_ne_zero
  rw [← mvfderiv_comp_apply x hcoe2_md hφ_md u]
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    Real.sin s • snocCLM n
  have hcomp_eq : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2))) ∘ φ) =
      ((L ∘ ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)))) + fun _ ↦ Real.cos s • lastAxisVec n) :=
    funext fun y ↦ coe_geodesicSphereInclusion_eq_add n s hs y
  have hcoe1_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  have hL_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
      (L ∘ ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)))) x :=
    ((L.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp) _).comp x hcoe1_md
  rw [hcomp_eq, mvfderiv_add hL_md mdifferentiableAt_const, mvfderiv_const,
    add_apply, zero_apply, add_zero,
    PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt L.hasFDerivAt hcoe1_md u]
  rfl

/-- **Smooth isometric embedding of geodesic hyperspheres**: for every `n : ℕ` and
`s ∈ (0, π)`, `geodesicSphereInclusion n s hs` is a `C^∞` isometric embedding of the round
sphere `Sⁿ(sin s)` (`sphereRoundMetricOfRadius (sin s)`) into the unit round sphere `Sⁿ⁺¹`. -/
theorem isIsometricEmbedding_geodesicSphereInclusion (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) :
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (Real.sin s)
        (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)).toRiemannianMetric⟩
    IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ (geodesicSphereInclusion n s hs) := by
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp hs).1 (Set.mem_Ioo.mp hs).2
  let _ : RiemannianBundle
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(TauCeti.sphereRoundMetricOfRadius (Real.sin s) hsin_pos).toRiemannianMetric⟩
  refine isIsometricEmbedding_of_isIsometricImmersion_of_injective
    ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).2
      ⟨contMDiff_geodesicSphereInclusion n s hs, fun x u w ↦ ?_⟩) fun x₁ x₂ hx ↦ ?_
  · rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_coe_geodesicSphereInclusion,
      mvfderiv_coe_geodesicSphereInclusion, real_inner_smul_left, real_inner_smul_right,
      inner_snocCLM_snocCLM]
    change _ = (TauCeti.sphereRoundMetricOfRadius (Real.sin s) hsin_pos).inner x u w
    rw [TauCeti.sphereRoundMetricOfRadius_inner, TauCeti.inner_tangentSpace_sphere]; ring
  · have hval := congrArg Subtype.val hx
    rw [coe_geodesicSphereInclusion_eq_add, coe_geodesicSphereInclusion_eq_add] at hval
    have h2 := smul_right_injective _ hsin_pos.ne' (add_right_cancel hval)
    apply Subtype.ext; ext j
    simpa [snocCLM_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) ↦ z j.castSucc) h2

/-- `geodesicSphereInclusion n s hs` is a codimension-one smooth hypersurface immersion. -/
theorem isHypersurfaceImmersion_geodesicSphereInclusion
    (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) :
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (Real.sin s)
        (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)).toRiemannianMetric⟩
    IsHypersurfaceImmersion (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs) := by
  let _ : RiemannianBundle
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(TauCeti.sphereRoundMetricOfRadius (Real.sin s)
      (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)).toRiemannianMetric⟩
  exact ⟨(isIsometricEmbedding_geodesicSphereInclusion n s hs).isIsometricImmersion, by simp⟩

/-- `geodesicSphereUnitNormal n s hs` is a smooth unit normal field along
`geodesicSphereInclusion n s hs`. -/
theorem isUnitNormalField_geodesicSphereUnitNormal
    (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi) :
    IsUnitNormalField (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs)
      (geodesicSphereUnitNormal n s hs) := by
  have hsin_ne : Real.sin s ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp hs).1 (Set.mem_Ioo.mp hs).2).ne'
  let φm : C^∞⟮𝓡 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1;
      𝓡 (n + 1), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1⟯ :=
    ⟨geodesicSphereInclusion n s hs, contMDiff_geodesicSphereInclusion n s hs⟩
  refine (isUnitNormalField_iff (φ := φm)).mpr ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · have hheight : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ω
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
          inner ℝ (lastAxisVec n) (q : EuclideanSpace ℝ (Fin (n + 2)))) :=
      (innerSL ℝ (lastAxisVec n)).contDiff.contMDiff.comp contMDiff_coe_sphere
    have hG_sm := (contMDiff_mgradient (I := 𝓡 (n + 1)) (n := ∞)
      (hheight.of_le le_top)).const_smul_section (a := (Real.sin s)⁻¹)
    exact (Bundle.Pullback.contMDiff_iff φm φm.contMDiff).mpr
      ⟨contMDiff_id, hG_sm.comp φm.contMDiff⟩
  · rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_geodesicSphereUnitNormal]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hcs : -(Real.cos s / Real.sin s) * Real.sin s = -Real.cos s := by field_simp [hsin_ne]
    rw [snoc_eq_snocCLM_add, norm_sq_snocCLM_add_smul_lastAxis, smul_smul, Real.cot_eq_cos_div_sin,
      hcs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mem_sphere_zero_iff_norm.mp x.2, one_pow,
      mul_one, neg_sq, add_comm, Real.sin_sq_add_cos_sq]
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    change inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs) x u)
      (geodesicSphereUnitNormal n s hs x) = 0
    have hcs : -(Real.cos s / Real.sin s) * Real.sin s = -Real.cos s := by field_simp [hsin_ne]
    rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_coe_geodesicSphereInclusion,
      mvfderiv_coe_geodesicSphereUnitNormal, snoc_eq_snocCLM_add, smul_smul,
      Real.cot_eq_cos_div_sin, hcs, map_smul, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, inner_snocCLM_snocCLM,
      inner_snocCLM_lastAxisVec, mul_zero, mul_zero, add_zero, real_inner_comm,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero]

private lemma mvfderiv_geodesicSphereAmbientNormal (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (du : TangentSpace (𝓡 (n + 1)) (geodesicSphereInclusion n s hs x)) :
    let G : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        TangentSpace (𝓡 (n + 1)) q := fun q ↦ (Real.sin s)⁻¹ •
      mgradient (𝓡 (n + 1))
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
          inner ℝ (lastAxisVec n) (z : EuclideanSpace ℝ (Fin (n + 2)))) q
    let U_vec := mvfderiv (𝓡 (n + 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2)))
      (geodesicSphereInclusion n s hs x) du
    mvfderiv (𝓡 (n + 1))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        mvfderiv (𝓡 (n + 1))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
            EuclideanSpace ℝ (Fin (n + 2)))
          y (G y))
      (geodesicSphereInclusion n s hs x) du =
    -(Real.cot s) • U_vec -
      ((Real.sin s)⁻¹ * inner ℝ (lastAxisVec n) U_vec) •
        (geodesicSphereInclusion n s hs x : EuclideanSpace ℝ (Fin (n + 2))) := by
  intro G U_vec
  have hheight : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ω
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ (lastAxisVec n) (z : EuclideanSpace ℝ (Fin (n + 2)))) :=
    (innerSL ℝ (lastAxisVec n)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hG_amb : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
      mvfderiv (𝓡 (n + 1))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
          EuclideanSpace ℝ (Fin (n + 2)))
        y (G y)) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ (Real.sin s)⁻¹ •
        (lastAxisVec n - inner ℝ (lastAxisVec n) (y : EuclideanSpace ℝ (Fin (n + 2))) •
          (y : EuclideanSpace ℝ (Fin (n + 2)))) :=
    funext fun y ↦ by dsimp only [G]; rw [map_smul, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
  have hιd : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2)))
      (geodesicSphereInclusion n s hs x) :=
    (contMDiff_coe_sphere (m := 1) (geodesicSphereInclusion n s hs x)).mdifferentiableAt one_ne_zero
  have hhd := (hheight (geodesicSphereInclusion n s hs x)).mdifferentiableAt (by simp)
  have hsub_md : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        lastAxisVec n - inner ℝ (lastAxisVec n) (y : EuclideanSpace ℝ (Fin (n + 2))) •
          (y : EuclideanSpace ℝ (Fin (n + 2))))
      (geodesicSphereInclusion n s hs x) :=
    (mdifferentiableAt_const (c := lastAxisVec n)).sub (hhd.fun_smul hιd)
  rw [hG_amb,
    mvfderiv_fun_smul
      (a := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ (Real.sin s)⁻¹)
      (g := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        lastAxisVec n - inner ℝ (lastAxisVec n) (y : EuclideanSpace ℝ (Fin (n + 2))) •
          (y : EuclideanSpace ℝ (Fin (n + 2))))
      mdifferentiableAt_const hsub_md,
    mvfderiv_const,
    mvfderiv_fun_sub
      (g := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ lastAxisVec n)
      (g' := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ (lastAxisVec n) (y : EuclideanSpace ℝ (Fin (n + 2))) •
          (y : EuclideanSpace ℝ (Fin (n + 2))))
      mdifferentiableAt_const (hhd.fun_smul hιd),
    mvfderiv_const, mvfderiv_fun_smul hhd hιd]
  simp only [zero_sub, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, TauCeti.mvfderiv_inner_coe_sphere]
  have horth : inner ℝ (lastAxisVec n) (snocCLM n (x : EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
    rw [real_inner_comm]; exact inner_snocCLM_lastAxisVec n (x : EuclideanSpace ℝ (Fin (n + 1)))
  have hlast_φ : inner ℝ (lastAxisVec n)
      (geodesicSphereInclusion n s hs x : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s := by
    rw [coe_geodesicSphereInclusion_eq_add, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth, mul_zero, zero_add, inner_lastAxisVec_self, mul_one]
  rw [hlast_φ, smul_neg, smul_add, smul_smul, smul_smul, Real.cot_eq_cos_div_sin, div_eq_inv_mul]
  simp only [zero_apply, zero_smul, add_zero]
  change -(((Real.sin s)⁻¹ * Real.cos s) • U_vec +
    ((Real.sin s)⁻¹ * inner ℝ (lastAxisVec n) U_vec) •
      (geodesicSphereInclusion n s hs x : EuclideanSpace ℝ (Fin (n + 2)))) = _
  rw [neg_add, sub_eq_add_neg, neg_smul]

private lemma inner_pullbackCovDeriv_geodesicSphereUnitNormal
    (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u w : TangentSpace (𝓡 n) x) :
    let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
      (Real.sin s) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        TangentSpace (𝓡 n) x) := ⟨gS.toRiemannianMetric⟩
    let φm : C^∞⟮𝓡 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1;
        𝓡 (n + 1), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1⟯ :=
      ⟨geodesicSphereInclusion n s hs, contMDiff_geodesicSphereInclusion n s hs⟩
    inner ℝ
      (pullbackCovDeriv (𝓡 n) (𝓡 (n + 1)) φm
        (geodesicSphereUnitNormal n s hs) x u)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w) =
    -Real.cot s * inner ℝ u w := by
  intro _ _ φm
  have hφ_iso : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ∞ φm :=
    (isIsometricEmbedding_geodesicSphereInclusion n s hs).isIsometricImmersion
  let G : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      TangentSpace (𝓡 (n + 1)) q := fun q ↦ (Real.sin s)⁻¹ •
    mgradient (𝓡 (n + 1))
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ (lastAxisVec n) (z : EuclideanSpace ℝ (Fin (n + 2)))) q
  have hheight : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ω
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ (lastAxisVec n) (z : EuclideanSpace ℝ (Fin (n + 2)))) :=
    (innerSL ℝ (lastAxisVec n)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hG_sm := (contMDiff_mgradient (I := 𝓡 (n + 1)) (n := ∞)
    (hheight.of_le le_top)).const_smul_section (a := (Real.sin s)⁻¹)
  have hG_md := (hG_sm (φm x)).mdifferentiableAt (by simp)
  set du := mfderiv (𝓡 n) (𝓡 (n + 1)) φm x u
  have hpb : pullbackCovDeriv (𝓡 n) (𝓡 (n + 1)) φm (fun y ↦ G (φm y)) x u =
      (leviCivitaConnection (𝓡 (n + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
        G (φm x) du :=
    (pullbackCovDeriv_def φm (fun y ↦ G (φm y)) x u).trans
      (CovariantDerivative.pullback_comp_apply
        (leviCivitaConnection (𝓡 (n + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
        φm (φm.contMDiff.mdifferentiableAt (by simp)) hG_md u)
  let U_vec := mvfderiv (𝓡 (n + 1))
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
      EuclideanSpace ℝ (Fin (n + 2))) (φm x) du
  let U_sec : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      TangentSpace (𝓡 (n + 1)) q := fun q ↦
    mgradient (𝓡 (n + 1))
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ U_vec (z : EuclideanSpace ℝ (Fin (n + 2)))) q
  have hU_height : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ω
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        inner ℝ U_vec (z : EuclideanSpace ℝ (Fin (n + 2)))) :=
    (innerSL ℝ U_vec).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hU_md :=
    (contMDiff_mgradient (I := 𝓡 (n + 1)) (n := ∞)
      (hU_height.of_le le_top) (φm x)).mdifferentiableAt (by simp)
  have hU_at : U_sec (φm x) = du := by
    apply injective_mvfderiv_subtypeVal_sphere (φm x)
    rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  dsimp only [U_sec] at hU_at
  have hgauss :=
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (n + 1))
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) (φm x)) TauCeti.inner_tangentSpace_sphere
      hU_md hG_md (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w)
  rw [hU_at] at hgauss
  have hD_G := mvfderiv_geodesicSphereAmbientNormal n s hs x du
  have hφ_eq : geodesicSphereInclusion n s hs x = φm x := rfl
  dsimp only [G, U_vec] at hD_G
  rw [hφ_eq] at hD_G
  have horth_φ := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (φm x)
    (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w)
  have hrhs : inner ℝ
      (mvfderiv (𝓡 (n + 1)) (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
          EuclideanSpace ℝ (Fin (n + 2))) y (G y)) (φm x) du)
      (mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
        EuclideanSpace ℝ (Fin (n + 2))) (φm x) (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w)) =
      -Real.cot s * inner ℝ u w := by
    dsimp only [G]
    rw [hD_G, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      horth_φ, mul_zero, sub_zero,
      ← TauCeti.inner_tangentSpace_sphere, hφ_iso.inner_mfderiv]
  have hG_eq : geodesicSphereUnitNormal n s hs = fun y ↦ G (φm y) := by
    funext y; dsimp only [geodesicSphereUnitNormal, G]; rfl
  rw [hG_eq]
  exact (congrArg (fun v ↦ inner ℝ v (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w)) hpb).trans
    (hgauss.trans hrhs)

/-- **Shape operator of a geodesic hypersphere**: at every point `x` of `Sⁿ(sin s) ↪ Sⁿ⁺¹`,
`immersionShapeOperator` with respect to `geodesicSphereUnitNormal n s hs` equals
`(Real.cot s) • LinearMap.id`. -/
theorem immersionShapeOperator_geodesicSphereInclusion
    (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 Real.pi)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] :
    let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
      (Real.sin s) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        TangentSpace (𝓡 n) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      immersionShapeOperator (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs) x
        (geodesicSphereUnitNormal n s hs x) = Real.cot s • LinearMap.id := by
  intro _ _ _ x
  let φm : C^∞⟮𝓡 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1;
      𝓡 (n + 1), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1⟯ :=
    ⟨geodesicSphereInclusion n s hs, contMDiff_geodesicSphereInclusion n s hs⟩
  have hφ_iso : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ∞ φm :=
    (isIsometricEmbedding_geodesicSphereInclusion n s hs).isIsometricImmersion
  have hξ_unit := isUnitNormalField_geodesicSphereUnitNormal n s hs
  have hξ_md :=
    (((isUnitNormalField_iff (φ := φm)).mp hξ_unit).1 x).mdifferentiableAt (by simp)
  refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ_iso hξ_md
    (Filter.Eventually.of_forall fun y ↦ hξ_unit.mem_orthogonal y) u
  have hpair : inner ℝ (pullbackCovDeriv (𝓡 n) (𝓡 (n + 1)) φm
        (geodesicSphereUnitNormal n s hs) x u) (mfderiv (𝓡 n) (𝓡 (n + 1)) φm x w) =
      -inner ℝ (immersionShapeOperator (𝓡 n) (𝓡 (n + 1)) φm x
        (geodesicSphereUnitNormal n s hs x) u) w := by
    rw [hwein, inner_add_left, inner_neg_left, inner_normalCovDeriv_mfderiv_eq_zero, add_zero,
      hφ_iso.inner_mfderiv]
  have hcov := inner_pullbackCovDeriv_geodesicSphereUnitNormal n s hs x u w
  have hφ_coe : (φm : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) = geodesicSphereInclusion n s hs := rfl
  have hneg : -inner ℝ (immersionShapeOperator (𝓡 n) (𝓡 (n + 1))
        (geodesicSphereInclusion n s hs) x (geodesicSphereUnitNormal n s hs x) u) w =
      -inner ℝ ((Real.cot s • LinearMap.id (R := ℝ)) u) w := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, ← neg_mul, ← hφ_coe]
    exact hpair.symm.trans hcov
  exact neg_inj.mp hneg

/-- **Concrete `g = 1` isoparametric hypersurface witness**: for every `n ≥ 1` and `s ∈ (0, π)`,
the geodesic hypersphere `Sⁿ(sin s) ↪ Sⁿ⁺¹` (`geodesicSphereInclusion n s hs`) is an isoparametric
hypersurface with `g = 1`, `lam = ![Real.cot s]`, and `m = ![n]`. -/
theorem isIsoparametricHypersurfaceWith_geodesicSphere
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] :
    let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
      (Real.sin s) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    IsIsoparametricHypersurfaceWith (𝓡 n) (𝓡 (n + 1))
      (geodesicSphereInclusion n s hs) ![Real.cot s] ![n] := by
  intro _ _ _
  refine ⟨(Subtype.connectedSpace (TauCeti.isConnected_sphere_of_one_le (n := n)
      hn)).toPreconnectedSpace,
    isHypersurfaceImmersion_geodesicSphereInclusion n s hs,
    geodesicSphereUnitNormal n s hs, isUnitNormalField_geodesicSphereUnitNormal n s hs,
    Function.injective_of_subsingleton _, fun i ↦ by fin_cases i; exact hn, fun x i ↦ ?_,
    by simp⟩
  fin_cases i
  have hcot0 : ![Real.cot s] ⟨0, Nat.zero_lt_one⟩ = Real.cot s := rfl
  have hn0 : ![n] ⟨0, Nat.zero_lt_one⟩ = n := rfl
  rw [principalCurvatureMult_def, hcot0, hn0]
  have htop : principalCurvatureSubspace (𝓡 n) (𝓡 (n + 1))
      (geodesicSphereInclusion n s hs) (geodesicSphereUnitNormal n s hs) x (Real.cot s) = ⊤ := by
    ext u
    simp [principalCurvatureSubspace_def,
      immersionShapeOperator_geodesicSphereInclusion n s hs x]
  rw [htop, finrank_top, TauCeti.finrank_tangentSpace (I := 𝓡 n) x, finrank_euclideanSpace_fin]

/-- Every geodesic hypersphere `Sⁿ(sin s) ↪ Sⁿ⁺¹` (`1 ≤ n`, `s ∈ (0, π)`) is an isoparametric
hypersurface. -/
theorem isIsoparametricHypersurface_geodesicSphere
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] :
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (Real.sin s)
        (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
      Bundle.instIsContMDiffRiemannianBundle
        (TauCeti.sphereRoundMetricOfRadius (Real.sin s) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2))
    IsIsoparametricHypersurface (𝓡 n) (𝓡 (n + 1)) (geodesicSphereInclusion n s hs) :=
  ⟨1, ![Real.cot s], ![n], isIsoparametricHypersurfaceWith_geodesicSphere hn hs⟩

end GeodesicSphereMetric

end Isoparametric

end
