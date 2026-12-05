/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Vertical Fiber Trace and Minimal-Fiber Harmonicity for Riemannian Submersions

Extension-free construction of the **vertical fiber trace** `TauCeti.Manifold.verticalFiberTrace`
(`H_𝒱(x) ∈ ker(dφ_x)ᗮ`) of a map between smooth Riemannian manifolds via the covariant derivative of
`y ↦ (mfderiv I J φ y).kerᗮ.starProjection`, together with orthonormal-basis independence, the
vertical-field trace characterization, the Riemannian-submersion tension-field formula
`τ(φ)(x) = -dφ_x(H_𝒱(x))`, and minimal-fiber harmonic map / harmonic morphism characterizations.

## Main declarations

* `TauCeti.Manifold.verticalFiberTrace`, `TauCeti.Manifold.verticalFiberTrace_def`,
  `TauCeti.Manifold.verticalFiberTrace_mem_orthogonal_ker`,
  `TauCeti.Manifold.verticalFiberTrace_eq_sum`, and
  `TauCeti.Manifold.verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt`: extension-free
  vertical fiber trace, horizontal membership, orthonormal-basis independence, and vertical-field
  trace formula.
* `TauCeti.IsRiemannianSubmersion.verticalFiberTrace_eq_sum_vertical_fields`,
  `TauCeti.IsRiemannianSubmersion.tensionField_eq`,
  `TauCeti.IsRiemannianSubmersion.isHarmonicMap_iff_verticalFiberTrace_eq_zero`, and
  `TauCeti.IsRiemannianSubmersion.isHarmonicMorphism_of_verticalFiberTrace_eq_zero`: tension field
  and minimal-fiber harmonic map / harmonic morphism characterizations for Riemannian submersions.
* `TauCeti.verticalFiberTrace_fst_eq_zero`: Euclidean plane projection witness with minimal fibers.
-/

public section
open Bundle Function Manifold Set VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
noncomputable section

namespace TauCeti.Manifold
/-! ### 1. Extension-free vertical fiber trace -/
section VerticalFiberTrace
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
variable (I J) in
/-- **Vertical fiber trace** (unnormalized mean curvature vector of the fiber of `φ : M → N`
through `x : M`), defined without extension choices as minus the `g_x`-trace over
`(mfderiv I J φ x).ker` of the horizontal projection of the covariant derivative of
`y ↦ (mfderiv I J φ y).kerᗮ.starProjection`. -/
def verticalFiberTrace (φ : M → N) (x : M) : TangentSpace I x :=
  -∑ β, (mfderiv I J φ x).kerᗮ.starProjection ((CovariantDerivative.leviCivitaConnection I M).hom
    (CovariantDerivative.leviCivitaConnection I M)
    (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x
    (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β) (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β))

/-- Definitional unfolding of `TauCeti.Manifold.verticalFiberTrace`. -/
theorem verticalFiberTrace_def (φ : M → N) (x : M) : verticalFiberTrace I J φ x =
    -∑ β, (mfderiv I J φ x).kerᗮ.starProjection ((CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M)
      (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x
      (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β)
      (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β)) := by rw [verticalFiberTrace]

/-- `verticalFiberTrace I J φ x` lies in the horizontal subspace `(mfderiv I J φ x).kerᗮ`. -/
theorem verticalFiberTrace_mem_orthogonal_ker (φ : M → N) (x : M) :
    verticalFiberTrace I J φ x ∈ (mfderiv I J φ x).kerᗮ := by
  rw [verticalFiberTrace_def]
  exact neg_mem (Submodule.sum_mem _ fun _ _ ↦ Submodule.starProjection_apply_mem _ _)

@[simp, grind =] theorem starProjection_orthogonal_ker_verticalFiberTrace (φ : M → N) (x : M) :
    (mfderiv I J φ x).kerᗮ.starProjection (verticalFiberTrace I J φ x) =
      verticalFiberTrace I J φ x :=
  Submodule.starProjection_eq_self_iff.mpr (verticalFiberTrace_mem_orthogonal_ker φ x)

@[simp, grind =] theorem starProjection_ker_verticalFiberTrace (φ : M → N) (x : M) :
    (mfderiv I J φ x).ker.starProjection (verticalFiberTrace I J φ x) = 0 := by
  have h := (mfderiv I J φ x).ker.starProjection_add_starProjection_orthogonal
    (verticalFiberTrace I J φ x)
  rw [starProjection_orthogonal_ker_verticalFiberTrace] at h; exact add_eq_right.mp h

/-- Constant maps have vanishing vertical fiber trace everywhere. -/
@[simp] theorem verticalFiberTrace_const (y₀ : N) (x : M) :
    verticalFiberTrace I J (fun _ : M ↦ y₀) x = 0 := by
  rw [verticalFiberTrace_def, neg_eq_zero]
  have h0 (v : TangentSpace I x) : v ∈ (mfderiv I J (fun _ : M ↦ y₀) x).ker := by
    rw [LinearMap.mem_ker, mfderiv_const]; rfl
  exact Finset.sum_eq_zero fun _ _ ↦ Submodule.starProjection_orthogonal_apply_eq_zero (h0 _)

/-- The identity map on a smooth Riemannian manifold has vanishing vertical fiber trace. -/
@[simp, grind =] theorem verticalFiberTrace_id (x : M) :
    verticalFiberTrace I I (id : M → M) x = 0 := by
  rw [verticalFiberTrace_def]
  have hP : (fun y : M ↦ (mfderiv I I (id : M → M) y).kerᗮ.starProjection) =
      fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    funext y; ext v; refine Submodule.starProjection_eq_self_iff.mpr fun w hw ↦ ?_
    have hw0 : w = 0 := by simpa [LinearMap.mem_ker] using hw
    rw [hw0, inner_zero_left]
  rw [hP, CovariantDerivative.hom_id]; simp

/-- **Orthonormal-basis independence** of `verticalFiberTrace` on `(mfderiv I J φ x).ker`. -/
theorem verticalFiberTrace_eq_sum {φ : M → N} {x : M} {κ : Type*} [Fintype κ]
    (bV : OrthonormalBasis κ ℝ (mfderiv I J φ x).ker) : verticalFiberTrace I J φ x =
      -∑ β, (mfderiv I J φ x).kerᗮ.starProjection
        ((CovariantDerivative.leviCivitaConnection I M).hom
          (CovariantDerivative.leviCivitaConnection I M)
          (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x (bV β) (bV β)) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [verticalFiberTrace_def, inner_neg_right, inner_neg_right, neg_inj, inner_sum, inner_sum]
  let D := (CovariantDerivative.leviCivitaConnection I M).hom
    (CovariantDerivative.leviCivitaConnection I M)
    (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x
  let sub := (mfderiv I J φ x).ker.subtypeₗᵢ.toLinearMap
  let B : LinearMap.BilinForm ℝ (mfderiv I J φ x).ker :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪w, (mfderiv I J φ x).kerᗮ.starProjection (D (sub u) (sub v))⟫_ℝ)
      (fun _ _ _ ↦ by simp [map_add, inner_add_right])
      (fun _ _ _ ↦ by simp [map_smul, real_inner_smul_right])
      (fun _ _ _ ↦ by simp [map_add, inner_add_right])
      (fun _ _ _ ↦ by simp [map_smul, real_inner_smul_right])
  exact (TauCeti.bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker)).symm.trans
    (TauCeti.bilinFormTrace_eq_sum B bV)

/-- **Vertical-field trace formula** for `verticalFiberTrace`: when the horizontal projection
`y ↦ (mfderiv I J φ y).kerᗮ.starProjection` is differentiable at `x`, for any family of
differentiable vertical vector fields `V β` forming an orthonormal basis of `(mfderiv I J φ x).ker`
at `x`, `verticalFiberTrace I J φ x = ∑ β, proj_{kerᗮ} (∇_{V β x} (V β))`. -/
theorem verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt {φ : M → N} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).kerᗮ.starProjection) x)
    {κ : Type*} [Fintype κ] (V : κ → Π y : M, TangentSpace I y)
    (hV : ∀ β, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (V β y)) x)
    (hker : ∀ β y, V β y ∈ (mfderiv I J φ y).ker)
    (bV : OrthonormalBasis κ ℝ (mfderiv I J φ x).ker)
    (hbV : ∀ β, (bV β : TangentSpace I x) = V β x) : verticalFiberTrace I J φ x =
      ∑ β, (mfderiv I J φ x).kerᗮ.starProjection
        (CovariantDerivative.leviCivitaConnection I M (V β) x (V β x)) := by
  rw [verticalFiberTrace_eq_sum bV, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hzero : (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection (V β y)) = 0 :=
    funext fun y ↦ Submodule.starProjection_orthogonal_apply_eq_zero (hker β y)
  rw [hbV β, CovariantDerivative.hom_apply cov cov hP (hV β) (V β x), hzero,
    cov.isCovariantDerivativeOnUniv.zero, zero_apply, zero_sub, map_neg, neg_neg,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

private theorem inner_hom_starProjection_selfAdjoint {φ : M → N} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).kerᗮ.starProjection) x) (v a b : TangentSpace I x) :
    ⟪((CovariantDerivative.leviCivitaConnection I M).hom
        (CovariantDerivative.leviCivitaConnection I M)
        (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x v) a, b⟫_ℝ =
      ⟪a, ((CovariantDerivative.leviCivitaConnection I M).hom
        (CovariantDerivative.leviCivitaConnection I M)
        (fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) x v) b⟫_ℝ := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection
  let sa := FiberBundle.extend E a; let sb := FiberBundle.extend E b
  have hsa := FiberBundle.mdifferentiableAt_extend I E a
  have hsb := FiberBundle.mdifferentiableAt_extend I E b
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have h1 := hmetric.mvfderiv_inner_eq (FiberBundle.extend E v) (hP.clm_bundle_apply hsa) hsb
  have h2 := hmetric.mvfderiv_inner_eq (FiberBundle.extend E v) hsa (hP.clm_bundle_apply hsb)
  have heq : (fun y ↦ ⟪P y (sa y), sb y⟫_ℝ) = fun y ↦ ⟪sa y, P y (sb y)⟫_ℝ :=
    funext fun y ↦ Submodule.inner_starProjection_left_eq_right _ (sa y) (sb y)
  rw [heq] at h1
  have hhom_a := CovariantDerivative.hom_apply cov cov hP hsa v
  have hhom_b := CovariantDerivative.hom_apply cov cov hP hsb v
  dsimp only [sa, sb, P, cov] at h1 h2 hhom_a hhom_b
  simp only [FiberBundle.extend_apply_self] at h1 h2 hhom_a hhom_b
  rw [eq_add_of_sub_eq hhom_a.symm] at h1; rw [eq_add_of_sub_eq hhom_b.symm] at h2
  simp only [inner_add_left, inner_add_right, Submodule.inner_starProjection_left_eq_right] at h1 h2
  linarith

private theorem sum_inner_covariantDerivative_vertical_eq_neg_inner_verticalFiberTrace
    {φ : M → N} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).kerᗮ.starProjection) x)
    {Z : Π y : M, TangentSpace I y}
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Z y)) x)
    (hZ_horiz : ∀ y, Z y ∈ (mfderiv I J φ y).kerᗮ) :
    ∑ β, ⟪CovariantDerivative.leviCivitaConnection I M Z x
        (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β),
        (stdOrthonormalBasis ℝ (mfderiv I J φ x).ker β : TangentSpace I x)⟫_ℝ =
      -⟪Z x, verticalFiberTrace I J φ x⟫_ℝ := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection
  let bV := stdOrthonormalBasis ℝ (mfderiv I J φ x).ker
  have hPZ : (fun y ↦ P y (Z y)) = Z :=
    funext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hZ_horiz y)
  rw [verticalFiberTrace_def, inner_neg_right, neg_neg, inner_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hhom := CovariantDerivative.hom_apply cov cov hP hZ (bV β : TangentSpace I x)
  dsimp only [P, cov] at hPZ hhom; rw [hPZ] at hhom
  have horth : ⟪(mfderiv I J φ x).kerᗮ.starProjection (cov Z x (bV β)),
      (bV β : TangentSpace I x)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (bV β).2 (Submodule.starProjection_apply_mem _ _)
  have h1 : ⟪cov Z x (bV β), (bV β : TangentSpace I x)⟫_ℝ =
      ⟪(cov.hom cov P x (bV β)) (Z x), (bV β : TangentSpace I x)⟫_ℝ := by
    rw [hhom, inner_sub_left, horth, sub_zero]
  rw [h1, inner_hom_starProjection_selfAdjoint hP (bV β) (Z x) (bV β),
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hZ_horiz x)]
end VerticalFiberTrace
end TauCeti.Manifold

/-! ### 2. Riemannian submersion tension field and Corollary (1) -/
namespace TauCeti.IsRiemannianSubmersion
section Submersion
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] {φ : M → N}
/-- **Vertical-field trace formula for Riemannian submersions.** For any family of differentiable
vertical vector fields `V β` forming an orthonormal basis of `(mfderiv I J φ x).ker` at `x`,
`verticalFiberTrace I J φ x = ∑ β, proj_{kerᗮ} (∇_{V β x} (V β))`. -/
theorem verticalFiberTrace_eq_sum_vertical_fields (h : IsRiemannianSubmersion I J φ) {x : M}
    {κ : Type*} [Fintype κ] (V : κ → Π y : M, TangentSpace I y)
    (hV : ∀ β, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (V β y)) x)
    (hker : ∀ β y, V β y ∈ (mfderiv I J φ y).ker)
    (bV : OrthonormalBasis κ ℝ (mfderiv I J φ x).ker)
    (hbV : ∀ β, (bV β : TangentSpace I x) = V β x) :
    Manifold.verticalFiberTrace I J φ x = ∑ β, (mfderiv I J φ x).kerᗮ.starProjection
      (CovariantDerivative.leviCivitaConnection I M (V β) x (V β x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact Manifold.verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt
    ((h.contMDiff_starProjection_orthogonal_ker (n := ∞) (by simp)).mdifferentiableAt (by simp))
    V hV hker bV hbV

private def submersionOrthonormalBasis (h : IsRiemannianSubmersion I J φ) (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace J (φ x))) ⊕
      Fin (Module.finrank ℝ (mfderiv I J φ x).ker)) ℝ (TangentSpace I x) := by
  let bN := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
  let bV := stdOrthonormalBasis ℝ (mfderiv I J φ x).ker
  let v : (Fin (Module.finrank ℝ (TangentSpace J (φ x))) ⊕
      Fin (Module.finrank ℝ (mfderiv I J φ x).ker)) → TangentSpace I x :=
    Sum.elim (fun i ↦ h.horizontalLift x (bN i)) (fun β ↦ (bV β : TangentSpace I x))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; rintro (i | α) (j | β)
    · simp only [v, Sum.elim_inl, LinearIsometry.inner_map_map, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp bN.orthonormal i j
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (bV β).2
        (h.horizontalLift_mem_orthogonal_ker x _)
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (bV α).2
        (h.horizontalLift_mem_orthogonal_ker x _)
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]; exact orthonormal_iff_ite.mp bV.orthonormal α β
  refine OrthonormalBasis.mk hv fun w _ ↦ ?_
  rw [← (mfderiv I J φ x).ker.starProjection_add_starProjection_orthogonal w]; refine add_mem ?_ ?_
  · rw [Submodule.starProjection_apply,
      ← bV.sum_repr' ((mfderiv I J φ x).ker.orthogonalProjectionOnto w), Submodule.coe_sum]
    exact Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr β, rfl⟩)
  · rw [← h.horizontalLift_mfderiv, ← bN.sum_repr' (mfderiv I J φ x w), map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)

variable [J.Boundaryless]
/-- **Tension field of a Riemannian submersion:** `τ(φ)(x) = -dφ_x(H_𝒱(x))` at every `x : M`. -/
theorem tensionField_eq (h : IsRiemannianSubmersion I J φ) (x : M) :
    Manifold.tensionField I J φ x = -mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let b := submersionOrthonormalBasis h x
  let bN := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
  let bV := stdOrthonormalBasis ℝ (mfderiv I J φ x).ker
  have hb_inl (i) : b (Sum.inl i) = h.horizontalLift x (bN i) := by
    change (submersionOrthonormalBasis h x : _ → _) (Sum.inl i) = _
    rw [submersionOrthonormalBasis, OrthonormalBasis.coe_mk]; rfl
  have hb_inr (β) : b (Sum.inr β) = (bV β : TangentSpace I x) := by
    change (submersionOrthonormalBasis h x : _ → _) (Sum.inr β) = _
    rw [submersionOrthonormalBasis, OrthonormalBasis.coe_mk]; rfl
  have hφ2 : ContMDiffAt I J 2 φ x := (h.isSubmersion.contMDiff.of_le (by simp)) x
  symm; rw [Manifold.eq_tensionField_iff hφ2 b]; intro u hu
  let Y : Π y : N, TangentSpace J y := Manifold.mgradient J u
  have hY : CMDiffAt 1 (T% Y) (φ x) :=
    Manifold.contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu)
  let Z : Π y : M, TangentSpace I y := fun y ↦ h.horizontalLift y (Y (φ y))
  have hZ : MDiffAt (T% Z) x :=
    (h.contMDiffAt_horizontalLift hY (by norm_num)).mdifferentiableAt one_ne_zero
  have hgrad_ev : (fun y ↦ (Manifold.mgradient I (u ∘ φ) y : E)) =ᶠ[𝓝 x] fun y ↦ (Z y : E) := by
    filter_upwards [hφ2.continuousAt.eventually (hu.eventually_mdifferentiableAt (by norm_num))]
      with y huy
    exact congrArg (fun v : TangentSpace I y ↦ (v : E)) (h.mgradient_comp huy)
  have hgrad_diff : MDiffAt (T% (Manifold.mgradient I (u ∘ φ))) x :=
    (Manifold.contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hu.comp x hφ2)).mdifferentiableAt one_ne_zero
  have hcov_eq : CovariantDerivative.leviCivitaConnection I M (Manifold.mgradient I (u ∘ φ)) x =
      CovariantDerivative.leviCivitaConnection I M Z x :=
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_diff hZ Filter.univ_mem hgrad_ev
  rw [Manifold.laplaceBeltrami_eq_sum_hessian I (u ∘ φ) x b, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hhoriz (i : Fin (Module.finrank ℝ (TangentSpace J (φ x)))) :
      Manifold.hessian I (u ∘ φ) x (b (Sum.inl i)) (b (Sum.inl i)) =
        Manifold.hessian J u (φ x) (mfderiv I J φ x (b (Sum.inl i)))
          (mfderiv I J φ x (b (Sum.inl i))) := by
    rw [hb_inl i, h.mfderiv_horizontalLift, Manifold.hessian_def, Manifold.hessian_def, hcov_eq,
      h.horizontalLift_apply x (bN i), ContinuousLinearMap.adjoint_inner_right,
      ← h.horizontalLift_apply x (bN i),
      h.mfderiv_covariantDerivative_horizontalLift
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection J) hY (bN i)]
  have hvert_rhs : ∑ β : Fin (Module.finrank ℝ (mfderiv I J φ x).ker), Manifold.hessian J u (φ x)
      (mfderiv I J φ x (b (Sum.inr β))) (mfderiv I J φ x (b (Sum.inr β))) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by
      have hv0 : mfderiv I J φ x (bV β : TangentSpace I x) = 0 := LinearMap.mem_ker.mp (bV β).2
      rw [hb_inr β, hv0, Manifold.hessian_zero_left]
  have hP := (h.contMDiff_starProjection_orthogonal_ker (n := ∞) (by simp)).mdifferentiableAt
    (by simp) (x := x)
  have hvert_lhs : ∑ β : Fin (Module.finrank ℝ (mfderiv I J φ x).ker),
      Manifold.hessian I (u ∘ φ) x (b (Sum.inr β)) (b (Sum.inr β)) =
      ⟪Manifold.mgradient J u (φ x), -mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x)⟫_ℝ := by
    have hsum : ∑ β : Fin (Module.finrank ℝ (mfderiv I J φ x).ker),
        Manifold.hessian I (u ∘ φ) x (b (Sum.inr β)) (b (Sum.inr β)) =
        ∑ β, ⟪CovariantDerivative.leviCivitaConnection I M Z x (bV β),
          (bV β : TangentSpace I x)⟫_ℝ :=
      Finset.sum_congr rfl fun β _ ↦ by rw [hb_inr β, Manifold.hessian_def, hcov_eq]
    rw [hsum, Manifold.sum_inner_covariantDerivative_vertical_eq_neg_inner_verticalFiberTrace
      hP hZ (fun y ↦ h.horizontalLift_mem_orthogonal_ker y _)]
    dsimp only [Z, Y]
    rw [h.horizontalLift_apply, ContinuousLinearMap.adjoint_inner_left, inner_neg_right]
  rw [Finset.sum_congr rfl fun i _ ↦ hhoriz i, hvert_lhs, hvert_rhs, add_zero, add_comm]

/-- **Minimal-fiber harmonic map criterion for Riemannian submersions:** a Riemannian submersion
onto a boundaryless smooth Riemannian manifold is a harmonic map if and only if its vertical fiber
trace vanishes everywhere. -/
theorem isHarmonicMap_iff_verticalFiberTrace_eq_zero
    (h : IsRiemannianSubmersion I J φ) :
    Manifold.IsHarmonicMap I J φ ↔ ∀ x, Manifold.verticalFiberTrace I J φ x = 0 := by
  rw [Manifold.isHarmonicMap_iff, and_iff_right (h.isSubmersion.contMDiff.of_le (by simp))]
  refine forall_congr' fun x ↦ ?_; rw [h.tensionField_eq x, neg_eq_zero]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have hlift := congrArg (h.horizontalLift x) hx
  rwa [h.horizontalLift_mfderiv_of_mem x (Manifold.verticalFiberTrace_mem_orthogonal_ker φ x),
    map_zero] at hlift

/-- **Minimal-fiber harmonic morphism theorem for Riemannian submersions:** every Riemannian
submersion onto a boundaryless smooth Riemannian manifold with minimal fibers
(`verticalFiberTrace = 0`) is a harmonic morphism. -/
theorem isHarmonicMorphism_of_verticalFiberTrace_eq_zero
    (h : IsRiemannianSubmersion I J φ) (hmin : ∀ x, Manifold.verticalFiberTrace I J φ x = 0) :
    Manifold.IsHarmonicMorphism I J φ :=
  IsHorizontallyWeaklyConformalWith.isHarmonicMorphism_of_isHarmonicMap
    h.isHorizontallyConformalWith_one.isHorizontallyWeaklyConformalWith
    (h.isHarmonicMap_iff_verticalFiberTrace_eq_zero.mpr hmin)
end Submersion
end TauCeti.IsRiemannianSubmersion

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/
namespace TauCeti
section Witnesses
private theorem leviCivitaConnection_mgradient_id_real (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ
      (Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ)) x v = 0 := by
  have hgrad : Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
    simpa [gradient_eq_deriv'] using Manifold.mgradient_eq_gradient (id : ℝ → ℝ) y
  have hconn := Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x)
    (V := fun _ : ℝ ↦ (1 : ℝ)) (differentiableAt_const (1 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ, ℝ) x v)
  rw [fderiv_const_apply] at hconn
  have hv : (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) x v) = v :=
    ContinuousLinearEquiv.symm_apply_apply _ v
  rw [hv, ← hgrad] at hconn
  exact (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective (hconn.trans (map_zero _).symm)

/-- **Positive witness:** `Prod.fst : ℝ × ℝ → ℝ` is a Riemannian submersion with
`verticalFiberTrace = 0`, `IsHarmonicMap`, and `IsHarmonicMorphism`. -/
theorem verticalFiberTrace_fst_eq_zero :
    IsRiemannianSubmersion (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) ∧
      (∀ p : ℝ × ℝ,
        Manifold.verticalFiberTrace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) p = 0) ∧
      Manifold.IsHarmonicMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) ∧
      Manifold.IsHarmonicMorphism (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) := by
  let I2 := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
  have hsub : IsRiemannianSubmersion I2 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) := isRiemannianSubmersion_fst
  have hharm : Manifold.IsHarmonicMap I2 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) := by
    rw [Manifold.isHarmonicMap_scalar_iff]; refine ⟨contMDiff_fst, fun p ↦ ?_⟩
    have hmgrad : Manifold.mgradient I2 (@Prod.fst ℝ ℝ) =
        Manifold.prodVectorField (Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ)) 0 := by
      funext q; apply (Manifold.tangentSpaceProdEquiv q).injective
      have hm := hsub.mgradient_comp (g := id) (x := q) mdifferentiableAt_id
      rw [Function.id_comp, horizontalLift_fst] at hm
      rw [hm, ContinuousLinearEquiv.apply_symm_apply,
        Manifold.tangentSpaceProdEquiv_prodVectorField]; rfl
    have hY₁ : MDiffAt (T% (Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ))) p.1 :=
      Manifold.mdifferentiable_mgradient contMDiff_id p.1
    have hY₂ : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)) p.2 :=
      mdifferentiableAt_zeroSection ..
    have hcov0 : CovariantDerivative.leviCivitaConnection I2 (ℝ × ℝ)
        (Manifold.mgradient I2 (@Prod.fst ℝ ℝ)) p = 0 := by
      ext v; apply (Manifold.tangentSpaceProdEquiv p).injective
      rw [hmgrad, Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁ hY₂ v,
        leviCivitaConnection_mgradient_id_real,
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).isCovariantDerivativeOnUniv.zero,
        zero_apply, zero_apply, map_zero]; rfl
    rw [Manifold.laplaceBeltrami_def, Manifold.divergence_def, hcov0]; simp
  have hvft := hsub.isHarmonicMap_iff_verticalFiberTrace_eq_zero.mp hharm
  exact ⟨hsub, hvft, hharm, hsub.isHarmonicMorphism_of_verticalFiberTrace_eq_zero hvft⟩
end Witnesses
end TauCeti
end
