/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Isoparametric.EuclideanSurfaceModels
public import PaperLib.Geometry.Riemannian.Isoparametric.PrincipalCurvature
public import PaperLib.Geometry.Riemannian.PrincipalFrameEquations

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cylindrical, Constant-Curvature, and Isoparametric Surface Rigidity in Euclidean Space

Two-dimensional shape operator characteristic polynomial and eigenvector characterizations,
local-to-global cylindrical rigidity for flat non-umbilic surfaces with vanishing connection
`1`-form along the asymptotic ruling direction, circular-cylinder rigidity for constant nonzero
mean curvature cylindrical surfaces, local isoparametric surface rigidity, and the global
classification of isoparametric hypersurfaces in Euclidean `3`-space.

## Main declarations

* `RiemannianSurface.surfaceShapeOp_charpoly`,
  `RiemannianSurface.exists_eigenvector_surfaceShapeOp_iff`,
  `RiemannianSurface.surfaceShapeOp_orthogonal_eig_of_zero`:
  two-dimensional shape operator characteristic polynomial, eigenvalue criterion, and orthogonal
  complement eigendirection when `0` is a principal curvature.
* `RiemannianSurface.isCylindricalSurfaceWith_of_frameConn_eq_zero`,
  `RiemannianSurface.isCylindricalSurfaceWith_of_local_flat_frameConn_eq_zero`,
  `RiemannianSurface.isCylindricalSurfaceOn_of_local_flat_frameConn_eq_zero`:
  local-to-global cylindrical rigidity from vanishing connection `1`-form along a flat ruling
  direction.
* `RiemannianSurface.isCircularCylinderWith_of_isCylindricalSurfaceWith_const_H_zero_K`:
  circular-cylinder rigidity for cylindrical surfaces with `K = 0` and constant `H₀ ≠ 0`.
* `RiemannianSurface.isoparametric_surface_rigidity`,
  `RiemannianSurface.isoparametric_hypersurface_classification`:
  classification of constant-mean-and-Gauss-curvature surfaces and isoparametric hypersurfaces
  in Euclidean space into planes, spheres, and circular cylinders.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace Isoparametric
open PaperLib.Geometry.Riemannian
open Manifold Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace RiemannianSurface

/-! ### Private linear-algebra and manifold helpers -/

private lemma orthonormal_two_of_ne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) : Orthonormal ℝ ![a, b] :=
  ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hab | exact (real_inner_comm a b).trans hab⟩

private noncomputable def orthonormalBasisOfPair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) : OrthonormalBasis (Fin 2) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank huv (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact huv)

private lemma repr_of_orthonormal_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) (w : V) :
    w = inner ℝ w u • u + inner ℝ w v • v := by
  let b := orthonormalBasisOfPair hdim huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  conv_lhs => rw [← b.sum_repr' w, Fin.sum_univ_two]
  rw [h01.1, h01.2, real_inner_comm w u, real_inner_comm w v]

private lemma stdOrthonormalPairOfFinrankTwo (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    ∃ u v : V, Orthonormal ℝ ![u, v] :=
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  ⟨b 0, b 1, orthonormal_two_of_ne (b.orthonormal.1 0) (b.orthonormal.1 1)
    (b.orthonormal.2 (by decide))⟩

private lemma exists_open_preconnected_subset_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Set M} (hW : IsOpen W)
    {x : M} (hx : x ∈ W) :
    ∃ W' : Set M, IsOpen W' ∧ IsPreconnected W' ∧ x ∈ W' ∧ W' ⊆ W := by
  let e := extChartAt I x
  have hT : e.target ∩ e.symm ⁻¹' W ∈ 𝓝[Set.range I] e x :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
      ((continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin
        (hW.mem_nhds (by simpa [e] using hx)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hT
  let B : Set E := Set.range I ∩ Metric.ball (e x) r
  let W' : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hW'_open : IsOpen W' :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  have hxW' : x ∈ W' := ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  have hB_sub : B ⊆ e.target ∩ e.symm ⁻¹' W := fun u hu ↦ hball ⟨hu.2, hu.1⟩
  have hW'_eq : W' = e.symm '' B := by
    ext y; constructor
    · rintro ⟨hys, hyb⟩
      refine ⟨e y, ⟨extChartAt_target_subset_range x (e.map_source hys), hyb⟩,
        e.left_inv hys⟩
    · rintro ⟨u, hu, rfl⟩
      have hut : u ∈ e.target := (hB_sub hu).1
      exact ⟨e.map_target hut, by simpa [e.right_inv hut] using hu.2⟩
  have hW'_pre : IsPreconnected W' := by
    rw [hW'_eq]
    exact (I.convex_range.inter (convex_ball _ _)).isPreconnected.image e.symm
      ((continuousOn_extChartAt_symm x).mono (hB_sub.trans Set.inter_subset_left))
  have hW'W : W' ⊆ W := by
    rw [hW'_eq]; rintro _ ⟨u, hu, rfl⟩; exact (hB_sub hu).2
  exact ⟨W', hW'_open, hW'_pre, hxW', hW'W⟩

private lemma eqOn_const_of_mfderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : M → F'} {U : Set M}
    (hU : IsOpen U) (hUp : IsPreconnected U) (hf : MDifferentiableOn I 𝓘(ℝ, F') f U)
    (hzero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F') f y = 0) {y₀ y : M} (hy₀ : y₀ ∈ U) (hy : y ∈ U) :
    f y = f y₀ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hloc : IsLocallyConstant (fun z : U ↦ f z) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
      continuousAt_subtype_val.eventually (hf.eventuallyEq_const_of_mfderiv_eq_zero hU hzero z.2)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUp
  exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₀, hy₀⟩

private lemma unitNormal_ambient_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Φ N : M → F} (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (y : M) :
    ‖N y‖ = 1 :=
  (norm_tangentSpace_vectorSpace (x := Φ y) (v := _)).symm.trans (hN.norm_eq_one y)

/-! ### 1. 2D Shape Operator Eigenvalue and Characteristic Polynomial API -/

section ShapeOpEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Characteristic polynomial of the two-dimensional shape operator:
`\det(S_x - c I) = K(x) - c H(x) + c^2`. -/
theorem surfaceShapeOp_charpoly (hdim : Module.finrank ℝ E = 2) (Φ N : M → F) (x : M) (c : ℝ) :
    (surfaceShapeOp I Φ N x - c • LinearMap.id).det =
      surfaceGaussCurvature I Φ N x - c * surfaceMeanCurvature I Φ N x + c ^ 2 := by
  have hT : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  obtain ⟨u, v, huv⟩ := stdOrthonormalPairOfFinrankTwo (TangentSpace I x) hT
  let b := orthonormalBasisOfPair hT huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  have hu1 : ‖u‖ = 1 := by simpa using huv.1 0
  have hv1 : ‖v‖ = 1 := by simpa using huv.1 1
  have huv0 : inner ℝ u v = 0 := by simpa using huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu0 : inner ℝ v u = 0 := (real_inner_comm _ _).trans huv0
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, h01.1, h01.2, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu1, hv1, huv0, hvu0, one_pow, mul_one, mul_zero, sub_zero]
  have h11 : inner ℝ u (surfaceShapeOp I Φ N x u) = inner ℝ (surfaceShapeOp I Φ N x u) u :=
    real_inner_comm _ _
  have h22 : inner ℝ v (surfaceShapeOp I Φ N x v) = inner ℝ (surfaceShapeOp I Φ N x v) v :=
    real_inner_comm _ _
  have h12 : inner ℝ u (surfaceShapeOp I Φ N x v) = inner ℝ (surfaceShapeOp I Φ N x u) v :=
    (isSymmetric_surfaceShapeOp Φ N x u v).symm
  have h21 : inner ℝ v (surfaceShapeOp I Φ N x u) = inner ℝ (surfaceShapeOp I Φ N x u) v :=
    real_inner_comm _ _
  rw [h11, h22, h12, h21, surfaceGaussCurvature_eq_of_orthonormal hdim Φ N x huv,
    surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N x huv]
  ring

/-- `c : ℝ` is an eigenvalue of the two-dimensional shape operator `S_x` if and only if
`K(x) - c H(x) + c^2 = 0`. -/
theorem exists_eigenvector_surfaceShapeOp_iff (hdim : Module.finrank ℝ E = 2) (Φ N : M → F)
    (x : M) (c : ℝ) :
    (∃ v : TangentSpace I x, v ≠ 0 ∧ surfaceShapeOp I Φ N x v = c • v) ↔
      surfaceGaussCurvature I Φ N x - c * surfaceMeanCurvature I Φ N x + c ^ 2 = 0 := by
  rw [← surfaceShapeOp_charpoly hdim Φ N x c]
  let A := surfaceShapeOp I Φ N x - c • LinearMap.id
  have hker : (∃ v : TangentSpace I x, v ≠ 0 ∧ surfaceShapeOp I Φ N x v = c • v) ↔
      LinearMap.ker A ≠ ⊥ := by
    simp only [ne_eq, Submodule.eq_bot_iff, not_forall, exists_prop, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, A]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ ↦ ⟨v, hv, h⟩⟩
  rw [hker, LinearMap.det_eq_zero_iff_ker_ne_bot]

/-- On a `2`-dimensional surface, if `u` is a unit `0`-eigenvector of `S_x`, then any tangent
vector `w` orthogonal to `u` satisfies `S_x w = H(x) • w`. -/
theorem surfaceShapeOp_orthogonal_eig_of_zero (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    {x : M} {u w : TangentSpace I x} (hu : ‖u‖ = 1)
    (hSu : surfaceShapeOp I Φ N x u = 0) (hwu : inner ℝ w u = 0) :
    surfaceShapeOp I Φ N x w = surfaceMeanCurvature I Φ N x • w := by
  have hT : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    have hs := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu0, hT] at hs
    omega)
  obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := exists_ne (0 : (ℝ ∙ u)ᗮ)
  have hv₀_n0 : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  let v : TangentSpace I x := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_n0
  have huv_orth : inner ℝ u v = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u)
      ((ℝ ∙ u)ᗮ.smul_mem _ hv₀)
  have horth : Orthonormal ℝ ![u, v] := orthonormal_two_of_ne hu hv_norm huv_orth
  let S := surfaceShapeOp I Φ N x
  have hSuv : inner ℝ (S v) u = 0 := by
    rw [isSymmetric_surfaceShapeOp Φ N x v u, hSu, inner_zero_right]
  have hSvv : inner ℝ (S v) v = surfaceMeanCurvature I Φ N x := by
    rw [surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N x horth, hSu, inner_zero_left, zero_add]
  have hSv : S v = surfaceMeanCurvature I Φ N x • v := by
    conv_lhs => rw [repr_of_orthonormal_two hT horth (S v)]
    rw [hSuv, zero_smul, zero_add, hSvv]
  have hw : w = inner ℝ w v • v := by
    conv_lhs => rw [repr_of_orthonormal_two hT horth w]
    rw [hwu, zero_smul, zero_add]
  rw [hw, map_smul, hSv, smul_comm]

end ShapeOpEigenvalues

/-! ### 2. Flat Non-Umbilic Local-to-Global Cylindrical Rigidity -/

section CylindricalRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma eq_or_eq_neg_of_unit_surfaceShapeOp_eq_zero (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} {z : M} {e₁ e₂ u : TangentSpace I z} (horth : Orthonormal ℝ ![e₁, e₂])
    (hSe₂ : surfaceShapeOp I Φ N z e₂ = 0) (hHz : surfaceMeanCurvature I Φ N z ≠ 0)
    (hu_norm : ‖u‖ = 1) (hSu : surfaceShapeOp I Φ N z u = 0) : u = e₂ ∨ u = -e₂ := by
  have hT : Module.finrank ℝ (TangentSpace I z) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have he₁_norm : ‖e₁‖ = 1 := by simpa using horth.1 0
  have he₂_norm : ‖e₂‖ = 1 := by simpa using horth.1 1
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by simpa using horth.2 (by decide : (0 : Fin 2) ≠ 1)
  have hSe₁ : surfaceShapeOp I Φ N z e₁ = surfaceMeanCurvature I Φ N z • e₁ :=
    surfaceShapeOp_orthogonal_eig_of_zero hdim he₂_norm hSe₂ he₁₂
  have hu_repr : u = inner ℝ u e₁ • e₁ + inner ℝ u e₂ • e₂ :=
    repr_of_orthonormal_two hT horth u
  have hS_repr : (inner ℝ u e₁ * surfaceMeanCurvature I Φ N z) • e₁ = 0 := by
    have h := congrArg (surfaceShapeOp I Φ N z) hu_repr
    rw [hSu, map_add, map_smul, map_smul, hSe₁, hSe₂, smul_zero, add_zero, smul_smul] at h
    exact h.symm
  have hα0 : inner ℝ u e₁ = 0 := by
    rcases smul_eq_zero.mp hS_repr with hmul | he₁0
    · exact (mul_eq_zero.mp hmul).resolve_right hHz
    · exfalso; have := he₁_norm; rw [he₁0, norm_zero] at this; exact zero_ne_one this
  have hu_e₂ : u = inner ℝ u e₂ • e₂ := by
    conv_lhs => rw [hu_repr]
    rw [hα0, zero_smul, zero_add]
  have hβ_abs : |inner ℝ u e₂| = 1 := by
    have h := congrArg norm hu_e₂
    rwa [norm_smul, Real.norm_eq_abs, hu_norm, he₂_norm, mul_one, eq_comm] at h
  rcases abs_eq zero_le_one |>.mp hβ_abs with h1 | hm1
  · left; rw [hu_e₂, h1, one_smul]
  · right; rw [hu_e₂, hm1, neg_one_smul]

/-- **Global cylindricality from vanishing connection `1`-form along a flat ruling**:
if `(e₁, e₂)` is a smooth orthonormal frame on an open preconnected set `U` containing `y₀` with
`S e₂ = 0` and `ω(e₁) = ω(e₂) = 0` on `U`, then `dΦ(e₂)` is constant on `U` and `Φ` is a
cylindrical surface on `U` with ruling direction `dΦ_{y₀}(e₂(y₀))`. -/
theorem isCylindricalSurfaceWith_of_frameConn_eq_zero (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U)
    (hUp : IsPreconnected U) {y₀ : M} (hy₀ : y₀ ∈ U)
    {e₁ e₂ : Π y : M, TangentSpace I y}
    (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y])
    (hflat : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₂ y) = 0 ∧
      frameConn I e₁ e₂ e₁ y = 0 ∧ frameConn I e₁ e₂ e₂ y = 0) :
    (∀ y ∈ U, mvfderiv I Φ y (e₂ y) = mvfderiv I Φ y₀ (e₂ y₀)) ∧
      IsCylindricalSurfaceWith I Φ U (mvfderiv I Φ y₀ (e₂ y₀)) := by
  let f : M → F := fun y ↦ mvfderiv I Φ y (e₂ y)
  have hf_cmd : ContMDiffOn I 𝓘(ℝ, F) ∞ f U :=
    hΦ.isIsometricImmersion.contMDiff.contMDiffOn.contMDiffOn_mvfderiv_apply hU he₂ (by simp)
  have hf_md : MDifferentiableOn I 𝓘(ℝ, F) f U := hf_cmd.mdifferentiableOn (by simp)
  have he₂_md : ∀ y ∈ U, MDiffAt (T% e₂) y := fun y hy ↦
    ((he₂ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hderiv_zero (y : M) (hy : y ∈ U) (X : Π z : M, TangentSpace I z)
      (hconn : frameConn I e₁ e₂ X y = 0) : mvfderiv I f y (X y) = 0 := by
    rw [euclidean_gauss_formula hΦ hN (he₂_md y hy) (X y)]
    have hlc : leviCivitaConnection I M e₂ y (X y) = 0 := by
      rw [leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (X y)]
      have hfc : inner ℝ (leviCivitaConnection I M e₁ y (X y)) (e₂ y) = 0 := by
        simpa only [frameConn_apply] using hconn
      rw [hfc, neg_zero, zero_smul]
    have hsec : inner ℝ (surfaceShapeOp I Φ N y (X y)) (e₂ y) = 0 := by
      rw [isSymmetric_surfaceShapeOp Φ N y (X y) (e₂ y), (hflat y hy).1, inner_zero_right]
    rw [hlc, map_zero, hsec, zero_smul, add_zero]
  have hzero : ∀ y ∈ U, frameDeriv I f e₁ y = 0 ∧ frameDeriv I f e₂ y = 0 := fun y hy ↦ by
    rw [frameDeriv_apply, frameDeriv_apply]
    exact ⟨hderiv_zero y hy e₁ (hflat y hy).2.1, hderiv_zero y hy e₂ (hflat y hy).2.2⟩
  have hconst : ∀ y ∈ U, mvfderiv I Φ y (e₂ y) = mvfderiv I Φ y₀ (e₂ y₀) := fun y hy ↦
    eqOn_const_of_frameDeriv_eq_zero hdim hU hUp horth hf_md hzero y hy y₀ hy₀
  have hnorm_v₀ : ‖mvfderiv I Φ y₀ (e₂ y₀)‖ = 1 := by
    rw [← PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv Φ y₀ (e₂ y₀),
      hΦ.isIsometricImmersion.norm_mfderiv y₀ (e₂ y₀)]
    simpa using (horth y₀ hy₀).1 1
  exact ⟨hconst, isCylindricalSurfaceWith_iff.mpr ⟨hnorm_v₀, e₂, he₂, hconst⟩⟩

/-- **Local-to-global cylindrical rigidity**: on an open preconnected non-umbilic flat subset `U`
containing `y₀`, if around every point of `U` there is a smooth local orthonormal frame `(e₁, e₂)`
with `S e₂ = 0` and `ω(e₁) = 0`, then any unit `0`-principal direction `v₀ = dΦ_{y₀}(u₀)` extends
globally to make `Φ` a cylindrical surface on `U` with ruling direction `v₀`. -/
theorem isCylindricalSurfaceWith_of_local_flat_frameConn_eq_zero
    (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (_hU : IsOpen U)
    (hUp : IsPreconnected U) {y₀ : M} (hy₀ : y₀ ∈ U)
    (hnonumb : ∀ y ∈ U, ¬ IsSurfaceUmbilicAt I Φ N y)
    (hK0 : ∀ y ∈ U, surfaceGaussCurvature I Φ N y = 0)
    (hloc : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ e₁ e₂ : Π y : M, TangentSpace I y,
        CMDiff[W] ∞ (T% e₁) ∧ CMDiff[W] ∞ (T% e₂) ∧
        (∀ y ∈ W, Orthonormal ℝ ![e₁ y, e₂ y]) ∧
        (∀ y ∈ W, surfaceShapeOp I Φ N y (e₂ y) = 0 ∧ frameConn I e₁ e₂ e₁ y = 0))
    {v₀ : F} (hv₀ : ‖v₀‖ = 1)
    (hu₀ : ∃ u₀ : TangentSpace I y₀, mvfderiv I Φ y₀ u₀ = v₀ ∧ surfaceShapeOp I Φ N y₀ u₀ = 0) :
    IsCylindricalSurfaceWith I Φ U v₀ := by
  have hHne : ∀ z ∈ U, surfaceMeanCurvature I Φ N z ≠ 0 := fun z hz hHz ↦
    hnonumb z hz ((isSurfaceUmbilicAt_iff_discriminant_eq_zero hdim Φ N z).mpr
      (by rw [hK0 z hz, hHz]; ring))
  have hlocal_const : ∀ x ∈ U, ∃ W' : Set M, IsOpen W' ∧ IsPreconnected W' ∧ x ∈ W' ∧ W' ⊆ U ∧
      ∃ (e₁ e₂ : Π y : M, TangentSpace I y) (w₀ : F),
        CMDiff[W'] ∞ (T% e₁) ∧ CMDiff[W'] ∞ (T% e₂) ∧
        (∀ y ∈ W', Orthonormal ℝ ![e₁ y, e₂ y]) ∧
        (∀ y ∈ W', surfaceShapeOp I Φ N y (e₂ y) = 0) ∧
        (∀ y ∈ W', mvfderiv I Φ y (e₂ y) = w₀) ∧ ‖w₀‖ = 1 := by
    intro x hx
    obtain ⟨W, hW, hxW, hWU, e₁, e₂, he₁, he₂, horth, hflat⟩ := hloc x hx
    obtain ⟨W', hW'_open, hW'_pre, hxW', hW'W⟩ := exists_open_preconnected_subset_of_mem I hW hxW
    have hW'U : W' ⊆ U := hW'W.trans hWU
    have he₁' : CMDiff[W'] ∞ (T% e₁) := he₁.mono hW'W
    have he₂' : CMDiff[W'] ∞ (T% e₂) := he₂.mono hW'W
    have horth' : ∀ y ∈ W', Orthonormal ℝ ![e₁ y, e₂ y] := fun y hy ↦ horth y (hW'W hy)
    have hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ (surfaceMeanCurvature I Φ N) W' :=
      (contMDiff_surfaceMeanCurvature hdim hΦ hN).contMDiffOn
    have hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ (fun _ : M ↦ (0 : ℝ)) W' := contMDiffOn_const
    have hS₁ : ∀ y ∈ W', surfaceShapeOp I Φ N y (e₁ y) = surfaceMeanCurvature I Φ N y • e₁ y :=
      fun y hy ↦ surfaceShapeOp_orthogonal_eig_of_zero hdim (by simpa using (horth' y hy).1 1)
        (hflat y (hW'W hy)).1 (by simpa using (horth' y hy).2 (by decide : (0 : Fin 2) ≠ 1))
    have hS₂ : ∀ y ∈ W', surfaceShapeOp I Φ N y (e₂ y) = (0 : ℝ) • e₂ y := fun y hy ↦ by
      rw [zero_smul]; exact (hflat y (hW'W hy)).1
    have hflat' : ∀ y ∈ W', surfaceShapeOp I Φ N y (e₂ y) = 0 ∧
        frameConn I e₁ e₂ e₁ y = 0 ∧ frameConn I e₁ e₂ e₂ y = 0 := fun y hy ↦ by
      have hcod := principal_frame_codazzi_snd hdim hΦ hN hW'_open he₁' he₂' horth' hκ₁ hκ₂
        hS₁ hS₂ hy
      rw [frameDeriv_const, sub_zero] at hcod
      have hω₂ : frameConn I e₁ e₂ e₂ y = 0 :=
        (mul_eq_zero.mp hcod.symm).resolve_left (hHne y (hW'U hy))
      exact ⟨(hflat y (hW'W hy)).1, (hflat y (hW'W hy)).2, hω₂⟩
    obtain ⟨hconst, hcyl'⟩ := isCylindricalSurfaceWith_of_frameConn_eq_zero hdim hΦ hN hW'_open
      hW'_pre hxW' he₁' he₂' horth' hflat'
    exact ⟨W', hW'_open, hW'_pre, hxW', hW'U, e₁, e₂, mvfderiv I Φ x (e₂ x), he₁', he₂', horth',
      fun y hy ↦ (hflat y (hW'W hy)).1, hconst, (isCylindricalSurfaceWith_iff.mp hcyl').1⟩
  let A : Set M := {y ∈ U | ∃ u : TangentSpace I y,
    mvfderiv I Φ y u = v₀ ∧ surfaceShapeOp I Φ N y u = 0}
  have h_mem_A_iff : ∀ {W' : Set M}, W' ⊆ U →
      ∀ {e₁ e₂ : Π y : M, TangentSpace I y} {w₀ : F},
      (∀ y ∈ W', Orthonormal ℝ ![e₁ y, e₂ y]) →
      (∀ y ∈ W', surfaceShapeOp I Φ N y (e₂ y) = 0) →
      (∀ y ∈ W', mvfderiv I Φ y (e₂ y) = w₀) →
      ∀ z ∈ W', (z ∈ A ↔ v₀ = w₀ ∨ v₀ = -w₀) := by
    intro W' hW'U e₁ e₂ w₀ horth' hSe₂' hdΦ' z hz
    refine ⟨fun hzA ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨u, huv₀, hSu⟩ := hzA.2
      have hu_norm : ‖u‖ = 1 := by
        rw [← hΦ.isIsometricImmersion.norm_mfderiv z u, norm_mfderiv_eq_norm_mvfderiv,
          huv₀, hv₀]
      rcases eq_or_eq_neg_of_unit_surfaceShapeOp_eq_zero hdim (horth' z hz) (hSe₂' z hz)
          (hHne z (hW'U hz)) hu_norm hSu with rfl | rfl
      · exact Or.inl (huv₀.symm.trans (hdΦ' z hz))
      · exact Or.inr (by rw [← huv₀, map_neg, hdΦ' z hz])
    · refine ⟨hW'U hz, ?_⟩
      rcases hv with rfl | rfl
      · exact ⟨e₂ z, hdΦ' z hz, hSe₂' z hz⟩
      · exact ⟨-e₂ z, by rw [map_neg, hdΦ' z hz], by rw [map_neg, hSe₂' z hz, neg_zero]⟩
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]; intro x hxA
    obtain ⟨W', hW'_open, _, hxW', hW'U, e₁, e₂, w₀, _, _, horth', hSe₂', hdΦ', _⟩ :=
      hlocal_const x hxA.1
    have hvw := (h_mem_A_iff hW'U horth' hSe₂' hdΦ' x hxW').mp hxA
    exact Filter.mem_of_superset (hW'_open.mem_nhds hxW') fun z hz ↦
      (h_mem_A_iff hW'U horth' hSe₂' hdΦ' z hz).mpr hvw
  have hUA_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hxU, hxnA⟩
    obtain ⟨W', hW'_open, _, hxW', hW'U, e₁, e₂, w₀, _, _, horth', hSe₂', hdΦ', _⟩ :=
      hlocal_const x hxU
    have hnvw : ¬ (v₀ = w₀ ∨ v₀ = -w₀) :=
      mt (h_mem_A_iff hW'U horth' hSe₂' hdΦ' x hxW').mpr hxnA
    exact Filter.mem_of_superset (hW'_open.mem_nhds hxW') fun z hz ↦
      ⟨hW'U hz, mt (h_mem_A_iff hW'U horth' hSe₂' hdΦ' z hz).mp hnvw⟩
  have hUA_sub : U ⊆ A := by
    have hdisj : Disjoint A (U \ A) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁
    have hcov : U ⊆ A ∪ (U \ A) := fun z hz ↦ by
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨hz, hzA⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hUp A (U \ A) hA_open hUA_open hcov
        (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty]) with h | h
    · exact h
    · exfalso; exact (h hy₀).2 ⟨hy₀, hu₀⟩
  classical
  let e : Π y : M, TangentSpace I y := fun y ↦
    if hy : y ∈ U then Classical.choose (hUA_sub hy).2 else 0
  have he_prop : ∀ y ∈ U, mvfderiv I Φ y (e y) = v₀ := fun y hy ↦ by
    dsimp only [e]; split_ifs
    exact (Classical.choose_spec (hUA_sub hy).2).1
  have he_cmd : CMDiff[U] ∞ (T% e) := fun x hxU ↦ by
    obtain ⟨W', hW'_open, _, hxW', hW'U, e₁, e₂, w₀, _, he₂', horth', hSe₂', hdΦ', _⟩ :=
      hlocal_const x hxU
    have hvw : v₀ = w₀ ∨ v₀ = -w₀ :=
      (h_mem_A_iff hW'U horth' hSe₂' hdΦ' x hxW').mp (hUA_sub hxU)
    have hinj : ∀ z : M, Function.Injective (mvfderiv I Φ z) := fun z a b hab ↦ by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hab
      exact hΦ.isIsometricImmersion.mfderiv_injective z hab
    have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    rcases hvw with rfl | rfl
    · have hev : (T% e) =ᶠ[𝓝 x] (T% e₂) := by
        filter_upwards [hW'_open.mem_nhds hxW'] with z hz
        have hmv : mvfderiv I Φ z (e z) = mvfderiv I Φ z (e₂ z) :=
          (he_prop z (hW'U hz)).trans (hdΦ' z hz).symm
        exact congrArg (TotalSpace.mk' E z) (hinj z hmv)
      exact ((he₂' x hxW').contMDiffAt (hW'_open.mem_nhds hxW')).congr_of_eventuallyEq
        hev |>.contMDiffWithinAt
    · have hneg : CMDiff[W'] ∞ (T% (fun y ↦ -e₂ y)) :=
        (he₂'.const_smul_section (a := (-1 : ℝ))).congr fun y _ ↦
          congrArg (TotalSpace.mk' E y) (neg_one_smul ℝ (e₂ y)).symm
      have hev : (T% e) =ᶠ[𝓝 x] (T% (fun y ↦ -e₂ y)) := by
        filter_upwards [hW'_open.mem_nhds hxW'] with z hz
        have hmv : mvfderiv I Φ z (e z) = mvfderiv I Φ z (-e₂ z) := by
          rw [he_prop z (hW'U hz), map_neg, hdΦ' z hz]
        exact congrArg (TotalSpace.mk' E z) (hinj z hmv)
      exact ((hneg x hxW').contMDiffAt (hW'_open.mem_nhds hxW')).congr_of_eventuallyEq
        hev |>.contMDiffWithinAt
  exact isCylindricalSurfaceWith_iff.mpr ⟨hv₀, e, he_cmd, he_prop⟩

/-- Existential form of `isCylindricalSurfaceWith_of_local_flat_frameConn_eq_zero` on a nonempty
open preconnected set `U`. -/
theorem isCylindricalSurfaceOn_of_local_flat_frameConn_eq_zero
    (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U)
    (hUp : IsPreconnected U) (hUne : U.Nonempty)
    (hnonumb : ∀ y ∈ U, ¬ IsSurfaceUmbilicAt I Φ N y)
    (hK0 : ∀ y ∈ U, surfaceGaussCurvature I Φ N y = 0)
    (hloc : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ e₁ e₂ : Π y : M, TangentSpace I y,
        CMDiff[W] ∞ (T% e₁) ∧ CMDiff[W] ∞ (T% e₂) ∧
        (∀ y ∈ W, Orthonormal ℝ ![e₁ y, e₂ y]) ∧
        (∀ y ∈ W, surfaceShapeOp I Φ N y (e₂ y) = 0 ∧ frameConn I e₁ e₂ e₁ y = 0)) :
    IsCylindricalSurfaceOn I Φ U := by
  obtain ⟨y₀, hy₀⟩ := hUne
  obtain ⟨W, _, hy₀W, _, e₁, e₂, _, _, horth, hflat⟩ := hloc y₀ hy₀
  let v₀ := mvfderiv I Φ y₀ (e₂ y₀)
  have hv₀ : ‖v₀‖ = 1 := by
    rw [← PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv Φ y₀ (e₂ y₀),
      hΦ.isIsometricImmersion.norm_mfderiv y₀ (e₂ y₀)]
    simpa using (horth y₀ hy₀W).1 1
  exact isCylindricalSurfaceOn_iff.mpr ⟨v₀,
    isCylindricalSurfaceWith_of_local_flat_frameConn_eq_zero hdim hΦ hN hU hUp hy₀
      hnonumb hK0 hloc hv₀ ⟨e₂ y₀, rfl, (hflat y₀ hy₀W).1⟩⟩

end CylindricalRigidity

/-! ### 3. Cylindrical Surface with Constant Nonzero Mean Curvature is a Circular Cylinder -/

section CircularCylinderRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A cylindrical surface on an open preconnected set `U` containing `y₀` with `K = 0` and
constant nonzero mean curvature `H₀ ≠ 0` lies on a circular cylinder of radius `|H₀|⁻¹` with
explicit axis point `p₀` and normal alignment `(Φ y - p₀) - ⟪Φ y - p₀, v₀⟫ v₀ = -H₀⁻¹ • N y`. -/
theorem isCircularCylinderWith_of_isCylindricalSurfaceWith_const_H_zero_K
    (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U)
    (hUp : IsPreconnected U) {y₀ : M} (hy₀ : y₀ ∈ U) {H₀ : ℝ} (hH₀ : H₀ ≠ 0)
    (hH : ∀ y ∈ U, surfaceMeanCurvature I Φ N y = H₀)
    (_hK : ∀ y ∈ U, surfaceGaussCurvature I Φ N y = 0)
    {v₀ : F} (hcyl : IsCylindricalSurfaceWith I Φ U v₀) :
    ∃ p₀ : F, IsCircularCylinderWith Φ U p₀ v₀ |H₀|⁻¹ ∧
      ∀ y ∈ U, (Φ y - p₀) - inner ℝ (Φ y - p₀) v₀ • v₀ = -H₀⁻¹ • N y := by
  obtain ⟨hv₀, e₀, he₀, hdΦe₀⟩ := isCylindricalSurfaceWith_iff.mp hcyl
  have hΦc : ContMDiff I 𝓘(ℝ, F) ∞ Φ := hΦ.isIsometricImmersion.contMDiff
  have hNc : ContMDiff I 𝓘(ℝ, F) ∞ N := IsUnitNormalField.contMDiff_ambient hN hΦc.continuous
  have he₀_norm : ∀ y ∈ U, ‖e₀ y‖ = 1 := fun y hy ↦ by
    rw [← hΦ.isIsometricImmersion.norm_mfderiv y (e₀ y), norm_mfderiv_eq_norm_mvfderiv,
      hdΦe₀ y hy, hv₀]
  have hSe₀_zero : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₀ y) = 0 := fun y hy ↦ by
    have he₀_md : MDiffAt (T% e₀) y :=
      ((he₀ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hev : (fun z ↦ mvfderiv I Φ z (e₀ z)) =ᶠ[𝓝 y] fun _ ↦ v₀ :=
      Filter.eventually_of_mem (hU.mem_nhds hy) hdΦe₀
    refine ext_inner_left ℝ fun w ↦ ?_
    have hgauss := euclidean_gauss_formula hΦ hN he₀_md w
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply] at hgauss
    have h_in := congrArg (fun z ↦ inner ℝ z (N y)) hgauss
    have htan : inner ℝ (mvfderiv I Φ y (leviCivitaConnection I M e₀ y w)) (N y) = 0 :=
      (real_inner_comm _ _).trans (inner_unitNormal_mvfderiv_eq_zero hN y _)
    have hN1 : inner ℝ (N y) (N y) = 1 := by
      rw [real_inner_self_eq_norm_sq, unitNormal_ambient_norm_eq_one hN y, one_pow]
    rw [inner_zero_left, inner_add_left, htan, zero_add, real_inner_smul_left, hN1, mul_one]
      at h_in
    rw [inner_zero_right, ← isSymmetric_surfaceShapeOp Φ N y w (e₀ y)]
    exact h_in.symm
  have hSw : ∀ y ∈ U, ∀ w : TangentSpace I y,
      surfaceShapeOp I Φ N y w = H₀ • (w - inner ℝ w (e₀ y) • e₀ y) := fun y hy w ↦ by
    let w₀ := w - inner ℝ w (e₀ y) • e₀ y
    have hw₀ : inner ℝ w₀ (e₀ y) = 0 := by
      simp only [w₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₀_norm y hy, one_pow, mul_one, sub_self]
    have hdec : w = w₀ + inner ℝ w (e₀ y) • e₀ y := by simp only [w₀, sub_add_cancel]
    have hSw₀ := surfaceShapeOp_orthogonal_eig_of_zero hdim (he₀_norm y hy) (hSe₀_zero y hy) hw₀
    rw [hH y hy] at hSw₀
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, hSw₀, hSe₀_zero y hy, smul_zero, add_zero]
  let L : F →L[ℝ] F := ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).flip v₀).smulRight v₀
  let h : M → F := fun y ↦ (Φ y + H₀⁻¹ • N y) - L (Φ y)
  have hh_smooth : ContMDiff I 𝓘(ℝ, F) ∞ h :=
    (hΦc.add ((contMDiff_const (I' := 𝓘(ℝ)) (c := H₀⁻¹)).smul hNc)).sub (L.contMDiff.comp hΦc)
  have hh_zero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F) h y = 0 := fun y hy ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext w
    have h1 : MDiffAt (fun z ↦ Φ z + H₀⁻¹ • N z) y :=
      ((hΦc y).add ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := H₀⁻¹)).smul (hNc y))).mdifferentiableAt
        (by simp)
    have h2 : MDiffAt (L ∘ Φ) y := (L.contMDiff.comp hΦc y).mdifferentiableAt (by simp)
    have hΦ_md : MDiffAt Φ y := (hΦc y).mdifferentiableAt (by simp)
    have hN_md : MDiffAt (H₀⁻¹ • N) y :=
      ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := H₀⁻¹)).smul (hNc y)).mdifferentiableAt (by simp)
    have hmvf : mvfderiv I h y =
        (mvfderiv I Φ y + mvfderiv I (H₀⁻¹ • N) y) - mvfderiv I (L ∘ Φ) y := by
      have hfun : h = (fun z ↦ Φ z + H₀⁻¹ • N z) - (L ∘ Φ) := rfl
      rw [hfun, mvfderiv_sub h1 h2, show (fun z ↦ Φ z + H₀⁻¹ • N z) = Φ + H₀⁻¹ • N from rfl,
        mvfderiv_add hΦ_md hN_md]
    change mvfderiv I h y w = 0
    rw [hmvf, sub_apply, add_apply, TauCeti.mvfderiv_const_smul_field, smul_apply,
      mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN y w, L.mvfderiv_comp_apply hΦ_md w]
    have hL_apply : L (mvfderiv I Φ y w) = inner ℝ w (e₀ y) • v₀ := by
      change inner ℝ (mvfderiv I Φ y w) v₀ • v₀ = inner ℝ w (e₀ y) • v₀
      rw [← hdΦe₀ y hy, ← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv Φ y w (e₀ y),
        hΦ.isIsometricImmersion.inner_mfderiv]
    rw [hL_apply, smul_neg, ← map_smul, ← sub_eq_add_neg, ← map_sub, hSw y hy w,
      smul_smul, inv_mul_cancel₀ hH₀, one_smul, sub_sub_cancel, map_smul, hdΦe₀ y hy, sub_self]
  let p₀ := h y₀
  have hh_const : ∀ y ∈ U, h y = p₀ := fun y hy ↦
    eqOn_const_of_mfderiv_eq_zero hU hUp (hh_smooth.mdifferentiable (by simp)).mdifferentiableOn
      hh_zero hy₀ hy
  have hp₀_orth : inner ℝ p₀ v₀ = 0 := by
    have hNy₀ : inner ℝ (N y₀) v₀ = 0 := by
      rw [← hdΦe₀ y₀ hy₀]; exact inner_unitNormal_mvfderiv_eq_zero hN y₀ (e₀ y₀)
    have hv₀1 : inner ℝ v₀ v₀ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
    change inner ℝ ((Φ y₀ + H₀⁻¹ • N y₀) - inner ℝ (Φ y₀) v₀ • v₀) v₀ = 0
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hNy₀, hv₀1, mul_zero, mul_one, add_zero, sub_self]
  have hdiff : ∀ y ∈ U, (Φ y - p₀) - inner ℝ (Φ y - p₀) v₀ • v₀ = -H₀⁻¹ • N y := fun y hy ↦ by
    have hinner : inner ℝ (Φ y - p₀) v₀ = inner ℝ (Φ y) v₀ := by
      rw [inner_sub_left, hp₀_orth, sub_zero]
    have hhy : Φ y + H₀⁻¹ • N y - inner ℝ (Φ y) v₀ • v₀ = p₀ := hh_const y hy
    rw [hinner]
    calc (Φ y - p₀) - inner ℝ (Φ y) v₀ • v₀
        = (Φ y - inner ℝ (Φ y) v₀ • v₀) - p₀ := by abel
      _ = (Φ y - inner ℝ (Φ y) v₀ • v₀) - (Φ y + H₀⁻¹ • N y - inner ℝ (Φ y) v₀ • v₀) := by
            rw [hhy]
      _ = -H₀⁻¹ • N y := by rw [neg_smul]; abel
  refine ⟨p₀, isCircularCylinderWith_iff.mpr ⟨hv₀, inv_pos.mpr (abs_pos.mpr hH₀), fun y hy ↦ ?_⟩,
    hdiff⟩
  rw [hdiff y hy, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
    unitNormal_ambient_norm_eq_one hN y, mul_one]

end CircularCylinderRigidity

/-! ### 4. Isoparametric Surface Rigidity and Classification in Euclidean Space -/

section IsoparametricClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma const_principalCurvatures_local_flat (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {H₀ K₀ : ℝ}
    {W : Set M} (hW : IsOpen W)
    (hHK : ∀ y ∈ W, surfaceMeanCurvature I Φ N y = H₀ ∧ surfaceGaussCurvature I Φ N y = K₀)
    {e₁ e₂ : Π y : M, TangentSpace I y} (he₁ : CMDiff[W] ∞ (T% e₁))
    (he₂ : CMDiff[W] ∞ (T% e₂)) (horth : ∀ y ∈ W, Orthonormal ℝ ![e₁ y, e₂ y])
    {κ₁ κ₂ : M → ℝ} (hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ κ₁ W) (hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ κ₂ W)
    (hlt : ∀ y ∈ W, κ₁ y < κ₂ y)
    (hS₁ : ∀ y ∈ W, surfaceShapeOp I Φ N y (e₁ y) = κ₁ y • e₁ y)
    (hS₂ : ∀ y ∈ W, surfaceShapeOp I Φ N y (e₂ y) = κ₂ y • e₂ y) :
    (∀ y ∈ W, κ₁ y + κ₂ y = H₀ ∧ κ₁ y * κ₂ y = K₀) ∧
      (∀ y ∈ W, frameConn I e₁ e₂ e₁ y = 0 ∧ frameConn I e₁ e₂ e₂ y = 0) ∧
      (W.Nonempty → K₀ = 0) := by
  have hsum_prod : ∀ y ∈ W, κ₁ y + κ₂ y = H₀ ∧ κ₁ y * κ₂ y = K₀ := fun y hy ↦ by
    have he₁_norm : ‖e₁ y‖ = 1 := by simpa using (horth y hy).1 0
    have he₂_norm : ‖e₂ y‖ = 1 := by simpa using (horth y hy).1 1
    have he₁₂ : inner ℝ (e₁ y) (e₂ y) = 0 := by
      simpa using (horth y hy).2 (by decide : (0 : Fin 2) ≠ 1)
    have hH : κ₁ y + κ₂ y = surfaceMeanCurvature I Φ N y := by
      rw [surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N y (horth y hy),
        hS₁ y hy, hS₂ y hy, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁_norm, he₂_norm]
      norm_num
    have hK : κ₁ y * κ₂ y = surfaceGaussCurvature I Φ N y := by
      rw [surfaceGaussCurvature_eq_of_orthonormal hdim Φ N y (horth y hy),
        hS₁ y hy, hS₂ y hy, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁_norm, he₂_norm, he₁₂]
      norm_num
    exact ⟨hH.trans (hHK y hy).1, hK.trans (hHK y hy).2⟩
  have hκ_const : ∀ y ∈ W,
      κ₁ y = (H₀ - Real.sqrt (H₀ ^ 2 - 4 * K₀)) / 2 ∧
      κ₂ y = (H₀ + Real.sqrt (H₀ ^ 2 - 4 * K₀)) / 2 := fun y hy ↦ by
    obtain ⟨hs, hp⟩ := hsum_prod y hy
    have hsq : (κ₂ y - κ₁ y) ^ 2 = H₀ ^ 2 - 4 * K₀ := by
      rw [← hs, ← hp]; ring
    have hdiff : κ₂ y - κ₁ y = Real.sqrt (H₀ ^ 2 - 4 * K₀) := by
      rw [← hsq, Real.sqrt_sq (sub_pos.mpr (hlt y hy)).le]
    constructor <;> linarith
  have hconn : ∀ y ∈ W, frameConn I e₁ e₂ e₁ y = 0 ∧ frameConn I e₁ e₂ e₂ y = 0 := fun y hy ↦ by
    have hκ₁_ev : κ₁ =ᶠ[𝓝 y] fun _ ↦ (H₀ - Real.sqrt (H₀ ^ 2 - 4 * K₀)) / 2 :=
      Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ (hκ_const z hz).1
    have hκ₂_ev : κ₂ =ᶠ[𝓝 y] fun _ ↦ (H₀ + Real.sqrt (H₀ ^ 2 - 4 * K₀)) / 2 :=
      Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ (hκ_const z hz).2
    have hdk₁ : frameDeriv I κ₁ e₂ y = 0 := by
      rw [frameDeriv_congr_of_eventuallyEq e₂ hκ₁_ev, frameDeriv_const]
    have hdk₂ : frameDeriv I κ₂ e₁ y = 0 := by
      rw [frameDeriv_congr_of_eventuallyEq e₁ hκ₂_ev, frameDeriv_const]
    have hcod₁ := principal_frame_codazzi_fst hdim hΦ hN hW he₁ he₂ horth hκ₁ hκ₂ hS₁ hS₂ hy
    have hcod₂ := principal_frame_codazzi_snd hdim hΦ hN hW he₁ he₂ horth hκ₁ hκ₂ hS₁ hS₂ hy
    rw [hdk₁] at hcod₁
    rw [hdk₂] at hcod₂
    have hne : κ₁ y - κ₂ y ≠ 0 := sub_ne_zero.mpr (hlt y hy).ne
    exact ⟨(mul_eq_zero.mp hcod₁.symm).resolve_left hne,
      (mul_eq_zero.mp hcod₂.symm).resolve_left hne⟩
  have hK0 : W.Nonempty → K₀ = 0 := fun ⟨y, hy⟩ ↦ by
    have hω₁_ev : frameConn I e₁ e₂ e₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ (hconn z hz).1
    have hω₂_ev : frameConn I e₁ e₂ e₂ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ (hconn z hz).2
    have hG := orthonormal_frame_gaussCurvature hdim hΦ hN hW he₁ he₂ horth hy
    rw [(hHK y hy).2, frameDeriv_congr_of_eventuallyEq e₁ hω₂_ev,
      frameDeriv_congr_of_eventuallyEq e₂ hω₁_ev, frameDeriv_const, frameDeriv_const,
      (hconn y hy).1, (hconn y hy).2] at hG
    linarith
  exact ⟨hsum_prod, hconn, hK0⟩

/-- **Isoparametric surface rigidity in Euclidean space**: on a nonempty open preconnected subset
`U` of a `2`-dimensional hypersurface immersed in `F` with constant mean curvature `H₀` and constant
Gauss curvature `K₀`, the surface is either planar (`H₀ = K₀ = 0`), spherical (`K₀ > 0`,
`H₀² = 4 K₀`), or a circular cylinder (`H₀ ≠ 0`, `K₀ = 0`). -/
theorem isoparametric_surface_rigidity (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) (hUp : IsPreconnected U) (hUne : U.Nonempty)
    {H₀ K₀ : ℝ}
    (hHK : ∀ y ∈ U, surfaceMeanCurvature I Φ N y = H₀ ∧ surfaceGaussCurvature I Φ N y = K₀) :
    (H₀ = 0 ∧ K₀ = 0 ∧ (∀ y ∈ U, surfaceShapeOp I Φ N y = 0) ∧ IsPlanarSurfaceOn Φ U) ∨
      (0 < K₀ ∧ H₀ ^ 2 = 4 * K₀ ∧ ∃ c : F,
        IsSphericalSurfaceCenteredAt Φ U c |(H₀ / 2)|⁻¹ ∧
        (∀ y ∈ U, Φ y + (H₀ / 2)⁻¹ • N y = c) ∧
        (∀ y ∈ U, surfaceShapeOp I Φ N y = (H₀ / 2) • LinearMap.id)) ∨
      (H₀ ≠ 0 ∧ K₀ = 0 ∧ ∃ p₀ v₀ : F,
        IsCircularCylinderWith Φ U p₀ v₀ |H₀|⁻¹ ∧
        IsCylindricalSurfaceWith I Φ U v₀ ∧
        (∀ y ∈ U, (Φ y - p₀) - inner ℝ (Φ y - p₀) v₀ • v₀ = -H₀⁻¹ • N y)) := by
  obtain ⟨y₀, hy₀⟩ := hUne
  by_cases hdisc : H₀ ^ 2 = 4 * K₀
  · have humb : ∀ y ∈ U, IsSurfaceUmbilicAt I Φ N y := fun y hy ↦
      (isSurfaceUmbilicAt_iff_discriminant_eq_zero hdim Φ N y).mpr (by
        rw [(hHK y hy).1, (hHK y hy).2, hdisc])
    rcases totally_umbilic_rigidity hdim hΦ hN hU hUp humb with
        ⟨hS0, hpl⟩ | ⟨κ₀, hκ₀, c, hsph, hc_eq, hSκ⟩
    · refine Or.inl ⟨?_, ?_, hS0, hpl⟩
      · rw [← (hHK y₀ hy₀).1, surfaceMeanCurvature_def, hS0 y₀ hy₀, map_zero]
      · rw [← (hHK y₀ hy₀).2, surfaceGaussCurvature_def, hS0 y₀ hy₀, ← zero_smul ℝ LinearMap.id,
          LinearMap.det_smul, TauCeti.finrank_tangentSpace, hdim]
        norm_num
    · have hκ₀_eq : κ₀ = H₀ / 2 := by
        have htr : H₀ = κ₀ * 2 := by
          rw [← (hHK y₀ hy₀).1, surfaceMeanCurvature_def, hSκ y₀ hy₀, map_smul, LinearMap.trace_id,
            TauCeti.finrank_tangentSpace, hdim, smul_eq_mul]
          norm_num
        linarith
      subst hκ₀_eq
      have hK_pos : 0 < K₀ := by
        have hsq : 0 < (H₀ / 2) ^ 2 := sq_pos_of_ne_zero hκ₀
        linarith
      exact Or.inr (Or.inl ⟨hK_pos, hdisc, c, hsph, hc_eq, hSκ⟩)
  · have hnonumb : ∀ y ∈ U, ¬ IsSurfaceUmbilicAt I Φ N y := fun y hy humb ↦ hdisc (by
      have hd := (isSurfaceUmbilicAt_iff_discriminant_eq_zero hdim Φ N y).mp humb
      rw [(hHK y hy).1, (hHK y hy).2] at hd
      exact hd.symm)
    have hK0 : K₀ = 0 := by
      obtain ⟨V, hV, hy₀V, e₁, e₂, κ₁, κ₂, he₁, he₂, hκ₁, hκ₂, hframe⟩ :=
        exists_orthonormal_principal_frame_of_not_isSurfaceUmbilicAt hdim hΦ hN (hnonumb y₀ hy₀)
      let W := U ∩ V
      have hW : IsOpen W := hU.inter hV
      have hy₀W : y₀ ∈ W := ⟨hy₀, hy₀V⟩
      have hsub := const_principalCurvatures_local_flat hdim hΦ hN hW
        (fun y hy ↦ hHK y hy.1) (he₁.mono Set.inter_subset_right)
        (he₂.mono Set.inter_subset_right) (fun y hy ↦ (hframe y hy.2).1)
        (hκ₁.mono Set.inter_subset_right) (hκ₂.mono Set.inter_subset_right)
        (fun y hy ↦ (hframe y hy.2).2.1) (fun y hy ↦ (hframe y hy.2).2.2.1)
        (fun y hy ↦ (hframe y hy.2).2.2.2)
      exact hsub.2.2 ⟨y₀, hy₀W⟩
    have hH₀ : H₀ ≠ 0 := fun h0 ↦ hdisc (by rw [h0, hK0]; ring)
    have hloc : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        ∃ e₁ e₂ : Π y : M, TangentSpace I y,
          CMDiff[W] ∞ (T% e₁) ∧ CMDiff[W] ∞ (T% e₂) ∧
          (∀ y ∈ W, Orthonormal ℝ ![e₁ y, e₂ y]) ∧
          (∀ y ∈ W, surfaceShapeOp I Φ N y (e₂ y) = 0 ∧ frameConn I e₁ e₂ e₁ y = 0) := by
      intro x hx
      obtain ⟨V, hV, hxV, e₁, e₂, κ₁, κ₂, he₁, he₂, hκ₁, hκ₂, hframe⟩ :=
        exists_orthonormal_principal_frame_of_not_isSurfaceUmbilicAt hdim hΦ hN (hnonumb x hx)
      let W := U ∩ V
      have hW : IsOpen W := hU.inter hV
      have hxW : x ∈ W := ⟨hx, hxV⟩
      have he₁W : CMDiff[W] ∞ (T% e₁) := he₁.mono Set.inter_subset_right
      have he₂W : CMDiff[W] ∞ (T% e₂) := he₂.mono Set.inter_subset_right
      have horthW : ∀ y ∈ W, Orthonormal ℝ ![e₁ y, e₂ y] := fun y hy ↦ (hframe y hy.2).1
      have hflat := const_principalCurvatures_local_flat hdim hΦ hN hW
        (fun y hy ↦ hHK y hy.1) he₁W he₂W horthW (hκ₁.mono Set.inter_subset_right)
        (hκ₂.mono Set.inter_subset_right) (fun y hy ↦ (hframe y hy.2).2.1)
        (fun y hy ↦ (hframe y hy.2).2.2.1) (fun y hy ↦ (hframe y hy.2).2.2.2)
      by_cases hHpos : 0 < H₀
      · refine ⟨W, hW, hxW, Set.inter_subset_left, e₂, e₁, he₂W, he₁W, fun y hy ↦ ?_,
            fun y hy ↦ ?_⟩
        · exact orthonormal_two_of_ne (by simpa using (horthW y hy).1 1)
            (by simpa using (horthW y hy).1 0)
            (by simpa using (horthW y hy).2 (by decide : (1 : Fin 2) ≠ 0))
        · obtain ⟨hs, hp⟩ := hflat.1 y hy
          rw [hK0] at hp
          have hlt := (hframe y hy.2).2.1
          have hκ₁_zero : κ₁ y = 0 := by
            rcases mul_eq_zero.mp hp with h1 | h2
            · exact h1
            · exfalso; linarith
          refine ⟨?_, ?_⟩
          · rw [(hframe y hy.2).2.2.1, hκ₁_zero, zero_smul]
          · rw [frameConn_antisymm hW he₂W he₁W
                (fun z hz ↦ by simpa using (horthW z hz).2 (by decide : (1 : Fin 2) ≠ 0)) e₂ hy,
              (hflat.2.1 y hy).2, neg_zero]
      · have hHneg : H₀ < 0 := lt_of_le_of_ne (not_lt.mp hHpos) hH₀
        refine ⟨W, hW, hxW, Set.inter_subset_left, e₁, e₂, he₁W, he₂W, horthW, fun y hy ↦ ?_⟩
        obtain ⟨hs, hp⟩ := hflat.1 y hy
        rw [hK0] at hp
        have hlt := (hframe y hy.2).2.1
        have hκ₂_zero : κ₂ y = 0 := by
          rcases mul_eq_zero.mp hp with h1 | h2
          · exfalso; linarith
          · exact h2
        exact ⟨by rw [(hframe y hy.2).2.2.2, hκ₂_zero, zero_smul], (hflat.2.1 y hy).1⟩
    obtain ⟨v₀, hcyl⟩ := isCylindricalSurfaceOn_iff.mp
      (isCylindricalSurfaceOn_of_local_flat_frameConn_eq_zero hdim hΦ hN hU hUp
        ⟨y₀, hy₀⟩ hnonumb (fun y hy ↦ (hHK y hy).2.trans hK0) hloc)
    obtain ⟨p₀, hc, hdiff⟩ := isCircularCylinderWith_of_isCylindricalSurfaceWith_const_H_zero_K
      hdim hΦ hN hU hUp hy₀ hH₀ (fun y hy ↦ (hHK y hy).1)
      (fun y hy ↦ (hHK y hy).2.trans hK0) hcyl
    exact Or.inr (Or.inr ⟨hH₀, hK0, p₀, v₀, hc, hcyl, hdiff⟩)

/-- **Classification of isoparametric surfaces in Euclidean space**: every nonempty
`2`-dimensional isoparametric hypersurface `Φ : M → F` is globally a plane, a sphere, or a
circular cylinder. -/
theorem isoparametric_hypersurface_classification (hdim : Module.finrank ℝ E = 2) [Nonempty M]
    {Φ : M → F} (hiso : IsIsoparametricHypersurface I 𝓘(ℝ, F) Φ) :
    IsPlanarSurfaceOn Φ Set.univ ∨ IsSphericalSurfaceOn Φ Set.univ ∨
      IsCircularCylinderOn Φ Set.univ := by
  obtain ⟨g, lam, m, hisoW⟩ := isIsoparametricHypersurface_iff.mp hiso
  obtain ⟨hpre, hΦ, N₀, hN₀, hconst⟩ := isIsoparametricHypersurfaceWith_iff.mp hisoW
  obtain ⟨hlam_inj, hm_pos, hmult, hmsum⟩ := hasConstantPrincipalCurvatures_iff.mp hconst
  let N : M → F := fun x ↦ NormedSpace.fromTangentSpace (Φ x) (N₀ x)
  have hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N := hN₀
  have hS_eq : ∀ x : M, surfaceShapeOp I Φ N x = immersionShapeOperator I 𝓘(ℝ, F) Φ x (N₀ x) :=
    fun x ↦ by rw [surfaceShapeOp_def]; rfl
  have hg_le : g ≤ 2 := by
    have h1 : g ≤ ∑ i : Fin g, m i := by
      calc g = ∑ _ : Fin g, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin g, m i := Finset.sum_le_sum fun i _ ↦ hm_pos i
    linarith [hmsum]
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    subst hg0
    simp [hdim] at hmsum
  have hHK_const : ∃ H₀ K₀ : ℝ, ∀ y : M,
      surfaceMeanCurvature I Φ N y = H₀ ∧ surfaceGaussCurvature I Φ N y = K₀ := by
    have hg12 : g = 1 ∨ g = 2 := by omega
    rcases hg12 with rfl | rfl
    · refine ⟨2 * lam 0, (lam 0) ^ 2, fun y ↦ ?_⟩
      have hSy : surfaceShapeOp I Φ N y = lam 0 • LinearMap.id :=
        (hS_eq y).trans (immersionShapeOperator_eq_smul_id_of_g_eq_one hconst y)
      refine ⟨?_, ?_⟩
      · rw [surfaceMeanCurvature_def, hSy, map_smul, LinearMap.trace_id,
          TauCeti.finrank_tangentSpace, hdim, smul_eq_mul]
        norm_num; ring
      · rw [surfaceGaussCurvature_def, hSy, LinearMap.det_smul, LinearMap.det_id,
          TauCeti.finrank_tangentSpace, hdim, mul_one]
    · have hm01 : m 0 = 1 ∧ m 1 = 1 := by
        have hm0 := hm_pos 0
        have hm1 := hm_pos 1
        have hsum : m 0 + m 1 = 2 := by
          simpa [Fin.sum_univ_two, hdim] using hmsum
        omega
      refine ⟨lam 0 + lam 1, lam 0 * lam 1, fun y ↦ ?_⟩
      have heig_unit (i : Fin 2) :
          ∃ u : TangentSpace I y, ‖u‖ = 1 ∧ surfaceShapeOp I Φ N y u = lam i • u := by
        have hfr : Module.finrank ℝ (principalCurvatureSubspace I 𝓘(ℝ, F) Φ N₀ y (lam i)) = 1 := by
          rw [← principalCurvatureMult_def, hmult y i]
          fin_cases i <;> [exact hm01.1; exact hm01.2]
        have : Nontrivial (principalCurvatureSubspace I 𝓘(ℝ, F) Φ N₀ y (lam i)) :=
          Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
        obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne
          (0 : principalCurvatureSubspace I 𝓘(ℝ, F) Φ N₀ y (lam i))
        have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
        refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv_ne, ?_⟩
        have hSv : surfaceShapeOp I Φ N y v = lam i • v := by
          simpa [hS_eq y, principalCurvatureSubspace_def, Module.End.mem_eigenspace_iff] using hv
        rw [map_smul, hSv, smul_comm]
      obtain ⟨u₀, hu₀_norm, hSu₀⟩ := heig_unit 0
      obtain ⟨u₁, hu₁_norm, hSu₁⟩ := heig_unit 1
      have hu₀₁ : inner ℝ u₀ u₁ = 0 := by
        have hsym := isSymmetric_surfaceShapeOp Φ N y u₀ u₁
        rw [hSu₀, hSu₁, real_inner_smul_left, real_inner_smul_right] at hsym
        have hne : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne (by decide))
        exact (mul_eq_zero.mp (by linarith)).resolve_left hne
      have horth := orthonormal_two_of_ne hu₀_norm hu₁_norm hu₀₁
      refine ⟨?_, ?_⟩
      · rw [surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N y horth, hSu₀, hSu₁,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu₀_norm, hu₁_norm]
        norm_num
      · rw [surfaceGaussCurvature_eq_of_orthonormal hdim Φ N y horth, hSu₀, hSu₁,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, hu₁_norm, hu₀₁]
        norm_num
  obtain ⟨H₀, K₀, hHK⟩ := hHK_const
  have hpre_univ : IsPreconnected (Set.univ : Set M) := PreconnectedSpace.isPreconnected_univ
  rcases isoparametric_surface_rigidity hdim hΦ hN isOpen_univ hpre_univ Set.univ_nonempty
      (fun y _ ↦ hHK y) with
      ⟨_, _, _, hpl⟩ | ⟨_, _, c, hsph, _, _⟩ | ⟨_, _, p₀, v₀, hcyl, _, _⟩
  · exact Or.inl hpl
  · exact Or.inr (Or.inl hsph.isSphericalSurfaceOn)
  · exact Or.inr (Or.inr hcyl.isCircularCylinderOn)

end IsoparametricClassification

end RiemannianSurface

end
