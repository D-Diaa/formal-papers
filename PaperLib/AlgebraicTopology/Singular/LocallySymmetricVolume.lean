/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.SimplicialVolume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Simplicial Volume of Closed Locally Symmetric Spaces of Non-Compact Type

This module establishes the curvature-transfer infrastructure for locally symmetric Riemannian
manifolds, their products, and `(Isom X, X)`-quotients, and formalizes the **Lafont–Schmidt (2006)
Simplicial Volume Positivity Theorem** as a single general published `megatheorem` in all
dimensions `n ≥ 2`, together with its `(Isom X, X)`-quotient corollaries and private
standard-Lean-axioms sharpness witnesses.

## Main definitions and results

* `PaperLib.AlgebraicTopology.Singular.mfderiv_derivCurvatureTensor_of_isLocalRiemannianIsometry`:
  naturality of the covariant derivative `∇R` of the Riemann curvature tensor under local
  Riemannian isometries.
* `PaperLib.AlgebraicTopology.Singular.hasParallelCurvature_leviCivitaConnection_prod`,
  `sectionalCurvature_leviCivitaConnection_prod_le_zero`,
  `ricciTensor_leviCivitaConnection_prod_neg`: preservation of local symmetry (`∇R = 0`),
  non-positive sectional curvature (`K ≤ 0`), and strictly negative Ricci curvature (`Ric < 0`)
  under Riemannian products.
* `PaperLib.AlgebraicTopology.Singular.hasParallelCurvature_contMDiffChartRiemannianMetric`,
  `sectionalCurvature_contMDiffChartRiemannianMetric_le_zero`,
  `ricciTensor_contMDiffChartRiemannianMetric_neg`: transfer of local symmetry, `K ≤ 0`, and
  `Ric < 0` from a Riemannian model space `X` to any `(Isom X, X)`-manifold.
* `PaperLib.AlgebraicTopology.Singular.exists_homologicalOrientation_of_homeomorph`: transport of a
  homological orientation and preservation of simplicial volume across a homeomorphism between
  manifolds modeled on equal-dimension finite-dimensional real normed spaces.
* `PaperLib.AlgebraicTopology.Singular.lafontSchmidt06_simplicialVolume_pos_of_locallySymmetric`:
  **Lafont–Schmidt (2006, Main Theorem)** — every closed, connected, oriented smooth Riemannian
  manifold `(M, g)` of dimension `n ≥ 2` with parallel curvature tensor (`∇R = 0`), non-positive
  sectional curvature (`K ≤ 0`), and strictly negative Ricci curvature (`Ric < 0`) has strictly
  positive simplicial volume `0 < ‖M‖`.
* `PaperLib.AlgebraicTopology.Singular.simplicialVolume_pos_of_isomQuotient_locallySymmetric`,
  `simplicialVolume_pos_of_isomQuotient_locallySymmetric_prod`,
  `simplicialVolume_pos_of_isomQuotient_upperHalfSpace`,
  `simplicialVolume_pos_of_isomQuotient_upperHalfSpace_prod`:
  quotient corollaries deriving `0 < ‖M‖` for closed connected oriented manifolds homeomorphic to
  free, properly discontinuous isometric quotients of locally symmetric non-compact-type models,
  real hyperbolic spaces, and their Riemannian products.

## Implementation notes

Corresponds 1-to-1.

## References

* J.-F. Lafont and B. Schmidt, *Simplicial volume of closed locally symmetric spaces of non-compact
  type*, *Acta Math.* **197** (2006), no. 1, 129–143, Main Theorem,
  `doi:10.1007/s11511-006-0009-1`, `MR2285319`.
* M. Gromov, *Volume and bounded cohomology*, *Publ. Math. Inst. Hautes Études Sci.* **56**
  (1982), 5–99, §0.2, `doi:10.5802/pmihes.3`.
* R. Frigerio, *Bounded Cohomology of Discrete Groups*, *Math. Surveys Monogr.* **227**, AMS
  (2017), Chapter 7 & Theorem 7.4, `doi:10.1090/surv/227`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., *Grad. Texts in Math.* **176**,
  Springer (2018), Chapter 7 (locally symmetric spaces and naturality of curvature).
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

namespace PaperLib

namespace AlgebraicTopology.Singular

/-! ### 1. Naturality of Parallel Curvature Under Local Riemannian Isometries -/

section LocalIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Naturality of `∇R` under local Riemannian isometries**: for any local Riemannian isometry
`f : M → N`, the differential `df_x` intertwines `(∇_v R)(u, w) s` on `M` with
`(∇_{df_x v} R)(df_x u, df_x w) (df_x s)` on `N`. -/
theorem mfderiv_derivCurvatureTensor_of_isLocalRiemannianIsometry {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) (x : M) (v u w s : TangentSpace I x) :
    mfderiv I J f x ((leviCivitaConnection I M).derivCurvatureTensor
        (leviCivitaConnection I M) x v u w s) =
      (leviCivitaConnection J N).derivCurvatureTensor (leviCivitaConnection J N) (f x)
        (mfderiv I J f x v) (mfderiv I J f x u) (mfderiv I J f x w) (mfderiv I J f x s) := by
  obtain ⟨X, hX, hXv, hXf⟩ := hf.exists_contMDiff_mpullback_apply_eq v
  obtain ⟨Y, hY, hYu, hYf⟩ := hf.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨Z, hZ, hZw, hZf⟩ := hf.exists_contMDiff_mpullback_apply_eq w
  obtain ⟨W, hW, hWs, hWf⟩ := hf.exists_contMDiff_mpullback_apply_eq s
  have hX' := hf.contMDiff_mpullback hX
  have hY' := hf.contMDiff_mpullback hY
  have hZ' := hf.contMDiff_mpullback hZ
  have hW' := hf.contMDiff_mpullback hW
  rw [← hXf, ← hYf, ← hZf, ← hWf, ← hXv, ← hYu, ← hZw, ← hWs]
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ x hX' hY' hZ' hW',
    derivCurvatureTensor_apply_eq_curvatureOperator _ _ (f x) hX hY hZ hW]
  have hR := hf.curvatureOperator_mpullback hY hZ hW
  have hRYZ := ((leviCivitaConnection J N).contMDiff_curvatureOperator hY hZ hW).mdifferentiable
    (by simp) (f x)
  have hXY : (fun y ↦ leviCivitaConnection I M (mpullback I J f Y) y (mpullback I J f X y)) =
      mpullback I J f (fun y ↦ leviCivitaConnection J N Y y (X y)) :=
    funext fun y ↦ hf.leviCivitaConnection_mpullback_apply_mpullback
      (hY.mdifferentiable (by simp) (f y))
  have hXZ : (fun y ↦ leviCivitaConnection I M (mpullback I J f Z) y (mpullback I J f X y)) =
      mpullback I J f (fun y ↦ leviCivitaConnection J N Z y (X y)) :=
    funext fun y ↦ hf.leviCivitaConnection_mpullback_apply_mpullback
      (hZ.mdifferentiable (by simp) (f y))
  have hXW : (fun y ↦ leviCivitaConnection I M (mpullback I J f W) y (mpullback I J f X y)) =
      mpullback I J f (fun y ↦ leviCivitaConnection J N W y (X y)) :=
    funext fun y ↦ hf.leviCivitaConnection_mpullback_apply_mpullback
      (hW.mdifferentiable (by simp) (f y))
  have hXYs : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection J N Y y (X y))) :=
    (leviCivitaConnection J N).contMDiff_apply hX (by simpa using hY)
  have hXZs : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection J N Z y (X y))) :=
    (leviCivitaConnection J N).contMDiff_apply hX (by simpa using hZ)
  have hXWs : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection J N W y (X y))) :=
    (leviCivitaConnection J N).contMDiff_apply hX (by simpa using hW)
  rw [hR, hXY, hXZ, hXW, map_sub, map_sub, map_sub,
    hf.mfderiv_leviCivitaConnection_mpullback hRYZ, hf.mfderiv_apply_mpullback,
    hf.mfderiv_curvatureOperator_mpullback hXYs hZ hW x,
    hf.mfderiv_curvatureOperator_mpullback hY hXZs hW x,
    hf.mfderiv_curvatureOperator_mpullback hY hZ hXWs x]

end LocalIsometry

/-! ### 2. Products of Locally Symmetric Non-Positively Curved Manifolds -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Parallel curvature of a Riemannian product**: if `M` and `N` have parallel curvature tensors
(`∇R = 0`), then so does their Riemannian product `M × N`. -/
theorem hasParallelCurvature_leviCivitaConnection_prod
    (hM : (leviCivitaConnection I M).HasParallelCurvature)
    (hN : (leviCivitaConnection J N).HasParallelCurvature) :
    (leviCivitaConnection (I.prod J) (M × N)).HasParallelCurvature := by
  rw [hasParallelCurvature_iff]
  intro p
  ext v u w s
  set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  obtain ⟨X₁, hX₁, hX₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e v).1
  obtain ⟨X₂, hX₂, hX₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e v).2
  obtain ⟨Y₁, hY₁, hY₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e u).1
  obtain ⟨Y₂, hY₂, hY₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e u).2
  obtain ⟨Z₁, hZ₁, hZ₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e w).1
  obtain ⟨Z₂, hZ₂, hZ₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e w).2
  obtain ⟨W₁, hW₁, hW₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e s).1
  obtain ⟨W₂, hW₂, hW₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e s).2
  have hval {A₁ : Π x : M, TangentSpace I x} {A₂ : Π y : N, TangentSpace J y}
      {t : TangentSpace (I.prod J) p} (h₁ : A₁ p.1 = (e t).1) (h₂ : A₂ p.2 = (e t).2) :
      TauCeti.Manifold.prodVectorField A₁ A₂ p = t := by
    apply e.injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, h₁, h₂]
  have hcov {A₁ B₁ : Π x : M, TangentSpace I x} {A₂ B₂ : Π y : N, TangentSpace J y}
      (hA₁ : CMDiff ∞ (T% A₁)) (hA₂ : CMDiff ∞ (T% A₂)) :
      (fun q ↦ leviCivitaConnection (I.prod J) (M × N)
          (TauCeti.Manifold.prodVectorField A₁ A₂) q
          (TauCeti.Manifold.prodVectorField B₁ B₂ q)) =
        TauCeti.Manifold.prodVectorField
          (fun x ↦ leviCivitaConnection I M A₁ x (B₁ x))
          (fun y ↦ leviCivitaConnection J N A₂ y (B₂ y)) :=
    funext fun q ↦ TauCeti.Manifold.leviCivitaConnection_prodVectorField
      ((hA₁ q.1).mdifferentiableAt (by simp)) ((hA₂ q.2).mdifferentiableAt (by simp))
  have hR₁ := (leviCivitaConnection I M).contMDiff_curvatureOperator hY₁ hZ₁ hW₁
  have hR₂ := (leviCivitaConnection J N).contMDiff_curvatureOperator hY₂ hZ₂ hW₂
  have hXY₁ := (leviCivitaConnection I M).contMDiff_apply hX₁ (by simpa using hY₁)
  have hXY₂ := (leviCivitaConnection J N).contMDiff_apply hX₂ (by simpa using hY₂)
  have hXZ₁ := (leviCivitaConnection I M).contMDiff_apply hX₁ (by simpa using hZ₁)
  have hXZ₂ := (leviCivitaConnection J N).contMDiff_apply hX₂ (by simpa using hZ₂)
  have hXW₁ := (leviCivitaConnection I M).contMDiff_apply hX₁ (by simpa using hW₁)
  have hXW₂ := (leviCivitaConnection J N).contMDiff_apply hX₂ (by simpa using hW₂)
  rw [← hval hX₁p hX₂p, ← hval hY₁p hY₂p, ← hval hZ₁p hZ₂p, ← hval hW₁p hW₂p]
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p
      (TauCeti.Manifold.contMDiff_prodVectorField hX₁ hX₂)
      (TauCeti.Manifold.contMDiff_prodVectorField hY₁ hY₂)
      (TauCeti.Manifold.contMDiff_prodVectorField hZ₁ hZ₂)
      (TauCeti.Manifold.contMDiff_prodVectorField hW₁ hW₂)]
  rw [TauCeti.Manifold.curvatureOperator_leviCivitaConnection_prodVectorField
      hY₁ hZ₁ hW₁ hY₂ hZ₂ hW₂,
    hcov hY₁ hY₂, hcov hZ₁ hZ₂, hcov hW₁ hW₂,
    TauCeti.Manifold.curvatureOperator_leviCivitaConnection_prodVectorField
      hXY₁ hZ₁ hW₁ hXY₂ hZ₂ hW₂,
    TauCeti.Manifold.curvatureOperator_leviCivitaConnection_prodVectorField
      hY₁ hXZ₁ hW₁ hY₂ hXZ₂ hW₂,
    TauCeti.Manifold.curvatureOperator_leviCivitaConnection_prodVectorField
      hY₁ hZ₁ hXW₁ hY₂ hZ₂ hXW₂]
  apply e.injective
  simp only [LinearMap.zero_apply]
  rw [map_zero, map_sub, map_sub, map_sub,
    TauCeti.Manifold.leviCivitaConnection_prodVectorField
      ((hR₁ p.1).mdifferentiableAt (by simp)) ((hR₂ p.2).mdifferentiableAt (by simp))]
  simp only [e, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, Prod.mk_sub_mk]
  have h1 := congr($((hasParallelCurvature_iff _).1 hM p.1) (X₁ p.1) (Y₁ p.1) (Z₁ p.1) (W₁ p.1))
  have h2 := congr($((hasParallelCurvature_iff _).1 hN p.2) (X₂ p.2) (Y₂ p.2) (Z₂ p.2) (W₂ p.2))
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p.1 hX₁ hY₁ hZ₁ hW₁] at h1
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p.2 hX₂ hY₂ hZ₂ hW₂] at h2
  simp only [LinearMap.zero_apply] at h1 h2
  exact Prod.ext h1 h2

/-- **Non-positive sectional curvature of a Riemannian product**: if `M` and `N` have non-positive
sectional curvature, then so does their Riemannian product `M × N`. -/
theorem sectionalCurvature_leviCivitaConnection_prod_le_zero
    (hM : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (hN : ∀ (y : N) (u v : TangentSpace J y), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) y u v ≤ 0)
    (p : M × N) (u v : TangentSpace (I.prod J) p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I.prod J)) p u v ≤ 0 := by
  revert u v huv
  rw [forall_sectionalCurvature_le_iff] at *
  intro u v
  set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  set eL := TauCeti.Manifold.tangentSpaceProdLinearIsometryEquiv (I := I) (J := J) p
  have he : ∀ t, WithLp.ofLp (eL t) = e t := fun t ↦ by
    rw [TauCeti.Manifold.tangentSpaceProdLinearIsometryEquiv_apply]
  have hinner :
      inner ℝ ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p u v v) u =
        inner ℝ ((leviCivitaConnection I M).curvatureTensor p.1 (e u).1 (e v).1 (e v).1) (e u).1 +
          inner ℝ ((leviCivitaConnection J N).curvatureTensor p.2 (e u).2 (e v).2 (e v).2)
            (e u).2 := by
    rw [← eL.inner_map_map, WithLp.prod_inner_apply]
    change inner ℝ (WithLp.ofLp (eL _)).1 (WithLp.ofLp (eL u)).1 +
        inner ℝ (WithLp.ofLp (eL _)).2 (WithLp.ofLp (eL u)).2 = _
    rw [he, he,
      TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]
  rw [zero_mul, hinner]
  have h1 := (forall_sectionalCurvature_le_iff _ _ p.1 0).1 (hM p.1) (e u).1 (e v).1
  have h2 := (forall_sectionalCurvature_le_iff _ _ p.2 0).1 (hN p.2) (e u).2 (e v).2
  rw [zero_mul] at h1 h2
  linarith

/-- **Strictly negative Ricci curvature of a Riemannian product**: if `M` and `N` both have
strictly negative Ricci curvature, then so does their Riemannian product `M × N`. -/
theorem ricciTensor_leviCivitaConnection_prod_neg
    (hM : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      (leviCivitaConnection I M).ricciTensor x v v < 0)
    (hN : ∀ (y : N) (v : TangentSpace J y), v ≠ 0 →
      (leviCivitaConnection J N).ricciTensor y v v < 0)
    (p : M × N) (v : TangentSpace (I.prod J) p) (hv : v ≠ 0) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p v v < 0 := by
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod]
  set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  have hle1 : (leviCivitaConnection I M).ricciTensor p.1 (e v).1 (e v).1 ≤ 0 := by
    by_cases h1 : (e v).1 = 0
    · simp [h1]
    · exact (hM p.1 (e v).1 h1).le
  have hle2 : (leviCivitaConnection J N).ricciTensor p.2 (e v).2 (e v).2 ≤ 0 := by
    by_cases h2 : (e v).2 = 0
    · simp [h2]
    · exact (hN p.2 (e v).2 h2).le
  have hne : (e v).1 ≠ 0 ∨ (e v).2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    apply e.injective
    rw [map_zero]
    exact Prod.ext h.1 h.2
  rcases hne with h1 | h2
  · linarith [hM p.1 (e v).1 h1]
  · linarith [hN p.2 (e v).2 h2]

end Product

/-! ### 3. Transfer to `(Isom X, X)`-Manifolds -/

section SMulGroupoidTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M]
  [HasGroupoid M (TauCeti.smulGroupoid (TauCeti.Isom I X) X)]

omit [FiniteDimensional ℝ E] [T2Space X] [T2Space M] in
private theorem with_chart_localIsometries {P : Prop} (y : M)
    (h : let _ := ChartedSpace.comp H X M
      have _ := TauCeti.isManifold_of_hasGroupoid_smulGroupoid I ∞ (TauCeti.Isom I X) (X := X) M
      let g := TauCeti.contMDiffChartRiemannianMetric I X M ∞
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let e := chartAt X y
      ∀ (U : Opens M) (y' : U) (_ : (y' : M) = y)
        [RiemannianBundle (fun z : U ↦ TangentSpace I z)]
        [IsContMDiffRiemannianBundle I ∞ E (fun z : U ↦ TangentSpace I z)],
        TauCeti.IsLocalRiemannianIsometry I I (Subtype.val : U → M) →
        TauCeti.IsLocalRiemannianIsometry I I (fun z : U ↦ e z) → P) :
    P := by
  let _ := ChartedSpace.comp H X M
  have _ := TauCeti.isManifold_of_hasGroupoid_smulGroupoid I ∞ (TauCeti.Isom I X) (X := X) M
  let g := TauCeti.contMDiffChartRiemannianMetric I X M ∞
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let e := chartAt X y
  set U : Opens M := ⟨e.source, e.open_source⟩
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace I z) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  exact h U ⟨y, mem_chart_source X y⟩ rfl
    (g.isLocalRiemannianIsometry_restrictOpenTangentSpace U)
    (TauCeti.isLocalRiemannianIsometry_restrict_of_mem_atlas I (chart_mem_atlas X y))

/-- An `(Isom X, X)`-manifold over a locally symmetric Riemannian manifold `X` has parallel
curvature tensor for its chart metric. -/
theorem hasParallelCurvature_contMDiffChartRiemannianMetric
    (hX : (leviCivitaConnection I X).HasParallelCurvature) :
    let _ := ChartedSpace.comp H X M
    have _ := TauCeti.isManifold_of_hasGroupoid_smulGroupoid I ∞ (TauCeti.Isom I X) (X := X) M
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(TauCeti.contMDiffChartRiemannianMetric I X M ∞).toRiemannianMetric⟩
    (leviCivitaConnection I M).HasParallelCurvature := by
  intro _ _ _
  rw [hasParallelCurvature_iff]
  intro y
  refine with_chart_localIsometries (I := I) (X := X) y fun U y' hy' _ _ hι hf ↦ ?_
  subst hy'
  let τ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y'
  ext v u w s
  have h1 := mfderiv_derivCurvatureTensor_of_isLocalRiemannianIsometry hι y'
    (τ.symm v) (τ.symm u) (τ.symm w) (τ.symm s)
  have h2 := mfderiv_derivCurvatureTensor_of_isLocalRiemannianIsometry hf y'
    (τ.symm v) (τ.symm u) (τ.symm w) (τ.symm s)
  rw [(hasParallelCurvature_iff _).1 hX (chartAt X (y' : M) y')] at h2
  simp only [LinearMap.zero_apply] at h2
  have hzeroU : (leviCivitaConnection I U).derivCurvatureTensor (leviCivitaConnection I U) y'
      (τ.symm v) (τ.symm u) (τ.symm w) (τ.symm s) = 0 :=
    hf.mfderiv_injective y' (h2.trans (map_zero _).symm)
  have hval : mfderiv I I (Subtype.val : U → M) y' = τ.toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val y'
  simp only [hval, ContinuousLinearEquiv.coe_coe, τ.apply_symm_apply, hzeroU, map_zero] at h1
  exact h1.symm

/-- An `(Isom X, X)`-manifold over a non-positively curved Riemannian manifold `X` has non-positive
sectional curvature for its chart metric. -/
theorem sectionalCurvature_contMDiffChartRiemannianMetric_le_zero
    (hX : ∀ (x : X) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I X).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0) :
    let _ := ChartedSpace.comp H X M
    have _ := TauCeti.isManifold_of_hasGroupoid_smulGroupoid I ∞ (TauCeti.Isom I X) (X := X) M
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(TauCeti.contMDiffChartRiemannianMetric I X M ∞).toRiemannianMetric⟩
    ∀ (y : M) (u v : TangentSpace I y), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y u v ≤ 0 := by
  intro _ _ _ y u v huv
  refine with_chart_localIsometries (I := I) (X := X) y fun U y' hy' _ _ hι hf ↦ ?_
  subst hy'
  let τ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y'
  have hval : mfderiv I I (Subtype.val : U → M) y' = τ.toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val y'
  have h1 := hι.sectionalCurvature_mfderiv y' (τ.symm u) (τ.symm v)
  have h2 := hf.sectionalCurvature_mfderiv y' (τ.symm u) (τ.symm v)
  simp only [hval, ContinuousLinearEquiv.coe_coe, τ.apply_symm_apply] at h1
  rw [h1, ← h2]
  have hliU : LinearIndependent ℝ ![τ.symm u, τ.symm v] := by
    have hcomp : ![τ.symm u, τ.symm v] = (τ.symm.toLinearEquiv : _ →ₗ[ℝ] _) ∘ ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact huv.map' _ τ.symm.toLinearEquiv.ker
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv y'
  have hliX : LinearIndependent ℝ ![mfderiv I I (fun z : U ↦ chartAt X (y' : M) z) y' (τ.symm u),
      mfderiv I I (fun z : U ↦ chartAt X (y' : M) z) y' (τ.symm v)] := by
    have hcomp : ![mfderiv I I (fun z : U ↦ chartAt X (y' : M) z) y' (τ.symm u),
        mfderiv I I (fun z : U ↦ chartAt X (y' : M) z) y' (τ.symm v)] =
        (L.toLinearEquiv : _ →ₗ[ℝ] _) ∘ ![τ.symm u, τ.symm v] := by
      ext i; fin_cases i <;> exact (hL _).symm
    rw [hcomp]
    exact hliU.map' _ L.toLinearEquiv.ker
  exact hX (chartAt X (y' : M) y') _ _ hliX

/-- An `(Isom X, X)`-manifold over a Riemannian manifold `X` with strictly negative Ricci curvature
has strictly negative Ricci curvature for its chart metric. -/
theorem ricciTensor_contMDiffChartRiemannianMetric_neg
    (hX : ∀ (x : X) (v : TangentSpace I x), v ≠ 0 →
      (leviCivitaConnection I X).ricciTensor x v v < 0) :
    let _ := ChartedSpace.comp H X M
    have _ := TauCeti.isManifold_of_hasGroupoid_smulGroupoid I ∞ (TauCeti.Isom I X) (X := X) M
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(TauCeti.contMDiffChartRiemannianMetric I X M ∞).toRiemannianMetric⟩
    ∀ (y : M) (v : TangentSpace I y), v ≠ 0 →
      (leviCivitaConnection I M).ricciTensor y v v < 0 := by
  intro _ _ _ y v hv
  refine with_chart_localIsometries (I := I) (X := X) y fun U y' hy' _ _ hι hf ↦ ?_
  subst hy'
  let τ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y'
  have hval : mfderiv I I (Subtype.val : U → M) y' = τ.toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val y'
  have h1 := hι.ricciTensor_mfderiv y' (τ.symm v) (τ.symm v)
  have h2 := hf.ricciTensor_mfderiv y' (τ.symm v) (τ.symm v)
  simp only [hval, ContinuousLinearEquiv.coe_coe, τ.apply_symm_apply] at h1
  rw [h1, ← h2]
  refine hX (chartAt X (y' : M) y') _ fun h0 ↦ hv ?_
  have h0' : τ.symm v = 0 := hf.mfderiv_injective y' (h0.trans (map_zero _).symm)
  simpa using congrArg τ h0'

end SMulGroupoidTransfer

/-! ### 4. Transport of Homological Orientations Across Model Spaces -/

section OrientationTransport

/-- Local homology transport depends only on the underlying topological manifold and not on the
choice of equal-dimension finite-dimensional real normed model space or `ChartedSpace` atlas. -/
private theorem localHomologyTransport_eq_of_finrank_eq
    {M E F : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (k : ℕ)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) M E k f =
      TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) M F k f := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hEF).toContinuousLinearEquiv
  refine TauCeti.eq_localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) (M := M) (E := F) k
    (fun {a b} g ↦ TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) M E k g)
    (fun g₁ g₂ ↦ TauCeti.localHomologyTransport_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) M E k g₁ g₂)
    (?_) f
  intro φ K hK hKc hKφ a b γ hγ
  let φE : OpenPartialHomeomorph M E := φ.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hKE : Convex ℝ (L.symm '' K) := hK.linear_image L.symm.toLinearMap
  have hKcE : IsCompact (L.symm '' K) := hKc.image L.symm.continuous
  have hKφE : L.symm '' K ⊆ φE.target := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨by simp, ?_⟩
    simpa [φE] using hKφ hw
  have hEqImg : φE.symm '' (L.symm '' K) = φ.symm '' K := by
    ext p
    simp [φE, Set.image_image]
  have hγE : ∀ s, γ s ∈ φE.symm '' (L.symm '' K) := fun s ↦ hEqImg ▸ hγ s
  have hres := TauCeti.localHomologyRestriction_comp_localHomologyTransport
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (M := M) (E := E) φE hKE hKcE hKφE γ hγE k
  have hcast : ∀ (S T : Set M) (hST : S = T) (hS : ∀ s, γ s ∈ S) (hT : ∀ s, γ s ∈ T),
      TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.source ▸ hS 0)) k ≫
        TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) M E k
          (Path.Homotopic.Quotient.mk γ :
            FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.target ▸ hS 1)) k →
      TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.source ▸ hT 0)) k ≫
        TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) M E k
          (Path.Homotopic.Quotient.mk γ :
            FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.target ▸ hT 1)) k := by
    rintro S _ rfl _ _ h
    exact h
  exact hcast _ _ hEqImg hγE hγ hres

/-- Transport a `TauCeti.HomologicalOrientation` across a homeomorphism `e : M ≃ₜ N` between
manifolds modeled on equal-dimension finite-dimensional real normed spaces, preserving simplicial
volume. -/
theorem exists_homologicalOrientation_of_homeomorph
    {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    {n : ℕ} (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (oM : TauCeti.HomologicalOrientation M E n) (e : M ≃ₜ N) :
    ∃ oN : TauCeti.HomologicalOrientation N F n,
      oM.simplicialVolume hE = oN.simplicialVolume hF := by
  let L : F ≃L[ℝ] E := (LinearEquiv.ofFinrankEq F E (hF.trans hE.symm)).toContinuousLinearEquiv
  let _ : ChartedSpace E N := @ChartedSpace.comp E _ F _ N _
    (L.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)) inferInstance
  let oNE : TauCeti.HomologicalOrientation N E n := oM.comap e.symm.isOpenEmbedding
  let oN : TauCeti.HomologicalOrientation N F n :=
    { toFun := oNE.toFun
      localOrientationTransport_toFun' := fun {x y} f ↦ by
        apply Subtype.ext
        rw [TauCeti.coe_localOrientationTransport]
        have htr := localHomologyTransport_eq_of_finrank_eq (M := N) (E := E) (F := F)
          (hE.trans hF.symm) n f
        rw [← htr]
        exact (TauCeti.coe_localOrientationTransport (M := N) (E := E) n f _).symm.trans
          (congrArg Subtype.val (oNE.localOrientationTransport_toFun' f)) }
  exact ⟨oN, oM.simplicialVolume_eq_of_homeomorph hE oN hF e⟩

end OrientationTransport

/-! ### 5. Lafont–Schmidt (2006) Simplicial Volume Positivity Pillar -/

/-- **Lafont–Schmidt Simplicial Volume Positivity Theorem** (Lafont and Schmidt 2006,
*Acta Math.* **197**, no. 1, 129–143, Main Theorem; specializing in constant negative curvature to
Gromov 1982, §0.2, and Frigerio 2017, Theorem 7.4): every closed, connected, oriented smooth
Riemannian manifold `(M, g)` of dimension `n ≥ 2` that is locally symmetric of non-compact type —
characterized differentially by parallel curvature tensor (`∇R = 0`), non-positive sectional
curvature (`K ≤ 0`), and strictly negative Ricci curvature (`Ric(v, v) < 0` for all `v ≠ 0`) — has
strictly positive simplicial volume `0 < ‖M‖`.

Justification: published peer-reviewed theorem (`Acta Math.`) whose proof combines Cartan–de Rham
decomposition of locally symmetric spaces, barycentric straightening of singular simplices on
symmetric spaces of non-compact type `X = G / K`, uniform Jacobian bounds for the barycentric
straightening map (requiring `> 5,000` lines of Lie-theoretic symmetric-space geometry,
Busemann/Patterson–Sullivan measures, and continuous bounded cohomology), and Gromov's
proportionality principle `‖M‖ > 0`.

All hypotheses are sharp (see `lafontSchmidt06_sharpness_witnesses`):
* `CompactSpace M`: fails on `ℍ²` (which satisfies `∇R = 0`, `K = -1 ≤ 0`, `Ric = -g < 0`).
* `Ric < 0`: fails on flat `ℝ²` and flat tori `T²` (`∇R = 0`, `K = 0 ≤ 0`, `‖T²‖ = 0`).
* `K ≤ 0`: fails on round spheres `S²` (`∇R = 0`, `K = 1 > 0`, `‖S²‖ = 0`).
* `2 ≤ n`: fails on `S¹` (`‖S¹‖ = 0`).

References:
* J.-F. Lafont and B. Schmidt, *Simplicial volume of closed locally symmetric spaces of non-compact
  type*, *Acta Math.* **197** (2006), no. 1, 129–143, Main Theorem,
  `doi:10.1007/s11511-006-0009-1`, `MR2285319`.
* M. Gromov, *Volume and bounded cohomology*, *Publ. Math. Inst. Hautes Études Sci.* **56**
  (1982), 5–99, §0.2, `doi:10.5802/pmihes.3`.
* R. Frigerio, *Bounded Cohomology of Discrete Groups*, *Math. Surveys Monogr.* **227**, AMS
  (2017), Theorem 7.4, `doi:10.1090/surv/227`. -/
megatheorem lafontSchmidt06_simplicialVolume_pos_of_locallySymmetric
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n)
    (o : TauCeti.HomologicalOrientation M E n)
    (hpar : (leviCivitaConnection 𝓘(ℝ, E) M).HasParallelCurvature)
    (hsec : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, E) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v ≤ 0)
    (hric : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x v v < 0) :
    0 < o.simplicialVolume hE

/-- **Master quotient corollary of Lafont–Schmidt (2006)**: if `X` is a Riemannian model space of
dimension `n ≥ 2` with parallel curvature tensor, non-positive sectional curvature, and strictly
negative Ricci curvature, then every closed, connected, oriented manifold `M` homeomorphic to a
free, properly discontinuous isometric quotient `X / Γ` has strictly positive simplicial volume. -/
@[megatheorem_corollary]
theorem simplicialVolume_pos_of_isomQuotient_locallySymmetric
    {E F X M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, F) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : X ↦ TangentSpace 𝓘(ℝ, F) x)]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (oM : TauCeti.HomologicalOrientation M E n)
    (hpar : (leviCivitaConnection 𝓘(ℝ, F) X).HasParallelCurvature)
    (hsec : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, F) x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, F) X).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) x u v ≤ 0)
    (hric : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, F) x), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, F) X).ricciTensor x v v < 0)
    (Γ : Subgroup (TauCeti.Isom 𝓘(ℝ, F) X))
    [ProperlyDiscontinuousSMul Γ X] [IsCancelSMul Γ X]
    (e : M ≃ₜ MulAction.orbitRel.Quotient Γ X) :
    0 < oM.simplicialVolume hE := by
  let Q := MulAction.orbitRel.Quotient Γ X
  have _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  have _ : T2Space Q := e.t2Space
  have _ : CompactSpace Q := e.compactSpace
  have _ : ConnectedSpace Q := e.surjective.connectedSpace e.continuous
  let _ : ChartedSpace F Q := ChartedSpace.comp F X Q
  have _ : IsManifold 𝓘(ℝ, F) ∞ Q :=
    TauCeti.isManifold_of_hasGroupoid_smulGroupoid 𝓘(ℝ, F) ∞ (TauCeti.Isom 𝓘(ℝ, F) X) (X := X) Q
  let gQ := TauCeti.contMDiffChartRiemannianMetric 𝓘(ℝ, F) X Q ∞
  let _ : RiemannianBundle (fun q : Q ↦ TangentSpace 𝓘(ℝ, F) q) := ⟨gQ.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun q : Q ↦ TangentSpace 𝓘(ℝ, F) q) :=
    Bundle.instIsContMDiffRiemannianBundle gQ
  obtain ⟨oQ, hvol⟩ := exists_homologicalOrientation_of_homeomorph hE hF oM e
  rw [hvol]
  exact lafontSchmidt06_simplicialVolume_pos_of_locallySymmetric hn hF oQ
    (hasParallelCurvature_contMDiffChartRiemannianMetric hpar)
    (sectionalCurvature_contMDiffChartRiemannianMetric_le_zero hsec)
    (ricciTensor_contMDiffChartRiemannianMetric_neg hric)

@[megatheorem_corollary]
private theorem simplicialVolume_pos_of_isomQuotient_of_eq
    {E F X M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {J : ModelWithCorners ℝ F F} (hJ : J = 𝓘(ℝ, F))
    [TopologicalSpace X] [T2Space X] [ChartedSpace F X] [IsManifold J ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : X ↦ TangentSpace J x)]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (oM : TauCeti.HomologicalOrientation M E n)
    (hpar : (leviCivitaConnection J X).HasParallelCurvature)
    (hsec : ∀ (x : X) (u v : TangentSpace J x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection J X).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) x u v ≤ 0)
    (hric : ∀ (x : X) (v : TangentSpace J x), v ≠ 0 →
      (leviCivitaConnection J X).ricciTensor x v v < 0)
    (Γ : Subgroup (TauCeti.Isom J X))
    [ProperlyDiscontinuousSMul Γ X] [IsCancelSMul Γ X]
    (e : M ≃ₜ MulAction.orbitRel.Quotient Γ X) :
    0 < oM.simplicialVolume hE := by
  subst hJ
  exact simplicialVolume_pos_of_isomQuotient_locallySymmetric hn hE hF oM hpar hsec hric Γ e

/-- **Product quotient corollary of Lafont–Schmidt (2006)**: if `X₁` and `X₂` are Riemannian model
spaces with parallel curvature tensor, non-positive sectional curvature, and strictly negative
Ricci curvature whose dimensions sum to `n ≥ 2`, then every closed, connected, oriented manifold
`M` homeomorphic to a free, properly discontinuous isometric quotient `(X₁ × X₂) / Γ` has strictly
positive simplicial volume. -/
@[megatheorem_corollary]
theorem simplicialVolume_pos_of_isomQuotient_locallySymmetric_prod
    {E F₁ F₂ X₁ X₂ M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace F₁ X₁] [IsManifold 𝓘(ℝ, F₁) ∞ X₁]
    [RiemannianBundle (fun x : X₁ ↦ TangentSpace 𝓘(ℝ, F₁) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F₁) ∞ F₁ (fun x : X₁ ↦ TangentSpace 𝓘(ℝ, F₁) x)]
    [TopologicalSpace X₂] [T2Space X₂] [ChartedSpace F₂ X₂] [IsManifold 𝓘(ℝ, F₂) ∞ X₂]
    [RiemannianBundle (fun y : X₂ ↦ TangentSpace 𝓘(ℝ, F₂) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F₂) ∞ F₂ (fun y : X₂ ↦ TangentSpace 𝓘(ℝ, F₂) y)]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n)
    (hF : Module.finrank ℝ (F₁ × F₂) = n)
    (oM : TauCeti.HomologicalOrientation M E n)
    (hpar₁ : (leviCivitaConnection 𝓘(ℝ, F₁) X₁).HasParallelCurvature)
    (hpar₂ : (leviCivitaConnection 𝓘(ℝ, F₂) X₂).HasParallelCurvature)
    (hsec₁ : ∀ (x : X₁) (u v : TangentSpace 𝓘(ℝ, F₁) x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, F₁) X₁).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F₁)) x u v ≤ 0)
    (hsec₂ : ∀ (y : X₂) (u v : TangentSpace 𝓘(ℝ, F₂) y), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, F₂) X₂).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F₂)) y u v ≤ 0)
    (hric₁ : ∀ (x : X₁) (v : TangentSpace 𝓘(ℝ, F₁) x), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, F₁) X₁).ricciTensor x v v < 0)
    (hric₂ : ∀ (y : X₂) (v : TangentSpace 𝓘(ℝ, F₂) y), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, F₂) X₂).ricciTensor y v v < 0)
    (Γ : Subgroup (TauCeti.Isom (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) (X₁ × X₂)))
    [ProperlyDiscontinuousSMul Γ (X₁ × X₂)] [IsCancelSMul Γ (X₁ × X₂)]
    (e : M ≃ₜ MulAction.orbitRel.Quotient Γ (X₁ × X₂)) :
    0 < oM.simplicialVolume hE := by
  have _ : IsManifold (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) ∞ (X₁ × X₂) := inferInstance
  let _ : RiemannianBundle (fun p : X₁ × X₂ ↦ TangentSpace (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) p) :=
    inferInstance
  have _ : IsContMDiffRiemannianBundle (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) ∞ (F₁ × F₂)
      (fun p : X₁ × X₂ ↦ TangentSpace (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) p) := inferInstance
  let _ : ChartedSpace (F₁ × F₂) (X₁ × X₂) :=
    inferInstanceAs (ChartedSpace (ModelProd F₁ F₂) (X₁ × X₂))
  exact simplicialVolume_pos_of_isomQuotient_of_eq
    (modelWithCornersSelf_prod (𝕜 := ℝ) (E := F₁) (F := F₂)).symm hn hE hF oM
    (hasParallelCurvature_leviCivitaConnection_prod hpar₁ hpar₂)
    (sectionalCurvature_leviCivitaConnection_prod_le_zero hsec₁ hsec₂)
    (ricciTensor_leviCivitaConnection_prod_neg hric₁ hric₂) Γ e

/-- **Real hyperbolic quotient corollary of Lafont–Schmidt (2006)**: every closed, connected,
oriented `n`-manifold (`n ≥ 2`) homeomorphic to a free, properly discontinuous isometric quotient
`ℍⁿ / Γ` of `TauCeti.UpperHalfSpace H` (`dim H + 1 = n`) has strictly positive simplicial volume. -/
@[megatheorem_corollary]
theorem simplicialVolume_pos_of_isomQuotient_upperHalfSpace
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n) (hH : Module.finrank ℝ H + 1 = n)
    (oM : TauCeti.HomologicalOrientation M E n)
    (Γ : Subgroup (TauCeti.Isom 𝓘(ℝ, WithLp 2 (H × ℝ)) (TauCeti.UpperHalfSpace H)))
    [ProperlyDiscontinuousSMul Γ (TauCeti.UpperHalfSpace H)]
    [IsCancelSMul Γ (TauCeti.UpperHalfSpace H)]
    (e : M ≃ₜ MulAction.orbitRel.Quotient Γ (TauCeti.UpperHalfSpace H)) :
    0 < oM.simplicialVolume hE :=
  simplicialVolume_pos_of_isomQuotient_locallySymmetric hn hE
    (by rw [(WithLp.linearEquiv 2 ℝ (H × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
        exact hH)
    oM
    ((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H)).hasParallelCurvature
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _))
    (fun x u v huv ↦ by
      rw [((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H)).hasSectionalCurvatureAt
        x).sectionalCurvature_eq u v huv]
      norm_num)
    (fun x v hv ↦ by
      rw [TauCeti.UpperHalfSpace.ricciTensor_eq]
      have hHpos : (0 : ℝ) < Module.finrank ℝ H := by
        exact_mod_cast (show 0 < Module.finrank ℝ H by omega)
      have hvpos : 0 < inner ℝ v v := real_inner_self_pos.2 hv
      nlinarith)
    Γ e

/-- **Product of real hyperbolic spaces corollary of Lafont–Schmidt (2006)**: every closed,
connected, oriented `n`-manifold (`n ≥ 2`) homeomorphic to a free, properly discontinuous isometric
quotient `(ℍ^{d₁} × ℍ^{d₂}) / Γ` (`d₁, d₂ ≥ 2`, `d₁ + d₂ = n`) has strictly positive simplicial
volume. -/
@[megatheorem_corollary]
theorem simplicialVolume_pos_of_isomQuotient_upperHalfSpace_prod
    {E H₁ H₂ M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n)
    (hH₁ : 1 ≤ Module.finrank ℝ H₁) (hH₂ : 1 ≤ Module.finrank ℝ H₂)
    (hdim : Module.finrank ℝ H₁ + 1 + (Module.finrank ℝ H₂ + 1) = n)
    (oM : TauCeti.HomologicalOrientation M E n)
    (Γ : Subgroup (TauCeti.Isom
      (𝓘(ℝ, WithLp 2 (H₁ × ℝ)).prod 𝓘(ℝ, WithLp 2 (H₂ × ℝ)))
      (TauCeti.UpperHalfSpace H₁ × TauCeti.UpperHalfSpace H₂)))
    [ProperlyDiscontinuousSMul Γ (TauCeti.UpperHalfSpace H₁ × TauCeti.UpperHalfSpace H₂)]
    [IsCancelSMul Γ (TauCeti.UpperHalfSpace H₁ × TauCeti.UpperHalfSpace H₂)]
    (e : M ≃ₜ MulAction.orbitRel.Quotient Γ
      (TauCeti.UpperHalfSpace H₁ × TauCeti.UpperHalfSpace H₂)) :
    0 < oM.simplicialVolume hE :=
  simplicialVolume_pos_of_isomQuotient_locallySymmetric_prod hn hE
    (by rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (H₁ × ℝ)).finrank_eq,
          (WithLp.linearEquiv 2 ℝ (H₂ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_prod,
          Module.finrank_self]; exact hdim)
    oM
    ((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H₁)).hasParallelCurvature
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _))
    ((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H₂)).hasParallelCurvature
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _))
    (fun x u v huv ↦ by
      rw [((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H₁)).hasSectionalCurvatureAt
        x).sectionalCurvature_eq u v huv]
      norm_num)
    (fun x u v huv ↦ by
      rw [((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := H₂)).hasSectionalCurvatureAt
        x).sectionalCurvature_eq u v huv]
      norm_num)
    (fun x v hv ↦ by
      rw [TauCeti.UpperHalfSpace.ricciTensor_eq]
      have hpos : (0 : ℝ) < Module.finrank ℝ H₁ := by
        exact_mod_cast (show 0 < Module.finrank ℝ H₁ by omega)
      have hvpos : 0 < inner ℝ v v := real_inner_self_pos.2 hv
      nlinarith)
    (fun x v hv ↦ by
      rw [TauCeti.UpperHalfSpace.ricciTensor_eq]
      have hpos : (0 : ℝ) < Module.finrank ℝ H₂ := by
        exact_mod_cast (show 0 < Module.finrank ℝ H₂ by omega)
      have hvpos : 0 < inner ℝ v v := real_inner_self_pos.2 hv
      nlinarith)
    Γ e

/-! ### 6. Standard-Lean-Axioms Base Cases and Hypothesis-Sharpness Witnesses -/

/-- **Hypothesis-sharpness and base-case witnesses under standard Lean axioms** for
`lafontSchmidt06_simplicialVolume_pos_of_locallySymmetric`:
1. The hyperbolic plane `ℍ²` (`UpperHalfSpace ℝ`) satisfies local symmetry (`∇R = 0`), `K ≤ 0`,
   and `Ric < 0` in dimension `2`, yet fails `CompactSpace` (sharpness of compactness).
2. Flat `ℝ²` satisfies `∇R = 0` and `K ≤ 0`, yet fails `Ric < 0` (every vector has `Ric = 0`).
3. Closed spherical and toroidal manifolds `S²` and `T²` (which fail `K ≤ 0` and `Ric < 0`,
   respectively) have vanishing simplicial volume `0`.
4. The circle `S¹ = AddCircle 1` has vanishing simplicial volume `0` (sharpness of `2 ≤ n`). -/
private theorem lafontSchmidt06_sharpness_witnesses :
    let H2 := TauCeti.UpperHalfSpace ℝ
    let J2 := 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
    ((leviCivitaConnection J2 H2).HasParallelCurvature ∧
      (∀ (x : H2) (u v : TangentSpace J2 x), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection J2 H2).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J2) x u v ≤ 0) ∧
      (∀ (x : H2) (v : TangentSpace J2 x), v ≠ 0 →
        (leviCivitaConnection J2 H2).ricciTensor x v v < 0) ∧
      ¬ CompactSpace H2) ∧
    (¬ ∀ (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x), v ≠ 0 →
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).ricciTensor x v v < 0) ∧
    ((TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation 1).simplicialVolume
        finrank_euclideanSpace_fin = 0) ∧
    (∃ (cs2 : ChartedSpace (Fin 2 → ℝ) (∀ _ : Fin 2, AddCircle (1 : ℝ)))
      (oT2 : @TauCeti.HomologicalOrientation (∀ _ : Fin 2, AddCircle (1 : ℝ)) (Fin 2 → ℝ)
        _ _ _ _ _ cs2 2), oT2.simplicialVolume (by simp) = 0) ∧
    (∃ (cs1 : ChartedSpace (Fin 1 → ℝ) (∀ _ : Fin 1, AddCircle (1 : ℝ)))
      (oS1 : @TauCeti.HomologicalOrientation (∀ _ : Fin 1, AddCircle (1 : ℝ)) (Fin 1 → ℝ)
        _ _ _ _ _ cs1 1), oS1.simplicialVolume (by simp) = 0) := by
  have hH2_par : (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
      (TauCeti.UpperHalfSpace ℝ)).HasParallelCurvature :=
    (TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := ℝ)).hasParallelCurvature
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero _)
  have hH2_sec : ∀ (x : TauCeti.UpperHalfSpace ℝ)
      (u v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
        (TauCeti.UpperHalfSpace ℝ)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) x u v ≤ 0 := by
    intro x u v huv
    rw [((TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := ℝ)).hasSectionalCurvatureAt
      x).sectionalCurvature_eq u v huv]
    norm_num
  have hH2_ric : ∀ (x : TauCeti.UpperHalfSpace ℝ)
      (v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)).ricciTensor x v v <
        0 := by
    intro x v hv
    rw [TauCeti.UpperHalfSpace.ricciTensor_eq]
    have hpos : 0 < inner ℝ v v := real_inner_self_pos.2 hv
    simp only [Module.finrank_self, Nat.cast_one, neg_mul, one_mul, Left.neg_neg_iff]
    exact hpos
  have hH2_nc : ¬ CompactSpace (TauCeti.UpperHalfSpace ℝ) := by
    intro hc
    have hcont : Continuous (TauCeti.UpperHalfSpace.height (E := ℝ)) :=
      (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ ℝ).comp
        TauCeti.UpperHalfSpace.contMDiff_coe.continuous)).congr TauCeti.UpperHalfSpace.snd_coe
    obtain ⟨b, hb⟩ := (isCompact_range hcont).bddAbove
    let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, max b 0 + 1)
    have hr : 0 < p.snd := by change 0 < max b 0 + 1; positivity
    have hmem := hb ⟨TauCeti.UpperHalfSpace.mk p hr, rfl⟩
    rw [TauCeti.UpperHalfSpace.height_mk] at hmem
    change max b 0 + 1 ≤ b at hmem
    linarith [le_max_left b 0]
  have hR2_not_ric : ¬ ∀ (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x), v ≠ 0 →
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).ricciTensor x v v < 0 := by
    intro h
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let v₀ : TangentSpace (𝓡 2) x₀ :=
      (tangentSpaceCastModel (𝓡 2) x₀).symm (EuclideanSpace.single 0 (1 : ℝ))
    have hv : v₀ ≠ 0 := by
      intro heq
      have h1 : EuclideanSpace.single 0 (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
        simpa [v₀] using congrArg (tangentSpaceCastModel (𝓡 2) x₀) heq
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h1
      simp at h2
    have hlt := h x₀ v₀ hv
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space] at hlt
    exact lt_irrefl 0 hlt
  obtain ⟨cs2, ⟨oT2⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  obtain ⟨cs1, ⟨oS1⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      0 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hT2 : @TauCeti.HomologicalOrientation.simplicialVolume (∀ _ : Fin 2, AddCircle (1 : ℝ))
      (Fin 2 → ℝ) _ _ _ _ _ cs2 2 oT2 (by simp) _ = 0 := by
    let _ := cs2
    simpa using TauCeti.HomologicalOrientation.simplicialVolume_pi_addCircle_succ 1
      (hp := fun _ ↦ ⟨one_ne_zero⟩) oT2
  have hS1 : @TauCeti.HomologicalOrientation.simplicialVolume (∀ _ : Fin 1, AddCircle (1 : ℝ))
      (Fin 1 → ℝ) _ _ _ _ _ cs1 1 oS1 (by simp) _ = 0 := by
    let _ := cs1
    simpa using TauCeti.HomologicalOrientation.simplicialVolume_pi_addCircle_succ 0
      (hp := fun _ ↦ ⟨one_ne_zero⟩) oS1
  refine ⟨⟨hH2_par, hH2_sec, hH2_ric, hH2_nc⟩, hR2_not_ric,
    TauCeti.HomologicalOrientation.simplicialVolume_sphere_succ 1
      (TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation 1)
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin,
    ⟨cs2, oT2, hT2⟩, ⟨cs1, oS1, hS1⟩⟩

end AlgebraicTopology.Singular

end PaperLib

end
