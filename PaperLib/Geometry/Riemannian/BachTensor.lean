/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PaperLib.Geometry.Riemannian.CottonCalculus
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Divergence

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Bach Tensor Across Dimensions

This module develops the Riemannian geometry of the Bach tensor $B$ on smooth finite-dimensional
Riemannian manifolds:

1. **Scalar smoothness calculus and second covariant derivative of the Weyl tensor**:
   scalar smoothness along smooth vector fields for `schoutenTensor`, `derivSchoutenTensor`,
   `cottonTensor`, `derivCottonTensor`, `weylTensor`, and `derivWeylTensor`, together with the
   pointwise $(0, 6)$-tensor `CovariantDerivative.secondDerivWeylTensor` constructed directly via
   smooth-section extensions and tensoriality (`CovariantDerivative.secondDerivWeylTensor_apply`,
   `CovariantDerivative.eq_secondDerivWeylTensor_iff`), without higher-order Hom-bundle total
   spaces.
2. **Definition, basis independence, smoothness, and dimensional formulas**:
   `CovariantDerivative.bachTensor` and `CovariantDerivative.IsBachFlat`, orthonormal basis
   invariance (`CovariantDerivative.bachTensor_eq_sum_orthonormalBasis`), smoothness of $B$ as a
   section of the $(0, 2)$-tensor bundle (`CovariantDerivative.contMDiff_bachTensor`,
   `CovariantDerivative.contMDiff_bachTensor_apply`), the three-dimensional Cotton divergence
   specialization (`CovariantDerivative.bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three`),
   the identity $\sum_l (\nabla^2 W)(d, e_l, e_l, a, b, c) = (n - 3)(\nabla_d C)(a, b, c)$
   ($n \ne 2$), and the higher-dimensional Weyl double-divergence formula
   (`CovariantDerivative.bachTensor_eq_of_four_le_finrank`, $n \ge 4$).
3. **Symmetry, trace-freeness, isometry naturality, Einstein and LCF Bach-flatness**:
   symmetry (`CovariantDerivative.bachTensor_comm`, $n \ge 3$), trace-freeness
   (`CovariantDerivative.sum_bachTensor_self_eq_zero`, $n \ne 2$), local Riemannian isometry
   invariance (`TauCeti.IsLocalRiemannianIsometry.bachTensor_eq`,
   `TauCeti.IsLocalRiemannianIsometry.isBachFlat_of_isLocalRiemannianIsometry`,
   `TauCeti.IsLocalRiemannianIsometry.isBachFlat_iff_of_isLocalRiemannianIsometry_of_surjective`),
   Bach-flatness of preconnected Einstein manifolds in dimension $n \ge 3$
   (`CovariantDerivative.isBachFlat_of_isEinstein`), and Bach-flatness of locally conformally flat
   metrics away from dimension $2$
   (`Bundle.ContMDiffRiemannianMetric.IsLocallyConformallyFlat.isBachFlat_of_ne_two`,
   `Bundle.ContMDiffRiemannianMetric.IsLocallyConformallyFlat.isBachFlat`).

## Main declarations

- `CovariantDerivative.contMDiff_schoutenTensor_apply`,
  `CovariantDerivative.contMDiff_derivSchoutenTensor_apply`,
  `CovariantDerivative.contMDiff_cottonTensor_apply`,
  `CovariantDerivative.contMDiff_derivCottonTensor_apply`,
  `CovariantDerivative.contMDiff_weylTensor_apply`,
  `CovariantDerivative.contMDiff_derivWeylTensor_apply`:
  scalar smoothness of classical conformal curvature tensors evaluated on smooth vector fields.
- `CovariantDerivative.secondDerivWeylTensor`, `CovariantDerivative.secondDerivWeylTensor_apply`,
  `CovariantDerivative.eq_secondDerivWeylTensor_iff`,
  `CovariantDerivative.IsMetricCompatible.sum_secondDerivWeylTensor_eq_mul_derivCottonTensor`,
  `CovariantDerivative.sum_secondDerivWeylTensor_eq_mul_derivCottonTensor`:
  pointwise second covariant derivative of the Weyl tensor and its Weyl divergence identity.
- `CovariantDerivative.bachTensor`, `CovariantDerivative.bachTensor_def`,
  `CovariantDerivative.bachTensor_apply`, `CovariantDerivative.IsBachFlat`,
  `CovariantDerivative.isBachFlat_def`, `CovariantDerivative.isBachFlat_iff`,
  `CovariantDerivative.bachTensor_eq_sum_orthonormalBasis`,
  `CovariantDerivative.contMDiff_bachTensor_apply`, `CovariantDerivative.contMDiff_bachTensor`,
  `CovariantDerivative.bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three`,
  `CovariantDerivative.bachTensor_eq_of_four_le_finrank`:
  Bach tensor, Bach-flatness, smoothness, and dimensional formulas.
- `CovariantDerivative.bachTensor_comm`, `CovariantDerivative.sum_bachTensor_self_eq_zero`,
  `CovariantDerivative.isBachFlat_of_isEinstein`,
  `TauCeti.IsLocalRiemannianIsometry.bachTensor_eq`,
  `TauCeti.IsLocalRiemannianIsometry.isBachFlat_of_isLocalRiemannianIsometry`,
  `TauCeti.IsLocalRiemannianIsometry.isBachFlat_iff_of_isLocalRiemannianIsometry_of_surjective`,
  `Bundle.ContMDiffRiemannianMetric.IsLocallyConformallyFlat.isBachFlat_of_ne_two`,
  `Bundle.ContMDiffRiemannianMetric.IsLocallyConformallyFlat.isBachFlat`:
  symmetry, trace-freeness, local isometry naturality, and Bach-flatness of Einstein and locally
  conformally flat manifolds.
-/

public noncomputable section

open Bundle FiberBundle Filter Function LinearMap.BilinForm Manifold Metric Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace CovariantDerivative

/-! ### 0. Orthonormal Frame Cutoff, Scalar Smoothness, and `secondDerivWeylTensor` -/

section LocalFrameAndScalarSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def localFrameOrthonormalBasis [FiniteDimensional ℝ E]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : Fin (finrank ℝ E) → Π z : M, TangentSpace I z} {y : M}
    (hy : Orthonormal ℝ (fun k ↦ f k y)) :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
  OrthonormalBasis.mk hy
    (hy.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge

private theorem localFrameOrthonormalBasis_apply [FiniteDimensional ℝ E]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {f : Fin (finrank ℝ E) → Π z : M, TangentSpace I z} {y : M}
    (hy : Orthonormal ℝ (fun k ↦ f k y)) (k : Fin (finrank ℝ E)) :
    localFrameOrthonormalBasis hy k = f k y := by
  simp [localFrameOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- Tensorial differentiation of `y ↦ L y (S y)` minus `L x (cov S x d)` with respect to a
smooth vector field `S`. -/
private def covEvalDiff [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π y : M, TangentSpace I y →ₗ[ℝ] ℝ)
    (S : Π y : M, TangentSpace I y) (x : M) (d : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ L y (S y)) x d - L x (cov S x d)

private theorem covEvalDiff_add [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π y : M, TangentSpace I y →ₗ[ℝ] ℝ)
    {S₁ S₂ : Π y : M, TangentSpace I y} {x : M}
    (hLS₁ : MDiffAt (fun y ↦ L y (S₁ y)) x) (hLS₂ : MDiffAt (fun y ↦ L y (S₂ y)) x)
    (hS₁ : CMDiff ∞ (T% S₁)) (hS₂ : CMDiff ∞ (T% S₂)) (d : TangentSpace I x) :
    covEvalDiff cov L (S₁ + S₂) x d =
      covEvalDiff cov L S₁ x d + covEvalDiff cov L S₂ x d := by
  have hsum : (fun y ↦ L y ((S₁ + S₂) y)) =
      (fun y ↦ L y (S₁ y)) + fun y ↦ L y (S₂ y) := by
    funext y; simp only [Pi.add_apply, map_add]
  have hmd1 : MDiffAt (T% S₁) x := (hS₁ x).mdifferentiableAt (by simp)
  have hmd2 : MDiffAt (T% S₂) x := (hS₂ x).mdifferentiableAt (by simp)
  simp only [covEvalDiff, hsum, mvfderiv_add hLS₁ hLS₂, _root_.add_apply,
    cov.isCovariantDerivativeOnUniv.add hmd1 hmd2, map_add]; ring

private theorem covEvalDiff_smul [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π y : M, TangentSpace I y →ₗ[ℝ] ℝ)
    {S : Π y : M, TangentSpace I y} {f : M → ℝ} {x : M}
    (hLS : MDiffAt (fun y ↦ L y (S y)) x) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hS : CMDiff ∞ (T% S)) (d : TangentSpace I x) :
    covEvalDiff cov L (f • S) x d = f x * covEvalDiff cov L S x d := by
  have hprod : (fun y ↦ L y ((f • S) y)) = fun y ↦ f y * L y (S y) := by
    funext y; simp only [Pi.smul_apply', map_smul, smul_eq_mul]
  have hfd : MDiffAt f x := (hf x).mdifferentiableAt (by simp)
  have hSd : MDiffAt (T% S) x := (hS x).mdifferentiableAt (by simp)
  rw [covEvalDiff, hprod, mvfderiv_fun_mul hfd hLS]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    cov.isCovariantDerivativeOnUniv.leibniz hSd hfd, map_add, map_smul,
    ContinuousLinearMap.smulRight_apply, covEvalDiff]; ring

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

private theorem covEvalDiff_congr
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π y : M, TangentSpace I y →ₗ[ℝ] ℝ) {x : M}
    (hL : ∀ S : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% S) → MDiffAt (fun y ↦ L y (S y)) x)
    {S₁ S₂ : Π y : M, TangentSpace I y}
    (hS₁ : CMDiff ∞ (T% S₁)) (hS₂ : CMDiff ∞ (T% S₂)) (hS : S₁ x = S₂ x)
    (d : TangentSpace I x) :
    covEvalDiff cov L S₁ x d = covEvalDiff cov L S₂ x d :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I)
    (fun S ↦ covEvalDiff cov L S x d) x
    (fun {u v} hu hv ↦ covEvalDiff_add cov L (hL u hu) (hL v hv) hu hv d)
    (fun {f u} hf hu ↦ by
      simpa only [smul_eq_mul] using covEvalDiff_smul cov L (hL u hu) hf hu d)
    hS₁ hS₂ hS

private def extSec {x : M} (v : TangentSpace I x) : Π y : M, TangentSpace I y :=
  Classical.choose (exists_contMDiff_section_eq I E ∞ v)

private theorem extSec_smooth {x : M} (v : TangentSpace I x) :
    CMDiff ∞ (T% (extSec (I := I) (E := E) v)) :=
  (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ v)).1

private theorem extSec_self {x : M} (v : TangentSpace I x) :
    extSec (I := I) (E := E) v x = v :=
  (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ v)).2

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Cut off a local smooth orthonormal frame by a smooth bump function to obtain globally smooth
vector fields that form an orthonormal frame on an open neighborhood `U` of `x`. -/
private theorem exists_contMDiff_orthonormalFrame
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ F : Fin (finrank ℝ E) → Π y : M, TangentSpace I y,
        (∀ k, CMDiff ∞ (T% (F k))) ∧ ∀ y ∈ U, Orthonormal ℝ (fun k ↦ F k y) := by
  obtain ⟨O, hO, hxO, f, hf_frame, hf_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hO.mem_nhds hxO)).mem_iff.mp
      (hO.mem_nhds hxO)
  have hnhds : {y ∈ O | ρ y = 1} ∈ 𝓝 x :=
    Filter.inter_mem (hO.mem_nhds hxO) ρ.eventuallyEq_one
  obtain ⟨U, hUO1, hUopen, hxU⟩ := mem_nhds_iff.mp hnhds
  refine ⟨U, hUopen, hxU, fun k ↦ (ρ : M → ℝ) • f k, fun k ↦ ?_, fun y hy ↦ ?_⟩
  · exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hO hρ
      fun y hy ↦ (hf_frame.contMDiffAt hO hy k).contMDiffWithinAt
  · obtain ⟨hyO, hρy⟩ := hUO1 hy
    simpa [Pi.smul_apply', hρy] using hf_ortho y hyO

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Smoothness of `y ↦ inner ℝ (A y) (B y)` along smooth tangent vector fields. -/
private theorem contMDiff_inner_apply
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (A y) (B y)) := by
  obtain ⟨g, hg, heq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I ∞ E
      (TangentSpace I : M → Type _)).exists_contMDiff
  intro x
  have h1 := ((hg x).clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ) (hA x)).clm_bundle_apply
    (F₁ := E) (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hB x)
  have h2 := ((contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)).1 h1).2
  have hfun : (fun y ↦ g y (A y) (B y)) = fun y ↦ inner ℝ (A y) (B y) :=
    funext fun y ↦ (heq y (A y) (B y)).symm
  simpa [hfun] using h2

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

section ScalarSmoothness

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Smoothness of `cov.schoutenTensor` evaluated on smooth vector fields `A, B`. -/
theorem contMDiff_schoutenTensor_apply
    {A B : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.schoutenTensor y (A y) (B y)) := by
  intro x
  have hfun : (fun y ↦ cov.schoutenTensor y (A y) (B y)) =
      fun y ↦ ((finrank ℝ E : ℝ) - 2)⁻¹ *
        (cov.ricciTensor y (A y) (B y) - cov.scalarCurvature y /
          (2 * ((finrank ℝ E : ℝ) - 1)) * inner ℝ (A y) (B y)) := by
    funext y
    simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace]
  rw [hfun]
  exact contMDiffAt_const.mul ((cov.contMDiffAt_ricciTensor_apply (hA x) (hB x)).sub
    (((cov.contMDiff_scalarCurvature x).div_const _).mul (contMDiff_inner_apply hA hB x)))

/-- Smoothness of `cov.derivSchoutenTensor` evaluated on smooth vector fields `A, B, Z`. -/
theorem contMDiff_derivSchoutenTensor_apply
    {A B Z : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (Z y)) := by
  have heq : (fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (Z y)) =
      fun y ↦ mvfderiv I (fun w ↦ cov.schoutenTensor w (A w) (B w)) y (Z y) -
        cov.schoutenTensor y (cov A y (Z y)) (B y) -
        cov.schoutenTensor y (A y) (cov B y (Z y)) := by
    funext y
    exact cov.derivSchoutenTensor_apply ((hA y).mdifferentiableAt (by simp))
      ((hB y).mdifferentiableAt (by simp)) (Z y)
  have hcA : CMDiff ∞ (T% (fun y ↦ cov A y (Z y))) :=
    cov.contMDiff_apply hZ (by simpa using hA)
  have hcB : CMDiff ∞ (T% (fun y ↦ cov B y (Z y))) :=
    cov.contMDiff_apply hZ (by simpa using hB)
  rw [heq]
  exact (((((cov.contMDiff_schoutenTensor_apply hA hB).contMDiff_mvfderiv_apply
      (m := ∞) (by simp)).comp hZ)).sub
    (cov.contMDiff_schoutenTensor_apply hcA hB)).sub
    (cov.contMDiff_schoutenTensor_apply hA hcB)

/-- Smoothness of `cov.cottonTensor` evaluated on smooth vector fields `A, B, C`. -/
theorem contMDiff_cottonTensor_apply
    {A B C : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.cottonTensor y (A y) (B y) (C y)) := by
  have heq : (fun y ↦ cov.cottonTensor y (A y) (B y) (C y)) =
      fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (C y) -
        cov.derivSchoutenTensor y (A y) (C y) (B y) := by
    funext y
    exact cov.cottonTensor_apply y (A y) (B y) (C y)
  rw [heq]
  exact (cov.contMDiff_derivSchoutenTensor_apply hA hB hC).sub
    (cov.contMDiff_derivSchoutenTensor_apply hA hC hB)

/-- Smoothness of `cov.derivCottonTensor` evaluated on smooth vector fields `D, A, B, C`. -/
theorem contMDiff_derivCottonTensor_apply
    {D A B C : Π y : M, TangentSpace I y}
    (hD : CMDiff ∞ (T% D)) (hA : CMDiff ∞ (T% A))
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.derivCottonTensor y (D y) (A y) (B y) (C y)) := by
  have heq : (fun y ↦ cov.derivCottonTensor y (D y) (A y) (B y) (C y)) =
      fun y ↦ mvfderiv I (fun w ↦ cov.cottonTensor w (A w) (B w) (C w)) y (D y) -
        cov.cottonTensor y (cov A y (D y)) (B y) (C y) -
        cov.cottonTensor y (A y) (cov B y (D y)) (C y) -
        cov.cottonTensor y (A y) (B y) (cov C y (D y)) := by
    funext y
    exact cov.derivCottonTensor_apply_of_mdifferentiableAt
      ((hA y).mdifferentiableAt (by simp)) ((hB y).mdifferentiableAt (by simp))
      ((hC y).mdifferentiableAt (by simp)) (D y)
  have hcA : CMDiff ∞ (T% (fun y ↦ cov A y (D y))) :=
    cov.contMDiff_apply hD (by simpa using hA)
  have hcB : CMDiff ∞ (T% (fun y ↦ cov B y (D y))) :=
    cov.contMDiff_apply hD (by simpa using hB)
  have hcC : CMDiff ∞ (T% (fun y ↦ cov C y (D y))) :=
    cov.contMDiff_apply hD (by simpa using hC)
  rw [heq]
  exact (((((cov.contMDiff_cottonTensor_apply hA hB hC).contMDiff_mvfderiv_apply
      (m := ∞) (by simp)).comp hD).sub
    (cov.contMDiff_cottonTensor_apply hcA hB hC)).sub
    (cov.contMDiff_cottonTensor_apply hA hcB hC)).sub
    (cov.contMDiff_cottonTensor_apply hA hB hcC)

/-- Smoothness of `cov.weylTensor` evaluated on smooth vector fields `U, V, W, Z`. -/
theorem contMDiff_weylTensor_apply
    {U V W Z : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.weylTensor y (U y) (V y) (W y) (Z y)) := by
  have hR : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ cov.riemannCurvatureTensor y (U y) (V y) (W y) (Z y)) := by
    have heq : (fun y ↦ cov.riemannCurvatureTensor y (U y) (V y) (W y) (Z y)) =
        fun y ↦ inner ℝ (cov.curvatureOperator U V W y) (Z y) := by
      funext y
      rw [riemannCurvatureTensor_apply, cov.curvatureTensor_apply y hU hV hW]
    rw [heq]
    exact contMDiff_inner_apply (cov.contMDiff_curvatureOperator hU hV hW) hZ
  have hP (A B C D : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) (hD : CMDiff ∞ (T% D)) :
      ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ cov.schoutenTensor y (A y) (B y) * inner ℝ (C y) (D y)) :=
    (cov.contMDiff_schoutenTensor_apply hA hB).mul (contMDiff_inner_apply hC hD)
  have heq : (fun y ↦ cov.weylTensor y (U y) (V y) (W y) (Z y)) =
      fun y ↦ cov.riemannCurvatureTensor y (U y) (V y) (W y) (Z y) -
        ((cov.schoutenTensor y (U y) (Z y) * inner ℝ (V y) (W y) +
          cov.schoutenTensor y (V y) (W y) * inner ℝ (U y) (Z y)) -
          cov.schoutenTensor y (U y) (W y) * inner ℝ (V y) (Z y) -
          cov.schoutenTensor y (V y) (Z y) * inner ℝ (U y) (W y)) := by
    funext y
    simp only [weylTensor_apply, kulkarniNomizu_apply, innerₗ_apply_apply]
  rw [heq]
  exact hR.sub ((((hP U Z V W hU hZ hV hW).add (hP V W U Z hV hW hU hZ)).sub
    (hP U W V Z hU hW hV hZ)).sub (hP V Z U W hV hZ hU hW))

/-- Smoothness of `cov.derivWeylTensor` evaluated on smooth vector fields `D, U, V, W, Z`. -/
theorem contMDiff_derivWeylTensor_apply
    {D U V W Z : Π y : M, TangentSpace I y}
    (hD : CMDiff ∞ (T% D)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.derivWeylTensor y (D y) (U y) (V y) (W y) (Z y)) := by
  have hcU : CMDiff ∞ (T% (fun y ↦ cov U y (D y))) := cov.contMDiff_apply hD hU
  have hcV : CMDiff ∞ (T% (fun y ↦ cov V y (D y))) := cov.contMDiff_apply hD hV
  have hcW : CMDiff ∞ (T% (fun y ↦ cov W y (D y))) := cov.contMDiff_apply hD hW
  have hcurv : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ inner ℝ (cov.derivCurvatureTensor cov y (D y) (U y) (V y) (W y)) (Z y)) := by
    have heq : (fun y ↦ inner ℝ (cov.derivCurvatureTensor cov y (D y) (U y) (V y) (W y)) (Z y)) =
        fun y ↦ inner ℝ (cov (cov.curvatureOperator U V W) y (D y)) (Z y) -
          inner ℝ (cov.curvatureOperator (fun w ↦ cov U w (D w)) V W y) (Z y) -
          inner ℝ (cov.curvatureOperator U (fun w ↦ cov V w (D w)) W y) (Z y) -
          inner ℝ (cov.curvatureOperator U V (fun w ↦ cov W w (D w)) y) (Z y) := by
      funext y
      rw [cov.derivCurvatureTensor_apply cov y (D y) hU hV hW,
        ← cov.curvatureTensor_apply y hcU hV hW,
        ← cov.curvatureTensor_apply y hU hcV hW,
        ← cov.curvatureTensor_apply y hU hV hcW,
        inner_sub_left, inner_sub_left, inner_sub_left]
    rw [heq]
    have h1 := contMDiff_inner_apply
      (cov.contMDiff_apply hD (cov.contMDiff_curvatureOperator hU hV hW)) hZ
    have h2 := contMDiff_inner_apply (cov.contMDiff_curvatureOperator hcU hV hW) hZ
    have h3 := contMDiff_inner_apply (cov.contMDiff_curvatureOperator hU hcV hW) hZ
    have h4 := contMDiff_inner_apply (cov.contMDiff_curvatureOperator hU hV hcW) hZ
    exact ((h1.sub h2).sub h3).sub h4
  have hP (A B C G : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) (hG : CMDiff ∞ (T% G)) :
      ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (D y) * inner ℝ (C y) (G y)) :=
    (cov.contMDiff_derivSchoutenTensor_apply hA hB hD).mul (contMDiff_inner_apply hC hG)
  have heq : (fun y ↦ cov.derivWeylTensor y (D y) (U y) (V y) (W y) (Z y)) =
      fun y ↦ inner ℝ (cov.derivCurvatureTensor cov y (D y) (U y) (V y) (W y)) (Z y) -
        (cov.derivSchoutenTensor y (U y) (Z y) (D y) * inner ℝ (V y) (W y) +
          cov.derivSchoutenTensor y (V y) (W y) (D y) * inner ℝ (U y) (Z y) -
          cov.derivSchoutenTensor y (U y) (W y) (D y) * inner ℝ (V y) (Z y) -
          cov.derivSchoutenTensor y (V y) (Z y) (D y) * inner ℝ (U y) (W y)) := by
    funext y
    exact cov.derivWeylTensor_apply y (D y) (U y) (V y) (W y) (Z y)
  rw [heq]
  exact hcurv.sub ((((hP U Z V W hU hZ hV hW).add (hP V W U Z hV hW hU hZ)).sub
    (hP U W V Z hU hW hV hZ)).sub (hP V Z U W hV hZ hU hW))

end ScalarSmoothness

private theorem derivWeylTensor_add_first (x : M) (d₁ d₂ u v w z : TangentSpace I x) :
    cov.derivWeylTensor x (d₁ + d₂) u v w z =
      cov.derivWeylTensor x d₁ u v w z + cov.derivWeylTensor x d₂ u v w z := by
  simp only [derivWeylTensor_apply, map_add, LinearMap.add_apply, inner_add_left]; ring

private theorem derivWeylTensor_smul_first (x : M) (c : ℝ) (d u v w z : TangentSpace I x) :
    cov.derivWeylTensor x (c • d) u v w z = c * cov.derivWeylTensor x d u v w z := by
  simp only [derivWeylTensor_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    real_inner_smul_left]; ring

private def mkTuple {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) : Fin 5 → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄

private def evalTuple (x : M) (a : Fin 5 → TangentSpace I x) : ℝ :=
  cov.derivWeylTensor x (a 0) (a 1) (a 2) (a 3) (a 4)

private theorem evalTuple_update_add (x : M) (a : Fin 5 → TangentSpace I x) (k : Fin 5)
    (t₁ t₂ : TangentSpace I x) :
    evalTuple cov x (Function.update a k (t₁ + t₂)) =
      evalTuple cov x (Function.update a k t₁) +
        evalTuple cov x (Function.update a k t₂) := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · simp [-derivWeylTensor_apply, evalTuple, Function.update, derivWeylTensor_add_first]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]

private theorem evalTuple_update_smul (x : M) (a : Fin 5 → TangentSpace I x) (k : Fin 5)
    (c : ℝ) (t : TangentSpace I x) :
    evalTuple cov x (Function.update a k (c • t)) =
      c * evalTuple cov x (Function.update a k t) := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · simp [-derivWeylTensor_apply, evalTuple, Function.update, derivWeylTensor_smul_first]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]
  · simp [-derivWeylTensor_apply, evalTuple, Function.update]

private def slotLinear (k : Fin 5) (S : Fin 5 → Π y : M, TangentSpace I y) (y : M) :
    TangentSpace I y →ₗ[ℝ] ℝ where
  toFun t := evalTuple cov y (Function.update (fun i ↦ S i y) k t)
  map_add' t₁ t₂ := evalTuple_update_add cov y (fun i ↦ S i y) k t₁ t₂
  map_smul' c t := evalTuple_update_smul cov y (fun i ↦ S i y) k c t

private def secondDerivWeylVec (x : M) (S : Fin 5 → Π y : M, TangentSpace I y)
    (d₁ : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ evalTuple cov y (fun i ↦ S i y)) x d₁ -
    ∑ j : Fin 5, evalTuple cov x (Function.update (fun i ↦ S i x) j (cov (S j) x d₁))

private def slotRem (x : M) (d₁ : TangentSpace I x) (k : Fin 5)
    (S : Fin 5 → Π y : M, TangentSpace I y) (t : TangentSpace I x) : ℝ :=
  ∑ j ∈ Finset.univ.erase k,
    evalTuple cov x (Function.update (Function.update (fun i ↦ S i x) j (cov (S j) x d₁)) k t)

private theorem slotRem_add (x : M) (d₁ : TangentSpace I x) (k : Fin 5)
    (S : Fin 5 → Π y : M, TangentSpace I y) (t₁ t₂ : TangentSpace I x) :
    slotRem cov x d₁ k S (t₁ + t₂) =
      slotRem cov x d₁ k S t₁ + slotRem cov x d₁ k S t₂ := by
  simp only [slotRem, evalTuple_update_add, Finset.sum_add_distrib]

private theorem slotRem_smul (x : M) (d₁ : TangentSpace I x) (k : Fin 5)
    (S : Fin 5 → Π y : M, TangentSpace I y) (c : ℝ) (t : TangentSpace I x) :
    slotRem cov x d₁ k S (c • t) = c * slotRem cov x d₁ k S t := by
  simp only [slotRem, evalTuple_update_smul, Finset.mul_sum]

private theorem secondDerivWeylVec_eq_covEvalDiff (x : M) (d₁ : TangentSpace I x) (k : Fin 5)
    (S : Fin 5 → Π y : M, TangentSpace I y) (T : Π y : M, TangentSpace I y) :
    secondDerivWeylVec cov x (Function.update S k T) d₁ =
      covEvalDiff cov (slotLinear cov k S) T x d₁ - slotRem cov x d₁ k S (T x) := by
  have hfun : (fun y ↦ evalTuple cov y (fun i ↦ Function.update S k T i y)) =
      fun y ↦ slotLinear cov k S y (T y) := by
    funext y
    exact congrArg (evalTuple cov y) (funext fun i ↦ by by_cases hik : i = k <;> simp [hik])
  have hsum :
      (∑ j : Fin 5, evalTuple cov x (Function.update (fun i ↦ Function.update S k T i x) j
        (cov (Function.update S k T j) x d₁))) =
      slotLinear cov k S x (cov T x d₁) + slotRem cov x d₁ k S (T x) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp only [slotLinear, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self]
      exact congrArg (evalTuple cov x) (funext fun i ↦ by by_cases hik : i = k <;> simp [hik])
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hjk T S]
      refine congrArg (evalTuple cov x) (funext fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij; simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [hjk.symm]
        · simp [hij, hik]
  dsimp only [secondDerivWeylVec, covEvalDiff]
  rw [hfun, hsum]; ring

private theorem secondDerivWeylVec_add_dir (x : M) (S : Fin 5 → Π y : M, TangentSpace I y)
    (a₁ a₂ : TangentSpace I x) :
    secondDerivWeylVec cov x S (a₁ + a₂) =
      secondDerivWeylVec cov x S a₁ + secondDerivWeylVec cov x S a₂ := by
  simp only [secondDerivWeylVec, map_add, evalTuple_update_add, Finset.sum_add_distrib]
  ring

private theorem secondDerivWeylVec_smul_dir (x : M) (S : Fin 5 → Π y : M, TangentSpace I y)
    (c : ℝ) (d₁ : TangentSpace I x) :
    secondDerivWeylVec cov x S (c • d₁) = c * secondDerivWeylVec cov x S d₁ := by
  simp only [secondDerivWeylVec, map_smul, smul_eq_mul, evalTuple_update_smul]
  rw [← Finset.mul_sum]; ring

section SecondDerivBundle

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

private theorem slotLinear_mdiffAt (x : M) (k : Fin 5)
    {S : Fin 5 → Π y : M, TangentSpace I y} (hS : ∀ i, CMDiff ∞ (T% (S i)))
    {T : Π y : M, TangentSpace I y} (hT : CMDiff ∞ (T% T)) :
    MDiffAt (fun y ↦ slotLinear cov k S y (T y)) x := by
  have heq : (fun y ↦ slotLinear cov k S y (T y)) = fun y ↦
      evalTuple cov y (fun i ↦ Function.update S k T i y) := by
    funext y
    exact congrArg (evalTuple cov y) (funext fun i ↦ by by_cases hik : i = k <;> simp [hik])
  rw [heq]
  have hu : ∀ i, CMDiff ∞ (T% (Function.update S k T i)) := fun i ↦ by
    by_cases hik : i = k <;> simp [hik, hT, hS i]
  exact ((cov.contMDiff_derivWeylTensor_apply (hu 0) (hu 1) (hu 2) (hu 3) (hu 4))
    x).mdifferentiableAt (by simp)

private theorem secondDerivWeylVec_congr_slot (x : M) (k : Fin 5)
    {S : Fin 5 → Π y : M, TangentSpace I y} (hS : ∀ i, CMDiff ∞ (T% (S i)))
    {T T' : Π y : M, TangentSpace I y} (hT : CMDiff ∞ (T% T)) (hT' : CMDiff ∞ (T% T'))
    (hTT' : T x = T' x) (d₁ : TangentSpace I x) :
    secondDerivWeylVec cov x (Function.update S k T) d₁ =
      secondDerivWeylVec cov x (Function.update S k T') d₁ := by
  rw [secondDerivWeylVec_eq_covEvalDiff, secondDerivWeylVec_eq_covEvalDiff, hTT',
    covEvalDiff_congr cov (slotLinear cov k S)
      (fun U hU ↦ slotLinear_mdiffAt cov x k hS hU) hT hT' hTT' d₁]

private theorem secondDerivWeylVec_congr (x : M)
    {S S' : Fin 5 → Π y : M, TangentSpace I y}
    (hS : ∀ i, CMDiff ∞ (T% (S i))) (hS' : ∀ i, CMDiff ∞ (T% (S' i)))
    (hpt : ∀ i, S i x = S' i x) (d₁ : TangentSpace I x) :
    secondDerivWeylVec cov x S d₁ = secondDerivWeylVec cov x S' d₁ := by
  have step (k : Fin 5) (A : Fin 5 → Π y : M, TangentSpace I y)
      (hA : ∀ i, CMDiff ∞ (T% (A i))) (T : Π y : M, TangentSpace I y) (hT : CMDiff ∞ (T% T))
      (h : A k x = T x) :
      secondDerivWeylVec cov x A d₁ =
        secondDerivWeylVec cov x (Function.update A k T) d₁ := by
    conv_lhs => rw [show A = Function.update A k (A k) from (Function.update_eq_self k A).symm]
    exact secondDerivWeylVec_congr_slot cov x k hA (hA k) hT h d₁
  have hUpd (A : Fin 5 → Π y : M, TangentSpace I y) (hA : ∀ i, CMDiff ∞ (T% (A i))) (k : Fin 5)
      (T : Π y : M, TangentSpace I y) (hT : CMDiff ∞ (T% T)) :
      ∀ i, CMDiff ∞ (T% (Function.update A k T i)) := fun i ↦ by
    by_cases hik : i = k <;> simp [hik, hT, hA i]
  have h1 := step 0 S hS (S' 0) (hS' 0) (hpt 0)
  have h2 := step 1 _ (hUpd _ hS 0 _ (hS' 0)) (S' 1) (hS' 1)
    (by simp [Function.update, hpt 1])
  have h3 := step 2 _ (hUpd _ (hUpd _ hS 0 _ (hS' 0)) 1 _ (hS' 1)) (S' 2) (hS' 2)
    (by simp [Function.update, hpt 2])
  have h4 := step 3 _ (hUpd _ (hUpd _ (hUpd _ hS 0 _ (hS' 0)) 1 _ (hS' 1)) 2 _ (hS' 2))
    (S' 3) (hS' 3) (by simp [Function.update, hpt 3])
  have h5 := step 4 _
    (hUpd _ (hUpd _ (hUpd _ (hUpd _ hS 0 _ (hS' 0)) 1 _ (hS' 1)) 2 _ (hS' 2)) 3 _ (hS' 3))
    (S' 4) (hS' 4) (by simp [Function.update, hpt 4])
  have hfin : Function.update (Function.update (Function.update (Function.update
      (Function.update S 0 (S' 0)) 1 (S' 1)) 2 (S' 2)) 3 (S' 3)) 4 (S' 4) = S' := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> simp
  rw [hfin] at h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private def secondDerivWeylValue (x : M) (d₁ : TangentSpace I x)
    (v : Fin 5 → TangentSpace I x) : ℝ :=
  secondDerivWeylVec cov x (fun i ↦ extSec (I := I) (E := E) (v i)) d₁

private theorem secondDerivWeylValue_eq (x : M) (S : Fin 5 → Π y : M, TangentSpace I y)
    (hS : ∀ i, CMDiff ∞ (T% (S i))) (d₁ : TangentSpace I x) :
    secondDerivWeylValue cov x d₁ (fun i ↦ S i x) = secondDerivWeylVec cov x S d₁ :=
  secondDerivWeylVec_congr cov x (fun _ ↦ extSec_smooth _) hS (fun _ ↦ extSec_self _) d₁

private theorem secondDerivWeylValue_add_slot (x : M) (d₁ : TangentSpace I x)
    (v : Fin 5 → TangentSpace I x) (k : Fin 5) (t₁ t₂ : TangentSpace I x) :
    secondDerivWeylValue cov x d₁ (Function.update v k (t₁ + t₂)) =
      secondDerivWeylValue cov x d₁ (Function.update v k t₁) +
        secondDerivWeylValue cov x d₁ (Function.update v k t₂) := by
  let S : Fin 5 → Π y : M, TangentSpace I y := fun i ↦ extSec (I := I) (E := E) (v i)
  let T₁ := extSec (I := I) (E := E) t₁
  let T₂ := extSec (I := I) (E := E) t₂
  have hS (i : Fin 5) : CMDiff ∞ (T% (S i)) := extSec_smooth (v i)
  have hT₁ : CMDiff ∞ (T% T₁) := extSec_smooth t₁
  have hT₂ : CMDiff ∞ (T% T₂) := extSec_smooth t₂
  have hEq (U : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) :
      secondDerivWeylValue cov x d₁ (Function.update v k (U x)) =
        secondDerivWeylVec cov x (Function.update S k U) d₁ := by
    convert secondDerivWeylValue_eq cov x (Function.update S k U)
      (fun i ↦ by by_cases hik : i = k <;> simp [hik, hU, hS i]) d₁ using 2
    funext i; by_cases hik : i = k <;> simp [hik, S, extSec_self]
  have h12 := hEq (T₁ + T₂) (hT₁.add_section hT₂)
  have h1 := hEq T₁ hT₁
  have h2 := hEq T₂ hT₂
  simp only [Pi.add_apply, T₁, T₂, extSec_self] at h12 h1 h2
  rw [h12, h1, h2,
    secondDerivWeylVec_eq_covEvalDiff, secondDerivWeylVec_eq_covEvalDiff,
    secondDerivWeylVec_eq_covEvalDiff,
    covEvalDiff_add cov (slotLinear cov k S)
      (slotLinear_mdiffAt cov x k hS hT₁) (slotLinear_mdiffAt cov x k hS hT₂) hT₁ hT₂ d₁,
    Pi.add_apply, slotRem_add]
  ring

private theorem secondDerivWeylValue_smul_slot (x : M) (c : ℝ) (d₁ : TangentSpace I x)
    (v : Fin 5 → TangentSpace I x) (k : Fin 5) (t : TangentSpace I x) :
    secondDerivWeylValue cov x d₁ (Function.update v k (c • t)) =
      c * secondDerivWeylValue cov x d₁ (Function.update v k t) := by
  let S : Fin 5 → Π y : M, TangentSpace I y := fun i ↦ extSec (I := I) (E := E) (v i)
  let T := extSec (I := I) (E := E) t
  have hS (i : Fin 5) : CMDiff ∞ (T% (S i)) := extSec_smooth (v i)
  have hT : CMDiff ∞ (T% T) := extSec_smooth t
  have hEq (U : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) :
      secondDerivWeylValue cov x d₁ (Function.update v k (U x)) =
        secondDerivWeylVec cov x (Function.update S k U) d₁ := by
    convert secondDerivWeylValue_eq cov x (Function.update S k U)
      (fun i ↦ by by_cases hik : i = k <;> simp [hik, hU, hS i]) d₁ using 2
    funext i; by_cases hik : i = k <;> simp [hik, S, extSec_self]
  have hcT := hEq ((fun _ : M ↦ c) • T) (contMDiff_const.smul_section hT)
  have h1 := hEq T hT
  simp only [Pi.smul_apply', T, extSec_self] at hcT h1
  rw [hcT, h1, secondDerivWeylVec_eq_covEvalDiff, secondDerivWeylVec_eq_covEvalDiff,
    covEvalDiff_smul cov (slotLinear cov k S) (slotLinear_mdiffAt cov x k hS hT)
      contMDiff_const hT d₁]
  dsimp only [T]
  rw [show (((fun _ : M ↦ c) • extSec t) x) = c • extSec t x from rfl, slotRem_smul]
  ring

private theorem secondDerivWeylValue_add_of_update (k : Fin 5) (x : M) (d₁ : TangentSpace I x)
    (v v₁₂ v₁ v₂ : Fin 5 → TangentSpace I x) (t₁ t₂ : TangentSpace I x)
    (h₁₂ : Function.update v k (t₁ + t₂) = v₁₂)
    (h₁ : Function.update v k t₁ = v₁) (h₂ : Function.update v k t₂ = v₂) :
    secondDerivWeylValue cov x d₁ v₁₂ =
      secondDerivWeylValue cov x d₁ v₁ + secondDerivWeylValue cov x d₁ v₂ := by
  rw [← h₁₂, ← h₁, ← h₂]
  exact secondDerivWeylValue_add_slot cov x d₁ v k t₁ t₂

private theorem secondDerivWeylValue_smul_of_update (k : Fin 5) (x : M) (c : ℝ)
    (d₁ : TangentSpace I x) (v v₁ v₀ : Fin 5 → TangentSpace I x) (t : TangentSpace I x)
    (h₁ : Function.update v k (c • t) = v₁) (h₀ : Function.update v k t = v₀) :
    secondDerivWeylValue cov x d₁ v₁ = c * secondDerivWeylValue cov x d₁ v₀ := by
  rw [← h₁, ← h₀]
  exact secondDerivWeylValue_smul_slot cov x c d₁ v k t

/-- Pointwise **second covariant derivative of the Weyl tensor**:
`cov.secondDerivWeylTensor x d₁ d₂ u v w z = (∇²W)(d₁, d₂)(u, v, w, z)`, characterized on smooth
vector fields by the Leibniz rule `CovariantDerivative.secondDerivWeylTensor_apply`. -/
def secondDerivWeylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun d₁ d₂ ↦ LinearMap.mk₂ ℝ
      (fun u v ↦ LinearMap.mk₂ ℝ
        (fun w z ↦ secondDerivWeylValue cov x d₁ (mkTuple d₂ u v w z))
        (fun w₁ w₂ z ↦ secondDerivWeylValue_add_of_update cov 3 x d₁ (mkTuple d₂ u v w₁ z)
          _ _ _ w₁ w₂ (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
        (fun c w z ↦ secondDerivWeylValue_smul_of_update cov 3 x c d₁ (mkTuple d₂ u v w z)
          _ _ w (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
        (fun w z₁ z₂ ↦ secondDerivWeylValue_add_of_update cov 4 x d₁ (mkTuple d₂ u v w z₁)
          _ _ _ z₁ z₂ (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
        (fun c w z ↦ secondDerivWeylValue_smul_of_update cov 4 x c d₁ (mkTuple d₂ u v w z)
          _ _ z (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
          (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)))
      (fun u₁ u₂ v ↦ LinearMap.ext₂ fun w z ↦ secondDerivWeylValue_add_of_update cov 1 x d₁
        (mkTuple d₂ u₁ v w z) _ _ _ u₁ u₂
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
      (fun c u v ↦ LinearMap.ext₂ fun w z ↦ secondDerivWeylValue_smul_of_update cov 1 x c d₁
        (mkTuple d₂ u v w z) _ _ u
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
      (fun u v₁ v₂ ↦ LinearMap.ext₂ fun w z ↦ secondDerivWeylValue_add_of_update cov 2 x d₁
        (mkTuple d₂ u v₁ w z) _ _ _ v₁ v₂
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
      (fun c u v ↦ LinearMap.ext₂ fun w z ↦ secondDerivWeylValue_smul_of_update cov 2 x c d₁
        (mkTuple d₂ u v w z) _ _ v
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)))
    (fun a₁ a₂ d₂ ↦ LinearMap.ext₂ fun u v ↦ LinearMap.ext₂ fun w z ↦
      secondDerivWeylVec_add_dir cov x _ a₁ a₂)
    (fun c d₁ d₂ ↦ LinearMap.ext₂ fun u v ↦ LinearMap.ext₂ fun w z ↦
      secondDerivWeylVec_smul_dir cov x _ c d₁)
    (fun d₁ a₁ a₂ ↦ LinearMap.ext₂ fun u v ↦ LinearMap.ext₂ fun w z ↦
      secondDerivWeylValue_add_of_update cov 0 x d₁ (mkTuple a₁ u v w z) _ _ _ a₁ a₂
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))
    (fun c d₁ d₂ ↦ LinearMap.ext₂ fun u v ↦ LinearMap.ext₂ fun w z ↦
      secondDerivWeylValue_smul_of_update cov 0 x c d₁ (mkTuple d₂ u v w z) _ _ d₂
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
        (by funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl))

/-- **Leibniz rule for `secondDerivWeylTensor`** evaluated on smooth vector fields `D₂, U, V, W, Z`
at `x`. -/
theorem secondDerivWeylTensor_apply (x : M)
    {D₂ U V W Z : Π y : M, TangentSpace I y}
    (hD₂ : CMDiff ∞ (T% D₂)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) (d₁ : TangentSpace I x) :
    cov.secondDerivWeylTensor x d₁ (D₂ x) (U x) (V x) (W x) (Z x) =
      mvfderiv I (fun y ↦ cov.derivWeylTensor y (D₂ y) (U y) (V y) (W y) (Z y)) x d₁ -
        cov.derivWeylTensor x (cov D₂ x d₁) (U x) (V x) (W x) (Z x) -
        cov.derivWeylTensor x (D₂ x) (cov U x d₁) (V x) (W x) (Z x) -
        cov.derivWeylTensor x (D₂ x) (U x) (cov V x d₁) (W x) (Z x) -
        cov.derivWeylTensor x (D₂ x) (U x) (V x) (cov W x d₁) (Z x) -
        cov.derivWeylTensor x (D₂ x) (U x) (V x) (W x) (cov Z x d₁) := by
  let S : Fin 5 → Π y : M, TangentSpace I y := mkTuple D₂ U V W Z
  have hS : ∀ i, CMDiff ∞ (T% (S i)) := fun i ↦ by
    rcases i with ⟨i, hi⟩; interval_cases i <;> simpa [S, mkTuple]
  have hvec : mkTuple (D₂ x) (U x) (V x) (W x) (Z x) = fun i ↦ S i x := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  have hu0 : Function.update (fun i ↦ S i x) 0 (cov (S 0) x d₁) =
      mkTuple (cov D₂ x d₁) (U x) (V x) (W x) (Z x) := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  have hu1 : Function.update (fun i ↦ S i x) 1 (cov (S 1) x d₁) =
      mkTuple (D₂ x) (cov U x d₁) (V x) (W x) (Z x) := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  have hu2 : Function.update (fun i ↦ S i x) 2 (cov (S 2) x d₁) =
      mkTuple (D₂ x) (U x) (cov V x d₁) (W x) (Z x) := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  have hu3 : Function.update (fun i ↦ S i x) 3 (cov (S 3) x d₁) =
      mkTuple (D₂ x) (U x) (V x) (cov W x d₁) (Z x) := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  have hu4 : Function.update (fun i ↦ S i x) 4 (cov (S 4) x d₁) =
      mkTuple (D₂ x) (U x) (V x) (W x) (cov Z x d₁) := by
    funext i; rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
  change secondDerivWeylValue cov x d₁ (mkTuple (D₂ x) (U x) (V x) (W x) (Z x)) = _
  rw [hvec, secondDerivWeylValue_eq cov x S hS d₁]
  dsimp only [secondDerivWeylVec]
  rw [Fin.sum_univ_five, hu0, hu1, hu2, hu3, hu4]
  simp only [evalTuple, S, mkTuple]
  ring

/-- Evaluation on smooth vector fields uniquely characterizes `secondDerivWeylTensor`. -/
theorem eq_secondDerivWeylTensor_iff (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    T = cov.secondDerivWeylTensor x ↔
      ∀ (D₂ U V W Z : Π y : M, TangentSpace I y),
        CMDiff ∞ (T% D₂) → CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
        CMDiff ∞ (T% W) → CMDiff ∞ (T% Z) → ∀ d₁ : TangentSpace I x,
          T d₁ (D₂ x) (U x) (V x) (W x) (Z x) =
            mvfderiv I (fun y ↦ cov.derivWeylTensor y (D₂ y) (U y) (V y) (W y) (Z y)) x d₁ -
              cov.derivWeylTensor x (cov D₂ x d₁) (U x) (V x) (W x) (Z x) -
              cov.derivWeylTensor x (D₂ x) (cov U x d₁) (V x) (W x) (Z x) -
              cov.derivWeylTensor x (D₂ x) (U x) (cov V x d₁) (W x) (Z x) -
              cov.derivWeylTensor x (D₂ x) (U x) (V x) (cov W x d₁) (Z x) -
              cov.derivWeylTensor x (D₂ x) (U x) (V x) (W x) (cov Z x d₁) := by
  constructor
  · rintro rfl D₂ U V W Z hD₂ hU hV hW hZ d₁
    exact cov.secondDerivWeylTensor_apply x hD₂ hU hV hW hZ d₁
  · intro h
    ext d₁ d₂ u v w z
    obtain ⟨D₂, hD₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ d₂
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
    rw [cov.secondDerivWeylTensor_apply x hD₂ hU hV hW hZ d₁]
    exact h D₂ U V W Z hD₂ hU hV hW hZ d₁

end SecondDerivBundle

end LocalFrameAndScalarSmoothness

/-! ### 1. Definition, Smoothness, and Dimensional Formulas for the Bach Tensor -/

section BachGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- **The Bach tensor** `B_x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ` of a smooth connection `cov` on a
Riemannian manifold, defined in the standard orthonormal basis `e` of `T_x M` by
`B(u, v) = ∑ k, (∇_{e k} C)(v, u, e k) + (n - 2)⁻¹ * ∑ k, ∑ l, Ric(e k, e l) * W(u, e k, e l, v)`.
By `CovariantDerivative.bachTensor_eq_sum_orthonormalBasis`, this value is independent of the
choice of orthonormal basis of `T_x M`. -/
def bachTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  (LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ k, cov.derivCottonTensor x (e k) v u (e k) + ((finrank ℝ E : ℝ) - 2)⁻¹ *
      ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * cov.weylTensor x u (e k) (e l) v)
    (fun u₁ u₂ v ↦ by
      simp only [map_add, LinearMap.add_apply, _root_.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c u v ↦ by
      simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul, mul_left_comm _ c,
        ← Finset.mul_sum]; ring)
    (fun u v₁ v₂ ↦ by simp only [map_add, _root_.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, mul_left_comm _ c,
        ← Finset.mul_sum]; ring)).toContinuousBilinearMap

/-- Unfolding identity for `CovariantDerivative.bachTensor`. -/
theorem bachTensor_def (x : M) :
    cov.bachTensor x =
      let e := stdOrthonormalBasis ℝ (TangentSpace I x)
      (LinearMap.mk₂ ℝ
        (fun u v ↦ ∑ k, cov.derivCottonTensor x (e k) v u (e k) + ((finrank ℝ E : ℝ) - 2)⁻¹ *
          ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * cov.weylTensor x u (e k) (e l) v)
        (fun u₁ u₂ v ↦ by
          simp only [map_add, LinearMap.add_apply, _root_.add_apply, mul_add,
            Finset.sum_add_distrib]; ring)
        (fun c u v ↦ by
          simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
            mul_left_comm _ c, ← Finset.mul_sum]; ring)
        (fun u v₁ v₂ ↦ by
          simp only [map_add, _root_.add_apply, mul_add, Finset.sum_add_distrib]; ring)
        (fun c u v ↦ by
          simp only [map_smul, _root_.smul_apply, smul_eq_mul, mul_left_comm _ c,
            ← Finset.mul_sum]; ring)).toContinuousBilinearMap := by
  rw [bachTensor]

/-- Evaluation of `CovariantDerivative.bachTensor` in `stdOrthonormalBasis`. -/
@[simp, grind =]
theorem bachTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.bachTensor x u v =
      ∑ k, cov.derivCottonTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) k) v u
          (stdOrthonormalBasis ℝ (TangentSpace I x) k) +
        ((finrank ℝ E : ℝ) - 2)⁻¹ *
          ∑ k, ∑ l, cov.ricciTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) k)
              (stdOrthonormalBasis ℝ (TangentSpace I x) l) *
            cov.weylTensor x u (stdOrthonormalBasis ℝ (TangentSpace I x) k)
              (stdOrthonormalBasis ℝ (TangentSpace I x) l) v := by
  rw [bachTensor_def]; rfl

/-- A smooth connection `cov` on a Riemannian manifold is **Bach-flat** if its Bach tensor vanishes
at every point and on every pair of tangent vectors. -/
def IsBachFlat : Prop := ∀ x (u v : TangentSpace I x), cov.bachTensor x u v = 0

/-- Unfolding identity for `CovariantDerivative.IsBachFlat`. -/
theorem isBachFlat_def :
    cov.IsBachFlat = ∀ x (u v : TangentSpace I x), cov.bachTensor x u v = 0 := by rw [IsBachFlat]

/-- Definitional characterization of `CovariantDerivative.IsBachFlat`. -/
@[simp, grind =]
theorem isBachFlat_iff :
    cov.IsBachFlat ↔ ∀ x (u v : TangentSpace I x), cov.bachTensor x u v = 0 := by rw [IsBachFlat]

/-- **Orthonormal basis independence of the Bach tensor**: `cov.bachTensor x u v` takes the same
value in any orthonormal basis `e` of `T_x M`. -/
theorem bachTensor_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.bachTensor x u v =
      ∑ k, cov.derivCottonTensor x (e k) v u (e k) +
        ((finrank ℝ E : ℝ) - 2)⁻¹ *
          ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * cov.weylTensor x u (e k) (e l) v := by
  let e₀ := stdOrthonormalBasis ℝ (TangentSpace I x)
  let B₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ cov.derivCottonTensor x a v u b)
      (by simp) (by simp) (by simp) (by simp)
  let W₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ cov.weylTensor x u a b v)
      (by simp) (by simp) (by simp) (by simp)
  have h1 : ∑ k, cov.derivCottonTensor x (e₀ k) v u (e₀ k) =
      ∑ k, cov.derivCottonTensor x (e k) v u (e k) := sum_diag_orthonormalBasis_eq B₁ e₀ e
  have h2 : ∑ k, ∑ l, cov.ricciTensor x (e₀ k) (e₀ l) * cov.weylTensor x u (e₀ k) (e₀ l) v =
      ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * cov.weylTensor x u (e k) (e l) v := by
    change ∑ k, ∑ l, cov.ricciTensor x (e₀ k) (e₀ l) * W₂ (e₀ k) (e₀ l) =
      ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * W₂ (e k) (e l)
    rw [← hilbertSchmidtInner_def, hilbertSchmidtInner_eq_sum _ _ e]
  rw [bachTensor_apply, h1, h2]

section SmoothMetric

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Vanishing of `cottonTensor` on all of `M` forces `derivCottonTensor` to vanish at every `x`. -/
private theorem derivCottonTensor_eq_zero_of_cottonTensor_eq_zero
    (hC : ∀ y, cov.cottonTensor y = 0) (x : M) :
    cov.derivCottonTensor x = 0 := by
  ext d u v w
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [cov.derivCottonTensor_apply_of_mdifferentiableAt
    ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp))
    ((hW x).mdifferentiableAt (by simp)) d]
  have h0 : (fun y ↦ cov.cottonTensor y (U y) (V y) (W y)) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [hC y]
  rw [h0, mvfderiv_const]
  simp [hC x]

/-- Every flat smooth connection (`curvatureTensor = 0` everywhere) is Bach-flat. -/
theorem isBachFlat_of_curvatureTensor_eq_zero
    (hcurv : ∀ x, cov.curvatureTensor x = 0) :
    cov.IsBachFlat := by
  have hC : ∀ y, cov.cottonTensor y = 0 := fun y ↦
    cov.cottonTensor_eq_zero_of_eventually_curvatureTensor_eq_zero (.of_forall hcurv)
  intro x u v
  have hdC := cov.derivCottonTensor_eq_zero_of_cottonTensor_eq_zero hC x
  have hW := cov.weylTensor_eq_zero_of_curvatureTensor_eq_zero x (hcurv x)
  simp [hdC, hW]

/-- Smoothness of `cov.bachTensor` evaluated on smooth vector fields `U, V`. -/
theorem contMDiff_bachTensor_apply {U V : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.bachTensor y (U y) (V y)) := by
  intro x
  obtain ⟨U₀, hU₀, hxU₀, F, hF, hF_ortho⟩ :=
    exists_contMDiff_orthonormalFrame (I := I) (E := E) (M := M) x
  have hev : (fun y ↦ cov.bachTensor y (U y) (V y)) =ᶠ[𝓝 x]
      fun y ↦ (∑ k, cov.derivCottonTensor y (F k y) (V y) (U y) (F k y)) +
        ((finrank ℝ E : ℝ) - 2)⁻¹ *
          ∑ k, ∑ l, cov.ricciTensor y (F k y) (F l y) *
            cov.weylTensor y (U y) (F k y) (F l y) (V y) := by
    filter_upwards [hU₀.mem_nhds hxU₀] with y hy
    simpa [localFrameOrthonormalBasis_apply] using
      cov.bachTensor_eq_sum_orthonormalBasis y
        (localFrameOrthonormalBasis (hF_ortho y hy)) (U y) (V y)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hsum1 : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, cov.derivCottonTensor y (F k y) (V y) (U y) (F k y)) x :=
    ContMDiffAt.sum fun k _ ↦
      cov.contMDiff_derivCottonTensor_apply (hF k) hV hU (hF k) x
  have hsum2 : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, ∑ l, cov.ricciTensor y (F k y) (F l y) *
        cov.weylTensor y (U y) (F k y) (F l y) (V y)) x :=
    ContMDiffAt.sum fun k _ ↦ ContMDiffAt.sum fun l _ ↦
      (cov.contMDiffAt_ricciTensor_apply (hF k x) (hF l x)).mul
        (cov.contMDiff_weylTensor_apply hU (hF k) (hF l) hV x)
  exact hsum1.add (contMDiffAt_const.mul hsum2)

/-- Smoothness of `cov.bachTensor` as a section of the `(0, 2)`-tensor bundle. -/
theorem contMDiff_bachTensor :
    CMDiff ∞ (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
      y (cov.bachTensor y)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff cov.bachTensor).2
  intro U hU
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ cov.bachTensor y (U y))).2
  intro V hV x
  simp only [contMDiffAt_totalSpace_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply]
  exact ⟨contMDiffAt_id, cov.contMDiff_bachTensor_apply hU hV x⟩

variable {cov} in
/-- **Three-dimensional Bach formula** for a metric-compatible smooth connection: when
`finrank ℝ E = 3`, the Weyl tensor vanishes identically and
`B(u, v) = ∑ k, (∇_{e k} C)(v, u, e k)` in any orthonormal basis `e`. -/
theorem IsMetricCompatible.bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three
    {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : finrank ℝ E = 3) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    cov.bachTensor x u v = ∑ k, cov.derivCottonTensor x (e k) v u (e k) := by
  have hW : cov.weylTensor x = 0 :=
    IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three cov hcov x
      (by rwa [TauCeti.finrank_tangentSpace])
  rw [cov.bachTensor_eq_sum_orthonormalBasis x e u v]
  simp [hW]

variable {cov} in
/-- **Weyl second-derivative divergence identity**: for a metric-compatible torsion-free connection
in dimension `n ≠ 2`, `∑ l, (∇²W)(d, e l)(e l, a, b, c) = (n - 3) * (∇_d C)(a, b, c)` in every
orthonormal basis `e` of `T_x M`. -/
theorem IsMetricCompatible.sum_secondDerivWeylTensor_eq_mul_derivCottonTensor
    {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d a b c : TangentSpace I x) :
    ∑ l, cov.secondDerivWeylTensor x d (e l) (e l) a b c =
      ((finrank ℝ E : ℝ) - 3) * cov.derivCottonTensor x d a b c := by
  obtain ⟨U, hU, hxU, F, hF, hF_ortho⟩ :=
    exists_contMDiff_orthonormalFrame (I := I) (E := E) (M := M) x
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  let bx := localFrameOrthonormalBasis (hF_ortho x hxU)
  have hbx (l : Fin (finrank ℝ E)) : bx l = F l x :=
    localFrameOrthonormalBasis_apply (hF_ortho x hxU) l
  let Q : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q ↦ cov.secondDerivWeylTensor x d p q (A x) (B x) (C x))
      (by simp) (by simp) (by simp) (by simp)
  rw [show ∑ l, cov.secondDerivWeylTensor x d (e l) (e l) (A x) (B x) (C x) =
      ∑ l, Q (e l) (e l) from rfl,
    sum_diag_orthonormalBasis_eq Q e bx]
  simp only [Q, LinearMap.mk₂_apply, hbx]
  have hf_at (l : Fin (finrank ℝ E)) : MDiffAt (T% (F l)) x :=
    (hF l x).mdifferentiableAt (by simp)
  have hA_at : MDiffAt (T% A) x := (hA x).mdifferentiableAt (by simp)
  have hB_at : MDiffAt (T% B) x := (hB x).mdifferentiableAt (by simp)
  have hC_at : MDiffAt (T% C) x := (hC x).mdifferentiableAt (by simp)
  have hterm_diff (l : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ cov.derivWeylTensor y (F l y) (F l y) (A y) (B y) (C y)) x :=
    (cov.contMDiff_derivWeylTensor_apply (hF l) (hF l) hA hB hC x).mdifferentiableAt (by simp)
  have hleib_l (l : Fin (finrank ℝ E)) :=
    cov.secondDerivWeylTensor_apply x (hF l) (hF l) hA hB hC d
  have hev : (fun y ↦ ∑ l, cov.derivWeylTensor y (F l y) (F l y) (A y) (B y) (C y)) =ᶠ[𝓝 x]
      fun y ↦ ((finrank ℝ E : ℝ) - 3) * cov.cottonTensor y (A y) (B y) (C y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ := localFrameOrthonormalBasis (hF_ortho y hy)
    simpa [by_, localFrameOrthonormalBasis_apply] using
      hcov.sum_derivWeylTensor_self_eq_mul_cottonTensor ht hn y by_ (A y) (B y) (C y)
  have hC_diff : MDiffAt (fun y ↦ cov.cottonTensor y (A y) (B y) (C y)) x :=
    (cov.contMDiff_cottonTensor_apply hA hB hC x).mdifferentiableAt (by simp)
  have hd_sum :
      ∑ l, mvfderiv I (fun y ↦ cov.derivWeylTensor y (F l y) (F l y) (A y) (B y) (C y)) x d =
        ((finrank ℝ E : ℝ) - 3) *
          mvfderiv I (fun y ↦ cov.cottonTensor y (A y) (B y) (C y)) x d := by
    rw [← mvfderiv_finset_sum_apply Finset.univ (fun l _ ↦ hterm_diff l) d,
      hev.mvfderiv_eq, mvfderiv_fun_mul mdifferentiableAt_const hC_diff]
    simp only [_root_.smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul]
  let Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q ↦ cov.derivWeylTensor x p q (A x) (B x) (C x))
      (fun p₁ p₂ q ↦ cov.derivWeylTensor_add_first x p₁ p₂ q (A x) (B x) (C x))
      (fun c p q ↦ cov.derivWeylTensor_smul_first x c p q (A x) (B x) (C x)) (by simp) (by simp)
  have hcancel := hcov.sum_frame_covDeriv_cancel hU hxU hf_at hF_ortho Φ d
  simp only [Φ, LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
  have hdivAt (u₀ v₀ w₀ : TangentSpace I x) :
      ∑ l, cov.derivWeylTensor x (F l x) (F l x) u₀ v₀ w₀ =
        ((finrank ℝ E : ℝ) - 3) * cov.cottonTensor x u₀ v₀ w₀ := by
    simpa only [hbx] using
      hcov.sum_derivWeylTensor_self_eq_mul_cottonTensor ht hn x bx u₀ v₀ w₀
  have hA_div := hdivAt (cov A x d) (B x) (C x)
  have hB_div := hdivAt (A x) (cov B x d) (C x)
  have hC_div := hdivAt (A x) (B x) (cov C x d)
  have hdC := cov.derivCottonTensor_apply_of_mdifferentiableAt hA_at hB_at hC_at d
  rw [hdC, mul_sub, mul_sub, mul_sub]; simp_rw [hleib_l]
  simp only [Finset.sum_sub_distrib]; linarith

variable {cov} in
/-- **Trace-freeness of the Bach tensor** for a metric-compatible torsion-free connection in
dimension `n ≠ 2`: `∑ i, B(e i, e i) = 0` in every orthonormal basis `e` of `T_x M`. -/
theorem IsMetricCompatible.sum_bachTensor_self_eq_zero {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cov.bachTensor x (e i) (e i) = 0 := by
  have hb (i : ι) := cov.bachTensor_eq_sum_orthonormalBasis x e (e i) (e i)
  simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, ∑ k, cov.derivCottonTensor x (e k) (e i) (e i) (e k) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦
      hcov.sum_derivCottonTensor_self_first_second_eq_zero ht hn x e (e k) (e k)
  have h2 : ∑ i, ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) *
      cov.weylTensor x (e i) (e k) (e l) (e i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.mul_sum,
      cov.sum_weylTensor_eq_zero x (by rwa [TauCeti.finrank_tangentSpace]) e (e k) (e l), mul_zero]
  rw [h1, h2, mul_zero, add_zero]

variable {cov} in
/-- **Bach-flatness of Einstein connections** (`dim M ≥ 3`): on a preconnected manifold of
dimension `n ≥ 3`, every smooth metric-compatible torsion-free Einstein connection is Bach-flat. -/
theorem IsMetricCompatible.isBachFlat_of_isEinstein [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : 3 ≤ finrank ℝ E) (heinst : cov.IsEinstein) :
    cov.IsBachFlat := by
  intro x u v
  have hn0 : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconst (y : M) : cov.scalarCurvature y = cov.scalarCurvature x := by
    have hdiv := heinst.scalarCurvature_div_finrank_eq hcov ht (by omega) y x
    simp only [TauCeti.finrank_tangentSpace] at hdiv
    exact (div_left_inj₀ hn0).mp hdiv
  let c : ℝ := cov.scalarCurvature x / (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1))
  have hP (y : M) : cov.schoutenTensor y = c • innerₗ (TangentSpace I y) := by
    rw [cov.schoutenTensor_eq_smul_tracelessRicciTensor_add y
      (by rw [TauCeti.finrank_tangentSpace]; omega) (by rw [TauCeti.finrank_tangentSpace]; omega)]
    have htr : cov.tracelessRicciTensor y = 0 :=
      (cov.isEinsteinAt_iff y).mp ((cov.isEinstein_iff.mp heinst) y)
    simp only [htr, smul_zero, zero_add, TauCeti.finrank_tangentSpace, hconst y, c]
  have hC : ∀ y, cov.cottonTensor y = 0 :=
    IsMetricCompatible.cottonTensor_eq_zero_of_schoutenTensor_eq_smul_inner cov hcov c hP
  have hdC : cov.derivCottonTensor x = 0 :=
    cov.derivCottonTensor_eq_zero_of_cottonTensor_eq_zero hC x
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hRic := (cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x).mp
    ((cov.isEinstein_iff.mp heinst) x)
  let lam : ℝ := cov.scalarCurvature x / (finrank ℝ (TangentSpace I x) : ℝ)
  have hWsum : ∑ k, ∑ l, cov.ricciTensor x (e k) (e l) * cov.weylTensor x u (e k) (e l) v = 0 := by
    have hinner (k l : Fin (finrank ℝ (TangentSpace I x))) :
        cov.ricciTensor x (e k) (e l) = if k = l then lam else 0 := by
      rw [hRic, LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
        orthonormal_iff_ite.mp e.orthonormal k l]
      split_ifs <;> simp [lam]
    simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    have hanti (k : Fin (finrank ℝ (TangentSpace I x))) :
        cov.weylTensor x u (e k) (e k) v = cov.weylTensor x (e k) u v (e k) := by
      rw [cov.weylTensor_antisymm_first x u (e k) (e k) v,
        IsMetricCompatible.weylTensor_antisymm_last cov hcov x (e k) u (e k) v, neg_neg]
    simp_rw [hanti]
    rw [cov.sum_weylTensor_eq_zero x (by rw [TauCeti.finrank_tangentSpace]; omega) e u v, mul_zero]
  rw [bachTensor_apply]; dsimp only [e] at hWsum; rw [hWsum]; simp [hdC]

end SmoothMetric

end BachGeneral

/-! ### 2. Levi-Civita Dimensional Specializations, Symmetry, Trace, and Einstein Theorem -/

section BachLeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- **Three-dimensional Levi-Civita Bach tensor formula**: when `finrank ℝ E = 3`,
`B(u, v) = ∑ k, (∇_{e k} C)(v, u, e k)` in any orthonormal basis `e` of `T_x M`. -/
theorem bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E = 3) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).bachTensor x u v =
      ∑ k, (leviCivitaConnection I M).derivCottonTensor x (e k) v u (e k) :=
  (isMetricCompatible_leviCivitaConnection
    I).bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three hn x e u v

/-- **Levi-Civita Weyl second-derivative divergence identity** (`dim M ≠ 2`):
`∑ l, (∇²W)(d, e l)(e l, a, b, c) = (n - 3) * (∇_d C)(a, b, c)` in any orthonormal basis `e`. -/
theorem sum_secondDerivWeylTensor_eq_mul_derivCottonTensor
    {ι : Type*} [Fintype ι] (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d a b c : TangentSpace I x) :
    ∑ l, (leviCivitaConnection I M).secondDerivWeylTensor x d (e l) (e l) a b c =
      ((finrank ℝ E : ℝ) - 3) * (leviCivitaConnection I M).derivCottonTensor x d a b c :=
  (isMetricCompatible_leviCivitaConnection
    I).sum_secondDerivWeylTensor_eq_mul_derivCottonTensor
      (torsion_leviCivitaConnection_eq_zero I) hn x e d a b c

/-- Pair interchange symmetry of the covariant derivative of the Weyl tensor under Levi-Civita:
`(∇_z W)(u₁, u₂, u₃, u₄) = (∇_z W)(u₃, u₄, u₁, u₂)`. -/
private theorem derivWeylTensor_swap_pairs
    (x : M) (z u₁ u₂ u₃ u₄ : TangentSpace I x) :
    (leviCivitaConnection I M).derivWeylTensor x z u₁ u₂ u₃ u₄ =
      (leviCivitaConnection I M).derivWeylTensor x z u₃ u₄ u₁ u₂ := by
  let lc := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  obtain ⟨U₁, hU₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ u₁
  obtain ⟨U₂, hU₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ u₂
  obtain ⟨U₃, hU₃, rfl⟩ := exists_contMDiff_section_eq I E ∞ u₃
  obtain ⟨U₄, hU₄, rfl⟩ := exists_contMDiff_section_eq I E ∞ u₄
  have hpair : (fun w ↦ lc.weylTensor w (U₁ w) (U₂ w) (U₃ w) (U₄ w)) =
      fun w ↦ lc.weylTensor w (U₃ w) (U₄ w) (U₁ w) (U₂ w) :=
    funext fun w ↦
      IsMetricCompatible.weylTensor_swap_pairs lc hmc ht w (U₁ w) (U₂ w) (U₃ w) (U₄ w)
  rw [hmc.derivWeylTensor_eq_mvfderiv_sub hU₁ hU₂ hU₃ hU₄ x z,
    hmc.derivWeylTensor_eq_mvfderiv_sub hU₃ hU₄ hU₁ hU₂ x z, hpair]
  dsimp only [lc] at hpair ⊢
  have hsw := fun a b c d ↦
    IsMetricCompatible.weylTensor_swap_pairs (leviCivitaConnection I M) hmc ht x a b c d
  simp only [hsw ((leviCivitaConnection I M) U₁ x z) (U₂ x) (U₃ x) (U₄ x),
    hsw (U₁ x) ((leviCivitaConnection I M) U₂ x z) (U₃ x) (U₄ x),
    hsw (U₁ x) (U₂ x) ((leviCivitaConnection I M) U₃ x z) (U₄ x),
    hsw (U₁ x) (U₂ x) (U₃ x) ((leviCivitaConnection I M) U₄ x z)]
  ring

/-- Pair interchange symmetry of the second covariant derivative of the Weyl tensor:
`(∇²W)(d₁, d₂)(a, b, c, q) = (∇²W)(d₁, d₂)(c, q, a, b)`. -/
private theorem secondDerivWeylTensor_swap_pairs
    (x : M) (d₁ d₂ a b c q : TangentSpace I x) :
    (leviCivitaConnection I M).secondDerivWeylTensor x d₁ d₂ a b c q =
      (leviCivitaConnection I M).secondDerivWeylTensor x d₁ d₂ c q a b := by
  let lc := leviCivitaConnection I M
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ d₂
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨Q, hQ, rfl⟩ := exists_contMDiff_section_eq I E ∞ q
  have hpair : (fun y ↦ lc.derivWeylTensor y (Y y) (A y) (B y) (C y) (Q y)) =
      fun y ↦ lc.derivWeylTensor y (Y y) (C y) (Q y) (A y) (B y) :=
    funext fun y ↦ derivWeylTensor_swap_pairs y (Y y) (A y) (B y) (C y) (Q y)
  rw [lc.secondDerivWeylTensor_apply x hY hA hB hC hQ d₁,
    lc.secondDerivWeylTensor_apply x hY hC hQ hA hB d₁, hpair]
  dsimp only [lc] at hpair ⊢
  simp only [
    derivWeylTensor_swap_pairs x ((leviCivitaConnection I M) Y x d₁) (A x) (B x) (C x) (Q x),
    derivWeylTensor_swap_pairs x (Y x) ((leviCivitaConnection I M) A x d₁) (B x) (C x) (Q x),
    derivWeylTensor_swap_pairs x (Y x) (A x) ((leviCivitaConnection I M) B x d₁) (C x) (Q x),
    derivWeylTensor_swap_pairs x (Y x) (A x) (B x) ((leviCivitaConnection I M) C x d₁) (Q x),
    derivWeylTensor_swap_pairs x (Y x) (A x) (B x) (C x) ((leviCivitaConnection I M) Q x d₁)]
  ring

/-- **Higher-dimensional Weyl double-divergence formula for the Bach tensor** (`dim M ≥ 4`):
`B(u, v) = (n - 3)⁻¹ * ∑ k, ∑ l, (∇²W)(e k, e l)(u, e k, e l, v) +
(n - 2)⁻¹ * ∑ k, ∑ l, Ric(e k, e l) * W(u, e k, e l, v)` in every orthonormal basis `e`. -/
theorem bachTensor_eq_of_four_le_finrank {ι : Type*} [Fintype ι]
    (hn : 4 ≤ finrank ℝ E) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).bachTensor x u v =
      ((finrank ℝ E : ℝ) - 3)⁻¹ *
        ∑ k, ∑ l, (leviCivitaConnection I M).secondDerivWeylTensor
          x (e k) (e l) u (e k) (e l) v +
      ((finrank ℝ E : ℝ) - 2)⁻¹ *
        ∑ k, ∑ l, (leviCivitaConnection I M).ricciTensor x (e k) (e l) *
          (leviCivitaConnection I M).weylTensor x u (e k) (e l) v := by
  let lc := leviCivitaConnection I M
  have hn3 : (finrank ℝ E : ℝ) - 3 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show finrank ℝ E ≠ 3 by omega))
  rw [lc.bachTensor_eq_sum_orthonormalBasis x e u v]
  congr 1
  have hk (k : ι) : lc.derivCottonTensor x (e k) v u (e k) =
      ((finrank ℝ E : ℝ) - 3)⁻¹ *
        ∑ l, lc.secondDerivWeylTensor x (e k) (e l) u (e k) (e l) v := by
    have hdiv := sum_secondDerivWeylTensor_eq_mul_derivCottonTensor
      (by omega) x e (e k) v u (e k)
    have hswap : ∑ l, lc.secondDerivWeylTensor x (e k) (e l) (e l) v u (e k) =
        ∑ l, lc.secondDerivWeylTensor x (e k) (e l) u (e k) (e l) v :=
      Finset.sum_congr rfl fun l _ ↦
        secondDerivWeylTensor_swap_pairs x (e k) (e l) (e l) v u (e k)
    rw [hswap] at hdiv
    dsimp only [lc] at hdiv ⊢
    rw [hdiv, inv_mul_cancel_left₀ hn3]
  dsimp only [lc] at hk ⊢
  simp_rw [hk, ← Finset.mul_sum]

/-- **Symmetry of the Bach tensor** (`dim M ≥ 3`): on a smooth Riemannian manifold of dimension
`n ≥ 3` with Levi-Civita connection `∇`, `B(u, v) = B(v, u)` for all `u, v ∈ T_x M`. -/
theorem bachTensor_comm (hn : 3 ≤ finrank ℝ E) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).bachTensor x u v =
      (leviCivitaConnection I M).bachTensor x v u := by
  let lc := leviCivitaConnection I M
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hsub : ∑ k, lc.derivCottonTensor x (e k) v u (e k) -
      ∑ k, lc.derivCottonTensor x (e k) u v (e k) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hterm (k : Fin (finrank ℝ (TangentSpace I x))) :
        lc.derivCottonTensor x (e k) v u (e k) - lc.derivCottonTensor x (e k) u v (e k) =
          -lc.derivCottonTensor x (e k) (e k) v u := by
      have hcyc := derivCottonTensor_cyclic_eq_zero x (e k) (e k) v u
      have hanti := lc.derivCottonTensor_antisymm_last x (e k) u v (e k)
      dsimp only [lc] at hanti ⊢; linarith
    dsimp only [lc] at hterm ⊢
    simp_rw [hterm, Finset.sum_neg_distrib, sum_derivCottonTensor_self_first_eq_zero hn x e v u,
      neg_zero]
  have hWsymm : ∑ k, ∑ l, lc.ricciTensor x (e k) (e l) * lc.weylTensor x u (e k) (e l) v =
      ∑ k, ∑ l, lc.ricciTensor x (e k) (e l) * lc.weylTensor x v (e k) (e l) u := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hR := IsMetricCompatible.ricciTensor_comm (cov := lc) hmc ht x (e l) (e k)
    have hW : lc.weylTensor x u (e l) (e k) v = lc.weylTensor x v (e k) (e l) u := by
      rw [IsMetricCompatible.weylTensor_swap_pairs lc hmc ht x u (e l) (e k) v,
        lc.weylTensor_antisymm_first x (e k) v u (e l),
        IsMetricCompatible.weylTensor_antisymm_last lc hmc x v (e k) u (e l), neg_neg]
    rw [hR, hW]
  rw [bachTensor_apply, bachTensor_apply]
  change ∑ k, lc.derivCottonTensor x (e k) v u (e k) + ((finrank ℝ E : ℝ) - 2)⁻¹ *
      ∑ k, ∑ l, lc.ricciTensor x (e k) (e l) * lc.weylTensor x u (e k) (e l) v =
    ∑ k, lc.derivCottonTensor x (e k) u v (e k) + ((finrank ℝ E : ℝ) - 2)⁻¹ *
      ∑ k, ∑ l, lc.ricciTensor x (e k) (e l) * lc.weylTensor x v (e k) (e l) u
  rw [hWsymm]; linarith

/-- **Trace-freeness of the Levi-Civita Bach tensor** (`dim M ≠ 2`, in particular `dim M ≥ 3`):
`∑ i, B(e i, e i) = 0` in every orthonormal basis `e` of `T_x M`. -/
theorem sum_bachTensor_self_eq_zero {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, (leviCivitaConnection I M).bachTensor x (e i) (e i) = 0 :=
  (isMetricCompatible_leviCivitaConnection I).sum_bachTensor_self_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) hn x e

/-- **Bach-flatness of Einstein manifolds** (`dim M ≥ 3`): on a preconnected Riemannian manifold of
dimension `n ≥ 3`, if the Levi-Civita connection is Einstein, then `(M, g)` is Bach-flat. -/
theorem isBachFlat_of_isEinstein [PreconnectedSpace M]
    (hn : 3 ≤ finrank ℝ E) (heinst : (leviCivitaConnection I M).IsEinstein) :
    (leviCivitaConnection I M).IsBachFlat :=
  (isMetricCompatible_leviCivitaConnection I).isBachFlat_of_isEinstein
    (torsion_leviCivitaConnection_eq_zero I) hn heinst

end BachLeviCivita

end CovariantDerivative

/-! ### 3. Local Riemannian Isometries and Locally Conformally Flat Metrics -/

namespace TauCeti.IsLocalRiemannianIsometry

open CovariantDerivative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  {f : M' → M}

/-- **Naturality of the Bach tensor under local Riemannian isometries**:
`B_{f x}(df_x u, df_x v) = B'_x(u, v)` with no dimension restriction. -/
theorem bachTensor_eq (hf : IsLocalRiemannianIsometry I' I f) (x : M')
    (u v : TangentSpace I' x) :
    (leviCivitaConnection I M).bachTensor (f x) (mfderiv I' I f x u) (mfderiv I' I f x v) =
      (leviCivitaConnection I' M').bachTensor x u v := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I' x)
  have hdim : finrank ℝ E = finrank ℝ E' := by
    rw [← TauCeti.finrank_tangentSpace (I := I') (x := x),
      ← TauCeti.finrank_tangentSpace (I := I) (x := f x)]
    exact e.toLinearEquiv.finrank_eq.symm
  rw [(leviCivitaConnection I' M').bachTensor_eq_sum_orthonormalBasis x b u v,
    (leviCivitaConnection I M).bachTensor_eq_sum_orthonormalBasis (f x) (b.map e)]
  simp only [OrthonormalBasis.map_apply, he, hf.derivCottonTensor_mfderiv,
    hf.ricciTensor_mfderiv, hf.weylTensor_mfderiv, hdim]

/-- Pulling back along a smooth local Riemannian isometry preserves Bach-flatness. -/
theorem isBachFlat_of_isLocalRiemannianIsometry (hf : IsLocalRiemannianIsometry I' I f)
    (hB : (leviCivitaConnection I M).IsBachFlat) : (leviCivitaConnection I' M').IsBachFlat := by
  intro x u v; rw [← hf.bachTensor_eq x u v]; exact hB (f x) _ _

/-- For a surjective local Riemannian isometry `f : M' → M`, `(M, g)` is Bach-flat if and only if
`(M', g')` is Bach-flat. -/
theorem isBachFlat_iff_of_isLocalRiemannianIsometry_of_surjective
    (hf : IsLocalRiemannianIsometry I' I f) (hsurj : Function.Surjective f) :
    (leviCivitaConnection I M).IsBachFlat ↔ (leviCivitaConnection I' M').IsBachFlat := by
  refine ⟨hf.isBachFlat_of_isLocalRiemannianIsometry, fun hB' y u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨u', rfl⟩ := hf.mfderiv_surjective x u; obtain ⟨v', rfl⟩ := hf.mfderiv_surjective x v
  rw [hf.bachTensor_eq x u' v']; exact hB' x u' v'

end TauCeti.IsLocalRiemannianIsometry

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Bach-flatness of locally conformally flat metrics** away from dimension `2`: if `dim M ≠ 2`
and `g` is locally conformally flat, then `(M, g)` is Bach-flat. -/
theorem IsLocallyConformallyFlat.isBachFlat_of_ne_two
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : g.IsLocallyConformallyFlat) (hn : finrank ℝ E ≠ 2) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     (CovariantDerivative.leviCivitaConnection I M).IsBachFlat) := by
  intro _ x u v
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hC : ∀ y, (CovariantDerivative.leviCivitaConnection I M).cottonTensor y = 0 :=
    hg.cottonTensor_eq_zero
  have hW : (CovariantDerivative.leviCivitaConnection I M).weylTensor x = 0 :=
    hg.weylTensor_eq_zero hn x
  have hdC := CovariantDerivative.derivCottonTensor_eq_zero_of_cottonTensor_eq_zero _ hC x
  simp [hdC, hW]

/-- **Bach-flatness of locally conformally flat metrics** in dimension `n ≥ 3`. -/
theorem IsLocallyConformallyFlat.isBachFlat
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : g.IsLocallyConformallyFlat) (hn : 3 ≤ finrank ℝ E) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     (CovariantDerivative.leviCivitaConnection I M).IsBachFlat) :=
  hg.isBachFlat_of_ne_two (by omega)

end Bundle.ContMDiffRiemannianMetric
