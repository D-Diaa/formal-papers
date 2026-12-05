/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Isoparametric.PrincipalCurvature
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Principal Frames, Weingarten, Codazzi, and Gauss Equations on Surfaces in Euclidean Space

Shape operator, mean/Gauss curvatures, umbilics, Weingarten/Gauss/Codazzi equations, 2D Theorema
Egregium, local smooth orthonormal principal frames, connection equations, and plane/sphere
witnesses in `RiemannianSurface`.
-/

public section
open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace Isoparametric
open PaperLib.Geometry.Riemannian
open Manifold Metric Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology
noncomputable section
namespace RiemannianSurface

private lemma cmd_mdiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Set M} (hU : IsOpen U)
    {s : Π y : M, TangentSpace I y} (hs : CMDiff[U] ∞ (T% s)) {y : M} (hy : y ∈ U) :
    MDiffAt (T% s) y := ((hs y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)

private lemma cmd_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {U : Set M}
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) U :=
  ContMDiffOn.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun y : M ↦ TangentSpace I y) hX hY

/-! ### 1. Shape operator, mean and Gauss curvatures, and umbilic points -/
section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- The **shape operator** of `Φ : M → F` at `x : M` with respect to `N : M → F`. -/
def surfaceShapeOp (Φ N : M → F) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  immersionShapeOperator I 𝓘(ℝ, F) Φ x (N x)

/-- The **mean curvature** $H(x) = \mathrm{tr}(S_x)$ of `Φ` with respect to `N`. -/
def surfaceMeanCurvature (Φ N : M → F) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (surfaceShapeOp I Φ N x)

/-- The **Gauss curvature** $K(x) = \det(S_x)$ of `Φ` with respect to `N`. -/
def surfaceGaussCurvature (Φ N : M → F) (x : M) : ℝ := (surfaceShapeOp I Φ N x).det

/-- `x : M` is an **umbilic point** of `Φ` with respect to `N` if `S_x = κ • id`. -/
def IsSurfaceUmbilicAt (Φ N : M → F) (x : M) : Prop :=
  ∃ κ : ℝ, surfaceShapeOp I Φ N x = κ • LinearMap.id
variable {I}
theorem surfaceShapeOp_def (Φ N : M → F) (x : M) :
    surfaceShapeOp I Φ N x = immersionShapeOperator I 𝓘(ℝ, F) Φ x (N x) := by rfl

theorem surfaceMeanCurvature_def (Φ N : M → F) (x : M) : surfaceMeanCurvature I Φ N x =
    LinearMap.trace ℝ (TangentSpace I x) (surfaceShapeOp I Φ N x) := by rfl

theorem surfaceGaussCurvature_def (Φ N : M → F) (x : M) :
    surfaceGaussCurvature I Φ N x = (surfaceShapeOp I Φ N x).det := by rfl

@[simp, grind =] theorem isSurfaceUmbilicAt_iff {Φ N : M → F} {x : M} : IsSurfaceUmbilicAt
    I Φ N x ↔ ∃ κ : ℝ, surfaceShapeOp I Φ N x = κ • LinearMap.id := by rfl

private lemma surfaceShapeOp_eq_symm (Φ N : M → F) (x : M) : surfaceShapeOp I Φ N x =
    immersionShapeOperator I 𝓘(ℝ, F) Φ x ((NormedSpace.fromTangentSpace (Φ x)).symm (N x)) := rfl

@[simp] theorem surfaceShapeOp_zero (Φ : M → F) (x : M) : surfaceShapeOp I Φ 0 x = 0 := by
  rw [surfaceShapeOp_eq_symm, Pi.zero_apply, map_zero, immersionShapeOperator_zero]

@[simp] theorem surfaceShapeOp_neg (Φ N : M → F) (x : M) :
    surfaceShapeOp I Φ (-N) x = -surfaceShapeOp I Φ N x := by
  simp only [surfaceShapeOp_eq_symm, Pi.neg_apply, map_neg, immersionShapeOperator_neg]

theorem surfaceShapeOp_add (Φ N₁ N₂ : M → F) (x : M) : surfaceShapeOp I Φ (N₁ + N₂) x =
    surfaceShapeOp I Φ N₁ x + surfaceShapeOp I Φ N₂ x := by
  simp only [surfaceShapeOp_eq_symm, Pi.add_apply, map_add, immersionShapeOperator_add]

theorem surfaceShapeOp_smul (Φ : M → F) (c : ℝ) (N : M → F) (x : M) :
    surfaceShapeOp I Φ (c • N) x = c • surfaceShapeOp I Φ N x := by
  simp only [surfaceShapeOp_eq_symm, Pi.smul_apply, map_smul, immersionShapeOperator_smul]

@[simp] theorem surfaceMeanCurvature_zero (Φ : M → F) (x : M) :
    surfaceMeanCurvature I Φ 0 x = 0 := by simp [surfaceMeanCurvature_def]

@[simp] theorem surfaceMeanCurvature_neg (Φ N : M → F) (x : M) :
    surfaceMeanCurvature I Φ (-N) x = -surfaceMeanCurvature I Φ N x := by
  simp [surfaceMeanCurvature_def]

theorem surfaceMeanCurvature_smul (Φ : M → F) (c : ℝ) (N : M → F) (x : M) :
    surfaceMeanCurvature I Φ (c • N) x = c * surfaceMeanCurvature I Φ N x := by
  simp [surfaceMeanCurvature_def, surfaceShapeOp_smul, smul_eq_mul]

@[simp] theorem surfaceGaussCurvature_neg (hdim : Module.finrank ℝ E = 2) (Φ N : M → F) (x : M) :
    surfaceGaussCurvature I Φ (-N) x = surfaceGaussCurvature I Φ N x := by
  rw [surfaceGaussCurvature_def, surfaceShapeOp_neg, ← neg_one_smul ℝ, LinearMap.det_smul,
    TauCeti.finrank_tangentSpace, hdim]; simp [surfaceGaussCurvature_def]

theorem IsSurfaceUmbilicAt.neg {Φ N : M → F} {x : M} (h : IsSurfaceUmbilicAt I Φ N x) :
    IsSurfaceUmbilicAt I Φ (-N) x :=
  let ⟨κ, hκ⟩ := h; ⟨-κ, by rw [surfaceShapeOp_neg, hκ, neg_smul]⟩

/-- The surface shape operator `surfaceShapeOp I Φ N x` is symmetric on `T_x M`. -/
theorem isSymmetric_surfaceShapeOp (Φ N : M → F) (x : M) :
    (surfaceShapeOp I Φ N x).IsSymmetric := fun u w ↦ by
  by_cases hΦ : ContMDiffAt I 𝓘(ℝ, F) 2 Φ x
  · exact inner_immersionShapeOperator_comm hΦ _ u w
  · rw [surfaceShapeOp_eq_symm, immersionShapeOperator_of_not_contMDiffAt hΦ]; simp

/-- Riesz-duality formula for `surfaceShapeOp` when `Φ` is `C²` at `x`. -/
theorem inner_surfaceShapeOp_apply {Φ : M → F} {x : M} (hΦ : ContMDiffAt I 𝓘(ℝ, F) 2 Φ x)
    (N : M → F) (u w : TangentSpace I x) : inner ℝ (surfaceShapeOp I Φ N x u) w =
    inner ℝ (manifoldSecondFundamentalForm I 𝓘(ℝ, F) Φ x u w) (N x) :=
  inner_immersionShapeOperator_apply hΦ (N x) u w

private lemma orthonormal_two_of_ne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) : Orthonormal ℝ ![a, b] :=
  ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact hab | exact (real_inner_comm a b).trans hab⟩

private noncomputable def orthonormalBasisOfPair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) : OrthonormalBasis (Fin 2) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank huv (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact huv)

private lemma repr_of_orthonormal_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) (w : V) : w = inner ℝ w u • u + inner ℝ w v • v := by
  let b := orthonormalBasisOfPair hdim huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  conv_lhs => rw [← b.sum_repr' w, Fin.sum_univ_two]
  rw [h01.1, h01.2, real_inner_comm w u, real_inner_comm w v]

private lemma stdOrthonormalPairOfFinrankTwo (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) :
    ∃ u v : V, Orthonormal ℝ ![u, v] := let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  ⟨b 0, b 1, orthonormal_two_of_ne (b.orthonormal.1 0) (b.orthonormal.1 1)
    (b.orthonormal.2 (by decide))⟩

/-- In dimension `2`, `H(x) = ⟪S_x u, u⟫ + ⟪S_x v, v⟫` for any orthonormal pair `u, v`. -/
theorem surfaceMeanCurvature_eq_add_of_orthonormal (hdim : Module.finrank ℝ E = 2) (Φ N : M → F)
    (x : M) {u v : TangentSpace I x} (huv : Orthonormal ℝ ![u, v]) :
    surfaceMeanCurvature I Φ N x =
      inner ℝ (surfaceShapeOp I Φ N x u) u + inner ℝ (surfaceShapeOp I Φ N x v) v := by
  let b := orthonormalBasisOfPair (by rw [TauCeti.finrank_tangentSpace, hdim]) huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  rw [surfaceMeanCurvature_def, (surfaceShapeOp I Φ N x).trace_eq_sum_inner b, Fin.sum_univ_two,
    h01.1, h01.2, real_inner_comm _ u, real_inner_comm _ v]

/-- In dimension `2`, `K(x) = ⟪S_x u, u⟫ * ⟪S_x v, v⟫ - ⟪S_x u, v⟫ ^ 2` for orthonormal `u, v`. -/
theorem surfaceGaussCurvature_eq_of_orthonormal (hdim : Module.finrank ℝ E = 2) (Φ N : M → F)
    (x : M) {u v : TangentSpace I x} (huv : Orthonormal ℝ ![u, v]) :
    surfaceGaussCurvature I Φ N x = inner ℝ (surfaceShapeOp I Φ N x u) u *
      inner ℝ (surfaceShapeOp I Φ N x v) v - (inner ℝ (surfaceShapeOp I Φ N x u) v) ^ 2 := by
  let b := orthonormalBasisOfPair (by rw [TauCeti.finrank_tangentSpace, hdim]) huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  rw [surfaceGaussCurvature_def, ← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, h01.1, h01.2]
  rw [real_inner_comm _ u, real_inner_comm _ v, ← isSymmetric_surfaceShapeOp Φ N x u v,
    real_inner_comm (surfaceShapeOp I Φ N x u) v, sq]

/-- **Umbilic discriminant inequality**: on a `2`-dimensional surface, `4 * K(x) ≤ H(x) ^ 2`. -/
theorem four_mul_surfaceGaussCurvature_le_sq_surfaceMeanCurvature (hdim : Module.finrank ℝ E = 2)
    (Φ N : M → F) (x : M) : 4 * surfaceGaussCurvature I Φ N x ≤
    (surfaceMeanCurvature I Φ N x) ^ 2 := by
  obtain ⟨u, v, huv⟩ := stdOrthonormalPairOfFinrankTwo (TangentSpace I x)
    (by rw [TauCeti.finrank_tangentSpace, hdim])
  rw [surfaceGaussCurvature_eq_of_orthonormal hdim Φ N x huv,
    surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N x huv]
  nlinarith [sq_nonneg (inner ℝ (surfaceShapeOp I Φ N x u) u -
    inner ℝ (surfaceShapeOp I Φ N x v) v), sq_nonneg (inner ℝ (surfaceShapeOp I Φ N x u) v)]

/-- **Umbilic characterization via discriminant**: `x` is umbilic iff `4 * K(x) = H(x) ^ 2`. -/
theorem isSurfaceUmbilicAt_iff_discriminant_eq_zero (hdim : Module.finrank ℝ E = 2)
    (Φ N : M → F) (x : M) : IsSurfaceUmbilicAt I Φ N x ↔
    4 * surfaceGaussCurvature I Φ N x = (surfaceMeanCurvature I Φ N x) ^ 2 := by
  have hT : Module.finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hdim]
  obtain ⟨u, v, huv⟩ := stdOrthonormalPairOfFinrankTwo (TangentSpace I x) hT
  rw [surfaceGaussCurvature_eq_of_orthonormal hdim Φ N x huv,
    surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N x huv]
  let S := surfaceShapeOp I Φ N x; refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun heq ↦ ?_⟩
  · simp only [hκ, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show ‖u‖ = 1 by simpa using huv.1 0,
      show ‖v‖ = 1 by simpa using huv.1 1,
      show inner ℝ u v = 0 by simpa using huv.2 (by decide : (0 : Fin 2) ≠ 1)]
    norm_num; ring
  · let κ := inner ℝ (S u) u
    have hnn := sq_nonneg (κ - inner ℝ (S v) v); have hnd := sq_nonneg (inner ℝ (S u) v)
    have ha : κ = inner ℝ (S v) v := by nlinarith
    have hd : inner ℝ (S u) v = 0 := by nlinarith
    have hu : S u = κ • u := by
      rw [repr_of_orthonormal_two hT huv (S u), hd, zero_smul, add_zero]
    have hv : S v = κ • v := by rw [repr_of_orthonormal_two hT huv (S v), real_inner_comm u (S v),
      ← isSymmetric_surfaceShapeOp Φ N x u v, hd, zero_smul, zero_add, ← ha]
    exact ⟨κ, LinearMap.ext fun w ↦ by rw [LinearMap.smul_apply, LinearMap.id_apply,
      repr_of_orthonormal_two hT huv w, map_add, map_smul, map_smul, hu, hv]; module⟩
end Core

/-! ### 2. Euclidean ambient bridges, Weingarten formula, and Gauss formula -/
section AmbientNormal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- A smooth unit normal field along a continuous map `Φ : M → F` is `C^∞` as `M → F`. -/
theorem IsUnitNormalField.contMDiff_ambient {Φ N : M → F}
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (hΦ : Continuous Φ) : ContMDiff I 𝓘(ℝ, F) ∞ N :=
  fun x ↦ let Φc : C(M, F) := ⟨Φ, hΦ⟩
  ((contMDiffAt_section_iff (IB := I) (F := F) (E := (Φc : M → F) *ᵖ (TangentSpace 𝓘(ℝ, F) :
    F → Type _)) (s := N) x).mp (hN.contMDiff (φ := Φc) x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [trivializationAt,
      FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply])

/-- Differentiating `‖N‖ = 1` gives `⟪mvfderiv I N x u, N x⟫ = 0`. -/
theorem inner_mvfderiv_unitNormal_self_eq_zero {Φ N : M → F}
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (x : M) (u : TangentSpace I x) :
    inner ℝ (mvfderiv I N x u) (N x) = 0 := by
  by_cases hNd : MDiffAt N x
  · have h1 : (fun y : M ↦ inner ℝ (N y) (N y)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      rw [real_inner_self_eq_norm_sq, show ‖N y‖ = 1 from (norm_tangentSpace_vectorSpace
        (x := Φ y) (v := _)).symm.trans (hN.norm_eq_one y), one_pow]
    have h0 := congrArg (fun f : M → ℝ ↦ mvfderiv I f x u) h1
    rw [mvfderiv_const, zero_apply, TauCeti.mvfderiv_inner_apply hNd hNd u,
      real_inner_comm _ (N x)] at h0; linarith
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hNd]; simp

/-- Orthogonality of a unit normal field gives `⟪N x, mvfderiv I Φ x u⟫ = 0`. -/
theorem inner_unitNormal_mvfderiv_eq_zero {Φ N : M → F} (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    (x : M) (u : TangentSpace I x) : inner ℝ (N x) (mvfderiv I Φ x u) = 0 := by
  have h0 : inner ℝ (mfderiv I 𝓘(ℝ, F) Φ x u)
      ((NormedSpace.fromTangentSpace (Φ x)).symm (N x)) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) (hN.mem_orthogonal x)
  rw [inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply] at h0
  exact (real_inner_comm _ _).trans h0

private lemma mdifferentiableAt_pullback_vectorSpace_iff {K : Type*} [FunLike K M F]
    [ContinuousMapClass K M F] (Φ : K) {x : M} (s : Π y : M, TangentSpace 𝓘(ℝ, F) (Φ y)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F (E := (Φ : M → F) *ᵖ
      (TangentSpace 𝓘(ℝ, F) : F → Type _)) y (s y)) x ↔
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ NormedSpace.fromTangentSpace (Φ y) (s y)) x := by
  rw [mdifferentiableAt_section (IB := I) (F := F)
    (E := (Φ : M → F) *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) (s := s)]
  refine ⟨fun h ↦ h.congr_of_eventuallyEq ?_, fun h ↦ h.congr_of_eventuallyEq ?_⟩ <;>
    exact Eventually.of_forall fun y ↦ by simp [trivializationAt,
      FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply]; rfl

private lemma fromTangentSpace_pullbackCovDeriv_model_space [FiniteDimensional ℝ F] {K : Type*}
    [FunLike K M F] [ContinuousMapClass K M F] (Φ : K) {x : M}
    (hΦd : MDifferentiableAt I 𝓘(ℝ, F) Φ x) (s : Π y : M, TangentSpace 𝓘(ℝ, F) (Φ y))
    (hs : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ NormedSpace.fromTangentSpace (Φ y) (s y)) x)
    (u : TangentSpace I x) : NormedSpace.fromTangentSpace (Φ x)
      (pullbackCovDeriv I 𝓘(ℝ, F) Φ s x u) =
      mvfderiv I (fun y ↦ NormedSpace.fromTangentSpace (Φ y) (s y)) x u := by
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) (Φ x)
  have hclm := continuousLinearMapAt_pullback_tangentSpace_apply (leviCivitaConnection 𝓘(ℝ, F) F)
    Φ e (FiberBundle.mem_baseSet_trivializationAt F _ (Φ x)) hΦd
    ((mdifferentiableAt_pullback_vectorSpace_iff Φ s).mpr hs) u
  have h_eq (y : M) (w : TangentSpace 𝓘(ℝ, F) (Φ y)) : e.continuousLinearMapAt ℝ (Φ y) w =
      NormedSpace.fromTangentSpace (Φ y) w := by
    simp only [e, TangentBundle.continuousLinearMapAt_model_space]; rfl
  simp only [h_eq] at hclm; rw [christoffelMap_leviCivita_model_space (Φ x), zero_apply,
    zero_apply, add_zero] at hclm; rwa [← h_eq x _, pullbackCovDeriv_def]

private lemma orthogonal_eq_inner_smul_unitNormal
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F] {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {x : M} {w : TangentSpace 𝓘(ℝ, F) (Φ x)}
    (hw : w ∈ (LinearMap.range (mfderiv I 𝓘(ℝ, F) Φ x).toLinearMap)ᗮ) : w = inner ℝ w
    ((NormedSpace.fromTangentSpace (Φ x)).symm (N x)) •
      (NormedSpace.fromTangentSpace (Φ x)).symm (N x) :=
  eq_inner_smul_of_finrank_orthogonal_eq_one ((finrank_orthogonal_range_mfderiv_eq_one_iff
    hΦ.isIsometricImmersion x).mpr hΦ.finrank_eq_succ) (hN.mem_orthogonal x) (hN.norm_eq_one x) hw
end AmbientNormal

section AmbientTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- **Euclidean Weingarten formula**: `mvfderiv I N x u = -mvfderiv I Φ x (S_x u)`. -/
theorem mvfderiv_unitNormal_eq_neg_surfaceShapeOp {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I N x u = -mvfderiv I Φ x (surfaceShapeOp I Φ N x u) := by
  let Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨Φ, hΦ.isIsometricImmersion.contMDiff⟩
  let Ns : Π y : M, TangentSpace 𝓘(ℝ, F) (Φm y) :=
    fun y ↦ (NormedSpace.fromTangentSpace (Φm y)).symm (N y)
  have hN_md : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (Φm : M → F) *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) y (Ns y)) x :=
    (hN.contMDiff (φ := Φm) x).mdifferentiableAt (by simp)
  have hpb := fromTangentSpace_pullbackCovDeriv_model_space Φm
    (hΦ.isIsometricImmersion.mdifferentiableAt (by simp) x) Ns
    ((IsUnitNormalField.contMDiff_ambient hN Φm.contMDiff.continuous x).mdifferentiableAt
      (by simp)) u
  have hN_orth : Ns x ∈ (LinearMap.range (mfderiv I 𝓘(ℝ, F) Φm x).toLinearMap)ᗮ :=
    hN.mem_orthogonal x
  have h0 : inner ℝ (normalCovDeriv I 𝓘(ℝ, F) Φm Ns x u) (Ns x) = 0 := by
    rw [normalCovDeriv_def, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hN_orth, inner_tangentSpace_vectorSpace,
      show NormedSpace.fromTangentSpace (Φm x) (Ns x) = N x from rfl, hpb]
    exact inner_mvfderiv_unitNormal_self_eq_zero hN x u
  have hcol := orthogonal_eq_inner_smul_unitNormal hΦ hN (normalCovDeriv_mem_orthogonal Φm Ns x u)
  change normalCovDeriv I 𝓘(ℝ, F) Φm Ns x u =
    inner ℝ (normalCovDeriv I 𝓘(ℝ, F) Φm Ns x u) (Ns x) • Ns x at hcol
  have hwein := congrArg (NormedSpace.fromTangentSpace (Φm x))
    (pullback_leviCivitaConnection_normal_eq_weingarten hΦ.isIsometricImmersion hN_md
      (Eventually.of_forall hN.mem_orthogonal) u)
  rw [hpb, hcol, h0, zero_smul, add_zero, map_neg] at hwein; dsimp only [Φm, Ns] at hwein
  change mvfderiv I N x u = -NormedSpace.fromTangentSpace (Φ x)
    (mfderiv I 𝓘(ℝ, F) Φ x (surfaceShapeOp I Φ N x u)) at hwein
  rwa [← mvfderiv_apply_eq_mfderiv_apply] at hwein

/-- Scalar **Euclidean Weingarten formula**: `⟪dN_x u, dΦ_x v⟫ = -⟪S_x u, v⟫`. -/
theorem inner_mvfderiv_unitNormal_mvfderiv {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ (mvfderiv I N x u) (mvfderiv I Φ x v) = -inner ℝ (surfaceShapeOp I Φ N x u) v := by
  rw [mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN x u, inner_neg_left,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← NormedSpace.fromTangentSpace_apply (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x (surfaceShapeOp I Φ N x u)),
    ← NormedSpace.fromTangentSpace_apply (Φ x) (mfderiv I 𝓘(ℝ, F) Φ x v),
    ← inner_tangentSpace_vectorSpace, hΦ.isIsometricImmersion.inner_mfderiv]

/-- **Euclidean Gauss formula**: `d(dΦ(W))_x u = dΦ_x(∇_u W) + ⟪S_x u, W x⟫ • N x`. -/
theorem euclidean_gauss_formula {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {W : Π y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I Φ y (W y)) x u = mvfderiv I Φ x
      (leviCivitaConnection I M W x u) + inner ℝ (surfaceShapeOp I Φ N x u) (W x) • N x := by
  let Φc : C(M, F) := ⟨Φ, hΦ.isIsometricImmersion.contMDiff.continuous⟩
  have hΦ2 : ContMDiffAt I 𝓘(ℝ, F) 2 Φ x :=
    hΦ.isIsometricImmersion.contMDiff.contMDiffAt.of_le (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hg := congrArg (NormedSpace.fromTangentSpace (Φc x))
    (pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (φ := Φc) (hΦ.isIsometricImmersion.of_le (by simp)) hW u)
  rw [fromTangentSpace_pullbackCovDeriv_model_space Φc
      (hΦ.isIsometricImmersion.mdifferentiableAt (by simp) x)
      (fun y ↦ mfderiv I 𝓘(ℝ, F) Φc y (W y))
      (TauCeti.mdifferentiableAt_mvfderiv_apply hΦ2 (by simp) hW) u, map_add] at hg
  simp only [Φc, ContinuousMap.coe_mk] at hg
  have h_ip : inner ℝ (manifoldSecondFundamentalForm I 𝓘(ℝ, F) Φ x u (W x))
      ((NormedSpace.fromTangentSpace (Φ x)).symm (N x)) =
      inner ℝ (surfaceShapeOp I Φ N x u) (W x) := (inner_surfaceShapeOp_apply hΦ2 N u (W x)).symm
  rw [orthogonal_eq_inner_smul_unitNormal hΦ hN
      (manifoldSecondFundamentalForm_mem_orthogonal Φ x u (W x)),
    h_ip, map_smul, ContinuousLinearEquiv.apply_symm_apply] at hg
  simpa only [mvfderiv_apply_eq_mfderiv_apply, NormedSpace.fromTangentSpace_apply] using hg

/-! ### 3. Euclidean Codazzi equation and two-dimensional Theorema Egregium -/
private lemma contMDiffOn_surfaceShapeOp_apply (Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) {N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φm) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φm N)
    {U : Set M} (hU : IsOpen U) {X : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) :
    CMDiff[U] ∞ (T% (fun y ↦ surfaceShapeOp I Φm N y (X y))) :=
  contMDiffOn_immersionShapeOperator_apply hΦ.isIsometricImmersion hU
    (hN.contMDiff (φ := Φm)).contMDiffOn hX

private lemma inner_covDerivSecondFundamentalForm_unitNormal (Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯)
    {N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φm)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φm N) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (A : Π y : M, TangentSpace I y) {B Z : Π y : M, TangentSpace I y}
    (hB : CMDiff[U] ∞ (T% B)) (hZ : CMDiff[U] ∞ (T% Z))
    (hSB : MDiffAt (T% (fun y ↦ surfaceShapeOp I Φm N y (B y))) x) (hZ_md : MDiffAt (T% Z) x) :
    inner ℝ (covDerivSecondFundamentalForm I 𝓘(ℝ, F) Φm A B Z x)
      ((NormedSpace.fromTangentSpace (Φm x)).symm (N x)) =
    inner ℝ (leviCivitaConnection I M (fun y ↦ surfaceShapeOp I Φm N y (B y)) x (A x) -
      surfaceShapeOp I Φm N x (leviCivitaConnection I M B x (A x))) (Z x) := by
  have hΦ2 (y : M) : ContMDiffAt I 𝓘(ℝ, F) 2 Φm y :=
    hΦ.isIsometricImmersion.contMDiff.contMDiffAt.of_le (by simp)
  let sII : Π y : M, TangentSpace 𝓘(ℝ, F) (Φm y) :=
    fun y ↦ manifoldSecondFundamentalForm I 𝓘(ℝ, F) Φm y (B y) (Z y)
  let sIIv : M → F := fun y ↦ NormedSpace.fromTangentSpace (Φm y) (sII y)
  let Nx : TangentSpace 𝓘(ℝ, F) (Φm x) := (NormedSpace.fromTangentSpace (Φm x)).symm (N x)
  have hsII_vec : MDiffAt sIIv x := (mdifferentiableAt_pullback_vectorSpace_iff Φm sII).mp
    (((contMDiffOn_manifoldSecondFundamentalForm_apply hΦ.isIsometricImmersion hU hB hZ x
      hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hder := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hsII_vec
    ((IsUnitNormalField.contMDiff_ambient hN Φm.contMDiff.continuous x).mdifferentiableAt
      (by simp)) (A x)
  have hfun : (fun y ↦ inner ℝ (sIIv y) (N y)) =
      fun y ↦ inner ℝ (surfaceShapeOp I Φm N y (B y)) (Z y) := funext fun y ↦ by
    let Ny : TangentSpace 𝓘(ℝ, F) (Φm y) := (NormedSpace.fromTangentSpace (Φm y)).symm (N y)
    rw [show sIIv y = NormedSpace.fromTangentSpace (Φm y) (sII y) from rfl,
      show N y = NormedSpace.fromTangentSpace (Φm y) Ny from
        (ContinuousLinearEquiv.apply_symm_apply _ _).symm, ← inner_tangentSpace_vectorSpace]
    exact (inner_surfaceShapeOp_apply (hΦ2 y) N (B y) (Z y)).symm
  have hsII_dN : inner ℝ (sIIv x) (mvfderiv I N x (A x)) = 0 := by
    have h0 := inner_manifoldSecondFundamentalForm_mfderiv_eq_zero (I_M := I) (I_N := 𝓘(ℝ, F))
      Φm x (B x) (Z x) (surfaceShapeOp I Φm N x (A x))
    rw [inner_tangentSpace_vectorSpace] at h0
    rw [mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN x (A x), inner_neg_right,
      mvfderiv_apply_eq_mfderiv_apply]; exact neg_eq_zero.mpr h0
  have hpb_sII : inner ℝ (pullbackCovDeriv I 𝓘(ℝ, F) Φm sII x (A x)) Nx =
      inner ℝ (leviCivitaConnection I M (fun y ↦ surfaceShapeOp I Φm N y (B y)) x (A x)) (Z x) +
        inner ℝ (surfaceShapeOp I Φm N x (B x)) (leviCivitaConnection I M Z x (A x)) := by
    rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      fromTangentSpace_pullbackCovDeriv_model_space Φm
        (hΦ.isIsometricImmersion.mdifferentiableAt (by simp) x) sII hsII_vec (A x)]
    rw [hsII_dN, add_zero, hfun] at hder; exact hder.symm.trans
      ((isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq A hSB hZ_md)
  have hshape (u w : TangentSpace I x) :
      inner ℝ (manifoldSecondFundamentalForm I 𝓘(ℝ, F) Φm x u w) Nx =
        inner ℝ (surfaceShapeOp I Φm N x u) w := (inner_surfaceShapeOp_apply (hΦ2 x) N u w).symm
  have hstar :
      (LinearMap.range (mfderiv I 𝓘(ℝ, F) Φm x).toLinearMap)ᗮ.starProjection Nx = Nx :=
    Submodule.starProjection_eq_self_iff.mpr (hN.mem_orthogonal x)
  rw [covDerivSecondFundamentalForm_def, inner_sub_left, inner_sub_left, normalCovDeriv_def,
    Submodule.inner_starProjection_left_eq_right]
  rw [show (LinearMap.range (mfderiv I 𝓘(ℝ, F) Φm x).toLinearMap)ᗮ.starProjection
        ((NormedSpace.fromTangentSpace (Φm x)).symm (N x)) = Nx from hstar,
    show (NormedSpace.fromTangentSpace (Φm x)).symm (N x) = Nx from rfl,
    hpb_sII, hshape, hshape, inner_sub_left]
  ring

/-- **Euclidean Codazzi equation**: `(∇_X (S Y) - S(∇_X Y))_x = (∇_Y (S X) - S(∇_Y X))_x`. -/
theorem euclidean_codazzi_equation {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    leviCivitaConnection I M (fun y ↦ surfaceShapeOp I Φ N y (Y y)) x (X x) -
      surfaceShapeOp I Φ N x (leviCivitaConnection I M Y x (X x)) =
    leviCivitaConnection I M (fun y ↦ surfaceShapeOp I Φ N y (X y)) x (Y x) -
      surfaceShapeOp I Φ N x (leviCivitaConnection I M X x (Y x)) := by
  let Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨Φ, hΦ.isIsometricImmersion.contMDiff⟩
  have hSY := cmd_mdiffAt hU (contMDiffOn_surfaceShapeOp_apply Φm hΦ hN hU hY) hx
  have hSX := cmd_mdiffAt hU (contMDiffOn_surfaceShapeOp_apply Φm hΦ hN hU hX) hx
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ_cmd, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hcod := inner_curvatureTensor_eq_inner_codazzi (φ := Φm) hΦ.isIsometricImmersion hU hx hX
    hY hZ_cmd.contMDiffOn (ν := (NormedSpace.fromTangentSpace (Φm x)).symm (N x))
    (hN.mem_orthogonal x)
  simp only [curvatureTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
    inner_zero_left, inner_sub_left] at hcod
  rw [eq_comm, sub_eq_zero] at hcod; rw [← hZx]
  exact (inner_covDerivSecondFundamentalForm_unitNormal Φm hΦ hN hU hx X hY hZ_cmd.contMDiffOn
    hSY ((hZ_cmd x).mdifferentiableAt (by simp))).symm.trans (hcod.trans
      (inner_covDerivSecondFundamentalForm_unitNormal Φm hΦ hN hU hx Y hX hZ_cmd.contMDiffOn hSX
        ((hZ_cmd x).mdifferentiableAt (by simp))))

/-- **Two-dimensional Theorema Egregium**: for orthonormal `u, v`, `⟪R_x(u, v) v, u⟫ = K(x)`. -/
theorem surfaceGaussCurvature_eq_inner_curvatureTensor (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (x : M) {u v : TangentSpace I x}
    (huv : Orthonormal ℝ ![u, v]) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u =
      surfaceGaussCurvature I Φ N x := by
  let Nx : TangentSpace 𝓘(ℝ, F) (Φ x) := (NormedSpace.fromTangentSpace (Φ x)).symm (N x)
  have hII (a b : TangentSpace I x) : manifoldSecondFundamentalForm I 𝓘(ℝ, F) Φ x a b =
      inner ℝ (surfaceShapeOp I Φ N x a) b • Nx := by
    have hcol := orthogonal_eq_inner_smul_unitNormal hΦ hN
      (manifoldSecondFundamentalForm_mem_orthogonal Φ x a b)
    rwa [← (inner_surfaceShapeOp_apply
      (hΦ.isIsometricImmersion.contMDiff.contMDiffAt.of_le (by simp)) N a b).symm]
  rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm
      (hΦ.isIsometricImmersion.of_le (by simp)) x u v v u,
    curvatureTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, inner_zero_left, zero_add, hII v v, hII u u, hII u v, hII v u]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖Nx‖ = 1 from hN.norm_eq_one x, one_pow, mul_one,
    surfaceGaussCurvature_eq_of_orthonormal hdim Φ N x huv]
  rw [← (isSymmetric_surfaceShapeOp Φ N x u v).trans (real_inner_comm _ _)]; ring

/-- Sectional curvature equals Gauss curvature on a `2`-dimensional surface in Euclidean space. -/
theorem sectionalCurvature_eq_surfaceGaussCurvature (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (x : M)
    {u v : TangentSpace I x} (huv : Orthonormal ℝ ![u, v]) :
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
      x u v = surfaceGaussCurvature I Φ N x := by
  rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I) x u v huv,
    surfaceGaussCurvature_eq_inner_curvatureTensor hdim hΦ hN x huv]

/-! ### 4. Curvature smoothness, local orthonormal principal frames, and connection equations -/
private lemma contMDiffOn_surfaceCurvatures_local (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (x₀ : M) : ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ (surfaceMeanCurvature I Φ N) U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ (surfaceGaussCurvature I Φ N) U := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hU, hx₀, u, huf, huo⟩ := TauCeti.exists_isLocalFrameOn_orthonormal (I := I)
    (F := E) (V := fun x : M ↦ TangentSpace I x) (n := ∞) x₀
  let idx := finCongr hdim.symm
  let Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨Φ, hΦ.isIsometricImmersion.contMDiff⟩
  have hs (i j : Fin 2) := cmd_inner (contMDiffOn_surfaceShapeOp_apply Φm hΦ hN hU
    (huf.contMDiffOn (idx i))) (huf.contMDiffOn (idx j))
  have hp (y : M) (hy : y ∈ U) : Orthonormal ℝ ![u (idx 0) y, u (idx 1) y] :=
    orthonormal_two_of_ne ((huo y hy).1 _) ((huo y hy).1 _)
      ((huo y hy).2 (idx.injective.ne (by decide)))
  exact ⟨U, hU, hx₀, ((hs 0 0).add (hs 1 1)).congr fun y hy ↦
    surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N y (hp y hy),
    (((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).pow 2)).congr fun y hy ↦
      surfaceGaussCurvature_eq_of_orthonormal hdim Φ N y (hp y hy)⟩

/-- On a `2`-dimensional surface immersed in Euclidean space, the mean curvature `H` is `C^∞`. -/
theorem contMDiff_surfaceMeanCurvature (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) :
    ContMDiff I 𝓘(ℝ) ∞ (surfaceMeanCurvature I Φ N) := fun x₀ ↦
  let ⟨_, hU, hx₀, hH, _⟩ := contMDiffOn_surfaceCurvatures_local hdim hΦ hN x₀
  (hH x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)

/-- On a `2`-dimensional surface immersed in Euclidean space, the Gauss curvature `K` is `C^∞`. -/
theorem contMDiff_surfaceGaussCurvature (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) :
    ContMDiff I 𝓘(ℝ) ∞ (surfaceGaussCurvature I Φ N) := fun x₀ ↦
  let ⟨_, hU, hx₀, _, hK⟩ := contMDiffOn_surfaceCurvatures_local hdim hΦ hN x₀
  (hK x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)

private lemma surfaceShapeOp_comp_sub_eig (hdim : Module.finrank ℝ E = 2) (Φ N : M → F) (x : M)
    {κ₁ κ₂ : ℝ} (hsum : κ₁ + κ₂ = surfaceMeanCurvature I Φ N x)
    (hprod : κ₁ * κ₂ = surfaceGaussCurvature I Φ N x) (w : TangentSpace I x) :
    surfaceShapeOp I Φ N x (surfaceShapeOp I Φ N x w - κ₂ • w) =
      κ₁ • (surfaceShapeOp I Φ N x w - κ₂ • w) := by
  have hT : Module.finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hdim]
  obtain ⟨u, v, huv⟩ := stdOrthonormalPairOfFinrankTwo (TangentSpace I x) hT
  let S := surfaceShapeOp I Φ N x; let a := inner ℝ (S u) u; let c := inner ℝ (S v) v
  let d := inner ℝ (S u) v; let α := inner ℝ w u; let β := inner ℝ w v
  have hH : a + c = κ₁ + κ₂ := by
    rw [hsum, surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N x huv]
  have hK : a * c - d ^ 2 = κ₁ * κ₂ := by
    rw [hprod, surfaceGaussCurvature_eq_of_orthonormal hdim Φ N x huv]
  have hSu : S u = a • u + d • v := repr_of_orthonormal_two hT huv (S u)
  have hSv : S v = d • u + c • v := by rw [repr_of_orthonormal_two hT huv (S v),
    real_inner_comm u (S v), ← isSymmetric_surfaceShapeOp Φ N x u v]
  have hw : w = α • u + β • v := repr_of_orthonormal_two hT huv w
  have hSw : S w = (α * a + β * d) • u + (α * d + β * c) • v := by
    rw [hw, map_add, map_smul, map_smul, hSu, hSv]; module
  have hquad : S (S w) + (κ₁ * κ₂) • w = (κ₁ + κ₂) • S w := by
    rw [hSw, map_add, map_smul, map_smul, hSu, hSv, hw, ← hH, ← hK]; module
  rw [map_sub, map_smul, eq_sub_of_add_eq hquad]; module

/-- **Local smooth orthonormal principal frame**: away from any umbilic `x₀`, there exist an
open neighborhood `U`, `C^∞` principal curvatures `κ₁ < κ₂`, and a `C^∞` orthonormal frame
`(e₁, e₂)` on `U` diagonalizing `surfaceShapeOp`. -/
theorem exists_orthonormal_principal_frame_of_not_isSurfaceUmbilicAt
    (hdim : Module.finrank ℝ E = 2) {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {x₀ : M} (hx₀ : ¬IsSurfaceUmbilicAt I Φ N x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ (e₁ e₂ : Π y : M, TangentSpace I y) (κ₁ κ₂ : M → ℝ),
      CMDiff[U] ∞ (T% e₁) ∧ CMDiff[U] ∞ (T% e₂) ∧ ContMDiffOn I 𝓘(ℝ) ∞ κ₁ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ κ₂ U ∧ ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y] ∧ κ₁ y < κ₂ y ∧
        surfaceShapeOp I Φ N y (e₁ y) = κ₁ y • e₁ y ∧
        surfaceShapeOp I Φ N y (e₂ y) = κ₂ y • e₂ y := by
  let H := surfaceMeanCurvature I Φ N; let K := surfaceGaussCurvature I Φ N
  let D : M → ℝ := fun y ↦ H y ^ 2 - 4 * K y
  let κ₁ : M → ℝ := fun y ↦ (H y - Real.sqrt (D y)) / 2
  let κ₂ : M → ℝ := fun y ↦ (H y + Real.sqrt (D y)) / 2
  have hH := contMDiff_surfaceMeanCurvature hdim hΦ hN
  have hD := (hH.pow 2).sub
    ((contMDiff_const (c := (4 : ℝ))).mul (contMDiff_surfaceGaussCurvature hdim hΦ hN))
  have hD0 : 0 < D x₀ := sub_pos.mpr (lt_of_le_of_ne
    (four_mul_surfaceGaussCurvature_le_sq_surfaceMeanCurvature hdim Φ N x₀)
    (mt (isSurfaceUmbilicAt_iff_discriminant_eq_zero hdim Φ N x₀).mpr hx₀))
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace I x₀, surfaceShapeOp I Φ N x₀ w₀ - κ₂ x₀ • w₀ ≠ 0 :=
    by_contra fun h ↦ hx₀ ⟨κ₂ x₀, LinearMap.ext fun w ↦
      sub_eq_zero.mp (not_ne_iff.mp (not_exists.mp h w))⟩
  obtain ⟨W₁, hW₁, hW₁x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₀
  let X₁ : Π y : M, TangentSpace I y := fun y ↦ surfaceShapeOp I Φ N y (W₁ y) - κ₂ y • W₁ y
  have hX₁0 : X₁ x₀ ≠ 0 := by simpa [X₁, hW₁x] using hw₀
  have : Nontrivial (ℝ ∙ X₁ x₀)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    have hs := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ X₁ x₀)
    rw [finrank_span_singleton hX₁0, TauCeti.finrank_tangentSpace, hdim] at hs; omega)
  obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := exists_ne (0 : (ℝ ∙ X₁ x₀)ᗮ)
  obtain ⟨W₂, hW₂, hW₂x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₀
  let U₁ : Set M := D ⁻¹' Set.Ioi 0
  have hU₁ : IsOpen U₁ := isOpen_Ioi.preimage hD.continuous
  have hsqrt : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (D y)) U₁ := fun y hy ↦
    (Real.contDiffAt_sqrt (ne_of_gt hy)).contMDiffAt.comp_contMDiffWithinAt y
      (hD y).contMDiffWithinAt
  have hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ κ₁ U₁ := (hH.contMDiffOn.sub hsqrt).div_const 2
  have hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ κ₂ U₁ := (hH.contMDiffOn.add hsqrt).div_const 2
  have hX₁ : CMDiff[U₁] ∞ (T% X₁) := ((contMDiffOn_surfaceShapeOp_apply
    ⟨Φ, hΦ.isIsometricImmersion.contMDiff⟩ hΦ hN isOpen_univ hW₁.contMDiffOn).mono
    (Set.subset_univ _)).sub_section (hκ₂.smul_section (hW₁.contMDiffOn.mono (Set.subset_univ _)))
  let Δ : M → ℝ := fun y ↦
    inner ℝ (X₁ y) (X₁ y) * inner ℝ (W₂ y) (W₂ y) - (inner ℝ (X₁ y) (W₂ y)) ^ 2
  have hΔ : ContMDiffOn I 𝓘(ℝ) ∞ Δ U₁ := let hW₂u := hW₂.contMDiffOn.mono (Set.subset_univ U₁)
    ((cmd_inner hX₁ hX₁).mul (cmd_inner hW₂u hW₂u)).sub ((cmd_inner hX₁ hW₂u).pow 2)
  have hΔ0 : 0 < Δ x₀ := by
    simpa [Δ, hW₂x, real_inner_self_eq_norm_sq, show inner ℝ (X₁ x₀) v₀ = 0 from
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) hv₀] using
      mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hX₁0))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hv₀_ne (Subtype.ext h)))
  obtain ⟨U, hUs, hU, hx₀U⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU₁.mem_nhds hD0)
    ((hΔ.continuousOn.continuousAt (hU₁.mem_nhds hD0)).preimage_mem_nhds (Ioi_mem_nhds hΔ0)))
  let vecs : Fin 2 → Π y : M, TangentSpace I y :=
    fun j ↦ match j with | ⟨0, _⟩ => X₁ | ⟨1, _⟩ => W₂
  let e : Fin 2 → Π y : M, TangentSpace I y :=
    fun i y ↦ gramSchmidtNormed ℝ (fun j : Fin 2 ↦ vecs j y) i
  have hU1 : U ⊆ U₁ := hUs.trans Set.inter_subset_left
  have hli (y : M) (hy : y ∈ U) : LinearIndependent ℝ (fun j : Fin 2 ↦ vecs j y) := by
    rw [show (fun j : Fin 2 ↦ vecs j y) = ![X₁ y, W₂ y] by ext j; fin_cases j <;> rfl,
      ← Matrix.det_gram_ne_zero_iff_linearIndependent, Matrix.real_det_gram_fin_two]
    exact (hUs hy).2.ne'
  have hvecs (y : M) (hy : y ∈ U) : ∀ j : Fin 2, CMDiffAt ∞ (T% (vecs j)) y
    | ⟨0, _⟩ => (hX₁ y (hU1 hy)).contMDiffAt (hU₁.mem_nhds (hU1 hy))
    | ⟨1, _⟩ => hW₂ y
  have he (i : Fin 2) : CMDiff[U] ∞ (T% (e i)) := fun y hy ↦ by
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.gramSchmidtNormed_bundle (I := I) (F := E) (v := vecs) (j := i)
    exacts [fun j _ ↦ hvecs y hy j, (hli y hy).linearIndepOn _]
  refine ⟨U, hU, hx₀U, e 0, e 1, κ₁, κ₂, he 0, he 1, hκ₁.mono hU1, hκ₂.mono hU1, fun y hy ↦ ?_⟩
  have hoe := gramSchmidtNormed_orthonormal (hli y hy)
  have hop := orthonormal_two_of_ne (hoe.1 0) (hoe.1 1) (hoe.2 (by decide))
  have hDy : 0 < D y := hU1 hy; have hsum : κ₁ y + κ₂ y = H y := by simp only [κ₁, κ₂]; ring
  have hprod : κ₁ y * κ₂ y = K y := by
    calc ((H y - Real.sqrt (D y)) / 2) * ((H y + Real.sqrt (D y)) / 2)
        = (H y ^ 2 - (Real.sqrt (D y)) ^ 2) / 4 := by ring
      _ = K y := by rw [Real.sq_sqrt hDy.le]; simp only [D]; ring
  have he0 : surfaceShapeOp I Φ N y (e 0 y) = κ₁ y • e 0 y := by
    have h0 : e 0 y = ‖X₁ y‖⁻¹ • X₁ y := by
      dsimp only [e, gramSchmidtNormed]; rw [gramSchmidt_def,
        show Finset.Iio (0 : Fin 2) = ∅ from rfl, Finset.sum_empty, sub_zero]; simp; rfl
    rw [h0, map_smul, surfaceShapeOp_comp_sub_eig hdim Φ N y hsum hprod (W₁ y), smul_comm]
  have he1 : surfaceShapeOp I Φ N y (e 1 y) = κ₂ y • e 1 y := by
    have h00 : inner ℝ (surfaceShapeOp I Φ N y (e 0 y)) (e 0 y) = κ₁ y := by
      rw [he0, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖e 0 y‖ = 1 by simpa using hop.1 0, one_pow, mul_one]
    have h10 : inner ℝ (surfaceShapeOp I Φ N y (e 1 y)) (e 0 y) = 0 := by
      rw [isSymmetric_surfaceShapeOp Φ N y (e 1 y) (e 0 y), he0, real_inner_smul_right,
        show inner ℝ (e 1 y) (e 0 y) = 0 by simpa using hop.2 (by decide : (1 : Fin 2) ≠ 0),
        mul_zero]
    rw [repr_of_orthonormal_two (by rw [TauCeti.finrank_tangentSpace, hdim]) hop
        (surfaceShapeOp I Φ N y (e 1 y)), h10, show inner ℝ (surfaceShapeOp I Φ N y (e 1 y))
          (e 1 y) = κ₂ y by linarith [surfaceMeanCurvature_eq_add_of_orthonormal hdim Φ N y hop],
      zero_smul, zero_add]
  exact ⟨hop, by have := Real.sqrt_pos.mpr hDy; simp only [κ₁, κ₂]; linarith, he0, he1⟩
end AmbientTheory

section FrameConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
private lemma inner_leviCivitaConnection_frame_eq_zero {U : Set M} (hU : IsOpen U)
    {s : Π y : M, TangentSpace I y} (hs : CMDiff[U] ∞ (T% s))
    (hnorm : ∀ y ∈ U, ‖s y‖ = 1) {y : M} (hy : y ∈ U) (v : TangentSpace I y) :
    inner ℝ (s y) (leviCivitaConnection I M s y v) = 0 := by
  have h1 : (fun z : M ↦ inner ℝ (s z) (s z)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [real_inner_self_eq_norm_sq, hnorm z hz, one_pow]
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) (cmd_mdiffAt hU hs hy) (cmd_mdiffAt hU hs hy); dsimp only at hm
  rw [h1.mvfderiv_eq, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self,
    real_inner_comm (s y) _] at hm; linarith

/-- **Frame connection equation (first vector)**: `∇_v e₁ = ⟪∇_v e₁, e₂⟫ • e₂`. -/
theorem leviCivitaConnection_orthonormal_frame_fst (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y} (he₁ : CMDiff[U] ∞ (T% e₁))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {y : M} (hy : y ∈ U)
    (v : TangentSpace I y) : leviCivitaConnection I M e₁ y v =
      inner ℝ (leviCivitaConnection I M e₁ y v) (e₂ y) • e₂ y := by
  conv_lhs => rw [repr_of_orthonormal_two (by rw [TauCeti.finrank_tangentSpace, hdim])
    (horth y hy) (leviCivitaConnection I M e₁ y v)]
  rw [real_inner_comm (e₁ y) _, inner_leviCivitaConnection_frame_eq_zero hU he₁
    (fun z hz ↦ by simpa using (horth z hz).1 0) hy v, zero_smul, zero_add]

/-- **Frame connection equation (second vector)**: `∇_v e₂ = -⟪∇_v e₁, e₂⟫ • e₁`. -/
theorem leviCivitaConnection_orthonormal_frame_snd (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y} (he₁ : CMDiff[U] ∞ (T% e₁))
    (he₂ : CMDiff[U] ∞ (T% e₂)) (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y])
    {y : M} (hy : y ∈ U) (v : TangentSpace I y) : leviCivitaConnection I M e₂ y v =
      -inner ℝ (leviCivitaConnection I M e₁ y v) (e₂ y) • e₁ y := by
  have h12 : (fun z : M ↦ inner ℝ (e₁ z) (e₂ z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    simpa using (horth z hz).2 (by decide : (0 : Fin 2) ≠ 1)
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) (cmd_mdiffAt hU he₁ hy) (cmd_mdiffAt hU he₂ hy); dsimp only at hm
  rw [h12.mvfderiv_eq, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self] at hm
  conv_lhs => rw [repr_of_orthonormal_two (by rw [TauCeti.finrank_tangentSpace, hdim])
    (horth y hy) (leviCivitaConnection I M e₂ y v)]
  rw [real_inner_comm (e₂ y) _, inner_leviCivitaConnection_frame_eq_zero hU he₂
      (fun z hz ↦ by simpa using (horth z hz).1 1) hy v, zero_smul, add_zero,
    real_inner_comm (e₁ y) _, show inner ℝ (e₁ y) (leviCivitaConnection I M e₂ y v) =
      -inner ℝ (leviCivitaConnection I M e₁ y v) (e₂ y) by linarith]

/-- **Frame Lie-bracket identity**: `[e₁, e₂]_y = -⟪∇_{e₁} e₁, e₂⟫ e₁ - ⟪∇_{e₂} e₁, e₂⟫ e₂`. -/
theorem mlieBracket_orthonormal_frame (hdim : Module.finrank ℝ E = 2) {U : Set M} (hU : IsOpen U)
    {e₁ e₂ : Π y : M, TangentSpace I y} (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {y : M} (hy : y ∈ U) : mlieBracket I e₁ e₂ y =
    -inner ℝ (leviCivitaConnection I M e₁ y (e₁ y)) (e₂ y) • e₁ y -
      inner ℝ (leviCivitaConnection I M e₁ y (e₂ y)) (e₂ y) • e₂ y := by
  rw [(((CovariantDerivative.torsion_eq_zero_iff _).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I))
      (cmd_mdiffAt hU he₁ hy) (cmd_mdiffAt hU he₂ hy)).symm,
    leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (e₁ y)]
  nth_rw 1 [leviCivitaConnection_orthonormal_frame_fst hdim hU he₁ horth hy (e₂ y)]
end FrameConnection

/-! ### 5. Concrete witnesses: Euclidean plane and round unit 2-sphere -/
section Witnesses
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "sphereCoe" => ((↑) : Metric.sphere (0 : Euc[3]) 1 → Euc[3])
local instance instFactFinrankSphereThree : Fact (Module.finrank ℝ Euc[3] = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma isUnitNormalField_of_euc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Φ N : M → Euc[3]} (hΦc : ContMDiff I 𝓘(ℝ, Euc[3]) ∞ Φ)
    {V : Euc[3] → Euc[3]} (hV : ContDiff ℝ ∞ V) (hVN : ∀ x, V (Φ x) = N x)
    (hnorm : ∀ x, ‖N x‖ = 1) (horth : ∀ x (u : TangentSpace I x),
      inner ℝ (mvfderiv I Φ x u) (N x) = 0) : IsUnitNormalField I 𝓘(ℝ, Euc[3]) Φ N := by
  let Φm : C^∞⟮I, M; 𝓘(ℝ, Euc[3]), Euc[3]⟯ := ⟨Φ, hΦc⟩
  refine (isUnitNormalField_iff (φ := Φm)).mpr ⟨(Bundle.Pullback.contMDiff_iff Φm
    Φm.contMDiff).mpr ⟨contMDiff_id, (((contMDiff_vectorSpace_iff_contDiff
      (V := fun y : Euc[3] ↦ (NormedSpace.fromTangentSpace y).symm (V y))).2 hV).comp
      hΦc).congr fun x ↦ congrArg (fun v ↦ TotalSpace.mk' Euc[3] (Φ x)
        ((NormedSpace.fromTangentSpace (Φ x)).symm v)) (hVN x).symm⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · change ‖(NormedSpace.fromTangentSpace (Φm x)).symm (N x)‖ = 1
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]; exact hnorm x
  · change (NormedSpace.fromTangentSpace (Φm x)).symm (N x) ∈
      (LinearMap.range (mfderiv I 𝓘(ℝ, Euc[3]) Φm x).toLinearMap)ᗮ
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    change inner ℝ (mfderiv I 𝓘(ℝ, Euc[3]) Φm x u)
      ((NormedSpace.fromTangentSpace (Φm x)).symm (N x)) = 0
    rw [inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
      ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; exact horth x u

/-- The coordinate plane `Euc[2] → Euc[3]` is a hypersurface immersion. -/
theorem isHypersurfaceImmersion_plane : IsHypersurfaceImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) := by
  have heq : (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) = euclideanSpaceIncl 2 3 := by
    funext u; ext i; fin_cases i <;> simp [PaperLib.Geometry.Riemannian.euclideanSpaceIncl_apply]
  exact isHypersurfaceImmersion_iff.mpr ⟨by simpa only [← heq] using
    (isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)).isIsometricImmersion,
    by simp⟩

/-- The upward normal `u ↦ !₂[0, 0, 1]` is a smooth unit normal field along `Euc[2] → Euc[3]`. -/
theorem isUnitNormalField_plane : IsUnitNormalField 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) := by
  let Φ : Euc[2] → Euc[3] := fun u ↦ !₂[u 0, u 1, 0]
  refine isUnitNormalField_of_euc isHypersurfaceImmersion_plane.isIsometricImmersion.contMDiff
    contDiff_const (fun _ ↦ rfl) (fun _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num) fun x u ↦ ?_
  let L : Euc[2] →L[ℝ] Euc[3] := LinearMap.toContinuousLinearMap ⟨⟨Φ, fun a b ↦ by
    ext i; fin_cases i <;> simp [Φ]⟩, fun (c : ℝ) a ↦ by ext i; fin_cases i <;> simp [Φ]⟩
  change inner ℝ (mvfderiv 𝓘(ℝ, Euc[2]) Φ x u) (!₂[0, 0, 1] : Euc[3]) = 0
  rw [mvfderiv_eq_fderiv_apply, show Φ = L from rfl, L.hasFDerivAt.fderiv,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [L, Φ]

/-- The shape operator of `Euc[2] → Euc[3]` is identically zero. -/
theorem surfaceShapeOp_plane (x : Euc[2]) : surfaceShapeOp 𝓘(ℝ, Euc[2])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) x = 0 := by
  ext u
  have hw := mvfderiv_unitNormal_eq_neg_surfaceShapeOp
    isHypersurfaceImmersion_plane isUnitNormalField_plane x u
  rw [mvfderiv_const, zero_apply, zero_eq_neg] at hw
  refine isHypersurfaceImmersion_plane.isIsometricImmersion.mfderiv_injective x ?_
  rw [LinearMap.zero_apply, map_zero, ← mvfderiv_apply_eq_mfderiv_apply]; exact hw

theorem surfaceMeanCurvature_plane (x : Euc[2]) : surfaceMeanCurvature 𝓘(ℝ, Euc[2])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) x = 0 := by
  simp [surfaceMeanCurvature_def, surfaceShapeOp_plane x]

theorem surfaceGaussCurvature_plane (x : Euc[2]) : surfaceGaussCurvature 𝓘(ℝ, Euc[2])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) x = 0 := by
  simp [surfaceGaussCurvature_def, surfaceShapeOp_plane x, TauCeti.finrank_tangentSpace]

theorem isSurfaceUmbilicAt_plane (x : Euc[2]) : IsSurfaceUmbilicAt 𝓘(ℝ, Euc[2])
    (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) x :=
  ⟨0, by simp [surfaceShapeOp_plane x]⟩

/-- The unit `2`-sphere inclusion `Metric.sphere (0 : Euc[3]) 1 → Euc[3]` is an immersion. -/
theorem isHypersurfaceImmersion_sphere_two :
    IsHypersurfaceImmersion (𝓡 2) 𝓘(ℝ, Euc[3]) sphereCoe := isHypersurfaceImmersion_iff.mpr
  ⟨(isIsometricEmbedding_coe_sphere_euclideanSpace 2).isIsometricImmersion.of_le le_top,
    by simp⟩

/-- Outward radial `Subtype.val` is a smooth unit normal field on the unit `2`-sphere. -/
theorem isUnitNormalField_sphere_two :
    IsUnitNormalField (𝓡 2) 𝓘(ℝ, Euc[3]) sphereCoe sphereCoe :=
  isUnitNormalField_of_euc (contMDiff_coe_sphere.of_le le_top) contDiff_id (fun _ ↦ rfl)
    (fun x ↦ mem_sphere_zero_iff_norm.mp x.2)
    fun x u ↦ (real_inner_comm _ _).trans (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x u)

/-- The shape operator of the unit `2`-sphere with outward normal is `-LinearMap.id`. -/
theorem surfaceShapeOp_sphere_two (x : Metric.sphere (0 : Euc[3]) 1) :
    surfaceShapeOp (𝓡 2) sphereCoe sphereCoe x = -LinearMap.id := by
  ext u
  have hw := mvfderiv_unitNormal_eq_neg_surfaceShapeOp
    isHypersurfaceImmersion_sphere_two isUnitNormalField_sphere_two x u
  rw [← map_neg (mvfderiv (𝓡 2) sphereCoe x)] at hw
  exact neg_eq_iff_eq_neg.mp (_root_.injective_mvfderiv_subtypeVal_sphere x hw).symm

theorem surfaceMeanCurvature_sphere_two (x : Metric.sphere (0 : Euc[3]) 1) :
    surfaceMeanCurvature (𝓡 2) sphereCoe sphereCoe x = -2 := by
  rw [surfaceMeanCurvature_def, surfaceShapeOp_sphere_two x, map_neg, LinearMap.trace_id]
  simp [TauCeti.finrank_tangentSpace]

theorem surfaceGaussCurvature_sphere_two (x : Metric.sphere (0 : Euc[3]) 1) :
    surfaceGaussCurvature (𝓡 2) sphereCoe sphereCoe x = 1 := by
  rw [surfaceGaussCurvature_def, surfaceShapeOp_sphere_two x, ← neg_one_smul ℝ,
    LinearMap.det_smul, LinearMap.det_id, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin]; norm_num

theorem isSurfaceUmbilicAt_sphere_two (x : Metric.sphere (0 : Euc[3]) 1) :
    IsSurfaceUmbilicAt (𝓡 2) sphereCoe sphereCoe x := ⟨-1, by simp [surfaceShapeOp_sphere_two x]⟩
end Witnesses
end RiemannianSurface
end
