/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.GauduchonConnection

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Hermitian Scalar Curvatures and Fu--Zhou Identities

Theory of the first and second Hermitian scalar curvatures `s₁(t)` and `s₂(t)` associated with
Gauduchon's canonical family of Hermitian connections `∇^t` (`t ∈ ℝ`), together with the Fu--Zhou
curvature formulas on smooth almost Hermitian manifolds `(M, g, J)` under standard Lean axioms:

1. **Hermitian scalar curvatures**: `AlmostHermitian.firstHermitianScalarCurvature` (`s₁(t)`),
   `AlmostHermitian.secondHermitianScalarCurvature` (`s₂(t)`),
   `AlmostHermitian.chernScalarCurvature` (`s_C = s₁(1)`), and
   `AlmostHermitian.IsKahlerLikeScalarCurvature` (`s = 2 s_C`).
2. **Fu--Zhou identities**: `AlmostHermitian.firstHermitianScalarCurvature_eq`,
   `AlmostHermitian.secondHermitianScalarCurvature_eq`,
   `AlmostHermitian.two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_eq`,
   `AlmostHermitian.two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_of_leeForm_eq_zero`,
   and `AlmostHermitian.IsKahlerStructure.isKahlerLikeScalarCurvature`.

## Main declarations

- `AlmostHermitian.firstHermitianScalarCurvature`,
  `AlmostHermitian.secondHermitianScalarCurvature`,
  `AlmostHermitian.chernScalarCurvature`,
  `AlmostHermitian.IsKahlerLikeScalarCurvature`.
- `AlmostHermitian.firstHermitianScalarCurvature_eq`,
  `AlmostHermitian.secondHermitianScalarCurvature_eq`,
  `AlmostHermitian.two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_eq`,
  `AlmostHermitian.two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_of_leeForm_eq_zero`,
  `AlmostHermitian.IsKahlerStructure.isKahlerLikeScalarCurvature`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace AlmostHermitian

section ScalarCurvatures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def djAux (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma hermitian_isometry_at {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := by
  rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
  exact hJ.inner_apply x u v

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma almostComplexStructureAt_toLinearMap_apply
    (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (J.almostComplexStructureAt x).toLinearMap v = J x v :=
  J.almostComplexStructureAt_apply x v

private def mkBilinCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) : W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (B u)
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }

private lemma mkBilinCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) (u v : W) :
    mkBilinCLM B u v = B u v := rfl

private lemma lichnerowicz_J_section_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M) (u : TangentSpace I x) :
    lichnerowiczConnection J (fun y ↦ J y (Z y)) x u =
      J x (lichnerowiczConnection J Z x u) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hh := (lichnerowiczConnection J).hom_apply (covW := lichnerowiczConnection J)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp))
    (hZ.mdifferentiableAt (x := x) (by simp)) u
  change (lichnerowiczConnection J).hom (lichnerowiczConnection J) J.toEndomorphism x u (Z x) =
    lichnerowiczConnection J (fun y ↦ J y (Z y)) x u -
      J x (lichnerowiczConnection J Z x u) at hh
  rw [lichnerowiczConnection_hom_toEndomorphism_eq_zero J] at hh
  simp only [Pi.zero_apply, zero_apply] at hh
  exact sub_eq_zero.mp hh.symm

private lemma sum_inner_lichnerowicz_leeVectorField_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ⟪lichnerowiczConnection J (leeVectorField J) x
          (stdOrthonormalBasis ℝ (TangentSpace I x) a),
        stdOrthonormalBasis ℝ (TangentSpace I x) a⟫ =
      TauCeti.Manifold.divergence I (leeVectorField J) x -
        (2⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hterm : ∀ a,
      ⟪lichnerowiczConnection J (leeVectorField J) x (e a), e a⟫ =
        ⟪leviCivitaConnection I M (leeVectorField J) x (e a), e a⟫ +
          (2⁻¹ : ℝ) *
            ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e a) (leeVectorField J x), J x (e a)⟫ := fun a ↦ by
    rw [lichnerowiczConnection_apply, inner_sub_left, real_inner_smul_left, hJ.inner_apply_left]
    ring
  dsimp only [e] at hterm
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← TauCeti.Manifold.divergence_eq_sum_inner I (leeVectorField J) x e,
    sum_inner_covDeriv_J_right_eq hJ x (leeVectorField J x), normSq_leeForm_eq_inner hJ x]
  ring

private lemma normSq_dFundamentalPlus_eq_of_finrank_ge_four
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : 4 ≤ Module.finrank ℝ E) (x : M) :
    TauCeti.alternatingFormInner (TangentSpace I x) 3
        (dFundamentalPlus J x) (dFundamentalPlus J x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
          (primitiveDFundamentalPlus J x) (primitiveDFundamentalPlus J x) +
        (((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)⁻¹) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1
            ((leeForm J).1 x) ((leeForm J).1 x) := by
  have hJx := hermitian_isometry_at hJ x
  have hdim_x : 4 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)).toLinearEquiv.finrank_eq]
  have hlee_eq : covectorToOneForm
      (leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)) = (leeForm J).1 x := by
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, covectorToOneForm_apply, leeForm_apply hJ]
  have h := normSq_threeFormPlus_eq (J.almostComplexStructureAt x) hJx hdim_x
    (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
  rw [hlee_eq] at h
  exact h

variable [T2Space M]

private lemma curvatureTensor_gauduchon_sub_lichnerowicz
    (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    {W X Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (gauduchonConnection J t).curvatureTensor x (W x) (X x) (Z x) -
        (lichnerowiczConnection J).curvatureTensor x (W x) (X x) (Z x) =
      t • (lichnerowiczConnection J (fun y ↦ gauduchonSlopeOneForm J y (Z y) (X y)) x (W x) -
          lichnerowiczConnection J (fun y ↦ gauduchonSlopeOneForm J y (Z y) (W y)) x (X x) -
          gauduchonSlopeOneForm J x (Z x) (mlieBracket I W X x) +
          gauduchonSlopeOneForm J x (lichnerowiczConnection J Z x (X x)) (W x) -
          gauduchonSlopeOneForm J x (lichnerowiczConnection J Z x (W x)) (X x)) +
        (t ^ 2) •
          (gauduchonSlopeOneForm J x (gauduchonSlopeOneForm J x (Z x) (X x)) (W x) -
            gauduchonSlopeOneForm J x (gauduchonSlopeOneForm J x (Z x) (W x)) (X x)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [(gauduchonConnection J t).curvatureTensor_apply x hW hX hZ,
    (lichnerowiczConnection J).curvatureTensor_apply x hW hX hZ,
    gauduchonConnection_eq_lichnerowicz_addOneForm]
  have hBX : CMDiff ∞ (T% (fun y ↦ gauduchonSlopeOneForm J y (Z y) (X y))) :=
    contMDiff_gauduchonSlopeOneForm_section J hZ hX
  have hBW : CMDiff ∞ (T% (fun y ↦ gauduchonSlopeOneForm J y (Z y) (W y))) :=
    contMDiff_gauduchonSlopeOneForm_section J hZ hW
  rw [(lichnerowiczConnection J).curvatureOperator_addOneForm
      (fun y ↦ t • gauduchonSlopeOneForm J y)
      (((lichnerowiczConnection J).contMDiff_apply hW hZ).mdifferentiableAt (by simp))
      (((lichnerowiczConnection J).contMDiff_apply hX hZ).mdifferentiableAt (by simp))
      ((contMDiff_const.smul_section hBW).mdifferentiableAt (by simp))
      ((contMDiff_const.smul_section hBX).mdifferentiableAt (by simp))]
  have hdX : lichnerowiczConnection J
      (fun y ↦ (t • gauduchonSlopeOneForm J y) (Z y) (X y)) x (W x) =
      t • lichnerowiczConnection J (fun y ↦ gauduchonSlopeOneForm J y (Z y) (X y)) x (W x) := by
    have hs := (lichnerowiczConnection J).isCovariantDerivativeOnUniv.smul_const (x := x) t
      (hBX.mdifferentiableAt (by simp))
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f (W x)) hs
  have hdW : lichnerowiczConnection J
      (fun y ↦ (t • gauduchonSlopeOneForm J y) (Z y) (W y)) x (X x) =
      t • lichnerowiczConnection J (fun y ↦ gauduchonSlopeOneForm J y (Z y) (W y)) x (X x) := by
    have hs := (lichnerowiczConnection J).isCovariantDerivativeOnUniv.smul_const (x := x) t
      (hBW.mdifferentiableAt (by simp))
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f (X x)) hs
  rw [hdX, hdW]
  simp only [smul_apply, map_smul, smul_smul, ← sq]
  module

private lemma curvatureTensor_gauduchon_zero
    (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) (w u z : TangentSpace I x) :
    (gauduchonConnection J 0).curvatureTensor x w u z =
      (lichnerowiczConnection J).curvatureTensor x w u z := by
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have h := curvatureTensor_gauduchon_sub_lichnerowicz J 0 hW hX hZ x
  simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact sub_eq_zero.mp h

/-- The first Hermitian scalar curvature
`s₁(t)(x) = (1 / 4) ∑_{a, b} ⟪R^t(e_a, J e_a)(J e_b), e_b⟫` of `(M, g, J)` with respect to the
Gauduchon connection `∇^t`. -/
def firstHermitianScalarCurvature (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    (x : M) : ℝ :=
  (4⁻¹ : ℝ) * ∑ a, ∑ b,
    ⟪(gauduchonConnection J t).curvatureTensor x
        (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (J x (stdOrthonormalBasis ℝ (TangentSpace I x) a))
        (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
      stdOrthonormalBasis ℝ (TangentSpace I x) b⟫

/-- The second Hermitian scalar curvature
`s₂(t)(x) = (1 / 4) ∑_{a, b} (⟪R^t(e_a, e_b) e_b, e_a⟫ + ⟪R^t(e_a, J e_b)(J e_b), e_a⟫)` of
`(M, g, J)` with respect to the Gauduchon connection `∇^t`. -/
def secondHermitianScalarCurvature (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    (x : M) : ℝ :=
  (4⁻¹ : ℝ) * ∑ a, ∑ b,
    (⟪(gauduchonConnection J t).curvatureTensor x
          (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (stdOrthonormalBasis ℝ (TangentSpace I x) b)
          (stdOrthonormalBasis ℝ (TangentSpace I x) b),
        stdOrthonormalBasis ℝ (TangentSpace I x) a⟫ +
      ⟪(gauduchonConnection J t).curvatureTensor x
          (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b))
          (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
        stdOrthonormalBasis ℝ (TangentSpace I x) a⟫)

/-- The Chern scalar curvature `s_C(x) = s₁(1)(x)` of `(M, g, J)`. -/
def chernScalarCurvature (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) : ℝ :=
  firstHermitianScalarCurvature J 1 x

theorem chernScalarCurvature_eq (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    chernScalarCurvature J x = firstHermitianScalarCurvature J 1 x := by
  unfold chernScalarCurvature
  rfl

/-- An almost Hermitian manifold `(M, g, J)` has Kähler-like scalar curvature if `s = 2 s_C`
identically on `M`. -/
@[expose] def IsKahlerLikeScalarCurvature (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 2 * chernScalarCurvature J x

@[simp]
theorem isKahlerLikeScalarCurvature_iff (J : TauCeti.SmoothAlmostComplexStructure I M) :
    IsKahlerLikeScalarCurvature J ↔
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 2 * chernScalarCurvature J x :=
  Iff.rfl

private lemma secondHermitianScalarCurvature_eq_half_sum
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (t : ℝ) (x : M) :
    secondHermitianScalarCurvature J t x =
      (2⁻¹ : ℝ) * ∑ a, ∑ b,
        ⟪(gauduchonConnection J t).curvatureTensor x
            (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            (stdOrthonormalBasis ℝ (TangentSpace I x) b)
            (stdOrthonormalBasis ℝ (TangentSpace I x) b),
          stdOrthonormalBasis ℝ (TangentSpace I x) a⟫ := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx := hermitian_isometry_at hJ x
  rw [secondHermitianScalarCurvature]
  have hJsum : ∀ a,
      (∑ b, ⟪(gauduchonConnection J t).curvatureTensor x (e a) (J x (e b)) (J x (e b)), e a⟫) =
        ∑ b, ⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫ := fun a ↦ by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun u v ↦ ⟪(gauduchonConnection J t).curvatureTensor x (e a) u v, e a⟫)
        (fun u₁ u₂ v ↦ by rw [map_add, LinearMap.add_apply, inner_add_left])
        (fun r u v ↦ by rw [map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul])
        (fun u v₁ v₂ ↦ by rw [map_add, inner_add_left])
        (fun r u v ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    have hinv := (sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B).symm
    simp only [B, LinearMap.mk₂_apply, almostComplexStructureAt_toLinearMap_apply] at hinv
    exact hinv.symm
  dsimp only [e] at hJsum
  simp only [Finset.sum_add_distrib, hJsum]
  ring

private lemma firstHermitianScalarCurvature_zero_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    firstHermitianScalarCurvature J 0 x =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (5 / 12 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 16 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (1 / 4 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) -
        (2⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) +
        TauCeti.Manifold.divergence I (leeVectorField J) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx := hermitian_isometry_at hJ x
  rw [firstHermitianScalarCurvature]
  simp_rw [curvatureTensor_gauduchon_zero]
  have hterm : ∀ a b,
      ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ =
        ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ +
          (2⁻¹ : ℝ) *
            (∑ c, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
              covDerivFundamental J x (e a) ![e b, e c]) := fun a b ↦ by
    rw [curvatureTensor_lichnerowiczConnection, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_left, inner_sub_left]
    have hR : ⟪J x ((leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a))
        (J x (J x (e b)))), e b⟫ =
        -⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ := by
      rw [J.apply_apply, map_neg]
      change ⟪(J.toEndomorphism x) (-((leviCivitaConnection I M).curvatureTensor x (e a)
          (J x (e a)) (e b))), e b⟫ = _
      rw [(J.toEndomorphism x).map_neg, inner_neg_left, hJ.inner_apply_left,
        hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, real_inner_comm]
      ring
    have hD1 : ⟪djAux J x (e a) (djAux J x (J x (e a)) (J x (e b))), e b⟫ =
        -⟪djAux J x (J x (e a)) (J x (e b)), djAux J x (e a) (e b)⟫ :=
      hJ.inner_hom_left hLC.isMetricCompatible x (e a) _ (e b)
    have hD2 : ⟪djAux J x (J x (e a)) (djAux J x (e a) (J x (e b))), e b⟫ =
        ⟪djAux J x (J x (e a)) (J x (e b)), djAux J x (e a) (e b)⟫ := by
      dsimp only [djAux]
      rw [hJ.inner_hom_left hLC.isMetricCompatible, J.hom_apply_apply, inner_neg_left, neg_neg,
        hJ.inner_apply_left, ← inner_neg_right, ← J.hom_apply_apply, real_inner_comm]
    have hP : ⟪djAux J x (J x (e a)) (J x (e b)), djAux J x (e a) (e b)⟫ =
        ∑ c, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
          covDerivFundamental J x (e a) ![e b, e c] := by
      rw [← e.sum_inner_mul_inner (djAux J x (J x (e a)) (J x (e b))) (djAux J x (e a) (e b))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [real_inner_comm (e c), real_inner_comm (djAux J x (e a) (e b)) (e c)]
      dsimp only [djAux]
      rw [covDerivFundamental_apply hJ, covDerivFundamental_apply hJ]
      simp only [real_inner_comm]
    dsimp only [djAux] at hD1 hD2 hP
    rw [hR, hD1, hD2, hP]; ring
  dsimp only [e] at hterm
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs0 : (4⁻¹ : ℝ) *
      ((∑ a, ∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a)) (J x (e b)),
          e b⟫) +
        (2⁻¹ : ℝ) * ∑ a, ∑ b, ∑ c,
          covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
            covDerivFundamental J x (e a) ![e b, e c]) =
      (2⁻¹ : ℝ) * starScalarCurvature J x +
        (8⁻¹ : ℝ) * ∑ a, ∑ b, ∑ c,
          covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
            covDerivFundamental J x (e a) ![e b, e c] := by
    rw [starScalarCurvature_def]; dsimp only [e]; ring
  dsimp only [e] at hs0
  rw [hs0, sum_covDerivFundamental_J_left_middle_eq hJ x]
  have hgray := starScalarCurvature_sub_scalarCurvature_eq hJ x
  have hdF : TauCeti.alternatingFormInner (TangentSpace I x) 3
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) :=
    normSq_threeForm_eq (J.almostComplexStructureAt x) hJx
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
  have hDF := normSq_covDerivFundamental_eq hJ x
  linarith

private lemma secondHermitianScalarCurvature_zero_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    secondHermitianScalarCurvature J 0 x =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (1 / 12 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 32 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) -
        (1 / 8 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) +
        (2⁻¹ : ℝ) * TauCeti.Manifold.divergence I (leeVectorField J) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx := hermitian_isometry_at hJ x
  rw [secondHermitianScalarCurvature_eq_half_sum hJ 0 x]
  simp_rw [curvatureTensor_gauduchon_zero]
  have hterm : ∀ a b,
      ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫ =
        (2⁻¹ : ℝ) * ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b), e a⟫ +
          (2⁻¹ : ℝ) *
            ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)), J x (e a)⟫ +
          (4⁻¹ : ℝ) * ⟪djAux J x (e b) (e b), djAux J x (e a) (e a)⟫ -
          (4⁻¹ : ℝ) * ⟪djAux J x (e a) (e b), djAux J x (e b) (e a)⟫ := fun a b ↦ by
    rw [curvatureTensor_lichnerowiczConnection, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_left, inner_sub_left, hJ.inner_apply_left]
    have hD1 := hJ.inner_hom_left hLC.isMetricCompatible x (e a) (djAux J x (e b) (e b)) (e a)
    have hD2 := hJ.inner_hom_left hLC.isMetricCompatible x (e b) (djAux J x (e a) (e b)) (e a)
    dsimp only [djAux] at hD1 hD2 ⊢
    rw [hD1, hD2]; ring
  dsimp only [e] at hterm
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : (∑ a, ∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b), e a⟫) =
      (leviCivitaConnection I M).scalarCurvature x := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum_inner_curvatureTensor x e,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ real_inner_comm _ _
  have hdiag : (∑ a, ∑ b, ⟪djAux J x (e b) (e b), djAux J x (e a) (e a)⟫) =
      TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) := by
    have h1 : ∀ a, (∑ b, ⟪djAux J x (e b) (e b), djAux J x (e a) (e a)⟫) =
        ⟪J x (leeVectorField J x), djAux J x (e a) (e a)⟫ := fun a ↦ by
      rw [← sum_inner]; dsimp only [djAux, e]; rw [sum_covDeriv_J_self_eq hJ x]
    simp only [h1]
    rw [← inner_sum]
    dsimp only [djAux, e]
    rw [sum_covDeriv_J_self_eq hJ x, hJ.inner_apply, normSq_leeForm_eq_inner hJ x]
  have hswap : (∑ a, ∑ b, ⟪djAux J x (e a) (e b), djAux J x (e b) (e a)⟫) =
      tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) -
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) :=
    sum_inner_covDeriv_J_swap_eq hJ x
  dsimp only [e] at hs hdiag hswap
  rw [hs, ← starScalarCurvature_eq_sum hJ x, hdiag, hswap]
  have hgray := starScalarCurvature_sub_scalarCurvature_eq hJ x
  have hdF : TauCeti.alternatingFormInner (TangentSpace I x) 3
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) :=
    normSq_threeForm_eq (J.almostComplexStructureAt x) hJx
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
  have hDF := normSq_covDerivFundamental_eq hJ x
  linarith

private lemma firstHermitianScalarCurvature_sub_zero_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (t : ℝ) (x : M) :
    firstHermitianScalarCurvature J t x - firstHermitianScalarCurvature J 0 x =
      (t / 2) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) -
        (t / 2) * TauCeti.Manifold.divergence I (leeVectorField J) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hLichM := isMetricCompatible_lichnerowiczConnection hJ
  have hB := contMDiff_gauduchonSlopeOneForm J
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx := hermitian_isometry_at hJ x
  let Esec : Fin (Module.finrank ℝ (TangentSpace I x)) → Π y : M, TangentSpace I y :=
    fun i ↦ Classical.choose (exists_contMDiff_section_eq I E ∞ (e i))
  have hEsec : ∀ i, CMDiff ∞ (T% (Esec i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).1
  have hEsec_x : ∀ i, Esec i x = e i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).2
  have hJEsec : ∀ i, CMDiff ∞ (T% (fun y ↦ J y (Esec i y))) := fun i ↦
    J.toEndomorphism.contMDiff.clm_bundle_apply (hEsec i)
  have htr_helper : ∀ (U : Π y : M, TangentSpace I y), CMDiff ∞ (T% U) → ∀ u : TangentSpace I x,
      (∑ b, (⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (J y (Esec b y)) (U y)) x u, e b⟫ -
            ⟪gauduchonSlopeOneForm J x
              (J x (lichnerowiczConnection J (Esec b) x u)) (U x), e b⟫)) =
        -⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x u, U x⟫ -
          ⟪J x (leeVectorField J x), leviCivitaConnection I M U x u⟫ := fun U hU u ↦ by
    let β : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      mkBilinCLM (LinearMap.mk₂ ℝ
        (fun p q ↦ ⟪gauduchonSlopeOneForm J y (J.toEndomorphism y p) (U y), q⟫)
        (fun p₁ p₂ q ↦ by rw [map_add, map_add, add_apply, inner_add_left])
        (fun r p q ↦ by rw [map_smul, map_smul, smul_apply, real_inner_smul_left, smul_eq_mul])
        (fun p q₁ q₂ ↦ inner_add_right _ _ _)
        (fun r p q ↦ by rw [real_inner_smul_right, smul_eq_mul]))
    have hβ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ β y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
      simpa only [β, g, mkBilinCLM_apply, LinearMap.mk₂_apply,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
        g.mdifferentiableAt_apply
          ((hB.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply₂
            ((J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply hσ)
            (hU.mdifferentiableAt (x := x) (by simp)))
          hτ
    have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (β y))) =
        fun y ↦ ⟪((-1 : ℝ) • fun z ↦ J z (leeVectorField J z)) y, U y⟫ := by
      funext y
      rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
      simp only [Pi.smul_apply, real_inner_smul_left, neg_one_mul]
      exact sum_inner_gauduchonSlopeOneForm_J hJ y (U y)
    have hm := hLichM.mvfderiv_bilinFormTrace hβ e u
    rw [htr_eq] at hm
    have hJL : CMDiff ∞ (T% (fun z ↦ J z (leeVectorField J z))) :=
      J.toEndomorphism.contMDiff.clm_bundle_apply (contMDiff_leeVectorField J)
    have hlhs : mvfderiv I (fun y ↦ ⟪((-1 : ℝ) • fun z ↦ J z (leeVectorField J z)) y, U y⟫) x u =
        -⟪leviCivitaConnection I M (fun z ↦ J z (leeVectorField J z)) x u, U x⟫ -
          ⟪J x (leeVectorField J x), leviCivitaConnection I M U x u⟫ := by
      have h := hLC.isMetricCompatible.mvfderiv_inner_eq (x := x) (extend E u)
        (((contMDiff_const (c := (-1 : ℝ))).smul_section hJL).mdifferentiableAt (x := x) (by simp))
        (hU.mdifferentiableAt (x := x) (by simp))
      have hs := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (x := x)
        (-1 : ℝ) (hJL.mdifferentiableAt (x := x) (by simp))
      have hs' : leviCivitaConnection I M ((-1 : ℝ) • fun z ↦ J z (leeVectorField J z)) x u =
          -leviCivitaConnection I M (fun z ↦ J z (leeVectorField J z)) x u := by
        simpa using congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f u) hs
      simp only [extend_apply_self] at h
      have h_eq : ((fun _ : M ↦ (-1 : ℝ)) • fun z ↦ J z (leeVectorField J z)) =
          ((-1 : ℝ) • fun z ↦ J z (leeVectorField J z)) := rfl
      have hs1 :
          leviCivitaConnection I M ((fun _ : M ↦ (-1 : ℝ)) • fun z ↦ J z (leeVectorField J z))
            x u =
            -leviCivitaConnection I M (fun z ↦ J z (leeVectorField J z)) x u := by
        rw [h_eq, hs']
      have h' :
          mvfderiv I (fun y ↦ ⟪(-1 : ℝ) • J y (leeVectorField J y), U y⟫) x u =
            -⟪leviCivitaConnection I M (fun z ↦ J z (leeVectorField J z)) x u, U x⟫ -
              ⟪J x (leeVectorField J x), leviCivitaConnection I M U x u⟫ := by
        rw [show (fun y ↦ ⟪(-1 : ℝ) • J y (leeVectorField J y), U y⟫) =
            (fun y ↦ ⟪((fun _ : M ↦ (-1 : ℝ)) • fun z ↦ J z (leeVectorField J z)) y, U y⟫) from
          rfl, h, hs1, h_eq]
        simp only [Pi.smul_apply, neg_one_smul, inner_neg_left]
        ring
      exact h'
    have hrhs : ∀ b,
        (lichnerowiczConnection J).derivBilinearTensor β x (e b) (e b) u =
          ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (J y (Esec b y)) (U y)) x u, e b⟫ -
            ⟪gauduchonSlopeOneForm J x
              (J x (lichnerowiczConnection J (Esec b) x u)) (U x), e b⟫ := fun b ↦ by
      have hd := (lichnerowiczConnection J).derivBilinearTensor_apply hβ
        ((hEsec b).mdifferentiableAt (x := x) (by simp))
        ((hEsec b).mdifferentiableAt (x := x) (by simp)) u
      simp only [hEsec_x] at hd
      have hmv : mvfderiv I (fun y ↦ β y (Esec b y) (Esec b y)) x u =
          ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (J y (Esec b y)) (U y)) x u, e b⟫ +
            ⟪gauduchonSlopeOneForm J x (J x (e b)) (U x),
              lichnerowiczConnection J (Esec b) x u⟫ := by
        have h := hLichM.mvfderiv_inner_eq (x := x) (extend E u)
          ((contMDiff_gauduchonSlopeOneForm_section J (hJEsec b) hU).mdifferentiableAt
            (x := x) (by simp))
          ((hEsec b).mdifferentiableAt (x := x) (by simp))
        simpa [β, mkBilinCLM_apply, extend_apply_self, hEsec_x] using h
      rw [hd, hmv]
      dsimp only [β, mkBilinCLM_apply, LinearMap.mk₂_apply]
      ring
    simp only [hlhs, hrhs] at hm
    exact hm.symm
  rw [firstHermitianScalarCurvature, firstHermitianScalarCurvature, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [curvatureTensor_gauduchon_zero]
  have hrow : ∀ a,
      (∑ b, ⟪(gauduchonConnection J t).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ -
          ∑ b, ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (J x (e a)) (J x (e b)),
            e b⟫) =
        t * (-⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a), J x (e a)⟫ +
          ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (J x (e a)), e a⟫) :=
    fun a ↦ by
      rw [← Finset.sum_sub_distrib]
      have hcurv : ∀ b,
          ⟪(gauduchonConnection J t).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ -
              ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ =
            t * (⟪lichnerowiczConnection J
                    (fun y ↦ gauduchonSlopeOneForm J y (J y (Esec b y)) (J y (Esec a y))) x (e a),
                  e b⟫ -
                ⟪gauduchonSlopeOneForm J x
                    (J x (lichnerowiczConnection J (Esec b) x (e a))) (J x (e a)), e b⟫) -
              t * (⟪lichnerowiczConnection J
                    (fun y ↦ gauduchonSlopeOneForm J y (J y (Esec b y)) (Esec a y)) x (J x (e a)),
                  e b⟫ -
                ⟪gauduchonSlopeOneForm J x
                    (J x (lichnerowiczConnection J (Esec b) x (J x (e a)))) (e a), e b⟫) -
              t * ⟪gauduchonSlopeOneForm J x (J x (e b))
                  (mlieBracket I (Esec a) (fun y ↦ J y (Esec a y)) x), e b⟫ +
              (t ^ 2) *
                (⟪gauduchonSlopeOneForm J x
                    (gauduchonSlopeOneForm J x (J x (e b)) (J x (e a))) (e a), e b⟫ -
                  ⟪gauduchonSlopeOneForm J x
                    (gauduchonSlopeOneForm J x (J x (e b)) (e a)) (J x (e a)), e b⟫) := fun b ↦ by
        have hc := congrArg (fun v ↦ ⟪v, e b⟫)
          (curvatureTensor_gauduchon_sub_lichnerowicz J t (hEsec a) (hJEsec a) (hJEsec b) x)
        simp only [hEsec_x, lichnerowicz_J_section_apply J (hEsec b) x] at hc
        rw [← inner_sub_left, hc]
        simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
        ring
      have h1 := htr_helper (fun y ↦ J y (Esec a y)) (hJEsec a) (e a)
      have h2 := htr_helper (Esec a) (hEsec a) (J x (e a))
      have h3 : (∑ b, ⟪gauduchonSlopeOneForm J x (J x (e b))
          (mlieBracket I (Esec a) (fun y ↦ J y (Esec a y)) x), e b⟫) =
          -⟪J x (leeVectorField J x), mlieBracket I (Esec a) (fun y ↦ J y (Esec a y)) x⟫ :=
        sum_inner_gauduchonSlopeOneForm_J hJ x _
      have h4 : (∑ b, ⟪gauduchonSlopeOneForm J x
          (gauduchonSlopeOneForm J x (J x (e b)) (J x (e a))) (e a), e b⟫) = 0 :=
        sum_inner_gauduchonSlopeOneForm_comp_J_eq_zero hJ x _ _
      have h5 : (∑ b, ⟪gauduchonSlopeOneForm J x
          (gauduchonSlopeOneForm J x (J x (e b)) (e a)) (J x (e a)), e b⟫) = 0 :=
        sum_inner_gauduchonSlopeOneForm_comp_J_eq_zero hJ x _ _
      have htor := (leviCivitaConnection I M).torsion_eq_zero_iff.1
        (torsion_leviCivitaConnection_eq_zero I (M := M))
        ((hEsec a).mdifferentiableAt (x := x) (by simp))
        ((hJEsec a).mdifferentiableAt (x := x) (by simp))
      simp only [hEsec_x] at h1 h2 htor
      simp_rw [hcurv]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, h1, h2, h3, h4, h5, ← htor,
        inner_sub_right]
      ring
  dsimp only [e] at hrow
  simp only [hrow, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hJrot :
      (∑ a, ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (J x (e a)), e a⟫) =
        -(∑ a, ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a),
          J x (e a)⟫) := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun u v ↦
          ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x u, J x v⟫)
        (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left])
        (fun r u v ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
        (fun u v₁ v₂ ↦ by dsimp only; rw [map_add, inner_add_right])
        (fun r u v ↦ by dsimp only; rw [map_smul, real_inner_smul_right, smul_eq_mul])
    have hinv := (sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B).symm
    simp only [B, LinearMap.mk₂_apply, almostComplexStructureAt_toLinearMap_apply,
      J.apply_apply, inner_neg_right, Finset.sum_neg_distrib] at hinv
    have h1 := congrArg Neg.neg hinv
    simpa only [neg_neg] using h1.symm
  dsimp only [e] at hJrot
  rw [hJrot, sum_inner_leviCivita_J_leeVectorField_eq hJ x]
  ring

private lemma secondHermitianScalarCurvature_sub_zero_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (t : ℝ) (x : M) :
    secondHermitianScalarCurvature J t x - secondHermitianScalarCurvature J 0 x =
      ((2⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
            (dFundamentalPlus J x) (dFundamentalPlus J x) -
          (4⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
            ((leeForm J).1 x) ((leeForm J).1 x) +
          (2⁻¹ : ℝ) * TauCeti.Manifold.divergence I (leeVectorField J) x) * t -
        ((4⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
            (dFundamentalPlus J x) (dFundamentalPlus J x) +
          (1 / 8 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
            ((leeForm J).1 x) ((leeForm J).1 x)) * t ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLichM := isMetricCompatible_lichnerowiczConnection hJ
  have hB := contMDiff_gauduchonSlopeOneForm J
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Esec : Fin (Module.finrank ℝ (TangentSpace I x)) → Π y : M, TangentSpace I y :=
    fun i ↦ Classical.choose (exists_contMDiff_section_eq I E ∞ (e i))
  have hEsec : ∀ i, CMDiff ∞ (T% (Esec i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).1
  have hEsec_x : ∀ i, Esec i x = e i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).2
  have htr1 : ∀ a,
      (∑ b, (⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
            ⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫)) =
        (2⁻¹ : ℝ) * ⟪lichnerowiczConnection J (leeVectorField J) x (e a), e a⟫ +
          ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec b) x (e a)), e a⟫ := fun a ↦ by
    let ϕ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      mkBilinCLM (LinearMap.mk₂ ℝ
        (fun p q ↦ ⟪gauduchonSlopeOneForm J y p q, Esec a y⟫)
        (fun p₁ p₂ q ↦ by rw [map_add, add_apply, inner_add_left])
        (fun r p q ↦ by rw [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul])
        (fun p q₁ q₂ ↦ by rw [map_add, inner_add_left])
        (fun r p q ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul]))
    have hϕ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ ϕ y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
      simpa only [ϕ, g, mkBilinCLM_apply, LinearMap.mk₂_apply,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
        g.mdifferentiableAt_apply
          ((hB.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply₂ hσ hτ)
          ((hEsec a).mdifferentiableAt (x := x) (by simp))
    have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (ϕ y))) =
        fun y ↦ ⟪((2⁻¹ : ℝ) • leeVectorField J) y, Esec a y⟫ := by
      funext y
      rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
      change (∑ j, ⟪gauduchonSlopeOneForm J y (stdOrthonormalBasis ℝ (TangentSpace I y) j)
          (stdOrthonormalBasis ℝ (TangentSpace I y) j), Esec a y⟫) = _
      rw [← sum_inner, sum_gauduchonSlopeOneForm_self hJ y]; rfl
    have hm := hLichM.mvfderiv_bilinFormTrace hϕ e (e a)
    rw [htr_eq] at hm
    have hlhs : mvfderiv I (fun y ↦ ⟪((2⁻¹ : ℝ) • leeVectorField J) y, Esec a y⟫) x (e a) =
        (2⁻¹ : ℝ) * ⟪lichnerowiczConnection J (leeVectorField J) x (e a), e a⟫ +
          (2⁻¹ : ℝ) * ⟪leeVectorField J x, lichnerowiczConnection J (Esec a) x (e a)⟫ := by
      have h := hLichM.mvfderiv_inner_eq (x := x) (extend E (e a))
        (((contMDiff_const (c := (2⁻¹ : ℝ))).smul_section
          (contMDiff_leeVectorField J)).mdifferentiableAt (x := x) (by simp))
        ((hEsec a).mdifferentiableAt (x := x) (by simp))
      have hs := (lichnerowiczConnection J).isCovariantDerivativeOnUniv.smul_const (x := x)
        (2⁻¹ : ℝ) ((contMDiff_leeVectorField J).mdifferentiableAt (x := x) (by simp))
      have hs' : lichnerowiczConnection J ((2⁻¹ : ℝ) • leeVectorField J) x (e a) =
          (2⁻¹ : ℝ) • lichnerowiczConnection J (leeVectorField J) x (e a) := by
        simpa using congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f (e a)) hs
      simp only [extend_apply_self, hEsec_x] at h
      have h_eq : ((fun _ : M ↦ (2⁻¹ : ℝ)) • leeVectorField J) =
          ((2⁻¹ : ℝ) • leeVectorField J) := rfl
      have hs1 : lichnerowiczConnection J ((fun _ : M ↦ (2⁻¹ : ℝ)) • leeVectorField J) x (e a) =
          (2⁻¹ : ℝ) • lichnerowiczConnection J (leeVectorField J) x (e a) := by
        rw [h_eq, hs']
      rw [show (fun y ↦ ⟪((2⁻¹ : ℝ) • leeVectorField J) y, Esec a y⟫) =
          (fun y ↦ ⟪((fun _ : M ↦ (2⁻¹ : ℝ)) • leeVectorField J) y, Esec a y⟫) from rfl,
        h, hs1, h_eq]
      simp only [Pi.smul_apply, real_inner_smul_left]
    have hrhs : ∀ b,
        (lichnerowiczConnection J).derivBilinearTensor ϕ x (e b) (e b) (e a) =
          (⟪lichnerowiczConnection J
                (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
              ⟪gauduchonSlopeOneForm J x
                (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫) -
            ⟪gauduchonSlopeOneForm J x (e b)
              (lichnerowiczConnection J (Esec b) x (e a)), e a⟫ +
            ⟪gauduchonSlopeOneForm J x (e b) (e b),
              lichnerowiczConnection J (Esec a) x (e a)⟫ := fun b ↦ by
      have hd := (lichnerowiczConnection J).derivBilinearTensor_apply hϕ
        ((hEsec b).mdifferentiableAt (x := x) (by simp))
        ((hEsec b).mdifferentiableAt (x := x) (by simp)) (e a)
      simp only [hEsec_x] at hd
      have hmv : mvfderiv I (fun y ↦ ϕ y (Esec b y) (Esec b y)) x (e a) =
          ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ +
            ⟪gauduchonSlopeOneForm J x (e b) (e b),
              lichnerowiczConnection J (Esec a) x (e a)⟫ := by
        have h := hLichM.mvfderiv_inner_eq (x := x) (extend E (e a))
          ((contMDiff_gauduchonSlopeOneForm_section J (hEsec b) (hEsec b)).mdifferentiableAt
            (x := x) (by simp))
          ((hEsec a).mdifferentiableAt (x := x) (by simp))
        simpa [ϕ, mkBilinCLM_apply, extend_apply_self, hEsec_x] using h
      rw [hd, hmv]
      dsimp only [ϕ, mkBilinCLM_apply, LinearMap.mk₂_apply]
      rw [hEsec_x a, real_inner_comm (e a)]
      ring
    simp only [hlhs, hrhs, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hm
    have hsumB : (∑ b, ⟪gauduchonSlopeOneForm J x (e b) (e b),
        lichnerowiczConnection J (Esec a) x (e a)⟫) =
        (2⁻¹ : ℝ) * ⟪leeVectorField J x, lichnerowiczConnection J (Esec a) x (e a)⟫ := by
      rw [← sum_inner]; dsimp only [e]
      rw [sum_gauduchonSlopeOneForm_self hJ x, real_inner_smul_left]
    rw [hsumB] at hm
    dsimp only [e] at hm ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  have htr2 : ∀ b,
      (∑ a, (⟪gauduchonSlopeOneForm J x (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
            ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫)) =
        (2⁻¹ : ℝ) * ⟪lichnerowiczConnection J (leeVectorField J) x (e b), e b⟫ -
          ∑ a, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec a) x (e b)), e a⟫ := fun b ↦ by
    let ψ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      mkBilinCLM (LinearMap.mk₂ ℝ
        (fun p q ↦ ⟪gauduchonSlopeOneForm J y (Esec b y) p, q⟫)
        (fun p₁ p₂ q ↦ by rw [map_add, inner_add_left])
        (fun r p q ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
        (fun p q₁ q₂ ↦ inner_add_right _ _ _)
        (fun r p q ↦ by rw [real_inner_smul_right, smul_eq_mul]))
    have hψ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ ψ y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
      simpa only [ψ, g, mkBilinCLM_apply, LinearMap.mk₂_apply,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
        g.mdifferentiableAt_apply
          ((hB.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply₂
            ((hEsec b).mdifferentiableAt (x := x) (by simp)) hσ)
          hτ
    have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (ψ y))) =
        fun y ↦ ⟪(-(2⁻¹ : ℝ) • leeVectorField J) y, Esec b y⟫ := by
      funext y
      rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
      change (∑ j, ⟪gauduchonSlopeOneForm J y (Esec b y)
          (stdOrthonormalBasis ℝ (TangentSpace I y) j),
          stdOrthonormalBasis ℝ (TangentSpace I y) j⟫) = _
      simp only [Pi.smul_apply, real_inner_smul_left]
      exact sum_inner_gauduchonSlopeOneForm_diag hJ y (Esec b y)
    have hm := hLichM.mvfderiv_bilinFormTrace hψ e (e b)
    rw [htr_eq] at hm
    have hlhs : mvfderiv I (fun y ↦ ⟪(-(2⁻¹ : ℝ) • leeVectorField J) y, Esec b y⟫) x (e b) =
        -(2⁻¹ : ℝ) * ⟪lichnerowiczConnection J (leeVectorField J) x (e b), e b⟫ -
          (2⁻¹ : ℝ) * ⟪leeVectorField J x, lichnerowiczConnection J (Esec b) x (e b)⟫ := by
      have h := hLichM.mvfderiv_inner_eq (x := x) (extend E (e b))
        (((contMDiff_const (c := -(2⁻¹ : ℝ))).smul_section
          (contMDiff_leeVectorField J)).mdifferentiableAt (x := x) (by simp))
        ((hEsec b).mdifferentiableAt (x := x) (by simp))
      have hs := (lichnerowiczConnection J).isCovariantDerivativeOnUniv.smul_const (x := x)
        (-(2⁻¹ : ℝ)) ((contMDiff_leeVectorField J).mdifferentiableAt (x := x) (by simp))
      have hs' : lichnerowiczConnection J ((-(2⁻¹ : ℝ)) • leeVectorField J) x (e b) =
          (-(2⁻¹ : ℝ)) • lichnerowiczConnection J (leeVectorField J) x (e b) := by
        simpa using congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f (e b)) hs
      simp only [extend_apply_self, hEsec_x] at h
      have h_eq : ((fun _ : M ↦ -(2⁻¹ : ℝ)) • leeVectorField J) =
          ((-(2⁻¹ : ℝ)) • leeVectorField J) := rfl
      have hs1 :
          lichnerowiczConnection J ((fun _ : M ↦ -(2⁻¹ : ℝ)) • leeVectorField J) x (e b) =
            (-(2⁻¹ : ℝ)) • lichnerowiczConnection J (leeVectorField J) x (e b) := by
        rw [h_eq, hs']
      rw [show (fun y ↦ ⟪(-(2⁻¹ : ℝ) • leeVectorField J) y, Esec b y⟫) =
          (fun y ↦ ⟪((fun _ : M ↦ -(2⁻¹ : ℝ)) • leeVectorField J) y, Esec b y⟫) from rfl,
        h, hs1, h_eq]
      simp only [Pi.smul_apply, real_inner_smul_left]
      ring
    have hrhs : ∀ a,
        (lichnerowiczConnection J).derivBilinearTensor ψ x (e a) (e a) (e b) =
          ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫ -
            ⟪gauduchonSlopeOneForm J x (e b)
              (lichnerowiczConnection J (Esec a) x (e b)), e a⟫ := fun a ↦ by
      have hd := (lichnerowiczConnection J).derivBilinearTensor_apply hψ
        ((hEsec a).mdifferentiableAt (x := x) (by simp))
        ((hEsec a).mdifferentiableAt (x := x) (by simp)) (e b)
      simp only [hEsec_x] at hd
      have hmv : mvfderiv I (fun y ↦ ψ y (Esec a y) (Esec a y)) x (e b) =
          ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫ +
            ⟪gauduchonSlopeOneForm J x (e b) (e a),
              lichnerowiczConnection J (Esec a) x (e b)⟫ := by
        have h := hLichM.mvfderiv_inner_eq (x := x) (extend E (e b))
          ((contMDiff_gauduchonSlopeOneForm_section J (hEsec b) (hEsec a)).mdifferentiableAt
            (x := x) (by simp))
          ((hEsec a).mdifferentiableAt (x := x) (by simp))
        simpa [ψ, mkBilinCLM_apply, extend_apply_self, hEsec_x] using h
      rw [hd, hmv]
      dsimp only [ψ, mkBilinCLM_apply, LinearMap.mk₂_apply]
      rw [hEsec_x b]
      have hsk := inner_gauduchonSlopeOneForm_skew J x (e b) (e a)
        (lichnerowiczConnection J (Esec a) x (e b))
      rw [real_inner_comm (e a) (gauduchonSlopeOneForm J x (e b) _), hsk,
        real_inner_comm (e a)]
      ring
    simp only [hlhs, hrhs, Finset.sum_sub_distrib] at hm
    have hdiag : (∑ a, ⟪gauduchonSlopeOneForm J x
        (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫) =
        -(2⁻¹ : ℝ) * ⟪leeVectorField J x, lichnerowiczConnection J (Esec b) x (e b)⟫ :=
      sum_inner_gauduchonSlopeOneForm_diag hJ x _
    dsimp only [e] at hdiag hm ⊢
    rw [Finset.sum_sub_distrib, hdiag]
    linarith
  rw [secondHermitianScalarCurvature_eq_half_sum hJ t x,
    secondHermitianScalarCurvature_eq_half_sum hJ 0 x, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [curvatureTensor_gauduchon_zero]
  have hcurv : ∀ a b,
      ⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫ -
          ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫ =
        t * ((⟪lichnerowiczConnection J
                (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
              ⟪gauduchonSlopeOneForm J x
                (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫) +
            (⟪gauduchonSlopeOneForm J x
                (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
              ⟪lichnerowiczConnection J
                (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫) -
            ⟪gauduchonSlopeOneForm J x (e b) (mlieBracket I (Esec a) (Esec b) x), e a⟫) +
          (t ^ 2) *
            (⟪gauduchonSlopeOneForm J x (gauduchonSlopeOneForm J x (e b) (e b)) (e a), e a⟫ +
              ⟪gauduchonSlopeOneForm J x (e b) (e a),
                gauduchonSlopeOneForm J x (e a) (e b)⟫) := fun a b ↦ by
    have hc := congrArg (fun v ↦ ⟪v, e a⟫)
      (curvatureTensor_gauduchon_sub_lichnerowicz J t (hEsec a) (hEsec b) (hEsec b) x)
    simp only [hEsec_x] at hc
    rw [← inner_sub_left, hc]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    have hsk := inner_gauduchonSlopeOneForm_skew J x
      (gauduchonSlopeOneForm J x (e b) (e a)) (e b) (e a)
    rw [hsk]; ring
  have hrow_sub : ∀ a,
      (∑ b, ⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫ -
          ∑ b, ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫) =
        ∑ b, (⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫ -
          ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫) := fun a ↦
    (Finset.sum_sub_distrib
      (fun b ↦ ⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫)
      (fun b ↦ ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫)).symm
  dsimp only [e] at hrow_sub hcurv
  have hrow_eq : ∀ a,
      (∑ b, ⟪(gauduchonConnection J t).curvatureTensor x (e a) (e b) (e b), e a⟫ -
          ∑ b, ⟪(lichnerowiczConnection J).curvatureTensor x (e a) (e b) (e b), e a⟫) =
        ∑ b, (t * ((⟪lichnerowiczConnection J
                (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
              ⟪gauduchonSlopeOneForm J x
                (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫) +
            (⟪gauduchonSlopeOneForm J x
                (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
              ⟪lichnerowiczConnection J
                (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫) -
            ⟪gauduchonSlopeOneForm J x (e b) (mlieBracket I (Esec a) (Esec b) x), e a⟫) +
          (t ^ 2) *
            (⟪gauduchonSlopeOneForm J x (gauduchonSlopeOneForm J x (e b) (e b)) (e a), e a⟫ +
              ⟪gauduchonSlopeOneForm J x (e b) (e a),
                gauduchonSlopeOneForm J x (e a) (e b)⟫)) := fun a ↦ by
    rw [hrow_sub a]
    exact Finset.sum_congr rfl fun b _ ↦ hcurv a b
  dsimp only [e] at hrow_eq htr1 htr2
  rw [Finset.sum_congr rfl fun a _ ↦ hrow_eq a]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin1 :
      (∑ a, ∑ b, (⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
            ⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫)) =
        (2⁻¹ : ℝ) * (∑ a, ⟪lichnerowiczConnection J (leeVectorField J) x (e a), e a⟫) +
          ∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec b) x (e a)), e a⟫ := by
    dsimp only [e]
    simp_rw [htr1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin2 :
      (∑ a, ∑ b, (⟪gauduchonSlopeOneForm J x
            (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
          ⟪lichnerowiczConnection J
            (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫)) =
        (2⁻¹ : ℝ) * (∑ b, ⟪lichnerowiczConnection J (leeVectorField J) x (e b), e b⟫) -
          ∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec a) x (e b)), e a⟫ := by
    dsimp only [e]
    rw [Finset.sum_comm]
    simp_rw [htr2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  have hsub_s : ∀ a,
      (∑ b, (⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
            ⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫ +
          (⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
            ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫) -
          ⟪gauduchonSlopeOneForm J x (e b) (mlieBracket I (Esec a) (Esec b) x), e a⟫)) =
        (∑ b, (⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec b y)) x (e a), e a⟫ -
            ⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e a)) (e b), e a⟫)) +
          (∑ b, (⟪gauduchonSlopeOneForm J x
              (lichnerowiczConnection J (Esec b) x (e b)) (e a), e a⟫ -
            ⟪lichnerowiczConnection J
              (fun y ↦ gauduchonSlopeOneForm J y (Esec b y) (Esec a y)) x (e b), e a⟫)) -
          ∑ b, ⟪gauduchonSlopeOneForm J x (e b) (mlieBracket I (Esec a) (Esec b) x), e a⟫ := by
    intro a; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  dsimp only [e] at hsub_s hlin1 hlin2
  simp_rw [hsub_s]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hlin1, hlin2]
  have htor_sum :
      (∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec b) x (e a)), e a⟫) -
          (∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczConnection J (Esec a) x (e b)), e a⟫) -
          (∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (mlieBracket I (Esec a) (Esec b) x), e a⟫) =
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hcongr : ∀ a,
        (∑ b, ⟪gauduchonSlopeOneForm J x (e b)
              (lichnerowiczConnection J (Esec b) x (e a)), e a⟫ -
            ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
              (lichnerowiczConnection J (Esec a) x (e b)), e a⟫ -
            ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
              (mlieBracket I (Esec a) (Esec b) x), e a⟫) =
          ∑ b, ⟪gauduchonSlopeOneForm J x (e b)
            (lichnerowiczDiffOneForm J x (e b) (e a) -
              lichnerowiczDiffOneForm J x (e a) (e b)), e a⟫ := fun a ↦ by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← inner_sub_left, ← inner_sub_left, ← map_sub, ← map_sub]
      congr 2
      have htor := (leviCivitaConnection I M).torsion_eq_zero_iff.1
        (torsion_leviCivitaConnection_eq_zero I (M := M))
        ((hEsec a).mdifferentiableAt (x := x) (by simp))
        ((hEsec b).mdifferentiableAt (x := x) (by simp))
      simp only [hEsec_x] at htor
      rw [lichnerowiczConnection_def, CovariantDerivative.addOneForm_apply,
        CovariantDerivative.addOneForm_apply, add_apply, add_apply, hEsec_x, hEsec_x, ← htor]
      abel
    simp only [hcongr]
    exact sum_inner_gauduchonSlopeOneForm_lichnerowicz_torsion_eq hJ x
  have hquad1 :
      (∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x
          (gauduchonSlopeOneForm J x (e b) (e b)) (e a), e a⟫) =
        -(4⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) := by
    rw [Finset.sum_comm]
    have hb : ∀ b, (∑ a, ⟪gauduchonSlopeOneForm J x
        (gauduchonSlopeOneForm J x (e b) (e b)) (e a), e a⟫) =
        -(2⁻¹ : ℝ) * ⟪leeVectorField J x, gauduchonSlopeOneForm J x (e b) (e b)⟫ := fun b ↦
      sum_inner_gauduchonSlopeOneForm_diag hJ x _
    dsimp only [e] at hb ⊢
    simp only [hb, ← Finset.mul_sum, ← inner_sum]
    rw [sum_gauduchonSlopeOneForm_self hJ x, real_inner_smul_right, normSq_leeForm_eq_inner hJ x]
    ring
  dsimp only [e] at htor_sum hquad1 ⊢
  rw [hquad1, sum_inner_gauduchonSlopeOneForm_swap_eq hJ x,
    sum_inner_lichnerowicz_leeVectorField_eq hJ x]
  linear_combination (t / 2) * htor_sum

private lemma firstHermitianScalarCurvature_eq_all_dim
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (t : ℝ) (x : M) :
    firstHermitianScalarCurvature J t x =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (5 / 12 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 16 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (1 / 4 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) +
        ((t - 1) / 2) * TauCeti.alternatingFormInner (TangentSpace I x) 1
          ((leeForm J).1 x) ((leeForm J).1 x) -
        ((t - 2) / 2) * TauCeti.Manifold.divergence I (leeVectorField J) x := by
  have h0 := firstHermitianScalarCurvature_zero_eq hJ x
  have hsub := firstHermitianScalarCurvature_sub_zero_eq hJ t x
  linarith

omit [T2Space M] in
private lemma neg_divergence_leeVectorField_eq_leeDivergence
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    -TauCeti.Manifold.divergence I (leeVectorField J) x = leeDivergence J x := by
  rw [leeDivergence_eq_neg_divergence]
  congr 1
  congr 1
  funext y
  let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  apply ext_inner_right ℝ
  intro v
  rw [inner_leeVectorField_left hJ y v,
    ← TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M y,
    g.apply_sharp_apply]
  change _ = TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) y v
  rw [TauCeti.SmoothBundleForm.degreeOneEquiv_apply_apply]
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  rw [hv, leeForm_apply hJ]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private lemma finrank_half_sub_one_ne_zero
    (hdim : 4 ≤ Module.finrank ℝ E) (x : M) :
    ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ) ≠ 0 := by
  have hdim_x : 4 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)).toLinearEquiv.finrank_eq]
  have hge2 : 2 ≤ Module.finrank ℝ (TangentSpace I x) / 2 := by omega
  have hlt : (1 : ℝ) < ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < Module.finrank ℝ (TangentSpace I x) / 2)
  linarith

/-- **Fu--Zhou first Hermitian scalar curvature formula**:
`s₁(t) = s / 2 - (5 / 12) ‖(dF)⁻‖² + (1 / 16) ‖N⁰‖² + (1 / 4) ‖(dF)₀⁺‖²`
`+ [1 / (4(n - 1)) + (t - 1) / 2] ‖α_F‖² + ((t - 2) / 2) δ α_F` in real dimension `2 n ≥ 4`. -/
theorem firstHermitianScalarCurvature_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : 4 ≤ Module.finrank ℝ E) (t : ℝ) (x : M) :
    firstHermitianScalarCurvature J t x =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (5 / 12 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 16 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (1 / 4 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (primitiveDFundamentalPlus J x) (primitiveDFundamentalPlus J x) +
        (1 / (4 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) + (t - 1) / 2) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) +
        ((t - 2) / 2) * leeDivergence J x := by
  have hne := finrank_half_sub_one_ne_zero (I := I) hdim x
  have hd : 1 / (4 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) =
      (1 / 4 : ℝ) * (((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)⁻¹) := by
    field_simp [hne]
  rw [hd, ← neg_divergence_leeVectorField_eq_leeDivergence hJ x,
    firstHermitianScalarCurvature_eq_all_dim hJ t x,
    normSq_dFundamentalPlus_eq_of_finrank_ge_four hJ hdim x]
  ring

/-- **Fu--Zhou second Hermitian scalar curvature formula**:
`s₂(t) = s / 2 - (1 / 12) ‖(dF)⁻‖² + (1 / 32) ‖N⁰‖² - ((t² - 2 t) / 4) ‖(dF)₀⁺‖²`
`- [(t² - 2 t) / (4(n - 1)) + (t + 1)² / 8] ‖α_F‖² - ((t + 1) / 2) δ α_F` in dimension `2 n ≥ 4`. -/
theorem secondHermitianScalarCurvature_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : 4 ≤ Module.finrank ℝ E) (t : ℝ) (x : M) :
    secondHermitianScalarCurvature J t x =
      (leviCivitaConnection I M).scalarCurvature x / 2 -
        (1 / 12 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 32 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) -
        ((t ^ 2 - 2 * t) / 4) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (primitiveDFundamentalPlus J x) (primitiveDFundamentalPlus J x) -
        ((t ^ 2 - 2 * t) / (4 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) +
            (t + 1) ^ 2 / 8) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) -
        ((t + 1) / 2) * leeDivergence J x := by
  have h0 := secondHermitianScalarCurvature_zero_eq hJ x
  have hsub := secondHermitianScalarCurvature_sub_zero_eq hJ t x
  have hdFp := normSq_dFundamentalPlus_eq_of_finrank_ge_four hJ hdim x
  have hne := finrank_half_sub_one_ne_zero (I := I) hdim x
  have hd : (t ^ 2 - 2 * t) / (4 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) =
      ((t ^ 2 - 2 * t) / 4) * (((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)⁻¹) := by
    field_simp [hne]
  rw [hd, ← neg_divergence_leeVectorField_eq_leeDivergence hJ x]
  linear_combination h0 + hsub + (-(t ^ 2 - 2 * t) / 4) * hdFp

/-- **Fu--Zhou scalar curvature defect identity**:
`2 s₁(t) - s = -(5 / 6) ‖(dF)⁻‖² + (1 / 8) ‖N⁰‖² + (1 / 2) ‖(dF)₀⁺‖²`
`+ [1 / (2(n - 1)) + (t - 1)] ‖α_F‖² + (t - 2) δ α_F` in real dimension `2 n ≥ 4`. -/
theorem two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : 4 ≤ Module.finrank ℝ E) (t : ℝ) (x : M) :
    2 * firstHermitianScalarCurvature J t x - (leviCivitaConnection I M).scalarCurvature x =
      -(5 / 6 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 8 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (1 / 2 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (primitiveDFundamentalPlus J x) (primitiveDFundamentalPlus J x) +
        (1 / (2 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) + (t - 1)) *
          TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) +
        (t - 2) * leeDivergence J x := by
  have hne := finrank_half_sub_one_ne_zero (I := I) hdim x
  have hd : 2 * (1 / (4 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ))) =
      1 / (2 * ((Module.finrank ℝ (TangentSpace I x) / 2 : ℕ) - 1 : ℝ)) := by
    field_simp [hne]
    ring
  rw [firstHermitianScalarCurvature_eq hJ hdim t x, ← hd]
  ring

/-- When the Lee form `α_F` vanishes identically (cosymplectic / semi-Kähler manifolds),
`2 s₁(t) - s = -(5 / 6) ‖(dF)⁻‖² + (1 / 8) ‖N⁰‖² + (1 / 2) ‖(dF)⁺‖²` is independent of `t`. -/
theorem two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_of_leeForm_eq_zero
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hlee : leeForm J = 0) (t : ℝ) (x : M) :
    2 * firstHermitianScalarCurvature J t x - (leviCivitaConnection I M).scalarCurvature x =
      -(5 / 6 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalMinus J x) (dFundamentalMinus J x) +
        (1 / 8 : ℝ) * tensorTwoFormInner (nijenhuisTraceless J x) (nijenhuisTraceless J x) +
        (1 / 2 : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [firstHermitianScalarCurvature_eq_all_dim hJ t x,
    leeVectorField_eq_zero_of_leeForm_eq_zero hlee,
    TauCeti.Manifold.divergence_eq_sum_inner I 0 x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  have hdiv0 : ∀ a,
      ⟪leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x
          (stdOrthonormalBasis ℝ (TangentSpace I x) a),
        stdOrthonormalBasis ℝ (TangentSpace I x) a⟫ = 0 := fun a ↦ by
    have h0 := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero (x := x)
    rw [h0, zero_apply, inner_zero_left]
  have hlee0 : (leeForm J).1 x = 0 := by rw [hlee]; rfl
  simp only [hdiv0, Finset.sum_const_zero, hlee0, map_zero]
  ring

/-- Every Kähler structure has Kähler-like scalar curvature (`s = 2 s_C`). -/
theorem IsKahlerStructure.isKahlerLikeScalarCurvature
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) :
    IsKahlerLikeScalarCurvature J := by
  obtain ⟨hH, hc, _⟩ := (J.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mp hK
  have hGH := IsKahlerStructure.isKahlerGH hK
  have hd0 : ∀ y, TauCeti.mextDeriv J.fundamentalTwoForm.1 y = 0 := fun y ↦
    (TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hc y
  have hlee : leeForm J = 0 := by
    apply Subtype.ext
    funext y
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    simpa [hd0 y] using leeForm_apply hH y (v 0)
  intro x
  have h := two_mul_firstHermitianScalarCurvature_sub_scalarCurvature_of_leeForm_eq_zero
    hH hlee 1 x
  have hdm : dFundamentalMinus J x = 0 := hGH.1 rfl x
  have hn0 : nijenhuisTraceless J x = 0 := hGH.2.1 rfl x
  have hdp : dFundamentalPlus J x = 0 := by
    change threeFormPlus (J.almostComplexStructureAt x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) = 0
    rw [hd0 x, threeFormPlus_zero]
  rw [hdm, hn0, hdp] at h
  simp only [map_zero, tensorTwoFormInner_zero_left] at h
  rw [chernScalarCurvature]
  linarith

end ScalarCurvatures

end AlmostHermitian
