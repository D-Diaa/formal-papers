/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.GrayHervella
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gray's Star-Scalar Curvature and the Lichnerowicz Connection

Theory of the Lee vector field `α_F^♯`, quadratic contractions of `D F`, Gray's star-scalar
curvature identity relating `s_*` to the Riemannian scalar curvature `s`, and Lichnerowicz's first
canonical Hermitian connection `∇^L` together with its curvature tensor on smooth almost Hermitian
manifolds `(M, g, J)` under standard Lean axioms:

1. **Lee vector field and star-scalar curvature**: `AlmostHermitian.leeVectorField`,
   `AlmostHermitian.contMDiff_leeVectorField`, `AlmostHermitian.inner_leeVectorField_left`,
   `AlmostHermitian.normSq_leeForm_eq_inner`, and `AlmostHermitian.starScalarCurvature`.
2. **Quadratic contractions and Gray's star-scalar curvature identity**:
   `AlmostHermitian.covDerivFundamental_eq`,
   `AlmostHermitian.covDerivFundamental_add_J_left_middle_eq`,
   `AlmostHermitian.sum_dFundamentalPlus_mul_J_middle_right_eq`,
   `AlmostHermitian.sum_inner_covDeriv_J_swap_eq`,
   `AlmostHermitian.sum_covDerivFundamental_J_left_middle_eq`,
   `AlmostHermitian.starScalarCurvature_eq_sum`, and
   `AlmostHermitian.starScalarCurvature_sub_scalarCurvature_eq`.
3. **Lichnerowicz connection and curvature tensor**:
   `AlmostHermitian.lichnerowiczDiffOneForm`, `AlmostHermitian.lichnerowiczConnection`,
   `AlmostHermitian.isMetricCompatible_lichnerowiczConnection`,
   `AlmostHermitian.lichnerowiczConnection_hom_toEndomorphism_eq_zero`, and
   `AlmostHermitian.curvatureTensor_lichnerowiczConnection`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace AlmostHermitian

section AlgebraicAndLee

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma threeForm_swap_01 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![v, u, w] = -Φ ![u, v, w] := by
  have h : ![v, u, w] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 1)

private lemma threeForm_swap_12 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![u, w, v] = -Φ ![u, v, w] := by
  have h : ![u, w, v] = ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (1 : Fin 3) ≠ 2)

private lemma threeForm_swap_02 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![w, v, u] = -Φ ![u, v, w] := by
  have h : ![w, v, u] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 2 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 2)

private lemma threeForm_self_02 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v : W) : Φ ![u, v, u] = 0 := by
  have h := threeForm_swap_02 Φ u v u; linarith

private def mkBilinCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) : W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (B u)
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }

private lemma mkBilinCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) (u v : W) :
    mkBilinCLM B u v = B u v := rfl

private lemma toLinearMap₁₂_mkBilinCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) :
    ContinuousLinearMap.toLinearMap₁₂ (mkBilinCLM B) = B := by
  ext u v; rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma almostComplexStructureAt_toLinearMap_apply
    (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (J.almostComplexStructureAt x).toLinearMap v = J x v :=
  J.almostComplexStructureAt_apply x v

/-! ### 1. Lee Vector Field and Gray--Hervella Decomposition of `DF` -/

/-- The smooth Lee vector field `α_F^♯` metric-dual to the Lee `1`-form `α_F`. -/
def leeVectorField (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x :=
  (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp x
    (TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) x).toLinearMap

/-- Smoothness of the Lee vector field `α_F^♯`. -/
theorem contMDiff_leeVectorField (J : TauCeti.SmoothAlmostComplexStructure I M) :
    CMDiff ∞ (T% (leeVectorField J)) :=
  (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_sharp le_rfl
    (TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J)).contMDiff

/-- Defining metric duality `⟪α_F^♯, v⟫ = α_F(v)` at `x ∈ M`. -/
theorem inner_leeVectorField_left {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (v : TangentSpace I x) :
    ⟪leeVectorField J x, v⟫ =
      leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) v := by
  let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  rw [leeVectorField, ← TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M,
    g.apply_sharp_apply]
  change TauCeti.SmoothBundleForm.degreeOneEquiv (leeForm J) x v = _
  rw [TauCeti.SmoothBundleForm.degreeOneEquiv_apply_apply]
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  rw [hv, leeForm_apply hJ]

/-- When `leeForm J = 0`, the Lee vector field `leeVectorField J` vanishes identically. -/
theorem leeVectorField_eq_zero_of_leeForm_eq_zero {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hlee : leeForm J = 0) : leeVectorField J = 0 := by
  funext x
  rw [leeVectorField, hlee]
  simp

/-- The Lee covector of `dF` agrees with the Lee covector of `(dF)⁺`. -/
theorem leeCovector_dFundamentalPlus_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    leeCovector (J.almostComplexStructureAt x) (dFundamentalPlus J x) =
      leeCovector (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) := by
  let Jx := J.almostComplexStructureAt x
  let Φ := TauCeti.mextDeriv J.fundamentalTwoForm.1 x
  have hJx : ∀ u v : TangentSpace I x, ⟪Jx u, Jx v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
    exact hJ.inner_apply x u v
  have hadd : leeCovector Jx (threeFormMinus Jx Φ + threeFormPlus Jx Φ) =
      leeCovector Jx (threeFormMinus Jx Φ) + leeCovector Jx (threeFormPlus Jx Φ) := by
    ext v; simp only [leeCovector_apply, add_apply, ContinuousAlternatingMap.add_apply,
      Finset.sum_add_distrib, mul_add]
  rw [threeFormMinus_add_threeFormPlus, leeCovector_threeFormMinus_eq_zero Jx hJx Φ, zero_add]
    at hadd
  exact hadd.symm

/-- Squared norm identity `‖α_F‖² = ⟪α_F^♯, α_F^♯⟫`. -/
theorem normSq_leeForm_eq_inner {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) =
      ⟪leeVectorField J x, leeVectorField J x⟫ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [alternatingFormInner_one_eq_sum b]
  have h1 : ∀ i, (leeForm J).1 x ![b i] ^ 2 =
      ⟪leeVectorField J x, b i⟫ * ⟪b i, leeVectorField J x⟫ := fun i ↦ by
    have hi : (leeForm J).1 x ![b i] = ⟪leeVectorField J x, b i⟫ := by
      rw [inner_leeVectorField_left hJ, ← leeForm_apply hJ]
    rw [hi, real_inner_comm (b i), sq]
  simp only [h1]
  exact b.sum_inner_mul_inner (leeVectorField J x) (leeVectorField J x)

/-- Pointwise Gray--Hervella decomposition of `covDerivFundamental` into `(dF)⁻`, `N⁰`, and
`(dF)⁺`. -/
theorem covDerivFundamental_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    covDerivFundamental J x u ![v, w] =
      (3⁻¹ : ℝ) * dFundamentalMinus J x ![u, v, w] -
        (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x u) ![v, w] +
        (2⁻¹ : ℝ) *
          (dFundamentalPlus J x ![u, v, w] - dFundamentalPlus J x ![u, J x v, J x w]) := by
  rw [covDerivFundamental_apply hJ]
  have hk := hJ.two_mul_inner_leviCivita_hom_eq x u v w
  have hn : ⟪J x (J.nijenhuis x v w), u⟫ = nijenhuisTensorForm J x (J x u) ![v, w] := by
    rw [nijenhuisTensorForm_apply, inner_neg_right, real_inner_comm, hJ.inner_apply_left]; ring
  have hd1 : (TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, v, w] : ℝ) =
      dFundamentalMinus J x ![u, v, w] + dFundamentalPlus J x ![u, v, w] :=
    congrArg (fun Φ : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ ↦ Φ ![u, v, w])
      (threeFormMinus_add_threeFormPlus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)).symm
  have hd2 : (TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![u, J x v, J x w] : ℝ) =
      dFundamentalMinus J x ![u, J x v, J x w] + dFundamentalPlus J x ![u, J x v, J x w] :=
    congrArg (fun Φ : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ ↦ Φ ![u, J x v, J x w])
      (threeFormMinus_add_threeFormPlus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)).symm
  have hdm : dFundamentalMinus J x ![u, J x v, J x w] = -dFundamentalMinus J x ![u, v, w] := by
    change threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![u, J x v, J x w] =
      -threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![u, v, w]
    simpa only [almostComplexStructureAt_toLinearMap_apply] using
      threeFormMinus_apply_J_middle_right (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w
  have hnt : nijenhuisTensorForm J x (J x u) ![v, w] =
      nijenhuisTraceless J x (J x u) ![v, w] +
        bianchiThreeForm (nijenhuisTensorForm J x) ![J x u, v, w] := by
    change _ = tracelessTorsionTensor (nijenhuisTensorForm J x) (J x u) ![v, w] + _
    rw [tracelessTorsionTensor_apply]; ring
  have hb := three_mul_bianchi_nijenhuisTensorForm hJ x (J x u) v w
  simp only [J.apply_apply] at hb
  have hdm2 : dFundamentalMinus J x ![-u, J x v, J x w] = dFundamentalMinus J x ![u, v, w] := by
    rw [(threeForm_isLinearMap_one (dFundamentalMinus J x) (J x v) (J x w)).map_neg u, hdm]; ring
  linarith

private lemma nijenhuisTensorForm_J_left_aux (J : TauCeti.SmoothAlmostComplexStructure I M)
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w : TangentSpace I x) :
    nijenhuisTensorForm J x (J x u) ![v, w] = nijenhuisTensorForm J x u ![J x v, w] := by
  rw [nijenhuisTensorForm_apply, nijenhuisTensorForm_apply, J.nijenhuis_apply_left,
    inner_neg_right, inner_neg_right, inner_neg_right, hJ.inner_apply_left]

private lemma nijenhuisTraceless_J_left_middle_aux
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![J x v, w] = -nijenhuisTraceless J x u ![v, w] := by
  change tracelessTorsionTensor (nijenhuisTensorForm J x) (J x u) ![J x v, w] =
    -tracelessTorsionTensor (nijenhuisTensorForm J x) u ![v, w]
  simp only [tracelessTorsionTensor_apply]
  have hn : nijenhuisTensorForm J x (J x u) ![J x v, w] = -nijenhuisTensorForm J x u ![v, w] := by
    rw [nijenhuisTensorForm_J_left_aux J hJ x u (J x v) w, J.apply_apply, nijenhuisTensorForm_apply,
      inner_neg_right]
    have hmn : J.nijenhuis x (-v) w = -J.nijenhuis x v w := by
      have h1 := J.nijenhuis_apply_left (J x v) w
      have h2 := J.nijenhuis_apply_left v w
      simp only [J.apply_apply] at h1
      rw [h1, h2]; dsimp only
      rw [(J.toEndomorphism x).map_neg, neg_neg]
      exact J.apply_apply x (J.nijenhuis x v w)
    rw [hmn, inner_neg_right, nijenhuisTensorForm_apply, inner_neg_right]
  have hb1 := three_mul_bianchi_nijenhuisTensorForm hJ x (J x u) (J x v) w
  have hb2 := three_mul_bianchi_nijenhuisTensorForm hJ x u v w
  simp only [J.apply_apply] at hb1
  have ha1 : dFundamentalMinus J x ![-u, -v, J x w] = dFundamentalMinus J x ![u, v, J x w] := by
    have h1 := (threeForm_isLinearMap_one (dFundamentalMinus J x) (-v) (J x w)).map_neg u
    have h2 := (threeForm_isLinearMap_two (dFundamentalMinus J x) u (J x w)).map_neg v
    linarith
  have ha2 : dFundamentalMinus J x ![J x u, J x v, J x w] =
      -dFundamentalMinus J x ![u, v, J x w] := by
    change threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![J x u, J x v, J x w] =
      -threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![u, v, J x w]
    simpa only [almostComplexStructureAt_toLinearMap_apply] using
      threeFormMinus_apply_J_left_middle (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v (J x w)
  rw [ha1] at hb1; rw [ha2] at hb2; linarith

private lemma nijenhuisTraceless_J_left_right_aux
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![v, J x w] = -nijenhuisTraceless J x u ![v, w] := by
  have hs1 : nijenhuisTraceless J x (J x u) ![v, J x w] =
      -nijenhuisTraceless J x (J x u) ![J x w, v] := by
    have hv : ![v, J x w] = ![J x w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
    rw [hv]; simpa using (nijenhuisTraceless J x (J x u)).toAlternatingMap.map_swap ![J x w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  have hs2 : nijenhuisTraceless J x u ![v, w] = -nijenhuisTraceless J x u ![w, v] := by
    have hv : ![v, w] = ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
    rw [hv]; simpa using (nijenhuisTraceless J x u).toAlternatingMap.map_swap ![w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  rw [hs1, nijenhuisTraceless_J_left_middle_aux hJ, hs2, neg_neg]

/-- Cancellation of `(dF)⁻` and `N⁰` in `DF(u, v, w) + DF(J u, J v, w)`. -/
theorem covDerivFundamental_add_J_left_middle_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    covDerivFundamental J x u ![v, w] + covDerivFundamental J x (J x u) ![J x v, w] =
      dFundamentalPlus J x ![u, v, w] - dFundamentalPlus J x ![u, J x v, J x w] := by
  rw [covDerivFundamental_eq hJ x u v w, covDerivFundamental_eq hJ x (J x u) (J x v) w]
  have hdm : dFundamentalMinus J x ![J x u, J x v, w] = -dFundamentalMinus J x ![u, v, w] := by
    change threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![J x u, J x v, w] =
      -threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![u, v, w]
    simpa only [almostComplexStructureAt_toLinearMap_apply] using
      threeFormMinus_apply_J_left_middle (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w
  have hn : nijenhuisTraceless J x (J x (J x u)) ![J x v, w] =
      -nijenhuisTraceless J x (J x u) ![v, w] := by
    have h1 := nijenhuisTraceless_J_left_middle_aux hJ x (J x u) v w
    rw [J.apply_apply, map_neg, ContinuousAlternatingMap.neg_apply] at h1 ⊢
    linarith
  let Φp := dFundamentalPlus J x
  have hp1 : Φp ![J x u, J x (J x v), J x w] = -Φp ![J x u, v, J x w] := by
    rw [J.apply_apply]; exact (threeForm_isLinearMap_two Φp (J x u) (J x w)).map_neg v
  have hp_sum : Φp ![u, v, w] + Φp ![J x u, J x v, w] + Φp ![J x u, v, J x w] +
      Φp ![u, J x v, J x w] = 2 * Φp ![u, v, w] := by
    have h := threeFormPlus_J_sum_eq_two_mul (J.almostComplexStructureAt x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v w
    simp only [J.almostComplexStructureAt_apply x] at h
    exact h
  change (3⁻¹ : ℝ) * dFundamentalMinus J x ![u, v, w] -
      (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x u) ![v, w] +
      (2⁻¹ : ℝ) * (Φp ![u, v, w] - Φp ![u, J x v, J x w]) +
      ((3⁻¹ : ℝ) * dFundamentalMinus J x ![J x u, J x v, w] -
        (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x (J x u)) ![J x v, w] +
        (2⁻¹ : ℝ) * (Φp ![J x u, J x v, w] - Φp ![J x u, J x (J x v), J x w])) =
    Φp ![u, v, w] - Φp ![u, J x v, J x w]
  rw [hdm, hn, hp1]
  linarith

/-- Trace identity `∑ᵢ ⟪(D_{eᵢ} J) w, J eᵢ⟫ = -⟪α_F^♯, w⟫`. -/
theorem sum_inner_covDeriv_J_right_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (w : TangentSpace I x) :
    ∑ i, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) w,
        J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)⟫ =
      -⟪leeVectorField J x, w⟫ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx : ∀ u v : TangentSpace I x,
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
    exact hJ.inner_apply x u v
  have hterm : ∀ i,
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (b i) w,
          J x (b i)⟫ =
        (3⁻¹ : ℝ) * dFundamentalMinus J x ![b i, w, J x (b i)] -
          (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x (b i)) ![w, J x (b i)] +
          (2⁻¹ : ℝ) * dFundamentalPlus J x ![b i, w, J x (b i)] := fun i ↦ by
    rw [← covDerivFundamental_apply hJ, covDerivFundamental_eq hJ x (b i) w (J x (b i)),
      J.apply_apply, (threeForm_isLinearMap_three (dFundamentalPlus J x) (b i) (J x w)).map_neg _,
      threeForm_self_02 (dFundamentalPlus J x) (b i) (J x w)]
    ring
  have hdm0 : ∑ i, dFundamentalMinus J x ![b i, w, J x (b i)] = 0 := by
    have hm := congrArg (fun α : TangentSpace I x →L[ℝ] ℝ ↦ α w)
      (leeCovector_threeFormMinus_eq_zero (J.almostComplexStructureAt x) hJx
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x))
    simp only [leeCovector_apply, zero_apply, almostComplexStructureAt_toLinearMap_apply] at hm
    have hsw : ∑ i, dFundamentalMinus J x ![b i, w, J x (b i)] =
        -∑ i, dFundamentalMinus J x ![w, b i, J x (b i)] := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ threeForm_swap_01 (dFundamentalMinus J x) w (b i) _
    dsimp only [b] at hsw ⊢
    change (2⁻¹ : ℝ) * ∑ i, dFundamentalMinus J x ![w,
      stdOrthonormalBasis ℝ (TangentSpace I x) i,
      J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)] = 0 at hm
    linarith
  have hn0 : ∑ i, nijenhuisTraceless J x (J x (b i)) ![w, J x (b i)] = 0 := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun v ↦ nijenhuisTraceless J x u ![w, v]
            map_add' := (twoForm_isLinearMap_two (nijenhuisTraceless J x u) w).map_add
            map_smul' := (twoForm_isLinearMap_two (nijenhuisTraceless J x u) w).map_smul }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
        map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by simp [map_smul] }
    have hinv := sum_orthonormalBasis_bilin_J b (J.almostComplexStructureAt x) hJx B
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, almostComplexStructureAt_toLinearMap_apply]
      at hinv
    have hneg : ∑ i, nijenhuisTraceless J x (J x (b i)) ![w, J x (b i)] =
        -∑ i, nijenhuisTraceless J x (b i) ![w, b i] := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ nijenhuisTraceless_J_left_right_aux hJ x (b i) w (b i)
    linarith
  have hdp : (2⁻¹ : ℝ) * ∑ i, dFundamentalPlus J x ![b i, w, J x (b i)] =
      -⟪leeVectorField J x, w⟫ := by
    rw [inner_leeVectorField_left hJ, ← leeCovector_dFundamentalPlus_eq hJ, leeCovector_apply]
    simp only [almostComplexStructureAt_toLinearMap_apply]
    have hsw : ∑ i, dFundamentalPlus J x ![b i, w, J x (b i)] =
        -∑ i, dFundamentalPlus J x ![w, b i, J x (b i)] := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ threeForm_swap_01 (dFundamentalPlus J x) w (b i) _
    dsimp only [b] at hsw ⊢
    rw [hsw]; ring
  dsimp only [b] at hterm hdm0 hn0 hdp
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hdm0, hn0, hdp]
  ring

/-- Self-trace `∑ᵢ (D_{eᵢ} J) eᵢ = J(α_F^♯)`. -/
theorem sum_covDeriv_J_self_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ i, (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) =
      J x (leeVectorField J x) := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  apply ext_inner_right ℝ
  intro w
  rw [sum_inner]
  have hterm : ∀ i,
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i), w⟫ =
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i) (J x w),
          J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)⟫ := fun i ↦ by
    rw [hJ.inner_hom_left hLC.isMetricCompatible,
      ← hJ.inner_apply x _ ((leviCivitaConnection I M).hom _ _ x _ w),
      J.apply_hom_apply, inner_neg_right, neg_neg, real_inner_comm]
  simp only [hterm]
  rw [sum_inner_covDeriv_J_right_eq hJ, hJ.inner_apply_left]

/-! ### 2. Quadratic Contractions of `DF` and `(dF)⁺` -/

/-- Contraction `∑_{a, b, c} (dF)⁺(e_a, e_b, e_c) (dF)⁺(e_a, J e_b, J e_c) = 2 ‖(dF)⁺‖²`. -/
theorem sum_dFundamentalPlus_mul_J_middle_right_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (x : M) :
    ∑ a, ∑ b, ∑ c,
        dFundamentalPlus J x
            ![stdOrthonormalBasis ℝ (TangentSpace I x) a,
              stdOrthonormalBasis ℝ (TangentSpace I x) b,
              stdOrthonormalBasis ℝ (TangentSpace I x) c] *
          dFundamentalPlus J x
            ![stdOrthonormalBasis ℝ (TangentSpace I x) a,
              J x (stdOrthonormalBasis ℝ (TangentSpace I x) b),
              J x (stdOrthonormalBasis ℝ (TangentSpace I x) c)] =
      2 * TauCeti.alternatingFormInner (TangentSpace I x) 3
        (dFundamentalPlus J x) (dFundamentalPlus J x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Φp := dFundamentalPlus J x
  rw [alternatingFormInner_three_self_eq_sum e Φp]
  have hJsum : ∀ a b c,
      Φp ![e a, e b, e c] *
        (Φp ![J x (e a), J x (e b), e c] + Φp ![J x (e a), e b, J x (e c)] +
          Φp ![e a, J x (e b), J x (e c)]) =
        Φp ![e a, e b, e c] ^ 2 := fun a b c ↦ by
    have h := threeFormPlus_J_sum_eq_two_mul (J.almostComplexStructureAt x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (e a) (e b) (e c)
    simp only [J.almostComplexStructureAt_apply x] at h
    change Φp ![e a, e b, e c] + Φp ![J x (e a), J x (e b), e c] +
      Φp ![J x (e a), e b, J x (e c)] + Φp ![e a, J x (e b), J x (e c)] =
      2 * Φp ![e a, e b, e c] at h
    have hsub : Φp ![J x (e a), J x (e b), e c] + Φp ![J x (e a), e b, J x (e c)] +
        Φp ![e a, J x (e b), J x (e c)] = Φp ![e a, e b, e c] := by linarith
    rw [hsub, sq]
  have hc2 : (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), e b, J x (e c)]) =
      ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
    calc (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), e b, J x (e c)])
        = ∑ b, ∑ c, ∑ a, Φp ![e a, e b, e c] * Φp ![J x (e a), e b, J x (e c)] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, Φp ![e c, e a, e b] * Φp ![J x (e c), e a, J x (e b)] := rfl
      _ = ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [threeForm_cyclic_apply Φp (e c) (e a) (e b),
            threeForm_cyclic_apply Φp (J x (e c)) (e a) (J x (e b))]
  have hc1 : (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), J x (e b), e c]) =
      ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
    calc (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), J x (e b), e c])
        = ∑ b, ∑ c, ∑ a, Φp ![e a, e b, e c] * Φp ![J x (e a), J x (e b), e c] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, Φp ![e c, e a, e b] * Φp ![J x (e c), J x (e a), e b] := rfl
      _ = ∑ b, ∑ c, ∑ a, Φp ![e c, e a, e b] * Φp ![J x (e c), J x (e a), e b] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, Φp ![e b, e c, e a] * Φp ![J x (e b), J x (e c), e a] := rfl
      _ = ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← threeForm_cyclic_apply Φp (e a) (e b) (e c),
            ← threeForm_cyclic_apply Φp (e a) (J x (e b)) (J x (e c))]
  have htot : 3 * (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)]) =
      ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2 := by
    have hexp : (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2) =
        (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), J x (e b), e c]) +
        (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![J x (e a), e b, J x (e c)]) +
        (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)]) := by
      simp only [← hJsum, mul_add, Finset.sum_add_distrib]
    linarith
  dsimp only [e, Φp] at htot ⊢
  linarith

/-- Swap contraction `∑_{a, b} ⟪(D_{e_a} J) e_b, (D_{e_b} J) e_a⟫ = ‖DF‖² - ‖dF‖²`. -/
theorem sum_inner_covDeriv_J_swap_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ∑ b,
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            (stdOrthonormalBasis ℝ (TangentSpace I x) b),
          (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (stdOrthonormalBasis ℝ (TangentSpace I x) b)
            (stdOrthonormalBasis ℝ (TangentSpace I x) a)⟫ =
      tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) -
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let F := covDerivFundamental J x
  rw [tensorTwoFormInner_eq_sum, alternatingFormInner_three_self_eq_sum e]
  have hparseval : ∀ a b,
      ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (e a) (e b),
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (e b) (e a)⟫ =
      ∑ c, F (e a) ![e b, e c] * F (e b) ![e a, e c] := fun a b ↦ by
    rw [← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : ⟪e c, (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x (e b) (e a)⟫ =
        ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (e b) (e a), e c⟫ := real_inner_comm _ _
    rw [hc, ← covDerivFundamental_apply hJ, ← covDerivFundamental_apply hJ]
  dsimp only [e] at hparseval
  simp only [hparseval]
  have hdF : ∀ a b c, TauCeti.mextDeriv J.fundamentalTwoForm.1 x ![e a, e b, e c] ^ 2 =
      F (e a) ![e b, e c] ^ 2 + F (e b) ![e c, e a] ^ 2 + F (e c) ![e a, e b] ^ 2 -
        2 * F (e a) ![e b, e c] * F (e b) ![e a, e c] -
        2 * F (e b) ![e c, e a] * F (e c) ![e b, e a] -
        2 * F (e c) ![e a, e b] * F (e a) ![e c, e b] := fun a b c ↦ by
    rw [hJ.mextDeriv_fundamentalTwoForm_eq hLC, ← covDerivFundamental_apply hJ,
      ← covDerivFundamental_apply hJ, ← covDerivFundamental_apply hJ]
    have hs1 : F (e b) ![e c, e a] = -F (e b) ![e a, e c] := by
      have hv : ![e c, e a] = ![e a, e c] ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      simpa using (F (e b)).toAlternatingMap.map_swap ![e a, e c] (by decide : (0 : Fin 2) ≠ 1)
    have hs2 : F (e c) ![e a, e b] = -F (e c) ![e b, e a] := by
      have hv : ![e a, e b] = ![e b, e a] ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      simpa using (F (e c)).toAlternatingMap.map_swap ![e b, e a] (by decide : (0 : Fin 2) ≠ 1)
    have hs3 : F (e a) ![e c, e b] = -F (e a) ![e b, e c] := by
      have hv : ![e c, e b] = ![e b, e c] ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      simpa using (F (e a)).toAlternatingMap.map_swap ![e b, e c] (by decide : (0 : Fin 2) ≠ 1)
    dsimp only [F] at hs1 hs2 hs3 ⊢
    calc (covDerivFundamental J x (e a) ![e b, e c] +
            covDerivFundamental J x (e b) ![e c, e a] +
            covDerivFundamental J x (e c) ![e a, e b]) ^ 2
        = covDerivFundamental J x (e a) ![e b, e c] ^ 2 +
            covDerivFundamental J x (e b) ![e c, e a] ^ 2 +
            covDerivFundamental J x (e c) ![e a, e b] ^ 2 +
            2 * covDerivFundamental J x (e a) ![e b, e c] *
              covDerivFundamental J x (e b) ![e c, e a] +
            2 * covDerivFundamental J x (e b) ![e c, e a] *
              covDerivFundamental J x (e c) ![e a, e b] +
            2 * covDerivFundamental J x (e c) ![e a, e b] *
              covDerivFundamental J x (e a) ![e b, e c] := by ring
      _ = _ := by
          conv_lhs =>
            arg 1; arg 1; arg 2
            rw [hs1]
          conv_lhs =>
            arg 1; arg 2
            rw [hs2]
          conv_lhs =>
            arg 2; arg 2
            rw [← neg_neg (covDerivFundamental J x (e a) ![e b, e c]), ← hs3]
          ring
  have hsq1 : (∑ a, ∑ b, ∑ c, F (e b) ![e c, e a] ^ 2) =
      ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsq2 : (∑ a, ∑ b, ∑ c, F (e c) ![e a, e b] ^ 2) =
      ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2 := by
    calc (∑ a, ∑ b, ∑ c, F (e c) ![e a, e b] ^ 2)
        = ∑ b, ∑ c, ∑ a, F (e c) ![e a, e b] ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, F (e b) ![e c, e a] ^ 2 := rfl
      _ = ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2 := hsq1
  have hcr1 : (∑ a, ∑ b, ∑ c, 2 * F (e b) ![e c, e a] * F (e c) ![e b, e a]) =
      ∑ a, ∑ b, ∑ c, 2 * F (e a) ![e b, e c] * F (e b) ![e a, e c] := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hcr2 : (∑ a, ∑ b, ∑ c, 2 * F (e c) ![e a, e b] * F (e a) ![e c, e b]) =
      ∑ a, ∑ b, ∑ c, 2 * F (e a) ![e b, e c] * F (e b) ![e a, e c] := by
    calc (∑ a, ∑ b, ∑ c, 2 * F (e c) ![e a, e b] * F (e a) ![e c, e b])
        = ∑ b, ∑ c, ∑ a, 2 * F (e c) ![e a, e b] * F (e a) ![e c, e b] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, 2 * F (e b) ![e c, e a] * F (e c) ![e b, e a] := rfl
      _ = ∑ a, ∑ b, ∑ c, 2 * F (e a) ![e b, e c] * F (e b) ![e a, e c] := hcr1
  simp only [hdF, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsq1, hsq2, hcr1, hcr2]
  have h2mul : (∑ a, ∑ b, ∑ c, 2 * F (e a) ![e b, e c] * F (e b) ![e a, e c]) =
      2 * ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] * F (e b) ![e a, e c] := by
    simp only [mul_assoc, ← Finset.mul_sum]
  have hsq_eq : (∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2) =
      ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] * F (e a) ![e b, e c] := by
    simp only [sq]
  rw [h2mul, hsq_eq]
  dsimp only [e, F]
  ring

/-- Contraction `∑_{a, b, c} DF(J e_a, J e_b, e_c) DF(e_a, e_b, e_c) = 4 ‖(dF)⁺‖² - 2 ‖DF‖²`. -/
theorem sum_covDerivFundamental_J_left_middle_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ∑ b, ∑ c,
        covDerivFundamental J x (J x (stdOrthonormalBasis ℝ (TangentSpace I x) a))
            ![J x (stdOrthonormalBasis ℝ (TangentSpace I x) b),
              stdOrthonormalBasis ℝ (TangentSpace I x) c] *
          covDerivFundamental J x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            ![stdOrthonormalBasis ℝ (TangentSpace I x) b,
              stdOrthonormalBasis ℝ (TangentSpace I x) c] =
      4 * TauCeti.alternatingFormInner (TangentSpace I x) 3
          (dFundamentalPlus J x) (dFundamentalPlus J x) -
        2 * tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx : ∀ u v : TangentSpace I x,
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
    exact hJ.inner_apply x u v
  let F := covDerivFundamental J x
  let Φp := dFundamentalPlus J x
  have hsum_sq : (∑ a, ∑ b, ∑ c, (F (e a) ![e b, e c] + F (J x (e a)) ![J x (e b), e c]) ^ 2) =
      ∑ a, ∑ b, ∑ c, (Φp ![e a, e b, e c] - Φp ![e a, J x (e b), J x (e c)]) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [covDerivFundamental_add_J_left_middle_eq hJ x (e a) (e b) (e c)]
  have hF_J : (∑ a, ∑ b, ∑ c, F (J x (e a)) ![J x (e b), e c] ^ 2) =
      ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2 := by
    have h1 : ∀ a c, (∑ b, F (J x (e a)) ![J x (e b), e c] ^ 2) =
        ∑ b, F (J x (e a)) ![e b, e c] ^ 2 := fun a c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ F (J x (e a)) ![u, e c] * F (J x (e a)) ![v, e c])
          (fun u₁ u₂ v ↦ by
            rw [(twoForm_isLinearMap_one (F (J x (e a))) (e c)).map_add]; ring)
          (fun r u v ↦ by
            rw [(twoForm_isLinearMap_one (F (J x (e a))) (e c)).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by
            rw [(twoForm_isLinearMap_one (F (J x (e a))) (e c)).map_add]; ring)
          (fun r u v ↦ by
            rw [(twoForm_isLinearMap_one (F (J x (e a))) (e c)).map_smul]
            simp [mul_left_comm])
      simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
        sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have h2 : ∀ b c, (∑ a, F (J x (e a)) ![e b, e c] ^ 2) = ∑ a, F (e a) ![e b, e c] ^ 2 :=
      fun b c ↦ by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ (fun u v ↦ F u ![e b, e c] * F v ![e b, e c])
            (fun u₁ u₂ v ↦ by simp [map_add, add_mul])
            (fun r u v ↦ by simp [map_smul, mul_assoc])
            (fun u v₁ v₂ ↦ by simp [map_add, mul_add])
            (fun r u v ↦ by simp [map_smul, mul_left_comm])
        simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
          sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    calc (∑ a, ∑ b, ∑ c, F (J x (e a)) ![J x (e b), e c] ^ 2)
        = ∑ a, ∑ c, ∑ b, F (J x (e a)) ![J x (e b), e c] ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, F (J x (e a)) ![e b, e c] ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ h1 a c
      _ = ∑ c, ∑ b, ∑ a, F (J x (e a)) ![e b, e c] ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, F (e a) ![e b, e c] ^ 2 :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ h2 b c
      _ = ∑ c, ∑ a, ∑ b, F (e a) ![e b, e c] ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hΦ_J : (∑ a, ∑ b, ∑ c, Φp ![e a, J x (e b), J x (e c)] ^ 2) =
      ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : ∀ c, (∑ b, Φp ![e a, J x (e b), J x (e c)] ^ 2) =
        ∑ b, Φp ![e a, e b, J x (e c)] ^ 2 := fun c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ Φp ![e a, u, J x (e c)] * Φp ![e a, v, J x (e c)])
          (fun u₁ u₂ v ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_smul]; simp [mul_left_comm])
      simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
        sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have h2 : ∀ b, (∑ c, Φp ![e a, e b, J x (e c)] ^ 2) = ∑ c, Φp ![e a, e b, e c] ^ 2 :=
      fun b ↦ by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ (fun u v ↦ Φp ![e a, e b, u] * Φp ![e a, e b, v])
            (fun u₁ u₂ v ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_smul]; simp [mul_assoc])
            (fun u v₁ v₂ ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_smul]; simp [mul_left_comm])
        simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
          sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    calc (∑ b, ∑ c, Φp ![e a, J x (e b), J x (e c)] ^ 2)
        = ∑ c, ∑ b, Φp ![e a, J x (e b), J x (e c)] ^ 2 := Finset.sum_comm
      _ = ∑ c, ∑ b, Φp ![e a, e b, J x (e c)] ^ 2 := Finset.sum_congr rfl fun c _ ↦ h1 c
      _ = ∑ b, ∑ c, Φp ![e a, e b, J x (e c)] ^ 2 := Finset.sum_comm
      _ = ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2 := Finset.sum_congr rfl fun b _ ↦ h2 b
  have hlhs : (∑ a, ∑ b, ∑ c, (F (e a) ![e b, e c] + F (J x (e a)) ![J x (e b), e c]) ^ 2) =
      4 * tensorTwoFormInner F F +
        2 * ∑ a, ∑ b, ∑ c, F (J x (e a)) ![J x (e b), e c] * F (e a) ![e b, e c] := by
    have hexp : ∀ a b c, (F (e a) ![e b, e c] + F (J x (e a)) ![J x (e b), e c]) ^ 2 =
        F (e a) ![e b, e c] ^ 2 + F (J x (e a)) ![J x (e b), e c] ^ 2 +
          2 * (F (J x (e a)) ![J x (e b), e c] * F (e a) ![e b, e c]) := fun _ _ _ ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hF_J, tensorTwoFormInner_eq_sum]
    have hsq_eq : (∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] ^ 2) =
        ∑ a, ∑ b, ∑ c, F (e a) ![e b, e c] * F (e a) ![e b, e c] := by simp only [sq]
    dsimp only [e] at hsq_eq ⊢
    rw [hsq_eq]; ring
  have hrhs : (∑ a, ∑ b, ∑ c, (Φp ![e a, e b, e c] - Φp ![e a, J x (e b), J x (e c)]) ^ 2) =
      8 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp := by
    have hexp : ∀ a b c, (Φp ![e a, e b, e c] - Φp ![e a, J x (e b), J x (e c)]) ^ 2 =
        Φp ![e a, e b, e c] ^ 2 + Φp ![e a, J x (e b), J x (e c)] ^ 2 -
          2 * (Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)]) := fun _ _ _ ↦ by ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hΦ_J]
    have hcr := sum_dFundamentalPlus_mul_J_middle_right_eq (J := J) x
    have hnrm := alternatingFormInner_three_self_eq_sum e Φp
    dsimp only [e, Φp] at hcr hnrm ⊢
    linarith
  dsimp only [e, F, Φp] at hsum_sq hlhs hrhs
  linarith

end AlgebraicAndLee

/-! ### 3. Gray's Star-Scalar Curvature Identity -/

section StarScalarAndLichnerowicz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Trace `∑_a ⟪D_{e_a} (J α_F^♯), J e_a⟫ = div(α_F^♯) - ‖α_F‖²`. -/
theorem sum_inner_leviCivita_J_leeVectorField_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x
          (stdOrthonormalBasis ℝ (TangentSpace I x) a),
        J x (stdOrthonormalBasis ℝ (TangentSpace I x) a)⟫ =
      TauCeti.Manifold.divergence I (leeVectorField J) x -
        TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hLm := (contMDiff_leeVectorField J).mdifferentiableAt (x := x) (by simp)
  have hsplit : ∀ a,
      ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a), J x (e a)⟫ =
        ⟪leviCivitaConnection I M (leeVectorField J) x (e a), e a⟫ +
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (e a) (leeVectorField J x), J x (e a)⟫ := fun a ↦ by
    have hh := (leviCivitaConnection I M).hom_apply (covW := leviCivitaConnection I M) hJm hLm (e a)
    change (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (e a)
      (leeVectorField J x) =
      leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a) -
        J x (leviCivitaConnection I M (leeVectorField J) x (e a)) at hh
    have h1 : leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a) =
        J x (leviCivitaConnection I M (leeVectorField J) x (e a)) +
          (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (e a)
            (leeVectorField J x) := by
      rw [hh]; abel
    rw [h1, inner_add_left, hJ.inner_apply]
  dsimp only [e] at hsplit
  simp only [hsplit, Finset.sum_add_distrib]
  rw [← TauCeti.Manifold.divergence_eq_sum_inner I (leeVectorField J) x e,
    sum_inner_covDeriv_J_right_eq hJ x (leeVectorField J x), normSq_leeForm_eq_inner hJ x]
  ring

/-- The difference tensor `A⁰(Z, X) = -(1 / 2) J((D_X J) Z)` of Lichnerowicz's first canonical
connection. -/
def lichnerowiczDiffOneForm (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let DJ := (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ LinearMap.toContinuousLinearMap
        ((LinearMap.mk₂ ℝ (fun Z X ↦ -(2⁻¹ : ℝ) • J.toEndomorphism x (DJ X Z))
          (fun Z₁ Z₂ X ↦ by rw [map_add, (J.toEndomorphism x).map_add, smul_add])
          (fun r Z X ↦ by rw [map_smul, (J.toEndomorphism x).map_smul, smul_comm])
          (fun Z X₁ X₂ ↦ by rw [map_add, add_apply, (J.toEndomorphism x).map_add, smul_add])
          (fun r Z X ↦ by rw [map_smul, smul_apply, (J.toEndomorphism x).map_smul, smul_comm])) Z)
      map_add' := fun Z₁ Z₂ ↦ by ext X; simp
      map_smul' := fun r Z ↦ by ext X; simp }

@[simp]
theorem lichnerowiczDiffOneForm_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (Z X : TangentSpace I x) :
    lichnerowiczDiffOneForm J x Z X =
      -(2⁻¹ : ℝ) • J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x X Z) := by
  rfl

/-- Lichnerowicz's first canonical Hermitian connection `∇^L = D + A⁰` on `(M, g, J)`. -/
def lichnerowiczConnection (J : TauCeti.SmoothAlmostComplexStructure I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (lichnerowiczDiffOneForm J)

theorem lichnerowiczConnection_def (J : TauCeti.SmoothAlmostComplexStructure I M) :
    lichnerowiczConnection J =
      (leviCivitaConnection I M).addOneForm (lichnerowiczDiffOneForm J) := by
  rfl

@[simp]
theorem lichnerowiczConnection_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (Z : Π y : M, TangentSpace I y) (x : M) (X : TangentSpace I x) :
    lichnerowiczConnection J Z x X =
      leviCivitaConnection I M Z x X -
        (2⁻¹ : ℝ) • J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x X (Z x)) := by
  rw [lichnerowiczConnection, CovariantDerivative.addOneForm_apply, add_apply,
    lichnerowiczDiffOneForm_apply, neg_smul, sub_eq_add_neg]

/-- Metric compatibility `∇^L g = 0` of Lichnerowicz's connection. -/
theorem isMetricCompatible_lichnerowiczConnection {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
      (lichnerowiczConnection J) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  rw [lichnerowiczConnection_def, hLC.isMetricCompatible.addOneForm_iff]
  intro x X Z Y
  rw [lichnerowiczDiffOneForm_apply, lichnerowiczDiffOneForm_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm _ Z]
  have h1 : ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
      J.toEndomorphism x X Z), Y⟫ +
      ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism x X Y), Z⟫ = 0 := by
    rw [hJ.inner_apply_left, hJ.inner_hom_left hLC.isMetricCompatible,
      J.hom_apply_apply, inner_neg_right, real_inner_comm _ Z]
    ring
  linarith

/-- Almost-complex compatibility `∇^L J = 0` of Lichnerowicz's connection. -/
theorem lichnerowiczConnection_hom_toEndomorphism_eq_zero
    (J : TauCeti.SmoothAlmostComplexStructure I M) :
    (lichnerowiczConnection J).hom (lichnerowiczConnection J) J.toEndomorphism = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  funext x
  ext X Z
  apply ext_inner_right ℝ
  intro Y
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h1 := (lichnerowiczConnection J).hom_apply_eq_extend (lichnerowiczConnection J) hJm X Z
  have h2 := (leviCivitaConnection I M).hom_apply_eq_extend (leviCivitaConnection I M) hJm X Z
  rw [h1]
  simp only [lichnerowiczConnection_apply, extend_apply_self, (J.toEndomorphism x).map_sub,
    (J.toEndomorphism x).map_smul, Pi.zero_apply, zero_apply, inner_zero_left]
  have hJJ1 : (J.toEndomorphism x) ((J.toEndomorphism x)
      ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x X Z)) =
      -(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x X Z :=
    J.apply_apply x _
  have hJJ2 : (J.toEndomorphism x) ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
      J.toEndomorphism x X (J.toEndomorphism x Z)) =
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x X Z := by
    change J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
      J.toEndomorphism x X (J x Z)) = _
    rw [J.hom_apply_apply]
    dsimp only
    rw [(J.toEndomorphism x).map_neg, show (J.toEndomorphism x) ((J.toEndomorphism x) _) = -_ from
      J.apply_apply x _, neg_neg]
  rw [hJJ1, hJJ2]
  have hcancel :
      leviCivitaConnection I M (fun y ↦ J.toEndomorphism y (extend E Z y)) x X -
        (2⁻¹ : ℝ) • (leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x X Z -
        (J.toEndomorphism x (leviCivitaConnection I M (extend E Z) x X) -
          (2⁻¹ : ℝ) • -(leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x X Z) = 0 := by
    rw [show leviCivitaConnection I M (fun y ↦ J.toEndomorphism y (extend E Z y)) x X =
      J.toEndomorphism x (leviCivitaConnection I M (extend E Z) x X) +
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x X Z from
      eq_add_of_sub_eq' h2.symm]
    module
  rw [hcancel, inner_zero_left]

private lemma leviCivita_J_section_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ J y (Z y)) x u =
      J x (leviCivitaConnection I M Z x u) +
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u (Z x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hZm := hZ.mdifferentiableAt (x := x) (by simp)
  have hh := (leviCivitaConnection I M).hom_apply (covW := leviCivitaConnection I M) hJm hZm u
  change (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u (Z x) =
    leviCivitaConnection I M (fun y ↦ J y (Z y)) x u -
      J x (leviCivitaConnection I M Z x u) at hh
  rw [hh]; abel

section Curvature

variable [T2Space M]

private lemma contMDiff_covDeriv_J (J : TauCeti.SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x)) :=
  (leviCivitaConnection I M).contMDiff_hom (leviCivitaConnection I M) J.toEndomorphism.contMDiff

/-- Smoothness of Lichnerowicz's first canonical connection `∇^L`. -/
instance instContMDiffCovariantDerivativeLichnerowiczConnection
    (J : TauCeti.SmoothAlmostComplexStructure I M) :
    ContMDiffCovariantDerivative (lichnerowiczConnection J) ∞ where
  contMDiff.contMDiff {Z} hZ := by
    have hZ' : CMDiff ∞ (T% Z) := contMDiffOn_univ.mp (by simpa using hZ)
    rw [contMDiffOn_univ]
    refine (TauCeti.Manifold.contMDiff_hom_iff
      (fun x ↦ lichnerowiczConnection J Z x)).2 fun X hX ↦ ?_
    have hLC : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M Z y (X y))) :=
      (leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ')
    have hDJ := contMDiff_covDeriv_J J
    have hLich : CMDiff ∞ (T% (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (X y))) :=
      contMDiff_const.smul_section
        (J.toEndomorphism.contMDiff.clm_bundle_apply
          ((hDJ.clm_bundle_apply hX).clm_bundle_apply hZ'))
    exact hLC.add_section hLich

/-- Ricci identity `R(W, X)(J Z) - J(R(W, X) Z) = (D_W D_X J - D_X D_W J) Z` on smooth sections. -/
private lemma curvatureTensor_J_sub_J_curvatureTensor
    (J : TauCeti.SmoothAlmostComplexStructure I M)
    {W X Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (W x) (X x) (J x (Z x)) -
        J x ((leviCivitaConnection I M).curvatureTensor x (W x) (X x) (Z x)) =
      (leviCivitaConnection I M
          (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism y (X y) (Z y)) x (W x) -
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (leviCivitaConnection I M X x (W x)) (Z x) -
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (X x) (leviCivitaConnection I M Z x (W x))) -
      (leviCivitaConnection I M
          (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism y (W y) (Z y)) x (X x) -
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (leviCivitaConnection I M W x (X x)) (Z x) -
        (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
          (W x) (leviCivitaConnection I M Z x (X x))) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hDJ := contMDiff_covDeriv_J J
  have hJZ : CMDiff ∞ (T% (fun y ↦ J y (Z y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hZ
  rw [show J x (Z x) = (fun y ↦ J y (Z y)) x from rfl,
    (leviCivitaConnection I M).curvatureTensor_apply x hW hX hJZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hW hX hZ,
    curvatureOperator_apply, curvatureOperator_apply]
  have hinnerX : (fun y ↦ leviCivitaConnection I M (fun q ↦ J q (Z q)) y (X y)) =
      (fun y ↦ J y (leviCivitaConnection I M Z y (X y))) +
        fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y (X y) (Z y) :=
    funext fun y ↦ leviCivita_J_section_apply J hZ y (X y)
  have hinnerW : (fun y ↦ leviCivitaConnection I M (fun q ↦ J q (Z q)) y (W y)) =
      (fun y ↦ J y (leviCivitaConnection I M Z y (W y))) +
        fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y (W y) (Z y) :=
    funext fun y ↦ leviCivita_J_section_apply J hZ y (W y)
  have hZX : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M Z y (X y))) :=
    (leviCivitaConnection I M).contMDiff_apply hX hZ
  have hZW : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M Z y (W y))) :=
    (leviCivitaConnection I M).contMDiff_apply hW hZ
  have hDJX : CMDiff ∞
      (T% (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism y (X y) (Z y))) :=
    (hDJ.clm_bundle_apply hX).clm_bundle_apply hZ
  have hDJW : CMDiff ∞
      (T% (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism y (W y) (Z y))) :=
    (hDJ.clm_bundle_apply hW).clm_bundle_apply hZ
  rw [hinnerX, hinnerW,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
      ((J.toEndomorphism.contMDiff.clm_bundle_apply hZX).mdifferentiableAt (by simp))
      (hDJX.mdifferentiableAt (by simp)),
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
      ((J.toEndomorphism.contMDiff.clm_bundle_apply hZW).mdifferentiableAt (by simp))
      (hDJW.mdifferentiableAt (by simp)),
    add_apply, add_apply,
    leviCivita_J_section_apply J hZX x (W x),
    leviCivita_J_section_apply J hZW x (X x),
    leviCivita_J_section_apply J hZ x (mlieBracket I W X x),
    ← (leviCivitaConnection I M).torsion_eq_zero_iff.1
      (torsion_leviCivitaConnection_eq_zero I (M := M))
      (hW.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)),
    map_sub, map_sub, sub_apply]
  dsimp only
  simp only [map_sub]
  abel

/-- **Lichnerowicz's curvature tensor formula**: for all tangent vectors `w, u, z ∈ T_x M`,
`R^L(w, u) z = (1 / 2) (R(w, u) z - J(R(w, u)(J z))) -`
`(1 / 4) ((D_w J)(D_u J) z - (D_u J)(D_w J) z)`. -/
theorem curvatureTensor_lichnerowiczConnection (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (w u z : TangentSpace I x) :
    (lichnerowiczConnection J).curvatureTensor x w u z =
      (2⁻¹ : ℝ) • ((leviCivitaConnection I M).curvatureTensor x w u z -
          J x ((leviCivitaConnection I M).curvatureTensor x w u (J x z))) -
        (4⁻¹ : ℝ) •
          ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x w
              ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u z) -
            (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x u
              ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
                J.toEndomorphism x w z)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hDJ := contMDiff_covDeriv_J J
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [(lichnerowiczConnection J).curvatureTensor_apply x hW hX hZ, lichnerowiczConnection_def]
  have hDJX : CMDiff ∞
      (T% (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism y (X y) (Z y))) :=
    (hDJ.clm_bundle_apply hX).clm_bundle_apply hZ
  have hDJW : CMDiff ∞
      (T% (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        J.toEndomorphism y (W y) (Z y))) :=
    (hDJ.clm_bundle_apply hW).clm_bundle_apply hZ
  have hAX : CMDiff ∞ (T% (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (X y))) :=
    contMDiff_const.smul_section (J.toEndomorphism.contMDiff.clm_bundle_apply hDJX)
  have hAW : CMDiff ∞ (T% (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (W y))) :=
    contMDiff_const.smul_section (J.toEndomorphism.contMDiff.clm_bundle_apply hDJW)
  rw [(leviCivitaConnection I M).curvatureOperator_addOneForm_of_torsion_eq_zero
      (torsion_leviCivitaConnection_eq_zero I (M := M)) (lichnerowiczDiffOneForm J)
      (hW.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hW hZ).mdifferentiableAt (by simp))
      (((leviCivitaConnection I M).contMDiff_apply hX hZ).mdifferentiableAt (by simp))
      (hAW.mdifferentiableAt (by simp)) (hAX.mdifferentiableAt (by simp)),
    ← (leviCivitaConnection I M).curvatureTensor_apply x hW hX hZ]
  have hdAX : leviCivitaConnection I M (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (X y)) x (W x) =
      -(2⁻¹ : ℝ) •
        (J x (leviCivitaConnection I M
            (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism y (X y) (Z y)) x (W x)) +
          (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (W x)
            ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (X x) (Z x))) := by
    have hfun : (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (X y)) =
        (-(2⁻¹ : ℝ) : ℝ) • fun y ↦ J y ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y (X y) (Z y)) := rfl
    rw [hfun, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (-(2⁻¹ : ℝ))
        ((J.toEndomorphism.contMDiff.clm_bundle_apply hDJX).mdifferentiableAt (by simp)),
      smul_apply, leviCivita_J_section_apply J hDJX x (W x)]
  have hdAW : leviCivitaConnection I M (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (W y)) x (X x) =
      -(2⁻¹ : ℝ) •
        (J x (leviCivitaConnection I M
            (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism y (W y) (Z y)) x (X x)) +
          (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (X x)
            ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (W x) (Z x))) := by
    have hfun : (fun y ↦ lichnerowiczDiffOneForm J y (Z y) (W y)) =
        (-(2⁻¹ : ℝ) : ℝ) • fun y ↦ J y ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y (W y) (Z y)) := rfl
    rw [hfun, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (-(2⁻¹ : ℝ))
        ((J.toEndomorphism.contMDiff.clm_bundle_apply hDJW).mdifferentiableAt (by simp)),
      smul_apply, leviCivita_J_section_apply J hDJW x (X x)]
  have hquad : ∀ a b : TangentSpace I x,
      lichnerowiczDiffOneForm J x (lichnerowiczDiffOneForm J x (Z x) b) a =
        (4⁻¹ : ℝ) • (leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x a
          ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x b (Z x)) := fun a b ↦ by
    rw [lichnerowiczDiffOneForm_apply, lichnerowiczDiffOneForm_apply, map_smul]
    dsimp only
    rw [(J.toEndomorphism x).map_smul, J.hom_apply_apply]
    dsimp only
    rw [(J.toEndomorphism x).map_neg,
      show (J.toEndomorphism x) ((J.toEndomorphism x) _) = -_ from J.apply_apply x _,
      neg_neg, smul_smul]
    norm_num
  have hric : J x ((leviCivitaConnection I M).curvatureTensor x (W x) (X x) (J x (Z x))) =
      -(leviCivitaConnection I M).curvatureTensor x (W x) (X x) (Z x) +
        (J x (leviCivitaConnection I M
            (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism y (X y) (Z y)) x (W x)) -
          J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (leviCivitaConnection I M X x (W x)) (Z x)) -
          J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (X x) (leviCivitaConnection I M Z x (W x)))) -
        (J x (leviCivitaConnection I M
            (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism y (W y) (Z y)) x (X x)) -
          J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (leviCivitaConnection I M W x (X x)) (Z x)) -
          J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (W x) (leviCivitaConnection I M Z x (X x)))) := by
    have hr := congrArg (fun v ↦ J x v) (curvatureTensor_J_sub_J_curvatureTensor J hW hX hZ x)
    dsimp only at hr
    rw [(J.toEndomorphism x).map_sub,
      show (J.toEndomorphism x) ((J.toEndomorphism x) _) = -_ from J.apply_apply x _,
      sub_neg_eq_add] at hr
    simp only [map_sub] at hr
    rw [add_comm] at hr
    rw [add_sub_assoc]; dsimp only; exact eq_neg_add_of_add_eq hr
  rw [hdAX, hdAW, hquad (W x) (X x), hquad (X x) (W x), hric]
  simp only [lichnerowiczDiffOneForm_apply]
  module

/-- Gray's star-scalar curvature `s_*(x) = (1 / 2) ∑_{a, b} ⟪R(e_a, J e_a)(J e_b), e_b⟫` of an
almost Hermitian manifold `(M, g, J)`. -/
def starScalarCurvature (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) : ℝ :=
  (2⁻¹ : ℝ) * ∑ a, ∑ b,
    ⟪(leviCivitaConnection I M).curvatureTensor x
        (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (J x (stdOrthonormalBasis ℝ (TangentSpace I x) a))
        (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
      stdOrthonormalBasis ℝ (TangentSpace I x) b⟫

theorem starScalarCurvature_def (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    starScalarCurvature J x =
      (2⁻¹ : ℝ) * ∑ a, ∑ b,
        ⟪(leviCivitaConnection I M).curvatureTensor x
            (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            (J x (stdOrthonormalBasis ℝ (TangentSpace I x) a))
            (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
          stdOrthonormalBasis ℝ (TangentSpace I x) b⟫ := by
  rfl

/-- Equivalent contraction `s_*(x) = ∑_{a, b} ⟪R(e_a, e_b)(J e_b), J e_a⟫` via the first Bianchi
identity. -/
theorem starScalarCurvature_eq_sum {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    starScalarCurvature J x =
      ∑ a, ∑ b,
        ⟪(leviCivitaConnection I M).curvatureTensor x
            (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            (stdOrthonormalBasis ℝ (TangentSpace I x) b)
            (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
          J x (stdOrthonormalBasis ℝ (TangentSpace I x) a)⟫ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hJx : ∀ u v : TangentSpace I x,
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
    exact hJ.inner_apply x u v
  rw [starScalarCurvature_def]
  have hbianchi : ∀ a,
      (∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫) =
        2 * ∑ b,
          ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)), J x (e a)⟫ :=
    fun a ↦ by
      have hterm : ∀ b,
          ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e a)) (J x (e b)), e b⟫ =
            ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)), J x (e a)⟫ +
              ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e b)) (J x (e a)), e b⟫ :=
        fun b ↦ by
          have hb := congrArg (fun q ↦ ⟪q, e b⟫)
            ((leviCivitaConnection I M).curvatureTensor_cyclic_eq_zero
              (torsion_leviCivitaConnection_eq_zero I (M := M)) x (e a) (J x (e a)) (J x (e b)))
          simp only [inner_add_left, inner_zero_left] at hb
          have h1 : ⟪(leviCivitaConnection I M).curvatureTensor x (J x (e a)) (J x (e b)) (e a),
              e b⟫ =
              -⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)),
                J x (e a)⟫ := by
            rw [hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs
              (torsion_leviCivitaConnection_eq_zero I (M := M)),
              hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, real_inner_comm]
          have h2 : ⟪(leviCivitaConnection I M).curvatureTensor x (J x (e b)) (e a) (J x (e a)),
              e b⟫ =
              -⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e b)) (J x (e a)),
                e b⟫ := by
            rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (J x (e b)) (e a),
              LinearMap.neg_apply, inner_neg_left]
          linarith
      have hJrot :
          (∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e b)) (J x (e a)),
              e b⟫) =
            ∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)),
              J x (e a)⟫ := by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ
            (fun u v ↦
              ⟪(leviCivitaConnection I M).curvatureTensor x (e a)
                (J.toEndomorphism x u) (J x (e a)), v⟫)
            (fun u₁ u₂ v ↦ by
              rw [map_add, map_add, LinearMap.add_apply, inner_add_left])
            (fun r u v ↦ by
              rw [map_smul, map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul])
            (fun u v₁ v₂ ↦ inner_add_right _ _ _)
            (fun r u v ↦ by rw [real_inner_smul_right, smul_eq_mul])
        have hinv := (sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B).symm
        simp only [B, LinearMap.mk₂_apply, almostComplexStructureAt_toLinearMap_apply] at hinv
        change (∑ i, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (e i)) (J x (e a)),
            e i⟫) =
          ∑ i, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (J x (J x (e i))) (J x (e a)),
            J x (e i)⟫ at hinv
        rw [hinv]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [J.apply_apply, map_neg, LinearMap.neg_apply, inner_neg_left,
          hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, neg_neg, real_inner_comm]
      simp only [hterm, Finset.sum_add_distrib, hJrot]
      ring
  dsimp only [e] at hbianchi
  simp only [hbianchi, ← Finset.mul_sum]
  ring

/-- **Gray's star-scalar curvature identity**:
`s_* - s = 2 div(α_F^♯) - ‖α_F‖² - ‖dF‖² + ‖DF‖²`. -/
theorem starScalarCurvature_sub_scalarCurvature_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    starScalarCurvature J x - (leviCivitaConnection I M).scalarCurvature x =
      2 * TauCeti.Manifold.divergence I (leeVectorField J) x -
        TauCeti.alternatingFormInner (TangentSpace I x) 1 ((leeForm J).1 x) ((leeForm J).1 x) -
        TauCeti.alternatingFormInner (TangentSpace I x) 3
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) +
        tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hDJ := contMDiff_covDeriv_J J
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hstar : starScalarCurvature J x =
      ∑ a, ∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)),
        J x (e a)⟫ := starScalarCurvature_eq_sum hJ x
  have hs : (leviCivitaConnection I M).scalarCurvature x =
      ∑ a, ∑ b, ⟪J x ((leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b)),
        J x (e a)⟫ := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum_inner_curvatureTensor x e,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hJ.inner_apply, real_inner_comm]
  rw [hstar, hs, ← Finset.sum_sub_distrib]
  have hinner_sub : ∀ a,
      (∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)), J x (e a)⟫ -
          ∑ b, ⟪J x ((leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b)), J x (e a)⟫) =
        ∑ b, ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)) -
          J x ((leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b)), J x (e a)⟫ :=
    fun a ↦ by simp only [← Finset.sum_sub_distrib, inner_sub_left]
  simp only [hinner_sub]
  -- Choose smooth extensions `E_i` of the orthonormal basis `e i` at `x`.
  let Esec : Fin (Module.finrank ℝ (TangentSpace I x)) → Π y : M, TangentSpace I y :=
    fun i ↦ Classical.choose (exists_contMDiff_section_eq I E ∞ (e i))
  have hEsec : ∀ i, CMDiff ∞ (T% (Esec i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).1
  have hEsec_x : ∀ i, Esec i x = e i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (e i))).2
  -- Define `(∇_u DJ)(v, w)` evaluated on `Esec`.
  let nabDJ (a b c : Fin (Module.finrank ℝ (TangentSpace I x))) : TangentSpace I x :=
    leviCivitaConnection I M
        (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y (Esec b y) (Esec c y)) x (e a) -
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
        (leviCivitaConnection I M (Esec b) x (e a)) (e c) -
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
        (e b) (leviCivitaConnection I M (Esec c) x (e a))
  have hricci_term : ∀ a b,
      ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (J x (e b)) -
          J x ((leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e b)), J x (e a)⟫ =
        ⟪nabDJ a b b, J x (e a)⟫ - ⟪nabDJ b a b, J x (e a)⟫ := fun a b ↦ by
    have hr := curvatureTensor_J_sub_J_curvatureTensor J (hEsec a) (hEsec b) (hEsec b) x
    simp only [hEsec_x] at hr
    rw [hr, ← inner_sub_left]
  simp only [hricci_term, Finset.sum_sub_distrib]
  -- Trace 1: for each `a`, `∑ b, ⟪nabDJ a b b, J x (e a)⟫ = ⟪D_{e a} (J α_F^♯), J x (e a)⟫`.
  have htrace1 : ∀ a,
      (∑ b, ⟪nabDJ a b b, J x (e a)⟫) =
        ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a), J x (e a)⟫ :=
    fun a ↦ by
      obtain ⟨U, hU, hUx⟩ := exists_contMDiff_section_eq I E ∞ (J x (e a))
      let β : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
        mkBilinCLM (LinearMap.mk₂ ℝ
          (fun v w ↦ ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism y v w, U y⟫)
          (fun v₁ v₂ w ↦ by rw [map_add, add_apply, inner_add_left])
          (fun r v w ↦ by rw [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul])
          (fun v w₁ w₂ ↦ by rw [map_add, inner_add_left])
          (fun r v w ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul]))
      have hβ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
          MDiffAt (fun y ↦ β y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
        let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
        simpa only [β, g, mkBilinCLM_apply, LinearMap.mk₂_apply,
          TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
          g.mdifferentiableAt_apply
            ((hDJ.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply₂ hσ hτ)
            (hU.mdifferentiableAt (x := x) (by simp))
      have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (β y))) =
          fun y ↦ ⟪J y (leeVectorField J y), U y⟫ := by
        funext y
        rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y)),
          ← sum_covDeriv_J_self_eq hJ y, sum_inner]
        rfl
      have hm := hLC.isMetricCompatible.mvfderiv_bilinFormTrace hβ e (e a)
      rw [htr_eq] at hm
      have hlhs : mvfderiv I (fun y ↦ ⟪J y (leeVectorField J y), U y⟫) x (e a) =
          ⟪leviCivitaConnection I M (fun y ↦ J y (leeVectorField J y)) x (e a), J x (e a)⟫ +
            ⟪J x (leeVectorField J x), leviCivitaConnection I M U x (e a)⟫ := by
        have h := hLC.isMetricCompatible.mvfderiv_inner_eq (x := x) (extend E (e a))
          ((J.toEndomorphism.contMDiff.clm_bundle_apply
            (contMDiff_leeVectorField J)).mdifferentiableAt (x := x) (by simp))
          (hU.mdifferentiableAt (x := x) (by simp))
        simpa [extend_apply_self, hUx] using h
      have hrhs : ∀ b,
          (leviCivitaConnection I M).derivBilinearTensor β x (e b) (e b) (e a) =
            ⟪nabDJ a b b, J x (e a)⟫ +
              ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
                (e b) (e b), leviCivitaConnection I M U x (e a)⟫ := fun b ↦ by
        have hd := (leviCivitaConnection I M).derivBilinearTensor_apply hβ
          ((hEsec b).mdifferentiableAt (x := x) (by simp))
          ((hEsec b).mdifferentiableAt (x := x) (by simp)) (e a)
        simp only [hEsec_x] at hd
        have hmv : mvfderiv I (fun y ↦ β y (Esec b y) (Esec b y)) x (e a) =
            ⟪leviCivitaConnection I M
                (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
                  J.toEndomorphism y (Esec b y) (Esec b y)) x (e a), J x (e a)⟫ +
              ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
                (e b) (e b), leviCivitaConnection I M U x (e a)⟫ := by
          have h := hLC.isMetricCompatible.mvfderiv_inner_eq (x := x) (extend E (e a))
            (((hDJ.clm_bundle_apply (hEsec b)).clm_bundle_apply
              (hEsec b)).mdifferentiableAt (x := x) (by simp))
            (hU.mdifferentiableAt (x := x) (by simp))
          simpa [β, mkBilinCLM_apply, extend_apply_self, hEsec_x, hUx] using h
        rw [hd, hmv]
        dsimp only [β, mkBilinCLM_apply, LinearMap.mk₂_apply, nabDJ]
        rw [hUx, inner_sub_left, inner_sub_left]
        ring
      simp only [hlhs, hrhs, Finset.sum_add_distrib] at hm
      have h2sum : (∑ b, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x (e b) (e b), leviCivitaConnection I M U x (e a)⟫) =
          ⟪J x (leeVectorField J x), leviCivitaConnection I M U x (e a)⟫ := by
        rw [← sum_inner, sum_covDeriv_J_self_eq hJ x]
      rw [h2sum] at hm
      dsimp only at hm ⊢
      linarith
  -- Trace 2: for each `b`, `∑ a, ⟪nabDJ b a b, J x (e a)⟫`.
  have htrace2 : ∀ b,
      (∑ a, ⟪nabDJ b a b, J x (e a)⟫) =
        -⟪leviCivitaConnection I M (leeVectorField J) x (e b), e b⟫ -
          ∑ a, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e a) (e b),
            (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e b) (e a)⟫ := fun b ↦ by
    let γ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      mkBilinCLM (LinearMap.mk₂ ℝ
        (fun u v ↦ ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism y u (Esec b y), J y v⟫)
        (fun u₁ u₂ v ↦ by rw [map_add, add_apply, inner_add_left])
        (fun r u v ↦ by rw [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul])
        (fun u v₁ v₂ ↦ by
          change ⟪_, (J.toEndomorphism y) (v₁ + v₂)⟫ = _
          rw [map_add, inner_add_right])
        (fun r u v ↦ by
          change ⟪_, (J.toEndomorphism y) (r • v)⟫ = _
          rw [map_smul, real_inner_smul_right, smul_eq_mul]))
    have hγ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ γ y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
      simpa only [γ, g, mkBilinCLM_apply, LinearMap.mk₂_apply,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
        g.mdifferentiableAt_apply
          ((hDJ.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply₂ hσ
            ((hEsec b).mdifferentiableAt (x := x) (by simp)))
          ((J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)).clm_bundle_apply hτ)
    have htr_eq : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (γ y))) =
        fun y ↦ -⟪leeVectorField J y, Esec b y⟫ := by
      funext y
      rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
      exact sum_inner_covDeriv_J_right_eq hJ y (Esec b y)
    have hm := hLC.isMetricCompatible.mvfderiv_bilinFormTrace hγ e (e b)
    rw [htr_eq] at hm
    have hlhs : mvfderiv I (fun y ↦ -⟪leeVectorField J y, Esec b y⟫) x (e b) =
        -⟪leviCivitaConnection I M (leeVectorField J) x (e b), e b⟫ -
          ⟪leeVectorField J x, leviCivitaConnection I M (Esec b) x (e b)⟫ := by
      have h := hLC.isMetricCompatible.mvfderiv_inner_eq (x := x) (extend E (e b))
        (((contMDiff_const (c := (-1 : ℝ))).smul_section
          (contMDiff_leeVectorField J)).mdifferentiableAt (x := x) (by simp))
        ((hEsec b).mdifferentiableAt (x := x) (by simp))
      change mvfderiv I (fun y ↦ ⟪((-1 : ℝ) • leeVectorField J) y, Esec b y⟫) x
          (extend E (e b) x) =
        ⟪leviCivitaConnection I M ((-1 : ℝ) • leeVectorField J) x (extend E (e b) x),
          Esec b x⟫ +
        ⟪((-1 : ℝ) • leeVectorField J) x,
          leviCivitaConnection I M (Esec b) x (extend E (e b) x)⟫ at h
      rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
        ((contMDiff_leeVectorField J).mdifferentiableAt (x := x) (by simp))] at h
      simp only [extend_apply_self, hEsec_x, smul_apply, Pi.smul_apply,
        real_inner_smul_left, neg_one_mul] at h
      linarith
    have hrhs : ∀ a,
        (leviCivitaConnection I M).derivBilinearTensor γ x (e a) (e a) (e b) =
          ⟪nabDJ b a b, J x (e a)⟫ +
            ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e a) (leviCivitaConnection I M (Esec b) x (e b)), J x (e a)⟫ +
            ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e a) (e b),
              (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
                (e b) (e a)⟫ := fun a ↦ by
      have hd := (leviCivitaConnection I M).derivBilinearTensor_apply hγ
        ((hEsec a).mdifferentiableAt (x := x) (by simp))
        ((hEsec a).mdifferentiableAt (x := x) (by simp)) (e b)
      simp only [hEsec_x] at hd
      have hmv : mvfderiv I (fun y ↦ γ y (Esec a y) (Esec a y)) x (e b) =
          ⟪leviCivitaConnection I M
              (fun y ↦ (leviCivitaConnection I M).hom (leviCivitaConnection I M)
                J.toEndomorphism y (Esec a y) (Esec b y)) x (e b), J x (e a)⟫ +
            ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
              (e a) (e b),
              leviCivitaConnection I M (fun y ↦ J y (Esec a y)) x (e b)⟫ := by
        have h := hLC.isMetricCompatible.mvfderiv_inner_eq (x := x) (extend E (e b))
          (((hDJ.clm_bundle_apply (hEsec a)).clm_bundle_apply
            (hEsec b)).mdifferentiableAt (x := x) (by simp))
          ((J.toEndomorphism.contMDiff.clm_bundle_apply (hEsec a)).mdifferentiableAt (x := x)
            (by simp))
        simpa [γ, mkBilinCLM_apply, extend_apply_self, hEsec_x] using h
      rw [hd, hmv, leviCivita_J_section_apply J (hEsec a) x (e b)]
      dsimp only [γ, mkBilinCLM_apply, LinearMap.mk₂_apply, nabDJ]
      simp only [hEsec_x, inner_add_right, inner_sub_left]
      ring
    simp only [hlhs, hrhs, Finset.sum_add_distrib] at hm
    have hmid :
        (∑ i, ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x
            (e i) (leviCivitaConnection I M (Esec b) x (e b)), (J.toEndomorphism x) (e i)⟫) =
          -⟪leeVectorField J x, leviCivitaConnection I M (Esec b) x (e b)⟫ :=
      sum_inner_covDeriv_J_right_eq hJ x (leviCivitaConnection I M (Esec b) x (e b))
    rw [hmid] at hm
    change -⟪leviCivitaConnection I M (leeVectorField J) x (e b), e b⟫ -
        ⟪leeVectorField J x, leviCivitaConnection I M (Esec b) x (e b)⟫ =
      (∑ a, ⟪nabDJ b a b, J x (e a)⟫) +
        -⟪leeVectorField J x, leviCivitaConnection I M (Esec b) x (e b)⟫ + _ at hm
    linarith
  have hsum2 : (∑ a, ∑ b, ⟪nabDJ b a b, J x (e a)⟫) =
      -TauCeti.Manifold.divergence I (leeVectorField J) x -
        (tensorTwoFormInner (covDerivFundamental J x) (covDerivFundamental J x) -
          TauCeti.alternatingFormInner (TangentSpace I x) 3
            (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)
            (TauCeti.mextDeriv J.fundamentalTwoForm.1 x)) := by
    rw [Finset.sum_comm]
    simp only [htrace2, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [← TauCeti.Manifold.divergence_eq_sum_inner I (leeVectorField J) x e, Finset.sum_comm,
      sum_inner_covDeriv_J_swap_eq hJ x]
  simp only [htrace1]
  rw [sum_inner_leviCivita_J_leeVectorField_eq hJ x, hsum2]
  ring

end Curvature

end StarScalarAndLichnerowicz

end AlmostHermitian
