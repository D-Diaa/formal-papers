/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.PositiveDefiniteManifold
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Riemannian Gradient, Levi-Civita Connection, Exponential Map, and Parallel Transport on SPD

This module under standard Lean axioms derives explicit matrix formulas for the affine-invariant
Riemannian calculus on `Matrix.PosDefMatrix (Fin p)`: the Riemannian gradient
`X * G * X` (and `X` for `log det X`), the Levi-Civita covariant derivative via Koszul's identity,
geodesic completeness, the Riemannian exponential map `X^(1/2) exp(t X^(-1/2) ξ X^(-1/2)) X^(1/2)`,
and geodesic parallel transport, along with nontrivial `PosDefMatrix (Fin 2)` witnesses.

## Main declarations

* `Matrix.PosDefMatrix.coe_tangentSpaceCastModel_mgradient`,
  `Matrix.PosDefMatrix.coe_tangentSpaceCastModel_mgradient_log_det`.
* `Matrix.PosDefMatrix.constantField`, `Matrix.PosDefMatrix.constantField_def`,
  `Matrix.PosDefMatrix.constantField_apply`,
  `Matrix.PosDefMatrix.coe_leviCivitaConnection_constantField`,
  `Matrix.PosDefMatrix.christoffelMap_leviCivitaConnection_apply`,
  `Matrix.PosDefMatrix.coe_leviCivitaConnection_apply`.
* `Matrix.PosDefMatrix.expCurve`, `Matrix.PosDefMatrix.expCurve_def`,
  `Matrix.PosDefMatrix.coe_expCurve`, `Matrix.PosDefMatrix.expCurve_zero`,
  `Matrix.PosDefMatrix.isGeodesicCurveOnFrom_expCurve`,
  `Matrix.PosDefMatrix.maximalGeodesic_eq_expCurve`,
  `Matrix.PosDefMatrix.expDomain_eq_univ`, `Matrix.PosDefMatrix.riemannianExp_eq_expCurve`,
  `Matrix.PosDefMatrix.coe_riemannianExp_one`, `Matrix.PosDefMatrix.isGeodesicCurve_geodesic`,
  `Matrix.PosDefMatrix.isGeodesicCurveOn_geodesic`,
  `Matrix.PosDefMatrix.geodesic_eq_riemannianExp_smul`.
* `Matrix.PosDefMatrix.coe_geodesicParallelSection_expCurve`,
  `Matrix.PosDefMatrix.coe_geodesicParallelTransport_expCurve`,
  `Matrix.PosDefMatrix.coe_geodesicParallelTransport_geodesic`.
* `Matrix.PosDefMatrix.witness_mgradient_log_det_fin2`,
  `Matrix.PosDefMatrix.witness_riemannianExp_one_fin2`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Matrix Metric Set
open scoped ContDiff ENNReal Manifold MatrixOrder RealInnerProductSpace Topology

namespace Matrix

namespace PosDefMatrix

local notation:max "SymMat(" p ")" => selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
local notation:max "SymModel(" p ")" => 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))

/-! ### 1. Matrix projection, congruence, and chart-trivialization helpers -/

private lemma isHermitian_conj_sym {p : ℕ} {M A : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (hA : A.IsHermitian) : (M * A * M).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hM hA ⊢
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have htr : (M * A * M)ᵀ = M * A * M := by
    simp only [transpose_mul, hM.eq, hA.eq, Matrix.mul_assoc]
  exact congrArg (fun N : Matrix (Fin p) (Fin p) ℝ ↦ N i j) htr

private def symProj (p : ℕ) : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] SymMat(p) where
  toFun M := ⟨(1 / 2 : ℝ) • (M + Mᵀ), isHermitian_iff_isSelfAdjoint.mp <|
    isHermitian_iff_isSymm.mpr <| Matrix.IsSymm.ext fun i j ↦ by
      simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]; ring⟩
  map_add' _ _ := Subtype.ext <| by ext i j; simp [smul_eq_mul]; ring
  map_smul' _ _ := Subtype.ext <| by ext i j; simp [smul_eq_mul]; ring

private lemma coe_symProj_of_isHermitian {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) : (symProj p M).1 = M := by
  ext i j; change (1 / 2 : ℝ) * (M i j + Mᵀ i j) = M i j
  rw [(isHermitian_iff_isSymm.mp hM).eq]; ring

private def symTriple (p : ℕ) : SymMat(p) →L[ℝ] SymMat(p) →L[ℝ] SymMat(p) →L[ℝ] SymMat(p) :=
  LinearMap.toContinuousLinearMap
    { toFun S₁ := LinearMap.toContinuousLinearMap
        { toFun S₂ := LinearMap.toContinuousLinearMap
            { toFun V := symProj p (S₁.1 * V.1 * S₂.1)
              map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
              map_smul' _ _ := by simp }
          map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp [Matrix.mul_add]
          map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp }
      map_add' _ _ := ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [Matrix.add_mul]
      map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp }

private lemma coe_symTriple_same {p : ℕ} (S V : SymMat(p)) :
    (symTriple p S S V).1 = S.1 * V.1 * S.1 :=
  coe_symProj_of_isHermitian
    (isHermitian_conj_sym (selfAdjoint.isHermitian_coe S) (selfAdjoint.isHermitian_coe V))

private lemma conj_sqrt_invSqrt {p : ℕ} (X : PosDefMatrix (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    X.val ^ (1 / 2 : ℝ) * (X.val ^ (-(1 / 2 : ℝ)) * M * X.val ^ (-(1 / 2 : ℝ))) *
      X.val ^ (1 / 2 : ℝ) = M := by
  calc
    X.val ^ (1 / 2 : ℝ) * (X.val ^ (-(1 / 2 : ℝ)) * M * X.val ^ (-(1 / 2 : ℝ))) *
        X.val ^ (1 / 2 : ℝ)
        = (X.sqrt.val * X.invSqrt.val) * M * (X.invSqrt.val * X.sqrt.val) := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
    _ = M := by rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.one_mul, Matrix.mul_one]

private lemma conj_invSqrt_sqrt {p : ℕ} (X : PosDefMatrix (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    X.val ^ (-(1 / 2 : ℝ)) * (X.val ^ (1 / 2 : ℝ) * M * X.val ^ (1 / 2 : ℝ)) *
      X.val ^ (-(1 / 2 : ℝ)) = M := by
  calc
    X.val ^ (-(1 / 2 : ℝ)) * (X.val ^ (1 / 2 : ℝ) * M * X.val ^ (1 / 2 : ℝ)) *
        X.val ^ (-(1 / 2 : ℝ))
        = (X.invSqrt.val * X.sqrt.val) * M * (X.sqrt.val * X.invSqrt.val) := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
    _ = M := by rw [invSqrt_mul_sqrt X, sqrt_mul_invSqrt X, Matrix.one_mul, Matrix.mul_one]

private lemma contDiff_conj_exp {p : ℕ} (L R H : Matrix (Fin p) (Fin p) ℝ) :
    ContDiff ℝ ω (fun t : ℝ ↦ symProj p (L * NormedSpace.exp (t • H) * R)) := by
  open scoped Matrix.Norms.L2Operator in
  let πL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] SymMat(p) := (symProj p).toContinuousLinearMap
  let ML := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) L R
  have hexp : ContDiff ℝ ω (fun t : ℝ ↦ NormedSpace.exp (t • H)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix (Fin p) (Fin p) ℝ) (k := ω)).comp
      (contDiff_id.smul_const H)
  exact (πL.comp ML).contDiff.comp hexp

private lemma continuousLinearMapAt_trivializationAt_eq {p : ℕ}
    (X Y : PosDefMatrix (Fin p)) (v : TangentSpace (SymModel(p)) Y) :
    (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X).continuousLinearMapAt ℝ Y v =
      tangentSpaceCastModel (SymModel(p)) Y v :=
  TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self Y v

private lemma trivializationAt_symm_eq {p : ℕ}
    (X Y : PosDefMatrix (Fin p)) (V : SymMat(p)) :
    (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X).symm Y V =
      (tangentSpaceCastModel (SymModel(p)) Y).symm V := by
  rw [← (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X).symmL_apply (R := ℝ)
    (by simp)]
  exact TauCeti.Manifold.symmL_trivializationAt_self Y V

private lemma sectionCoord_eq {p : ℕ} {γ : ℝ → PosDefMatrix (Fin p)}
    (W : ∀ t, TangentSpace (SymModel(p)) (γ t)) (X : PosDefMatrix (Fin p)) :
    TauCeti.Manifold.sectionCoord ℝ (F := SymMat(p)) γ W X =
      fun t ↦ tangentSpaceCastModel (SymModel(p)) (γ t) (W t) :=
  funext fun t ↦ (TauCeti.Manifold.sectionCoord_apply γ W X t).trans
    (continuousLinearMapAt_trivializationAt_eq X (γ t) (W t))

private lemma heq_symm_castModel {p : ℕ} {Y Z : PosDefMatrix (Fin p)} (h : Y = Z) (ξ : SymMat(p)) :
    HEq ((tangentSpaceCastModel (SymModel(p)) Y).symm ξ)
      ((tangentSpaceCastModel (SymModel(p)) Z).symm ξ) := by subst h; rfl

private lemma posDef_toSymMatrix {p : ℕ} (X : PosDefMatrix (Fin p)) :
    (toSymMatrix X).1.PosDef := by
  rw [coe_toSymMatrix]; exact X.prop

/-! ### 2. Explicit Riemannian gradient and Levi-Civita connection -/

/-- **Riemannian gradient formula on `PosDefMatrix (Fin p)`.** If the differential of
`f : PosDefMatrix (Fin p) → ℝ` at `X` is represented under the Euclidean trace pairing by `G`,
then the Riemannian gradient of `f` at `X` equals `X * G * X`. -/
theorem coe_tangentSpaceCastModel_mgradient {p : ℕ} {f : PosDefMatrix (Fin p) → ℝ}
    {X : PosDefMatrix (Fin p)} {G : SymMat(p)}
    (hG : ∀ v : TangentSpace (SymModel(p)) X,
      mvfderiv (SymModel(p)) f X v = (G.1 * (tangentSpaceCastModel (SymModel(p)) X v).1).trace) :
    ((tangentSpaceCastModel (SymModel(p)) X
      (TauCeti.Manifold.mgradient (SymModel(p)) f X) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) = X.val * G.1 * X.val := by
  let W : SymMat(p) := symTriple p (toSymMatrix X) (toSymMatrix X) G
  have hdet := (isUnit_iff_isUnit_det X.val).mp X.prop.isUnit
  have heq : (tangentSpaceCastModel (SymModel(p)) X).symm W =
      TauCeti.Manifold.mgradient (SymModel(p)) f X := by
    rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
    rw [inner_tangent_eq_traceMetric, ContinuousLinearEquiv.apply_symm_apply, hG v, traceMetric_def,
      show W.1 = X.val * G.1 * X.val from
        (coe_symTriple_same (toSymMatrix X) G).trans (by rw [coe_toSymMatrix])]
    have hsimp : X.val⁻¹ * (X.val * G.1 * X.val) * X.val⁻¹ = G.1 := by
      calc
        X.val⁻¹ * (X.val * G.1 * X.val) * X.val⁻¹
            = (X.val⁻¹ * X.val) * G.1 * (X.val * X.val⁻¹) := by simp only [Matrix.mul_assoc]
        _ = G.1 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.mul_one]
    rw [hsimp]
  rw [← heq, ContinuousLinearEquiv.apply_symm_apply]
  exact (coe_symTriple_same (toSymMatrix X) G).trans (by rw [coe_toSymMatrix])

/-- The Riemannian gradient of `X ↦ log (det X)` at `X : PosDefMatrix (Fin p)` equals `X`. -/
theorem coe_tangentSpaceCastModel_mgradient_log_det {p : ℕ} (X : PosDefMatrix (Fin p)) :
    ((tangentSpaceCastModel (SymModel(p)) X
      (TauCeti.Manifold.mgradient (SymModel(p))
        (fun Z : PosDefMatrix (Fin p) ↦ Real.log Z.val.det) X) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) = X.val := by
  have hdet := (isUnit_iff_isUnit_det X.val).mp X.prop.isUnit
  have hgrad := coe_tangentSpaceCastModel_mgradient
    (f := fun Z : PosDefMatrix (Fin p) ↦ Real.log Z.val.det) (X := X) (G := toSymMatrix X⁻¹)
    fun v ↦ by
      open scoped Matrix.Norms.L2Operator in
      let ιL : SymMat(p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        (Submodule.subtype (SymMat(p))).toContinuousLinearMap
      have hchart : ((fun Z : PosDefMatrix (Fin p) ↦ Real.log Z.val.det) ∘
          (extChartAt (SymModel(p)) X).symm) =ᶠ[𝓝 (toSymMatrix X)]
          (Real.log ∘ Matrix.det ∘ ιL) := by
        filter_upwards [(TauCeti.isOpen_posDefMatrix p).mem_nhds (posDef_toSymMatrix X)] with A hA
        change Real.log (((chartAt (SymMat(p)) X).symm A).val.det) = Real.log A.1.det
        rw [coe_chartAt_symm X hA]
      have hdet_at : HasFDerivAt Matrix.det
          ((X.val.det • (⟨traceLinearMap (Fin p) ℝ ℝ, continuous_id.matrix_trace⟩ :
            Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹))
          (ιL (toSymMatrix X)) := by
        change HasFDerivAt Matrix.det _ (toSymMatrix X).1
        rw [coe_toSymMatrix]
        exact Matrix.hasFDerivAt_det hdet
      have hdet_sym : HasFDerivAt (Matrix.det ∘ ιL)
          ((X.val.det • (⟨traceLinearMap (Fin p) ℝ ℝ, continuous_id.matrix_trace⟩ :
            Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ)).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹).comp ιL))
          (toSymMatrix X) := by
        simpa only [ContinuousLinearMap.comp_assoc] using
          hdet_at.comp (toSymMatrix X) ιL.hasFDerivAt
      have hlog_at : HasDerivAt Real.log ((Matrix.det ∘ ιL) (toSymMatrix X))⁻¹
          ((Matrix.det ∘ ιL) (toSymMatrix X)) := by
        change HasDerivAt Real.log (toSymMatrix X).1.det⁻¹ (toSymMatrix X).1.det
        rw [coe_toSymMatrix]
        exact Real.hasDerivAt_log X.prop.det_pos.ne'
      have hd_log := hlog_at.comp_hasFDerivAt (toSymMatrix X) hdet_sym
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
      change fderiv ℝ ((fun Z : PosDefMatrix (Fin p) ↦ Real.log Z.val.det) ∘
        (extChartAt (SymModel(p)) X).symm) (toSymMatrix X)
          (tangentSpaceCastModel (SymModel(p)) X v) = _
      rw [hchart.fderiv_eq, hd_log.fderiv]
      simp only [Function.comp_apply, show ιL (toSymMatrix X) = X.val from coe_toSymMatrix X,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        smul_eq_mul, coe_toSymMatrix, coe_inv]
      exact inv_mul_cancel_left₀ X.prop.det_pos.ne' _
  rw [hgrad, coe_toSymMatrix, coe_inv, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- The vector field on `PosDefMatrix (Fin p)` with constant symmetric matrix coordinate `V`. -/
def constantField {p : ℕ} (V : SymMat(p)) (X : PosDefMatrix (Fin p)) :
    TangentSpace (SymModel(p)) X :=
  (tangentSpaceCastModel (SymModel(p)) X).symm V

theorem constantField_def {p : ℕ} (V : SymMat(p)) (X : PosDefMatrix (Fin p)) :
    constantField V X = (tangentSpaceCastModel (SymModel(p)) X).symm V := by rfl

@[simp]
theorem constantField_apply {p : ℕ} (V : SymMat(p)) (X : PosDefMatrix (Fin p)) :
    tangentSpaceCastModel (SymModel(p)) X (constantField V X) = V :=
  (tangentSpaceCastModel (SymModel(p)) X).apply_symm_apply V

private lemma mfderiv_toSymMatrix_eq {p : ℕ} (X : PosDefMatrix (Fin p)) :
    mfderiv (SymModel(p)) (SymModel(p)) toSymMatrix X =
      ((tangentSpaceCastModel (SymModel(p)) X).trans
        (NormedSpace.fromTangentSpace (toSymMatrix X)).symm).toContinuousLinearMap := by
  ext v
  have h := ((contMDiff_toSymMatrix (p := p) (n := 1) X).mdifferentiableAt
    one_ne_zero).tangentSpaceCastModel_mfderiv_apply v
  have hchart : writtenInExtChartAt (SymModel(p)) (SymModel(p)) X toSymMatrix =ᶠ[𝓝 (toSymMatrix X)]
      id := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix p).mem_nhds (posDef_toSymMatrix X)] with A hA
    exact toSymMatrix_chartAt_symm X hA
  apply (NormedSpace.fromTangentSpace (toSymMatrix X)).injective
  change tangentSpaceCastModel (SymModel(p)) (toSymMatrix X)
    (mfderiv (SymModel(p)) (SymModel(p)) toSymMatrix X v) =
    (NormedSpace.fromTangentSpace (toSymMatrix X))
      ((NormedSpace.fromTangentSpace (toSymMatrix X)).symm
        (tangentSpaceCastModel (SymModel(p)) X v))
  rw [ContinuousLinearEquiv.apply_symm_apply, h]
  change fderiv ℝ (writtenInExtChartAt (SymModel(p)) (SymModel(p)) X toSymMatrix)
    (toSymMatrix X) (tangentSpaceCastModel (SymModel(p)) X v) = _
  rw [hchart.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

private lemma mpullback_const {p : ℕ} (V : SymMat(p)) :
    VectorField.mpullback (SymModel(p)) (SymModel(p)) toSymMatrix
      (fun _ : SymMat(p) ↦ V : ∀ A : SymMat(p), TangentSpace (SymModel(p)) A) =
      constantField V := by
  let Afield : ∀ A : SymMat(p), TangentSpace (SymModel(p)) A := fun _ ↦ V
  change VectorField.mpullback (SymModel(p)) (SymModel(p)) toSymMatrix Afield = constantField V
  funext X
  rw [VectorField.mpullback_apply, mfderiv_toSymMatrix_eq X, ContinuousLinearMap.inverse_equiv]
  rfl

private lemma contMDiff_constantField {p : ℕ} (V : SymMat(p)) :
    ContMDiff (SymModel(p)) ((SymModel(p)).prod (SymModel(p))) ∞
      (fun X ↦ (⟨X, constantField V X⟩ : TangentBundle (SymModel(p)) (PosDefMatrix (Fin p)))) := by
  open VectorField in
  rw [← mpullback_const V]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := V))).mpullback_vectorField (contMDiff_toSymMatrix (n := ∞))
      (fun X ↦ by rw [mfderiv_toSymMatrix_eq X]; exact ContinuousLinearMap.isInvertible_equiv)
      (by simp)

private lemma mlieBracket_constantField {p : ℕ} (U V : SymMat(p)) (X : PosDefMatrix (Fin p)) :
    VectorField.mlieBracket (SymModel(p)) (constantField U) (constantField V) X = 0 := by
  rw [← mpullback_const U, ← mpullback_const V,
    ← VectorField.mpullback_mlieBracket (I := SymModel(p)) (I' := SymModel(p))
      (f := toSymMatrix) (V := fun _ : SymMat(p) ↦ U) (W := fun _ : SymMat(p) ↦ V)
      (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
        one_ne_zero)
      (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
        one_ne_zero)
      (contMDiff_toSymMatrix (n := 2) X) (by simp)]
  simp only [VectorField.mpullback, VectorField.mlieBracket_const_model_space, map_zero]

private lemma trace_sym_six_swap {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Qᵀ = Q)
    (A B C : SymMat(p)) :
    (Q * A.1 * Q * B.1 * Q * C.1).trace = (Q * B.1 * Q * A.1 * Q * C.1).trace := by
  calc
    (Q * A.1 * Q * B.1 * Q * C.1).trace = ((Q * A.1 * Q * B.1 * Q * C.1)ᵀ).trace :=
      (Matrix.trace_transpose _).symm
    _ = (C.1 * Q * B.1 * Q * A.1 * Q).trace := by
      simp only [transpose_mul, selfAdjoint.transpose_coe, hQ, Matrix.mul_assoc]
    _ = ((C.1 * Q) * (B.1 * Q * A.1 * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((B.1 * Q * A.1 * Q * C.1) * Q).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Q * B.1 * Q * A.1 * Q * C.1).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
private lemma mvfderiv_inner_constantField {p : ℕ} (U V W : SymMat(p))
    (X : PosDefMatrix (Fin p)) :
    mvfderiv (SymModel(p)) (fun Z ↦ inner ℝ (constantField V Z) (constantField W Z)) X
        (constantField U X) =
      -2 * (X.val⁻¹ * U.1 * X.val⁻¹ * V.1 * X.val⁻¹ * W.1).trace := by
  let : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let ιL : SymMat(p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    (Submodule.subtype (SymMat(p))).toContinuousLinearMap
  let trL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
    (traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
  let uX : (Matrix (Fin p) (Fin p) ℝ)ˣ := X.prop.isUnit.unit
  have huX : (uX : Matrix (Fin p) (Fin p) ℝ) = X.val := X.prop.isUnit.unit_spec
  have huX_inv : (↑uX⁻¹ : Matrix (Fin p) (Fin p) ℝ) = X.val⁻¹ := coe_units_inv uX
  have hchart : ((fun Z : PosDefMatrix (Fin p) ↦
      inner ℝ (constantField V Z) (constantField W Z)) ∘
        (extChartAt (SymModel(p)) X).symm) =ᶠ[𝓝 (toSymMatrix X)]
      fun A : SymMat(p) ↦ ((Ring.inverse A.1 * V.1) * (Ring.inverse A.1 * W.1)).trace := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix p).mem_nhds (posDef_toSymMatrix X)] with A hA
    let Z := (chartAt (SymMat(p)) X).symm A
    change inner ℝ (constantField V Z) (constantField W Z) = _
    have hinv : Ring.inverse A.1 = A.1⁻¹ := by
      rw [← hA.isUnit.unit_spec, Ring.inverse_unit, coe_units_inv]
    have hZ : Z.val = A.1 := coe_chartAt_symm X hA
    simp only [inner_tangent_eq_traceMetric, constantField_apply, traceMetric_def, hZ, hinv,
      Matrix.mul_assoc]
  have hd_inv0 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹ X.val⁻¹)
      (ιL (toSymMatrix X)) := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) uX
    rw [huX, huX_inv] at h1
    change HasFDerivAt Ring.inverse _ (toSymMatrix X).1
    rw [coe_toSymMatrix]
    exact h1
  have hd_inv : HasFDerivAt (fun A : SymMat(p) ↦ Ring.inverse A.1)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹ X.val⁻¹).comp ιL)
      (toSymMatrix X) :=
    hd_inv0.comp (toSymMatrix X) ιL.hasFDerivAt
  have hd_V : HasFDerivAt (fun A : SymMat(p) ↦ Ring.inverse A.1 * V.1)
      (((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) 1 V.1)).comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹ X.val⁻¹).comp ιL))
      (toSymMatrix X) := by
    have hcomp :=
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) 1 V.1).hasFDerivAt.comp
        (toSymMatrix X) hd_inv
    simpa only [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply, Matrix.one_mul] using
      hcomp
  have hd_W : HasFDerivAt (fun A : SymMat(p) ↦ Ring.inverse A.1 * W.1)
      (((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) 1 W.1)).comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) X.val⁻¹ X.val⁻¹).comp ιL))
      (toSymMatrix X) := by
    have hcomp :=
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) 1 W.1).hasFDerivAt.comp
        (toSymMatrix X) hd_inv
    simpa only [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply, Matrix.one_mul] using
      hcomp
  have hd_prod : HasFDerivAt
      (fun A : SymMat(p) ↦ (Ring.inverse A.1 * V.1) * (Ring.inverse A.1 * W.1)) _
      (toSymMatrix X) :=
    ContinuousLinearMap.hasFDerivAt_of_bilinear
      (ContinuousLinearMap.mul ℝ (Matrix (Fin p) (Fin p) ℝ)) hd_V hd_W
  have hd_tr := trL.hasFDerivAt.comp (toSymMatrix X) hd_prod
  have hXinv : Ring.inverse (toSymMatrix X).1 = X.val⁻¹ := by
    rw [coe_toSymMatrix, ← huX, Ring.inverse_unit]; exact huX_inv
  have htrL : ∀ M : Matrix (Fin p) (Fin p) ℝ, trL M = M.trace := fun _ ↦ rfl
  have hιL : ιL U = U.1 := rfl
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  change fderiv ℝ ((fun Z : PosDefMatrix (Fin p) ↦
    inner ℝ (constantField V Z) (constantField W Z)) ∘ (extChartAt (SymModel(p)) X).symm)
      (toSymMatrix X) (tangentSpaceCastModel (SymModel(p)) X (constantField U X)) = _
  rw [constantField_apply, hchart.fderiv_eq]
  change fderiv ℝ (trL ∘ fun A : SymMat(p) ↦ Ring.inverse A.1 * V.1 * (Ring.inverse A.1 * W.1))
      (toSymMatrix X) U = _
  rw [hd_tr.fderiv]
  simp only [ContinuousLinearMap.comp_apply, htrL, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply', neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.one_mul, hXinv, hιL, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg]
  have h1 : (X.val⁻¹ * U.1 * X.val⁻¹ * V.1 * (X.val⁻¹ * W.1)).trace =
      (X.val⁻¹ * U.1 * X.val⁻¹ * V.1 * X.val⁻¹ * W.1).trace := by simp only [Matrix.mul_assoc]
  have h2 : (X.val⁻¹ * V.1 * (X.val⁻¹ * U.1 * X.val⁻¹ * W.1)).trace =
      (X.val⁻¹ * U.1 * X.val⁻¹ * V.1 * X.val⁻¹ * W.1).trace := by
    rw [show X.val⁻¹ * V.1 * (X.val⁻¹ * U.1 * X.val⁻¹ * W.1) =
      X.val⁻¹ * V.1 * X.val⁻¹ * U.1 * X.val⁻¹ * W.1 by simp only [Matrix.mul_assoc]]
    exact trace_sym_six_swap (isHermitian_iff_isSymm.mp X.prop.inv.1).eq V U W
  rw [h1, h2]; ring

/-- **Levi-Civita connection on constant symmetric vector fields.** At `X : PosDefMatrix (Fin p)`,
covariant differentiation of `constantField Y` in direction `V` equals
`-(1 / 2) • (V * X⁻¹ * Y + Y * X⁻¹ * V)`. -/
theorem coe_leviCivitaConnection_constantField {p : ℕ} (X : PosDefMatrix (Fin p))
    (V Y : SymMat(p)) :
    ((tangentSpaceCastModel (SymModel(p)) X
      (leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)) (constantField Y) X
        ((tangentSpaceCastModel (SymModel(p)) X).symm V)) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      -(1 / 2 : ℝ) • (V.1 * X.val⁻¹ * Y.1 + Y.1 * X.val⁻¹ * V.1) := by
  let Mmat : Matrix (Fin p) (Fin p) ℝ := -(1 / 2 : ℝ) • (V.1 * X.val⁻¹ * Y.1 + Y.1 * X.val⁻¹ * V.1)
  have hQ : (X.val⁻¹)ᵀ = X.val⁻¹ := (isHermitian_iff_isSymm.mp X.prop.inv.1).eq
  have hMtr : Mmatᵀ = Mmat := by
    dsimp [Mmat]
    simp only [neg_smul, transpose_add, transpose_mul,
      selfAdjoint.transpose_coe, hQ, Matrix.mul_assoc, add_comm]
  have hM_herm : Mmat.IsHermitian := isHermitian_iff_isSymm.mpr <|
    Matrix.IsSymm.ext fun i j ↦ congr_fun (congr_fun hMtr i) j
  let C : SymMat(p) := symProj p Mmat
  have hC : C.1 = Mmat := coe_symProj_of_isHermitian hM_herm
  have heq : leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)) (constantField Y) X
      (constantField V X) = constantField C X := by
    apply ext_inner_right ℝ; intro w
    let W := tangentSpaceCastModel (SymModel(p)) X w
    rw [show w = constantField W X by simp [W, constantField]]
    have hkos := two_inner_leviCivitaConnection_eq_koszul (I := SymModel(p))
      (M := PosDefMatrix (Fin p))
      ((contMDiff_constantField V X).mdifferentiableAt (by simp))
      ((contMDiff_constantField Y X).mdifferentiableAt (by simp))
      ((contMDiff_constantField W X).mdifferentiableAt (by simp))
    rw [TauCeti.Manifold.koszul_apply] at hkos
    simp only [mlieBracket_constantField, inner_zero_left, mvfderiv_inner_constantField] at hkos
    have hcyc : (X.val⁻¹ * Y.1 * X.val⁻¹ * W.1 * X.val⁻¹ * V.1).trace =
        (X.val⁻¹ * W.1 * X.val⁻¹ * V.1 * X.val⁻¹ * Y.1).trace := by
      rw [show X.val⁻¹ * Y.1 * X.val⁻¹ * W.1 * X.val⁻¹ * V.1 =
        (X.val⁻¹ * Y.1) * (X.val⁻¹ * W.1 * X.val⁻¹ * V.1) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have hC_in : inner ℝ (constantField C X) (constantField W X) =
        -(X.val⁻¹ * V.1 * X.val⁻¹ * Y.1 * X.val⁻¹ * W.1).trace := by
      rw [inner_tangent_eq_traceMetric, constantField_apply, constantField_apply, hC,
        traceMetric_def]; dsimp [Mmat]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
      rw [show X.val⁻¹ * (V.1 * X.val⁻¹ * Y.1) * X.val⁻¹ * W.1 =
          X.val⁻¹ * V.1 * X.val⁻¹ * Y.1 * X.val⁻¹ * W.1 by simp only [Matrix.mul_assoc],
        show X.val⁻¹ * (Y.1 * X.val⁻¹ * V.1) * X.val⁻¹ * W.1 =
          X.val⁻¹ * Y.1 * X.val⁻¹ * V.1 * X.val⁻¹ * W.1 by simp only [Matrix.mul_assoc]]
      rw [trace_sym_six_swap hQ Y V W]; ring
    rw [hC_in]; linarith [hkos, hcyc]
  change (tangentSpaceCastModel (SymModel(p)) X
    (leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)) (constantField Y) X
      (constantField V X))).1 = Mmat
  rw [heq, constantField_apply, hC]

/-- **Christoffel map of `PosDefMatrix (Fin p)`.** Sends field value `Y` and direction `V` at `X`
to `-(1 / 2) • (V * X⁻¹ * Y + Y * X⁻¹ * V)`. -/
@[simp]
theorem christoffelMap_leviCivitaConnection_apply {p : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (SymMat(p))) (X Z : PosDefMatrix (Fin p)) (V Y : SymMat(p)) :
    (TauCeti.Manifold.christoffelMap b
      ((leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p))).isCovariantDerivativeOn
        (s := (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) Z).baseSet))
      X Y V).1 = -(1 / 2 : ℝ) • (V.1 * X.val⁻¹ * Y.1 + Y.1 * X.val⁻¹ * V.1) := by
  let cov := leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p))
  let e := trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) Z
  have hX : X ∈ e.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; simp
  have hsymm := TauCeti.Manifold.covariantDerivative_symm_apply_symm b
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hX Y V
  rw [show (fun W : PosDefMatrix (Fin p) ↦ e.symm W Y) = constantField Y from
      funext fun W ↦ trivializationAt_symm_eq Z W Y,
    trivializationAt_symm_eq Z X V, trivializationAt_symm_eq Z X] at hsymm
  have happ := congrArg (tangentSpaceCastModel (SymModel(p)) X) hsymm
  rw [ContinuousLinearEquiv.apply_symm_apply] at happ
  exact (congrArg Subtype.val happ).symm.trans (coe_leviCivitaConnection_constantField X V Y)

/-- **Levi-Civita connection on differentiable vector fields.** Equals the directional derivative
of the symmetric matrix coordinates minus `(1 / 2) • (V * X⁻¹ * Y(X) + Y(X) * X⁻¹ * V)`. -/
theorem coe_leviCivitaConnection_apply {p : ℕ} {X : PosDefMatrix (Fin p)}
    {Y : ∀ Z : PosDefMatrix (Fin p), TangentSpace (SymModel(p)) Z}
    (hY : MDifferentiableAt (SymModel(p)) (SymModel(p)).tangent
      (fun Z ↦ (⟨Z, Y Z⟩ : TangentBundle (SymModel(p)) (PosDefMatrix (Fin p)))) X)
    (v : TangentSpace (SymModel(p)) X) :
    let V := tangentSpaceCastModel (SymModel(p)) X v
    let Yc : PosDefMatrix (Fin p) → SymMat(p) := fun Z ↦ tangentSpaceCastModel (SymModel(p)) Z (Y Z)
    ((tangentSpaceCastModel (SymModel(p)) X
      (leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)) Y X v) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      (mvfderiv (SymModel(p)) Yc X v).1 -
        (1 / 2 : ℝ) • (V.1 * X.val⁻¹ * (Yc X).1 + (Yc X).1 * X.val⁻¹ * V.1) := by
  intro V Yc
  let e := trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X
  have hX : X ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' X
  have hYc : MDifferentiableAt (SymModel(p)) (SymModel(p)) Yc X := by
    refine ((e.mdifferentiableAt_section_iff (SymModel(p)) Y hX).mp hY).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ ?_)
    have hZ : Z ∈ e.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; simp
    change tangentSpaceCastModel (SymModel(p)) Z (Y Z) = (e ⟨Z, Y Z⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hZ]
    exact (continuousLinearMapAt_trivializationAt_eq X Z (Y Z)).symm
  have hY_eq : Y = fun Z ↦ e.symm Z (Yc Z) := funext fun Z ↦ by
    rw [trivializationAt_symm_eq X Z (Yc Z)]
    exact ((tangentSpaceCastModel (SymModel(p)) Z).symm_apply_apply (Y Z)).symm
  have hv_eq : v = e.symm X V := by
    rw [trivializationAt_symm_eq X X V]
    exact ((tangentSpaceCastModel (SymModel(p)) X).symm_apply_apply v).symm
  have hcov := TauCeti.Manifold.covariantDerivative_symm_comp_apply_symm
    (Module.finBasis ℝ (SymMat(p)))
    ((leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p))).isCovariantDerivativeOn
      (s := e.baseSet)) hX hYc V
  rw [← hY_eq, ← hv_eq, trivializationAt_symm_eq X X] at hcov
  have happ := congrArg (tangentSpaceCastModel (SymModel(p)) X) hcov
  rw [ContinuousLinearEquiv.apply_symm_apply] at happ
  rw [happ, Submodule.coe_add, christoffelMap_leviCivitaConnection_apply, neg_smul,
    ← sub_eq_add_neg]

/-! ### 3. Exponential geodesics, completeness, and geodesic parallel transport -/

/-- The exponential geodesic curve starting at `X : PosDefMatrix (Fin p)` with initial symmetric
tangent matrix `ξ`: `t ↦ X^(1/2) * exp(t • X^(-1/2) * ξ * X^(-1/2)) * X^(1/2)`. -/
def expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) (t : ℝ) :
    PosDefMatrix (Fin p) :=
  let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
  ⟨X.val ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) * X.val ^ (1 / 2 : ℝ), by
    have hH : H.IsHermitian := isHermitian_conj_sym X.invSqrt.prop.1 (selfAdjoint.isHermitian_coe ξ)
    have htH : (t • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
    have hXh := X.sqrt.prop
    have hpd := htH.posDef_exp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hXh.isUnit)
    rwa [hXh.1.eq, coe_sqrt] at hpd⟩

theorem expCurve_def {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) (t : ℝ) :
    (expCurve X ξ t).val =
      X.val ^ (1 / 2 : ℝ) *
        NormedSpace.exp (t • (X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ)))) *
        X.val ^ (1 / 2 : ℝ) := by rfl

@[simp]
theorem coe_expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) (t : ℝ) :
    ((expCurve X ξ t : PosDefMatrix (Fin p)) : Matrix (Fin p) (Fin p) ℝ) =
      X.val ^ (1 / 2 : ℝ) *
        NormedSpace.exp (t • (X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ)))) *
        X.val ^ (1 / 2 : ℝ) := by rfl

@[simp]
theorem expCurve_zero {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) :
    expCurve X ξ 0 = X := by
  ext : 1
  rw [coe_expCurve, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, ← coe_sqrt, sqrt_mul_sqrt]

private lemma contMDiff_expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) :
    ContMDiff 𝓘(ℝ, ℝ) (SymModel(p)) ω (expCurve X ξ) := by
  rw [← contMDiff_toSymMatrix_comp_iff, contMDiff_iff_contDiff]
  have heq : toSymMatrix ∘ expCurve X ξ = fun t : ℝ ↦ symProj p (X.val ^ (1 / 2 : ℝ) *
      NormedSpace.exp (t • (X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ)))) *
      X.val ^ (1 / 2 : ℝ)) :=
    funext fun t ↦ Subtype.ext <| by
      rw [Function.comp_apply, coe_toSymMatrix,
        ← coe_symProj_of_isHermitian (expCurve X ξ t).prop.1, coe_expCurve]
  rw [heq]
  exact contDiff_conj_exp _ _ _

private lemma hasDerivAt_conj_exp {p : ℕ} (L R H : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ symProj p (L * NormedSpace.exp (s • H) * R))
      (symProj p (L * (NormedSpace.exp (t • H) * H) * R)) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let πL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] SymMat(p) := (symProj p).toContinuousLinearMap
  let ML := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) L R
  exact (πL.comp ML).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const H t)

private lemma hasDerivAt_toSymMatrix_expCurve {p : ℕ} (X : PosDefMatrix (Fin p))
    (ξ : SymMat(p)) (t : ℝ) :
    let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
    HasDerivAt (toSymMatrix ∘ expCurve X ξ)
      (symProj p (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (t • H) * H) * X.val ^ (1 / 2 : ℝ)))
      t := by
  intro H
  refine (hasDerivAt_conj_exp (X.val ^ (1 / 2 : ℝ)) (X.val ^ (1 / 2 : ℝ)) H t).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ Subtype.ext ?_)
  rw [Function.comp_apply, coe_toSymMatrix,
    ← coe_symProj_of_isHermitian (expCurve X ξ s).prop.1, coe_expCurve]

private lemma inv_expCurve_val {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) (t : ℝ) :
    let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
    (expCurve X ξ t).val⁻¹ =
      X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(t • H)) * X.val ^ (-(1 / 2 : ℝ)) := by
  intro H
  refine Matrix.inv_eq_right_inv ?_
  have hexp : NormedSpace.exp (t • H) * NormedSpace.exp (-(t • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • H) (-(t • H)) (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]
  change (X.val ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) * X.val ^ (1 / 2 : ℝ)) * _ = 1
  calc
    (X.val ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) * X.val ^ (1 / 2 : ℝ)) *
        (X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(t • H)) * X.val ^ (-(1 / 2 : ℝ)))
        = X.sqrt.val * (NormedSpace.exp (t • H) * (X.sqrt.val * X.invSqrt.val) *
            NormedSpace.exp (-(t • H))) * X.invSqrt.val := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
    _ = 1 := by
          rw [sqrt_mul_invSqrt X, Matrix.mul_one, hexp, Matrix.mul_one, sqrt_mul_invSqrt X]

private lemma isHermitian_exp_mul {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsHermitian) (s : ℝ) : (NormedSpace.exp (s • H) * H).IsHermitian := by
  have hsH : (s • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
  rw [IsHermitian, conjTranspose_mul, hH.eq, ← Matrix.exp_conjTranspose, hsH.eq]
  exact (Commute.exp_left (Commute.smul_left (Commute.refl H) s)).eq.symm

private lemma isHermitian_exp_mul_sq {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsHermitian) (r : ℝ) : (NormedSpace.exp (r • H) * H * H).IsHermitian := by
  have hrH : (r • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
  have hc := (Commute.exp_left (Commute.smul_left (Commute.refl H) r)).eq.symm
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hH.eq, ← Matrix.exp_conjTranspose, hrH.eq]
  calc
    H * (H * NormedSpace.exp (r • H)) = H * (NormedSpace.exp (r • H) * H) := by rw [hc]
    _ = (H * NormedSpace.exp (r • H)) * H := by rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (r • H) * H * H := by rw [hc]

/-- `expCurve X ξ` is an all-time geodesic starting at `X` with initial velocity `ξ`. -/
theorem isGeodesicCurveOnFrom_expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) :
    TauCeti.Manifold.IsGeodesicCurveOnFrom (SymModel(p)) (expCurve X ξ) Set.univ
      X ((tangentSpaceCastModel (SymModel(p)) X).symm ξ) := by
  let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
  have hX12 : (X.val ^ (1 / 2 : ℝ)).IsHermitian := coe_sqrt X ▸ X.sqrt.prop.1
  have hH : H.IsHermitian := isHermitian_conj_sym X.invSqrt.prop.1 (selfAdjoint.isHermitian_coe ξ)
  have hd1 (s : ℝ) := hasDerivAt_toSymMatrix_expCurve X ξ s
  have hd1_herm (s : ℝ) :
      (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)).IsHermitian :=
    isHermitian_conj_sym hX12 (isHermitian_exp_mul hH s)
  have hd2 (r : ℝ) : HasDerivAt (deriv (toSymMatrix ∘ expCurve X ξ))
      (symProj p (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H * H) *
        X.val ^ (1 / 2 : ℝ))) r := by
    have hfn : deriv (toSymMatrix ∘ expCurve X ξ) =
        fun s : ℝ ↦ symProj p (X.val ^ (1 / 2 : ℝ) * NormedSpace.exp (s • H) *
          (H * X.val ^ (1 / 2 : ℝ))) :=
      funext fun s ↦ by rw [(hd1 s).deriv]; simp only [H, Matrix.mul_assoc]
    rw [hfn, show X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H * H) * X.val ^ (1 / 2 : ℝ) =
      X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H) * (H * X.val ^ (1 / 2 : ℝ)) by
      simp only [Matrix.mul_assoc]]
    exact hasDerivAt_conj_exp (X.val ^ (1 / 2 : ℝ)) (H * X.val ^ (1 / 2 : ℝ)) H r
  have hgeo : TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) (expCurve X ξ) Set.univ := by
    rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    refine ⟨((contMDiff_expCurve X ξ).of_le (by simp)).contMDiffOn, fun r _ ↦ ?_⟩
    simp only [derivWithin_univ]
    change deriv (deriv (toSymMatrix ∘ expCurve X ξ)) r +
      TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (SymMat(p))) _ (expCurve X ξ r)
        (deriv (toSymMatrix ∘ expCurve X ξ) r) (deriv (toSymMatrix ∘ expCurve X ξ) r) = 0
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_zero, christoffelMap_leviCivitaConnection_apply,
      (hd2 r).deriv, (hd1 r).deriv,
      coe_symProj_of_isHermitian (isHermitian_conj_sym hX12 (isHermitian_exp_mul_sq hH r))]
    have hhd1 := coe_symProj_of_isHermitian (hd1_herm r)
    dsimp only [H] at hhd1 ⊢
    rw [hhd1, inv_expCurve_val]
    have hc : H * NormedSpace.exp (r • H) = NormedSpace.exp (r • H) * H :=
      (Commute.exp_left (Commute.smul_left (Commute.refl H) r)).eq.symm
    have hinv_e : NormedSpace.exp (r • H) * NormedSpace.exp (-(r • H)) = 1 := by
      rw [← Matrix.exp_add_of_commute (r • H) (-(r • H)) (Commute.neg_right (Commute.refl _)),
        add_neg_cancel, NormedSpace.exp_zero]
    have hprod : (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H) * X.val ^ (1 / 2 : ℝ)) *
        (X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(r • H)) * X.val ^ (-(1 / 2 : ℝ))) *
        (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H) * X.val ^ (1 / 2 : ℝ)) =
        X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H * H) * X.val ^ (1 / 2 : ℝ) := by
      calc
        _ = X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H *
              (X.sqrt.val * X.invSqrt.val) * NormedSpace.exp (-(r • H)) *
              (X.invSqrt.val * X.sqrt.val) * (NormedSpace.exp (r • H) * H)) *
              X.val ^ (1 / 2 : ℝ) := by simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
        _ = X.val ^ (1 / 2 : ℝ) * ((H * (NormedSpace.exp (r • H) * NormedSpace.exp (-(r • H)))) *
              (NormedSpace.exp (r • H) * H)) * X.val ^ (1 / 2 : ℝ) := by
              rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.mul_one, Matrix.mul_one,
                ← hc, Matrix.mul_assoc H]
        _ = X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (r • H) * H * H) * X.val ^ (1 / 2 : ℝ) := by
              rw [hinv_e, Matrix.mul_one, ← Matrix.mul_assoc H, hc]
    dsimp only [H] at hprod; rw [hprod]; ext i j; simp [smul_eq_mul]; ring
  refine ⟨hgeo, mem_univ 0, ?_⟩
  have hvel0 := TauCeti.Manifold.derivWithin_extChartAt_comp_curve
    (hgeo.mdifferentiableOn 0 (mem_univ 0)) uniqueDiffWithinAt_univ
  rw [derivWithin_univ] at hvel0
  change deriv (toSymMatrix ∘ expCurve X ξ) 0 =
    tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0)
      (TauCeti.Manifold.curveVelocityWithin (SymModel(p)) (expCurve X ξ) Set.univ 0) at hvel0
  have hd0 : deriv (toSymMatrix ∘ expCurve X ξ) 0 = ξ := Subtype.ext <| by
    rw [(hd1 0).deriv, coe_symProj_of_isHermitian (hd1_herm 0), zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
    exact conj_sqrt_invSqrt X ξ.1
  rw [hd0] at hvel0
  have hv_eq : TauCeti.Manifold.curveVelocityWithin (SymModel(p)) (expCurve X ξ) Set.univ 0 =
      (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0)).symm ξ :=
    (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0)).injective
      (hvel0.symm.trans ((tangentSpaceCastModel (SymModel(p)) _).apply_symm_apply ξ).symm)
  exact TotalSpace.ext (expCurve_zero X ξ) (hv_eq ▸ heq_symm_castModel (expCurve_zero X ξ) ξ)

/-- Every maximal geodesic on `PosDefMatrix (Fin p)` equals `expCurve`. -/
theorem maximalGeodesic_eq_expCurve {p : ℕ} (X : PosDefMatrix (Fin p))
    (v : TangentSpace (SymModel(p)) X) (t : ℝ) :
    TauCeti.Manifold.maximalGeodesic (SymModel(p)) (PosDefMatrix (Fin p)) X v t =
      expCurve X (tangentSpaceCastModel (SymModel(p)) X v) t := by
  have hfrom := isGeodesicCurveOnFrom_expCurve X (tangentSpaceCastModel (SymModel(p)) X v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hfrom
  exact hfrom.eq_maximalGeodesic_of_univ t

/-- `PosDefMatrix (Fin p)` is geodesically complete: `expDomain` is all of `TangentSpace`. -/
@[simp]
theorem expDomain_eq_univ {p : ℕ} (X : PosDefMatrix (Fin p)) :
    TauCeti.Manifold.expDomain (SymModel(p)) (PosDefMatrix (Fin p)) X = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_completeSpace X

/-- The Riemannian exponential map on `PosDefMatrix (Fin p)` equals `expCurve` at `t = 1`. -/
theorem riemannianExp_eq_expCurve {p : ℕ} (X : PosDefMatrix (Fin p))
    (v : TangentSpace (SymModel(p)) X) :
    TauCeti.Manifold.riemannianExp (SymModel(p)) (PosDefMatrix (Fin p)) X v =
      expCurve X (tangentSpaceCastModel (SymModel(p)) X v) 1 := by
  rw [TauCeti.Manifold.riemannianExp_def, maximalGeodesic_eq_expCurve]

/-- At `1 : PosDefMatrix (Fin p)`, `riemannianExp` equals the matrix exponential. -/
@[simp]
theorem coe_riemannianExp_one {p : ℕ}
    (v : TangentSpace (SymModel(p)) (1 : PosDefMatrix (Fin p))) :
    ((TauCeti.Manifold.riemannianExp (SymModel(p)) (PosDefMatrix (Fin p)) 1 v :
      PosDefMatrix (Fin p)) : Matrix (Fin p) (Fin p) ℝ) =
      NormedSpace.exp ((tangentSpaceCastModel (SymModel(p)) 1 v : SymMat(p)) :
        Matrix (Fin p) (Fin p) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  rw [riemannianExp_eq_expCurve, coe_expCurve, coe_one, CFC.one_rpow, CFC.one_rpow,
    Matrix.one_mul, Matrix.mul_one, one_smul, Matrix.one_mul, Matrix.mul_one]

private def symLogVelocity {p : ℕ} (X Y : PosDefMatrix (Fin p)) : SymMat(p) :=
  symTriple p (toSymMatrix X.sqrt) (toSymMatrix X.sqrt)
    (symProj p (cfc Real.log (X.val ^ (-(1 / 2 : ℝ)) * Y.val * X.val ^ (-(1 / 2 : ℝ)))))

private lemma conj_symLogVelocity {p : ℕ} (X Y : PosDefMatrix (Fin p)) :
    X.val ^ (-(1 / 2 : ℝ)) * (symLogVelocity X Y).1 * X.val ^ (-(1 / 2 : ℝ)) =
      cfc Real.log (X.val ^ (-(1 / 2 : ℝ)) * Y.val * X.val ^ (-(1 / 2 : ℝ))) := by
  dsimp [symLogVelocity]
  rw [coe_symTriple_same, coe_toSymMatrix, coe_sqrt,
    coe_symProj_of_isHermitian
      (cfc_predicate Real.log (X.val ^ (-(1 / 2 : ℝ)) * Y.val * X.val ^ (-(1 / 2 : ℝ))))]
  exact conj_invSqrt_sqrt X _

private lemma geodesic_eq_expCurve {p : ℕ} (X Y : PosDefMatrix (Fin p)) (t : ℝ) :
    geodesic X Y t = expCurve X (symLogVelocity X Y) t := by
  ext : 1; rw [coe_geodesic, coe_expCurve, conj_symLogVelocity]

/-- `geodesic X Y` is an all-time smooth Riemannian geodesic on `PosDefMatrix (Fin p)`. -/
theorem isGeodesicCurve_geodesic {p : ℕ} (X Y : PosDefMatrix (Fin p)) :
    TauCeti.Manifold.IsGeodesicCurve (SymModel(p)) (geodesic X Y) := by
  rw [← TauCeti.Manifold.isGeodesicCurveOn_univ,
    show geodesic X Y = expCurve X (symLogVelocity X Y) from funext (geodesic_eq_expCurve X Y)]
  exact (isGeodesicCurveOnFrom_expCurve X (symLogVelocity X Y)).isGeodesicCurveOn

/-- `geodesic X Y` is a smooth geodesic segment on every closed interval `[a, b]` (`a < b`). -/
theorem isGeodesicCurveOn_geodesic {p : ℕ} (X Y : PosDefMatrix (Fin p)) {a b : ℝ} (hab : a < b) :
    TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) (geodesic X Y) (Icc a b) :=
  (TauCeti.Manifold.isGeodesicCurveOn_univ.mpr (isGeodesicCurve_geodesic X Y)).mono
    (uniqueDiffOn_Icc hab) (subset_univ _)

/-- `geodesic X Y` equals `riemannianExp` along its initial velocity `curveVelocity ... 0`. -/
theorem geodesic_eq_riemannianExp_smul {p : ℕ} (X Y : PosDefMatrix (Fin p)) (t : ℝ) :
    geodesic X Y t =
      TauCeti.Manifold.riemannianExp (SymModel(p)) (PosDefMatrix (Fin p)) (geodesic X Y 0)
        (t • TauCeti.Manifold.curveVelocity (SymModel(p)) (geodesic X Y) 0) := by
  have hfrom := (TauCeti.Manifold.isGeodesicCurveOn_univ.mpr
    (isGeodesicCurve_geodesic X Y)).isGeodesicCurveOnFrom (mem_univ 0)
  rw [TauCeti.Manifold.curveVelocityWithin_univ] at hfrom
  rw [TauCeti.Manifold.riemannianExp_smul (I := SymModel(p)) (M := PosDefMatrix (Fin p))]
  exact (hfrom.eq_maximalGeodesic_of_univ t).symm

private def parallelMatrix {p : ℕ} (X : PosDefMatrix (Fin p)) (H η : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((t / 2) • H) * X.val ^ (-(1 / 2 : ℝ)) * η *
    X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((t / 2) • H) * X.val ^ (1 / 2 : ℝ)

private lemma isHermitian_parallelMatrix {p : ℕ} (X : PosDefMatrix (Fin p))
    {H η : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian) (hη : η.IsHermitian) (t : ℝ) :
    (parallelMatrix X H η t).IsHermitian := by
  have htH : (((t / 2) • H)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
  have hexp : (NormedSpace.exp ((t / 2) • H)).IsHermitian := by
    rw [IsHermitian, ← Matrix.exp_conjTranspose, htH.eq]
  have hmid := isHermitian_conj_sym hexp (isHermitian_conj_sym X.invSqrt.prop.1 hη)
  have hfull := isHermitian_conj_sym X.sqrt.prop.1 hmid
  simpa only [coe_sqrt, coe_invSqrt, parallelMatrix, Matrix.mul_assoc] using hfull

private lemma hasDerivAt_parallelMatrix {p : ℕ} (X : PosDefMatrix (Fin p))
    (H η : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    let A₀ := X.val ^ (-(1 / 2 : ℝ)) * η * X.val ^ (-(1 / 2 : ℝ))
    HasDerivAt (fun r : ℝ ↦ symProj p (parallelMatrix X H η r))
      (symProj p ((1 / 2 : ℝ) •
        (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp ((s / 2) • H) * H) * A₀ *
            NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) +
          X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
            (NormedSpace.exp ((s / 2) • H) * H) * X.val ^ (1 / 2 : ℝ)))) s := by
  intro A₀
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let πL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] SymMat(p) := (symProj p).toContinuousLinearMap
  have hexp_d := hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • H) s
  have hsmul (r : ℝ) : r • ((1 / 2 : ℝ) • H) = (r / 2) • H := by rw [smul_smul]; congr 1; ring
  let ML := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) (X.val ^ (1 / 2 : ℝ)) A₀
  let MR := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) 1 (X.val ^ (1 / 2 : ℝ))
  have hd_l := ML.hasFDerivAt.comp_hasDerivAt s hexp_d
  have hd_r := MR.hasFDerivAt.comp_hasDerivAt s hexp_d
  have hd_prod := πL.hasFDerivAt.comp_hasDerivAt s (hd_l.mul hd_r)
  have hfun : (fun r : ℝ ↦ symProj p (parallelMatrix X H η r)) =
      ⇑πL ∘ ((⇑ML ∘ fun u ↦ NormedSpace.exp (u • (1 / 2 : ℝ) • H)) *
        (⇑MR ∘ fun u ↦ NormedSpace.exp (u • (1 / 2 : ℝ) • H))) := funext fun r ↦ by
    dsimp [πL, ML, MR, A₀, parallelMatrix]
    rw [hsmul r]; simp only [Matrix.one_mul, Matrix.mul_assoc]
  rw [hfun]; convert hd_prod using 1
  change symProj p _ = πL _; dsimp [πL, ML, MR]; rw [hsmul s]
  simp only [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]

private lemma parallelMatrix_christoffel_eq {p : ℕ} (X : PosDefMatrix (Fin p))
    (H η : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    let A₀ := X.val ^ (-(1 / 2 : ℝ)) * η * X.val ^ (-(1 / 2 : ℝ))
    let V := X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)
    let Q := X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(s • H)) * X.val ^ (-(1 / 2 : ℝ))
    V * Q * parallelMatrix X H η s + parallelMatrix X H η s * Q * V =
      X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp ((s / 2) • H) * H) * A₀ *
          NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) +
        X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
          (NormedSpace.exp ((s / 2) • H) * H) * X.val ^ (1 / 2 : ℝ) := by
  intro A₀ V Q
  have hc1 := (Commute.exp_left (Commute.smul_left (Commute.refl H) s)).eq
  have hc2 := (Commute.exp_left (Commute.smul_left (Commute.refl H) (s / 2))).eq.symm
  have hexp_r : NormedSpace.exp (s • H) * NormedSpace.exp (-(s • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute (s • H) (-(s • H)) (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]
  have hexp_l : NormedSpace.exp (-(s • H)) * NormedSpace.exp (s • H) = 1 := by
    rw [← Matrix.exp_add_of_commute (-(s • H)) (s • H) (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have hW : parallelMatrix X H η s =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
        NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
    dsimp [parallelMatrix, A₀]; simp only [Matrix.mul_assoc]
  rw [hW]
  have ht1 : V * Q * (X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
        NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ)) =
      X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp ((s / 2) • H) * H) * A₀ *
        NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
    dsimp [V, Q]
    calc
      _ = X.val ^ (1 / 2 : ℝ) * ((NormedSpace.exp (s • H) * H) *
            (X.sqrt.val * X.invSqrt.val) * NormedSpace.exp (-(s • H)) *
            (X.invSqrt.val * X.sqrt.val) * NormedSpace.exp ((s / 2) • H)) * A₀ *
            NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
      _ = X.val ^ (1 / 2 : ℝ) * ((H * (NormedSpace.exp (s • H) * NormedSpace.exp (-(s • H)))) *
            NormedSpace.exp ((s / 2) • H)) * A₀ *
            NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
          rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.mul_one, Matrix.mul_one, hc1,
            Matrix.mul_assoc H]
      _ = _ := by rw [hexp_r, Matrix.mul_one, hc2]
  have ht2 : (X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
        NormedSpace.exp ((s / 2) • H) * X.val ^ (1 / 2 : ℝ)) * Q * V =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
        (NormedSpace.exp ((s / 2) • H) * H) * X.val ^ (1 / 2 : ℝ) := by
    dsimp [V, Q]
    calc
      _ = X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
            (NormedSpace.exp ((s / 2) • H) * (X.sqrt.val * X.invSqrt.val) *
              NormedSpace.exp (-(s • H)) * (X.invSqrt.val * X.sqrt.val) *
              (NormedSpace.exp (s • H) * H)) * X.val ^ (1 / 2 : ℝ) := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
      _ = X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((s / 2) • H) * A₀ *
            (NormedSpace.exp ((s / 2) • H) *
              (NormedSpace.exp (-(s • H)) * NormedSpace.exp (s • H)) * H) *
            X.val ^ (1 / 2 : ℝ) := by
          rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hexp_l, Matrix.mul_one]
  rw [ht1, ht2]

/-- **Explicit geodesic parallel section along `expCurve X ξ`.** -/
theorem coe_geodesicParallelSection_expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p))
    {b : ℝ} (hb : 0 ≤ b)
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) (expCurve X ξ) (Icc 0 b))
    (v : TangentSpace (SymModel(p)) (expCurve X ξ 0)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
    let η := ((tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0) v : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ)
    ((tangentSpaceCastModel (SymModel(p)) (expCurve X ξ t)
      (TauCeti.Manifold.geodesicParallelSection hγ hb v t) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((t / 2) • H) * X.val ^ (-(1 / 2 : ℝ)) * η *
        X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((t / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
  intro H η
  have hX12 : (X.val ^ (1 / 2 : ℝ)).IsHermitian := coe_sqrt X ▸ X.sqrt.prop.1
  have hH : H.IsHermitian := isHermitian_conj_sym X.invSqrt.prop.1 (selfAdjoint.isHermitian_coe ξ)
  have hη : η.IsHermitian :=
    selfAdjoint.isHermitian_coe (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0) v)
  let W : ∀ s : ℝ, TangentSpace (SymModel(p)) (expCurve X ξ s) := fun s ↦
    (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ s)).symm
      (symProj p (parallelMatrix X H η s))
  have hW0_mat : symProj p (parallelMatrix X H η 0) =
      tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0) v := Subtype.ext <| by
    rw [coe_symProj_of_isHermitian (isHermitian_parallelMatrix X hH hη 0)]
    dsimp [parallelMatrix]
    rw [zero_div, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one]
    calc
      X.val ^ (1 / 2 : ℝ) * X.val ^ (-(1 / 2 : ℝ)) * η *
          X.val ^ (-(1 / 2 : ℝ)) * X.val ^ (1 / 2 : ℝ)
          = (X.sqrt.val * X.invSqrt.val) * η * (X.invSqrt.val * X.sqrt.val) := by
            simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
      _ = η := by rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.one_mul, Matrix.mul_one]
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [TauCeti.Manifold.geodesicParallelSection_apply_left]
    have h0 := congrArg Subtype.val hW0_mat
    rw [coe_symProj_of_isHermitian (isHermitian_parallelMatrix X hH hη 0)] at h0
    exact h0.symm
  · have hsec_eq (x : PosDefMatrix (Fin p)) :
        TauCeti.Manifold.sectionCoord ℝ (F := SymMat(p)) (expCurve X ξ) W x =
          fun r : ℝ ↦ symProj p (parallelMatrix X H η r) := by
      rw [sectionCoord_eq]; funext r
      exact (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ r)).apply_symm_apply _
    have hW_coord (s : ℝ) (_ : s ∈ Icc 0 b) :
        DifferentiableWithinAt ℝ
          (TauCeti.Manifold.sectionCoord ℝ (F := SymMat(p)) (expCurve X ξ) W (expCurve X ξ s))
          (Icc 0 b) s := by
      rw [hsec_eq]
      exact (hasDerivAt_parallelMatrix X H η s).differentiableAt.differentiableWithinAt
    have hW_par (s : ℝ) (hs : s ∈ Icc 0 b) :
        alongCurveWithin (leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)))
          (expCurve X ξ) W (Icc 0 b) s = 0 := by
      have hu : UniqueDiffWithinAt ℝ (Icc 0 b) s := uniqueDiffOn_Icc hb_pos s hs
      rw [alongCurveWithin_apply]
      suffices h0 : alongCurveInChartWithin
          (leviCivitaConnection (SymModel(p)) (PosDefMatrix (Fin p)))
          (expCurve X ξ) W (Icc 0 b) (expCurve X ξ s) s = 0 by rw [h0, map_zero]
      have hext :
          (fun r ↦ (extChartAt (SymModel(p)) (expCurve X ξ s)) (expCurve X ξ r)) =
            toSymMatrix ∘ expCurve X ξ := funext fun r ↦ by
        simp [extChartAt]
      rw [alongCurveInChartWithin_apply, hsec_eq,
        ((hasDerivAt_parallelMatrix X H η s).hasDerivWithinAt).derivWithin hu]
      change _ + TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (SymMat(p))) _ (expCurve X ξ s)
        (symProj p (parallelMatrix X H η s))
        (derivWithin (fun r ↦ (extChartAt (SymModel(p)) (expCurve X ξ s)) (expCurve X ξ r))
          (Icc 0 b) s) = 0
      rw [hext, ((hasDerivAt_toSymMatrix_expCurve X ξ s).hasDerivWithinAt).derivWithin hu]
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_zero, christoffelMap_leviCivitaConnection_apply]
      have hVs_herm := isHermitian_conj_sym hX12 (isHermitian_exp_mul hH s)
      rw [coe_symProj_of_isHermitian (isHermitian_parallelMatrix X hH hη s),
        coe_symProj_of_isHermitian hVs_herm, inv_expCurve_val,
        ← parallelMatrix_christoffel_eq X H η s]
      have hQ : ((expCurve X ξ s).val⁻¹)ᵀ = (expCurve X ξ s).val⁻¹ :=
        (isHermitian_iff_isSymm.mp (expCurve X ξ s).prop.inv.1).eq
      have hVs_tr : (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ))ᵀ =
          X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ) :=
        (isHermitian_iff_isSymm.mp hVs_herm).eq
      have hW_tr : (parallelMatrix X H η s)ᵀ = parallelMatrix X H η s :=
        (isHermitian_iff_isSymm.mp (isHermitian_parallelMatrix X hH hη s)).eq
      have hsum_tr : ((1 / 2 : ℝ) •
          ((X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) *
              (expCurve X ξ s).val⁻¹ * parallelMatrix X H η s +
            parallelMatrix X H η s * (expCurve X ξ s).val⁻¹ *
              (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) *
                X.val ^ (1 / 2 : ℝ))))ᵀ =
          (1 / 2 : ℝ) •
          ((X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) *
              (expCurve X ξ s).val⁻¹ * parallelMatrix X H η s +
            parallelMatrix X H η s * (expCurve X ξ s).val⁻¹ *
              (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) *
                X.val ^ (1 / 2 : ℝ))) := by
        have h1 : ((X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) *
            (expCurve X ξ s).val⁻¹ * parallelMatrix X H η s)ᵀ =
            parallelMatrix X H η s * (expCurve X ξ s).val⁻¹ *
              (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) := by
          rw [transpose_mul, transpose_mul, hW_tr, hQ, hVs_tr]; simp only [Matrix.mul_assoc]
        have h2 : (parallelMatrix X H η s * (expCurve X ξ s).val⁻¹ *
            (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)))ᵀ =
            (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) *
              (expCurve X ξ s).val⁻¹ * parallelMatrix X H η s := by
          rw [transpose_mul, hVs_tr, transpose_mul, hQ, hW_tr]; simp only [Matrix.mul_assoc]
        rw [transpose_smul, transpose_add, h1, h2, add_comm]
      have hsum_herm : ((1 / 2 : ℝ) •
          ((X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) * X.val ^ (1 / 2 : ℝ)) *
              (X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(s • H)) * X.val ^ (-(1 / 2 : ℝ))) *
              parallelMatrix X H η s +
            parallelMatrix X H η s *
              (X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(s • H)) * X.val ^ (-(1 / 2 : ℝ))) *
              (X.val ^ (1 / 2 : ℝ) * (NormedSpace.exp (s • H) * H) *
                X.val ^ (1 / 2 : ℝ)))).IsHermitian := by
        rw [← inv_expCurve_val, isHermitian_iff_isSymm]
        exact Matrix.IsSymm.ext fun i j ↦ congr_fun (congr_fun hsum_tr i) j
      rw [coe_symProj_of_isHermitian hsum_herm, neg_smul, add_neg_cancel]
    have hW0 : W 0 = v :=
      (tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0)).symm_apply_eq.mpr hW0_mat
    rw [← TauCeti.Manifold.eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
      hγ hb hW_coord hW_par hW0 ht]
    change ((tangentSpaceCastModel (SymModel(p)) (expCurve X ξ t)) (W t)).1 =
      parallelMatrix X H η t
    rw [(tangentSpaceCastModel (SymModel(p)) (expCurve X ξ t)).apply_symm_apply]
    exact coe_symProj_of_isHermitian (isHermitian_parallelMatrix X hH hη t)

private lemma coe_geodesicParallelSection_of_eq_expCurve {p : ℕ}
    (X : PosDefMatrix (Fin p)) (ξ : SymMat(p)) {γ : ℝ → PosDefMatrix (Fin p)}
    (hγ_eq : γ = expCurve X ξ) {b : ℝ} (hb : 0 ≤ b)
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) γ (Icc 0 b))
    (v : TangentSpace (SymModel(p)) (γ 0)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
    let η := ((tangentSpaceCastModel (SymModel(p)) (γ 0) v : SymMat(p)) : Matrix (Fin p) (Fin p) ℝ)
    ((tangentSpaceCastModel (SymModel(p)) (γ t)
      (TauCeti.Manifold.geodesicParallelSection hγ hb v t) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((t / 2) • H) * X.val ^ (-(1 / 2 : ℝ)) * η *
        X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((t / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
  subst hγ_eq; exact coe_geodesicParallelSection_expCurve X ξ hb hγ v ht

/-- **Explicit geodesic parallel transport along `expCurve X ξ` on `[0, b]`.** -/
theorem coe_geodesicParallelTransport_expCurve {p : ℕ} (X : PosDefMatrix (Fin p)) (ξ : SymMat(p))
    {b : ℝ} (hb : 0 ≤ b)
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) (expCurve X ξ) (Icc 0 b))
    (v : TangentSpace (SymModel(p)) (expCurve X ξ 0)) :
    let H := X.val ^ (-(1 / 2 : ℝ)) * ξ.1 * X.val ^ (-(1 / 2 : ℝ))
    let η := ((tangentSpaceCastModel (SymModel(p)) (expCurve X ξ 0) v : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ)
    ((tangentSpaceCastModel (SymModel(p)) (expCurve X ξ b)
      (TauCeti.Manifold.geodesicParallelTransport hγ hb v) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((b / 2) • H) * X.val ^ (-(1 / 2 : ℝ)) * η *
        X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((b / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
  intro H η
  rw [TauCeti.Manifold.geodesicParallelTransport_apply]
  exact coe_geodesicParallelSection_expCurve X ξ hb hγ v ⟨hb, le_rfl⟩

/-- **Explicit geodesic parallel transport along `geodesic X Y` on `[0, b]`.** -/
theorem coe_geodesicParallelTransport_geodesic {p : ℕ} (X Y : PosDefMatrix (Fin p))
    {b : ℝ} (hb : 0 ≤ b)
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (SymModel(p)) (geodesic X Y) (Icc 0 b))
    (v : TangentSpace (SymModel(p)) (geodesic X Y 0)) :
    let H := cfc Real.log (X.val ^ (-(1 / 2 : ℝ)) * Y.val * X.val ^ (-(1 / 2 : ℝ)))
    let η := ((tangentSpaceCastModel (SymModel(p)) (geodesic X Y 0) v : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ)
    ((tangentSpaceCastModel (SymModel(p)) (geodesic X Y b)
      (TauCeti.Manifold.geodesicParallelTransport hγ hb v) : SymMat(p)) :
      Matrix (Fin p) (Fin p) ℝ) =
      X.val ^ (1 / 2 : ℝ) * NormedSpace.exp ((b / 2) • H) * X.val ^ (-(1 / 2 : ℝ)) * η *
        X.val ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((b / 2) • H) * X.val ^ (1 / 2 : ℝ) := by
  intro H η
  have hsec := coe_geodesicParallelSection_of_eq_expCurve X (symLogVelocity X Y)
    (funext (geodesic_eq_expCurve X Y)) hb hγ v ⟨hb, le_rfl⟩
  simpa only [TauCeti.Manifold.geodesicParallelTransport_apply, conj_symLogVelocity] using hsec

/-! ### 4. Nontrivial `PosDefMatrix (Fin 2)` witnesses -/

/-- Witness on `PosDefMatrix (Fin 2)`: the Riemannian gradient of `X ↦ log (det X)` equals `X`,
taking the non-identity value `diag(2, 3)` at `diag(2, 3) ≠ 1`. -/
theorem witness_mgradient_log_det_fin2 :
    (∀ X : PosDefMatrix (Fin 2),
      ((tangentSpaceCastModel (SymModel(2)) X
        (TauCeti.Manifold.mgradient (SymModel(2))
          (fun Z : PosDefMatrix (Fin 2) ↦ Real.log Z.val.det) X) : SymMat(2)) :
        Matrix (Fin 2) (Fin 2) ℝ) = X.val) ∧
    ∃ X : PosDefMatrix (Fin 2), X ≠ 1 ∧
      ((tangentSpaceCastModel (SymModel(2)) X
        (TauCeti.Manifold.mgradient (SymModel(2))
          (fun Z : PosDefMatrix (Fin 2) ↦ Real.log Z.val.det) X) : SymMat(2)) :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![2, 3] := by
  refine ⟨fun X ↦ coe_tangentSpaceCastModel_mgradient_log_det X, ?_⟩
  have hpd : (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)).PosDef :=
    PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨⟨Matrix.diagonal ![2, 3], hpd⟩, fun h1 ↦ ?_,
    coe_tangentSpaceCastModel_mgradient_log_det ⟨Matrix.diagonal ![2, 3], hpd⟩⟩
  have h00 := congrArg (fun Z : PosDefMatrix (Fin 2) ↦ Z.val 0 0) h1
  norm_num [Matrix.diagonal] at h00

/-- Witness on `PosDefMatrix (Fin 2)`: at `1 : PosDefMatrix (Fin 2)`, `riemannianExp` equals the
matrix exponential, mapping `diag(1, -1)` to `diag(exp 1, exp (-1)) ≠ 1`. -/
theorem witness_riemannianExp_one_fin2 :
    (∀ v : TangentSpace (SymModel(2)) (1 : PosDefMatrix (Fin 2)),
      ((TauCeti.Manifold.riemannianExp (SymModel(2)) (PosDefMatrix (Fin 2)) 1 v :
        PosDefMatrix (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) =
        NormedSpace.exp ((tangentSpaceCastModel (SymModel(2)) 1 v : SymMat(2)) :
          Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∃ v : TangentSpace (SymModel(2)) (1 : PosDefMatrix (Fin 2)),
      TauCeti.Manifold.riemannianExp (SymModel(2)) (PosDefMatrix (Fin 2)) 1 v ≠ 1 := by
  refine ⟨fun v ↦ coe_riemannianExp_one v, ?_⟩
  let A : SymMat(2) := ⟨Matrix.diagonal ![1, -1],
    isHermitian_iff_isSelfAdjoint.mp (isHermitian_iff_isSymm.mpr (isSymm_diagonal _))⟩
  let v := (tangentSpaceCastModel (SymModel(2)) (1 : PosDefMatrix (Fin 2))).symm A
  refine ⟨v, fun h1 ↦ ?_⟩
  have hval := congrArg PosDefMatrix.val h1
  change ((TauCeti.Manifold.riemannianExp (SymModel(2)) (PosDefMatrix (Fin 2)) 1 v :
    PosDefMatrix (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 at hval
  rw [coe_riemannianExp_one, ContinuousLinearEquiv.apply_symm_apply] at hval
  change NormedSpace.exp (Matrix.diagonal (![1, -1] : Fin 2 → ℝ)) = 1 at hval
  rw [Matrix.exp_diagonal, Pi.exp_def] at hval
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hval
  simp only [diagonal_apply_eq, Matrix.cons_val_zero, one_apply_eq, ← Real.exp_eq_exp_ℝ] at h00
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end PosDefMatrix

end Matrix
