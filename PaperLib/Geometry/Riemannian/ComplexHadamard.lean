/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CartanHadamard
public import PaperLib.Geometry.Riemannian.HermitianTraceMetric
public import PaperLib.Geometry.Riemannian.PiecewiseHolonomy
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Instances.Matrix

/-!
# The Hadamard Geometry of Complex Hermitian Positive Definite Matrices

This module develops the Cartan–Hadamard Riemannian geometry of `Matrix.ComplexHadamard n` with
the affine-invariant trace metric `g_P(U, V) = Re tr (P⁻¹ U P⁻¹ V)` (`HermitianTraceMetric`):

* **Connection & curvature**: `∇_U V (P) = -(1 / 2) • (U P⁻¹ V + V P⁻¹ U)` on constant fields,
  Christoffel map, curvature tensor `R(U, V) W`, commutator identity
  `⟪R(U, V) V, U⟫_P = -(1 / 4) * frobNormSq (A B - B A) ≤ 0`, `K ≤ 0`, and `Fin 2` witnesses.
* **Geodesics, completeness, log & distance**: `γ(t) = P^(1/2) exp(t P^(-1/2) V P^(-1/2)) P^(1/2)`,
  completeness, `ProperSpace`, `CompleteSpace`, `IsHadamardManifold`, `hadamardLog`,
  `dist P Q = ‖log (P^(-1/2) Q P^(-1/2))‖_F`, and a `Fin 2` geodesic/distance witness.
* **Isometries & parallel transport**: `GL n ℂ` congruence `Matrix.hermConj` as a
  `TauCeti.RiemannianIsometry` and metric `Isometry`, plus closed-form Hadamard parallel transport.

## Main declarations

* Connection & curvature: `Matrix.hermConstantField`, `Matrix.contMDiff_herm`,
  `Matrix.leviCivitaConnection_complexHadamard_const`, `Matrix.christoffelMap_complexHadamard`,
  `Matrix.curvatureTensor_complexHadamard_eq`, `Matrix.inner_curvatureTensor_complexHadamard_eq`,
  `Matrix.sectionalCurvature_complexHadamard_nonpos`.
* Geodesics, completeness, log & distance: `Matrix.hermPosDefGeodesic`,
  `Matrix.isGeodesicCurve_complexHadamard`, `Matrix.expDomain_complexHadamard_eq_univ`,
  `Matrix.riemannianExp_complexHadamard_eq`, `Matrix.instProperSpaceComplexHadamard`,
  `Matrix.instCompleteSpaceComplexHadamard`, `Matrix.instIsHadamardManifoldComplexHadamard`,
  `Matrix.hadamardLog_complexHadamard_eq`, `Matrix.dist_complexHadamard_eq`.
* Isometries & parallel transport: `Matrix.hermConj`, `Matrix.hermConjEquiv`,
  `Matrix.hermConjRiemannianIsometry`, `Matrix.isometry_hermConj`, `Matrix.dist_hermConj`,
  `Matrix.geodesicParallelTransport_complexHadamard_eq`,
  `Matrix.hadamardGeodesicParallelTransport_complexHadamard_eq`,
  `Matrix.hadamardGeodesicParallelTransport_one_complexHadamard_eq`.
* `Fin 2` witnesses: `Matrix.witness_negative_curvature_complexHadamard_fin_two`,
  `Matrix.witness_zero_curvature_complexHadamard_fin_two`,
  `Matrix.witness_geodesic_dist_complexHadamard_fin_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Matrix Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Manifold MatrixOrder Topology

namespace Matrix

section MatrixPowerHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

private lemma det_ne_zero_of_posDef {M : Matrix n n ℂ} (hM : M.PosDef) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero

private lemma isHermitian_rpow {P : Matrix n n ℂ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma rpow_neg_half_sq {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = P⁻¹ := by
  rw [← CFC.rpow_add hP.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    ← hP.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hP.isUnit.unit, Matrix.coe_units_inv]

private lemma rpow_half_mul_invSqrt {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 :=
  CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_neg_half_mul_sqrt {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 :=
  CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_half_mul_rpow_half {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
  rw [← CFC.rpow_add hP.isUnit, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
    CFC.rpow_one P hP.posSemidef.nonneg]

private lemma rpow_half_conj_invSqrt_cancel {P : Matrix n n ℂ} (hP : P.PosDef) (A : Matrix n n ℂ) :
    P ^ (1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ)) * A * P ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) = A := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P ^ (1 / 2 : ℝ)) (P ^ (-(1 / 2 : ℝ))),
    rpow_half_mul_invSqrt hP, Matrix.one_mul, rpow_neg_half_mul_sqrt hP, Matrix.mul_one]

private lemma rpow_neg_half_conj_sqrt_cancel {P : Matrix n n ℂ} (hP : P.PosDef) (A : Matrix n n ℂ) :
    P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ) * A * P ^ (1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = A := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P ^ (-(1 / 2 : ℝ))) (P ^ (1 / 2 : ℝ)),
    rpow_neg_half_mul_sqrt hP, Matrix.one_mul, rpow_half_mul_invSqrt hP, Matrix.mul_one]

private lemma exp_smul_mul_neg (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (t • H) * NormedSpace.exp (-(t • H)) = 1 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (t • H))),
    add_neg_cancel, NormedSpace.exp_zero]

private lemma exp_neg_mul_smul (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H) = 1 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (t • H))),
    neg_add_cancel, NormedSpace.exp_zero]

private def matToHerm : Matrix n n ℂ →L[ℝ] HermMatrix n := HermMatrix.hermitianizeCLM.comp
  (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.mkContinuous
    { toFun := fun A : Matrix n n ℂ ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
      rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j)

private lemma matToHerm_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matToHerm A = ⟨A, hA⟩ := by
  apply HermMatrix.ext; change (HermMatrix.hermitianizeCLM (fun i j ↦ A i j)).val = A
  rw [HermMatrix.hermitianizeCLM_apply, show Matrix.of (fun i j ↦ A i j) = A from rfl,
    HermMatrix.val_hermitianize_of_isHermitian hA]

private lemma one_rpow_complex (s : ℝ) : (1 : Matrix n n ℂ) ^ s = 1 := by
  rw [Matrix.PosDef.one.rpow_eq_exp_smul_cfc_log s,
    show (1 : Matrix n n ℂ) = NormedSpace.exp (0 : Matrix n n ℂ) from NormedSpace.exp_zero.symm,
    isHermitian_zero.cfc_log_exp, smul_zero, NormedSpace.exp_zero]

end MatrixPowerHelpers

/-! ### 3. Levi-Civita Connection & Nonpositive Curvature -/

section ConnectionAndCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, HermMatrix n)

/-- Constant coordinate vector field on `ComplexHadamard n`. -/
def hermConstantField (U : HermMatrix n) (P : ComplexHadamard n) : TangentSpace J P :=
  (tangentSpaceCastModel J P).symm U

/-- Unfolding formula for `hermConstantField`. -/
theorem hermConstantField_def (U : HermMatrix n) (P : ComplexHadamard n) :
    hermConstantField U P = (tangentSpaceCastModel J P).symm U := by rfl

@[simp] theorem hermConstantField_apply (U : HermMatrix n) (P : ComplexHadamard n) :
    hermConstantField U P = (tangentSpaceCastModel J P).symm U := by rw [hermConstantField]

/-- The inclusion `ComplexHadamard.herm : ComplexHadamard n → HermMatrix n` is `C^ω`. -/
theorem contMDiff_herm :
    ContMDiff J J ω (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n) := by
  rw [show (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n) =
      (Subtype.val : hermPosDefCone n → HermMatrix n) ∘ WithMetric.ofWithMetric from
    funext fun Q ↦ ComplexHadamard.herm_def Q]
  exact (contMDiff_subtype_val (I := J) (U := hermPosDefCone n)).comp
    (WithMetric.contMDiff_ofWithMetric (g := hermTraceMetric n))

/-- Differential of `ComplexHadamard.herm` at `P`. -/
theorem mfderiv_herm (P : ComplexHadamard n) :
    mfderiv J J (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n) P =
      ((tangentSpaceCastModel J P).trans
        (NormedSpace.fromTangentSpace P.herm).symm).toContinuousLinearMap := by
  rw [show (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n) =
      (Subtype.val : hermPosDefCone n → HermMatrix n) ∘ WithMetric.ofWithMetric from
        funext fun Q ↦ ComplexHadamard.herm_def Q,
    mfderiv_comp P ((contMDiff_subtype_val (I := J) (U := hermPosDefCone n) (n := 1)
      P.ofWithMetric).mdifferentiableAt one_ne_zero)
      (WithMetric.hasMFDerivAt_ofWithMetric P).mdifferentiableAt,
    mfderiv_subtype_val, (WithMetric.hasMFDerivAt_ofWithMetric P).mfderiv]
  ext U; simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  exact tangentSpaceOpenEquiv_apply (I := J) P.ofWithMetric U

private theorem mpullback_hermConstantField (U : HermMatrix n) :
    VectorField.mpullback J J (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n)
      (fun _ : HermMatrix n ↦ U : ∀ y : HermMatrix n, TangentSpace J y) =
        hermConstantField U := by
  let A : ∀ y : HermMatrix n, TangentSpace J y := fun _ ↦ U
  change VectorField.mpullback J J ComplexHadamard.herm A = hermConstantField U
  funext P
  rw [VectorField.mpullback_apply, mfderiv_herm P, ContinuousLinearMap.inverse_equiv,
    hermConstantField_apply]; rfl

/-- Constant coordinate vector fields on `ComplexHadamard n` are `C^∞` sections. -/
theorem contMDiff_hermConstantField (U : HermMatrix n) :
    ContMDiff J ((J).prod J) ∞ (fun P : ComplexHadamard n ↦
      (⟨P, hermConstantField U P⟩ : TangentBundle J (ComplexHadamard n))) := by
  rw [← mpullback_hermConstantField U]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := U))).mpullback_vectorField (contMDiff_herm.of_le le_top)
      (fun P ↦ by rw [mfderiv_herm P]; exact ContinuousLinearMap.isInvertible_equiv) (le_refl _)

private theorem mdifferentiableAt_hermConstantField (U : HermMatrix n) (P : ComplexHadamard n) :
    MDifferentiableAt J ((J).prod J) (fun Q : ComplexHadamard n ↦
      (⟨Q, hermConstantField U Q⟩ : TangentBundle J (ComplexHadamard n))) P :=
  (contMDiff_hermConstantField U P).mdifferentiableAt (by simp)

/-- Constant coordinate vector fields on `ComplexHadamard n` have vanishing Lie bracket. -/
@[simp] theorem mlieBracket_hermConstantField (U V : HermMatrix n) (P : ComplexHadamard n) :
    VectorField.mlieBracket J (hermConstantField U) (hermConstantField V) P = 0 := by
  rw [← mpullback_hermConstantField U, ← mpullback_hermConstantField V]
  have h := VectorField.mpullback_mlieBracket (I := J) (I' := J)
    (f := (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n))
    (V := fun _ : HermMatrix n ↦ U) (W := fun _ : HermMatrix n ↦ V)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_herm.of_le (show (2 : ℕ∞ω) ≤ ω from le_top) P) (by simp)
  rw [← h]; simp only [VectorField.mpullback, VectorField.mlieBracket_const_model_space, map_zero]

private theorem mvfderiv_comp_herm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : HermMatrix n → F} {P : ComplexHadamard n} (hf : DifferentiableAt ℝ f P.herm)
    (W : HermMatrix n) :
    mvfderiv J (f ∘ ComplexHadamard.herm) P (hermConstantField W P) = fderiv ℝ f P.herm W := by
  rw [mvfderiv_comp_apply P hf.mdifferentiableAt
      ((contMDiff_herm (n := n) P).mdifferentiableAt (by simp)),
    mfderiv_herm P, mvfderiv_eq_fderiv, hermConstantField_apply]; rfl

omit [DecidableEq n] in
private lemma trace_cycle6 (A B C D E F : Matrix n n ℂ) :
    (A * B * C * D * E * F).trace = (C * D * E * F * A * B).trace := by
  calc (A * B * C * D * E * F).trace
      = ((A * B) * (C * D * E * F)).trace := by simp only [Matrix.mul_assoc]
    _ = ((C * D * E * F) * (A * B)).trace := Matrix.trace_mul_comm _ _
    _ = (C * D * E * F * A * B).trace := by simp only [Matrix.mul_assoc]

private lemma mvfderiv_inner_hermConstantField (U V W : HermMatrix n) (P : ComplexHadamard n) :
    mvfderiv J (fun Q : ComplexHadamard n ↦
        inner ℝ (hermConstantField U Q) (hermConstantField V Q)) P (hermConstantField W P) =
      -(Complex.re ((P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace) +
        Complex.re ((P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace)) := by
  let B : HermMatrix n →L[ℝ] HermMatrix n →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap
    (LinearMap.mk₂ ℝ (fun A C : HermMatrix n ↦ Complex.re ((A.val * U.val * C.val * V.val).trace))
      (fun _ _ _ ↦ by simp [Matrix.add_mul,
        Matrix.trace_add]) (fun _ _ _ ↦ by simp [Matrix.trace_smul])
      (fun _ _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ ↦ by simp [Matrix.trace_smul]))
  have hB (A C : HermMatrix n) : B A C = Complex.re ((A.val * U.val * C.val * V.val).trace) := rfl
  have heq : (fun Q : ComplexHadamard n ↦ inner ℝ (hermConstantField U Q) (hermConstantField V Q)) =
      (fun Q : HermMatrix n ↦ B (hermInv Q) (hermInv Q)) ∘ ComplexHadamard.herm := funext fun Q ↦ by
    simp only [Function.comp_apply, inner_complexHadamard, hermConstantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, hB, val_hermInv, ComplexHadamard.val_herm]
  have hdet : P.herm.val.det ≠ 0 := P.val_herm ▸ det_ne_zero_of_posDef P.posDef
  have hd_inv := differentiableAt_hermInv (P := P.herm) hdet
  have hg_deriv : HasFDerivAt (fun Q : HermMatrix n ↦ B (hermInv Q) (hermInv Q))
      ((B (hermInv P.herm)).comp (fderiv ℝ hermInv P.herm) +
        (B.comp (fderiv ℝ hermInv P.herm)).flip (hermInv P.herm)) P.herm :=
    (B.hasFDerivAt.comp P.herm hd_inv.hasFDerivAt).clm_apply hd_inv.hasFDerivAt
  rw [heq, mvfderiv_comp_herm hg_deriv.differentiableAt W, hg_deriv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hB,
    val_hermInv, fderiv_hermInv_apply (P := P.herm) hdet W]
  have hn1 : P.herm.val⁻¹ * U.val * (-P.herm.val⁻¹ * W.val * P.herm.val⁻¹) * V.val =
      -(P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val) := by
    simp [ComplexHadamard.val_herm, Matrix.mul_assoc]
  have hn2 : (-P.herm.val⁻¹ * W.val * P.herm.val⁻¹) * U.val * P.herm.val⁻¹ * V.val =
      -(P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val) := by
    simp [ComplexHadamard.val_herm, Matrix.mul_assoc]
  rw [hn1, hn2, Matrix.trace_neg, Matrix.trace_neg, Complex.neg_re, Complex.neg_re,
    show (P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6,
        trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6]]; ring

/-- Hermiticity of `U P⁻¹ V + V P⁻¹ U` for Hermitian `U`, `V` and `P : ComplexHadamard n`. -/
theorem isHermitian_mul_inv_mul_add (P : ComplexHadamard n) (U V : HermMatrix n) :
    (U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    P.isHermitian.inv.eq, U.isHerm.eq, V.isHerm.eq, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]

/-- **Levi-Civita connection on constant coordinate fields.** On `ComplexHadamard n`,
`∇_U V (P) = -(1 / 2) • (U P⁻¹ V + V P⁻¹ U)`. -/
@[simp] theorem leviCivitaConnection_complexHadamard_const (P : ComplexHadamard n)
    (U V : HermMatrix n) :
    tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J
        (ComplexHadamard n) (hermConstantField V) P ((tangentSpaceCastModel J P).symm U)) =
      -(1 / 2 : ℝ) • ⟨U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val,
        isHermitian_mul_inv_mul_add P U V⟩ := by
  rw [← hermConstantField_apply U P]; apply (tangentSpaceCastModel J P).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply ext_inner_right ℝ; intro W_t
  obtain ⟨W, rfl⟩ := (tangentSpaceCastModel J P).symm.surjective W_t
  have h := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := J)
    (M := ComplexHadamard n) (X := hermConstantField U) (Y := hermConstantField V)
    (Z := hermConstantField W) (mdifferentiableAt_hermConstantField U P)
    (mdifferentiableAt_hermConstantField V P) (mdifferentiableAt_hermConstantField W P)
  rw [TauCeti.Manifold.koszul_apply] at h; simp only [mlieBracket_hermConstantField,
    inner_zero_left, mvfderiv_inner_hermConstantField, sub_zero] at h
  rw [show (P.mat⁻¹ * V.val * P.mat⁻¹ * W.val * P.mat⁻¹ * U.val).trace =
      (P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6,
        trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * V.val * P.mat⁻¹ * U.val).trace =
      (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6],
    show (P.mat⁻¹ * W.val * P.mat⁻¹ * U.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace by rw [trace_cycle6],
    show (P.mat⁻¹ * U.val * P.mat⁻¹ * W.val * P.mat⁻¹ * V.val).trace =
      (P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace by
        rw [trace_cycle6, trace_cycle6]] at h
  have hinner : inner ℝ (CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)
      (hermConstantField V) P (hermConstantField U P)) ((tangentSpaceCastModel J P).symm W) =
      -(1 / 2 : ℝ) * (Complex.re ((P.mat⁻¹ * U.val * P.mat⁻¹ * V.val * P.mat⁻¹ * W.val).trace) +
        Complex.re ((P.mat⁻¹ * V.val * P.mat⁻¹ * U.val * P.mat⁻¹ * W.val).trace)) := by
    rw [← hermConstantField_apply W P]; linarith
  rw [hinner, inner_complexHadamard]; simp only [ContinuousLinearEquiv.apply_symm_apply,
    HermMatrix.val_smul, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.mul_assoc]

private lemma eventually_trivializationAt_symm_eq (P : ComplexHadamard n) :
    ∀ᶠ Q in 𝓝 P, ∀ V : HermMatrix n,
      (trivializationAt (HermMatrix n) (TangentSpace J) P).symm Q V = hermConstantField V Q := by
  let e := trivializationAt (HermMatrix n) (TangentSpace J) P
  let e₀ := trivializationAt (HermMatrix n) (TangentSpace J) P.ofWithMetric
  have hmem := e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (HermMatrix n) (TangentSpace J) P)
  have hmem₀ : ∀ᶠ Q : hermPosDefCone n in 𝓝 P.ofWithMetric, Q ∈ e₀.baseSet :=
    e₀.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (HermMatrix n) (TangentSpace J) P.ofWithMetric)
  have hcom := WithMetric.continuous_ofWithMetric.continuousAt.eventually
    (hmem₀.and (eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := J) P.ofWithMetric))
  filter_upwards [hmem, hcom] with Q hQP ⟨hQ₀, hsymm⟩ V
  rw [← e.symmL_apply (R := ℝ) hQP]
  have hsymm_eq : e.symmL ℝ Q V = e₀.symmL ℝ Q.ofWithMetric V := by
    rw [Trivialization.symmL_apply (R := ℝ) _ hQP, Trivialization.symmL_apply (R := ℝ) _ hQ₀]
    apply (e.linearEquivAt ℝ Q hQP).injective
    let v : TangentSpace J Q := e₀.symm Q.ofWithMetric V
    change (e ⟨Q, e.symm Q V⟩).2 = (e ⟨Q, v⟩).2
    rw [e.apply_mk_symm hQP V, WithMetric.trivializationAt_apply_snd P Q v, e₀.apply_mk_symm hQ₀ V]
  rw [hsymm_eq]; have hV := hsymm V; rw [TangentBundle.symmL_model_space] at hV
  exact (tangentSpaceOpenEquiv_apply (I := J) Q.ofWithMetric _).symm.trans hV

/-- Near any point `P : ComplexHadamard n`, the tangent trivialization centered at `P`
acts on fibres as `tangentSpaceCastModel`. -/
theorem eventually_continuousLinearMapAt_eq_tangentSpaceCastModel (P : ComplexHadamard n) :
    ∀ᶠ Q in 𝓝 P, ∀ V : TangentSpace J Q,
      (trivializationAt (HermMatrix n) (TangentSpace J) P).continuousLinearMapAt ℝ Q V =
        tangentSpaceCastModel J Q V := by
  let e := trivializationAt (HermMatrix n) (TangentSpace J) P
  have hmem := e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (HermMatrix n) (TangentSpace J) P)
  filter_upwards [hmem, eventually_trivializationAt_symm_eq P] with Q hQP hsymm V
  have hV : V = e.symm Q (tangentSpaceCastModel J Q V) := by
    rw [hsymm (tangentSpaceCastModel J Q V), hermConstantField_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  nth_rw 1 [hV]; rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hQP, e.apply_mk_symm hQP]

/-- Explicit Christoffel bilinear map on `ComplexHadamard n`:
`Γ_P(V, U) = -(1 / 2) • (U P⁻¹ V + V P⁻¹ U)`. -/
theorem christoffelMap_complexHadamard {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (HermMatrix n)) (P : ComplexHadamard n) (U V : HermMatrix n) :
    christoffelMap b ((CovariantDerivative.leviCivitaConnection J
        (ComplexHadamard n)).isCovariantDerivativeOn
        (s := (trivializationAt (HermMatrix n) (TangentSpace J) P).baseSet)) P V U =
      -(1 / 2 : ℝ) • ⟨U.val * P.mat⁻¹ * V.val + V.val * P.mat⁻¹ * U.val,
        isHermitian_mul_inv_mul_add P U V⟩ := by
  let e := trivializationAt (HermMatrix n) (TangentSpace J) P
  let nabla := CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)
  have hP : P ∈ e.baseSet := mem_baseSet_trivializationAt (HermMatrix n) (TangentSpace J) P
  have hev := eventually_trivializationAt_symm_eq P
  have hconst : (fun Q ↦ e.symm Q V) =ᶠ[𝓝 P] hermConstantField V := hev.mono fun Q hQ ↦ hQ V
  have hcov := covariantDerivative_symm_apply_symm b (nabla.isCovariantDerivativeOn (s :=
    e.baseSet)) hP V U
  have hmd1 := (mdifferentiableAt_hermConstantField V P).congr_of_eventuallyEq
    (hconst.mono fun Q hQ ↦ congrArg (TotalSpace.mk' (HermMatrix n) Q) hQ)
  rw [show nabla (fun Q ↦ e.symm Q V) P (e.symm P U) =
    nabla (hermConstantField V) P (hermConstantField U P) by
      rw [hev.self_of_nhds U]; exact congrArg (fun L ↦ L (hermConstantField U P))
        (nabla.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hmd1 (mdifferentiableAt_hermConstantField V P) Filter.univ_mem hconst)] at hcov
  have hread := congrArg (e.continuousLinearMapAt ℝ P) hcov
  rw [← e.symmL_apply (R := ℝ) hP, e.continuousLinearMapAt_symmL (R := ℝ) hP] at hread
  have heP : e.continuousLinearMapAt ℝ P
        (nabla (hermConstantField V) P (hermConstantField U P)) =
      tangentSpaceCastModel J P (nabla (hermConstantField V) P (hermConstantField U P)) :=
    continuousLinearMapAt_trivializationAt_self P _
  rw [heP, hermConstantField_apply] at hread
  rw [← hread, leviCivitaConnection_complexHadamard_const]

private lemma leviCivitaConnection_complexHadamard_const_comp
    {P : ComplexHadamard n} {F : ComplexHadamard n → HermMatrix n}
    (hF : MDifferentiableAt J J F P) (U : HermMatrix n) :
    tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)
        (fun Q : ComplexHadamard n ↦ hermConstantField (F Q) Q) P
        (hermConstantField U P)) =
      mvfderiv J F P (hermConstantField U P) + -(1 / 2 : ℝ) •
        ⟨U.val * P.mat⁻¹ * (F P).val + (F P).val * P.mat⁻¹ * U.val,
          isHermitian_mul_inv_mul_add P U (F P)⟩ := by
  let e := trivializationAt (HermMatrix n) (TangentSpace J) P
  let nabla := CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)
  have hP : P ∈ e.baseSet := mem_baseSet_trivializationAt (HermMatrix n) (TangentSpace J) P
  have hev : (fun Q : ComplexHadamard n ↦ hermConstantField (F Q) Q) =ᶠ[𝓝 P]
      fun Q ↦ e.symm Q (F Q) :=
    (eventually_trivializationAt_symm_eq P).mono fun Q hQ ↦ (hQ (F Q)).symm
  have hP_eq : ∀ A, e.symm P A = hermConstantField A P :=
    (eventually_trivializationAt_symm_eq P).self_of_nhds
  have hσe : MDifferentiableAt J ((J).prod J)
      (fun Q ↦ (⟨Q, e.symm Q (F Q)⟩ : TangentBundle J (ComplexHadamard n))) P :=
    (e.mdifferentiableAt_section_iff J _ hP).2 (hF.congr_of_eventuallyEq
      (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hP) fun Q hQ ↦ by
        dsimp only; rw [e.apply_mk_symm hQ]))
  have hcongr : nabla (fun Q : ComplexHadamard n ↦ hermConstantField (F Q) Q) P
        (hermConstantField U P) = nabla (fun Q ↦ e.symm Q (F Q)) P (e.symm P U) := by
    convert congrArg (fun L ↦ L (e.symm P U))
      (nabla.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσe.congr_of_eventuallyEq (hev.mono fun Q hQ ↦ congrArg (TotalSpace.mk' (HermMatrix n) Q)
        hQ)) hσe Filter.univ_mem hev) using 2
    exact (hP_eq U).symm
  rw [hcongr, covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ (HermMatrix n))
    (nabla.isCovariantDerivativeOn (s := e.baseSet)) hP hF U, hP_eq, hP_eq,
    christoffelMap_complexHadamard (Module.finBasis ℝ (HermMatrix n)) P U (F P)]
  simp only [hermConstantField_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma isHermitian_neg_inv_mul_inv (P : ComplexHadamard n) (a : HermMatrix n) :
    (-P.mat⁻¹ * a.val * P.mat⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.neg_mul, Matrix.neg_mul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P.isHermitian.inv.eq, a.isHerm.eq,
      Matrix.mul_assoc]

private lemma leviCivitaConnection_second_hermConstantField (P : ComplexHadamard n)
    (a b w : HermMatrix n) :
    (tangentSpaceCastModel J P (CovariantDerivative.leviCivitaConnection J
        (ComplexHadamard n) (fun Q : ComplexHadamard n ↦
          CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)
            (hermConstantField w) Q (hermConstantField b Q)) P (hermConstantField a P))).val =
      (1 / 2 : ℝ) • (b.val * P.mat⁻¹ * a.val * P.mat⁻¹ * w.val +
        w.val * P.mat⁻¹ * a.val * P.mat⁻¹ * b.val) +
      (1 / 4 : ℝ) • (a.val * P.mat⁻¹ * (b.val * P.mat⁻¹ * w.val + w.val * P.mat⁻¹ * b.val) +
        (b.val * P.mat⁻¹ * w.val + w.val * P.mat⁻¹ * b.val) * P.mat⁻¹ * a.val) := by
  let F : ComplexHadamard n → HermMatrix n := fun Q ↦
    -(1 / 2 : ℝ) • ⟨b.val * Q.mat⁻¹ * w.val +
      w.val * Q.mat⁻¹ * b.val, isHermitian_mul_inv_mul_add Q b w⟩
  have hFeq : (fun Q : ComplexHadamard n ↦ CovariantDerivative.leviCivitaConnection J
        (ComplexHadamard n) (hermConstantField w) Q (hermConstantField b Q)) =
          fun Q ↦ hermConstantField (F Q) Q := by
    funext Q; apply (tangentSpaceCastModel J Q).injective
    rw [hermConstantField_apply (F Q) Q, ContinuousLinearEquiv.apply_symm_apply,
      hermConstantField_apply b Q]
    exact leviCivitaConnection_complexHadamard_const Q b w
  let L : HermMatrix n →L[ℝ] HermMatrix n := HermMatrix.hermitianizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.toContinuousLinearMap
      { toFun := fun X : HermMatrix n ↦ (b.val * X.val * w.val + w.val * X.val * b.val) i j
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]; ring
        map_smul' := fun (c : ℝ) X ↦ by
          simp only [HermMatrix.val_smul, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply,
            Complex.real_smul, Matrix.add_apply, RingHom.id_apply]; ring })
  have hL_apply (X : HermMatrix n) :
      L X = HermMatrix.hermitianize (b.val * X.val * w.val + w.val * X.val * b.val) := by
    change HermMatrix.hermitianizeCLM _ = _; rw [HermMatrix.hermitianizeCLM_apply]; congr 1
  let Fherm : HermMatrix n → HermMatrix n := fun Q ↦ -(1 / 2 : ℝ) • L (hermInv Q)
  have hF_comp : F = Fherm ∘ ComplexHadamard.herm := funext fun Q ↦ by
    ext i j; simp only [Function.comp_apply, F, Fherm, hL_apply, val_hermInv,
      ComplexHadamard.val_herm, HermMatrix.val_smul, Matrix.smul_apply]
    rw [HermMatrix.val_hermitianize_of_isHermitian (isHermitian_mul_inv_mul_add Q b w)]
  have hdet : P.herm.val.det ≠ 0 := P.val_herm ▸ det_ne_zero_of_posDef P.posDef
  have hFherm_deriv : HasFDerivAt Fherm
      ((-(1 / 2 : ℝ) • L).comp (fderiv ℝ hermInv P.herm)) P.herm :=
    ((L.hasFDerivAt.comp P.herm (differentiableAt_hermInv (P :=
      P.herm) hdet).hasFDerivAt).const_smul
      (-(1 / 2 : ℝ))).congr_fderiv (by ext X; simp)
  rw [hFeq, leviCivitaConnection_complexHadamard_const_comp (hF_comp ▸
    hFherm_deriv.differentiableAt.mdifferentiableAt.comp P ((contMDiff_herm (n :=
      n) P).mdifferentiableAt (by simp))) a]
  have h1_herm := isHermitian_neg_inv_mul_inv P a
  have hmvf : mvfderiv J F P (hermConstantField a P) =
      -(1 / 2 : ℝ) • L (HermMatrix.hermitianize (-P.mat⁻¹ * a.val * P.mat⁻¹)) := by
    rw [hF_comp, mvfderiv_comp_herm hFherm_deriv.differentiableAt a, hFherm_deriv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply]; congr 2; ext i j
    rw [HermMatrix.val_hermitianize_of_isHermitian h1_herm]
    have hfd := fderiv_hermInv_apply (P := P.herm) hdet a
    rw [ComplexHadamard.val_herm] at hfd; exact congrArg (fun M ↦ M i j) hfd
  have h2_herm : (b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val +
      w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val).IsHermitian := by
    have ht1 : (b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val)ᴴ =
      w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1_herm.eq, b.isHerm.eq,
        w.isHerm.eq]; simp only [Matrix.mul_assoc]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, ht1,
      show (w.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * b.val)ᴴ =
        b.val * (-P.mat⁻¹ * a.val * P.mat⁻¹) * w.val from by
          rw [← ht1, Matrix.conjTranspose_conjTranspose],
      add_comm]
  rw [HermMatrix.val_add, hmvf, hL_apply, HermMatrix.val_smul, HermMatrix.val_smul,
    HermMatrix.val_hermitianize_of_isHermitian h1_herm,
      HermMatrix.val_hermitianize_of_isHermitian h2_herm]
  simp only [F, HermMatrix.val_smul, Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul,
    Matrix.mul_apply, Finset.mul_sum]; push_cast; ring

/-- **Curvature tensor of `ComplexHadamard n`.**
`R(U, V) W (P) = -(1 / 4) • (U P⁻¹ V P⁻¹ W - V P⁻¹ U P⁻¹ W + W P⁻¹ V P⁻¹ U - W P⁻¹ U P⁻¹ V)`. -/
theorem curvatureTensor_complexHadamard_eq (P : ComplexHadamard n) (U V W : TangentSpace J P) :
    (tangentSpaceCastModel J P
        ((CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)).curvatureTensor
          P U V W)).val = -(1 / 4 : ℝ) •
        ((tangentSpaceCastModel J P U).val * P.mat⁻¹ * (tangentSpaceCastModel J P V).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P W).val -
          (tangentSpaceCastModel J P V).val * P.mat⁻¹ * (tangentSpaceCastModel J P U).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P W).val +
          (tangentSpaceCastModel J P W).val * P.mat⁻¹ * (tangentSpaceCastModel J P V).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P U).val -
          (tangentSpaceCastModel J P W).val * P.mat⁻¹ * (tangentSpaceCastModel J P U).val *
            P.mat⁻¹ * (tangentSpaceCastModel J P V).val) := by
  let u := tangentSpaceCastModel J P U; let v := tangentSpaceCastModel J P V
  let w := tangentSpaceCastModel J P W
  have hu : hermConstantField u P = U := by rw [hermConstantField_apply]; simp [u]
  have hv : hermConstantField v P = V := by rw [hermConstantField_apply]; simp [v]
  have hw : hermConstantField w P = W := by rw [hermConstantField_apply]; simp [w]
  rw [← hu, ← hv, ← hw, (CovariantDerivative.leviCivitaConnection J
      (ComplexHadamard n)).curvatureTensor_apply P (contMDiff_hermConstantField u)
      (contMDiff_hermConstantField v) (contMDiff_hermConstantField w),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_hermConstantField, map_zero, sub_zero,
    map_sub, HermMatrix.val_sub, leviCivitaConnection_second_hermConstantField P u v w,
    leviCivitaConnection_second_hermConstantField P v u w]
  simp only [hermConstantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, u, v, w]; push_cast; ring

omit [DecidableEq n] in
private lemma trace_inv_quad (Q X₁ X₂ X₃ X₄ : Matrix n n ℂ) :
    (Q * Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄).trace =
      ((Q * X₁ * Q) * (Q * X₂ * Q) * (Q * X₃ * Q) * (Q * X₄ * Q)).trace := by
  calc (Q * Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄).trace
      = (Q * (Q * X₁ * (Q * Q) * X₂ * (Q * Q) * X₃ * (Q * Q) * X₄)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Q * X₁ * Q) * (Q * X₂ * Q) * (Q * X₃ * Q) * (Q * X₄ * Q)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- **Commutator formula for the sectional curvature numerator.** For `P : ComplexHadamard n`
and tangent vectors `U, V`, setting `A = P^(-1/2) U P^(-1/2)` and `B = P^(-1/2) V P^(-1/2)`,
`⟪R(U, V) V, U⟫_P = -(1 / 4) * HermMatrix.frobNormSq (A * B - B * A)`. -/
theorem inner_curvatureTensor_complexHadamard_eq (P : ComplexHadamard n)
    (U V : TangentSpace J P) :
    let S_mat : Matrix n n ℂ := P.mat ^ (-(1 / 2 : ℝ))
    let A : Matrix n n ℂ := S_mat * (tangentSpaceCastModel J P U).val * S_mat
    let B : Matrix n n ℂ := S_mat * (tangentSpaceCastModel J P V).val * S_mat
    inner ℝ ((CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)).curvatureTensor
        P U V V) U = -(1 / 4 : ℝ) * HermMatrix.frobNormSq (A * B - B * A) := by
  intro S_mat A B; rw [inner_complexHadamard, curvatureTensor_complexHadamard_eq]
  let u := (tangentSpaceCastModel J P U).val; let v := (tangentSpaceCastModel J P V).val
  have hS2 : S_mat * S_mat = P.mat⁻¹ := rpow_neg_half_sq P.posDef
  have hSherm : S_matᴴ = S_mat := (isHermitian_rpow P.posDef (-(1 / 2 : ℝ))).eq
  have hA : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_mul, hSherm, (tangentSpaceCastModel J P U).isHerm.eq,
      Matrix.mul_assoc]
  have hB : Bᴴ = B := by
    simp only [B, Matrix.conjTranspose_mul, hSherm, (tangentSpaceCastModel J P V).isHerm.eq,
      Matrix.mul_assoc]
  rw [HermMatrix.frobNormSq_eq_re_trace_conjTranspose_mul,
    show (A * B - B * A)ᴴ = B * A - A * B from by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul A B, Matrix.conjTranspose_mul B A, hA,
        hB],
    show (B * A - A * B) * (A * B - B * A) =
        B * A * A * B - B * A * B * A - A * B * A * B + A * B * B * A from by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
    Complex.sub_re]
  have htr_lhs : Complex.re ((P.mat⁻¹ * (-(1 / 4 : ℝ) • (u * P.mat⁻¹ * v * P.mat⁻¹ * v -
          v * P.mat⁻¹ * u * P.mat⁻¹ * v + v * P.mat⁻¹ * v * P.mat⁻¹ * u -
          v * P.mat⁻¹ * u * P.mat⁻¹ * v)) * P.mat⁻¹ * u).trace) =
      -(1 / 4 : ℝ) * (Complex.re ((A * B * B * A).trace) + Complex.re ((B * B * A * A).trace) -
        2 * Complex.re ((B * A * B * A).trace)) := by
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    have ht (x₁ x₂ x₃ x₄ : Matrix n n ℂ) :
        (P.mat⁻¹ * x₁ * P.mat⁻¹ * x₂ * P.mat⁻¹ * x₃ * P.mat⁻¹ * x₄).trace =
        ((S_mat * x₁ * S_mat) * (S_mat * x₂ * S_mat) *
          (S_mat * x₃ * S_mat) * (S_mat * x₄ * S_mat)).trace := by
      rw [← hS2]; simpa only [Matrix.mul_assoc] using trace_inv_quad S_mat x₁ x₂ x₃ x₄
    rw [show (P.mat⁻¹ * (u * P.mat⁻¹ * v * P.mat⁻¹ * v) * P.mat⁻¹ * u).trace = (A * B * B * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht u v v u,
      show (P.mat⁻¹ * (v * P.mat⁻¹ * u * P.mat⁻¹ * v) * P.mat⁻¹ * u).trace = (B * A * B * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht v u v u,
      show (P.mat⁻¹ * (v * P.mat⁻¹ * v * P.mat⁻¹ * u) * P.mat⁻¹ * u).trace = (B * B * A * A).trace
        from by simpa only [Matrix.mul_assoc, A, B] using ht v v u u]; ring
  have hcA : (B * A * A * B).trace = (B * B * A * A).trace := by
    calc (B * A * A * B).trace = (B * (B * A * A)).trace := Matrix.trace_mul_comm _ _
      _ = (B * B * A * A).trace := by simp only [Matrix.mul_assoc]
  have hcB : (A * B * A * B).trace = (B * A * B * A).trace := by
    calc (A * B * A * B).trace = ((A * B * A) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * A * B * A).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [htr_lhs, hcA, hcB]; ring

/-- Every curvature numerator `⟪R(U, V) V, U⟫_P` on `ComplexHadamard n` is nonpositive. -/
theorem inner_curvatureTensor_complexHadamard_nonpos (P : ComplexHadamard n)
    (U V : TangentSpace J P) : inner ℝ ((CovariantDerivative.leviCivitaConnection J
      (ComplexHadamard n)).curvatureTensor P U V V) U ≤ 0 := by
  rw [inner_curvatureTensor_complexHadamard_eq, ← HermMatrix.frobNorm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- **Nonpositive sectional curvature (`K ≤ 0`) of `ComplexHadamard n`.** -/
theorem sectionalCurvature_complexHadamard_nonpos (P : ComplexHadamard n)
    (U V : TangentSpace J P) (hUV : LinearIndependent ℝ ![U, V]) :
    (CovariantDerivative.leviCivitaConnection J (ComplexHadamard n)).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J
        (M := ComplexHadamard n)) P U V ≤ 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply]
  exact div_nonpos_of_nonpos_of_nonneg (inner_curvatureTensor_complexHadamard_nonpos P U V)
    (Matrix.posDef_gram_of_linearIndependent hUV).det_pos.le

end ConnectionAndCurvature

/-! ### 4. Geodesic ODE, Completeness, Exponential Map, Logarithm & Distance -/

section GeodesicsAndDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, HermMatrix n)

private lemma isHermitian_invSqrt (P : ComplexHadamard n) : (P.mat ^ (-(1 / 2 : ℝ))).IsHermitian :=
  isHermitian_rpow P.posDef (-(1 / 2 : ℝ))

private lemma isHermitian_sqrt (P : ComplexHadamard n) : (P.mat ^ (1 / 2 : ℝ)).IsHermitian :=
  isHermitian_rpow P.posDef (1 / 2 : ℝ)

private lemma isUnit_sqrt (P : ComplexHadamard n) : IsUnit (P.mat ^ (1 / 2 : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  exact (isStrictlyPositive_iff_posDef.mp
    (P.posDef.isStrictlyPositive.rpow P.mat (1 / 2 : ℝ))).isUnit

private lemma isUnit_invSqrt (P : ComplexHadamard n) : IsUnit (P.mat ^ (-(1 / 2 : ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  exact (isStrictlyPositive_iff_posDef.mp
    (P.posDef.isStrictlyPositive.rpow P.mat (-(1 / 2 : ℝ)))).isUnit

private lemma isHermitian_conj_invSqrt (P : ComplexHadamard n) (V : TangentSpace J P) :
    (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
      P.mat ^ (-(1 / 2 : ℝ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_invSqrt P).eq, (tangentSpaceCastModel J P V).isHerm.eq, Matrix.mul_assoc]

private lemma isHermitian_exp_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (t • H)).IsHermitian := by
  have htH : (t • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  exact htH.exp

private lemma posDef_sqrt_conj_exp {P : ComplexHadamard n} (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    (P.mat ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) * P.mat ^ (1 / 2 : ℝ)).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  have htH : (t • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  simpa only [(isHermitian_sqrt P).eq] using
    htH.posDef_exp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (isUnit_sqrt P))

private lemma isHermitian_sqrt_conj_exp {P : ComplexHadamard n} (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    (P.mat ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) * P.mat ^ (1 / 2 : ℝ)).IsHermitian :=
  (posDef_sqrt_conj_exp (P := P) H hH t).1

/-- **Global affine-invariant geodesic** starting at `P : ComplexHadamard n` with velocity `V`:
`γ(t) = P^(1/2) * exp (t • (P^(-1/2) V P^(-1/2))) * P^(1/2)`. -/
def hermPosDefGeodesic (P : ComplexHadamard n) (V : TangentSpace J P) (t : ℝ) :
    ComplexHadamard n :=
  let Q := P.mat ^ (1 / 2 : ℝ)
  let H := P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ))
  ComplexHadamard.mk
    ⟨Q * NormedSpace.exp (t • H) * Q, isHermitian_sqrt_conj_exp H (isHermitian_conj_invSqrt P V) t⟩
    (posDef_sqrt_conj_exp H (isHermitian_conj_invSqrt P V) t)

/-- Unfolding formula for `hermPosDefGeodesic`. -/
theorem hermPosDefGeodesic_def (P : ComplexHadamard n) (V : TangentSpace J P) (t : ℝ) :
    hermPosDefGeodesic P V t =
      ComplexHadamard.mk
        ⟨P.mat ^ (1 / 2 : ℝ) * NormedSpace.exp (t • (P.mat ^ (-(1 / 2 : ℝ)) *
          (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ)))) * P.mat ^ (1 / 2 : ℝ),
          (by
            open scoped Matrix.Norms.L2Operator in
            have hS := isHermitian_iff_isSelfAdjoint.mpr
              (P.posDef.isStrictlyPositive.rpow P.mat (-(1 / 2 : ℝ))).isSelfAdjoint
            have hQ := isHermitian_iff_isSelfAdjoint.mpr
              (P.posDef.isStrictlyPositive.rpow P.mat (1 / 2 : ℝ)).isSelfAdjoint
            have hH : (t • (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
                P.mat ^ (-(1 / 2 : ℝ)))).IsHermitian := by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
                Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq,
                (tangentSpaceCastModel J P V).isHerm.eq, Matrix.mul_assoc]
            rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ.eq,
              hH.exp.eq]; simp only [Matrix.mul_assoc])⟩
        (by
          open scoped Matrix.Norms.L2Operator in
          have hS := isHermitian_iff_isSelfAdjoint.mpr
            (P.posDef.isStrictlyPositive.rpow P.mat (-(1 / 2 : ℝ))).isSelfAdjoint
          have hH : (t • (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
              P.mat ^ (-(1 / 2 : ℝ)))).IsHermitian := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq,
              (tangentSpaceCastModel J P V).isHerm.eq, Matrix.mul_assoc]
          have hQ := isHermitian_iff_isSelfAdjoint.mpr
            (P.posDef.isStrictlyPositive.rpow P.mat (1 / 2 : ℝ)).isSelfAdjoint
          have hQu := (isStrictlyPositive_iff_posDef.mp
            (P.posDef.isStrictlyPositive.rpow P.mat (1 / 2 : ℝ))).isUnit
          simpa only [hQ.eq] using hH.posDef_exp.conjTranspose_mul_mul_same
            (Matrix.mulVec_injective_of_isUnit hQu)) := by
  rw [hermPosDefGeodesic]

/-- Underlying matrix formula for `hermPosDefGeodesic`. -/
@[simp] theorem hermPosDefGeodesic_mat (P : ComplexHadamard n) (V : TangentSpace J P)
    (t : ℝ) :
    (hermPosDefGeodesic P V t).mat = P.mat ^ (1 / 2 : ℝ) *
      NormedSpace.exp (t • (P.mat ^ (-(1 / 2 : ℝ)) *
        (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ)))) * P.mat ^ (1 / 2 : ℝ) := by
  rw [hermPosDefGeodesic_def, ComplexHadamard.mat_mk]

/-- At `t = 0`, `hermPosDefGeodesic P V 0 = P`. -/
@[simp] theorem hermPosDefGeodesic_zero (P : ComplexHadamard n) (V : TangentSpace J P) :
    hermPosDefGeodesic P V 0 = P := by
  ext : 1; rw [hermPosDefGeodesic_mat, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    rpow_half_mul_rpow_half P.posDef]

private lemma isHermitian_sqrt_conj_exp_mul (P : ComplexHadamard n) (V : TangentSpace J P)
    (k : ℕ) (t : ℝ) :
    let Q := P.mat ^ (1 / 2 : ℝ)
    let H := P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ))
    (Q * (NormedSpace.exp (t • H) * H ^ k) * Q).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in intro Q H
  have hc : Commute (NormedSpace.exp (t • H)) (H ^ k) :=
    ((Commute.refl H).smul_left t).exp_left.pow_right k
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_sqrt P).eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
    (isHermitian_exp_smul (isHermitian_conj_invSqrt P V) t).eq,
    (isHermitian_conj_invSqrt P V).eq, ← hc.eq]; simp only [Matrix.mul_assoc, Q]

private lemma hermPosDefGeodesic_calculus (P : ComplexHadamard n) (V : TangentSpace J P) :
    let Q := P.mat ^ (1 / 2 : ℝ)
    let H := P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ))
    let γ₁ : ℝ → HermMatrix n := fun t ↦ ⟨Q * (NormedSpace.exp (t • H) * H) * Q, by
      simpa only [pow_one] using isHermitian_sqrt_conj_exp_mul P V 1 t⟩
    let γ₂ : ℝ → HermMatrix n := fun t ↦ ⟨Q * (NormedSpace.exp (t • H) * H ^ 2) * Q,
      isHermitian_sqrt_conj_exp_mul P V 2 t⟩
    ContDiff ℝ ∞ (fun t ↦ (hermPosDefGeodesic P V t).herm) ∧
      (∀ t, HasDerivAt (fun s ↦ (hermPosDefGeodesic P V s).herm) (γ₁ t) t) ∧
      (∀ t, HasDerivAt γ₁ (γ₂ t) t) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  intro Q H γ₁ γ₂
  have hh : (fun t ↦ (hermPosDefGeodesic P V t).herm) =
      fun t ↦ matToHerm (Q * NormedSpace.exp (t • H) * Q) := funext fun t ↦ by
    rw [show (hermPosDefGeodesic P V t).herm = ⟨(hermPosDefGeodesic P V t).mat,
      (hermPosDefGeodesic P V t).isHermitian⟩ from HermMatrix.ext (ComplexHadamard.val_herm _),
      ← matToHerm_of_isHermitian (hermPosDefGeodesic P V t).isHermitian, hermPosDefGeodesic_mat]
  refine ⟨by rw [hh]; exact (matToHerm (n := n)).contDiff.comp ((contDiff_const.mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const))).mul
        contDiff_const), fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hh]; exact ((matToHerm (n := n)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_exp_smul_const H t).const_mul Q).mul_const Q)).congr_deriv <| by
        ext i j; exact congrArg (fun M : HermMatrix n ↦ M.val i j) (matToHerm_of_isHermitian
          (by simpa only [pow_one] using isHermitian_sqrt_conj_exp_mul P V 1 t))
  · rw [show γ₁ = fun s ↦ matToHerm (Q * (NormedSpace.exp (s • H) * H) * Q) from funext fun s ↦
      (matToHerm_of_isHermitian
        (by simpa only [pow_one] using isHermitian_sqrt_conj_exp_mul P V 1 s)).symm]
    exact ((matToHerm (n := n)).hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_exp_smul_const H t).mul_const H).const_mul Q).mul_const Q)).congr_deriv <| by
        ext i j
        change (matToHerm (Q * ((NormedSpace.exp (t • H) * H) * H) * Q)).val i j = _
        rw [show Q * ((NormedSpace.exp (t • H) * H) * H) * Q =
            Q * (NormedSpace.exp (t • H) * H ^ 2) * Q by simp only [Matrix.mul_assoc, sq],
          matToHerm_of_isHermitian (isHermitian_sqrt_conj_exp_mul P V 2 t)]

/-- The curve `hermPosDefGeodesic P V` is `C^∞` into `ComplexHadamard n`. -/
theorem contMDiff_hermPosDefGeodesic (P : ComplexHadamard n) (V : TangentSpace J P) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (hermPosDefGeodesic P V) := WithMetric.contMDiff_toWithMetric.comp
  ((TauCeti.ContMDiff.subtypeVal_comp_iff (hermPosDefCone n) _).mp
    ((hermPosDefGeodesic_calculus P V).1.contMDiff.congr fun t ↦
      (ComplexHadamard.herm_def (hermPosDefGeodesic P V t)).symm))

/-- **Geodesic ODE on `ComplexHadamard n`**: `γ''(t) - γ'(t) γ(t)⁻¹ γ'(t) = 0`. -/
theorem hermPosDefGeodesic_ode (P : ComplexHadamard n) (V : TangentSpace J P) (t : ℝ) :
    (deriv (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm)) t).val -
      (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm) t).val * (hermPosDefGeodesic P V t).mat⁻¹ *
        (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm) t).val = 0 := by
  let Q := P.mat ^ (1 / 2 : ℝ); let S := P.mat ^ (-(1 / 2 : ℝ))
  let H := S * (tangentSpaceCastModel J P V).val * S
  obtain ⟨_, hder1, hder2⟩ := hermPosDefGeodesic_calculus P V
  have hd1 : deriv (fun s ↦ (hermPosDefGeodesic P V s).herm) = fun s ↦
      ⟨Q * (NormedSpace.exp (s • H) * H) * Q,
        by simpa only [pow_one] using isHermitian_sqrt_conj_exp_mul P V 1 s⟩ :=
    funext fun s ↦ (hder1 s).deriv
  have hinv : (hermPosDefGeodesic P V t).mat⁻¹ = S * NormedSpace.exp (-(t • H)) * S :=
    Matrix.inv_eq_right_inv <| by
      rw [hermPosDefGeodesic_mat]
      change (Q * NormedSpace.exp (t • H) * Q) * (S * NormedSpace.exp (-(t • H)) * S) = 1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q S, rpow_half_mul_invSqrt P.posDef,
        Matrix.one_mul, ← Matrix.mul_assoc (NormedSpace.exp (t • H)), exp_smul_mul_neg H t,
        Matrix.one_mul, rpow_half_mul_invSqrt P.posDef]
  rw [show (deriv (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm)) t).val =
      Q * (NormedSpace.exp (t • H) * H ^ 2) * Q by rw [hd1, (hder2 t).deriv],
    show (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm) t).val =
      Q * (NormedSpace.exp (t • H) * H) * Q by rw [hd1], hinv]
  have hprod : (Q * (NormedSpace.exp (t • H) * H) * Q) * (S * NormedSpace.exp (-(t • H)) * S) *
      (Q * (NormedSpace.exp (t • H) * H) * Q) = Q * (NormedSpace.exp (t • H) * H ^ 2) * Q := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q S, rpow_half_mul_invSqrt P.posDef,
      Matrix.one_mul, ← Matrix.mul_assoc S Q, rpow_neg_half_mul_sqrt P.posDef, Matrix.one_mul,
      ← Matrix.mul_assoc (NormedSpace.exp (-(t • H))), exp_neg_mul_smul H t, Matrix.one_mul,
      ← Matrix.mul_assoc H H Q, ← sq]
  rw [hprod, sub_self]

/-- `hermPosDefGeodesic P V` is an all-time geodesic with initial data `(P, V)`. -/
theorem isGeodesicCurveOnFrom_hermPosDefGeodesic (P : ComplexHadamard n) (V : TangentSpace J P) :
    IsGeodesicCurveOnFrom J (hermPosDefGeodesic P V) Set.univ P V := by
  have hchart_eq : ∀ r : ℝ, extChartAt J (hermPosDefGeodesic P V r) ∘ hermPosDefGeodesic P V =
      fun s ↦ (hermPosDefGeodesic P V s).herm := fun r ↦ funext fun s ↦ by
    rw [Function.comp_apply, WithMetric.extChartAt_apply, ComplexHadamard.herm_def]; rfl
  refine ⟨?_, Set.mem_univ 0, ?_⟩
  · rw [isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    refine ⟨(contMDiff_hermPosDefGeodesic P V).contMDiffOn.of_le (by simp), fun r _ ↦ ?_⟩
    rw [hchart_eq r, derivWithin_univ, derivWithin_univ,
      christoffelMap_complexHadamard (Module.finBasis ℝ (HermMatrix n)) (hermPosDefGeodesic P V r)
        (deriv (fun s ↦ (hermPosDefGeodesic P V s).herm) r) _]
    ext i j
    have hode := congrArg (fun M : Matrix n n ℂ ↦ M i j) (hermPosDefGeodesic_ode P V r)
    simp only [HermMatrix.val_add, HermMatrix.val_smul, HermMatrix.val_zero, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Matrix.zero_apply] at hode ⊢
    rw [sub_eq_zero.mp hode]; push_cast; ring
  · have hv : curveVelocityWithin J (hermPosDefGeodesic P V) Set.univ 0 = V := by
      have hc := derivWithin_extChartAt_comp_curve (I := J) ((contMDiff_hermPosDefGeodesic P V 0
        ).mdifferentiableAt (by simp)).mdifferentiableWithinAt uniqueDiffWithinAt_univ
      rw [derivWithin_univ, hchart_eq 0, ((hermPosDefGeodesic_calculus P V).2.1 0).deriv] at hc
      rw [← hc]; apply (tangentSpaceCastModel J P).injective; ext i j
      let Q := P.mat ^ (1 / 2 : ℝ)
      let H := P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val * P.mat ^ (-(1 / 2 : ℝ))
      change (Q * (NormedSpace.exp (0 • H) * H) * Q) i j = (tangentSpaceCastModel J P V).val i j
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      exact congrArg (fun M : Matrix n n ℂ ↦ M i j) (rpow_half_conj_invSqrt_cancel P.posDef _)
    apply TotalSpace.ext <;> [simp; exact heq_of_eq hv]

/-- Every `hermPosDefGeodesic P V` is an all-time geodesic on `ComplexHadamard n`. -/
theorem isGeodesicCurve_complexHadamard (P : ComplexHadamard n)
    (V : TangentSpace J P) :
    IsGeodesicCurve J (hermPosDefGeodesic P V) :=
  (isGeodesicCurveOn_univ (I := J)).1
    (isGeodesicCurveOnFrom_hermPosDefGeodesic P V).isGeodesicCurveOn

/-- Every geodesic in `ComplexHadamard n` is defined for all `t : ℝ`. -/
@[simp] theorem geodesicInterval_complexHadamard_eq_univ (P : ComplexHadamard n)
    (V : TangentSpace J P) : geodesicInterval J (ComplexHadamard n) P V = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_; let a := -(|t| + 1); let b := |t| + 1
  exact (mem_geodesicInterval_iff (I := J) (M := ComplexHadamard n)).2
    ⟨hermPosDefGeodesic P V, a, b,
      (isGeodesicCurveOnFrom_hermPosDefGeodesic P V).mono (uniqueDiffOn_Ioo a b) (Set.subset_univ _)
        ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩,
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩

/-- **Geodesic completeness**: exponential map domain of `ComplexHadamard n` is all of
`T_P M`. -/
@[simp] theorem expDomain_complexHadamard_eq_univ (P : ComplexHadamard n) :
    expDomain J (ComplexHadamard n) P = Set.univ :=
  Set.eq_univ_of_forall fun V ↦ mem_expDomain_iff.2 <| by
    rw [geodesicInterval_complexHadamard_eq_univ P V]; exact Set.mem_univ 1

/-- Closed-form formula for the Riemannian exponential map of `ComplexHadamard n`:
`exp_P(V) = P^(1/2) * exp (P^(-1/2) V P^(-1/2)) * P^(1/2)`. -/
@[simp] theorem riemannianExp_complexHadamard_eq (P : ComplexHadamard n)
    (V : TangentSpace J P) :
    (riemannianExp J (ComplexHadamard n) P V).mat = P.mat ^ (1 / 2 : ℝ) *
      NormedSpace.exp (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
        P.mat ^ (-(1 / 2 : ℝ))) * P.mat ^ (1 / 2 : ℝ) := by
  rw [riemannianExp_def,
    (isGeodesicCurveOnFrom_hermPosDefGeodesic P V).eq_maximalGeodesic_of_univ 1,
    hermPosDefGeodesic_mat, one_smul]

/-- Closed metric balls in `ComplexHadamard n` are compact by geodesic completeness. -/
instance instProperSpaceComplexHadamard : ProperSpace (ComplexHadamard n) :=
  properSpace_of_expDomain_eq_univ
    (expDomain_complexHadamard_eq_univ (1 : ComplexHadamard n))

/-- `ComplexHadamard n` is a complete metric space (as a proper metric space). -/
instance instCompleteSpaceComplexHadamard : CompleteSpace (ComplexHadamard n) :=
  complete_of_proper

/-- `ComplexHadamard n` with the affine-invariant trace metric is a Hadamard manifold. -/
instance instIsHadamardManifoldComplexHadamard :
    Manifold.IsHadamardManifold 𝓘(ℝ, HermMatrix n) (ComplexHadamard n) where
  nonpos_sectionalCurvature := inner_curvatureTensor_complexHadamard_nonpos

/-- Closed-form formula for the Riemannian logarithm on `ComplexHadamard n`:
`log_P(Q) = P^(1/2) * cfc Real.log (P^(-1/2) Q P^(-1/2)) * P^(1/2)`. -/
@[simp] theorem hadamardLog_complexHadamard_eq (P Q : ComplexHadamard n) :
    (tangentSpaceCastModel J P (hadamardLog J P Q)).val =
      P.mat ^ (1 / 2 : ℝ) *
        cfc Real.log (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) *
        P.mat ^ (1 / 2 : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let S := P.mat ^ (-(1 / 2 : ℝ))
  let Q₀ := P.mat ^ (1 / 2 : ℝ)
  let H := cfc Real.log (S * Q.mat * S)
  have hconj_pd : (S * Q.mat * S).PosDef := by
    simpa only [(isHermitian_invSqrt P).eq] using
      Q.posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (isUnit_invSqrt P))
  have hH_herm : H.IsHermitian := cfc_predicate Real.log _
  have hV_herm : (Q₀ * H * Q₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_sqrt P).eq, hH_herm.eq, Matrix.mul_assoc]
  let V : TangentSpace J P := (tangentSpaceCastModel J P).symm ⟨Q₀ * H * Q₀, hV_herm⟩
  have hexp : riemannianExp J (ComplexHadamard n) P V = Q := by
    ext : 1; rw [riemannianExp_complexHadamard_eq]
    change Q₀ * NormedSpace.exp (S * (Q₀ * H * Q₀) * S) * Q₀ = Q.mat
    rw [rpow_neg_half_conj_sqrt_cancel P.posDef H, hconj_pd.exp_cfc_log]
    exact rpow_half_conj_invSqrt_cancel P.posDef Q.mat
  have hlog := hadamardLog_riemannianExp J P V; rw [hexp] at hlog; rw [hlog]; simp [V, Q₀, H, S]

/-- **Exact affine-invariant log-Frobenius distance** on `ComplexHadamard n`:
`dist P Q = HermMatrix.frobNorm (cfc Real.log (P^(-1/2) Q P^(-1/2)))`. -/
theorem dist_complexHadamard_eq (P Q : ComplexHadamard n) :
    dist P Q = HermMatrix.frobNorm
        (cfc Real.log (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ)))) := by
  let H := cfc Real.log (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ)))
  have hH : H.IsHermitian := cfc_predicate Real.log _
  have hsq : ‖hadamardLog J P Q‖ ^ 2 = HermMatrix.frobNormSq H := by
    rw [← real_inner_self_eq_norm_sq, inner_complexHadamard, hadamardLog_complexHadamard_eq]
    have hV_herm : (P.mat ^ (1 / 2 : ℝ) * H * P.mat ^ (1 / 2 : ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_sqrt P).eq, hH.eq, Matrix.mul_assoc]
    change Complex.re ((P.mat⁻¹ * (P.mat ^ (1 / 2 : ℝ) * H * P.mat ^ (1 / 2 : ℝ)) *
      P.mat⁻¹ * (P.mat ^ (1 / 2 : ℝ) * H * P.mat ^ (1 / 2 : ℝ))).trace) = HermMatrix.frobNormSq H
    rw [hermTraceMetricForm_self_eq_frobNormSq P.posDef ⟨_, hV_herm⟩,
      rpow_neg_half_conj_sqrt_cancel P.posDef H]
  rw [norm_hadamardLog J P Q, ← HermMatrix.frobNorm_sq] at hsq
  have heq := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (HermMatrix.frobNorm_nonneg H)] at heq

end GeodesicsAndDistance

/-! ### 5. Conjugation Isometries and Parallel Transport along Hadamard Geodesics -/

section IsometriesAndParallelTransport

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, HermMatrix n)

private lemma posDef_conj_gl (g : GL n ℂ) (P : ComplexHadamard n) :
    ((g : Matrix n n ℂ) * P.mat * (g : Matrix n n ℂ)ᴴ).PosDef :=
  P.posDef.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit g.isUnit)

/-- Congruence action of `GL n ℂ` on `ComplexHadamard n`: `P ↦ g * P * gᴴ`. -/
def hermConj (g : GL n ℂ) (P : ComplexHadamard n) : ComplexHadamard n :=
  ComplexHadamard.mk ⟨(g : Matrix n n ℂ) * P.mat * (g : Matrix n n ℂ)ᴴ, (posDef_conj_gl g P).1⟩
    (posDef_conj_gl g P)

/-- Unfolding formula for `hermConj`. -/
theorem hermConj_def (g : GL n ℂ) (P : ComplexHadamard n) :
    hermConj g P = ComplexHadamard.mk ⟨(g : Matrix n n ℂ) * P.mat * (g : Matrix n n ℂ)ᴴ,
      (P.posDef.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit g.isUnit)).1⟩
      (P.posDef.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit g.isUnit)) := by
  rw [hermConj]

/-- Underlying matrix formula for `hermConj`. -/
@[simp] theorem mat_hermConj (g : GL n ℂ) (P : ComplexHadamard n) :
    (hermConj g P).mat = (g : Matrix n n ℂ) * P.mat * (g : Matrix n n ℂ)ᴴ := by
  rw [hermConj_def, ComplexHadamard.mat_mk]

/-- Congruence by `1 : GL n ℂ` is the identity on `ComplexHadamard n`. -/
@[simp] theorem hermConj_one (P : ComplexHadamard n) : hermConj (1 : GL n ℂ) P = P := by
  ext : 1; simp

/-- Multiplicativity of the congruence action `hermConj`. -/
@[simp] theorem hermConj_mul (g h : GL n ℂ) (P : ComplexHadamard n) :
    hermConj (g * h) P = hermConj g (hermConj h P) := by
  ext : 1; simp [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Left-cancellation for `hermConj`. -/
@[simp] theorem hermConj_inv_hermConj (g : GL n ℂ) (P : ComplexHadamard n) :
    hermConj g⁻¹ (hermConj g P) = P := by rw [← hermConj_mul, inv_mul_cancel, hermConj_one]

/-- Right-cancellation for `hermConj`. -/
@[simp] theorem hermConj_hermConj_inv (g : GL n ℂ) (P : ComplexHadamard n) :
    hermConj g (hermConj g⁻¹ P) = P := by rw [← hermConj_mul, mul_inv_cancel, hermConj_one]

private def hermConjCLM (g : GL n ℂ) : HermMatrix n →L[ℝ] HermMatrix n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨(g : Matrix n n ℂ) * A.val * (g : Matrix n n ℂ)ᴴ, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, A.isHerm.eq, Matrix.mul_assoc]⟩
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun (_ : ℝ) _ ↦ by ext i j; simp [Complex.real_smul] }

private lemma herm_hermConj (g : GL n ℂ) (P : ComplexHadamard n) :
    (hermConj g P).herm = hermConjCLM g P.herm :=
  HermMatrix.ext (by simp [mat_hermConj, hermConjCLM, ComplexHadamard.val_herm])

/-- Congruence by `g : GL n ℂ` is `C^∞` on `ComplexHadamard n`. -/
theorem contMDiff_hermConj (g : GL n ℂ) : ContMDiff J J ∞ (hermConj g) := by
  have hsub : ContMDiff J J ∞ (fun P : ComplexHadamard n ↦ (hermConj g P).ofWithMetric) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (hermPosDefCone n) _).mp
      (((hermConjCLM g).contDiff.contMDiff.comp (contMDiff_herm.of_le le_top)).congr fun P ↦ by
        dsimp only [Function.comp_apply]
        rw [← ComplexHadamard.herm_def (hermConj g P), herm_hermConj])
  exact (WithMetric.contMDiff_toWithMetric.comp hsub).congr fun P ↦ by simp [Function.comp_apply]

/-- Congruence by `g : GL n ℂ` as a smooth diffeomorphism of `ComplexHadamard n`. -/
@[expose] def hermConjEquiv (g : GL n ℂ) : ComplexHadamard n ≃ₘ^∞⟮J, J⟯ ComplexHadamard n where
  toFun := hermConj g; invFun := hermConj g⁻¹
  left_inv := hermConj_inv_hermConj g; right_inv := hermConj_hermConj_inv g
  contMDiff_toFun := contMDiff_hermConj g; contMDiff_invFun := contMDiff_hermConj g⁻¹

/-- Underlying map of `hermConjEquiv g` is `hermConj g`. -/
@[simp] theorem coe_hermConjEquiv (g : GL n ℂ) :
    (hermConjEquiv g : ComplexHadamard n → ComplexHadamard n) = hermConj g := by
  rw [hermConjEquiv]; rfl

/-- Underlying map of `(hermConjEquiv g).symm` is `hermConj g⁻¹`. -/
@[simp] theorem coe_hermConjEquiv_symm (g : GL n ℂ) :
    ((hermConjEquiv g).symm : ComplexHadamard n → ComplexHadamard n) = hermConj g⁻¹ := by
  rw [hermConjEquiv]; rfl

/-- Differential of `hermConj g` in the model coordinates `HermMatrix n`. -/
@[simp] theorem mfderiv_hermConj (g : GL n ℂ) (P : ComplexHadamard n) (V : TangentSpace J P) :
    (tangentSpaceCastModel J (hermConj g P) (mfderiv J J (hermConj g) P V)).val =
      (g : Matrix n n ℂ) * (tangentSpaceCastModel J P V).val * (g : Matrix n n ℂ)ᴴ := by
  have heq : (ComplexHadamard.herm : ComplexHadamard n → HermMatrix n) ∘ hermConj g =
      (hermConjCLM g) ∘ ComplexHadamard.herm := funext (herm_hermConj g)
  have h1 : mvfderiv J (ComplexHadamard.herm ∘ hermConj g) P V =
      tangentSpaceCastModel J (hermConj g P) (mfderiv J J (hermConj g) P V) := by
    rw [mvfderiv_comp P ((contMDiff_herm (n := n) (hermConj g P)).mdifferentiableAt (by simp))
      ((contMDiff_hermConj g P).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    change NormedSpace.fromTangentSpace (hermConj g P).herm
      (mfderiv J J ComplexHadamard.herm (hermConj g P) (mfderiv J J (hermConj g) P V)) = _
    rw [mfderiv_herm (hermConj g P)]; simp
  have h2 : mvfderiv J ((hermConjCLM g) ∘ ComplexHadamard.herm) P V =
      hermConjCLM g (tangentSpaceCastModel J P V) := by
    rw [mvfderiv_comp P (hermConjCLM g).differentiableAt.mdifferentiableAt
      ((contMDiff_herm (n := n) P).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (hermConjCLM g) P.herm (NormedSpace.fromTangentSpace P.herm
      (mfderiv J J ComplexHadamard.herm P V)) = _
    rw [mfderiv_herm P, (hermConjCLM g).fderiv]; simp
  exact congrArg HermMatrix.val
    (h1.symm.trans ((congrArg (fun f ↦ mvfderiv J f P V) heq).trans h2))

private lemma gl_conj_inv (g : GL n ℂ) {P : Matrix n n ℂ} (hP : P.PosDef) :
    ((g : Matrix n n ℂ) * P * (g : Matrix n n ℂ)ᴴ)⁻¹ =
      ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ * P⁻¹ * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
  let G : Matrix n n ℂ := g; let Ginv : Matrix n n ℂ := (g⁻¹ : GL n ℂ)
  have hGG : Ginv * G = 1 := by simp only [G, Ginv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGG' : G * Ginv = 1 := by simp only [G, Ginv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hG' : Gᴴ * Ginvᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hGG, Matrix.conjTranspose_one]
  refine Matrix.inv_eq_right_inv ?_
  calc (G * P * Gᴴ) * (Ginvᴴ * P⁻¹ * Ginv)
      = G * P * (Gᴴ * Ginvᴴ) * P⁻¹ * Ginv := by simp only [Matrix.mul_assoc]
    _ = G * (P * P⁻¹) * Ginv := by rw [hG', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv P (det_ne_zero_of_posDef hP).isUnit, Matrix.mul_one,
      hGG']

private lemma inner_mfderiv_hermConj (g : GL n ℂ) (P : ComplexHadamard n)
    (U V : TangentSpace J P) :
    inner ℝ (mfderiv J J (hermConj g) P U) (mfderiv J J (hermConj g) P V) = inner ℝ U V := by
  rw [inner_complexHadamard, inner_complexHadamard, mfderiv_hermConj, mfderiv_hermConj,
    mat_hermConj, gl_conj_inv g P.posDef]
  let G : Matrix n n ℂ := g; let Ginv : Matrix n n ℂ := (g⁻¹ : GL n ℂ)
  let u := (tangentSpaceCastModel J P U).val; let v := (tangentSpaceCastModel J P V).val
  have hGG : Ginv * G = 1 := by simp only [G, Ginv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hG' : Gᴴ * Ginvᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hGG, Matrix.conjTranspose_one]
  refine congrArg Complex.re <| by
    calc ((Ginvᴴ * P.mat⁻¹ * Ginv) * (G * u * Gᴴ) *
          (Ginvᴴ * P.mat⁻¹ * Ginv) * (G * v * Gᴴ)).trace
        = (Ginvᴴ * (P.mat⁻¹ * (Ginv * G) * u * (Gᴴ * Ginvᴴ) * P.mat⁻¹ *
            (Ginv * G) * v * Gᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P.mat⁻¹ * u * P.mat⁻¹ * v) * Gᴴ * Ginvᴴ).trace := by
          rw [hGG, hG']; simp only [Matrix.mul_one, Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm Ginvᴴ]; simp only [Matrix.mul_assoc]
      _ = (P.mat⁻¹ * u * P.mat⁻¹ * v).trace := by
        rw [Matrix.mul_assoc _ Gᴴ Ginvᴴ, hG', Matrix.mul_one]

/-- Congruence by `g : GL n ℂ` as a smooth `TauCeti.RiemannianIsometry` of
`ComplexHadamard n`. -/
@[expose] def hermConjRiemannianIsometry (g : GL n ℂ) :
    TauCeti.RiemannianIsometry J J (ComplexHadamard n) (ComplexHadamard n) where
  toDiffeomorph := hermConjEquiv g
  inner_mfderiv' P U V := by rw [coe_hermConjEquiv]; exact inner_mfderiv_hermConj g P U V

/-- Underlying map of `hermConjRiemannianIsometry g` is `hermConj g`. -/
@[simp] theorem coe_hermConjRiemannianIsometry (g : GL n ℂ) :
    (hermConjRiemannianIsometry g : ComplexHadamard n → ComplexHadamard n) = hermConj g := by
  rw [hermConjRiemannianIsometry]; exact coe_hermConjEquiv g

/-- Congruence by `g : GL n ℂ` is a metric `Isometry` of `ComplexHadamard n`. -/
theorem isometry_hermConj (g : GL n ℂ) : Isometry (hermConj g) := by
  simpa only [coe_hermConjRiemannianIsometry] using
    IsometryClass.isometry (hermConjRiemannianIsometry g)

/-- **Affine invariance of the trace metric distance**:
`dist (g P gᴴ) (g Q gᴴ) = dist P Q` for every `g : GL n ℂ`. -/
@[simp] theorem dist_hermConj (g : GL n ℂ) (P Q : ComplexHadamard n) :
    dist (hermConj g P) (hermConj g Q) = dist P Q :=
  (isometry_hermConj g).dist_eq P Q

private lemma tangentSpaceCastModel_tangentSpaceCast {P Q : ComplexHadamard n} (h : P = Q)
    (X : TangentSpace J P) :
    tangentSpaceCastModel J Q (tangentSpaceCast J P Q X) = tangentSpaceCastModel J P X := by
  subst h; rfl

private lemma isHermitian_parallelSectionMat (P Q : ComplexHadamard n) (X : HermMatrix n) (t : ℝ) :
    let R := P.mat ^ (1 / 2 : ℝ); let S := P.mat ^ (-(1 / 2 : ℝ))
    let E := NormedSpace.exp ((t / 2 : ℝ) • cfc Real.log (S * Q.mat * S))
    (R * E * S * X.val * S * E * R).IsHermitian := by
  intro R S E
  have hE : E.IsHermitian := isHermitian_exp_smul (cfc_predicate Real.log _) (t / 2)
  rw [Matrix.IsHermitian]; simp only [Matrix.conjTranspose_mul, (isHermitian_sqrt P).eq, hE.eq,
    (isHermitian_invSqrt P).eq, X.isHerm.eq, Matrix.mul_assoc, R, S]

/-- **Closed-form parallel transport section along Hadamard geodesics** on `ComplexHadamard n`:
along `γ(t) = exp_P(t • log_P(Q))`, parallel transport of `X ∈ T_P M` is given by
`W(t) = P^(1/2) * exp((t / 2) • H) * P^(-1/2) * X * P^(-1/2) * exp((t / 2) • H) * P^(1/2)`,
where `H = cfc Real.log (P^(-1/2) * Q * P^(-1/2))`. -/
theorem geodesicParallelSection_complexHadamard_eq (P Q : ComplexHadamard n)
    (hγ : IsGeodesicCurveOn J (fun t : ℝ ↦
      riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q)) (Icc 0 1))
    (X : TangentSpace J P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (tangentSpaceCastModel J _ (geodesicParallelSection hγ zero_le_one
      (tangentSpaceCast J P _ X) t)).val =
      P.mat ^ (1 / 2 : ℝ) *
        NormedSpace.exp ((t / 2 : ℝ) •
          cfc Real.log (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ)))) *
        P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P X).val * P.mat ^ (-(1 / 2 : ℝ)) *
        NormedSpace.exp ((t / 2 : ℝ) •
          cfc Real.log (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ)))) *
        P.mat ^ (1 / 2 : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let γ : ℝ → ComplexHadamard n :=
    fun s ↦ riemannianExp J (ComplexHadamard n) P (s • hadamardLog J P Q)
  let R := P.mat ^ (1 / 2 : ℝ); let S := P.mat ^ (-(1 / 2 : ℝ))
  let H := cfc Real.log (S * Q.mat * S); let X₀ := (tangentSpaceCastModel J P X).val
  let E : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp ((s / 2 : ℝ) • H)
  let W_herm : ℝ → HermMatrix n := fun s ↦
    ⟨R * E s * S * X₀ * S * E s * R,
      isHermitian_parallelSectionMat P Q ⟨X₀, (tangentSpaceCastModel J P X).isHerm⟩ s⟩
  let W : ∀ s, TangentSpace J (γ s) := fun s ↦ (tangentSpaceCastModel J (γ s)).symm (W_herm s)
  have hH_herm : H.IsHermitian := cfc_predicate Real.log _
  have hH_conj : S * (tangentSpaceCastModel J P (hadamardLog J P Q)).val * S = H := by
    rw [hadamardLog_complexHadamard_eq]; exact rpow_neg_half_conj_sqrt_cancel P.posDef H
  have hγ_geo : γ = hermPosDefGeodesic P (hadamardLog J P Q) := funext fun s ↦ by
    ext : 1; dsimp only [γ]; rw [riemannianExp_complexHadamard_eq, hermPosDefGeodesic_mat,
      map_smul, HermMatrix.val_smul, mul_smul_comm, smul_mul_assoc]
  have hγ_cont : Continuous γ :=
    hγ_geo ▸ (contMDiff_hermPosDefGeodesic P (hadamardLog J P Q)).continuous
  let H₂ : Matrix n n ℂ := (1 / 2 : ℝ) • H
  have hE_eq : E = fun s ↦ NormedSpace.exp (s • H₂) := funext fun s ↦ by
    dsimp only [E, H₂]; rw [smul_smul]; ring_nf
  let D_mat : ℝ → Matrix n n ℂ := fun s ↦
    (1 / 2 : ℝ) • (R * H * E s * S * X₀ * S * E s * R + R * E s * S * X₀ * S * E s * H * R)
  have hD_herm (s : ℝ) : (D_mat s).IsHermitian := by
    have hE : (E s).IsHermitian := isHermitian_exp_smul hH_herm (s / 2)
    have h1 : (R * H * E s * S * X₀ * S * E s * R)ᴴ = R * E s * S * X₀ * S * E s * H * R := by
      simp only [Matrix.conjTranspose_mul, (isHermitian_sqrt P).eq, hE.eq,
        (isHermitian_invSqrt P).eq, (tangentSpaceCastModel J P X).isHerm.eq, hH_herm.eq,
        Matrix.mul_assoc, R, S, X₀]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add, h1,
      show (R * E s * S * X₀ * S * E s * H * R)ᴴ = R * H * E s * S * X₀ * S * E s * R from by
        rw [← h1, Matrix.conjTranspose_conjTranspose], add_comm]
  have hW_deriv (s : ℝ) : HasDerivAt W_herm ⟨D_mat s, hD_herm s⟩ s := by
    have hE_deriv : HasDerivAt E ((1 / 2 : ℝ) • (E s * H)) s := by
      rw [hE_eq]; refine (hasDerivAt_exp_smul_const H₂ s).congr_deriv ?_
      dsimp only [H₂, E]; rw [smul_smul]; ring_nf; simp
    have hcomm : E s * H = H * E s := ((Commute.refl H).smul_left (s / 2)).exp_left
    have hraw : HasDerivAt (fun r ↦ R * E r * S * X₀ * S * E r * R) (D_mat s) s := by
      rw [show (fun r ↦ R * E r * S * X₀ * S * E r * R) =
          fun r ↦ (R * E r * (S * X₀ * S)) * (E r * R) from funext fun r ↦ by
            simp only [Matrix.mul_assoc]]
      refine (((hE_deriv.const_mul R).mul_const (S * X₀ * S)).mul
        (hE_deriv.mul_const R)).congr_deriv ?_
      dsimp only [D_mat]; simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc (E s) H, hcomm, Matrix.mul_assoc]
    have hW_comp : W_herm = matToHerm ∘ fun r ↦ R * E r * S * X₀ * S * E r * R :=
      funext fun r ↦ HermMatrix.ext <| by
        dsimp only [Function.comp_apply, W_herm]
        rw [matToHerm_of_isHermitian (isHermitian_parallelSectionMat P Q
          ⟨X₀, (tangentSpaceCastModel J P X).isHerm⟩ r)]
    rw [hW_comp, ← matToHerm_of_isHermitian (hD_herm s)]
    exact (matToHerm (n := n)).hasFDerivAt.comp_hasDerivAt s hraw
  have hev_sec (s : ℝ) : sectionCoord ℝ (F := HermMatrix n) γ W (γ s) =ᶠ[𝓝 s] W_herm := by
    filter_upwards [(hγ_cont.continuousAt (x := s)).eventually
      (eventually_continuousLinearMapAt_eq_tangentSpaceCastModel (γ s))] with r hr
    rw [sectionCoord_apply, hr (W r)]; exact (tangentSpaceCastModel J (γ r)).apply_symm_apply _
  have hW_coord : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := HermMatrix n) γ W (γ s)) (Icc 0 1) s :=
    fun s _ ↦ ((hW_deriv s).differentiableAt.congr_of_eventuallyEq
      (hev_sec s)).differentiableWithinAt
  have hW_par : ∀ s ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection J (ComplexHadamard n)) γ W (Icc 0 1) s = 0 := by
    intro s hs; rw [alongCurveWithin_apply, alongCurveInChartWithin_apply]
    have hchart_eq : extChartAt J (γ s) ∘ γ = fun r ↦ (γ r).herm := funext fun r ↦ by
      rw [Function.comp_apply, WithMetric.extChartAt_apply, ComplexHadamard.herm_def]; rfl
    have hderiv_sec : derivWithin (sectionCoord ℝ (F := HermMatrix n) γ W (γ s)) (Icc 0 1) s =
        ⟨D_mat s, hD_herm s⟩ :=
      ((hW_deriv s).congr_of_eventuallyEq (hev_sec s)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
    have hγ₁_herm : (R * (NormedSpace.exp (s • H) * H) * R).IsHermitian := by
      have h0 := isHermitian_sqrt_conj_exp_mul P (hadamardLog J P Q) 1 s
      simp only [pow_one] at h0; dsimp only [R]; rwa [← hH_conj]
    have hγ₁_deriv : HasDerivAt (fun r ↦ (γ r).herm) ⟨R * (NormedSpace.exp (s • H) * H) * R,
      hγ₁_herm⟩ s := by
      have hcalc := (hermPosDefGeodesic_calculus P (hadamardLog J P Q)).2.1 s
      rw [← hγ_geo] at hcalc
      refine hcalc.congr_deriv (HermMatrix.ext ?_); dsimp only [R]; rw [hH_conj]
    have hderiv_chart : derivWithin (extChartAt J (γ s) ∘ γ) (Icc 0 1) s =
        ⟨R * (NormedSpace.exp (s • H) * H) * R, hγ₁_herm⟩ := by
      rw [hchart_eq]
      exact hγ₁_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    have hinv_γ : (γ s).mat⁻¹ = S * NormedSpace.exp (-(s • H)) * S :=
      Matrix.inv_eq_right_inv <| by
        rw [hγ_geo, hermPosDefGeodesic_mat]
        change (R * NormedSpace.exp (s • (S * (tangentSpaceCastModel J P
          (hadamardLog J P Q)).val * S)) * R) * (S * NormedSpace.exp (-(s • H)) * S) = 1
        rw [hH_conj]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R S,
          rpow_half_mul_invSqrt P.posDef, Matrix.one_mul,
          ← Matrix.mul_assoc (NormedSpace.exp (s • H)), exp_smul_mul_neg H s, Matrix.one_mul,
          rpow_half_mul_invSqrt P.posDef]
    rw [(hev_sec s).self_of_nhds, hderiv_sec, hderiv_chart,
      christoffelMap_complexHadamard (Module.finBasis ℝ (HermMatrix n)) (γ s)
        ⟨R * (NormedSpace.exp (s • H) * H) * R, hγ₁_herm⟩ (W_herm s)]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    have hcomm_neg : H * NormedSpace.exp (-(s • H)) = NormedSpace.exp (-(s • H)) * H := by
      rw [← neg_smul]; exact ((Commute.refl H).smul_right (-s)).exp_right
    have hL : (R * (NormedSpace.exp (s • H) * H) * R) * (γ s).mat⁻¹ = R * H * S := by
      rw [hinv_γ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R S,
        rpow_half_mul_invSqrt P.posDef, Matrix.one_mul,
          ← Matrix.mul_assoc H (NormedSpace.exp (-(s • H))),
        hcomm_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (s • H)),
        exp_smul_mul_neg H s, Matrix.one_mul]
    have hR : (γ s).mat⁻¹ * (R * (NormedSpace.exp (s • H) * H) * R) = S * H * R := by
      rw [hinv_γ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S R,
        rpow_neg_half_mul_sqrt P.posDef, Matrix.one_mul,
        ← Matrix.mul_assoc (NormedSpace.exp (-(s • H))), exp_neg_mul_smul H s, Matrix.one_mul]
    apply HermMatrix.ext; rw [HermMatrix.val_add, HermMatrix.val_smul, HermMatrix.val_zero]
    change D_mat s + -(1 / 2 : ℝ) •
      ((R * (NormedSpace.exp (s • H) * H) * R) * (γ s).mat⁻¹ * (W_herm s).val +
        (W_herm s).val * (γ s).mat⁻¹ * (R * (NormedSpace.exp (s • H) * H) * R)) = 0
    rw [hL, Matrix.mul_assoc (W_herm s).val, hR]
    have hLHS : R * H * S * (W_herm s).val = R * H * E s * S * X₀ * S * E s * R := by
      change R * H * S * (R * E s * S * X₀ * S * E s * R) = _
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S R, rpow_neg_half_mul_sqrt P.posDef,
        Matrix.one_mul]
    have hRHS : (W_herm s).val * (S * H * R) = R * E s * S * X₀ * S * E s * H * R := by
      change (R * E s * S * X₀ * S * E s * R) * (S * H * R) = _
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R S, rpow_half_mul_invSqrt P.posDef,
        Matrix.one_mul]
    rw [hLHS, hRHS]; dsimp only [D_mat]; rw [neg_smul, add_neg_cancel]
  have hγ0 : γ 0 = P := by simp [γ]
  have hW0 : W 0 = tangentSpaceCast J P (γ 0) X := by
    apply (tangentSpaceCastModel J (γ 0)).injective
    rw [tangentSpaceCastModel_tangentSpaceCast hγ0.symm X]
    ext i j; change (W_herm 0).val i j = X₀ i j
    simp only [W_herm, E, zero_div, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
    exact congrArg (fun M : Matrix n n ℂ ↦ M i j)
      (by simpa only [Matrix.mul_assoc, R, S] using rpow_half_conj_invSqrt_cancel P.posDef X₀)
  rw [← eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    hγ zero_le_one hW_coord hW_par hW0 ht]
  exact congrArg HermMatrix.val ((tangentSpaceCastModel J (γ t)).apply_symm_apply (W_herm t))

/-- **Closed-form parallel transport from `P` to `Q`** along the unique Hadamard geodesic
on `ComplexHadamard n`: `PT_{P→Q}(X) = P^(1/2) * M_PQ * P^(-1/2) * X * P^(-1/2) * M_PQ * P^(1/2)`
where `M_PQ = (P^(-1/2) Q P^(-1/2))^(1/2)`. -/
theorem geodesicParallelTransport_complexHadamard_eq (P Q : ComplexHadamard n)
    (hγ : IsGeodesicCurveOn J (fun t : ℝ ↦
      riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q)) (Icc 0 1))
    (X : TangentSpace J P) :
    let M_PQ := (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    (tangentSpaceCastModel J Q (tangentSpaceCast J _ Q
      (geodesicParallelTransport hγ zero_le_one (tangentSpaceCast J P _ X)))).val =
      P.mat ^ (1 / 2 : ℝ) * M_PQ * P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P X).val *
        P.mat ^ (-(1 / 2 : ℝ)) * M_PQ * P.mat ^ (1 / 2 : ℝ) := by
  intro M_PQ
  have hγ1 : riemannianExp J (ComplexHadamard n) P ((1 : ℝ) • hadamardLog J P Q) = Q := by
    rw [one_smul, riemannianExp_hadamardLog]
  rw [geodesicParallelTransport_apply, tangentSpaceCastModel_tangentSpaceCast hγ1,
    geodesicParallelSection_complexHadamard_eq P Q hγ X ⟨zero_le_one, le_rfl⟩]
  have hconj_pd : (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))).PosDef := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [(isHermitian_invSqrt P).eq] using
      Q.posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (isUnit_invSqrt P))
  rw [← hconj_pd.rpow_eq_exp_smul_cfc_log (1 / 2 : ℝ)]

/-- **Closed-form parallel transport from `1` to `Q`** on `ComplexHadamard n`:
`PT_{I→Q}(X) = Q^(1/2) * X * Q^(1/2)`. -/
theorem geodesicParallelTransport_one_complexHadamard_eq (Q : ComplexHadamard n)
    (hγ : IsGeodesicCurveOn J (fun t : ℝ ↦
      riemannianExp J (ComplexHadamard n) (1 : ComplexHadamard n)
        (t • hadamardLog J (1 : ComplexHadamard n) Q)) (Icc 0 1))
    (X : TangentSpace J (1 : ComplexHadamard n)) :
    (tangentSpaceCastModel J Q (tangentSpaceCast J _ Q
      (geodesicParallelTransport hγ zero_le_one
        (tangentSpaceCast J (1 : ComplexHadamard n) _ X)))).val =
      Q.mat ^ (1 / 2 : ℝ) * (tangentSpaceCastModel J (1 : ComplexHadamard n) X).val *
        Q.mat ^ (1 / 2 : ℝ) := by
  rw [geodesicParallelTransport_complexHadamard_eq (1 : ComplexHadamard n) Q hγ X]
  simp only [ComplexHadamard.mat_one, one_rpow_complex, Matrix.one_mul, Matrix.mul_one]

/-- Canonical geodesic segment proof `IsGeodesicCurveOn` for `t ↦ exp_P (t • log_P Q)` on
`[0, 1]` in `ComplexHadamard n`. -/
theorem isGeodesicCurveOn_complexHadamard (P Q : ComplexHadamard n) :
    IsGeodesicCurveOn J
      (fun t : ℝ ↦ riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q)) (Icc 0 1) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic_univ P (hadamardLog J P Q)).isGeodesicCurveOn.mono
    (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)).congr
    fun t _ ↦ riemannianExp_smul P (hadamardLog J P Q) t

/-- **Closed-form Hadamard geodesic parallel transport from `P` to `Q`** on
`ComplexHadamard n`, free of any external geodesic hypothesis:
`PT_{P→Q}(X) = P^(1/2) * M_PQ * P^(-1/2) * X * P^(-1/2) * M_PQ * P^(1/2)`. -/
theorem hadamardGeodesicParallelTransport_complexHadamard_eq (P Q : ComplexHadamard n)
    (X : TangentSpace J P) :
    let M_PQ := (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    (tangentSpaceCastModel J Q (hadamardGeodesicParallelTransport J P Q X)).val =
      P.mat ^ (1 / 2 : ℝ) * M_PQ * P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P X).val *
        P.mat ^ (-(1 / 2 : ℝ)) * M_PQ * P.mat ^ (1 / 2 : ℝ) := by
  have hγ := isGeodesicCurveOn_complexHadamard P Q
  rw [hadamardGeodesicParallelTransport_eq_geodesicParallelTransport J P Q hγ X]
  exact geodesicParallelTransport_complexHadamard_eq P Q hγ X

/-- **Closed-form Hadamard geodesic parallel transport from `1` to `Q`** on
`ComplexHadamard n`, free of any external geodesic hypothesis:
`PT_{I→Q}(X) = Q^(1/2) * X * Q^(1/2)`. -/
theorem hadamardGeodesicParallelTransport_one_complexHadamard_eq (Q : ComplexHadamard n)
    (X : TangentSpace J (1 : ComplexHadamard n)) :
    (tangentSpaceCastModel J Q
      (hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) Q X)).val =
      Q.mat ^ (1 / 2 : ℝ) * (tangentSpaceCastModel J (1 : ComplexHadamard n) X).val *
        Q.mat ^ (1 / 2 : ℝ) := by
  rw [hadamardGeodesicParallelTransport_complexHadamard_eq]
  simp only [ComplexHadamard.mat_one, one_rpow_complex, Matrix.one_mul, Matrix.mul_one]

end IsometriesAndParallelTransport

section Witnesses

local notation "J₂" => 𝓘(ℝ, HermMatrix (Fin 2))

/-- Concrete `Fin 2` strictly negative curvature witness at `I₂`: for the orthonormal complex
tangent pair `E₁ = (1 / √2) (e₀₁ + e₁₀)` and `E₂ = (1 / √2) (i e₀₁ - i e₁₀)`,
`⟪R(E₁, E₂) E₂, E₁⟫_{I₂} = -1 / 2` and `K(I₂; E₁, E₂) = -1 / 2 < 0`. -/
theorem witness_negative_curvature_complexHadamard_fin_two :
    let E₁m : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i ≠ j then (1 / Real.sqrt 2 : ℂ) else 0
    let E₂m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = j then 0 else if i = 0 then (Complex.I / Real.sqrt 2) else (-Complex.I / Real.sqrt 2)
    let E₁ : TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : ComplexHadamard (Fin 2))).symm
        ⟨E₁m, by ext i j; fin_cases i <;> fin_cases j <;> simp [E₁m]⟩
    let E₂ : TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : ComplexHadamard (Fin 2))).symm
        ⟨E₂m, by ext i j; fin_cases i <;> fin_cases j <;> simp [E₂m]⟩
    LinearIndependent ℝ ![E₁, E₂] ∧
      inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (ComplexHadamard (Fin 2))).curvatureTensor 1 E₁ E₂ E₂) E₁ = -(1 / 2 : ℝ) ∧
      (CovariantDerivative.leviCivitaConnection J₂ (ComplexHadamard (Fin 2))).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J₂
            (M := ComplexHadamard (Fin 2))) 1 E₁ E₂ = -(1 / 2 : ℝ) := by
  intro E₁m E₂m E₁ E₂
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hsq]
  have hnum : inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (ComplexHadamard (Fin 2))).curvatureTensor 1 E₁ E₂ E₂) E₁ = -(1 / 2 : ℝ) := by
    rw [inner_curvatureTensor_complexHadamard_eq, ComplexHadamard.mat_one, one_rpow_complex]
    simp only [Matrix.one_mul, Matrix.mul_one, ContinuousLinearEquiv.apply_symm_apply, E₁, E₂,
      HermMatrix.frobNormSq_def, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply, E₁m, E₂m, Fin.isValue, ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one,
      not_false_eq_true, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, sub_self,
      Complex.normSq_zero]
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf; rw [hinv, hinv2]; norm_num
  have hgram : Matrix.gram ℝ ![E₁, E₂] = 1 := by
    let f : Fin 2 → TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) := ![E₁, E₂]
    have hpair (i j : Fin 2) : inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
      fin_cases i <;> fin_cases j <;>
        ( rw [inner_complexHadamard]
          simp only [f, ComplexHadamard.mat_one, inv_one, E₁, E₂, Matrix.trace, Matrix.diag_apply,
            Fin.sum_univ_two, Matrix.mul_apply, E₁m, E₂m, Fin.isValue]
          norm_num [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.div_ofReal_re, Complex.div_ofReal_im])
      · rw [show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) + Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) =
          (Real.sqrt 2 * Real.sqrt 2) / 2 by ring, Real.mul_self_sqrt (by norm_num)]; norm_num
      · rw [show -((Real.sqrt 2)⁻¹ * (-1 / Real.sqrt 2)) + -(-1 / Real.sqrt 2 * (Real.sqrt 2)⁻¹) =
          2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) by ring, hsq]; norm_num
    ext i j; rw [Matrix.gram_apply, Matrix.one_apply]; exact hpair i j
  have hdet : (Matrix.gram ℝ ![E₁, E₂]).det ≠ 0 := by rw [hgram, Matrix.det_one]; exact one_ne_zero
  exact ⟨Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet, hnum,
    by rw [CovariantDerivative.sectionalCurvature_apply, hnum, hgram, Matrix.det_one, div_one]⟩

/-- Concrete `Fin 2` flat-plane sharpness witness at `I₂`: for `D₀ = diag (1, 0)` and
`D₁ = diag (0, 1)`, `⟪R(D₀, D₁) D₁, D₀⟫_{I₂} = 0` and `K(I₂; D₀, D₁) = 0`. -/
theorem witness_zero_curvature_complexHadamard_fin_two :
    let D₀ : TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : ComplexHadamard (Fin 2))).symm
        ⟨Matrix.diagonal ![(1 : ℂ), 0],
          Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by fin_cases i <;> simp)⟩
    let D₁ : TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : ComplexHadamard (Fin 2))).symm
        ⟨Matrix.diagonal ![(0 : ℂ), 1],
          Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by fin_cases i <;> simp)⟩
    LinearIndependent ℝ ![D₀, D₁] ∧
      inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (ComplexHadamard (Fin 2))).curvatureTensor 1 D₀ D₁ D₁) D₀ = 0 ∧
      (CovariantDerivative.leviCivitaConnection J₂ (ComplexHadamard (Fin 2))).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J₂
            (M := ComplexHadamard (Fin 2))) 1 D₀ D₁ = 0 := by
  intro D₀ D₁
  have hnum : inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (ComplexHadamard (Fin 2))).curvatureTensor 1 D₀ D₁ D₁) D₀ = 0 := by
    rw [inner_curvatureTensor_complexHadamard_eq, ComplexHadamard.mat_one, one_rpow_complex]
    simp [D₀, D₁, HermMatrix.frobNormSq_def, Fin.sum_univ_two]
  have hgram : Matrix.gram ℝ ![D₀, D₁] = 1 := by
    ext i j; rw [Matrix.gram_apply, Matrix.one_apply]; fin_cases i <;> fin_cases j <;>
      · rw [inner_complexHadamard]; simp [ComplexHadamard.mat_one, D₀, D₁, Matrix.trace,
          Matrix.diag_apply, Fin.sum_univ_two]
  exact ⟨Matrix.det_gram_ne_zero_iff_linearIndependent.mp (by rw [hgram, Matrix.det_one]; simp),
    hnum, by rw [CovariantDerivative.sectionalCurvature_apply, hnum, zero_div]⟩

/-- Concrete `Fin 2` non-identity geodesic and distance witness: along `V₀ = diag (1, -1)` at `I₂`,
`γ(t) = diag (exp t, exp (-t))`, `Q = γ(1) ≠ I₂`, and `dist I₂ Q = √2`. -/
theorem witness_geodesic_dist_complexHadamard_fin_two :
    let V₀ : TangentSpace J₂ (1 : ComplexHadamard (Fin 2)) :=
      (tangentSpaceCastModel J₂ (1 : ComplexHadamard (Fin 2))).symm
        ⟨Matrix.diagonal ![(1 : ℂ), -1],
          Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by fin_cases i <;> simp)⟩
    let Q := hermPosDefGeodesic (1 : ComplexHadamard (Fin 2)) V₀ 1
    (∀ t : ℝ, (hermPosDefGeodesic (1 : ComplexHadamard (Fin 2)) V₀ t).mat =
        Matrix.diagonal ![((Real.exp t : ℝ) : ℂ), ((Real.exp (-t) : ℝ) : ℂ)]) ∧
      Q ≠ 1 ∧ dist (1 : ComplexHadamard (Fin 2)) Q = Real.sqrt 2 := by
  intro V₀ Q
  have hmat (t : ℝ) : (hermPosDefGeodesic (1 : ComplexHadamard (Fin 2)) V₀ t).mat =
      Matrix.diagonal ![((Real.exp t : ℝ) : ℂ), ((Real.exp (-t) : ℝ) : ℂ)] := by
    simp only [hermPosDefGeodesic_mat, ComplexHadamard.mat_one, one_rpow_complex, Matrix.one_mul,
      Matrix.mul_one, V₀, ContinuousLinearEquiv.apply_symm_apply,
      show t • Matrix.diagonal ![(1 : ℂ), -1] = Matrix.diagonal ![(t : ℂ), (-t : ℂ)] from by
        rw [← Matrix.diagonal_smul]; congr 1; ext i; fin_cases i <;> simp [Complex.real_smul],
      Matrix.exp_diagonal]
    congr 1; ext i; fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
  refine ⟨hmat, fun h ↦ ?_, ?_⟩
  · have hr := congrArg (fun P : ComplexHadamard (Fin 2) ↦ (P.mat 0 0).re) h
    simp only [Q, hmat 1, ComplexHadamard.mat_one, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Matrix.cons_val_zero, Complex.ofReal_re, Complex.one_re] at hr
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · have hQexp : Q = riemannianExp J₂ (ComplexHadamard (Fin 2)) 1 V₀ := by
      ext : 1; rw [riemannianExp_complexHadamard_eq, hermPosDefGeodesic_mat, one_smul]
    rw [← norm_hadamardLog J₂ 1 Q, hQexp, hadamardLog_riemannianExp,
      ← Real.sqrt_sq (norm_nonneg V₀), ← real_inner_self_eq_norm_sq, inner_complexHadamard]
    simp [ComplexHadamard.mat_one, V₀, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
end Witnesses
end Matrix
end
