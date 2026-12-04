/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamardExt
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Real-Analytic Riemannian Manifold Structure on Positive Definite Matrices

This module under standard Lean axioms equips `Matrix.PosDefMatrix (Fin p)` with its canonical
real-analytic (`ω`) manifold structure modelled on
`selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`, endows its tangent bundle with the
real-analytic affine-invariant trace Riemannian metric, and proves `IsRiemannianManifold` for its
metric-space distance `dist`.

## Main declarations

* `Matrix.PosDefMatrix.toSymMatrix`, `Matrix.PosDefMatrix.toSymMatrix_def`,
  `Matrix.PosDefMatrix.coe_toSymMatrix`, `Matrix.PosDefMatrix.toSymMatrix_injective`,
  `Matrix.PosDefMatrix.range_toSymMatrix`, `Matrix.PosDefMatrix.isOpenEmbedding_toSymMatrix`,
  `Matrix.PosDefMatrix.instNonempty`, `Matrix.PosDefMatrix.instChartedSpace`,
  `Matrix.PosDefMatrix.instIsManifold`, `Matrix.PosDefMatrix.chartAt_apply`,
  `Matrix.PosDefMatrix.chartAt_source`, `Matrix.PosDefMatrix.chartAt_target`,
  `Matrix.PosDefMatrix.chartAt_symm_toSymMatrix`, `Matrix.PosDefMatrix.toSymMatrix_chartAt_symm`,
  `Matrix.PosDefMatrix.coe_chartAt_symm`, `Matrix.PosDefMatrix.contMDiff_toSymMatrix`,
  `Matrix.PosDefMatrix.contMDiff_val`, `Matrix.PosDefMatrix.contMDiffWithinAt_toSymMatrix_comp_iff`,
  `Matrix.PosDefMatrix.contMDiff_toSymMatrix_comp_iff`,
  `Matrix.PosDefMatrix.contMDiff_iff_contDiffOn`, `Matrix.PosDefMatrix.mdifferentiableAt_iff`.
* `Matrix.PosDefMatrix.riemannianMetric`, `Matrix.PosDefMatrix.instRiemannianBundle`,
  `Matrix.PosDefMatrix.instIsContMDiffRiemannianBundle`,
  `Matrix.PosDefMatrix.instIsContinuousRiemannianBundle`,
  `Matrix.PosDefMatrix.inner_tangent_eq_traceMetric`,
  `Matrix.PosDefMatrix.norm_tangent_sq_eq_traceMetric`,
  `Matrix.PosDefMatrix.instIsRiemannianManifold`.
-/

public section

noncomputable section

open Bornology Bundle Filter Function Manifold MeasureTheory Matrix Metric Set
open scoped ContDiff ENNReal Manifold MatrixOrder RealInnerProductSpace Topology

namespace Matrix

namespace PosDefMatrix

local notation:max "SymMat(" p ")" => selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
local notation:max "SymModel(" p ")" => 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))

/-! ### 1. Real-analytic manifold structure modelled on symmetric matrices -/

/-- Inclusion of `PosDefMatrix (Fin p)` into the real subspace of `p × p` symmetric matrices. -/
def toSymMatrix {p : ℕ} (X : PosDefMatrix (Fin p)) : SymMat(p) :=
  ⟨X.val, isHermitian_iff_isSelfAdjoint.mp X.prop.1⟩

theorem toSymMatrix_def {p : ℕ} (X : PosDefMatrix (Fin p)) :
    toSymMatrix X = ⟨X.val, isHermitian_iff_isSelfAdjoint.mp X.prop.1⟩ := by rfl

@[simp]
theorem coe_toSymMatrix {p : ℕ} (X : PosDefMatrix (Fin p)) :
    (toSymMatrix X : Matrix (Fin p) (Fin p) ℝ) = X.val := by rfl

/-- `toSymMatrix` is injective. -/
theorem toSymMatrix_injective (p : ℕ) : Function.Injective (toSymMatrix (p := p)) := fun _ _ h ↦
  PosDefMatrix.ext (congrArg Subtype.val h)

@[simp]
theorem range_toSymMatrix (p : ℕ) :
    Set.range (toSymMatrix (p := p)) =
      {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  ext A; refine ⟨?_, fun hA ↦ ⟨⟨A.1, hA⟩, Subtype.ext rfl⟩⟩
  rintro ⟨X, rfl⟩; exact X.prop

/-- The inclusion `toSymMatrix` is an open embedding into the symmetric matrix subspace. -/
theorem isOpenEmbedding_toSymMatrix (p : ℕ) :
    Topology.IsOpenEmbedding (toSymMatrix (p := p)) where
  toIsEmbedding :=
    have hcont : Continuous (toSymMatrix (p := p)) :=
      (isEmbedding_coe (n := Fin p)).continuous.subtype_mk _
    ⟨Topology.IsInducing.of_comp hcont continuous_subtype_val
      (isEmbedding_coe (n := Fin p)).isInducing, toSymMatrix_injective p⟩
  isOpen_range := range_toSymMatrix p ▸ TauCeti.isOpen_posDefMatrix p

/-- `PosDefMatrix (Fin p)` is nonempty, witnessed by `1`. -/
instance instNonempty (p : ℕ) : Nonempty (PosDefMatrix (Fin p)) := ⟨1⟩

/-- Global single-chart structure on `PosDefMatrix (Fin p)` induced by `toSymMatrix`. -/
instance instChartedSpace (p : ℕ) : ChartedSpace (SymMat(p)) (PosDefMatrix (Fin p)) :=
  (isOpenEmbedding_toSymMatrix p).singletonChartedSpace

/-- Real-analytic (`ω`) manifold structure on `PosDefMatrix (Fin p)`. -/
instance instIsManifold (p : ℕ) : IsManifold (SymModel(p)) ω (PosDefMatrix (Fin p)) where
  compatible := ((isOpenEmbedding_toSymMatrix p).singleton_hasGroupoid
    (contDiffGroupoid ω (SymModel(p)))).compatible

theorem chartAt_apply {p : ℕ} (X Y : PosDefMatrix (Fin p)) :
    chartAt (SymMat(p)) X Y = toSymMatrix Y := by rfl

theorem chartAt_source {p : ℕ} (X : PosDefMatrix (Fin p)) :
    (chartAt (SymMat(p)) X).source = Set.univ := by rfl

theorem chartAt_target {p : ℕ} (X : PosDefMatrix (Fin p)) :
    (chartAt (SymMat(p)) X).target =
      {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  change ((isOpenEmbedding_toSymMatrix p).toOpenPartialHomeomorph toSymMatrix).target = _
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, range_toSymMatrix]

theorem chartAt_symm_toSymMatrix {p : ℕ} (X Y : PosDefMatrix (Fin p)) :
    (chartAt (SymMat(p)) X).symm (toSymMatrix Y) = Y :=
  (isOpenEmbedding_toSymMatrix p).toOpenPartialHomeomorph_left_inv toSymMatrix

theorem toSymMatrix_chartAt_symm {p : ℕ} (X : PosDefMatrix (Fin p)) {A : SymMat(p)}
    (hA : (A : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    toSymMatrix ((chartAt (SymMat(p)) X).symm A) = A :=
  (chartAt (SymMat(p)) X).right_inv (by rw [chartAt_target]; exact hA)

theorem coe_chartAt_symm {p : ℕ} (X : PosDefMatrix (Fin p)) {A : SymMat(p)}
    (hA : (A : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (((chartAt (SymMat(p)) X).symm A : PosDefMatrix (Fin p)) : Matrix (Fin p) (Fin p) ℝ) = A.1 :=
  congrArg Subtype.val (toSymMatrix_chartAt_symm X hA)

private lemma extChartAt_target_eq {p : ℕ} (X : PosDefMatrix (Fin p)) :
    (extChartAt (SymModel(p)) X).target =
      {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  rw [extChartAt, OpenPartialHomeomorph.extend_target]
  simp only [ModelWithCorners.Boundaryless.range_eq_univ, inter_univ,
    modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq, chartAt_target]

/-- The chart inclusion `toSymMatrix` is `C^n` (including real-analytic `n = ω`). -/
theorem contMDiff_toSymMatrix {p : ℕ} {n : ℕ∞ω} :
    ContMDiff (SymModel(p)) (SymModel(p)) n (toSymMatrix (p := p)) := fun X ↦
  (contMDiffAt_extChartAt (I := SymModel(p)) (x := X)).of_le le_top

/-- Each matrix entry `X ↦ X i j` on `PosDefMatrix (Fin p)` is `C^n` (including `n = ω`). -/
theorem contMDiff_val {p : ℕ} {n : ℕ∞ω} (i j : Fin p) :
    ContMDiff (SymModel(p)) 𝓘(ℝ) n (fun X : PosDefMatrix (Fin p) ↦ X.val i j) := by
  let ev : SymMat(p) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun A := A.1 i j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact ev.contDiff.contMDiff.comp contMDiff_toSymMatrix

/-- A map into `PosDefMatrix (Fin p)` is `C^n` within `s` at `x` iff `toSymMatrix ∘ g` is. -/
@[simp]
theorem contMDiffWithinAt_toSymMatrix_comp_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {p : ℕ} {n : ℕ∞ω} {g : M → PosDefMatrix (Fin p)} {s : Set M} {x : M} :
    ContMDiffWithinAt IM (SymModel(p)) n (toSymMatrix ∘ g) s x ↔
      ContMDiffWithinAt IM (SymModel(p)) n g s x := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ contMDiff_toSymMatrix.contMDiffAt.comp_contMDiffWithinAt x hg⟩
  have hmem : toSymMatrix (g x) ∈ (extChartAt (SymModel(p)) (g x)).target := by
    rw [extChartAt_target_eq]; exact (g x).prop
  have hsymm : ContMDiffAt (SymModel(p)) (SymModel(p)) n
      (extChartAt (SymModel(p)) (g x)).symm (toSymMatrix (g x)) :=
    ((contMDiffOn_extChartAt_symm (I := SymModel(p)) (g x)).contMDiffAt
      ((isOpen_extChartAt_target (I := SymModel(p)) (g x)).mem_nhds hmem)).of_le le_top
  exact (hsymm.comp_contMDiffWithinAt x hg).congr
    (fun y _ ↦ (chartAt_symm_toSymMatrix (g x) (g y)).symm)
    (chartAt_symm_toSymMatrix (g x) (g x)).symm

/-- A map into `PosDefMatrix (Fin p)` is `C^n` iff `toSymMatrix ∘ g` is `C^n`. -/
@[simp]
theorem contMDiff_toSymMatrix_comp_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {p : ℕ} {n : ℕ∞ω} {g : M → PosDefMatrix (Fin p)} :
    ContMDiff IM (SymModel(p)) n (toSymMatrix ∘ g) ↔ ContMDiff IM (SymModel(p)) n g :=
  forall_congr' fun _ ↦ by
    simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_toSymMatrix_comp_iff]

/-- `f : PosDefMatrix (Fin p) → F` is `C^n` iff its chart reading is `ContDiffOn` on the cone. -/
theorem contMDiff_iff_contDiffOn {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f : PosDefMatrix (Fin p) → F} :
    ContMDiff (SymModel(p)) 𝓘(ℝ, F) n f ↔
      ContDiffOn ℝ n (f ∘ (chartAt (SymMat(p)) (1 : PosDefMatrix (Fin p))).symm)
        {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  have hopen := TauCeti.isOpen_posDefMatrix p
  refine ⟨fun hf A hA ↦ ?_, fun hf X ↦ ?_⟩
  · let X : PosDefMatrix (Fin p) := ⟨A.1, hA⟩
    have hc : ContDiffAt ℝ n (f ∘ (chartAt (SymMat(p)) (1 : PosDefMatrix (Fin p))).symm)
        (toSymMatrix X) := (hf X).contDiffAt_comp_extChartAt_symm
    exact (show toSymMatrix X = A from Subtype.ext rfl) ▸ hc.contDiffWithinAt
  · have hc := (hf (toSymMatrix X) X.prop).contDiffAt (hopen.mem_nhds X.prop)
    exact (hc.contMDiffAt.comp X contMDiff_toSymMatrix.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun Y ↦
        congrArg f (chartAt_symm_toSymMatrix (1 : PosDefMatrix (Fin p)) Y).symm)

/-- `f : PosDefMatrix (Fin p) → F` is differentiable at `X` iff its chart reading is. -/
theorem mdifferentiableAt_iff {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PosDefMatrix (Fin p) → F} {X : PosDefMatrix (Fin p)} :
    MDifferentiableAt (SymModel(p)) 𝓘(ℝ, F) f X ↔
      DifferentiableAt ℝ (f ∘ (chartAt (SymMat(p)) (1 : PosDefMatrix (Fin p))).symm)
        (toSymMatrix X) :=
  TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm

/-! ### 2. Real-analytic trace Riemannian metric and `IsRiemannianManifold` -/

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

private lemma contDiffOn_symRpow (p : ℕ) (s : ℝ) :
    ContDiffOn ℝ ω (fun A : SymMat(p) ↦ symProj p (A.1 ^ s))
      {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (symProj p).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((Matrix.contDiffOn_rpow (n := Fin p) (𝕜 := ℝ) (k := ω) s).comp
      (Submodule.subtype (SymMat(p))).toContinuousLinearMap.contDiff.contDiffOn fun _ hA ↦ hA)

private lemma contDiffOn_symLog (p : ℕ) :
    ContDiffOn ℝ ω (fun A : SymMat(p) ↦ symProj p (cfc Real.log A.1))
      {A : SymMat(p) | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (symProj p).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((Matrix.contDiffOn_cfc_log (n := Fin p) (𝕜 := ℝ) (k := ω)).comp
      (Submodule.subtype (SymMat(p))).toContinuousLinearMap.contDiff.contDiffOn fun _ hA ↦ hA)

private lemma contMDiff_toSymMatrix_inv (p : ℕ) :
    ContMDiff (SymModel(p)) (SymModel(p)) ω (fun X : PosDefMatrix (Fin p) ↦ toSymMatrix X⁻¹) := by
  rw [contMDiff_iff_contDiffOn]
  refine (contDiffOn_symRpow p (-1 : ℝ)).congr fun A hA ↦ Subtype.ext ?_
  open scoped Matrix.Norms.L2Operator in
  have hrpow : A.1 ^ (-1 : ℝ) = A.1⁻¹ := by
    rw [← hA.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hA.isUnit.unit, coe_units_inv]
  change ((chartAt (SymMat(p)) (1 : PosDefMatrix (Fin p))).symm A)⁻¹.val =
    (symProj p (A.1 ^ (-1 : ℝ))).1
  rw [coe_inv, coe_chartAt_symm (1 : PosDefMatrix (Fin p)) hA, ← hrpow,
    coe_symProj_of_isHermitian (hrpow ▸ hA.inv.1)]

private def traceFormOfInv (p : ℕ) (S : SymMat(p)) : SymMat(p) →L[ℝ] SymMat(p) →L[ℝ] ℝ :=
  (innerSL ℝ (E := SymMat(p))).comp (symTriple p S S)

private lemma traceFormOfInv_inv_apply {p : ℕ} (X : PosDefMatrix (Fin p)) (V W : SymMat(p)) :
    traceFormOfInv p (toSymMatrix X⁻¹) V W = traceMetric X V.1 W.1 := by
  change ⟪symTriple p (toSymMatrix X⁻¹) (toSymMatrix X⁻¹) V, W⟫ = _
  rw [selfAdjoint.inner_eq_trace_mul, coe_symTriple_same, coe_toSymMatrix, coe_inv,
    Matrix.trace_mul_comm, traceMetric_def, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma traceMetric_eq_inner_invSqrt {p : ℕ} (X : PosDefMatrix (Fin p)) (V W : SymMat(p)) :
    traceMetric X V.1 W.1 =
      ⟪symTriple p (toSymMatrix X.invSqrt) (toSymMatrix X.invSqrt) V,
        symTriple p (toSymMatrix X.invSqrt) (toSymMatrix X.invSqrt) W⟫ := by
  have hsq : X.invSqrt.val * X.invSqrt.val = X.val⁻¹ := (Matrix.inv_eq_left_inv <| by
    calc (X.invSqrt.val * X.invSqrt.val) * X.val
        = X.invSqrt.val * (X.invSqrt.val * X.sqrt.val) * X.sqrt.val := by
          rw [← X.sqrt_mul_sqrt]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [invSqrt_mul_sqrt, Matrix.mul_one, invSqrt_mul_sqrt]).symm
  rw [selfAdjoint.inner_eq_trace_mul, coe_symTriple_same, coe_symTriple_same, coe_toSymMatrix,
    traceMetric_symm X (selfAdjoint.isHermitian_coe V) (selfAdjoint.isHermitian_coe W),
    traceMetric_def, ← hsq]
  calc
    (X.invSqrt.val * X.invSqrt.val * W.1 * (X.invSqrt.val * X.invSqrt.val) * V.1).trace
        = (X.invSqrt.val * (X.invSqrt.val * W.1 * X.invSqrt.val * (X.invSqrt.val * V.1))).trace :=
          by simp only [Matrix.mul_assoc]
    _ = (X.invSqrt.val * W.1 * X.invSqrt.val * (X.invSqrt.val * V.1 * X.invSqrt.val)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma conj_sqrt_invSqrt {p : ℕ} (X : PosDefMatrix (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    X.val ^ (1 / 2 : ℝ) * (X.val ^ (-(1 / 2 : ℝ)) * M * X.val ^ (-(1 / 2 : ℝ))) *
      X.val ^ (1 / 2 : ℝ) = M := by
  calc
    X.val ^ (1 / 2 : ℝ) * (X.val ^ (-(1 / 2 : ℝ)) * M * X.val ^ (-(1 / 2 : ℝ))) *
        X.val ^ (1 / 2 : ℝ)
        = (X.sqrt.val * X.invSqrt.val) * M * (X.invSqrt.val * X.sqrt.val) := by
          simp only [← coe_sqrt X, ← coe_invSqrt X, Matrix.mul_assoc]
    _ = M := by rw [sqrt_mul_invSqrt X, invSqrt_mul_sqrt X, Matrix.one_mul, Matrix.mul_one]

private lemma symTriple_sqrt_invSqrt {p : ℕ} (X : PosDefMatrix (Fin p)) (V : SymMat(p)) :
    symTriple p (toSymMatrix X.sqrt) (toSymMatrix X.sqrt)
      (symTriple p (toSymMatrix X.invSqrt) (toSymMatrix X.invSqrt) V) = V :=
  Subtype.ext <| by
    rw [coe_symTriple_same, coe_symTriple_same, coe_toSymMatrix, coe_toSymMatrix, coe_sqrt,
      coe_invSqrt]
    exact conj_sqrt_invSqrt X V.1

private lemma trivializationAt_symm_eq {p : ℕ}
    (X Y : PosDefMatrix (Fin p)) (V : SymMat(p)) :
    (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X).symm Y V =
      (tangentSpaceCastModel (SymModel(p)) Y).symm V := by
  rw [← (trivializationAt (SymMat(p)) (TangentSpace (SymModel(p))) X).symmL_apply (R := ℝ)
    (by simp)]
  exact TauCeti.Manifold.symmL_trivializationAt_self Y V

/-- The canonical real-analytic (`ω`) affine-invariant trace Riemannian metric on
`PosDefMatrix (Fin p)`. -/
def riemannianMetric (p : ℕ) :
    Bundle.ContMDiffRiemannianMetric (SymModel(p)) ω (SymMat(p))
      (fun X : PosDefMatrix (Fin p) ↦ TangentSpace (SymModel(p)) X) where
  inner X :=
    let e := tangentSpaceCastModel (SymModel(p)) X
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
      (traceFormOfInv p (toSymMatrix X⁻¹))
  symm X _ _ := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_symm, traceFormOfInv_inv_apply]
    exact traceMetric_symm X (selfAdjoint.isHermitian_coe _) (selfAdjoint.isHermitian_coe _)
  pos X v hv := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_symm, traceFormOfInv_inv_apply, traceMetric_eq_inner_invSqrt]
    refine real_inner_self_pos.mpr fun h0 ↦ hv <|
      (tangentSpaceCastModel (SymModel(p)) X).map_eq_zero_iff.mp ?_
    rw [← symTriple_sqrt_invSqrt X (tangentSpaceCastModel (SymModel(p)) X v), h0, map_zero]
  isVonNBounded X := by
    let e := tangentSpaceCastModel (SymModel(p)) X
    let S := symTriple p (toSymMatrix X.sqrt) (toSymMatrix X.sqrt)
    refine ((NormedSpace.isVonNBounded_ball ℝ (SymMat(p)) 1).image
      (e.symm.toContinuousLinearMap.comp S)).subset fun v hv ↦ ?_
    let U := symTriple p (toSymMatrix X.invSqrt) (toSymMatrix X.invSqrt) (e v)
    have hv' : ⟪U, U⟫ < 1 := by
      simpa only [Set.mem_ofPred_eq, ContinuousLinearEquiv.arrowCongr_apply,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm,
        traceFormOfInv_inv_apply, traceMetric_eq_inner_invSqrt, e, U] using hv
    refine ⟨U, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_eq_sqrt_real_inner]
      exact (Real.sqrt_lt_sqrt real_inner_self_nonneg hv').trans_eq Real.sqrt_one
    · simp [S, U, symTriple_sqrt_invSqrt, e.symm_apply_apply]
  contMDiff X := by
    rw [Bundle.contMDiffAt_section_iff]
    have hform : ContDiff ℝ ω (traceFormOfInv p) :=
      (ContinuousLinearMap.compL ℝ (SymMat(p)) (SymMat(p)) (SymMat(p) →L[ℝ] ℝ)
        (innerSL ℝ)).contDiff.comp ((symTriple p).contDiff.clm_apply contDiff_id)
    convert (hform.contMDiff.comp (contMDiff_toSymMatrix_inv p)) X using 1
    ext Y V W; simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      trivializationAt_symm_eq, ContinuousLinearEquiv.arrowCongr_apply]

/-- `PosDefMatrix (Fin p)` carries the affine-invariant trace Riemannian metric. -/
instance instRiemannianBundle (p : ℕ) :
    Bundle.RiemannianBundle (fun X : PosDefMatrix (Fin p) ↦ TangentSpace (SymModel(p)) X) :=
  ⟨(riemannianMetric p).toRiemannianMetric⟩

/-- The affine-invariant trace Riemannian metric on `PosDefMatrix (Fin p)` is real-analytic. -/
instance instIsContMDiffRiemannianBundle (p : ℕ) :
    IsContMDiffRiemannianBundle (SymModel(p)) ω (SymMat(p))
      (fun X : PosDefMatrix (Fin p) ↦ TangentSpace (SymModel(p)) X) :=
  ⟨(riemannianMetric p).inner, (riemannianMetric p).contMDiff, fun _ _ _ ↦ rfl⟩

/-- The affine-invariant trace Riemannian metric on `PosDefMatrix (Fin p)` is continuous. -/
instance instIsContinuousRiemannianBundle (p : ℕ) :
    IsContinuousRiemannianBundle (SymMat(p))
      (fun X : PosDefMatrix (Fin p) ↦ TangentSpace (SymModel(p)) X) :=
  ⟨⟨(riemannianMetric p).inner, (riemannianMetric p).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

/-- The Riemannian inner product of tangent vectors `v, w` at `X` equals `traceMetric X`. -/
@[simp]
theorem inner_tangent_eq_traceMetric {p : ℕ} {X : PosDefMatrix (Fin p)}
    (v w : TangentSpace (SymModel(p)) X) :
    inner ℝ v w =
      traceMetric X
        ((tangentSpaceCastModel (SymModel(p)) X v : SymMat(p)) : Matrix (Fin p) (Fin p) ℝ)
        ((tangentSpaceCastModel (SymModel(p)) X w : SymMat(p)) : Matrix (Fin p) (Fin p) ℝ) :=
  traceFormOfInv_inv_apply X _ _

/-- The squared Riemannian norm of `v` at `X` equals `traceMetric X` on its symmetric matrix. -/
@[simp]
theorem norm_tangent_sq_eq_traceMetric {p : ℕ} {X : PosDefMatrix (Fin p)}
    (v : TangentSpace (SymModel(p)) X) :
    ‖v‖ ^ 2 =
      traceMetric X
        ((tangentSpaceCastModel (SymModel(p)) X v : SymMat(p)) : Matrix (Fin p) (Fin p) ℝ)
        ((tangentSpaceCastModel (SymModel(p)) X v : SymMat(p)) : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_tangent_eq_traceMetric]

private lemma norm_symMat_eq_frobNorm {p : ℕ} (A : SymMat(p)) : ‖A‖ = frobNorm A.1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, selfAdjoint.inner_eq_trace_mul, frobNorm_sq,
    frobNormSq_eq_trace_transpose_mul, selfAdjoint.transpose_coe]

private lemma contDiff_conj_exp {p : ℕ} (L R H : Matrix (Fin p) (Fin p) ℝ) :
    ContDiff ℝ ω (fun t : ℝ ↦ symProj p (L * NormedSpace.exp (t • H) * R)) := by
  open scoped Matrix.Norms.L2Operator in
  let πL : Matrix (Fin p) (Fin p) ℝ →L[ℝ] SymMat(p) := (symProj p).toContinuousLinearMap
  let ML := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ) L R
  have hexp : ContDiff ℝ ω (fun t : ℝ ↦ NormedSpace.exp (t • H)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix (Fin p) (Fin p) ℝ) (k := ω)).comp
      (contDiff_id.smul_const H)
  exact (πL.comp ML).contDiff.comp hexp

/-- The affine-invariant `MetricSpace` distance on `PosDefMatrix (Fin p)` agrees with the
Riemannian path-length distance induced by `riemannianMetric p`. -/
instance instIsRiemannianManifold (p : ℕ) :
    IsRiemannianManifold (SymModel(p)) (PosDefMatrix (Fin p)) where
  out X Y := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
      let Cinv := symTriple p (toSymMatrix X.invSqrt) (toSymMatrix X.invSqrt)
      let σ : ℝ → PosDefMatrix (Fin p) := fun t ↦ congr X.invSqrt.val X.invSqrt.prop.isUnit (γ t)
      have hσ_coe (t : ℝ) : toSymMatrix (σ t) = Cinv (toSymMatrix (γ t)) := Subtype.ext <| by
        rw [coe_toSymMatrix, coe_congr, coe_symTriple_same, coe_toSymMatrix, coe_toSymMatrix,
          (isHermitian_iff_isSymm.mp X.invSqrt.prop.1).eq]
      let L : ℝ → SymMat(p) := fun t ↦ symProj p (cfc Real.log (σ t).val)
      have hL_coe (t : ℝ) : (L t).1 = cfc Real.log (σ t).val :=
        coe_symProj_of_isHermitian (cfc_predicate Real.log _)
      have hγ_sym : ContDiffOn ℝ 1 (toSymMatrix ∘ γ) (Icc 0 1) :=
        contMDiffOn_iff_contDiffOn.mp fun t ht ↦
          contMDiffWithinAt_toSymMatrix_comp_iff.mpr (hγ t ht)
      have hL_diff : ContDiffOn ℝ 1 L (Icc 0 1) := by
        have hcomp : L = (fun A : SymMat(p) ↦ symProj p (cfc Real.log A.1)) ∘
            Cinv ∘ (toSymMatrix ∘ γ) := funext fun t ↦ by
          simp only [Function.comp_apply, ← hσ_coe t, L]; rfl
        rw [hcomp]
        exact ((contDiffOn_symLog p).of_le le_top).comp
          (Cinv.contDiff.comp_contDiffOn hγ_sym) fun t _ ↦ by
            change (Cinv (toSymMatrix (γ t))).1.PosDef; rw [← hσ_coe t]; exact (σ t).prop
      have hL0 : L 0 = 0 := Subtype.ext <| by
        have hσ0_pos : σ 0 = 1 := by
          change congr X.invSqrt.val X.invSqrt.prop.isUnit (γ 0) = 1
          rw [h0]; exact congr_invSqrt_self X
        have hσ0 : (σ 0).val = 1 := congrArg PosDefMatrix.val hσ0_pos
        rw [hL_coe 0, Submodule.coe_zero, hσ0,
          ← NormedSpace.exp_zero (𝔸 := Matrix (Fin p) (Fin p) ℝ)]
        exact IsHermitian.cfc_log_exp isHermitian_zero
      have hdist : edist X Y = ‖L 1 - L 0‖ₑ := by
        rw [hL0, sub_zero, ← ofReal_norm, edist_dist, norm_symMat_eq_frobNorm, hL_coe 1,
          ← dist_one_right_eq_frobNorm, dist_comm, ← congr_invSqrt_self X]
        simp only [σ, h1, dist_congr]
      rw [hdist, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      refine (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hL_diff zero_le_one).trans
        (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_)
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_tangent_sq_eq_traceMetric,
        norm_symMat_eq_frobNorm, frobNorm_sq]
      open scoped Matrix.Norms.L2Operator in
      let ιL : SymMat(p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        (Submodule.subtype (SymMat(p))).toContinuousLinearMap
      have hu : UniqueDiffWithinAt ℝ (Icc 0 1) t := uniqueDiffOn_Icc zero_lt_one t ht
      have hL_within : HasDerivWithinAt L (derivWithin L (Icc 0 1) t) (Icc 0 1) t :=
        (hL_diff.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hexp_L (s : ℝ) : NormedSpace.exp (ιL (L s)) = (σ s).val := by
        change NormedSpace.exp (L s).1 = (σ s).val; rw [hL_coe s, (σ s).prop.exp_cfc_log]
      have hσ_deriv : HasDerivWithinAt (fun s ↦ (σ s).val)
          (TauCeti.expFDeriv ℝ (L t).1 (derivWithin L (Icc 0 1) t).1) (Icc 0 1) t :=
        ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (x := ιL (L t))).comp_hasDerivWithinAt t
          (ιL.hasFDerivAt.comp_hasDerivWithinAt t hL_within)).congr
          (fun s _ ↦ (hexp_L s).symm) (hexp_L t).symm
      let W := tangentSpaceCastModel (SymModel(p)) (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) (SymModel(p)) γ (Icc 0 1) t (1 : ℝ))
      have hvel : derivWithin (toSymMatrix ∘ γ) (Icc 0 1) t = W := by
        have hd := TauCeti.Manifold.derivWithin_extChartAt_comp_curve
          ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
        rwa [TauCeti.Manifold.curveVelocityWithin_apply] at hd
      have hγ_within : HasDerivWithinAt (toSymMatrix ∘ γ) W (Icc 0 1) t :=
        hvel ▸ (hγ_sym.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hσ_deriv2 : HasDerivWithinAt (fun s ↦ (σ s).val) (ιL (Cinv W)) (Icc 0 1) t :=
        ((ιL.comp Cinv).hasFDerivAt.comp_hasDerivWithinAt t hγ_within).congr
          (fun s _ ↦ congrArg Subtype.val (hσ_coe s)) (congrArg Subtype.val (hσ_coe t))
      have hderiv_eq : TauCeti.expFDeriv ℝ (L t).1 (derivWithin L (Icc 0 1) t).1 = (Cinv W).1 :=
        (hσ_deriv.derivWithin hu).symm.trans (hσ_deriv2.derivWithin hu)
      have htr_eq : traceMetric ⟨NormedSpace.exp (L t).1,
            (selfAdjoint.isHermitian_coe (L t)).posDef_exp⟩
          (TauCeti.expFDeriv ℝ (L t).1 (derivWithin L (Icc 0 1) t).1)
          (TauCeti.expFDeriv ℝ (L t).1 (derivWithin L (Icc 0 1) t).1) =
          traceMetric (γ t) W.1 W.1 := by
        rw [show (⟨NormedSpace.exp (L t).1,
            (selfAdjoint.isHermitian_coe (L t)).posDef_exp⟩ : PosDefMatrix (Fin p)) = σ t from
            PosDefMatrix.ext (hexp_L t), hderiv_eq]
        have hσ_inv : (σ t).val⁻¹ = X.sqrt.val * (γ t).val⁻¹ * X.sqrt.val :=
          Matrix.inv_eq_right_inv <| by
            change (X.invSqrt.valᵀ * (γ t).val * X.invSqrt.val) * _ = 1
            rw [(isHermitian_iff_isSymm.mp X.invSqrt.prop.1).eq]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc X.invSqrt.val X.sqrt.val, invSqrt_mul_sqrt X, Matrix.one_mul,
              ← Matrix.mul_assoc (γ t).val (γ t).val⁻¹,
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (γ t).prop.isUnit),
              Matrix.one_mul, invSqrt_mul_sqrt X]
        rw [traceMetric_def, traceMetric_def, hσ_inv, coe_symTriple_same, coe_toSymMatrix]
        have hc : (X.sqrt.val * (γ t).val⁻¹ * X.sqrt.val) *
            (X.invSqrt.val * W.1 * X.invSqrt.val) =
            X.sqrt.val * (γ t).val⁻¹ * W.1 * X.invSqrt.val := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc X.sqrt.val X.invSqrt.val, sqrt_mul_invSqrt X, Matrix.one_mul]
        rw [Matrix.mul_assoc (_ * _), hc]
        calc
          (X.sqrt.val * (γ t).val⁻¹ * W.1 * X.invSqrt.val *
              (X.sqrt.val * (γ t).val⁻¹ * W.1 * X.invSqrt.val)).trace
              = (X.sqrt.val * ((γ t).val⁻¹ * W.1 * (γ t).val⁻¹ * W.1 * X.invSqrt.val)).trace := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc X.invSqrt.val X.sqrt.val, invSqrt_mul_sqrt X, Matrix.one_mul]
          _ = ((γ t).val⁻¹ * W.1 * (γ t).val⁻¹ * W.1).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc, invSqrt_mul_sqrt X,
                Matrix.mul_one]
      change frobNormSq _ ≤ traceMetric (γ t) W.1 W.1
      rw [← htr_eq]
      exact frobNormSq_le_traceMetric_expFDeriv (selfAdjoint.isHermitian_coe (L t))
        (selfAdjoint.isHermitian_coe (derivWithin L (Icc 0 1) t))
    · let γ := geodesic X Y
      have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (SymModel(p)) ω γ := by
        rw [← contMDiff_toSymMatrix_comp_iff, contMDiff_iff_contDiff]
        have heq : toSymMatrix ∘ γ = fun t : ℝ ↦ symProj p (X.val ^ (1 / 2 : ℝ) *
            NormedSpace.exp (t •
              cfc Real.log (X.val ^ (-(1 / 2 : ℝ)) * Y.val * X.val ^ (-(1 / 2 : ℝ)))) *
            X.val ^ (1 / 2 : ℝ)) :=
          funext fun t ↦ Subtype.ext (coe_symProj_of_isHermitian (geodesic X Y t).prop.1).symm
        rw [heq]
        exact contDiff_conj_exp _ _ _
      calc
        riemannianEDist (SymModel(p)) X Y ≤ pathELength (SymModel(p)) γ 0 1 :=
          riemannianEDist_le_pathELength ((hγ_smooth.of_le le_top).contMDiffOn)
            (geodesic_zero X Y) (geodesic_one X Y) zero_le_one
        _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (SymModel(p)) γ t (1 : ℝ)‖ₑ :=
          pathELength_eq_lintegral_mfderiv_Ioo
        _ = ∫⁻ _ in Ioo (0 : ℝ) 1, edist X Y := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [← ofReal_norm, edist_dist]; congr 1
          apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
          rw [norm_tangent_sq_eq_traceMetric]
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (SymModel(p)) γ t :=
            (hγ_smooth t).mdifferentiableAt (by simp)
          have hd := TauCeti.Manifold.derivWithin_extChartAt_comp_curve
            hmd.mdifferentiableWithinAt uniqueDiffWithinAt_univ
          rw [derivWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
            TauCeti.Manifold.curveVelocity_apply] at hd
          have hdiff : DifferentiableAt ℝ (toSymMatrix ∘ γ) t :=
            ((contMDiff_toSymMatrix_comp_iff.mpr hγ_smooth).contDiff.differentiable (by simp)) t
          open scoped Matrix.Norms.L2Operator in
          let ιL : SymMat(p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
            (Submodule.subtype (SymMat(p))).toContinuousLinearMap
          have hcomp := (ιL.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
          change deriv (fun s : ℝ ↦ (γ s).val) t = (deriv (toSymMatrix ∘ γ) t).1 at hcomp
          have hvel : (tangentSpaceCastModel (SymModel(p)) (γ t)
              (mfderiv 𝓘(ℝ, ℝ) (SymModel(p)) γ t (1 : ℝ))).1 =
              deriv (fun s : ℝ ↦ (γ s).val) t := by
            rw [hcomp]; exact congrArg Subtype.val hd.symm
          rw [hvel]; exact geodesic_speed X Y t
        _ = edist X Y := by simp

end PosDefMatrix

end Matrix
