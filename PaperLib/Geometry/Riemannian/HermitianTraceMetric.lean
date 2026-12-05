/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Instances.Matrix

/-!
# The Affine-Invariant Trace Metric on Complex Positive Definite Matrices

This module constructs the space `Matrix.HermMatrix n` of complex Hermitian matrices (kept
intentionally decoupled from `PaperLib.Optimization.Conic.Duality` and bridged isometrically
to `Matrix.HermFrobenius` and `Matrix.Norms.Frobenius`), its open positive definite cone
`Matrix.hermPosDefCone n`, and the smooth affine-invariant trace Riemannian metric
`g_P(U, V) = Re tr (P⁻¹ U P⁻¹ V)` on `Matrix.ComplexHadamard n`.

## Main declarations

* `Matrix.HermMatrix`: complex Hermitian `n × n` matrices with real Frobenius inner product,
  bridged via `Matrix.HermMatrix.frobNormSq_eq_frobenius_norm_sq` and
  `Matrix.HermMatrix.equivHermFrobenius`.
* `Matrix.HermMatrix.frobNormSq`, `Matrix.HermMatrix.frobNorm`: Frobenius norm on `Matrix n n ℂ`.
* `Matrix.hermPosDefCone`, `Matrix.convex_hermPosDefCone`, `Matrix.witness_hermPosDefCone_fin_two`,
  `Matrix.witness_not_mem_hermPosDefCone_fin_two`: the open convex positive definite cone and
  concrete `Fin 2` positive/negative witnesses.
* `Matrix.hermInv`, `Matrix.differentiableAt_hermInv`, `Matrix.fderiv_hermInv_apply`: smooth
  Hermitian matrix inversion and its directional derivative.
* `Matrix.hermTraceMetricForm`, `Matrix.hermTraceMetric`: smooth bilinear trace metric.
* `Matrix.ComplexHadamard`: `TauCeti.WithMetric (hermTraceMetric n)` with Riemannian,
  topological, and homotopy instances.

## Formalization notes
None.
-/

public section

noncomputable section

open Bundle Filter Manifold Matrix Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Manifold MatrixOrder Topology

/-! ### 1. Hermitian Matrix Real Inner Product Space & Open Positive Definite Cone -/

namespace Matrix

/-- Complex Hermitian `n × n` matrices, packaged as a dedicated structure intentionally decoupled
from `PaperLib.Optimization.Conic.Duality` (analogous to `Matrix.SymMatrix` in
`PositiveDefiniteHadamard`) so its real Frobenius inner product space structure carries no diamond
with scoped operator norms on `Matrix n n ℂ`. Isometric and norm bridges to
`Matrix.HermFrobenius` and `Matrix.Norms.Frobenius` are provided by
`HermMatrix.equivHermFrobenius` and `HermMatrix.frobNormSq_eq_frobenius_norm_sq`. -/
@[ext]
structure HermMatrix (n : Type*) where
  /-- The underlying `n × n` complex matrix. -/
  val : Matrix n n ℂ
  /-- Hermiticity condition `valᴴ = val`. -/
  isHerm : val.IsHermitian

namespace HermMatrix

section Algebraic

variable {n : Type*}

/-- The inclusion `HermMatrix n → Matrix n n ℂ` is injective. -/
theorem val_injective : Function.Injective (HermMatrix.val : HermMatrix n → Matrix n n ℂ) :=
  fun _ _ h ↦ HermMatrix.ext h

/-- Zero Hermitian matrix. -/
instance instZero : Zero (HermMatrix n) := ⟨⟨0, isHermitian_zero⟩⟩

/-- Identity Hermitian matrix. -/
instance instOne [DecidableEq n] : One (HermMatrix n) := ⟨⟨1, isHermitian_one⟩⟩

/-- Entrywise sum of two Hermitian matrices. -/
instance instAdd : Add (HermMatrix n) := ⟨fun A B ↦ ⟨A.val + B.val, A.isHerm.add B.isHerm⟩⟩

/-- Entrywise negation of a Hermitian matrix. -/
instance instNeg : Neg (HermMatrix n) := ⟨fun A ↦ ⟨-A.val, A.isHerm.neg⟩⟩

/-- Entrywise difference of two Hermitian matrices. -/
instance instSub : Sub (HermMatrix n) := ⟨fun A B ↦ ⟨A.val - B.val, A.isHerm.sub B.isHerm⟩⟩

/-- Natural scalar multiplication on `HermMatrix n`. -/
instance instSMulNat : SMul ℕ (HermMatrix n) := ⟨fun k A ↦ ⟨k • A.val, by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, A.isHerm.eq]⟩⟩

/-- Integer scalar multiplication on `HermMatrix n`. -/
instance instSMulInt : SMul ℤ (HermMatrix n) := ⟨fun k A ↦ ⟨k • A.val, by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, A.isHerm.eq]⟩⟩

/-- Real scalar multiplication on `HermMatrix n`. -/
instance instSMulReal : SMul ℝ (HermMatrix n) := ⟨fun c A ↦ ⟨c • A.val, by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, A.isHerm.eq]⟩⟩

@[simp] theorem val_zero : (0 : HermMatrix n).val = 0 := rfl

@[simp] theorem val_one [DecidableEq n] : (1 : HermMatrix n).val = 1 := rfl

@[simp] theorem val_add (A B : HermMatrix n) : (A + B).val = A.val + B.val := rfl

@[simp] theorem val_neg (A : HermMatrix n) : (-A).val = -A.val := rfl

@[simp] theorem val_sub (A B : HermMatrix n) : (A - B).val = A.val - B.val := rfl

@[simp] theorem val_smul (c : ℝ) (A : HermMatrix n) : (c • A).val = c • A.val := rfl

/-- Additive commutative group structure on `HermMatrix n`. -/
instance instAddCommGroup : AddCommGroup (HermMatrix n) := val_injective.addCommGroup
  HermMatrix.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `HermMatrix n`. -/
instance instModuleReal : Module ℝ (HermMatrix n) := val_injective.module ℝ
  { toFun := HermMatrix.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- For any square complex matrix `M`, `(1 / 2 : ℝ) • (M + Mᴴ)` is Hermitian. -/
theorem isHermitian_hermitianize (M : Matrix n n ℂ) :
    ((1 / 2 : ℝ) • (M + Mᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

/-- Hermitianization of an arbitrary square complex matrix: `M ↦ (1 / 2) • (M + Mᴴ)`. -/
def hermitianize (M : Matrix n n ℂ) : HermMatrix n :=
  ⟨(1 / 2 : ℝ) • (M + Mᴴ), isHermitian_hermitianize M⟩

/-- Unfolding formula for `HermMatrix.hermitianize`. -/
theorem hermitianize_def (M : Matrix n n ℂ) :
    hermitianize M = ⟨(1 / 2 : ℝ) • (M + Mᴴ), isHermitian_hermitianize M⟩ := by rfl

@[simp] theorem val_hermitianize (M : Matrix n n ℂ) :
    (hermitianize M).val = (1 / 2 : ℝ) • (M + Mᴴ) := by
  rw [hermitianize_def]

/-- If `M` is already Hermitian, Hermitianization leaves its underlying matrix unchanged. -/
theorem val_hermitianize_of_isHermitian {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (hermitianize M).val = M := by
  ext i j
  have hji : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  rw [val_hermitianize]; simp [Complex.real_smul, hji]; ring

@[simp] theorem hermitianize_val (A : HermMatrix n) : hermitianize A.val = A :=
  HermMatrix.ext (val_hermitianize_of_isHermitian A.isHerm)

end Algebraic

section InnerProduct

variable {n : Type*} [Fintype n]

/-- Squared Frobenius norm of a complex `n × n` matrix: `∑ i, ∑ j, Complex.normSq (A i j)`. -/
def frobNormSq (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

/-- Unfolding formula for `HermMatrix.frobNormSq`. -/
theorem frobNormSq_def (A : Matrix n n ℂ) :
    frobNormSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by rfl

/-- Frobenius norm of a complex `n × n` matrix: `√(frobNormSq A)`. -/
def frobNorm (A : Matrix n n ℂ) : ℝ := √(frobNormSq A)

/-- Unfolding formula for `HermMatrix.frobNorm`. -/
theorem frobNorm_def (A : Matrix n n ℂ) : frobNorm A = √(frobNormSq A) := by rfl

@[simp] theorem frobNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ frobNorm A := by
  rw [frobNorm_def]; exact Real.sqrt_nonneg _

@[simp] theorem frobNormSq_nonneg (A : Matrix n n ℂ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp] theorem frobNorm_sq (A : Matrix n n ℂ) : frobNorm A ^ 2 = frobNormSq A := by
  rw [frobNorm_def]; exact Real.sq_sqrt (frobNormSq_nonneg A)

@[simp] theorem frobNorm_zero : frobNorm (0 : Matrix n n ℂ) = 0 := by
  simp [frobNorm_def, frobNormSq_def]

@[simp] theorem frobNorm_neg (A : Matrix n n ℂ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def, frobNormSq_def]

/-- Vanishing equivalence for `HermMatrix.frobNorm`. -/
theorem frobNorm_eq_zero_iff (A : Matrix n n ℂ) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_def]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp h i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j))

/-- Trace representation of the squared Frobenius norm: `frobNormSq A = Re tr (Aᴴ * A)`. -/
theorem frobNormSq_eq_re_trace_conjTranspose_mul (A : Matrix n n ℂ) :
    frobNormSq A = Complex.re ((Aᴴ * A).trace) := by
  have haux (z : ℂ) : Complex.re (star z * z) = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  rw [frobNormSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, haux]
  exact Finset.sum_comm

private lemma val_mul_self_re_trace (A : HermMatrix n) :
    Complex.re ((A.val * A.val).trace) = frobNormSq A.val := by
  rw [show A.val * A.val = A.valᴴ * A.val by rw [A.isHerm.eq]]
  exact (frobNormSq_eq_re_trace_conjTranspose_mul A.val).symm

/-- Real Frobenius inner product core on `HermMatrix n`, given by
`⟪A, B⟫ = Complex.re ((A.val * B.val).trace)`. -/
instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (HermMatrix n) where
  inner A B := Complex.re ((A.val * B.val).trace)
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial, Matrix.trace_mul_comm A.val B.val]
  add_left _ _ _ := by simp [Matrix.add_mul, Matrix.trace_add]
  smul_left _ _ _ := by simp [smul_mul_assoc, Matrix.trace_smul]
  re_inner_nonneg A := by
    rw [RCLike.re_to_real, val_mul_self_re_trace]; exact frobNormSq_nonneg A.val
  definite A h := by
    have htr : Complex.re ((A.val * A.val).trace) = 0 := h
    rw [val_mul_self_re_trace, frobNormSq_def] at htr; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp htr i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j))

/-- The Frobenius normed additive commutative group structure on `HermMatrix n`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HermMatrix n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- The Frobenius inner product space structure on `HermMatrix n`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (HermMatrix n) :=
  InnerProductSpace.ofCore _

/-- The real Frobenius inner product on `HermMatrix n` equals
`Complex.re ((A.val * B.val).trace)`. -/
@[simp, grind =] theorem inner_eq_re_trace (A B : HermMatrix n) :
    inner ℝ A B = Complex.re ((A.val * B.val).trace) := rfl

/-- The squared Frobenius norm on `HermMatrix n` equals
`∑ i, ∑ j, Complex.normSq (A.val i j)`. -/
theorem norm_sq_eq_sum_normSq (A : HermMatrix n) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A.val i j) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_re_trace, val_mul_self_re_trace, frobNormSq_def]

/-- The Frobenius norm on `HermMatrix n` agrees with `HermMatrix.frobNorm A.val`. -/
theorem norm_eq_frobNorm (A : HermMatrix n) : ‖A‖ = frobNorm A.val := by
  rw [frobNorm_def, frobNormSq_def, ← norm_sq_eq_sum_normSq, Real.sqrt_sq (norm_nonneg A)]

/-- The `(i, j)` complex matrix entry as a continuous `ℝ`-linear map `HermMatrix n →L[ℝ] ℂ`. -/
@[expose] def entryCLM (i j : n) : HermMatrix n →L[ℝ] ℂ := LinearMap.mkContinuous
  { toFun := fun A ↦ A.val i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  1 fun A ↦ by
    change ‖A.val i j‖ ≤ 1 * ‖A‖
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (A.val i j)), ← Real.sqrt_sq (norm_nonneg A)]
    refine Real.sqrt_le_sqrt ?_
    rw [← Complex.normSq_eq_norm_sq, norm_sq_eq_sum_normSq]
    exact (Finset.single_le_sum (f := fun b ↦ Complex.normSq (A.val i b))
        (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b, Complex.normSq (A.val a b))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))

/-- Unfolding formula for the underlying function of `HermMatrix.entryCLM`. -/
theorem entryCLM_def (i j : n) :
    (entryCLM i j : HermMatrix n → ℂ) = fun A ↦ A.val i j := by rfl

@[simp] theorem entryCLM_apply (i j : n) (A : HermMatrix n) : entryCLM i j A = A.val i j := by rfl

/-- Real part of the `(i, j)` matrix entry as a continuous `ℝ`-linear functional
on `HermMatrix n`. -/
def entryReCLM (i j : n) : HermMatrix n →L[ℝ] ℝ := Complex.reCLM.comp (entryCLM i j)

/-- Unfolding formula for `HermMatrix.entryReCLM`. -/
theorem entryReCLM_def (i j : n) : entryReCLM i j = Complex.reCLM.comp (entryCLM i j) := by rfl

@[simp] theorem entryReCLM_apply (i j : n) (A : HermMatrix n) :
    entryReCLM i j A = (A.val i j).re := by
  rw [entryReCLM_def]; simp

/-- Imaginary part of the `(i, j)` matrix entry as a continuous `ℝ`-linear functional. -/
def entryImCLM (i j : n) : HermMatrix n →L[ℝ] ℝ := Complex.imCLM.comp (entryCLM i j)

/-- Unfolding formula for `HermMatrix.entryImCLM`. -/
theorem entryImCLM_def (i j : n) : entryImCLM i j = Complex.imCLM.comp (entryCLM i j) := by rfl

@[simp] theorem entryImCLM_apply (i j : n) (A : HermMatrix n) :
    entryImCLM i j A = (A.val i j).im := by
  rw [entryImCLM_def]; simp

/-- The underlying matrix map `HermMatrix.val : HermMatrix n → Matrix n n ℂ` is continuous. -/
theorem continuous_val : Continuous (HermMatrix.val : HermMatrix n → Matrix n n ℂ) :=
  continuous_matrix fun i j ↦ by
    rw [show (fun A : HermMatrix n ↦ A.val i j) = ⇑(entryCLM i j) from
      funext fun A ↦ (entryCLM_apply i j A).symm]
    exact (entryCLM i j).continuous

/-- `HermMatrix n` is finite-dimensional over `ℝ` for any finite index type `n`. -/
instance instFiniteDimensional {m : Type*} [Finite m] : FiniteDimensional ℝ (HermMatrix m) :=
  let : Fintype m := Fintype.ofFinite m
  let φ : HermMatrix m →ₗ[ℝ] (m × m → ℂ) :=
    { toFun := fun A p ↦ A.val p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  FiniteDimensional.of_injective φ fun _ _ h ↦ HermMatrix.ext <| Matrix.ext fun i j ↦
    congrFun h (i, j)

/-- Hermitianization of `n → n → ℂ` as a continuous `ℝ`-linear map into `HermMatrix n`. -/
def hermitianizeCLM : (n → n → ℂ) →L[ℝ] HermMatrix n := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ hermitianize (Matrix.of M),
    map_add' := fun M N ↦ by ext i j; simp [val_hermitianize]; ring,
    map_smul' := fun (c : ℝ) M ↦ by ext i j; simp [val_hermitianize, Complex.real_smul]; ring }

/-- Unfolding formula for the underlying function of `HermMatrix.hermitianizeCLM`. -/
theorem hermitianizeCLM_def :
    (hermitianizeCLM : (n → n → ℂ) → HermMatrix n) = fun M ↦ hermitianize (Matrix.of M) := by
  ext M i j; rw [hermitianizeCLM]; rfl

@[simp] theorem hermitianizeCLM_apply (M : n → n → ℂ) :
    hermitianizeCLM M = hermitianize (Matrix.of M) :=
  congrFun hermitianizeCLM_def M

open scoped Matrix.Norms.Frobenius in
/-- `HermMatrix.frobNormSq A` equals the squared Frobenius norm `‖A‖ ^ 2` under
`Matrix.Norms.Frobenius` (the norm associated with `Matrix.frobeniusInnerProductSpace`). -/
theorem frobNormSq_eq_frobenius_norm_sq (A : Matrix n n ℂ) :
    frobNormSq A = ‖A‖ ^ 2 := by
  rw [frobNormSq_def, Matrix.frobenius_norm_sq_eq_sum_normSq]

open scoped Matrix.Norms.Frobenius in
/-- `HermMatrix.frobNorm A` agrees with the scoped Frobenius norm `‖A‖` under
`Matrix.Norms.Frobenius`. -/
theorem frobNorm_eq_frobenius_norm (A : Matrix n n ℂ) : frobNorm A = ‖A‖ := by
  rw [frobNorm_def, frobNormSq_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

open scoped Matrix.Norms.Frobenius in
/-- The real Frobenius inner product on `HermMatrix n` agrees with the real part of the
`Matrix.frobeniusInnerProductSpace` inner product on `Matrix n n ℂ`. -/
theorem inner_eq_frobenius_inner (A B : HermMatrix n) :
    inner ℝ A B = (inner ℂ A.val B.val).re := by
  rw [inner_eq_re_trace, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, A.isHerm.eq]

/-- Isometric `ℝ`-linear equivalence bridging `HermMatrix n` to the canonical conic-duality
space `Matrix.HermFrobenius n` of complex Hermitian matrices. -/
def equivHermFrobenius : HermMatrix n ≃ₗᵢ[ℝ] Matrix.HermFrobenius n where
  toFun A := Matrix.HermFrobenius.ofIsHermitian A.val A.isHerm
  invFun X := ⟨X.toMatrix, X.isHermitian_toMatrix⟩
  left_inv A := by ext i j; rfl
  right_inv X := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  norm_map' A := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Matrix.HermFrobenius.norm_sq_eq_sum_normSq, norm_sq_eq_sum_normSq]
    rfl

/-- Unfolding formula for the underlying function of `HermMatrix.equivHermFrobenius`. -/
theorem equivHermFrobenius_def :
    (equivHermFrobenius : HermMatrix n → Matrix.HermFrobenius n) =
      fun A ↦ Matrix.HermFrobenius.ofIsHermitian A.val A.isHerm := by
  ext1 A; rw [equivHermFrobenius]; rfl

@[simp] theorem equivHermFrobenius_apply (A : HermMatrix n) :
    equivHermFrobenius A = Matrix.HermFrobenius.ofIsHermitian A.val A.isHerm := by
  rw [equivHermFrobenius]; rfl

@[simp] theorem equivHermFrobenius_symm_apply (X : Matrix.HermFrobenius n) :
    equivHermFrobenius.symm X = ⟨X.toMatrix, X.isHermitian_toMatrix⟩ := by
  rw [equivHermFrobenius]; rfl

/-- Underlying matrix of `equivHermFrobenius A`. -/
theorem toMatrix_equivHermFrobenius (A : HermMatrix n) :
    (equivHermFrobenius A).toMatrix = A.val := by
  rw [equivHermFrobenius_apply, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

/-- Underlying matrix of `equivHermFrobenius.symm X`. -/
theorem val_equivHermFrobenius_symm (X : Matrix.HermFrobenius n) :
    (equivHermFrobenius.symm X).val = X.toMatrix := by
  rw [equivHermFrobenius_symm_apply]

end InnerProduct

end HermMatrix

section PosDefCone

variable (n : Type*) [Fintype n]

/-- The open cone of complex Hermitian positive definite `n × n` matrices in `HermMatrix n`. -/
def hermPosDefCone : Opens (HermMatrix n) where
  carrier := {P : HermMatrix n | P.val.PosDef}
  is_open' := by
    have hset : {P : HermMatrix n | P.val.PosDef} = HermMatrix.val ⁻¹' {M : Matrix n n ℂ |
        ∀ x : n → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
      ext P; rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      refine ⟨fun hP x hx ↦ hP.re_dotProduct_pos hx, fun hpos ↦
        Matrix.PosDef.of_dotProduct_mulVec_pos P.isHerm fun x hx ↦
          RCLike.pos_iff.mpr ⟨hpos x hx, P.isHerm.im_star_dotProduct_mulVec_self x⟩⟩
    rw [hset]
    exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℂ)).preimage
      HermMatrix.continuous_val

variable {n}

/-- Unfolding formula for the carrier set of `hermPosDefCone n`. -/
theorem hermPosDefCone_def :
    (hermPosDefCone n : Set (HermMatrix n)) = {P : HermMatrix n | P.val.PosDef} := by rfl

@[simp, grind =]
theorem mem_hermPosDefCone_iff {P : HermMatrix n} : P ∈ hermPosDefCone n ↔ P.val.PosDef := Iff.rfl

/-- The complex positive definite cone `hermPosDefCone n` is convex in `HermMatrix n`. -/
theorem convex_hermPosDefCone : Convex ℝ (hermPosDefCone n : Set (HermMatrix n)) :=
  convex_iff_forall_pos.mpr fun _ hP _ hQ _ _ ha hb _ ↦ (hP.smul ha).add (hQ.smul hb)

/-- The identity matrix shows `hermPosDefCone n` is nonempty. -/
instance instNonemptyHermPosDefCone : Nonempty (hermPosDefCone n) := by
  classical exact ⟨1, Matrix.PosDef.one⟩

/-- Convexity makes `hermPosDefCone n` a contractible topological space. -/
instance instContractibleSpaceHermPosDefCone : ContractibleSpace (hermPosDefCone n) := by
  classical exact convex_hermPosDefCone.contractibleSpace ⟨1, Matrix.PosDef.one⟩

/-- Contractibility makes `hermPosDefCone n` simply connected. -/
instance instSimplyConnectedSpaceHermPosDefCone : SimplyConnectedSpace (hermPosDefCone n) :=
  SimplyConnectedSpace.ofContractible _

/-- Subspace separation of `hermPosDefCone n` inside the metric space `HermMatrix n`. -/
instance instT3SpaceHermPosDefCone : T3Space (hermPosDefCone n) := Subtype.t3Space

/-- Concrete `Fin 2` non-diagonal complex positive-definite witness:
`P = [[2, i], [-i, 2]]` lies in `hermPosDefCone (Fin 2)` with `P 0 1 = Complex.I ≠ 0`. -/
theorem witness_hermPosDefCone_fin_two :
    ∃ P : HermMatrix (Fin 2), P ∈ hermPosDefCone (Fin 2) ∧
      P.val 0 0 = 2 ∧ P.val 0 1 = Complex.I ∧ P.val 1 0 = -Complex.I ∧ P.val 1 1 = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then Complex.I else -Complex.I
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hPD : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
    refine RCLike.pos_iff.mpr ⟨?_, hA.im_star_dotProduct_mulVec_self x⟩
    have hnz : (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 > 0 := by
      have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases h01 with h0 | h1
      · have : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply]; exact Complex.normSq_pos.mpr h0
        linarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
      · have : 0 < (x 1).re ^ 2 + (x 1).im ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply]; exact Complex.normSq_pos.mpr h1
        linarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
    have hre : (star x ⬝ᵥ A *ᵥ x).re =
        ((x 0).re - (x 1).im) ^ 2 + ((x 0).im + (x 1).re) ^ 2 +
          ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
      ring
    change 0 < (star x ⬝ᵥ A *ᵥ x).re
    rw [hre]
    linarith [sq_nonneg ((x 0).re - (x 1).im), sq_nonneg ((x 0).im + (x 1).re)]
  exact ⟨⟨A, hA⟩, mem_hermPosDefCone_iff.mpr hPD, by simp [A], by simp [A], by simp [A],
    by simp [A]⟩

/-- Concrete `Fin 2` negative witness: the indefinite Hermitian matrix `diag(1, -1)`
(and its negation) fails to belong to `hermPosDefCone (Fin 2)`. -/
theorem witness_not_mem_hermPosDefCone_fin_two :
    ∃ Q : HermMatrix (Fin 2),
      Q.val = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), -1] i : ℝ) : ℂ)) ∧
      Q ∉ hermPosDefCone (Fin 2) ∧ -Q ∉ hermPosDefCone (Fin 2) := by
  let d : Fin 2 → ℂ := fun i ↦ ((![(1 : ℝ), -1] i : ℝ) : ℂ)
  have hQ : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun i ↦ by fin_cases i <;> simp [d])
  let Q : HermMatrix (Fin 2) := ⟨Matrix.diagonal d, hQ⟩
  refine ⟨Q, rfl, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := (mem_hermPosDefCone_iff.mp hmem).re_dotProduct_pos
      (x := ![0, 1]) (fun h0 ↦ one_ne_zero (congrFun h0 1))
    simp [Q, d, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1
    linarith
  · have h0 := (mem_hermPosDefCone_iff.mp hmem).re_dotProduct_pos
      (x := ![1, 0]) (fun h0 ↦ one_ne_zero (congrFun h0 0))
    simp [Q, d, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0
    linarith

end PosDefCone

/-! ### 2. Trace Riemannian Metric & `ComplexHadamard` -/

section TraceMetricForm

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma det_ne_zero_of_posDef {M : Matrix n n ℂ} (hM : M.PosDef) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero

/-- Hermitian matrix inverse on `HermMatrix n`, preserving Hermiticity unconditionally. -/
def hermInv (P : HermMatrix n) : HermMatrix n := ⟨P.val⁻¹, P.isHerm.inv⟩

/-- Unfolding formula for `hermInv`. -/
theorem hermInv_def (P : HermMatrix n) :
    hermInv P = ⟨P.val⁻¹, P.isHerm.inv⟩ := by rfl

@[simp]
theorem val_hermInv (P : HermMatrix n) : (hermInv P).val = P.val⁻¹ := by rw [hermInv]

private lemma contDiffAt_hermMatrix_inv_entry {P : HermMatrix n} (hdet : P.val.det ≠ 0) (i j : n) :
    ContDiffAt ℝ ω (fun Q : HermMatrix n ↦ Q.val⁻¹ i j) P := by
  have hcoord : ∀ a b : n, ContDiff ℝ ω (fun Q : HermMatrix n ↦ Q.val a b) := fun a b ↦ by
    rw [show (fun Q : HermMatrix n ↦ Q.val a b) = ⇑(HermMatrix.entryCLM a b) from
      funext fun Q ↦ (HermMatrix.entryCLM_apply a b Q).symm]
    exact (HermMatrix.entryCLM a b).contDiff
  have hadj_sm : ContDiff ℝ ω (fun Q : HermMatrix n ↦ Q.val.adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hcoord k l
  rw [show (fun Q : HermMatrix n ↦ Q.val⁻¹ i j) =
      fun Q : HermMatrix n ↦ Q.val.det⁻¹ * Q.val.adjugate i j from
    funext fun Q ↦ by simp [Matrix.inv_def, smul_eq_mul]]
  exact ((ContDiff.matrix_det hcoord).contDiffAt.inv hdet).mul hadj_sm.contDiffAt

private def hermInvDeriv (P : HermMatrix n) : HermMatrix n →L[ℝ] HermMatrix n :=
  HermMatrix.hermitianizeCLM.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun W : HermMatrix n ↦ (-P.val⁻¹ * W.val * P.val⁻¹) i j,
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, add_comm],
        map_smul' := fun (c : ℝ) _ ↦ by simp [Complex.real_smul] })

private lemma hasFDerivAt_hermInv {P : HermMatrix n} (hdet : P.val.det ≠ 0) :
    HasFDerivAt hermInv (hermInvDeriv P) P := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P.val).2 hdet.isUnit
  have hu' : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = P.val⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have hambient : HasFDerivAt (Ring.inverse (M₀ := Matrix n n ℂ))
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) P.val⁻¹ P.val⁻¹) P.val := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u; rwa [hu', hu] at h
  let valOp : HermMatrix n →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    { toFun := HermMatrix.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let matToHerm : Matrix n n ℂ →L[ℝ] HermMatrix n := HermMatrix.hermitianizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ LinearMap.mkContinuous
      { toFun := fun A : Matrix n n ℂ ↦ A i j, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
        rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j)
  have hherm_ev : (fun Q ↦ matToHerm (Ring.inverse (valOp Q))) =ᶠ[𝓝 P] hermInv := by
    filter_upwards [(Continuous.matrix_det HermMatrix.continuous_val).continuousAt.eventually_ne
      hdet] with Q hQ
    obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det Q.val).2 hQ.isUnit
    have hv' : Ring.inverse (valOp Q) = Q.val⁻¹ := by
      change Ring.inverse Q.val = Q.val⁻¹; rw [← hv, Ring.inverse_unit, Matrix.coe_units_inv]
    ext i j
    change (HermMatrix.hermitianize (Matrix.of fun i j ↦ (Ring.inverse (valOp Q)) i j)).val i j =
      Q.val⁻¹ i j
    rw [hv', show Matrix.of (fun i j ↦ Q.val⁻¹ i j) = Q.val⁻¹ from rfl,
      HermMatrix.val_hermitianize_of_isHermitian Q.isHerm.inv]
  refine (matToHerm.hasFDerivAt.comp P (hambient.comp P valOp.hasFDerivAt)).congr_of_eventuallyEq
    hherm_ev.symm |>.congr_fderiv ?_
  ext W i j; dsimp only [hermInvDeriv, matToHerm, valOp]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    HermMatrix.hermitianizeCLM_apply]
  congr 3; ext a b; simp; rfl

/-- Invertible Hermitian matrices have differentiable inversion map `hermInv`. -/
theorem differentiableAt_hermInv {P : HermMatrix n} (hdet : P.val.det ≠ 0) :
    DifferentiableAt ℝ hermInv P :=
  (hasFDerivAt_hermInv hdet).differentiableAt

/-- Directional derivative of `hermInv` at an invertible Hermitian matrix `P`:
`D(hermInv)(P)(W) = -P⁻¹ W P⁻¹`. -/
theorem fderiv_hermInv_apply {P : HermMatrix n} (hdet : P.val.det ≠ 0) (W : HermMatrix n) :
    (fderiv ℝ hermInv P W).val = -P.val⁻¹ * W.val * P.val⁻¹ := by
  rw [(hasFDerivAt_hermInv hdet).fderiv]
  have hL : (-P.val⁻¹ * W.val * P.val⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.neg_mul, Matrix.neg_mul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P.isHerm.inv.eq,
      W.isHerm.eq, Matrix.mul_assoc]
  rw [show hermInvDeriv P W = HermMatrix.hermitianize (-P.val⁻¹ * W.val * P.val⁻¹) from by
      change HermMatrix.hermitianizeCLM _ = _; rw [HermMatrix.hermitianizeCLM_apply]; congr 1,
    HermMatrix.val_hermitianize_of_isHermitian hL]

/-- Continuous `ℝ`-bilinear pairing `(U, V) ↦ Re tr (P⁻¹ U P⁻¹ V)` on `HermMatrix n`. -/
def hermTraceMetricForm (P : HermMatrix n) : HermMatrix n →L[ℝ] HermMatrix n →L[ℝ] ℝ :=
  ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
    ((P.val⁻¹ i j * P.val⁻¹ k l).re •
        ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryReCLM l i) -
          (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryImCLM l i)) -
      (P.val⁻¹ i j * P.val⁻¹ k l).im •
        ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryImCLM l i) +
          (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryReCLM l i)))

/-- Unfolding formula for `hermTraceMetricForm`. -/
theorem hermTraceMetricForm_def (P : HermMatrix n) :
    hermTraceMetricForm P = ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      ((P.val⁻¹ i j * P.val⁻¹ k l).re •
          ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryReCLM l i) -
            (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryImCLM l i)) -
        (P.val⁻¹ i j * P.val⁻¹ k l).im •
          ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryImCLM l i) +
            (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryReCLM l i))) := by
  rw [hermTraceMetricForm]

@[simp, grind =] theorem hermTraceMetricForm_apply (P U V : HermMatrix n) :
    hermTraceMetricForm P U V = Complex.re ((P.val⁻¹ * U.val * P.val⁻¹ * V.val).trace) := by
  rw [hermTraceMetricForm_def]
  simp only [sum_apply, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, HermMatrix.entryReCLM_apply,
    HermMatrix.entryImCLM_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Complex.re_sum, Complex.mul_re, Complex.mul_im]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetry of the trace metric bilinear form on `HermMatrix n`. -/
theorem hermTraceMetricForm_symm (P U V : HermMatrix n) :
    hermTraceMetricForm P U V = hermTraceMetricForm P V U := by
  have hP : P.val⁻¹ᴴ = P.val⁻¹ := P.isHerm.inv.eq
  rw [hermTraceMetricForm_apply, hermTraceMetricForm_apply]
  have hconj : ((P.val⁻¹ * U.val * P.val⁻¹ * V.val).trace) =
      star ((P.val⁻¹ * V.val * P.val⁻¹ * U.val).trace) := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hP, U.isHerm.eq, V.isHerm.eq, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [hconj]; simp

private lemma isHermitian_rpow {P : Matrix n n ℂ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma rpow_neg_half_sq {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = P⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    ← hP.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hP.isUnit.unit, Matrix.coe_units_inv]

private lemma rpow_half_conj_invSqrt_cancel {P : Matrix n n ℂ} (hP : P.PosDef)
    (A : Matrix n n ℂ) :
    P ^ (1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ)) * A * P ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) = A := by
  open scoped Matrix.Norms.L2Operator in
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (1 / 2 : ℝ)) (P ^ (-(1 / 2 : ℝ))),
    CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive, Matrix.one_mul,
    CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hP.isStrictlyPositive, Matrix.mul_one]

/-- Norm-squared formula for the trace metric bilinear form:
`Re tr (P⁻¹ U P⁻¹ U) = frobNormSq (P^(-1/2) U P^(-1/2))`. -/
theorem hermTraceMetricForm_self_eq_frobNormSq {P : Matrix n n ℂ} (hP : P.PosDef)
    (U : HermMatrix n) :
    Complex.re ((P⁻¹ * U.val * P⁻¹ * U.val).trace) =
      HermMatrix.frobNormSq (P ^ (-(1 / 2 : ℝ)) * U.val * P ^ (-(1 / 2 : ℝ))) := by
  let S : Matrix n n ℂ := P ^ (-(1 / 2 : ℝ))
  have hS : Sᴴ = S := (isHermitian_rpow hP (-(1 / 2 : ℝ))).eq
  have hA : (S * U.val * S)ᴴ = S * U.val * S := by
    simp only [Matrix.conjTranspose_mul, hS, U.isHerm.eq, Matrix.mul_assoc]
  rw [← rpow_neg_half_sq hP, HermMatrix.frobNormSq_eq_re_trace_conjTranspose_mul, hA]
  congr 1
  calc (S * S * U.val * (S * S) * U.val).trace
      = (S * (S * U.val * S * S * U.val)).trace := by simp only [Matrix.mul_assoc]
    _ = (S * U.val * S * S * U.val * S).trace := Matrix.trace_mul_comm _ _
    _ = (S * U.val * S * (S * U.val * S)).trace := by simp only [Matrix.mul_assoc]

/-- Positive definiteness of `hermTraceMetricForm P` for `P.val.PosDef`. -/
theorem hermTraceMetricForm_pos {P : HermMatrix n} (hP : P.val.PosDef) {U : HermMatrix n}
    (hU : U ≠ 0) : 0 < hermTraceMetricForm P U U := by
  rw [hermTraceMetricForm_apply, hermTraceMetricForm_self_eq_frobNormSq hP U]
  let A := P.val ^ (-(1 / 2 : ℝ)) * U.val * P.val ^ (-(1 / 2 : ℝ))
  have hA0 : A ≠ 0 := fun h0 ↦ hU <| HermMatrix.ext <| by
    have hmul := congrArg (fun M ↦ P.val ^ (1 / 2 : ℝ) * M * P.val ^ (1 / 2 : ℝ)) h0
    simp only [Matrix.zero_mul, Matrix.mul_zero] at hmul
    exact (rpow_half_conj_invSqrt_cancel hP U.val).symm.trans hmul
  rw [← HermMatrix.frobNorm_sq]
  exact sq_pos_iff.mpr ((HermMatrix.frobNorm_eq_zero_iff A).not.mpr hA0)

private lemma contDiffAt_hermTraceMetricForm {P : HermMatrix n} (hdet : P.val.det ≠ 0) :
    ContDiffAt ℝ ∞ hermTraceMetricForm P := by
  rw [show hermTraceMetricForm = fun Q : HermMatrix n ↦ ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      ((Q.val⁻¹ i j * Q.val⁻¹ k l).re •
          ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryReCLM l i) -
            (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryImCLM l i)) -
        (Q.val⁻¹ i j * Q.val⁻¹ k l).im •
          ((HermMatrix.entryReCLM j k).smulRight (HermMatrix.entryImCLM l i) +
            (HermMatrix.entryImCLM j k).smulRight (HermMatrix.entryReCLM l i)))
    from funext fun Q ↦ hermTraceMetricForm_def Q]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun l _ ↦ ?_
  have hmul : ContDiffAt ℝ ∞ (fun Q : HermMatrix n ↦ Q.val⁻¹ i j * Q.val⁻¹ k l) P :=
    ((contDiffAt_hermMatrix_inv_entry hdet i j).of_le le_top).mul
      ((contDiffAt_hermMatrix_inv_entry hdet k l).of_le le_top)
  exact ((Complex.reCLM.contDiff.contDiffAt.comp P hmul).smul contDiffAt_const).sub
    ((Complex.imCLM.contDiff.contDiffAt.comp P hmul).smul contDiffAt_const)

private def hermTraceMetricBundleForm (Q : HermMatrix n) :
    TangentSpace 𝓘(ℝ, HermMatrix n) Q →L[ℝ] TangentSpace 𝓘(ℝ, HermMatrix n) Q →L[ℝ] ℝ :=
  (hermTraceMetricForm Q).bilinearComp (NormedSpace.fromTangentSpace Q).toContinuousLinearMap
    (NormedSpace.fromTangentSpace Q).toContinuousLinearMap

private lemma isVonNBounded_hermTraceMetric (P : hermPosDefCone n) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, HermMatrix n) P |
      restrictOpenTangentSpaceBilinear hermTraceMetricBundleForm (hermPosDefCone n) P v v < 1} := by
  refine (((hermTraceMetricForm P.1).isVonNBounded_setOf_lt_one_of_pos fun _ hv ↦
    hermTraceMetricForm_pos P.2 hv).image
      ((NormedSpace.fromTangentSpace (P : HermMatrix n)).symm.trans
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, HermMatrix n)) P).symm).toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨NormedSpace.fromTangentSpace (P : HermMatrix n)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, HermMatrix n)) P v), ?_, by
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_apply_apply]⟩
  rw [Set.mem_ofPred_eq, restrictOpenTangentSpaceBilinear_apply] at hv; exact hv

end TraceMetricForm

/-- The smooth affine-invariant trace Riemannian metric `g_P(U, V) = Re tr (P⁻¹ U P⁻¹ V)` on the
open complex positive definite cone `Matrix.hermPosDefCone n`. -/
def hermTraceMetric (n : Type*) [Fintype n] [DecidableEq n] :
    ContMDiffRiemannianMetric 𝓘(ℝ, HermMatrix n) ∞ (HermMatrix n)
      (fun P : hermPosDefCone n ↦ TangentSpace 𝓘(ℝ, HermMatrix n) P) where
  inner P := restrictOpenTangentSpaceBilinear hermTraceMetricBundleForm (hermPosDefCone n) P
  symm P _ _ := by
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply]
    exact hermTraceMetricForm_symm P.1 _ _
  pos P U hU := by
    rw [restrictOpenTangentSpaceBilinear_apply]
    exact hermTraceMetricForm_pos P.2
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, HermMatrix n)) P).map_ne_zero_iff.mpr hU)
  isVonNBounded := isVonNBounded_hermTraceMetric
  contMDiff P := by
    refine contMDiffAt_restrictOpenTangentSpaceBilinear (x := P) ?_; rw [contMDiffAt_section_iff]
    refine (contDiffAt_hermTraceMetricForm (det_ne_zero_of_posDef P.2)).contMDiffAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun Q ↦ ?_)
    ext U V; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := (P : HermMatrix n)) (x := Q) (by simp)]
    have hcc (Z : HermMatrix n) :
        tangentCoordChange 𝓘(ℝ, HermMatrix n) (P : HermMatrix n) Q Q Z = Z :=
      tangentCoordChange_self (I := 𝓘(ℝ, HermMatrix n)) (x := Q) (by simp)
    rw [hcc U, hcc V]; rfl

/-- Unfolding formula for `(hermTraceMetric n).inner`. -/
theorem hermTraceMetric_inner_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : hermPosDefCone n) (U V : TangentSpace 𝓘(ℝ, HermMatrix n) P) :
    (hermTraceMetric n).inner P U V = hermTraceMetricForm P.1
      (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P U)
      (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P V) := by
  rw [hermTraceMetric]
  change restrictOpenTangentSpaceBilinear hermTraceMetricBundleForm (hermPosDefCone n) P U V = _
  rw [restrictOpenTangentSpaceBilinear_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply]; rfl

/-- Pointwise inner-product unfolding for `hermTraceMetric`. -/
theorem hermTraceMetric_eq {n : Type*} [Fintype n] [DecidableEq n]
    (P : hermPosDefCone n) (U V : TangentSpace 𝓘(ℝ, HermMatrix n) P) :
    (hermTraceMetric n).inner P U V =
      Complex.re ((P.1.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P U).val *
        P.1.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P V).val).trace) := by
  rw [hermTraceMetric_inner_def, hermTraceMetricForm_apply]

@[simp, grind =] theorem hermTraceMetric_inner {n : Type*} [Fintype n] [DecidableEq n]
    (P : hermPosDefCone n) (U V : TangentSpace 𝓘(ℝ, HermMatrix n) P) :
    (hermTraceMetric n).inner P U V =
      Complex.re ((P.1.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P U).val *
        P.1.val⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P V).val).trace) :=
  hermTraceMetric_eq P U V

/-- The Hadamard Riemannian manifold of complex Hermitian `n × n` positive definite matrices
equipped with the affine-invariant trace metric `Re tr (P⁻¹ U P⁻¹ V)`. -/
abbrev ComplexHadamard (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  TauCeti.WithMetric (hermTraceMetric n)

section Instances

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Regular topological space instance on `ComplexHadamard n` pulled back from
`hermPosDefCone n`. -/
instance instRegularSpaceComplexHadamard : RegularSpace (ComplexHadamard n) :=
  (WithMetric.homeomorph (hermTraceMetric n)).isInducing.regularSpace

/-- `T0Space` instance on `ComplexHadamard n` pulled back from `hermPosDefCone n`. -/
instance instT0SpaceComplexHadamard : T0Space (ComplexHadamard n) :=
  (WithMetric.homeomorph (hermTraceMetric n)).isEmbedding.t0Space

/-- Contractibility of `ComplexHadamard n` inherited from `hermPosDefCone n`. -/
instance instContractibleSpaceComplexHadamard : ContractibleSpace (ComplexHadamard n) :=
  (WithMetric.homeomorph (hermTraceMetric n)).contractibleSpace

/-- Simple connectedness of `ComplexHadamard n` inherited from contractibility. -/
instance instSimplyConnectedSpaceComplexHadamard :
    SimplyConnectedSpace (ComplexHadamard n) :=
  SimplyConnectedSpace.ofContractible _

/-- The Riemannian metric space structure on `ComplexHadamard n` induced by `hermTraceMetric`,
sharing its manifold topology definitionally and avoiding `Subtype.pseudoMetricSpace`. -/
@[reducible] instance instMetricSpaceComplexHadamard :
    MetricSpace (ComplexHadamard n) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, HermMatrix n) (ComplexHadamard n)

/-- Riemannian manifold structure on `ComplexHadamard n` for `hermTraceMetric`. -/
instance instIsRiemannianManifoldComplexHadamard :
    IsRiemannianManifold 𝓘(ℝ, HermMatrix n) (ComplexHadamard n) := inferInstance

/-- Underlying Hermitian matrix of a point in `ComplexHadamard n`. -/
@[expose] def ComplexHadamard.herm (P : ComplexHadamard n) : HermMatrix n := P.ofWithMetric.1

/-- Unfolding formula for `ComplexHadamard.herm`. -/
theorem ComplexHadamard.herm_def (P : ComplexHadamard n) :
    P.herm = P.ofWithMetric.1 := by rfl

/-- Underlying `n × n` complex matrix of a point in `ComplexHadamard n`. -/
@[expose] def ComplexHadamard.mat (P : ComplexHadamard n) : Matrix n n ℂ := P.ofWithMetric.1.val

/-- Unfolding formula for `ComplexHadamard.mat`. -/
theorem ComplexHadamard.mat_def (P : ComplexHadamard n) :
    P.mat = P.ofWithMetric.1.val := by rfl

/-- Construct a point of `ComplexHadamard n` from a positive-definite Hermitian matrix. -/
@[expose] def ComplexHadamard.mk (P : HermMatrix n) (hP : P.val.PosDef) : ComplexHadamard n :=
  WithMetric.toWithMetric (hermTraceMetric n) ⟨P, mem_hermPosDefCone_iff.mpr hP⟩

/-- Unfolding formula for `ComplexHadamard.mk`. -/
theorem ComplexHadamard.mk_def (P : HermMatrix n) (hP : P.val.PosDef) :
    ComplexHadamard.mk P hP =
      WithMetric.toWithMetric (hermTraceMetric n) ⟨P, mem_hermPosDefCone_iff.mpr hP⟩ := by rfl

/-- Positive definiteness of `P.mat`. -/
theorem ComplexHadamard.posDef (P : ComplexHadamard n) : P.mat.PosDef :=
  mem_hermPosDefCone_iff.mp P.ofWithMetric.2

/-- Hermiticity of `P.mat`. -/
theorem ComplexHadamard.isHermitian (P : ComplexHadamard n) : P.mat.IsHermitian :=
  P.ofWithMetric.1.isHerm

/-- Extensionality of points in `ComplexHadamard n` via their underlying complex matrices. -/
@[ext] theorem ComplexHadamard.ext {P Q : ComplexHadamard n} (h : P.mat = Q.mat) :
    P = Q :=
  WithMetric.ext (Subtype.ext (HermMatrix.ext h))

@[simp] theorem ComplexHadamard.val_herm (P : ComplexHadamard n) :
    P.herm.val = P.mat := by rw [ComplexHadamard.herm_def, ComplexHadamard.mat_def]

@[simp] theorem ComplexHadamard.ofWithMetric_mk (P : HermMatrix n) (hP : P.val.PosDef) :
    (ComplexHadamard.mk P hP).ofWithMetric = ⟨P, mem_hermPosDefCone_iff.mpr hP⟩ := by
  rw [ComplexHadamard.mk_def, WithMetric.ofWithMetric_toWithMetric]

@[simp] theorem ComplexHadamard.herm_mk (P : HermMatrix n) (hP : P.val.PosDef) :
    (ComplexHadamard.mk P hP).herm = P := by
  rw [ComplexHadamard.herm_def, ComplexHadamard.ofWithMetric_mk]

@[simp] theorem ComplexHadamard.mat_mk (P : HermMatrix n) (hP : P.val.PosDef) :
    (ComplexHadamard.mk P hP).mat = P.val := by
  rw [ComplexHadamard.mat_def, ComplexHadamard.ofWithMetric_mk]

@[simp] theorem ComplexHadamard.mk_herm (P : ComplexHadamard n) (h : P.herm.val.PosDef) :
    ComplexHadamard.mk P.herm h = P := by
  exact ComplexHadamard.ext ((ComplexHadamard.mat_mk P.herm h).trans P.val_herm)

@[simp] theorem ComplexHadamard.herm_toWithMetric (P : hermPosDefCone n) :
    ComplexHadamard.herm (WithMetric.toWithMetric (hermTraceMetric n) P) = P.1 := by
  rw [ComplexHadamard.herm_def, WithMetric.ofWithMetric_toWithMetric]

@[simp] theorem ComplexHadamard.mat_toWithMetric (P : hermPosDefCone n) :
    ComplexHadamard.mat (WithMetric.toWithMetric (hermTraceMetric n) P) = P.1.val := by
  rw [ComplexHadamard.mat_def, WithMetric.ofWithMetric_toWithMetric]

/-- Distinguished identity basepoint `1 : ComplexHadamard n`. -/
instance instOneComplexHadamard : One (ComplexHadamard n) :=
  ⟨ComplexHadamard.mk 1 Matrix.PosDef.one⟩

@[simp] theorem ComplexHadamard.mat_one : ((1 : ComplexHadamard n).mat) = 1 := by
  change (ComplexHadamard.mk 1 Matrix.PosDef.one).mat = 1
  rw [ComplexHadamard.mat_mk, HermMatrix.val_one]

@[simp] theorem ComplexHadamard.herm_one : ((1 : ComplexHadamard n).herm) = 1 := by
  change (ComplexHadamard.mk 1 Matrix.PosDef.one).herm = 1
  rw [ComplexHadamard.herm_mk]

@[simp, grind =] theorem inner_complexHadamard (P : ComplexHadamard n)
    (U V : TangentSpace 𝓘(ℝ, HermMatrix n) P) : inner ℝ U V =
      Complex.re ((P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P U).val *
        P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, HermMatrix n) P V).val).trace) := by
  rw [WithMetric.inner_def, hermTraceMetric_inner,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]; rfl

end Instances

end Matrix

end
