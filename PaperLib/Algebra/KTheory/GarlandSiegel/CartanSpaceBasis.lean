/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cartan Subspaces, Orthonormal Bases, and Compact Casimir Constants for `SL(N, 𝕜)`

This module establishes (under standard Lean axioms) the Cartan Lie-algebra inner-product spaces
`SymLie 𝕜 N` (`𝔭`, traceless Hermitian `N × N` matrices) and `SkewLie 𝕜 N` (`𝔨`, traceless
skew-Hermitian `N × N` matrices) for `SL(N, 𝕜)` (`[RCLike 𝕜]`), together with their canonical
orthonormal bases, matrix completeness relations, and the exact `𝔨`-Casimir contraction constants
`c_𝔨 = N + 2` (over `ℝ`) and `c_𝔨 = 2 * N` (over `ℂ`).

## Main declarations

- `SymLie`, `SkewLie`, `symBasis`, `skewBasis`, `bracketPP`, `bracketKP`, `bracketKK`:
  Cartan subspaces, canonical orthonormal bases, and Lie brackets.
- `inner_bracketKP`: adjoint invariance `⟪[A, X], Y⟫_𝔭 = -⟪A, [X, Y]⟫_𝔨`.
- `casimir_sum_real`, `casimir_sum_complex`: exact `𝔨`-Casimir contraction identities
  (`c_𝔨 = N + 2` for `ℝ`, `c_𝔨 = 2 * N` for `ℂ`).
- `ground_cartan_basis`: concrete ground witness at `N = 3`.
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis

/-! ### 1. Real Inner Product Spaces `SymLie` (`𝔭`) and `SkewLie` (`𝔨`) -/

/-- The Cartan subspace `𝔭` of traceless Hermitian `N × N` matrices over `[RCLike 𝕜]`
(`\label{def:gs-csb-cartan}`). -/
@[ext]
structure SymLie (𝕜 : Type) [RCLike 𝕜] (N : ℕ) where
  /-- Underlying traceless Hermitian matrix. -/
  val : Matrix (Fin N) (Fin N) 𝕜
  herm : val.IsHermitian
  tr : val.trace = 0

/-- The compact Cartan subalgebra `𝔨` of traceless skew-Hermitian `N × N` matrices over
`[RCLike 𝕜]` (`\label{def:gs-csb-cartan}`). -/
@[ext]
structure SkewLie (𝕜 : Type) [RCLike 𝕜] (N : ℕ) where
  /-- Underlying traceless skew-Hermitian matrix. -/
  val : Matrix (Fin N) (Fin N) 𝕜
  skew : valᴴ = -val
  tr : val.trace = 0

/-- Product of Hermitian matrices has real trace (`\label{def:gs-csb-cartan}`). -/
theorem trace_herm_real {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact RCLike.conj_eq_iff_re.mp hstar

/-- Hilbert–Schmidt trace formula `tr(Aᴴ B) = ∑ i, ∑ j, star (A i j) * B i j`
(`\label{def:gs-csb-cartan}`). -/
theorem trace_star_mul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) 𝕜) :
    (Aᴴ * B).trace = ∑ i : Fin N, ∑ j : Fin N, star (A i j) * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- Frobenius norm identity `Re tr(Aᴴ A) = ∑ i, ∑ j, ‖A i j‖ ^ 2`
(`\label{def:gs-csb-cartan}`). -/
theorem re_trace_star {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    RCLike.re (Aᴴ * A).trace = ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  rw [trace_star_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

namespace SymLie

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

/-- Zero element of `SymLie 𝕜 N`. -/
scoped instance : Zero (SymLie 𝕜 N) :=
  ⟨⟨0, Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩⟩

/-- Addition on `SymLie 𝕜 N`. -/
scoped instance : Add (SymLie 𝕜 N) :=
  ⟨fun X Y ↦ ⟨X.val + Y.val, X.herm.add Y.herm, by rw [Matrix.trace_add, X.tr, Y.tr, add_zero]⟩⟩

/-- Negation on `SymLie 𝕜 N`. -/
scoped instance : Neg (SymLie 𝕜 N) :=
  ⟨fun X ↦ ⟨-X.val, X.herm.neg, by rw [Matrix.trace_neg, X.tr, neg_zero]⟩⟩

/-- Subtraction on `SymLie 𝕜 N`. -/
scoped instance : Sub (SymLie 𝕜 N) :=
  ⟨fun X Y ↦ ⟨X.val - Y.val, X.herm.sub Y.herm, by rw [Matrix.trace_sub, X.tr, Y.tr, sub_zero]⟩⟩

/-- Real scalar multiplication on `SymLie 𝕜 N`. -/
scoped instance : SMul ℝ (SymLie 𝕜 N) :=
  ⟨fun r X ↦ ⟨(r : 𝕜) • X.val, by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        X.herm.eq],
    by rw [Matrix.trace_smul, X.tr, smul_zero]⟩⟩

@[scoped simp] theorem val_zero : ((0 : SymLie 𝕜 N)).val = 0 := rfl

@[scoped simp] theorem val_add (X Y : SymLie 𝕜 N) : (X + Y).val = X.val + Y.val := rfl

@[scoped simp] theorem val_neg (X : SymLie 𝕜 N) : (-X).val = -X.val := rfl

@[scoped simp] theorem val_sub (X Y : SymLie 𝕜 N) : (X - Y).val = X.val - Y.val := rfl

@[scoped simp] theorem val_smul (r : ℝ) (X : SymLie 𝕜 N) :
    (r • X).val = (r : 𝕜) • X.val := rfl

/-- Additive commutative group structure on `SymLie 𝕜 N`. -/
scoped instance : AddCommGroup (SymLie 𝕜 N) where
  add_assoc X Y Z := SymLie.ext (add_assoc X.val Y.val Z.val)
  zero_add X := SymLie.ext (zero_add X.val)
  add_zero X := SymLie.ext (add_zero X.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := SymLie.ext (neg_add_cancel X.val)
  add_comm X Y := SymLie.ext (add_comm X.val Y.val)
  sub_eq_add_neg X Y := SymLie.ext (sub_eq_add_neg X.val Y.val)

/-- Real module structure on `SymLie 𝕜 N`. -/
scoped instance : Module ℝ (SymLie 𝕜 N) where
  one_smul X := SymLie.ext (by simp)
  mul_smul r s X := SymLie.ext (by simp [mul_smul])
  smul_zero r := SymLie.ext (by simp)
  smul_add r X Y := SymLie.ext (by simp [smul_add])
  add_smul r s X := SymLie.ext (by simp [add_smul])
  zero_smul X := SymLie.ext (by simp)

/-- Linear embedding `SymLie 𝕜 N →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-csb-cartan}`). -/
@[expose]
def toMat : SymLie 𝕜 N →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜 where
  toFun := SymLie.val
  map_add' _ _ := rfl
  map_smul' r X := by
    change (r : 𝕜) • X.val = r • X.val
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Real Frobenius inner-product core on `SymLie 𝕜 N`. -/
scoped instance innerCore : InnerProductSpace.Core ℝ (SymLie 𝕜 N) where
  inner X Y := RCLike.re (X.val * Y.val).trace
  conj_inner_symm X Y := by
    rw [conj_trivial, Matrix.trace_mul_comm]
  re_inner_nonneg X := by
    change 0 ≤ RCLike.re (X.val * X.val).trace
    have h : X.val * X.val = X.valᴴ * X.val := by rw [X.herm.eq]
    rw [h, re_trace_star]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  definite X hX := by
    change RCLike.re (X.val * X.val).trace = 0 at hX
    have h : X.val * X.val = X.valᴴ * X.val := by rw [X.herm.eq]
    rw [h, re_trace_star] at hX
    ext i j
    have hi : ∑ j' : Fin N, ‖X.val i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hX i (Finset.mem_univ i)
    have hij : ‖X.val i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  add_left X Y Z := by
    simp only [val_add, Matrix.add_mul, Matrix.trace_add, map_add]
  smul_left X Y r := by
    simp only [conj_trivial, val_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, RCLike.re_ofReal_mul]

/-- Frobenius normed additive group structure on `SymLie 𝕜 N`. -/
scoped instance : NormedAddCommGroup (SymLie 𝕜 N) :=
  (innerCore (𝕜 := 𝕜) (N := N)).toNormedAddCommGroup

/-- Real inner-product space structure on `SymLie 𝕜 N`. -/
scoped instance : InnerProductSpace ℝ (SymLie 𝕜 N) :=
  InnerProductSpace.ofCore (innerCore (𝕜 := 𝕜) (N := N)).toCore

scoped instance : FiniteDimensional ℝ (SymLie 𝕜 N) :=
  Module.Finite.of_injective toMat (fun _ _ h ↦ SymLie.ext h)

/-- Real Frobenius inner product on `SymLie 𝕜 N` (`\label{def:gs-csb-cartan}`). -/
theorem inner_def (X Y : SymLie 𝕜 N) : inner ℝ X Y = RCLike.re (X.val * Y.val).trace := rfl

/-- Frobenius norm expansion of the inner product (`\label{def:gs-csb-cartan}`). -/
theorem inner_self_sum (X : SymLie 𝕜 N) :
    inner ℝ X X = ∑ i : Fin N, ∑ j : Fin N, ‖X.val i j‖ ^ 2 := by
  have h : X.val * X.val = X.valᴴ * X.val := by rw [X.herm.eq]
  rw [inner_def, h, re_trace_star]

end SymLie

namespace SkewLie

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

/-- Zero element of `SkewLie 𝕜 N`. -/
scoped instance : Zero (SkewLie 𝕜 N) :=
  ⟨⟨0, by simp, Matrix.trace_zero _ _⟩⟩

/-- Addition on `SkewLie 𝕜 N`. -/
scoped instance : Add (SkewLie 𝕜 N) :=
  ⟨fun A B ↦ ⟨A.val + B.val, by rw [Matrix.conjTranspose_add, A.skew, B.skew, neg_add],
    by rw [Matrix.trace_add, A.tr, B.tr, add_zero]⟩⟩

/-- Negation on `SkewLie 𝕜 N`. -/
scoped instance : Neg (SkewLie 𝕜 N) :=
  ⟨fun A ↦ ⟨-A.val, by rw [Matrix.conjTranspose_neg, A.skew],
    by rw [Matrix.trace_neg, A.tr, neg_zero]⟩⟩

/-- Subtraction on `SkewLie 𝕜 N`. -/
scoped instance : Sub (SkewLie 𝕜 N) :=
  ⟨fun A B ↦ ⟨A.val - B.val, by
      rw [Matrix.conjTranspose_sub, A.skew, B.skew]
      abel,
    by rw [Matrix.trace_sub, A.tr, B.tr, sub_zero]⟩⟩

/-- Real scalar multiplication on `SkewLie 𝕜 N`. -/
scoped instance : SMul ℝ (SkewLie 𝕜 N) :=
  ⟨fun r A ↦ ⟨(r : 𝕜) • A.val, by
      rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, A.skew, smul_neg],
    by rw [Matrix.trace_smul, A.tr, smul_zero]⟩⟩

@[scoped simp] theorem val_zero : ((0 : SkewLie 𝕜 N)).val = 0 := rfl

@[scoped simp] theorem val_add (A B : SkewLie 𝕜 N) : (A + B).val = A.val + B.val := rfl

@[scoped simp] theorem val_neg (A : SkewLie 𝕜 N) : (-A).val = -A.val := rfl

@[scoped simp] theorem val_sub (A B : SkewLie 𝕜 N) : (A - B).val = A.val - B.val := rfl

@[scoped simp] theorem val_smul (r : ℝ) (A : SkewLie 𝕜 N) :
    (r • A).val = (r : 𝕜) • A.val := rfl

/-- Additive commutative group structure on `SkewLie 𝕜 N`. -/
scoped instance : AddCommGroup (SkewLie 𝕜 N) where
  add_assoc A B C := SkewLie.ext (add_assoc A.val B.val C.val)
  zero_add A := SkewLie.ext (zero_add A.val)
  add_zero A := SkewLie.ext (add_zero A.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := SkewLie.ext (neg_add_cancel A.val)
  add_comm A B := SkewLie.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := SkewLie.ext (sub_eq_add_neg A.val B.val)

/-- Real module structure on `SkewLie 𝕜 N`. -/
scoped instance : Module ℝ (SkewLie 𝕜 N) where
  one_smul A := SkewLie.ext (by simp)
  mul_smul r s A := SkewLie.ext (by simp [mul_smul])
  smul_zero r := SkewLie.ext (by simp)
  smul_add r A B := SkewLie.ext (by simp [smul_add])
  add_smul r s A := SkewLie.ext (by simp [add_smul])
  zero_smul A := SkewLie.ext (by simp)

/-- Linear embedding `SkewLie 𝕜 N →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-csb-cartan}`). -/
@[expose]
def toMat : SkewLie 𝕜 N →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜 where
  toFun := SkewLie.val
  map_add' _ _ := rfl
  map_smul' r A := by
    change (r : 𝕜) • A.val = r • A.val
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Real Frobenius inner-product core on `SkewLie 𝕜 N`. -/
scoped instance innerCore : InnerProductSpace.Core ℝ (SkewLie 𝕜 N) where
  inner A B := -RCLike.re (A.val * B.val).trace
  conj_inner_symm A B := by
    rw [conj_trivial, Matrix.trace_mul_comm]
  re_inner_nonneg A := by
    change 0 ≤ -RCLike.re (A.val * A.val).trace
    have h : -RCLike.re (A.val * A.val).trace = RCLike.re (A.valᴴ * A.val).trace := by
      rw [A.skew, Matrix.neg_mul, Matrix.trace_neg, map_neg]
    rw [h, re_trace_star]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  definite A hA := by
    change -RCLike.re (A.val * A.val).trace = 0 at hA
    have h : -RCLike.re (A.val * A.val).trace = RCLike.re (A.valᴴ * A.val).trace := by
      rw [A.skew, Matrix.neg_mul, Matrix.trace_neg, map_neg]
    rw [h, re_trace_star] at hA
    ext i j
    have hi : ∑ j' : Fin N, ‖A.val i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hA i (Finset.mem_univ i)
    have hij : ‖A.val i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  add_left A B C := by
    simp only [val_add, Matrix.add_mul, Matrix.trace_add, map_add, neg_add]
  smul_left A B r := by
    simp only [conj_trivial, val_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, RCLike.re_ofReal_mul, mul_neg]

/-- Frobenius normed additive group structure on `SkewLie 𝕜 N`. -/
scoped instance : NormedAddCommGroup (SkewLie 𝕜 N) :=
  (innerCore (𝕜 := 𝕜) (N := N)).toNormedAddCommGroup

/-- Real inner-product space structure on `SkewLie 𝕜 N`. -/
scoped instance : InnerProductSpace ℝ (SkewLie 𝕜 N) :=
  InnerProductSpace.ofCore (innerCore (𝕜 := 𝕜) (N := N)).toCore

scoped instance : FiniteDimensional ℝ (SkewLie 𝕜 N) :=
  Module.Finite.of_injective toMat (fun _ _ h ↦ SkewLie.ext h)

/-- Real Frobenius inner product on `SkewLie 𝕜 N` (`\label{def:gs-csb-cartan}`). -/
theorem inner_def (A B : SkewLie 𝕜 N) : inner ℝ A B = -RCLike.re (A.val * B.val).trace := rfl

/-- Frobenius norm expansion of the inner product (`\label{def:gs-csb-cartan}`). -/
theorem inner_self_sum (A : SkewLie 𝕜 N) :
    inner ℝ A A = ∑ i : Fin N, ∑ j : Fin N, ‖A.val i j‖ ^ 2 := by
  have h : -RCLike.re (A.val * A.val).trace = RCLike.re (A.valᴴ * A.val).trace := by
    rw [A.skew, Matrix.neg_mul, Matrix.trace_neg, map_neg]
  rw [inner_def, h, re_trace_star]

end SkewLie

open scoped SymLie SkewLie

/-! ### 2. Cartan Brackets, Orthonormal Bases, and Completeness Relations -/

/-- Bracket `[X, Y] ∈ 𝔨` of two elements `X, Y ∈ 𝔭` (`\label{def:gs-csb-cartan}`). -/
@[expose]
def bracketPP {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (X Y : SymLie 𝕜 N) : SkewLie 𝕜 N where
  val := X.val * Y.val - Y.val * X.val
  skew := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      X.herm.eq, Y.herm.eq, neg_sub]
  tr := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Bracket `[A, X] ∈ 𝔭` of `A ∈ 𝔨` and `X ∈ 𝔭` (`\label{def:gs-csb-cartan}`). -/
@[expose]
def bracketKP {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : SkewLie 𝕜 N) (X : SymLie 𝕜 N) : SymLie 𝕜 N where
  val := A.val * X.val - X.val * A.val
  herm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, A.skew, X.herm.eq, Matrix.mul_neg, Matrix.neg_mul]
    abel
  tr := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Bracket `[A, B] ∈ 𝔨` of `A, B ∈ 𝔨` (`\label{def:gs-csb-cartan}`). -/
@[expose]
def bracketKK {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A B : SkewLie 𝕜 N) : SkewLie 𝕜 N where
  val := A.val * B.val - B.val * A.val
  skew := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      A.skew, B.skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, neg_sub]
  tr := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

@[scoped simp] theorem bracketPP_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (X Y : SymLie 𝕜 N) :
    (bracketPP X Y).val = X.val * Y.val - Y.val * X.val := rfl

@[scoped simp] theorem bracketKP_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : SkewLie 𝕜 N)
    (X : SymLie 𝕜 N) :
    (bracketKP A X).val = A.val * X.val - X.val * A.val := rfl

@[scoped simp] theorem bracketKK_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A B : SkewLie 𝕜 N) :
    (bracketKK A B).val = A.val * B.val - B.val * A.val := rfl

/-- Adjoint invariance of the Cartan inner products: `⟪[A, X], Y⟫_𝔭 = -⟪A, [X, Y]⟫_𝔨`
(`\label{prop:gs-csb-casimir}`). -/
theorem inner_bracketKP {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (A : SkewLie 𝕜 N) (X Y : SymLie 𝕜 N) :
    inner ℝ (bracketKP A X) Y = -inner ℝ A (bracketPP X Y) := by
  simp only [SymLie.inner_def, SkewLie.inner_def, bracketKP_val, bracketPP_val, neg_neg]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
    Matrix.mul_assoc]
  have hcyc : (X.val * (A.val * Y.val)).trace = (A.val * (Y.val * X.val)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hcyc]

/-- Canonical orthonormal basis of `𝔭 = SymLie 𝕜 N` (`\label{def:gs-csb-cartan}`). -/
@[expose]
def symBasis (𝕜 : Type) [RCLike 𝕜] (N : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (SymLie 𝕜 N))) ℝ (SymLie 𝕜 N) :=
  stdOrthonormalBasis ℝ (SymLie 𝕜 N)

/-- Canonical orthonormal basis of `𝔨 = SkewLie 𝕜 N` (`\label{def:gs-csb-cartan}`). -/
@[expose]
def skewBasis (𝕜 : Type) [RCLike 𝕜] (N : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (SkewLie 𝕜 N))) ℝ (SkewLie 𝕜 N) :=
  stdOrthonormalBasis ℝ (SkewLie 𝕜 N)

private def projSym {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    (Y : Matrix (Fin N) (Fin N) 𝕜) : SymLie 𝕜 N where
  val := ((1 / 2 : ℝ) : 𝕜) • (Y + Yᴴ) - ((RCLike.re Y.trace / (N : ℝ) : ℝ) : 𝕜) • 1
  herm := by
    have h1 : (((1 / 2 : ℝ) : 𝕜) • (Y + Yᴴ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal, add_comm]
    have h2 : (((RCLike.re Y.trace / (N : ℝ) : ℝ) : 𝕜) •
        (1 : Matrix (Fin N) (Fin N) 𝕜)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        RCLike.star_def, RCLike.conj_ofReal]
    exact h1.sub h2
  tr := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr_sum : (Y + Yᴴ).trace = ((2 * RCLike.re Y.trace : ℝ) : 𝕜) := by
      rw [Matrix.trace_add, Matrix.trace_conjTranspose, RCLike.star_def, RCLike.add_conj]
      push_cast
      ring
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr_sum, Matrix.trace_one,
      Fintype.card_fin]
    simp only [smul_eq_mul]
    have hreal : (1 / 2 : ℝ) * (2 * RCLike.re Y.trace) - RCLike.re Y.trace / (N : ℝ) * (N : ℝ) =
        0 := by
      field_simp [hN0]
      ring
    have hcast : (((1 / 2 : ℝ) * (2 * RCLike.re Y.trace) -
        RCLike.re Y.trace / (N : ℝ) * (N : ℝ) : ℝ) : 𝕜) = 0 := by
      rw [hreal, RCLike.ofReal_zero]
    simpa only [RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_div, RCLike.ofReal_ofNat,
      RCLike.ofReal_one, RCLike.ofReal_natCast] using hcast

private theorem inner_projSym {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    (X : SymLie 𝕜 N) (Y : Matrix (Fin N) (Fin N) 𝕜) :
    inner ℝ X (projSym hN Y) = RCLike.re (X.val * Y).trace := by
  rw [SymLie.inner_def]
  dsimp only [projSym]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, X.tr, smul_zero,
    sub_zero, smul_eq_mul, RCLike.re_ofReal_mul, map_add]
  have hconj : RCLike.re (X.val * Yᴴ).trace = RCLike.re (X.val * Y).trace := by
    have hstar : (X.val * Yᴴ).trace = star (X.val * Y).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, X.herm.eq,
        Matrix.trace_mul_comm]
    rw [hstar, RCLike.star_def, RCLike.conj_re]
  rw [hconj]
  ring

private theorem sum_symBasis_entry_real {N : ℕ} (hN : 1 ≤ N) (i j k l : Fin N) :
    ∑ a, (symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l =
      (1 / 2 : ℝ) * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) -
        ((if k = l then (1 : ℝ) else 0) / (N : ℝ)) * (if i = j then 1 else 0) := by
  let Y : Matrix (Fin N) (Fin N) ℝ := Matrix.single l k 1
  have hrepr := (symBasis ℝ N).sum_repr' (projSym hN Y)
  have hval := congrFun (congrFun (congrArg SymLie.val hrepr) i) j
  have hlhs : (∑ a, inner ℝ (symBasis ℝ N a) (projSym hN Y) • symBasis ℝ N a).val i j =
      ∑ a, (symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l := by
    have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie ℝ N))))
        (f : Fin (Module.finrank ℝ (SymLie ℝ N)) → SymLie ℝ N),
        (∑ a ∈ s, f a).val i j = ∑ a ∈ s, (f a).val i j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, Matrix.add_apply, ih]
    rw [hsum_val]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SymLie.val_smul, Matrix.smul_apply, smul_eq_mul, inner_projSym]
    have htr : (symBasis ℝ N a).val * Y =
        Matrix.of fun p q ↦ if q = k then (symBasis ℝ N a).val p l else 0 := by
      ext p q
      simp only [Y, Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single l]
      · by_cases hqk : q = k
        · subst hqk
          simp
        · simp [hqk, Ne.symm hqk]
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have htrace : ((symBasis ℝ N a).val * Y).trace = (symBasis ℝ N a).val k l := by
      rw [htr, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [htrace, RCLike.re_to_real, mul_comm, RCLike.ofReal_real_eq_id, id_eq]
  rw [hlhs] at hval
  rw [hval]
  dsimp only [projSym, Y]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, Matrix.one_apply, smul_eq_mul, star_trivial]
  have htrY : (Matrix.single l k (1 : ℝ)).trace = if k = l then 1 else 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.single_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · simp only [hkl, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrl : l = r
      · subst hrl
        simp [hkl]
      · simp [hrl]
  rw [htrY, RCLike.re_to_real]
  have h1 : (if l = i ∧ k = j then (1 : ℝ) else 0) = if i = l ∧ j = k then 1 else 0 := by
    by_cases h : i = l ∧ j = k
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1.symm, h'.2.symm⟩)
      · rfl
  have h2 : (if l = j ∧ k = i then (1 : ℝ) else 0) = if i = k ∧ j = l then 1 else 0 := by
    by_cases h : i = k ∧ j = l
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.2.symm, h'.1.symm⟩)
      · rfl
  rw [h1, h2]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

private theorem sum_symBasis_entry_complex {N : ℕ} (hN : 1 ≤ N) (i j k l : Fin N) :
    ∑ a, (symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l =
      (if i = l ∧ j = k then (1 : ℂ) else 0) -
        ((if k = l then (1 : ℂ) else 0) / (N : ℂ)) * (if i = j then 1 else 0) := by
  let Y1 : Matrix (Fin N) (Fin N) ℂ := Matrix.single l k 1
  let Y2 : Matrix (Fin N) (Fin N) ℂ := Matrix.single l k Complex.I
  have hsum_val : ∀ (f : Fin (Module.finrank ℝ (SymLie ℂ N)) → SymLie ℂ N),
      (∑ a, f a).val i j = ∑ a, (f a).val i j := by
    intro f
    have hgen : ∀ s : Finset (Fin (Module.finrank ℝ (SymLie ℂ N))),
        (∑ a ∈ s, f a).val i j = ∑ a ∈ s, (f a).val i j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, Matrix.add_apply, ih]
    exact hgen Finset.univ
  have htr1 : ∀ a, ((symBasis ℂ N a).val * Y1).trace = (symBasis ℂ N a).val k l := fun a ↦ by
    have hmul : (symBasis ℂ N a).val * Y1 =
        Matrix.of fun p q ↦ if q = k then (symBasis ℂ N a).val p l else 0 := by
      ext p q
      simp only [Y1, Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single l]
      · by_cases hqk : q = k
        · subst hqk
          simp
        · simp [hqk, Ne.symm hqk]
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [hmul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have htr2 : ∀ a, ((symBasis ℂ N a).val * Y2).trace = Complex.I * (symBasis ℂ N a).val k l :=
    fun a ↦ by
      have hY2 : Y2 = Complex.I • Y1 := by
        ext p q
        simp [Y1, Y2, Matrix.single_apply]
      rw [hY2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr1 a]
  have hr1 :=
    congrFun (congrFun (congrArg SymLie.val ((symBasis ℂ N).sum_repr' (projSym hN Y1))) i) j
  have hr2 :=
    congrFun (congrFun (congrArg SymLie.val ((symBasis ℂ N).sum_repr' (projSym hN Y2))) i) j
  rw [hsum_val] at hr1 hr2
  have hcomb : ∑ a, (symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l =
      (projSym hN Y1).val i j - Complex.I * (projSym hN Y2).val i j := by
    rw [← hr1, ← hr2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [SymLie.val_smul, Matrix.smul_apply, smul_eq_mul, inner_projSym, htr1 a, htr2 a,
      RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal]
    have hdecomp : (symBasis ℂ N a).val k l =
        ((Complex.re ((symBasis ℂ N a).val k l) : ℝ) : ℂ) -
          Complex.I * ((Complex.re (Complex.I * (symBasis ℂ N a).val k l) : ℝ) : ℂ) := by
      have hre : Complex.re (Complex.I * (symBasis ℂ N a).val k l) =
          -Complex.im ((symBasis ℂ N a).val k l) := by
        simp [Complex.mul_re]
      rw [hre, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    change (symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l =
      ((Complex.re ((symBasis ℂ N a).val k l) : ℝ) : ℂ) * (symBasis ℂ N a).val i j -
        Complex.I * (((Complex.re (Complex.I * (symBasis ℂ N a).val k l) : ℝ) : ℂ) *
          (symBasis ℂ N a).val i j)
    conv_lhs => rw [hdecomp]
    ring
  rw [hcomb]
  have htrY1 : Complex.re Y1.trace = if k = l then 1 else 0 := by
    rw [Matrix.trace]
    simp only [Y1, Matrix.diag_apply, Matrix.single_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · simp only [hkl, ↓reduceIte]
      have hz : ∑ r : Fin N, (if l = r ∧ k = r then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrl : l = r
        · subst hrl
          simp [hkl]
        · simp [hrl]
      rw [hz, Complex.zero_re]
  have htrY2 : Complex.re Y2.trace = 0 := by
    rw [Matrix.trace]
    simp only [Y2, Matrix.diag_apply, Matrix.single_apply, Complex.re_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs
    · exact Complex.I_re
    · exact Complex.zero_re
  dsimp only [projSym]
  simp only [RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal]
  rw [htrY1, htrY2, zero_div, Complex.ofReal_zero, zero_smul, sub_zero]
  simp only [Y1, Y2, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul,
    RCLike.star_def]
  have h1 : (if l = i ∧ k = j then (1 : ℂ) else 0) = if i = l ∧ j = k then 1 else 0 := by
    by_cases h : i = l ∧ j = k
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1.symm, h'.2.symm⟩)
      · rfl
  have h2 : (if l = j ∧ k = i then (1 : ℂ) else 0) = if i = k ∧ j = l then 1 else 0 := by
    by_cases h : i = k ∧ j = l
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.2.symm, h'.1.symm⟩)
      · rfl
  have h1I : (if l = i ∧ k = j then Complex.I else 0) =
      Complex.I * (if i = l ∧ j = k then (1 : ℂ) else 0) := by
    by_cases h : i = l ∧ j = k
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte, mul_zero]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1.symm, h'.2.symm⟩)
      · rfl
  have h2I : conj (if l = j ∧ k = i then Complex.I else 0) =
      -Complex.I * (if i = k ∧ j = l then (1 : ℂ) else 0) := by
    by_cases h : i = k ∧ j = l
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte, mul_zero]
      split_ifs with h'
      · exact False.elim (h ⟨h'.2.symm, h'.1.symm⟩)
      · simp
  have h2c : conj (if l = j ∧ k = i then (1 : ℂ) else 0) =
      if i = k ∧ j = l then (1 : ℂ) else 0 := by
    rw [h2]
    split_ifs
    · simp
    · simp
  rw [h1, h2c, h1I, h2I]
  have hcast : (((if k = l then (1 : ℝ) else 0) / (N : ℝ) : ℝ) : ℂ) =
      (if k = l then (1 : ℂ) else 0) / (N : ℂ) := by
    split_ifs
    · push_cast
      rfl
    · simp
  rw [hcast]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
    (if i = k ∧ j = l then (1 : ℂ) else 0)) * hI2

private theorem sym_complete_real {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) :
    ∑ a, (symBasis ℝ N a).val * U * (symBasis ℝ N a).val =
      (1 / 2 : ℝ) • (Uᵀ + U.trace • (1 : Matrix (Fin N) (Fin N) ℝ)) -
        ((1 : ℝ) / (N : ℝ)) • U := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  have hrearr : ∑ a, ∑ k : Fin N, (∑ j : Fin N, (symBasis ℝ N a).val i j * U j k) *
      (symBasis ℝ N a).val k l =
      ∑ j : Fin N, ∑ k : Fin N, U j k *
        (∑ a, (symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) := by
    calc ∑ a, ∑ k : Fin N, (∑ j : Fin N, (symBasis ℝ N a).val i j * U j k) *
            (symBasis ℝ N a).val k l
        = ∑ a, ∑ k : Fin N, ∑ j : Fin N,
            U j k * ((symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : Fin N, ∑ a, ∑ j : Fin N,
            U j k * ((symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) := Finset.sum_comm
      _ = ∑ k : Fin N, ∑ j : Fin N, ∑ a,
            U j k * ((symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ a,
            U j k * ((symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, U j k *
            (∑ a, (symBasis ℝ N a).val i j * (symBasis ℝ N a).val k l) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            (Finset.mul_sum _ _ _).symm
  rw [hrearr]
  simp_rw [sum_symBasis_entry_real hN]
  have h1 : ∑ j : Fin N, ∑ k : Fin N, U j k * (if i = k ∧ j = l then (1 : ℝ) else 0) = U l i := by
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hj]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ j : Fin N, ∑ k : Fin N, U j k * (if i = l ∧ j = k then (1 : ℝ) else 0) =
      U.trace * (if i = l then 1 else 0) := by
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte, true_and, mul_one, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · simp [hil]
  have h3 : ∑ j : Fin N, ∑ k : Fin N,
      U j k * (((if k = l then (1 : ℝ) else 0) / (N : ℝ)) * (if i = j then 1 else 0)) =
      (1 / (N : ℝ)) * U i l := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Ne.symm hj]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hsplit : ∑ j : Fin N, ∑ k : Fin N, U j k *
      ((1 / 2 : ℝ) * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) -
        ((if k = l then (1 : ℝ) else 0) / (N : ℝ)) * (if i = j then 1 else 0)) =
      (1 / 2 : ℝ) * (∑ j : Fin N, ∑ k : Fin N, U j k * (if i = k ∧ j = l then (1 : ℝ) else 0)) +
      (1 / 2 : ℝ) * (∑ j : Fin N, ∑ k : Fin N, U j k * (if i = l ∧ j = k then (1 : ℝ) else 0)) -
      (∑ j : Fin N, ∑ k : Fin N,
        U j k * (((if k = l then (1 : ℝ) else 0) / (N : ℝ)) * (if i = j then 1 else 0))) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, h1, h2, h3]
  ring

private theorem sym_complete_complex {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, (symBasis ℂ N a).val * U * (symBasis ℂ N a).val =
      U.trace • (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 : ℂ) / (N : ℂ)) • U := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hrearr : ∑ a, ∑ k : Fin N, (∑ j : Fin N, (symBasis ℂ N a).val i j * U j k) *
      (symBasis ℂ N a).val k l =
      ∑ j : Fin N, ∑ k : Fin N, U j k *
        (∑ a, (symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) := by
    calc ∑ a, ∑ k : Fin N, (∑ j : Fin N, (symBasis ℂ N a).val i j * U j k) *
            (symBasis ℂ N a).val k l
        = ∑ a, ∑ k : Fin N, ∑ j : Fin N,
            U j k * ((symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : Fin N, ∑ a, ∑ j : Fin N,
            U j k * ((symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) := Finset.sum_comm
      _ = ∑ k : Fin N, ∑ j : Fin N, ∑ a,
            U j k * ((symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ a,
            U j k * ((symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, U j k *
            (∑ a, (symBasis ℂ N a).val i j * (symBasis ℂ N a).val k l) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            (Finset.mul_sum _ _ _).symm
  rw [hrearr]
  simp_rw [sum_symBasis_entry_complex hN, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin N, ∑ k : Fin N, U j k * (if i = l ∧ j = k then (1 : ℂ) else 0) =
      U.trace * (if i = l then 1 else 0) := by
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte, true_and, mul_one, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · simp [hil]
  have h2 : ∑ j : Fin N, ∑ k : Fin N,
      U j k * (((if k = l then (1 : ℂ) else 0) / (N : ℂ)) * (if i = j then 1 else 0)) =
      (1 / (N : ℂ)) * U i l := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Ne.symm hj]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [h1, h2]

/-! ### 3. Exact `𝔨`-Casimir Constants for `SL(N, ℝ)` and `SL(N, ℂ)` -/

/-- Exact `𝔨`-Casimir identity for `SL(N, ℝ)`:
`∑_a ⟪[A, X_a], [B, X_a]⟫_𝔭 = (N + 2) * ⟪A, B⟫_𝔨` (`\label{prop:gs-csb-casimir}`). -/
theorem casimir_sum_real {N : ℕ} (hN : 1 ≤ N) (A B : SkewLie ℝ N) :
    ∑ a, inner ℝ (bracketKP A (symBasis ℝ N a)) (bracketKP B (symBasis ℝ N a)) =
      ((N : ℝ) + 2) * inner ℝ A B := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ a, inner ℝ (bracketKP A (symBasis ℝ N a)) (bracketKP B (symBasis ℝ N a)) =
      2 * (A.val * ((symBasis ℝ N a).val * B.val * (symBasis ℝ N a).val)).trace -
        2 * (A.val * B.val * ((symBasis ℝ N a).val * (1 : Matrix (Fin N) (Fin N) ℝ) *
          (symBasis ℝ N a).val)).trace := fun a ↦ by
    simp only [SymLie.inner_def, bracketKP_val, RCLike.re_to_real, Matrix.mul_one]
    have hexp : (A.val * (symBasis ℝ N a).val - (symBasis ℝ N a).val * A.val) *
        (B.val * (symBasis ℝ N a).val - (symBasis ℝ N a).val * B.val) =
        A.val * (symBasis ℝ N a).val * B.val * (symBasis ℝ N a).val -
        A.val * (symBasis ℝ N a).val * (symBasis ℝ N a).val * B.val -
        (symBasis ℝ N a).val * A.val * B.val * (symBasis ℝ N a).val +
        (symBasis ℝ N a).val * A.val * (symBasis ℝ N a).val * B.val := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (A.val * (symBasis ℝ N a).val * B.val * (symBasis ℝ N a).val).trace =
        (A.val * ((symBasis ℝ N a).val * B.val * (symBasis ℝ N a).val)).trace := by
      simp only [Matrix.mul_assoc]
    have h2 : ((symBasis ℝ N a).val * A.val * (symBasis ℝ N a).val * B.val).trace =
        (A.val * ((symBasis ℝ N a).val * B.val * (symBasis ℝ N a).val)).trace := by
      rw [Matrix.trace_mul_comm ((symBasis ℝ N a).val * A.val * (symBasis ℝ N a).val) B.val]
      have ha : (B.val * ((symBasis ℝ N a).val * A.val * (symBasis ℝ N a).val)).trace =
          ((B.val * (symBasis ℝ N a).val) * (A.val * (symBasis ℝ N a).val)).trace := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : (A.val * (symBasis ℝ N a).val * (symBasis ℝ N a).val * B.val).trace =
        (A.val * B.val * ((symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace := by
      rw [Matrix.trace_mul_comm (A.val * (symBasis ℝ N a).val * (symBasis ℝ N a).val) B.val]
      have ha : (B.val * (A.val * (symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace =
          ((B.val * A.val) * ((symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace := by
        simp only [Matrix.mul_assoc]
      have hT : ((B.val * A.val) * ((symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace =
          (A.val * B.val * ((symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul]
        have hAt : A.valᵀ = -A.val := A.skew
        have hBt : B.valᵀ = -B.val := B.skew
        have hXt : (symBasis ℝ N a).valᵀ = (symBasis ℝ N a).val := (symBasis ℝ N a).herm.eq
        rw [hAt, hBt, hXt, neg_mul_neg, Matrix.trace_mul_comm]
      rw [ha, hT]
    have h4 : ((symBasis ℝ N a).val * A.val * B.val * (symBasis ℝ N a).val).trace =
        (A.val * B.val * ((symBasis ℝ N a).val * (symBasis ℝ N a).val)).trace := by
      rw [Matrix.trace_mul_comm ((symBasis ℝ N a).val * A.val * B.val) (symBasis ℝ N a).val]
      have ha : ((symBasis ℝ N a).val * ((symBasis ℝ N a).val * A.val * B.val)).trace =
          (((symBasis ℝ N a).val * (symBasis ℝ N a).val) * (A.val * B.val)).trace := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
    rw [h1, h2, h3, h4]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum]
  rw [sym_complete_real hN B.val, sym_complete_real hN 1]
  have hBt : B.valᵀ = -B.val := B.skew
  have hBtr : B.val.trace = 0 := B.tr
  have h1t : (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := Matrix.transpose_one
  have h1tr : (1 : Matrix (Fin N) (Fin N) ℝ).trace = (N : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  rw [hBt, hBtr, zero_smul, add_zero, h1t, h1tr]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, smul_eq_mul,
    SkewLie.inner_def, RCLike.re_to_real]
  field_simp [hN0]
  ring

/-- Exact `𝔨`-Casimir identity for `SL(N, ℂ)`:
`∑_a ⟪[A, X_a], [B, X_a]⟫_𝔭 = 2 * N * ⟪A, B⟫_𝔨` (`\label{prop:gs-csb-casimir}`). -/
theorem casimir_sum_complex {N : ℕ} (hN : 1 ≤ N) (A B : SkewLie ℂ N) :
    ∑ a, inner ℝ (bracketKP A (symBasis ℂ N a)) (bracketKP B (symBasis ℂ N a)) =
      (2 * (N : ℝ)) * inner ℝ A B := by
  have hterm : ∀ a, inner ℝ (bracketKP A (symBasis ℂ N a)) (bracketKP B (symBasis ℂ N a)) =
      2 * Complex.re (A.val * ((symBasis ℂ N a).val * B.val * (symBasis ℂ N a).val)).trace -
        2 * Complex.re (A.val * B.val * ((symBasis ℂ N a).val * (1 : Matrix (Fin N) (Fin N) ℂ) *
          (symBasis ℂ N a).val)).trace := fun a ↦ by
    simp only [SymLie.inner_def, RCLike.re_to_complex, bracketKP_val, Matrix.mul_one]
    have hexp : (A.val * (symBasis ℂ N a).val - (symBasis ℂ N a).val * A.val) *
        (B.val * (symBasis ℂ N a).val - (symBasis ℂ N a).val * B.val) =
        A.val * (symBasis ℂ N a).val * B.val * (symBasis ℂ N a).val -
        A.val * (symBasis ℂ N a).val * (symBasis ℂ N a).val * B.val -
        (symBasis ℂ N a).val * A.val * B.val * (symBasis ℂ N a).val +
        (symBasis ℂ N a).val * A.val * (symBasis ℂ N a).val * B.val := by
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re,
      Complex.sub_re, Complex.sub_re]
    have h1 : (A.val * (symBasis ℂ N a).val * B.val * (symBasis ℂ N a).val).trace =
        (A.val * ((symBasis ℂ N a).val * B.val * (symBasis ℂ N a).val)).trace := by
      simp only [Matrix.mul_assoc]
    have h2 : ((symBasis ℂ N a).val * A.val * (symBasis ℂ N a).val * B.val).trace =
        (A.val * ((symBasis ℂ N a).val * B.val * (symBasis ℂ N a).val)).trace := by
      rw [Matrix.trace_mul_comm ((symBasis ℂ N a).val * A.val * (symBasis ℂ N a).val) B.val]
      have ha : (B.val * ((symBasis ℂ N a).val * A.val * (symBasis ℂ N a).val)).trace =
          ((B.val * (symBasis ℂ N a).val) * (A.val * (symBasis ℂ N a).val)).trace := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : Complex.re (A.val * (symBasis ℂ N a).val * (symBasis ℂ N a).val * B.val).trace =
        Complex.re (A.val * B.val * ((symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace := by
      rw [Matrix.trace_mul_comm (A.val * (symBasis ℂ N a).val * (symBasis ℂ N a).val) B.val]
      have ha : (B.val * (A.val * (symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace =
          ((B.val * A.val) * ((symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace := by
        simp only [Matrix.mul_assoc]
      have hH : ((B.val * A.val) * ((symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace =
          star (A.val * B.val * ((symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, A.skew, B.skew, (symBasis ℂ N a).herm.eq, neg_mul_neg,
          Matrix.trace_mul_comm]
      rw [ha, hH, RCLike.star_def, Complex.conj_re]
    have h4 : ((symBasis ℂ N a).val * A.val * B.val * (symBasis ℂ N a).val).trace =
        (A.val * B.val * ((symBasis ℂ N a).val * (symBasis ℂ N a).val)).trace := by
      rw [Matrix.trace_mul_comm ((symBasis ℂ N a).val * A.val * B.val) (symBasis ℂ N a).val]
      have ha : ((symBasis ℂ N a).val * ((symBasis ℂ N a).val * A.val * B.val)).trace =
          (((symBasis ℂ N a).val * (symBasis ℂ N a).val) * (A.val * B.val)).trace := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
    rw [h1, h2, h3, h4]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum]
  rw [sym_complete_complex hN B.val, sym_complete_complex hN 1]
  have hBtr : B.val.trace = 0 := B.tr
  have h1tr : (1 : Matrix (Fin N) (Fin N) ℂ).trace = (N : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  rw [hBtr, zero_smul, zero_sub, h1tr]
  simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, SkewLie.inner_def, RCLike.re_to_complex]
  have hcomb : 2 * Complex.re (-((1 : ℂ) / (N : ℂ) * (A.val * B.val).trace)) -
      2 * Complex.re ((N : ℂ) * (A.val * B.val).trace -
        (1 : ℂ) / (N : ℂ) * (A.val * B.val).trace) =
      Complex.re ((-2 * (N : ℂ)) * (A.val * B.val).trace) := by
    have heq : 2 * (-((1 : ℂ) / (N : ℂ) * (A.val * B.val).trace)) -
        2 * ((N : ℂ) * (A.val * B.val).trace - (1 : ℂ) / (N : ℂ) * (A.val * B.val).trace) =
        (-2 * (N : ℂ)) * (A.val * B.val).trace := by ring
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.sub_re]
    push_cast
    rw [heq]
  rw [hcomb]
  have hcast : ((-2 * (N : ℝ) : ℝ) : ℂ) = -2 * (N : ℂ) := by
    push_cast
    ring
  rw [← hcast, Complex.re_ofReal_mul]
  ring


/-! ### 4. Concrete Ground Realization -/

/-- Ground witness exercising `casimir_sum_real` and `casimir_sum_complex` at `N = 3`
(`\label{prop:gs-csb-ground}`). -/
theorem ground_cartan_basis :
    (∀ A B : SkewLie ℝ 3,
      ∑ a, inner ℝ (bracketKP A (symBasis ℝ 3 a)) (bracketKP B (symBasis ℝ 3 a)) =
        ((3 : ℝ) + 2) * inner ℝ A B) ∧
    (∀ A B : SkewLie ℂ 3,
      ∑ a, inner ℝ (bracketKP A (symBasis ℂ 3 a)) (bracketKP B (symBasis ℂ 3 a)) =
        (2 * (3 : ℝ)) * inner ℝ A B) :=
  ⟨fun A B ↦ casimir_sum_real (by norm_num) A B,
    fun A B ↦ casimir_sum_complex (by norm_num) A B⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
