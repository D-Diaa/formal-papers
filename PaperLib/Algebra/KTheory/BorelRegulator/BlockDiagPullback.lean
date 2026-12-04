/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
public import PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Block-Diagonal Doubling and Stabilization Pullbacks for Borel's Cohomology Map

Following A. Borel (*Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974), 235–272, §§7–12;
*Ann. Scuola Norm. Sup. Pisa Cl. Sci.* (4) **4** (1977), 613–636) and C. A. Weibel (*The K-book*,
GSM **145**, AMS, 2013, Ch. VI.7), this module constructs block-diagonal doubling and stabilization
maps on `SL_N(R)`, `ArchCartanSpace F₀ N`, and `InvCartanForm F₀ N q`, and proves their exact
geometric compatibility with `borelStableMap` under standard Lean axioms.

1. **Block-Diagonal Algebra**: `blockDiagMat`, `slBlockDouble`, `slStabIncl`, `archCartanDouble`,
   `archCartanStab`, `invCartanDoublePullback`, `invCartanStabPullback`, and
   `alternatingTraceForm_blockDiagDouble`.
2. **Geometric Pullbacks**: `groupCohomology_map_slBlockDouble_borelStableMap` and
   `groupCohomology_map_slStabIncl_borelStableMap` (for `1 ≤ N`, via smooth prism homotopy).
-/

public noncomputable section

open CategoryTheory Matrix MonoidalCategory NumberField Opposite Simplicial TopologicalSpace
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
  PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
  PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
  PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
  TauCeti
open scoped BigOperators ContDiff Manifold Matrix MatrixGroups Matrix.Norms.L2Operator NumberField

namespace PaperLib.Algebra.KTheory.BorelRegulator.BlockDiagPullback

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Block-Diagonal Matrix Algebra and Cartan Pullbacks -/

section BlockDiagAlgebra

/-- Block-diagonal matrix `diag(A, B) ∈ Mat_{N+M}(R)` reindexed along `finSumFinEquiv`
(`\label{def:br-bdp-block}`). -/
@[expose] def blockDiagMat {R : Type*} [Zero R] {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    Matrix (Fin (N + M)) (Fin (N + M)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- Zero block-diagonal matrix identity (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_zero {R : Type*} [Zero R] {N M : ℕ} :
    blockDiagMat (0 : Matrix (Fin N) (Fin N) R) (0 : Matrix (Fin M) (Fin M) R) = 0 := by
  simp [blockDiagMat, Matrix.fromBlocks_zero]

/-- Additivity of `blockDiagMat` (`\label{lem:br-bdp-alg}`). -/
theorem blockDiagMat_add {R : Type*} [AddZeroClass R] {N M : ℕ}
    (A₁ A₂ : Matrix (Fin N) (Fin N) R) (B₁ B₂ : Matrix (Fin M) (Fin M) R) :
    blockDiagMat (A₁ + A₂) (B₁ + B₂) = blockDiagMat A₁ B₁ + blockDiagMat A₂ B₂ := by
  ext i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  cases finSumFinEquiv.symm i with
  | inl a =>
    cases finSumFinEquiv.symm j with
    | inl b => rfl
    | inr b => exact (add_zero 0).symm
  | inr a =>
    cases finSumFinEquiv.symm j with
    | inl b => exact (add_zero 0).symm
    | inr b => rfl

/-- Scalar multiplication compatibility of `blockDiagMat` (`\label{lem:br-bdp-alg}`). -/
theorem blockDiagMat_smul {S R : Type*} [Monoid S] [AddMonoid R] [DistribMulAction S R]
    {N M : ℕ} (c : S) (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    blockDiagMat (c • A) (c • B) = c • blockDiagMat A B := by
  ext i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm i with
  | inl a =>
    cases finSumFinEquiv.symm j with
    | inl b => rfl
    | inr b => exact (smul_zero c).symm
  | inr a =>
    cases finSumFinEquiv.symm j with
    | inl b => exact (smul_zero c).symm
    | inr b => rfl

/-- Identity block-diagonal matrix (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_one {R : Type*} [Zero R] [One R] {N M : ℕ} :
    blockDiagMat (1 : Matrix (Fin N) (Fin N) R) (1 : Matrix (Fin M) (Fin M) R) = 1 := by
  ext i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rcases hi : finSumFinEquiv.symm i with a | a
  · rcases hj : finSumFinEquiv.symm j with b | b
    · have hij : i = j ↔ a = b := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]
        simp
      simp [Matrix.fromBlocks, hij, Matrix.one_apply]
    · have hij : i ≠ j := fun h ↦ by
        rw [h, hj] at hi
        cases hi
      simp [Matrix.fromBlocks, hij]
  · rcases hj : finSumFinEquiv.symm j with b | b
    · have hij : i ≠ j := fun h ↦ by
        rw [h, hj] at hi
        cases hi
      simp [Matrix.fromBlocks, hij]
    · have hij : i = j ↔ a = b := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]
        simp
      simp [Matrix.fromBlocks, hij, Matrix.one_apply]

/-- Multiplicativity of `blockDiagMat` (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_mul {R : Type*} [NonUnitalNonAssocSemiring R] {N M : ℕ}
    (A₁ A₂ : Matrix (Fin N) (Fin N) R) (B₁ B₂ : Matrix (Fin M) (Fin M) R) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  change Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 B₁) *
      Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks A₂ 0 0 B₂) =
    Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂))
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

/-- Conjugate transpose of a block-diagonal matrix (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_conjTranspose {R : Type*} [NonUnitalSemiring R] [StarRing R]
    {N M : ℕ} (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (blockDiagMat A B)ᴴ = blockDiagMat Aᴴ Bᴴ := by
  simp [blockDiagMat, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]

/-- Determinant of a block-diagonal matrix (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_det {R : Type*} [CommRing R] {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (blockDiagMat A B).det = A.det * B.det := by
  simp [blockDiagMat, Matrix.det_fromBlocks_zero₂₁]

/-- Trace of a block-diagonal matrix (`\label{lem:br-bdp-alg}`). -/
@[simp] theorem blockDiagMat_trace {R : Type*} [AddCommMonoid R] {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (blockDiagMat A B).trace = A.trace + B.trace := by
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm
    (fun s ↦ Matrix.fromBlocks A (0 : Matrix (Fin N) (Fin M) R) 0 B s s), Fintype.sum_sum_type]
  rfl

/-- Block-diagonal doubling homomorphism `A ↦ diag(A, A)` on `SL_N(R)`
(`\label{def:br-bdp-block}`). -/
def slBlockDouble (R : Type*) [CommRing R] (N : ℕ) :
    Matrix.SpecialLinearGroup (Fin N) R →* Matrix.SpecialLinearGroup (Fin (N + N)) R where
  toFun A := ⟨blockDiagMat A.1 A.1, by rw [blockDiagMat_det, A.2, mul_one]⟩
  map_one' := Subtype.ext blockDiagMat_one
  map_mul' A B := Subtype.ext (blockDiagMat_mul A.1 B.1 A.1 B.1).symm

/-- Upper-left block stabilization homomorphism `A ↦ diag(A, I_M)` on `SL_N(R)`
(`\label{def:br-bdp-block}`). -/
def slStabIncl (R : Type*) [CommRing R] (N M : ℕ) :
    Matrix.SpecialLinearGroup (Fin N) R →* Matrix.SpecialLinearGroup (Fin (N + M)) R where
  toFun A := ⟨blockDiagMat A.1 1, by rw [blockDiagMat_det, A.2, Matrix.det_one, mul_one]⟩
  map_one' := Subtype.ext blockDiagMat_one
  map_mul' A B := Subtype.ext (by
    change blockDiagMat (A.1 * B.1) 1 = blockDiagMat A.1 1 * blockDiagMat B.1 1
    simp)

/-- Underlying matrix of `slBlockDouble` (`\label{def:br-bdp-block}`). -/
@[simp] theorem coe_slBlockDouble (R : Type*) [CommRing R] (N : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin N) R) :
    (slBlockDouble R N A).1 = blockDiagMat A.1 A.1 := by rfl

/-- Underlying matrix of `slStabIncl` (`\label{def:br-bdp-block}`). -/
@[simp] theorem coe_slStabIncl (R : Type*) [CommRing R] (N M : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin N) R) :
    (slStabIncl R N M A).1 = blockDiagMat A.1 1 := by rfl

/-- Block-diagonal doubling map `X ↦ diag(X, X)` on `ArchCartanSpace F₀ N`
(`\label{def:br-bdp-block}`). -/
def archCartanDouble (F₀ : Type) [Field F₀] (N : ℕ) :
    ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ (N + N) where
  toFun X :=
    (fun w ↦ ⟨blockDiagMat (X.1 w).1 (X.1 w).1, (mem_tracelessHerm _).2
        ⟨by rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
              ← Matrix.star_eq_conjTranspose, ((mem_tracelessHerm _).1 (X.1 w).2).1.star_eq],
         by rw [blockDiagMat_trace, ((mem_tracelessHerm _).1 (X.1 w).2).2, add_zero]⟩⟩,
     fun w ↦ ⟨blockDiagMat (X.2 w).1 (X.2 w).1, (mem_tracelessHerm _).2
        ⟨by rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
              ← Matrix.star_eq_conjTranspose, ((mem_tracelessHerm _).1 (X.2 w).2).1.star_eq],
         by rw [blockDiagMat_trace, ((mem_tracelessHerm _).1 (X.2 w).2).2, add_zero]⟩⟩)
  map_add' _ _ := Prod.ext (funext fun _ ↦ Subtype.ext (blockDiagMat_add _ _ _ _))
    (funext fun _ ↦ Subtype.ext (blockDiagMat_add _ _ _ _))
  map_smul' _ _ := Prod.ext (funext fun _ ↦ Subtype.ext (blockDiagMat_smul _ _ _))
    (funext fun _ ↦ Subtype.ext (blockDiagMat_smul _ _ _))

/-- Upper-left block stabilization map `X ↦ diag(X, 0)` on `ArchCartanSpace F₀ N`
(`\label{def:br-bdp-block}`). -/
def archCartanStab (F₀ : Type) [Field F₀] (N M : ℕ) :
    ArchCartanSpace F₀ N →ₗ[ℝ] ArchCartanSpace F₀ (N + M) where
  toFun X :=
    (fun w ↦ ⟨blockDiagMat (X.1 w).1 0, (mem_tracelessHerm _).2
        ⟨by rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
              ← Matrix.star_eq_conjTranspose, ((mem_tracelessHerm _).1 (X.1 w).2).1.star_eq,
              Matrix.conjTranspose_zero],
         by rw [blockDiagMat_trace, ((mem_tracelessHerm _).1 (X.1 w).2).2, Matrix.trace_zero,
              add_zero]⟩⟩,
     fun w ↦ ⟨blockDiagMat (X.2 w).1 0, (mem_tracelessHerm _).2
        ⟨by rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
              ← Matrix.star_eq_conjTranspose, ((mem_tracelessHerm _).1 (X.2 w).2).1.star_eq,
              Matrix.conjTranspose_zero],
         by rw [blockDiagMat_trace, ((mem_tracelessHerm _).1 (X.2 w).2).2, Matrix.trace_zero,
              add_zero]⟩⟩)
  map_add' X Y := Prod.ext
    (funext fun w ↦ Subtype.ext <| by simpa using blockDiagMat_add (X.1 w).1 (Y.1 w).1 (0 : _) 0)
    (funext fun w ↦ Subtype.ext <| by simpa using blockDiagMat_add (X.2 w).1 (Y.2 w).1 (0 : _) 0)
  map_smul' c X := Prod.ext
    (funext fun w ↦ Subtype.ext <| by simpa using blockDiagMat_smul c (X.1 w).1 (0 : _))
    (funext fun w ↦ Subtype.ext <| by simpa using blockDiagMat_smul c (X.2 w).1 (0 : _))

/-- Pullback of invariant Cartan forms along block-diagonal doubling `archCartanDouble`
(`\label{def:br-bdp-block}`). -/
def invCartanDoublePullback (F₀ : Type) [Field F₀] (N q : ℕ) :
    InvCartanForm F₀ (N + N) q →ₗ[ℝ] InvCartanForm F₀ N q where
  toFun φ := ⟨φ.1.compLinearMap (archCartanDouble F₀ N), (mem_invCartanForm _).2 fun k v ↦ by
    have hk := (mem_archCompactSubgroup _).1 k.2
    let k₂ : archCompactSubgroup F₀ (N + N) :=
      ⟨(fun w ↦ slBlockDouble ℝ N (k.1.1 w), fun w ↦ slBlockDouble ℂ N (k.1.2 w)),
       (mem_archCompactSubgroup _).2 ⟨fun w ↦ Matrix.mem_unitaryGroup_iff.2 (by
          change blockDiagMat (k.1.1 w).1 _ * (blockDiagMat (k.1.1 w).1 _)ᴴ = 1
          rw [blockDiagMat_conjTranspose, blockDiagMat_mul, ← Matrix.star_eq_conjTranspose,
            Matrix.mem_unitaryGroup_iff.1 (hk.1 w), blockDiagMat_one]),
        fun w ↦ Matrix.mem_unitaryGroup_iff.2 (by
          change blockDiagMat (k.1.2 w).1 _ * (blockDiagMat (k.1.2 w).1 _)ᴴ = 1
          rw [blockDiagMat_conjTranspose, blockDiagMat_mul, ← Matrix.star_eq_conjTranspose,
            Matrix.mem_unitaryGroup_iff.1 (hk.2 w), blockDiagMat_one])⟩⟩
    have hcomm : ∀ V, archCartanDouble F₀ N (archCartanAct k V) =
        archCartanAct k₂ (archCartanDouble F₀ N V) := fun V ↦ Prod.ext
      (funext fun w ↦ Subtype.ext <| by
        rw [archCartanAct_fst_val]
        change blockDiagMat ((archCartanAct k V).1 w).1 _ = _
        rw [archCartanAct_fst_val]
        change blockDiagMat _ _ =
          blockDiagMat _ _ * blockDiagMat _ _ * (blockDiagMat _ _)ᴴ
        rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul])
      (funext fun w ↦ Subtype.ext <| by
        rw [archCartanAct_snd_val]
        change blockDiagMat ((archCartanAct k V).2 w).1 _ = _
        rw [archCartanAct_snd_val]
        change blockDiagMat _ _ =
          blockDiagMat _ _ * blockDiagMat _ _ * (blockDiagMat _ _)ᴴ
        rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul])
    simpa [AlternatingMap.compLinearMap_apply, hcomm] using
      (mem_invCartanForm _).1 φ.2 k₂ (fun i ↦ archCartanDouble F₀ N (v i))⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.add_compLinearMap _ _ _)
  map_smul' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

/-- Pullback of invariant Cartan forms along block stabilization `archCartanStab`
(`\label{def:br-bdp-block}`). -/
def invCartanStabPullback (F₀ : Type) [Field F₀] (N M q : ℕ) :
    InvCartanForm F₀ (N + M) q →ₗ[ℝ] InvCartanForm F₀ N q where
  toFun φ := ⟨φ.1.compLinearMap (archCartanStab F₀ N M), (mem_invCartanForm _).2 fun k v ↦ by
    have hk := (mem_archCompactSubgroup _).1 k.2
    let k₂ : archCompactSubgroup F₀ (N + M) :=
      ⟨(fun w ↦ slStabIncl ℝ N M (k.1.1 w), fun w ↦ slStabIncl ℂ N M (k.1.2 w)),
       (mem_archCompactSubgroup _).2 ⟨fun w ↦ Matrix.mem_unitaryGroup_iff.2 (by
          change blockDiagMat (k.1.1 w).1 1 * (blockDiagMat (k.1.1 w).1 1)ᴴ = 1
          rw [blockDiagMat_conjTranspose, Matrix.conjTranspose_one, blockDiagMat_mul,
            ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 (hk.1 w), mul_one,
            blockDiagMat_one]),
        fun w ↦ Matrix.mem_unitaryGroup_iff.2 (by
          change blockDiagMat (k.1.2 w).1 1 * (blockDiagMat (k.1.2 w).1 1)ᴴ = 1
          rw [blockDiagMat_conjTranspose, Matrix.conjTranspose_one, blockDiagMat_mul,
            ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 (hk.2 w), mul_one,
            blockDiagMat_one])⟩⟩
    have hcomm : ∀ V, archCartanStab F₀ N M (archCartanAct k V) =
        archCartanAct k₂ (archCartanStab F₀ N M V) := fun V ↦ Prod.ext
      (funext fun w ↦ Subtype.ext <| by
        rw [archCartanAct_fst_val]
        change blockDiagMat ((archCartanAct k V).1 w).1 0 = _
        rw [archCartanAct_fst_val]
        change blockDiagMat _ 0 =
          blockDiagMat _ 1 * blockDiagMat _ 0 * (blockDiagMat _ 1)ᴴ
        rw [blockDiagMat_conjTranspose, Matrix.conjTranspose_one, blockDiagMat_mul,
          blockDiagMat_mul, mul_zero, zero_mul])
      (funext fun w ↦ Subtype.ext <| by
        rw [archCartanAct_snd_val]
        change blockDiagMat ((archCartanAct k V).2 w).1 0 = _
        rw [archCartanAct_snd_val]
        change blockDiagMat _ 0 =
          blockDiagMat _ 1 * blockDiagMat _ 0 * (blockDiagMat _ 1)ᴴ
        rw [blockDiagMat_conjTranspose, Matrix.conjTranspose_one, blockDiagMat_mul,
          blockDiagMat_mul, mul_zero, zero_mul])
    simpa [AlternatingMap.compLinearMap_apply, hcomm] using
      (mem_invCartanForm _).1 φ.2 k₂ (fun i ↦ archCartanStab F₀ N M (v i))⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.add_compLinearMap _ _ _)
  map_smul' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

/-- Underlying alternating map of `invCartanDoublePullback` (`\label{def:br-bdp-block}`). -/
@[simp] theorem coe_invCartanDoublePullback (F₀ : Type) [Field F₀] (N q : ℕ)
    (φ : InvCartanForm F₀ (N + N) q) :
    (invCartanDoublePullback F₀ N q φ).1 = φ.1.compLinearMap (archCartanDouble F₀ N) := by rfl

/-- Underlying alternating map of `invCartanStabPullback` (`\label{def:br-bdp-block}`). -/
@[simp] theorem coe_invCartanStabPullback (F₀ : Type) [Field F₀] (N M q : ℕ)
    (φ : InvCartanForm F₀ (N + M) q) :
    (invCartanStabPullback F₀ N M q φ).1 = φ.1.compLinearMap (archCartanStab F₀ N M) := by rfl

/-- Real-place matrix entry of `archCartanDouble` (`\label{def:br-bdp-block}`). -/
@[simp] theorem archCartanDouble_fst_val (F₀ : Type) [Field F₀] (N : ℕ)
    (X : ArchCartanSpace F₀ N) (w : RealPlace F₀) :
    ((archCartanDouble F₀ N X).1 w).1 = blockDiagMat (X.1 w).1 (X.1 w).1 := by rfl

/-- Complex-place matrix entry of `archCartanDouble` (`\label{def:br-bdp-block}`). -/
@[simp] theorem archCartanDouble_snd_val (F₀ : Type) [Field F₀] (N : ℕ)
    (X : ArchCartanSpace F₀ N) (w : ComplexPlace F₀) :
    ((archCartanDouble F₀ N X).2 w).1 = blockDiagMat (X.2 w).1 (X.2 w).1 := by rfl

/-- Real-place matrix entry of `archCartanStab` (`\label{def:br-bdp-block}`). -/
@[simp] theorem archCartanStab_fst_val (F₀ : Type) [Field F₀] (N M : ℕ)
    (X : ArchCartanSpace F₀ N) (w : RealPlace F₀) :
    ((archCartanStab F₀ N M X).1 w).1 = blockDiagMat (X.1 w).1 0 := by rfl

/-- Complex-place matrix entry of `archCartanStab` (`\label{def:br-bdp-block}`). -/
@[simp] theorem archCartanStab_snd_val (F₀ : Type) [Field F₀] (N M : ℕ)
    (X : ArchCartanSpace F₀ N) (w : ComplexPlace F₀) :
    ((archCartanStab F₀ N M X).2 w).1 = blockDiagMat (X.2 w).1 0 := by rfl

private theorem orderedMatrixProd_blockDiagDouble {K : Type*} [CommRing K] {N : ℕ}
    (k : ℕ) (hk : 1 ≤ k) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    orderedMatrixProd K (N + N) k (fun i ↦ blockDiagMat (X i) (X i)) =
      blockDiagMat (orderedMatrixProd K N k X) (orderedMatrixProd K N k X) := by
  match k, hk, X with
  | 0, hk, _ => exact absurd hk (by omega)
  | 1, _, _ => rw [orderedMatrixProd_one, orderedMatrixProd_one]
  | k + 2, _, X =>
    rw [orderedMatrixProd_succ K (N + N) (k + 1), orderedMatrixProd_succ K N (k + 1),
      orderedMatrixProd_blockDiagDouble (k + 1) (Nat.succ_pos k) (fun i ↦ X i.succ),
      blockDiagMat_mul]

/-- Pulling back `alternatingTraceForm K (N + N) k` (`1 ≤ k`) along `X ↦ diag(X, X)` scales it by
`2` (`\label{lem:br-bdp-trace-double}`). -/
theorem alternatingTraceForm_blockDiagDouble (K : Type*) [CommRing K] (N : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K (N + N) k (fun i ↦ blockDiagMat (X i) (X i)) =
      (2 : K) * alternatingTraceForm K N k X := by
  rw [alternatingTraceForm_apply_mul, alternatingTraceForm_apply_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [orderedMatrixProd_blockDiagDouble k hk (fun i ↦ X (σ i)), blockDiagMat_trace, ← two_mul]
  ring

end BlockDiagAlgebra

/-! ### 2. Geometric Doubling and Stabilization Pullbacks on `borelStableMap` -/

section GeometricPullbacks

private theorem archCartanDouble_eq_blockDouble (F₀ : Type) [Field F₀] (N : ℕ)
    (X : ArchCartanSpace F₀ N) :
    archCartanDouble F₀ N X = archCartanBlockDouble F₀ N X := by
  have hspecs := archCartanBlock_specs (F₀ := F₀) (N := N) (M := N) (q := 0)
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · rw [archCartanDouble_fst_val, hspecs.2.2.1 X w]
    rfl
  · rw [archCartanDouble_snd_val, hspecs.2.2.2.1 X w]
    rfl

private theorem archCartanStab_eq_upperLeft (F₀ : Type) [Field F₀] (N M : ℕ)
    (X : ArchCartanSpace F₀ N) :
    archCartanStab F₀ N M X = archCartanUpperLeft F₀ N M X := by
  have hspecs := archCartanBlock_specs (F₀ := F₀) (N := N) (M := M) (q := 0)
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · rw [archCartanStab_fst_val, hspecs.1 X w]
    rfl
  · rw [archCartanStab_snd_val, hspecs.2.1 X w]
    rfl

private theorem invCartanDoublePullback_eq_blockDouble (F₀ : Type) [Field F₀] (N q : ℕ)
    (φ : InvCartanForm F₀ (N + N) q) :
    invCartanDoublePullback F₀ N q φ = invCartanBlockDoublePullback F₀ N q φ := by
  have hspecs := archCartanBlock_specs (F₀ := F₀) (N := N) (M := N) (q := q)
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  rw [coe_invCartanDoublePullback, AlternatingMap.compLinearMap_apply, hspecs.2.2.2.2.2 φ v]
  exact congrArg φ.1 (funext fun i ↦ archCartanDouble_eq_blockDouble F₀ N (v i))

private theorem invCartanStabPullback_eq_upperLeft (F₀ : Type) [Field F₀] (N M q : ℕ)
    (φ : InvCartanForm F₀ (N + M) q) :
    invCartanStabPullback F₀ N M q φ = invCartanUpperLeftPullback F₀ N M q φ := by
  have hspecs := archCartanBlock_specs (F₀ := F₀) (N := N) (M := M) (q := q)
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  rw [coe_invCartanStabPullback, AlternatingMap.compLinearMap_apply, hspecs.2.2.2.2.1 φ v]
  exact congrArg φ.1 (funext fun i ↦ archCartanStab_eq_upperLeft F₀ N M (v i))

private theorem map_blockDiagMat {R S : Type*} [Zero R] [Zero S] {N M : ℕ}
    (f : R → S) (hf0 : f 0 = 0)
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (blockDiagMat A B).map f = blockDiagMat (A.map f) (B.map f) := by
  ext i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  cases finSumFinEquiv.symm i with
  | inl a =>
    cases finSumFinEquiv.symm j with
    | inl b => rfl
    | inr b => exact hf0
  | inr a =>
    cases finSumFinEquiv.symm j with
    | inl b => exact hf0
    | inr b => rfl

private theorem barPrefix_map {G H : Type*} [Monoid G] [Monoid H] (α : G →* H)
    (q : ℕ) (g : Fin q → G) (i : Fin (q + 1)) :
    barPrefix (fun r ↦ α (g r)) i = α (barPrefix g i) := by
  match q, g, i with
  | 0, _, _ => exact (map_one α).symm
  | k + 1, g, i =>
    refine Fin.cases (map_one α).symm (fun j ↦ ?_) i
    change α (g 0) * barPrefix (fun r ↦ α (g r.succ)) j = α (g 0 * barPrefix (fun r ↦ g r.succ) j)
    rw [map_mul, barPrefix_map α k (fun r ↦ g r.succ) j]

private theorem archEmbed_slBlockDouble (F₀ : Type) [Field F₀] (N : ℕ)
    (γ : SL(N, 𝓞 F₀)) : archEmbed F₀ (N + N) (slBlockDouble (𝓞 F₀) N γ) =
      (fun w ↦ slBlockDouble ℝ N ((archEmbed F₀ N γ).1 w),
       fun w ↦ slBlockDouble ℂ N ((archEmbed F₀ N γ).2 w)) := by
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · dsimp only
    rw [archEmbed_fst, archEmbed_fst, Matrix.SpecialLinearGroup.map_apply_coe,
      coe_slBlockDouble, coe_slBlockDouble, Matrix.SpecialLinearGroup.map_apply_coe]
    exact map_blockDiagMat _ (map_zero _) γ.1 γ.1
  · dsimp only
    rw [archEmbed_snd, archEmbed_snd, Matrix.SpecialLinearGroup.map_apply_coe,
      coe_slBlockDouble, coe_slBlockDouble, Matrix.SpecialLinearGroup.map_apply_coe]
    exact map_blockDiagMat _ (map_zero _) γ.1 γ.1

private theorem cochainsMap_trivial_apply {G H : Type} [Group G] [Group H] (α : G →* H) (q : ℕ)
    (φ : Rep.res α (Rep.trivial ℝ H ℝ) ⟶ Rep.trivial ℝ G ℝ)
    (hφ : ∀ x : ℝ, φ.hom.toLinearMap x = x) (f : (Fin q → H) → ℝ) (g : Fin q → G) :
    ((groupCohomology.cochainsMap α φ).f q).hom f g = f (fun r ↦ α (g r)) := by
  rw [groupCohomology.cochainsMap_f_hom]
  exact hφ (f (fun r ↦ α (g r)))

private theorem coneSimplex_archConeBlockDouble (F₀ : Type) [Field F₀] [NumberField F₀]
    (N q : ℕ) (g : Fin q → SL(N, 𝓞 F₀)) :
    coneSimplex (fun i ↦ archConeAct
        (archEmbed F₀ (N + N) (barPrefix (fun r ↦ slBlockDouble (𝓞 F₀) N (g r)) i))
        (archConeBasepoint F₀ (N + N))) =
      (smoothSingularSubcomplexMap (archConeBlockDouble (F₀ := F₀) (N := N))
        (contMDiff_archConeBlockDouble F₀ N)).app (op ⦋q⦌)
        (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
          (archConeBasepoint F₀ N))) := by
  have hlaws := archConeBlockDouble_laws (F₀ := F₀) (N := N)
  ext x : 1
  apply Subtype.ext
  rw [SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app]
  let P : Fin (q + 1) → ArchPosCone F₀ N :=
    fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
  have hpts : ∀ j : Fin (q + 1),
      archConeAct (archEmbed F₀ (N + N) (barPrefix (fun r ↦ slBlockDouble (𝓞 F₀) N (g r)) j))
        (archConeBasepoint F₀ (N + N)) = archConeBlockDouble (P j) := by
    intro j
    rw [barPrefix_map (slBlockDouble (𝓞 F₀) N) q g j, archEmbed_slBlockDouble, ← hlaws.1]
    exact (hlaws.2.1 (archEmbed F₀ N (barPrefix g j)) _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (archConeBasepoint F₀ N)).symm
  have hsum := hlaws.2.2 (fun j ↦ (fullSimplexEquivStdSimplex q x).weights j) P
    ((coneSimplex P).toContinuousMap x) (coe_coneSimplex_apply P x)
  change ((coneSimplex _).toContinuousMap x).1 =
    (archConeBlockDouble ((coneSimplex P).toContinuousMap x)).1
  rw [coe_coneSimplex_apply, hsum]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun Q : ArchPosCone F₀ (N + N) ↦
    (fullSimplexEquivStdSimplex q x).weights j • Q.1) (hpts j)

private theorem cochainOfForm_slBlockDouble (F₀ : Type) [Field F₀] [NumberField F₀] (N q : ℕ)
    (φ : InvCartanForm F₀ (N + N) q) (g : Fin q → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    cochainOfForm (invSmoothForm φ) (fun r ↦ slBlockDouble (𝓞 F₀) N (g r)) =
      cochainOfForm (invSmoothForm (invCartanDoublePullback F₀ N q φ)) g := by
  let σ := coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
    (archConeBasepoint F₀ N))
  have hpull : SmoothForm.mpullback (archConeBlockDouble (F₀ := F₀) (N := N))
      (contMDiff_archConeBlockDouble F₀ N) (invSmoothForm φ) =
      invSmoothForm (invCartanDoublePullback F₀ N q φ) := by
    rw [mpullback_archConeBlockDouble_invSmoothForm, invCartanDoublePullback_eq_blockDouble]
  exact (congrArg (fun τ ↦ τ.integral (invSmoothForm φ).1)
      (coneSimplex_archConeBlockDouble F₀ N q g)).trans
    ((SmoothSimplex.integral_smoothSingularSubcomplexMap_app
      (contMDiff_archConeBlockDouble F₀ N) σ (invSmoothForm φ).1).trans
      ((congrArg σ.integral (SmoothForm.coe_mpullback (archConeBlockDouble (F₀ := F₀) (N := N))
        (contMDiff_archConeBlockDouble F₀ N) (invSmoothForm φ)).symm).trans
        (congrArg (fun η : SmoothForm _ _ ℝ q ↦ σ.integral η.1) hpull)))

/-- **Geometric Doubling Compatibility on Group Cohomology**: pulling back `borelStableMap` along
`slBlockDouble (𝓞 F₀) N` coincides with `invCartanDoublePullback`
(`\label{thm:br-bdp-geom-double}`). -/
theorem groupCohomology_map_slBlockDouble_borelStableMap (F₀ : Type) [Field F₀] [NumberField F₀]
    (N q : ℕ) (φ : InvCartanForm F₀ (N + N) q) :
    groupCohomology.map (slBlockDouble (𝓞 F₀) N)
      (𝟙 (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ)) q
      (borelStableMap F₀ (N + N) q φ) =
      borelStableMap F₀ N q (invCartanDoublePullback F₀ N q φ) := by
  let α := slBlockDouble (𝓞 F₀) N
  let A₁ := Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ
  let A₂ := Rep.trivial ℝ SL(N + N, 𝓞 F₀) ℝ
  let φ_id : Rep.res α A₂ ⟶ A₁ := 𝟙 A₁
  let c₂ := groupCohomology.cocyclesMk (A := A₂) (cochainOfForm (invSmoothForm φ))
    (cochainOfForm_invSmoothForm_isCocycle φ)
  have hπ := congrArg (fun f ↦ f.hom c₂) (groupCohomology.π_map α φ_id q)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  rw [borelStableMap_apply, borelStableMap_apply]
  change (groupCohomology.map α φ_id q).hom ((groupCohomology.π A₂ q).hom c₂) =
    (groupCohomology.π A₁ q).hom _
  rw [hπ]
  congr 1
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A₁ q)).1 inferInstance
  have hi := congrArg (fun f ↦ f.hom c₂) (HomologicalComplex.cyclesMap_i
    (groupCohomology.cochainsMap α φ_id) q)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  have hc₂ : (HomologicalComplex.iCycles (groupCohomology.inhomogeneousCochains A₂) q).hom c₂ =
      cochainOfForm (invSmoothForm φ) := groupCohomology.iCocycles_mk _ _
  refine hi.trans ((congrArg _ hc₂).trans
    (Eq.trans ?_ (groupCohomology.iCocycles_mk (A := A₁) _ _).symm))
  funext g
  rw [cochainsMap_trivial_apply α q φ_id (fun _ ↦ rfl)]
  exact cochainOfForm_slBlockDouble F₀ N q φ g

private def smoothClampIcc (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

private theorem smoothClampIcc_zero : smoothClampIcc 0 = (0 : Set.Icc (0 : ℝ) 1) :=
  Subtype.ext Real.smoothTransition.zero

private theorem smoothClampIcc_one : smoothClampIcc 1 = (1 : Set.Icc (0 : ℝ) 1) :=
  Subtype.ext Real.smoothTransition.one

private theorem contMDiff_smoothClampIcc :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ smoothClampIcc :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨Real.smoothTransition.continuous.subtype_mk _, Real.smoothTransition.contDiff.contMDiff⟩

private def detHomotopyReal {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (p : ℝ × ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  archConeDetHomotopy (p.2, smoothClampIcc p.1)

private def detNormCone {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  archConeDetHomotopy (P, (1 : Set.Icc (0 : ℝ) 1))

private theorem contMDiff_detHomotopyReal (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ArchHermSpace F₀ N))
      𝓘(ℝ, ArchHermSpace F₀ N) ∞ (detHomotopyReal (F₀ := F₀) (N := N)) :=
  (archConeDetHomotopy_specs F₀ N).1.comp
    (contMDiff_snd.prodMk (contMDiff_smoothClampIcc.comp contMDiff_fst))

private theorem contMDiff_detNormCone (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (detNormCone (F₀ := F₀) (N := N)) :=
  (archConeDetHomotopy_specs F₀ N).1.comp (contMDiff_id.prodMk contMDiff_const)

private theorem detHomotopyReal_zero {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (P : ArchPosCone F₀ N) : detHomotopyReal (0, P) = P := by
  change archConeDetHomotopy (P, smoothClampIcc 0) = P
  rw [smoothClampIcc_zero]
  exact (archConeDetHomotopy_specs F₀ N).2.1 P

private theorem detHomotopyReal_one {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (P : ArchPosCone F₀ N) : detHomotopyReal (1, P) = detNormCone P := by
  change archConeDetHomotopy (P, smoothClampIcc 1) = archConeDetHomotopy (P, 1)
  rw [smoothClampIcc_one]

private theorem detHomotopyReal_archConeAct {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (t : ℝ) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    detHomotopyReal (t, archConeAct g P) = archConeAct g (detHomotopyReal (t, P)) :=
  (archConeDetHomotopy_specs F₀ N).2.2 g P (smoothClampIcc t)

private theorem mpullback_archConeUpperLeft_detNormCone {F₀ : Type} [Field F₀] [NumberField F₀]
    {N M q : ℕ} (hN : 1 ≤ N) (φ : InvCartanForm F₀ (N + M) q) :
    SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N)) (contMDiff_detNormCone F₀ N)
        (SmoothForm.mpullback (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
          (contMDiff_archConeUpperLeft F₀ N M) (invSmoothForm φ)) =
      invSmoothForm (invCartanStabPullback F₀ N M q φ) := by
  rw [SmoothForm.mpullback_mpullback, invCartanStabPullback_eq_upperLeft]
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact mpullback_upperLeft_detNorm_invSmoothForm F₀ hN φ

private theorem archEmbed_slStabIncl (F₀ : Type) [Field F₀] (N M : ℕ)
    (γ : SL(N, 𝓞 F₀)) : archEmbed F₀ (N + M) (slStabIncl (𝓞 F₀) N M γ) =
      (fun w ↦ slStabIncl ℝ N M ((archEmbed F₀ N γ).1 w),
       fun w ↦ slStabIncl ℂ N M ((archEmbed F₀ N γ).2 w)) := by
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · dsimp only
    rw [archEmbed_fst, archEmbed_fst, Matrix.SpecialLinearGroup.map_apply_coe,
      coe_slStabIncl, coe_slStabIncl, Matrix.SpecialLinearGroup.map_apply_coe,
      map_blockDiagMat _ (map_zero _) γ.1 1, Matrix.map_one _ (map_zero _) (map_one _)]
  · dsimp only
    rw [archEmbed_snd, archEmbed_snd, Matrix.SpecialLinearGroup.map_apply_coe,
      coe_slStabIncl, coe_slStabIncl, Matrix.SpecialLinearGroup.map_apply_coe,
      map_blockDiagMat _ (map_zero _) γ.1 1, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem smoothSingularChainHomotopy_equiv {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {f₀ f₁ T : X → X} (hf₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f₀)
    (hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f₁) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T)
    (Htop : TopCat.Homotopy (TopCat.ofHom ⟨f₀, hf₀.continuous⟩)
      (TopCat.ofHom ⟨f₁, hf₁.continuous⟩))
    {H : ℝ × X → X} (hH : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ H)
    (hH_eq : ∀ p : unitInterval × X, H (p.1, p.2) = Htop p)
    (hcomm : ∀ (t : unitInterval) (x : X), Htop (t, T x) = T (Htop (t, x))) (n : ℕ) :
    let Hch := (smoothSingularSubcomplexHomotopy (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
      hf₀ hf₁ Htop hH hH_eq).chainComplexMap (ModuleCat.of ℝ ℝ)
    (SSet.chainComplexMap (smoothSingularSubcomplexMap T hT) (ModuleCat.of ℝ ℝ)).f n ≫
        Hch.hom n (n + 1) =
      Hch.hom n (n + 1) ≫
        (SSet.chainComplexMap (smoothSingularSubcomplexMap T hT) (ModuleCat.of ℝ ℝ)).f (n + 1) := by
  intro Hch
  let S : SSet := smoothSingularSubcomplex 𝓘(ℝ, E) X
  let Hss := smoothSingularSubcomplexHomotopy (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) hf₀ hf₁ Htop hH hH_eq
  let Tg : S ⟶ S := smoothSingularSubcomplexMap T hT
  let TgTop : TopCat.of X ⟶ TopCat.of X := TopCat.ofHom ⟨T, hT.continuous⟩
  have htop_comm : (TgTop ▷ TopCat.I) ≫ Htop.h = Htop.h ≫ TgTop := by
    ext ⟨x, t⟩
    exact hcomm (TopCat.I.homeomorph t) x
  have hss_comm : (Tg ▷ Δ[1]) ≫ Hss.h = Hss.h ≫ Tg := by
    rw [← cancel_mono (smoothSingularSubcomplex 𝓘(ℝ, E) X).ι]
    calc ((Tg ▷ Δ[1]) ≫ Hss.h) ≫ (smoothSingularSubcomplex 𝓘(ℝ, E) X).ι
        = (Tg ▷ Δ[1]) ≫ ((smoothSingularSubcomplex 𝓘(ℝ, E) X).ι ▷ Δ[1]) ≫ Htop.toSSet.h := by
          rw [Category.assoc, smoothSingularSubcomplexHomotopy_h_ι]
      _ = (((smoothSingularSubcomplex 𝓘(ℝ, E) X).ι ≫ TopCat.toSSet.map TgTop) ▷ Δ[1]) ≫
            Htop.toSSet.h := by
          rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, smoothSingularSubcomplexMap_ι]
      _ = ((smoothSingularSubcomplex 𝓘(ℝ, E) X).ι ▷ Δ[1]) ≫ (TopCat.toSSet.map TgTop ▷ Δ[1]) ≫
            Htop.toSSet.h := by rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = ((smoothSingularSubcomplex 𝓘(ℝ, E) X).ι ▷ Δ[1]) ≫
            Htop.toSSet.h ≫ TopCat.toSSet.map TgTop := by
          congr 1
          simp only [TopCat.Homotopy.toSSet, Category.assoc]
          rw [← Category.assoc (TopCat.toSSet.map TgTop ▷ Δ[1]),
            show (TopCat.toSSet.map TgTop ▷ Δ[1]) ≫
                (TopCat.toSSet.obj (TopCat.of X) ◁ SSet.stdSimplex.toSSetObjI) =
                (TopCat.toSSet.obj (TopCat.of X) ◁ SSet.stdSimplex.toSSetObjI) ≫
                (TopCat.toSSet.map TgTop ▷ TopCat.toSSet.obj TopCat.I) from
              (MonoidalCategory.whisker_exchange _ _).symm, Category.assoc,
            ← Category.assoc (TopCat.toSSet.map TgTop ▷ _),
            Functor.LaxMonoidal.μ_natural_left TopCat.toSSet TgTop, Category.assoc,
            ← Functor.map_comp, htop_comm, Functor.map_comp]
      _ = (Hss.h ≫ Tg) ≫ (smoothSingularSubcomplex 𝓘(ℝ, E) X).ι := by
          rw [Category.assoc, smoothSingularSubcomplexMap_ι, ← Category.assoc,
            ← smoothSingularSubcomplexHomotopy_h_ι (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
              hf₀ hf₁ Htop hH hH_eq, Category.assoc]
  have hsim_comm : ∀ i : Fin (n + 1), Tg.app (op ⦋n⦌) ≫ Hss.toSimplicialObjectHomotopy.h i =
      Hss.toSimplicialObjectHomotopy.h i ≫ Tg.app (op ⦋n + 1⦌) := fun i ↦ by
    ext σ
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      SSet.Homotopy.toSimplicialObjectHomotopy]
    let yσ : Δ[n] ⟶ S := SSet.yonedaEquiv.symm σ
    rw [show (SSet.yonedaEquiv.symm (Tg.app (op ⦋n⦌) σ) : Δ[n] ⟶ S) = yσ ≫ Tg from
      (SSet.yonedaEquiv_symm_comp _ _).symm, MonoidalCategory.comp_whiskerRight,
      Category.assoc, hss_comm]
    rfl
  dsimp only [Hch, SSet.Homotopy.chainComplexMap, SimplicialObject.Homotopy.sSetChainComplexMap,
    SimplicialObject.Homotopy.toChainHomotopy]
  simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
    Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  change ((Limits.sigmaConst.obj (ModuleCat.of ℝ ℝ)).map (Tg.app (op ⦋n⦌))) ≫
      ((Limits.sigmaConst.obj (ModuleCat.of ℝ ℝ)).map (Hss.toSimplicialObjectHomotopy.h i)) =
    ((Limits.sigmaConst.obj (ModuleCat.of ℝ ℝ)).map (Hss.toSimplicialObjectHomotopy.h i)) ≫
      ((Limits.sigmaConst.obj (ModuleCat.of ℝ ℝ)).map (Tg.app (op ⦋n + 1⦌)))
  rw [← Functor.map_comp, ← Functor.map_comp, hsim_comm i]

private theorem cochainOfForm_homotopy_term0 {F₀ : Type} [Field F₀] [NumberField F₀] {N k : ℕ}
    (η₀ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (k + 1))
    (hη₀_inv : ∀ g : ArchProd F₀ N,
      SmoothForm.mpullback (archConeAct g) (contMDiff_archConeAct g) η₀ = η₀)
    (hdet_md : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (detNormCone (F₀ := F₀) (N := N)))
    (Htop : TopCat.Homotopy (TopCat.ofHom ⟨id, continuous_id⟩)
      (TopCat.ofHom ⟨detNormCone (F₀ := F₀) (N := N), hdet_md.continuous⟩))
    (hH_eq : ∀ p : unitInterval × ArchPosCone F₀ N, detHomotopyReal (p.1, p.2) = Htop p)
    (g : ArchProd F₀ N) (τ : (smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N)
      (ArchPosCone F₀ N) : SSet) _⦋k⦌) :
    let I := 𝓘(ℝ, ArchHermSpace F₀ N)
    let X := ArchPosCone F₀ N
    let Hch := (smoothSingularSubcomplexHomotopy (I := I) (J := I)
      (contMDiff_id (I := I) (n := ∞)) hdet_md Htop (contMDiff_detHomotopyReal F₀ N)
      hH_eq).chainComplexMap (ModuleCat.of ℝ ℝ)
    (integrationCochain η₀.1).hom ((Hch.hom k (k + 1)).hom
      (((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        ((smoothSingularSubcomplexMap (archConeAct g) (contMDiff_archConeAct g)).app
          (op ⦋k⦌) τ)).hom 1)) =
    (integrationCochain η₀.1).hom ((Hch.hom k (k + 1)).hom
      (((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) τ).hom 1)) := by
  intro I X Hch
  let ιτ := ((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) τ).hom 1
  have hι := congrArg (fun f ↦ (integrationCochain η₀.1).hom ((Hch.hom k (k + 1)).hom (f.hom 1)))
    (SSet.ι_chainComplexMap_f (smoothSingularSubcomplex I X) (smoothSingularSubcomplex I X)
      (smoothSingularSubcomplexMap (archConeAct g) (contMDiff_archConeAct g))
      (ModuleCat.of ℝ ℝ) τ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hι
  rw [← hι]
  have hcomm_top : ∀ (t : unitInterval) (Q : X),
      Htop (t, archConeAct g Q) = archConeAct g (Htop (t, Q)) := fun t Q ↦
    (hH_eq (t, archConeAct g Q)).symm.trans
      ((detHomotopyReal_archConeAct (t : ℝ) g Q).trans (congrArg (archConeAct g) (hH_eq (t, Q))))
  have heq := congrArg (fun f ↦ (integrationCochain η₀.1).hom (f.hom ιτ))
    (smoothSingularChainHomotopy_equiv (contMDiff_id (I := I) (n := ∞)) hdet_md
      (contMDiff_archConeAct g) Htop (contMDiff_detHomotopyReal F₀ N) hH_eq hcomm_top k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at heq
  rw [heq]
  have hnat := congrArg (fun f ↦ f.hom ((Hch.hom k (k + 1)).hom ιτ))
    (integrationCochain_naturality (contMDiff_archConeAct g) η₀.1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  exact hnat.trans ((congrArg (fun φ ↦ (integrationCochain φ).hom ((Hch.hom k (k + 1)).hom ιτ))
    (SmoothForm.coe_mpullback (archConeAct g) (contMDiff_archConeAct g) η₀).symm).trans
    (congrArg (fun φ ↦ (integrationCochain φ).hom ((Hch.hom k (k + 1)).hom ιτ))
      (congrArg Subtype.val (hη₀_inv g))))

private theorem cochainOfForm_homotopy_endpoints {F₀ : Type} [Field F₀] [NumberField F₀] {N q : ℕ}
    (η₀ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q)
    (hη₀_closed : mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η₀ = 0)
    (hdet_md : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (detNormCone (F₀ := F₀) (N := N)))
    (g : Fin q → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (c : ((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (q + 1)) :
    let I := 𝓘(ℝ, ArchHermSpace F₀ N)
    let X := ArchPosCone F₀ N
    let σ : SmoothSimplex I X q := coneSimplex fun i ↦
      archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
    let ισ := ((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1
    ((integrationCochain η₀.1).hom
        ((((smoothSingularSubcomplex I X : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
          (q + 1) q).hom c) = 0) ∧
    ((integrationCochain η₀.1).hom
        (((SSet.chainComplexMap (smoothSingularSubcomplexMap id (contMDiff_id (I := I) (n := ∞)))
          (ModuleCat.of ℝ ℝ)).f q).hom ισ) = cochainOfForm η₀ g) ∧
    ((integrationCochain η₀.1).hom
        (((SSet.chainComplexMap (smoothSingularSubcomplexMap (detNormCone (F₀ := F₀) (N := N))
          hdet_md) (ModuleCat.of ℝ ℝ)).f q).hom ισ) =
        cochainOfForm (SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N)) hdet_md η₀) g) := by
  intro I X σ ισ
  refine ⟨?_, ?_, ?_⟩
  · have hst := congrArg (fun f ↦ f.hom c) (d_comp_integrationCochain_eq_zero (I := I) (φ := η₀.1)
      (η₀.isSmoothForm.of_le (by exact_mod_cast le_top))
      (by
        rw [← mextDerivₗ_apply]
        exact congrArg Subtype.val hη₀_closed))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hst
    exact hst
  · have hnat := congrArg (fun f ↦ f.hom ισ)
      (integrationCochain_naturality (contMDiff_id (I := I) (n := ∞)) η₀.1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ισ] at hnat
    exact hnat.trans ((integrationCochain_ιChainComplex _ σ 1).trans
      ((one_smul ℝ _).trans ((congrArg σ.integral (SmoothForm.coe_mpullback id
        (contMDiff_id (I := I) (n := ∞)) η₀).symm).trans (congrArg σ.integral (congrArg Subtype.val
          (LinearMap.congr_fun (SmoothForm.mpullback_id (I := I) (M := X)) η₀))))))
  · have hnat := congrArg (fun f ↦ f.hom ισ) (integrationCochain_naturality hdet_md η₀.1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ισ] at hnat
    exact hnat.trans ((integrationCochain_ιChainComplex _ σ 1).trans
      ((one_smul ℝ _).trans (congrArg σ.integral
        (SmoothForm.coe_mpullback (detNormCone (F₀ := F₀) (N := N)) hdet_md η₀).symm)))

private theorem eval_homotopy_sub {C : ChainComplex (ModuleCat ℝ) ℕ} {f g : C ⟶ C}
    (H : Homotopy f g) {k : ℕ} (ev : C.X (k + 1) ⟶ ModuleCat.of ℝ ℝ) (x : C.X (k + 1))
    (h0 : ev.hom ((C.d (k + 2) (k + 1)).hom ((H.hom (k + 1) (k + 2)).hom x)) = 0) :
    ev.hom ((f.f (k + 1)).hom x) - ev.hom ((g.f (k + 1)).hom x) =
      ev.hom ((H.hom k (k + 1)).hom ((C.d (k + 1) k).hom x)) := by
  have hcomm := congrArg (fun φ ↦ ev.hom (φ.hom x)) (H.comm (k + 1))
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) from rfl)] at hcomm
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, h0, add_zero] at hcomm
  linarith

private theorem eval_homotopy_zero {C : ChainComplex (ModuleCat ℝ) ℕ} {f g : C ⟶ C}
    (H : Homotopy f g) (ev : C.X 0 ⟶ ModuleCat.of ℝ ℝ) (x : C.X 0)
    (h0 : ev.hom ((C.d 1 0).hom ((H.hom 0 1).hom x)) = 0) :
    ev.hom ((f.f 0).hom x) = ev.hom ((g.f 0).hom x) := by
  have hcomm := congrArg (fun φ ↦ ev.hom (φ.hom x)) (H.comm 0)
  rw [dNext_eq_zero _ 0 (fun h ↦ Nat.succ_ne_zero _ h),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at hcomm
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, zero_add, h0] at hcomm
  exact hcomm

private theorem eval_chainComplex_d_coneSimplex {F₀ : Type} [Field F₀] [NumberField F₀] {N k : ℕ}
    (eval : ((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k ⟶ ModuleCat.of ℝ ℝ)
    (hterm0 : ∀ (g : ArchProd F₀ N) (τ : (smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N)
        (ArchPosCone F₀ N) : SSet) _⦋k⦌),
      eval.hom (((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) :
        SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        ((smoothSingularSubcomplexMap (archConeAct g) (contMDiff_archConeAct g)).app
          (op ⦋k⦌) τ)).hom 1) =
      eval.hom (((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) :
        SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) τ).hom 1))
    (g : Fin (k + 1) → SL(N, 𝓞 F₀)) :
    let I := 𝓘(ℝ, ArchHermSpace F₀ N)
    let X := ArchPosCone F₀ N
    eval.hom ((((smoothSingularSubcomplex I X : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      (k + 1) k).hom (((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        (coneSimplex fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
          (archConeBasepoint F₀ N))).hom 1)) =
    inhomogeneousCochains.d (Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ) k
      (fun h ↦ eval.hom (((smoothSingularSubcomplex I X : SSet).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (coneSimplex fun i ↦ archConeAct (archEmbed F₀ N (barPrefix h i))
          (archConeBasepoint F₀ N))).hom 1)) g := by
  intro I X
  let P : Fin (k + 2) → X := fun i ↦
    archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
  let σ : SmoothSimplex I X (k + 1) := coneSimplex P
  have hd_σ := congrArg (fun f ↦ eval.hom (f.hom 1))
    ((smoothSingularSubcomplex I X : SSet).ιChainComplex_d (R := ModuleCat.of ℝ ℝ) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply, map_sum, map_zsmul] at hd_σ
  rw [hd_σ, inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_zsmul, σ, I, X, delta_coneSimplex]
    have h0 : P ∘ (0 : Fin (k + 2)).succAbove = fun j ↦
        archConeAct (archEmbed F₀ N (g 0))
          (archConeAct (archEmbed F₀ N (barPrefix (fun i ↦ g i.succ) j))
            (archConeBasepoint F₀ N)) := funext fun j ↦ by
      simp only [Function.comp_apply, P, barPrefix_succAbove_zero, map_mul, archConeAct_mul]
    rw [h0, ← map_archConeAct_coneSimplex]
    exact hterm0 (archEmbed F₀ N (g 0)) _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, σ, I, X, delta_coneSimplex, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    exact congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ ((j : ℕ) + 1) • x)
      (congrArg (fun τ ↦ eval.hom (((smoothSingularSubcomplex I X : SSet).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) τ).hom 1)) (congrArg coneSimplex <| funext fun r ↦ by
          simp only [Function.comp_apply, P, barPrefix_succAbove_succ]))

private theorem cochainOfForm_sub_detNormCone_eq_d {F₀ : Type} [Field F₀] [NumberField F₀]
    {N k : ℕ} (η₀ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (k + 1))
    (hη₀_closed : mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) (k + 1) η₀ = 0)
    (hη₀_inv : ∀ g : ArchProd F₀ N,
      SmoothForm.mpullback (archConeAct g) (contMDiff_archConeAct g) η₀ = η₀)
    (hdet_md : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (detNormCone (F₀ := F₀) (N := N))) :
    ∃ β : (Fin k → SL(N, 𝓞 F₀)) → ℝ,
      cochainOfForm η₀ - cochainOfForm (SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N))
          hdet_md η₀) = inhomogeneousCochains.d (Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ) k β := by
  let I := 𝓘(ℝ, ArchHermSpace F₀ N)
  let X := ArchPosCone F₀ N
  let Htop : TopCat.Homotopy (TopCat.ofHom ⟨id, continuous_id⟩)
      (TopCat.ofHom ⟨detNormCone (F₀ := F₀) (N := N), hdet_md.continuous⟩) :=
    homotopyOfRealProd (contMDiff_detHomotopyReal F₀ N).continuous
      detHomotopyReal_zero detHomotopyReal_one
  let hH_eq : ∀ p : unitInterval × X, detHomotopyReal (p.1, p.2) = Htop p :=
    fun p ↦ (homotopyOfRealProd_apply (contMDiff_detHomotopyReal F₀ N).continuous
      detHomotopyReal_zero detHomotopyReal_one p).symm
  let Hch := (smoothSingularSubcomplexHomotopy (I := I) (J := I) (contMDiff_id (I := I) (n := ∞))
    hdet_md Htop (contMDiff_detHomotopyReal F₀ N) hH_eq).chainComplexMap (ModuleCat.of ℝ ℝ)
  let ev := Hch.hom k (k + 1) ≫ integrationCochain η₀.1
  refine ⟨fun h ↦ ev.hom (((smoothSingularSubcomplex I X : SSet).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (coneSimplex fun i ↦ archConeAct (archEmbed F₀ N (barPrefix h i))
        (archConeBasepoint F₀ N))).hom 1), funext fun g ↦ ?_⟩
  let σ : SmoothSimplex I X (k + 1) := coneSimplex fun i ↦
    archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
  let ισ := ((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1
  obtain ⟨hd_zero, hL, hR⟩ := cochainOfForm_homotopy_endpoints η₀ hη₀_closed hdet_md g
    ((Hch.hom (k + 1) (k + 2)).hom ισ)
  exact (congrArg₂ (· - ·) hL.symm hR.symm).trans
    ((eval_homotopy_sub Hch (integrationCochain η₀.1) ισ hd_zero).trans
      (eval_chainComplex_d_coneSimplex ev (cochainOfForm_homotopy_term0 η₀ hη₀_inv hdet_md Htop
        hH_eq) g))

private theorem cochainOfForm_detNormCone_zero {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (η₀ : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 0)
    (hη₀_closed : mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₀ = 0)
    (hdet_md : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (detNormCone (F₀ := F₀) (N := N))) :
    cochainOfForm η₀ =
      cochainOfForm (SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N)) hdet_md η₀) := by
  let I := 𝓘(ℝ, ArchHermSpace F₀ N)
  let X := ArchPosCone F₀ N
  let Htop : TopCat.Homotopy (TopCat.ofHom ⟨id, continuous_id⟩)
      (TopCat.ofHom ⟨detNormCone (F₀ := F₀) (N := N), hdet_md.continuous⟩) :=
    homotopyOfRealProd (contMDiff_detHomotopyReal F₀ N).continuous
      detHomotopyReal_zero detHomotopyReal_one
  let hH_eq : ∀ p : unitInterval × X, detHomotopyReal (p.1, p.2) = Htop p :=
    fun p ↦ (homotopyOfRealProd_apply (contMDiff_detHomotopyReal F₀ N).continuous
      detHomotopyReal_zero detHomotopyReal_one p).symm
  let Hch := (smoothSingularSubcomplexHomotopy (I := I) (J := I) (contMDiff_id (I := I) (n := ∞))
    hdet_md Htop (contMDiff_detHomotopyReal F₀ N) hH_eq).chainComplexMap (ModuleCat.of ℝ ℝ)
  funext g
  let σ : SmoothSimplex I X 0 := coneSimplex fun i ↦
    archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
  let ισ := ((smoothSingularSubcomplex I X : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1
  obtain ⟨hd_zero, hL, hR⟩ := cochainOfForm_homotopy_endpoints η₀ hη₀_closed hdet_md g
    ((Hch.hom 0 1).hom ισ)
  exact hL.symm.trans ((eval_homotopy_zero Hch (integrationCochain η₀.1) ισ hd_zero).trans hR)

private theorem eqToHom_comp_d_cochain {C : CochainComplex (ModuleCat ℝ) ℕ} {i i' j : ℕ}
    (h : i = i') : eqToHom (congrArg C.X h) ≫ C.d i' j = C.d i j := by
  subst h
  simp

private theorem cochainOfForm_slStabIncl (F₀ : Type) [Field F₀] [NumberField F₀] (N M q : ℕ)
    (φ : InvCartanForm F₀ (N + M) q) (g : Fin q → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    cochainOfForm (invSmoothForm φ) (fun r ↦ slStabIncl (𝓞 F₀) N M (g r)) =
      cochainOfForm (SmoothForm.mpullback (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
        (contMDiff_archConeUpperLeft F₀ N M) (invSmoothForm φ)) g := by
  let α := slStabIncl (𝓞 F₀) N M
  have hlaws := archConeUpperLeft_laws (F₀ := F₀) (N := N) (M := M)
  have hsimp : coneSimplex (fun i ↦ archConeAct (archEmbed F₀ (N + M)
        (barPrefix (fun r ↦ α (g r)) i)) (archConeBasepoint F₀ (N + M))) =
      (smoothSingularSubcomplexMap (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
        (contMDiff_archConeUpperLeft F₀ N M)).app (op ⦋q⦌)
        (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
          (archConeBasepoint F₀ N))) := by
    ext x : 1
    apply Subtype.ext
    rw [SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app]
    have hsum1 : ∑ j : Fin (q + 1), (fullSimplexEquivStdSimplex q x).weights j = 1 := by
      rw [Fin.sum_univ_succ, fullSimplexEquivStdSimplex_weights_zero]
      simp_rw [fullSimplexEquivStdSimplex_weights_succ]
      ring
    let P : Fin (q + 1) → ArchPosCone F₀ N :=
      fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i)) (archConeBasepoint F₀ N)
    have hpts : ∀ j : Fin (q + 1),
        archConeAct (archEmbed F₀ (N + M) (barPrefix (fun r ↦ α (g r)) j))
          (archConeBasepoint F₀ (N + M)) = archConeUpperLeft (M := M) (P j) := by
      intro j
      rw [barPrefix_map α q g j, archEmbed_slStabIncl, ← hlaws.1]
      exact (hlaws.2.1 (archEmbed F₀ N (barPrefix g j)) _ (fun _ ↦ rfl) (fun _ ↦ rfl)
        (archConeBasepoint F₀ N)).symm
    have hsum := hlaws.2.2 (fun j ↦ (fullSimplexEquivStdSimplex q x).weights j) hsum1 P
      ((coneSimplex P).toContinuousMap x) (coe_coneSimplex_apply P x)
    change ((coneSimplex _).toContinuousMap x).1 =
      (archConeUpperLeft (M := M) ((coneSimplex P).toContinuousMap x)).1
    rw [coe_coneSimplex_apply, hsum]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun Q : ArchPosCone F₀ (N + M) ↦
      (fullSimplexEquivStdSimplex q x).weights j • Q.1) (hpts j)
  let σ := coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i))
    (archConeBasepoint F₀ N))
  exact (congrArg (fun τ ↦ τ.integral (invSmoothForm φ).1) hsimp).trans
    ((SmoothSimplex.integral_smoothSingularSubcomplexMap_app _ σ (invSmoothForm φ).1).trans
      (congrArg σ.integral (SmoothForm.coe_mpullback
        (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
        (contMDiff_archConeUpperLeft F₀ N M) (invSmoothForm φ)).symm))

private theorem groupCohomology_π_eq_of_sub_eq_d {G : Type} [Group G] (k : ℕ)
    (z₀ z₁ : groupCohomology.cocycles (Rep.trivial ℝ G ℝ) (k + 1)) (β : (Fin k → G) → ℝ)
    (hdiff : (groupCohomology.iCocycles (Rep.trivial ℝ G ℝ) (k + 1)).hom z₀ -
        (groupCohomology.iCocycles (Rep.trivial ℝ G ℝ) (k + 1)).hom z₁ =
      inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) k β) :
    (groupCohomology.π (Rep.trivial ℝ G ℝ) (k + 1)).hom z₀ =
      (groupCohomology.π (Rep.trivial ℝ G ℝ) (k + 1)).hom z₁ := by
  let A₁ := Rep.trivial ℝ G ℝ
  let C₁ := groupCohomology.inhomogeneousCochains A₁
  have hprev : (ComplexShape.up ℕ).prev (k + 1) = k := (ComplexShape.up ℕ).prev_eq' rfl
  let e : C₁.X k ⟶ (C₁.sc (k + 1)).X₁ := eqToHom (congrArg C₁.X hprev.symm)
  have hsub : z₀ - z₁ = ((C₁.sc (k + 1)).toCycles).hom (e.hom β) := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A₁ (k + 1))).1 inferInstance
    rw [map_sub, hdiff]
    have hti := congrArg (fun f ↦ f.hom (e.hom β)) (C₁.sc (k + 1)).toCycles_i
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hti
    have h2 := congrArg (fun f ↦ f.hom β)
      (eqToHom_comp_d_cochain (C := C₁) (j := k + 1) hprev.symm)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    rw [show C₁.d k (k + 1) = inhomogeneousCochains.d A₁ k from
      groupCohomology.inhomogeneousCochains.d_def A₁ k] at h2
    exact h2.symm.trans hti.symm
  rw [← sub_eq_zero, ← map_sub, hsub]
  have hcomp := congrArg (fun f ↦ f.hom (e.hom β)) (C₁.sc (k + 1)).toCycles_comp_homologyπ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hcomp
  exact hcomp

private theorem groupCohomology_map_slStabIncl_aux (F₀ : Type) [Field F₀] [NumberField F₀]
    (N M q : ℕ) (φ : InvCartanForm F₀ (N + M) q) :
    ∃ z₀ : groupCohomology.cocycles (Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ) q,
      groupCohomology.map (slStabIncl (𝓞 F₀) N M)
        (𝟙 (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ)) q
        (borelStableMap F₀ (N + M) q φ) =
        (groupCohomology.π (Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ) q).hom z₀ ∧
      (groupCohomology.iCocycles (Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ) q).hom z₀ =
        cochainOfForm (SmoothForm.mpullback (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
          (contMDiff_archConeUpperLeft F₀ N M) (invSmoothForm φ)) := by
  let α := slStabIncl (𝓞 F₀) N M
  let A₁ := Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ
  let A₂ := Rep.trivial ℝ SL(N + M, 𝓞 F₀) ℝ
  let φ_id : Rep.res α A₂ ⟶ A₁ := 𝟙 A₁
  let c₂ := groupCohomology.cocyclesMk (A := A₂) (cochainOfForm (invSmoothForm φ))
    (cochainOfForm_invSmoothForm_isCocycle φ)
  refine ⟨(groupCohomology.cocyclesMap α φ_id q).hom c₂, ?_, ?_⟩
  · have hπ := congrArg (fun f ↦ f.hom c₂) (groupCohomology.π_map α φ_id q)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    rw [borelStableMap_apply]
    exact hπ
  · have hi := congrArg (fun f ↦ f.hom c₂) (HomologicalComplex.cyclesMap_i
      (groupCohomology.cochainsMap α φ_id) q)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
    have hc₂ : (HomologicalComplex.iCycles (groupCohomology.inhomogeneousCochains A₂) q).hom c₂ =
        cochainOfForm (invSmoothForm φ) := groupCohomology.iCocycles_mk _ _
    refine hi.trans ((congrArg _ hc₂).trans (funext fun g ↦ ?_))
    rw [cochainsMap_trivial_apply α q φ_id (fun _ ↦ rfl)]
    exact cochainOfForm_slStabIncl F₀ N M q φ g

/-- **Geometric Stabilization Compatibility on Group Cohomology**: for `1 ≤ N`, pulling back
`borelStableMap` along `slStabIncl (𝓞 F₀) N M` coincides with `invCartanStabPullback`
(`\label{thm:br-bdp-geom-stab}`). -/
theorem groupCohomology_map_slStabIncl_borelStableMap (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 1 ≤ N) (M q : ℕ) (φ : InvCartanForm F₀ (N + M) q) :
    groupCohomology.map (slStabIncl (𝓞 F₀) N M)
      (𝟙 (Rep.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℝ)) q
      (borelStableMap F₀ (N + M) q φ) =
      borelStableMap F₀ N q (invCartanStabPullback F₀ N M q φ) := by
  let A₁ := Rep.trivial ℝ SL(N, 𝓞 F₀) ℝ
  let hdet_md := contMDiff_detNormCone F₀ N
  let η₀ := SmoothForm.mpullback (archConeUpperLeft (F₀ := F₀) (N := N) (M := M))
    (contMDiff_archConeUpperLeft F₀ N M) (invSmoothForm φ)
  obtain ⟨z₀, hmap, hz₀_val⟩ := groupCohomology_map_slStabIncl_aux F₀ N M q φ
  have hη₁ : SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N)) hdet_md η₀ =
      invSmoothForm (invCartanStabPullback F₀ N M q φ) :=
    mpullback_archConeUpperLeft_detNormCone hN φ
  have hη₀_closed : mextDerivₗ 𝓘(ℝ, ArchHermSpace F₀ N) q η₀ = 0 :=
    (SmoothForm.mextDerivₗ_mpullback _ (contMDiff_archConeUpperLeft F₀ N M) q
      (invSmoothForm φ)).trans
      ((congrArg _ (mextDerivₗ_invSmoothForm_eq_zero φ)).trans (map_zero _))
  cases q with
  | zero =>
    rw [hmap, borelStableMap_apply]
    congr 1
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A₁ 0)).1 inferInstance
    exact hz₀_val.trans ((cochainOfForm_detNormCone_zero η₀ hη₀_closed hdet_md).trans
      ((congrArg cochainOfForm hη₁).trans (groupCohomology.iCocycles_mk (A := A₁) _ _).symm))
  | succ k =>
    have hη₀_inv : ∀ g : ArchProd F₀ N, SmoothForm.mpullback (archConeAct g)
        (contMDiff_archConeAct g) η₀ = η₀ := fun g ↦ by
      let g₂ : ArchProd F₀ (N + M) :=
        (fun w ↦ slStabIncl ℝ N M (g.1 w), fun w ↦ slStabIncl ℂ N M (g.2 w))
      have hcomm : archConeUpperLeft (F₀ := F₀) (N := N) (M := M) ∘ archConeAct g =
          archConeAct g₂ ∘ archConeUpperLeft (F₀ := F₀) (N := N) (M := M) := funext fun Q ↦
        (archConeUpperLeft_laws.{0} (F₀ := F₀) (N := N) (M := M)).2.1 g g₂
          (fun _ ↦ rfl) (fun _ ↦ rfl) Q
      exact (SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_archConeAct g)
        (contMDiff_archConeUpperLeft F₀ N M) (contMDiff_archConeUpperLeft F₀ N M)
        (contMDiff_archConeAct g₂) hcomm (invSmoothForm φ)).trans
        (congrArg _ (mpullback_archConeAct_invSmoothForm g₂ φ))
    obtain ⟨β, hdiff⟩ := cochainOfForm_sub_detNormCone_eq_d η₀ hη₀_closed hη₀_inv hdet_md
    rw [hmap, borelStableMap_apply]
    let z₁ := groupCohomology.cocyclesMk (A := A₁)
      (cochainOfForm (invSmoothForm (invCartanStabPullback F₀ N M (k + 1) φ)))
      (cochainOfForm_invSmoothForm_isCocycle (invCartanStabPullback F₀ N M (k + 1) φ))
    have hz₁ : (groupCohomology.iCocycles A₁ (k + 1)).hom z₁ =
        cochainOfForm (SmoothForm.mpullback (detNormCone (F₀ := F₀) (N := N)) hdet_md η₀) :=
      (groupCohomology.iCocycles_mk _ _).trans (congrArg cochainOfForm hη₁.symm)
    exact groupCohomology_π_eq_of_sub_eq_d k z₀ z₁ β
      ((congrArg₂ (· - ·) hz₀_val hz₁).trans hdiff)

end GeometricPullbacks

end PaperLib.Algebra.KTheory.BorelRegulator.BlockDiagPullback

end
