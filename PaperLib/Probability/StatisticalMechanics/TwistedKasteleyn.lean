module

public import PaperLib.Combinatorics.SimpleGraph.GroupConnection
public import PaperLib.Probability.StatisticalMechanics.KasteleynKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# `GL(N, ℂ)`-Twisted Kasteleyn Matrices and Gauge Covariance

Finite bipartite Kasteleyn operators twisted by a `GL(N, ℂ)`-valued connection, block-diagonal
gauge matrices, full-matrix gauge conjugation and determinant invariance, half-determinant gauge
covariance (including elementary single-vertex gauges, `SL(N, ℂ)` invariance, and `U(N)` modulus
invariance), a bridge from `SimpleGraph.GroupConnection`, and a reduction to scalar
Hadamard-twisted determinants for `N = 1`.
-/

public section

open Finset Matrix
open SimpleGraph.GroupConnection (elementaryGauge)
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Block-diagonal gauge matrices and twisted Kasteleyn operators -/

section Definitions

/-- Block-diagonal matrix on `α × Fin N` whose `a`-th `N × N` diagonal block is `g a`. -/
def gaugeBlockDiag {α : Type*} [DecidableEq α] {N : ℕ}
    (g : α → Matrix (Fin N) (Fin N) ℂ) : Matrix (α × Fin N) (α × Fin N) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then g p.1 p.2 q.2 else 0

/-- Definitional unfolding of `gaugeBlockDiag`. -/
theorem gaugeBlockDiag_def {α : Type*} [DecidableEq α] {N : ℕ}
    (g : α → Matrix (Fin N) (Fin N) ℂ) :
    gaugeBlockDiag g = Matrix.of fun p q ↦ if p.1 = q.1 then g p.1 p.2 q.2 else 0 := by rfl

/-- Entrywise evaluation of `gaugeBlockDiag`. -/
@[simp] theorem gaugeBlockDiag_apply {α : Type*} [DecidableEq α] {N : ℕ}
    (g : α → Matrix (Fin N) (Fin N) ℂ) (a a' : α) (i j : Fin N) :
    gaugeBlockDiag g (a, i) (a', j) = if a = a' then g a i j else 0 := by rfl

/-- `gaugeBlockDiag` agrees with `Matrix.blockDiagonal` after swapping product coordinates. -/
theorem gaugeBlockDiag_eq_submatrix_blockDiagonal {α : Type*} [DecidableEq α] {N : ℕ}
    (g : α → Matrix (Fin N) (Fin N) ℂ) :
    gaugeBlockDiag g =
      (Matrix.blockDiagonal g).submatrix (Equiv.prodComm α (Fin N)) (Equiv.prodComm α (Fin N)) := by
  ext ⟨a, i⟩ ⟨a', j⟩; simp [Matrix.blockDiagonal_apply]

/-- The block-diagonal matrix of identities is the identity matrix. -/
@[simp] theorem gaugeBlockDiag_one {α : Type*} [DecidableEq α] {N : ℕ} :
    gaugeBlockDiag (fun _ : α ↦ (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨a', j⟩
  by_cases ha : a = a'
  · subst ha; by_cases hi : i = j <;> simp [Matrix.one_apply, hi]
  · simp [ha]

/-- Multiplication of block-diagonal matrices multiplies corresponding diagonal blocks. -/
theorem gaugeBlockDiag_mul {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (g₁ g₂ : α → Matrix (Fin N) (Fin N) ℂ) :
    gaugeBlockDiag g₁ * gaugeBlockDiag g₂ = gaugeBlockDiag (fun a ↦ g₁ a * g₂ a) := by
  ext ⟨a, i⟩ ⟨a', j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gaugeBlockDiag_apply]
  have hsum :
      ∑ x : α, ∑ k : Fin N, (if a = x then g₁ a i k else 0) * (if x = a' then g₂ x k j else 0) =
        ∑ k : Fin N, (if a = a then g₁ a i k else 0) * (if a = a' then g₂ a k j else 0) :=
    Finset.sum_eq_single a (fun x _ hxa ↦ by have hne : a ≠ x := hxa.symm; simp [hne]) (by simp)
  rw [hsum]
  by_cases ha : a = a'
  · subst ha; simp
  · simp [ha]

/-- Determinant of a block-diagonal gauge matrix is the product of block determinants. -/
theorem gaugeBlockDiag_det {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (g : α → Matrix (Fin N) (Fin N) ℂ) : (gaugeBlockDiag g).det = ∏ a : α, (g a).det := by
  rw [gaugeBlockDiag_eq_submatrix_blockDiagonal, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]

private theorem gl_inv_val_det {N : ℕ} (g : GL (Fin N) ℂ) : (g⁻¹).val.det = (g.val.det)⁻¹ := by
  have hmul : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul]
    have h1 : g.val * (g⁻¹).val = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      exact_mod_cast Units.mul_inv g
    rw [h1, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Black-to-white twisted Kasteleyn block with entry `K b w * U b w i j`. -/
def twistedKasteleynBW {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U : ι → ι → Matrix (Fin N) (Fin N) ℂ) : Matrix (ι × Fin N) (ι × Fin N) ℂ :=
  Matrix.of fun p q ↦ K p.1 q.1 * U p.1 q.1 p.2 q.2

/-- Definitional unfolding of `twistedKasteleynBW`. -/
theorem twistedKasteleynBW_def {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U : ι → ι → Matrix (Fin N) (Fin N) ℂ) :
    twistedKasteleynBW K U = Matrix.of fun p q ↦ K p.1 q.1 * U p.1 q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `twistedKasteleynBW`. -/
@[simp] theorem twistedKasteleynBW_apply {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U : ι → ι → Matrix (Fin N) (Fin N) ℂ) (b w : ι) (i j : Fin N) :
    twistedKasteleynBW K U (b, i) (w, j) = K b w * U b w i j := by rfl

/-- White-to-black twisted Kasteleyn block with entry `(-K b w) * Uinv w b i j`. -/
def twistedKasteleynWB {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) : Matrix (ι × Fin N) (ι × Fin N) ℂ :=
  Matrix.of fun p q ↦ (-K q.1 p.1) * Uinv p.1 q.1 p.2 q.2

/-- Definitional unfolding of `twistedKasteleynWB`. -/
theorem twistedKasteleynWB_def {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) :
    twistedKasteleynWB K Uinv = Matrix.of fun p q ↦ (-K q.1 p.1) * Uinv p.1 q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `twistedKasteleynWB`. -/
@[simp] theorem twistedKasteleynWB_apply {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) (w b : ι) (i j : Fin N) :
    twistedKasteleynWB K Uinv (w, i) (b, j) = (-K b w) * Uinv w b i j := by rfl

/-- Full bipartite twisted Kasteleyn operator on `(ι ⊕ ι) × Fin N`. -/
def twistedKasteleynFull {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) :
    Matrix ((ι ⊕ ι) × Fin N) ((ι ⊕ ι) × Fin N) ℂ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl b, Sum.inr w => K b w * U b w p.2 q.2
    | Sum.inr w, Sum.inl b => (-K b w) * Uinv w b p.2 q.2
    | Sum.inr _, Sum.inr _ => 0

/-- Definitional unfolding of `twistedKasteleynFull`. -/
theorem twistedKasteleynFull_def {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) :
    twistedKasteleynFull K U Uinv = Matrix.of fun p q ↦ match p.1, q.1 with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl b, Sum.inr w => K b w * U b w p.2 q.2
      | Sum.inr w, Sum.inl b => (-K b w) * Uinv w b p.2 q.2
      | Sum.inr _, Sum.inr _ => 0 := by rfl

/-- Black-black entry of `twistedKasteleynFull`. -/
@[simp] theorem twistedKasteleynFull_apply_inl_inl {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) (b b' : ι) (i j : Fin N) :
    twistedKasteleynFull K U Uinv (Sum.inl b, i) (Sum.inl b', j) = 0 := by rfl

/-- Black-white entry of `twistedKasteleynFull`. -/
@[simp] theorem twistedKasteleynFull_apply_inl_inr {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) (b w : ι) (i j : Fin N) :
    twistedKasteleynFull K U Uinv (Sum.inl b, i) (Sum.inr w, j) = K b w * U b w i j := by rfl

/-- White-black entry of `twistedKasteleynFull`. -/
@[simp] theorem twistedKasteleynFull_apply_inr_inl {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) (w b : ι) (i j : Fin N) :
    twistedKasteleynFull K U Uinv (Sum.inr w, i) (Sum.inl b, j) = (-K b w) * Uinv w b i j := by rfl

/-- White-white entry of `twistedKasteleynFull`. -/
@[simp] theorem twistedKasteleynFull_apply_inr_inr {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) (w w' : ι) (i j : Fin N) :
    twistedKasteleynFull K U Uinv (Sum.inr w, i) (Sum.inr w', j) = 0 := by rfl

/-- `twistedKasteleynFull` is the `2 × 2` anti-diagonal block matrix
`Matrix.fromBlocks 0 (twistedKasteleynBW K U) (twistedKasteleynWB K Uinv) 0` reindexed via
`Equiv.sumProdDistrib`. -/
theorem twistedKasteleynFull_eq_submatrix_fromBlocks {ι : Type*} {N : ℕ} (K : Matrix ι ι ℂ)
    (U Uinv : ι → ι → Matrix (Fin N) (Fin N) ℂ) :
    twistedKasteleynFull K U Uinv =
      (Matrix.fromBlocks 0 (twistedKasteleynBW K U) (twistedKasteleynWB K Uinv) 0).submatrix
        (Equiv.sumProdDistrib ι ι (Fin N)) (Equiv.sumProdDistrib ι ι (Fin N)) := by
  ext ⟨b | w, i⟩ ⟨b' | w', j⟩ <;> rfl

end Definitions

/-! ### 2. Bipartite gauge transformations and matrix conjugation formulas -/

section GaugeConjugation

/-- Action of a bipartite vertex gauge `(gB, gW)` on a `GL(N, ℂ)`-valued bipartite connection `U`,
sending `U b w` to `gB b * U b w * (gW w)⁻¹`. -/
def gaugeTransformBipartite {ι : Type*} {N : ℕ} (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) : ι → ι → GL (Fin N) ℂ :=
  fun b w ↦ gB b * U b w * (gW w)⁻¹

/-- Definitional unfolding of `gaugeTransformBipartite`. -/
theorem gaugeTransformBipartite_def {ι : Type*} {N : ℕ} (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    gaugeTransformBipartite gB gW U = fun b w ↦ gB b * U b w * (gW w)⁻¹ := by rfl

/-- Entrywise evaluation of `gaugeTransformBipartite`. -/
@[simp] theorem gaugeTransformBipartite_apply {ι : Type*} {N : ℕ} (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) (b w : ι) :
    gaugeTransformBipartite gB gW U b w = gB b * U b w * (gW w)⁻¹ := by rfl

/-- Applying the trivial bipartite gauge leaves a connection unchanged. -/
@[simp] theorem gaugeTransformBipartite_one {ι : Type*} {N : ℕ} (U : ι → ι → GL (Fin N) ℂ) :
    gaugeTransformBipartite (fun _ ↦ 1) (fun _ ↦ 1) U = U := by ext b w; simp

/-- Inverse of a gauge-transformed bipartite connection entry. -/
theorem gaugeTransformBipartite_inv {ι : Type*} {N : ℕ} (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) (b w : ι) :
    (gaugeTransformBipartite gB gW U b w)⁻¹ = gW w * (U b w)⁻¹ * (gB b)⁻¹ := by
  simp only [gaugeTransformBipartite_apply]; group

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private theorem gaugeBlockDiag_mul_twisted_mul_gaugeBlockDiag
    (A : ι → ι → Matrix (Fin N) (Fin N) ℂ) (L R : ι → Matrix (Fin N) (Fin N) ℂ) :
    gaugeBlockDiag L * (Matrix.of fun p q : ι × Fin N ↦ A p.1 q.1 p.2 q.2) * gaugeBlockDiag R =
      Matrix.of fun p q : ι × Fin N ↦ (L p.1 * A p.1 q.1 * R q.1) p.2 q.2 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have h1 : ∀ x : ι, ∀ k : Fin N,
      (gaugeBlockDiag L * (Matrix.of fun p q : ι × Fin N ↦ A p.1 q.1 p.2 q.2)) (a, i) (x, k) =
        (L a * A a x) i k := fun x k ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, gaugeBlockDiag_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single a
      (fun y _ hya ↦ by have hne : a ≠ y := hya.symm; simp [hne]) (by simp)]
    simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, h1, gaugeBlockDiag_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb]) (by simp)]; simp

/-- Matrix-level gauge conjugation formula for the black-to-white twisted Kasteleyn block. -/
theorem twistedKasteleynBW_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val) =
      gaugeBlockDiag (fun b ↦ (gB b).val) * twistedKasteleynBW K (fun b w ↦ (U b w).val) *
        gaugeBlockDiag (fun w ↦ (gW w)⁻¹.val) := by
  have hmul := gaugeBlockDiag_mul_twisted_mul_gaugeBlockDiag
    (fun b w ↦ K b w • (U b w).val) (fun b ↦ (gB b).val) (fun w ↦ (gW w)⁻¹.val)
  have hEq : twistedKasteleynBW K (fun b w ↦ (U b w).val) =
      Matrix.of fun p q : ι × Fin N ↦ (K p.1 q.1 • (U p.1 q.1).val) p.2 q.2 := by
    ext ⟨b, i⟩ ⟨w, j⟩; simp
  rw [hEq, hmul]; ext ⟨b, i⟩ ⟨w, j⟩
  simp only [twistedKasteleynBW_apply, gaugeTransformBipartite_apply, Matrix.of_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; rfl

/-- Matrix-level gauge conjugation formula for the white-to-black twisted Kasteleyn block. -/
theorem twistedKasteleynWB_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val) =
      gaugeBlockDiag (fun w ↦ (gW w).val) * twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val) *
        gaugeBlockDiag (fun b ↦ (gB b)⁻¹.val) := by
  have hmul := gaugeBlockDiag_mul_twisted_mul_gaugeBlockDiag
    (fun w b ↦ (-K b w) • ((U b w)⁻¹).val) (fun w ↦ (gW w).val) (fun b ↦ (gB b)⁻¹.val)
  have hEq : twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val) =
      Matrix.of fun p q : ι × Fin N ↦ ((-K q.1 p.1) • ((U q.1 p.1)⁻¹).val) p.2 q.2 := by
    ext ⟨w, i⟩ ⟨b, j⟩; simp
  rw [hEq, hmul]; ext ⟨w, i⟩ ⟨b, j⟩
  simp only [twistedKasteleynWB_apply, gaugeTransformBipartite_inv, Matrix.of_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; rfl

/-- Matrix-level gauge conjugation formula for the full twisted Kasteleyn operator. -/
theorem twistedKasteleynFull_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    twistedKasteleynFull K
        (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val)
        (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val) =
      gaugeBlockDiag (fun v ↦ (Sum.elim gB gW v).val) *
        twistedKasteleynFull K (fun b w ↦ (U b w).val) (fun w b ↦ ((U b w)⁻¹).val) *
        gaugeBlockDiag (fun v ↦ ((Sum.elim gB gW v)⁻¹).val) := by
  let A : (ι ⊕ ι) → (ι ⊕ ι) → Matrix (Fin N) (Fin N) ℂ := fun u v ↦ match u, v with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl b, Sum.inr w => K b w • (U b w).val
    | Sum.inr w, Sum.inl b => (-K b w) • ((U b w)⁻¹).val
    | Sum.inr _, Sum.inr _ => 0
  have hmul := gaugeBlockDiag_mul_twisted_mul_gaugeBlockDiag A
    (fun v ↦ (Sum.elim gB gW v).val) (fun v ↦ ((Sum.elim gB gW v)⁻¹).val)
  have hEq : twistedKasteleynFull K (fun b w ↦ (U b w).val) (fun w b ↦ ((U b w)⁻¹).val) =
      Matrix.of fun p q : (ι ⊕ ι) × Fin N ↦ A p.1 q.1 p.2 q.2 := by
    ext ⟨b | w, i⟩ ⟨b' | w', j⟩ <;> simp [A]
  rw [hEq, hmul]; ext ⟨b | w, i⟩ ⟨b' | w', j⟩
  · simp [A]
  · simp only [twistedKasteleynFull_apply_inl_inr, gaugeTransformBipartite_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, A, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]; rfl
  · simp only [twistedKasteleynFull_apply_inr_inl, gaugeTransformBipartite_inv, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, A, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]; rfl
  · simp [A]

/-- **Full determinant gauge invariance**: the determinant of the full twisted Kasteleyn operator
is strictly invariant under arbitrary `GL(N, ℂ)` gauge transformations. -/
theorem det_twistedKasteleynFull_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynFull K
        (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val)
        (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val)).det =
      (twistedKasteleynFull K (fun b w ↦ (U b w).val) (fun w b ↦ ((U b w)⁻¹).val)).det := by
  rw [twistedKasteleynFull_gaugeTransform, Matrix.det_mul, Matrix.det_mul,
    gaugeBlockDiag_det, gaugeBlockDiag_det, mul_right_comm, ← Finset.prod_mul_distrib]
  have hcancel : ∏ v : ι ⊕ ι, (Sum.elim gB gW v).val.det * ((Sum.elim gB gW v)⁻¹).val.det = 1 :=
    Finset.prod_eq_one fun v _ ↦ by
      rw [gl_inv_val_det, mul_inv_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero _)]
  rw [hcancel, one_mul]

end GaugeConjugation

/-! ### 3. Half-determinant gauge covariance, elementary gauges, `SL(N, ℂ)`, and `U(N)` -/

section HalfDeterminants

/-- Entrywise action of an elementary black-vertex gauge at `b₀` on `twistedKasteleynBW`:
row block `b₀` is left-multiplied by `γ`, and all other rows are unchanged. -/
theorem twistedKasteleynBW_elementaryBlack_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ)
    (b w : ι) (i j : Fin N) :
    twistedKasteleynBW K (fun b' w' ↦ (gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b' w').val) (b, i) (w, j) =
      if b = b₀ then K b w * (γ.val * (U b w).val) i j
      else twistedKasteleynBW K (fun b' w' ↦ (U b' w').val) (b, i) (w, j) := by
  by_cases hb : b = b₀
  · subst hb; simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]
  · simp [hb]

/-- Entrywise action of an elementary black-vertex gauge at `b₀` on `twistedKasteleynWB`:
column block `b₀` is right-multiplied by `γ⁻¹`, and all other columns are unchanged. -/
theorem twistedKasteleynWB_elementaryBlack_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ)
    (w b : ι) (i j : Fin N) :
    twistedKasteleynWB K (fun w' b' ↦ ((gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b' w')⁻¹).val) (w, i) (b, j) =
      if b = b₀ then (-K b w) * ((U b w)⁻¹.val * γ⁻¹.val) i j
      else twistedKasteleynWB K (fun w' b' ↦ ((U b' w')⁻¹).val) (w, i) (b, j) := by
  by_cases hb : b = b₀
  · subst hb; simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]
  · simp [hb]

/-- Entrywise action of an elementary white-vertex gauge at `w₀` on `twistedKasteleynBW`:
column block `w₀` is right-multiplied by `γ⁻¹`, and all other columns are unchanged. -/
theorem twistedKasteleynBW_elementaryWhite_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ)
    (b w : ι) (i j : Fin N) :
    twistedKasteleynBW K (fun b' w' ↦ (gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b' w').val) (b, i) (w, j) =
      if w = w₀ then K b w * ((U b w).val * γ⁻¹.val) i j
      else twistedKasteleynBW K (fun b' w' ↦ (U b' w').val) (b, i) (w, j) := by
  by_cases hw : w = w₀
  · subst hw; simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]
  · simp [hw]

/-- Entrywise action of an elementary white-vertex gauge at `w₀` on `twistedKasteleynWB`:
row block `w₀` is left-multiplied by `γ`, and all other rows are unchanged. -/
theorem twistedKasteleynWB_elementaryWhite_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ)
    (w b : ι) (i j : Fin N) :
    twistedKasteleynWB K (fun w' b' ↦ ((gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b' w')⁻¹).val) (w, i) (b, j) =
      if w = w₀ then (-K b w) * (γ.val * (U b w)⁻¹.val) i j
      else twistedKasteleynWB K (fun w' b' ↦ ((U b' w')⁻¹).val) (w, i) (b, j) := by
  by_cases hw : w = w₀
  · subst hw; simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]
  · simp [hw]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **Black-to-white half-determinant gauge covariance**. -/
theorem det_twistedKasteleynBW_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val)).det =
      (∏ b : ι, (gB b).val.det) * (∏ w : ι, ((gW w).val.det)⁻¹) *
        (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det := by
  rw [twistedKasteleynBW_gaugeTransform, Matrix.det_mul, Matrix.det_mul,
    gaugeBlockDiag_det, gaugeBlockDiag_det]; simp_rw [gl_inv_val_det]; ring

/-- **White-to-black half-determinant gauge covariance**. -/
theorem det_twistedKasteleynWB_gaugeTransform (K : Matrix ι ι ℂ) (gB gW : ι → GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val)).det =
      (∏ w : ι, (gW w).val.det) * (∏ b : ι, ((gB b).val.det)⁻¹) *
        (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det := by
  rw [twistedKasteleynWB_gaugeTransform, Matrix.det_mul, Matrix.det_mul,
    gaugeBlockDiag_det, gaugeBlockDiag_det]; simp_rw [gl_inv_val_det]; ring

/-- **`SL(N, ℂ)` gauge invariance** for `twistedKasteleynBW`. -/
theorem det_twistedKasteleynBW_gaugeTransform_of_det_eq_one (K : Matrix ι ι ℂ)
    (gB gW : ι → GL (Fin N) ℂ) (hgB : ∀ b : ι, (gB b).val.det = 1)
    (hgW : ∀ w : ι, (gW w).val.det = 1) (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val)).det =
      (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det := by
  rw [det_twistedKasteleynBW_gaugeTransform]; simp [hgB, hgW]

/-- **`SL(N, ℂ)` gauge invariance** for `twistedKasteleynWB`. -/
theorem det_twistedKasteleynWB_gaugeTransform_of_det_eq_one (K : Matrix ι ι ℂ)
    (gB gW : ι → GL (Fin N) ℂ) (hgB : ∀ b : ι, (gB b).val.det = 1)
    (hgW : ∀ w : ι, (gW w).val.det = 1) (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val)).det =
      (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det := by
  rw [det_twistedKasteleynWB_gaugeTransform]; simp [hgB, hgW]

/-- Every unitary complex matrix has determinant of unit modulus. -/
theorem norm_det_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) : ‖A.det‖ = 1 := by
  have hmul : star A.det * A.det = 1 := (Matrix.det_of_mem_unitary hA).1
  have hsq : ‖A.det‖ ^ 2 = 1 := by simpa [norm_mul, sq] using congrArg (fun z : ℂ ↦ ‖z‖) hmul
  nlinarith [norm_nonneg A.det]

/-- **`U(N)` modulus gauge invariance** for `twistedKasteleynBW`. -/
theorem norm_det_twistedKasteleynBW_gaugeTransform_of_unitary (K : Matrix ι ι ℂ)
    (gB gW : ι → GL (Fin N) ℂ) (hgB : ∀ b : ι, (gB b).val ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hgW : ∀ w : ι, (gW w).val ∈ Matrix.unitaryGroup (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ) :
    ‖(twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite gB gW U b w).val)).det‖ =
      ‖(twistedKasteleynBW K (fun b w ↦ (U b w).val)).det‖ := by
  rw [det_twistedKasteleynBW_gaugeTransform, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ b : ι, ‖(gB b).val.det‖ = 1 :=
    Finset.prod_eq_one fun b _ ↦ norm_det_of_mem_unitaryGroup (hgB b)
  have h2 : ∏ w : ι, ‖((gW w).val.det)⁻¹‖ = 1 := Finset.prod_eq_one fun w _ ↦ by
    rw [norm_inv, norm_det_of_mem_unitaryGroup (hgW w), inv_one]
  rw [h1, h2, mul_one, one_mul]

/-- **`U(N)` modulus gauge invariance** for `twistedKasteleynWB`. -/
theorem norm_det_twistedKasteleynWB_gaugeTransform_of_unitary (K : Matrix ι ι ℂ)
    (gB gW : ι → GL (Fin N) ℂ) (hgB : ∀ b : ι, (gB b).val ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hgW : ∀ w : ι, (gW w).val ∈ Matrix.unitaryGroup (Fin N) ℂ) (U : ι → ι → GL (Fin N) ℂ) :
    ‖(twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite gB gW U b w)⁻¹).val)).det‖ =
      ‖(twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det‖ := by
  rw [det_twistedKasteleynWB_gaugeTransform, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ w : ι, ‖(gW w).val.det‖ = 1 :=
    Finset.prod_eq_one fun w _ ↦ norm_det_of_mem_unitaryGroup (hgW w)
  have h2 : ∏ b : ι, ‖((gB b).val.det)⁻¹‖ = 1 := Finset.prod_eq_one fun b _ ↦ by
    rw [norm_inv, norm_det_of_mem_unitaryGroup (hgB b), inv_one]
  rw [h1, h2, mul_one, one_mul]

private theorem prod_det_elementaryGauge (v₀ : ι) (γ : GL (Fin N) ℂ) :
    ∏ v : ι, (elementaryGauge v₀ γ v).val.det = γ.val.det := by
  rw [Finset.prod_eq_single v₀ (fun _ _ hv ↦ by simp [hv]) (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
  simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]

private theorem prod_inv_det_elementaryGauge (v₀ : ι) (γ : GL (Fin N) ℂ) :
    ∏ v : ι, ((elementaryGauge v₀ γ v).val.det)⁻¹ = (γ.val.det)⁻¹ := by
  rw [Finset.prod_eq_single v₀ (fun _ _ hv ↦ by simp [hv]) (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
  simp [SimpleGraph.GroupConnection.elementaryGauge_apply_self]

/-- Elementary black-vertex gauge at `b₀` scales `det (twistedKasteleynBW K U)` by `det γ`. -/
theorem det_twistedKasteleynBW_elementaryBlack (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b w).val)).det =
      γ.val.det * (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det := by
  rw [det_twistedKasteleynBW_gaugeTransform, prod_det_elementaryGauge]; simp

/-- Division form of `det_twistedKasteleynBW_elementaryBlack`. -/
theorem det_twistedKasteleynBW_elementaryBlack_div (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) (hdet : (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det ≠ 0) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b w).val)).det /
      (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det = γ.val.det := by
  rw [det_twistedKasteleynBW_elementaryBlack, mul_div_cancel_right₀ _ hdet]

/-- Elementary black-vertex gauge at `b₀` scales `det (twistedKasteleynWB K Uinv)` by
`(det γ)⁻¹`. -/
theorem det_twistedKasteleynWB_elementaryBlack (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b w)⁻¹).val)).det =
      (γ.val.det)⁻¹ * (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det := by
  rw [det_twistedKasteleynWB_gaugeTransform, prod_inv_det_elementaryGauge]; simp

/-- Division form of `det_twistedKasteleynWB_elementaryBlack`. -/
theorem det_twistedKasteleynWB_elementaryBlack_div (K : Matrix ι ι ℂ) (b₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ)
    (hdet : (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det ≠ 0) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite
        (elementaryGauge b₀ γ) (fun _ ↦ 1) U b w)⁻¹).val)).det /
      (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det = (γ.val.det)⁻¹ := by
  rw [det_twistedKasteleynWB_elementaryBlack, mul_div_cancel_right₀ _ hdet]

/-- Elementary white-vertex gauge at `w₀` scales `det (twistedKasteleynBW K U)` by `(det γ)⁻¹`. -/
theorem det_twistedKasteleynBW_elementaryWhite (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b w).val)).det =
      (γ.val.det)⁻¹ * (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det := by
  rw [det_twistedKasteleynBW_gaugeTransform, prod_inv_det_elementaryGauge]; simp

/-- Division form of `det_twistedKasteleynBW_elementaryWhite`. -/
theorem det_twistedKasteleynBW_elementaryWhite_div (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) (hdet : (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det ≠ 0) :
    (twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b w).val)).det /
      (twistedKasteleynBW K (fun b w ↦ (U b w).val)).det = (γ.val.det)⁻¹ := by
  rw [det_twistedKasteleynBW_elementaryWhite, mul_div_cancel_right₀ _ hdet]

/-- Elementary white-vertex gauge at `w₀` scales `det (twistedKasteleynWB K Uinv)` by `det γ`. -/
theorem det_twistedKasteleynWB_elementaryWhite (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b w)⁻¹).val)).det =
      γ.val.det * (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det := by
  rw [det_twistedKasteleynWB_gaugeTransform, prod_det_elementaryGauge]; simp

/-- Division form of `det_twistedKasteleynWB_elementaryWhite`. -/
theorem det_twistedKasteleynWB_elementaryWhite_div (K : Matrix ι ι ℂ) (w₀ : ι) (γ : GL (Fin N) ℂ)
    (U : ι → ι → GL (Fin N) ℂ)
    (hdet : (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det ≠ 0) :
    (twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite
        (fun _ ↦ 1) (elementaryGauge w₀ γ) U b w)⁻¹).val)).det /
      (twistedKasteleynWB K (fun w b ↦ ((U b w)⁻¹).val)).det = γ.val.det := by
  rw [det_twistedKasteleynWB_elementaryWhite, mul_div_cancel_right₀ _ hdet]

end HalfDeterminants

/-! ### 4. Bridge to `SimpleGraph.GroupConnection` and `N = 1` scalar determinants -/

section Bridges

/-- Restrict a `GL(N, ℂ)`-valued `SimpleGraph.GroupConnection` on a graph `G` with vertex set
`ι ⊕ ι` to a bipartite connection `ι → ι → GL(N, ℂ)`, assigning `1` to non-edges. -/
noncomputable def bipartiteConnectionOfGraph {ι : Type*} {N : ℕ} (G : SimpleGraph (ι ⊕ ι))
    (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) : ι → ι → GL (Fin N) ℂ :=
  fun b w ↦ by classical exact if h : G.Adj (Sum.inl b) (Sum.inr w) then U.val h else 1

/-- Definitional unfolding of `bipartiteConnectionOfGraph`. -/
theorem bipartiteConnectionOfGraph_def {ι : Type*} {N : ℕ} (G : SimpleGraph (ι ⊕ ι))
    (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) :
    bipartiteConnectionOfGraph G U =
      fun b w ↦ by classical exact if h : G.Adj (Sum.inl b) (Sum.inr w) then U.val h else 1 := by
  rfl

/-- Evaluation of `bipartiteConnectionOfGraph` along an edge `(inl b) ~ (inr w)`. -/
@[simp] theorem bipartiteConnectionOfGraph_apply_of_adj {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ))
    {b w : ι} (h : G.Adj (Sum.inl b) (Sum.inr w)) :
    bipartiteConnectionOfGraph G U b w = U.val h := by
  rw [bipartiteConnectionOfGraph_def]; exact dite_eq_left h

/-- Evaluation of `bipartiteConnectionOfGraph` on a non-edge yields `1`. -/
@[simp] theorem bipartiteConnectionOfGraph_apply_of_not_adj {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ))
    {b w : ι} (h : ¬ G.Adj (Sum.inl b) (Sum.inr w)) :
    bipartiteConnectionOfGraph G U b w = 1 := by
  rw [bipartiteConnectionOfGraph_def]; exact dite_eq_right h

/-- On edges of `G`, `SimpleGraph.GroupConnection.gaugeTransform` restricts to
`gaugeTransformBipartite`. -/
theorem bipartiteConnectionOfGraph_gaugeTransform_of_adj {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (g : (ι ⊕ ι) → GL (Fin N) ℂ)
    (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ))
    {b w : ι} (h : G.Adj (Sum.inl b) (Sum.inr w)) :
    bipartiteConnectionOfGraph G (SimpleGraph.GroupConnection.gaugeTransform g U) b w =
      gaugeTransformBipartite (g ∘ Sum.inl) (g ∘ Sum.inr)
        (bipartiteConnectionOfGraph G U) b w := by
  simp [h]

/-- Graph-level gauge transformation agrees with `gaugeTransformBipartite` on
`twistedKasteleynBW` when `K` is supported on black-white edges of `G`. -/
theorem twistedKasteleynBW_bipartiteConnectionOfGraph_gaugeTransform {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (K : Matrix ι ι ℂ)
    (hK : ∀ b w : ι, ¬ G.Adj (Sum.inl b) (Sum.inr w) → K b w = 0)
    (g : (ι ⊕ ι) → GL (Fin N) ℂ) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) :
    twistedKasteleynBW K (fun b w ↦ (bipartiteConnectionOfGraph G
        (SimpleGraph.GroupConnection.gaugeTransform g U) b w).val) =
      twistedKasteleynBW K (fun b w ↦ (gaugeTransformBipartite (g ∘ Sum.inl) (g ∘ Sum.inr)
        (bipartiteConnectionOfGraph G U) b w).val) := by
  ext ⟨b, i⟩ ⟨w, j⟩
  by_cases h : G.Adj (Sum.inl b) (Sum.inr w)
  · simp only [twistedKasteleynBW_apply, bipartiteConnectionOfGraph_gaugeTransform_of_adj G g U h]
  · simp [hK b w h]

/-- Graph-level gauge transformation agrees with `gaugeTransformBipartite` on
`twistedKasteleynWB` when `K` is supported on black-white edges of `G`. -/
theorem twistedKasteleynWB_bipartiteConnectionOfGraph_gaugeTransform {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (K : Matrix ι ι ℂ)
    (hK : ∀ b w : ι, ¬ G.Adj (Sum.inl b) (Sum.inr w) → K b w = 0)
    (g : (ι ⊕ ι) → GL (Fin N) ℂ) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) :
    twistedKasteleynWB K (fun w b ↦ ((bipartiteConnectionOfGraph G
        (SimpleGraph.GroupConnection.gaugeTransform g U) b w)⁻¹).val) =
      twistedKasteleynWB K (fun w b ↦ ((gaugeTransformBipartite (g ∘ Sum.inl) (g ∘ Sum.inr)
        (bipartiteConnectionOfGraph G U) b w)⁻¹).val) := by
  ext ⟨w, i⟩ ⟨b, j⟩
  by_cases h : G.Adj (Sum.inl b) (Sum.inr w)
  · simp only [twistedKasteleynWB_apply, bipartiteConnectionOfGraph_gaugeTransform_of_adj G g U h]
  · simp [hK b w h]

/-- Graph-level gauge transformation agrees with `gaugeTransformBipartite` on
`twistedKasteleynFull` when `K` is supported on black-white edges of `G`. -/
theorem twistedKasteleynFull_bipartiteConnectionOfGraph_gaugeTransform {ι : Type*} {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (K : Matrix ι ι ℂ)
    (hK : ∀ b w : ι, ¬ G.Adj (Sum.inl b) (Sum.inr w) → K b w = 0)
    (g : (ι ⊕ ι) → GL (Fin N) ℂ) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) :
    twistedKasteleynFull K
        (fun b w ↦ (bipartiteConnectionOfGraph G
          (SimpleGraph.GroupConnection.gaugeTransform g U) b w).val)
        (fun w b ↦ ((bipartiteConnectionOfGraph G
          (SimpleGraph.GroupConnection.gaugeTransform g U) b w)⁻¹).val) =
      twistedKasteleynFull K
        (fun b w ↦ (gaugeTransformBipartite (g ∘ Sum.inl) (g ∘ Sum.inr)
          (bipartiteConnectionOfGraph G U) b w).val)
        (fun w b ↦ ((gaugeTransformBipartite (g ∘ Sum.inl) (g ∘ Sum.inr)
          (bipartiteConnectionOfGraph G U) b w)⁻¹).val) := by
  ext ⟨b | w, i⟩ ⟨b' | w', j⟩
  · simp
  · by_cases h : G.Adj (Sum.inl b) (Sum.inr w')
    · simp only [twistedKasteleynFull_apply_inl_inr,
        bipartiteConnectionOfGraph_gaugeTransform_of_adj G g U h]
    · simp [hK b w' h]
  · by_cases h : G.Adj (Sum.inl b') (Sum.inr w)
    · simp only [twistedKasteleynFull_apply_inr_inl,
        bipartiteConnectionOfGraph_gaugeTransform_of_adj G g U h]
    · simp [hK b' w h]
  · simp

/-- Graph-level gauge invariance of the full twisted Kasteleyn determinant when `K` is supported on
black-white edges of `G`. -/
theorem det_twistedKasteleynFull_bipartiteConnectionOfGraph_gaugeTransform
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (K : Matrix ι ι ℂ)
    (hK : ∀ b w : ι, ¬ G.Adj (Sum.inl b) (Sum.inr w) → K b w = 0)
    (g : (ι ⊕ ι) → GL (Fin N) ℂ) (U : SimpleGraph.GroupConnection G (GL (Fin N) ℂ)) :
    (twistedKasteleynFull K
        (fun b w ↦ (bipartiteConnectionOfGraph G
          (SimpleGraph.GroupConnection.gaugeTransform g U) b w).val)
        (fun w b ↦ ((bipartiteConnectionOfGraph G
          (SimpleGraph.GroupConnection.gaugeTransform g U) b w)⁻¹).val)).det =
      (twistedKasteleynFull K
        (fun b w ↦ (bipartiteConnectionOfGraph G U b w).val)
        (fun w b ↦ ((bipartiteConnectionOfGraph G U b w)⁻¹).val)).det := by
  rw [twistedKasteleynFull_bipartiteConnectionOfGraph_gaugeTransform G K hK g U,
    det_twistedKasteleynFull_gaugeTransform]

/-- For `N = 1`, `det (twistedKasteleynBW K U)` equals the scalar Hadamard-twisted determinant
`det (K b w * U b w 0 0)`. -/
theorem det_twistedKasteleynBW_finOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (U : ι → ι → Matrix (Fin 1) (Fin 1) ℂ) :
    (twistedKasteleynBW K U).det = (Matrix.of fun b w ↦ K b w * U b w 0 0).det := by
  have hsub : (Matrix.of fun b w ↦ K b w * U b w 0 0) = (twistedKasteleynBW K U).submatrix
      (Equiv.prodUnique ι (Fin 1)).symm (Equiv.prodUnique ι (Fin 1)).symm := by
    ext b w; simp [Equiv.prodUnique]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- For `N = 1`, `det (twistedKasteleynWB K Uinv)` equals the scalar Hadamard-twisted determinant
`det ((-K b w) * Uinv w b 0 0)`. -/
theorem det_twistedKasteleynWB_finOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (Uinv : ι → ι → Matrix (Fin 1) (Fin 1) ℂ) :
    (twistedKasteleynWB K Uinv).det = (Matrix.of fun w b ↦ (-K b w) * Uinv w b 0 0).det := by
  have hsub : (Matrix.of fun w b ↦ (-K b w) * Uinv w b 0 0) = (twistedKasteleynWB K Uinv).submatrix
      (Equiv.prodUnique ι (Fin 1)).symm (Equiv.prodUnique ι (Fin 1)).symm := by
    ext w b; simp [Equiv.prodUnique]
  rw [hsub, Matrix.det_submatrix_equiv_self]

end Bridges

end ProbabilityTheory
