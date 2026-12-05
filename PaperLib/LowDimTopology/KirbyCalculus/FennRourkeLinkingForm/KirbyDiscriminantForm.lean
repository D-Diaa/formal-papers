module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Fenn-Rourke Equivalence, Discriminant Linking Form, and Spin Structures

Algebra and invariants of symmetric integral linking/framing matrices for oriented 3-manifolds:
Kirby `K₁`/`K₂` moves (`kirbyBlowUp`, `kirbyHandleSlide`, `Kirby12Equiv`), Fenn-Rourke
`±1`-blow-ups (`fennRourkeBlowUp`, `FennRourkeEquiv`, `fennRourkeMove_decomposes_kirby12`),
the finite discriminant linking form and Sylvester signature (`linkingCokernel`,
`discriminantLinkingForm`, `matrixSignature`, `linkingMatrix_discriminantPairing_inv`), mod-2
characteristic sublinks and spin structures (`characteristicSublinks`, `wu_quadratic_modTwo`,
`evenFraming_spinStructure_count_h1Mod2`), and non-vacuity witnesses (`(1)`, `(0)`, `(p)`, Hopf).
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace LowDimTopology.FennVerlindeLens

open Matrix

universe u

section KirbyFennRourke

/-- Canonical equivalence identifying `Fin m ⊕ Unit` with `Fin (m + 1)`. -/
@[expose] def finSuccEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv x := Fin.lastCases (by simp) (fun i ↦ by simp) x

@[simp] theorem finSuccEquiv_inl (m : ℕ) (i : Fin m) :
    finSuccEquiv m (Sum.inl i) = i.castSucc := rfl

@[simp] theorem finSuccEquiv_inr (m : ℕ) (u : Unit) :
    finSuccEquiv m (Sum.inr u) = Fin.last m := rfl

@[simp] theorem finSuccEquiv_symm_castSucc (m : ℕ) (i : Fin m) :
    (finSuccEquiv m).symm i.castSucc = Sum.inl i := by simp [finSuccEquiv]

@[simp] theorem finSuccEquiv_symm_last (m : ℕ) :
    (finSuccEquiv m).symm (Fin.last m) = Sum.inr () := by simp [finSuccEquiv]

/-- Kirby `K₁` blow-up of an integral matrix `A` by an isolated `ε = ±1` unknot component. -/
def kirbyBlowUp {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℤ :=
  Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ ↦ (ε : ℤ))

theorem kirbyBlowUp_def {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) :
    kirbyBlowUp A ε = Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ ↦ (ε : ℤ)) := by rw [kirbyBlowUp]

@[simp] theorem kirbyBlowUp_apply_inl_inl {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) (i j : n) :
    kirbyBlowUp A ε (Sum.inl i) (Sum.inl j) = A i j := by rw [kirbyBlowUp_def]; rfl

@[simp] theorem kirbyBlowUp_apply_inl_inr {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) (i : n)
    (u : Unit) : kirbyBlowUp A ε (Sum.inl i) (Sum.inr u) = 0 := by rw [kirbyBlowUp_def]; rfl

@[simp] theorem kirbyBlowUp_apply_inr_inl {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) (u : Unit)
    (j : n) : kirbyBlowUp A ε (Sum.inr u) (Sum.inl j) = 0 := by rw [kirbyBlowUp_def]; rfl

@[simp] theorem kirbyBlowUp_apply_inr_inr {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ)
    (u v : Unit) : kirbyBlowUp A ε (Sum.inr u) (Sum.inr v) = (ε : ℤ) := by
  rw [kirbyBlowUp_def]; rfl

theorem kirbyBlowUp_isSymm {n : Type u} {A : Matrix n n ℤ} (hA : A.IsSymm) (ε : ℤˣ) :
    (kirbyBlowUp A ε).IsSymm := by
  rw [kirbyBlowUp_def]; exact hA.fromBlocks (by simp) (Matrix.IsSymm.ext fun _ _ ↦ rfl)

theorem kirbyBlowUp_det {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (ε : ℤˣ) :
    (kirbyBlowUp A ε).det = A.det * (ε : ℤ) := by
  rw [kirbyBlowUp_def, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ (ε : ℤ))]; rfl

/-- Elementary handleslide matrix `I + s E_{ij}` for sliding component `i` over `j`. -/
def handleSlideMatrix {n : Type u} [DecidableEq n] (i j : n) (s : ℤ) : Matrix n n ℤ :=
  1 + Matrix.of fun a b ↦ if a = i ∧ b = j then s else 0

theorem handleSlideMatrix_def {n : Type u} [DecidableEq n] (i j : n) (s : ℤ) :
    handleSlideMatrix i j s = 1 + Matrix.of fun a b ↦ if a = i ∧ b = j then s else 0 := by
  rw [handleSlideMatrix]

@[simp] theorem handleSlideMatrix_apply {n : Type u} [DecidableEq n] (i j a b : n) (s : ℤ) :
    handleSlideMatrix i j s a b = (if a = b then 1 else 0) + (if a = i ∧ b = j then s else 0) := by
  simp [handleSlideMatrix_def, Matrix.one_apply]

theorem handleSlideMatrix_mul_neg {n : Type u} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (s : ℤ) : handleSlideMatrix i j s * handleSlideMatrix i j (-s) = 1 := by
  let S₁ : Matrix n n ℤ := Matrix.of fun a b ↦ if a = i ∧ b = j then s else 0
  let S₂ : Matrix n n ℤ := Matrix.of fun a b ↦ if a = i ∧ b = j then -s else 0
  have hadd : S₁ + S₂ = 0 := by ext a b; by_cases h : a = i ∧ b = j <;> simp [S₁, S₂, h]
  have hmul : S₁ * S₂ = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = j <;> simp [S₁, S₂, hx, hij.symm]
  rw [handleSlideMatrix_def, handleSlideMatrix_def]; change (1 + S₁) * (1 + S₂) = 1
  rw [add_mul, one_mul, mul_add, mul_one, ← add_assoc, add_assoc 1 S₂ S₁, add_comm S₂ S₁, hadd,
    add_zero, hmul, add_zero]

theorem handleSlideMatrix_det_one {n : Type u} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (s : ℤ) : (handleSlideMatrix i j s).det = 1 := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, handleSlideMatrix_apply]
    have hprod : (∏ k : n, ((if k = k then (1 : ℤ) else 0) +
        if k = i ∧ k = j then s else 0)) = 1 := Finset.prod_eq_one fun k _ ↦ by
      have hk : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2); simp [hk]
    simpa using hprod
  · intro σ _ hσ
    have hprod : (∏ k : n, handleSlideMatrix i j s (σ k) k) = 0 := by
      obtain ⟨a, ha⟩ : ∃ a : n, σ a ≠ a := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
      by_cases hsa : handleSlideMatrix i j s (σ a) a = 0
      · exact Finset.prod_eq_zero (Finset.mem_univ a) hsa
      · have haj : σ a = i ∧ a = j := by
          by_contra hnot; apply hsa; simp [handleSlideMatrix_apply, ha, hnot]
        have hσj : σ j = i := haj.2 ▸ haj.1
        have hσi_ne : σ i ≠ i := fun h ↦ hij (σ.injective (h.trans hσj.symm))
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [handleSlideMatrix_apply, hσi_ne, hij])
    simp only [handleSlideMatrix_apply] at hprod; simp [hprod]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

theorem isUnit_det_handleSlideMatrix {n : Type u} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (s : ℤ) : IsUnit (handleSlideMatrix i j s).det := by
  rw [handleSlideMatrix_det_one hij s]; exact isUnit_one

/-- Kirby `K₂` handleslide on a linking matrix `A`: sliding `i` over `j` by `s`. -/
def kirbyHandleSlide {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (i j : n) (s : ℤ) : Matrix n n ℤ :=
  handleSlideMatrix i j s * A * (handleSlideMatrix i j s)ᵀ

theorem kirbyHandleSlide_def {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (i j : n)
    (s : ℤ) : kirbyHandleSlide A i j s = handleSlideMatrix i j s * A * (handleSlideMatrix i j s)ᵀ :=
  by rw [kirbyHandleSlide]

theorem kirbyHandleSlide_isSymm {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.IsSymm) (i j : n) (s : ℤ) : (kirbyHandleSlide A i j s).IsSymm := by
  rw [Matrix.IsSymm, kirbyHandleSlide_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem kirbyHandleSlide_det {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {i j : n} (hij : i ≠ j) (s : ℤ) :
    (kirbyHandleSlide A i j s).det = A.det := by
  rw [kirbyHandleSlide_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    handleSlideMatrix_det_one hij s, one_mul, mul_one]

theorem kirbyHandleSlide_submatrix {n m : Type u} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℤ) (σ : m ≃ n) (i j : n) (s : ℤ) :
    (kirbyHandleSlide A i j s).submatrix σ σ =
      kirbyHandleSlide (A.submatrix σ σ) (σ.symm i) (σ.symm j) s := by
  have hE : (handleSlideMatrix i j s).submatrix σ σ = handleSlideMatrix (σ.symm i) (σ.symm j) s :=
    by ext a b; simp [handleSlideMatrix_apply, σ.eq_symm_apply]
  rw [kirbyHandleSlide_def, kirbyHandleSlide_def, ← Matrix.submatrix_mul_equiv _ _ σ σ σ,
    ← Matrix.submatrix_mul_equiv _ _ σ σ σ, hE, ← Matrix.transpose_submatrix, hE]

/-- Fenn-Rourke `±1` blow-up of `A` along a characteristic vector `w : n → ℤ`. -/
def fennRourkeBlowUp {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ) (ε : ℤˣ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℤ :=
  Matrix.fromBlocks (A + (ε : ℤ) • Matrix.vecMulVec w w)
    (Matrix.replicateCol Unit ((ε : ℤ) • w)) (Matrix.replicateRow Unit ((ε : ℤ) • w))
    (Matrix.of fun _ _ ↦ (ε : ℤ))

theorem fennRourkeBlowUp_def {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ) (ε : ℤˣ) :
    fennRourkeBlowUp A w ε = Matrix.fromBlocks (A + (ε : ℤ) • Matrix.vecMulVec w w)
      (Matrix.replicateCol Unit ((ε : ℤ) • w)) (Matrix.replicateRow Unit ((ε : ℤ) • w))
      (Matrix.of fun _ _ ↦ (ε : ℤ)) := by rw [fennRourkeBlowUp]

@[simp] theorem fennRourkeBlowUp_apply_inl_inl {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ)
    (ε : ℤˣ) (i j : n) : fennRourkeBlowUp A w ε (Sum.inl i) (Sum.inl j) =
      A i j + (ε : ℤ) * (w i * w j) := by simp [fennRourkeBlowUp_def, Matrix.vecMulVec_apply]

@[simp] theorem fennRourkeBlowUp_apply_inl_inr {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ)
    (ε : ℤˣ) (i : n) (u : Unit) :
    fennRourkeBlowUp A w ε (Sum.inl i) (Sum.inr u) = (ε : ℤ) * w i := by simp [fennRourkeBlowUp_def]

@[simp] theorem fennRourkeBlowUp_apply_inr_inl {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ)
    (ε : ℤˣ) (u : Unit) (j : n) :
    fennRourkeBlowUp A w ε (Sum.inr u) (Sum.inl j) = (ε : ℤ) * w j := by simp [fennRourkeBlowUp_def]

@[simp] theorem fennRourkeBlowUp_apply_inr_inr {n : Type u} (A : Matrix n n ℤ) (w : n → ℤ)
    (ε : ℤˣ) (u v : Unit) : fennRourkeBlowUp A w ε (Sum.inr u) (Sum.inr v) = (ε : ℤ) := by
  rw [fennRourkeBlowUp_def]; rfl

theorem fennRourkeBlowUp_isSymm {n : Type u} {A : Matrix n n ℤ} (hA : A.IsSymm)
    (w : n → ℤ) (ε : ℤˣ) : (fennRourkeBlowUp A w ε).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; rintro (i | ⟨⟩) (j | ⟨⟩) <;> simp [hA.apply, mul_comm]

@[simp] theorem fennRourkeBlowUp_zero {n : Type u} (A : Matrix n n ℤ) (ε : ℤˣ) :
    fennRourkeBlowUp A 0 ε = kirbyBlowUp A ε := by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp

private theorem int_unit_sq (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private theorem fennRourkeBlowUp_eq_conj_kirbyBlowUp {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (w : n → ℤ) (ε : ℤˣ) : fennRourkeBlowUp A w ε =
      Matrix.fromBlocks 1 (Matrix.replicateCol Unit w) 0 1 * kirbyBlowUp A ε *
        (Matrix.fromBlocks 1 (Matrix.replicateCol Unit w) 0 1)ᵀ := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_assoc]; ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fennRourkeBlowUp_det {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (w : n → ℤ) (ε : ℤˣ) : (fennRourkeBlowUp A w ε).det = A.det * (ε : ℤ) := by
  rw [fennRourkeBlowUp_eq_conj_kirbyBlowUp]
  simp [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, kirbyBlowUp_det]

/-- Elementary generators for Kirby `K₁`/`K₂` equivalence on finite symmetric matrices. -/
inductive Kirby12Step :
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) →
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) → Prop
  | blowUp (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (ε : ℤˣ) :
      Kirby12Step ⟨m, ⟨A, hA⟩⟩
        ⟨m + 1, ⟨(kirbyBlowUp A ε).reindex (finSuccEquiv m) (finSuccEquiv m),
          (kirbyBlowUp_isSymm hA ε).reindex (finSuccEquiv m)⟩⟩
  | handleSlide (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm)
      (i j : Fin m) (hij : i ≠ j) (s : ℤ) :
      Kirby12Step ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨kirbyHandleSlide A i j s, kirbyHandleSlide_isSymm hA i j s⟩⟩
  | perm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (σ : Equiv.Perm (Fin m)) :
      Kirby12Step ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨A.submatrix σ σ, hA.submatrix σ⟩⟩

/-- Kirby `K₁`/`K₂` equivalence relation on finite symmetric integral linking matrices. -/
def Kirby12Equiv :
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) →
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) → Prop := Relation.EqvGen Kirby12Step

theorem kirby12Equiv_def : Kirby12Equiv = Relation.EqvGen Kirby12Step := by rw [Kirby12Equiv]

theorem kirby12Equiv_equivalence : Equivalence Kirby12Equiv := Relation.EqvGen.is_equivalence _

theorem kirby12Equiv_refl (X : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) :
    Kirby12Equiv X X := Relation.EqvGen.refl X

theorem kirby12Equiv_symm {X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}
    (h : Kirby12Equiv X Y) : Kirby12Equiv Y X := Relation.EqvGen.symm X Y h

theorem kirby12Equiv_trans {X Y Z : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}
    (hXY : Kirby12Equiv X Y) (hYZ : Kirby12Equiv Y Z) : Kirby12Equiv X Z :=
  Relation.EqvGen.trans X Y Z hXY hYZ

theorem kirby12Equiv_blowUp (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (ε : ℤˣ) :
    Kirby12Equiv ⟨m, ⟨A, hA⟩⟩ ⟨m + 1, ⟨(kirbyBlowUp A ε).reindex (finSuccEquiv m)
      (finSuccEquiv m), (kirbyBlowUp_isSymm hA ε).reindex (finSuccEquiv m)⟩⟩ :=
  Relation.EqvGen.rel _ _ (Kirby12Step.blowUp m A hA ε)

theorem kirby12Equiv_handleSlide (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm)
    (i j : Fin m) (hij : i ≠ j) (s : ℤ) : Kirby12Equiv ⟨m, ⟨A, hA⟩⟩
      ⟨m, ⟨kirbyHandleSlide A i j s, kirbyHandleSlide_isSymm hA i j s⟩⟩ :=
  Relation.EqvGen.rel _ _ (Kirby12Step.handleSlide m A hA i j hij s)

theorem kirby12Equiv_perm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm)
    (σ : Equiv.Perm (Fin m)) : Kirby12Equiv ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨A.submatrix σ σ, hA.submatrix σ⟩⟩ :=
  Relation.EqvGen.rel _ _ (Kirby12Step.perm m A hA σ)

/-- Elementary generators for Fenn-Rourke equivalence on finite symmetric matrices. -/
inductive FennRourkeStep :
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) →
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) → Prop
  | blowUp (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (w : Fin m → ℤ) (ε : ℤˣ) :
      FennRourkeStep ⟨m, ⟨A, hA⟩⟩
        ⟨m + 1, ⟨(fennRourkeBlowUp A w ε).reindex (finSuccEquiv m) (finSuccEquiv m),
          (fennRourkeBlowUp_isSymm hA w ε).reindex (finSuccEquiv m)⟩⟩
  | perm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (σ : Equiv.Perm (Fin m)) :
      FennRourkeStep ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨A.submatrix σ σ, hA.submatrix σ⟩⟩

/-- Fenn-Rourke blow-up/blow-down equivalence on finite symmetric integral linking matrices. -/
def FennRourkeEquiv :
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) →
    (Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) → Prop := Relation.EqvGen FennRourkeStep

theorem fennRourkeEquiv_def : FennRourkeEquiv = Relation.EqvGen FennRourkeStep := by
  rw [FennRourkeEquiv]

theorem fennRourkeEquiv_equivalence : Equivalence FennRourkeEquiv :=
  Relation.EqvGen.is_equivalence FennRourkeStep

theorem fennRourkeEquiv_refl (X : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) :
    FennRourkeEquiv X X := Relation.EqvGen.refl X

theorem fennRourkeEquiv_symm {X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}
    (h : FennRourkeEquiv X Y) : FennRourkeEquiv Y X := Relation.EqvGen.symm X Y h

theorem fennRourkeEquiv_trans {X Y Z : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}
    (hXY : FennRourkeEquiv X Y) (hYZ : FennRourkeEquiv Y Z) : FennRourkeEquiv X Z :=
  Relation.EqvGen.trans X Y Z hXY hYZ

theorem fennRourkeEquiv_blowUp (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm)
    (w : Fin m → ℤ) (ε : ℤˣ) : FennRourkeEquiv ⟨m, ⟨A, hA⟩⟩
      ⟨m + 1, ⟨(fennRourkeBlowUp A w ε).reindex (finSuccEquiv m) (finSuccEquiv m),
        (fennRourkeBlowUp_isSymm hA w ε).reindex (finSuccEquiv m)⟩⟩ :=
  Relation.EqvGen.rel _ _ (FennRourkeStep.blowUp m A hA w ε)

theorem fennRourkeEquiv_perm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm)
    (σ : Equiv.Perm (Fin m)) : FennRourkeEquiv ⟨m, ⟨A, hA⟩⟩
      ⟨m, ⟨A.submatrix σ σ, hA.submatrix σ⟩⟩ :=
  Relation.EqvGen.rel _ _ (FennRourkeStep.perm m A hA σ)

private def upperShear {m : ℕ} (f : Fin m → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  (Matrix.fromBlocks 1 (Matrix.replicateCol Unit f) 0 1).reindex (finSuccEquiv m) (finSuccEquiv m)

private theorem upperShear_zero (m : ℕ) : upperShear (0 : Fin m → ℤ) = 1 := by
  ext a b; refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
    simp [upperShear, Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

private theorem handleSlideMatrix_mul_upperShear {m : ℕ} (f : Fin m → ℤ) (k : Fin m) (s : ℤ) :
    handleSlideMatrix k.castSucc (Fin.last m) s * upperShear f =
      upperShear (f + Pi.single k s) := by
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun a b ↦ if a = k.castSucc ∧ b = Fin.last m then s else 0
  have hmul : S * upperShear f = Matrix.of fun a b ↦
      if a = k.castSucc then s * upperShear f (Fin.last m) b else 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_eq_single (Fin.last m)]
    · by_cases ha : a = k.castSucc <;> simp [S, ha]
    · intro x _ hx; simp [S, hx]
    · intro h; exact absurd (Finset.mem_univ (Fin.last m)) h
  ext a b; rw [show (handleSlideMatrix k.castSucc (Fin.last m) s * upperShear f) a b =
      upperShear f a b + if a = k.castSucc then s * upperShear f (Fin.last m) b else 0 by
    rw [handleSlideMatrix_def]; change ((1 + S) * upperShear f) a b = _
    rw [add_mul, one_mul, Matrix.add_apply, hmul]; rfl]
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · simp [upperShear, (Fin.castSucc_ne_last k).symm]
  · intro j; simp [upperShear, (Fin.castSucc_ne_last k).symm]
  · intro i; by_cases hik : i = k <;> simp [upperShear, hik, Fin.castSucc_inj, add_comm]
  · intro i j; simp [upperShear]

private theorem kirby12Equiv_of_fennRourkeBlowUp (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : A.IsSymm) (w : Fin m → ℤ) (ε : ℤˣ) : Kirby12Equiv ⟨m, ⟨A, hA⟩⟩
      ⟨m + 1, ⟨(fennRourkeBlowUp A w ε).reindex (finSuccEquiv m) (finSuccEquiv m),
        (fennRourkeBlowUp_isSymm hA w ε).reindex (finSuccEquiv m)⟩⟩ := by
  let A0 := (kirbyBlowUp A ε).reindex (finSuccEquiv m) (finSuccEquiv m)
  have hA0 : A0.IsSymm := (kirbyBlowUp_isSymm hA ε).reindex (finSuccEquiv m)
  let pv : ℕ → Fin m → ℤ := fun r i ↦ if (i : ℕ) < r then w i else 0
  have hsym : ∀ f, (upperShear f * A0 * (upperShear f)ᵀ).IsSymm := fun f ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA0.eq, Matrix.mul_assoc]
  have hstep : ∀ r ≤ m, Kirby12Equiv ⟨m + 1, ⟨A0, hA0⟩⟩
      ⟨m + 1, ⟨upperShear (pv r) * A0 * (upperShear (pv r))ᵀ, hsym _⟩⟩ := by
    intro r; induction r with
    | zero =>
      intro _; have h0 : pv 0 = 0 := by ext i; simp [pv]
      have hm : upperShear (pv 0) * A0 * (upperShear (pv 0))ᵀ = A0 := by
        rw [h0, upperShear_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      simpa [hm] using kirby12Equiv_refl ⟨m + 1, ⟨A0, hA0⟩⟩
    | succ r ih =>
      intro hr; let k : Fin m := ⟨r, hr⟩
      have hvec : pv (r + 1) = pv r + Pi.single k (w k) := by
        ext i; by_cases hi : i = k
        · subst hi; simp [pv, k]
        · have hin : (i : ℕ) ≠ r := fun h ↦ hi (Fin.ext h)
          have hlt : ((i : ℕ) < r + 1) ↔ (i : ℕ) < r := by omega
          simp [pv, hi, hlt]
      have hs : kirbyHandleSlide (upperShear (pv r) * A0 * (upperShear (pv r))ᵀ)
            k.castSucc (Fin.last m) (w k) =
          upperShear (pv (r + 1)) * A0 * (upperShear (pv (r + 1)))ᵀ := by
        rw [kirbyHandleSlide_def, hvec, ← handleSlideMatrix_mul_upperShear, Matrix.transpose_mul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
      exact kirby12Equiv_trans (ih (Nat.le_of_succ_le hr)) (by
        simpa [hs] using kirby12Equiv_handleSlide (m + 1) _ (hsym (pv r))
          k.castSucc (Fin.last m) (Fin.castSucc_ne_last k) (w k))
  have hfull : upperShear (pv m) * A0 * (upperShear (pv m))ᵀ =
      (fennRourkeBlowUp A w ε).reindex (finSuccEquiv m) (finSuccEquiv m) := by
    rw [show pv m = w by ext i; simp [pv, i.isLt], upperShear, fennRourkeBlowUp_eq_conj_kirbyBlowUp,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.transpose_submatrix,
      ← Matrix.submatrix_mul_equiv _ _ _ (finSuccEquiv m).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (finSuccEquiv m).symm _]; rfl
  have hend := hstep m le_rfl; simp only [hfull] at hend
  exact kirby12Equiv_trans (kirby12Equiv_blowUp m A hA ε) hend

private theorem kirbyHandleSlide_apply {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (i j : n) (s : ℤ) (r c : n) : kirbyHandleSlide A i j s r c =
      A r c + (if r = i then s * A j c else 0) + (if c = i then s * A r j else 0) +
        (if r = i ∧ c = i then s * s * A j j else 0) := by
  let S : Matrix n n ℤ := Matrix.of fun a b ↦ if a = i ∧ b = j then s else 0
  have hSA : ∀ a b, (S * A) a b = if a = i then s * A j b else 0 := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases ha : a = i <;> simp [S, ha]
    · intro x _ hx; simp [S, hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hAST : (A * Sᵀ) r c = if c = i then s * A r j else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hc : c = i <;> simp [S, hc, mul_comm]
    · intro x _ hx; simp [S, hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hSAS : (S * A * Sᵀ) r c = if r = i ∧ c = i then s * s * A j j else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hSA]; by_cases hr : r = i <;> by_cases hc : c = i <;> simp [S, hr, hc]; ring
    · intro x _ hx; simp [S, hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [show kirbyHandleSlide A i j s = A + S * A + (A * Sᵀ + S * A * Sᵀ) by
      rw [kirbyHandleSlide_def, handleSlideMatrix_def]; change (1 + S) * A * (1 + S)ᵀ = _
      rw [add_mul, one_mul, Matrix.transpose_add, Matrix.transpose_one, mul_add, mul_one, add_mul],
    Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hSA, hAST, hSAS]; ring

private theorem fennRourkeEquiv_handleSlide_last_unit {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hA : A.IsSymm) (i : Fin m) (s : ℤ) (ε : ℤˣ)
    (hlast : A (Fin.last m) (Fin.last m) = (ε : ℤ)) : FennRourkeEquiv ⟨m + 1, ⟨A, hA⟩⟩
      ⟨m + 1, ⟨kirbyHandleSlide A i.castSucc (Fin.last m) s,
        kirbyHandleSlide_isSymm hA i.castSucc (Fin.last m) s⟩⟩ := by
  let v : Fin m → ℤ := fun k ↦ (ε : ℤ) * A k.castSucc (Fin.last m)
  let B := A.submatrix Fin.castSucc Fin.castSucc - (ε : ℤ) • Matrix.vecMulVec v v
  have hv_eq : ∀ k : Fin m, (ε : ℤ) * v k = A k.castSucc (Fin.last m) :=
    fun k ↦ by simp [v, ← mul_assoc]
  have hB : B.IsSymm := Matrix.IsSymm.ext fun a b ↦ by
    simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hA.apply a.castSucc b.castSucc, mul_comm]
  have hA_eq : (fennRourkeBlowUp B v ε).reindex (finSuccEquiv m) (finSuccEquiv m) = A := by
    ext a b; refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
    · simp [hlast]
    · intro j; simp [hv_eq j, hA.apply (Fin.last m) j.castSucc]
    · intro k; simp [hv_eq k]
    · intro k j; simp only [Matrix.reindex_apply, finSuccEquiv_symm_castSucc,
        fennRourkeBlowUp_apply_inl_inl, B, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring
  let w : Fin m → ℤ := fun k ↦ v k + if k = i then s else 0
  have hslide_eq : (fennRourkeBlowUp B w ε).reindex (finSuccEquiv m) (finSuccEquiv m) =
        kirbyHandleSlide A i.castSucc (Fin.last m) s := by
    ext a b; rw [kirbyHandleSlide_apply]
    refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
    · simp [hlast, (Fin.castSucc_ne_last i).symm]
    · intro l; simpa [(Fin.castSucc_ne_last i).symm, Fin.castSucc_inj] using show (ε : ℤ) * w l =
        A (Fin.last m) l.castSucc + if l = i then s * A (Fin.last m) (Fin.last m) else 0 by
          simp only [w, mul_add, hv_eq, hA.apply (Fin.last m) l.castSucc, hlast]
          by_cases hl : l = i <;> simp [hl, mul_comm]
    · intro k; simpa [(Fin.castSucc_ne_last i).symm, Fin.castSucc_inj] using show (ε : ℤ) * w k =
        A k.castSucc (Fin.last m) + if k = i then s * A (Fin.last m) (Fin.last m) else 0 by
          simp only [w, mul_add, hv_eq, hlast]; by_cases hk : k = i <;> simp [hk, mul_comm]
    · intro c r; simp only [Matrix.reindex_apply, finSuccEquiv_symm_castSucc,
        fennRourkeBlowUp_apply_inl_inl, B, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, w, Fin.castSucc_inj]
      rw [← hA.apply (Fin.last m) c.castSucc, ← hv_eq r, ← hv_eq c, hlast]
      by_cases hr : r = i <;> by_cases hc : c = i <;> simp [hr, hc] <;> ring
  exact fennRourkeEquiv_trans (fennRourkeEquiv_symm
      (by simpa [hA_eq] using fennRourkeEquiv_blowUp m B hB v ε))
    (by simpa [hslide_eq] using fennRourkeEquiv_blowUp m B hB w ε)

private theorem fennRourkeEquiv_handleSlide_unit {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsSymm) (i j : Fin m) (hij : i ≠ j) (s : ℤ) (ε : ℤˣ)
    (hjj : A j j = (ε : ℤ)) : FennRourkeEquiv ⟨m, ⟨A, hA⟩⟩
      ⟨m, ⟨kirbyHandleSlide A i j s, kirbyHandleSlide_isSymm hA i j s⟩⟩ := by
  rcases m with _ | m'
  · exact Fin.elim0 i
  · let σ := Equiv.swap j (Fin.last m'); let A' := A.submatrix σ σ
    have hlast : A' (Fin.last m') (Fin.last m') = (ε : ℤ) := by simp [A', σ, hjj]
    obtain ⟨i', hi'⟩ :=
      Fin.exists_castSucc_eq.mpr (fun h ↦ hij (σ.injective (by simpa [σ] using h)))
    have hsub : (kirbyHandleSlide A' i'.castSucc (Fin.last m') s).submatrix σ σ =
        kirbyHandleSlide A i j s := by
      rw [kirbyHandleSlide_submatrix, Equiv.symm_swap,
        show A'.submatrix σ σ = A by ext a b; simp [A', σ],
        show σ i'.castSucc = i by rw [hi']; simp [σ], show σ (Fin.last m') = j by simp [σ]]
    refine fennRourkeEquiv_trans (fennRourkeEquiv_perm (m' + 1) A hA σ) (fennRourkeEquiv_trans
      (fennRourkeEquiv_handleSlide_last_unit A' (hA.submatrix σ) i' s ε hlast) ?_)
    simpa [hsub] using fennRourkeEquiv_perm (m' + 1)
      (kirbyHandleSlide A' i'.castSucc (Fin.last m') s)
      (kirbyHandleSlide_isSymm (hA.submatrix σ) i'.castSucc (Fin.last m') s) σ

private noncomputable def iterFennRourke {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → ℤ) (ε : ℤˣ) : (k : ℕ) → Matrix (Fin (m + k)) (Fin (m + k)) ℤ
  | 0 => A
  | k + 1 => (fennRourkeBlowUp (iterFennRourke A v ε k)
      (fun r ↦ if h : (r : ℕ) < m then v ⟨r, h⟩ else 0) ε).reindex
        (finSuccEquiv (m + k)) (finSuccEquiv (m + k))

private theorem iterFennRourke_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm)
    (v : Fin m → ℤ) (ε : ℤˣ) (k : ℕ) : (iterFennRourke A v ε k).IsSymm := by
  induction k with
  | zero => exact hA
  | succ k ih => exact (fennRourkeBlowUp_isSymm ih _ ε).reindex (finSuccEquiv (m + k))

private theorem fennRourkeEquiv_iterFennRourke {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : A.IsSymm) (v : Fin m → ℤ) (ε : ℤˣ) (k : ℕ) : FennRourkeEquiv ⟨m, ⟨A, hA⟩⟩
      ⟨m + k, ⟨iterFennRourke A v ε k, iterFennRourke_isSymm hA v ε k⟩⟩ := by
  induction k with
  | zero => exact fennRourkeEquiv_refl ⟨m, ⟨A, hA⟩⟩
  | succ k ih => exact fennRourkeEquiv_trans ih (fennRourkeEquiv_blowUp (m + k)
      (iterFennRourke A v ε k) (iterFennRourke_isSymm hA v ε k) _ ε)

private theorem iterFennRourke_apply_castAdd {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (j : Fin m)
    (ε : ℤˣ) (k : ℕ) : iterFennRourke A (Pi.single j (1 : ℤ)) ε k (Fin.castAdd k j)
      (Fin.castAdd k j) = A j j + (k : ℤ) * (ε : ℤ) := by
  induction k with
  | zero => simp [iterFennRourke]
  | succ k ih =>
    change ((fennRourkeBlowUp (iterFennRourke A (Pi.single j 1) ε k) _ ε).reindex
      (finSuccEquiv (m + k)) (finSuccEquiv (m + k)))
      (Fin.castAdd k j).castSucc (Fin.castAdd k j).castSucc = _
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_castSucc,
      fennRourkeBlowUp_apply_inl_inl, ih]; simp [Fin.val_castAdd, j.isLt]; ring

private theorem kirbyHandleSlide_fennRourkeBlowUp {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (w : Fin r → ℤ) (ε : ℤˣ) (i₀ j₀ : Fin r) (s : ℤ) :
    kirbyHandleSlide ((fennRourkeBlowUp M w ε).reindex (finSuccEquiv r) (finSuccEquiv r))
        i₀.castSucc j₀.castSucc s = (fennRourkeBlowUp (kirbyHandleSlide M i₀ j₀ s)
        (fun a ↦ w a + if a = i₀ then s * w j₀ else 0) ε).reindex
          (finSuccEquiv r) (finSuccEquiv r) := by
  ext a b; rw [kirbyHandleSlide_apply]
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · simp [(Fin.castSucc_ne_last i₀).symm]
  · intro c; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_last,
      finSuccEquiv_symm_castSucc, fennRourkeBlowUp_apply_inr_inl, Fin.castSucc_inj,
      (Fin.castSucc_ne_last i₀).symm, ↓reduceIte, add_zero]
    by_cases hc : c = i₀ <;> simp [hc]; ring
  · intro l; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_last,
      finSuccEquiv_symm_castSucc, fennRourkeBlowUp_apply_inl_inr, Fin.castSucc_inj,
      (Fin.castSucc_ne_last i₀).symm, ↓reduceIte, add_zero]
    by_cases hl : l = i₀ <;> simp [hl]; ring
  · intro l c; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_castSucc,
      fennRourkeBlowUp_apply_inl_inl, Fin.castSucc_inj, kirbyHandleSlide_apply]
    by_cases hl : l = i₀ <;> by_cases hc : c = i₀ <;> simp [hl, hc] <;> ring

private theorem kirbyHandleSlide_iterFennRourke {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → ℤ) (i j : Fin m) (s : ℤ) (ε : ℤˣ) (k : ℕ) :
    kirbyHandleSlide (iterFennRourke A v ε k) (Fin.castAdd k i) (Fin.castAdd k j) s =
      iterFennRourke (kirbyHandleSlide A i j s) (fun a ↦ v a + if a = i then s * v j else 0)
        ε k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change kirbyHandleSlide ((fennRourkeBlowUp (iterFennRourke A v ε k) _ ε).reindex
        (finSuccEquiv (m + k)) (finSuccEquiv (m + k)))
        (Fin.castAdd k i).castSucc (Fin.castAdd k j).castSucc s = _
    rw [kirbyHandleSlide_fennRourkeBlowUp, ih, show (fun a : Fin (m + k) ↦
        (if h : (a : ℕ) < m then v ⟨a, h⟩ else 0) +
          if a = Fin.castAdd k i then s * if h : ((Fin.castAdd k j : Fin (m + k)) : ℕ) < m
            then v ⟨_, h⟩ else 0 else 0) =
        fun r : Fin (m + k) ↦ if h : (r : ℕ) < m then
          v ⟨r, h⟩ + if ⟨r, h⟩ = i then s * v j else 0 else 0 by
      ext a; by_cases ha : (a : ℕ) < m
      · simp [ha, j.isLt, show (a = Fin.castAdd k i) ↔ (⟨a.1, ha⟩ : Fin m) = i by
          simp [Fin.ext_iff]]
      · simp [ha, show a ≠ Fin.castAdd k i from fun h ↦ ha (h ▸ i.isLt)]]; rfl

private theorem fennRourkeEquiv_handleSlide {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : A.IsSymm) (i j : Fin m) (hij : i ≠ j) (s : ℤ) : FennRourkeEquiv ⟨m, ⟨A, hA⟩⟩
      ⟨m, ⟨kirbyHandleSlide A i j s, kirbyHandleSlide_isSymm hA i j s⟩⟩ := by
  let N := (1 - A j j).natAbs; let ε₀ : ℤˣ := if 0 < 1 - A j j then 1 else -1
  have hεN : (N : ℤ) * (ε₀ : ℤ) = 1 - A j j := by
    dsimp [N, ε₀]; split_ifs with h
    · simp [Int.natAbs_of_nonneg h.le]
    · rw [Int.ofNat_natAbs_of_nonpos (not_lt.mp h)]; simp
  let M := iterFennRourke A (Pi.single j (1 : ℤ)) ε₀ N
  have hM_jj : M (Fin.castAdd N j) (Fin.castAdd N j) = ((1 : ℤˣ) : ℤ) := by
    dsimp only [M]; rw [iterFennRourke_apply_castAdd, hεN, Units.val_one]; ring
  have hv' : (fun a : Fin m ↦ (Pi.single j (1 : ℤ) : Fin m → ℤ) a +
      if a = i then s * (Pi.single j (1 : ℤ) : Fin m → ℤ) j else 0) =
      (Pi.single j (1 : ℤ) + Pi.single i s : Fin m → ℤ) := by
    ext a; by_cases ha : a = i <;> simp [ha]
  have hM_slide : kirbyHandleSlide (iterFennRourke A (Pi.single j (1 : ℤ)) ε₀ N)
      (Fin.castAdd N i) (Fin.castAdd N j) s = iterFennRourke (kirbyHandleSlide A i j s)
      (Pi.single j (1 : ℤ) + Pi.single i s) ε₀ N :=
    (kirbyHandleSlide_iterFennRourke A (Pi.single j (1 : ℤ)) i j s ε₀ N).trans (by rw [hv'])
  have h3_eq : (⟨m + N, ⟨kirbyHandleSlide M (Fin.castAdd N i) (Fin.castAdd N j) s,
      kirbyHandleSlide_isSymm (iterFennRourke_isSymm hA _ ε₀ N) _ _ _⟩⟩ :
      Σ k : ℕ, {B : Matrix (Fin k) (Fin k) ℤ // B.IsSymm}) = ⟨m + N, ⟨iterFennRourke
        (kirbyHandleSlide A i j s) (Pi.single j (1 : ℤ) + Pi.single i s) ε₀ N,
        iterFennRourke_isSymm (kirbyHandleSlide_isSymm hA i j s) _ ε₀ N⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hM_slide))
  have h3 : FennRourkeEquiv ⟨m + N, ⟨kirbyHandleSlide M (Fin.castAdd N i) (Fin.castAdd N j) s,
      kirbyHandleSlide_isSymm (iterFennRourke_isSymm hA _ ε₀ N) _ _ _⟩⟩
      ⟨m, ⟨kirbyHandleSlide A i j s, kirbyHandleSlide_isSymm hA i j s⟩⟩ := by
    rw [h3_eq]; exact fennRourkeEquiv_symm (fennRourkeEquiv_iterFennRourke
      (kirbyHandleSlide A i j s) (kirbyHandleSlide_isSymm hA i j s) _ ε₀ N)
  exact fennRourkeEquiv_trans (fennRourkeEquiv_iterFennRourke A hA (Pi.single j (1 : ℤ)) ε₀ N)
    (fennRourkeEquiv_trans (fennRourkeEquiv_handleSlide_unit M (iterFennRourke_isSymm hA _ ε₀ N)
      (Fin.castAdd N i) (Fin.castAdd N j) (fun h ↦ hij (Fin.castAdd_inj.mp h)) s 1 hM_jj) h3)

/-- **Fenn-Rourke decomposition of Kirby `K₁`/`K₂` calculus**. -/
theorem fennRourkeMove_decomposes_kirby12
    (X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}) :
    Kirby12Equiv X Y ↔ FennRourkeEquiv X Y := by
  refine ⟨fun hXY ↦ Relation.EqvGen.rec (fun _ _ h ↦ ?_) fennRourkeEquiv_refl
    (fun _ _ _ ↦ fennRourkeEquiv_symm) (fun _ _ _ _ _ ↦ fennRourkeEquiv_trans) hXY,
    fun hXY ↦ Relation.EqvGen.rec (fun _ _ h ↦ ?_) kirby12Equiv_refl
    (fun _ _ _ ↦ kirby12Equiv_symm) (fun _ _ _ _ _ ↦ kirby12Equiv_trans) hXY⟩
  · cases h with
    | blowUp m A hA ε => simpa [fennRourkeBlowUp_zero] using fennRourkeEquiv_blowUp m A hA 0 ε
    | handleSlide m A hA i j hij s => exact fennRourkeEquiv_handleSlide A hA i j hij s
    | perm m A hA σ => exact fennRourkeEquiv_perm m A hA σ
  · cases h with
    | blowUp m A hA w ε => exact kirby12Equiv_of_fennRourkeBlowUp m A hA w ε
    | perm m A hA σ => exact kirby12Equiv_perm m A hA σ

end KirbyFennRourke

section DiscriminantAndSignature
/-- The discriminant linking group `(n → ℤ) ⧸ LinearMap.range A.mulVecLin`. -/
abbrev linkingCokernel {n : Type u} [Fintype n] (A : Matrix n n ℤ) : Type u :=
  (n → ℤ) ⧸ LinearMap.range A.mulVecLin

private lemma det_map_intCast {n : Type u} [Fintype n] [DecidableEq n] (R : Type*) [CommRing R]
    (A : Matrix n n ℤ) : (A.map (Int.cast : ℤ → R)).det = (A.det : R) := by
  simpa using ((Int.castRingHom R).map_det A).symm

private lemma isUnit_det_map_rat {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ}
    (hdet : A.det ≠ 0) : IsUnit (A.map (Int.cast : ℤ → ℚ)).det := by
  rw [isUnit_iff_ne_zero, det_map_intCast]; exact Int.cast_ne_zero.mpr hdet

private noncomputable def linkingPairingRaw {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (x y : n → ℤ) : AddCircle (1 : ℚ) := (((Int.cast ∘ x : n → ℚ) ⬝ᵥ
    ((A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ y : n → ℚ)) : ℚ) : AddCircle (1 : ℚ))

private theorem int_cast_comp_add {n : Type u} (x y : n → ℤ) :
    (Int.cast ∘ (x + y) : n → ℚ) = (Int.cast ∘ x) + (Int.cast ∘ y) := by ext i; simp

private theorem int_cast_comp_mulVec {n : Type u} [Fintype n] (A : Matrix n n ℤ) (v : n → ℤ) :
    (Int.cast ∘ (A *ᵥ v) : n → ℚ) = (A.map Int.cast : Matrix n n ℚ) *ᵥ (Int.cast ∘ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private theorem rat_matrix_isSymm_inv {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hSymm : A.IsSymm) : ((A.map (Int.cast : ℤ → ℚ))⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hSymm.map Int.cast).eq]

private theorem linkingPairingRaw_range_right {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hdet : A.det ≠ 0) (x v : n → ℤ) : linkingPairingRaw A x (A *ᵥ v) = 0 := by
  rw [linkingPairingRaw, int_cast_comp_mulVec, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_map_rat hdet), one_mulVec, show (Int.cast ∘ x : n → ℚ) ⬝ᵥ
      (Int.cast ∘ v : n → ℚ) = ((x ⬝ᵥ v : ℤ) : ℚ) by simp [dotProduct], AddCircle.coe_eq_zero_iff]
  exact ⟨x ⬝ᵥ v, by simp⟩

private theorem linkingPairingRaw_symm {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hSymm : A.IsSymm) (x y : n → ℤ) :
    linkingPairingRaw A x y = linkingPairingRaw A y x := by
  simp only [linkingPairingRaw]; rw [(rat_matrix_isSymm_inv hSymm).dotProduct_mulVec_comm]

private noncomputable def quotLiftAdd {n : Type u} [Fintype n] {G : Type*} [AddCommGroup G]
    (A : Matrix n n ℤ) (f : (n → ℤ) →+ G) (hf : ∀ v : n → ℤ, f (A *ᵥ v) = 0) :
    linkingCokernel A →+ G := QuotientAddGroup.lift (LinearMap.range A.mulVecLin).toAddSubgroup f
  fun _ hx ↦ by obtain ⟨v, rfl⟩ := hx; exact hf v

private theorem quotLiftAdd_mk {n : Type u} [Fintype n] {G : Type*} [AddCommGroup G]
    (A : Matrix n n ℤ) (f : (n → ℤ) →+ G) (hf : ∀ v : n → ℤ, f (A *ᵥ v) = 0) (x : n → ℤ) :
    quotLiftAdd A f hf (Submodule.Quotient.mk x) = f x := by
  rw [← Submodule.Quotient.quotientAddGroupMk_eq_mk]; rfl

private noncomputable def linkingPairingHomLeft {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hdet : A.det ≠ 0) (x : n → ℤ) : linkingCokernel A →+ AddCircle (1 : ℚ) :=
  quotLiftAdd A (AddMonoidHom.mk ⟨linkingPairingRaw A x,
    by simpa using linkingPairingRaw_range_right hdet x 0⟩ fun y₁ y₂ ↦ by
      simp only [linkingPairingRaw, int_cast_comp_add, mulVec_add, dotProduct_add,
        AddCircle.coe_add]) (linkingPairingRaw_range_right hdet x)

private theorem linkingPairingHomLeft_mk {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hdet : A.det ≠ 0) (x y : n → ℤ) :
    linkingPairingHomLeft A hdet x (Submodule.Quotient.mk y) = linkingPairingRaw A x y := by
  rw [linkingPairingHomLeft, quotLiftAdd_mk]; rfl

/-- The discriminant linking form `λ_A : coker(A) × coker(A) → ℚ/ℤ` of a nondegenerate
symmetric integral matrix `A`. -/
noncomputable def discriminantLinkingForm {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) :
    linkingCokernel A →+ linkingCokernel A →+ AddCircle (1 : ℚ) :=
  quotLiftAdd A (AddMonoidHom.mk ⟨linkingPairingHomLeft A hdet,
    by ext y; induction y using Submodule.Quotient.induction_on with | H y₀ =>
      simp [linkingPairingHomLeft_mk, linkingPairingRaw]⟩
    fun x₁ x₂ ↦ by ext y; induction y using Submodule.Quotient.induction_on with | H y₀ =>
      simp [linkingPairingHomLeft_mk, linkingPairingRaw, int_cast_comp_add, add_dotProduct])
    fun u ↦ by ext y; induction y using Submodule.Quotient.induction_on with | H y₀ =>
      change linkingPairingHomLeft A hdet (A *ᵥ u) (Submodule.Quotient.mk y₀) = 0
      rw [linkingPairingHomLeft_mk, linkingPairingRaw_symm hSymm,
        linkingPairingRaw_range_right hdet]

@[simp] theorem discriminantLinkingForm_mk {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (x y : n → ℤ) :
    discriminantLinkingForm A hSymm hdet (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (((Int.cast ∘ x : n → ℚ) ⬝ᵥ ((A.map Int.cast : Matrix n n ℚ)⁻¹ *ᵥ
        (Int.cast ∘ y : n → ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  rw [discriminantLinkingForm, quotLiftAdd_mk]
  change linkingPairingHomLeft A hdet x (Submodule.Quotient.mk y) = _
  rw [linkingPairingHomLeft_mk, linkingPairingRaw]

theorem discriminantLinkingForm_symm {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (x y : linkingCokernel A) :
    discriminantLinkingForm A hSymm hdet x y = discriminantLinkingForm A hSymm hdet y x := by
  induction x using Submodule.Quotient.induction_on with | H x₀ =>
  induction y using Submodule.Quotient.induction_on with | H y₀ =>
  simp only [discriminantLinkingForm_mk]; exact linkingPairingRaw_symm hSymm x₀ y₀

theorem discriminantLinkingForm_nondegenerate {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) {x : linkingCokernel A}
    (hx : ∀ y : linkingCokernel A, discriminantLinkingForm A hSymm hdet x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with | H x₀ =>
  have hint : ∀ i : n, ∃ u : ℤ,
      (u : ℚ) = ((A.map Int.cast : Matrix n n ℚ)⁻¹ *ᵥ (Int.cast ∘ x₀ : n → ℚ)) i := fun i ↦ by
    have hi := hx (Submodule.Quotient.mk (Pi.single i (1 : ℤ)))
    rw [discriminantLinkingForm_mk, (rat_matrix_isSymm_inv hSymm).dotProduct_mulVec_comm,
      show (Int.cast ∘ Pi.single i (1 : ℤ) : n → ℚ) = Pi.single i (1 : ℚ) by
        ext j; by_cases hj : j = i <;> simp [hj],
      single_dotProduct, one_mul, AddCircle.coe_eq_zero_iff] at hi
    obtain ⟨u, hu⟩ := hi; exact ⟨u, by simpa using hu⟩
  choose u hu using hint; rw [Submodule.Quotient.mk_eq_zero]; refine ⟨u, ?_⟩
  have hq : (Int.cast ∘ (A *ᵥ u) : n → ℚ) = Int.cast ∘ x₀ := by
    rw [int_cast_comp_mulVec, show (Int.cast ∘ u : n → ℚ) =
      (A.map Int.cast : Matrix n n ℚ)⁻¹ *ᵥ (Int.cast ∘ x₀ : n → ℚ) from funext hu,
      mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_map_rat hdet), one_mulVec]
  ext i; exact Int.cast_injective (congrFun hq i)

private noncomputable def symmRealPart {n : Type u} (A : Matrix n n ℤ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A.map (Int.cast : ℤ → ℝ) + (A.map (Int.cast : ℤ → ℝ))ᵀ)

private lemma symmRealPart_isHermitian {n : Type u} (A : Matrix n n ℤ) :
    (symmRealPart A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_add_transpose_self _).smul (1 / 2 : ℝ))

/-- Positive index of inertia `b_+(A)` via `Matrix.IsHermitian.eigenvalues`. -/
noncomputable def posInertia {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < (symmRealPart_isHermitian A).eigenvalues i).card

/-- Negative index of inertia `b_-(A)` via `Matrix.IsHermitian.eigenvalues`. -/
noncomputable def negInertia {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) : ℕ :=
  (Finset.univ.filter fun i ↦ (symmRealPart_isHermitian A).eigenvalues i < 0).card

/-- Sylvester signature `σ(A) = b_+(A) - b_-(A)` of an integral matrix. -/
noncomputable def matrixSignature {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    ℤ := (posInertia A : ℤ) - (negInertia A : ℤ)

theorem matrixSignature_def {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    matrixSignature A = (posInertia A : ℤ) - (negInertia A : ℤ) := by rw [matrixSignature]

private theorem symmPart_real_eq_of_isSymm {n : Type u} {A : Matrix n n ℤ} (hSymm : A.IsSymm) :
    symmRealPart A = A.map (Int.cast : ℤ → ℝ) := by
  rw [symmRealPart, (hSymm.map (Int.cast : ℤ → ℝ)).eq]; ext i j; simp; ring

private lemma filter_eigs_eq_of_mat_eq {n : Type u} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (hMN : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] : (Finset.univ.filter fun i ↦ p (hM.eigenvalues i)).card =
      (Finset.univ.filter fun i ↦ p (hN.eigenvalues i)).card := by subst hMN; rfl

theorem posInertia_of_isSymm {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hSymm : A.IsSymm) : posInertia A = (Finset.univ.filter fun i ↦
      0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm.map (Int.cast : ℤ → ℝ))).eigenvalues i).card :=
  by rw [posInertia]; exact filter_eigs_eq_of_mat_eq (symmPart_real_eq_of_isSymm hSymm) _ _ (0 < ·)

theorem negInertia_of_isSymm {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hSymm : A.IsSymm) : negInertia A = (Finset.univ.filter fun i ↦
      (Matrix.isHermitian_iff_isSymm.mpr (hSymm.map (Int.cast : ℤ → ℝ))).eigenvalues i < 0).card :=
  by rw [negInertia]; exact filter_eigs_eq_of_mat_eq (symmPart_real_eq_of_isSymm hSymm) _ _ (· < 0)

private theorem realHermitian_equiv_weightedSumSquares {n : Type u} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    S.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ hS.eigenvalues) := by
  let U := hS.eigenvectorUnitary
  have hUT_det : IsUnit (U : Matrix n n ℝ)ᵀ.det := by
    rw [Matrix.det_transpose]; exact Matrix.UnitaryGroup.det_isUnit U
  have hdiag : (U : Matrix n n ℝ)ᵀ * S * ((U : Matrix n n ℝ)ᵀ)ᵀ =
      Matrix.diagonal hS.eigenvalues := by
    have hconj := hS.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hconj
    change (star (U : Matrix n n ℝ)) * S * (U : Matrix n n ℝ) = _ at hconj
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      show (U : Matrix n n ℝ) = ((U : Matrix n n ℝ)ᵀ)ᵀ from (Matrix.transpose_transpose _).symm]
      at hconj
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hconj
  rw [← Matrix.toQuadraticForm'_diagonal, ← hdiag]
  exact ⟨(Matrix.isometryEquivCongr hUT_det S).symm⟩

private theorem symmRealPart_toQuadraticForm' {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) :
    (symmRealPart A).toQuadraticForm' = (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  ext x; simp only [symmRealPart, Matrix.toQuadraticForm'_smul, Matrix.toQuadraticForm'_add,
    Matrix.toQuadraticForm'_transpose, smul_apply, add_apply, smul_eq_mul]; ring

private theorem posInertia_eq_sigPos {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    posInertia A = _root_.sigPos (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  have hsig := QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (realHermitian_equiv_weightedSumSquares (symmRealPart_isHermitian A))
  rw [show posInertia A = ({i : n | 0 < (symmRealPart_isHermitian A).eigenvalues i} : Set n).ncard
    by rw [Set.ncard_eq_toFinset_card', posInertia]; congr 1; ext i; simp,
    ← hsig, symmRealPart_toQuadraticForm']

private theorem negInertia_eq_sigNeg {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    negInertia A = _root_.sigNeg (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  have hsig := QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (realHermitian_equiv_weightedSumSquares (symmRealPart_isHermitian A))
  rw [show negInertia A = ({i : n | (symmRealPart_isHermitian A).eigenvalues i < 0} : Set n).ncard
    by rw [Set.ncard_eq_toFinset_card', negInertia]; congr 1; ext i; simp,
    ← hsig, symmRealPart_toQuadraticForm']

private theorem congr_real_isometry {n : Type u} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℤ} (hP : IsUnit P.det) (A : Matrix n n ℤ) :
    ((P * A * Pᵀ).map (Int.cast : ℤ → ℝ)).toQuadraticForm'.Equivalent
      (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  have hPR : IsUnit (P.map (Int.cast : ℤ → ℝ)).det := by
    rw [det_map_intCast]; exact hP.map (Int.castRingHom ℝ)
  rw [show (P * A * Pᵀ).map (Int.cast : ℤ → ℝ) =
    P.map Int.cast * A.map Int.cast * (P.map Int.cast)ᵀ by ext i j; simp [Matrix.mul_apply]]
  exact ⟨Matrix.isometryEquivCongr hPR (A.map Int.cast)⟩

/-- **Sylvester's law of inertia for unimodular congruence**: `posInertia` is invariant. -/
theorem posInertia_congr {n : Type u} [Fintype n] [DecidableEq n] {P : Matrix n n ℤ}
    (hP : IsUnit P.det) (A : Matrix n n ℤ) : posInertia (P * A * Pᵀ) = posInertia A := by
  rw [posInertia_eq_sigPos, posInertia_eq_sigPos]; exact (congr_real_isometry hP A).sigPos_eq

/-- **Sylvester's law of inertia for unimodular congruence**: `negInertia` is invariant. -/
theorem negInertia_congr {n : Type u} [Fintype n] [DecidableEq n] {P : Matrix n n ℤ}
    (hP : IsUnit P.det) (A : Matrix n n ℤ) : negInertia (P * A * Pᵀ) = negInertia A := by
  rw [negInertia_eq_sigNeg, negInertia_eq_sigNeg]; exact (congr_real_isometry hP A).sigNeg_eq

/-- **Sylvester's law of inertia**: `matrixSignature` is invariant under unimodular congruence. -/
theorem matrixSignature_congr {n : Type u} [Fintype n] [DecidableEq n] {P : Matrix n n ℤ}
    (hP : IsUnit P.det) (A : Matrix n n ℤ) : matrixSignature (P * A * Pᵀ) = matrixSignature A := by
  rw [matrixSignature_def, matrixSignature_def, posInertia_congr hP, negInertia_congr hP]

theorem matrixSignature_submatrix_equiv {n m : Type u} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (e : m ≃ n) (A : Matrix n n ℤ) :
    matrixSignature (A.submatrix e e) = matrixSignature A := by
  rw [matrixSignature_def, matrixSignature_def, posInertia_eq_sigPos, negInertia_eq_sigNeg,
    posInertia_eq_sigPos, negInertia_eq_sigNeg,
    show (A.submatrix e e).map (Int.cast : ℤ → ℝ) =
      (A.map (Int.cast : ℤ → ℝ)).reindex e.symm e.symm by ext i j; simp [Matrix.reindex_apply]]
  have heq : ((A.map (Int.cast : ℤ → ℝ)).reindex e.symm e.symm).toQuadraticForm'.Equivalent
      (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' :=
    ⟨Matrix.isometryEquivReindex e.symm (A.map (Int.cast : ℤ → ℝ))⟩
  rw [heq.sigPos_eq, heq.sigNeg_eq]

/-- Signature shift under Kirby `K₁` blow-up: `σ(A ⊕ (ε)) = σ(A) + ε` for `ε = ±1`. -/
theorem matrixSignature_kirbyBlowUp {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (ε : ℤˣ) :
    matrixSignature (kirbyBlowUp A ε) = matrixSignature A + (ε : ℤ) := by
  rw [matrixSignature_def, matrixSignature_def, posInertia_eq_sigPos, negInertia_eq_sigNeg,
    posInertia_eq_sigPos, negInertia_eq_sigNeg, show (kirbyBlowUp A ε).map (Int.cast : ℤ → ℝ) =
      Matrix.fromBlocks (A.map Int.cast) 0 0 (Matrix.of fun (_ _ : Unit) ↦ (ε : ℝ)) by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp]
  have heq : (Matrix.fromBlocks (A.map (Int.cast : ℤ → ℝ)) 0 0
      (Matrix.of fun (_ _ : Unit) ↦ (ε : ℝ))).toQuadraticForm'.Equivalent
      ((A.map (Int.cast : ℤ → ℝ)).toQuadraticForm'.prod
        (Matrix.of fun (_ _ : Unit) ↦ (ε : ℝ)).toQuadraticForm') :=
    ⟨Matrix.isometryEquivFromBlocks _ _⟩
  rw [heq.sigPos_eq, heq.sigNeg_eq, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
    show (Matrix.of fun (_ _ : Unit) ↦ (ε : ℝ)) = Matrix.diagonal (fun _ : Unit ↦ (ε : ℝ)) by
      ext ⟨⟩ ⟨⟩; simp, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [show ((1 : ℤˣ) : ℝ) = 1 by simp, show {i : Unit | 0 < (1 : ℝ)} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ by norm_num, show {i : Unit | (1 : ℝ) < 0} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by norm_num at h,
      Set.ncard_univ, Set.ncard_empty, Nat.card_unique]; simp; ring
  · rw [show ((-1 : ℤˣ) : ℝ) = -1 by simp, show {i : Unit | 0 < (-1 : ℝ)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by norm_num at h,
      show {i : Unit | (-1 : ℝ) < 0} = Set.univ from Set.eq_univ_of_forall fun _ ↦ by norm_num,
      Set.ncard_univ, Set.ncard_empty, Nat.card_unique]; simp; ring

theorem kirby12Equiv_det_ne_zero_iff {X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}
    (hXY : Kirby12Equiv X Y) : X.2.1.det ≠ 0 ↔ Y.2.1.det ≠ 0 := by
  refine Relation.EqvGen.rec (fun _ _ h ↦ ?_) (fun _ ↦ Iff.rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2) hXY
  cases h with
  | blowUp m A hA ε =>
    rw [Matrix.det_reindex_self, kirbyBlowUp_det]; simp [mul_eq_zero, Units.ne_zero ε]
  | handleSlide m A hA i j hij s => rw [kirbyHandleSlide_det A hij s]
  | perm m A hA σ =>
    change A.det ≠ 0 ↔ (A.submatrix σ σ).det ≠ 0; rw [Matrix.det_submatrix_equiv_self]

private noncomputable def mkCokernelHom {n : Type u} [Fintype n] (A : Matrix n n ℤ) :
    (n → ℤ) →+ linkingCokernel A := (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom

private lemma quotLift_comp_mk_zero {n m : Type u} [Fintype n] [Fintype m]
    {A : Matrix n n ℤ} {B : Matrix m m ℤ} (f : (n → ℤ) →+ (m → ℤ))
    (hf : ∀ v, ∃ w, f (A *ᵥ v) = B *ᵥ w) (v : n → ℤ) :
    ((mkCokernelHom B).comp f) (A *ᵥ v) = 0 := by
  obtain ⟨w, hw⟩ := hf v; rw [AddMonoidHom.comp_apply]
  change Submodule.Quotient.mk (f (A *ᵥ v)) = 0; rw [hw, Submodule.Quotient.mk_eq_zero]
  exact ⟨w, rfl⟩

private noncomputable def linkingCokernelEquiv {n m : Type u} [Fintype n] [Fintype m]
    {A : Matrix n n ℤ} {B : Matrix m m ℤ} (f : (n → ℤ) →+ (m → ℤ)) (g : (m → ℤ) →+ (n → ℤ))
    (hf : ∀ v, ∃ w, f (A *ᵥ v) = B *ᵥ w) (hg : ∀ w, ∃ v, g (B *ᵥ w) = A *ᵥ v)
    (hl : ∀ x, ∃ v, g (f x) - x = A *ᵥ v) (hr : ∀ y, ∃ w, f (g y) - y = B *ᵥ w) :
    linkingCokernel A ≃+ linkingCokernel B :=
  let fwd := quotLiftAdd A ((mkCokernelHom B).comp f) (quotLift_comp_mk_zero f hf)
  let bwd := quotLiftAdd B ((mkCokernelHom A).comp g) (quotLift_comp_mk_zero g hg)
  { toFun := fwd, invFun := bwd,
    left_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on with | H x₀ =>
      obtain ⟨v, hv⟩ := hl x₀
      dsimp only [fwd, bwd]; rw [quotLiftAdd_mk, AddMonoidHom.comp_apply]
      change bwd (Submodule.Quotient.mk (f x₀)) = Submodule.Quotient.mk x₀
      rw [quotLiftAdd_mk, AddMonoidHom.comp_apply]
      change Submodule.Quotient.mk (g (f x₀)) = Submodule.Quotient.mk x₀
      rw [Submodule.Quotient.eq]; exact ⟨v, hv.symm⟩,
    right_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | H y₀ =>
      obtain ⟨w, hw⟩ := hr y₀
      dsimp only [fwd, bwd]; rw [quotLiftAdd_mk, AddMonoidHom.comp_apply]
      change fwd (Submodule.Quotient.mk (g y₀)) = Submodule.Quotient.mk y₀
      rw [quotLiftAdd_mk, AddMonoidHom.comp_apply]
      change Submodule.Quotient.mk (f (g y₀)) = Submodule.Quotient.mk y₀
      rw [Submodule.Quotient.eq]; exact ⟨w, hw.symm⟩,
    map_add' := fwd.map_add }

private theorem linkingCokernelEquiv_mk {n m : Type u} [Fintype n] [Fintype m]
    {A : Matrix n n ℤ} {B : Matrix m m ℤ} (f : (n → ℤ) →+ (m → ℤ)) (g : (m → ℤ) →+ (n → ℤ))
    (hf : ∀ v, ∃ w, f (A *ᵥ v) = B *ᵥ w) (hg : ∀ w, ∃ v, g (B *ᵥ w) = A *ᵥ v)
    (hl : ∀ x, ∃ v, g (f x) - x = A *ᵥ v) (hr : ∀ y, ∃ w, f (g y) - y = B *ᵥ w) (x : n → ℤ) :
    linkingCokernelEquiv f g hf hg hl hr (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) := by
  change quotLiftAdd A ((mkCokernelHom B).comp f) (quotLift_comp_mk_zero f hf)
    (Submodule.Quotient.mk x) = _
  rw [quotLiftAdd_mk]; rfl

theorem unimodularCongr_discriminantLinkingForm {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (P : Matrix n n ℤ)
    (hP : IsUnit P.det) : ∃ hSymm' : (P * A * Pᵀ).IsSymm, ∃ hdet' : (P * A * Pᵀ).det ≠ 0,
      ∃ e : linkingCokernel A ≃+ linkingCokernel (P * A * Pᵀ),
        ∀ x y, discriminantLinkingForm (P * A * Pᵀ) hSymm' hdet' (e x) (e y) =
            discriminantLinkingForm A hSymm hdet x y := by
  have hSymm' : (P * A * Pᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSymm.eq, Matrix.mul_assoc]
  have hdet' : (P * A * Pᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hdet) hP.ne_zero
  have hPinv := Matrix.mul_nonsing_inv P hP; have hPinv' := Matrix.nonsing_inv_mul P hP
  have hPTinv : Pᵀ * (Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Pᵀ (by simpa using hP)
  let f := P.mulVecLin.toAddMonoidHom; let g := P⁻¹.mulVecLin.toAddMonoidHom
  let e := linkingCokernelEquiv (A := A) (B := P * A * Pᵀ) f g
    (fun v ↦ ⟨(Pᵀ)⁻¹ *ᵥ v, by
      simp only [f, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, mulVec_mulVec]
      rw [Matrix.mul_assoc (P * A) Pᵀ (Pᵀ)⁻¹, hPTinv, Matrix.mul_one]⟩)
    (fun w ↦ ⟨Pᵀ *ᵥ w, by
      simp only [g, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, mulVec_mulVec]
      rw [← Matrix.mul_assoc P⁻¹ (P * A) Pᵀ, ← Matrix.mul_assoc P⁻¹ P A, hPinv', Matrix.one_mul]⟩)
    (fun x ↦ ⟨0, by simp [f, g, mulVec_mulVec, hPinv', one_mulVec]⟩)
    (fun y ↦ ⟨0, by simp [f, g, mulVec_mulVec, hPinv, one_mulVec]⟩)
  refine ⟨hSymm', hdet', e, fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x₀ =>
  induction y using Submodule.Quotient.induction_on with | H y₀ =>
  simp only [e, linkingCokernelEquiv_mk, f, LinearMap.toAddMonoidHom_coe, mulVecLin_apply,
    discriminantLinkingForm_mk]
  let PQ : Matrix n n ℚ := P.map Int.cast; let AQ : Matrix n n ℚ := A.map Int.cast
  have hPQ : IsUnit PQ.det := by rw [det_map_intCast]; exact hP.map (Int.castRingHom ℚ)
  have hPTQ : IsUnit PQᵀ.det := by simpa using hPQ
  have hAQ := isUnit_det_map_rat hdet
  have hinv : (PQ * AQ * PQᵀ)⁻¹ = (PQᵀ)⁻¹ * AQ⁻¹ * PQ⁻¹ := Matrix.inv_eq_right_inv <| by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc PQᵀ (PQᵀ)⁻¹, Matrix.mul_nonsing_inv _ hPTQ,
      Matrix.one_mul, ← Matrix.mul_assoc AQ AQ⁻¹, Matrix.mul_nonsing_inv _ hAQ, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hPQ]
  rw [show (P * A * Pᵀ).map (Int.cast : ℤ → ℚ) = PQ * AQ * PQᵀ by
      ext i j; simp [PQ, AQ, Matrix.mul_apply], hinv, int_cast_comp_mulVec, int_cast_comp_mulVec,
    mulVec_mulVec, Matrix.mul_assoc ((PQᵀ)⁻¹ * AQ⁻¹) PQ⁻¹ PQ, Matrix.nonsing_inv_mul _ hPQ,
    Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, ← Matrix.transpose_nonsing_inv,
    Matrix.vecMul_transpose, mulVec_mulVec, Matrix.nonsing_inv_mul _ hPQ, one_mulVec]

theorem kirbyBlowUp_discriminantLinkingForm {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (ε : ℤˣ) :
    ∃ hSymm' : (kirbyBlowUp A ε).IsSymm, ∃ hdet' : (kirbyBlowUp A ε).det ≠ 0,
      ∃ e : linkingCokernel A ≃+ linkingCokernel (kirbyBlowUp A ε),
        ∀ x y, discriminantLinkingForm (kirbyBlowUp A ε) hSymm' hdet' (e x) (e y) =
            discriminantLinkingForm A hSymm hdet x y := by
  have hSymm' := kirbyBlowUp_isSymm hSymm ε
  have hdet' : (kirbyBlowUp A ε).det ≠ 0 := by
    rw [kirbyBlowUp_det]; exact mul_ne_zero hdet (Units.ne_zero ε)
  let f : (n → ℤ) →+ (n ⊕ Unit → ℤ) := AddMonoidHom.mk ⟨fun x ↦ Sum.elim x 0,
    by ext (i | ⟨⟩) <;> rfl⟩ (fun _ _ ↦ by ext (i | ⟨⟩) <;> simp)
  let g : (n ⊕ Unit → ℤ) →+ (n → ℤ) := AddMonoidHom.mk ⟨fun z ↦ z ∘ Sum.inl, rfl⟩ fun _ _ ↦ rfl
  let e := linkingCokernelEquiv (A := A) (B := kirbyBlowUp A ε) f g
    (fun v ↦ ⟨Sum.elim v 0, by ext (i | ⟨⟩) <;> simp [f, kirbyBlowUp_def,
      Matrix.fromBlocks_mulVec]⟩)
    (fun w ↦ ⟨w ∘ Sum.inl, by ext i; simp [g, kirbyBlowUp_def, Matrix.fromBlocks_mulVec]⟩)
    (fun x ↦ ⟨0, by simp [f, g]⟩)
    (fun z ↦ ⟨Sum.elim 0 (fun u ↦ -((ε : ℤ) * z (Sum.inr u))), by
      ext (i | ⟨⟩)
      · simp [f, g, kirbyBlowUp_def, Matrix.fromBlocks_mulVec]
      · simp [f, g, kirbyBlowUp_def, Matrix.mulVec, dotProduct, ← mul_assoc]⟩)
  refine ⟨hSymm', hdet', e, fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x₀ =>
  induction y using Submodule.Quotient.induction_on with | H y₀ =>
  simp only [e, linkingCokernelEquiv_mk, discriminantLinkingForm_mk]
  change (((Int.cast ∘ Sum.elim x₀ 0 : n ⊕ Unit → ℚ) ⬝ᵥ (((kirbyBlowUp A ε).map Int.cast)⁻¹ *ᵥ
    (Int.cast ∘ Sum.elim y₀ 0 : n ⊕ Unit → ℚ)) : ℚ) : AddCircle (1 : ℚ)) = _
  let AQ : Matrix n n ℚ := A.map Int.cast; have hAQ : IsUnit AQ.det := isUnit_det_map_rat hdet
  have hεQ : Matrix.of (fun (_ _ : Unit) ↦ (ε : ℚ)) * Matrix.of (fun (_ _ : Unit) ↦ (ε : ℚ)) =
      1 := by
    ext ⟨⟩ ⟨⟩; have hsq : (ε : ℚ) * (ε : ℚ) = 1 := by exact_mod_cast int_unit_sq ε
    simp [Matrix.mul_apply, hsq]
  have hinv : ((kirbyBlowUp A ε).map (Int.cast : ℤ → ℚ))⁻¹ =
      Matrix.fromBlocks AQ⁻¹ 0 0 (Matrix.of fun (_ _ : Unit) ↦ (ε : ℚ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (kirbyBlowUp A ε).map (Int.cast : ℤ → ℚ) = Matrix.fromBlocks AQ 0 0
      (Matrix.of fun (_ _ : Unit) ↦ (ε : ℚ)) by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [AQ],
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.mul_nonsing_inv _ hAQ, hεQ, Matrix.fromBlocks_one]
  rw [hinv, Matrix.dotProduct_block,
    show ((Int.cast ∘ Sum.elim x₀ (0 : Unit → ℤ) : n ⊕ Unit → ℚ) ∘ Sum.inr) = 0 from rfl,
    show (Matrix.fromBlocks AQ⁻¹ (0 : Matrix n Unit ℚ) 0
        (Matrix.of fun (_ _ : Unit) ↦ (ε : ℚ)) *ᵥ
      (Int.cast ∘ Sum.elim y₀ (0 : Unit → ℤ) : n ⊕ Unit → ℚ)) ∘ Sum.inl =
      AQ⁻¹ *ᵥ (Int.cast ∘ y₀ : n → ℚ) by ext i; simp [Matrix.fromBlocks_mulVec, Function.comp_def],
    zero_dotProduct, add_zero]; rfl

private theorem reindex_discriminantLinkingForm {n m : Type u} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0)
    (eIdx : n ≃ m) : ∃ hSymm' : (A.reindex eIdx eIdx).IsSymm,
      ∃ hdet' : (A.reindex eIdx eIdx).det ≠ 0,
      ∃ e : linkingCokernel A ≃+ linkingCokernel (A.reindex eIdx eIdx),
        ∀ x y, discriminantLinkingForm (A.reindex eIdx eIdx) hSymm' hdet' (e x) (e y) =
            discriminantLinkingForm A hSymm hdet x y := by
  have hSymm' := hSymm.reindex eIdx
  have hdet' : (A.reindex eIdx eIdx).det ≠ 0 := by rw [Matrix.det_reindex_self]; exact hdet
  let f := (LinearEquiv.funCongrLeft ℤ ℤ eIdx.symm).toLinearMap.toAddMonoidHom
  let g := (LinearEquiv.funCongrLeft ℤ ℤ eIdx).toLinearMap.toAddMonoidHom
  let e := linkingCokernelEquiv (A := A) (B := A.reindex eIdx eIdx) f g
    (fun v ↦ ⟨v ∘ eIdx.symm, by ext i; simp [f, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Function.comp_def]⟩)
    (fun w ↦ ⟨w ∘ eIdx, by ext i; simp [g, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Function.comp_def]⟩)
    (fun x ↦ ⟨0, by ext i; simp [f, g]⟩) (fun y ↦ ⟨0, by ext i; simp [f, g]⟩)
  refine ⟨hSymm', hdet', e, fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x₀ =>
  induction y using Submodule.Quotient.induction_on with | H y₀ =>
  simp only [e, linkingCokernelEquiv_mk, discriminantLinkingForm_mk]
  change (((Int.cast ∘ (x₀ ∘ eIdx.symm) : m → ℚ) ⬝ᵥ (((A.reindex eIdx eIdx).map Int.cast)⁻¹ *ᵥ
    (Int.cast ∘ (y₀ ∘ eIdx.symm) : m → ℚ)) : ℚ) : AddCircle (1 : ℚ)) = _
  have hinv : ((A.map (Int.cast : ℤ → ℚ)).reindex eIdx eIdx)⁻¹ =
      (A.map (Int.cast : ℤ → ℚ))⁻¹.reindex eIdx eIdx := Matrix.inv_eq_right_inv <| by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ eIdx.symm _,
      Matrix.mul_nonsing_inv _ (isUnit_det_map_rat hdet)]; ext i j; simp [Matrix.one_apply]
  rw [show (A.reindex eIdx eIdx).map (Int.cast : ℤ → ℚ) = (A.map Int.cast).reindex eIdx eIdx by
      ext i j; simp [Matrix.reindex_apply], hinv, Matrix.reindex_apply,
    show (A.map (Int.cast : ℤ → ℚ))⁻¹.submatrix eIdx.symm eIdx.symm *ᵥ
        (Int.cast ∘ (y₀ ∘ eIdx.symm) : m → ℚ) =
      ((A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ y₀ : n → ℚ)) ∘ eIdx.symm by
        ext i; simp [Matrix.submatrix_mulVec_equiv, Function.comp_def]]
  exact congrArg (fun q : ℚ ↦ (q : AddCircle (1 : ℚ))) (eIdx.symm.sum_comp fun i ↦ (x₀ i : ℚ) *
    ((A.map Int.cast : Matrix n n ℚ)⁻¹ *ᵥ (Int.cast ∘ y₀)) i)

theorem kirby12Equiv_discriminantLinkingForm
    {X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}} (hXY : Kirby12Equiv X Y)
    (hX : X.2.1.det ≠ 0) : ∃ hY : Y.2.1.det ≠ 0,
      ∃ e : linkingCokernel X.2.1 ≃+ linkingCokernel Y.2.1,
        ∀ x y, discriminantLinkingForm Y.2.1 Y.2.2 hY (e x) (e y) =
            discriminantLinkingForm X.2.1 X.2.2 hX x y := by
  have hY : Y.2.1.det ≠ 0 := (kirby12Equiv_det_ne_zero_iff hXY).mp hX
  suffices h : ∀ {U V : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}}, Kirby12Equiv U V →
      ∀ hU : U.2.1.det ≠ 0, ∀ hV : V.2.1.det ≠ 0,
        ∃ e : linkingCokernel U.2.1 ≃+ linkingCokernel V.2.1, ∀ x y,
          discriminantLinkingForm V.2.1 V.2.2 hV (e x) (e y) =
            discriminantLinkingForm U.2.1 U.2.2 hU x y from ⟨hY, h hXY hX hY⟩
  intro U V hUV; refine Relation.EqvGen.rec (fun A B hstep hA hB ↦ ?_)
    (fun A _ _ ↦ ⟨AddEquiv.refl _, fun _ _ ↦ rfl⟩) (fun A B _ ih hB hA ↦ by
      obtain ⟨e, he⟩ := ih hA hB
      exact ⟨e.symm, fun x y ↦ by simpa using (he (e.symm x) (e.symm y)).symm⟩)
    (fun A B C hAB _ ihAB ihBC hA hC ↦ by
      have hB : B.2.1.det ≠ 0 := (kirby12Equiv_det_ne_zero_iff hAB).mp hA
      obtain ⟨e₁, he₁⟩ := ihAB hA hB; obtain ⟨e₂, he₂⟩ := ihBC hB hC
      exact ⟨e₁.trans e₂, fun x y ↦ by simp [he₂, he₁]⟩) hUV
  cases hstep with
  | blowUp m A hAs ε =>
    obtain ⟨_, _, e₁, he₁⟩ := kirbyBlowUp_discriminantLinkingForm A hAs hA ε
    obtain ⟨_, _, e₂, he₂⟩ := reindex_discriminantLinkingForm (kirbyBlowUp A ε)
      (kirbyBlowUp_isSymm hAs ε) (by rw [kirbyBlowUp_det]; exact mul_ne_zero hA (Units.ne_zero ε))
      (finSuccEquiv m)
    exact ⟨e₁.trans e₂, fun x y ↦ (he₂ (e₁ x) (e₁ y)).trans (he₁ x y)⟩
  | handleSlide m A hAs i j hij s =>
    obtain ⟨_, _, e, he⟩ := unimodularCongr_discriminantLinkingForm A hAs hA
      (handleSlideMatrix i j s) (isUnit_det_handleSlideMatrix hij s); exact ⟨e, he⟩
  | perm m A hAs σ =>
    obtain ⟨_, _, e, he⟩ := reindex_discriminantLinkingForm A hAs hA σ.symm; exact ⟨e, he⟩

/-- **Invariance of the discriminant linking form and signature under Kirby calculus**. -/
theorem linkingMatrix_discriminantPairing_inv {n : Type u} [Fintype n] [DecidableEq n] :
    (∀ {X Y : Σ m : ℕ, {A : Matrix (Fin m) (Fin m) ℤ // A.IsSymm}},
      Kirby12Equiv X Y → ∀ hX : X.2.1.det ≠ 0, ∃ hY : Y.2.1.det ≠ 0,
        ∃ e : linkingCokernel X.2.1 ≃+ linkingCokernel Y.2.1, ∀ x y,
          discriminantLinkingForm Y.2.1 Y.2.2 hY (e x) (e y) =
            discriminantLinkingForm X.2.1 X.2.2 hX x y) ∧
    (∀ (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (P : Matrix n n ℤ),
      IsUnit P.det → ∃ hSymm' : (P * A * Pᵀ).IsSymm, ∃ hdet' : (P * A * Pᵀ).det ≠ 0,
        (∃ e : linkingCokernel A ≃+ linkingCokernel (P * A * Pᵀ), ∀ x y,
          discriminantLinkingForm (P * A * Pᵀ) hSymm' hdet' (e x) (e y) =
            discriminantLinkingForm A hSymm hdet x y) ∧
        matrixSignature (P * A * Pᵀ) = matrixSignature A) ∧
    (∀ (A : Matrix n n ℤ) (hSymm : A.IsSymm) (hdet : A.det ≠ 0) (ε : ℤˣ),
      ∃ hSymm' : (kirbyBlowUp A ε).IsSymm, ∃ hdet' : (kirbyBlowUp A ε).det ≠ 0,
        (∃ e : linkingCokernel A ≃+ linkingCokernel (kirbyBlowUp A ε), ∀ x y,
          discriminantLinkingForm (kirbyBlowUp A ε) hSymm' hdet' (e x) (e y) =
            discriminantLinkingForm A hSymm hdet x y) ∧
        matrixSignature (kirbyBlowUp A ε) = matrixSignature A + (ε : ℤ)) := by
  refine ⟨fun hXY hX ↦ kirby12Equiv_discriminantLinkingForm hXY hX, ?_, ?_⟩
  · intro A hSymm hdet P hP
    obtain ⟨hSymm', hdet', e, he⟩ := unimodularCongr_discriminantLinkingForm A hSymm hdet P hP
    exact ⟨hSymm', hdet', ⟨e, he⟩, matrixSignature_congr hP A⟩
  · intro A hSymm hdet ε
    obtain ⟨hSymm', hdet', e, he⟩ := kirbyBlowUp_discriminantLinkingForm A hSymm hdet ε
    exact ⟨hSymm', hdet', ⟨e, he⟩, matrixSignature_kirbyBlowUp A ε⟩

end DiscriminantAndSignature

section CharacteristicSublinksAndSpin

/-- Mod-2 reduction of an integral linking matrix. -/
def modTwoMatrix {n : Type u} (A : Matrix n n ℤ) : Matrix n n (ZMod 2) :=
  A.map (Int.cast : ℤ → ZMod 2)

theorem modTwoMatrix_def {n : Type u} (A : Matrix n n ℤ) :
    modTwoMatrix A = A.map (Int.cast : ℤ → ZMod 2) := by rw [modTwoMatrix]

@[simp] theorem modTwoMatrix_apply {n : Type u} (A : Matrix n n ℤ) (i j : n) :
    modTwoMatrix A i j = (A i j : ZMod 2) := by rw [modTwoMatrix_def]; rfl

theorem modTwoMatrix_isSymm {n : Type u} {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (modTwoMatrix A).IsSymm := by rw [modTwoMatrix_def]; exact hA.map (Int.cast : ℤ → ZMod 2)

/-- Characteristic sublinks of `A` mod 2: `{x | modTwoMatrix A *ᵥ x = diag(A) mod 2}`. -/
def characteristicSublinks {n : Type u} [Fintype n] (A : Matrix n n ℤ) : Set (n → ZMod 2) :=
  {x : n → ZMod 2 | modTwoMatrix A *ᵥ x = fun i ↦ (A i i : ZMod 2)}

theorem characteristicSublinks_def {n : Type u} [Fintype n] (A : Matrix n n ℤ) :
    characteristicSublinks A = {x : n → ZMod 2 | modTwoMatrix A *ᵥ x = fun i ↦ (A i i : ZMod 2)} :=
  by rw [characteristicSublinks]

@[simp] theorem mem_characteristicSublinks_iff {n : Type u} [Fintype n] (A : Matrix n n ℤ)
    (x : n → ZMod 2) : x ∈ characteristicSublinks A ↔
      modTwoMatrix A *ᵥ x = fun i ↦ (A i i : ZMod 2) := by rw [characteristicSublinks_def]; rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

/-- **Quadratic Wu identity mod 2**: `x ⬝ᵥ (modTwoMatrix A *ᵥ x) = x ⬝ᵥ diag(A mod 2)`. -/
theorem wu_quadratic_modTwo {n : Type u} [Fintype n] {A : Matrix n n ℤ} (hSymm : A.IsSymm)
    (x : n → ZMod 2) : x ⬝ᵥ (modTwoMatrix A *ᵥ x) = x ⬝ᵥ (fun i ↦ (A i i : ZMod 2)) := by
  classical
  let e := Fintype.equivFin n
  let g : Fin (Fintype.card n) → Fin (Fintype.card n) → ZMod 2 :=
    fun i j ↦ modTwoMatrix A (e.symm i) (e.symm j) * (x (e.symm i) * x (e.symm j))
  have hg : ∀ i j, g i j = g j i := fun i j ↦ by
    dsimp [g]; rw [(modTwoMatrix_isSymm hSymm).apply (e.symm i) (e.symm j), mul_comm (x _) (x _)]
  have hsplit : ∀ i j, g i j = (if i = j then g i j else 0) +
      ((if i < j then g i j else 0) + (if j < i then g i j else 0)) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hul : (∑ i, ∑ j, if j < i then g i j else 0) = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, hg]
  have hdiag : (∑ i, ∑ j, if i = j then g i j else 0) =
      ∑ i, x (e.symm i) * (A (e.symm i) (e.symm i) : ZMod 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, g, modTwoMatrix_apply]; rw [mul_comm, zmod2_mul_self]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [show x ⬝ᵥ (modTwoMatrix A *ᵥ x) = ∑ i, ∑ j, g i j by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [g]; ring,
    show x ⬝ᵥ (fun i ↦ (A i i : ZMod 2)) =
      ∑ i, x (e.symm i) * (A (e.symm i) (e.symm i) : ZMod 2) by
      simpa [dotProduct] using (e.symm.sum_comp fun k ↦ x k * (A k k : ZMod 2)).symm]
  calc ∑ i, ∑ j, g i j
      = (∑ i, ∑ j, if i = j then g i j else 0) +
          ((∑ i, ∑ j, if i < j then g i j else 0) +
            (∑ i, ∑ j, if j < i then g i j else 0)) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = ∑ i, x (e.symm i) * (A (e.symm i) (e.symm i) : ZMod 2) := by
          rw [hul, zmod2_add_self, add_zero, hdiag]

/-- For every symmetric integral matrix `A`, `characteristicSublinks A` is nonempty. -/
theorem characteristicSublinks_nonempty {n : Type u} [Fintype n] {A : Matrix n n ℤ}
    (hSymm : A.IsSymm) : (characteristicSublinks A).Nonempty := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M := modTwoMatrix A; have hM : Mᵀ = M := (modTwoMatrix_isSymm hSymm).eq
  let B : LinearMap.BilinForm (ZMod 2) (n → ZMod 2) := Matrix.toBilin' (1 : Matrix n n (ZMod 2))
  have hB_nd : B.Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).mpr (Matrix.nondegenerate_iff_det_ne_zero.mpr (by simp))
  have hB_rf : B.IsRefl := fun u v h ↦ by
    rw [Matrix.toBilin'_apply', one_mulVec] at h
    rwa [Matrix.toBilin'_apply', one_mulVec, dotProduct_comm]
  have hBw : ∀ w x, B (M *ᵥ w) x = w ⬝ᵥ (M *ᵥ x) := fun w x ↦ by
    rw [Matrix.toBilin'_apply', one_mulVec, dotProduct_comm (M *ᵥ w) x, dotProduct_mulVec,
      (congrArg (x ᵥ* ·) hM.symm).trans (vecMul_transpose M x), dotProduct_comm]
  have hker : LinearMap.ker M.mulVecLin = B.orthogonal (LinearMap.range M.mulVecLin) := by
    ext x; rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hx y ⟨w, hw⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [mulVecLin_apply] at hx; subst hw; rw [mulVecLin_apply, hBw, hx, dotProduct_zero]
    · ext i; have hw := h (M.mulVecLin (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      rw [mulVecLin_apply, hBw, single_dotProduct, one_mul] at hw; exact hw
  have horth := LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_rf (LinearMap.range M.mulVecLin)
  rw [← hker] at horth
  have hd : (fun i ↦ (A i i : ZMod 2)) ∈ B.orthogonal (LinearMap.ker M.mulVecLin) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro x hx; rw [LinearMap.mem_ker, mulVecLin_apply]
      at hx; rw [Matrix.toBilin'_apply', one_mulVec, ← wu_quadratic_modTwo hSymm x, hx,
        dotProduct_zero]
  rw [horth] at hd; obtain ⟨x, hx⟩ := hd; exact ⟨x, (mem_characteristicSublinks_iff A x).mpr hx⟩

/-- Equivalence between `characteristicSublinks A` and
`LinearMap.ker (modTwoMatrix A).mulVecLin`. -/
noncomputable def characteristicSublinksEquivKer {n : Type u} [Fintype n]
    {A : Matrix n n ℤ} (hSymm : A.IsSymm) :
    characteristicSublinks A ≃ LinearMap.ker (modTwoMatrix A).mulVecLin :=
  let x₀ := (characteristicSublinks_nonempty hSymm).some
  have hx₀ := (characteristicSublinks_nonempty hSymm).some_mem
  { toFun := fun x ↦ ⟨x.1 - x₀, by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
        (mem_characteristicSublinks_iff A x.1).mp x.2,
        (mem_characteristicSublinks_iff A x₀).mp hx₀, sub_self]⟩
    invFun := fun v ↦ ⟨x₀ + v.1, by
      have hv : modTwoMatrix A *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
      rw [mem_characteristicSublinks_iff, mulVec_add,
        (mem_characteristicSublinks_iff A x₀).mp hx₀, hv, add_zero]⟩
    left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }

/-- `characteristicSublinks A` is an `AddTorsor` over `LinearMap.ker (modTwoMatrix A).mulVecLin`. -/
theorem characteristicSublinks_isAffineTorsor {n : Type u} [Fintype n] {A : Matrix n n ℤ}
    (hSymm : A.IsSymm) : Nonempty (AddTorsor (LinearMap.ker (modTwoMatrix A).mulVecLin)
      (characteristicSublinks A)) := by
  have : Nonempty (characteristicSublinks A) :=
    ⟨⟨_, (characteristicSublinks_nonempty hSymm).some_mem⟩⟩
  refine ⟨{
    vadd := fun v x ↦ ⟨v.1 + x.1, by
      have hv : modTwoMatrix A *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
      rw [mem_characteristicSublinks_iff, mulVec_add, hv,
        (mem_characteristicSublinks_iff A x.1).mp x.2, zero_add]⟩
    zero_vadd := fun _ ↦ Subtype.ext (zero_add _), add_vadd :=
      fun _ _ _ ↦ Subtype.ext (add_assoc _ _ _)
    vsub := fun x y ↦ ⟨x.1 - y.1, by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
        (mem_characteristicSublinks_iff A x.1).mp x.2,
        (mem_characteristicSublinks_iff A y.1).mp y.2, sub_self]⟩
    vsub_vadd' := fun _ _ ↦ Subtype.ext (sub_add_cancel _ _)
    vadd_vsub' := fun _ _ ↦ Subtype.ext (add_sub_cancel_right _ _) }⟩

theorem natCard_ker_eq_natCard_cokernel_modTwo {n : Type u} [Fintype n] (A : Matrix n n ℤ) :
    Nat.card (LinearMap.ker (modTwoMatrix A).mulVecLin) =
      Nat.card ((n → ZMod 2) ⧸ LinearMap.range (modTwoMatrix A).mulVecLin) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (modTwoMatrix A).mulVecLin
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (modTwoMatrix A).mulVecLin)
  have hfin : Module.finrank (ZMod 2) (LinearMap.ker (modTwoMatrix A).mulVecLin) =
      Module.finrank (ZMod 2) ((n → ZMod 2) ⧸ LinearMap.range (modTwoMatrix A).mulVecLin) := by
    omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (modTwoMatrix A).mulVecLin),
    Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := (n → ZMod 2) ⧸ LinearMap.range (modTwoMatrix A).mulVecLin), hfin]

theorem natCard_characteristicSublinks {n : Type u} [Fintype n] {A : Matrix n n ℤ}
    (hSymm : A.IsSymm) : Nat.card (characteristicSublinks A) =
      Nat.card ((n → ZMod 2) ⧸ LinearMap.range (modTwoMatrix A).mulVecLin) := by
  rw [Nat.card_congr (characteristicSublinksEquivKer hSymm), natCard_ker_eq_natCard_cokernel_modTwo]

/-- **Spin structures and characteristic sublinks for even framings**. -/
theorem evenFraming_spinStructure_count_h1Mod2 {n : Type u} [Fintype n] {A : Matrix n n ℤ}
    (hSymm : A.IsSymm) (hEven : ∀ i : n, Even (A i i)) :
    characteristicSublinks A = {x : n → ZMod 2 | modTwoMatrix A *ᵥ x = 0} ∧
      (0 : n → ZMod 2) ∈ characteristicSublinks A ∧
      Nat.card (characteristicSublinks A) =
        Nat.card ((n → ZMod 2) ⧸ LinearMap.range (modTwoMatrix A).mulVecLin) ∧
      Nat.card (characteristicSublinks A) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (modTwoMatrix A).mulVecLin) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiag : (fun i : n ↦ (A i i : ZMod 2)) = 0 := by
    ext i; exact ZMod.intCast_eq_zero_iff_even.mpr (hEven i)
  refine ⟨?_, ?_, natCard_characteristicSublinks hSymm, ?_⟩
  · rw [characteristicSublinks_def]; ext x; simp only [Set.mem_ofPred_eq, hdiag]
  · rw [mem_characteristicSublinks_iff, hdiag, mulVec_zero]
  · rw [Nat.card_congr (characteristicSublinksEquivKer hSymm),
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end CharacteristicSublinksAndSpin

section NonVacuityWitnesses
private theorem oneByOne_isSymm (a : ℤ) : (!![a] : Matrix (Fin 1) (Fin 1) ℤ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i; fin_cases j; rfl

private lemma fin2_isSymm (a b c : ℤ) : (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℤ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma fin3_isSymm (a b c d e f : ℤ) :
    (!![a, b, c; b, d, e; c, e, f] : Matrix (Fin 3) (Fin 3) ℤ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma kirby12_blowUp_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hB : B.IsSymm) (ε : ℤˣ)
    (heq : Matrix.reindex (finSuccEquiv m) (finSuccEquiv m) (kirbyBlowUp A ε) = B) :
    Kirby12Equiv ⟨m, ⟨A, hA⟩⟩ ⟨m + 1, ⟨B, hB⟩⟩ := by simpa [heq] using kirby12Equiv_blowUp m A hA ε

private lemma kirby12_slide_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm)
    (hB : B.IsSymm) (i j : Fin m) (hij : i ≠ j) (s : ℤ) (heq : kirbyHandleSlide A i j s = B) :
    Kirby12Equiv ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨B, hB⟩⟩ := by
  simpa [heq] using kirby12Equiv_handleSlide m A hA i j hij s

private lemma kirby12_perm_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm)
    (hB : B.IsSymm) (σ : Equiv.Perm (Fin m)) (heq : A.submatrix σ σ = B) :
    Kirby12Equiv ⟨m, ⟨A, hA⟩⟩ ⟨m, ⟨B, hB⟩⟩ := by simpa [heq] using kirby12Equiv_perm m A hA σ

/-- Non-vacuity witness 1: the `1×1` matrix `(1)` (`S³`). -/
theorem witnessS3OneByOne :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    ∃ hSymm : A.IsSymm, A.det = 1 ∧ posInertia A = 1 ∧ negInertia A = 0 ∧
      matrixSignature A = 1 ∧ Nat.card (linkingCokernel A) = 1 ∧
      Nat.card (characteristicSublinks A) = 1 ∧
      Kirby12Equiv ⟨0, ⟨!![], Matrix.IsSymm.ext fun i _ ↦ Fin.elim0 i⟩⟩ ⟨1, ⟨A, hSymm⟩⟩ := by
  intro A; have hSymm := oneByOne_isSymm 1
  let M0 : Matrix (Fin 0) (Fin 0) ℤ := !![]
  have hM0 : M0.IsSymm := Matrix.IsSymm.ext fun i _ ↦ Fin.elim0 i
  have hmap : A.map (Int.cast : ℤ → ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hpos : posInertia A = 1 := by
    rw [posInertia_eq_sigPos, hmap, Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigPos_weightedSumSquares]; simp [Set.ncard_eq_toFinset_card']
  have hneg : negInertia A = 0 := by
    rw [negInertia_eq_sigNeg, hmap, Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigNeg_weightedSumSquares]; simp [Set.ncard_eq_toFinset_card']
  have hA0 : Matrix.reindex (finSuccEquiv 0) (finSuccEquiv 0) (kirbyBlowUp M0 1) = A := by
    ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨hSymm, by simp [A], hpos, hneg, by rw [matrixSignature_def, hpos, hneg]; norm_num,
    ?_, ?_, kirby12_blowUp_eq hM0 hSymm 1 hA0⟩
  · have : Subsingleton (linkingCokernel A) := ⟨fun x y ↦ by
      induction x using Submodule.Quotient.induction_on with | H x₀ =>
      induction y using Submodule.Quotient.induction_on with | H y₀ =>
      rw [Submodule.Quotient.eq]
      exact ⟨x₀ - y₀, by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]⟩⟩
    exact Nat.card_unique
  · rw [show characteristicSublinks A = {fun _ ↦ 1} by
      ext x; rw [mem_characteristicSublinks_iff, Set.mem_singleton_iff, funext_iff, funext_iff]
      simp [A, Matrix.mulVec, dotProduct, Fin.forall_fin_one]]
    simp

/-- Non-vacuity witness 2: the `1×1` matrix `(0)` (`S¹ × S²`). -/
theorem witnessS1S2Zero :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![0]
    A.IsSymm ∧ A.det = 0 ∧ matrixSignature A = 0 ∧ (∀ i, Even (A i i)) ∧
      Nat.card (characteristicSublinks A) = 2 := by
  intro A; have hSymm := oneByOne_isSymm 0
  have hEven : ∀ i : Fin 1, Even (A i i) := fun i ↦ by fin_cases i; exact Even.zero
  refine ⟨hSymm, by simp [A], ?_, hEven, ?_⟩
  · have hmap : A.map (Int.cast : ℤ → ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A]
    rw [matrixSignature_def, posInertia_eq_sigPos, negInertia_eq_sigNeg, hmap,
      Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
      QuadraticForm.sigNeg_weightedSumSquares]; simp [Set.ncard_eq_toFinset_card']
  · have hker : LinearMap.ker (modTwoMatrix A).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i; simp [A, Matrix.mulVec]
    rw [(evenFraming_spinStructure_count_h1Mod2 hSymm hEven).2.2.2, hker, finrank_top,
      Module.finrank_pi, Fintype.card_fin]; norm_num

/-- Non-vacuity witness 3: the `1×1` matrix `(p)` (`p ≠ 0`, `L(p, 1)`). -/
theorem witnessLensSpaceP (p : ℤ) (hp : p ≠ 0) :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![p]
    ∃ hSymm : A.IsSymm, ∃ hdet : A.det ≠ 0,
      matrixSignature A = (if 0 < p then 1 else -1) ∧ Nat.card (linkingCokernel A) = p.natAbs ∧
      discriminantLinkingForm A hSymm hdet
        (Submodule.Quotient.mk (fun _ ↦ 1)) (Submodule.Quotient.mk (fun _ ↦ 1)) =
        (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) := by
  intro A; have hSymm := oneByOne_isSymm p; have hdet : A.det ≠ 0 := by simpa [A] using hp
  refine ⟨hSymm, hdet, ?_, ?_, ?_⟩
  · rw [matrixSignature_def, posInertia_eq_sigPos, negInertia_eq_sigNeg,
      show A.map (Int.cast : ℤ → ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (p : ℝ)) by
        ext i j; fin_cases i; fin_cases j; simp [A], Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
    by_cases hp0 : 0 < p
    · have hgt : (0 : ℝ) < p := Int.cast_pos.mpr hp0
      rw [show {i : Fin 1 | 0 < (p : ℝ)} = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ hgt,
        Set.ncard_univ, Nat.card_fin, show {i : Fin 1 | (p : ℝ) < 0} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hgt.asymm h, Set.ncard_empty,
        ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]; norm_num
    · have hlt : (p : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hp0) hp)
      rw [show {i : Fin 1 | 0 < (p : ℝ)} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦
          hlt.asymm h, Set.ncard_empty, show {i : Fin 1 | (p : ℝ) < 0} = Set.univ from
          Set.eq_univ_iff_forall.mpr fun _ ↦ hlt, Set.ncard_univ, Nat.card_fin,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp0]; norm_num
  · have : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp⟩
    let evalZero : (Fin 1 → ℤ) →+ ZMod p.natAbs :=
      AddMonoidHom.mk ⟨fun x ↦ ((x 0 : ℤ) : ZMod p.natAbs), by simp⟩ (fun _ _ ↦ by simp)
    let fwd := quotLiftAdd A evalZero fun v ↦ by
      have hp0 : ((p : ℤ) : ZMod p.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd p p.natAbs).mpr (Int.natAbs_dvd.mpr dvd_rfl)
      simp [evalZero, show (A *ᵥ v) 0 = p * v 0 by simp [A, Matrix.mulVec, dotProduct], hp0]
    let const1 : ℤ →+ (Fin 1 → ℤ) := AddMonoidHom.mk ⟨fun k _ ↦ k, rfl⟩ fun _ _ ↦ rfl
    let bwd := ZMod.lift p.natAbs ⟨(mkCokernelHom A).comp const1, by
      change Submodule.Quotient.mk (fun _ : Fin 1 ↦ (p.natAbs : ℤ)) = 0
      rw [Submodule.Quotient.mk_eq_zero]; refine ⟨fun _ ↦ if 0 ≤ p then 1 else -1, ?_⟩
      ext i; fin_cases i; simp only [A]; split_ifs with hp0
      · simp [Int.natAbs_of_nonneg hp0]
      · simp [Int.ofNat_natAbs_of_nonpos (not_le.mp hp0).le]⟩
    let eqv : linkingCokernel A ≃+ ZMod p.natAbs :=
      { toFun := fwd, invFun := bwd,
        left_inv := fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | H x₀ =>
          simp only [fwd, bwd, quotLiftAdd_mk, evalZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [ZMod.lift_coe, show ((mkCokernelHom A).comp const1) (x₀ 0) =
              Submodule.Quotient.mk (fun _ : Fin 1 ↦ x₀ 0) from rfl,
            show (fun _ : Fin 1 ↦ x₀ 0) = x₀ by ext i; fin_cases i; rfl],
        right_inv := fun z ↦ by
          obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
          rw [show bwd (k : ZMod p.natAbs) = Submodule.Quotient.mk (fun _ : Fin 1 ↦ k) from
            ZMod.lift_coe _ _ k]; dsimp only [fwd]; rw [quotLiftAdd_mk]; simp [evalZero],
        map_add' := fwd.map_add }
    rw [Nat.card_congr eqv.toEquiv, Nat.card_zmod]
  · rw [discriminantLinkingForm_mk,
      show (A.map (Int.cast : ℤ → ℚ))⁻¹ = !![(1 / (p : ℚ))] from Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Int.cast_ne_zero.mpr hp]]
    simp [dotProduct]

/-- Non-vacuity witness 4: the `2×2` Hopf link matrix `!![0, 1; 1, 0]`. -/
theorem witnessHopfLink :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    ∃ hSymm : A.IsSymm, A.det = -1 ∧ (∀ i, Even (A i i)) ∧
      posInertia A = 1 ∧ negInertia A = 1 ∧ matrixSignature A = 0 ∧
      characteristicSublinks A = {0} ∧ Nat.card (characteristicSublinks A) = 1 ∧
      Module.finrank (ZMod 2) (LinearMap.ker (modTwoMatrix A).mulVecLin) = 0 ∧
      Kirby12Equiv ⟨0, ⟨!![], Matrix.IsSymm.ext fun i _ ↦ Fin.elim0 i⟩⟩ ⟨2, ⟨A, hSymm⟩⟩ := by
  intro A; have hSymm := fin2_isSymm 0 1 0
  have hEven : ∀ i : Fin 2, Even (A i i) := fun i ↦ by fin_cases i <;> exact Even.zero
  have hPR : IsUnit (!![(1 : ℝ), 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hcr : (!![(1 : ℝ), 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) * (A.map (Int.cast : ℤ → ℝ)) *
      (!![(1 : ℝ), 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = Matrix.diagonal ![2, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have hpos : posInertia A = 1 := by rw [posInertia_eq_sigPos, ← QuadraticMap.Equivalent.sigPos_eq
    ⟨Matrix.isometryEquivCongr hPR (A.map Int.cast)⟩, hcr, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, show ({i : Fin 2 | 0 < (![(2 : ℝ), -2] :
      Fin 2 → ℝ) i} : Set (Fin 2)) = {0} by ext i; fin_cases i <;> norm_num]; simp
  have hneg : negInertia A = 1 := by rw [negInertia_eq_sigNeg, ← QuadraticMap.Equivalent.sigNeg_eq
    ⟨Matrix.isometryEquivCongr hPR (A.map Int.cast)⟩, hcr, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares, show ({i : Fin 2 | (![(2 : ℝ), -2] :
      Fin 2 → ℝ) i < 0} : Set (Fin 2)) = {1} by ext i; fin_cases i <;> norm_num]; simp
  have hchar : characteristicSublinks A = {0} := by
    ext x; rw [mem_characteristicSublinks_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; ext i; fin_cases i <;> simp [A, Matrix.mulVec]⟩
    ext i; have h0 := congrFun hx 0; have h1 := congrFun hx 1
    simp only [modTwoMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] at h0 h1
    fin_cases i; exacts [by simpa using h1, by simpa using h0]
  have hcard : Nat.card (characteristicSublinks A) = 1 := by rw [hchar]; simp
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (modTwoMatrix A).mulVecLin) = 0 := by
    have hpow := (evenFraming_spinStructure_count_h1Mod2 hSymm hEven).2.2.2
    rw [hcard] at hpow; by_contra hne; have h2 := Nat.le_self_pow hne 2; linarith
  refine ⟨hSymm, by simp [A, Matrix.det_fin_two], hEven, hpos, hneg,
    by rw [matrixSignature_def, hpos, hneg]; norm_num, hchar, hcard, hker, ?_⟩
  let M0 : Matrix (Fin 0) (Fin 0) ℤ := !![]
  let M4 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; -1, 0]
  let cyc : Equiv.Perm (Fin 3) :=
    ⟨![2, 0, 1], ![1, 2, 0], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  have hk2 {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) (hC : C.IsSymm)
      (i j : Fin n) (hij : i ≠ j) (s : ℤ) (heq : kirbyHandleSlide B i j s = C) :=
    kirby12_slide_eq hB hC i j hij s heq
  have hM0 : M0.IsSymm := Matrix.IsSymm.ext fun i _ ↦ Fin.elim0 i
  have s01 := kirby12_blowUp_eq hM0 (oneByOne_isSymm 1) 1
    (by ext i j; fin_cases i; fin_cases j; rfl)
  have s12 := kirby12_blowUp_eq (oneByOne_isSymm 1) (fin2_isSymm 1 0 (-1)) (-1)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have s23 := kirby12_perm_eq (fin2_isSymm 1 0 (-1)) (fin2_isSymm (-1) 0 1) (Equiv.swap 0 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have s34 := hk2 (fin2_isSymm (-1) 0 1) (fin2_isSymm (-1) (-1) 0) 1 0 (by decide) 1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [kirbyHandleSlide_def,
      handleSlideMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two])
  have s5a5 := kirby12_perm_eq ((kirbyBlowUp_isSymm (fin2_isSymm (-1) (-1) 0) 1).reindex
      (finSuccEquiv 2)) (fin3_isSymm 1 0 0 (-1) (-1) 0) cyc
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have s56 := hk2 (fin3_isSymm 1 0 0 (-1) (-1) 0) (fin3_isSymm 1 0 1 (-1) (-1) 1) 2 0 (by decide) 1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [kirbyHandleSlide_def,
      handleSlideMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three])
  have s67 := hk2 (fin3_isSymm 1 0 1 (-1) (-1) 1) (fin3_isSymm 1 1 1 0 0 1) 1 0 (by decide) 1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [kirbyHandleSlide_def,
      handleSlideMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three])
  have s78 := hk2 (fin3_isSymm 1 1 1 0 0 1) ((kirbyBlowUp_isSymm hSymm 1).reindex
      (finSuccEquiv 2)) 0 2 (by decide) (-1) (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [kirbyHandleSlide_def, handleSlideMatrix_apply, Matrix.mul_apply,
          Fin.sum_univ_three] <;> rfl)
  exact kirby12Equiv_trans s01 <| kirby12Equiv_trans s12 <| kirby12Equiv_trans s23 <|
    kirby12Equiv_trans s34 <| kirby12Equiv_trans (kirby12Equiv_blowUp 2 M4
      (fin2_isSymm (-1) (-1) 0) 1) <| kirby12Equiv_trans s5a5 <| kirby12Equiv_trans s56 <|
    kirby12Equiv_trans s67 <| kirby12Equiv_trans s78 <|
    kirby12Equiv_symm (kirby12Equiv_blowUp 2 A hSymm 1)
end NonVacuityWitnesses
end LowDimTopology.FennVerlindeLens
