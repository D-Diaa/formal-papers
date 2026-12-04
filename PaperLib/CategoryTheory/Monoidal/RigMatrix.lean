/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Monoidal.DualCategory
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker

/-!
# Monoidal Categories of Matrices over a Commutative Rig

This module constructs the monoidal category with sums `CategoryTheory.RigMat S` (`Mat_S`) of
finite-dimensional matrices over an arbitrary commutative rig (`CommSemiring S`) under standard
Lean axioms:

1. **Category, `SumCategory`, and Hadamard structure**: objects of `RigMat S` are natural numbers
   `⟨m⟩`, morphisms `⟨m⟩ ⟶ ⟨n⟩` wrap `n × m` matrices `Matrix (Fin n) (Fin m) S` with diagrammatic
   composition `f ≫ g = ⟨g.mat * f.mat⟩`, entrywise addition (`SumCategory`), and entrywise
   Hadamard product `RigMat.hadamard` with unit `RigMat.allOnes`.
2. **Kronecker monoidal structure and base change**: `⟨m⟩ ⊗ ⟨n⟩ = ⟨m * n⟩` with unit `⟨1⟩` and
   reindexed Kronecker product `(f ⊗ₘ g).mat = PaperLib.Matrix.kroneckerReindex f.mat g.mat` equips
   `RigMat S` with `MonoidalCategory` and `MonoidalSumCategory` instances satisfying the Hadamard
   interchange law, and every rig homomorphism `φ : S →+* T` induces a strict monoidal functor
   `RigMat.mapRingHom φ : RigMat S ⥤ RigMat T`.
3. **Scalar, ket, and bra decomposition**: `RigMat.scalar`, `RigMat.ket`, `RigMat.bra`, and
   `RigMat.stdBasis` satisfy `(⟨1⟩ ⟶ ⟨1⟩) ≃+* S`, biorthogonality, resolution of the identity, and
   unique basis expansion `f = ∑ i, ∑ j, bra i ≫ scalar (f j i) ≫ ket j`.

## Main declarations

* `CategoryTheory.RigMat`, `CategoryTheory.RigMat.Hom`, `CategoryTheory.RigMat.instCategory`,
  `CategoryTheory.RigMat.instSumCategory`, `CategoryTheory.RigMat.hadamard`,
  `CategoryTheory.RigMat.allOnes`: category with sums and Hadamard product on `RigMat S`.
* `CategoryTheory.RigMat.instMonoidalCategory`,
  `CategoryTheory.RigMat.instMonoidalSumCategory`,
  `CategoryTheory.RigMat.hadamard_tensorHom`, `CategoryTheory.RigMat.mapRingHom`,
  `CategoryTheory.RigMat.instMonoidalMapRingHom`: Kronecker monoidal structure and strict monoidal
  base change along `S →+* T`.
* `CategoryTheory.RigMat.scalar`, `CategoryTheory.RigMat.scalarEquiv`,
  `CategoryTheory.RigMat.ket`, `CategoryTheory.RigMat.bra`, `CategoryTheory.RigMat.stdBasis`,
  `CategoryTheory.RigMat.hom_eq_sum_bra_scalar_ket`,
  `CategoryTheory.RigMat.ket_comp_comp_bra`, `CategoryTheory.RigMat.sum_bra_comp_ket`: scalar,
  ket, and bra morphisms and canonical matrix decomposition.
-/

@[expose] public section

universe u₁ u₂ u

namespace CategoryTheory

open MonoidalCategory

/-- The category of matrices `Mat_S` over a commutative semiring `S`, whose objects are natural
number dimensions `⟨m⟩` and whose morphisms `⟨m⟩ ⟶ ⟨n⟩` are `n × m` matrices over `S`. -/
@[ext]
structure RigMat (S : Type u) where
  /-- The dimension (number of basis indices) of an object in `RigMat S`. -/
  dim : ℕ

namespace RigMat

instance instInhabited (S : Type u) : Inhabited (RigMat S) :=
  ⟨⟨0⟩⟩

/-! ### 1. Category, `SumCategory`, and Hadamard Product -/

section Category

variable {S : Type u} [CommSemiring S]

/-- A morphism `X ⟶ Y` in `RigMat S` wraps a `Y.dim × X.dim` matrix over `S`. -/
@[ext]
structure Hom (X Y : RigMat S) : Type u where
  /-- Underlying `Y.dim × X.dim` matrix over `S`. -/
  mat : Matrix (Fin Y.dim) (Fin X.dim) S

/-- Category structure on `RigMat S` with identity matrices as identities and diagrammatic
composition `f ≫ g = ⟨g.mat * f.mat⟩`. -/
instance instCategory : Category.{u} (RigMat S) where
  Hom := Hom
  id _ := ⟨1⟩
  comp f g := ⟨g.mat * f.mat⟩
  id_comp f := Hom.ext (Matrix.mul_one f.mat)
  comp_id f := Hom.ext (Matrix.one_mul f.mat)
  assoc f g h := Hom.ext (Matrix.mul_assoc h.mat g.mat f.mat).symm

/-- Function coercion evaluating a morphism `f : X ⟶ Y` in `RigMat S` at `(i, j)`. -/
instance instCoeFunHom (X Y : RigMat S) :
    CoeFun (X ⟶ Y) (fun _ ↦ Fin Y.dim → Fin X.dim → S) where
  coe f := f.mat

@[ext]
theorem hom_ext {X Y : RigMat S} {f g : X ⟶ Y}
    (h : ∀ (i : Fin Y.dim) (j : Fin X.dim), f i j = g i j) : f = g :=
  Hom.ext (Matrix.ext h)

/-- Construct a morphism `X ⟶ Y` in `RigMat S` from a `Y.dim × X.dim` matrix. -/
def ofMatrix {X Y : RigMat S} (M : Matrix (Fin Y.dim) (Fin X.dim) S) : X ⟶ Y :=
  ⟨M⟩

@[simp, grind =]
theorem ofMatrix_mat {X Y : RigMat S} (M : Matrix (Fin Y.dim) (Fin X.dim) S) :
    (ofMatrix M : X ⟶ Y).mat = M := rfl

@[simp, grind =]
theorem ofMatrix_apply {X Y : RigMat S} (M : Matrix (Fin Y.dim) (Fin X.dim) S)
    (i : Fin Y.dim) (j : Fin X.dim) :
    (ofMatrix M : X ⟶ Y) i j = M i j := rfl

/-- Entrywise commutative additive monoid structure on hom-sets of `RigMat S`. -/
instance instAddCommMonoidHom (X Y : RigMat S) : AddCommMonoid (X ⟶ Y) where
  zero := ⟨0⟩
  add f g := ⟨f.mat + g.mat⟩
  nsmul n f := ⟨n • f.mat⟩
  zero_add f := Hom.ext (zero_add f.mat)
  add_zero f := Hom.ext (add_zero f.mat)
  add_assoc f g h := Hom.ext (add_assoc f.mat g.mat h.mat)
  add_comm f g := Hom.ext (add_comm f.mat g.mat)
  nsmul_zero f := Hom.ext (zero_nsmul f.mat)
  nsmul_succ n f := Hom.ext (succ_nsmul f.mat n)

/-- `RigMat S` is a category with sums (`SumCategory`). -/
instance instSumCategory : SumCategory (RigMat S) where
  zero_comp g := Hom.ext (Matrix.mul_zero g.mat)
  comp_zero f := Hom.ext (Matrix.zero_mul f.mat)
  add_comp f₁ f₂ g := Hom.ext (Matrix.mul_add g.mat f₁.mat f₂.mat)
  comp_add f g₁ g₂ := Hom.ext (Matrix.add_mul g₁.mat g₂.mat f.mat)

@[simp]
theorem id_mat (X : RigMat S) : (𝟙 X : X ⟶ X).mat = 1 := rfl

@[simp]
theorem comp_mat {X Y Z : RigMat S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl

@[simp]
theorem zero_mat (X Y : RigMat S) : (0 : X ⟶ Y).mat = 0 := rfl

@[simp]
theorem add_mat {X Y : RigMat S} (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

@[simp]
theorem nsmul_mat {X Y : RigMat S} (n : ℕ) (f : X ⟶ Y) : (n • f).mat = n • f.mat := rfl

theorem sum_mat {ι : Type*} {X Y : RigMat S} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ a ∈ s, f a).mat = ∑ a ∈ s, (f a).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_mat, ih, Finset.sum_insert ha]

@[simp, grind =]
theorem zero_apply (X Y : RigMat S) (i : Fin Y.dim) (j : Fin X.dim) :
    (0 : X ⟶ Y) i j = 0 := rfl

@[simp, grind =]
theorem add_apply {X Y : RigMat S} (f g : X ⟶ Y) (i : Fin Y.dim) (j : Fin X.dim) :
    (f + g) i j = f i j + g i j := rfl

@[simp, grind =]
theorem nsmul_apply {X Y : RigMat S} (n : ℕ) (f : X ⟶ Y) (i : Fin Y.dim) (j : Fin X.dim) :
    (n • f) i j = n • f i j := rfl

@[simp]
theorem sum_apply {ι : Type*} {X Y : RigMat S} (s : Finset ι) (f : ι → (X ⟶ Y))
    (i : Fin Y.dim) (j : Fin X.dim) :
    (∑ a ∈ s, f a) i j = ∑ a ∈ s, f a i j := by
  rw [← Matrix.sum_apply, ← sum_mat]

@[simp, grind =]
theorem id_apply (X : RigMat S) (i j : Fin X.dim) :
    (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

@[simp, grind =]
theorem comp_apply {X Y Z : RigMat S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : Fin Z.dim) (i : Fin X.dim) :
    (f ≫ g) k i = ∑ j : Fin Y.dim, g k j * f j i :=
  Matrix.mul_apply

/-- Characterization of `(eqToHom h).mat` in `RigMat S` via `Matrix.submatrix` along `Fin.cast`. -/
theorem eqToHom_mat {X Y : RigMat S} (h : X = Y) :
    (eqToHom h : X ⟶ Y).mat =
      (1 : Matrix (Fin X.dim) (Fin X.dim) S).submatrix
        (Fin.cast (congrArg RigMat.dim h).symm) id := by
  subst h; rfl

/-- Entrywise formula for postcomposition with `eqToHom h` in `RigMat S`. -/
theorem comp_eqToHom_apply {W X Y : RigMat S} (f : W ⟶ X) (h : X = Y)
    (k : Fin Y.dim) (i : Fin W.dim) :
    (f ≫ eqToHom h) k i = f (Fin.cast (congrArg RigMat.dim h).symm k) i := by
  subst h; simp

/-- Entrywise formula for precomposition with `eqToHom h` in `RigMat S`. -/
theorem eqToHom_comp_apply {X Y Z : RigMat S} (h : X = Y) (g : Y ⟶ Z)
    (k : Fin Z.dim) (i : Fin X.dim) :
    (eqToHom h ≫ g) k i = g k (Fin.cast (congrArg RigMat.dim h) i) := by
  subst h; simp

/-- Entrywise (Hadamard / Schur) product of two morphisms `X ⟶ Y` in `RigMat S`. -/
def hadamard {X Y : RigMat S} (f g : X ⟶ Y) : X ⟶ Y :=
  ⟨Matrix.of fun i j ↦ f i j * g i j⟩

/-- Definitional expansion of `RigMat.hadamard`. -/
theorem hadamard_def {X Y : RigMat S} (f g : X ⟶ Y) :
    hadamard f g = ⟨Matrix.of fun i j ↦ f i j * g i j⟩ := rfl

@[simp, grind =]
theorem hadamard_apply {X Y : RigMat S} (f g : X ⟶ Y) (i : Fin Y.dim) (j : Fin X.dim) :
    hadamard f g i j = f i j * g i j := rfl

/-- The all-ones matrix morphism `X ⟶ Y` in `RigMat S`, serving as the identity for
`RigMat.hadamard`. -/
def allOnes (X Y : RigMat S) : X ⟶ Y :=
  ⟨Matrix.of fun _ _ ↦ 1⟩

/-- Definitional expansion of `RigMat.allOnes`. -/
theorem allOnes_def (X Y : RigMat S) :
    allOnes X Y = ⟨Matrix.of fun _ _ ↦ 1⟩ := rfl

@[simp, grind =]
theorem allOnes_apply (X Y : RigMat S) (i : Fin Y.dim) (j : Fin X.dim) :
    allOnes X Y i j = 1 := rfl

/-- Commutativity of `RigMat.hadamard`. -/
theorem hadamard_comm {X Y : RigMat S} (f g : X ⟶ Y) :
    hadamard f g = hadamard g f := by
  ext i j; exact mul_comm (f i j) (g i j)

/-- Associativity of `RigMat.hadamard`. -/
theorem hadamard_assoc {X Y : RigMat S} (f g h : X ⟶ Y) :
    hadamard (hadamard f g) h = hadamard f (hadamard g h) := by
  ext i j; exact mul_assoc (f i j) (g i j) (h i j)

@[simp]
theorem allOnes_hadamard {X Y : RigMat S} (f : X ⟶ Y) :
    hadamard (allOnes X Y) f = f := by
  ext i j; simp

@[simp]
theorem hadamard_allOnes {X Y : RigMat S} (f : X ⟶ Y) :
    hadamard f (allOnes X Y) = f := by
  ext i j; simp

@[simp]
theorem zero_hadamard {X Y : RigMat S} (f : X ⟶ Y) :
    hadamard (0 : X ⟶ Y) f = 0 := by
  ext i j; simp

@[simp]
theorem hadamard_zero {X Y : RigMat S} (f : X ⟶ Y) :
    hadamard f (0 : X ⟶ Y) = 0 := by
  ext i j; simp

@[simp]
theorem add_hadamard {X Y : RigMat S} (f₁ f₂ g : X ⟶ Y) :
    hadamard (f₁ + f₂) g = hadamard f₁ g + hadamard f₂ g := by
  ext i j; simp [add_mul]

@[simp]
theorem hadamard_add {X Y : RigMat S} (f g₁ g₂ : X ⟶ Y) :
    hadamard f (g₁ + g₂) = hadamard f g₁ + hadamard f g₂ := by
  ext i j; simp [mul_add]

end Category

/-! ### 2. Kronecker Monoidal Structure on `RigMat S` -/

section Monoidal

variable {S : Type u} [CommSemiring S]

/-- Tensor product on objects in `RigMat S`. -/
@[reducible]
def tensorObj (X Y : RigMat S) : RigMat S :=
  ⟨X.dim * Y.dim⟩

/-- Tensor unit in `RigMat S`. -/
@[reducible]
def tensorUnit : RigMat S :=
  ⟨1⟩

private lemma finProdFinEquiv_assoc_cast (m n p : ℕ) (i : Fin m) (j : Fin n) (k : Fin p) :
    Fin.cast (Nat.mul_assoc m n p) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext; simp only [Fin.val_cast, finProdFinEquiv]; dsimp; ring

private lemma finProdFinEquiv_assoc_cast_symm (m n p : ℕ) (i : Fin m) (j : Fin n) (k : Fin p) :
    Fin.cast (Nat.mul_assoc m n p).symm (finProdFinEquiv (i, finProdFinEquiv (j, k))) =
      finProdFinEquiv (finProdFinEquiv (i, j), k) := by
  ext; simp only [Fin.val_cast, finProdFinEquiv]; dsimp; ring

private lemma finProdFinEquiv_one_left (m : ℕ) (i : Fin m) :
    Fin.cast (Nat.one_mul m) (finProdFinEquiv ((0 : Fin 1), i)) = i := by
  ext; simp [finProdFinEquiv]

private lemma finProdFinEquiv_one_left_symm (m : ℕ) (i : Fin m) :
    Fin.cast (Nat.one_mul m).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
  ext; simp [finProdFinEquiv]

private lemma finProdFinEquiv_one_right (m : ℕ) (i : Fin m) :
    Fin.cast (Nat.mul_one m) (finProdFinEquiv (i, (0 : Fin 1))) = i := by
  ext; simp [finProdFinEquiv]

private lemma finProdFinEquiv_one_right_symm (m : ℕ) (i : Fin m) :
    Fin.cast (Nat.mul_one m).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
  ext; simp [finProdFinEquiv]

private lemma whiskerLeft_eqToHom (X : RigMat S) {A B : RigMat S} (h : A = B) :
    (⟨PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin X.dim) (Fin X.dim) S)
        (eqToHom h : A ⟶ B).mat⟩ :
        tensorObj X A ⟶ tensorObj X B) =
      eqToHom (congrArg (tensorObj X) h) := by
  subst h
  exact Hom.ext PaperLib.Matrix.kroneckerReindex_one_one

private lemma whiskerRight_eqToHom {A B : RigMat S} (h : A = B) (Y : RigMat S) :
    (⟨PaperLib.Matrix.kroneckerReindex (eqToHom h : A ⟶ B).mat
        (1 : Matrix (Fin Y.dim) (Fin Y.dim) S)⟩ :
        tensorObj A Y ⟶ tensorObj B Y) =
      eqToHom (congrArg (tensorObj · Y) h) := by
  subst h
  exact Hom.ext PaperLib.Matrix.kroneckerReindex_one_one

/-- Monoidal category structure on `RigMat S` with `⟨m⟩ ⊗ ⟨n⟩ = ⟨m * n⟩`, unit `⟨1⟩`, and
morphisms tensored via `PaperLib.Matrix.kroneckerReindex`. -/
instance instMonoidalCategory : MonoidalCategory (RigMat S) where
  tensorObj := tensorObj
  whiskerLeft X {_ _} f :=
    ⟨PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin X.dim) (Fin X.dim) S) f.mat⟩
  whiskerRight {_ _} f Y :=
    ⟨PaperLib.Matrix.kroneckerReindex f.mat (1 : Matrix (Fin Y.dim) (Fin Y.dim) S)⟩
  tensorHom f g := ⟨PaperLib.Matrix.kroneckerReindex f.mat g.mat⟩
  tensorUnit := tensorUnit
  associator X Y Z := eqToIso (by ext; exact Nat.mul_assoc X.dim Y.dim Z.dim)
  leftUnitor X := eqToIso (by ext; exact Nat.one_mul X.dim)
  rightUnitor X := eqToIso (by ext; exact Nat.mul_one X.dim)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    apply Hom.ext
    change PaperLib.Matrix.kroneckerReindex f.mat g.mat =
      PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin Y₁.dim) (Fin Y₁.dim) S) g.mat *
        PaperLib.Matrix.kroneckerReindex f.mat (1 : Matrix (Fin X₂.dim) (Fin X₂.dim) S)
    rw [← PaperLib.Matrix.kroneckerReindex_mul, Matrix.one_mul, Matrix.mul_one]
  id_tensorHom_id _ _ := Hom.ext PaperLib.Matrix.kroneckerReindex_one_one
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Hom.ext (PaperLib.Matrix.kroneckerReindex_mul g₁.mat f₁.mat g₂.mat f₂.mat).symm
  whiskerLeft_id _ _ := Hom.ext PaperLib.Matrix.kroneckerReindex_one_one
  id_whiskerRight _ _ := Hom.ext PaperLib.Matrix.kroneckerReindex_one_one
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    ext k i
    obtain ⟨⟨k₁, k₂₃⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨k₂, k₃⟩, rfl⟩ := finProdFinEquiv.surjective k₂₃
    obtain ⟨⟨i₁₂, i₃⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i₁₂
    rw [eqToIso.hom, eqToIso.hom, comp_eqToHom_apply, eqToHom_comp_apply]
    change PaperLib.Matrix.kroneckerReindex
        (PaperLib.Matrix.kroneckerReindex f₁.mat f₂.mat) f₃.mat
        (Fin.cast (Nat.mul_assoc Y₁.dim Y₂.dim Y₃.dim).symm
          (finProdFinEquiv (k₁, finProdFinEquiv (k₂, k₃))))
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃)) =
      PaperLib.Matrix.kroneckerReindex f₁.mat
        (PaperLib.Matrix.kroneckerReindex f₂.mat f₃.mat)
        (finProdFinEquiv (k₁, finProdFinEquiv (k₂, k₃)))
        (Fin.cast (Nat.mul_assoc X₁.dim X₂.dim X₃.dim)
          (finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃)))
    rw [finProdFinEquiv_assoc_cast_symm, finProdFinEquiv_assoc_cast,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv, mul_assoc]
  leftUnitor_naturality {X Y} f := by
    ext k i
    obtain ⟨⟨u, i₀⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Subsingleton.elim u 0, eqToIso.hom, eqToIso.hom, comp_eqToHom_apply, eqToHom_comp_apply]
    change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) S) f.mat
        (Fin.cast (Nat.one_mul Y.dim).symm k) (finProdFinEquiv (0, i₀)) =
      f.mat k (Fin.cast (Nat.one_mul X.dim) (finProdFinEquiv (0, i₀)))
    rw [finProdFinEquiv_one_left_symm, finProdFinEquiv_one_left,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
  rightUnitor_naturality {X Y} f := by
    ext k i
    obtain ⟨⟨i₀, u⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Subsingleton.elim u 0, eqToIso.hom, eqToIso.hom, comp_eqToHom_apply, eqToHom_comp_apply]
    change PaperLib.Matrix.kroneckerReindex f.mat (1 : Matrix (Fin 1) (Fin 1) S)
        (Fin.cast (Nat.mul_one Y.dim).symm k) (finProdFinEquiv (i₀, 0)) =
      f.mat k (Fin.cast (Nat.mul_one X.dim) (finProdFinEquiv (i₀, 0)))
    rw [finProdFinEquiv_one_right_symm, finProdFinEquiv_one_right,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq, mul_one]
  pentagon W X Y Z := by
    dsimp [eqToIso]
    rw [whiskerRight_eqToHom _ Z, whiskerLeft_eqToHom W _,
      eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle X Y := by
    dsimp [eqToIso]
    rw [whiskerLeft_eqToHom X _, whiskerRight_eqToHom _ Y, eqToHom_trans]

/-- `RigMat S` is a monoidal category with sums (`MonoidalSumCategory`). -/
instance instMonoidalSumCategory : MonoidalSumCategory (RigMat S) where
  whiskerLeft_zero _ := Hom.ext (PaperLib.Matrix.kroneckerReindex_zero_right _)
  zero_whiskerRight _ := Hom.ext (PaperLib.Matrix.kroneckerReindex_zero_left _)
  whiskerLeft_add _ {_ _} f g := Hom.ext (PaperLib.Matrix.kroneckerReindex_add_right _ f.mat g.mat)
  add_whiskerRight {_ _} f g _ := Hom.ext (PaperLib.Matrix.kroneckerReindex_add_left f.mat g.mat _)

@[simp, grind =]
theorem mk_tensorObj (m n : ℕ) : (⟨m⟩ : RigMat S) ⊗ ⟨n⟩ = ⟨m * n⟩ := rfl

@[simp, grind =]
theorem tensorObj_dim (X Y : RigMat S) : (X ⊗ Y).dim = X.dim * Y.dim := rfl

/-- Definitional expansion of the tensor unit in `RigMat S`. -/
theorem tensorUnit_eq : (𝟙_ (RigMat S)) = ⟨1⟩ := rfl

@[simp, grind =]
theorem tensorUnit_dim : (𝟙_ (RigMat S)).dim = 1 := rfl

/-- Underlying matrix of `f ⊗ₘ g` in `RigMat S`. -/
@[simp]
theorem tensorHom_mat {X₁ Y₁ X₂ Y₂ : RigMat S} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).mat = PaperLib.Matrix.kroneckerReindex f.mat g.mat := rfl

@[simp, grind =]
theorem tensorHom_apply {X₁ Y₁ X₂ Y₂ : RigMat S} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (i : Fin (Y₁.dim * Y₂.dim)) (j : Fin (X₁.dim * X₂.dim)) :
    (f ⊗ₘ g) i j = f i.divNat j.divNat * g i.modNat j.modNat :=
  PaperLib.Matrix.kroneckerReindex_apply f.mat g.mat i j

/-- Evaluating `f ⊗ₘ g` at `finProdFinEquiv` pairs multiplies the corresponding matrix entries. -/
theorem tensorHom_apply_finProdFinEquiv {X₁ Y₁ X₂ Y₂ : RigMat S} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (i₁ : Fin Y₁.dim) (i₂ : Fin Y₂.dim) (j₁ : Fin X₁.dim) (j₂ : Fin X₂.dim) :
    (f ⊗ₘ g) (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = f i₁ j₁ * g i₂ j₂ :=
  PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv f.mat g.mat i₁ i₂ j₁ j₂

/-- Interchange law between the entrywise Hadamard product and Kronecker tensor product in
`RigMat S`. -/
theorem hadamard_tensorHom {X₁ Y₁ X₂ Y₂ : RigMat S}
    (f₁ f₂ : X₁ ⟶ Y₁) (g₁ g₂ : X₂ ⟶ Y₂) :
    hadamard (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) = hadamard f₁ f₂ ⊗ₘ hadamard g₁ g₂ := by
  ext i j
  simp only [hadamard_apply, tensorHom_apply]
  exact mul_mul_mul_comm _ _ _ _

@[simp]
theorem allOnes_tensorHom (X₁ Y₁ X₂ Y₂ : RigMat S) :
    allOnes X₁ Y₁ ⊗ₘ allOnes X₂ Y₂ = allOnes (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) := by
  ext i j
  simp [tensorHom_apply]

end Monoidal

/-! ### 3. Base-Change Functoriality `RigMat.mapRingHom` -/

section MapRingHom

variable {S : Type u₁} {T : Type u₂} [CommSemiring S] [CommSemiring T]

/-- Functor `RigMat S ⥤ RigMat T` induced by a semiring homomorphism `φ : S →+* T`, acting as the
identity on object dimensions and entrywise via `φ` on matrices. -/
def mapRingHom (φ : S →+* T) : RigMat S ⥤ RigMat T where
  obj X := ⟨X.dim⟩
  map f := ⟨f.mat.map φ⟩
  map_id _ := Hom.ext (Matrix.map_one φ φ.map_zero φ.map_one)
  map_comp f g := by apply Hom.ext; ext i j; simp [map_sum, map_mul, Matrix.mul_apply]

@[simp, grind =]
theorem mapRingHom_obj (φ : S →+* T) (X : RigMat S) :
    (mapRingHom φ).obj X = ⟨X.dim⟩ := rfl

/-- Underlying matrix of `(mapRingHom φ).map f`. -/
@[simp]
theorem mapRingHom_map_mat (φ : S →+* T) {X Y : RigMat S} (f : X ⟶ Y) :
    ((mapRingHom φ).map f).mat = f.mat.map φ := rfl

@[simp, grind =]
theorem mapRingHom_map_apply (φ : S →+* T) {X Y : RigMat S} (f : X ⟶ Y)
    (i : Fin Y.dim) (j : Fin X.dim) :
    ((mapRingHom φ).map f) i j = φ (f i j) := rfl

@[simp, grind =]
theorem mapRingHom_map_zero (φ : S →+* T) (X Y : RigMat S) :
    (mapRingHom φ).map (0 : X ⟶ Y) = 0 :=
  Hom.ext (Matrix.map_zero φ φ.map_zero)

@[simp, grind =]
theorem mapRingHom_map_add (φ : S →+* T) {X Y : RigMat S} (f g : X ⟶ Y) :
    (mapRingHom φ).map (f + g) = (mapRingHom φ).map f + (mapRingHom φ).map g := by
  apply Hom.ext; ext i j; dsimp [mapRingHom]; exact map_add φ (f i j) (g i j)

theorem mapRingHom_map_tensorHom (φ : S →+* T) {X₁ Y₁ X₂ Y₂ : RigMat S}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (mapRingHom φ).map (f ⊗ₘ g) = (mapRingHom φ).map f ⊗ₘ (mapRingHom φ).map g := by
  apply Hom.ext
  dsimp [mapRingHom]
  ext i j
  rw [Matrix.map_apply, PaperLib.Matrix.kroneckerReindex_apply,
    PaperLib.Matrix.kroneckerReindex_apply, Matrix.map_apply, Matrix.map_apply, map_mul]

@[simp, grind =]
theorem mapRingHom_map_hadamard (φ : S →+* T) {X Y : RigMat S} (f g : X ⟶ Y) :
    (mapRingHom φ).map (hadamard f g) = hadamard ((mapRingHom φ).map f) ((mapRingHom φ).map g) := by
  apply Hom.ext
  dsimp [mapRingHom, hadamard]
  ext i j
  exact map_mul φ (f i j) (g i j)

@[simp, grind =]
theorem mapRingHom_map_allOnes (φ : S →+* T) (X Y : RigMat S) :
    (mapRingHom φ).map (allOnes X Y) = allOnes ⟨X.dim⟩ ⟨Y.dim⟩ := by
  apply Hom.ext
  dsimp [mapRingHom, allOnes]
  ext i j
  exact map_one φ

/-- `RigMat.mapRingHom (RingHom.id S)` is the identity functor on `RigMat S`. -/
@[simp]
theorem mapRingHom_id : mapRingHom (RingHom.id S) = 𝟭 (RigMat S) := by
  refine Functor.ext (fun X ↦ by cases X; rfl) (fun X Y f ↦ ?_)
  cases X; cases Y
  have hmap : (mapRingHom (RingHom.id S)).map f = f := by apply Hom.ext; ext i j; rfl
  exact hmap.trans ((Category.id_comp f).symm.trans (congrArg (_ ≫ ·) (Category.comp_id f).symm))

/-- `RigMat.mapRingHom` preserves composition of semiring homomorphisms. -/
theorem mapRingHom_comp {U : Type*} [CommSemiring U] (φ : S →+* T) (ψ : T →+* U) :
    mapRingHom (ψ.comp φ) = mapRingHom φ ⋙ mapRingHom ψ := by
  refine Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  have hmap : (mapRingHom (ψ.comp φ)).map f = (mapRingHom φ ⋙ mapRingHom ψ).map f := by
    apply Hom.ext; ext i j; rfl
  exact hmap.trans ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))

/-- Base change `RigMat.mapRingHom φ : RigMat S ⥤ RigMat T` is strict monoidal (`ε = 𝟙 _` and
`μ X Y = 𝟙 _`). -/
instance instMonoidalMapRingHom (φ : S →+* T) : (mapRingHom φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X' ↦ by
        dsimp [mapRingHom]
        rw [Category.comp_id, Category.id_comp]
        apply Hom.ext
        ext i j
        change (PaperLib.Matrix.kroneckerReindex (f.mat.map φ) 1) i j =
          φ ((PaperLib.Matrix.kroneckerReindex f.mat 1) i j)
        rw [PaperLib.Matrix.kroneckerReindex_apply, PaperLib.Matrix.kroneckerReindex_apply, map_mul]
        by_cases h : i.modNat = j.modNat <;> simp [Matrix.one_apply, h]
      μIso_hom_natural_right := fun X' f ↦ by
        dsimp [mapRingHom]
        rw [Category.comp_id, Category.id_comp]
        apply Hom.ext
        ext i j
        change (PaperLib.Matrix.kroneckerReindex 1 (f.mat.map φ)) i j =
          φ ((PaperLib.Matrix.kroneckerReindex 1 f.mat) i j)
        rw [PaperLib.Matrix.kroneckerReindex_apply, PaperLib.Matrix.kroneckerReindex_apply, map_mul]
        by_cases h : i.divNat = j.divNat <;> simp [Matrix.one_apply, h]
      associativity := fun X Y Z ↦ by
        dsimp [mapRingHom]
        apply Hom.ext
        simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          comp_mat, id_mat, Matrix.one_mul, Matrix.mul_one]
        dsimp [associator, eqToIso]
        rw [eqToHom_mat, eqToHom_mat]
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        split_ifs <;> simp
      left_unitality := fun X ↦ by
        dsimp [mapRingHom]
        apply Hom.ext
        simp only [MonoidalCategory.id_whiskerRight, comp_mat, id_mat, Matrix.mul_one]
        dsimp [leftUnitor, eqToIso]
        rw [eqToHom_mat, eqToHom_mat]
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        split_ifs <;> simp
      right_unitality := fun X ↦ by
        dsimp [mapRingHom]
        apply Hom.ext
        simp only [MonoidalCategory.whiskerLeft_id, comp_mat, id_mat, Matrix.mul_one]
        dsimp [rightUnitor, eqToIso]
        rw [eqToHom_mat, eqToHom_mat]
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        split_ifs <;> simp }

@[simp]
theorem mapRingHom_ε (φ : S →+* T) :
    Functor.LaxMonoidal.ε (mapRingHom φ) = 𝟙 _ := rfl

@[simp]
theorem mapRingHom_μ (φ : S →+* T) (X Y : RigMat S) :
    Functor.LaxMonoidal.μ (mapRingHom φ) X Y = 𝟙 _ := rfl

@[simp]
theorem mapRingHom_η (φ : S →+* T) :
    Functor.OplaxMonoidal.η (mapRingHom φ) = 𝟙 _ := rfl

@[simp]
theorem mapRingHom_δ (φ : S →+* T) (X Y : RigMat S) :
    Functor.OplaxMonoidal.δ (mapRingHom φ) X Y = 𝟙 _ := rfl

end MapRingHom

/-! ### 4. Scalar, Ket, Bra, Standard Basis Morphisms, and Matrix Decomposition -/

section Basis

variable {S : Type u} [CommSemiring S]

/-- The `1 × 1` scalar morphism `⟨1⟩ ⟶ ⟨1⟩` in `RigMat S` associated to `s : S`. -/
def scalar (s : S) : (⟨1⟩ : RigMat S) ⟶ ⟨1⟩ :=
  ⟨Matrix.of fun _ _ ↦ s⟩

/-- Definitional expansion of `RigMat.scalar`. -/
theorem scalar_def (s : S) : scalar s = ⟨Matrix.of fun _ _ ↦ s⟩ := rfl

@[simp, grind =]
theorem scalar_apply (s : S) (i j : Fin 1) : scalar s i j = s := rfl

@[simp]
theorem scalar_zero : scalar (0 : S) = 0 := by
  ext i j; simp

@[simp]
theorem scalar_one : scalar (1 : S) = 𝟙 (⟨1⟩ : RigMat S) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

@[simp]
theorem scalar_add (a b : S) : scalar (a + b) = scalar a + scalar b := by
  ext i j; simp

@[simp, grind =]
theorem scalar_comp_scalar (a b : S) : scalar a ≫ scalar b = scalar (a * b) := by
  ext i j
  simp [mul_comm b a]

@[simp]
theorem hadamard_scalar (a b : S) : hadamard (scalar a) (scalar b) = scalar (a * b) := by
  ext i j; simp

/-- Semiring isomorphism between `1 × 1` matrices `(⟨1⟩ ⟶ ⟨1⟩)` (with matrix multiplication
`(f * g) = g ≫ f`, commutative on `1 × 1` matrices) and `S`, inverse to `RigMat.scalar`. -/
def scalarEquiv : ((⟨1⟩ : RigMat S) ⟶ ⟨1⟩) ≃+ S where
  toFun f := f 0 0
  invFun := scalar
  left_inv f := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem scalarEquiv_apply (f : (⟨1⟩ : RigMat S) ⟶ ⟨1⟩) : scalarEquiv f = f 0 0 := rfl

@[simp, grind =]
theorem scalarEquiv_symm_apply (s : S) : scalarEquiv.symm s = scalar s := rfl

theorem scalarEquiv_comp (f g : (⟨1⟩ : RigMat S) ⟶ ⟨1⟩) :
    scalarEquiv (f ≫ g) = scalarEquiv f * scalarEquiv g := by
  simp [mul_comm]

/-- Semiring isomorphism `Matrix (Fin 1) (Fin 1) S ≃+* S` compatible with `RigMat.scalar`. -/
def scalarMatRingEquiv : Matrix (Fin 1) (Fin 1) S ≃+* S where
  toFun M := M 0 0
  invFun s := (scalar s).mat
  left_inv M := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- The `j`-th standard column basis morphism `|j⟩ : ⟨1⟩ ⟶ ⟨n⟩` in `RigMat S`. -/
def ket {n : ℕ} (j : Fin n) : (⟨1⟩ : RigMat S) ⟶ ⟨n⟩ :=
  ⟨Matrix.of fun k _ ↦ if k = j then 1 else 0⟩

/-- Definitional expansion of `RigMat.ket`. -/
theorem ket_def {n : ℕ} (j : Fin n) :
    (ket j : (⟨1⟩ : RigMat S) ⟶ ⟨n⟩) = ⟨Matrix.of fun k _ ↦ if k = j then 1 else 0⟩ := rfl

@[simp, grind =]
theorem ket_apply {n : ℕ} (j k : Fin n) (u : Fin 1) :
    (ket j : (⟨1⟩ : RigMat S) ⟶ ⟨n⟩) k u = if k = j then 1 else 0 := rfl

/-- The `i`-th standard row basis morphism `⟨i| : ⟨m⟩ ⟶ ⟨1⟩` in `RigMat S`. -/
def bra {m : ℕ} (i : Fin m) : (⟨m⟩ : RigMat S) ⟶ ⟨1⟩ :=
  ⟨Matrix.of fun _ k ↦ if k = i then 1 else 0⟩

/-- Definitional expansion of `RigMat.bra`. -/
theorem bra_def {m : ℕ} (i : Fin m) :
    (bra i : (⟨m⟩ : RigMat S) ⟶ ⟨1⟩) = ⟨Matrix.of fun _ k ↦ if k = i then 1 else 0⟩ := rfl

@[simp, grind =]
theorem bra_apply {m : ℕ} (i k : Fin m) (u : Fin 1) :
    (bra i : (⟨m⟩ : RigMat S) ⟶ ⟨1⟩) u k = if k = i then 1 else 0 := rfl

/-- The `(j, i)` matrix unit `|j⟩⟨i| = bra i ≫ ket j : ⟨m⟩ ⟶ ⟨n⟩` in `RigMat S`. -/
def stdBasis {m n : ℕ} (j : Fin n) (i : Fin m) : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩ :=
  bra i ≫ ket j

/-- Definitional expansion of `RigMat.stdBasis`. -/
theorem stdBasis_def {m n : ℕ} (j : Fin n) (i : Fin m) :
    (stdBasis j i : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩) = bra i ≫ ket j := rfl

@[simp, grind =]
theorem stdBasis_apply {m n : ℕ} (j a : Fin n) (i b : Fin m) :
    (stdBasis j i : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩) a b = if a = j ∧ b = i then 1 else 0 := by
  simp only [stdBasis_def, comp_apply, Fin.sum_univ_one, ket_apply, bra_apply]
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [ha, hb]

theorem bra_comp_scalar_comp_ket_apply {m n : ℕ} (i : Fin m) (s : S) (j : Fin n)
    (a : Fin n) (b : Fin m) :
    (bra i ≫ scalar s ≫ ket j : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩) a b =
      if a = j ∧ b = i then s else 0 := by
  simp only [comp_apply, Fin.sum_univ_one, ket_apply, scalar_apply, bra_apply]
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [ha, hb]

/-- Canonical matrix decomposition in `RigMat S`: every `f : ⟨m⟩ ⟶ ⟨n⟩` expands as
`∑ i, ∑ j, bra i ≫ scalar (f j i) ≫ ket j`. -/
theorem hom_eq_sum_bra_scalar_ket {m n : ℕ} (f : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩) :
    f = ∑ i : Fin m, ∑ j : Fin n, bra i ≫ scalar (f j i) ≫ ket j := by
  ext a b
  simp only [sum_apply, bra_comp_scalar_comp_ket_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hi]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- Entry extraction in `RigMat S`: sandwiching `f : ⟨m⟩ ⟶ ⟨n⟩` between `ket i` and `bra j`
recovers `scalar (f j i)`. -/
@[simp, grind =]
theorem ket_comp_comp_bra {m n : ℕ} (f : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩) (i : Fin m) (j : Fin n) :
    ket i ≫ f ≫ bra j = scalar (f j i) := by
  ext u v
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
  simp only [comp_apply, bra_apply, ket_apply, scalar_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem ket_comp_bra_assoc_scalar {m n : ℕ} (f : (⟨m⟩ : RigMat S) ⟶ ⟨n⟩)
    (i : Fin m) (j : Fin n) :
    (ket i ≫ f) ≫ bra j = scalar (f j i) := by
  rw [Category.assoc, ket_comp_comp_bra]

/-- Biorthogonality of `ket` and `bra`: `ket i ≫ bra j = scalar (if j = i then 1 else 0)`. -/
@[simp, grind =]
theorem ket_comp_bra {m : ℕ} (i j : Fin m) :
    (ket i : (⟨1⟩ : RigMat S) ⟶ ⟨m⟩) ≫ bra j = scalar (if j = i then 1 else 0) := by
  simpa [id_apply] using ket_comp_comp_bra (𝟙 (⟨m⟩ : RigMat S)) i j

/-- Resolution of the identity `∑ i, bra i ≫ ket i = 𝟙 ⟨m⟩` in `RigMat S`. -/
@[simp]
theorem sum_bra_comp_ket (m : ℕ) :
    (∑ i : Fin m, (bra i : (⟨m⟩ : RigMat S) ⟶ ⟨1⟩) ≫ ket i) = 𝟙 (⟨m⟩ : RigMat S) := by
  ext a b
  simp only [sum_apply, comp_apply, Fin.sum_univ_one, ket_apply, bra_apply, id_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hai : a = i
    · subst hai; simp [Ne.symm hab]
    · simp [hai]

/-- Kronecker product of two `ket` morphisms identifies with `ket (finProdFinEquiv (j₁, j₂))`
along `(λ_ ⟨1⟩).inv`. -/
theorem leftUnitor_inv_comp_ket_tensorHom_ket {n₁ n₂ : ℕ} (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (λ_ (⟨1⟩ : RigMat S)).inv ≫ (ket j₁ ⊗ₘ ket j₂) = ket (finProdFinEquiv (j₁, j₂)) := by
  ext a u
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [Subsingleton.elim u 0]
  change (eqToHom (rfl : (⟨1⟩ : RigMat S) = ⟨1⟩ ⊗ ⟨1⟩) ≫ (ket j₁ ⊗ₘ ket j₂))
      (finProdFinEquiv (a₁, a₂)) 0 =
    ket (finProdFinEquiv (j₁, j₂)) (finProdFinEquiv (a₁, a₂)) 0
  rw [eqToHom_comp_apply, finProdFinEquiv_one_left_symm, tensorHom_apply_finProdFinEquiv,
    ket_apply, ket_apply, ket_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : a₁ = j₁ <;> by_cases h2 : a₂ = j₂ <;> simp [h1, h2]

/-- Kronecker product of two `bra` morphisms identifies with `bra (finProdFinEquiv (i₁, i₂))`
along `(λ_ ⟨1⟩).hom`. -/
theorem bra_tensorHom_bra_comp_leftUnitor_hom {m₁ m₂ : ℕ} (i₁ : Fin m₁) (i₂ : Fin m₂) :
    (bra i₁ ⊗ₘ bra i₂) ≫ (λ_ (⟨1⟩ : RigMat S)).hom = bra (finProdFinEquiv (i₁, i₂)) := by
  ext u b
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [Subsingleton.elim u 0]
  change ((bra i₁ ⊗ₘ bra i₂) ≫ eqToHom (rfl : (⟨1⟩ : RigMat S) ⊗ ⟨1⟩ = ⟨1⟩))
      0 (finProdFinEquiv (b₁, b₂)) =
    bra (finProdFinEquiv (i₁, i₂)) 0 (finProdFinEquiv (b₁, b₂))
  rw [comp_eqToHom_apply, finProdFinEquiv_one_left_symm, tensorHom_apply_finProdFinEquiv,
    bra_apply, bra_apply, bra_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : b₁ = i₁ <;> by_cases h2 : b₂ = i₂ <;> simp [h1, h2]

@[simp]
theorem mapRingHom_map_scalar {T : Type*} [CommSemiring T] (φ : S →+* T) (s : S) :
    (mapRingHom φ).map (scalar s) = scalar (φ s) := by
  apply Hom.ext; ext i j; rfl

@[simp]
theorem mapRingHom_map_ket {T : Type*} [CommSemiring T] (φ : S →+* T) {n : ℕ} (j : Fin n) :
    (mapRingHom φ).map (ket j : (⟨1⟩ : RigMat S) ⟶ ⟨n⟩) = ket j := by
  apply Hom.ext
  dsimp [mapRingHom, ket]
  ext k u
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

@[simp]
theorem mapRingHom_map_bra {T : Type*} [CommSemiring T] (φ : S →+* T) {m : ℕ} (i : Fin m) :
    (mapRingHom φ).map (bra i : (⟨m⟩ : RigMat S) ⟶ ⟨1⟩) = bra i := by
  apply Hom.ext
  dsimp [mapRingHom, bra]
  ext u k
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

end Basis
end RigMat
end CategoryTheory
