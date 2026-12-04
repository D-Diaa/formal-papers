/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Exact.Split
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Small Split-Exact Category of Finitely Generated Projective Modules

Constructs a concrete `Type 0` small model `ProjSmallObj R` of the split-exact category of finitely
generated projective `R`-modules via idempotent matrices `(n, e : Matrix (Fin n) (Fin n) R)` with
`e * e = e`, avoiding universe inflation so that all nerves and geometric realizations live in
`SSet.{0}` and `TopCat.{0}`:

1. **Additive, Biproduct, and Symmetric Monoidal Structure (`ProjSmallObj`, `projSum`)**:
   equips `ProjSmallObj R` with `SmallCategory`, `Preadditive`, `HasZeroObject`,
   `HasBinaryBiproducts`, explicit block direct sums `projSum`, associator/braiding/unitor
   isomorphisms satisfying the symmetric monoidal coherence identities, cancellation of
   translations, free modules `freeObj R n` with `GL (Fin n) R ≃* Aut (freeObj R n)` compatible
   with `TauCeti.stabilizeGL`, and explicit complements `projCompl X` with
   `projSum X (projCompl X) ≅ freeObj R X.rank`.
2. **Strict Extension of Scalars (`projSmallMap`)**:
   for any ring homomorphism `φ : R →+* S`, applies `Matrix.map · φ` entrywise to obtain a strictly
   functorial additive exact functor `ProjSmallObj R ⥤ ProjSmallObj S` strictly preserving zero
   objects, block direct sums, free objects, and structure isomorphisms.
3. **Isomorphism Groupoid (`ProjIsoCat R`)**:
   packages `Core (ProjSmallObj R)` as a small `Type 0` groupoid functorial in `φ : R →+* S`.

## References

- D. Grayson, *Higher algebraic K-theory: II (after Daniel Quillen)*, Lecture Notes in Math.
  **551**, Springer, 1976, pp. 217–240. doi:10.1007/BFb0080003.
- C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Grad. Stud. Math. **145**,
  AMS, 2013, Ch. II & Ch. IV, §4–§7. ISBN:978-0-8218-9132-2.
-/

public noncomputable section

namespace PaperLib.Algebra.KTheory.QuillenPlusQ.ProjSmallCat

open CategoryTheory CategoryTheory.Limits ZeroObject Matrix

/-! ### Section 1: Idempotent-Matrix Model `ProjSmallObj R` and Additive Structure -/

/-- A small `Type 0` representation of a finitely generated projective left `R`-module as a
finite-rank idempotent matrix `e : Matrix (Fin n) (Fin n) R` with `e * e = e`, representing the
row-vector direct summand `{ v : Fin n → R | v ᵥ* e = v }`. -/
@[ext]
structure ProjSmallObj (R : Type) [Ring R] where
  /-- Ambient free rank `n : ℕ`. -/
  rank : ℕ
  /-- Idempotent matrix `e` cutting out the projective direct summand `R^n · e ⊆ R^n`. -/
  idem : Matrix (Fin rank) (Fin rank) R
  /-- Idempotence law `e * e = e`. -/
  idem_mul : idem * idem = idem

/-- Morphisms in `ProjSmallObj R`: `X.rank × Y.rank` matrices `A` satisfying `X.idem * A = A` and
`A * Y.idem = A`, representing left `R`-linear maps `v ↦ v ᵥ* A` from `R^{X.rank} · X.idem` to
`R^{Y.rank} · Y.idem` over any (possibly noncommutative) ring `R`. -/
@[ext]
structure ProjSmallHom {R : Type} [Ring R] (X Y : ProjSmallObj R) where
  /-- Underlying `X.rank × Y.rank` matrix acting on row vectors on the right. -/
  mat : Matrix (Fin X.rank) (Fin Y.rank) R
  /-- Left projection compatibility `X.idem * mat = mat`. -/
  left_mul : X.idem * mat = mat
  /-- Right projection compatibility `mat * Y.idem = mat`. -/
  right_mul : mat * Y.idem = mat

section CategoryStructure

variable {R : Type} [Ring R]

instance instSmallCategoryProjSmallObj : SmallCategory (ProjSmallObj R) where
  Hom X Y := ProjSmallHom X Y
  id X := ⟨X.idem, X.idem_mul, X.idem_mul⟩
  comp f g :=
    ⟨f.mat * g.mat,
      by rw [← Matrix.mul_assoc, f.left_mul],
      by rw [Matrix.mul_assoc, g.right_mul]⟩
  id_comp f := ProjSmallHom.ext f.left_mul
  comp_id f := ProjSmallHom.ext f.right_mul
  assoc f g h := ProjSmallHom.ext (Matrix.mul_assoc f.mat g.mat h.mat)

/-- Extensionality for morphisms `f g : X ⟶ Y` in `ProjSmallObj R`. -/
@[ext]
theorem projSmall_hom_ext {X Y : ProjSmallObj R} {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g :=
  ProjSmallHom.ext h

/-- Matrix of the identity morphism on `X : ProjSmallObj R`. -/
@[simp]
theorem id_mat (X : ProjSmallObj R) : (𝟙 X : X ⟶ X).mat = X.idem := rfl

/-- Matrix of the composition `f ≫ g` in `ProjSmallObj R`. -/
@[simp]
theorem comp_mat {X Y Z : ProjSmallObj R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = f.mat * g.mat := rfl

private theorem mat_mul_nsmul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (k : ℕ) : A * (k • B) = k • (A * B) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Matrix.mul_add, ih, succ_nsmul]

private theorem mat_nsmul_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (k : ℕ) : (k • A) * B = k • (A * B) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Matrix.add_mul, ih, succ_nsmul]

private theorem mat_mul_zsmul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (k : ℤ) : A * (k • B) = k • (A * B) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact mat_mul_nsmul A B n
  | negSucc n =>
    simp only [negSucc_zsmul, Matrix.mul_neg]
    exact congrArg Neg.neg (mat_mul_nsmul A B (n + 1))

private theorem mat_zsmul_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (k : ℤ) : (k • A) * B = k • (A * B) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact mat_nsmul_mul A B n
  | negSucc n =>
    simp only [negSucc_zsmul, Matrix.neg_mul]
    exact congrArg Neg.neg (mat_nsmul_mul A B (n + 1))

instance instAddCommGroupProjSmallHom (X Y : ProjSmallObj R) :
    AddCommGroup (X ⟶ Y) where
  zero := ⟨0, Matrix.mul_zero _, Matrix.zero_mul _⟩
  add f g :=
    ⟨f.mat + g.mat,
      by rw [Matrix.mul_add, f.left_mul, g.left_mul],
      by rw [Matrix.add_mul, f.right_mul, g.right_mul]⟩
  neg f :=
    ⟨-f.mat,
      by rw [Matrix.mul_neg, f.left_mul],
      by rw [Matrix.neg_mul, f.right_mul]⟩
  sub f g :=
    ⟨f.mat - g.mat,
      by rw [Matrix.mul_sub, f.left_mul, g.left_mul],
      by rw [Matrix.sub_mul, f.right_mul, g.right_mul]⟩
  nsmul k f :=
    ⟨k • f.mat,
      by rw [mat_mul_nsmul, f.left_mul],
      by rw [mat_nsmul_mul, f.right_mul]⟩
  zsmul k f :=
    ⟨k • f.mat,
      by rw [mat_mul_zsmul, f.left_mul],
      by rw [mat_zsmul_mul, f.right_mul]⟩
  nsmul_zero _ := ProjSmallHom.ext (zero_nsmul _)
  nsmul_succ _ _ := ProjSmallHom.ext (succ_nsmul _ _)
  zsmul_zero' _ := ProjSmallHom.ext (zero_zsmul _)
  zsmul_succ' n f := ProjSmallHom.ext (by
    change ((n + 1 : ℕ) : ℤ) • f.mat = (n : ℤ) • f.mat + f.mat
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n f := ProjSmallHom.ext (by
    change Int.negSucc n • f.mat = -(((n + 1 : ℕ) : ℤ) • f.mat)
    rw [negSucc_zsmul, natCast_zsmul])
  add_assoc _ _ _ := ProjSmallHom.ext (add_assoc _ _ _)
  zero_add _ := ProjSmallHom.ext (zero_add _)
  add_zero _ := ProjSmallHom.ext (add_zero _)
  neg_add_cancel _ := ProjSmallHom.ext (neg_add_cancel _)
  add_comm _ _ := ProjSmallHom.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ProjSmallHom.ext (sub_eq_add_neg _ _)

/-- Matrix of the zero morphism in `ProjSmallObj R`. -/
@[simp]
theorem zero_mat (X Y : ProjSmallObj R) : (0 : X ⟶ Y).mat = 0 := rfl

/-- Matrix of the sum of two morphisms in `ProjSmallObj R`. -/
@[simp]
theorem add_mat {X Y : ProjSmallObj R} (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

/-- Matrix of the negation of a morphism in `ProjSmallObj R`. -/
@[simp]
theorem neg_mat {X Y : ProjSmallObj R} (f : X ⟶ Y) : (-f).mat = -f.mat := rfl

instance instPreadditiveProjSmallObj : Preadditive (ProjSmallObj R) where
  homGroup X Y := instAddCommGroupProjSmallHom X Y
  add_comp _ _ _ f g h := ProjSmallHom.ext (Matrix.add_mul f.mat g.mat h.mat)
  comp_add _ _ _ f g h := ProjSmallHom.ext (Matrix.mul_add f.mat g.mat h.mat)

end CategoryStructure

section ZeroObject

variable (R : Type) [Ring R]

/-- Canonical zero object `(0, 0)` of `ProjSmallObj R`. -/
@[expose] def projZero : ProjSmallObj R where
  rank := 0
  idem := 0
  idem_mul := Matrix.mul_zero 0

/-- `projZero R` is a categorical zero object. -/
theorem isZero_projZero : IsZero (projZero R) := by
  refine ⟨fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
  · apply projSmall_hom_ext
    ext i j
    exact Fin.elim0 i
  · apply projSmall_hom_ext
    ext i j
    exact Fin.elim0 j

end ZeroObject

section DirectSum

variable {R : Type} [Ring R]

instance instHasZeroObjectProjSmallObj : HasZeroObject (ProjSmallObj R) :=
  ⟨⟨projZero R, isZero_projZero R⟩⟩

/-! ### Section 2: Block Direct Sum, Biproducts, and Symmetric Monoidal Structure -/

/-- Underlying block-diagonal idempotent matrix of `projSum X Y`. -/
@[expose] def projSumIdem (X Y : ProjSmallObj R) :
    Matrix (Fin (X.rank + Y.rank)) (Fin (X.rank + Y.rank)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X.idem 0 0 Y.idem)

/-- Canonical block-diagonal direct sum `X ⊕ Y` in `ProjSmallObj R`. -/
@[expose] def projSum (X Y : ProjSmallObj R) : ProjSmallObj R where
  rank := X.rank + Y.rank
  idem := projSumIdem X Y
  idem_mul := by
    simp [projSumIdem, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, X.idem_mul, Y.idem_mul]

/-- Rank of `projSum X Y`. -/
@[simp]
theorem projSum_rank (X Y : ProjSmallObj R) : (projSum X Y).rank = X.rank + Y.rank := rfl

private def projInlMat (X Y : ProjSmallObj R) : Matrix (Fin (X.rank + Y.rank)) (Fin X.rank) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i with
    | Sum.inl i' => X.idem i' j
    | Sum.inr _ => 0

private def projInrMat (X Y : ProjSmallObj R) : Matrix (Fin (X.rank + Y.rank)) (Fin Y.rank) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i with
    | Sum.inl _ => 0
    | Sum.inr i' => Y.idem i' j

private def projFstMat (X Y : ProjSmallObj R) : Matrix (Fin X.rank) (Fin (X.rank + Y.rank)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl j' => X.idem i j'
    | Sum.inr _ => 0

private def projSndMat (X Y : ProjSmallObj R) : Matrix (Fin Y.rank) (Fin (X.rank + Y.rank)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl _ => 0
    | Sum.inr j' => Y.idem i j'

private theorem projSumIdem_mul_inl (X Y : ProjSmallObj R) :
    projSumIdem X Y * projInlMat X Y = projInlMat X Y := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases i with
  | inl i' =>
    simp only [projSumIdem, projInlMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun X.idem_mul i') j
  | inr i' =>
    simp [projSumIdem, projInlMat, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem projInlMat_mul_idem (X Y : ProjSmallObj R) :
    projInlMat X Y * X.idem = projInlMat X Y := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Matrix.mul_apply]
  cases i with
  | inl i' =>
    simp only [projInlMat, Matrix.of_apply, Equiv.symm_apply_apply]
    exact congrFun (congrFun X.idem_mul i') j
  | inr i' =>
    simp [projInlMat]

private theorem projSumIdem_mul_inr (X Y : ProjSmallObj R) :
    projSumIdem X Y * projInrMat X Y = projInrMat X Y := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases i with
  | inl i' =>
    simp [projSumIdem, projInrMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  | inr i' =>
    simp only [projSumIdem, projInrMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact congrFun (congrFun Y.idem_mul i') j

private theorem projInrMat_mul_idem (X Y : ProjSmallObj R) :
    projInrMat X Y * Y.idem = projInrMat X Y := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Matrix.mul_apply]
  cases i with
  | inl i' =>
    simp [projInrMat]
  | inr i' =>
    simp only [projInrMat, Matrix.of_apply, Equiv.symm_apply_apply]
    exact congrFun (congrFun Y.idem_mul i') j

private theorem idem_mul_projFstMat (X Y : ProjSmallObj R) :
    X.idem * projFstMat X Y = projFstMat X Y := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.mul_apply]
  cases j with
  | inl j' =>
    simp only [projFstMat, Matrix.of_apply, Equiv.symm_apply_apply]
    exact congrFun (congrFun X.idem_mul i) j'
  | inr j' =>
    simp [projFstMat]

private theorem projFstMat_mul_idem (X Y : ProjSmallObj R) :
    projFstMat X Y * projSumIdem X Y = projFstMat X Y := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases j with
  | inl j' =>
    simp only [projSumIdem, projFstMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun X.idem_mul i) j'
  | inr j' =>
    simp [projSumIdem, projFstMat, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem idem_mul_projSndMat (X Y : ProjSmallObj R) :
    Y.idem * projSndMat X Y = projSndMat X Y := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.mul_apply]
  cases j with
  | inl j' =>
    simp [projSndMat]
  | inr j' =>
    simp only [projSndMat, Matrix.of_apply, Equiv.symm_apply_apply]
    exact congrFun (congrFun Y.idem_mul i) j'

private theorem projSndMat_mul_idem (X Y : ProjSmallObj R) :
    projSndMat X Y * projSumIdem X Y = projSndMat X Y := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases j with
  | inl j' =>
    simp [projSumIdem, projSndMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  | inr j' =>
    simp only [projSumIdem, projSndMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact congrFun (congrFun Y.idem_mul i) j'

/-- Left inclusion `X ⟶ projSum X Y`. -/
def projInl (X Y : ProjSmallObj R) : X ⟶ projSum X Y :=
  ⟨projFstMat X Y, idem_mul_projFstMat X Y, projFstMat_mul_idem X Y⟩

/-- Right inclusion `Y ⟶ projSum X Y`. -/
def projInr (X Y : ProjSmallObj R) : Y ⟶ projSum X Y :=
  ⟨projSndMat X Y, idem_mul_projSndMat X Y, projSndMat_mul_idem X Y⟩

/-- Left projection `projSum X Y ⟶ X`. -/
def projFst (X Y : ProjSmallObj R) : projSum X Y ⟶ X :=
  ⟨projInlMat X Y, projSumIdem_mul_inl X Y, projInlMat_mul_idem X Y⟩

/-- Right projection `projSum X Y ⟶ Y`. -/
def projSnd (X Y : ProjSmallObj R) : projSum X Y ⟶ Y :=
  ⟨projInrMat X Y, projSumIdem_mul_inr X Y, projInrMat_mul_idem X Y⟩

private theorem projFstMat_mul_projInlMat (X Y : ProjSmallObj R) :
    projFstMat X Y * projInlMat X Y = X.idem := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [projFstMat, projInlMat, Matrix.of_apply, Equiv.symm_apply_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact congrFun (congrFun X.idem_mul i) j

private theorem projSndMat_mul_projInlMat (X Y : ProjSmallObj R) :
    projSndMat X Y * projInlMat X Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [projSndMat, projInlMat]

private theorem projFstMat_mul_projInrMat (X Y : ProjSmallObj R) :
    projFstMat X Y * projInrMat X Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [projFstMat, projInrMat]

private theorem projSndMat_mul_projInrMat (X Y : ProjSmallObj R) :
    projSndMat X Y * projInrMat X Y = Y.idem := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [projSndMat, projInrMat, Matrix.of_apply, Equiv.symm_apply_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  exact congrFun (congrFun Y.idem_mul i) j

private theorem projInlMat_mul_projFstMat_add (X Y : ProjSmallObj R) :
    projInlMat X Y * projFstMat X Y + projInrMat X Y * projSndMat X Y = projSumIdem X Y := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  cases i with
  | inl i' =>
    cases j with
    | inl j' =>
      simp only [projInlMat, projFstMat, projInrMat, projSndMat, projSumIdem, Matrix.of_apply,
        Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      exact congrFun (congrFun X.idem_mul i') j'
    | inr j' =>
      simp [projInlMat, projFstMat, projInrMat, projSndMat, projSumIdem, Matrix.reindex_apply,
        Matrix.submatrix_apply]
  | inr i' =>
    cases j with
    | inl j' =>
      simp [projInlMat, projFstMat, projInrMat, projSndMat, projSumIdem, Matrix.reindex_apply,
        Matrix.submatrix_apply]
    | inr j' =>
      simp only [projInlMat, projFstMat, projInrMat, projSndMat, projSumIdem, Matrix.of_apply,
        Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      exact congrFun (congrFun Y.idem_mul i') j'

/-- `projInl X Y ≫ projFst X Y = 𝟙 X`. -/
@[simp]
theorem projInl_projFst (X Y : ProjSmallObj R) : projInl X Y ≫ projFst X Y = 𝟙 X :=
  ProjSmallHom.ext (projFstMat_mul_projInlMat X Y)

/-- `projInl X Y ≫ projSnd X Y = 0`. -/
@[simp]
theorem projInl_projSnd (X Y : ProjSmallObj R) : projInl X Y ≫ projSnd X Y = 0 :=
  ProjSmallHom.ext (projFstMat_mul_projInrMat X Y)

/-- `projInr X Y ≫ projFst X Y = 0`. -/
@[simp]
theorem projInr_projFst (X Y : ProjSmallObj R) : projInr X Y ≫ projFst X Y = 0 :=
  ProjSmallHom.ext (projSndMat_mul_projInlMat X Y)

/-- `projInr X Y ≫ projSnd X Y = 𝟙 Y`. -/
@[simp]
theorem projInr_projSnd (X Y : ProjSmallObj R) : projInr X Y ≫ projSnd X Y = 𝟙 Y :=
  ProjSmallHom.ext (projSndMat_mul_projInrMat X Y)

/-- Biproduct completeness identity `projFst ≫ projInl + projSnd ≫ projInr = 𝟙 (projSum X Y)`. -/
@[simp]
theorem projFst_projInl_add_projSnd_projInr (X Y : ProjSmallObj R) :
    projFst X Y ≫ projInl X Y + projSnd X Y ≫ projInr X Y = 𝟙 (projSum X Y) :=
  ProjSmallHom.ext (projInlMat_mul_projFstMat_add X Y)

/-- Binary biproduct data exhibiting `projSum X Y` as `X ⊞ Y`. -/
def projSumBinaryBicone (X Y : ProjSmallObj R) : BinaryBicone X Y where
  pt := projSum X Y
  fst := projFst X Y
  snd := projSnd X Y
  inl := projInl X Y
  inr := projInr X Y
  inl_fst := projInl_projFst X Y
  inl_snd := projInl_projSnd X Y
  inr_fst := projInr_projFst X Y
  inr_snd := projInr_projSnd X Y

/-- Extensionality for morphisms out of `projSum X Y`. -/
theorem projSum_hom_ext_left {X Y Z : ProjSmallObj R} {f g : projSum X Y ⟶ Z}
    (hl : projInl X Y ≫ f = projInl X Y ≫ g) (hr : projInr X Y ≫ f = projInr X Y ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← projFst_projInl_add_projSnd_projInr,
    Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, hl, hr]

/-- Extensionality for morphisms into `projSum X Y`. -/
theorem projSum_hom_ext_right {X Y Z : ProjSmallObj R} {f g : Z ⟶ projSum X Y}
    (hl : f ≫ projFst X Y = g ≫ projFst X Y) (hr : f ≫ projSnd X Y = g ≫ projSnd X Y) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← projFst_projInl_add_projSnd_projInr,
    Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, hl, hr]

instance instHasBinaryBiproductsProjSmallObj : HasBinaryBiproducts (ProjSmallObj R) where
  has_binary_biproduct X Y :=
    HasBinaryBiproduct.mk
      { bicone := projSumBinaryBicone X Y
        isBilimit :=
          { isLimit := BinaryFan.IsLimit.mk _
              (fun f g ↦ f ≫ projInl X Y + g ≫ projInr X Y)
              (fun f g ↦ by
                change (f ≫ projInl X Y + g ≫ projInr X Y) ≫ projFst X Y = f
                rw [Preadditive.add_comp, Category.assoc, Category.assoc, projInl_projFst,
                  projInr_projFst, Category.comp_id, Limits.comp_zero, add_zero])
              (fun f g ↦ by
                change (f ≫ projInl X Y + g ≫ projInr X Y) ≫ projSnd X Y = g
                rw [Preadditive.add_comp, Category.assoc, Category.assoc, projInl_projSnd,
                  projInr_projSnd, Category.comp_id, Limits.comp_zero, zero_add])
              (fun f g m hm₁ hm₂ ↦ projSum_hom_ext_right
                (by
                  change m ≫ projFst X Y = (f ≫ projInl X Y + g ≫ projInr X Y) ≫ projFst X Y
                  rw [Preadditive.add_comp, Category.assoc, Category.assoc, projInl_projFst,
                    projInr_projFst, Category.comp_id, Limits.comp_zero, add_zero]
                  exact hm₁)
                (by
                  change m ≫ projSnd X Y = (f ≫ projInl X Y + g ≫ projInr X Y) ≫ projSnd X Y
                  rw [Preadditive.add_comp, Category.assoc, Category.assoc, projInl_projSnd,
                    projInr_projSnd, Category.comp_id, Limits.comp_zero, zero_add]
                  exact hm₂))
            isColimit := BinaryCofan.IsColimit.mk _
              (fun f g ↦ projFst X Y ≫ f + projSnd X Y ≫ g)
              (fun f g ↦ by
                change projInl X Y ≫ (projFst X Y ≫ f + projSnd X Y ≫ g) = f
                rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, projInl_projFst,
                  projInl_projSnd, Category.id_comp, Limits.zero_comp, add_zero])
              (fun f g ↦ by
                change projInr X Y ≫ (projFst X Y ≫ f + projSnd X Y ≫ g) = g
                rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, projInr_projFst,
                  projInr_projSnd, Category.id_comp, Limits.zero_comp, zero_add])
              (fun f g m hm₁ hm₂ ↦ projSum_hom_ext_left
                (by
                  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, projInl_projFst,
                    projInl_projSnd, Category.id_comp, Limits.zero_comp, add_zero]
                  exact hm₁)
                (by
                  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, projInr_projFst,
                    projInr_projSnd, Category.id_comp, Limits.zero_comp, zero_add]
                  exact hm₂)) } }

/-- Block-diagonal direct sum of two morphisms `f : X₁ ⟶ X₂` and `g : Y₁ ⟶ Y₂`. -/
@[expose] def projSumMap {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projSum X₁ Y₁ ⟶ projSum X₂ Y₂ :=
  projFst X₁ Y₁ ≫ f ≫ projInl X₂ Y₂ + projSnd X₁ Y₁ ≫ g ≫ projInr X₂ Y₂

/-- `projInl ≫ projSumMap f g = f ≫ projInl`. -/
@[simp]
theorem projInl_projSumMap {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projInl X₁ Y₁ ≫ projSumMap f g = f ≫ projInl X₂ Y₂ := by
  simp only [projSumMap, Preadditive.comp_add, ← Category.assoc, projInl_projFst, projInl_projSnd,
    Category.id_comp, Limits.zero_comp, add_zero]

/-- `projInr ≫ projSumMap f g = g ≫ projInr`. -/
@[simp]
theorem projInr_projSumMap {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projInr X₁ Y₁ ≫ projSumMap f g = g ≫ projInr X₂ Y₂ := by
  simp only [projSumMap, Preadditive.comp_add, ← Category.assoc, projInr_projFst, projInr_projSnd,
    Category.id_comp, Limits.zero_comp, zero_add]

/-- `projSumMap f g ≫ projFst = projFst ≫ f`. -/
@[simp]
theorem projSumMap_projFst {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projSumMap f g ≫ projFst X₂ Y₂ = projFst X₁ Y₁ ≫ f := by
  rw [projSumMap, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, projInl_projFst, projInr_projFst, Category.comp_id, Limits.comp_zero,
    Limits.comp_zero, add_zero]

/-- `projSumMap f g ≫ projSnd = projSnd ≫ g`. -/
@[simp]
theorem projSumMap_projSnd {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projSumMap f g ≫ projSnd X₂ Y₂ = projSnd X₁ Y₁ ≫ g := by
  rw [projSumMap, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, projInl_projSnd, projInr_projSnd, Category.comp_id, Limits.comp_zero,
    Limits.comp_zero, zero_add]

/-- `projSumMap (𝟙 X) (𝟙 Y) = 𝟙 (projSum X Y)`. -/
@[simp]
theorem projSumMap_id (X Y : ProjSmallObj R) :
    projSumMap (𝟙 X) (𝟙 Y) = 𝟙 (projSum X Y) := by
  rw [projSumMap, Category.id_comp, Category.id_comp, projFst_projInl_add_projSnd_projInr]

/-- Functorial composition of `projSumMap`. -/
@[simp]
theorem projSumMap_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ProjSmallObj R}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    projSumMap f₁ g₁ ≫ projSumMap f₂ g₂ = projSumMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply projSum_hom_ext_left
  · rw [← Category.assoc, projInl_projSumMap, Category.assoc, projInl_projSumMap,
      projInl_projSumMap, Category.assoc]
  · rw [← Category.assoc, projInr_projSumMap, Category.assoc, projInr_projSumMap,
      projInr_projSumMap, Category.assoc]

/-- Direct sum of two isomorphisms in `ProjSmallObj R`. -/
@[expose] def projSumIso {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) :
    projSum X₁ Y₁ ≅ projSum X₂ Y₂ where
  hom := projSumMap e₁.hom e₂.hom
  inv := projSumMap e₁.inv e₂.inv
  hom_inv_id := by rw [projSumMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, projSumMap_id]
  inv_hom_id := by rw [projSumMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, projSumMap_id]

/-- Forward morphism of `projSumIso`. -/
@[simp]
theorem projSumIso_hom {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) :
    (projSumIso e₁ e₂).hom = projSumMap e₁.hom e₂.hom := rfl

/-- Inverse morphism of `projSumIso`. -/
@[simp]
theorem projSumIso_inv {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) :
    (projSumIso e₁ e₂).inv = projSumMap e₁.inv e₂.inv := rfl

/-- Faithfulness of left translation: `projSumMap f g = projSumMap f' g'` implies `f = f'` and
`g = g'`. -/
theorem projSumMap_inj {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} {f f' : X₁ ⟶ X₂} {g g' : Y₁ ⟶ Y₂}
    (h : projSumMap f g = projSumMap f' g') : f = f' ∧ g = g' := by
  constructor
  · calc
      f = projInl X₁ Y₁ ≫ projSumMap f g ≫ projFst X₂ Y₂ := by
        rw [projSumMap_projFst, ← Category.assoc, projInl_projFst, Category.id_comp]
      _ = projInl X₁ Y₁ ≫ projSumMap f' g' ≫ projFst X₂ Y₂ := by rw [h]
      _ = f' := by rw [projSumMap_projFst, ← Category.assoc, projInl_projFst, Category.id_comp]
  · calc
      g = projInr X₁ Y₁ ≫ projSumMap f g ≫ projSnd X₂ Y₂ := by
        rw [projSumMap_projSnd, ← Category.assoc, projInr_projSnd, Category.id_comp]
      _ = projInr X₁ Y₁ ≫ projSumMap f' g' ≫ projSnd X₂ Y₂ := by rw [h]
      _ = g' := by rw [projSumMap_projSnd, ← Category.assoc, projInr_projSnd, Category.id_comp]

/-- Left unitor `projSum (projZero R) X ≅ X`. -/
def projZeroLeftIso (X : ProjSmallObj R) : projSum (projZero R) X ≅ X where
  hom := projSnd (projZero R) X
  inv := projInr (projZero R) X
  hom_inv_id := by
    apply projSum_hom_ext_left
    · exact (isZero_projZero R).eq_of_src _ _
    · rw [← Category.assoc, projInr_projSnd, Category.id_comp, Category.comp_id]
  inv_hom_id := projInr_projSnd (projZero R) X

/-- Right unitor `projSum X (projZero R) ≅ X`. -/
def projZeroRightIso (X : ProjSmallObj R) : projSum X (projZero R) ≅ X where
  hom := projFst X (projZero R)
  inv := projInl X (projZero R)
  hom_inv_id := by
    apply projSum_hom_ext_left
    · rw [← Category.assoc, projInl_projFst, Category.id_comp, Category.comp_id]
    · exact (isZero_projZero R).eq_of_src _ _
  inv_hom_id := projInl_projFst X (projZero R)

/-- Symmetry braiding `projSum X Y ≅ projSum Y X`. -/
def projSwapIso (X Y : ProjSmallObj R) : projSum X Y ≅ projSum Y X where
  hom := projFst X Y ≫ projInr Y X + projSnd X Y ≫ projInl Y X
  inv := projFst Y X ≫ projInr X Y + projSnd Y X ≫ projInl X Y
  hom_inv_id := by
    apply projSum_hom_ext_left
    · simp only [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp, projInl_projFst,
        projInl_projSnd, projInr_projFst, projInr_projSnd, Category.id_comp, Category.comp_id,
        Limits.zero_comp, add_zero, zero_add]
    · simp only [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp, projInl_projFst,
        projInl_projSnd, projInr_projFst, projInr_projSnd, Category.id_comp, Category.comp_id,
        Limits.zero_comp, add_zero, zero_add]
  inv_hom_id := by
    apply projSum_hom_ext_left
    · simp only [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp, projInl_projFst,
        projInl_projSnd, projInr_projFst, projInr_projSnd, Category.id_comp, Category.comp_id,
        Limits.zero_comp, add_zero, zero_add]
    · simp only [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp, projInl_projFst,
        projInl_projSnd, projInr_projFst, projInr_projSnd, Category.id_comp, Category.comp_id,
        Limits.zero_comp, add_zero, zero_add]

/-- `projInl X Y ≫ (projSwapIso X Y).hom = projInr Y X`. -/
@[simp]
theorem projInl_projSwapIso_hom (X Y : ProjSmallObj R) :
    projInl X Y ≫ (projSwapIso X Y).hom = projInr Y X := by
  simp only [projSwapIso, Preadditive.comp_add, ← Category.assoc, projInl_projFst, projInl_projSnd,
    Category.id_comp, Limits.zero_comp, add_zero]

/-- `projInr X Y ≫ (projSwapIso X Y).hom = projInl Y X`. -/
@[simp]
theorem projInr_projSwapIso_hom (X Y : ProjSmallObj R) :
    projInr X Y ≫ (projSwapIso X Y).hom = projInl Y X := by
  simp only [projSwapIso, Preadditive.comp_add, ← Category.assoc, projInr_projFst, projInr_projSnd,
    Category.id_comp, Limits.zero_comp, zero_add]

/-- `(projSwapIso X Y).hom ≫ projFst Y X = projSnd X Y`. -/
@[simp]
theorem projSwapIso_hom_projFst (X Y : ProjSmallObj R) :
    (projSwapIso X Y).hom ≫ projFst Y X = projSnd X Y := by
  simp only [projSwapIso, Preadditive.add_comp, Category.assoc, projInr_projFst, projInl_projFst,
    Limits.comp_zero, zero_add, Category.comp_id]

/-- `(projSwapIso X Y).hom ≫ projSnd Y X = projFst X Y`. -/
@[simp]
theorem projSwapIso_hom_projSnd (X Y : ProjSmallObj R) :
    (projSwapIso X Y).hom ≫ projSnd Y X = projFst X Y := by
  simp only [projSwapIso, Preadditive.add_comp, Category.assoc, projInr_projSnd, projInl_projSnd,
    Category.comp_id, Limits.comp_zero, add_zero]

private theorem projInl_projFst_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R) (h : X ⟶ Z) :
    projInl X Y ≫ projFst X Y ≫ h = h := by
  rw [← Category.assoc, projInl_projFst, Category.id_comp]

private theorem projInl_projSnd_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R) (h : Y ⟶ Z) :
    projInl X Y ≫ projSnd X Y ≫ h = 0 := by
  rw [← Category.assoc, projInl_projSnd, Limits.zero_comp]

private theorem projInr_projFst_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R) (h : X ⟶ Z) :
    projInr X Y ≫ projFst X Y ≫ h = 0 := by
  rw [← Category.assoc, projInr_projFst, Limits.zero_comp]

private theorem projInr_projSnd_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R) (h : Y ⟶ Z) :
    projInr X Y ≫ projSnd X Y ≫ h = h := by
  rw [← Category.assoc, projInr_projSnd, Category.id_comp]

/-- Associator `projSum (projSum X Y) Z ≅ projSum X (projSum Y Z)`. -/
def projAssocIso (X Y Z : ProjSmallObj R) :
    projSum (projSum X Y) Z ≅ projSum X (projSum Y Z) where
  hom :=
    projFst (projSum X Y) Z ≫ projFst X Y ≫ projInl X (projSum Y Z) +
      projFst (projSum X Y) Z ≫ projSnd X Y ≫ projInl Y Z ≫ projInr X (projSum Y Z) +
      projSnd (projSum X Y) Z ≫ projInr Y Z ≫ projInr X (projSum Y Z)
  inv :=
    projFst X (projSum Y Z) ≫ projInl X Y ≫ projInl (projSum X Y) Z +
      projSnd X (projSum Y Z) ≫ projFst Y Z ≫ projInr X Y ≫ projInl (projSum X Y) Z +
      projSnd X (projSum Y Z) ≫ projSnd Y Z ≫ projInr (projSum X Y) Z
  hom_inv_id := by
    apply projSum_hom_ext_left
    · apply projSum_hom_ext_left
      · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          projInl_projFst_assoc, projInl_projSnd_assoc, Limits.comp_zero, add_zero,
          Category.comp_id]
      · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          projInl_projFst_assoc, projInl_projSnd_assoc, projInr_projFst_assoc,
          projInr_projSnd_assoc, Limits.comp_zero, add_zero, zero_add, Category.comp_id]
    · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        projInr_projFst_assoc, projInr_projSnd_assoc, Limits.comp_zero, zero_add, Category.comp_id]
  inv_hom_id := by
    apply projSum_hom_ext_left
    · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        projInl_projFst_assoc, projInl_projSnd_assoc, Limits.comp_zero, add_zero, Category.comp_id]
    · apply projSum_hom_ext_left
      · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          projInl_projFst_assoc, projInl_projSnd_assoc, projInr_projFst_assoc,
          projInr_projSnd_assoc, Limits.comp_zero, add_zero, zero_add, Category.comp_id]
      · simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          projInr_projFst_assoc, projInr_projSnd_assoc, Limits.comp_zero, zero_add,
          Category.comp_id]

/-- Action of `(projAssocIso X Y Z).hom` on the first summand `X`. -/
@[simp]
theorem projInl_projInl_projAssocIso_hom (X Y Z : ProjSmallObj R) :
    projInl X Y ≫ projInl (projSum X Y) Z ≫ (projAssocIso X Y Z).hom =
      projInl X (projSum Y Z) := by
  simp only [projAssocIso, Preadditive.comp_add, projInl_projFst_assoc, projInl_projSnd_assoc,
    add_zero]

/-- Action of `(projAssocIso X Y Z).hom` on the middle summand `Y`. -/
@[simp]
theorem projInr_projInl_projAssocIso_hom (X Y Z : ProjSmallObj R) :
    projInr X Y ≫ projInl (projSum X Y) Z ≫ (projAssocIso X Y Z).hom =
      projInl Y Z ≫ projInr X (projSum Y Z) := by
  simp only [projAssocIso, Preadditive.comp_add, projInl_projFst_assoc, projInl_projSnd_assoc,
    projInr_projFst_assoc, projInr_projSnd_assoc, add_zero, zero_add]

/-- Action of `(projAssocIso X Y Z).hom` on the third summand `Z`. -/
@[simp]
theorem projInr_projAssocIso_hom (X Y Z : ProjSmallObj R) :
    projInr (projSum X Y) Z ≫ (projAssocIso X Y Z).hom =
      projInr Y Z ≫ projInr X (projSum Y Z) := by
  simp only [projAssocIso, Preadditive.comp_add, projInr_projFst_assoc, projInr_projSnd_assoc,
    zero_add]

private theorem projInl_projSumMap_assoc {X₁ X₂ Y₁ Y₂ Z : ProjSmallObj R}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : projSum X₂ Y₂ ⟶ Z) :
    projInl X₁ Y₁ ≫ projSumMap f g ≫ h = f ≫ projInl X₂ Y₂ ≫ h := by
  rw [← Category.assoc, projInl_projSumMap, Category.assoc]

private theorem projInr_projSumMap_assoc {X₁ X₂ Y₁ Y₂ Z : ProjSmallObj R}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : projSum X₂ Y₂ ⟶ Z) :
    projInr X₁ Y₁ ≫ projSumMap f g ≫ h = g ≫ projInr X₂ Y₂ ≫ h := by
  rw [← Category.assoc, projInr_projSumMap, Category.assoc]

private theorem projInl_projSwapIso_hom_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R)
    (h : projSum Y X ⟶ Z) :
    projInl X Y ≫ (projSwapIso X Y).hom ≫ h = projInr Y X ≫ h := by
  rw [← Category.assoc, projInl_projSwapIso_hom]

private theorem projInr_projSwapIso_hom_assoc {Z : ProjSmallObj R} (X Y : ProjSmallObj R)
    (h : projSum Y X ⟶ Z) :
    projInr X Y ≫ (projSwapIso X Y).hom ≫ h = projInl Y X ≫ h := by
  rw [← Category.assoc, projInr_projSwapIso_hom]

private theorem projInl_projInl_projAssocIso_hom_assoc {W : ProjSmallObj R}
    (X Y Z : ProjSmallObj R) (h : projSum X (projSum Y Z) ⟶ W) :
    projInl X Y ≫ projInl (projSum X Y) Z ≫ (projAssocIso X Y Z).hom ≫ h =
      projInl X (projSum Y Z) ≫ h := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc (projInl X Y),
    projInl_projInl_projAssocIso_hom]

private theorem projInr_projInl_projAssocIso_hom_assoc {W : ProjSmallObj R}
    (X Y Z : ProjSmallObj R) (h : projSum X (projSum Y Z) ⟶ W) :
    projInr X Y ≫ projInl (projSum X Y) Z ≫ (projAssocIso X Y Z).hom ≫ h =
      projInl Y Z ≫ projInr X (projSum Y Z) ≫ h := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc (projInr X Y),
    projInr_projInl_projAssocIso_hom, Category.assoc]

private theorem projInr_projAssocIso_hom_assoc {W : ProjSmallObj R}
    (X Y Z : ProjSmallObj R) (h : projSum X (projSum Y Z) ⟶ W) :
    projInr (projSum X Y) Z ≫ (projAssocIso X Y Z).hom ≫ h =
      projInr Y Z ≫ projInr X (projSum Y Z) ≫ h := by
  rw [← Category.assoc, projInr_projAssocIso_hom, Category.assoc]

/-- Naturality of `projZeroLeftIso`. -/
theorem projZeroLeftIso_hom_naturality {X Y : ProjSmallObj R} (f : X ⟶ Y) :
    projSumMap (𝟙 (projZero R)) f ≫ (projZeroLeftIso Y).hom =
      (projZeroLeftIso X).hom ≫ f :=
  projSumMap_projSnd (𝟙 (projZero R)) f

/-- Naturality of `projZeroRightIso`. -/
theorem projZeroRightIso_hom_naturality {X Y : ProjSmallObj R} (f : X ⟶ Y) :
    projSumMap f (𝟙 (projZero R)) ≫ (projZeroRightIso Y).hom =
      (projZeroRightIso X).hom ≫ f :=
  projSumMap_projFst f (𝟙 (projZero R))

/-- Naturality of `projSwapIso`. -/
theorem projSwapIso_hom_naturality {X₁ X₂ Y₁ Y₂ : ProjSmallObj R} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    projSumMap f g ≫ (projSwapIso X₂ Y₂).hom =
      (projSwapIso X₁ Y₁).hom ≫ projSumMap g f := by
  apply projSum_hom_ext_left
  · simp only [projInl_projSumMap_assoc, projInl_projSwapIso_hom, projInl_projSwapIso_hom_assoc,
      projInr_projSumMap]
  · simp only [projInr_projSumMap_assoc, projInr_projSwapIso_hom, projInr_projSwapIso_hom_assoc,
      projInl_projSumMap]

/-- Naturality of `projAssocIso`. -/
theorem projAssocIso_hom_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ProjSmallObj R}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    projSumMap (projSumMap f g) h ≫ (projAssocIso X₂ Y₂ Z₂).hom =
      (projAssocIso X₁ Y₁ Z₁).hom ≫ projSumMap f (projSumMap g h) := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · simp only [projInl_projSumMap_assoc, projInl_projInl_projAssocIso_hom,
        projInl_projInl_projAssocIso_hom_assoc, projInl_projSumMap]
    · simp only [projInr_projSumMap_assoc, projInl_projSumMap_assoc,
        projInr_projInl_projAssocIso_hom, projInr_projInl_projAssocIso_hom_assoc,
        projInr_projSumMap]
  · simp only [projInr_projSumMap_assoc, projInr_projAssocIso_hom,
      projInr_projAssocIso_hom_assoc, projInr_projSumMap]

/-- Pentagon coherence for `projAssocIso`. -/
theorem projAssocIso_pentagon (W X Y Z : ProjSmallObj R) :
    projSumMap (projAssocIso W X Y).hom (𝟙 Z) ≫
        (projAssocIso W (projSum X Y) Z).hom ≫
        projSumMap (𝟙 W) (projAssocIso X Y Z).hom =
      (projAssocIso (projSum W X) Y Z).hom ≫
        (projAssocIso W X (projSum Y Z)).hom := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · apply projSum_hom_ext_left
      · simp only [projInl_projSumMap_assoc, projInl_projInl_projAssocIso_hom_assoc,
          projInl_projInl_projAssocIso_hom, projInl_projSumMap, Category.id_comp]
      · simp only [projInl_projSumMap_assoc, projInr_projInl_projAssocIso_hom_assoc,
          projInl_projInl_projAssocIso_hom_assoc]
        rw [projInr_projSumMap, projInl_projInl_projAssocIso_hom_assoc,
          projInr_projInl_projAssocIso_hom]
    · simp only [projInl_projSumMap_assoc, projInr_projAssocIso_hom_assoc,
        projInr_projInl_projAssocIso_hom_assoc, projInr_projSumMap,
        projInr_projAssocIso_hom]
  · simp only [projInr_projSumMap_assoc, projInr_projAssocIso_hom_assoc,
      projInr_projAssocIso_hom, projInr_projSumMap, Category.id_comp]

/-- Triangle coherence for `projAssocIso`, `projZeroRightIso`, and `projZeroLeftIso`. -/
theorem projAssocIso_triangle (X Y : ProjSmallObj R) :
    (projAssocIso X (projZero R) Y).hom ≫ projSumMap (𝟙 X) (projZeroLeftIso Y).hom =
      projSumMap (projZeroRightIso X).hom (𝟙 Y) := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · simp only [projInl_projInl_projAssocIso_hom_assoc, projInl_projSumMap,
        projZeroRightIso, projInl_projFst_assoc, Category.id_comp]
    · exact (isZero_projZero R).eq_of_src _ _
  · simp only [projInr_projAssocIso_hom_assoc, projInr_projSumMap,
      projZeroLeftIso, projInr_projSnd_assoc, Category.id_comp]

/-- Left unitor coherence with `projAssocIso`. -/
theorem projAssocIso_zero_left (X Y : ProjSmallObj R) :
    (projAssocIso (projZero R) X Y).hom ≫ (projZeroLeftIso (projSum X Y)).hom =
      projSumMap (projZeroLeftIso X).hom (𝟙 Y) := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · exact (isZero_projZero R).eq_of_src _ _
    · simp only [projInr_projInl_projAssocIso_hom_assoc, projZeroLeftIso, projInr_projSnd,
        projInr_projSnd_assoc, projInl_projSumMap, Category.comp_id]
  · simp only [projInr_projAssocIso_hom_assoc, projZeroLeftIso, projInr_projSnd,
      Category.comp_id, projInr_projSumMap, Category.id_comp]

/-- Right unitor coherence with `projAssocIso`. -/
theorem projAssocIso_zero_right (X Y : ProjSmallObj R) :
    (projAssocIso X Y (projZero R)).hom ≫ projSumMap (𝟙 X) (projZeroRightIso Y).hom =
      (projZeroRightIso (projSum X Y)).hom := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · simp only [projInl_projInl_projAssocIso_hom_assoc, projInl_projSumMap,
        Category.id_comp, projZeroRightIso, projInl_projFst, Category.comp_id]
    · simp only [projInr_projInl_projAssocIso_hom_assoc, projInr_projSumMap,
        projZeroRightIso, projInl_projFst_assoc, projInl_projFst, Category.comp_id]
  · exact (isZero_projZero R).eq_of_src _ _

/-- Symmetry involution `(projSwapIso X Y).hom ≫ (projSwapIso Y X).hom = 𝟙 (projSum X Y)`. -/
@[simp]
theorem projSwapIso_hom_comp_self (X Y : ProjSmallObj R) :
    (projSwapIso X Y).hom ≫ (projSwapIso Y X).hom = 𝟙 (projSum X Y) :=
  (projSwapIso X Y).hom_inv_id

/-- Unitor-braiding compatibility. -/
theorem projSwapIso_zero_left (X : ProjSmallObj R) :
    (projSwapIso (projZero R) X).hom ≫ (projZeroRightIso X).hom =
      (projZeroLeftIso X).hom := by
  apply projSum_hom_ext_left
  · exact (isZero_projZero R).eq_of_src _ _
  · rw [← Category.assoc, projInr_projSwapIso_hom, projZeroRightIso, projZeroLeftIso,
      projInl_projFst, projInr_projSnd]

/-- Hexagon coherence for `projAssocIso` and `projSwapIso`. -/
theorem projSwapIso_hexagon (X Y Z : ProjSmallObj R) :
    (projAssocIso X Y Z).hom ≫ (projSwapIso X (projSum Y Z)).hom ≫
        (projAssocIso Y Z X).hom =
      projSumMap (projSwapIso X Y).hom (𝟙 Z) ≫ (projAssocIso Y X Z).hom ≫
        projSumMap (𝟙 Y) (projSwapIso X Z).hom := by
  apply projSum_hom_ext_left
  · apply projSum_hom_ext_left
    · simp only [projInl_projInl_projAssocIso_hom_assoc, projInl_projSwapIso_hom_assoc,
        projInr_projAssocIso_hom, projInl_projSumMap_assoc,
        projInr_projInl_projAssocIso_hom_assoc, projInr_projSumMap]
    · simp only [projInr_projInl_projAssocIso_hom_assoc, projInr_projSwapIso_hom_assoc,
        projInl_projInl_projAssocIso_hom, projInl_projSumMap_assoc,
        projInl_projInl_projAssocIso_hom_assoc, projInl_projSumMap, Category.id_comp]
  · simp only [projInr_projAssocIso_hom_assoc, projInr_projSwapIso_hom_assoc,
      projInr_projInl_projAssocIso_hom, projInr_projSumMap_assoc, projInr_projSumMap,
      Category.id_comp]

/-! ### Section 3: Free Objects, `GL (Fin n) R`, and Explicit Complements -/

end DirectSum

section FreeObjects

variable (R : Type) [Ring R]

/-- Free module `R^n` in `ProjSmallObj R`, represented by the `n × n` identity matrix. -/
@[expose] def freeObj (n : ℕ) : ProjSmallObj R where
  rank := n
  idem := 1
  idem_mul := Matrix.one_mul 1

/-- `freeObj R 0` is isomorphic to `projZero R`. -/
def freeObjZeroIso : freeObj R 0 ≅ projZero R where
  hom := 0
  inv := 0
  hom_inv_id := by
    apply projSmall_hom_ext
    ext i j
    exact Fin.elim0 i
  inv_hom_id := (isZero_projZero R).eq_of_src _ _

end FreeObjects

section FreeAndComplements

variable {R : Type} [Ring R]

/-- Rank of `freeObj R n`. -/
@[simp]
theorem freeObj_rank (n : ℕ) : (freeObj R n).rank = n := rfl

/-- Idempotent of `freeObj R n`. -/
@[simp]
theorem freeObj_idem (n : ℕ) : (freeObj R n).idem = 1 := rfl

private theorem freeObj_fromBlocks_one (m n : ℕ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0
        (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem one_mul_freeObj_fromBlocks_one (m n : ℕ) :
    (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0
          (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
  rw [freeObj_fromBlocks_one, Matrix.one_mul]

private theorem freeObj_fromBlocks_one_mul_one (m n : ℕ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0
        (1 : Matrix (Fin n) (Fin n) R)) *
      (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) = 1 := by
  rw [freeObj_fromBlocks_one, Matrix.mul_one]

private theorem one_mul_one_eq_freeObj_fromBlocks (m n : ℕ) :
    (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) * 1 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0
          (1 : Matrix (Fin n) (Fin n) R)) := by
  rw [Matrix.one_mul, freeObj_fromBlocks_one]

/-- Canonical isomorphism `projSum (freeObj R m) (freeObj R n) ≅ freeObj R (m + n)` whose
underlying matrix is the identity. -/
def freeObjSumIso (m n : ℕ) :
    projSum (freeObj R m) (freeObj R n) ≅ freeObj R (m + n) where
  hom := ⟨(1 : Matrix (Fin (m + n)) (Fin (m + n)) R),
    freeObj_fromBlocks_one_mul_one m n, Matrix.mul_one _⟩
  inv := ⟨(1 : Matrix (Fin (m + n)) (Fin (m + n)) R),
    Matrix.one_mul _, one_mul_freeObj_fromBlocks_one m n⟩
  hom_inv_id := ProjSmallHom.ext (one_mul_one_eq_freeObj_fromBlocks m n)
  inv_hom_id := ProjSmallHom.ext (Matrix.one_mul (1 : Matrix (Fin (m + n)) (Fin (m + n)) R))

/-- Explicit matrix of `freeObjSumIso`. -/
@[simp]
theorem freeObjSumIso_hom_mat (m n : ℕ) :
    (freeObjSumIso (R := R) m n).hom.mat = (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) := by
  rfl

/-- Explicit inverse matrix of `freeObjSumIso`. -/
@[simp]
theorem freeObjSumIso_inv_mat (m n : ℕ) :
    (freeObjSumIso (R := R) m n).inv.mat = (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) := by
  rfl

/-- Automorphism of `freeObj R n` induced by `u : GL (Fin n) R`. -/
@[expose] def freeObjAutOfGL {n : ℕ} (u : GL (Fin n) R) : freeObj R n ≅ freeObj R n where
  hom := ⟨u.val, Matrix.one_mul _, Matrix.mul_one _⟩
  inv := ⟨u.inv, Matrix.one_mul _, Matrix.mul_one _⟩
  hom_inv_id := ProjSmallHom.ext u.mul_inv
  inv_hom_id := ProjSmallHom.ext u.inv_mul

/-- Matrix of `(freeObjAutOfGL u).hom`. -/
@[simp]
theorem freeObjAutOfGL_hom_mat {n : ℕ} (u : GL (Fin n) R) :
    (freeObjAutOfGL u).hom.mat = u.val := rfl

/-- Multiplicative equivalence between `GL (Fin n) R` and `Aut (freeObj R n)`. -/
def glMulEquivAutFreeObj (n : ℕ) : GL (Fin n) R ≃* Aut (freeObj R n) where
  toFun u := Aut.of (freeObjAutOfGL u⁻¹)
  invFun e :=
    ⟨e.asIso.inv.mat, e.asIso.hom.mat,
      congrArg ProjSmallHom.mat e.asIso.inv_hom_id,
      congrArg ProjSmallHom.mat e.asIso.hom_inv_id⟩
  left_inv u := by
    ext i j
    rfl
  right_inv e := by
    apply Aut.ext
    apply Iso.ext
    apply projSmall_hom_ext
    rfl
  map_mul' u v := by
    apply Aut.ext
    apply Iso.ext
    apply projSmall_hom_ext
    rfl

private def freeInlMat (m k : ℕ) : Matrix (Fin (m + k)) (Fin m) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i with
    | Sum.inl i' => (1 : Matrix (Fin m) (Fin m) R) i' j
    | Sum.inr _ => 0

private def freeInrMat (m k : ℕ) : Matrix (Fin (m + k)) (Fin k) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i with
    | Sum.inl _ => 0
    | Sum.inr i' => (1 : Matrix (Fin k) (Fin k) R) i' j

private def freeFstMat (m k : ℕ) : Matrix (Fin m) (Fin (m + k)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl j' => (1 : Matrix (Fin m) (Fin m) R) i j'
    | Sum.inr _ => 0

private def freeSndMat (m k : ℕ) : Matrix (Fin k) (Fin (m + k)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl _ => 0
    | Sum.inr j' => (1 : Matrix (Fin k) (Fin k) R) i j'

private theorem stabilizeGL_mat_eq {m k : ℕ} (u : GL (Fin m) R) :
    (1 : Matrix (Fin (m + k)) (Fin (m + k)) R) *
        ((freeInlMat (R := R) m k * (u.val * freeFstMat (R := R) m k) +
          freeInrMat (R := R) m k * ((1 : Matrix (Fin k) (Fin k) R) *
            freeSndMat (R := R) m k)) * 1) =
      (TauCeti.stabilizeGL R (Nat.le_add_right m k) u).val := by
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i' =>
    cases j with
    | inl j' =>
      simp [freeInlMat, freeFstMat, freeInrMat, freeSndMat, Matrix.mul_apply, Matrix.one_apply,
        Matrix.submatrix_apply]
    | inr j' =>
      simp [freeInlMat, freeFstMat, freeInrMat, freeSndMat, Matrix.mul_apply,
        Matrix.submatrix_apply]
  | inr i' =>
    cases j with
    | inl j' =>
      simp [freeInlMat, freeFstMat, freeInrMat, freeSndMat, Matrix.mul_apply,
        Matrix.submatrix_apply]
    | inr j' =>
      simp [freeInlMat, freeFstMat, freeInrMat, freeSndMat, Matrix.mul_apply, Matrix.one_apply,
        Matrix.submatrix_apply]

private theorem mul_entry_congr {l₁ l₂ m₁ m₂ n₁ n₂ : ℕ} (hl : l₁ = l₂) (hm : m₁ = m₂)
    (hn : n₁ = n₂) (A : Matrix (Fin l₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin n₁) R)
    (A' : Matrix (Fin l₂) (Fin m₂) R) (B' : Matrix (Fin m₂) (Fin n₂) R)
    (hA : ∀ i k, A i k = A' (Fin.cast hl i) (Fin.cast hm k))
    (hB : ∀ k j, B k j = B' (Fin.cast hm k) (Fin.cast hn j)) (i : Fin l₁) (j : Fin n₁) :
    (A * B) i j = (A' * B') (Fin.cast hl i) (Fin.cast hn j) := by
  subst hl
  subst hm
  subst hn
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) (hA i k) (hB k j)

private theorem cast_finSumFin_inl {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂)
    (i : Fin m₁) :
    Fin.cast (congrArg₂ (· + ·) hm hk) (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (Fin.cast hm i)) := by
  subst hm
  subst hk
  rfl

private theorem cast_finSumFin_inr {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂)
    (i : Fin k₁) :
    Fin.cast (congrArg₂ (· + ·) hm hk) (finSumFinEquiv (Sum.inr i)) =
      finSumFinEquiv (Sum.inr (Fin.cast hk i)) := by
  subst hm
  subst hk
  rfl

private theorem projInlMat_free_apply (m k : ℕ)
    (x : Fin ((freeObj R m).rank + (freeObj R k).rank)) (y : Fin (freeObj R m).rank) :
    projInlMat (freeObj R m) (freeObj R k) x y =
      freeInlMat (R := R) m k
        (Fin.cast (congrArg₂ (· + ·) (freeObj_rank (R := R) m) (freeObj_rank (R := R) k)) x)
        (Fin.cast (freeObj_rank (R := R) m) y) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective x
  cases t with
  | inl i' =>
    rw [cast_finSumFin_inl (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) i']
    simp only [projInlMat, freeInlMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rfl
  | inr i' =>
    rw [cast_finSumFin_inr (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) i']
    simp only [projInlMat, freeInlMat, Matrix.of_apply, Equiv.symm_apply_apply]

private theorem projFstMat_free_apply (m k : ℕ)
    (x : Fin (freeObj R m).rank) (y : Fin ((freeObj R m).rank + (freeObj R k).rank)) :
    projFstMat (freeObj R m) (freeObj R k) x y =
      freeFstMat (R := R) m k (Fin.cast (freeObj_rank (R := R) m) x)
        (Fin.cast (congrArg₂ (· + ·) (freeObj_rank (R := R) m) (freeObj_rank (R := R) k)) y) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective y
  cases t with
  | inl j' =>
    rw [cast_finSumFin_inl (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) j']
    simp only [projFstMat, freeFstMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rfl
  | inr j' =>
    rw [cast_finSumFin_inr (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) j']
    simp only [projFstMat, freeFstMat, Matrix.of_apply, Equiv.symm_apply_apply]

private theorem projInrMat_free_apply (m k : ℕ)
    (x : Fin ((freeObj R m).rank + (freeObj R k).rank)) (y : Fin (freeObj R k).rank) :
    projInrMat (freeObj R m) (freeObj R k) x y =
      freeInrMat (R := R) m k
        (Fin.cast (congrArg₂ (· + ·) (freeObj_rank (R := R) m) (freeObj_rank (R := R) k)) x)
        (Fin.cast (freeObj_rank (R := R) k) y) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective x
  cases t with
  | inl i' =>
    rw [cast_finSumFin_inl (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) i']
    simp only [projInrMat, freeInrMat, Matrix.of_apply, Equiv.symm_apply_apply]
  | inr i' =>
    rw [cast_finSumFin_inr (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) i']
    simp only [projInrMat, freeInrMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rfl

private theorem projSndMat_free_apply (m k : ℕ)
    (x : Fin (freeObj R k).rank) (y : Fin ((freeObj R m).rank + (freeObj R k).rank)) :
    projSndMat (freeObj R m) (freeObj R k) x y =
      freeSndMat (R := R) m k (Fin.cast (freeObj_rank (R := R) k) x)
        (Fin.cast (congrArg₂ (· + ·) (freeObj_rank (R := R) m) (freeObj_rank (R := R) k)) y) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective y
  cases t with
  | inl j' =>
    rw [cast_finSumFin_inl (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) j']
    simp only [projSndMat, freeSndMat, Matrix.of_apply, Equiv.symm_apply_apply]
  | inr j' =>
    rw [cast_finSumFin_inr (freeObj_rank (R := R) m) (freeObj_rank (R := R) k) j']
    simp only [projSndMat, freeSndMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rfl

/-- Under `freeObjSumIso`, `projSumMap (freeObjAutOfGL u).hom (𝟙 (freeObj R k))` equals
`TauCeti.stabilizeGL`. -/
theorem freeObjSumIso_conj_stabilizeGL {m k : ℕ} (u : GL (Fin m) R) :
    (freeObjSumIso (R := R) m k).inv ≫
        projSumMap (freeObjAutOfGL u).hom (𝟙 (freeObj R k)) ≫
        (freeObjSumIso (R := R) m k).hom =
      (freeObjAutOfGL (TauCeti.stabilizeGL R (Nat.le_add_right m k) u)).hom := by
  apply projSmall_hom_ext
  ext i j
  have hm : (freeObj R m).rank = m := freeObj_rank m
  have hk : (freeObj R k).rank = k := freeObj_rank k
  have hmk : (freeObj R (m + k)).rank = m + k := freeObj_rank (m + k)
  have hsum : (projSum (freeObj R m) (freeObj R k)).rank = m + k :=
    (projSum_rank _ _).trans (congrArg₂ (· + ·) hm hk)
  have hL : ((freeObjSumIso (R := R) m k).inv ≫
      projSumMap (freeObjAutOfGL u).hom (𝟙 (freeObj R k)) ≫
      (freeObjSumIso (R := R) m k).hom).mat i j =
      (((1 : Matrix (Fin (m + k)) (Fin (m + k)) R) *
        ((freeInlMat (R := R) m k * (u.val * freeFstMat (R := R) m k) +
          freeInrMat (R := R) m k * ((1 : Matrix (Fin k) (Fin k) R) *
            freeSndMat (R := R) m k)) * 1)) : Matrix (Fin (m + k)) (Fin (m + k)) R)
        (Fin.cast hmk i) (Fin.cast hmk j) := by
    rw [comp_mat, comp_mat]
    refine mul_entry_congr (R := R) hmk hsum hmk _ _ _ _ (fun _ _ ↦ rfl) (fun a b ↦ ?_) i j
    refine mul_entry_congr (R := R) hsum hsum hmk _ _ _ _ (fun p q ↦ ?_) (fun _ _ ↦ rfl) a b
    rw [projSumMap, add_mat]
    refine congrArg₂ (fun x y : R ↦ x + y) ?_ ?_
    · rw [comp_mat, comp_mat]
      refine mul_entry_congr (R := R) hsum hm hsum (projFst (freeObj R m) (freeObj R k)).mat _
        (freeInlMat (R := R) m k) _ (fun x y ↦ projInlMat_free_apply m k x y)
        (fun c d ↦ ?_) p q
      exact mul_entry_congr (R := R) hm hm hsum (freeObjAutOfGL u).hom.mat
        (projInl (freeObj R m) (freeObj R k)).mat u.val (freeFstMat (R := R) m k)
        (fun _ _ ↦ rfl) (fun x y ↦ projFstMat_free_apply m k x y) c d
    · rw [comp_mat, comp_mat]
      refine mul_entry_congr (R := R) hsum hk hsum (projSnd (freeObj R m) (freeObj R k)).mat _
        (freeInrMat (R := R) m k) _ (fun x y ↦ projInrMat_free_apply m k x y)
        (fun c d ↦ ?_) p q
      exact mul_entry_congr (R := R) hk hk hsum (𝟙 (freeObj R k) : _ ⟶ _).mat
        (projInr (freeObj R m) (freeObj R k)).mat (1 : Matrix (Fin k) (Fin k) R)
        (freeSndMat (R := R) m k) (fun _ _ ↦ rfl) (fun x y ↦ projSndMat_free_apply m k x y) c d
  exact hL.trans (congrFun (congrFun (stabilizeGL_mat_eq (m := m) (k := k) u)
    (Fin.cast hmk i)) (Fin.cast hmk j))

/-- Explicit complementary projective summand `Xᶜ = (n, 1 - e)` of `X = (n, e)`. -/
@[expose] def projCompl (X : ProjSmallObj R) : ProjSmallObj R where
  rank := X.rank
  idem := 1 - X.idem
  idem_mul := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, X.idem_mul, sub_self,
      sub_zero]

/-- Explicit isomorphism `projSum X (projCompl X) ≅ freeObj R X.rank` realizing every
`X : ProjSmallObj R` as an explicit direct summand of a finite-rank free module. -/
def projComplIso (X : ProjSmallObj R) : projSum X (projCompl X) ≅ freeObj R X.rank :=
  let c : Matrix (Fin X.rank) (Fin X.rank) R := 1 - X.idem
  have hcSq : c * c = c := (projCompl X).idem_mul
  let eX : X ⟶ freeObj R X.rank := ⟨X.idem, X.idem_mul, Matrix.mul_one _⟩
  let rX : freeObj R X.rank ⟶ X := ⟨X.idem, Matrix.one_mul _, X.idem_mul⟩
  let eC : projCompl X ⟶ freeObj R X.rank := ⟨c, hcSq, Matrix.mul_one c⟩
  let rC : freeObj R X.rank ⟶ projCompl X := ⟨c, Matrix.one_mul c, hcSq⟩
  have hXX : eX ≫ rX = 𝟙 X := ProjSmallHom.ext X.idem_mul
  have hCC : eC ≫ rC = 𝟙 (projCompl X) := ProjSmallHom.ext hcSq
  have hXC : eX ≫ rC = 0 := ProjSmallHom.ext (by
    change X.idem * (1 - X.idem) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, X.idem_mul, sub_self])
  have hCX : eC ≫ rX = 0 := ProjSmallHom.ext (by
    change (1 - X.idem) * X.idem = 0
    rw [Matrix.sub_mul, Matrix.one_mul, X.idem_mul, sub_self])
  have hSum : rX ≫ eX + rC ≫ eC = 𝟙 (freeObj R X.rank) := ProjSmallHom.ext (by
    change X.idem * X.idem + c * c = 1
    rw [X.idem_mul, hcSq]
    exact add_sub_cancel X.idem 1)
  { hom := projFst X (projCompl X) ≫ eX + projSnd X (projCompl X) ≫ eC
    inv := rX ≫ projInl X (projCompl X) + rC ≫ projInr X (projCompl X)
    hom_inv_id := by
      apply projSum_hom_ext_left
      · rw [← Category.assoc]
        have hInl : projInl X (projCompl X) ≫
            (projFst X (projCompl X) ≫ eX + projSnd X (projCompl X) ≫ eC) = eX := by
          rw [Preadditive.comp_add, projInl_projFst_assoc, projInl_projSnd_assoc, add_zero]
        rw [hInl, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hXX, hXC,
          Category.id_comp, Limits.zero_comp, add_zero, Category.comp_id]
      · rw [← Category.assoc]
        have hInr : projInr X (projCompl X) ≫
            (projFst X (projCompl X) ≫ eX + projSnd X (projCompl X) ≫ eC) = eC := by
          rw [Preadditive.comp_add, projInr_projFst_assoc, projInr_projSnd_assoc, zero_add]
        rw [hInr, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hCX, hCC,
          Limits.zero_comp, zero_add, Category.id_comp, Category.comp_id]
    inv_hom_id := by
      rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, projInl_projFst_assoc,
        projInl_projSnd_assoc, projInr_projFst_assoc, projInr_projSnd_assoc, Limits.comp_zero,
        Limits.comp_zero, add_zero, zero_add]
      exact hSum }

end FreeAndComplements

/-! ### Section 4: Split Exact Structure and Strict Extension of Scalars -/

/-- The split exact structure on `ProjSmallObj R`. -/
def projSmallExact (R : Type) [Ring R] : TauCeti.ExactStructure (ProjSmallObj R) :=
  TauCeti.ExactStructure.split (ProjSmallObj R)

/-- Unfolding equation for `projSmallExact R`. -/
theorem projSmallExact_eq_split (R : Type) [Ring R] :
    projSmallExact R = TauCeti.ExactStructure.split (ProjSmallObj R) := by
  rfl

private theorem matrix_map_mul {R S : Type} [Ring R] [Ring S] (φ : R →+* S) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Strict extension of scalars `ProjSmallObj R ⥤ ProjSmallObj S` along a ring homomorphism
`φ : R →+* S`, acting entrywise on idempotent matrices and morphism matrices. -/
def projSmallMap {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    ProjSmallObj R ⥤ ProjSmallObj S where
  obj X :=
    ⟨X.rank, X.idem.map φ,
      (matrix_map_mul φ X.idem X.idem).symm.trans (congrArg (fun M ↦ M.map φ) X.idem_mul)⟩
  map {X Y} f :=
    ⟨f.mat.map φ,
      (matrix_map_mul φ X.idem f.mat).symm.trans (congrArg (fun M ↦ M.map φ) f.left_mul),
      (matrix_map_mul φ f.mat Y.idem).symm.trans (congrArg (fun M ↦ M.map φ) f.right_mul)⟩
  map_id _ := rfl
  map_comp f g := ProjSmallHom.ext (matrix_map_mul φ f.mat g.mat)

instance instAdditiveProjSmallMap {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    (projSmallMap φ).Additive where
  map_add {X Y} f g := by
    apply projSmall_hom_ext
    ext i j
    exact map_add φ (f.mat i j) (g.mat i j)

/-- `projSmallMap φ` is conflation-exact with respect to the split exact structures. -/
theorem projSmallMap_isConflationExact {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    (projSmallExact R).IsConflationExact (projSmallExact S) (projSmallMap φ) := by
  refine ⟨fun hC ↦ ?_⟩
  rw [projSmallExact, TauCeti.ExactStructure.split_conflation] at hC ⊢
  obtain ⟨s⟩ := hC
  exact ⟨s.map (projSmallMap φ)⟩

private theorem eqToHom_conj_of_heq_mat {R : Type} [Ring R] {X X' Y Y' : ProjSmallObj R}
    (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq f.mat g.mat) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX
  subst hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ProjSmallHom.ext (eq_of_heq h)

/-- `projSmallMap (RingHom.id R) = 𝟭 (ProjSmallObj R)`. -/
theorem projSmallMap_id (R : Type) [Ring R] :
    projSmallMap (RingHom.id R) = 𝟭 (ProjSmallObj R) := by
  have hObj : ∀ X : ProjSmallObj R, (projSmallMap (RingHom.id R)).obj X =
      (𝟭 (ProjSmallObj R)).obj X := fun X ↦ by
    ext
    · rfl
    · simp [projSmallMap]
  exact CategoryTheory.Functor.ext hObj fun X Y f ↦
    eqToHom_conj_of_heq_mat (hObj X) (hObj Y) _ _ (heq_of_eq (by
      ext i j
      simp [projSmallMap]))

/-- `projSmallMap (ψ.comp φ) = projSmallMap φ ⋙ projSmallMap ψ`. -/
theorem projSmallMap_comp {R S T : Type} [Ring R] [Ring S] [Ring T]
    (φ : R →+* S) (ψ : S →+* T) :
    projSmallMap (ψ.comp φ) = projSmallMap φ ⋙ projSmallMap ψ := by
  have hObj : ∀ X : ProjSmallObj R, (projSmallMap (ψ.comp φ)).obj X =
      (projSmallMap φ ⋙ projSmallMap ψ).obj X := fun X ↦ by
    ext
    · rfl
    · simp [projSmallMap, Matrix.map_map]
  exact CategoryTheory.Functor.ext hObj fun X Y f ↦
    eqToHom_conj_of_heq_mat (hObj X) (hObj Y) _ _ (heq_of_eq (by
      ext i j
      simp [projSmallMap]))

/-- `projSmallMap φ` strictly preserves `projZero`. -/
@[simp]
theorem projSmallMap_projZero {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    (projSmallMap φ).obj (projZero R) = projZero S := by
  ext
  · rfl
  · simp [projSmallMap, projZero]

/-- `projSmallMap φ` strictly preserves `freeObj`. -/
@[simp]
theorem projSmallMap_freeObj {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (n : ℕ) :
    (projSmallMap φ).obj (freeObj R n) = freeObj S n := by
  ext
  · rfl
  · simp [projSmallMap, freeObj, Matrix.map_one]

/-- `projSmallMap φ` strictly preserves `projSum`. -/
@[simp]
theorem projSmallMap_projSum {R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    (X Y : ProjSmallObj R) :
    (projSmallMap φ).obj (projSum X Y) =
      projSum ((projSmallMap φ).obj X) ((projSmallMap φ).obj Y) := by
  ext
  · rfl
  · refine heq_of_eq ?_
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i' =>
      cases j with
      | inl j' => simp [projSmallMap, projSum, projSumIdem]
      | inr j' => simp [projSmallMap, projSum, projSumIdem]
    | inr i' =>
      cases j with
      | inl j' => simp [projSmallMap, projSum, projSumIdem]
      | inr j' => simp [projSmallMap, projSum, projSumIdem]

/-! ### Section 5: Small Symmetric Monoidal Groupoid `ProjIsoCat R` -/

/-- The small `Type 0` groupoid of finitely generated projective `R`-modules and their
isomorphisms, defined as the core of `ProjSmallObj R`. -/
@[expose] def ProjIsoCat (R : Type) [Ring R] : Type :=
  Core (ProjSmallObj R)

instance instSmallCategoryProjIsoCat (R : Type) [Ring R] :
    SmallCategory (ProjIsoCat R) :=
  inferInstanceAs (SmallCategory (Core (ProjSmallObj R)))

instance instIsGroupoidProjIsoCat (R : Type) [Ring R] : IsGroupoid (ProjIsoCat R) :=
  inferInstanceAs (IsGroupoid (Core (ProjSmallObj R)))

/-- Extension of scalars on the isomorphism groupoid `ProjIsoCat R ⥤ ProjIsoCat S`. -/
def projIsoMap {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    ProjIsoCat R ⥤ ProjIsoCat S :=
  (projSmallMap φ).core

end PaperLib.Algebra.KTheory.QuillenPlusQ.ProjSmallCat
