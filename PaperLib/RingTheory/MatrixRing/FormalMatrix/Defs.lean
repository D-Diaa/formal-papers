module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis

import Mathlib.Algebra.BigOperators.Fin

/-!
# Formal Matrix Rings over a Ring

Given a finite index type `ι`, a unital associative ring `R`, and a *multiplier family*
`s : ι → ι → ι → R` of central elements of `R` satisfying
`s i i k = 1 = s i k k` and `s i j k * s i k l = s i j l * s j k l`, the formal matrix ring
`PaperLib.Ring.MultiplierFormalMatrix s` equips `Matrix ι ι R` with entrywise addition and twisted
multiplication `(A * B) i j = ∑ k, s i k j * (A i k * B k j)`.

This module defines the multiplier structure, the formal matrix ring structure, matrix units,
permutation reindexing isomorphisms, principal and slice multiplier matrices, and the classes of
`(01)`-multiplier families, `K₀`-form `(01)`-families, `(s1)`-multiplier families, and abstract
principal multiplier matrices.

## Main declarations

* `PaperLib.Ring.FormalMatrixMultipliers`: central multiplier families satisfying the unit and
  cocycle axioms.
* `PaperLib.Ring.FormalMatrixMultipliers.principalMatrix`,
  `PaperLib.Ring.FormalMatrixMultipliers.sliceMatrix`: the principal multiplier matrix `(s i j i)`
  and slice matrices `(s i k j)`.
* `PaperLib.Ring.FormalMatrixMultipliers.ones`, `PaperLib.Ring.FormalMatrixMultipliers.reindex`:
  the trivial unit-multiplier family and index reindexing.
* `PaperLib.Ring.MultiplierFormalMatrix`, `PaperLib.Ring.MultiplierFormalMatrix.instRing`: the
  formal matrix ring `M(ι, R, s)`.
* `PaperLib.Ring.MultiplierFormalMatrix.single`,
  `PaperLib.Ring.MultiplierFormalMatrix.reindexRingEquiv`,
  `PaperLib.Ring.MultiplierFormalMatrix.onesRingEquiv`: matrix units, permutation ring
  isomorphisms, and identification with `Matrix ι ι R` when all multipliers equal `1`.
* `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsFormKZero`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne`, `PaperLib.Matrix.IsPrincipalMultiplier`:
  structural classes of formal matrix multipliers and abstract principal multiplier matrices.
-/

public section

namespace PaperLib

namespace Ring

universe u v w

/-- A multiplier family `s i j k` of central elements of `R` satisfying `s i i k = 1 = s i k k`
and the associativity cocycle identity `s i j k * s i k l = s i j l * s j k l`. -/
@[ext]
structure FormalMatrixMultipliers (ι : Type u) (R : Type v) [Ring R] where
  /-- The underlying triple-indexed family of multipliers in `R`. -/
  coeff : ι → ι → ι → R
  /-- Every multiplier lies in the center of `R`. -/
  mem_center' : ∀ i j k, coeff i j k ∈ Subring.center R
  /-- Left unit normalization: `s i i k = 1`. -/
  self_left' : ∀ i k, coeff i i k = 1
  /-- Right unit normalization: `s i k k = 1`. -/
  self_right' : ∀ i k, coeff i k k = 1
  /-- Multiplicative cocycle equation `s i j k * s i k l = s i j l * s j k l`. -/
  assoc' : ∀ i j k l, coeff i j k * coeff i k l = coeff i j l * coeff j k l

namespace FormalMatrixMultipliers

section Basic

variable {ι : Type u} {R : Type v} [Ring R]

instance : CoeFun (FormalMatrixMultipliers ι R) fun _ ↦ ι → ι → ι → R where
  coe := FormalMatrixMultipliers.coeff

/-- Every multiplier of `s` lies in the center `Subring.center R`. -/
theorem mem_center (s : FormalMatrixMultipliers ι R) (i j k : ι) :
    s i j k ∈ Subring.center R :=
  s.mem_center' i j k

/-- Left unit normalization: `s i i k = 1`. -/
@[simp, grind =]
theorem self_left (s : FormalMatrixMultipliers ι R) (i k : ι) : s i i k = 1 :=
  s.self_left' i k

/-- Right unit normalization: `s i k k = 1`. -/
@[simp, grind =]
theorem self_right (s : FormalMatrixMultipliers ι R) (i k : ι) : s i k k = 1 :=
  s.self_right' i k

/-- Cocycle associativity identity `s i j k * s i k l = s i j l * s j k l`. -/
theorem assoc (s : FormalMatrixMultipliers ι R) (i j k l : ι) :
    s i j k * s i k l = s i j l * s j k l :=
  s.assoc' i j k l

/-- Every multiplier commutes with arbitrary elements of `R`. -/
theorem mul_comm_left (s : FormalMatrixMultipliers ι R) (i j k : ι) (r : R) :
    s i j k * r = r * s i j k :=
  (Subring.mem_center_iff.mp (s.mem_center i j k) r).symm

/-- Reversed commutation law for multipliers against arbitrary elements of `R`. -/
theorem mul_comm_right (s : FormalMatrixMultipliers ι R) (i j k : ι) (r : R) :
    r * s i j k = s i j k * r :=
  (s.mul_comm_left i j k r).symm

/-- The principal multiplier matrix `(s i j i)` associated with `s`. -/
@[expose]
def principalMatrix (s : FormalMatrixMultipliers ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ s i j i

/-- Entrywise evaluation of `principalMatrix`. -/
@[simp, grind =]
theorem principalMatrix_apply (s : FormalMatrixMultipliers ι R) (i j : ι) :
    s.principalMatrix i j = s i j i :=
  rfl

/-- Diagonal entries of `s.principalMatrix` equal `1`. -/
@[grind =]
theorem principalMatrix_diag (s : FormalMatrixMultipliers ι R) (i : ι) :
    s.principalMatrix i i = 1 :=
  s.self_left i i

/-- The principal multiplier matrix is symmetric: `s i j i = s j i j`. -/
theorem principalMatrix_symm (s : FormalMatrixMultipliers ι R) (i j : ι) :
    s.principalMatrix i j = s.principalMatrix j i := by
  have h := s.assoc i j i j
  simpa [principalMatrix_apply] using h

/-- Matrix transpose fixes `s.principalMatrix`. -/
@[simp, grind =]
theorem principalMatrix_transpose (s : FormalMatrixMultipliers ι R) :
    s.principalMatrix.transpose = s.principalMatrix := by
  ext i j
  exact s.principalMatrix_symm j i

/-- The `k`-th slice multiplier matrix `(s i k j)` associated with `s`. -/
@[expose]
def sliceMatrix (s : FormalMatrixMultipliers ι R) (k : ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ s i k j

/-- Entrywise evaluation of `sliceMatrix`. -/
@[simp, grind =]
theorem sliceMatrix_apply (s : FormalMatrixMultipliers ι R) (k i j : ι) :
    s.sliceMatrix k i j = s i k j :=
  rfl

variable (ι R) in
/-- The trivial multiplier family with all multipliers equal to `1 : R`, corresponding to
ordinary `Matrix ι ι R`. -/
@[expose]
def ones : FormalMatrixMultipliers ι R where
  coeff _ _ _ := 1
  mem_center' _ _ _ := Subring.one_mem _
  self_left' _ _ := rfl
  self_right' _ _ := rfl
  assoc' _ _ _ _ := rfl

/-- Every entry of `FormalMatrixMultipliers.ones` is `1`. -/
@[simp, grind =]
theorem ones_apply (i j k : ι) : ones ι R i j k = 1 :=
  rfl

/-- Reindex a multiplier family along an equivalence `e : ι' ≃ ι`. -/
@[expose]
def reindex {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R) :
    FormalMatrixMultipliers ι' R where
  coeff i j k := s (e i) (e j) (e k)
  mem_center' i j k := s.mem_center (e i) (e j) (e k)
  self_left' i k := s.self_left (e i) (e k)
  self_right' i k := s.self_right (e i) (e k)
  assoc' i j k l := s.assoc (e i) (e j) (e k) (e l)

/-- Entrywise evaluation of `FormalMatrixMultipliers.reindex`. -/
@[simp, grind =]
theorem reindex_apply {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R)
    (i j k : ι') : s.reindex e i j k = s (e i) (e j) (e k) :=
  rfl

/-- Reindexing by `Equiv.refl ι` fixes `s`. -/
@[simp]
theorem reindex_refl (s : FormalMatrixMultipliers ι R) :
    s.reindex (Equiv.refl ι) = s := by
  ext i j k
  rfl

/-- Reindexing respects composition of equivalences. -/
theorem reindex_trans {ι' ι'' : Type*} (e₁ : ι' ≃ ι) (e₂ : ι'' ≃ ι')
    (s : FormalMatrixMultipliers ι R) :
    (s.reindex e₁).reindex e₂ = s.reindex (e₂.trans e₁) := by
  ext i j k
  rfl

/-- Principal multiplier matrix commutes with reindexing. -/
@[simp, grind =]
theorem principalMatrix_reindex {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R) :
    (s.reindex e).principalMatrix = s.principalMatrix.submatrix e e :=
  rfl

/-- Slice multiplier matrices commute with reindexing. -/
@[simp, grind =]
theorem sliceMatrix_reindex {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R)
    (k : ι') : (s.reindex e).sliceMatrix k = (s.sliceMatrix (e k)).submatrix e e :=
  rfl

/-- A multiplier family `s` is a `(01)`-multiplier family if every entry is `0` or `1`. -/
@[expose]
def IsZeroOne (s : FormalMatrixMultipliers ι R) : Prop :=
  ∀ i j k, s i j k = 0 ∨ s i j k = 1

/-- Definitional unfolding of `FormalMatrixMultipliers.IsZeroOne`. -/
theorem isZeroOne_def (s : FormalMatrixMultipliers ι R) :
    s.IsZeroOne = ∀ i j k, s i j k = 0 ∨ s i j k = 1 :=
  rfl

/-- Characterization of `FormalMatrixMultipliers.IsZeroOne`. -/
@[grind =]
theorem isZeroOne_iff {s : FormalMatrixMultipliers ι R} :
    s.IsZeroOne ↔ ∀ i j k, s i j k = 0 ∨ s i j k = 1 :=
  Iff.rfl

/-- `FormalMatrixMultipliers.ones` is a `(01)`-multiplier family. -/
@[simp]
theorem isZeroOne_ones : (ones ι R).IsZeroOne :=
  fun _ _ _ ↦ Or.inr rfl

/-- Reindexing preserves `IsZeroOne`. -/
theorem IsZeroOne.reindex {ι' : Type w} (e : ι' ≃ ι) {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) : (s.reindex e).IsZeroOne :=
  fun i j k ↦ hs (e i) (e j) (e k)

/-- Equivalence characterization of `IsZeroOne` under reindexing. -/
@[simp]
theorem isZeroOne_reindex_iff {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R) :
    (s.reindex e).IsZeroOne ↔ s.IsZeroOne :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- A multiplier family `s` is of the form `K₀` if `s i j k = 0` for all pairwise distinct
indices `i, j, k` satisfying `s i j i = 0` and `s j k j = 0`. -/
@[expose]
def IsFormKZero (s : FormalMatrixMultipliers ι R) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → s i j i = 0 → s j k j = 0 → s i j k = 0

/-- Definitional unfolding of `FormalMatrixMultipliers.IsFormKZero`. -/
theorem isFormKZero_def (s : FormalMatrixMultipliers ι R) :
    s.IsFormKZero =
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → s i j i = 0 → s j k j = 0 → s i j k = 0 :=
  rfl

/-- Characterization of `FormalMatrixMultipliers.IsFormKZero`. -/
@[grind =]
theorem isFormKZero_iff {s : FormalMatrixMultipliers ι R} :
    s.IsFormKZero ↔
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → s i j i = 0 → s j k j = 0 → s i j k = 0 :=
  Iff.rfl

/-- Reindexing preserves `IsFormKZero`. -/
theorem IsFormKZero.reindex {ι' : Type w} (e : ι' ≃ ι) {s : FormalMatrixMultipliers ι R}
    (hs : s.IsFormKZero) : (s.reindex e).IsFormKZero :=
  fun _ _ _ hij hjk hki ↦ hs _ _ _ (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hki)

/-- Equivalence characterization of `IsFormKZero` under reindexing. -/
@[simp]
theorem isFormKZero_reindex_iff {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R) :
    (s.reindex e).IsFormKZero ↔ s.IsFormKZero :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- A multiplier family `s` is an `(s1)`-multiplier family with parameter `c : R` if `c` is
central in `R`, satisfies `c ^ 2 ≠ 1` and `c ^ 2 ≠ c`, and every multiplier `s i j k` equals `1`
or `c`. -/
@[expose]
def IsSOne (s : FormalMatrixMultipliers ι R) (c : R) : Prop :=
  c ∈ Subring.center R ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ c ∧ ∀ i j k, s i j k = 1 ∨ s i j k = c

/-- Definitional unfolding of `FormalMatrixMultipliers.IsSOne`. -/
theorem isSOne_def (s : FormalMatrixMultipliers ι R) (c : R) :
    s.IsSOne c =
      (c ∈ Subring.center R ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ c ∧ ∀ i j k, s i j k = 1 ∨ s i j k = c) :=
  rfl

/-- Characterization of `FormalMatrixMultipliers.IsSOne`. -/
@[grind =]
theorem isSOne_iff {s : FormalMatrixMultipliers ι R} {c : R} :
    s.IsSOne c ↔
      c ∈ Subring.center R ∧ c ^ 2 ≠ 1 ∧ c ^ 2 ≠ c ∧ ∀ i j k, s i j k = 1 ∨ s i j k = c :=
  Iff.rfl

/-- For an `(s1)`-multiplier family with parameter `c`, we necessarily have `c ≠ 1`. -/
theorem IsSOne.ne_one {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) : c ≠ 1 := by
  intro h1
  exact hs.2.1 (by rw [h1, one_pow])

/-- Any `(s1)`-multiplier family forces the coefficient ring `R` to be nontrivial. -/
theorem IsSOne.nontrivial {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) :
    Nontrivial R :=
  ⟨⟨c, 1, hs.ne_one⟩⟩

/-- Reindexing preserves `IsSOne`. -/
theorem IsSOne.reindex {ι' : Type w} (e : ι' ≃ ι) {s : FormalMatrixMultipliers ι R} {c : R}
    (hs : s.IsSOne c) : (s.reindex e).IsSOne c :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun i j k ↦ hs.2.2.2 (e i) (e j) (e k)⟩

/-- Equivalence characterization of `IsSOne` under reindexing. -/
@[simp]
theorem isSOne_reindex_iff {ι' : Type w} (e : ι' ≃ ι) (s : FormalMatrixMultipliers ι R) (c : R) :
    (s.reindex e).IsSOne c ↔ s.IsSOne c :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

end Basic

end FormalMatrixMultipliers

/-- The **formal matrix ring** `M(ι, R, s)` over `R` determined by a multiplier family `s`. -/
@[ext]
structure MultiplierFormalMatrix {ι : Type u} {R : Type v} [Ring R]
  (s : FormalMatrixMultipliers ι R) where
  /-- The underlying `ι × ι` matrix over `R`. -/
  toMatrix : Matrix ι ι R

namespace MultiplierFormalMatrix

section Additive

variable {ι : Type u} {R : Type v} [Ring R] {s : FormalMatrixMultipliers ι R}

/-- Construct an element of `MultiplierFormalMatrix s` from an `ι × ι` matrix over `R`. -/
@[expose]
def ofMatrix (A : Matrix ι ι R) : MultiplierFormalMatrix s :=
  ⟨A⟩

/-- Underlying matrix of `ofMatrix A`. -/
@[simp, grind =]
theorem toMatrix_ofMatrix (A : Matrix ι ι R) : (ofMatrix A : MultiplierFormalMatrix s).toMatrix =
    A :=
  rfl

/-- Wrapping `A.toMatrix` recovers `A`. -/
@[simp, grind =]
theorem ofMatrix_toMatrix (A : MultiplierFormalMatrix s) : ofMatrix A.toMatrix = A :=
  rfl

/-- Injection of `MultiplierFormalMatrix s` into `Matrix ι ι R` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix : MultiplierFormalMatrix s →
    Matrix ι ι R) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ofMatrix h

instance : Zero (MultiplierFormalMatrix s) :=
  ⟨⟨0⟩⟩

instance : Add (MultiplierFormalMatrix s) :=
  ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩

instance : Neg (MultiplierFormalMatrix s) :=
  ⟨fun A ↦ ⟨-A.toMatrix⟩⟩

instance : Sub (MultiplierFormalMatrix s) :=
  ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩

instance : SMul ℕ (MultiplierFormalMatrix s) :=
  ⟨fun n A ↦ ⟨n • A.toMatrix⟩⟩

instance : SMul ℤ (MultiplierFormalMatrix s) :=
  ⟨fun z A ↦ ⟨z • A.toMatrix⟩⟩

/-- Underlying matrix of `0 : MultiplierFormalMatrix s`. -/
@[simp, grind =]
theorem toMatrix_zero : (0 : MultiplierFormalMatrix s).toMatrix = 0 :=
  rfl

/-- Underlying matrix of `A + B`. -/
@[simp, grind =]
theorem toMatrix_add (A B : MultiplierFormalMatrix s) : (A + B).toMatrix =
    A.toMatrix + B.toMatrix :=
  rfl

/-- Underlying matrix of `-A`. -/
@[simp, grind =]
theorem toMatrix_neg (A : MultiplierFormalMatrix s) : (-A).toMatrix = -A.toMatrix :=
  rfl

/-- Underlying matrix of `A - B`. -/
@[simp, grind =]
theorem toMatrix_sub (A B : MultiplierFormalMatrix s) : (A - B).toMatrix =
    A.toMatrix - B.toMatrix :=
  rfl

/-- Underlying matrix of `n • A` (`n : ℕ`). -/
@[simp, grind =]
theorem toMatrix_nsmul (n : ℕ) (A : MultiplierFormalMatrix s) : (n • A).toMatrix = n • A.toMatrix :=
  rfl

/-- Underlying matrix of `z • A` (`z : ℤ`). -/
@[simp, grind =]
theorem toMatrix_zsmul (z : ℤ) (A : MultiplierFormalMatrix s) : (z • A).toMatrix = z • A.toMatrix :=
  rfl

/-- Wrapping `0` yields `0`. -/
@[simp]
theorem ofMatrix_zero : (ofMatrix 0 : MultiplierFormalMatrix s) = 0 :=
  rfl

/-- Wrapping commutes with addition. -/
@[simp]
theorem ofMatrix_add (A B : Matrix ι ι R) :
    (ofMatrix (A + B) : MultiplierFormalMatrix s) = ofMatrix A + ofMatrix B :=
  rfl

/-- Wrapping commutes with negation. -/
@[simp]
theorem ofMatrix_neg (A : Matrix ι ι R) : (ofMatrix (-A) : MultiplierFormalMatrix s) =
    -ofMatrix A :=
  rfl

/-- Wrapping commutes with subtraction. -/
@[simp]
theorem ofMatrix_sub (A B : Matrix ι ι R) :
    (ofMatrix (A - B) : MultiplierFormalMatrix s) = ofMatrix A - ofMatrix B :=
  rfl

instance instAddCommGroup : AddCommGroup (MultiplierFormalMatrix s) :=
  toMatrix_injective.addCommGroup toMatrix toMatrix_zero toMatrix_add toMatrix_neg toMatrix_sub
    (fun A n ↦ toMatrix_nsmul n A) (fun A z ↦ toMatrix_zsmul z A)

/-- The additive equivalence `MultiplierFormalMatrix s ≃+ Matrix ι ι R` forgetting
multiplication. -/
@[expose]
def toMatrixAddEquiv : MultiplierFormalMatrix s ≃+ Matrix ι ι R where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv := ofMatrix_toMatrix
  right_inv := toMatrix_ofMatrix
  map_add' := toMatrix_add

/-- Underlying matrix of a finite sum in `MultiplierFormalMatrix s`. -/
@[simp]
theorem toMatrix_sum {κ : Type*} (t : Finset κ) (f : κ → MultiplierFormalMatrix s) :
    (∑ k ∈ t, f k).toMatrix = ∑ k ∈ t, (f k).toMatrix :=
  map_sum (toMatrixAddEquiv : MultiplierFormalMatrix s ≃+ Matrix ι ι R) f t

end Additive

section UnitsNoFintype

variable {ι : Type u} {R : Type v} [Ring R] {s : FormalMatrixMultipliers ι R} [DecidableEq ι]

/-- Standard matrix unit `E_{i, j}(r)` in `MultiplierFormalMatrix s`. -/
@[expose]
def single (i j : ι) (r : R) : MultiplierFormalMatrix s :=
  ofMatrix (Matrix.single i j r)

/-- Entrywise evaluation of `MultiplierFormalMatrix.single`. -/
@[simp, grind =]
theorem toMatrix_single (i j : ι) (r : R) :
    (single i j r : MultiplierFormalMatrix s).toMatrix = Matrix.single i j r :=
  rfl

/-- `single i j 0 = 0`. -/
@[simp]
theorem single_zero (i j : ι) : (single i j 0 : MultiplierFormalMatrix s) = 0 := by
  ext a b
  simp [Matrix.single]

/-- `single i j` is additive in the scalar argument. -/
theorem single_add (i j : ι) (a b : R) :
    (single i j (a + b) : MultiplierFormalMatrix s) = single i j a + single i j b := by
  ext u v
  simp [Matrix.single_add]

/-- Negation of `single i j a`. -/
@[simp]
theorem single_neg (i j : ι) (a : R) :
    (-single i j a : MultiplierFormalMatrix s) = single i j (-a) := by
  ext u v
  simp only [toMatrix_neg, toMatrix_single, Matrix.neg_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- `single i j a = 0 ↔ a = 0`. -/
@[simp]
theorem single_eq_zero_iff (i j : ι) (a : R) :
    (single i j a : MultiplierFormalMatrix s) = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, single_zero]⟩
  have hij := congrArg (fun M : MultiplierFormalMatrix s ↦ M.toMatrix i j) h
  simpa using hij

end UnitsNoFintype

section OneNoFintype

variable {ι : Type u} {R : Type v} [Ring R] {s : FormalMatrixMultipliers ι R} [DecidableEq ι]

instance : One (MultiplierFormalMatrix s) where
  one := ⟨1⟩

/-- Underlying matrix of `1 : MultiplierFormalMatrix s`. -/
@[simp, grind =]
theorem toMatrix_one : (1 : MultiplierFormalMatrix s).toMatrix = 1 :=
  rfl

/-- Wrapping `1` yields `1`. -/
@[simp]
theorem ofMatrix_one : (ofMatrix 1 : MultiplierFormalMatrix s) = 1 :=
  rfl

end OneNoFintype

section Mul

variable {ι : Type u} {R : Type v} [Ring R] {s : FormalMatrixMultipliers ι R} [Fintype ι]

instance : Mul (MultiplierFormalMatrix s) where
  mul A B := ⟨Matrix.of fun i j ↦ ∑ k : ι, s i k j * (A.toMatrix i k * B.toMatrix k j)⟩

/-- Entrywise multiplication formula in `MultiplierFormalMatrix s`. -/
@[simp, grind =]
theorem toMatrix_mul_apply (A B : MultiplierFormalMatrix s) (i j : ι) :
    (A * B).toMatrix i j = ∑ k : ι, s i k j * (A.toMatrix i k * B.toMatrix k j) :=
  rfl

/-- Reindexing along a bijection `e : ι' ≃ ι` induces a ring isomorphism
`MultiplierFormalMatrix s ≃+* MultiplierFormalMatrix (s.reindex e)`. -/
@[expose]
def reindexRingEquiv {ι' : Type w} [Fintype ι'] (e : ι' ≃ ι) :
    MultiplierFormalMatrix s ≃+* MultiplierFormalMatrix (s.reindex e) where
  toFun A := ofMatrix (A.toMatrix.submatrix e e)
  invFun B := ofMatrix (B.toMatrix.submatrix e.symm e.symm)
  left_inv A := by
    ext i j
    simp
  right_inv B := by
    ext i j
    simp
  map_mul' A B := by
    ext i j
    simp only [toMatrix_mul_apply, toMatrix_ofMatrix, Matrix.submatrix_apply,
      FormalMatrixMultipliers.reindex_apply]
    exact (Equiv.sum_comp e
      fun k ↦ s (e i) k (e j) * (A.toMatrix (e i) k * B.toMatrix k (e j))).symm
  map_add' A B := by
    ext i j
    rfl

/-- Entrywise action of `reindexRingEquiv`. -/
@[simp, grind =]
theorem toMatrix_reindexRingEquiv {ι' : Type w} [Fintype ι'] (e : ι' ≃ ι)
    (A : MultiplierFormalMatrix s) (i j : ι') :
    (reindexRingEquiv e A).toMatrix i j = A.toMatrix (e i) (e j) :=
  rfl

/-- Entrywise action of `(reindexRingEquiv e).symm`. -/
@[simp, grind =]
theorem toMatrix_reindexRingEquiv_symm {ι' : Type w} [Fintype ι'] (e : ι' ≃ ι)
    (B : MultiplierFormalMatrix (s.reindex e)) (i j : ι) :
    ((reindexRingEquiv e).symm B).toMatrix i j = B.toMatrix (e.symm i) (e.symm j) :=
  rfl

/-- For the trivial multiplier family `FormalMatrixMultipliers.ones ι R`, `MultiplierFormalMatrix`
is canonically isomorphic to the ordinary matrix ring `Matrix ι ι R`. -/
@[expose]
def onesRingEquiv : MultiplierFormalMatrix (FormalMatrixMultipliers.ones ι R) ≃+* Matrix ι ι R where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv := ofMatrix_toMatrix
  right_inv := toMatrix_ofMatrix
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- Evaluation of `MultiplierFormalMatrix.onesRingEquiv`. -/
@[simp, grind =]
theorem onesRingEquiv_apply (A : MultiplierFormalMatrix (FormalMatrixMultipliers.ones ι R)) :
    onesRingEquiv A = A.toMatrix :=
  rfl

/-- Evaluation of `MultiplierFormalMatrix.onesRingEquiv.symm`. -/
@[simp, grind =]
theorem onesRingEquiv_symm_apply (M : Matrix ι ι R) :
    (onesRingEquiv (ι := ι) (R := R)).symm M = ofMatrix M :=
  rfl

section RingInst

variable [DecidableEq ι]

instance instRing : Ring (MultiplierFormalMatrix s) where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  nsmul := (· • ·)
  nsmul_zero := instAddCommGroup.nsmul_zero
  nsmul_succ := instAddCommGroup.nsmul_succ
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := (· • ·)
  zsmul_zero' := instAddCommGroup.zsmul_zero'
  zsmul_succ' := instAddCommGroup.zsmul_succ'
  zsmul_neg' := instAddCommGroup.zsmul_neg'
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul := (· * ·)
  mul_assoc A B C := by
    ext i l
    simp only [toMatrix_mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 :
        s i j l * (s i k j * (A.toMatrix i k * B.toMatrix k j) * C.toMatrix j l) =
          (s i k j * s i j l) * (A.toMatrix i k * B.toMatrix k j * C.toMatrix j l) := by
      rw [← mul_assoc (s i j l), ← mul_assoc (s i j l), s.mul_comm_left i j l (s i k j),
        mul_assoc]
    have h2 :
        s i k l * (A.toMatrix i k * (s k j l * (B.toMatrix k j * C.toMatrix j l))) =
          (s i k l * s k j l) * (A.toMatrix i k * B.toMatrix k j * C.toMatrix j l) := by
      rw [← mul_assoc (A.toMatrix i k) (s k j l), s.mul_comm_right k j l (A.toMatrix i k),
        mul_assoc (s k j l) (A.toMatrix i k), ← mul_assoc (s i k l) (s k j l),
        mul_assoc (A.toMatrix i k), mul_assoc]
    rw [h1, h2, s.assoc i k j l]
  one := 1
  one_mul A := by
    ext i j
    simp only [toMatrix_mul_apply, toMatrix_one, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  mul_one A := by
    ext i j
    simp only [toMatrix_mul_apply, toMatrix_one, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  zero_mul A := by
    ext i j
    simp [toMatrix_mul_apply]
  mul_zero A := by
    ext i j
    simp [toMatrix_mul_apply]
  left_distrib A B C := by
    ext i j
    simp only [toMatrix_mul_apply, toMatrix_add, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
  right_distrib A B C := by
    ext i j
    simp only [toMatrix_mul_apply, toMatrix_add, Matrix.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]

/-- Multiplication law for standard matrix units in `MultiplierFormalMatrix s`:
`E_{i, j}(a) * E_{k, l}(b) = δ_{j, k} E_{i, l}(s i j l * (a * b))`. -/
theorem single_mul_single (i j k l : ι) (a b : R) :
    (single i j a : MultiplierFormalMatrix s) * single k l b =
      if j = k then single i l (s i j l * (a * b)) else 0 := by
  ext u v
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, toMatrix_mul_apply, toMatrix_single, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hui : i = u <;> by_cases hlv : l = v
      · subst hui hlv
        simp
      · simp [hui, hlv]
      · simp [hui]
      · simp [hui]
    · intro t _ ht
      simp [ht.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · simp only [hjk, ↓reduceIte, toMatrix_mul_apply, toMatrix_single, toMatrix_zero,
      Matrix.zero_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hjt : j = t
    · subst hjt
      simp [Ne.symm hjk]
    · simp [hjt]

/-- Multiplication of matching matrix units in `MultiplierFormalMatrix s`. -/
@[simp]
theorem single_mul_single_same (i j l : ι) (a b : R) :
    (single i j a : MultiplierFormalMatrix s) * single j l b = single i l (s i j l * (a * b)) := by
  simp [single_mul_single]

/-- Multiplication of mismatched matrix units in `MultiplierFormalMatrix s` vanishes. -/
theorem single_mul_single_of_ne {i j k l : ι} (h : j ≠ k) (a b : R) :
    (single i j a : MultiplierFormalMatrix s) * single k l b = 0 := by
  simp [single_mul_single, h]

/-- Decomposition of any formal matrix as a sum of matrix units. -/
theorem eq_sum_single (A : MultiplierFormalMatrix s) :
    A = ∑ i : ι, ∑ j : ι, single i j (A.toMatrix i j) := by
  ext u v
  simp only [toMatrix_sum, Matrix.sum_apply, toMatrix_single, Matrix.single_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hv
      exact False.elim (hv (Finset.mem_univ v))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hu
    exact False.elim (hu (Finset.mem_univ u))

/-- A partial sum of diagonal matrix units `∑ i with P i, single i i 1` is idempotent. -/
theorem isIdempotentElem_sum_single_diag (P : ι → Prop) [DecidablePred P] :
    IsIdempotentElem (∑ i with P i, (single i i (1 : R) : MultiplierFormalMatrix s)) := by
  rw [IsIdempotentElem]
  calc (∑ i with P i, (single i i (1 : R) : MultiplierFormalMatrix s)) *
        ∑ i with P i, (single i i (1 : R) : MultiplierFormalMatrix s)
      = ∑ i with P i, (single i i (1 : R) : MultiplierFormalMatrix s) *
          ∑ j with P j, (single j j (1 : R) : MultiplierFormalMatrix s) :=
        Finset.sum_mul _ _ _
    _ = ∑ i with P i, (single i i (1 : R) : MultiplierFormalMatrix s) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · simp
        · intro j _ hij
          exact single_mul_single_of_ne hij.symm 1 1
        · intro hi'
          exact False.elim (hi' hi)

end RingInst

end Mul

end MultiplierFormalMatrix

end Ring

namespace Matrix

section PrincipalMultiplier

variable {ι : Type*} {R : Type*} [Ring R]

/-- An abstract symmetric `(01)`-matrix `T : Matrix ι ι R` with `1`s on the main diagonal is a
*principal multiplier matrix* if for all pairwise distinct indices `i, j, k`,
`(T i j, T j k, T k i)` is `(1, 1, 1)`, has two `0`s and one `1`, or is `(0, 0, 0)`. -/
@[expose]
def IsPrincipalMultiplier (T : Matrix ι ι R) : Prop :=
  (∀ i j, T i j = 0 ∨ T i j = 1) ∧
    (∀ i j, T i j = T j i) ∧
    (∀ i, T i i = 1) ∧
    ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      (T i j = 1 ∧ T j k = 1 ∧ T k i = 1) ∨
        ((T i j = 1 ∧ T j k = 0 ∧ T k i = 0) ∨
          (T i j = 0 ∧ T j k = 1 ∧ T k i = 0) ∨
          (T i j = 0 ∧ T j k = 0 ∧ T k i = 1)) ∨
        (T i j = 0 ∧ T j k = 0 ∧ T k i = 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsPrincipalMultiplier`. -/
theorem isPrincipalMultiplier_def (T : Matrix ι ι R) :
    IsPrincipalMultiplier T =
      ((∀ i j, T i j = 0 ∨ T i j = 1) ∧
        (∀ i j, T i j = T j i) ∧
        (∀ i, T i i = 1) ∧
        ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
          (T i j = 1 ∧ T j k = 1 ∧ T k i = 1) ∨
            ((T i j = 1 ∧ T j k = 0 ∧ T k i = 0) ∨
              (T i j = 0 ∧ T j k = 1 ∧ T k i = 0) ∨
              (T i j = 0 ∧ T j k = 0 ∧ T k i = 1)) ∨
            (T i j = 0 ∧ T j k = 0 ∧ T k i = 0)) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsPrincipalMultiplier`. -/
@[grind =]
theorem isPrincipalMultiplier_iff {T : Matrix ι ι R} :
    IsPrincipalMultiplier T ↔
      (∀ i j, T i j = 0 ∨ T i j = 1) ∧
        (∀ i j, T i j = T j i) ∧
        (∀ i, T i i = 1) ∧
        ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
          (T i j = 1 ∧ T j k = 1 ∧ T k i = 1) ∨
            ((T i j = 1 ∧ T j k = 0 ∧ T k i = 0) ∨
              (T i j = 0 ∧ T j k = 1 ∧ T k i = 0) ∨
              (T i j = 0 ∧ T j k = 0 ∧ T k i = 1)) ∨
            (T i j = 0 ∧ T j k = 0 ∧ T k i = 0) :=
  Iff.rfl

/-- `PaperLib.Matrix.IsPrincipalMultiplier` is invariant under symmetric reindexing
`T.submatrix e e`. -/
theorem IsPrincipalMultiplier.submatrix {ι' : Type*} (e : ι' ≃ ι) {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) : IsPrincipalMultiplier (T.submatrix e e) :=
  ⟨fun i j ↦ hT.1 (e i) (e j), fun i j ↦ hT.2.1 (e i) (e j), fun i ↦ hT.2.2.1 (e i),
    fun _ _ _ hij hjk hki ↦
      hT.2.2.2 _ _ _ (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hki)⟩

/-- Equivalence characterization of `IsPrincipalMultiplier` under symmetric reindexing. -/
@[simp]
theorem isPrincipalMultiplier_submatrix_iff {ι' : Type*} (e : ι' ≃ ι) (T : Matrix ι ι R) :
    IsPrincipalMultiplier (T.submatrix e e) ↔ IsPrincipalMultiplier T :=
  ⟨fun h ↦ by
    have h' := h.submatrix e.symm
    simpa [Matrix.submatrix_submatrix] using h', fun h ↦ h.submatrix e⟩

/-- The all-`1` matrix satisfies `PaperLib.Matrix.IsPrincipalMultiplier`. -/
theorem isPrincipalMultiplier_of_ones :
    IsPrincipalMultiplier (Matrix.of (fun _ _ : ι ↦ (1 : R))) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ _ _ _ ↦ Or.inl ⟨rfl, rfl, rfl⟩⟩

end PrincipalMultiplier

end Matrix

end PaperLib

end
