/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Infinite Lower-Triangular Matrix Rings

Infinite lower-triangular `ℕ × ℕ` matrices, their ring and algebra structures, diagonal and scalar
subrings, principal `n × n` truncations and Banachiewicz–Bolt block formulas, unit and zero-divisor
characterizations, power/diagonal scaling transforms, Toeplitz and binomial-Toeplitz subalgebras,
checkerboard even-index submatrices, and bivariate formal power series generating functions.

## Main declarations

- `Combinatorics.LowerTriangularMatrix`, `of`, `ext_of_le`, `instSemiring`, `instRing`,
  `instAlgebra`, `mapRingHom`, `exists_mul_ne_comm`: ring, algebra, and functoriality structures.
- `diag`, `diagRingHom`, `IsDiag`, `diagSubring`, `scalar`, `scalarRingHom`: diagonal and scalar
  subrings and left/right diagonal scaling rules.
- `principal`, `principalRingHom`, `principalRow`, `principalCorner`,
  `principal_succ_submatrix_finSumFinEquiv`, `principalRow_mul`, `fromBlocks_principal_inv`:
  principal `n × n` truncations and `2 × 2` Banachiewicz–Bolt block identities.
- `isUnit_iff_forall_diag_isUnit`, `isUnit_iff_forall_diag_ne_zero`, `instInv`,
  `principalRow_inv`, `IsUnitriangular`, `unitriangularSubgroup`, `eq_zero_of_mul_eq_zero_left`,
  `eq_zero_of_mul_eq_zero_right`, `exists_topLeft_ne_zero_mul_eq_zero`, `scalePow`, `conjDiag`:
  units, block inversion, unitriangularity, zero divisors, and scaling/conjugation transforms.
- `toeplitz`, `toeplitzPowerSeriesRingHom`, `toeplitzInvSeq`, `binomToeplitz`, `IsEvenSupported`,
  `evenSubmatrix`, `columnGF`, `bivariateGF`: Toeplitz, binomial-Toeplitz, checkerboard, and
  bivariate formal power series interfaces.
-/

@[expose] public section
open scoped Polynomial Nat

namespace Combinatorics

/-- An infinite lower-triangular matrix indexed by `ℕ × ℕ` with entries in `R`, vanishing strictly
above the main diagonal (`n < j`). -/
structure LowerTriangularMatrix (R : Type*) [Zero R] where
  /-- Entry at row `n` and column `j`. -/
  entry : ℕ → ℕ → R
  /-- Upper-triangular vanishing condition: entries with `n < j` are zero. -/
  entry_eq_zero_of_lt : ∀ {n j : ℕ}, n < j → entry n j = 0

namespace LowerTriangularMatrix

/-! ### Carrier, Coercion, and Constructor API -/

section Zero
variable {R : Type*} [Zero R] (f : ℕ → ℕ → R)
/-- Coercion of an infinite lower-triangular matrix to its entry function `ℕ → ℕ → R`. -/
instance instCoeFun : CoeFun (LowerTriangularMatrix R) (fun _ ↦ ℕ → ℕ → R) := ⟨entry⟩

/-- Two infinite lower-triangular matrices are equal if all their `(n, j)` entries agree. -/
@[ext] theorem ext_apply {A B : LowerTriangularMatrix R} (h : ∀ n j, A n j = B n j) : A = B := by
  cases A; cases B; congr; funext n j; exact h n j

@[simp, grind =] theorem apply_eq_zero_of_lt (A : LowerTriangularMatrix R) {n j : ℕ} (h : n < j) :
    A n j = 0 := A.entry_eq_zero_of_lt h

/-- Two infinite lower-triangular matrices are equal if their entries with `j ≤ n` agree. -/
theorem ext_of_le {A B : LowerTriangularMatrix R} (h : ∀ n j, j ≤ n → A n j = B n j) : A = B := by
  ext n j; obtain hle | hlt := le_or_gt j n; · exact h n j hle
  simp [hlt]

/-- Construct an infinite lower-triangular matrix from `f : ℕ → ℕ → R` by truncating `n < j`. -/
def of : LowerTriangularMatrix R :=
  ⟨fun n j ↦ if j ≤ n then f n j else 0, fun h ↦ ite_eq_right (not_le_of_gt h)⟩

/-- Definitional specification of `LowerTriangularMatrix.of`. -/
theorem of_def :
    of f = ⟨fun n j ↦ if j ≤ n then f n j else 0, fun h ↦ ite_eq_right (not_le_of_gt h)⟩ := rfl

/-- Entrywise formula for `LowerTriangularMatrix.of`. -/
theorem of_apply (n j : ℕ) : of f n j = if j ≤ n then f n j else 0 := rfl

@[simp, grind =] theorem of_apply_of_le {n j : ℕ} (h : j ≤ n) : of f n j = f n j := ite_eq_left h

/-- Entries of `of f` strictly above the main diagonal vanish. -/
@[grind =] theorem of_apply_of_lt {n j : ℕ} (h : n < j) : of f n j = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- Zero infinite lower-triangular matrix. -/
instance instZero : Zero (LowerTriangularMatrix R) := ⟨⟨fun _ _ ↦ 0, fun _ ↦ rfl⟩⟩

/-- Default `Inhabited` instance given by the zero matrix. -/
instance instInhabited : Inhabited (LowerTriangularMatrix R) := ⟨0⟩

@[simp, grind =] theorem zero_apply (n j : ℕ) : (0 : LowerTriangularMatrix R) n j = 0 := rfl
end Zero

/-! ### Ring, Algebra, and Functoriality -/

section One
variable {R : Type*} [Zero R] [One R]
/-- Identity infinite lower-triangular matrix with `1` on the main diagonal and `0` elsewhere. -/
instance instOne : One (LowerTriangularMatrix R) :=
  ⟨⟨fun n j ↦ if n = j then 1 else 0, fun h ↦ ite_eq_right h.ne⟩⟩

@[simp, grind =] theorem one_apply (n j : ℕ) :
    (1 : LowerTriangularMatrix R) n j = if n = j then 1 else 0 := rfl

/-- Diagonal entries of the identity matrix equal `1`. -/
@[grind =] theorem one_apply_diag (n : ℕ) : (1 : LowerTriangularMatrix R) n n = 1 := ite_eq_left rfl

/-- Off-diagonal entries of the identity matrix vanish. -/
theorem one_apply_of_ne {n j : ℕ} (h : n ≠ j) : (1 : LowerTriangularMatrix R) n j = 0 :=
  ite_eq_right h
end One
section AddOps
variable {S R : Type*}
/-- Pointwise addition of infinite lower-triangular matrices. -/
instance instAdd [AddZeroClass R] : Add (LowerTriangularMatrix R) :=
  ⟨fun A B ↦ ⟨fun n j ↦ A n j + B n j, fun h ↦ by simp [h]⟩⟩

@[simp, grind =] theorem add_apply [AddZeroClass R] (A B : LowerTriangularMatrix R) (n j : ℕ) :
    (A + B) n j = A n j + B n j := rfl

/-- Pointwise negation of infinite lower-triangular matrices. -/
instance instNeg [NegZeroClass R] : Neg (LowerTriangularMatrix R) :=
  ⟨fun A ↦ ⟨fun n j ↦ -A n j, fun h ↦ by simp [h]⟩⟩

@[simp, grind =] theorem neg_apply [NegZeroClass R] (A : LowerTriangularMatrix R) (n j : ℕ) :
    (-A) n j = -A n j := rfl

/-- Pointwise subtraction of infinite lower-triangular matrices. -/
instance instSub [SubNegZeroMonoid R] : Sub (LowerTriangularMatrix R) :=
  ⟨fun A B ↦ ⟨fun n j ↦ A n j - B n j, fun h ↦ by simp [h]⟩⟩

@[simp, grind =] theorem sub_apply [SubNegZeroMonoid R] (A B : LowerTriangularMatrix R) (n j : ℕ) :
    (A - B) n j = A n j - B n j := rfl

/-- Pointwise scalar multiplication on infinite lower-triangular matrices. -/
instance instSMul [Zero R] [SMulZeroClass S R] : SMul S (LowerTriangularMatrix R) :=
  ⟨fun c A ↦ ⟨fun n j ↦ c • A n j, fun h ↦ by simp [h]⟩⟩

@[simp, grind =] theorem smul_apply [Zero R] [SMulZeroClass S R] (c : S)
    (A : LowerTriangularMatrix R) (n j : ℕ) : (c • A) n j = c • A n j := rfl

/-- Cauchy-interval matrix multiplication `(A * B) n j = ∑ k ∈ Finset.Icc j n, A n k * B k j`. -/
instance instMul [AddCommMonoid R] [Mul R] : Mul (LowerTriangularMatrix R) :=
  ⟨fun A B ↦ ⟨fun n j ↦ ∑ k ∈ Finset.Icc j n, A n k * B k j,
    fun h ↦ by simp [Finset.Icc_eq_empty_of_lt h]⟩⟩

@[simp, grind =] theorem mul_apply [AddCommMonoid R] [Mul R] (A B : LowerTriangularMatrix R)
    (n j : ℕ) : (A * B) n j = ∑ k ∈ Finset.Icc j n, A n k * B k j := rfl

/-- Diagonal entry of a matrix product equals the product of the diagonal entries. -/
@[grind =] theorem mul_apply_diag [AddCommMonoid R] [Mul R] (A B : LowerTriangularMatrix R)
    (n : ℕ) : (A * B) n n = A n n * B n n := by simp

/-- Natural number cast into the diagonal of `LowerTriangularMatrix R`. -/
instance instNatCast [AddMonoidWithOne R] : NatCast (LowerTriangularMatrix R) :=
  ⟨fun m ↦ ⟨fun n j ↦ if n = j then (m : R) else 0, fun h ↦ ite_eq_right h.ne⟩⟩

@[simp, grind =] theorem natCast_apply [AddMonoidWithOne R] (m n j : ℕ) :
    (m : LowerTriangularMatrix R) n j = if n = j then (m : R) else 0 := rfl

/-- Integer cast into the diagonal of `LowerTriangularMatrix R`. -/
instance instIntCast [AddGroupWithOne R] : IntCast (LowerTriangularMatrix R) :=
  ⟨fun m ↦ ⟨fun n j ↦ if n = j then (m : R) else 0, fun h ↦ ite_eq_right h.ne⟩⟩

@[simp, grind =] theorem intCast_apply [AddGroupWithOne R] (m : ℤ) (n j : ℕ) :
    (m : LowerTriangularMatrix R) n j = if n = j then (m : R) else 0 := rfl
end AddOps
/-- Additive commutative monoid structure on `LowerTriangularMatrix R`. -/
instance instAddCommMonoid {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (LowerTriangularMatrix R) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  nsmul := (· • ·)
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _

/-- Additive commutative group structure on `LowerTriangularMatrix R`. -/
instance instAddCommGroup {R : Type*} [AddCommGroup R] : AddCommGroup (LowerTriangularMatrix R) :=
  { instAddCommMonoid with
    neg := Neg.neg, sub := Sub.sub, zsmul := (· • ·)
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    zsmul_zero' := fun _ ↦ by ext; exact zero_zsmul _
    zsmul_succ' := fun _ _ ↦ by ext; exact SubNegMonoid.zsmul_succ' _ _
    zsmul_neg' := fun _ _ ↦ by ext; exact SubNegMonoid.zsmul_neg' _ _ }

private lemma sum_Icc_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (j n : ℕ) :
    (∑ l ∈ Finset.Icc j n, ∑ k ∈ Finset.Icc l n, f k l) =
      ∑ k ∈ Finset.Icc j n, ∑ l ∈ Finset.Icc j k, f k l := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) ?_
    (fun _ _ ↦ rfl) <;> rintro ⟨a, b⟩ h
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢; omega
  · refine ⟨⟨b, a⟩, ?_, rfl⟩; simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢; omega

private lemma sum_Icc_add_right {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j d : ℕ) :
    (∑ k ∈ Finset.Icc j (j + d), f k) = ∑ s ∈ Finset.range (d + 1), f (j + s) := by
  refine Finset.sum_bij (fun k _ ↦ k - j) (fun k hk ↦ ?_) (fun _ hk₁ _ hk₂ _ ↦ ?_)
    (fun s hs ↦ ⟨j + s, ?_, by omega⟩) (fun _ hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hk; congr 1; omega

/-- Semiring structure on `LowerTriangularMatrix R` for a semiring `R`. -/
instance instSemiring {R : Type*} [Semiring R] : Semiring (LowerTriangularMatrix R) :=
  { instAddCommMonoid with
    one := 1, mul := (· * ·), natCast := NatCast.natCast, npow := npowRec
    left_distrib := fun _ _ _ ↦ by
      ext; simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
    right_distrib := fun _ _ _ ↦ by
      ext; simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
    zero_mul := fun _ ↦ by ext; simp, mul_zero := fun _ ↦ by ext; simp
    mul_assoc := fun A B C ↦ by
      ext n j; simp only [mul_apply, Finset.sum_mul, Finset.mul_sum,
        sum_Icc_swap (fun k l ↦ A n k * B k l * C l j)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    one_mul := fun A ↦ ext_of_le fun n j hjn ↦ by
      rw [mul_apply, Finset.sum_eq_single n (fun k _ h ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hjn, le_rfl⟩) h)]; simp
    mul_one := fun A ↦ ext_of_le fun n j hjn ↦ by
      rw [mul_apply, Finset.sum_eq_single j (fun k _ h ↦ by simp [h])
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hjn⟩) h)]; simp
    natCast_zero := by ext; simp only [natCast_apply, zero_apply]; split_ifs <;> simp
    natCast_succ := fun _ ↦ by
      ext; simp only [natCast_apply, add_apply, one_apply]; split_ifs <;> simp }

@[simp, grind =] theorem pow_apply_diag {R : Type*} [Semiring R] (A : LowerTriangularMatrix R)
    (m n : ℕ) : (A ^ m) n n = (A n n) ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, mul_apply_diag, ih, pow_succ]

/-- Ring structure on `LowerTriangularMatrix R` for a ring `R`. -/
instance instRing {R : Type*} [Ring R] : Ring (LowerTriangularMatrix R) :=
  { instSemiring, instAddCommGroup with
    intCast := IntCast.intCast
    intCast_ofNat := fun _ ↦ by ext; simp only [intCast_apply, natCast_apply]; split_ifs <;> simp
    intCast_negSucc := fun _ ↦ by
      ext; simp only [intCast_apply, neg_apply, natCast_apply]
      split_ifs <;> simp [Int.negSucc_eq] }

/-- Module structure on `LowerTriangularMatrix R` induced entrywise from `Module S R`. -/
instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (LowerTriangularMatrix R) where
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  zero_smul _ := by ext; exact zero_smul _ _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _

/-- `S`-algebra structure on `LowerTriangularMatrix R` when `R` is an `S`-algebra. -/
instance instAlgebra {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R] :
    Algebra S (LowerTriangularMatrix R) := Algebra.ofModule
  (fun _ _ _ ↦ by ext; simp only [mul_apply, smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum])
  (fun _ _ _ ↦ by ext; simp only [mul_apply, smul_apply, Algebra.mul_smul_comm, Finset.smul_sum])

@[simp, grind =] theorem algebraMap_apply {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (s : S) (n j : ℕ) :
    algebraMap S (LowerTriangularMatrix R) s n j = if n = j then algebraMap S R s else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Infinite lower-triangular matrices over `ℤ` form a non-commutative ring. -/
theorem exists_mul_ne_comm : ∃ A B : LowerTriangularMatrix ℤ, A * B ≠ B * A := by
  refine ⟨of fun n j ↦ if n = 1 ∧ j = 0 then 1 else 0,
    of fun n j ↦ if n = 0 ∧ j = 0 then 1 else 0, fun h ↦ ?_⟩
  have h10 := congrArg (fun M ↦ M 1 0) h
  rw [mul_apply, mul_apply, show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide] at h10
  norm_num at h10
section MapRingHom
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
/-- Ring homomorphism on `LowerTriangularMatrix` induced entrywise by `φ : R →+* S`. -/
def mapRingHom (φ : R →+* S) : LowerTriangularMatrix R →+* LowerTriangularMatrix S where
  toFun A := ⟨fun n j ↦ φ (A n j), fun h ↦ by simp [h]⟩
  map_one' := by ext n j; simp only [one_apply]; split_ifs <;> simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp, grind =] theorem mapRingHom_apply (φ : R →+* S) (A : LowerTriangularMatrix R) (n j : ℕ) :
    mapRingHom φ A n j = φ (A n j) := rfl

/-- `mapRingHom` commutes with the `of` constructor. -/
theorem mapRingHom_of (φ : R →+* S) (f : ℕ → ℕ → R) :
    mapRingHom φ (of f) = of fun n j ↦ φ (f n j) := ext_of_le fun _ _ h ↦ by simp [h]

@[simp] theorem mapRingHom_id : mapRingHom (.id R) = .id (LowerTriangularMatrix R) := by ext; rfl

/-- Composition law for `mapRingHom`. -/
theorem mapRingHom_comp (ψ : S →+* T) (φ : R →+* S) :
    (mapRingHom ψ).comp (mapRingHom φ) = mapRingHom (ψ.comp φ) := by ext; rfl
end MapRingHom

/-! ### Diagonal and Scalar Subrings -/

section DiagZero
variable {R : Type*} [Zero R] (d : ℕ → R)
/-- Diagonal matrix with diagonal sequence `d : ℕ → R` and zeros off the diagonal. -/
def diag : LowerTriangularMatrix R := of fun n j ↦ if n = j then d n else 0

/-- Definitional characterization of `LowerTriangularMatrix.diag`. -/
theorem diag_def : diag d = of fun n j ↦ if n = j then d n else 0 := rfl

/-- Entrywise formula for `diag d`. -/
theorem diag_apply (n j : ℕ) : diag d n j = if n = j then d n else 0 := by
  rw [diag_def, of_apply]; split_ifs <;> first | rfl | omega

@[simp, grind =] theorem diag_apply_self (n : ℕ) : diag d n n = d n := by simp [diag_apply]

/-- Off-diagonal entries of `diag d` vanish. -/
@[grind =] theorem diag_apply_of_ne {n j} (h : n ≠ j) : diag d n j = 0 := by simp [diag_apply, h]

@[simp, grind =] theorem diag_zero : diag (0 : ℕ → R) = 0 := by ext; simp [diag_apply]

/-- Predicate characterizing diagonal matrices inside `LowerTriangularMatrix R`. -/
def IsDiag (A : LowerTriangularMatrix R) : Prop := ∀ n j, n ≠ j → A n j = 0

/-- Definitional characterization of `IsDiag`. -/
theorem isDiag_def (A : LowerTriangularMatrix R) : IsDiag A = ∀ n j, n ≠ j → A n j = 0 := rfl

/-- Characterization of `IsDiag` as vanishing of all off-diagonal entries. -/
theorem isDiag_iff {A : LowerTriangularMatrix R} :
    IsDiag A ↔ ∀ n j, n ≠ j → A n j = 0 := Iff.rfl

/-- Every matrix constructed via `diag` satisfies `IsDiag`. -/
theorem isDiag_diag : IsDiag (diag d) := fun _ _ h ↦ diag_apply_of_ne d h

/-- Scalar lower-triangular matrix with constant diagonal `c`. -/
def scalar (c : R) : LowerTriangularMatrix R := diag fun _ ↦ c

/-- Definitional characterization of `LowerTriangularMatrix.scalar`. -/
theorem scalar_def (c : R) : scalar c = diag fun _ ↦ c := rfl

/-- Entrywise formula for `scalar c`. -/
theorem scalar_apply (c : R) (n j : ℕ) : scalar c n j = if n = j then c else 0 := diag_apply _ n j

@[simp, grind =] theorem scalar_apply_self (c : R) (n : ℕ) : scalar c n n = c := diag_apply_self _ n
end DiagZero
@[simp, grind =] theorem diag_one {R : Type*} [Zero R] [One R] : diag (1 : ℕ → R) = 1 :=
  by ext; simp [diag_apply]

/-- `diag` preserves pointwise addition. -/
theorem diag_add {R : Type*} [AddZeroClass R] (d e : ℕ → R) : diag (d + e) = diag d + diag e := by
  ext n j; simp only [diag_apply, Pi.add_apply, add_apply]; split_ifs <;> simp
section DiagSemiring
variable {R : Type*} [Semiring R]
@[simp high, grind =] theorem diag_mul_apply (α : ℕ → R) (A : LowerTriangularMatrix R) (n j : ℕ) :
    (diag α * A) n j = α n * A n j := by
  obtain hle | hlt := le_or_gt j n; · rw [mul_apply, Finset.sum_eq_single n
    (fun k _ h ↦ by simp [diag_apply_of_ne α (Ne.symm h)])
    (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩) h)]; simp
  simp [hlt]

@[simp high, grind =] theorem mul_diag_apply (A : LowerTriangularMatrix R) (β : ℕ → R) (n j : ℕ) :
    (A * diag β) n j = A n j * β j := by
  obtain hle | hlt := le_or_gt j n; · rw [mul_apply, Finset.sum_eq_single j
    (fun k _ h ↦ by simp [diag_apply_of_ne β h])
    (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩) h)]; simp
  simp [hlt]

/-- Two-sided diagonal scaling entry formula. -/
theorem diag_mul_mul_diag_apply (α β : ℕ → R) (A : LowerTriangularMatrix R) (n j : ℕ) :
    (diag α * A * diag β) n j = α n * A n j * β j := by rw [mul_diag_apply, diag_mul_apply]

/-- `diag` commutes with pointwise multiplication of sequences. -/
theorem diag_mul_diag (d e : ℕ → R) : diag d * diag e = diag (d * e) := by
  ext n j; rw [diag_mul_apply, diag_apply, diag_apply]; split_ifs <;> simp

/-- Ring homomorphism embedding sequences `ℕ → R` as diagonal matrices. -/
def diagRingHom : (ℕ → R) →+* LowerTriangularMatrix R where
  toFun := diag
  map_one' := diag_one
  map_mul' d e := (diag_mul_diag d e).symm
  map_zero' := diag_zero
  map_add' := diag_add

@[simp, grind =] theorem diagRingHom_apply (d : ℕ → R) : diagRingHom d = diag d := rfl

/-- Ring homomorphism embedding scalars `R` as constant-diagonal matrices. -/
def scalarRingHom : R →+* LowerTriangularMatrix R := diagRingHom.comp (Pi.constRingHom ℕ R)

@[simp, grind =] theorem scalarRingHom_apply (c : R) : scalarRingHom c = scalar c := rfl

@[simp high, grind =] theorem scalar_mul_apply (c : R) (A : LowerTriangularMatrix R) (n j : ℕ) :
    (scalar c * A) n j = c * A n j := diag_mul_apply _ A n j

@[simp high, grind =] theorem mul_scalar_apply (A : LowerTriangularMatrix R) (c : R) (n j : ℕ) :
    (A * scalar c) n j = A n j * c := mul_diag_apply A _ n j
end DiagSemiring
/-- Subring of diagonal matrices inside `LowerTriangularMatrix R`. -/
def diagSubring (R : Type*) [Ring R] : Subring (LowerTriangularMatrix R) where
  carrier := {A | IsDiag A}
  one_mem' _ _ h := ite_eq_right h
  zero_mem' _ _ _ := rfl
  mul_mem' {A B} hA hB n j hnj := by
    obtain hle | hlt := le_or_gt j n
    · rw [mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hnk : n = k
      · subst hnk; rw [hB n j hnj, mul_zero]
      · rw [hA n k hnk, zero_mul]
    · exact apply_eq_zero_of_lt _ hlt
  add_mem' {A B} hA hB n j hnj := by rw [add_apply, hA n j hnj, hB n j hnj, add_zero]
  neg_mem' {A} hA n j hnj := by rw [neg_apply, hA n j hnj, neg_zero]

@[simp, grind =] theorem mem_diagSubring_iff {R : Type*} [Ring R] {A : LowerTriangularMatrix R} :
    A ∈ diagSubring R ↔ IsDiag A := Iff.rfl

/-- Over a commutative ring `R`, the diagonal subring `diagSubring R` is commutative. -/
instance instCommRingDiagSubring {R : Type*} [CommRing R] : CommRing (diagSubring R) :=
  { (inferInstance : Ring (diagSubring R)) with
    mul_comm := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ Subtype.ext <| by
      ext n j; by_cases hnj : n = j
      · subst hnj; change (A * B) n n = (B * A) n n; rw [mul_apply_diag, mul_apply_diag, mul_comm]
      · exact ((diagSubring R).mul_mem hA hB n j hnj).trans
          ((diagSubring R).mul_mem hB hA n j hnj).symm }

/-! ### Principal Truncations and 2x2 Block Decomposition -/

section PrincipalZero
variable {R : Type*} [Zero R] (n : ℕ) (A : LowerTriangularMatrix R)
/-- Principal top-left `n × n` truncation of an infinite lower-triangular matrix. -/
def principal : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ A i.1 j.1

/-- Definitional characterization of `LowerTriangularMatrix.principal`. -/
theorem principal_def : principal n A = Matrix.of fun i j ↦ A i.1 j.1 := rfl

@[simp, grind =] theorem principal_apply (i j : Fin n) : principal n A i j = A i.1 j.1 := rfl

/-- Entries strictly above the diagonal of `principal n A` vanish. -/
theorem principal_apply_eq_zero_of_lt {i j : Fin n} (h : i < j) : principal n A i j = 0 :=
  A.apply_eq_zero_of_lt h

/-- Two infinite lower-triangular matrices are equal if all principal `n × n` truncations agree. -/
theorem ext_principal {A B : LowerTriangularMatrix R} (h : ∀ n, principal n A = principal n B) :
    A = B := by
  ext i j; exact congrArg (fun M ↦ M ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩) (h (max i j + 1))

@[simp] theorem principal_zero : principal n (0 : LowerTriangularMatrix R) = 0 := rfl

/-- Bottom-left `1 × n` row block `[A n 0, ..., A n (n - 1)]` of `principal (n + 1) A`. -/
def principalRow : Matrix (Fin 1) (Fin n) R := Matrix.of fun _ j ↦ A n j.1

/-- Definitional characterization of `LowerTriangularMatrix.principalRow`. -/
theorem principalRow_def : principalRow n A = Matrix.of fun _ j ↦ A n j.1 := rfl

@[simp, grind =] theorem principalRow_apply (i : Fin 1) (j : Fin n) :
    principalRow n A i j = A n j.1 := rfl

/-- Bottom-right `1 × 1` corner block `[A n n]` of `principal (n + 1) A`. -/
def principalCorner : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ A n n

/-- Definitional characterization of `LowerTriangularMatrix.principalCorner`. -/
theorem principalCorner_def : principalCorner n A = Matrix.of fun _ _ ↦ A n n := rfl

@[simp, grind =] theorem principalCorner_apply (i j : Fin 1) :
    principalCorner n A i j = A n n := rfl

/-- Reindexing `principal (n + 1) A` along `finSumFinEquiv` yields its `2 × 2` block matrix. -/
theorem principal_succ_submatrix_finSumFinEquiv :
    (principal (n + 1) A).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (principal n A) 0 (principalRow n A) (principalCorner n A) := by
  ext (i | i) (j | j) <;> simp [Fin.eq_zero, fun (x : Fin n) ↦ x.2]

/-- Inverse form of the `2 × 2` block decomposition of `principal (n + 1) A`. -/
theorem principal_succ_eq_fromBlocks_submatrix :
    principal (n + 1) A = (Matrix.fromBlocks (principal n A) 0 (principalRow n A)
      (principalCorner n A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [← principal_succ_submatrix_finSumFinEquiv]; ext; simp
end PrincipalZero
@[simp] theorem principal_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    principal n (1 : LowerTriangularMatrix R) = 1 := by ext; simp [Matrix.one_apply, Fin.ext_iff]

@[simp] theorem principal_add {R : Type*} [AddZeroClass R] (n : ℕ)
    (A B : LowerTriangularMatrix R) : principal n (A + B) = principal n A + principal n B := rfl
section PrincipalSemiring
variable {R : Type*} [Semiring R] (n : ℕ) (A B : LowerTriangularMatrix R)
@[simp] theorem principal_mul : principal n (A * B) = principal n A * principal n B := by
  ext i j; simp only [principal_apply, Matrix.mul_apply]; obtain hle | hlt := le_or_gt j.1 i.1
  · rw [mul_apply]; symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k.1) ?_ (fun _ _ _ _ _ _ h ↦ Fin.ext h) ?_
      (fun _ _ _ ↦ rfl)
    · intro k _ hk; simp only [Finset.mem_Icc]
      refine ⟨?_, ?_⟩ <;> by_contra h <;> exact hk (by simp [Nat.lt_of_not_ge h])
    · intro m hm hne; rw [Finset.mem_Icc] at hm
      exact ⟨⟨m, Nat.lt_of_le_of_lt hm.2 i.2⟩, Finset.mem_univ _, hne, rfl⟩
  · rw [apply_eq_zero_of_lt _ hlt]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain hik | hki := lt_or_ge i.1 k.1; · simp [hik]
    simp [lt_of_le_of_lt hki hlt]

/-- Principal `n × n` truncation as a ring homomorphism `LowerTriangularMatrix R →+* Matrix`. -/
def principalRingHom : LowerTriangularMatrix R →+* Matrix (Fin n) (Fin n) R where
  toFun := principal n
  map_one' := principal_one n
  map_mul' := principal_mul n
  map_zero' := principal_zero n
  map_add' := principal_add n

@[simp, grind =] theorem principalRingHom_apply : principalRingHom n A = principal n A := rfl

/-- Block multiplication identity for principal `(n + 1) × (n + 1)` truncations. -/
theorem fromBlocks_principal_mul :
    Matrix.fromBlocks (principal n A) 0 (principalRow n A) (principalCorner n A) *
        Matrix.fromBlocks (principal n B) 0 (principalRow n B) (principalCorner n B) =
      Matrix.fromBlocks (principal n (A * B)) 0 (principalRow n (A * B))
        (principalCorner n (A * B)) := by
  rw [← principal_succ_submatrix_finSumFinEquiv, ← principal_succ_submatrix_finSumFinEquiv,
    ← principal_succ_submatrix_finSumFinEquiv, principal_mul]
  exact Matrix.submatrix_mul_equiv (principal (n + 1) A) (principal (n + 1) B)
    finSumFinEquiv finSumFinEquiv finSumFinEquiv

/-- Row-block multiplication recurrence `principalRow n (A * B) = principalRow n A * principal n B
+ A n n • principalRow n B`. -/
theorem principalRow_mul :
    principalRow n (A * B) = principalRow n A * principal n B + A n n • principalRow n B := by
  have h := congrArg Matrix.toBlocks₂₁ (fromBlocks_principal_mul n A B)
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₁] at h
  rw [← h]; congr 1; ext; simp [Matrix.mul_apply]
end PrincipalSemiring

/-! ### Units, Banachiewicz-Bolt Block Inversion, Unitriangularity, and Zero Divisors -/

/-- Diagonal entries of any unit in `LowerTriangularMatrix R` are units in `R`. -/
theorem isUnit_diag {R : Type*} [Semiring R] {A : LowerTriangularMatrix R} (hA : IsUnit A)
    (n : ℕ) : IsUnit (A n n) := by
  rcases hA with ⟨u, rfl⟩
  have h1 := congrArg (fun M ↦ M n n) u.val_inv; have h2 := congrArg (fun M ↦ M n n) u.inv_val
  rw [mul_apply_diag, one_apply_diag] at h1 h2; exact ⟨⟨u.val n n, u.inv n n, h1, h2⟩, rfl⟩
section UnitsRing
variable {R : Type*} [Ring R]
private def rightInvAux (A : LowerTriangularMatrix R) (u : ℕ → Rˣ) (j : ℕ) : ℕ → R
  | 0 => ↑(u j)⁻¹
  | m + 1 => -↑(u (j + (m + 1)))⁻¹ * ∑ s ∈ (Finset.range (m + 1)).attach,
      have : s.1 < m + 1 := Finset.mem_range.mp s.2
      A (j + (m + 1)) (j + s.1) * rightInvAux A u j s.1

private lemma rightInvAux_succ (A : LowerTriangularMatrix R) (u : ℕ → Rˣ) (j m : ℕ) :
    rightInvAux A u j (m + 1) = -↑(u (j + (m + 1)))⁻¹ *
      ∑ s ∈ Finset.range (m + 1), A (j + (m + 1)) (j + s) * rightInvAux A u j s := by
  rw [rightInvAux]; dsimp only; rw [Finset.sum_attach (Finset.range (m + 1))
    (fun s ↦ A (j + (m + 1)) (j + s) * rightInvAux A u j s)]

private def leftInvAux (A : LowerTriangularMatrix R) (u : ℕ → Rˣ) : ℕ → ℕ → R
  | 0, j => ↑(u j)⁻¹
  | m + 1, j => -(∑ s ∈ (Finset.range (m + 1)).attach,
      have : m - s.1 < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m s.1)
      leftInvAux A u (m - s.1) (j + s.1 + 1) * A (j + s.1 + 1) j) * ↑(u j)⁻¹

private lemma leftInvAux_succ (A : LowerTriangularMatrix R) (u : ℕ → Rˣ) (m j : ℕ) :
    leftInvAux A u (m + 1) j = -(∑ s ∈ Finset.range (m + 1),
      leftInvAux A u (m - s) (j + s + 1) * A (j + s + 1) j) * ↑(u j)⁻¹ := by
  rw [leftInvAux]; dsimp only; rw [Finset.sum_attach (Finset.range (m + 1))
    (fun s ↦ leftInvAux A u (m - s) (j + s + 1) * A (j + s + 1) j)]

/-- Over any ring `R`, `A` is a unit if and only if every diagonal entry `A n n` is a unit. -/
theorem isUnit_iff_forall_diag_isUnit {A : LowerTriangularMatrix R} :
    IsUnit A ↔ ∀ n, IsUnit (A n n) := by
  refine ⟨isUnit_diag, fun hA ↦ ?_⟩
  let u : ℕ → Rˣ := fun n ↦ (hA n).unit
  have hu : ∀ n, (u n : R) = A n n := fun n ↦ (hA n).unit_spec
  let B := of fun n j ↦ rightInvAux A u j (n - j); let C := of fun n j ↦ leftInvAux A u (n - j) j
  have hAB : A * B = 1 := ext_of_le fun n j hjn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
    rw [mul_apply, sum_Icc_add_right, show (∑ s ∈ Finset.range (d + 1),
        A (j + d) (j + s) * B (j + s) j) =
      ∑ s ∈ Finset.range (d + 1), A (j + d) (j + s) * rightInvAux A u j s from
        Finset.sum_congr rfl fun s _ ↦ by simp [B]]
    cases d with
    | zero => rw [Finset.range_one, Finset.sum_singleton, rightInvAux]; simp [← hu j]
    | succ m =>
      rw [Finset.sum_range_succ, rightInvAux_succ, ← hu (j + (m + 1)), one_apply_of_ne (by omega),
        ← mul_assoc, mul_neg, Units.mul_inv, neg_one_mul, add_neg_cancel]
  have hCA : C * A = 1 := ext_of_le fun n j hjn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn; rw [mul_apply, sum_Icc_add_right]
    cases d with
    | zero => rw [Finset.range_one, Finset.sum_singleton]; simp [C, leftInvAux, ← hu j]
    | succ m =>
      rw [Finset.sum_range_succ', show (∑ s ∈ Finset.range (m + 1),
          C (j + (m + 1)) (j + (s + 1)) * A (j + (s + 1)) j) =
        ∑ s ∈ Finset.range (m + 1), leftInvAux A u (m - s) (j + s + 1) * A (j + s + 1) j from
          Finset.sum_congr rfl fun s hs ↦ by
            rw [Finset.mem_range] at hs; rw [of_apply_of_le _ (by omega),
              show j + (m + 1) - (j + (s + 1)) = m - s by omega,
              show j + (s + 1) = j + s + 1 by omega]]
      have hC0 : C (j + (m + 1)) j = leftInvAux A u (m + 1) j := by simp [C]
      rw [Nat.add_zero j, hC0, leftInvAux_succ, ← hu j]
      change _ = (1 : LowerTriangularMatrix R) (j + (m + 1)) j
      rw [one_apply_of_ne (by omega), neg_mul, neg_mul, mul_assoc, Units.inv_mul, mul_one,
        add_neg_cancel]
  have hCB : C = B := by rw [← mul_one C, ← hAB, ← mul_assoc, hCA, one_mul]
  exact ⟨⟨A, B, hAB, hCB ▸ hCA⟩, rfl⟩

/-- Totalized inverse on `LowerTriangularMatrix R` via `Ring.inverse`. -/
noncomputable instance instInv : Inv (LowerTriangularMatrix R) := ⟨Ring.inverse⟩
section InvProps
variable {A B : LowerTriangularMatrix R}
/-- Definitional characterization of `A⁻¹` as `Ring.inverse A`. -/
theorem inv_def (A : LowerTriangularMatrix R) : A⁻¹ = Ring.inverse A := rfl

/-- Right inverse identity `A * A⁻¹ = 1` for units in `LowerTriangularMatrix R`. -/
theorem mul_inv_of_isUnit (hA : IsUnit A) : A * A⁻¹ = 1 := Ring.mul_inverse_cancel A hA

/-- Left inverse identity `A⁻¹ * A = 1` for units in `LowerTriangularMatrix R`. -/
theorem inv_mul_of_isUnit (hA : IsUnit A) : A⁻¹ * A = 1 := Ring.inverse_mul_cancel A hA

/-- Non-units invert to `0` under totalized inversion. -/
theorem inv_of_not_isUnit (hA : ¬ IsUnit A) : A⁻¹ = 0 := Ring.inverse_non_unit A hA

@[simp, grind =] theorem inv_one : (1 : LowerTriangularMatrix R)⁻¹ = 1 :=
  Ring.inverse_one (LowerTriangularMatrix R)

/-- Uniqueness of the inverse from `A * B = 1` when `IsUnit A`. -/
theorem inv_eq_of_mul_eq_one_right (hA : IsUnit A) (h : A * B = 1) : A⁻¹ = B := by
  rw [← mul_one A⁻¹, ← h, ← mul_assoc, inv_mul_of_isUnit hA, one_mul]

/-- Uniqueness of the inverse from `B * A = 1` when `IsUnit A`. -/
theorem inv_eq_of_mul_eq_one_left (hA : IsUnit A) (h : B * A = 1) : A⁻¹ = B := by
  rw [← one_mul A⁻¹, ← h, mul_assoc, mul_inv_of_isUnit hA, mul_one]

/-- Double-inverse involutivity for units in `LowerTriangularMatrix R`. -/
theorem inv_inv_of_isUnit (hA : IsUnit A) : A⁻¹⁻¹ = A :=
  inv_eq_of_mul_eq_one_right ⟨⟨A⁻¹, A, inv_mul_of_isUnit hA, mul_inv_of_isUnit hA⟩, rfl⟩
    (inv_mul_of_isUnit hA)

@[simp, grind =] theorem isUnit_inv_iff : IsUnit A⁻¹ ↔ IsUnit A := by
  refine ⟨fun hInv ↦ ?_, fun hA ↦ ⟨⟨A⁻¹, A, inv_mul_of_isUnit hA, mul_inv_of_isUnit hA⟩, rfl⟩⟩
  by_contra hnot; rw [inv_of_not_isUnit hnot, isUnit_zero_iff] at hInv
  have hsub : Subsingleton (LowerTriangularMatrix R) := subsingleton_of_zero_eq_one hInv
  exact hnot (Subsingleton.elim A 1 ▸ isUnit_one)

/-- Diagonal entries of `A⁻¹` for a unit `A` equal `Ring.inverse (A n n)`. -/
theorem inv_apply_diag_of_isUnit (hA : IsUnit A) (n : ℕ) : A⁻¹ n n = Ring.inverse (A n n) := by
  have hu := isUnit_diag hA n; rw [← hu.unit_spec, Ring.inverse_unit]
  apply Units.eq_inv_of_mul_eq_one_left
  rw [hu.unit_spec]; simpa using congrArg (fun M ↦ M n n) (mul_inv_of_isUnit hA)

/-- Diagonal entries of `A⁻¹` expressed directly via `(hA n).unit⁻¹` when `∀ n, IsUnit (A n n)`. -/
theorem inv_apply_diag_of_forall_isUnit (hA : ∀ n, IsUnit (A n n)) (n : ℕ) :
    A⁻¹ n n = ↑((hA n).unit⁻¹) := by
  let v := (hA n).unit; have hv : (v : R) = A n n := (hA n).unit_spec
  change A⁻¹ n n = ((v⁻¹ : Rˣ) : R)
  rw [inv_apply_diag_of_isUnit (isUnit_iff_forall_diag_isUnit.mpr hA), ← hv, Ring.inverse_unit]

/-- Banachiewicz–Bolt row-block inversion formula for a unit `A : LowerTriangularMatrix R`. -/
theorem principalRow_inv (hA : IsUnit A) (n : ℕ) :
    principalRow n A⁻¹ =
      -(((isUnit_diag hA n).unit⁻¹ : Rˣ) : R) • (principalRow n A * principal n A⁻¹) := by
  have hrow : principalRow n (A * A⁻¹) = 0 := by
    rw [mul_inv_of_isUnit hA]; ext _ j; simp [Nat.ne_of_gt j.2]
  rw [principalRow_mul] at hrow; let u := (isUnit_diag hA n).unit
  rw [← one_smul R (principalRow n A⁻¹), ← Units.inv_mul u, mul_smul, (isUnit_diag hA n).unit_spec,
    eq_neg_of_add_eq_zero_right hrow, smul_neg, neg_smul]

/-- Banachiewicz–Bolt row-block inversion formula parameterized by `hA : ∀ n, IsUnit (A n n)`. -/
theorem principalRow_inv_of_forall_isUnit (hA : ∀ n, IsUnit (A n n)) (n : ℕ) :
    principalRow n A⁻¹ = -(((hA n).unit⁻¹ : Rˣ) : R) • (principalRow n A * principal n A⁻¹) := by
  have hU : IsUnit A := isUnit_iff_forall_diag_isUnit.mpr hA
  let v := (hA n).unit; have hv : (v : R) = A n n := (hA n).unit_spec
  rw [principalRow_inv hU n, (Units.eq_inv_of_mul_eq_one_left
    (by rw [(isUnit_diag hU n).unit_spec, ← hv, Units.mul_inv])).symm]

/-- Full `2 × 2` Banachiewicz–Bolt block inversion formula for `principal (n + 1) A⁻¹`. -/
theorem fromBlocks_principal_inv (hA : IsUnit A) (n : ℕ) :
    (principal (n + 1) A⁻¹).submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks
      (principal n A⁻¹) 0 (-(((isUnit_diag hA n).unit⁻¹ : Rˣ) : R) •
        (principalRow n A * principal n A⁻¹))
      (Matrix.of fun _ _ ↦ (((isUnit_diag hA n).unit⁻¹ : Rˣ) : R)) := by
  rw [principal_succ_submatrix_finSumFinEquiv, principalRow_inv hA n]
  congr 1; ext; simp [inv_apply_diag_of_forall_isUnit (isUnit_diag hA)]
end InvProps
end UnitsRing
/-- Over a division ring `K`, `A` is a unit if and only if every diagonal entry is nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero {K : Type*} [DivisionRing K] {A : LowerTriangularMatrix K} :
    IsUnit A ↔ ∀ n, A n n ≠ 0 := by simp [isUnit_iff_forall_diag_isUnit]

/-- Diagonal matrix inversion over a division ring when all diagonal entries are nonzero. -/
theorem inv_diag {K : Type*} [DivisionRing K] {d : ℕ → K} (hd : ∀ n, d n ≠ 0) :
    (diag d)⁻¹ = diag fun n ↦ (d n)⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (isUnit_iff_forall_diag_ne_zero.mpr fun n ↦ by simp [hd n]) ?_
  rw [diag_mul_diag, ← diag_one]; congr 1; ext n; exact mul_inv_cancel₀ (hd n)

/-- `mapRingHom` commutes with inversion on units. -/
theorem mapRingHom_inv_of_isUnit {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {A : LowerTriangularMatrix R} (hA : IsUnit A) : mapRingHom φ A⁻¹ = (mapRingHom φ A)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (hA.map (mapRingHom φ))
    (by rw [← map_mul, mul_inv_of_isUnit hA, map_one])).symm
section UnitsCommRing
variable {R : Type*} [CommRing R] {A B : LowerTriangularMatrix R}
/-- Over a commutative ring `R`, a one-sided right inverse `A * B = 1` forces `IsUnit A`. -/
theorem isUnit_of_mul_eq_one_right (h : A * B = 1) : IsUnit A :=
  isUnit_iff_forall_diag_isUnit.mpr fun n ↦
    IsUnit.of_mul_eq_one (B n n) (by simpa using congrArg (fun M ↦ M n n) h)

/-- Over a commutative ring `R`, `A * B = 1 ↔ B * A = 1` (Dedekind-finiteness). -/
theorem mul_eq_one_comm : A * B = 1 ↔ B * A = 1 := by
  have aux : ∀ {X Y : LowerTriangularMatrix R}, X * Y = 1 → Y * X = 1 := fun h ↦
    inv_eq_of_mul_eq_one_right (isUnit_of_mul_eq_one_right h) h ▸
      inv_mul_of_isUnit (isUnit_of_mul_eq_one_right h)
  exact ⟨aux, aux⟩

/-- Over a commutative ring `R`, `A * B = 1` implies `A⁻¹ = B` without assuming `IsUnit A`. -/
theorem inv_eq_of_mul_eq_one (h : A * B = 1) : A⁻¹ = B :=
  inv_eq_of_mul_eq_one_right (isUnit_of_mul_eq_one_right h) h
end UnitsCommRing
section Unitriangular
variable {R : Type*}
/-- Predicate characterizing unitriangular matrices (`∀ n, A n n = 1`). -/
def IsUnitriangular [Zero R] [One R] (A : LowerTriangularMatrix R) : Prop := ∀ n, A n n = 1

/-- Definitional characterization of `IsUnitriangular`. -/
theorem isUnitriangular_def [Zero R] [One R] (A : LowerTriangularMatrix R) :
    IsUnitriangular A = ∀ n, A n n = 1 := rfl

/-- Characterization of `IsUnitriangular` as having all diagonal entries equal to `1`. -/
theorem isUnitriangular_iff [Zero R] [One R] {A : LowerTriangularMatrix R} :
    IsUnitriangular A ↔ ∀ n, A n n = 1 := Iff.rfl

/-- Every unitriangular matrix over a ring is invertible. -/
theorem isUnit_of_isUnitriangular [Ring R] {A : LowerTriangularMatrix R} (hA : IsUnitriangular A) :
    IsUnit A := isUnit_iff_forall_diag_isUnit.mpr fun n ↦ by rw [hA n]; exact isUnit_one

/-- The inverse of a unitriangular matrix is unitriangular. -/
theorem isUnitriangular_inv [Ring R] {A : LowerTriangularMatrix R} (hA : IsUnitriangular A) :
    IsUnitriangular A⁻¹ := fun n ↦ by
  rw [inv_apply_diag_of_isUnit (isUnit_of_isUnitriangular hA) n, hA n, Ring.inverse_one]

/-- Subgroup of unitriangular units inside `(LowerTriangularMatrix R)ˣ`. -/
def unitriangularSubgroup (R : Type*) [Ring R] : Subgroup (LowerTriangularMatrix R)ˣ :=
  { carrier := {u | IsUnitriangular (u : LowerTriangularMatrix R)}, one_mem' := one_apply_diag
    mul_mem' := fun {u v} hu hv n ↦ by
      change ((u : LowerTriangularMatrix R) * (v : LowerTriangularMatrix R)) n n = 1
      rw [mul_apply_diag, hu n, hv n, mul_one]
    inv_mem' := fun {u} hu n ↦ by
      rw [show ((u⁻¹ : (LowerTriangularMatrix R)ˣ) : LowerTriangularMatrix R) =
        (u : LowerTriangularMatrix R)⁻¹ from (Ring.inverse_unit u).symm]
      exact isUnitriangular_inv hu n }

@[simp, grind =] theorem mem_unitriangularSubgroup_iff [Ring R] {u : (LowerTriangularMatrix R)ˣ} :
    u ∈ unitriangularSubgroup R ↔ IsUnitriangular (u : LowerTriangularMatrix R) := Iff.rfl
end Unitriangular
section PolyDiag
variable {K : Type*} [Field K] {A : LowerTriangularMatrix K[X]} {α : ℕ → K}
/-- A lower-triangular matrix over `K[X]` with nonzero constant diagonal `C (α n)` is a unit. -/
theorem isUnit_of_diag_eq_C (hα : ∀ n, α n ≠ 0) (hA : ∀ n, A n n = Polynomial.C (α n)) :
    IsUnit A :=
  isUnit_iff_forall_diag_isUnit.mpr fun n ↦ hA n ▸ (IsUnit.mk0 (α n) (hα n)).map Polynomial.C

/-- Diagonal entries of `A⁻¹` for `A : LowerTriangularMatrix K[X]` with diagonal `C (α n)`. -/
theorem inv_apply_diag_of_diag_eq_C (hα : ∀ n, α n ≠ 0) (hA : ∀ n, A n n = Polynomial.C (α n))
    (n : ℕ) : A⁻¹ n n = Polynomial.C ((α n)⁻¹) := by
  have h1 : A n n * A⁻¹ n n = 1 := by
    simpa using congrArg (fun M ↦ M n n) (mul_inv_of_isUnit (isUnit_of_diag_eq_C hα hA))
  rw [← one_mul (A⁻¹ n n), ← map_one Polynomial.C, ← inv_mul_cancel₀ (hα n), map_mul, mul_assoc,
    ← hA n, h1, mul_one]
end PolyDiag
section ZeroDivisors
variable {R : Type*} [Ring R] [NoZeroDivisors R] {A B : LowerTriangularMatrix R}
/-- Over a zero-divisor-free ring, `∀ n, A n n ≠ 0` implies `A * B = 0 → B = 0`. -/
theorem eq_zero_of_mul_eq_zero_right (hA : ∀ n, A n n ≠ 0) (h : A * B = 0) : B = 0 := by
  suffices haux : ∀ d j, B (j + d) j = 0 from ext_of_le fun n j hjn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn; exact haux d j
  intro d; refine Nat.strongRecOn d fun d ih j ↦ ?_
  have h0 : (A * B) (j + d) j = 0 := by rw [h, zero_apply]
  rw [mul_apply, sum_Icc_add_right, Finset.sum_range_succ,
    Finset.sum_eq_zero fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs) j, mul_zero], zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left (hA (j + d))

/-- Over a zero-divisor-free ring, `∀ n, A n n ≠ 0` implies `B * A = 0 → B = 0`. -/
theorem eq_zero_of_mul_eq_zero_left (hA : ∀ n, A n n ≠ 0) (h : B * A = 0) : B = 0 := by
  suffices haux : ∀ d j, B (j + d) j = 0 from ext_of_le fun n j hjn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn; exact haux d j
  intro d; refine Nat.strongRecOn d fun d ih j ↦ ?_
  have h0 : (B * A) (j + d) j = 0 := by rw [h, zero_apply]
  rw [mul_apply, sum_Icc_add_right, Finset.sum_range_succ', Finset.sum_eq_zero fun s hs ↦ by
    rw [Finset.mem_range] at hs
    rw [show j + d = (j + (s + 1)) + (d - 1 - s) by omega,
      ih (d - 1 - s) (by omega) (j + (s + 1)), zero_mul], zero_add, Nat.add_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_right (hA j)
end ZeroDivisors
/-- Sharpness witness: `A 0 0 ≠ 0` alone does not prevent two-sided zero divisors over `ℤ`. -/
theorem exists_topLeft_ne_zero_mul_eq_zero :
    ∃ A B : LowerTriangularMatrix ℤ, A 0 0 ≠ 0 ∧ B ≠ 0 ∧ B * A = 0 ∧ A * B = 0 := by
  refine ⟨diag fun n ↦ if n = 0 then 1 else 0, diag fun n ↦ if n = 1 then 1 else 0,
    by simp, fun hB ↦ by have h1 := congrArg (fun M ↦ M 1 1) hB; simp at h1, ?_, ?_⟩ <;>
  · rw [diag_mul_diag]; ext; simp only [diag_apply, Pi.mul_apply, zero_apply]; split_ifs <;> omega

/-! ### Power Scaling and Diagonal Conjugation -/

section ScalePow
variable {R : Type*} [CommRing R] (c : R) (A B : LowerTriangularMatrix R)
/-- Subdiagonal power scaling `(scalePow c A) n j = A n j * c ^ (n - j)` for any `c : R`. -/
def scalePow : LowerTriangularMatrix R := of fun n j ↦ A n j * c ^ (n - j)

/-- Definitional characterization of `LowerTriangularMatrix.scalePow`. -/
theorem scalePow_def : scalePow c A = of fun n j ↦ A n j * c ^ (n - j) := rfl

@[simp, grind =] theorem scalePow_apply_of_le {n j : ℕ} (h : j ≤ n) :
    scalePow c A n j = A n j * c ^ (n - j) := of_apply_of_le _ h

@[simp, grind =] theorem scalePow_one : scalePow c (1 : LowerTriangularMatrix R) = 1 :=
  ext_of_le fun n j hjn ↦ by
    rw [scalePow_apply_of_le c 1 hjn, one_apply]; split_ifs with hnj <;> simp [hnj]

/-- `scalePow c` is multiplicative for every `c : R` (including `c = 0`). -/
theorem scalePow_mul : scalePow c (A * B) = scalePow c A * scalePow c B :=
  ext_of_le fun n j hjn ↦ by
    rw [scalePow_apply_of_le c (A * B) hjn, mul_apply, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rw [scalePow_apply_of_le c A hk.2, scalePow_apply_of_le c B hk.1,
      show n - j = (n - k) + (k - j) by omega, pow_add]; ring

/-- `scalePow c` preserves units for all `c : R`. -/
theorem isUnit_scalePow_of_isUnit {A : LowerTriangularMatrix R} (hA : IsUnit A) (c : R) :
    IsUnit (scalePow c A) := isUnit_of_mul_eq_one_right (B := scalePow c A⁻¹)
  (by rw [← scalePow_mul, mul_inv_of_isUnit hA, scalePow_one])

/-- `scalePow c` commutes with matrix inversion on units for all `c : R`. -/
theorem scalePow_inv {A : LowerTriangularMatrix R} (hA : IsUnit A) (c : R) :
    (scalePow c A)⁻¹ = scalePow c A⁻¹ :=
  inv_eq_of_mul_eq_one (by rw [← scalePow_mul, mul_inv_of_isUnit hA, scalePow_one])
end ScalePow
section ConjDiag
variable {K : Type*} [Field K] {α β : ℕ → K} {A : LowerTriangularMatrix K}
/-- Left diagonal scaling inverse formula `(diag α * A)⁻¹ = A⁻¹ * diag (fun j ↦ (α j)⁻¹)`. -/
theorem inv_diag_mul (hα : ∀ n, α n ≠ 0) (hA : IsUnit A) :
    (diag α * A)⁻¹ = A⁻¹ * diag fun j ↦ (α j)⁻¹ := by
  refine inv_eq_of_mul_eq_one ?_
  rw [mul_assoc, ← mul_assoc A, mul_inv_of_isUnit hA, one_mul, diag_mul_diag, ← diag_one]
  congr 1; ext n; exact mul_inv_cancel₀ (hα n)

/-- Entrywise `of` form of `(diag α * A)⁻¹` over a field. -/
theorem inv_diag_mul_eq_of (hα : ∀ n, α n ≠ 0) (hA : IsUnit A) :
    (diag α * A)⁻¹ = of fun n j ↦ A⁻¹ n j / α j := by
  rw [inv_diag_mul hα hA]
  exact ext_of_le fun n j hjn ↦ by rw [mul_diag_apply, of_apply_of_le _ hjn, div_eq_mul_inv]

/-- Right diagonal scaling inverse formula `(A * diag β)⁻¹ = diag (fun n ↦ (β n)⁻¹) * A⁻¹`. -/
theorem inv_mul_diag (hβ : ∀ n, β n ≠ 0) (hA : IsUnit A) :
    (A * diag β)⁻¹ = diag (fun n ↦ (β n)⁻¹) * A⁻¹ := by
  refine inv_eq_of_mul_eq_one ?_
  have hdiag : (diag β * diag fun n ↦ (β n)⁻¹) = 1 := by
    rw [diag_mul_diag, ← diag_one]; congr 1; ext n; exact mul_inv_cancel₀ (hβ n)
  rw [mul_assoc, ← mul_assoc (diag β), hdiag, one_mul, mul_inv_of_isUnit hA]

/-- Diagonal conjugation `diag α * A * diag (fun j ↦ (α j)⁻¹)` over a field `K`. -/
def conjDiag (α : ℕ → K) (A : LowerTriangularMatrix K) : LowerTriangularMatrix K :=
  diag α * A * diag fun j ↦ (α j)⁻¹

/-- Definitional characterization of `LowerTriangularMatrix.conjDiag`. -/
theorem conjDiag_def (α : ℕ → K) (A : LowerTriangularMatrix K) :
    conjDiag α A = diag α * A * diag fun j ↦ (α j)⁻¹ := rfl

@[simp, grind =] theorem conjDiag_apply (α : ℕ → K) (A : LowerTriangularMatrix K) (n j : ℕ) :
    conjDiag α A n j = α n * A n j / α j := by
  rw [conjDiag_def, diag_mul_mul_diag_apply, div_eq_mul_inv]

/-- `conjDiag α` preserves `1` when all diagonal scale factors `α n` are nonzero. -/
theorem conjDiag_one (hα : ∀ n, α n ≠ 0) : conjDiag α 1 = 1 := by
  ext n j; rw [conjDiag_apply, one_apply]; split_ifs with hnj
  · subst hnj; simp [hα n]
  · simp

/-- `conjDiag α` preserves multiplication when all diagonal scale factors `α n` are nonzero. -/
theorem conjDiag_mul (hα : ∀ n, α n ≠ 0) (A B : LowerTriangularMatrix K) :
    conjDiag α (A * B) = conjDiag α A * conjDiag α B := by
  have hcancel : (diag (fun j ↦ (α j)⁻¹) * diag α) = 1 := by
    rw [diag_mul_diag, ← diag_one]; congr 1; ext n; exact inv_mul_cancel₀ (hα n)
  rw [conjDiag_def, conjDiag_def, conjDiag_def]; simp only [mul_assoc]
  rw [← mul_assoc (diag fun j ↦ (α j)⁻¹) (diag α), hcancel, one_mul]

/-- `conjDiag α` preserves units when all diagonal scale factors `α n` are nonzero. -/
theorem isUnit_conjDiag_of_isUnit (hα : ∀ n, α n ≠ 0) (hA : IsUnit A) : IsUnit (conjDiag α A) :=
  isUnit_of_mul_eq_one_right (B := conjDiag α A⁻¹)
    (by rw [← conjDiag_mul hα, mul_inv_of_isUnit hA, conjDiag_one hα])

/-- `conjDiag α` commutes with matrix inversion on units when `∀ n, α n ≠ 0`. -/
theorem conjDiag_inv (hα : ∀ n, α n ≠ 0) (hA : IsUnit A) : (conjDiag α A)⁻¹ = conjDiag α A⁻¹ :=
  inv_eq_of_mul_eq_one (by rw [← conjDiag_mul hα, mul_inv_of_isUnit hA, conjDiag_one hα])
end ConjDiag

/-! ### Toeplitz, Binomial-Toeplitz, Checkerboard, and Generating Function APIs -/

section Toeplitz
variable {R : Type*}
/-- Lower-triangular Toeplitz matrix with `(n, j)` entry `d (n - j)` for `j ≤ n`. -/
def toeplitz [Zero R] (d : ℕ → R) : LowerTriangularMatrix R := of fun n j ↦ d (n - j)

/-- Definitional characterization of `LowerTriangularMatrix.toeplitz`. -/
theorem toeplitz_def [Zero R] (d : ℕ → R) : toeplitz d = of fun n j ↦ d (n - j) := rfl

@[simp, grind =] theorem toeplitz_apply_of_le [Zero R] (d : ℕ → R) {n j : ℕ} (h : j ≤ n) :
    toeplitz d n j = d (n - j) := of_apply_of_le _ h

/-- The delta sequence `m ↦ if m = 0 then 1 else 0` generates the identity Toeplitz matrix. -/
theorem toeplitz_one [Zero R] [One R] :
    toeplitz (fun m ↦ if m = 0 then (1 : R) else 0) = 1 := ext_of_le fun n j hjn ↦ by
  rw [toeplitz_apply_of_le _ hjn, one_apply]; split_ifs <;> first | rfl | omega

/-- Product of two lower-triangular Toeplitz matrices corresponds to Cauchy convolution. -/
theorem toeplitz_mul_toeplitz [Semiring R] (d e : ℕ → R) :
    toeplitz d * toeplitz e = toeplitz fun m ↦ ∑ k ∈ Finset.range (m + 1), d (m - k) * e k :=
  ext_of_le fun n j hjn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
    rw [mul_apply, sum_Icc_add_right, toeplitz_apply_of_le _ hjn, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [toeplitz_apply_of_le _ (by omega), toeplitz_apply_of_le _ (Nat.le_add_right j k)]
    congr 2 <;> omega
end Toeplitz
section ToeplitzCommRing
variable {R : Type*} [CommRing R]
/-- Over a commutative ring, Kronecker-delta Cauchy convolution yields unit and Toeplitz inverse. -/
theorem toeplitz_inv_of_conv_eq_ite {d e : ℕ → R}
    (h : ∀ m, (∑ k ∈ Finset.range (m + 1), d (m - k) * e k) = if m = 0 then 1 else 0) :
    IsUnit (toeplitz d) ∧ (toeplitz d)⁻¹ = toeplitz e := by
  have hmul : toeplitz d * toeplitz e = 1 := by
    rw [toeplitz_mul_toeplitz, ← toeplitz_one]; congr 1; ext m; exact h m
  exact ⟨isUnit_of_mul_eq_one_right hmul, inv_eq_of_mul_eq_one hmul⟩

/-- Ring homomorphism embedding formal power series `R⟦X⟧` as lower-triangular Toeplitz matrices. -/
noncomputable def toeplitzPowerSeriesRingHom : PowerSeries R →+* LowerTriangularMatrix R :=
  { toFun := fun f ↦ toeplitz fun m ↦ PowerSeries.coeff m f
    map_one' := by rw [← toeplitz_one]; congr 1; ext m; exact PowerSeries.coeff_one m
    map_mul' := fun f g ↦ by
      rw [toeplitz_mul_toeplitz]; congr 1; ext m
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ PowerSeries.coeff l f * PowerSeries.coeff k g) m
    map_zero' := by ext n j; obtain h | h := le_or_gt j n <;> simp [h]
    map_add' := fun _ _ ↦ by ext n j; obtain h | h := le_or_gt j n <;> simp [h] }

@[simp, grind =] theorem toeplitzPowerSeriesRingHom_apply (f : PowerSeries R) :
    toeplitzPowerSeriesRingHom f = toeplitz fun m ↦ PowerSeries.coeff m f := rfl

/-- The Toeplitz embedding `PowerSeries R →+* LowerTriangularMatrix R` is injective. -/
theorem toeplitzPowerSeriesRingHom_injective :
    Function.Injective (toeplitzPowerSeriesRingHom (R := R)) := fun _ _ hfg ↦
  PowerSeries.ext fun m ↦ by simpa using congrArg (fun M ↦ M m 0) hfg

/-- Inversion of Toeplitz matrices induced by `f * g = 1` in `PowerSeries R`. -/
theorem toeplitz_inv_of_powerSeries_mul_eq_one {f g : PowerSeries R} (h : f * g = 1) :
    (toeplitz fun m ↦ PowerSeries.coeff m f)⁻¹ = toeplitz fun m ↦ PowerSeries.coeff m g := by
  have hhom := congrArg (toeplitzPowerSeriesRingHom (R := R)) h
  rw [map_mul, map_one] at hhom; exact inv_eq_of_mul_eq_one hhom
end ToeplitzCommRing
section ToeplitzRing
variable {R : Type*} [Ring R]
/-- Recursive inverse sequence of a unitriangular Toeplitz sequence (`d 0 = 1`) over any ring. -/
def toeplitzInvSeq (d : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => -∑ s ∈ (Finset.range (m + 1)).attach,
      have : s.1 < m + 1 := Finset.mem_range.mp s.2
      d (m + 1 - s.1) * toeplitzInvSeq d s.1

@[simp, grind =] theorem toeplitzInvSeq_zero (d : ℕ → R) : toeplitzInvSeq d 0 = 1 := by
  rw [toeplitzInvSeq]

@[simp, grind =] theorem toeplitzInvSeq_succ (d : ℕ → R) (m : ℕ) :
    toeplitzInvSeq d (m + 1) = -∑ s ∈ Finset.range (m + 1), d (m + 1 - s) * toeplitzInvSeq d s := by
  rw [toeplitzInvSeq]; dsimp only
  rw [Finset.sum_attach (Finset.range (m + 1)) (fun s ↦ d (m + 1 - s) * toeplitzInvSeq d s)]

/-- Over any ring `R`, the inverse of a unitriangular Toeplitz matrix (`d 0 = 1`) is the Toeplitz
matrix of `toeplitzInvSeq d`. -/
theorem toeplitz_inv_eq_toeplitz_toeplitzInvSeq {d : ℕ → R} (hd : d 0 = 1) :
    (toeplitz d)⁻¹ = toeplitz (toeplitzInvSeq d) := by
  refine inv_eq_of_mul_eq_one_right (isUnit_of_isUnitriangular fun n ↦ by simp [hd]) ?_
  rw [toeplitz_mul_toeplitz, ← toeplitz_one]; congr 1; ext m; cases m with
  | zero => simp [hd]
  | succ k => rw [Finset.sum_range_succ, Nat.sub_self, hd, one_mul, toeplitzInvSeq_succ,
      add_neg_cancel, ite_eq_right (Nat.succ_ne_zero k)]
end ToeplitzRing
section BinomToeplitz
variable {R : Type*} [Semiring R]
/-- Binomial-Toeplitz matrix with `(n, j)` entry `(n.choose j : R) * d (n - j)` for `j ≤ n`. -/
def binomToeplitz (d : ℕ → R) : LowerTriangularMatrix R :=
  of fun n j ↦ (n.choose j : R) * d (n - j)

/-- Definitional characterization of `LowerTriangularMatrix.binomToeplitz`. -/
theorem binomToeplitz_def (d : ℕ → R) :
    binomToeplitz d = of fun n j ↦ (n.choose j : R) * d (n - j) := rfl

@[simp, grind =] theorem binomToeplitz_apply_of_le (d : ℕ → R) {n j : ℕ} (h : j ≤ n) :
    binomToeplitz d n j = (n.choose j : R) * d (n - j) := of_apply_of_le _ h

/-- The delta sequence generates the identity binomial-Toeplitz matrix. -/
theorem binomToeplitz_one :
    binomToeplitz (fun m ↦ if m = 0 then (1 : R) else 0) = 1 := ext_of_le fun n j hjn ↦ by
  rw [binomToeplitz_apply_of_le _ hjn, one_apply]; by_cases hnj : n = j
  · subst hnj; simp
  · simp [hnj, show n - j ≠ 0 by omega]

/-- Product of two binomial-Toeplitz matrices corresponds to binomial convolution. -/
theorem binomToeplitz_mul_binomToeplitz (d e : ℕ → R) :
    binomToeplitz d * binomToeplitz e =
      binomToeplitz fun m ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * d (m - k) * e k :=
  ext_of_le fun n j hjn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
    rw [mul_apply, sum_Icc_add_right, binomToeplitz_apply_of_le _ hjn, Nat.add_sub_cancel_left,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have h2 : j ≤ j + k := Nat.le_add_right j k
    rw [binomToeplitz_apply_of_le _ (by omega), binomToeplitz_apply_of_le _ h2,
      show j + m - (j + k) = m - k by omega, show j + k - j = k by omega]
    have hchoose : ((j + m).choose (j + k) : R) * ((j + k).choose j : R) =
        ((j + m).choose j : R) * (m.choose k : R) := by
      have hnat := Nat.choose_mul (n := j + m) (k := j + k) (s := j) h2
      simp only [Nat.add_sub_cancel_left] at hnat; rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    rw [← mul_assoc, mul_assoc _ (d _), ← (Nat.cast_commute ((j + k).choose j) (d (m - k))).eq]
    simp only [← mul_assoc, hchoose]
end BinomToeplitz
/-- Binomial-convolution inversion criterion for `binomToeplitz d` over a commutative ring. -/
theorem binomToeplitz_inv_of_conv_eq_ite {R : Type*} [CommRing R] {d e : ℕ → R}
    (h : ∀ m, (∑ k ∈ Finset.range (m + 1), (m.choose k : R) * d (m - k) * e k) =
      if m = 0 then 1 else 0) :
    IsUnit (binomToeplitz d) ∧ (binomToeplitz d)⁻¹ = binomToeplitz e := by
  have hmul : binomToeplitz d * binomToeplitz e = 1 := by
    rw [binomToeplitz_mul_binomToeplitz, ← binomToeplitz_one]; congr 1; ext m; exact h m
  exact ⟨isUnit_of_mul_eq_one_right hmul, inv_eq_of_mul_eq_one hmul⟩

/-- Over a field of characteristic zero, conjugating `binomToeplitz d` by `n ↦ (n !)⁻¹` produces
the exponential Toeplitz matrix `toeplitz (fun m ↦ d m / m !)`. -/
theorem conjDiag_inv_factorial_binomToeplitz {K : Type*} [Field K] [CharZero K] (d : ℕ → K) :
    conjDiag (fun n ↦ ((n ! : K))⁻¹) (binomToeplitz d) = toeplitz fun m ↦ d m / (m ! : K) :=
  ext_of_le fun n j hjn ↦ by
    rw [conjDiag_apply, binomToeplitz_apply_of_le _ hjn, toeplitz_apply_of_le _ hjn]
    have hfn : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfj : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfnj : ((n - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hchoose : (n.choose j : K) * (j ! : K) * ((n - j)! : K) = (n ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    field_simp [hfn, hfj, hfnj]; rw [← hchoose]; ring
section EvenSubmatrix
variable {R : Type*}
/-- Checkerboard support predicate: `A n j = 0` whenever `n - j` is odd. -/
def IsEvenSupported [Zero R] (A : LowerTriangularMatrix R) : Prop := ∀ n j, Odd (n - j) → A n j = 0

/-- Definitional characterization of `IsEvenSupported`. -/
theorem isEvenSupported_def [Zero R] (A : LowerTriangularMatrix R) :
    IsEvenSupported A = ∀ n j, Odd (n - j) → A n j = 0 := rfl

@[simp, grind =] theorem isEvenSupported_iff [Zero R] {A : LowerTriangularMatrix R} :
    IsEvenSupported A ↔ ∀ n j, Odd (n - j) → A n j = 0 := Iff.rfl

/-- Even-index `(2n, 2j)` submatrix of an infinite lower-triangular matrix. -/
def evenSubmatrix [Zero R] (A : LowerTriangularMatrix R) : LowerTriangularMatrix R :=
  of fun n j ↦ A (2 * n) (2 * j)

/-- Definitional characterization of `LowerTriangularMatrix.evenSubmatrix`. -/
theorem evenSubmatrix_def [Zero R] (A : LowerTriangularMatrix R) :
    evenSubmatrix A = of fun n j ↦ A (2 * n) (2 * j) := rfl

@[simp, grind =] theorem evenSubmatrix_apply [Zero R] (A : LowerTriangularMatrix R) (n j : ℕ) :
    evenSubmatrix A n j = A (2 * n) (2 * j) := by
  rw [evenSubmatrix_def]; obtain hle | hlt := le_or_gt j n; · exact of_apply_of_le _ hle
  rw [of_apply_of_lt _ hlt, apply_eq_zero_of_lt A (by omega)]

@[simp, grind =] theorem evenSubmatrix_one [Zero R] [One R] :
    evenSubmatrix (1 : LowerTriangularMatrix R) = 1 := by
  ext n j; simp only [evenSubmatrix_apply, one_apply]; split_ifs <;> first | rfl | omega

/-- Extracting `evenSubmatrix` commutes with multiplication if either factor is even-supported. -/
theorem evenSubmatrix_mul [Semiring R] {A B : LowerTriangularMatrix R}
    (h : IsEvenSupported A ∨ IsEvenSupported B) :
    evenSubmatrix (A * B) = evenSubmatrix A * evenSubmatrix B := ext_of_le fun n j hjn ↦ by
  rw [evenSubmatrix_apply, mul_apply, mul_apply]; symm
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ 2 * m) ?_ (fun _ _ _ _ _ _ heq ↦ by omega) ?_
    (fun m _ _ ↦ by simp)
  · intro m hm _; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro k hk hne; rw [Finset.mem_Icc] at hk; by_cases hmod : k % 2 = 0
    · have hk2 : 2 * (k / 2) = k := by omega
      exact ⟨k / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by simpa [evenSubmatrix_apply, hk2] using hne, hk2⟩
    · exfalso; rcases h with hA | hB
      · exact hne (by rw [hA (2 * n) k ⟨(2 * n - k) / 2, by omega⟩, zero_mul])
      · exact hne (by rw [hB k (2 * j) ⟨(k - 2 * j) / 2, by omega⟩, mul_zero])

/-- Checkerboard support is preserved under matrix inversion for units. -/
theorem isEvenSupported_inv [Ring R] {A : LowerTriangularMatrix R} (hA : IsUnit A)
    (heven : IsEvenSupported A) : IsEvenSupported A⁻¹ := by
  suffices haux : ∀ d j, Odd d → A⁻¹ (j + d) j = 0 by
    intro n j hodd; obtain hle | hlt := le_or_gt j n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Nat.add_sub_cancel_left] at hodd; exact haux d j hodd
    · exact apply_eq_zero_of_lt _ hlt
  intro d; refine Nat.strongRecOn d fun d ih j hodd ↦ ?_
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  have h0 : (A * A⁻¹) (j + d) j = 0 := by rw [mul_inv_of_isUnit hA, one_apply_of_ne (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  rw [mul_apply, sum_Icc_add_right, Finset.sum_range_succ, Finset.sum_eq_zero fun s hs ↦ by
    rw [Finset.mem_range] at hs; rcases hodd with ⟨r, hr⟩
    by_cases hsmod : s % 2 = 1
    · rw [ih s hs j ⟨s / 2, by omega⟩, mul_zero]
    · rw [heven (j + (m + 1)) (j + s) ⟨(m + 1 - s) / 2, by omega⟩, zero_mul], zero_add] at h0
  let u := (isUnit_diag hA (j + (m + 1))).unit
  have hu : (u : R) = A (j + (m + 1)) (j + (m + 1)) := (isUnit_diag hA (j + (m + 1))).unit_spec
  rw [← one_mul (A⁻¹ (j + (m + 1)) j), ← Units.inv_mul u, mul_assoc, hu, h0, mul_zero]

/-- Extracting `evenSubmatrix` commutes with matrix inversion for even-supported units. -/
theorem evenSubmatrix_inv [Ring R] {A : LowerTriangularMatrix R} (hA : IsUnit A)
    (heven : IsEvenSupported A) : (evenSubmatrix A)⁻¹ = evenSubmatrix A⁻¹ := by
  have h1 : evenSubmatrix A * evenSubmatrix A⁻¹ = 1 := by
    rw [← evenSubmatrix_mul (Or.inl heven), mul_inv_of_isUnit hA, evenSubmatrix_one]
  have h2 : evenSubmatrix A⁻¹ * evenSubmatrix A = 1 := by
    rw [← evenSubmatrix_mul (Or.inr heven), inv_mul_of_isUnit hA, evenSubmatrix_one]
  exact inv_eq_of_mul_eq_one_right ⟨⟨evenSubmatrix A, evenSubmatrix A⁻¹, h1, h2⟩, rfl⟩ h1
end EvenSubmatrix
section GeneratingFunctions
variable {R : Type*} [CommRing R] (A : LowerTriangularMatrix R)
/-- Formal power series generating function of the `i`-th column `∑_{n ≥ 0} A_{n, i} X^n`. -/
def columnGF (i : ℕ) : PowerSeries R := PowerSeries.mk fun n ↦ A n i

/-- Definitional characterization of `LowerTriangularMatrix.columnGF`. -/
theorem columnGF_def (i : ℕ) : columnGF A i = PowerSeries.mk fun n ↦ A n i := rfl

@[simp, grind =] theorem coeff_columnGF (i n : ℕ) : PowerSeries.coeff n (columnGF A i) = A n i :=
  PowerSeries.coeff_mk n _

/-- Bivariate formal power series `∑_{i ≥ 0} (columnGF A i) Y^i` in `(PowerSeries R)⟦Y⟧`. -/
def bivariateGF : PowerSeries (PowerSeries R) := PowerSeries.mk fun i ↦ columnGF A i

/-- Definitional characterization of `LowerTriangularMatrix.bivariateGF`. -/
theorem bivariateGF_def : bivariateGF A = PowerSeries.mk fun i ↦ columnGF A i := rfl

@[simp, grind =] theorem coeff_bivariateGF (i : ℕ) :
    PowerSeries.coeff i (bivariateGF A) = columnGF A i := PowerSeries.coeff_mk i _

/-- Iterated coefficient extraction from `bivariateGF A` recovers `A n i`. -/
theorem coeff_coeff_bivariateGF (i n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff i (bivariateGF A)) = A n i := by simp

/-- The bivariate generating function map `bivariateGF` is injective. -/
theorem bivariateGF_injective : Function.Injective (bivariateGF (R := R)) := fun _ _ hAB ↦ by
  ext n i; simpa using congrArg (PowerSeries.coeff n) (congrArg (PowerSeries.coeff i) hAB)
end GeneratingFunctions
end LowerTriangularMatrix

end Combinatorics
