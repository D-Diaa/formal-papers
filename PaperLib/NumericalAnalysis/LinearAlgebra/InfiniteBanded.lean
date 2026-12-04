module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Infinite Banded Matrices, Polynomial Calculus, and Triangular Inverses

Reusable algebraic infrastructure for infinite matrices `ℕ → ℕ → R` with finite bandwidth or
finite row/column supports, including:

1. **Identity, transpose, symmetry, and finite supports**: `InfiniteMatrix.id`,
   `InfiniteMatrix.transpose`, `InfiniteMatrix.IsSymm`, `InfiniteMatrix.HasFiniteRowSupport`, and
   `InfiniteMatrix.HasFiniteColSupport`.
2. **Bandedness and block-bandedness**: `InfiniteMatrix.IsBanded` (`(l, u)`-bandedness avoiding
   truncated `ℕ` subtraction) and `InfiniteMatrix.IsBlockBanded` with respect to an arbitrary level
   map `block : ℕ → ℕ`.
3. **Finite-support multiplication, powers, and polynomial calculus**: `InfiniteMatrix.mul`,
   `InfiniteMatrix.pow`, `InfiniteMatrix.evalPoly`, `InfiniteMatrix.matVec`, and
   `InfiniteMatrix.dot`, with full associativity, transpose, bandwidth-sum, and polynomial
   homomorphism/commutation theorems.
4. **Finite principal truncations and upper-triangular inverses**: `InfiniteMatrix.topLeft` bridging
   to `Matrix (Fin n) (Fin n) R`, and `InfiniteMatrix.upperTriInv` providing an explicit
   two-sided upper-triangular inverse over a field whenever diagonal entries are nonzero.
5. **Positive and negative witnesses**: concrete tridiagonal/square witnesses and unilateral-shift
   counterexamples on `ℕ → ℕ → ℝ`.

## Main declarations

* `InfiniteMatrix.id`, `InfiniteMatrix.transpose`, `InfiniteMatrix.IsSymm`,
  `InfiniteMatrix.HasFiniteRowSupport`, `InfiniteMatrix.HasFiniteColSupport`.
* `InfiniteMatrix.IsBanded`, `InfiniteMatrix.IsBlockBanded`, `InfiniteMatrix.mul`,
  `InfiniteMatrix.pow`, `InfiniteMatrix.evalPoly`, `InfiniteMatrix.matVec`, `InfiniteMatrix.dot`.
* `InfiniteMatrix.IsBanded.mul`, `InfiniteMatrix.IsBanded.pow`,
  `InfiniteMatrix.IsBanded.evalPoly`, `InfiniteMatrix.evalPoly_mul`,
  `InfiniteMatrix.evalPoly_comm`, `InfiniteMatrix.isSymm_evalPoly`.
* `InfiniteMatrix.topLeft`, `InfiniteMatrix.upperTriInv`,
  `InfiniteMatrix.mul_upperTriInv`, `InfiniteMatrix.upperTriInv_mul`.
* `InfiniteMatrix.exists_tridiagonal_sq_not_tridiagonal_real`,
  `InfiniteMatrix.not_isBanded_shift_diag`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace InfiniteMatrix

/-! ### 1. Identity, transpose, symmetry, and finite supports -/

section Core

variable {R : Type*}

/-- Infinite identity matrix `I : ℕ → ℕ → R` with `1` on the diagonal and `0` off-diagonal. -/
def id [Zero R] [One R] (i j : ℕ) : R :=
  if i = j then 1 else 0

theorem id_def [Zero R] [One R] :
    (id : ℕ → ℕ → R) = fun i j ↦ if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem id_apply [Zero R] [One R] (i j : ℕ) :
    (id : ℕ → ℕ → R) i j = if i = j then 1 else 0 := rfl

/-- Transpose `Aᵀ` of an infinite matrix `A : ℕ → ℕ → R`. -/
def transpose (A : ℕ → ℕ → R) (i j : ℕ) : R := A j i

theorem transpose_def (A : ℕ → ℕ → R) : transpose A = fun i j ↦ A j i := rfl

@[simp, grind =]
theorem transpose_apply (A : ℕ → ℕ → R) (i j : ℕ) : transpose A i j = A j i := rfl

@[simp, grind =]
theorem transpose_transpose (A : ℕ → ℕ → R) : transpose (transpose A) = A := rfl

@[simp]
theorem transpose_id [Zero R] [One R] : transpose (id : ℕ → ℕ → R) = id := by
  funext i j; simp [id_apply, eq_comm]

/-- Symmetry predicate for an infinite matrix `A : ℕ → ℕ → R`. -/
def IsSymm (A : ℕ → ℕ → R) : Prop := ∀ i j : ℕ, A i j = A j i

theorem isSymm_def (A : ℕ → ℕ → R) : IsSymm A ↔ ∀ i j : ℕ, A i j = A j i := Iff.rfl

@[simp, grind =]
theorem isSymm_iff_transpose_eq (A : ℕ → ℕ → R) : IsSymm A ↔ transpose A = A :=
  ⟨fun h ↦ funext fun i ↦ funext fun j ↦ h j i, fun h i j ↦ congrFun (congrFun h j) i⟩

theorem IsSymm.apply {A : ℕ → ℕ → R} (hA : IsSymm A) (i j : ℕ) : A i j = A j i := hA i j

theorem isSymm_id [Zero R] [One R] : IsSymm (id : ℕ → ℕ → R) :=
  fun i j ↦ by simp [id_apply, eq_comm]

theorem isSymm_zero [Zero R] : IsSymm (0 : ℕ → ℕ → R) := fun _ _ ↦ rfl

theorem IsSymm.add [Add R] {A B : ℕ → ℕ → R} (hA : IsSymm A) (hB : IsSymm B) :
    IsSymm (A + B) := fun i j ↦ by simp [hA i j, hB i j]

theorem IsSymm.sub [Sub R] {A B : ℕ → ℕ → R} (hA : IsSymm A) (hB : IsSymm B) :
    IsSymm (A - B) := fun i j ↦ by simp [hA i j, hB i j]

theorem IsSymm.neg [Neg R] {A : ℕ → ℕ → R} (hA : IsSymm A) : IsSymm (-A) :=
  fun i j ↦ by simp [hA i j]

theorem IsSymm.smul {S : Type*} [SMul S R] (c : S) {A : ℕ → ℕ → R} (hA : IsSymm A) :
    IsSymm (c • A) := fun i j ↦ by simp [hA i j]

/-- Each row of `A` has finite nonzero support. -/
def HasFiniteRowSupport [Zero R] (A : ℕ → ℕ → R) : Prop :=
  ∀ i : ℕ, (Function.support (A i)).Finite

theorem hasFiniteRowSupport_def [Zero R] (A : ℕ → ℕ → R) :
    HasFiniteRowSupport A ↔ ∀ i : ℕ, (Function.support (A i)).Finite := Iff.rfl

/-- Each column of `A` has finite nonzero support. -/
def HasFiniteColSupport [Zero R] (A : ℕ → ℕ → R) : Prop :=
  ∀ j : ℕ, (Function.support fun i ↦ A i j).Finite

theorem hasFiniteColSupport_def [Zero R] (A : ℕ → ℕ → R) :
    HasFiniteColSupport A ↔ ∀ j : ℕ, (Function.support fun i ↦ A i j).Finite := Iff.rfl

theorem hasFiniteRowSupport_transpose_iff [Zero R] (A : ℕ → ℕ → R) :
    HasFiniteRowSupport (transpose A) ↔ HasFiniteColSupport A := Iff.rfl

theorem hasFiniteColSupport_transpose_iff [Zero R] (A : ℕ → ℕ → R) :
    HasFiniteColSupport (transpose A) ↔ HasFiniteRowSupport A := Iff.rfl

theorem HasFiniteRowSupport.transpose [Zero R] {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A) :
    HasFiniteColSupport (transpose A) := hA

theorem HasFiniteColSupport.transpose [Zero R] {A : ℕ → ℕ → R} (hA : HasFiniteColSupport A) :
    HasFiniteRowSupport (transpose A) := hA

theorem hasFiniteRowSupport_id [Zero R] [One R] : HasFiniteRowSupport (id : ℕ → ℕ → R) :=
  fun i ↦ (Set.finite_singleton i).subset fun k hk ↦ by
    by_contra hki; exact hk (ite_eq_right (Ne.symm hki))

theorem hasFiniteColSupport_id [Zero R] [One R] : HasFiniteColSupport (id : ℕ → ℕ → R) :=
  hasFiniteRowSupport_id.transpose |> fun h ↦ by simpa using h

theorem HasFiniteRowSupport.add [AddMonoid R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (hB : HasFiniteRowSupport B) :
    HasFiniteRowSupport (A + B) := fun i ↦ by
  refine ((hA i).union (hB i)).subset fun k hk ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  exact hk (by simp [hnot.1, hnot.2])

theorem HasFiniteColSupport.add [AddMonoid R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteColSupport A) (hB : HasFiniteColSupport B) :
    HasFiniteColSupport (A + B) := fun j ↦ by
  refine ((hA j).union (hB j)).subset fun k hk ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  exact hk (by simp [hnot.1, hnot.2])

theorem HasFiniteRowSupport.smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A) : HasFiniteRowSupport (c • A) :=
  fun i ↦ (hA i).subset fun k hk h0 ↦ hk (by simp [h0])

theorem HasFiniteColSupport.smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {A : ℕ → ℕ → R} (hA : HasFiniteColSupport A) : HasFiniteColSupport (c • A) :=
  fun j ↦ (hA j).subset fun k hk h0 ↦ hk (by simp [h0])

end Core

/-! ### 2. Infinite banded and block-banded matrices -/

section Banded

variable {R : Type*}

/-- An infinite matrix `A : ℕ → ℕ → R` has lower bandwidth `l` and upper bandwidth `u` if
`A i j = 0` whenever `j + l < i` (`i - j > l`) or `i + u < j` (`j - i > u`). -/
def IsBanded [Zero R] (A : ℕ → ℕ → R) (l u : ℕ) : Prop :=
  ∀ i j : ℕ, j + l < i ∨ i + u < j → A i j = 0

theorem isBanded_def [Zero R] (A : ℕ → ℕ → R) (l u : ℕ) :
    IsBanded A l u ↔ ∀ i j : ℕ, j + l < i ∨ i + u < j → A i j = 0 := Iff.rfl

@[simp, grind =]
theorem isBanded_iff [Zero R] (A : ℕ → ℕ → R) (l u : ℕ) :
    IsBanded A l u ↔ ∀ i j : ℕ, j + l < i ∨ i + u < j → A i j = 0 := Iff.rfl

theorem IsBanded.apply_eq_zero [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u)
    {i j : ℕ} (hij : j + l < i ∨ i + u < j) : A i j = 0 := hA i j hij

theorem IsBanded.mono [Zero R] {A : ℕ → ℕ → R} {l₁ l₂ u₁ u₂ : ℕ}
    (hA : IsBanded A l₁ u₁) (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) : IsBanded A l₂ u₂ :=
  fun i j hij ↦ hA i j (by omega)

theorem IsBanded.transpose [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) :
    IsBanded (transpose A) u l := fun i j hij ↦ hA j i (by omega)

theorem isBanded_zero [Zero R] (l u : ℕ) : IsBanded (0 : ℕ → ℕ → R) l u :=
  fun _ _ _ ↦ rfl

theorem isBanded_id [Zero R] [One R] (l u : ℕ) : IsBanded (id : ℕ → ℕ → R) l u :=
  fun _ _ hij ↦ ite_eq_right (by omega)

theorem IsBanded.add [AddZeroClass R] {A B : ℕ → ℕ → R} {l u : ℕ}
    (hA : IsBanded A l u) (hB : IsBanded B l u) : IsBanded (A + B) l u :=
  fun i j hij ↦ by simp [hA i j hij, hB i j hij]

theorem IsBanded.sub [AddGroup R] {A B : ℕ → ℕ → R} {l u : ℕ}
    (hA : IsBanded A l u) (hB : IsBanded B l u) : IsBanded (A - B) l u :=
  fun i j hij ↦ by simp [hA i j hij, hB i j hij]

theorem IsBanded.neg [AddGroup R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) :
    IsBanded (-A) l u := fun i j hij ↦ by simp [hA i j hij]

theorem IsBanded.smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) : IsBanded (c • A) l u :=
  fun i j hij ↦ by simp [hA i j hij]

/-- Every row `i` of an `(l, u)`-banded matrix has nonzero support inside `[i - l, i + u]`. -/
theorem IsBanded.row_support_subset [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u)
    (i : ℕ) : Function.support (A i) ⊆ (Finset.Icc (i - l) (i + u) : Set ℕ) := fun j hj ↦ by
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  exact hj (hA i j (by omega))

/-- Every column `j` of an `(l, u)`-banded matrix has nonzero support inside `[j - u, j + l]`. -/
theorem IsBanded.col_support_subset [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u)
    (j : ℕ) : Function.support (fun i ↦ A i j) ⊆ (Finset.Icc (j - u) (j + l) : Set ℕ) :=
  fun i hi ↦ by
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  exact hi (hA i j (by omega))

/-- Any `(l, u)`-banded infinite matrix has finite row support. -/
theorem IsBanded.hasFiniteRowSupport [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) :
    HasFiniteRowSupport A := fun i ↦
  (Finset.finite_toSet (Finset.Icc (i - l) (i + u))).subset (hA.row_support_subset i)

/-- Any `(l, u)`-banded infinite matrix has finite column support. -/
theorem IsBanded.hasFiniteColSupport [Zero R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) :
    HasFiniteColSupport A := fun j ↦
  (Finset.finite_toSet (Finset.Icc (j - u) (j + l))).subset (hA.col_support_subset j)

/-- An infinite matrix `A` is block-banded with bandwidths `(l, u)` relative to a block-level
assignment `block : ℕ → ℕ` if `A i j = 0` whenever `block j + l < block i` or
`block i + u < block j`. -/
def IsBlockBanded [Zero R] (block : ℕ → ℕ) (A : ℕ → ℕ → R) (l u : ℕ) : Prop :=
  ∀ i j : ℕ, block j + l < block i ∨ block i + u < block j → A i j = 0

theorem isBlockBanded_def [Zero R] (block : ℕ → ℕ) (A : ℕ → ℕ → R) (l u : ℕ) :
    IsBlockBanded block A l u ↔
      ∀ i j : ℕ, block j + l < block i ∨ block i + u < block j → A i j = 0 := Iff.rfl

theorem isBlockBanded_id_iff [Zero R] (A : ℕ → ℕ → R) (l u : ℕ) :
    IsBlockBanded (fun i ↦ i) A l u ↔ IsBanded A l u := Iff.rfl

theorem IsBlockBanded.transpose [Zero R] {block : ℕ → ℕ} {A : ℕ → ℕ → R} {l u : ℕ}
    (hA : IsBlockBanded block A l u) : IsBlockBanded block (transpose A) u l :=
  fun i j hij ↦ hA j i (by omega)

end Banded

/-! ### 3. Multiplication, matrix-vector action, powers, and polynomial calculus -/

section Multiplication

variable {R : Type*}

/-- Matrix product `A * B` of two infinite matrices `ℕ → ℕ → R` via finite sums over nonzero
indices. -/
noncomputable def mul [AddCommMonoid R] [Mul R] (A B : ℕ → ℕ → R) (i j : ℕ) : R :=
  ∑ᶠ k : ℕ, A i k * B k j

theorem mul_def [AddCommMonoid R] [Mul R] (A B : ℕ → ℕ → R) :
    mul A B = fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j := rfl

@[simp, grind =]
theorem mul_apply [AddCommMonoid R] [Mul R] (A B : ℕ → ℕ → R) (i j : ℕ) :
    mul A B i j = ∑ᶠ k : ℕ, A i k * B k j := rfl

/-- Matrix-vector product `(A *ᵥ v)_i = ∑ᶠ k, A i k * v k`. -/
noncomputable def matVec [AddCommMonoid R] [Mul R] (A : ℕ → ℕ → R) (v : ℕ → R) (i : ℕ) : R :=
  ∑ᶠ k : ℕ, A i k * v k

theorem matVec_def [AddCommMonoid R] [Mul R] (A : ℕ → ℕ → R) (v : ℕ → R) :
    matVec A v = fun i ↦ ∑ᶠ k : ℕ, A i k * v k := rfl

@[simp, grind =]
theorem matVec_apply [AddCommMonoid R] [Mul R] (A : ℕ → ℕ → R) (v : ℕ → R) (i : ℕ) :
    matVec A v i = ∑ᶠ k : ℕ, A i k * v k := rfl

/-- Inner (dot) product `∑ᶠ i, u i * v i` of two infinite coordinate vectors. -/
noncomputable def dot [AddCommMonoid R] [Mul R] (u v : ℕ → R) : R :=
  ∑ᶠ i : ℕ, u i * v i

theorem dot_def [AddCommMonoid R] [Mul R] (u v : ℕ → R) :
    dot u v = ∑ᶠ i : ℕ, u i * v i := rfl

@[grind =]
theorem dot_comm [AddCommMonoid R] [CommMagma R] (u v : ℕ → R) :
    dot u v = dot v u := by
  simp only [dot_def]; exact finsum_congr fun i ↦ mul_comm (u i) (v i)

theorem mul_apply_eq_dot [AddCommMonoid R] [Mul R] (A B : ℕ → ℕ → R) (i j : ℕ) :
    mul A B i j = dot (A i) (fun k ↦ B k j) := rfl

/-- Entry `(i, j)` of `mul A B` as a finite sum over any finset containing its support. -/
theorem mul_eq_sum_of_support_subset [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R)
    {i j : ℕ} {s : Finset ℕ} (hs : Function.support (fun k ↦ A i k * B k j) ⊆ (s : Set ℕ)) :
    mul A B i j = ∑ k ∈ s, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ hs

/-- Entry `(i, j)` of `mul A B` when `A` is `(l, u)`-banded as a sum over `[i - l, i + u]`. -/
theorem mul_eq_sum_of_isBanded_left [NonUnitalNonAssocSemiring R] {A : ℕ → ℕ → R} {l u : ℕ}
    (hA : IsBanded A l u) (B : ℕ → ℕ → R) (i j : ℕ) :
    mul A B i j = ∑ k ∈ Finset.Icc (i - l) (i + u), A i k * B k j := by
  refine mul_eq_sum_of_support_subset A B fun k hk ↦ ?_
  have hAk : k ∈ Function.support (A i) := fun h0 ↦ hk (by simp [h0])
  exact hA.row_support_subset i hAk

/-- Entry `(i, j)` of `mul A B` when `B` is `(l, u)`-banded as a sum over `[j - u, j + l]`. -/
theorem mul_eq_sum_of_isBanded_right [NonUnitalNonAssocSemiring R] (A : ℕ → ℕ → R)
    {B : ℕ → ℕ → R} {l u : ℕ} (hB : IsBanded B l u) (i j : ℕ) :
    mul A B i j = ∑ k ∈ Finset.Icc (j - u) (j + l), A i k * B k j := by
  refine mul_eq_sum_of_support_subset A B fun k hk ↦ ?_
  have hBk : k ∈ Function.support (fun r ↦ B r j) := fun h0 ↦ hk (by simp [h0])
  exact hB.col_support_subset j hBk

theorem mul_support_finite_of_row [NonUnitalNonAssocSemiring R] {A : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (B : ℕ → ℕ → R) (i j : ℕ) :
    (Function.support (fun k ↦ A i k * B k j)).Finite :=
  (hA i).subset fun _ hk h0 ↦ hk (by simp [h0])

theorem mul_support_finite_of_col [NonUnitalNonAssocSemiring R] (A : ℕ → ℕ → R)
    {B : ℕ → ℕ → R} (hB : HasFiniteColSupport B) (i j : ℕ) :
    (Function.support (fun k ↦ A i k * B k j)).Finite :=
  (hB j).subset fun _ hk h0 ↦ hk (by simp [h0])

@[simp]
theorem mul_zero [NonUnitalNonAssocSemiring R] (A : ℕ → ℕ → R) : mul A 0 = 0 := by
  funext i j; simp [mul_apply]

@[simp]
theorem zero_mul [NonUnitalNonAssocSemiring R] (B : ℕ → ℕ → R) : mul 0 B = 0 := by
  funext i j; simp [mul_apply]

@[simp]
theorem mul_id [NonAssocSemiring R] (A : ℕ → ℕ → R) : mul A id = A := by
  funext i j
  rw [mul_apply, finsum_eq_single _ j]
  · simp [id_apply]
  · intro k hkj; simp [id_apply, hkj]

@[simp]
theorem id_mul [NonAssocSemiring R] (B : ℕ → ℕ → R) : mul id B = B := by
  funext i j
  rw [mul_apply, finsum_eq_single _ i]
  · simp [id_apply]
  · intro k hki; simp [id_apply, Ne.symm hki]

/-- Bandwidth addition: the product of an `(l₁, u₁)`-banded matrix and an `(l₂, u₂)`-banded
matrix is `(l₁ + l₂, u₁ + u₂)`-banded. -/
theorem IsBanded.mul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R} {l₁ u₁ l₂ u₂ : ℕ}
    (hA : IsBanded A l₁ u₁) (hB : IsBanded B l₂ u₂) :
    IsBanded (InfiniteMatrix.mul A B) (l₁ + l₂) (u₁ + u₂) := by
  intro i j hij
  rw [mul_eq_sum_of_isBanded_left hA B i j]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hBk : B k j = 0 := hB k j (by omega)
  simp [hBk]

/-- Product of two infinite matrices with finite row support has finite row support. -/
theorem HasFiniteRowSupport.mul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (hB : HasFiniteRowSupport B) :
    HasFiniteRowSupport (InfiniteMatrix.mul A B) := by
  classical
  intro i
  let sA : Finset ℕ := (hA i).toFinset
  let sB : Finset ℕ := sA.biUnion fun k ↦ (hB k).toFinset
  refine (Finset.finite_toSet sB).subset fun j hj ↦ ?_
  by_contra hnot
  apply hj
  rw [mul_eq_sum_of_support_subset A B fun k hk ↦
    (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have hBk : B k j = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_biUnion.mpr ⟨k, hk, (hB k).mem_toFinset.mpr hnz⟩)
    simp [hBk]

/-- Product of two infinite matrices with finite column support has finite column support. -/
theorem HasFiniteColSupport.mul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteColSupport A) (hB : HasFiniteColSupport B) :
    HasFiniteColSupport (InfiniteMatrix.mul A B) := by
  classical
  intro j
  let sB : Finset ℕ := (hB j).toFinset
  let sA : Finset ℕ := sB.biUnion fun k ↦ (hA k).toFinset
  refine (Finset.finite_toSet sA).subset fun i hi ↦ ?_
  by_contra hnot
  apply hi
  change InfiniteMatrix.mul A B i j = 0
  rw [mul_eq_sum_of_support_subset A B fun k hk ↦
    (hB j).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have hAk : A i k = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_biUnion.mpr ⟨k, hk, (hA k).mem_toFinset.mpr hnz⟩)
    simp [hAk]

/-- Left distributivity of infinite matrix multiplication over addition when the left factor has
finite row support. -/
theorem mul_add_of_row [NonUnitalNonAssocSemiring R] {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A)
    (B C : ℕ → ℕ → R) : mul A (B + C) = mul A B + mul A C := by
  funext i j
  simp only [mul_apply, Pi.add_apply, left_distrib]
  exact finsum_add_distrib (mul_support_finite_of_row hA B i j)
    (mul_support_finite_of_row hA C i j)

/-- Left distributivity of infinite matrix multiplication over addition when both right summands
have finite column support. -/
theorem mul_add_of_col [NonUnitalNonAssocSemiring R] (A : ℕ → ℕ → R) {B C : ℕ → ℕ → R}
    (hB : HasFiniteColSupport B) (hC : HasFiniteColSupport C) :
    mul A (B + C) = mul A B + mul A C := by
  funext i j
  simp only [mul_apply, Pi.add_apply, left_distrib]
  exact finsum_add_distrib (mul_support_finite_of_col A hB i j)
    (mul_support_finite_of_col A hC i j)

/-- Right distributivity of infinite matrix multiplication over addition when both left summands
have finite row support. -/
theorem add_mul_of_row [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (hB : HasFiniteRowSupport B) (C : ℕ → ℕ → R) :
    mul (A + B) C = mul A C + mul B C := by
  funext i j
  simp only [mul_apply, Pi.add_apply, right_distrib]
  exact finsum_add_distrib (mul_support_finite_of_row hA C i j)
    (mul_support_finite_of_row hB C i j)

/-- Right distributivity of infinite matrix multiplication over addition when the right factor has
finite column support. -/
theorem add_mul_of_col [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R) {C : ℕ → ℕ → R}
    (hC : HasFiniteColSupport C) : mul (A + B) C = mul A C + mul B C := by
  funext i j
  simp only [mul_apply, Pi.add_apply, right_distrib]
  exact finsum_add_distrib (mul_support_finite_of_col A hC i j)
    (mul_support_finite_of_col B hC i j)

theorem smul_mul [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [IsScalarTower S R R] (c : S) {A B : ℕ → ℕ → R}
    (hfin : ∀ i j : ℕ, (Function.support fun k ↦ A i k * B k j).Finite) :
    mul (c • A) B = c • mul A B := by
  funext i j
  simp only [mul_apply, Pi.smul_apply, smul_mul_assoc]
  exact (smul_finsum' c (hfin i j)).symm

theorem mul_smul [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [SMulCommClass S R R] (c : S) {A B : ℕ → ℕ → R}
    (hfin : ∀ i j : ℕ, (Function.support fun k ↦ A i k * B k j).Finite) :
    mul A (c • B) = c • mul A B := by
  funext i j
  simp only [mul_apply, Pi.smul_apply, mul_smul_comm]
  exact (smul_finsum' c (hfin i j)).symm

theorem smul_mul_of_row [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [IsScalarTower S R R] (c : S) {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A) (B : ℕ → ℕ → R) :
    mul (c • A) B = c • mul A B :=
  smul_mul c fun i j ↦ mul_support_finite_of_row hA B i j

theorem smul_mul_of_col [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [IsScalarTower S R R] (c : S) (A : ℕ → ℕ → R) {B : ℕ → ℕ → R} (hB : HasFiniteColSupport B) :
    mul (c • A) B = c • mul A B :=
  smul_mul c fun i j ↦ mul_support_finite_of_col A hB i j

theorem mul_smul_of_row [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [SMulCommClass S R R] (c : S) {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A) (B : ℕ → ℕ → R) :
    mul A (c • B) = c • mul A B :=
  mul_smul c fun i j ↦ mul_support_finite_of_row hA B i j

theorem mul_smul_of_col [NonUnitalNonAssocSemiring R] {S : Type*} [Semiring S] [Module S R]
    [SMulCommClass S R R] (c : S) (A : ℕ → ℕ → R) {B : ℕ → ℕ → R} (hB : HasFiniteColSupport B) :
    mul A (c • B) = c • mul A B :=
  mul_smul c fun i j ↦ mul_support_finite_of_col A hB i j

/-- Transposition reverses the order of infinite matrix multiplication over commutative scalars. -/
theorem transpose_mul [NonUnitalNonAssocCommSemiring R] (A B : ℕ → ℕ → R) :
    transpose (mul A B) = mul (transpose B) (transpose A) := by
  funext i j
  simp only [transpose_apply, mul_apply]
  exact finsum_congr fun k ↦ mul_comm _ _

/-- Associativity `(A * B) * C = A * (B * C)` when `A` has finite row support and `C` has finite
column support. -/
theorem mul_assoc_of_row_col [NonUnitalSemiring R] {A B C : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (hC : HasFiniteColSupport C) :
    mul (mul A B) C = mul A (mul B C) := by
  classical
  funext i j
  let sA : Finset ℕ := (hA i).toFinset
  let sC : Finset ℕ := (hC j).toFinset
  have hLHS : mul (mul A B) C i j = ∑ l ∈ sC, (∑ k ∈ sA, A i k * B k l) * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun l hl ↦
      (hC j).mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_eq_sum_of_support_subset A B fun k hk ↦
      (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
  have hRHS : mul A (mul B C) i j = ∑ k ∈ sA, A i k * ∑ l ∈ sC, B k l * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun k hk ↦
      (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_eq_sum_of_support_subset B C fun l hl ↦
      (hC j).mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity `(A * B) * C = A * (B * C)` when both `A` and `B` have finite row support. -/
theorem mul_assoc_of_row [NonUnitalSemiring R] {A B : ℕ → ℕ → R}
    (hA : HasFiniteRowSupport A) (hB : HasFiniteRowSupport B) (C : ℕ → ℕ → R) :
    mul (mul A B) C = mul A (mul B C) := by
  classical
  funext i j
  let sA : Finset ℕ := (hA i).toFinset
  let sB : Finset ℕ := sA.biUnion fun k ↦ (hB k).toFinset
  have hsB : ∀ k ∈ sA, ∀ l : ℕ, B k l ≠ 0 → l ∈ sB := fun k hk l hBl ↦
    Finset.mem_biUnion.mpr ⟨k, hk, (hB k).mem_toFinset.mpr hBl⟩
  have hLHS : mul (mul A B) C i j = ∑ l ∈ sB, (∑ k ∈ sA, A i k * B k l) * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun l hl ↦ ?_]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_eq_sum_of_support_subset A B fun k hk ↦
        (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
    · by_contra hnot
      apply hl
      change mul A B i l * C l j = 0
      rw [mul_eq_sum_of_support_subset A B fun k hk ↦
        (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
      have h0 : ∑ k ∈ sA, A i k * B k l = 0 := Finset.sum_eq_zero fun k hk ↦ by
        by_cases hBl : B k l = 0
        · simp [hBl]
        · exact absurd (hsB k hk l hBl) hnot
      rw [h0, MulZeroClass.zero_mul]
  have hRHS : mul A (mul B C) i j = ∑ k ∈ sA, A i k * ∑ l ∈ sB, B k l * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun k hk ↦
      (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact congrArg (A i k * ·) <|
      mul_eq_sum_of_support_subset B C fun l hl ↦ hsB k hk l fun h0 ↦ hl (by simp [h0])
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity `(A * B) * C = A * (B * C)` when both `B` and `C` have finite column support. -/
theorem mul_assoc_of_col [NonUnitalSemiring R] (A : ℕ → ℕ → R) {B C : ℕ → ℕ → R}
    (hB : HasFiniteColSupport B) (hC : HasFiniteColSupport C) :
    mul (mul A B) C = mul A (mul B C) := by
  classical
  funext i j
  let sC : Finset ℕ := (hC j).toFinset
  let sB : Finset ℕ := sC.biUnion fun l ↦ (hB l).toFinset
  have hsB : ∀ l ∈ sC, ∀ k : ℕ, B k l ≠ 0 → k ∈ sB := fun l hl k hBk ↦
    Finset.mem_biUnion.mpr ⟨l, hl, (hB l).mem_toFinset.mpr hBk⟩
  have hLHS : mul (mul A B) C i j = ∑ l ∈ sC, (∑ k ∈ sB, A i k * B k l) * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun l hl ↦
      (hC j).mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    exact congrArg (· * C l j) <|
      mul_eq_sum_of_support_subset A B fun k hk ↦ hsB l hl k fun h0 ↦ hk (by simp [h0])
  have hRHS : mul A (mul B C) i j = ∑ k ∈ sB, A i k * ∑ l ∈ sC, B k l * C l j := by
    rw [mul_eq_sum_of_support_subset _ _ fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_eq_sum_of_support_subset B C fun l hl ↦
        (hC j).mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
    · by_contra hnot
      apply hk
      change A i k * mul B C k j = 0
      rw [mul_eq_sum_of_support_subset B C fun l hl ↦
        (hC j).mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
      have h0 : ∑ l ∈ sC, B k l * C l j = 0 := Finset.sum_eq_zero fun l hl ↦ by
        by_cases hBk : B k l = 0
        · simp [hBk]
        · exact absurd (hsB l hl k hBk) hnot
      rw [h0, MulZeroClass.mul_zero]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity `(A * B) * C = A * (B * C)` when outer factors `A` and `C` are banded. -/
theorem mul_assoc_of_isBanded [NonUnitalSemiring R] {A B C : ℕ → ℕ → R}
    {l₁ u₁ l₃ u₃ : ℕ} (hA : IsBanded A l₁ u₁) (hC : IsBanded C l₃ u₃) :
    mul (mul A B) C = mul A (mul B C) :=
  mul_assoc_of_row_col hA.hasFiniteRowSupport hC.hasFiniteColSupport

/-- Congruence `Aᵀ X A` of a symmetric matrix `X` by a finite-column-support matrix `A` is
symmetric. -/
theorem IsSymm.mul_transpose_self [NonUnitalCommSemiring R] {A X : ℕ → ℕ → R}
    (hX : IsSymm X) (hcol : HasFiniteColSupport A) :
    IsSymm (mul (transpose A) (mul X A)) := by
  rw [isSymm_iff_transpose_eq]
  rw [transpose_mul, transpose_transpose, transpose_mul, (isSymm_iff_transpose_eq X).mp hX]
  exact mul_assoc_of_row_col hcol.transpose hcol

/-- Matrix power `A ^ n` of an infinite matrix `A : ℕ → ℕ → R`. -/
noncomputable def pow [Semiring R] (A : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0 => id
  | n + 1 => mul (pow A n) A

@[simp]
theorem pow_zero [Semiring R] (A : ℕ → ℕ → R) : pow A 0 = id := rfl

@[simp]
theorem pow_succ [Semiring R] (A : ℕ → ℕ → R) (n : ℕ) :
    pow A (n + 1) = mul (pow A n) A := rfl

theorem pow_one [Semiring R] (A : ℕ → ℕ → R) : pow A 1 = A := by
  rw [pow_succ, pow_zero, id_mul]

/-- The `n`-th power of an `(l, u)`-banded infinite matrix is `(n * l, n * u)`-banded. -/
theorem IsBanded.pow [Semiring R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u) (n : ℕ) :
    IsBanded (InfiniteMatrix.pow A n) (n * l) (n * u) := by
  induction n with
  | zero => simpa using isBanded_id 0 0
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hA

/-- Powers preserve finite row support. -/
theorem HasFiniteRowSupport.pow [Semiring R] {A : ℕ → ℕ → R} (hA : HasFiniteRowSupport A)
    (n : ℕ) : HasFiniteRowSupport (InfiniteMatrix.pow A n) := by
  induction n with
  | zero => exact hasFiniteRowSupport_id
  | succ n ih => rw [pow_succ]; exact ih.mul hA

/-- Powers preserve finite column support. -/
theorem HasFiniteColSupport.pow [Semiring R] {A : ℕ → ℕ → R} (hA : HasFiniteColSupport A)
    (n : ℕ) : HasFiniteColSupport (InfiniteMatrix.pow A n) := by
  induction n with
  | zero => exact hasFiniteColSupport_id
  | succ n ih => rw [pow_succ]; exact ih.mul hA

/-- Left-multiplication characterization `A ^ (n + 1) = A * A ^ n` for finite row support. -/
theorem pow_succ' [Semiring R] {A : ℕ → ℕ → R} (hrow : HasFiniteRowSupport A) (n : ℕ) :
    pow A (n + 1) = mul A (pow A n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    nth_rw 1 [pow_succ]
    nth_rw 1 [ih]
    rw [mul_assoc_of_row hrow (hrow.pow n) A, ← pow_succ]

/-- Exponent law `A ^ (m + n) = A ^ m * A ^ n` for infinite matrices with finite row support. -/
theorem pow_add [Semiring R] {A : ℕ → ℕ → R} (hrow : HasFiniteRowSupport A) (m n : ℕ) :
    pow A (m + n) = mul (pow A m) (pow A n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, pow_succ, ih, pow_succ,
      mul_assoc_of_row (hrow.pow m) (hrow.pow n) A]

/-- Symmetry is preserved by all powers when `A` has finite row support over a commutative ring. -/
theorem isSymm_pow [CommSemiring R] {A : ℕ → ℕ → R} (hA : IsSymm A)
    (hrow : HasFiniteRowSupport A) (n : ℕ) : IsSymm (pow A n) := by
  rw [isSymm_iff_transpose_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    nth_rw 1 [pow_succ]
    rw [transpose_mul, ih, (isSymm_iff_transpose_eq A).mp hA, ← pow_succ' hrow n]

/-- Evaluation `p(A) = ∑_{k=0}^{deg p} p_k A^k` of a univariate polynomial `p : R[X]` at an
infinite matrix `A`. -/
noncomputable def evalPoly [Semiring R] (p : Polynomial R) (A : ℕ → ℕ → R) (i j : ℕ) : R :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * InfiniteMatrix.pow A k i j

theorem evalPoly_def [Semiring R] (p : Polynomial R) (A : ℕ → ℕ → R) (i j : ℕ) :
    evalPoly p A i j =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * InfiniteMatrix.pow A k i j := rfl

theorem evalPoly_eq_sum [Semiring R] (p : Polynomial R) (A : ℕ → ℕ → R) :
    evalPoly p A = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • InfiniteMatrix.pow A k := by
  funext i j; simp [evalPoly_def, Finset.sum_apply, smul_eq_mul]

theorem evalPoly_eq_sum_of_le [Semiring R] (p : Polynomial R) (A : ℕ → ℕ → R) {N : ℕ}
    (hN : p.natDegree ≤ N) :
    evalPoly p A = ∑ k ∈ Finset.range (N + 1), p.coeff k • InfiniteMatrix.pow A k := by
  rw [evalPoly_eq_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

@[simp]
theorem evalPoly_zero [Semiring R] (A : ℕ → ℕ → R) : evalPoly (0 : Polynomial R) A = 0 := by
  simp [evalPoly_eq_sum]

@[simp]
theorem evalPoly_C [Semiring R] (c : R) (A : ℕ → ℕ → R) :
    evalPoly (Polynomial.C c) A = c • (id : ℕ → ℕ → R) := by
  rw [evalPoly_eq_sum, Polynomial.natDegree_C]
  simp

@[simp]
theorem evalPoly_X [Semiring R] (A : ℕ → ℕ → R) :
    evalPoly (Polynomial.X : Polynomial R) A = A := by
  rw [evalPoly_eq_sum_of_le Polynomial.X A (Polynomial.natDegree_X_le)]
  simp [Finset.sum_range_succ]

/-- Additivity of polynomial evaluation at an infinite matrix: `(p + q)(A) = p(A) + q(A)`. -/
theorem evalPoly_add [Semiring R] (p q : Polynomial R) (A : ℕ → ℕ → R) :
    evalPoly (p + q) A = evalPoly p A + evalPoly q A := by
  rw [evalPoly_eq_sum_of_le (p + q) A (Polynomial.natDegree_add_le p q),
    evalPoly_eq_sum_of_le p A (le_max_left _ _),
    evalPoly_eq_sum_of_le q A (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_add, add_smul]

/-- Scalar homogeneity `(c • p)(A) = c • p(A)` of infinite-matrix polynomial evaluation. -/
theorem evalPoly_smul [CommSemiring R] (c : R) (p : Polynomial R) (A : ℕ → ℕ → R) :
    evalPoly (c • p) A = c • evalPoly p A := by
  rw [evalPoly_eq_sum_of_le (c • p) A (Polynomial.natDegree_smul_le c p), evalPoly_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_smul]

/-- Evaluating a degree-`d` polynomial at an `(l, u)`-banded matrix produces a
`(d * l, d * u)`-banded matrix. -/
theorem IsBanded.evalPoly [Semiring R] {A : ℕ → ℕ → R} {l u : ℕ} (hA : IsBanded A l u)
    (p : Polynomial R) : IsBanded (evalPoly p A) (p.natDegree * l) (p.natDegree * u) := by
  intro i j hij
  rw [evalPoly_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hpow : InfiniteMatrix.pow A k i j = 0 :=
    ((IsBanded.pow hA k).mono (Nat.mul_le_mul_right l (by omega))
      (Nat.mul_le_mul_right u (by omega))) i j hij
  rw [hpow, MulZeroClass.mul_zero]

/-- Polynomial evaluation preserves finite row support. -/
theorem HasFiniteRowSupport.evalPoly [Semiring R] {A : ℕ → ℕ → R} (hrow : HasFiniteRowSupport A)
    (p : Polynomial R) : HasFiniteRowSupport (evalPoly p A) := by
  classical
  rw [evalPoly_eq_sum]
  intro i
  let s : Finset ℕ := (Finset.range (p.natDegree + 1)).biUnion fun k ↦
    (HasFiniteRowSupport.pow hrow k i).toFinset
  refine (Finset.finite_toSet s).subset fun j hj ↦ ?_
  by_contra hnot
  apply hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hpk : InfiniteMatrix.pow A k i j = 0 := by
    by_contra hnz
    exact hnot (Finset.mem_biUnion.mpr
      ⟨k, hk, (HasFiniteRowSupport.pow hrow k i).mem_toFinset.mpr hnz⟩)
  rw [hpk, MulZeroClass.mul_zero]

/-- Polynomial evaluation preserves finite column support. -/
theorem HasFiniteColSupport.evalPoly [Semiring R] {A : ℕ → ℕ → R} (hcol : HasFiniteColSupport A)
    (p : Polynomial R) : HasFiniteColSupport (evalPoly p A) := by
  classical
  rw [evalPoly_eq_sum]
  intro j
  let s : Finset ℕ := (Finset.range (p.natDegree + 1)).biUnion fun k ↦
    (HasFiniteColSupport.pow hcol k j).toFinset
  refine (Finset.finite_toSet s).subset fun i hi ↦ ?_
  by_contra hnot
  apply hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hpk : InfiniteMatrix.pow A k i j = 0 := by
    by_contra hnz
    exact hnot (Finset.mem_biUnion.mpr
      ⟨k, hk, (HasFiniteColSupport.pow hcol k j).mem_toFinset.mpr hnz⟩)
  rw [hpk, MulZeroClass.mul_zero]

/-- Polynomial evaluation of a symmetric finite-row-support matrix is symmetric. -/
theorem isSymm_evalPoly [CommSemiring R] {A : ℕ → ℕ → R} (hA : IsSymm A)
    (hrow : HasFiniteRowSupport A) (p : Polynomial R) : IsSymm (evalPoly p A) := by
  rw [evalPoly_eq_sum]
  intro i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(isSymm_pow hA hrow k) i j]

/-- Multiplicativity `(p * q)(A) = p(A) * q(A)` of infinite-matrix polynomial evaluation. -/
theorem evalPoly_mul [CommSemiring R] (p q : Polynomial R) {A : ℕ → ℕ → R}
    (hrow : HasFiniteRowSupport A) :
    evalPoly (p * q) A = mul (evalPoly p A) (evalPoly q A) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, evalPoly_add, evalPoly_add, ih₁, ih₂,
      add_mul_of_row (hrow.evalPoly p₁) (hrow.evalPoly p₂) (evalPoly q A)]
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, evalPoly_add, evalPoly_add, ih₁, ih₂,
        mul_add_of_row (hrow.evalPoly (Polynomial.monomial n a))]
    | monomial m b =>
      have hLHS : evalPoly (Polynomial.monomial n a * Polynomial.monomial m b) A =
          (a * b) • InfiniteMatrix.pow A (n + m) := by
        rw [Polynomial.monomial_mul_monomial,
          evalPoly_eq_sum_of_le (Polynomial.monomial (n + m) (a * b)) A
            (Polynomial.natDegree_monomial_le _)]
        rw [Finset.sum_eq_single (n + m)]
        · simp
        · intro k _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_right hne.symm, zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      have hp : evalPoly (Polynomial.monomial n a) A = a • InfiniteMatrix.pow A n := by
        rw [evalPoly_eq_sum_of_le (Polynomial.monomial n a) A (Polynomial.natDegree_monomial_le _)]
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_right hne.symm, zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      have hq : evalPoly (Polynomial.monomial m b) A = b • InfiniteMatrix.pow A m := by
        rw [evalPoly_eq_sum_of_le (Polynomial.monomial m b) A (Polynomial.natDegree_monomial_le _)]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_right hne.symm, zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      rw [hLHS, hp, hq, smul_mul_of_row _ (hrow.pow n), mul_smul_of_row _ (hrow.pow n),
        smul_smul, pow_add hrow n m]

/-- Any two polynomials evaluated at the same finite-row-support matrix `A` commute. -/
theorem evalPoly_comm [CommSemiring R] (p q : Polynomial R) {A : ℕ → ℕ → R}
    (hrow : HasFiniteRowSupport A) :
    mul (evalPoly p A) (evalPoly q A) = mul (evalPoly q A) (evalPoly p A) := by
  rw [← evalPoly_mul p q hrow, ← evalPoly_mul q p hrow, mul_comm]

/-- Compatibility `(A * B) *ᵥ v = A *ᵥ (B *ᵥ v)` for finitely supported vectors `v` and finite
column-support `B`. -/
theorem matVec_mul_of_col [Semiring R] (A B : ℕ → ℕ → R) {v : ℕ → R}
    (hB : HasFiniteColSupport B) (hv : (Function.support v).Finite) :
    matVec (mul A B) v = matVec A (matVec B v) := by
  classical
  funext i
  let sv : Finset ℕ := hv.toFinset
  let sB : Finset ℕ := sv.biUnion fun l ↦ (hB l).toFinset
  have hsB : ∀ l ∈ sv, ∀ k : ℕ, B k l ≠ 0 → k ∈ sB := fun l hl k hBk ↦
    Finset.mem_biUnion.mpr ⟨l, hl, (hB l).mem_toFinset.mpr hBk⟩
  have hLHS : matVec (mul A B) v i = ∑ l ∈ sv, (∑ k ∈ sB, A i k * B k l) * v l := by
    rw [matVec_apply, finsum_eq_sum_of_support_subset _ fun l hl ↦
      hv.mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    exact congrArg (· * v l) <|
      mul_eq_sum_of_support_subset A B fun k hk ↦ hsB l hl k fun h0 ↦ hk (by simp [h0])
  have hRHS : matVec A (matVec B v) i = ∑ k ∈ sB, A i k * ∑ l ∈ sv, B k l * v l := by
    rw [matVec_apply, finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [matVec_apply, finsum_eq_sum_of_support_subset _ fun l hl ↦
        hv.mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
    · by_contra hnot
      apply hk
      change A i k * matVec B v k = 0
      rw [matVec_apply, finsum_eq_sum_of_support_subset _ fun l hl ↦
        hv.mem_toFinset.mpr fun h0 ↦ hl (by simp [h0])]
      have h0 : ∑ l ∈ sv, B k l * v l = 0 := Finset.sum_eq_zero fun l hl ↦ by
        by_cases hBk : B k l = 0
        · simp [hBk]
        · exact absurd (hsB l hl k hBk) hnot
      rw [h0, MulZeroClass.mul_zero]
  rw [hLHS, hRHS]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Multiplication

/-! ### 4. Finite principal truncations and upper-triangular inverses -/

section TriangularInverse

variable {R : Type*}

/-- Leading `n × n` principal submatrix of an infinite matrix `A : ℕ → ℕ → R`. -/
def topLeft (A : ℕ → ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ A i.val j.val

theorem topLeft_def (A : ℕ → ℕ → R) (n : ℕ) :
    topLeft A n = Matrix.of fun i j ↦ A i.val j.val := rfl

@[simp, grind =]
theorem topLeft_apply (A : ℕ → ℕ → R) (n : ℕ) (i j : Fin n) :
    topLeft A n i j = A i.val j.val := rfl

@[simp]
theorem topLeft_id [Zero R] [One R] (n : ℕ) :
    topLeft (id : ℕ → ℕ → R) n = 1 := by
  ext i j
  simp only [topLeft_apply, id_apply, Matrix.one_apply, Fin.ext_iff]

@[simp]
theorem topLeft_transpose (A : ℕ → ℕ → R) (n : ℕ) :
    topLeft (transpose A) n = (topLeft A n)ᵀ := by
  ext i j; rfl

/-- Principal truncation commutes with infinite matrix multiplication when the right factor is
upper triangular. -/
theorem topLeft_mul_of_upperTri [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hB : ∀ i j : ℕ, j < i → B i j = 0) (n : ℕ) :
    topLeft (mul A B) n = topLeft A n * topLeft B n := by
  ext i j
  rw [topLeft_apply, Matrix.mul_apply,
    mul_eq_sum_of_support_subset A B (s := Finset.range n) (fun k hk ↦
      Finset.mem_range.mpr <| by
        by_contra hle
        push Not at hle
        exact hk (by simp [hB k j.val (lt_of_lt_of_le j.isLt hle)])),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

/-- Auxiliary diagonal-offset recursion computing entry `(j - d, j)` of the upper-triangular
inverse `upperTriInv U`. -/
def upperTriInvOff [Field R] (U : ℕ → ℕ → R) (j : ℕ) (d : ℕ) : R :=
  match d with
  | 0 => (U j j)⁻¹
  | d + 1 =>
    if d + 1 ≤ j then
      -(U (j - (d + 1)) (j - (d + 1)))⁻¹ *
        ∑ m ∈ (Finset.range (d + 1)).attach,
          U (j - (d + 1)) (j - m.1) * upperTriInvOff U j m.1
    else 0
termination_by d
decreasing_by exact Finset.mem_range.mp m.2

/-- Explicit upper-triangular inverse `U⁻¹` of an upper-triangular infinite matrix `U : ℕ → ℕ → R`
over a field with nonzero diagonal entries. -/
noncomputable def upperTriInv [Field R] (U : ℕ → ℕ → R) (i j : ℕ) : R :=
  if i ≤ j then upperTriInvOff U j (j - i) else 0

theorem upperTriInv_def [Field R] (U : ℕ → ℕ → R) (i j : ℕ) :
    upperTriInv U i j = if i ≤ j then upperTriInvOff U j (j - i) else 0 := rfl

@[simp, grind =]
theorem upperTriInv_self [Field R] (U : ℕ → ℕ → R) (i : ℕ) :
    upperTriInv U i i = (U i i)⁻¹ := by
  simp [upperTriInv_def, upperTriInvOff]

/-- `upperTriInv U` vanishes strictly below the main diagonal. -/
theorem upperTriInv_of_gt [Field R] (U : ℕ → ℕ → R) {i j : ℕ} (hij : j < i) :
    upperTriInv U i j = 0 := by
  simp [upperTriInv_def, ite_eq_right (not_le.mpr hij)]

/-- Every column of `upperTriInv U` is supported inside `[0, j]`. -/
theorem hasFiniteColSupport_upperTriInv [Field R] (U : ℕ → ℕ → R) :
    HasFiniteColSupport (upperTriInv U) := fun j ↦
  (Finset.finite_toSet (Finset.range (j + 1))).subset fun i hi ↦ by
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    exact hi (upperTriInv_of_gt U (by omega))

private lemma upperTriInvOff_succ [Field R] (U : ℕ → ℕ → R) {i j : ℕ} (hij : i < j) :
    upperTriInv U i j =
      -(U i i)⁻¹ * ∑ k ∈ Finset.Ioc i j, U i k * upperTriInv U k j := by
  have hd : j - i = (j - i - 1) + 1 := by omega
  have hle : (j - i - 1) + 1 ≤ j := by omega
  have hi_eq : j - ((j - i - 1) + 1) = i := by omega
  rw [upperTriInv_def, ite_eq_left hij.le, hd, upperTriInvOff, ite_eq_left hle, hi_eq]
  congr 1
  rw [Finset.sum_attach (Finset.range ((j - i - 1) + 1))
    (fun m ↦ U i (j - m) * upperTriInvOff U j m)]
  refine Finset.sum_bij (fun m _ ↦ j - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ioc]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_range] at hm₁ hm₂
    omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm
    rw [Finset.mem_range] at hm
    have hle_jm : j - m ≤ j := Nat.sub_le j m
    rw [upperTriInv_def, ite_eq_left hle_jm, show j - (j - m) = m by omega]

/-- Right inverse identity `U * U⁻¹ = I` for an upper-triangular infinite matrix with nonzero
diagonal. -/
theorem mul_upperTriInv [Field R] {U : ℕ → ℕ → R} (hU : ∀ i j : ℕ, j < i → U i j = 0)
    (hdiag : ∀ k : ℕ, U k k ≠ 0) :
    mul U (upperTriInv U) = id := by
  funext i j
  rw [mul_eq_sum_of_support_subset U (upperTriInv U) (s := Finset.Icc i j) fun k hk ↦ ?_]
  · rcases lt_trichotomy i j with hij | rfl | hij
    · rw [id_apply, ite_eq_right hij.ne]
      have hIcc : Finset.Icc i j = insert i (Finset.Ioc i j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc, Finset.sum_insert (by simp), upperTriInvOff_succ U hij, neg_mul,
        mul_neg, ← mul_assoc, mul_inv_cancel₀ (hdiag i), one_mul, neg_add_cancel]
    · simp [hdiag i]
    · rw [id_apply, ite_eq_right hij.ne', Finset.Icc_eq_empty hij.not_ge, Finset.sum_empty]
  · simp only [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    rcases lt_or_ge k i with hki | hik
    · exact hk (by simp [hU i k hki])
    · have hjk : j < k := by omega
      exact hk (by simp [upperTriInv_of_gt U hjk])

/-- Left inverse identity `U⁻¹ * U = I` for an upper-triangular infinite matrix with nonzero
diagonal. -/
theorem upperTriInv_mul [Field R] {U : ℕ → ℕ → R} (hU : ∀ i j : ℕ, j < i → U i j = 0)
    (hdiag : ∀ k : ℕ, U k k ≠ 0) :
    mul (upperTriInv U) U = id := by
  funext i j
  let N := max i j + 1
  have hright : topLeft U N * topLeft (upperTriInv U) N = 1 := by
    rw [← topLeft_mul_of_upperTri (fun a b hab ↦ upperTriInv_of_gt U hab) N,
      mul_upperTriInv hU hdiag, topLeft_id]
  have hleft : topLeft (upperTriInv U) N * topLeft U N = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin N) (Fin N) R rfl).mp hright
  have hent := congrFun (congrFun hleft ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [← topLeft_mul_of_upperTri hU N, topLeft_apply] at hent
  simpa [Matrix.one_apply, Fin.ext_iff, id_apply] using hent

end TriangularInverse

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Concrete positive witness: the real tridiagonal matrix with `2` on the main diagonal and `1`
on the first super- and sub-diagonals is symmetric and `(1, 1)`-banded, while its square is
symmetric and `(2, 2)`-banded but fails `(1, 1)`-bandedness. -/
theorem exists_tridiagonal_sq_not_tridiagonal_real :
    ∃ A : ℕ → ℕ → ℝ, IsSymm A ∧ IsBanded A 1 1 ∧
      IsSymm (mul A A) ∧ IsBanded (mul A A) 2 2 ∧ ¬ IsBanded (mul A A) 1 1 := by
  let A : ℕ → ℕ → ℝ := fun i j ↦
    if i = j then 2 else if i + 1 = j ∨ j + 1 = i then 1 else 0
  have hA1 : IsBanded A 1 1 := fun i j hij ↦ by
    dsimp only [A]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsym : IsSymm A := fun i j ↦ by
    dsimp only [A]
    split_ifs <;> first | rfl | omega
  refine ⟨A, hsym, hA1, ?_, hA1.mul hA1, ?_⟩
  · simpa [pow] using isSymm_pow hsym hA1.hasFiniteRowSupport 2
  · intro hband
    have h02 := hband 0 2 (by omega)
    rw [mul_eq_sum_of_isBanded_left hA1 A 0 2] at h02
    simp only [Nat.zero_sub, zero_add] at h02
    have hIcc : Finset.Icc 0 1 = Finset.range 2 := by decide
    rw [hIcc, Finset.sum_range_succ, Finset.sum_range_one] at h02
    norm_num [A] at h02

/-- Concrete negative witness: the unilateral upper shift matrix is `(0, 1)`-banded but neither
symmetric nor `(0, 0)`-banded. -/
theorem not_isBanded_shift_diag :
    let S : ℕ → ℕ → ℝ := fun i j ↦ if i + 1 = j then 1 else 0
    IsBanded S 0 1 ∧ ¬ IsSymm S ∧ ¬ IsBanded S 0 0 := by
  dsimp only
  refine ⟨fun i j hij ↦ ite_eq_right (by omega), fun hsym ↦ ?_, fun h00 ↦ ?_⟩
  · have h01 := hsym 0 1
    norm_num at h01
  · have h01 := h00 0 1 (by omega)
    norm_num at h01

end Witnesses

end InfiniteMatrix
