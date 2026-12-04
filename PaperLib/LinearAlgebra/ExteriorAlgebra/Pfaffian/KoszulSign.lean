module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Order.Hom.PowersetCard

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Order.Hom.PowersetCard

/-!
# Canonical Koszul Signs on Finsets and Grades

This module develops the canonical inversion-count Koszul sign on finite subsets of any linearly
ordered index type `α`, its graded-degree counterpart, its identification with the sign of
Mathlib's disjoint-subset shuffle permutation `Set.powersetCard.permOfDisjoint`, and the exact
multiplication law for canonical basis multivectors in `ExteriorAlgebra R M`.

## Main declarations

* `LinearAlgebra.Pfaffian.finsetInversionCount`: the inversion count
  `|{(i, j) ∈ I × J | j < i}|` between finite subsets `I, J : Finset α` of a linear order `α`,
  together with additivity in disjoint unions, complementary swap sum `I.card * J.card`,
  order-embedding invariance, and associativity.
* `LinearAlgebra.Pfaffian.finsetKoszulSign`, `LinearAlgebra.Pfaffian.finsetKoszulSignUnits`:
  the integer sign `(-1 : ℤ) ^ finsetInversionCount I J` and its `ℤˣ`-valued companion, with
  multiplicativity in disjoint unions, the graded associativity cocycle
  `LinearAlgebra.Pfaffian.finsetKoszulSign_assoc`, and graded commutativity
  `LinearAlgebra.Pfaffian.finsetKoszulSign_mul_swap`.
* `LinearAlgebra.Pfaffian.gradedKoszulSign`: the degree-level Koszul sign `(-1 : ℤ) ^ (p * q)`.
* `LinearAlgebra.Pfaffian.permOfDisjoint_sign_eq_finsetKoszulSignUnits`,
  `LinearAlgebra.Pfaffian.permOfDisjoint_sign_eq_finsetKoszulSign`: exact identification of the
  sign of `Set.powersetCard.permOfDisjoint` with `finsetKoszulSign`.
* `LinearAlgebra.Pfaffian.exteriorWedge_finset_mul`,
  `LinearAlgebra.Pfaffian.exteriorWedge_finset_mul_of_not_disjoint`,
  `LinearAlgebra.Pfaffian.exteriorWedge_finset_mul_ite`,
  `LinearAlgebra.Pfaffian.exteriorWedge_finset_singleton_mul`,
  `LinearAlgebra.Pfaffian.exteriorWedge_finset_mul_singleton`,
  `LinearAlgebra.Pfaffian.exteriorWedge_finset_mul_comm`,
  `LinearAlgebra.Pfaffian.iotaMulti_family_mul_of_disjoint`: exact basis and family wedge-product
  identities in `ExteriorAlgebra R M` over arbitrary commutative rings.
* Concrete non-vacuity witnesses on `Fin 4` and `ExteriorAlgebra ℤ (Fin 3 → ℤ)`.
-/

open scoped Finset

public section

namespace LinearAlgebra.Pfaffian

/-! ### 1. Finset Inversion Count -/

section InversionCount

variable {α : Type*} [LinearOrder α]

/-- The inversion count `|{(i, j) ∈ I × J | j < i}|` measuring how many elements of `I` precede
smaller elements of `J` when `I` is concatenated before `J`. -/
def finsetInversionCount (I J : Finset α) : ℕ :=
  ((I ×ˢ J).filter fun p : α × α ↦ p.2 < p.1).card

/-- Definitional unfolding of `finsetInversionCount`. -/
theorem finsetInversionCount_def (I J : Finset α) :
    finsetInversionCount I J = ((I ×ˢ J).filter fun p : α × α ↦ p.2 < p.1).card := by
  rfl

@[simp, grind =]
theorem finsetInversionCount_empty_left (J : Finset α) :
    finsetInversionCount (∅ : Finset α) J = 0 := by
  simp [finsetInversionCount_def]

@[simp, grind =]
theorem finsetInversionCount_empty_right (I : Finset α) :
    finsetInversionCount I (∅ : Finset α) = 0 := by
  simp [finsetInversionCount_def]

/-- Expression of `finsetInversionCount I J` as a sum over `i ∈ I` of elements of `J` strictly
smaller than `i`. -/
theorem finsetInversionCount_eq_sum_left (I J : Finset α) :
    finsetInversionCount I J = ∑ i ∈ I, (J.filter (· < i)).card := by
  rw [finsetInversionCount_def, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Expression of `finsetInversionCount I J` as a sum over `j ∈ J` of elements of `I` strictly
greater than `j`. -/
theorem finsetInversionCount_eq_sum_right (I J : Finset α) :
    finsetInversionCount I J = ∑ j ∈ J, (I.filter (j < ·)).card := by
  rw [finsetInversionCount_def, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

@[simp, grind =]
theorem finsetInversionCount_singleton_left (i : α) (J : Finset α) :
    finsetInversionCount {i} J = (J.filter (· < i)).card := by
  rw [finsetInversionCount_eq_sum_left, Finset.sum_singleton]

@[simp, grind =]
theorem finsetInversionCount_singleton_right (I : Finset α) (j : α) :
    finsetInversionCount I {j} = (I.filter (j < ·)).card := by
  rw [finsetInversionCount_eq_sum_right, Finset.sum_singleton]

/-- Inversion count between two singletons `{i}` and `{j}`. -/
theorem finsetInversionCount_singleton_singleton (i j : α) :
    finsetInversionCount {i} {j} = if j < i then 1 else 0 := by
  rw [finsetInversionCount_singleton_left, Finset.filter_singleton]
  split_ifs <;> simp

/-- Additivity of `finsetInversionCount` in a disjoint union in the first argument. -/
theorem finsetInversionCount_union_left {I₁ I₂ : Finset α} (h : Disjoint I₁ I₂) (J : Finset α) :
    finsetInversionCount (I₁ ∪ I₂) J =
      finsetInversionCount I₁ J + finsetInversionCount I₂ J := by
  rw [finsetInversionCount_eq_sum_left, Finset.sum_union h,
    ← finsetInversionCount_eq_sum_left, ← finsetInversionCount_eq_sum_left]

/-- Additivity of `finsetInversionCount` in a disjoint union in the second argument. -/
theorem finsetInversionCount_union_right (I : Finset α) {J₁ J₂ : Finset α} (h : Disjoint J₁ J₂) :
    finsetInversionCount I (J₁ ∪ J₂) =
      finsetInversionCount I J₁ + finsetInversionCount I J₂ := by
  rw [finsetInversionCount_eq_sum_right, Finset.sum_union h,
    ← finsetInversionCount_eq_sum_right, ← finsetInversionCount_eq_sum_right]

/-- Inserting an element `i ∉ I` into the first finset adds `(J.filter (· < i)).card`. -/
theorem finsetInversionCount_insert_left {i : α} {I : Finset α} (hi : i ∉ I) (J : Finset α) :
    finsetInversionCount (insert i I) J =
      (J.filter (· < i)).card + finsetInversionCount I J := by
  rw [← Finset.singleton_union,
    finsetInversionCount_union_left (Finset.disjoint_singleton_left.2 hi),
    finsetInversionCount_singleton_left]

/-- Inserting an element `j ∉ J` into the second finset adds `(I.filter (j < ·)).card`. -/
theorem finsetInversionCount_insert_right (I : Finset α) {j : α} {J : Finset α} (hj : j ∉ J) :
    finsetInversionCount I (insert j J) =
      (I.filter (j < ·)).card + finsetInversionCount I J := by
  rw [← Finset.singleton_union,
    finsetInversionCount_union_right I (Finset.disjoint_singleton_left.2 hj),
    finsetInversionCount_singleton_right]

/-- If every element of `I` is strictly less than every element of `J`, then there are no
inversions between `I` and `J`. -/
theorem finsetInversionCount_eq_zero_of_lt {I J : Finset α}
    (h : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    finsetInversionCount I J = 0 := by
  rw [finsetInversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_product] at hij
  exact not_lt_of_gt (h i hij.1 j hij.2)

/-- If every element of `J` is strictly less than every element of `I`, then every pair in
`I × J` is an inversion. -/
theorem finsetInversionCount_eq_card_mul_of_gt {I J : Finset α}
    (h : ∀ i ∈ I, ∀ j ∈ J, j < i) :
    finsetInversionCount I J = I.card * J.card := by
  rw [finsetInversionCount_def, Finset.filter_true_of_mem, Finset.card_product]
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_product] at hij
  exact h i hij.1 j hij.2

/-- **Complementary swap identity for inversion counts**: for disjoint `I, J : Finset α`,
every pair `(i, j) ∈ I × J` satisfies either `j < i` or `i < j`, so
`finsetInversionCount I J + finsetInversionCount J I = I.card * J.card`. -/
theorem finsetInversionCount_add_swap {I J : Finset α} (h : Disjoint I J) :
    finsetInversionCount I J + finsetInversionCount J I = I.card * J.card := by
  rw [finsetInversionCount_def, finsetInversionCount_def]
  have hswap :
      ((J ×ˢ I).filter fun p : α × α ↦ p.2 < p.1).card =
        ((I ×ˢ J).filter fun p : α × α ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      ext
      · exact congrArg Prod.snd heq
      · exact congrArg Prod.fst heq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hunion :
        ((I ×ˢ J).filter fun p : α × α ↦ p.2 < p.1) ∪
          ((I ×ˢ J).filter fun p : α × α ↦ p.1 < p.2) = I ×ˢ J := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
      · rintro ⟨hi, hj⟩
        have hne : i ≠ j := fun hij ↦ Finset.disjoint_left.1 h hi (hij ▸ hj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hi, hj⟩, hlt⟩
        · exact Or.inl ⟨⟨hi, hj⟩, hgt⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact lt_asymm hp₁.2 hp₂.2

/-- **Associativity identity for inversion counts**: for `Disjoint I J` and `Disjoint J K`,
`inv(I, J) + inv(I ∪ J, K) = inv(I, J ∪ K) + inv(J, K)`. -/
theorem finsetInversionCount_assoc {I J K : Finset α}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    finsetInversionCount I J + finsetInversionCount (I ∪ J) K =
      finsetInversionCount I (J ∪ K) + finsetInversionCount J K := by
  rw [finsetInversionCount_union_left hIJ K, finsetInversionCount_union_right I hJK]
  omega

/-- Order embeddings preserve `finsetInversionCount`. -/
theorem finsetInversionCount_orderEmbedding {β : Type*} [LinearOrder β]
    (f : α ↪o β) (I J : Finset α) :
    finsetInversionCount (I.map f.toEmbedding) (J.map f.toEmbedding) =
      finsetInversionCount I J := by
  rw [finsetInversionCount_eq_sum_left, Finset.sum_map, finsetInversionCount_eq_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt :
      (J.map f.toEmbedding).filter (· < f.toEmbedding i) =
        (J.filter (· < i)).map f.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
      exact ⟨j, ⟨hj, f.lt_iff_lt.1 hlt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, f.lt_iff_lt.2 hlt⟩
  rw [hfilt, Finset.card_map]

end InversionCount

/-! ### 2. Finset Koszul Sign and Graded Degree Koszul Sign -/

section KoszulSign

variable {α : Type*} [LinearOrder α]

/-- The canonical Koszul sign `(-1 : ℤ) ^ finsetInversionCount I J` associated to merging two
finite subsets `I, J : Finset α` of a linearly ordered index type. -/
def finsetKoszulSign (I J : Finset α) : ℤ :=
  (-1 : ℤ) ^ finsetInversionCount I J

/-- Definitional unfolding of `finsetKoszulSign`. -/
theorem finsetKoszulSign_def (I J : Finset α) :
    finsetKoszulSign I J = (-1 : ℤ) ^ finsetInversionCount I J := by
  rfl

/-- The `ℤˣ`-valued Koszul sign `(-1 : ℤˣ) ^ finsetInversionCount I J`. -/
def finsetKoszulSignUnits (I J : Finset α) : ℤˣ :=
  (-1 : ℤˣ) ^ finsetInversionCount I J

/-- Definitional unfolding of `finsetKoszulSignUnits`. -/
theorem finsetKoszulSignUnits_def (I J : Finset α) :
    finsetKoszulSignUnits I J = (-1 : ℤˣ) ^ finsetInversionCount I J := by
  rfl

/-- Coercion of `finsetKoszulSignUnits I J` to `ℤ` equals `finsetKoszulSign I J`. -/
@[simp, grind =]
theorem coe_finsetKoszulSignUnits (I J : Finset α) :
    ((finsetKoszulSignUnits I J : ℤˣ) : ℤ) = finsetKoszulSign I J := by
  simp [finsetKoszulSignUnits_def, finsetKoszulSign_def]

/-- The degree-level graded Koszul sign `(-1 : ℤ) ^ (p * q)` for degrees `p, q : ℕ`. -/
def gradedKoszulSign (p q : ℕ) : ℤ :=
  (-1 : ℤ) ^ (p * q)

/-- Definitional unfolding of `gradedKoszulSign`. -/
theorem gradedKoszulSign_def (p q : ℕ) :
    gradedKoszulSign p q = (-1 : ℤ) ^ (p * q) := by
  rfl

@[simp, grind =]
theorem gradedKoszulSign_zero_left (q : ℕ) : gradedKoszulSign 0 q = 1 := by
  simp [gradedKoszulSign_def]

@[simp, grind =]
theorem gradedKoszulSign_zero_right (p : ℕ) : gradedKoszulSign p 0 = 1 := by
  simp [gradedKoszulSign_def]

theorem gradedKoszulSign_comm (p q : ℕ) : gradedKoszulSign p q = gradedKoszulSign q p := by
  simp [gradedKoszulSign_def, Nat.mul_comm]

@[simp, grind =]
theorem gradedKoszulSign_sq (p q : ℕ) : gradedKoszulSign p q ^ 2 = 1 := by
  rw [gradedKoszulSign_def, ← pow_mul, mul_comm, pow_mul]
  simp

@[simp, grind =]
theorem gradedKoszulSign_mul_self (p q : ℕ) :
    gradedKoszulSign p q * gradedKoszulSign p q = 1 := by
  rw [← sq, gradedKoszulSign_sq]

theorem gradedKoszulSign_add_left (p₁ p₂ q : ℕ) :
    gradedKoszulSign (p₁ + p₂) q = gradedKoszulSign p₁ q * gradedKoszulSign p₂ q := by
  simp [gradedKoszulSign_def, Nat.add_mul, pow_add]

theorem gradedKoszulSign_add_right (p q₁ q₂ : ℕ) :
    gradedKoszulSign p (q₁ + q₂) = gradedKoszulSign p q₁ * gradedKoszulSign p q₂ := by
  simp [gradedKoszulSign_def, Nat.mul_add, pow_add]

@[simp, grind =]
theorem finsetKoszulSign_empty_left (J : Finset α) :
    finsetKoszulSign (∅ : Finset α) J = 1 := by
  simp [finsetKoszulSign_def]

@[simp, grind =]
theorem finsetKoszulSign_empty_right (I : Finset α) :
    finsetKoszulSign I (∅ : Finset α) = 1 := by
  simp [finsetKoszulSign_def]

@[simp, grind =]
theorem finsetKoszulSignUnits_empty_left (J : Finset α) :
    finsetKoszulSignUnits (∅ : Finset α) J = 1 := by
  simp [finsetKoszulSignUnits_def]

@[simp, grind =]
theorem finsetKoszulSignUnits_empty_right (I : Finset α) :
    finsetKoszulSignUnits I (∅ : Finset α) = 1 := by
  simp [finsetKoszulSignUnits_def]

theorem finsetKoszulSign_singleton_left (i : α) (J : Finset α) :
    finsetKoszulSign {i} J = (-1 : ℤ) ^ (J.filter (· < i)).card := by
  simp [finsetKoszulSign_def]

theorem finsetKoszulSign_singleton_right (I : Finset α) (j : α) :
    finsetKoszulSign I {j} = (-1 : ℤ) ^ (I.filter (j < ·)).card := by
  simp [finsetKoszulSign_def]

theorem finsetKoszulSign_singleton_singleton (i j : α) :
    finsetKoszulSign {i} {j} = if j < i then -1 else 1 := by
  rw [finsetKoszulSign_def, finsetInversionCount_singleton_singleton]
  split_ifs <;> simp

@[simp, grind =]
theorem finsetKoszulSign_sq (I J : Finset α) :
    finsetKoszulSign I J ^ 2 = 1 := by
  rw [finsetKoszulSign_def, ← pow_mul, mul_comm, pow_mul]
  simp

@[simp, grind =]
theorem finsetKoszulSign_mul_self (I J : Finset α) :
    finsetKoszulSign I J * finsetKoszulSign I J = 1 := by
  rw [← sq, finsetKoszulSign_sq]

/-- Squaring the `ℤˣ`-valued Koszul sign yields `1`. -/
theorem finsetKoszulSignUnits_sq (I J : Finset α) :
    finsetKoszulSignUnits I J ^ 2 = 1 := by
  exact Int.units_sq _

theorem finsetKoszulSign_abs (I J : Finset α) :
    |finsetKoszulSign I J| = 1 := by
  simp [finsetKoszulSign_def]

theorem finsetKoszulSign_ne_zero (I J : Finset α) :
    finsetKoszulSign I J ≠ 0 := by
  simp [finsetKoszulSign_def]

theorem finsetKoszulSign_union_left {I₁ I₂ : Finset α} (h : Disjoint I₁ I₂) (J : Finset α) :
    finsetKoszulSign (I₁ ∪ I₂) J = finsetKoszulSign I₁ J * finsetKoszulSign I₂ J := by
  rw [finsetKoszulSign_def, finsetInversionCount_union_left h, pow_add,
    ← finsetKoszulSign_def, ← finsetKoszulSign_def]

theorem finsetKoszulSign_union_right (I : Finset α) {J₁ J₂ : Finset α} (h : Disjoint J₁ J₂) :
    finsetKoszulSign I (J₁ ∪ J₂) = finsetKoszulSign I J₁ * finsetKoszulSign I J₂ := by
  rw [finsetKoszulSign_def, finsetInversionCount_union_right I h, pow_add,
    ← finsetKoszulSign_def, ← finsetKoszulSign_def]

theorem finsetKoszulSignUnits_union_left {I₁ I₂ : Finset α} (h : Disjoint I₁ I₂) (J : Finset α) :
    finsetKoszulSignUnits (I₁ ∪ I₂) J =
      finsetKoszulSignUnits I₁ J * finsetKoszulSignUnits I₂ J := by
  ext
  simp [finsetKoszulSign_union_left h]

theorem finsetKoszulSignUnits_union_right (I : Finset α) {J₁ J₂ : Finset α} (h : Disjoint J₁ J₂) :
    finsetKoszulSignUnits I (J₁ ∪ J₂) =
      finsetKoszulSignUnits I J₁ * finsetKoszulSignUnits I J₂ := by
  ext
  simp [finsetKoszulSign_union_right I h]

theorem finsetKoszulSign_insert_left {i : α} {I : Finset α} (hi : i ∉ I) (J : Finset α) :
    finsetKoszulSign (insert i I) J =
      (-1 : ℤ) ^ (J.filter (· < i)).card * finsetKoszulSign I J := by
  rw [finsetKoszulSign_def, finsetInversionCount_insert_left hi, pow_add, ← finsetKoszulSign_def]

theorem finsetKoszulSign_insert_right (I : Finset α) {j : α} {J : Finset α} (hj : j ∉ J) :
    finsetKoszulSign I (insert j J) =
      (-1 : ℤ) ^ (I.filter (j < ·)).card * finsetKoszulSign I J := by
  rw [finsetKoszulSign_def, finsetInversionCount_insert_right I hj, pow_add, ← finsetKoszulSign_def]

/-- **Graded associativity 2-cocycle for `finsetKoszulSign`**: for `Disjoint I J` and
`Disjoint J K`, the product of signs for `(I, J)` and `(I ∪ J, K)` equals the product for
`(I, J ∪ K)` and `(J, K)`. -/
theorem finsetKoszulSign_assoc {I J K : Finset α}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    finsetKoszulSign I J * finsetKoszulSign (I ∪ J) K =
      finsetKoszulSign I (J ∪ K) * finsetKoszulSign J K := by
  rw [finsetKoszulSign_def, finsetKoszulSign_def, finsetKoszulSign_def, finsetKoszulSign_def,
    ← pow_add, ← pow_add, finsetInversionCount_assoc hIJ hJK]

/-- Unit-valued 2-cocycle associativity for `finsetKoszulSignUnits`. -/
theorem finsetKoszulSignUnits_assoc {I J K : Finset α}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    finsetKoszulSignUnits I J * finsetKoszulSignUnits (I ∪ J) K =
      finsetKoszulSignUnits I (J ∪ K) * finsetKoszulSignUnits J K := by
  ext
  simpa using finsetKoszulSign_assoc hIJ hJK

/-- **Graded commutativity of `finsetKoszulSign`**: for disjoint `I, J : Finset α`,
`finsetKoszulSign I J * finsetKoszulSign J I = (-1 : ℤ) ^ (I.card * J.card)`. -/
theorem finsetKoszulSign_mul_swap {I J : Finset α} (h : Disjoint I J) :
    finsetKoszulSign I J * finsetKoszulSign J I = (-1 : ℤ) ^ (I.card * J.card) := by
  rw [finsetKoszulSign_def, finsetKoszulSign_def, ← pow_add, finsetInversionCount_add_swap h]

/-- Graded commutativity expressed via `gradedKoszulSign`. -/
theorem finsetKoszulSign_mul_swap_eq_gradedKoszulSign {I J : Finset α} (h : Disjoint I J) :
    finsetKoszulSign I J * finsetKoszulSign J I = gradedKoszulSign I.card J.card :=
  finsetKoszulSign_mul_swap h

/-- Swapping arguments of `finsetKoszulSign` multiplies by `(-1 : ℤ) ^ (I.card * J.card)`. -/
theorem finsetKoszulSign_swap {I J : Finset α} (h : Disjoint I J) :
    finsetKoszulSign J I = (-1 : ℤ) ^ (I.card * J.card) * finsetKoszulSign I J := by
  have hmul := finsetKoszulSign_mul_swap h
  calc
    finsetKoszulSign J I
        = (finsetKoszulSign I J * finsetKoszulSign I J) * finsetKoszulSign J I := by
            rw [finsetKoszulSign_mul_self, one_mul]
    _ = (finsetKoszulSign I J * finsetKoszulSign J I) * finsetKoszulSign I J := by ring
    _ = (-1 : ℤ) ^ (I.card * J.card) * finsetKoszulSign I J := by rw [hmul]

theorem finsetKoszulSign_eq_one_of_lt {I J : Finset α} (h : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    finsetKoszulSign I J = 1 := by
  rw [finsetKoszulSign_def, finsetInversionCount_eq_zero_of_lt h, pow_zero]

theorem finsetKoszulSign_eq_neg_one_pow_of_gt {I J : Finset α} (h : ∀ i ∈ I, ∀ j ∈ J, j < i) :
    finsetKoszulSign I J = (-1 : ℤ) ^ (I.card * J.card) := by
  rw [finsetKoszulSign_def, finsetInversionCount_eq_card_mul_of_gt h]

/-- Order embeddings preserve `finsetKoszulSign`. -/
theorem finsetKoszulSign_orderEmbedding {β : Type*} [LinearOrder β]
    (f : α ↪o β) (I J : Finset α) :
    finsetKoszulSign (I.map f.toEmbedding) (J.map f.toEmbedding) = finsetKoszulSign I J := by
  rw [finsetKoszulSign_def, finsetKoszulSign_def, finsetInversionCount_orderEmbedding]

end KoszulSign

/-! ### 3. Basis Wedge Products in `ExteriorAlgebra` and Shuffle Permutation Sign -/

section ExteriorAlgebraMultiplication

variable {R M α : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder α]

/-- The empty-set basis vector of `b.ExteriorAlgebra` is `1`. -/
theorem exteriorWedge_finset_empty (b : Module.Basis α R M) :
    b.ExteriorAlgebra (∅ : Finset α) = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family]

/-- The singleton basis vector `b.ExteriorAlgebra {i}` equals `ExteriorAlgebra.ι R (b i)`. -/
theorem exteriorWedge_finset_singleton (b : Module.Basis α R M) (i : α) :
    b.ExteriorAlgebra {i} = ExteriorAlgebra.ι R (b i) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton i)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  simp

/-- Auxiliary lemma: `permOfDisjoint` for `{i}` and `s.erase i` (with `i ∈ s`) has sign
`(-1 : ℤˣ) ^ ((s.erase i).filter (· < i)).card`. -/
private theorem permOfDisjoint_sign_singleton_erase {n : ℕ} (i : α) (s : Finset α) (hi : i ∈ s)
    (hn : (s.erase i).card = n) (hsCard : s.card = n + 1)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard α 1).val
      (⟨s.erase i, hn⟩ : Set.powersetCard α n).val) :
    (Set.powersetCard.permOfDisjoint hdisj).sign =
      (-1 : ℤˣ) ^ ((s.erase i).filter (· < i)).card := by
  have hconj := Set.powersetCard.conj_permOfDisjoint_singleton_erase i s hi hn hsCard hdisj
  have hsign_eq :
      (Set.powersetCard.permOfDisjoint hdisj).sign =
        Equiv.Perm.sign (((s.orderIsoOfFin hsCard).symm ⟨i, hi⟩).cycleRange.symm) := by
    have h1 := congrArg Equiv.Perm.sign hconj
    have hconj_sign :
        Equiv.Perm.sign
            ((finCongr (Nat.add_comm 1 n)).symm.trans
              ((Set.powersetCard.permOfDisjoint hdisj).trans (finCongr (Nat.add_comm 1 n)))) =
          (Set.powersetCard.permOfDisjoint hdisj).sign := by
      let c := finCongr (Nat.add_comm 1 n)
      change Equiv.Perm.sign (Equiv.permCongr c (Set.powersetCard.permOfDisjoint hdisj)) = _
      exact Equiv.Perm.sign_permCongr c (Set.powersetCard.permOfDisjoint hdisj)
    rw [← hconj_sign, h1]
  rw [hsign_eq, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  congr 1
  set k : Fin (n + 1) := (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
  have hk_val : (s.orderIsoOfFin hsCard k : α) = i :=
    congrArg Subtype.val ((s.orderIsoOfFin hsCard).apply_symm_apply ⟨i, hi⟩)
  have hcard :
      ((s.erase i).filter (· < i)).card =
        (Finset.univ.filter (fun r : Fin (n + 1) ↦ r < k)).card := by
    refine Finset.card_bij
      (fun a ha ↦ (s.orderIsoOfFin hsCard).symm
        ⟨a, Finset.mem_of_mem_erase (Finset.mem_filter.1 ha).1⟩) ?_ ?_ ?_
    · intro a ha
      have haS : a ∈ s := Finset.mem_of_mem_erase (Finset.mem_filter.1 ha).1
      have halt : a < i := (Finset.mem_filter.1 ha).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (s.orderIsoOfFin hsCard).symm ⟨a, haS⟩ < (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
      rw [OrderIso.lt_iff_lt]
      exact halt
    · intro a₁ _ a₂ _ heq
      exact congrArg Subtype.val ((s.orderIsoOfFin hsCard).symm.injective heq)
    · intro r hr
      rw [Finset.mem_filter] at hr
      let x : s := s.orderIsoOfFin hsCard r
      have hxlt : (x : α) < i := by
        rw [← hk_val]
        exact (s.orderIsoOfFin hsCard).strictMono hr.2
      have hxer : (x : α) ∈ s.erase i :=
        Finset.mem_erase.2 ⟨ne_of_lt hxlt, x.2⟩
      refine ⟨(x : α), Finset.mem_filter.2 ⟨hxer, hxlt⟩, ?_⟩
      apply (s.orderIsoOfFin hsCard).injective
      rw [OrderIso.apply_symm_apply]
  rw [hcard]
  have hfin : (Finset.univ.filter (fun r : Fin (n + 1) ↦ r < k)).card = (k : ℕ) := by
    have hset : Finset.univ.filter (fun r : Fin (n + 1) ↦ r < k) = Finset.Iio k := by
      ext r; simp
    rw [hset, Fin.card_Iio]
  exact hfin.symm

/-- Auxiliary lemma: `permOfDisjoint` for `{i}` and `J` (with `i ∉ J`) has sign
`(-1 : ℤˣ) ^ (J.filter (· < i)).card`. -/
private theorem permOfDisjoint_sign_singleton {n : ℕ} (i : α) (J : Finset α) (hi : i ∉ J)
    (hJ : J.card = n)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard α 1).val
      (⟨J, hJ⟩ : Set.powersetCard α n).val) :
    (Set.powersetCard.permOfDisjoint hdisj).sign = (-1 : ℤˣ) ^ (J.filter (· < i)).card := by
  let s : Finset α := insert i J
  have hi_mem : i ∈ s := Finset.mem_insert_self i J
  have herase : s.erase i = J := Finset.erase_insert hi
  have hsCard : s.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hi, hJ]
  have hgeneral :
      ∀ (K : Finset α) (hK : K.card = n) (hKe : K = s.erase i)
        (hd : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard α 1).val
          (⟨K, hK⟩ : Set.powersetCard α n).val),
        (Set.powersetCard.permOfDisjoint hd).sign = (-1 : ℤˣ) ^ (K.filter (· < i)).card := by
    rintro K hK rfl hd
    exact permOfDisjoint_sign_singleton_erase i s hi_mem hK hsCard hd
  exact hgeneral J hJ herase.symm hdisj

/-- Exact multiplication law for `ExteriorAlgebra.ιMulti_family` of an arbitrary family
`v : α → M` on disjoint finite subsets `I, J : Finset α`. -/
theorem iotaMulti_family_mul_of_disjoint (v : α → M) {m n : ℕ}
    (s : Set.powersetCard α m) (t : Set.powersetCard α n) (h : Disjoint s.val t.val) :
    ExteriorAlgebra.ιMulti_family R m v s * ExteriorAlgebra.ιMulti_family R n v t =
      finsetKoszulSign s.val t.val •
        ExteriorAlgebra.ιMulti_family R (m + n) v (Set.powersetCard.disjUnion h) := by
  have hmain :
      ∀ (m : ℕ) (s : Set.powersetCard α m) (n : ℕ) (t : Set.powersetCard α n)
        (h : Disjoint s.val t.val),
        ExteriorAlgebra.ιMulti_family R m v s * ExteriorAlgebra.ιMulti_family R n v t =
          finsetKoszulSign s.val t.val •
            ExteriorAlgebra.ιMulti_family R (m + n) v (Set.powersetCard.disjUnion h) := by
    intro m
    induction m with
    | zero =>
      intro s n t h
      have hs_card : s.val.card = 0 := s.prop
      have hs : s.val = ∅ := Finset.card_eq_zero.1 hs_card
      have hdisj_eq : (Set.powersetCard.disjUnion h).val = t.val := by
        change s.val.disjUnion t.val h = t.val
        simp [hs]
      have hzero : ExteriorAlgebra.ιMulti_family R 0 v s = 1 := by
        simp [ExteriorAlgebra.ιMulti_family]
      rw [hzero, one_mul, hs, finsetKoszulSign_empty_left, one_zsmul]
      have hcast :
          ExteriorAlgebra.ιMulti_family R (0 + n) v (Set.powersetCard.disjUnion h) =
            ExteriorAlgebra.ιMulti_family R n v t := by
        have heq : ∀ (k : ℕ) (hk : 0 + n = k) (u : Set.powersetCard α (0 + n))
            (w : Set.powersetCard α k) (huw : u.val = w.val),
            ExteriorAlgebra.ιMulti_family R (0 + n) v u =
              ExteriorAlgebra.ιMulti_family R k v w := by
          intro k hk u w huw
          subst hk
          have : u = w := Subtype.ext huw
          subst this
          rfl
        exact heq n (Nat.zero_add n) (Set.powersetCard.disjUnion h) t hdisj_eq
      exact hcast.symm
    | succ m ih =>
      intro s n t h
      have hs_card : s.val.card = m + 1 := s.prop
      have hsne : s.val.Nonempty := Finset.card_pos.1 (by omega : 0 < s.val.card)
      let x : α := s.val.min' hsne
      have hx_mem : x ∈ s.val := Finset.min'_mem s.val hsne
      let s'val : Finset α := s.val.erase x
      have hs'card : s'val.card = m := by
        have := Finset.card_erase_of_mem hx_mem
        dsimp only [s'val]
        omega
      let sx : Set.powersetCard α 1 := ⟨{x}, Finset.card_singleton x⟩
      let s' : Set.powersetCard α m := ⟨s'val, hs'card⟩
      have hxs' : Disjoint sx.val s'.val := by
        simp [sx, s', s'val]
      have hxlt : ∀ y ∈ s'val, x < y := by
        intro y hy
        have hys : y ∈ s.val := Finset.mem_of_mem_erase hy
        have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        exact lt_of_le_of_ne (Finset.min'_le s.val y hys) hne
      have hdisj_xs' : (Set.powersetCard.disjUnion hxs').val = s.val := by
        change sx.val.disjUnion s'.val hxs' = s.val
        simp [sx, s', s'val, hx_mem]
      have hmul_xs' :
          ExteriorAlgebra.ιMulti_family R 1 v sx * ExteriorAlgebra.ιMulti_family R m v s' =
            ExteriorAlgebra.ιMulti_family R (m + 1) v s := by
        rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint R v sx s' hxs']
        have hsign1 : (Set.powersetCard.permOfDisjoint hxs').sign = 1 := by
          rw [permOfDisjoint_sign_singleton x s'val (Finset.notMem_erase x s.val) hs'card hxs']
          have hfilt : s'val.filter (· < x) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro y hy
            exact not_lt_of_gt (hxlt y hy)
          rw [hfilt, Finset.card_empty, pow_zero]
        rw [hsign1, one_smul]
        have hcast : ∀ (k : ℕ) (hk : 1 + m = k) (u : Set.powersetCard α (1 + m))
            (w : Set.powersetCard α k) (huw : u.val = w.val),
            ExteriorAlgebra.ιMulti_family R (1 + m) v u =
              ExteriorAlgebra.ιMulti_family R k v w := by
          intro k hk u w huw
          subst hk
          have : u = w := Subtype.ext huw
          subst this
          rfl
        exact hcast (m + 1) (Nat.add_comm 1 m) (Set.powersetCard.disjUnion hxs') s hdisj_xs'
      have hs't : Disjoint s'.val t.val :=
        Disjoint.mono_left (Finset.erase_subset x s.val) h
      have hxt : x ∉ t.val := Finset.disjoint_left.1 h hx_mem
      have hval_hs't : (Set.powersetCard.disjUnion hs't).val = s'val ∪ t.val := by
        change s'.val.disjUnion t.val hs't = s'val ∪ t.val
        simp [s', Finset.disjUnion_eq_union]
      have hxs't : Disjoint sx.val (Set.powersetCard.disjUnion hs't).val := by
        rw [hval_hs't]
        simp only [sx, Finset.disjoint_singleton_left, Finset.mem_union, not_or]
        exact ⟨Finset.notMem_erase x s.val, hxt⟩
      have hstep :
          ExteriorAlgebra.ιMulti_family R 1 v sx *
              ExteriorAlgebra.ιMulti_family R (m + n) v (Set.powersetCard.disjUnion hs't) =
            (-1 : ℤ) ^ ((s'val ∪ t.val).filter (· < x)).card •
              ExteriorAlgebra.ιMulti_family R (1 + (m + n)) v
                (Set.powersetCard.disjUnion hxs't) := by
        rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint R v sx
          (Set.powersetCard.disjUnion hs't) hxs't]
        have hnotmem : x ∉ (Set.powersetCard.disjUnion hs't).val := by
          simpa [sx] using hxs't
        rw [permOfDisjoint_sign_singleton x (Set.powersetCard.disjUnion hs't).val hnotmem
          (Set.powersetCard.disjUnion hs't).prop hxs't, hval_hs't, Units.smul_def]
        simp
      have hfilt_eq : (s'val ∪ t.val).filter (· < x) = t.val.filter (· < x) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hy | hy, hlt⟩
          · exact (lt_asymm (hxlt y hy) hlt).elim
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩
          exact ⟨Or.inr hy, hlt⟩
      have hfinal_cast :
          ExteriorAlgebra.ιMulti_family R (1 + (m + n)) v (Set.powersetCard.disjUnion hxs't) =
            ExteriorAlgebra.ιMulti_family R (m + 1 + n) v (Set.powersetCard.disjUnion h) := by
        have hcast : ∀ (k : ℕ) (hk : 1 + (m + n) = k) (u : Set.powersetCard α (1 + (m + n)))
            (w : Set.powersetCard α k) (huw : u.val = w.val),
            ExteriorAlgebra.ιMulti_family R (1 + (m + n)) v u =
              ExteriorAlgebra.ιMulti_family R k v w := by
          intro k hk u w huw
          subst hk
          have : u = w := Subtype.ext huw
          subst this
          rfl
        refine hcast (m + 1 + n) (by omega) _ _ ?_
        change sx.val.disjUnion (Set.powersetCard.disjUnion hs't).val hxs't =
          s.val.disjUnion t.val h
        rw [Finset.disjUnion_eq_union, Finset.disjUnion_eq_union, hval_hs't]
        simp only [sx, Finset.singleton_union]
        rw [← Finset.insert_union, Finset.insert_erase hx_mem]
      calc
        ExteriorAlgebra.ιMulti_family R (m + 1) v s * ExteriorAlgebra.ιMulti_family R n v t
            = (ExteriorAlgebra.ιMulti_family R 1 v sx * ExteriorAlgebra.ιMulti_family R m v s') *
                ExteriorAlgebra.ιMulti_family R n v t := by rw [hmul_xs']
        _ = ExteriorAlgebra.ιMulti_family R 1 v sx *
              (ExteriorAlgebra.ιMulti_family R m v s' * ExteriorAlgebra.ιMulti_family R n v t) :=
            mul_assoc _ _ _
        _ = ExteriorAlgebra.ιMulti_family R 1 v sx *
              (finsetKoszulSign s'val t.val •
                ExteriorAlgebra.ιMulti_family R (m + n) v (Set.powersetCard.disjUnion hs't)) := by
            rw [ih s' n t hs't]
        _ = finsetKoszulSign s'val t.val •
              (ExteriorAlgebra.ιMulti_family R 1 v sx *
                ExteriorAlgebra.ιMulti_family R (m + n) v (Set.powersetCard.disjUnion hs't)) := by
            rw [mul_smul_comm]
        _ = finsetKoszulSign s'val t.val •
              ((-1 : ℤ) ^ (t.val.filter (· < x)).card •
                ExteriorAlgebra.ιMulti_family R (m + 1 + n) v (Set.powersetCard.disjUnion h)) := by
            rw [hstep, hfilt_eq, hfinal_cast]
        _ = (finsetKoszulSign s'val t.val * (-1 : ℤ) ^ (t.val.filter (· < x)).card) •
              ExteriorAlgebra.ιMulti_family R (m + 1 + n) v (Set.powersetCard.disjUnion h) := by
            rw [smul_smul]
        _ = finsetKoszulSign s.val t.val •
              ExteriorAlgebra.ιMulti_family R (m + 1 + n) v (Set.powersetCard.disjUnion h) := by
            have hs_eq : s.val = insert x s'val := (Finset.insert_erase hx_mem).symm
            rw [hs_eq, finsetKoszulSign_insert_left (Finset.notMem_erase x s.val), mul_comm]
  exact hmain m s n t h

/-- **Identification of `Set.powersetCard.permOfDisjoint`'s sign with `finsetKoszulSignUnits`**:
for any disjoint `s : Set.powersetCard α m` and `t : Set.powersetCard α n`,
`(Set.powersetCard.permOfDisjoint h).sign = finsetKoszulSignUnits s.val t.val`. -/
theorem permOfDisjoint_sign_eq_finsetKoszulSignUnits {m n : ℕ}
    {s : Set.powersetCard α m} {t : Set.powersetCard α n} (h : Disjoint s.val t.val) :
    (Set.powersetCard.permOfDisjoint h).sign = finsetKoszulSignUnits s.val t.val := by
  let b : Module.Basis α ℤ (α →₀ ℤ) := Finsupp.basisSingleOne
  have h1 :
      b.ExteriorAlgebra s * b.ExteriorAlgebra t =
        (Set.powersetCard.permOfDisjoint h).sign •
          b.ExteriorAlgebra (Set.powersetCard.disjUnion h) :=
    ExteriorAlgebra.basis_mul_of_disjoint b s t h
  have h2 :
      b.ExteriorAlgebra s * b.ExteriorAlgebra t =
        finsetKoszulSign s.val t.val •
          b.ExteriorAlgebra (Set.powersetCard.disjUnion h) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.basis_apply_powersetCard,
      ExteriorAlgebra.basis_apply_powersetCard]
    exact iotaMulti_family_mul_of_disjoint (R := ℤ) (M := α →₀ ℤ) b s t h
  have heq := h1.symm.trans h2
  have hcoeff :=
    congrArg (fun x ↦ b.ExteriorAlgebra.repr x (Set.powersetCard.disjUnion h).val) heq
  have hlhs :
      b.ExteriorAlgebra.repr
          ((Set.powersetCard.permOfDisjoint h).sign •
            b.ExteriorAlgebra (Set.powersetCard.disjUnion h).val)
          (Set.powersetCard.disjUnion h).val =
        ((Set.powersetCard.permOfDisjoint h).sign : ℤ) := by
    rw [Units.smul_def, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hrhs :
      b.ExteriorAlgebra.repr
          (finsetKoszulSign s.val t.val •
            b.ExteriorAlgebra (Set.powersetCard.disjUnion h).val)
          (Set.powersetCard.disjUnion h).val =
        finsetKoszulSign s.val t.val := by
    rw [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  ext
  rw [coe_finsetKoszulSignUnits, ← hlhs, ← hrhs]
  exact hcoeff

/-- Integer-valued identification of `(Set.powersetCard.permOfDisjoint h).sign` with
`finsetKoszulSign s.val t.val`. -/
theorem permOfDisjoint_sign_eq_finsetKoszulSign {m n : ℕ}
    {s : Set.powersetCard α m} {t : Set.powersetCard α n} (h : Disjoint s.val t.val) :
    ((Set.powersetCard.permOfDisjoint h).sign : ℤ) = finsetKoszulSign s.val t.val := by
  rw [permOfDisjoint_sign_eq_finsetKoszulSignUnits h, coe_finsetKoszulSignUnits]

/-- **Exact basis wedge-product identity in `ExteriorAlgebra R M`**: for any basis
`b : Module.Basis α R M` over a linearly ordered index type `α` and disjoint `I, J : Finset α`,
`b.ExteriorAlgebra I * b.ExteriorAlgebra J = finsetKoszulSign I J • b.ExteriorAlgebra (I ∪ J)`. -/
theorem exteriorWedge_finset_mul (b : Module.Basis α R M) {I J : Finset α} (h : Disjoint I J) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J =
      finsetKoszulSign I J • b.ExteriorAlgebra (I ∪ J) := by
  let s : Set.powersetCard α I.card := ⟨I, rfl⟩
  let t : Set.powersetCard α J.card := ⟨J, rfl⟩
  have hst : Disjoint s.val t.val := h
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint b s t hst
  have hval : (Set.powersetCard.disjUnion hst).val = I ∪ J := by
    change s.val.disjUnion t.val hst = I ∪ J
    simp [s, t, Finset.disjUnion_eq_union]
  change b.ExteriorAlgebra s.val * b.ExteriorAlgebra t.val = _
  rw [hmul, hval, Units.smul_def, permOfDisjoint_sign_eq_finsetKoszulSign hst]

/-- Basis wedge product vanishes when the finite subsets `I, J : Finset α` are not disjoint. -/
theorem exteriorWedge_finset_mul_of_not_disjoint (b : Module.Basis α R M) {I J : Finset α}
    (h : ¬ Disjoint I J) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J = 0 := by
  let s : Set.powersetCard α I.card := ⟨I, rfl⟩
  let t : Set.powersetCard α J.card := ⟨J, rfl⟩
  exact ExteriorAlgebra.basis_mul_of_not_disjoint b s t h

/-- Unified basis wedge-product formula covering both disjoint and non-disjoint subsets. -/
theorem exteriorWedge_finset_mul_ite (b : Module.Basis α R M) (I J : Finset α) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J =
      if Disjoint I J then finsetKoszulSign I J • b.ExteriorAlgebra (I ∪ J) else 0 := by
  split_ifs with h
  · exact exteriorWedge_finset_mul b h
  · exact exteriorWedge_finset_mul_of_not_disjoint b h

/-- Left multiplication of a basis multivector `b.ExteriorAlgebra J` by a basis generator
`ExteriorAlgebra.ι R (b i)`. -/
theorem exteriorWedge_finset_singleton_mul (b : Module.Basis α R M) (i : α) (J : Finset α) :
    ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra J =
      if i ∈ J then 0
      else (-1 : ℤ) ^ (J.filter (· < i)).card • b.ExteriorAlgebra (insert i J) := by
  rw [← exteriorWedge_finset_singleton b i, exteriorWedge_finset_mul_ite]
  by_cases hi : i ∈ J
  · simp [Finset.disjoint_singleton_left, hi]
  · simp [Finset.disjoint_singleton_left, hi, finsetKoszulSign_singleton_left]

/-- Right multiplication of a basis multivector `b.ExteriorAlgebra I` by a basis generator
`ExteriorAlgebra.ι R (b j)`. -/
theorem exteriorWedge_finset_mul_singleton (b : Module.Basis α R M) (I : Finset α) (j : α) :
    b.ExteriorAlgebra I * ExteriorAlgebra.ι R (b j) =
      if j ∈ I then 0
      else (-1 : ℤ) ^ (I.filter (j < ·)).card • b.ExteriorAlgebra (insert j I) := by
  rw [← exteriorWedge_finset_singleton b j, exteriorWedge_finset_mul_ite]
  by_cases hj : j ∈ I
  · simp [Finset.disjoint_singleton_right, hj]
  · simp [Finset.disjoint_singleton_right, hj, finsetKoszulSign_singleton_right,
      Finset.union_singleton]

/-- Graded supercommutativity for basis multivectors of `ExteriorAlgebra R M`. -/
theorem exteriorWedge_finset_mul_comm (b : Module.Basis α R M) (I J : Finset α) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J =
      gradedKoszulSign I.card J.card • (b.ExteriorAlgebra J * b.ExteriorAlgebra I) := by
  by_cases h : Disjoint I J
  · rw [exteriorWedge_finset_mul b h, exteriorWedge_finset_mul b h.symm, smul_smul,
      Finset.union_comm J I, gradedKoszulSign_def, finsetKoszulSign_swap h, ← mul_assoc, ← sq,
      show ((-1 : ℤ) ^ (I.card * J.card)) ^ 2 = 1 by
        rw [← pow_mul, mul_comm, pow_mul]; simp,
      one_mul]
  · have h' : ¬ Disjoint J I := fun hji ↦ h hji.symm
    rw [exteriorWedge_finset_mul_of_not_disjoint b h,
      exteriorWedge_finset_mul_of_not_disjoint b h', smul_zero]

end ExteriorAlgebraMultiplication

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete inversion-count and Koszul-sign witness on `Fin 4` demonstrating nontrivial signs
`-1` and `+1` together with the associativity 2-cocycle on three disjoint nonempty subsets. -/
theorem exists_finsetKoszulSign_nontrivial_cocycle :
    ∃ I J K : Finset (Fin 4),
      Disjoint I J ∧ Disjoint J K ∧ Disjoint I K ∧
      I.Nonempty ∧ J.Nonempty ∧ K.Nonempty ∧
      finsetInversionCount I J = 1 ∧
      finsetKoszulSign I J = -1 ∧
      finsetKoszulSign J K = 1 ∧
      finsetKoszulSign I J * finsetKoszulSign (I ∪ J) K =
        finsetKoszulSign I (J ∪ K) * finsetKoszulSign J K := by
  refine ⟨{0, 3}, {1}, {2}, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact finsetKoszulSign_assoc (by decide) (by decide)

/-- Concrete non-vacuity witness for `exteriorWedge_finset_mul` in
`ExteriorAlgebra ℤ (Fin 3 → ℤ)`: `e_{1} ∧ e_{0, 2} = -e_{0, 1, 2} ≠ 0`. -/
theorem exteriorWedge_finset_mul_witness_finThree :
    let b := Pi.basisFun ℤ (Fin 3)
    b.ExteriorAlgebra ({1} : Finset (Fin 3)) * b.ExteriorAlgebra ({0, 2} : Finset (Fin 3)) =
        -(b.ExteriorAlgebra (Finset.univ : Finset (Fin 3))) ∧
      b.ExteriorAlgebra ({1} : Finset (Fin 3)) *
        b.ExteriorAlgebra ({0, 2} : Finset (Fin 3)) ≠ 0 := by
  intro b
  have hdisj : Disjoint ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by decide
  have hunion : ({1} : Finset (Fin 3)) ∪ ({0, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hsign : finsetKoszulSign ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) = -1 := by
    decide +kernel
  have hmul :
      b.ExteriorAlgebra ({1} : Finset (Fin 3)) * b.ExteriorAlgebra ({0, 2} : Finset (Fin 3)) =
        -(b.ExteriorAlgebra (Finset.univ : Finset (Fin 3))) := by
    rw [exteriorWedge_finset_mul b hdisj, hsign, hunion, neg_one_zsmul]
  refine ⟨hmul, ?_⟩
  intro hzero
  rw [hmul, neg_eq_zero] at hzero
  have h1 : b.ExteriorAlgebra.repr (b.ExteriorAlgebra (Finset.univ : Finset (Fin 3)))
      Finset.univ = 1 := by simp
  rw [hzero, map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

end Witnesses

end LinearAlgebra.Pfaffian
