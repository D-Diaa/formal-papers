/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import Mathlib.Algebra.Lie.Classical

import Mathlib.Tactic.Ring

/-!
# Even Orthogonal Cartan–Weyl Generators and Root-Step Commutators

This module develops the general four-term commutator identity for elementary skew-symmetric
generators `PaperLib.LieAlgebra.Orthogonal.skewSingle` in `so m R` (for any finite type `m` and
commutative ring `R`), together with the Cartan generators `cartanGen` and root-step operators
`rootStep` of the even orthogonal Lie algebra `so (Fin (2 * n)) R` and their complete Cartan-root,
opposite-root, and root-root Lie bracket table.

## Main declarations

* `LieAlgebra.EvenOrthogonal.lie_skewSingle`: general four-term Lie bracket identity for
  `PaperLib.LieAlgebra.Orthogonal.skewSingle` on `so m R`.
* `LieAlgebra.EvenOrthogonal.evenIdx`, `LieAlgebra.EvenOrthogonal.oddIdx`: parity embeddings
  `Fin n → Fin (2 * n)` and their injectivity, disjointness, and exhaustive split lemmas.
* `LieAlgebra.EvenOrthogonal.cartanGen`, `LieAlgebra.EvenOrthogonal.cartanGen_def`,
  `LieAlgebra.EvenOrthogonal.cartanGen_apply`: Cartan generators `-ii • skewSingle (2i) (2i+1)` in
  `so (Fin (2 * n)) R`.
* `LieAlgebra.EvenOrthogonal.lie_cartanGen_even_even`,
  `LieAlgebra.EvenOrthogonal.lie_cartanGen_odd_even`,
  `LieAlgebra.EvenOrthogonal.lie_cartanGen_even_odd`,
  `LieAlgebra.EvenOrthogonal.lie_cartanGen_odd_odd`,
  `LieAlgebra.EvenOrthogonal.lie_cartanGen_comm`: brackets of `cartanGen` with parity-indexed
  `skewSingle` generators and pairwise commutativity of Cartan generators.
* `LieAlgebra.EvenOrthogonal.rootStep`, `LieAlgebra.EvenOrthogonal.rootStep_def`,
  `LieAlgebra.EvenOrthogonal.rootStep_apply`, `LieAlgebra.EvenOrthogonal.rootStep_swap`,
  `LieAlgebra.EvenOrthogonal.lie_cartanGen_rootStep`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_neg`: root-step operators `X_{j,k}^{ε,η}` in
  `so (Fin (2 * n)) R`, Cartan-root eigenvalue brackets, and opposite-root brackets.
* `LieAlgebra.EvenOrthogonal.lie_rootStep_disjoint`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_same_pair`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_overlap_right_left`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_overlap_left_left`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_overlap_right_right`,
  `LieAlgebra.EvenOrthogonal.lie_rootStep_overlap_left_right`: complete root-root Lie bracket
  table on `so (Fin (2 * n)) R` over any commutative ring `R` with `ii * ii = -1` and
  `2 * inv2 = 1`.
-/

namespace LieAlgebra.EvenOrthogonal

open Matrix LieAlgebra.Orthogonal PaperLib.LieAlgebra.Orthogonal

/-! ### Four-term commutator of elementary skew-symmetric generators -/

section SkewSingleCommutator

private def delta {R : Type*} [Zero R] [One R] (P : Prop) [Decidable P] : R :=
  if P then 1 else 0

private lemma ite_zero_eq_delta_mul {R : Type*} [MulZeroOneClass R]
    (P : Prop) [Decidable P] (x : R) :
    (if P then x else 0) = delta P * x := by
  by_cases h : P <;> simp [delta, h]

private lemma delta_and {R : Type*} [MulZeroOneClass R]
    (P Q : Prop) [Decidable P] [Decidable Q] :
    (delta (P ∧ Q) : R) = delta P * delta Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [delta, hP, hQ]

private lemma delta_comm {R α : Type*} [Zero R] [One R] [DecidableEq α] (x y : α) :
    (delta (x = y) : R) = delta (y = x) := by
  by_cases h : x = y <;> simp [delta, h, eq_comm]

private lemma sum_skewSingle_mul_left {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (i j a : m) (f : m → R) :
    (∑ r : m, (skewSingle (R := R) i j : Matrix m m R) a r * f r) =
      (if a = i then f j else 0) - (if a = j then f i else 0) := by
  simp only [skewSingle_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases ha : a = i <;> simp [ha]
  · by_cases ha : a = j <;> simp [ha]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- General four-term Lie bracket formula for elementary skew-symmetric generators `skewSingle` in
`so m R`. -/
public theorem lie_skewSingle {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (i j p q : m) :
    ⁅skewSingle (R := R) i j, skewSingle p q⁆ =
      (if j = p then skewSingle (R := R) i q else 0) + (if i = q then skewSingle j p else 0) -
        (if i = p then skewSingle j q else 0) - (if j = q then skewSingle i p else 0) := by
  apply Subtype.ext
  ext a b
  simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    AddSubgroupClass.coe_sub, AddMemClass.coe_add,
    apply_ite (Subtype.val : so m R → Matrix m m R),
    ZeroMemClass.coe_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    apply_ite (fun M : Matrix m m R ↦ M a b), Matrix.mul_apply]
  rw [sum_skewSingle_mul_left, sum_skewSingle_mul_left]
  simp only [skewSingle_apply, ite_zero_eq_delta_mul, delta_and]
  simp only [delta_comm p j, delta_comm q i, delta_comm p i, delta_comm q j]
  ring

end SkewSingleCommutator

/-! ### Even and odd index embeddings `Fin n → Fin (2 * n)` -/

section EvenOddIdx

/-- Even-index embedding `i ↦ 2 * i` from `Fin n` into `Fin (2 * n)`. -/
@[expose]
public def evenIdx (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val, by omega⟩

/-- Odd-index embedding `i ↦ 2 * i + 1` from `Fin n` into `Fin (2 * n)`. -/
@[expose]
public def oddIdx (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Underlying natural-number coordinate of `evenIdx n i`. -/
@[simp]
public theorem evenIdx_val (n : ℕ) (i : Fin n) : (evenIdx n i).val = 2 * i.val :=
  rfl

/-- Underlying natural-number coordinate of `oddIdx n i`. -/
@[simp]
public theorem oddIdx_val (n : ℕ) (i : Fin n) : (oddIdx n i).val = 2 * i.val + 1 :=
  rfl

/-- Injectivity of `evenIdx`. -/
@[simp]
public theorem evenIdx_inj {n : ℕ} {i j : Fin n} : evenIdx n i = evenIdx n j ↔ i = j := by
  simp [evenIdx, Fin.ext_iff]

/-- Injectivity of `oddIdx`. -/
@[simp]
public theorem oddIdx_inj {n : ℕ} {i j : Fin n} : oddIdx n i = oddIdx n j ↔ i = j := by
  simp [oddIdx, Fin.ext_iff]

/-- Even and odd index embeddings have disjoint ranges. -/
@[simp]
public theorem evenIdx_ne_oddIdx {n : ℕ} (i j : Fin n) : evenIdx n i ≠ oddIdx n j := by
  intro h
  have hv : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val h
  omega

/-- Odd and even index embeddings have disjoint ranges. -/
@[simp]
public theorem oddIdx_ne_evenIdx {n : ℕ} (i j : Fin n) : oddIdx n i ≠ evenIdx n j :=
  (evenIdx_ne_oddIdx j i).symm

/-- Every index in `Fin (2 * n)` is either an even index `evenIdx n i` or an odd index
`oddIdx n i`. -/
public theorem exists_evenIdx_or_oddIdx (n : ℕ) (x : Fin (2 * n)) :
    ∃ (i : Fin n) (b : Bool), x = if b then oddIdx n i else evenIdx n i := by
  by_cases h : x.val % 2 = 0
  · refine ⟨⟨x.val / 2, by omega⟩, false, Fin.ext ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, evenIdx_val]
    omega
  · refine ⟨⟨x.val / 2, by omega⟩, true, Fin.ext ?_⟩
    simp only [↓reduceIte, oddIdx_val]
    omega

end EvenOddIdx

/-! ### Cartan generators and root-step operators in `so (Fin (2 * n)) R` -/

section CartanAndRootStep

variable {R : Type*} [CommRing R]

/-- Cartan generator `H_i = -ii • (E_{2i, 2i+1} - E_{2i+1, 2i})` in `so (Fin (2 * n)) R`. -/
@[expose]
public def cartanGen (n : ℕ) (ii : R) (i : Fin n) : so (Fin (2 * n)) R :=
  -ii • skewSingle (evenIdx n i) (oddIdx n i)

/-- Definitional formula for `cartanGen`. -/
public theorem cartanGen_def (n : ℕ) (ii : R) (i : Fin n) :
    cartanGen n ii i = -ii • skewSingle (evenIdx n i) (oddIdx n i) :=
  rfl

/-- Matrix entry evaluation of `cartanGen`. -/
@[simp, grind =]
public theorem cartanGen_apply (n : ℕ) (ii : R) (i : Fin n) (r c : Fin (2 * n)) :
    (cartanGen n ii i : Matrix (Fin (2 * n)) (Fin (2 * n)) R) r c =
      ii * ((if r = oddIdx n i ∧ c = evenIdx n i then 1 else 0) -
        (if r = evenIdx n i ∧ c = oddIdx n i then 1 else 0)) := by
  simp only [cartanGen_def, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, skewSingle_apply]
  ring

/-- Commutator of `cartanGen` with an even-even elementary skew generator. -/
public theorem lie_cartanGen_even_even (n : ℕ) (ii : R) (i j k : Fin n) :
    ⁅cartanGen n ii i, skewSingle (evenIdx n j) (evenIdx n k)⁆ =
      (if i = j then ii • skewSingle (oddIdx n j) (evenIdx n k) else (0 : so (Fin (2 * n)) R)) +
        (if i = k then ii • skewSingle (evenIdx n j) (oddIdx n k) else 0) := by
  rw [cartanGen_def, smul_lie, lie_skewSingle]
  simp only [evenIdx_inj, oddIdx_ne_evenIdx, ↓reduceIte, zero_add, sub_zero,
    smul_sub, neg_smul, smul_ite, smul_zero]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij hik
    simp [skewSingle_swap (evenIdx n i) (oddIdx n i)]
  · subst hij
    simp [hik]
  · subst hik
    simp [hij, skewSingle_swap (evenIdx n j) (oddIdx n i)]
  · simp [hij, hik]

/-- Commutator of `cartanGen` with an odd-even elementary skew generator. -/
public theorem lie_cartanGen_odd_even (n : ℕ) (ii : R) (i j k : Fin n) :
    ⁅cartanGen n ii i, skewSingle (oddIdx n j) (evenIdx n k)⁆ =
      (if i = k then ii • skewSingle (oddIdx n j) (oddIdx n k) else (0 : so (Fin (2 * n)) R)) -
        (if i = j then ii • skewSingle (evenIdx n j) (evenIdx n k) else 0) := by
  rw [cartanGen_def, smul_lie, lie_skewSingle]
  simp only [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, ↓reduceIte, sub_zero,
    smul_add, smul_sub, neg_smul, smul_ite, smul_zero]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij hik
    simp
  · subst hij
    simp [hik]
  · subst hik
    simp [hij, skewSingle_swap (oddIdx n j) (oddIdx n i)]
  · simp [hij, hik]

/-- Commutator of `cartanGen` with an even-odd elementary skew generator. -/
public theorem lie_cartanGen_even_odd (n : ℕ) (ii : R) (i j k : Fin n) :
    ⁅cartanGen n ii i, skewSingle (evenIdx n j) (oddIdx n k)⁆ =
      (if i = j then ii • skewSingle (oddIdx n j) (oddIdx n k) else (0 : so (Fin (2 * n)) R)) -
        (if i = k then ii • skewSingle (evenIdx n j) (evenIdx n k) else 0) := by
  rw [cartanGen_def, smul_lie, lie_skewSingle]
  simp only [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, ↓reduceIte,
    add_zero, smul_sub, neg_smul, smul_ite, smul_zero]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij hik
    simp
  · subst hij
    simp [hik]
  · subst hik
    simp [hij, skewSingle_swap (evenIdx n j) (evenIdx n i)]
  · simp [hij, hik]

/-- Commutator of `cartanGen` with an odd-odd elementary skew generator. -/
public theorem lie_cartanGen_odd_odd (n : ℕ) (ii : R) (i j k : Fin n) :
    ⁅cartanGen n ii i, skewSingle (oddIdx n j) (oddIdx n k)⁆ =
      -(if i = k then ii • skewSingle (oddIdx n j) (evenIdx n k) else (0 : so (Fin (2 * n)) R)) -
        (if i = j then ii • skewSingle (evenIdx n j) (oddIdx n k) else 0) := by
  rw [cartanGen_def, smul_lie, lie_skewSingle]
  simp only [oddIdx_inj, evenIdx_ne_oddIdx, ↓reduceIte, add_zero,
    smul_sub, neg_smul, smul_ite, smul_zero]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij hik
    simp [skewSingle_swap (oddIdx n i) (evenIdx n i)]
  · subst hij
    simp [hik]
  · subst hik
    simp [hij, skewSingle_swap (oddIdx n j) (evenIdx n i)]
  · simp [hij, hik]

/-- Any two Cartan generators `cartanGen n ii i` and `cartanGen n ii j` commute. -/
@[simp]
public theorem lie_cartanGen_comm (n : ℕ) (ii : R) (i j : Fin n) :
    ⁅cartanGen n ii i, cartanGen n ii j⁆ = 0 := by
  rw [cartanGen_def n ii j, lie_smul, lie_cartanGen_even_odd]
  simp

/-- Root-step operator `X_{j,k}^{ε,η}` in `so (Fin (2 * n)) R` corresponding to the type-`D_n`
root `ε e_j + η e_k`. -/
@[expose]
public def rootStep (n : ℕ) (ii inv2 : R) (ε η : ℤ) (j k : Fin n) : so (Fin (2 * n)) R :=
  inv2 • (skewSingle (evenIdx n j) (evenIdx n k) +
    (ε : R) • ii • skewSingle (oddIdx n j) (evenIdx n k) +
    (η : R) • ii • skewSingle (evenIdx n j) (oddIdx n k) -
    (ε * η : ℤ) • skewSingle (oddIdx n j) (oddIdx n k))

/-- Definitional formula for `rootStep`. -/
public theorem rootStep_def (n : ℕ) (ii inv2 : R) (ε η : ℤ) (j k : Fin n) :
    rootStep n ii inv2 ε η j k =
      inv2 • (skewSingle (evenIdx n j) (evenIdx n k) +
        (ε : R) • ii • skewSingle (oddIdx n j) (evenIdx n k) +
        (η : R) • ii • skewSingle (evenIdx n j) (oddIdx n k) -
        (ε * η : ℤ) • skewSingle (oddIdx n j) (oddIdx n k)) :=
  rfl

/-- Matrix entry evaluation of `rootStep`. -/
public theorem rootStep_apply (n : ℕ) (ii inv2 : R) (ε η : ℤ) (j k : Fin n)
    (r c : Fin (2 * n)) :
    (rootStep n ii inv2 ε η j k : Matrix (Fin (2 * n)) (Fin (2 * n)) R) r c =
      inv2 * (
        ((if r = evenIdx n j ∧ c = evenIdx n k then 1 else 0) -
          (if r = evenIdx n k ∧ c = evenIdx n j then 1 else 0)) +
        (ε : R) * ii *
          ((if r = oddIdx n j ∧ c = evenIdx n k then 1 else 0) -
            (if r = evenIdx n k ∧ c = oddIdx n j then 1 else 0)) +
        (η : R) * ii *
          ((if r = evenIdx n j ∧ c = oddIdx n k then 1 else 0) -
            (if r = oddIdx n k ∧ c = evenIdx n j then 1 else 0)) -
        (ε : R) * (η : R) *
          ((if r = oddIdx n j ∧ c = oddIdx n k then 1 else 0) -
            (if r = oddIdx n k ∧ c = oddIdx n j then 1 else 0))) := by
  rw [rootStep_def]
  simp only [SetLike.val_smul, AddMemClass.coe_add, AddSubgroupClass.coe_sub, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, skewSingle_apply,
    ← Int.cast_smul_eq_zsmul R, Int.cast_mul]
  ring

/-- Swapping `(j, ε)` and `(k, η)` negates `rootStep`. -/
public theorem rootStep_swap (n : ℕ) (ii inv2 : R) (ε η : ℤ) (j k : Fin n) :
    rootStep n ii inv2 η ε k j = -rootStep n ii inv2 ε η j k := by
  rw [rootStep_def, rootStep_def, ← smul_neg]
  congr 1
  rw [skewSingle_swap (R := R) (evenIdx n j) (evenIdx n k),
    skewSingle_swap (R := R) (evenIdx n j) (oddIdx n k),
    skewSingle_swap (R := R) (oddIdx n j) (evenIdx n k),
    skewSingle_swap (R := R) (oddIdx n j) (oddIdx n k),
    mul_comm η ε]
  module

/-- Exact Cartan-root commutator: when `ii * ii = -1`, `j ≠ k`, and `ε, η ∈ {±1}`,
`cartanGen n ii i` acts on `rootStep n ii inv2 ε η j k` by the eigenvalue
`(if i = j then ε else 0) + (if i = k then η else 0)`. -/
public theorem lie_cartanGen_rootStep (n : ℕ) (ii inv2 : R) (hii : ii * ii = -1)
    (i j k : Fin n) (hjk : j ≠ k) (ε η : ℤ) (hε : ε * ε = 1) (hη : η * η = 1) :
    ⁅cartanGen n ii i, rootStep n ii inv2 ε η j k⁆ =
      ((if i = j then (ε : R) else 0) + (if i = k then (η : R) else 0)) •
        rootStep n ii inv2 ε η j k := by
  have hεR : (ε : R) * (ε : R) = 1 := by rw [← Int.cast_mul, hε, Int.cast_one]
  have hηR : (η : R) * (η : R) = 1 := by rw [← Int.cast_mul, hη, Int.cast_one]
  rw [rootStep_def, lie_smul, lie_sub, lie_add, lie_add,
    lie_smul, lie_smul, lie_smul, lie_smul, lie_smul,
    lie_cartanGen_even_even, lie_cartanGen_odd_even,
    lie_cartanGen_even_odd, lie_cartanGen_odd_odd,
    smul_comm ((if i = j then (ε : R) else 0) + (if i = k then (η : R) else 0)) inv2]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [hjk, ↓reduceIte, add_zero, smul_add, smul_sub, smul_neg,
      ← Int.cast_smul_eq_zsmul R, smul_smul, sub_zero, zero_sub, neg_zero, Int.cast_mul]
    rw [hii]
    simp only [← mul_assoc, hεR, one_mul]
    module
  · by_cases hik : i = k
    · subst hik
      have hkj : i ≠ j := hjk.symm
      simp only [hkj, ↓reduceIte, zero_add, smul_add, smul_sub, smul_neg,
        ← Int.cast_smul_eq_zsmul R, smul_smul, sub_zero, zero_sub, Int.cast_mul]
      rw [hii]
      have h1 : (η : R) * ((ε : R) * ii) = (ε : R) * (η : R) * ii := by ring
      have h2 : (η : R) * ((η : R) * ii) = ii := by
        rw [← mul_assoc, hηR, one_mul]
      have h3 : (η : R) * ((ε : R) * (η : R)) = (ε : R) := by
        rw [mul_left_comm, hηR, mul_one]
      rw [h1, h2, h3]
      module
    · simp [hij, hik]

/-- Opposite-root commutator in `so (Fin (2 * n)) R`: when `2 * inv2 = 1`, `j ≠ k`, and
`ε, η ∈ {±1}`, `⁅rootStep n ii inv2 (-ε) (-η) j k, rootStep n ii inv2 ε η j k⁆ =
ε • cartanGen n ii j + η • cartanGen n ii k`. -/
public theorem lie_rootStep_neg (n : ℕ) (ii inv2 : R) (hinv2 : 2 * inv2 = 1)
    {j k : Fin n} (hjk : j ≠ k) (ε η : ℤ) (hε : ε * ε = 1) (hη : η * η = 1) :
    ⁅rootStep n ii inv2 (-ε) (-η) j k, rootStep n ii inv2 ε η j k⁆ =
      (ε : R) • cartanGen n ii j + (η : R) • cartanGen n ii k := by
  have hεR : (ε : R) * (ε : R) = 1 := by rw [← Int.cast_mul, hε, Int.cast_one]
  have hηR : (η : R) * (η : R) = 1 := by rw [← Int.cast_mul, hη, Int.cast_one]
  have h4 : (4 : R) * (inv2 * inv2) = 1 := by
    calc
      (4 : R) * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by ring
      _ = 1 := by rw [hinv2, mul_one]
  let P : so (Fin (2 * n)) R :=
    skewSingle (evenIdx n j) (evenIdx n k) -
      ((ε : R) * (η : R)) • skewSingle (oddIdx n j) (oddIdx n k)
  let Q : so (Fin (2 * n)) R :=
    ((ε : R) * ii) • skewSingle (oddIdx n j) (evenIdx n k) +
      ((η : R) * ii) • skewSingle (evenIdx n j) (oddIdx n k)
  have hneg : rootStep n ii inv2 (-ε) (-η) j k = inv2 • (P - Q) := by
    rw [rootStep_def]
    congr 1
    simp only [P, Q, Int.cast_neg, neg_mul, mul_neg, neg_neg, smul_smul]
    module
  have hpos : rootStep n ii inv2 ε η j k = inv2 • (P + Q) := by
    rw [rootStep_def]
    congr 1
    simp only [P, Q, smul_smul]
    module
  have hPQ : ⁅P, Q⁆ = (2 : R) • ((ε : R) • cartanGen n ii j + (η : R) • cartanGen n ii k) := by
    have hAB :
        ⁅skewSingle (R := R) (evenIdx n j) (evenIdx n k),
          skewSingle (R := R) (oddIdx n j) (evenIdx n k)⁆ =
        -skewSingle (R := R) (evenIdx n j) (oddIdx n j) := by
      rw [lie_skewSingle]
      simp [hjk]
    have hAC :
        ⁅skewSingle (R := R) (evenIdx n j) (evenIdx n k),
          skewSingle (R := R) (evenIdx n j) (oddIdx n k)⁆ =
        -skewSingle (R := R) (evenIdx n k) (oddIdx n k) := by
      rw [lie_skewSingle]
      simp [hjk.symm]
    have hDB :
        ⁅skewSingle (R := R) (oddIdx n j) (oddIdx n k),
          skewSingle (R := R) (oddIdx n j) (evenIdx n k)⁆ =
        skewSingle (R := R) (evenIdx n k) (oddIdx n k) := by
      rw [lie_skewSingle]
      simp [hjk.symm, skewSingle_swap (R := R) (evenIdx n k) (oddIdx n k)]
    have hDC :
        ⁅skewSingle (R := R) (oddIdx n j) (oddIdx n k),
          skewSingle (R := R) (evenIdx n j) (oddIdx n k)⁆ =
        skewSingle (R := R) (evenIdx n j) (oddIdx n j) := by
      rw [lie_skewSingle]
      simp [hjk, skewSingle_swap (R := R) (evenIdx n j) (oddIdx n j)]
    simp only [P, Q, sub_lie, lie_add, lie_smul, smul_lie, hAB, hAC, hDB, hDC,
      smul_sub, smul_neg, cartanGen_def, smul_add, smul_smul]
    have ht1 : ((ε : R) * ii) * ((ε : R) * (η : R)) = (η : R) * ii := by
      calc
        ((ε : R) * ii) * ((ε : R) * (η : R)) = ((ε : R) * (ε : R)) * (η : R) * ii := by ring
        _ = (η : R) * ii := by rw [hεR, one_mul]
    have ht2 : ((η : R) * ii) * ((ε : R) * (η : R)) = (ε : R) * ii := by
      calc
        ((η : R) * ii) * ((ε : R) * (η : R)) = (ε : R) * ((η : R) * (η : R)) * ii := by ring
        _ = (ε : R) * ii := by rw [hηR, mul_one]
    rw [ht1, ht2]
    module
  have hbr : ⁅P - Q, P + Q⁆ = (2 : R) • ⁅P, Q⁆ := by
    simp only [sub_lie, lie_add, lie_self, sub_zero, zero_sub, ← lie_skew Q P]
    module
  rw [hneg, hpos, smul_lie, lie_smul, hbr, hPQ, smul_smul, smul_smul, smul_smul]
  have hcoeff : inv2 * inv2 * 2 * 2 = 1 := by
    calc
      inv2 * inv2 * 2 * 2 = 4 * (inv2 * inv2) := by ring
      _ = 1 := h4
  rw [hcoeff, one_smul]

end CartanAndRootStep

/-! ### Root-root Lie brackets in `so (Fin (2 * n)) R` -/

section RootRootBrackets

variable {R : Type*} [CommRing R]

private lemma int_sq_eq_one_cast {ε : ℤ} (hε : ε * ε = 1) :
    (ε : R) * (ε : R) = 1 := by
  rw [← Int.cast_mul, hε, Int.cast_one]

private lemma int_sq_cases {ε η : ℤ} (hε : ε * ε = 1) (hη : η * η = 1) :
    η = -ε ∨ η = ε := by
  have hmul : (η + ε) * (η - ε) = 0 := by
    calc
      (η + ε) * (η - ε) = η * η - ε * ε := by ring
      _ = 1 - 1 := by rw [hη, hε]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inl (add_eq_zero_iff_eq_neg.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Root-root commutator for disjoint index pairs `{j₁, k₁} ∩ {j₂, k₂} = ∅`. -/
public theorem lie_rootStep_disjoint (n : ℕ) (ii inv2 : R)
    {j₁ k₁ j₂ k₂ : Fin n} (hjj : j₁ ≠ j₂) (hjk : j₁ ≠ k₂) (hkj : k₁ ≠ j₂) (hkk : k₁ ≠ k₂)
    (ε₁ η₁ ε₂ η₂ : ℤ) :
    ⁅rootStep n ii inv2 ε₁ η₁ j₁ k₁, rootStep n ii inv2 ε₂ η₂ j₂ k₂⁆ = 0 := by
  rw [rootStep_def, rootStep_def, smul_lie, lie_smul]
  simp only [sub_lie, lie_sub, lie_add, add_lie, lie_smul, smul_lie,
    lie_skewSingle, evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx,
    hjj, hjk, hkj, hkk, ↓reduceIte, smul_zero, sub_self, add_zero]

/-- Root-root commutator on the same unordered pair `{j, k}` when `(ε₂, η₂) ≠ (-ε₁, -η₁)`. -/
public theorem lie_rootStep_same_pair (n : ℕ) (ii inv2 : R)
    {j k : Fin n} (hjk : j ≠ k) (ε₁ η₁ ε₂ η₂ : ℤ)
    (hε₁ : ε₁ * ε₁ = 1) (hη₁ : η₁ * η₁ = 1) (hε₂ : ε₂ * ε₂ = 1) (hη₂ : η₂ * η₂ = 1)
    (hne : ¬ (ε₂ = -ε₁ ∧ η₂ = -η₁)) :
    ⁅rootStep n ii inv2 ε₁ η₁ j k, rootStep n ii inv2 ε₂ η₂ j k⁆ = 0 := by
  have hε₁R : (ε₁ : R) * (ε₁ : R) = 1 := int_sq_eq_one_cast hε₁
  have hη₁R : (η₁ : R) * (η₁ : R) = 1 := int_sq_eq_one_cast hη₁
  have hc1 : (inv2 * inv2) * ((ε₂ : R) - (ε₁ : R) +
      (ε₁ : R) * (η₁ : R) * (η₂ : R) - (η₁ : R) * (ε₂ : R) * (η₂ : R)) * ii = 0 := by
    rcases int_sq_cases hε₁ hε₂ with hε | hε <;> rcases int_sq_cases hη₁ hη₂ with hη | hη
    · exact absurd ⟨hε, hη⟩ hne
    · rw [hε, hη]
      push_cast
      calc
        inv2 * inv2 * (-ε₁ - ε₁ + ε₁ * η₁ * η₁ - η₁ * -ε₁ * η₁) * ii
          = inv2 * inv2 * (-2 * ε₁ + 2 * ε₁ * (η₁ * η₁)) * ii := by ring
        _ = 0 := by rw [hη₁R]; ring
    · rw [hε, hη]
      push_cast
      ring
    · rw [hε, hη]
      ring
  have hc2 : (inv2 * inv2) * ((η₂ : R) - (η₁ : R) +
      (ε₁ : R) * (η₁ : R) * (ε₂ : R) - (ε₁ : R) * (ε₂ : R) * (η₂ : R)) * ii = 0 := by
    rcases int_sq_cases hε₁ hε₂ with hε | hε <;> rcases int_sq_cases hη₁ hη₂ with hη | hη
    · exact absurd ⟨hε, hη⟩ hne
    · rw [hε, hη]
      push_cast
      ring
    · rw [hε, hη]
      push_cast
      calc
        inv2 * inv2 * (-η₁ - η₁ + ε₁ * η₁ * ε₁ - ε₁ * ε₁ * -η₁) * ii
          = inv2 * inv2 * (-2 * η₁ + 2 * (ε₁ * ε₁) * η₁) * ii := by ring
        _ = 0 := by rw [hε₁R]; ring
    · rw [hε, hη]
      ring
  rw [rootStep_def, rootStep_def, smul_lie, lie_smul]
  simp only [sub_lie, lie_sub, lie_add, add_lie, lie_smul, smul_lie,
    lie_skewSingle, evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx,
    hjk, hjk.symm, ↓reduceIte, skewSingle_self,
    skewSingle_swap (R := R) (evenIdx n j) (oddIdx n j),
    skewSingle_swap (R := R) (evenIdx n k) (oddIdx n k),
    smul_add, smul_sub, smul_zero, sub_zero, add_zero, zero_add,
    smul_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_mul, ← mul_assoc]
  calc
    _ = (-((inv2 * inv2) * ((ε₂ : R) - (ε₁ : R) +
          (ε₁ : R) * (η₁ : R) * (η₂ : R) - (η₁ : R) * (ε₂ : R) * (η₂ : R)) * ii)) •
          skewSingle (R := R) (evenIdx n j) (oddIdx n j) +
        (-((inv2 * inv2) * ((η₂ : R) - (η₁ : R) +
          (ε₁ : R) * (η₁ : R) * (ε₂ : R) - (ε₁ : R) * (ε₂ : R) * (η₂ : R)) * ii)) •
          skewSingle (evenIdx n k) (oddIdx n k) := by module
    _ = 0 := by simp [hc1, hc2]

/-- Root-root commutator along a shared right-left index `(a, b)` and `(b, c)` with `a, b, c`
pairwise distinct:
`⁅rootStep n ii inv2 ε₁ η₁ a b, rootStep n ii inv2 ε₂ η₂ b c⁆ =
  if η₁ = -ε₂ then rootStep n ii inv2 ε₁ η₂ a c else 0`. -/
public theorem lie_rootStep_overlap_right_left (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ε₁ η₁ ε₂ η₂ : ℤ) (hη₁ : η₁ * η₁ = 1) (hε₂ : ε₂ * ε₂ = 1) :
    ⁅rootStep n ii inv2 ε₁ η₁ a b, rootStep n ii inv2 ε₂ η₂ b c⁆ =
      if η₁ = -ε₂ then rootStep n ii inv2 ε₁ η₂ a c else 0 := by
  have hmaster :
      ⁅rootStep n ii inv2 ε₁ η₁ a b, rootStep n ii inv2 ε₂ η₂ b c⁆ =
        ((inv2 * inv2) * (1 - (η₁ : R) * (ε₂ : R))) •
          (skewSingle (evenIdx n a) (evenIdx n c) +
            (ε₁ : R) • ii • skewSingle (oddIdx n a) (evenIdx n c) +
            (η₂ : R) • ii • skewSingle (evenIdx n a) (oddIdx n c) -
            (ε₁ * η₂ : ℤ) • skewSingle (oddIdx n a) (oddIdx n c)) := by
    rw [rootStep_def, rootStep_def, smul_lie, lie_smul]
    simp only [sub_lie, lie_sub, lie_add, add_lie, lie_smul, smul_lie,
      lie_skewSingle, evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx,
      hab, hbc, hac, ↓reduceIte, smul_zero, sub_zero, add_zero, zero_add,
      smul_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_mul, smul_add, smul_sub, ← mul_assoc]
    have h1 : inv2 * inv2 * ↑ε₂ * ii * ↑η₁ * ii =
        -(inv2 * inv2 * ↑η₁ * ↑ε₂) := by
      calc
        inv2 * inv2 * ↑ε₂ * ii * ↑η₁ * ii
          = inv2 * inv2 * ↑η₁ * ↑ε₂ * (ii * ii) := by ring
        _ = -(inv2 * inv2 * ↑η₁ * ↑ε₂) := by rw [hii]; ring
    have h2 : inv2 * inv2 * ↑ε₂ * ii * ↑ε₁ * ↑η₁ =
        inv2 * inv2 * ↑η₁ * ↑ε₂ * ↑ε₁ * ii := by ring
    have h3 : inv2 * inv2 * ↑η₂ * ii * ↑ε₁ * ii =
        -(inv2 * inv2 * ↑ε₁ * ↑η₂) := by
      calc
        inv2 * inv2 * ↑η₂ * ii * ↑ε₁ * ii
          = inv2 * inv2 * ↑ε₁ * ↑η₂ * (ii * ii) := by ring
        _ = -(inv2 * inv2 * ↑ε₁ * ↑η₂) := by rw [hii]; ring
    have h4 : inv2 * inv2 * ↑ε₂ * ↑η₂ * ↑η₁ * ii =
        inv2 * inv2 * ↑η₁ * ↑ε₂ * ↑η₂ * ii := by ring
    have h5 : inv2 * inv2 * ↑ε₂ * ↑η₂ * ↑ε₁ * ↑η₁ =
        inv2 * inv2 * ↑η₁ * ↑ε₂ * ↑ε₁ * ↑η₂ := by ring
    rw [h1, h2, h3, h4, h5]
    module
  rw [hmaster]
  rcases int_sq_cases hε₂ hη₁ with h | h
  · rw [h]
    have hε₂R : (ε₂ : R) * (ε₂ : R) = 1 := int_sq_eq_one_cast hε₂
    have hc : (inv2 * inv2) * (1 - ((-ε₂ : ℤ) : R) * (ε₂ : R)) = inv2 := by
      calc
        (inv2 * inv2) * (1 - ((-ε₂ : ℤ) : R) * (ε₂ : R))
          = (inv2 * inv2) * (1 + (ε₂ : R) * (ε₂ : R)) := by push_cast; ring
        _ = (inv2 * inv2) * 2 := by rw [hε₂R]; ring
        _ = inv2 * (2 * inv2) := by ring
        _ = inv2 := by rw [hinv2, mul_one]
    rw [ite_eq_left rfl, hc, rootStep_def]
  · rw [h]
    have hne : ¬ (ε₂ = -ε₂) := by
      intro heq
      have h1 : ε₂ * ε₂ = -(ε₂ * ε₂) := by nth_rw 1 [heq]; ring
      rw [hε₂] at h1
      omega
    have hc : (inv2 * inv2) * (1 - (ε₂ : R) * (ε₂ : R)) = 0 := by
      rw [int_sq_eq_one_cast hε₂, sub_self, mul_zero]
    rw [ite_eq_right hne, hc, zero_smul]

/-- Root-root commutator along a shared left-left index `(a, b)` and `(a, c)` with `a, b, c`
pairwise distinct:
`⁅rootStep n ii inv2 ε₁ η₁ a b, rootStep n ii inv2 ε₂ η₂ a c⁆ =
  if ε₁ = -ε₂ then -rootStep n ii inv2 η₁ η₂ b c else 0`. -/
public theorem lie_rootStep_overlap_left_left (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ε₁ η₁ ε₂ η₂ : ℤ) (hε₁ : ε₁ * ε₁ = 1) (hε₂ : ε₂ * ε₂ = 1) :
    ⁅rootStep n ii inv2 ε₁ η₁ a b, rootStep n ii inv2 ε₂ η₂ a c⁆ =
      if ε₁ = -ε₂ then -rootStep n ii inv2 η₁ η₂ b c else 0 := by
  have hswap : rootStep n ii inv2 ε₁ η₁ a b = -rootStep n ii inv2 η₁ ε₁ b a := by
    rw [rootStep_swap]
  rw [hswap, neg_lie,
    lie_rootStep_overlap_right_left n ii inv2 hii hinv2 hab.symm hac hbc η₁ ε₁ ε₂ η₂ hε₁ hε₂]
  split_ifs <;> simp

/-- Root-root commutator along a shared right-right index `(a, c)` and `(b, c)` with `a, b, c`
pairwise distinct:
`⁅rootStep n ii inv2 ε₁ η₁ a c, rootStep n ii inv2 ε₂ η₂ b c⁆ =
  if η₁ = -η₂ then -rootStep n ii inv2 ε₁ ε₂ a b else 0`. -/
public theorem lie_rootStep_overlap_right_right (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ε₁ η₁ ε₂ η₂ : ℤ) (hη₁ : η₁ * η₁ = 1) (hη₂ : η₂ * η₂ = 1) :
    ⁅rootStep n ii inv2 ε₁ η₁ a c, rootStep n ii inv2 ε₂ η₂ b c⁆ =
      if η₁ = -η₂ then -rootStep n ii inv2 ε₁ ε₂ a b else 0 := by
  have hswap1 : rootStep n ii inv2 ε₁ η₁ a c = -rootStep n ii inv2 η₁ ε₁ c a := by
    rw [rootStep_swap]
  have hswap2 : rootStep n ii inv2 ε₂ η₂ b c = -rootStep n ii inv2 η₂ ε₂ c b := by
    rw [rootStep_swap]
  rw [hswap1, hswap2, neg_lie, lie_neg, neg_neg,
    lie_rootStep_overlap_left_left n ii inv2 hii hinv2 hac.symm hab hbc.symm η₁ ε₁ η₂ ε₂ hη₁ hη₂]

/-- Root-root commutator along a shared left-right index `(b, c)` and `(a, b)` with `a, b, c`
pairwise distinct:
`⁅rootStep n ii inv2 ε₁ η₁ b c, rootStep n ii inv2 ε₂ η₂ a b⁆ =
  if ε₁ = -η₂ then -rootStep n ii inv2 ε₂ η₁ a c else 0`. -/
public theorem lie_rootStep_overlap_left_right (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ε₁ η₁ ε₂ η₂ : ℤ) (hε₁ : ε₁ * ε₁ = 1) (hη₂ : η₂ * η₂ = 1) :
    ⁅rootStep n ii inv2 ε₁ η₁ b c, rootStep n ii inv2 ε₂ η₂ a b⁆ =
      if ε₁ = -η₂ then -rootStep n ii inv2 ε₂ η₁ a c else 0 := by
  rw [← lie_skew,
    lie_rootStep_overlap_right_left n ii inv2 hii hinv2 hab hbc hac ε₂ η₂ ε₁ η₁ hη₂ hε₁]
  by_cases h : ε₁ = -η₂
  · have h' : η₂ = -ε₁ := by omega
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : η₂ ≠ -ε₁ := by omega
    rw [ite_eq_right h, ite_eq_right h', neg_zero]

end RootRootBrackets

end LieAlgebra.EvenOrthogonal
