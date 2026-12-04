/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.EvenOrthogonalRoot
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Cartan–Weyl Basis and Rank of the Even Orthogonal Lie Algebra

This module constructs the explicit Cartan–Weyl basis `cartanWeylBasis` of the even orthogonal Lie
algebra `so (Fin (2 * n)) R` over an arbitrary commutative ring `R` equipped with `ii, inv2 : R`
satisfying `ii * ii = -1` and `2 * inv2 = 1`, proves the rank identity
`Module.finrank R (so (Fin (2 * n)) R) = n * (2 * n - 1)` for any nontrivial commutative ring
with `IsUnit (2 : R)` (bridging to `PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two`), and
provides the complex specialization `complexCartanWeylBasis` on `so (Fin (2 * n)) ℂ` (in particular
`dim_ℂ so(8, ℂ) = 28`).

## Main declarations

* `LieAlgebra.EvenOrthogonal.CartanWeylIdx`, `LieAlgebra.EvenOrthogonal.card_cartanWeylIdx`:
  Cartan–Weyl index type `Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Bool × Bool)` and its
  cardinality `n * (2 * n - 1)`.
* `LieAlgebra.EvenOrthogonal.cartanWeylVec`, `LieAlgebra.EvenOrthogonal.cartanWeylCoord`:
  Cartan–Weyl basis family and explicit biorthogonal coordinate functionals on `so (Fin (2 * n)) R`.
* `LieAlgebra.EvenOrthogonal.cartanWeylCoord_cartanWeylVec`,
  `LieAlgebra.EvenOrthogonal.linearIndependent_cartanWeylVec`,
  `LieAlgebra.EvenOrthogonal.sum_cartanWeylCoord_smul_cartanWeylVec`,
  `LieAlgebra.EvenOrthogonal.cartanWeylBasis`,
  `LieAlgebra.EvenOrthogonal.cartanWeylBasis_apply`,
  `LieAlgebra.EvenOrthogonal.cartanWeylBasis_repr_apply`: biorthogonality, linear independence,
  spanning, and `Module.Basis (CartanWeylIdx n) R (so (Fin (2 * n)) R)` over any commutative ring
  `R` with `ii * ii = -1` and `2 * inv2 = 1`.
* `LieAlgebra.EvenOrthogonal.finrank_so_even_eq`: rank identity
  `Module.finrank R (so (Fin (2 * n)) R) = n * (2 * n - 1)` for `[Nontrivial R]` and
  `IsUnit (2 : R)`.
* `LieAlgebra.EvenOrthogonal.complexCartanGen`, `LieAlgebra.EvenOrthogonal.complexRootStep`,
  `LieAlgebra.EvenOrthogonal.complexCartanWeylVec`,
  `LieAlgebra.EvenOrthogonal.complexCartanWeylBasis`: specialization to `ℂ` with `ii = Complex.I`
  and `inv2 = (2 : ℂ)⁻¹`, along with complex Cartan–Weyl Lie bracket corollaries and
  `LieAlgebra.EvenOrthogonal.finrank_so_eight`.
-/

@[expose] public section

namespace LieAlgebra.EvenOrthogonal

open Matrix LieAlgebra.Orthogonal PaperLib.LieAlgebra.Orthogonal

/-! ### Cartan–Weyl index type and cardinality -/

section CartanWeylIndex

/-- Index type for the Cartan–Weyl basis of `so (Fin (2 * n)) R`: `n` Cartan generators and
`4 * n.choose 2` root-step operators indexed by ordered pairs `j < k` and `Bool × Bool` signs. -/
abbrev CartanWeylIdx (n : ℕ) : Type :=
  Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Bool × Bool)

private def orderedPairSuccEquiv (n : ℕ) :
    {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n where
  toFun p :=
    if h : p.1.2.val = n then
      Sum.inr ⟨p.1.1.val, by have := p.2; omega⟩
    else
      Sum.inl ⟨(⟨p.1.1.val, by have := p.2; have := p.1.2.isLt; omega⟩,
        ⟨p.1.2.val, by have := p.1.2.isLt; omega⟩), by dsimp only; exact p.2⟩
  invFun
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), by exact p.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last n), by exact i.isLt⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    by_cases h : b.val = n
    · simp only [h, ↓reduceDIte]
      ext <;> simp [h]
    · simp only [h, ↓reduceDIte]
      ext <;> rfl
  right_inv
    | Sum.inl ⟨⟨a, b⟩, hab⟩ => by
      have hb : (b.castSucc : Fin (n + 1)).val ≠ n := by simp; omega
      simp only [hb, ↓reduceDIte]
      rfl
    | Sum.inr i => by
      have hb : (Fin.last n : Fin (n + 1)).val = n := rfl
      simp only [hb, ↓reduceDIte]
      rfl

/-- Cardinality of `CartanWeylIdx n`: `n * (2 * n - 1)`. -/
theorem card_cartanWeylIdx (n : ℕ) :
    Fintype.card (CartanWeylIdx n) = n * (2 * n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [CartanWeylIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_congr (orderedPairSuccEquiv n)] at ih ⊢
    rcases n with _ | m
    · norm_num
    · have hm : (m + 1) * (2 * (m + 1) - 1) = (m + 1) * (2 * m + 1) := by congr 1
      have hm1 : (m + 1 + 1) * (2 * (m + 1 + 1) - 1) = (m + 2) * (2 * m + 3) := by congr 1
      rw [hm] at ih
      rw [hm1]
      nlinarith

end CartanWeylIndex

/-! ### General Cartan–Weyl basis over commutative rings -/

section GeneralBasis

variable {R : Type*} [CommRing R]

/-- Cartan–Weyl generator family of `so (Fin (2 * n)) R` indexed by `CartanWeylIdx n`. -/
def cartanWeylVec (n : ℕ) (ii inv2 : R) : CartanWeylIdx n → so (Fin (2 * n)) R
  | Sum.inl i => cartanGen n ii i
  | Sum.inr (⟨(j, k), _⟩, b₁, b₂) =>
      rootStep n ii inv2 (if b₁ then 1 else -1) (if b₂ then 1 else -1) j k

/-- Evaluation of `cartanWeylVec` on a Cartan index `Sum.inl i`. -/
@[simp]
theorem cartanWeylVec_inl (n : ℕ) (ii inv2 : R) (i : Fin n) :
    cartanWeylVec n ii inv2 (Sum.inl i) = cartanGen n ii i :=
  rfl

/-- Evaluation of `cartanWeylVec` on a root-step index `Sum.inr (p, b₁, b₂)`. -/
@[simp]
theorem cartanWeylVec_inr (n : ℕ) (ii inv2 : R)
    (p : {p : Fin n × Fin n // p.1 < p.2}) (b₁ b₂ : Bool) :
    cartanWeylVec n ii inv2 (Sum.inr (p, b₁, b₂)) =
      rootStep n ii inv2 (if b₁ then 1 else -1) (if b₂ then 1 else -1) p.1.1 p.1.2 :=
  rfl

/-- Biorthogonal coordinate functional for `cartanWeylVec n ii inv2` on `so (Fin (2 * n)) R`. -/
def cartanWeylCoord (n : ℕ) (ii inv2 : R) (X : so (Fin (2 * n)) R) : CartanWeylIdx n → R
  | Sum.inl i =>
      -ii * (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n i) (evenIdx n i)
  | Sum.inr (⟨(j, k), _⟩, b₁, b₂) =>
      -inv2 * (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (evenIdx n k) (evenIdx n j) +
        inv2 * (if b₁ then (1 : R) else -1) * ii *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (evenIdx n k) (oddIdx n j) +
        inv2 * (if b₂ then (1 : R) else -1) * ii *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n k) (evenIdx n j) +
        inv2 * (if b₁ then (1 : R) else -1) * (if b₂ then (1 : R) else -1) *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n k) (oddIdx n j)

/-- Evaluation of `cartanWeylCoord` on a Cartan index `Sum.inl i`. -/
@[simp]
theorem cartanWeylCoord_inl (n : ℕ) (ii inv2 : R) (X : so (Fin (2 * n)) R) (i : Fin n) :
    cartanWeylCoord n ii inv2 X (Sum.inl i) =
      -ii * (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n i) (evenIdx n i) :=
  rfl

/-- Evaluation of `cartanWeylCoord` on a root-step index `Sum.inr (p, b₁, b₂)`. -/
@[simp]
theorem cartanWeylCoord_inr (n : ℕ) (ii inv2 : R) (X : so (Fin (2 * n)) R)
    (p : {p : Fin n × Fin n // p.1 < p.2}) (b₁ b₂ : Bool) :
    cartanWeylCoord n ii inv2 X (Sum.inr (p, b₁, b₂)) =
      -inv2 * (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (evenIdx n p.1.2) (evenIdx n p.1.1) +
        inv2 * (if b₁ then (1 : R) else -1) * ii *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (evenIdx n p.1.2) (oddIdx n p.1.1) +
        inv2 * (if b₂ then (1 : R) else -1) * ii *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n p.1.2) (evenIdx n p.1.1) +
        inv2 * (if b₁ then (1 : R) else -1) * (if b₂ then (1 : R) else -1) *
          (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (oddIdx n p.1.2) (oddIdx n p.1.1) :=
  rfl

private lemma so_apply_swap {m : ℕ} (X : so (Fin m) R) (a b : Fin m) :
    (X : Matrix (Fin m) (Fin m) R) b a = -(X : Matrix (Fin m) (Fin m) R) a b := by
  have hT : (X : Matrix (Fin m) (Fin m) R)ᵀ = -(X : Matrix (Fin m) (Fin m) R) :=
    (mem_so (Fin m) R _).mp X.2
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hT a) b

private lemma cartanWeylCoord_add (n : ℕ) (ii inv2 : R) (X Y : so (Fin (2 * n)) R)
    (idx : CartanWeylIdx n) :
    cartanWeylCoord n ii inv2 (X + Y) idx =
      cartanWeylCoord n ii inv2 X idx + cartanWeylCoord n ii inv2 Y idx := by
  rcases idx with i | ⟨⟨j, k⟩, b₁, b₂⟩
  · simp [mul_add]
  · simp only [cartanWeylCoord_inr, AddMemClass.coe_add, Matrix.add_apply]
    ring

private lemma cartanWeylCoord_smul (n : ℕ) (ii inv2 c : R) (X : so (Fin (2 * n)) R)
    (idx : CartanWeylIdx n) :
    cartanWeylCoord n ii inv2 (c • X) idx = c * cartanWeylCoord n ii inv2 X idx := by
  rcases idx with i | ⟨⟨j, k⟩, b₁, b₂⟩
  · simp only [cartanWeylCoord_inl, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [cartanWeylCoord_inr, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma cartanWeylCoord_zero (n : ℕ) (ii inv2 : R) (idx : CartanWeylIdx n) :
    cartanWeylCoord n ii inv2 (0 : so (Fin (2 * n)) R) idx = 0 := by
  rcases idx with i | ⟨⟨j, k⟩, b₁, b₂⟩ <;> simp

private lemma coe_sum_so {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → so (Fin m) R) :
    ((∑ x ∈ s, f x : so (Fin m) R) : Matrix (Fin m) (Fin m) R) =
      ∑ x ∈ s, (f x : Matrix (Fin m) (Fin m) R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMemClass.coe_add, ih]

private lemma isUnit_two_of_mul_eq_one {inv2 : R} (hinv2 : 2 * inv2 = 1) :
    IsUnit (2 : R) :=
  ⟨⟨2, inv2, hinv2, mul_comm 2 inv2 ▸ hinv2⟩, rfl⟩

/-- Biorthogonality of `cartanWeylCoord` and `cartanWeylVec`:
`cartanWeylCoord n ii inv2 (cartanWeylVec n ii inv2 idx) idx' = if idx = idx' then 1 else 0`. -/
theorem cartanWeylCoord_cartanWeylVec (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1) (idx idx' : CartanWeylIdx n) :
    cartanWeylCoord n ii inv2 (cartanWeylVec n ii inv2 idx) idx' =
      if idx = idx' then 1 else 0 := by
  have h4 : (4 : R) * (inv2 * inv2) = 1 := by
    calc
      (4 : R) * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by ring
      _ = 1 := by rw [hinv2, mul_one]
  rcases idx with i | ⟨⟨⟨j, k⟩, hjk⟩, b₁, b₂⟩ <;>
    rcases idx' with i' | ⟨⟨⟨j', k'⟩, hj'k'⟩, b₁', b₂'⟩
  · simp only [cartanWeylVec_inl, cartanWeylCoord_inl, cartanGen_apply]
    by_cases h : i = i'
    · subst h
      rw [ite_eq_left (And.intro rfl rfl),
        ite_eq_right (fun h' ↦ oddIdx_ne_evenIdx i i h'.1),
        ite_eq_left (rfl : (Sum.inl i : CartanWeylIdx n) = Sum.inl i)]
      linear_combination -hii
    · simp [h, Ne.symm h]
  · simp only [cartanWeylVec_inl, cartanWeylCoord_inr, cartanGen_apply, reduceCtorEq, ↓reduceIte]
    have hk'j' : ¬ (k' = i ∧ j' = i) := fun ⟨h1, h2⟩ ↦ ne_of_lt hj'k' (h2.trans h1.symm)
    simp [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hk'j']
  · simp only [cartanWeylVec_inr, cartanWeylCoord_inl, rootStep_apply, reduceCtorEq, ↓reduceIte]
    have hjk1 : ¬ (i' = j ∧ i' = k) := fun ⟨h1, h2⟩ ↦ ne_of_lt hjk (h1.symm.trans h2)
    have hjk2 : ¬ (i' = k ∧ i' = j) := fun ⟨h1, h2⟩ ↦ ne_of_lt hjk (h2.symm.trans h1)
    simp [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hjk1, hjk2]
  · simp only [cartanWeylVec_inr, cartanWeylCoord_inr, rootStep_apply]
    by_cases hp : j = j' ∧ k = k'
    · rcases hp with ⟨rfl, rfl⟩
      have hne : k ≠ j := ne_of_gt hjk
      simp only [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hne,
        and_false, false_and, ↓reduceIte, zero_add, sub_self,
        Sum.inr.injEq, Prod.mk.injEq, true_and]
      cases b₁ <;> cases b₂ <;> cases b₁' <;> cases b₂' <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          and_self, and_false, false_and, Int.cast_one, Int.cast_neg] <;>
        first
        | ring1
        | linear_combination -(2 * inv2 * inv2) * hii + h4
        | linear_combination (2 * inv2 * inv2) * hii
    · have hp_ne : (⟨(j, k), hjk⟩ : {p : Fin n × Fin n // p.1 < p.2}) ≠ ⟨(j', k'), hj'k'⟩ :=
        fun h ↦ hp (Prod.ext_iff.mp (Subtype.mk.inj h))
      have heq_if : (Sum.inr (⟨(j, k), hjk⟩, b₁, b₂) : CartanWeylIdx n) =
          Sum.inr (⟨(j', k'), hj'k'⟩, b₁', b₂') ↔ False := by
        simp [hp_ne]
      simp only [heq_if, ↓reduceIte]
      have h1 : ¬ (k' = k ∧ j' = j) := fun ⟨h1, h2⟩ ↦ hp ⟨h2.symm, h1.symm⟩
      have h2 : ¬ (k' = j ∧ j' = k) := fun ⟨h1, h2⟩ ↦ by
        subst h1; subst h2
        exact lt_irrefl _ (lt_trans hjk hj'k')
      simp [evenIdx_inj, oddIdx_inj, evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, h1, h2]

/-- Linear independence of `cartanWeylVec n ii inv2` in `so (Fin (2 * n)) R`. -/
theorem linearIndependent_cartanWeylVec (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1) :
    LinearIndependent R (cartanWeylVec n ii inv2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hcoord : cartanWeylCoord n ii inv2 (∑ x, c x • cartanWeylVec n ii inv2 x) idx = 0 := by
    rw [hc, cartanWeylCoord_zero]
  have hsum : ∀ (s : Finset (CartanWeylIdx n)),
      cartanWeylCoord n ii inv2 (∑ x ∈ s, c x • cartanWeylVec n ii inv2 x) idx =
        ∑ x ∈ s, c x * cartanWeylCoord n ii inv2 (cartanWeylVec n ii inv2 x) idx := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [cartanWeylCoord_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, cartanWeylCoord_add,
        cartanWeylCoord_smul, ih]
  rw [hsum Finset.univ, Finset.sum_congr rfl (fun x _ ↦ by
    rw [cartanWeylCoord_cartanWeylVec n ii inv2 hii hinv2])] at hcoord
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hcoord
  exact hcoord

private lemma sum_cartan_block (n : ℕ) (ii inv2 : R) (hii : ii * ii = -1)
    (hinv2 : 2 * inv2 = 1) (X : so (Fin (2 * n)) R) (i j : Fin n) (br bc : Bool) :
    (∑ x : Fin n, cartanWeylCoord n ii inv2 X (Sum.inl x) *
        (cartanWeylVec n ii inv2 (Sum.inl x) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
          (if br then oddIdx n i else evenIdx n i)
          (if bc then oddIdx n j else evenIdx n j)) =
      if i = j then
        (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
          (if br then oddIdx n i else evenIdx n i)
          (if bc then oddIdx n j else evenIdx n j)
      else 0 := by
  have h2 : IsUnit (2 : R) := isUnit_two_of_mul_eq_one hinv2
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · cases br <;> cases bc
      · simp [diag_eq_zero_of_mem_so h2 X.2]
      · simp only [Bool.false_eq_true, ↓reduceIte, cartanWeylCoord_inl, cartanWeylVec_inl,
          cartanGen_apply, evenIdx_ne_oddIdx, false_and, and_self,
          zero_sub, mul_neg, mul_one]
        rw [so_apply_swap X (evenIdx n i) (oddIdx n i)]
        linear_combination -(X.val (evenIdx n i) (oddIdx n i)) * hii
      · simp only [Bool.false_eq_true, ↓reduceIte, cartanWeylCoord_inl, cartanWeylVec_inl,
          cartanGen_apply, oddIdx_ne_evenIdx, false_and, and_self,
          sub_zero, mul_one]
        linear_combination -(X.val (oddIdx n i) (evenIdx n i)) * hii
      · simp [diag_eq_zero_of_mem_so h2 X.2]
    · intro x _ hxi
      cases br <;> cases bc <;>
        simp [cartanWeylVec_inl, cartanGen_apply, hxi.symm]
    · simp
  · rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro x _
    have hix : ¬ (i = x ∧ j = x) := fun ⟨h1, h2'⟩ ↦ hij (h1.trans h2'.symm)
    cases br <;> cases bc <;>
      simp [cartanWeylVec_inl, cartanGen_apply, hix]

private lemma sum_root_block_lt (n : ℕ) (ii inv2 : R) (hii : ii * ii = -1)
    (hinv2 : 2 * inv2 = 1) (X : so (Fin (2 * n)) R) {i j : Fin n} (hij : i < j)
    (br bc : Bool) :
    (∑ x : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool,
        cartanWeylCoord n ii inv2 X (Sum.inr x) *
          (cartanWeylVec n ii inv2 (Sum.inr x) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
            (if br then oddIdx n i else evenIdx n i)
            (if bc then oddIdx n j else evenIdx n j)) =
      (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
        (if br then oddIdx n i else evenIdx n i)
        (if bc then oddIdx n j else evenIdx n j) := by
  have h4 : (4 : R) * (inv2 * inv2) = 1 := by
    calc
      (4 : R) * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by ring
      _ = 1 := by rw [hinv2, mul_one]
  let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i, j), hij⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p₀]
  · dsimp only [p₀]
    cases br <;> cases bc
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, evenIdx_ne_oddIdx,
        hij.ne, hij.ne.symm, and_self, and_false, false_and,
        sub_zero, add_zero, sub_self, mul_one, mul_zero]
      rw [so_apply_swap X (evenIdx n i) (evenIdx n j)]
      linear_combination (X.val (evenIdx n i) (evenIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, oddIdx_inj,
        evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hij.ne, hij.ne.symm, and_self,
        and_false, false_and, sub_zero, add_zero, zero_add, sub_self, mul_one, mul_zero]
      rw [so_apply_swap X (evenIdx n i) (oddIdx n j)]
      linear_combination -(4 * inv2 * inv2 * X.val (evenIdx n i) (oddIdx n j)) * hii +
        (X.val (evenIdx n i) (oddIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, oddIdx_inj,
        evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hij.ne, hij.ne.symm, and_self,
        and_false, false_and, sub_zero, add_zero, zero_add, sub_self, mul_one, mul_zero]
      rw [so_apply_swap X (oddIdx n i) (evenIdx n j)]
      linear_combination -(4 * inv2 * inv2 * X.val (oddIdx n i) (evenIdx n j)) * hii +
        (X.val (oddIdx n i) (evenIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, oddIdx_inj,
        oddIdx_ne_evenIdx, hij.ne, hij.ne.symm, and_self, and_false, false_and,
        sub_zero, add_zero, sub_self, mul_one, mul_zero]
      rw [so_apply_swap X (oddIdx n i) (oddIdx n j)]
      linear_combination (X.val (oddIdx n i) (oddIdx n j)) * h4
  · intro p _ hp
    refine Finset.sum_eq_zero (fun q _ ↦ ?_)
    rcases p with ⟨⟨a, b⟩, hab⟩
    rcases q with ⟨b₁, b₂⟩
    have h1 : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦
      hp (Subtype.ext (Prod.ext h1.symm h2.symm))
    have h2 : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ ↦ by
      subst h1; subst h2
      exact lt_irrefl _ (lt_trans hij hab)
    simp only [cartanWeylVec_inr, rootStep_apply]
    cases br <;> cases bc <;> simp [h1, h2]
  · simp

private lemma sum_root_block_gt (n : ℕ) (ii inv2 : R) (hii : ii * ii = -1)
    (hinv2 : 2 * inv2 = 1) (X : so (Fin (2 * n)) R) {i j : Fin n} (hji : j < i)
    (br bc : Bool) :
    (∑ x : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool,
        cartanWeylCoord n ii inv2 X (Sum.inr x) *
          (cartanWeylVec n ii inv2 (Sum.inr x) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
            (if br then oddIdx n i else evenIdx n i)
            (if bc then oddIdx n j else evenIdx n j)) =
      (X : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
        (if br then oddIdx n i else evenIdx n i)
        (if bc then oddIdx n j else evenIdx n j) := by
  have h4 : (4 : R) * (inv2 * inv2) = 1 := by
    calc
      (4 : R) * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by ring
      _ = 1 := by rw [hinv2, mul_one]
  let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, i), hji⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p₀]
  · dsimp only [p₀]
    cases br <;> cases bc
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, evenIdx_ne_oddIdx,
        hji.ne, hji.ne.symm, and_self, and_false, false_and,
        zero_sub, add_zero, sub_self, mul_neg, mul_one, mul_zero]
      linear_combination (X.val (evenIdx n i) (evenIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, oddIdx_inj,
        evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hji.ne, hji.ne.symm, and_self,
        and_false, false_and, zero_sub, add_zero, zero_add, sub_self, mul_neg, mul_one, mul_zero]
      linear_combination -(4 * inv2 * inv2 * X.val (evenIdx n i) (oddIdx n j)) * hii +
        (X.val (evenIdx n i) (oddIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, evenIdx_inj, oddIdx_inj,
        evenIdx_ne_oddIdx, oddIdx_ne_evenIdx, hji.ne, hji.ne.symm, and_self,
        and_false, false_and, zero_sub, add_zero, zero_add, sub_self, mul_neg, mul_one, mul_zero]
      linear_combination -(4 * inv2 * inv2 * X.val (oddIdx n i) (evenIdx n j)) * hii +
        (X.val (oddIdx n i) (evenIdx n j)) * h4
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        cartanWeylCoord_inr, cartanWeylVec_inr, rootStep_apply, oddIdx_inj,
        oddIdx_ne_evenIdx, hji.ne, hji.ne.symm, and_self, and_false, false_and,
        zero_sub, add_zero, sub_self, mul_neg, mul_one, mul_zero]
      linear_combination (X.val (oddIdx n i) (oddIdx n j)) * h4
  · intro p _ hp
    refine Finset.sum_eq_zero (fun q _ ↦ ?_)
    rcases p with ⟨⟨a, b⟩, hab⟩
    rcases q with ⟨b₁, b₂⟩
    have h1 : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ ↦
      hp (Subtype.ext (Prod.ext h2.symm h1.symm))
    have h2 : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ by
      subst h1; subst h2
      exact lt_irrefl _ (lt_trans hji hab)
    simp only [cartanWeylVec_inr, rootStep_apply]
    cases br <;> cases bc <;> simp [h1, h2]
  · simp

/-- Explicit expansion of any element `X : so (Fin (2 * n)) R` in the Cartan–Weyl family. -/
theorem sum_cartanWeylCoord_smul_cartanWeylVec (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1) (X : so (Fin (2 * n)) R) :
    (∑ idx : CartanWeylIdx n,
      cartanWeylCoord n ii inv2 X idx • cartanWeylVec n ii inv2 idx) = X := by
  apply Subtype.ext
  ext r c
  rcases exists_evenIdx_or_oddIdx n r with ⟨i, br, rfl⟩
  rcases exists_evenIdx_or_oddIdx n c with ⟨j, bc, rfl⟩
  rw [Fintype.sum_sum_type, AddMemClass.coe_add, Matrix.add_apply, coe_sum_so, coe_sum_so]
  simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  rw [sum_cartan_block n ii inv2 hii hinv2 X i j br bc]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hoff :
        (∑ x : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool,
            cartanWeylCoord n ii inv2 X (Sum.inr x) *
              (cartanWeylVec n ii inv2 (Sum.inr x) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
                (if br then oddIdx n i else evenIdx n i)
                (if bc then oddIdx n i else evenIdx n i)) = 0 := by
      refine Finset.sum_eq_zero (fun x _ ↦ ?_)
      rcases x with ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩
      have hab_ne : a ≠ b := ne_of_lt hab
      have hia : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab_ne (h1.symm.trans h2)
      have hba : ¬ (i = b ∧ i = a) := fun ⟨h1, h2⟩ ↦ hab_ne (h2.symm.trans h1)
      simp only [cartanWeylVec_inr, rootStep_apply]
      cases br <;> cases bc <;> simp [hia, hba]
    rw [hoff, add_zero]
  · rw [ite_eq_right hij, zero_add]
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · exact sum_root_block_lt n ii inv2 hii hinv2 X hij_lt br bc
    · exact sum_root_block_gt n ii inv2 hii hinv2 X hji_lt br bc

/-- Explicit Cartan–Weyl `R`-basis of `so (Fin (2 * n)) R` for any commutative ring `R` with
elements `ii, inv2 : R` satisfying `ii * ii = -1` and `2 * inv2 = 1`. -/
noncomputable def cartanWeylBasis (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1) :
    Module.Basis (CartanWeylIdx n) R (so (Fin (2 * n)) R) :=
  Module.Basis.mk (linearIndependent_cartanWeylVec n ii inv2 hii hinv2) (fun X _ ↦ by
    rw [← sum_cartanWeylCoord_smul_cartanWeylVec n ii inv2 hii hinv2 X]
    exact Submodule.sum_mem _ (fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)))

/-- Evaluation of `cartanWeylBasis` at an index `idx : CartanWeylIdx n`. -/
@[simp]
theorem cartanWeylBasis_apply (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1) (idx : CartanWeylIdx n) :
    cartanWeylBasis n ii inv2 hii hinv2 idx = cartanWeylVec n ii inv2 idx :=
  Module.Basis.mk_apply _ _ idx

/-- Coordinate of `X : so (Fin (2 * n)) R` with respect to `cartanWeylBasis`. -/
@[simp]
theorem cartanWeylBasis_repr_apply (n : ℕ) (ii inv2 : R)
    (hii : ii * ii = -1) (hinv2 : 2 * inv2 = 1)
    (X : so (Fin (2 * n)) R) (idx : CartanWeylIdx n) :
    (cartanWeylBasis n ii inv2 hii hinv2).repr X idx = cartanWeylCoord n ii inv2 X idx := by
  have h : (cartanWeylBasis n ii inv2 hii hinv2).repr X =
      (cartanWeylBasis n ii inv2 hii hinv2).repr
        (∑ x, cartanWeylCoord n ii inv2 X x • cartanWeylVec n ii inv2 x) := by
    rw [sum_cartanWeylCoord_smul_cartanWeylVec n ii inv2 hii hinv2]
  have heval : ∀ (s : Finset (CartanWeylIdx n))
      (g : CartanWeylIdx n → (CartanWeylIdx n →₀ R)),
      (∑ x ∈ s, g x) idx = ∑ x ∈ s, g x idx := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [h, map_sum, heval]
  simp only [map_smul, ← cartanWeylBasis_apply n ii inv2 hii hinv2, Module.Basis.repr_self,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Rank of `so (Fin (2 * n)) R` over any nontrivial commutative ring `R` with `IsUnit (2 : R)`:
`Module.finrank R (so (Fin (2 * n)) R) = n * (2 * n - 1)`. -/
theorem finrank_so_even_eq [Nontrivial R] (h2 : IsUnit (2 : R)) (n : ℕ) :
    Module.finrank R (so (Fin (2 * n)) R) = n * (2 * n - 1) := by
  rw [finrank_so_of_isUnit_two (R := R) (n := Fin (2 * n)) h2, Fintype.card_fin,
    Nat.choose_two_right]
  have hmul : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

end GeneralBasis

/-! ### Complex specializations on `so (Fin (2 * n)) ℂ` -/

section ComplexSpecialization

/-- Complex Cartan generator `H_i` in `so (Fin (2 * n)) ℂ`. -/
noncomputable def complexCartanGen (n : ℕ) (i : Fin n) : so (Fin (2 * n)) ℂ :=
  cartanGen n Complex.I i

/-- Definitional formula for `complexCartanGen`. -/
theorem complexCartanGen_def (n : ℕ) (i : Fin n) :
    complexCartanGen n i = cartanGen n Complex.I i :=
  rfl

/-- Matrix entry evaluation of `complexCartanGen`. -/
@[simp, grind =]
theorem complexCartanGen_apply (n : ℕ) (i : Fin n) (r c : Fin (2 * n)) :
    (complexCartanGen n i : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) r c =
      Complex.I * ((if r = oddIdx n i ∧ c = evenIdx n i then 1 else 0) -
        (if r = evenIdx n i ∧ c = oddIdx n i then 1 else 0)) :=
  cartanGen_apply n Complex.I i r c

/-- Complex root-step operator `X_{j,k}^{ε,η}` in `so (Fin (2 * n)) ℂ`. -/
noncomputable def complexRootStep (n : ℕ) (ε η : ℤ) (j k : Fin n) : so (Fin (2 * n)) ℂ :=
  rootStep n Complex.I (2 : ℂ)⁻¹ ε η j k

/-- Definitional formula for `complexRootStep`. -/
theorem complexRootStep_def (n : ℕ) (ε η : ℤ) (j k : Fin n) :
    complexRootStep n ε η j k = rootStep n Complex.I (2 : ℂ)⁻¹ ε η j k :=
  rfl

/-- Complex Cartan–Weyl generator family of `so (Fin (2 * n)) ℂ`. -/
noncomputable def complexCartanWeylVec (n : ℕ) : CartanWeylIdx n → so (Fin (2 * n)) ℂ :=
  cartanWeylVec n Complex.I (2 : ℂ)⁻¹

/-- Definitional formula for `complexCartanWeylVec`. -/
theorem complexCartanWeylVec_def (n : ℕ) :
    complexCartanWeylVec n = cartanWeylVec n Complex.I (2 : ℂ)⁻¹ :=
  rfl

/-- Evaluation of `complexCartanWeylVec` on a Cartan index `Sum.inl i`. -/
@[simp]
theorem complexCartanWeylVec_inl (n : ℕ) (i : Fin n) :
    complexCartanWeylVec n (Sum.inl i) = complexCartanGen n i :=
  rfl

/-- Evaluation of `complexCartanWeylVec` on a root-step index `Sum.inr (p, b₁, b₂)`. -/
@[simp]
theorem complexCartanWeylVec_inr (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) (b₁ b₂ : Bool) :
    complexCartanWeylVec n (Sum.inr (p, b₁, b₂)) =
      complexRootStep n (if b₁ then 1 else -1) (if b₂ then 1 else -1) p.1.1 p.1.2 :=
  rfl

/-- Explicit Cartan–Weyl `ℂ`-basis of `so (Fin (2 * n)) ℂ`. -/
noncomputable def complexCartanWeylBasis (n : ℕ) :
    Module.Basis (CartanWeylIdx n) ℂ (so (Fin (2 * n)) ℂ) :=
  cartanWeylBasis n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num)

/-- Evaluation of `complexCartanWeylBasis n` at `idx : CartanWeylIdx n`. -/
@[simp]
theorem complexCartanWeylBasis_apply (n : ℕ) (idx : CartanWeylIdx n) :
    complexCartanWeylBasis n idx = complexCartanWeylVec n idx :=
  cartanWeylBasis_apply n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num) idx

/-- Coordinate of `X : so (Fin (2 * n)) ℂ` with respect to `complexCartanWeylBasis n`. -/
@[simp]
theorem complexCartanWeylBasis_repr_apply (n : ℕ) (X : so (Fin (2 * n)) ℂ)
    (idx : CartanWeylIdx n) :
    (complexCartanWeylBasis n).repr X idx = cartanWeylCoord n Complex.I (2 : ℂ)⁻¹ X idx :=
  cartanWeylBasis_repr_apply n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num) X idx

/-- Complex Cartan generators commute pairwise in `so (Fin (2 * n)) ℂ`. -/
@[simp]
theorem lie_complexCartanGen_comm (n : ℕ) (i j : Fin n) :
    ⁅complexCartanGen n i, complexCartanGen n j⁆ = 0 :=
  lie_cartanGen_comm n Complex.I i j

/-- Exact Cartan-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexCartanGen_complexRootStep (n : ℕ) (i j k : Fin n) (hjk : j ≠ k)
    (ε η : ℤ) (hε : ε * ε = 1) (hη : η * η = 1) :
    ⁅complexCartanGen n i, complexRootStep n ε η j k⁆ =
      ((if i = j then (ε : ℂ) else 0) + (if i = k then (η : ℂ) else 0)) •
        complexRootStep n ε η j k :=
  lie_cartanGen_rootStep n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I i j k hjk ε η hε hη

/-- Opposite-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_neg (n : ℕ) {j k : Fin n} (hjk : j ≠ k) (ε η : ℤ)
    (hε : ε * ε = 1) (hη : η * η = 1) :
    ⁅complexRootStep n (-ε) (-η) j k, complexRootStep n ε η j k⁆ =
      (ε : ℂ) • complexCartanGen n j + (η : ℂ) • complexCartanGen n k :=
  lie_rootStep_neg n Complex.I (2 : ℂ)⁻¹ (by norm_num) hjk ε η hε hη

/-- Disjoint root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_disjoint (n : ℕ) {j₁ k₁ j₂ k₂ : Fin n}
    (hjj : j₁ ≠ j₂) (hjk : j₁ ≠ k₂) (hkj : k₁ ≠ j₂) (hkk : k₁ ≠ k₂)
    (ε₁ η₁ ε₂ η₂ : ℤ) :
    ⁅complexRootStep n ε₁ η₁ j₁ k₁, complexRootStep n ε₂ η₂ j₂ k₂⁆ = 0 :=
  lie_rootStep_disjoint n Complex.I (2 : ℂ)⁻¹ hjj hjk hkj hkk ε₁ η₁ ε₂ η₂

/-- Same-pair non-opposite root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_same_pair (n : ℕ) {j k : Fin n} (hjk : j ≠ k)
    (ε₁ η₁ ε₂ η₂ : ℤ) (hε₁ : ε₁ * ε₁ = 1) (hη₁ : η₁ * η₁ = 1)
    (hε₂ : ε₂ * ε₂ = 1) (hη₂ : η₂ * η₂ = 1) (hne : ¬ (ε₂ = -ε₁ ∧ η₂ = -η₁)) :
    ⁅complexRootStep n ε₁ η₁ j k, complexRootStep n ε₂ η₂ j k⁆ = 0 :=
  lie_rootStep_same_pair n Complex.I (2 : ℂ)⁻¹ hjk ε₁ η₁ ε₂ η₂ hε₁ hη₁ hε₂ hη₂ hne

/-- Right-left overlap root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_overlap_right_left (n : ℕ) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ε₁ η₁ ε₂ η₂ : ℤ)
    (hη₁ : η₁ * η₁ = 1) (hε₂ : ε₂ * ε₂ = 1) :
    ⁅complexRootStep n ε₁ η₁ a b, complexRootStep n ε₂ η₂ b c⁆ =
      if η₁ = -ε₂ then complexRootStep n ε₁ η₂ a c else 0 :=
  lie_rootStep_overlap_right_left n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num)
    hab hbc hac ε₁ η₁ ε₂ η₂ hη₁ hε₂

/-- Left-left overlap root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_overlap_left_left (n : ℕ) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ε₁ η₁ ε₂ η₂ : ℤ)
    (hε₁ : ε₁ * ε₁ = 1) (hε₂ : ε₂ * ε₂ = 1) :
    ⁅complexRootStep n ε₁ η₁ a b, complexRootStep n ε₂ η₂ a c⁆ =
      if ε₁ = -ε₂ then -complexRootStep n η₁ η₂ b c else 0 :=
  lie_rootStep_overlap_left_left n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num)
    hab hbc hac ε₁ η₁ ε₂ η₂ hε₁ hε₂

/-- Right-right overlap root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_overlap_right_right (n : ℕ) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ε₁ η₁ ε₂ η₂ : ℤ)
    (hη₁ : η₁ * η₁ = 1) (hη₂ : η₂ * η₂ = 1) :
    ⁅complexRootStep n ε₁ η₁ a c, complexRootStep n ε₂ η₂ b c⁆ =
      if η₁ = -η₂ then -complexRootStep n ε₁ ε₂ a b else 0 :=
  lie_rootStep_overlap_right_right n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num)
    hab hbc hac ε₁ η₁ ε₂ η₂ hη₁ hη₂

/-- Left-right overlap root-root commutator in `so (Fin (2 * n)) ℂ`. -/
theorem lie_complexRootStep_overlap_left_right (n : ℕ) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ε₁ η₁ ε₂ η₂ : ℤ)
    (hε₁ : ε₁ * ε₁ = 1) (hη₂ : η₂ * η₂ = 1) :
    ⁅complexRootStep n ε₁ η₁ b c, complexRootStep n ε₂ η₂ a b⁆ =
      if ε₁ = -η₂ then -complexRootStep n ε₂ η₁ a c else 0 :=
  lie_rootStep_overlap_left_right n Complex.I (2 : ℂ)⁻¹ Complex.I_mul_I (by norm_num)
    hab hbc hac ε₁ η₁ ε₂ η₂ hε₁ hη₂

/-- Complex dimension of `so (Fin 8) ℂ` is `28`. -/
theorem finrank_so_eight :
    Module.finrank ℂ (so (Fin 8) ℂ) = 28 := by
  simpa using finrank_so_even_eq (R := ℂ) (by norm_num) 4

end ComplexSpecialization

end LieAlgebra.EvenOrthogonal
