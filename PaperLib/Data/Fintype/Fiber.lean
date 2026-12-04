module

public import TauCeti.Data.Fintype.Fiber

import Mathlib.Algebra.Order.Chebyshev

/-!
# Structural Calculus, Collision Counts, and Pigeonhole Bounds for Occurrence Counts

This file extends `Function.occCount` from `TauCeti.Data.Fintype.Fiber` with zero and full-card
characterizations, functoriality under domain and codomain equivalences, product and coproduct
identities, bilinear and diagonal collision-counting identities with Cauchy-Schwarz lower bounds,
and decidability-free pigeonhole principles over `Finite` types.

## Main declarations

* `Function.occCount_eq_zero_iff`: a finite fiber has occurrence count zero iff no element maps to
  the target value.
* `Function.occCount_le_card`: every occurrence count on a finite domain is at most `Nat.card X`.
* `Function.occCount_eq_card_iff`: an occurrence count on a finite domain equals `Nat.card X` iff
  the map is constant with that value.
* `Function.occCount_comp_equiv`: precomposing with an equivalence preserves occurrence counts.
* `Function.occCount_equiv_comp`: postcomposing with an equivalence preserves occurrence counts.
* `Function.occCount_prodMap`: occurrence counts of `Prod.map` factor as products.
* `Function.occCount_sumElim`: occurrence counts of `Sum.elim` on finite fibers add.
* `Function.sum_occCount_univ`: summing occurrence counts over a `Fintype` codomain recovers
  `Nat.card X`.
* `Function.card_eq_sum_occCount_sq`: the number of coincidences `f p.1 = g p.2` equals the
  inner product of occurrence counts.
* `Function.card_self_eq_sum_occCount_sq`: the number of self-collisions `f p.1 = f p.2` equals the
  sum of squared occurrence counts.
* `Function.sq_card_le_card_mul_sum_occCount_sq`: Cauchy-Schwarz lower bound on the sum of squared
  occurrence counts over a finite set covering the range.
* `Function.sq_card_le_card_mul_card_eq`: decidability-free Cauchy-Schwarz lower bound on the
  collision cardinality `Nat.card {p : X × X // f p.1 = f p.2}`.
* `Function.exists_lt_occCount_of_mul_lt_card`: strict upper pigeonhole principle for `occCount`.
* `Function.exists_le_occCount_of_mul_le_card`: non-strict upper pigeonhole principle for
  `occCount`.
* `Function.exists_occCount_lt_of_card_lt_mul`: strict lower pigeonhole principle for `occCount`.
* `Function.exists_occCount_le_of_card_le_mul`: non-strict lower pigeonhole principle for
  `occCount`.
* `Function.occCount_zmod4_to_zmod3_witness`: concrete collision-count and pigeonhole witness on
  `ZMod 4 → ZMod 3`.
-/

public section

open Finset

namespace Function

section Basic

/-- For a finite fiber, the occurrence count is zero if and only if the value is never attained. -/
@[simp, grind =]
theorem occCount_eq_zero_iff {X S : Type*} (f : X → S) (y : S)
    [Finite {x : X // f x = y}] :
    occCount f y = 0 ↔ ∀ x, f x ≠ y := by
  have hzero : occCount f y = 0 ↔ ¬ 0 < occCount f y := by omega
  rw [hzero, occCount_pos, not_exists]

/-- Every occurrence count of a family on a finite index type is bounded by `Nat.card X`. -/
theorem occCount_le_card {X S : Type*} [Finite X] (f : X → S) (y : S) :
    occCount f y ≤ Nat.card X := by
  rw [occCount_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- On a finite index type, the occurrence count of `y` equals `Nat.card X` if and only if `f` is
identically `y`. -/
theorem occCount_eq_card_iff {X S : Type*} [Finite X] (f : X → S) (y : S) :
    occCount f y = Nat.card X ↔ ∀ x, f x = y := by
  rw [occCount_def]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hbij : Bijective (Subtype.val : {x : X // f x = y} → X) :=
      (Nat.bijective_iff_injective_and_card Subtype.val).mpr ⟨Subtype.val_injective, h⟩
    obtain ⟨⟨x', hx'⟩, rfl⟩ := hbij.2 x
    exact hx'
  · exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, h x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

end Basic

section Functoriality

/-- Precomposing a family with an equivalence of index types preserves occurrence counts. -/
@[simp]
theorem occCount_comp_equiv {X Y S : Type*} (e : X ≃ Y) (f : Y → S) (y : S) :
    occCount (f ∘ e) y = occCount f y := by
  rw [occCount_def, occCount_def]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by simp [w.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }

/-- Postcomposing a family with an equivalence of value types preserves occurrence counts. -/
@[simp]
theorem occCount_equiv_comp {X S T : Type*} (e : S ≃ T) (f : X → S) (y : S) :
    occCount (e ∘ f) (e y) = occCount f y := by
  rw [occCount_def, occCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ e.apply_eq_iff_eq)

/-- Occurrence counts of a product map factor as the product of the component occurrence counts. -/
@[simp]
theorem occCount_prodMap {X Y S T : Type*} (f : X → S) (g : Y → T) (y : S) (z : T) :
    occCount (Prod.map f g) (y, z) = occCount f y * occCount g z := by
  rw [occCount_def, occCount_def, occCount_def, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p ↦ (⟨p.1.1, (Prod.ext_iff.mp p.2).1⟩, ⟨p.1.2, (Prod.ext_iff.mp p.2).2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

/-- When both component fibers are finite, the occurrence count of `Sum.elim f g` is the sum of the
component occurrence counts. -/
theorem occCount_sumElim {X Y S : Type*} (f : X → S) (g : Y → S) (y : S)
    [Finite {x : X // f x = y}] [Finite {w : Y // g w = y}] :
    occCount (Sum.elim f g) y = occCount f y + occCount g y := by
  rw [occCount_def, occCount_def, occCount_def, ← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun z ↦ match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, hw⟩
      invFun := fun z ↦ match z with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, hw⟩
      left_inv := by rintro ⟨x | w, h⟩ <;> rfl
      right_inv := by rintro (⟨x, hx⟩ | ⟨w, hw⟩) <;> rfl }

/-- Summing occurrence counts over a `Fintype` codomain recovers the cardinality of the domain. -/
@[simp]
theorem sum_occCount_univ {X S : Type*} [Finite X] [Fintype S] (f : X → S) :
    ∑ y : S, occCount f y = Nat.card X :=
  sum_occCount_eq_card f fun _ ↦ mem_univ _

end Functoriality

section Collisions

/-- Bilinear coincidence identity: when the range of `f` is contained in a finite set `T`, the
cardinality of `{p : X × Y // f p.1 = g p.2}` equals `∑ y ∈ T, occCount f y * occCount g y`. -/
theorem card_eq_sum_occCount_sq {X Y S : Type*} [Finite X] [Finite Y]
    (f : X → S) (g : Y → S) {T : Finset S} (hf : ∀ x, f x ∈ T) :
    Nat.card {p : X × Y // f p.1 = g p.2} = ∑ y ∈ T, occCount f y * occCount g y := by
  have heq : {p : X × Y // f p.1 = g p.2} ≃
      Σ y : T, {x : X // f x = y.1} × {w : Y // g w = y.1} :=
    { toFun := fun p ↦ ⟨⟨f p.1.1, hf p.1.1⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun q ↦ ⟨(q.2.1.1, q.2.2.1), q.2.1.2.trans q.2.2.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨x, hx⟩, ⟨w, hw⟩⟩
        dsimp only at hx hw ⊢
        cases hx
        rfl }
  rw [Nat.card_congr heq, Nat.card_sigma]
  simp_rw [Nat.card_prod, ← occCount_def]
  exact Finset.sum_coe_sort T fun y ↦ occCount f y * occCount g y

/-- Diagonal collision identity: when the range of `f` is contained in `T`, the number of ordered
pairs in `X × X` with equal `f`-values is the sum of squared occurrence counts over `T`. -/
theorem card_self_eq_sum_occCount_sq {X S : Type*} [Finite X]
    (f : X → S) {T : Finset S} (hf : ∀ x, f x ∈ T) :
    Nat.card {p : X × X // f p.1 = f p.2} = ∑ y ∈ T, occCount f y ^ 2 := by
  simpa only [sq] using card_eq_sum_occCount_sq f f hf

/-- Cauchy-Schwarz lower bound on squared occurrence counts over a finite set covering the range of
`f`. -/
theorem sq_card_le_card_mul_sum_occCount_sq {X S : Type*} [Finite X]
    (f : X → S) {T : Finset S} (hf : ∀ x, f x ∈ T) :
    Nat.card X ^ 2 ≤ #T * ∑ y ∈ T, occCount f y ^ 2 := by
  rw [← sum_occCount_eq_card f hf]
  simpa using sq_sum_le_card_mul_sum_sq (s := T) (f := occCount f)

/-- Decidability-free Cauchy-Schwarz collision bound: for `f : X → S` between finite types,
`Nat.card X ^ 2` is at most `Nat.card S` times the number of colliding pairs in `X × X`. -/
theorem sq_card_le_card_mul_card_eq {X S : Type*} [Finite X] [Finite S] (f : X → S) :
    Nat.card X ^ 2 ≤ Nat.card S * Nat.card {p : X × X // f p.1 = f p.2} := by
  classical
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card (α := S), ← card_univ,
    card_self_eq_sum_occCount_sq f fun _ ↦ mem_univ _]
  exact sq_card_le_card_mul_sum_occCount_sq f fun _ ↦ mem_univ _

end Collisions

section Pigeonhole

/-- Decidability-free strong pigeonhole principle (strict upper bound): if
`Nat.card S * n < Nat.card X`, some value in `S` has occurrence count strictly greater than `n`. -/
theorem exists_lt_occCount_of_mul_lt_card {X S : Type*} [Finite X] [Finite S]
    (f : X → S) {n : ℕ} (h : Nat.card S * n < Nat.card X) :
    ∃ y : S, n < occCount f y := by
  classical
  let _ := Fintype.ofFinite S
  by_contra! hle
  have hsum : ∑ y : S, occCount f y ≤ Nat.card S * n := by
    simpa [Nat.card_eq_fintype_card] using
      sum_le_card_nsmul univ (occCount f) n fun y _ ↦ hle y
  rw [sum_occCount_univ] at hsum
  omega

/-- Decidability-free strong pigeonhole principle (non-strict upper bound): on a nonempty finite
codomain `S`, if `Nat.card S * n ≤ Nat.card X`, some value in `S` has occurrence count at least
`n`. -/
theorem exists_le_occCount_of_mul_le_card {X S : Type*} [Finite X] [Finite S] [Nonempty S]
    (f : X → S) {n : ℕ} (h : Nat.card S * n ≤ Nat.card X) :
    ∃ y : S, n ≤ occCount f y := by
  classical
  let _ := Fintype.ofFinite S
  by_contra! hlt
  have hsum : ∑ y : S, occCount f y < Nat.card S * n := by
    simpa [Nat.card_eq_fintype_card] using
      sum_lt_sum_of_nonempty univ_nonempty (f := occCount f) (g := fun _ ↦ n) fun y _ ↦ hlt y
  rw [sum_occCount_univ] at hsum
  omega

/-- Decidability-free strong pigeonhole principle (strict lower bound): if
`Nat.card X < Nat.card S * n`, some value in `S` has occurrence count strictly less than `n`. -/
theorem exists_occCount_lt_of_card_lt_mul {X S : Type*} [Finite X] [Finite S]
    (f : X → S) {n : ℕ} (h : Nat.card X < Nat.card S * n) :
    ∃ y : S, occCount f y < n := by
  classical
  let _ := Fintype.ofFinite S
  by_contra! hle
  have hsum : Nat.card S * n ≤ ∑ y : S, occCount f y := by
    simpa [Nat.card_eq_fintype_card] using
      card_nsmul_le_sum univ (occCount f) n fun y _ ↦ hle y
  rw [sum_occCount_univ] at hsum
  omega

/-- Decidability-free strong pigeonhole principle (non-strict lower bound): on a nonempty finite
codomain `S`, if `Nat.card X ≤ Nat.card S * n`, some value in `S` has occurrence count at most
`n`. -/
theorem exists_occCount_le_of_card_le_mul {X S : Type*} [Finite X] [Finite S] [Nonempty S]
    (f : X → S) {n : ℕ} (h : Nat.card X ≤ Nat.card S * n) :
    ∃ y : S, occCount f y ≤ n := by
  classical
  let _ := Fintype.ofFinite S
  by_contra! hlt
  have hsum : Nat.card S * n < ∑ y : S, occCount f y := by
    simpa [Nat.card_eq_fintype_card] using
      sum_lt_sum_of_nonempty univ_nonempty (f := fun _ ↦ n) (g := occCount f) fun y _ ↦ hlt y
  rw [sum_occCount_univ] at hsum
  omega

/-- Concrete collision-count and pigeonhole witness on `ZMod 4 → ZMod 3`: for the map sending
`0, 1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2`, the occurrence multiplicities are `2, 1, 1`, the collision count is
`6`, satisfying `4 ^ 2 ≤ 3 * 6` and witnessing the strict pigeonhole conclusion `1 < occCount f 0`.
-/
theorem occCount_zmod4_to_zmod3_witness :
    let f : ZMod 4 → ZMod 3 := fun x ↦
      if x = 0 ∨ x = 1 then 0 else if x = 2 then 1 else 2
    occCount f 0 = 2 ∧
    occCount f 1 = 1 ∧
    occCount f 2 = 1 ∧
    Nat.card {p : ZMod 4 × ZMod 4 // f p.1 = f p.2} = 6 ∧
    Nat.card (ZMod 4) ^ 2 ≤
      Nat.card (ZMod 3) * Nat.card {p : ZMod 4 × ZMod 4 // f p.1 = f p.2} ∧
    1 < occCount f 0 := by
  dsimp only
  simp only [occCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end Pigeonhole

end Function
