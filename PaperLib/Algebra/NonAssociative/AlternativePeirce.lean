/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Star.Basic
public import Mathlib.RingTheory.Idempotents

import TauCeti.Algebra.Ring.Associator

/-!
# Peirce Decomposition and Schafer Inner Derivations in Alternative Rings

Given an idempotent `e = e^2` in a unital alternative ring `A`, setting `e₀ = e` and `e₁ = 1 - e`
(indexed by `Fin 2`) yields the two-sided Peirce decomposition
`A = A₀₀ ⊕ A₀₁ ⊕ A₁₀ ⊕ A₁₁` with `Aᵢⱼ = eᵢ A eⱼ`, satisfying the four Hentzel–Kleinfeld–Smith
multiplicative laws:
1. `Aᵢⱼ Aⱼₗ ⊆ Aᵢₗ`,
2. `Aᵢⱼ Aᵢⱼ ⊆ Aⱼᵢ`,
3. `Aᵢⱼ Aₖₗ = 0` whenever `j ≠ k` and `(i, j) ≠ (k, l)` (with 2-torsion-free diagonal cross
   annihilation `A₀₀ A₁₁ = 0`),
4. `xᵢⱼ² = 0` for every `xᵢⱼ ∈ Aᵢⱼ` with `i ≠ j`.

In addition, for any `y, z ∈ A`, Schafer's inner derivation operator
`Ξ_{y,z}(a) = ([L_y, L_z] + [L_y, R_z] + [R_y, R_z])(a)` defines an additive derivation of `A`
commuting with any ring involution fixing `y` and `z`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `NonAssocRing.altIdemp`: complementary orthogonal idempotents `e` (at `0`) and `1 - e` (at `1`).
- `NonAssocRing.altPeirceProj`: Peirce projection `x ↦ eᵢ * x * eⱼ` as an additive endomorphism.
- `NonAssocRing.altPeirceAddSubgroup`: the Peirce subgroup
  `Aᵢⱼ = {x ∈ A | eᵢ * x = x ∧ x * eⱼ = x}`, identified with the range of `altPeirceProj e i j`.
- `NonAssocRing.altInnerDeriv`: Schafer's inner derivation operator `Ξ_{y,z}` on a non-unital
  nonassociative ring.
- `TauCeti.Octonion.peirceWitness`: diagonal idempotent `⟨1, 0, 0, 0⟩` in `TauCeti.Octonion R`.

## Main results

- `NonAssocRing.associator_altIdemp_left_right`,
  `NonAssocRing.altPeirceProj_mem_altPeirceAddSubgroup`: flexibility on complementary idempotents
  and idempotence of the Peirce projections.
- `NonAssocRing.eq_sum_altPeirceProj`, `NonAssocRing.altPeirceAddSubgroup_components_eq_zero`:
  direct-sum decomposition `x = x₀₀ + x₀₁ + x₁₀ + x₁₁` and uniqueness of components.
- `NonAssocRing.mul_mem_altPeirceAddSubgroup_of_eq`,
  `NonAssocRing.mul_mem_altPeirceAddSubgroup_self`,
  `NonAssocRing.mul_eq_zero_of_altPeirceAddSubgroup`,
  `NonAssocRing.sq_eq_zero_of_mem_altPeirceAddSubgroup`: the four Hentzel–Kleinfeld–Smith
  Peirce multiplication laws.
- `NonAssocRing.altInnerDeriv_eq_commutator_sub_three_associator`,
  `NonAssocRing.altInnerDeriv_mul`, `NonAssocRing.star_altInnerDeriv_of_isSelfAdjoint`:
  commutator-associator formula, derivation property, and star-equivariance of Schafer's inner
  derivations.
- `TauCeti.Octonion.isIdempotentElem_peirceWitness`,
  `TauCeti.Octonion.mem_altPeirceAddSubgroup_peirceWitness`,
  `TauCeti.Octonion.not_altInnerDeriv_eq_zero`: non-vacuity and separation witnesses on Zorn's split
  octonions `TauCeti.Octonion R`.

## References

- I. R. Hentzel, E. Kleinfeld, and H. F. Smith, *Alternative rings with idempotent*, J. Algebra
  **64** (1980), 325–335.
- R. D. Schafer, *An Introduction to Nonassociative Algebras* (1995; corrected reprint of 1966
  ed.), Dover Publications, Chapter III, ISBN 0-486-68813-5, MR1375235.

## Tags

alternative ring, Peirce decomposition, idempotent, Schafer inner derivation, split octonions
-/

public section

namespace NonAssocRing

/-! ### 1. Complementary idempotents and Peirce projections in alternative rings -/

section AltIdemp

variable {A : Type*} [NonAssocRing A]

/-- The pair of complementary elements `0 ↦ e`, `1 ↦ 1 - e` associated with `e : A`. -/
def altIdemp (e : A) : Fin 2 → A
  | 0 => e
  | 1 => 1 - e

/-- Value of `altIdemp e` at index `0`. -/
@[simp, grind =]
theorem altIdemp_zero (e : A) : altIdemp e 0 = e := (rfl)

/-- Value of `altIdemp e` at index `1`. -/
@[simp, grind =]
theorem altIdemp_one (e : A) : altIdemp e 1 = 1 - e := (rfl)

/-- Sum of the two complementary idempotents equals `1`. -/
theorem altIdemp_zero_add_one (e : A) : altIdemp e 0 + altIdemp e 1 = 1 :=
  add_sub_cancel e 1

/-- Sum of `altIdemp e 1` and `altIdemp e 0` equals `1`. -/
theorem altIdemp_one_add_zero (e : A) : altIdemp e 1 + altIdemp e 0 = 1 :=
  sub_add_cancel 1 e

/-- For `i ≠ j` in `Fin 2`, `altIdemp e i + altIdemp e j = 1`. -/
theorem altIdemp_add_of_ne (e : A) {i j : Fin 2} (hij : i ≠ j) :
    altIdemp e i + altIdemp e j = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Both `altIdemp e 0` and `altIdemp e 1` are idempotent when `e` is idempotent. -/
theorem isIdempotentElem_altIdemp {e : A} (he : IsIdempotentElem e) (i : Fin 2) :
    IsIdempotentElem (altIdemp e i) := by
  fin_cases i
  · exact he
  · exact he.one_sub

/-- Squaring `altIdemp e i` returns `altIdemp e i`. -/
@[simp]
theorem altIdemp_mul_self {e : A} (he : IsIdempotentElem e) (i : Fin 2) :
    altIdemp e i * altIdemp e i = altIdemp e i :=
  (isIdempotentElem_altIdemp he i).eq

/-- Distinct complementary idempotents multiply to `0`. -/
theorem altIdemp_mul_of_ne {e : A} (he : IsIdempotentElem e) {i j : Fin 2} (hij : i ≠ j) :
    altIdemp e i * altIdemp e j = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [mul_sub, he.eq]
  · simp [sub_mul, he.eq]
  · exact absurd rfl hij

/-- If `e` is self-adjoint in a star ring, both `altIdemp e i` are self-adjoint. -/
@[simp]
theorem star_altIdemp {B : Type*} [NonAssocRing B] [StarRing B] {e : B} (he : star e = e)
    (i : Fin 2) : star (altIdemp e i) = altIdemp e i := by
  fin_cases i
  · exact he
  · simp [he]

end AltIdemp

section PeirceDefs

variable {A : Type*} [NonAssocRing A]

/-- The `(i, j)` Peirce projection `x ↦ e_i * x * e_j` as an additive endomorphism of `A`. -/
def altPeirceProj (e : A) (i j : Fin 2) : A →+ A where
  toFun x := altIdemp e i * x * altIdemp e j
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

/-- Definitional formula for `NonAssocRing.altPeirceProj`. -/
theorem altPeirceProj_def (e : A) (i j : Fin 2) (x : A) :
    altPeirceProj e i j x = altIdemp e i * x * altIdemp e j := (rfl)

/-- Pointwise evaluation of `NonAssocRing.altPeirceProj`. -/
@[simp, grind =]
theorem altPeirceProj_apply (e : A) (i j : Fin 2) (x : A) :
    altPeirceProj e i j x = altIdemp e i * x * altIdemp e j := (rfl)

/-- The `(i, j)` Peirce additive subgroup `A_{ij} = {x : A | e_i * x = x ∧ x * e_j = x}`. -/
def altPeirceAddSubgroup (e : A) (i j : Fin 2) : AddSubgroup A where
  carrier := {x : A | altIdemp e i * x = x ∧ x * altIdemp e j = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨by simp [mul_add, hx.1, hy.1], by simp [add_mul, hx.2, hy.2]⟩
  neg_mem' {x} hx := ⟨by simp [mul_neg, hx.1], by simp [neg_mul, hx.2]⟩

/-- Membership characterization for `NonAssocRing.altPeirceAddSubgroup`. -/
@[simp, grind =]
theorem mem_altPeirceAddSubgroup_iff {e : A} {i j : Fin 2} {x : A} :
    x ∈ altPeirceAddSubgroup e i j ↔ altIdemp e i * x = x ∧ x * altIdemp e j = x := Iff.rfl

/-- Left multiplication by `e_k` annihilates `altPeirceAddSubgroup e i j` when `k ≠ i`. -/
theorem altIdemp_mul_eq_zero_of_ne {e : A} {i j k : Fin 2} (hki : k ≠ i)
    {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) : altIdemp e k * x = 0 := by
  have hk : altIdemp e k = 1 - altIdemp e i := by
    fin_cases i <;> fin_cases k <;> simp_all
  rw [hk, sub_mul, one_mul, hx.1, sub_self]

/-- Right multiplication by `e_k` annihilates `altPeirceAddSubgroup e i j` when `k ≠ j`. -/
theorem mul_altIdemp_eq_zero_of_ne {e : A} {i j k : Fin 2} (hkj : k ≠ j)
    {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) : x * altIdemp e k = 0 := by
  have hk : altIdemp e k = 1 - altIdemp e j := by
    fin_cases j <;> fin_cases k <;> simp_all
  rw [hk, mul_sub, mul_one, hx.2, sub_self]

/-- Two-sided Peirce decomposition `x = x₀₀ + x₀₁ + x₁₀ + x₁₁` in a unital nonassociative ring. -/
theorem eq_sum_altPeirceProj (e x : A) :
    x = altPeirceProj e 0 0 x + altPeirceProj e 0 1 x +
      altPeirceProj e 1 0 x + altPeirceProj e 1 1 x := by
  simp only [altPeirceProj_apply, altIdemp_zero, altIdemp_one, mul_sub, sub_mul, mul_one, one_mul]
  abel

end PeirceDefs

section PeirceDecomposition

variable {A : Type*} [NonAssocRing A] [IsAlternative A]

/-- In a unital alternative ring, `[e_i, x, e_j] = 0` for any `e` and `i, j : Fin 2`. -/
theorem associator_altIdemp_left_right (e : A) (i j : Fin 2) (x : A) :
    associator (altIdemp e i) x (altIdemp e j) = 0 := by
  have h := sub_eq_zero.mp (associator_self_outer e x)
  fin_cases i <;> fin_cases j
  · exact associator_self_outer e x
  · simp only [altIdemp, associator_apply, mul_sub, mul_one, h]
    abel
  · simp only [altIdemp, associator_apply, sub_mul, one_mul, h]
    abel
  · exact associator_self_outer (1 - e) x

/-- Parenthesis independence `(e_i * x) * e_j = e_i * (x * e_j)` in a unital alternative ring. -/
theorem altIdemp_mul_mul_eq_mul_mul (e : A) (i j : Fin 2) (x : A) :
    altIdemp e i * x * altIdemp e j = altIdemp e i * (x * altIdemp e j) :=
  sub_eq_zero.mp (associator_altIdemp_left_right e i j x)

/-- Every Peirce projection lands in the corresponding Peirce subgroup. -/
theorem altPeirceProj_mem_altPeirceAddSubgroup {e : A} (he : IsIdempotentElem e) (i j : Fin 2)
    (x : A) : altPeirceProj e i j x ∈ altPeirceAddSubgroup e i j := by
  rw [mem_altPeirceAddSubgroup_iff, altPeirceProj_apply]
  refine ⟨?_, ?_⟩
  · rw [altIdemp_mul_mul_eq_mul_mul e, ← IsLeftAlternative.left_alt, altIdemp_mul_self he]
  · rw [IsRightAlternative.right_alt, altIdemp_mul_self he]

/-- An element belongs to `altPeirceAddSubgroup e i j` iff it is fixed by `altPeirceProj e i j`. -/
theorem mem_altPeirceAddSubgroup_iff_eq_altPeirceProj {e : A} (he : IsIdempotentElem e)
    {i j : Fin 2} {x : A} : x ∈ altPeirceAddSubgroup e i j ↔ altPeirceProj e i j x = x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ altPeirceProj_mem_altPeirceAddSubgroup he i j x⟩
  rw [altPeirceProj_apply, hx.1, hx.2]

omit [IsAlternative A] in
private lemma altPeirceProj_eq_zero_of_ne {e : A} (i j : Fin 2) {k l : Fin 2}
    (hijkl : (i, j) ≠ (k, l)) {x : A} (hx : x ∈ altPeirceAddSubgroup e k l) :
    altPeirceProj e i j x = 0 := by
  rw [altPeirceProj_apply]
  by_cases hik : i = k
  · have hjl : j ≠ l := fun h ↦ hijkl (Prod.ext hik h)
    rw [hik, hx.1, mul_altIdemp_eq_zero_of_ne hjl hx]
  · rw [altIdemp_mul_eq_zero_of_ne hik hx, zero_mul]

omit [IsAlternative A] in
/-- Uniqueness of Peirce components: if `x₀₀ + x₀₁ + x₁₀ + x₁₁ = 0` with `xᵢⱼ ∈ A_{ij}`, then
each component vanishes. -/
theorem altPeirceAddSubgroup_components_eq_zero {e : A}
    {x₀₀ x₀₁ x₁₀ x₁₁ : A}
    (h₀₀ : x₀₀ ∈ altPeirceAddSubgroup e 0 0) (h₀₁ : x₀₁ ∈ altPeirceAddSubgroup e 0 1)
    (h₁₀ : x₁₀ ∈ altPeirceAddSubgroup e 1 0) (h₁₁ : x₁₁ ∈ altPeirceAddSubgroup e 1 1)
    (hsum : x₀₀ + x₀₁ + x₁₀ + x₁₁ = 0) :
    x₀₀ = 0 ∧ x₀₁ = 0 ∧ x₁₀ = 0 ∧ x₁₁ = 0 := by
  have extract (i j : Fin 2) : altPeirceProj e i j (x₀₀ + x₀₁ + x₁₀ + x₁₁) = 0 := by
    rw [hsum, map_zero]
  have hproj {i j : Fin 2} {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) :
      altPeirceProj e i j x = x := by
    rw [altPeirceProj_apply, hx.1, hx.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [map_add, hproj h₀₀, altPeirceProj_eq_zero_of_ne 0 0 (by decide) h₀₁,
      altPeirceProj_eq_zero_of_ne 0 0 (by decide) h₁₀,
      altPeirceProj_eq_zero_of_ne 0 0 (by decide) h₁₁, add_zero, zero_add] using extract 0 0
  · simpa only [map_add, altPeirceProj_eq_zero_of_ne 0 1 (by decide) h₀₀, hproj h₀₁,
      altPeirceProj_eq_zero_of_ne 0 1 (by decide) h₁₀,
      altPeirceProj_eq_zero_of_ne 0 1 (by decide) h₁₁, add_zero, zero_add] using extract 0 1
  · simpa only [map_add, altPeirceProj_eq_zero_of_ne 1 0 (by decide) h₀₀,
      altPeirceProj_eq_zero_of_ne 1 0 (by decide) h₀₁, hproj h₁₀,
      altPeirceProj_eq_zero_of_ne 1 0 (by decide) h₁₁, add_zero, zero_add] using extract 1 0
  · simpa only [map_add, altPeirceProj_eq_zero_of_ne 1 1 (by decide) h₀₀,
      altPeirceProj_eq_zero_of_ne 1 1 (by decide) h₀₁,
      altPeirceProj_eq_zero_of_ne 1 1 (by decide) h₁₀, hproj h₁₁, add_zero, zero_add] using
      extract 1 1

/-! ### 2. Hentzel–Kleinfeld–Smith Peirce multiplication rules (1980) -/

omit [IsAlternative A] in
private lemma mul_altIdemp_mul_eq_of_mem {e : A} {i j l : Fin 2} (m : Fin 2) {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e j l) :
    x * altIdemp e m * y = x * (altIdemp e m * y) := by
  by_cases hmj : m = j
  · subst hmj; rw [hx.2, hy.1]
  · rw [mul_altIdemp_eq_zero_of_ne hmj hx, altIdemp_mul_eq_zero_of_ne hmj hy, zero_mul, mul_zero]

/-- **Peirce multiplication rule (i)**: `A_{ij} * A_{jl} ⊆ A_{il}`. -/
theorem mul_mem_altPeirceAddSubgroup_of_eq {e : A}
    {i j l : Fin 2} {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e j l) :
    x * y ∈ altPeirceAddSubgroup e i l := by
  rw [mem_altPeirceAddSubgroup_iff]
  refine ⟨?_, ?_⟩
  · have hassoc : associator (altIdemp e i) x y = -associator x (altIdemp e i) y :=
      associator_swap_left x (altIdemp e i) y
    simp only [associator_apply, hx.1, mul_altIdemp_mul_eq_of_mem i hx hy, sub_self, neg_zero,
      sub_eq_zero] at hassoc
    exact hassoc.symm
  · have hassoc : associator x y (altIdemp e l) = -associator x (altIdemp e l) y :=
      associator_swap_right x (altIdemp e l) y
    simp only [associator_apply, hy.2, mul_altIdemp_mul_eq_of_mem l hx hy, sub_self, neg_zero,
      sub_eq_zero] at hassoc
    exact hassoc

/-- **Peirce multiplication rule (ii)**: `A_{ij} * A_{ij} ⊆ A_{ji}`. -/
theorem mul_mem_altPeirceAddSubgroup_self {e : A}
    {i j : Fin 2} {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e i j) :
    x * y ∈ altPeirceAddSubgroup e j i := by
  by_cases hij : i = j
  · subst hij; exact mul_mem_altPeirceAddSubgroup_of_eq hx hy
  · rw [mem_altPeirceAddSubgroup_iff]
    refine ⟨?_, ?_⟩
    · have hassoc : associator (altIdemp e j) x y = -associator x (altIdemp e j) y :=
        associator_swap_left x (altIdemp e j) y
      simp only [associator_apply, altIdemp_mul_eq_zero_of_ne (Ne.symm hij) hx,
        hx.2, altIdemp_mul_eq_zero_of_ne (Ne.symm hij) hy, zero_mul, mul_zero, zero_sub,
        sub_zero] at hassoc
      exact neg_inj.mp hassoc
    · have hassoc : associator x y (altIdemp e i) = -associator x (altIdemp e i) y :=
        associator_swap_right x (altIdemp e i) y
      have hxi : x * altIdemp e i = 0 := mul_altIdemp_eq_zero_of_ne hij hx
      have hyi : y * altIdemp e i = 0 := mul_altIdemp_eq_zero_of_ne hij hy
      simp only [associator_apply, hxi, hyi, hy.1, zero_mul, mul_zero, sub_zero,
        zero_sub, neg_neg] at hassoc
      exact hassoc

private lemma mul_eq_zero_diag_opp {e : A} (he : IsIdempotentElem e)
    (hchar : ∀ z : A, 2 * z = 0 → z = 0) {i j : Fin 2} (hij : i ≠ j) {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i i) (hy : y ∈ altPeirceAddSubgroup e j j) :
    x * y = 0 := by
  have h1 : associator (altIdemp e i) x y = -associator x (altIdemp e i) y :=
    associator_swap_left x (altIdemp e i) y
  simp only [associator_apply, hx.1, hx.2, altIdemp_mul_eq_zero_of_ne hij hy,
    mul_zero, sub_zero] at h1
  have h2 : altIdemp e i * (x * y) = 2 * (x * y) := by
    calc
      altIdemp e i * (x * y) = x * y - (x * y - altIdemp e i * (x * y)) := by abel
      _ = x * y - -(x * y) := by rw [h1]
      _ = 2 * (x * y) := by rw [sub_neg_eq_add, two_mul]
  have h3 : altIdemp e i * (altIdemp e i * (x * y)) = altIdemp e i * (x * y) := by
    rw [← IsLeftAlternative.left_alt, altIdemp_mul_self he]
  rw [h2, two_mul (x * y), mul_add, ← two_mul (x * y), h2] at h3
  apply hchar
  calc
    2 * (x * y) = (2 * (x * y) + 2 * (x * y)) - 2 * (x * y) := by abel
    _ = 2 * (x * y) - 2 * (x * y) := by rw [h3]
    _ = 0 := sub_self _

private lemma mul_eq_zero_off_diag {e : A} {i j : Fin 2} (hij : i ≠ j)
    {x y : A} (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e i i) :
    x * y = 0 := by
  have h1 : associator x (altIdemp e i) y = associator y x (altIdemp e i) :=
    (associator_cycle_right x (altIdemp e i) y).symm
  have hyx : y * x ∈ altPeirceAddSubgroup e i j := mul_mem_altPeirceAddSubgroup_of_eq hy hx
  simp only [associator_apply, mul_altIdemp_eq_zero_of_ne hij hx, hy.1,
    mul_altIdemp_eq_zero_of_ne hij hyx, zero_mul, mul_zero, zero_sub, sub_zero] at h1
  exact neg_eq_zero.mp h1

private lemma mul_eq_zero_diag_off {e : A} {i j : Fin 2} (hij : i ≠ j)
    {x y : A} (hx : x ∈ altPeirceAddSubgroup e i i) (hy : y ∈ altPeirceAddSubgroup e j i) :
    x * y = 0 := by
  have h1 : associator x y (altIdemp e j) = -associator y x (altIdemp e j) :=
    associator_swap_left y x (altIdemp e j)
  have hyx : y * x ∈ altPeirceAddSubgroup e j i := mul_mem_altPeirceAddSubgroup_of_eq hy hx
  have hyj : y * altIdemp e j = 0 := mul_altIdemp_eq_zero_of_ne (Ne.symm hij) hy
  have hyxj : (y * x) * altIdemp e j = 0 := mul_altIdemp_eq_zero_of_ne (Ne.symm hij) hyx
  have hxj : x * altIdemp e j = 0 := mul_altIdemp_eq_zero_of_ne (Ne.symm hij) hx
  simp only [associator_apply, hyj, hyxj, hxj, mul_zero, sub_zero, neg_zero] at h1
  have h2 : associator x y (altIdemp e i) = -associator x (altIdemp e i) y :=
    associator_swap_right x (altIdemp e i) y
  have hiy : altIdemp e i * y = 0 := altIdemp_mul_eq_zero_of_ne hij hy
  simp only [associator_apply, hx.2, hy.2, hiy, mul_zero, sub_zero] at h2
  have hxyi : (x * y) * altIdemp e i = 0 := by
    calc
      (x * y) * altIdemp e i = ((x * y) * altIdemp e i - x * y) + x * y := by abel
      _ = -(x * y) + x * y := by rw [h2]
      _ = 0 := neg_add_cancel _
  calc
    x * y = (x * y) * (altIdemp e i + altIdemp e j) := by rw [altIdemp_add_of_ne e hij, mul_one]
    _ = (x * y) * altIdemp e i + (x * y) * altIdemp e j := mul_add _ _ _
    _ = 0 := by rw [hxyi, h1, add_zero]

/-- **Peirce multiplication rule (iii)**: `A_{ij} * A_{kl} = 0` whenever `j ≠ k` and
`(i, j) ≠ (k, l)` (assuming no elements of additive order `2` for `A_{00} * A_{11}`). -/
theorem mul_eq_zero_of_altPeirceAddSubgroup {e : A} (he : IsIdempotentElem e)
    (hchar : ∀ z : A, 2 * z = 0 → z = 0)
    {i j k l : Fin 2} (hjk : j ≠ k) (hijkl : (i, j) ≠ (k, l)) {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e k l) :
    x * y = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp only at hjk hijkl hx hy
  all_goals first
    | exact absurd rfl hjk
    | exact absurd rfl hijkl
    | exact mul_eq_zero_diag_opp he hchar (by decide) hx hy
    | exact mul_eq_zero_off_diag (by decide) hx hy
    | exact mul_eq_zero_diag_off (by decide) hx hy

/-- **Peirce multiplication rule (iv)**: `x * x = 0` for every `x ∈ A_{ij}` with `i ≠ j`. -/
theorem sq_eq_zero_of_mem_altPeirceAddSubgroup {e : A}
    {i j : Fin 2} (hij : i ≠ j) {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) :
    x * x = 0 := by
  have hxx : x * x ∈ altPeirceAddSubgroup e j i := mul_mem_altPeirceAddSubgroup_self hx hx
  have h1 : (x * x) * altIdemp e j = 0 := mul_altIdemp_eq_zero_of_ne (Ne.symm hij) hxx
  rw [IsLeftAlternative.left_alt, hx.2] at h1
  exact h1

end PeirceDecomposition

/-! ### 3. Schafer inner derivations of alternative rings -/

section SchaferInnerDeriv

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Schafer's inner derivation operator
`Ξ_{y,z}(a) = ([L_y, L_z] + [L_y, R_z] + [R_y, R_z])(a)`
`= y*(z*a) - z*(y*a) + y*(a*z) - (y*a)*z + (a*z)*y - (a*y)*z` on a nonassociative ring. -/
def altInnerDeriv (y z : A) : A →+ A where
  toFun a :=
    y * (z * a) - z * (y * a) + y * (a * z) - (y * a) * z + (a * z) * y - (a * y) * z
  map_zero' := by simp
  map_add' a b := by
    simp only [mul_add, add_mul]
    abel

/-- Definitional formula for `NonAssocRing.altInnerDeriv`. -/
theorem altInnerDeriv_def (y z a : A) :
    altInnerDeriv y z a =
      y * (z * a) - z * (y * a) + y * (a * z) - (y * a) * z + (a * z) * y - (a * y) * z :=
  (rfl)

/-- Pointwise evaluation of `NonAssocRing.altInnerDeriv`. -/
@[simp, grind =]
theorem altInnerDeriv_apply (y z a : A) :
    altInnerDeriv y z a =
      y * (z * a) - z * (y * a) + y * (a * z) - (y * a) * z + (a * z) * y - (a * y) * z :=
  (rfl)

/-- In an alternative ring, `altInnerDeriv y z a = [[y, z], a] - 3 • [y, z, a]`. -/
theorem altInnerDeriv_eq_commutator_sub_three_associator [IsAlternative A] (y z a : A) :
    altInnerDeriv y z a =
      ((y * z - z * y) * a - a * (y * z - z * y)) - 3 • associator y z a := by
  have h1 : associator z y a = -associator y z a := associator_swap_left y z a
  have h2 : associator y a z = -associator y z a := associator_swap_right y z a
  have h3 : associator a z y = -associator y z a := associator_swap_outer y z a
  have h4 : associator a y z = associator y z a := associator_cycle_right y z a
  have hdecomp : altInnerDeriv y z a =
      ((y * z - z * y) * a - a * (y * z - z * y)) -
        associator y z a + associator z y a - associator y a z +
        associator a z y - associator a y z := by
    simp only [altInnerDeriv_apply, associator_apply, sub_mul, mul_sub]
    abel
  rw [hdecomp, h1, h2, h3, h4]
  abel

private lemma commutator_leibniz_alt [IsAlternative A] (u a b : A) :
    (u * (a * b) - (a * b) * u) - ((u * a - a * u) * b + a * (u * b - b * u)) =
      -3 • associator u a b := by
  have h1 : associator a b u = associator u a b := associator_cycle_left u a b
  have h2 : associator a u b = -associator u a b := associator_swap_left u a b
  simp only [associator_apply] at h1 h2 ⊢
  rw [sub_mul, mul_sub]
  calc
    u * (a * b) - a * b * u - (u * a * b - a * u * b + (a * (u * b) - a * (b * u)))
      = -(u * a * b - u * (a * b)) - (a * b * u - a * (b * u)) +
          (a * u * b - a * (u * b)) := by abel
    _ = -3 • (u * a * b - u * (a * b)) := by
      rw [h1, h2]
      abel

private lemma alt_associator_commutator_leibniz [IsAlternative A] (y z a b : A) :
    associator (y * z - z * y) a b + associator y z (a * b) -
      associator y z a * b - a * associator y z b = 0 := by
  have hpol : associator z y (a * b) + associator a y (z * b) =
      associator z (a * y) b + associator a (z * y) b := by
    have h := associator_mul_right_eq_mul_middle (z + a) y b
    simp only [TauCeti.associator_add_left, TauCeti.associator_add_middle,
      TauCeti.associator_add_right, add_mul,
      associator_mul_right_eq_mul_middle z y b,
      associator_mul_right_eq_mul_middle a y b] at h
    have hsub := congrArg
      (fun w ↦ w - associator z (z * y) b - associator a (a * y) b) h
    abel_nf at hsub ⊢
    exact hsub
  rw [associator_swap_left y z (a * b), associator_swap_right a (z * b) y,
    associator_swap_left (z * y) a b] at hpol
  have hc := associator_cocycle a y z b
  rw [associator_swap_left z (a * y) b, associator_swap_left (y * z) a b,
    associator_cycle_right y z a] at hc
  have hdiff : associator (y * z - z * y) a b =
      associator (y * z) a b - associator (z * y) a b := by
    simp only [associator_apply, sub_mul]; abel
  rw [hdiff]
  have hpol0 := sub_eq_zero.mpr hpol
  rw [associator_swap_right a y (z * b), neg_neg] at hpol0
  calc
    associator (y * z) a b - associator (z * y) a b + associator y z (a * b) -
        associator y z a * b - a * associator y z b
      = -(-associator y z (a * b) + associator a y (z * b) -
          (associator z (a * y) b + -associator (z * y) a b)) -
        (a * associator y z b - -associator z (a * y) b +
          -associator (y * z) a b - associator a y (z * b) + associator y z a * b) := by abel
    _ = 0 := by rw [hpol0, neg_zero, hc, sub_self]

/-- **Schafer's inner derivation theorem (1954)**: in any (not necessarily unital) alternative
ring `A`, `altInnerDeriv y z` is an additive derivation of `A`. -/
theorem altInnerDeriv_mul [IsAlternative A] (y z a b : A) :
    altInnerDeriv y z (a * b) = altInnerDeriv y z a * b + a * altInnerDeriv y z b := by
  have h0 := commutator_leibniz_alt (y * z - z * y) a b
  have h1 := alt_associator_commutator_leibniz y z a b
  have h1' := congrArg (fun w ↦ 3 • w) h1
  simp only [altInnerDeriv_eq_commutator_sub_three_associator, three_nsmul, smul_zero] at h0 h1' ⊢
  set u := y * z - z * y
  have hdiff :
      (u * (a * b) - a * b * u -
        (associator y z (a * b) + (associator y z (a * b) + associator y z (a * b)))) -
      (((u * a - a * u - (associator y z a + (associator y z a + associator y z a))) * b) +
       (a * (u * b - b * u - (associator y z b + (associator y z b + associator y z b))))) =
      (u * (a * b) - a * b * u - ((u * a - a * u) * b + a * (u * b - b * u))) -
      (associator u a b + associator y z (a * b) - associator y z a * b - a * associator y z b +
        ((associator u a b + associator y z (a * b) - associator y z a * b - a * associator y z b) +
         (associator u a b + associator y z (a * b) -
           associator y z a * b - a * associator y z b))) +
      (associator u a b + (associator u a b + associator u a b)) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add]
    abel
  apply sub_eq_zero.mp
  rw [hdiff, h0, h1']
  abel

/-- In a unital ring, every `altInnerDeriv y z` vanishes on `1`. -/
theorem altInnerDeriv_one {B : Type*} [NonAssocRing B] (y z : B) :
    altInnerDeriv y z 1 = 0 := by
  simp only [altInnerDeriv_apply, mul_one, one_mul]
  abel

/-- If `y` and `z` are self-adjoint in an alternative star ring, then `altInnerDeriv y z`
commutes with `star`. -/
theorem star_altInnerDeriv_of_isSelfAdjoint {B : Type*} [NonUnitalNonAssocRing B]
    [IsAlternative B] [StarRing B] {y z : B} (hy : star y = y) (hz : star z = z) (a : B) :
    star (altInnerDeriv y z a) = altInnerDeriv y z (star a) := by
  have h := associator_swap_outer y (star a) z
  simp only [associator_apply] at h
  simp only [altInnerDeriv_apply, star_sub, star_add, star_mul, hy, hz]
  calc
    star a * z * y - star a * y * z + z * star a * y - z * (star a * y) +
        y * (z * star a) - z * (y * star a)
      = y * (z * star a) - z * (y * star a) + (star a * z * y - star a * y * z) +
          (z * star a * y - z * (star a * y)) := by abel
    _ = y * (z * star a) - z * (y * star a) + (star a * z * y - star a * y * z) -
          (y * star a * z - y * (star a * z)) := by
      rw [h]; abel
    _ = y * (z * star a) - z * (y * star a) + y * (star a * z) - y * star a * z +
          star a * z * y - star a * y * z := by abel

end SchaferInnerDeriv

end NonAssocRing

/-! ### 4. Non-vacuity and separation witnesses on Zorn's split octonions -/

namespace TauCeti.Octonion

section PeirceWitness

variable {R : Type*} [CommRing R]

/-- The diagonal Peirce idempotent `e = ⟨1, 0, 0, 0⟩` in `TauCeti.Octonion R`. -/
def peirceWitness : Octonion R := ⟨1, 0, 0, 0⟩

/-- `peirceWitness` is an idempotent in `TauCeti.Octonion R`. -/
theorem isIdempotentElem_peirceWitness :
    IsIdempotentElem (peirceWitness (R := R)) := by
  rw [IsIdempotentElem]
  ext <;> simp [peirceWitness]

/-- When `R` is nontrivial, `peirceWitness` is neither `0` nor `1`. -/
theorem peirceWitness_ne_zero_and_ne_one [Nontrivial R] :
    peirceWitness (R := R) ≠ 0 ∧ peirceWitness (R := R) ≠ 1 := by
  refine ⟨fun h ↦ one_ne_zero (congrArg Octonion.a h), fun h ↦ zero_ne_one (congrArg Octonion.b h)⟩

/-- Off-diagonal Peirce element `⟨0, 0, ![1, 0, 0], 0⟩` belongs to
`altPeirceAddSubgroup peirceWitness 0 1`. -/
theorem mem_altPeirceAddSubgroup_peirceWitness :
    (⟨0, 0, ![1, 0, 0], 0⟩ : Octonion R) ∈
      NonAssocRing.altPeirceAddSubgroup peirceWitness 0 1 := by
  rw [NonAssocRing.mem_altPeirceAddSubgroup_iff]
  refine ⟨?_, ?_⟩ <;> ext <;> simp [peirceWitness, NonAssocRing.altIdemp]

/-- Over any nontrivial commutative ring `R`, Schafer's inner derivation
`NonAssocRing.altInnerDeriv ⟨0, 0, ![1, 0, 0], 0⟩ peirceWitness` is nonzero. -/
theorem not_altInnerDeriv_eq_zero [Nontrivial R] :
    NonAssocRing.altInnerDeriv (⟨0, 0, ![1, 0, 0], 0⟩ : Octonion R) peirceWitness ≠ 0 := by
  intro h
  have ha := congrArg Octonion.a
    (DFunLike.congr_fun h (⟨0, 0, 0, ![1, 0, 0]⟩ : Octonion R))
  simp [peirceWitness, NonAssocRing.altInnerDeriv_apply] at ha

end PeirceWitness

end TauCeti.Octonion

end
