/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Logic.Equiv.Defs

import TauCeti.Logic.Function.Basic

/-!
# Retracts of Functions

This module defines when a map `Φ : A → B` is a retract of `Φ' : A' → B'` in the arrow category of
types (`PaperLib.Function.IsRetractOf`) and establishes its preorder structure, equivalence
congruence, half-retract and full-retract transfer of injectivity, surjectivity, and bijectivity
(building on `TauCeti.Logic.Function.Basic`), idempotence of the induced domain and codomain
projections, and the non-retractability of constant maps on nontrivial types into `id`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Function.IsRetractOf`: `Φ : A → B` is a retract of `Φ' : A' → B'` via section-retraction
  pairs on domains and codomains intertwining `Φ` and `Φ'` in both directions.

## Main results

* `PaperLib.Function.isRetractOf_iff`: unfolding characterization of
  `PaperLib.Function.IsRetractOf`.
* `PaperLib.Function.isRetractOf_self`, `PaperLib.Function.IsRetractOf.refl`,
  `PaperLib.Function.IsRetractOf.trans`, `PaperLib.Function.IsRetractOf.of_equiv`,
  `PaperLib.Function.isRetractOf_congr`: reflexivity, transitivity, and congruence under domain and
  codomain equivalences.
* `PaperLib.Function.injective_of_retract`, `PaperLib.Function.surjective_of_retract`,
  `PaperLib.Function.IsRetractOf.injective`, `PaperLib.Function.IsRetractOf.surjective`,
  `PaperLib.Function.IsRetractOf.bijective`: transfer of injectivity, surjectivity, and bijectivity
  to retracts.
* `PaperLib.Function.LeftInverse.comp_idempotent`,
  `PaperLib.Function.retract_idempotent_intertwine`,
  `PaperLib.Function.IsRetractOf.exists_idempotent_intertwine`: idempotent splitting and
  intertwining on the embedded image.
* `PaperLib.Function.not_isRetractOf_const_id`: on a nontrivial type, no constant self-map is a
  retract of `id`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 1 (§1.1–§1.2,
  Sections, Retractions, and Arrow Categories), ISBN 048680903X.

## Tags

function, retract, left inverse, idempotent, injective, surjective, bijective
-/

public section

open Function

namespace PaperLib.Function

section Preorder

variable {A B A' B' A'' B'' : Type*}

/-- A map `Φ : A → B` is a retract of `Φ' : A' → B'` if there exist domain and codomain sections
`a : A → A'` and `b : B → B'` with left inverses `c : A' → A` and `d : B' → B` intertwining `Φ`
and `Φ'` in both directions. -/
def IsRetractOf (Φ : A → B) (Φ' : A' → B') : Prop :=
  ∃ (a : A → A') (c : A' → A) (b : B → B') (d : B' → B),
    LeftInverse c a ∧ LeftInverse d b ∧ (∀ z, Φ' (a z) = b (Φ z)) ∧ (∀ z', Φ (c z') = d (Φ' z'))

/-- Logical equivalence unfolding `PaperLib.Function.IsRetractOf`. -/
@[grind =]
theorem isRetractOf_iff {Φ : A → B} {Φ' : A' → B'} :
    IsRetractOf Φ Φ' ↔
      ∃ (a : A → A') (c : A' → A) (b : B → B') (d : B' → B),
        LeftInverse c a ∧ LeftInverse d b ∧
          (∀ z, Φ' (a z) = b (Φ z)) ∧ (∀ z', Φ (c z') = d (Φ' z')) :=
  Iff.rfl

/-- Every map is a retract of itself via identity sections and retractions. -/
@[simp, refl]
theorem isRetractOf_self (Φ : A → B) : IsRetractOf Φ Φ :=
  ⟨id, id, id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Dot-notation reflexivity lemma for `PaperLib.Function.IsRetractOf`: every map is a retract of
itself. -/
theorem IsRetractOf.refl (Φ : A → B) : IsRetractOf Φ Φ :=
  isRetractOf_self Φ

/-- Being a retract of maps is transitive. -/
theorem IsRetractOf.trans {Φ : A → B} {Φ' : A' → B'} {Φ'' : A'' → B''}
    (h₁ : IsRetractOf Φ Φ') (h₂ : IsRetractOf Φ' Φ'') : IsRetractOf Φ Φ'' := by
  rcases h₁ with ⟨a₁, c₁, b₁, d₁, hc₁, hd₁, ha₁, hb₁⟩
  rcases h₂ with ⟨a₂, c₂, b₂, d₂, hc₂, hd₂, ha₂, hb₂⟩
  refine ⟨a₂ ∘ a₁, c₁ ∘ c₂, b₂ ∘ b₁, d₁ ∘ d₂, hc₂.comp hc₁, hd₂.comp hd₁, ?_, ?_⟩
  · intro z
    simp only [comp_apply, ha₂, ha₁]
  · intro z''
    simp only [comp_apply, hb₁, hb₂]

private lemma equiv_intertwine_symm {Φ : A → B} {Φ' : A' → B'} (eA : A ≃ A') (eB : B ≃ B')
    (h : ∀ x, Φ' (eA x) = eB (Φ x)) (x' : A') :
    Φ (eA.symm x') = eB.symm (Φ' x') := by
  simpa only [eA.apply_symm_apply, eB.symm_apply_apply] using
    congrArg eB.symm (h (eA.symm x')).symm

/-- If domain and codomain equivalences `eA : A ≃ A'` and `eB : B ≃ B'` intertwine `Φ` and `Φ'`,
then `Φ` is a retract of `Φ'`. -/
theorem IsRetractOf.of_equiv {Φ : A → B} {Φ' : A' → B'} (eA : A ≃ A') (eB : B ≃ B')
    (h : ∀ x, Φ' (eA x) = eB (Φ x)) : IsRetractOf Φ Φ' :=
  ⟨eA, eA.symm, eB, eB.symm, eA.left_inv, eB.left_inv, h, equiv_intertwine_symm eA eB h⟩

/-- Congruence of `PaperLib.Function.IsRetractOf` across domain and codomain equivalences. -/
theorem isRetractOf_congr {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : Type*}
    {Φ₁ : A₁ → B₁} {Φ₂ : A₂ → B₂} {Φ₁' : A₁' → B₁'} {Φ₂' : A₂' → B₂'}
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eA' : A₁' ≃ A₂') (eB' : B₁' ≃ B₂')
    (h₁₂ : ∀ x, Φ₂ (eA x) = eB (Φ₁ x)) (h₁₂' : ∀ x', Φ₂' (eA' x') = eB' (Φ₁' x')) :
    IsRetractOf Φ₁ Φ₁' ↔ IsRetractOf Φ₂ Φ₂' :=
  ⟨fun h ↦ (IsRetractOf.of_equiv eA.symm eB.symm (equiv_intertwine_symm eA eB h₁₂)).trans
      (h.trans (IsRetractOf.of_equiv eA' eB' h₁₂')),
    fun h ↦ (IsRetractOf.of_equiv eA eB h₁₂).trans
      (h.trans (IsRetractOf.of_equiv eA'.symm eB'.symm (equiv_intertwine_symm eA' eB' h₁₂')))⟩

end Preorder

section Transfer

variable {A B A' B' : Type*}

/-- Half-retract transfer of injectivity: if `a : A → A'` has a left inverse `c : A' → A` and
`Φ' (a z) = b (Φ z)` for all `z`, then injectivity of `Φ'` implies injectivity of `Φ`. -/
theorem injective_of_retract {Φ : A → B} {Φ' : A' → B'} {a : A → A'} {c : A' → A} {b : B → B'}
    (hΦ' : Injective Φ') (ha : ∀ z, Φ' (a z) = b (Φ z)) (hc : LeftInverse c a) :
    Injective Φ := by
  intro x₁ x₂ h
  have ha_eq : a x₁ = a x₂ := hΦ' <| (ha x₁).trans ((congrArg b h).trans (ha x₂).symm)
  rw [← hc x₁, ← hc x₂, ha_eq]

/-- Half-retract transfer of surjectivity: if `b : B → B'` has a left inverse `d : B' → B` and
`Φ (c z') = d (Φ' z')` for all `z'`, then surjectivity of `Φ'` implies surjectivity of `Φ`. -/
theorem surjective_of_retract {Φ : A → B} {Φ' : A' → B'} {c : A' → A} {b : B → B'} {d : B' → B}
    (hΦ' : Surjective Φ') (hb : ∀ z', Φ (c z') = d (Φ' z')) (hd : LeftInverse d b) :
    Surjective Φ := by
  intro y
  obtain ⟨x', hx'⟩ := hΦ' (b y)
  exact ⟨c x', by rw [hb, hx', hd]⟩

/-- If `Φ` is a retract of an injective map `Φ'`, then `Φ` is injective. -/
theorem IsRetractOf.injective {Φ : A → B} {Φ' : A' → B'} (h : IsRetractOf Φ Φ')
    (hΦ' : Injective Φ') : Injective Φ := by
  rcases h with ⟨a, c, b, _, hc, _, ha, _⟩
  exact injective_of_retract hΦ' ha hc

/-- If `Φ` is a retract of a surjective map `Φ'`, then `Φ` is surjective. -/
theorem IsRetractOf.surjective {Φ : A → B} {Φ' : A' → B'} (h : IsRetractOf Φ Φ')
    (hΦ' : Surjective Φ') : Surjective Φ := by
  rcases h with ⟨_, c, b, d, _, hd, _, hb⟩
  exact surjective_of_retract hΦ' hb hd

/-- If `Φ` is a retract of a bijective map `Φ'`, then `Φ` is bijective. -/
theorem IsRetractOf.bijective {Φ : A → B} {Φ' : A' → B'} (h : IsRetractOf Φ Φ')
    (hΦ' : Bijective Φ') : Bijective Φ := by
  rcases h with ⟨a, c, b, d, hc, hd, ha, hb⟩
  exact _root_.Function.bijective_of_retract hΦ' ha hb hc hd

end Transfer

section Idempotents

variable {A B A' B' : Type*}

/-- If `c : A' → A` is a left inverse of `a : A → A'`, then `a ∘ c : A' → A'` is idempotent. -/
theorem LeftInverse.comp_idempotent {a : A → A'} {c : A' → A} (hc : LeftInverse c a) :
    (a ∘ c) ∘ (a ∘ c) = a ∘ c := by
  ext x'
  simp only [comp_apply, hc (c x')]

/-- For retract maps `(a, c, b, d)` from `Φ : A → B` to `Φ' : A' → B'`, the composites `a ∘ c`
and `b ∘ d` are idempotent and `b ∘ d` fixes `Φ' (a x)` for every `x : A`. -/
theorem retract_idempotent_intertwine {Φ : A → B} {Φ' : A' → B'} {a : A → A'} {c : A' → A}
    {b : B → B'} {d : B' → B} (hc : LeftInverse c a) (hd : LeftInverse d b)
    (ha : ∀ z, Φ' (a z) = b (Φ z)) :
    (a ∘ c) ∘ (a ∘ c) = a ∘ c ∧ (b ∘ d) ∘ (b ∘ d) = b ∘ d ∧
      ∀ x, (b ∘ d) (Φ' (a x)) = Φ' (a x) :=
  ⟨LeftInverse.comp_idempotent hc, LeftInverse.comp_idempotent hd,
    fun x ↦ by rw [comp_apply, ha x, hd (Φ x)]⟩

/-- Unpacks `PaperLib.Function.IsRetractOf` to produce idempotent projections on `A'` and `B'`
intertwined by `Φ'` on the image of the domain section. -/
theorem IsRetractOf.exists_idempotent_intertwine {Φ : A → B} {Φ' : A' → B'}
    (h : IsRetractOf Φ Φ') :
    ∃ (a : A → A') (p : A' → A') (q : B' → B'),
      Injective a ∧ p ∘ p = p ∧ q ∘ q = q ∧ ∀ x, q (Φ' (a x)) = Φ' (a x) := by
  rcases h with ⟨a, c, b, d, hc, hd, ha, _⟩
  obtain ⟨hp, hq, hint⟩ := retract_idempotent_intertwine hc hd ha
  exact ⟨a, a ∘ c, b ∘ d, hc.injective, hp, hq, hint⟩

end Idempotents

section Counterexample

/-- On a nontrivial type `X`, no constant self-map is a retract of `id`. -/
theorem not_isRetractOf_const_id {X : Type*} [Nontrivial X] (x₀ : X) :
    ¬ IsRetractOf (fun _ : X ↦ x₀) (id : X → X) :=
  fun h ↦ not_injective_const (h.injective injective_id)

-- Positive and negative non-vacuity examples on arbitrary and nontrivial types.
example {X : Type*} : ∃ f : X → X, IsRetractOf f (id : X → X) :=
  ⟨id, isRetractOf_self id⟩

example {X : Type*} [Nontrivial X] : ∃ f : X → X, ¬ IsRetractOf f (id : X → X) := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨fun _ ↦ x₀, not_isRetractOf_const_id x₀⟩

end Counterexample

end PaperLib.Function
