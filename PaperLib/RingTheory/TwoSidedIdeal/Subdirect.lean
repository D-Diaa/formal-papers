/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import Mathlib.FieldTheory.Finite.Basic
import PaperLib.RingTheory.PowerSeries.Jacobson
import PaperLib.RingTheory.Semisimple.Homological
import PaperLib.RingTheory.SimpleRing.Primitive

/-!
# Subdirect Products of Rings, Birkhoff's Criterion, and Jacobson's $x^p = x$ Theorem

This module develops the theory of subdirect products of associative unital semirings and rings,
Birkhoff's ideal-intersection criterion for two-sided ideals, and Jacobson's subdirect product
representation theorem for characteristic-$p$ rings satisfying $x^p = x$, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Subdirect product embeddings (`Ring.IsSubdirectProduct`, `Ring.IsSubdirectProductOf`)**:
  a ring homomorphism `φ : R →+* Π i, F i` is a subdirect product if `φ` is injective and every
  coordinate projection `fun r ↦ φ r i` is surjective. A semiring `R : Type u` is a subdirect
  product of copies of `S` (`Ring.IsSubdirectProductOf R S`) if there exists an index type
  `ι : Type u` and a subdirect product homomorphism `R →+* (ι → S)`. We ship `_def`,
  `@[simp, grind =] _iff`, smallness-based universe reduction
  (`IsSubdirectProductOf.of_isSubdirectProduct`), invariance under ring isomorphisms
  (`RingEquiv.isSubdirectProductOf_iff`, `RingEquiv.isSubdirectProductOf_iff_right`),
  reflexivity (`isSubdirectProductOf_self`), transitivity, closure under binary and arbitrary
  direct products (`IsSubdirectProductOf.prod`, `IsSubdirectProductOf.pi`), and transfer of
  identities and reducedness.
- **Birkhoff's criterion (`TwoSidedIdeal`)**: for any family `I : ι → TwoSidedIdeal R`, the
  canonical map `TwoSidedIdeal.quotientToPi I : R ⧸ (⨅ i, I i) →+* ∀ i, R ⧸ I i` is always a
  subdirect product (`TwoSidedIdeal.isSubdirectProduct_quotientToPi`, and in particular when
  `⨅ i, I i = ⊥` via `TwoSidedIdeal.isSubdirectProduct_quotientToPi_of_iInf_eq_bot`), while
  `TwoSidedIdeal.piQuotientMk I : R →+* ∀ i, R ⧸ I i` is a subdirect product if and only if
  `⨅ i, I i = ⊥` (`TwoSidedIdeal.isSubdirectProduct_piQuotientMk_iff`).
- **Jacobson's $x^p = x$ subdirect representation
  (`Ring.isSubdirectProductOf_zmod_of_pow_eq_self`)**: for a prime `p ≥ 3`, any associative unital
  ring `R` satisfying `(p : R) = 0` and `∀ x : R, x ^ p = x` is a subdirect product of copies of
  `ZMod p` (and in particular commutative). For nontrivial `R`, von Neumann regularity gives
  `Ring.jacobson R = ⊥`, so the annihilators `P M = (Module.annihilator R (R ⧸ M.1)).toTwoSided`
  over maximal left ideals satisfy `⨅ M, P M = ⊥`; each primitive quotient `S := R ⧸ P M` is a
  prime reduced ring with every nonzero element satisfying `x ^ (p - 1) = 1`, hence has no zero
  divisors and is isomorphic to `ZMod p` by evaluating `X ^ p - X = ∏ k : ZMod p, (X - C k)`.
- **Concrete `[Nontrivial]` positive and negative witnesses** on `ZMod 3 × ZMod 3`, `ℕ → ZMod 3`,
  `ZMod 9`, and `ZMod 2`.

## Main definitions

* `Ring.IsSubdirectProduct`, `Ring.IsSubdirectProductOf`,
  `Ring.ringEquivZModOfIsPrimeRingOfPowEqSelf`.

## Main results

* `Ring.isSubdirectProduct_def`, `Ring.isSubdirectProduct_iff`,
  `Ring.IsSubdirectProduct.postcomp_ringEquiv`, `Ring.IsSubdirectProduct.comp_ringEquiv`,
  `Ring.IsSubdirectProduct.isReduced`.
* `Ring.isSubdirectProductOf_def`, `Ring.isSubdirectProductOf_iff`,
  `Ring.IsSubdirectProductOf.of_isSubdirectProduct`, `RingEquiv.isSubdirectProductOf_iff`,
  `RingEquiv.isSubdirectProductOf_iff_right`, `Ring.isSubdirectProductOf_self`,
  `Ring.IsSubdirectProductOf.prod`, `Ring.IsSubdirectProductOf.pi`,
  `Ring.IsSubdirectProductOf.trans`.
* `TwoSidedIdeal.isSubdirectProduct_quotientToPi`,
  `TwoSidedIdeal.isSubdirectProduct_quotientToPi_of_iInf_eq_bot`,
  `TwoSidedIdeal.isSubdirectProduct_piQuotientMk_iff`,
  `TwoSidedIdeal.isSubdirectProduct_piQuotientMk_of_iInf_eq_bot`,
  `TwoSidedIdeal.isSubdirectProductOf_of_iInf_eq_bot`.
* `Ring.isSubdirectProductOf_zmod_of_pow_eq_self`, `Ring.mul_comm_of_pow_eq_self`.
* `Ring.isSubdirectProductOf_zmod_three_prod`, `Ring.isSubdirectProductOf_nat_fun_zmod_three`,
  `Ring.not_isSubdirectProductOf_zmod_nine_zmod_three`,
  `Ring.not_isSubdirectProductOf_zmod_two_zmod_three`.

## References

* G. Birkhoff, *Subdirect unions in universal algebra*, Bull. Amer. Math. Soc. 50 (1944),
  764–768, doi:10.1090/s0002-9904-1944-08235-9.
* N. Jacobson, *Structure of Rings*, Amer. Math. Soc. Colloq. Publ., vol. 37, Providence, RI,
  1956.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Grad. Texts in Math., vol. 131,
  Springer, New York, 2001, doi:10.1007/978-1-4419-8616-0.

## Tags

subdirect product, Birkhoff criterion, Jacobson theorem, prime ring, two-sided ideal
-/

public section

universe u v w u' v'

/-! ### 1. Subdirect products of semirings and closure properties -/

namespace Ring

section SubdirectDefs

variable {R : Type u} [Semiring R] {ι : Type v} (F : ι → Type w) [∀ i, Semiring (F i)]

/-- A unital semiring homomorphism `φ : R →+* Π i, F i` exhibits `R` as a *subdirect product*
of the family `(F i)_{i : ι}` if `φ` is injective and each coordinate projection
`fun r ↦ φ r i` is surjective. -/
@[expose] def IsSubdirectProduct (φ : R →+* Π i, F i) : Prop :=
  Function.Injective φ ∧ ∀ i, Function.Surjective (fun r ↦ φ r i)

/-- Definitional unfolding of `Ring.IsSubdirectProduct`. -/
theorem isSubdirectProduct_def (φ : R →+* Π i, F i) :
    IsSubdirectProduct F φ =
      (Function.Injective φ ∧ ∀ i, Function.Surjective (fun r ↦ φ r i)) :=
  rfl

variable {F} in
/-- Equivalence characterization of `Ring.IsSubdirectProduct`. -/
@[simp, grind =]
theorem isSubdirectProduct_iff (φ : R →+* Π i, F i) :
    IsSubdirectProduct F φ ↔
      Function.Injective φ ∧ ∀ i, Function.Surjective (fun r ↦ φ r i) :=
  Iff.rfl

variable {F} in
/-- A subdirect product homomorphism is injective. -/
theorem IsSubdirectProduct.injective {φ : R →+* Π i, F i} (hφ : IsSubdirectProduct F φ) :
    Function.Injective φ :=
  hφ.1

variable {F} in
/-- Every coordinate projection of a subdirect product homomorphism is surjective. -/
theorem IsSubdirectProduct.surjective_eval {φ : R →+* Π i, F i} (hφ : IsSubdirectProduct F φ)
    (i : ι) : Function.Surjective (fun r ↦ φ r i) :=
  hφ.2 i

variable {F} in
/-- Every bundled coordinate projection `(Pi.evalRingHom F i).comp φ` of a subdirect product is
surjective. -/
theorem IsSubdirectProduct.surjective_comp_eval {φ : R →+* Π i, F i}
    (hφ : IsSubdirectProduct F φ) (i : ι) :
    Function.Surjective ((Pi.evalRingHom F i).comp φ) :=
  hφ.2 i

variable {F} in
/-- Postcomposing a subdirect product `φ : R →+* Π i, F i` with coordinatewise ring isomorphisms
`e : ∀ i, F i ≃+* G i` yields a subdirect product in `Π i, G i`. -/
theorem IsSubdirectProduct.postcomp_ringEquiv {G : ι → Type u'} [∀ i, Semiring (G i)]
    {φ : R →+* Π i, F i} (hφ : IsSubdirectProduct F φ) (e : ∀ i, F i ≃+* G i) :
    IsSubdirectProduct G
      (RingHom.pi fun i ↦ (e i).toRingHom.comp ((Pi.evalRingHom F i).comp φ)) := by
  refine ⟨fun r₁ r₂ h ↦ hφ.1 (funext fun i ↦ (e i).injective (congr_fun h i)), fun i y ↦ ?_⟩
  obtain ⟨r, hr⟩ := hφ.2 i ((e i).symm y)
  exact ⟨r, by simp [hr]⟩

variable {F} in
/-- Precomposing a subdirect product `φ : R →+* Π i, F i` with a ring isomorphism `e : R' ≃+* R`
yields a subdirect product from `R'`. -/
theorem IsSubdirectProduct.comp_ringEquiv {R' : Type u'} [Semiring R'] (e : R' ≃+* R)
    {φ : R →+* Π i, F i} (hφ : IsSubdirectProduct F φ) :
    IsSubdirectProduct F (φ.comp e.toRingHom) :=
  ⟨hφ.1.comp e.injective, fun i ↦ (hφ.2 i).comp e.surjective⟩

variable {F} in
/-- If `R` embeds subdirectly into `Π i, F i` and every `F i` satisfies `y ^ n = y`, then `R`
satisfies `x ^ n = x`. -/
theorem IsSubdirectProduct.forall_pow_eq_self {φ : R →+* Π i, F i}
    (hφ : IsSubdirectProduct F φ) {n : ℕ} (hpow : ∀ i (y : F i), y ^ n = y) (x : R) :
    x ^ n = x :=
  hφ.1 (funext fun i ↦ by simpa [map_pow] using hpow i (φ x i))

variable {F} in
/-- If `R` embeds subdirectly into `Π i, F i` and `(n : F i) = 0` for all `i`, then
`(n : R) = 0`. -/
theorem IsSubdirectProduct.natCast_eq_zero {φ : R →+* Π i, F i}
    (hφ : IsSubdirectProduct F φ) {n : ℕ} (hcast : ∀ i, (n : F i) = 0) :
    (n : R) = 0 :=
  hφ.1 (funext fun i ↦ by simpa [map_natCast] using hcast i)

variable {F} in
/-- If `R` embeds subdirectly into a product of reduced semirings, then `R` is reduced. -/
theorem IsSubdirectProduct.isReduced {φ : R →+* Π i, F i} (hφ : IsSubdirectProduct F φ)
    [∀ i, IsReduced (F i)] : IsReduced R :=
  isReduced_of_injective φ hφ.1

/-- If `R` embeds subdirectly into a product of commutative semirings, then `R` is commutative. -/
theorem IsSubdirectProduct.mul_comm {G : ι → Type w} [∀ i, CommSemiring (G i)]
    {φ : R →+* Π i, G i} (hφ : IsSubdirectProduct G φ) (x y : R) :
    x * y = y * x :=
  hφ.1 (funext fun i ↦ by simp [_root_.mul_comm])

end SubdirectDefs

section SubdirectOf

/-- A semiring `R : Type u` is a *subdirect product of copies of `S`* if there exist an index type
`ι : Type u` and a subdirect product homomorphism `φ : R →+* (ι → S)`. -/
@[expose] def IsSubdirectProductOf (R : Type u) (S : Type v) [Semiring R] [Semiring S] : Prop :=
  ∃ (ι : Type u) (φ : R →+* (ι → S)), IsSubdirectProduct (fun _ : ι ↦ S) φ

/-- Definitional unfolding of `Ring.IsSubdirectProductOf`. -/
theorem isSubdirectProductOf_def (R : Type u) (S : Type v) [Semiring R] [Semiring S] :
    IsSubdirectProductOf R S =
      ∃ (ι : Type u) (φ : R →+* (ι → S)), IsSubdirectProduct (fun _ : ι ↦ S) φ :=
  rfl

/-- Equivalence characterization of `Ring.IsSubdirectProductOf`. -/
@[simp, grind =]
theorem isSubdirectProductOf_iff {R : Type u} {S : Type v} [Semiring R] [Semiring S] :
    IsSubdirectProductOf R S ↔
      ∃ (ι : Type u) (φ : R →+* (ι → S)),
        Function.Injective φ ∧ ∀ i, Function.Surjective (fun r ↦ φ r i) :=
  Iff.rfl

/-- Every subsingleton semiring `R` is trivially a subdirect product of copies of any semiring `S`
(indexed by `PEmpty.{u + 1}`). -/
theorem isSubdirectProductOf_of_subsingleton {R : Type u} (S : Type v) [Semiring R] [Semiring S]
    [Subsingleton R] : IsSubdirectProductOf R S :=
  ⟨PEmpty.{u + 1}, RingHom.pi fun i ↦ PEmpty.elim i,
    fun a b _ ↦ Subsingleton.elim a b, fun i ↦ PEmpty.elim i⟩

/-- Any subdirect product embedding `φ : R →+* (ι → S)` indexed by an arbitrary universe `w`
descends to a `Type u`-indexed witness for `Ring.IsSubdirectProductOf R S`. -/
theorem IsSubdirectProductOf.of_isSubdirectProduct {R : Type u} {S : Type v} {ι : Type w}
    [Semiring R] [Semiring S] {φ : R →+* (ι → S)}
    (hφ : IsSubdirectProduct (fun _ : ι ↦ S) φ) : IsSubdirectProductOf R S := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hS_small : Small.{u} S := small_of_surjective (hφ.2 i₀)
    have hHom_small : Small.{u} (R →+* S) := small_of_injective DFunLike.coe_injective
    let J : Set (R →+* S) := Set.range fun i : ι ↦ (Pi.evalRingHom (fun _ : ι ↦ S) i).comp φ
    have hJ_small : Small.{u} J := small_subset (Set.subset_univ J)
    let ι' : Type u := Shrink.{u} J
    let ψ : R →+* (ι' → S) := RingHom.pi fun j' ↦ ((equivShrink J).symm j').1
    refine ⟨ι', ψ, fun r₁ r₂ h ↦ hφ.1 (funext fun i ↦ ?_), fun j' y ↦ ?_⟩
    · let fi : R →+* S := (Pi.evalRingHom (fun _ : ι ↦ S) i).comp φ
      have hj := congr_fun h (equivShrink J ⟨fi, ⟨i, rfl⟩⟩)
      simpa [ψ, fi] using hj
    · obtain ⟨i, hi⟩ := ((equivShrink J).symm j').2
      obtain ⟨r, hr⟩ := hφ.2 i y
      exact ⟨r, by simpa [ψ, ← hi] using hr⟩
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hSub : Subsingleton R := Function.Injective.subsingleton hφ.1
    exact isSubdirectProductOf_of_subsingleton S

/-- Every semiring `R` is a subdirect product of copies of itself (indexed by `PUnit.{u + 1}`). -/
theorem isSubdirectProductOf_self (R : Type u) [Semiring R] : IsSubdirectProductOf R R :=
  ⟨PUnit.{u + 1}, RingHom.pi fun _ ↦ RingHom.id R,
    fun _ _ h ↦ congr_fun h PUnit.unit, fun _ s ↦ ⟨s, rfl⟩⟩

/-- Binary direct products preserve `Ring.IsSubdirectProductOf`. -/
theorem IsSubdirectProductOf.prod {R₁ : Type u} {R₂ : Type w} {S : Type v}
    [Semiring R₁] [Semiring R₂] [Semiring S]
    (h₁ : IsSubdirectProductOf R₁ S) (h₂ : IsSubdirectProductOf R₂ S) :
    IsSubdirectProductOf (R₁ × R₂) S := by
  obtain ⟨ι₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨ι₂, φ₂, hφ₂⟩ := h₂
  let ψ : R₁ × R₂ →+* (ι₁ ⊕ ι₂ → S) :=
    RingHom.pi (Sum.elim (fun i₁ ↦ (Pi.evalRingHom _ i₁).comp (φ₁.comp (RingHom.fst R₁ R₂)))
      (fun i₂ ↦ (Pi.evalRingHom _ i₂).comp (φ₂.comp (RingHom.snd R₁ R₂))))
  refine ⟨ι₁ ⊕ ι₂, ψ, fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ ?_, fun k s ↦ ?_⟩
  · have ha : a₁ = b₁ := hφ₁.1 (funext fun i₁ ↦ congr_fun h (Sum.inl i₁))
    have hb : a₂ = b₂ := hφ₂.1 (funext fun i₂ ↦ congr_fun h (Sum.inr i₂))
    exact Prod.ext ha hb
  · cases k with
    | inl i₁ =>
      obtain ⟨r₁, hr₁⟩ := hφ₁.2 i₁ s
      exact ⟨(r₁, 0), hr₁⟩
    | inr i₂ =>
      obtain ⟨r₂, hr₂⟩ := hφ₂.2 i₂ s
      exact ⟨(0, r₂), hr₂⟩

/-- Arbitrary indexed direct products preserve `Ring.IsSubdirectProductOf`. -/
theorem IsSubdirectProductOf.pi {κ : Type w} {R : κ → Type u} {S : Type v}
    [∀ k, Semiring (R k)] [Semiring S] (h : ∀ k, IsSubdirectProductOf (R k) S) :
    IsSubdirectProductOf (∀ k, R k) S := by
  classical
  choose ι φ hφ using h
  let ψ : (∀ k, R k) →+* ((Σ k, ι k) → S) :=
    RingHom.pi fun ⟨k, i⟩ ↦ (Pi.evalRingHom _ i).comp ((φ k).comp (Pi.evalRingHom R k))
  refine ⟨Σ k, ι k, ψ, fun f g hfg ↦ funext fun k ↦ ?_, fun ⟨k, i⟩ s ↦ ?_⟩
  · exact (hφ k).1 (funext fun i ↦ congr_fun hfg ⟨k, i⟩)
  · obtain ⟨r, hr⟩ := (hφ k).2 i s
    refine ⟨Function.update 0 k r, ?_⟩
    simpa [ψ] using hr

/-- Transitivity of `Ring.IsSubdirectProductOf`. -/
theorem IsSubdirectProductOf.trans {R : Type u} {T : Type w} {S : Type v}
    [Semiring R] [Semiring T] [Semiring S]
    (h₁ : IsSubdirectProductOf R T) (h₂ : IsSubdirectProductOf T S) :
    IsSubdirectProductOf R S := by
  obtain ⟨ι₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨ι₂, φ₂, hφ₂⟩ := h₂
  let ψ : R →+* (ι₁ × ι₂ → S) :=
    RingHom.pi fun ⟨i₁, i₂⟩ ↦
      (Pi.evalRingHom _ i₂).comp (φ₂.comp ((Pi.evalRingHom _ i₁).comp φ₁))
  refine IsSubdirectProductOf.of_isSubdirectProduct (φ := ψ) ⟨fun a b hab ↦ ?_, fun ⟨i₁, i₂⟩ s ↦ ?_⟩
  · refine hφ₁.1 (funext fun i₁ ↦ hφ₂.1 (funext fun i₂ ↦ congr_fun hab (i₁, i₂)))
  · obtain ⟨t, ht⟩ := hφ₂.2 i₂ s
    obtain ⟨r, hr⟩ := hφ₁.2 i₁ t
    exact ⟨r, by simpa [ψ, hr] using ht⟩

/-- If `R` is a subdirect product of copies of `S` and `S` satisfies `y ^ n = y`, then `R`
satisfies `x ^ n = x`. -/
theorem IsSubdirectProductOf.forall_pow_eq_self {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (h : IsSubdirectProductOf R S) {n : ℕ} (hpow : ∀ y : S, y ^ n = y) (x : R) :
    x ^ n = x :=
  let ⟨_, _, hφ⟩ := h
  hφ.forall_pow_eq_self (fun _ ↦ hpow) x

/-- If `R` is a subdirect product of copies of `S` and `(n : S) = 0`, then `(n : R) = 0`. -/
theorem IsSubdirectProductOf.natCast_eq_zero {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (h : IsSubdirectProductOf R S) {n : ℕ} (hcast : (n : S) = 0) :
    (n : R) = 0 :=
  let ⟨_, _, hφ⟩ := h
  hφ.natCast_eq_zero (fun _ ↦ hcast)

/-- If `R` is a subdirect product of copies of a reduced semiring `S`, then `R` is reduced. -/
theorem IsSubdirectProductOf.isReduced {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (h : IsSubdirectProductOf R S) [IsReduced S] : IsReduced R :=
  let ⟨_, _, hφ⟩ := h
  hφ.isReduced

/-- If `R` is a subdirect product of copies of a commutative semiring `S`, then `R` is
commutative. -/
theorem IsSubdirectProductOf.mul_comm {R : Type u} {S : Type v} [Semiring R] [CommSemiring S]
    (h : IsSubdirectProductOf R S) (x y : R) : x * y = y * x :=
  let ⟨_, _, hφ⟩ := h
  hφ.mul_comm x y

end SubdirectOf

end Ring

section RingEquivSubdirect

/-- Semiring isomorphisms preserve and reflect `Ring.IsSubdirectProductOf` in the source. -/
theorem RingEquiv.isSubdirectProductOf_iff {R : Type u} {R' : Type w} {S : Type v}
    [Semiring R] [Semiring R'] [Semiring S] (e : R ≃+* R') :
    Ring.IsSubdirectProductOf R S ↔ Ring.IsSubdirectProductOf R' S := by
  refine ⟨fun ⟨_, _, hφ⟩ ↦ ?_, fun ⟨_, _, hφ⟩ ↦ ?_⟩
  · exact Ring.IsSubdirectProductOf.of_isSubdirectProduct (hφ.comp_ringEquiv e.symm)
  · exact Ring.IsSubdirectProductOf.of_isSubdirectProduct (hφ.comp_ringEquiv e)

/-- Semiring isomorphisms preserve and reflect `Ring.IsSubdirectProductOf` in the factor. -/
theorem RingEquiv.isSubdirectProductOf_iff_right {R : Type u} {S : Type v} {S' : Type w}
    [Semiring R] [Semiring S] [Semiring S'] (e : S ≃+* S') :
    Ring.IsSubdirectProductOf R S ↔ Ring.IsSubdirectProductOf R S' := by
  refine ⟨fun ⟨_, _, hφ⟩ ↦ ?_, fun ⟨_, _, hφ⟩ ↦ ?_⟩
  · exact Ring.IsSubdirectProductOf.of_isSubdirectProduct (hφ.postcomp_ringEquiv fun _ ↦ e)
  · exact Ring.IsSubdirectProductOf.of_isSubdirectProduct (hφ.postcomp_ringEquiv fun _ ↦ e.symm)

end RingEquivSubdirect

/-! ### 2. Birkhoff's criterion for two-sided ideals -/

namespace TwoSidedIdeal

section Birkhoff

variable {R : Type u} [Ring R]

/-- For any family of two-sided ideals `I : ι → TwoSidedIdeal R`, the canonical quotient map
`TwoSidedIdeal.quotientToPi I : R ⧸ (⨅ i, I i) →+* ∀ i, R ⧸ I i` is a subdirect product. -/
theorem isSubdirectProduct_quotientToPi {ι : Type v} (I : ι → TwoSidedIdeal R) :
    Ring.IsSubdirectProduct (fun i ↦ R ⧸ I i) (quotientToPi I) := by
  refine ⟨quotientToPi_injective I, fun i y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective (I i) y
  exact ⟨Quotient.mk (⨅ i, I i) a, quotientToPi_mk_apply I a i⟩

/-- **Birkhoff's subdirect product criterion (`quotientToPi` form)**: whenever `⨅ i, I i = ⊥`,
`TwoSidedIdeal.quotientToPi I` is a subdirect product embedding of `R ⧸ (⨅ i, I i)` into
`∀ i, R ⧸ I i`. -/
theorem isSubdirectProduct_quotientToPi_of_iInf_eq_bot {ι : Type v} (I : ι → TwoSidedIdeal R)
    (h : ⨅ i, I i = ⊥) :
    Ring.IsSubdirectProduct (fun i ↦ R ⧸ I i) (quotientToPi I) := by
  refine ⟨?_, fun i y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    refine Quotient.forall.mpr fun a ha ↦ ?_
    have ha' : a ∈ ⨅ i, I i := (mem_iInf R).mpr fun i ↦
      Quotient.eq_zero_iff_mem.mp (by simpa using congr_fun ha i)
    rw [h, mem_bot] at ha'
    rw [ha', map_zero]
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective (I i) y
    exact ⟨Quotient.mk (⨅ i, I i) a, quotientToPi_mk_apply I a i⟩

/-- **Birkhoff's subdirect product criterion (`piQuotientMk` equivalence)**: `piQuotientMk I`
exhibits `R` as a subdirect product of `∀ i, R ⧸ I i` if and only if `⨅ i, I i = ⊥`. -/
theorem isSubdirectProduct_piQuotientMk_iff {ι : Type v} (I : ι → TwoSidedIdeal R) :
    Ring.IsSubdirectProduct (fun i ↦ R ⧸ I i) (piQuotientMk I) ↔ ⨅ i, I i = ⊥ := by
  rw [Ring.isSubdirectProduct_iff, injective_iff_map_eq_zero]
  refine (and_iff_left fun i y ↦ ?_).trans ?_
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective (I i) y
    exact ⟨a, piQuotientMk_apply I a i⟩
  · simp only [funext_iff, piQuotientMk_apply, Pi.zero_apply, Quotient.eq_zero_iff_mem,
      ← mem_iInf R, eq_bot_iff, IsConcreteLE.le_iff, mem_bot]

/-- If `⨅ i, I i = ⊥`, then `TwoSidedIdeal.piQuotientMk I` exhibits `R` as a subdirect product of
`∀ i, R ⧸ I i`. -/
theorem isSubdirectProduct_piQuotientMk_of_iInf_eq_bot {ι : Type v} {I : ι → TwoSidedIdeal R}
    (h : ⨅ i, I i = ⊥) :
    Ring.IsSubdirectProduct (fun i ↦ R ⧸ I i) (piQuotientMk I) :=
  (isSubdirectProduct_piQuotientMk_iff I).mpr h

/-- If a family of two-sided ideals `I : ι → TwoSidedIdeal R` satisfies `⨅ i, I i = ⊥` and each
quotient `R ⧸ I i` is isomorphic to `S`, then `Ring.IsSubdirectProductOf R S`. -/
theorem isSubdirectProductOf_of_iInf_eq_bot {ι : Type w} {I : ι → TwoSidedIdeal R}
    {S : Type v} [Ring S] (h : ⨅ i, I i = ⊥) (e : ∀ i, R ⧸ I i ≃+* S) :
    Ring.IsSubdirectProductOf R S :=
  Ring.IsSubdirectProductOf.of_isSubdirectProduct
    ((isSubdirectProduct_piQuotientMk_of_iInf_eq_bot h).postcomp_ringEquiv e)

end Birkhoff

end TwoSidedIdeal

/-! ### 3. Jacobson's $x^p = x$ subdirect product theorem -/

namespace Ring

section JacobsonPowEqSelf

open scoped Polynomial

private lemma isVonNeumannRegular_of_pow_eq_self {R : Type u} [Ring R] {p : ℕ} (hp : 2 ≤ p)
    (hpow : ∀ x : R, x ^ p = x) : Ring.IsVonNeumannRegular R := by
  rw [Ring.isVonNeumannRegular_iff]
  intro a
  refine ⟨a ^ (p - 2), ?_⟩
  have hexp : 1 + (p - 2) + 1 = p := by omega
  calc
    a * a ^ (p - 2) * a = a ^ (1 + (p - 2) + 1) := by simp only [pow_add, pow_one]
    _ = a := by rw [hexp, hpow a]

private lemma pow_pred_eq_one_of_isPrimeRing {S : Type u} [Ring S] [IsPrimeRing S] {p : ℕ}
    (hp : 2 ≤ p) (hpow : ∀ x : S, x ^ p = x) {x : S} (hx : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  have h1 : 1 < p := lt_of_lt_of_le Nat.one_lt_two hp
  have hred : IsReduced S := (isReduced_iff_pow_one_lt p h1).mpr fun y hy ↦ (hpow y).symm.trans hy
  let e : S := x ^ (p - 1)
  have he_idem : IsIdempotentElem e := by
    change x ^ (p - 1) * x ^ (p - 1) = x ^ (p - 1)
    have hexp : (p - 1) + (p - 1) = p + (p - 2) := by omega
    have hexp' : 1 + (p - 2) = p - 1 := by omega
    calc
      x ^ (p - 1) * x ^ (p - 1) = x ^ (p + (p - 2)) := by rw [← pow_add, hexp]
      _ = x ^ (1 + (p - 2)) := by rw [pow_add, pow_add, pow_one, hpow x]
      _ = x ^ (p - 1) := by rw [hexp']
  have he_center : e ∈ Subring.center S := he_idem.mem_center_of_isReduced
  have hor : e = 0 ∨ 1 - e = 0 := by
    refine ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 e (1 - e) fun r ↦ ?_)
    have hcomm : e * r = r * e := (Subring.mem_center_iff.mp he_center r).symm
    calc
      e * r * (1 - e) = r * (e * (1 - e)) := by rw [hcomm, mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, he_idem.eq, sub_self, mul_zero]
  rcases hor with he0 | he1
  · exfalso
    apply hx
    calc
      x = x ^ (1 + (p - 1)) := by rw [show 1 + (p - 1) = p by omega, hpow x]
      _ = x * e := by rw [pow_add, pow_one]
      _ = 0 := by rw [he0, mul_zero]
  · exact (sub_eq_zero.mp he1).symm

private lemma noZeroDivisors_of_isPrimeRing_of_pow_eq_self {S : Type u} [Ring S] [IsPrimeRing S]
    {p : ℕ} (hp : 2 ≤ p) (hpow : ∀ x : S, x ^ p = x) : NoZeroDivisors S := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have ha1 : a ^ (p - 1) = 1 := pow_pred_eq_one_of_isPrimeRing hp hpow ha
    have hexp : (p - 2) + 1 = p - 1 := by omega
    calc
      b = a ^ (p - 1) * b := by rw [ha1, one_mul]
      _ = a ^ (p - 2) * (a * b) := by rw [← hexp, pow_add, pow_one, mul_assoc]
      _ = 0 := by rw [hab, mul_zero]

/-- Any prime ring `S` of prime characteristic `p ≥ 3` satisfying `∀ x : S, x ^ p = x` is
canonically isomorphic to `ZMod p`. -/
noncomputable def ringEquivZModOfIsPrimeRingOfPowEqSelf {S : Type u} [Ring S] [IsPrimeRing S]
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hchar : (p : S) = 0) (hpow : ∀ x : S, x ^ p = x) :
    S ≃+* ZMod p := by
  have hp2 : 2 ≤ p := Nat.le_of_succ_le hp
  have hp1 : 1 < p := lt_of_lt_of_le Nat.one_lt_two hp2
  have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcharS : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hchar
  have hnzd : NoZeroDivisors S := noZeroDivisors_of_isPrimeRing_of_pow_eq_self hp2 hpow
  let i : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
  have hi_comm : ∀ (c : ZMod p) (x : S), i c * x = x * i c := fun c x ↦ by
    rw [← ZMod.natCast_zmod_val c, map_natCast]
    exact (Nat.cast_commute c.val x).eq
  let _ : Algebra (ZMod p) S := i.toAlgebra' hi_comm
  have hi_surj : Function.Surjective i := by
    intro a
    have hsplit : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Splits :=
      Polynomial.splits_X_pow_char_sub_X (ZMod p) p
    have hmonic : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Monic :=
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hp1)
    have hroots : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots = Finset.univ.val := by
      simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    have hpoly :
        (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]) =
          ((Finset.univ : Finset (ZMod p)).toList.map
            fun k : ZMod p ↦ Polynomial.X - Polynomial.C k).prod := by
      calc
        (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X])
          = ((Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots.map
              (Polynomial.X - Polynomial.C ·)).prod := hsplit.eq_prod_roots_of_monic hmonic
        _ = ∏ k : ZMod p, (Polynomial.X - Polynomial.C k) := by rw [hroots]; rfl
        _ = ((Finset.univ : Finset (ZMod p)).toList.map
              fun k : ZMod p ↦ Polynomial.X - Polynomial.C k).prod :=
            (Finset.prod_map_toList Finset.univ _).symm
    have hprod_zero :
        ((Finset.univ : Finset (ZMod p)).toList.map fun k : ZMod p ↦ a - i k).prod = 0 := by
      calc
        ((Finset.univ : Finset (ZMod p)).toList.map fun k : ZMod p ↦ a - i k).prod
          = Polynomial.aeval a (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]) := by
            rw [hpoly, map_list_prod, List.map_map]
            refine (congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)).symm
            simp [RingHom.algebraMap_toAlgebra']
        _ = 0 := by rw [map_sub, map_pow, Polynomial.aeval_X, hpow a, sub_self]
    rw [List.prod_eq_zero_iff, List.mem_map] at hprod_zero
    obtain ⟨k, _, hk⟩ := hprod_zero
    exact ⟨k, (sub_eq_zero.mp hk).symm⟩
  exact (RingEquiv.ofBijective i ⟨ZMod.castHom_injective S, hi_surj⟩).symm

/-- Evaluating `(ringEquivZModOfIsPrimeRingOfPowEqSelf p hp hchar hpow).symm` sends
`k : ZMod p` to `ZMod.cast k : S`. -/
@[simp]
theorem ringEquivZModOfIsPrimeRingOfPowEqSelf_symm_apply
    {S : Type u} [Ring S] [IsPrimeRing S] (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hchar : (p : S) = 0) (hpow : ∀ x : S, x ^ p = x) (k : ZMod p) :
    (ringEquivZModOfIsPrimeRingOfPowEqSelf p hp hchar hpow).symm k = ZMod.cast k := by
  dsimp only [ringEquivZModOfIsPrimeRingOfPowEqSelf]
  rfl

/-- Evaluating `ringEquivZModOfIsPrimeRingOfPowEqSelf p hp hchar hpow` on `ZMod.cast k`
returns `k : ZMod p`. -/
@[simp]
theorem ringEquivZModOfIsPrimeRingOfPowEqSelf_apply_cast
    {S : Type u} [Ring S] [IsPrimeRing S] (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hchar : (p : S) = 0) (hpow : ∀ x : S, x ^ p = x) (k : ZMod p) :
    ringEquivZModOfIsPrimeRingOfPowEqSelf p hp hchar hpow (ZMod.cast k) = k := by
  rw [← ringEquivZModOfIsPrimeRingOfPowEqSelf_symm_apply p hp hchar hpow k,
    RingEquiv.apply_symm_apply]

/-- **Jacobson's $x^p = x$ subdirect product theorem**: for any prime `p ≥ 3`, every associative
unital ring `R` of characteristic dividing `p` (`(p : R) = 0`) satisfying `∀ x : R, x ^ p = x` is
a subdirect product of copies of `ZMod p`. -/
theorem isSubdirectProductOf_zmod_of_pow_eq_self {R : Type u} [Ring R] (p : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hchar : (p : R) = 0) (hpow : ∀ x : R, x ^ p = x) :
    IsSubdirectProductOf R (ZMod p) := by
  by_cases hnt : Nontrivial R
  · have hvnr : Ring.IsVonNeumannRegular R :=
      isVonNeumannRegular_of_pow_eq_self (Nat.le_of_succ_le hp) hpow
    have hjac : Ring.jacobson R = ⊥ := Ring.IsVonNeumannRegular.jacobson_eq_bot
    let ι : Type u := {M : Ideal R // M.IsMaximal}
    let P : ι → TwoSidedIdeal R := fun M ↦ (Module.annihilator R (R ⧸ M.1)).toTwoSided
    have hiInf : ⨅ M : ι, P M = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [TwoSidedIdeal.mem_bot]
      have ha_jac : a ∈ Ring.jacobson R := by
        rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
        intro M hM
        have haP : a ∈ P ⟨M, hM⟩ := (TwoSidedIdeal.mem_iInf R).mp ha ⟨M, hM⟩
        rw [Ideal.mem_toTwoSided] at haP
        have h1 := Module.mem_annihilator.mp haP (Submodule.Quotient.mk (1 : R))
        change Submodule.Quotient.mk (a * 1) = (0 : R ⧸ M) at h1
        rwa [mul_one, Submodule.Quotient.mk_eq_zero M] at h1
      rwa [hjac, Submodule.mem_bot] at ha_jac
    have he : ∀ M : ι, (R ⧸ P M) ≃+* ZMod p := fun M ↦ by
      have hprim : (P M).asIdeal.IsPrimitive :=
        (Ideal.isPrimitive_iff_exists_isMaximal _).mpr ⟨M.1, M.2, (Ideal.asIdeal_toTwoSided _).symm⟩
      have hleftPrim : IsLeftPrimitiveRing (R ⧸ P M) :=
        (TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive (P M)).mpr hprim
      have hcharQ : (p : R ⧸ P M) = 0 := by
        rw [← map_natCast (TwoSidedIdeal.Quotient.mkRingHom (P M)), hchar, map_zero]
      have hpowQ : ∀ y : R ⧸ P M, y ^ p = y := fun y ↦ by
        obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (P M) y
        rw [← TwoSidedIdeal.Quotient.coe_mkRingHom (P M), ← map_pow, hpow x]
      exact ringEquivZModOfIsPrimeRingOfPowEqSelf p hp hcharQ hpowQ
    exact TwoSidedIdeal.isSubdirectProductOf_of_iInf_eq_bot hiInf he
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact isSubdirectProductOf_of_subsingleton (ZMod p)

/-- Any associative unital ring `R` of prime characteristic dividing `p ≥ 3` satisfying
`∀ x : R, x ^ p = x` is commutative. -/
theorem mul_comm_of_pow_eq_self {R : Type u} [Ring R] (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hchar : (p : R) = 0) (hpow : ∀ x : R, x ^ p = x) (x y : R) :
    x * y = y * x :=
  (isSubdirectProductOf_zmod_of_pow_eq_self p hp hchar hpow).mul_comm x y

end JacobsonPowEqSelf

/-! ### 4. Concrete nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness: `ZMod 3 × ZMod 3` is a subdirect product of copies of `ZMod 3`. -/
theorem isSubdirectProductOf_zmod_three_prod :
    IsSubdirectProductOf (ZMod 3 × ZMod 3) (ZMod 3) :=
  isSubdirectProductOf_zmod_of_pow_eq_self 3 (le_refl 3)
    (by decide : (3 : ZMod 3 × ZMod 3) = 0) fun x ↦ by
      rcases x with ⟨a, b⟩
      ext <;> revert a b <;> decide

/-- Infinite-product positive witness: `ℕ → ZMod 3` is a subdirect product of copies of
`ZMod 3`. -/
theorem isSubdirectProductOf_nat_fun_zmod_three :
    IsSubdirectProductOf (ℕ → ZMod 3) (ZMod 3) :=
  IsSubdirectProductOf.pi fun _ ↦ isSubdirectProductOf_self (ZMod 3)

/-- Negative `[Nontrivial]` witness: `ZMod 9` is not a subdirect product of copies of `ZMod 3`
(since `(3 : ZMod 3) = 0` whereas `(3 : ZMod 9) ≠ 0`). -/
theorem not_isSubdirectProductOf_zmod_nine_zmod_three :
    ¬ IsSubdirectProductOf (ZMod 9) (ZMod 3) := by
  intro h
  have h3 : (3 : ZMod 9) = 0 := h.natCast_eq_zero (by decide : (3 : ZMod 3) = 0)
  exact (by decide : (3 : ZMod 9) ≠ 0) h3

/-- Sharpness witness for the characteristic hypothesis `(p : R) = 0` in Jacobson's theorem:
`ZMod 2` satisfies `∀ x : ZMod 2, x ^ 3 = x`, yet is not a subdirect product of copies of
`ZMod 3`. -/
theorem not_isSubdirectProductOf_zmod_two_zmod_three :
    (∀ x : ZMod 2, x ^ 3 = x) ∧ ¬ IsSubdirectProductOf (ZMod 2) (ZMod 3) := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have h3 : (3 : ZMod 2) = 0 := h.natCast_eq_zero (by decide : (3 : ZMod 3) = 0)
  exact (by decide : (3 : ZMod 2) ≠ 0) h3

end Witnesses

end Ring
