/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.LeftAmple

/-!
# Translational Hulls of Semigroups and Inverse Semigroups

This module develops bitranslations and the translational hull $\Omega(S)$ of an arbitrary
semigroup $S$, together with the inverse monoid structure and bioperator calculus of $\Omega(S)$
when $S$ is an inverse semigroup, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bitranslations and translational hull (`PaperLib.Semigroup.TranslationalHull`)**:
   pairs of maps $\omega = (\lambda, \rho)$ on $S$ (written $\omega s = \lambda(s)$ and
   $s \omega = \rho(s)$) satisfying left-translation compatibility $\omega(s t) = (\omega s) t$,
   right-translation compatibility $(s t)\omega = s(t\omega)$, and the linking condition
   $s(\omega t) = (s\omega) t$.
2. **Monoid structure (`PaperLib.Semigroup.TranslationalHull.instMonoid`)**:
   composition $(\lambda_1, \rho_1)(\lambda_2, \rho_2) = (\lambda_1 \circ \lambda_2,
   \rho_2 \circ \rho_1)$ making $\Omega(S)$ a monoid.
3. **Inner bitranslations (`PaperLib.Semigroup.innerBitranslation`,
   `PaperLib.Semigroup.innerBitranslationHom`, `PaperLib.Semigroup.innerBitranslations`)**:
   the canonical homomorphism $\pi : S \to \Omega(S)$ sending
   $s \mapsto (t \mapsto s t, t \mapsto t s)$, ideal absorption $\omega \pi_s = \pi_{\omega s}$
   and $\pi_s \omega = \pi_{s \omega}$, and the two-sided ideal $\Pi(S) \subseteq \Omega(S)$.
4. **Inverse monoid structure on $\Omega(S)$
   (`PaperLib.Semigroup.TranslationalHull.instInverseMonoid`)**: for any inverse semigroup $S$,
   $\Omega(S)$ is an inverse monoid with involution
   $\omega^*(s) = (s^* \omega)^*$ and $s \omega^* = (\omega s^*)^*$, satisfying:
   - $\pi : S \to \Omega(S)$ is an injective homomorphism (so $S \simeq^* \Pi(S)$);
   - the left and right component projections $\omega \mapsto \omega.\mathrm{left}$ and
     $\omega \mapsto \omega.\mathrm{right}$ are injective on $\Omega(S)$;
   - $\omega e = e \omega \in E(S)$ for all $e \in E(S)$ and $\omega \in E(\Omega(S))$;
   - $(\omega a)^* = a^* \omega^*$ and $(a \omega)^* = \omega^* a^*$ for all $a \in S$ and
     $\omega \in \Omega(S)$.
5. **Congruence-respecting bitranslations
   (`PaperLib.Semigroup.TranslationalHull.RespectsCon`,
   `PaperLib.Semigroup.TranslationalHull.respectsConSubmonoid`,
   `PaperLib.Semigroup.TranslationalHull.descend`,
   `PaperLib.Semigroup.TranslationalHull.descendHom`)**:
   the submonoid (and inverse submonoid when $S$ is inverse) $\Omega_\theta(S)$ of bitranslations
   respecting a congruence $\theta$, and the induced homomorphism
   $()^\downharpoonright : \Omega_\theta(S) \to \Omega(S/\theta)$.

## Main definitions

- `PaperLib.Semigroup.TranslationalHull`: linked bitranslations forming the translational hull
  $\Omega(S)$ of a semigroup $S$.
- `PaperLib.Semigroup.innerBitranslation`, `PaperLib.Semigroup.innerBitranslationHom`,
  `PaperLib.Semigroup.innerBitranslations`: inner bitranslations $\pi_s$, the canonical
  homomorphism $\pi : S \to_{\mathrm{n}*} \Omega(S)$, and the ideal $\Pi(S)$.
- `PaperLib.Semigroup.TranslationalHull.instMonoid`,
  `PaperLib.Semigroup.TranslationalHull.instStar`,
  `PaperLib.Semigroup.TranslationalHull.instStarMul`,
  `PaperLib.Semigroup.TranslationalHull.instInverseSemigroup`,
  `PaperLib.Semigroup.TranslationalHull.instInverseMonoid`: monoid and inverse monoid
  structures on $\Omega(S)$.
- `PaperLib.Semigroup.TranslationalHull.innerInverseSubsemigroup`,
  `PaperLib.Semigroup.TranslationalHull.innerMulEquiv`: inverse subsemigroup $\Pi(S)$ and
  canonical isomorphism $S \simeq^* \Pi(S)$.
- `PaperLib.Semigroup.TranslationalHull.RespectsCon`,
  `PaperLib.Semigroup.TranslationalHull.respectsConSubmonoid`,
  `PaperLib.Semigroup.TranslationalHull.respectsConInverseSubsemigroup`,
  `PaperLib.Semigroup.TranslationalHull.descend`,
  `PaperLib.Semigroup.TranslationalHull.descendHom`,
  `PaperLib.Semigroup.TranslationalHull.descendInverseHom`: congruence-respecting
  bitranslations $\Omega_\theta(S)$ and descent homomorphisms to $\Omega(S/\theta)$.

## Main results

- `PaperLib.Semigroup.TranslationalHull.left_mul_right`,
  `PaperLib.Semigroup.TranslationalHull.right_mul_left`,
  `PaperLib.Semigroup.TranslationalHull.linked`: bitranslation compatibility and linking laws.
- `PaperLib.Semigroup.TranslationalHull.mul_innerBitranslation`,
  `PaperLib.Semigroup.TranslationalHull.innerBitranslation_mul`,
  `PaperLib.Semigroup.TranslationalHull.mul_mem_innerBitranslations`,
  `PaperLib.Semigroup.TranslationalHull.mem_innerBitranslations_mul`: ideal absorption and
  two-sided ideal closure for $\Pi(S)$.
- `PaperLib.Semigroup.innerBitranslationHom_injective`,
  `PaperLib.Semigroup.TranslationalHull.left_injective`,
  `PaperLib.Semigroup.TranslationalHull.right_injective`: injectivity of $\pi$ and of both
  component projections for inverse semigroups.
- `PaperLib.Semigroup.TranslationalHull.star_left_eq`,
  `PaperLib.Semigroup.TranslationalHull.star_right_eq`,
  `PaperLib.Semigroup.TranslationalHull.idempotent_apply_comm`,
  `PaperLib.Semigroup.TranslationalHull.idempotent_apply_mem_idempotents`,
  `PaperLib.Semigroup.TranslationalHull.naturalLE_iff_forall_left_naturalLE`,
  `PaperLib.Semigroup.TranslationalHull.naturalLE_iff_forall_right_naturalLE`: bioperator
  star laws, idempotent commutation, and pointwise natural partial order characterizations.
- `PaperLib.Semigroup.TranslationalHull.respectsCon_one`,
  `PaperLib.Semigroup.TranslationalHull.RespectsCon.mul`,
  `PaperLib.Semigroup.TranslationalHull.RespectsCon.star`,
  `PaperLib.Semigroup.TranslationalHull.respectsCon_innerBitranslation`,
  `PaperLib.Semigroup.TranslationalHull.descend_innerBitranslation`: congruence-descent laws.
- `PaperLib.Semigroup.translationalHull_bicyclic_nontrivial`: nontriviality of
  $\Omega(\mathcal{B})$ on the bicyclic monoid.

## Implementation notes

All public declarations live under `namespace PaperLib.Semigroup` inside a plain `public section`
 and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*,
  Mathematical Surveys 7, American Mathematical Society, 1961, `doi:10.1090/surv/007.1`.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*,
  World Scientific, 1998, `ISBN 981-02-3316-7`, `doi:10.1142/3645`.
- J. M. Howie, *Fundamentals of Semigroup Theory*,
  Oxford University Press, 1995, `ISBN 0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.

## Tags

semigroup, inverse semigroup, translational hull, bitranslation, congruence
-/

public section

namespace PaperLib.Semigroup

/-! ### 1. Bitranslations and Translational Hull -/

section Translations

/-- A *bitranslation* of a semigroup $S$, i.e., an element of the *translational hull*
$\Omega(S)$, is a pair of self-maps $(\lambda, \rho)$ on $S$ (written $\omega s = \lambda(s)$ and
$s \omega = \rho(s)$) satisfying left-translation compatibility $\omega(s t) = (\omega s) t$,
right-translation compatibility $(s t)\omega = s(t\omega)$, and the linking condition
$s (\omega t) = (s \omega) t$ for all $s, t \in S$. -/
structure TranslationalHull (S : Type*) [Semigroup S] where
  /-- The left-translation component $s \mapsto \omega s$. -/
  left : S → S
  /-- The right-translation component $s \mapsto s \omega$. -/
  right : S → S
  /-- Left-translation compatibility $\omega(s t) = (\omega s) t$. -/
  left_mul_right' : ∀ s t : S, left (s * t) = left s * t
  /-- Right-translation compatibility $(s t)\omega = s (t\omega)$. -/
  right_mul_left' : ∀ s t : S, right (s * t) = s * right t
  /-- The linking condition $s (\omega t) = (s \omega) t$. -/
  linked' : ∀ s t : S, s * left t = right s * t

namespace TranslationalHull

variable {S : Type*} [Semigroup S]

/-- Pointwise extensionality for bitranslations in $\Omega(S)$. -/
@[ext] theorem ext {ω₁ ω₂ : TranslationalHull S}
    (hl : ∀ s : S, ω₁.left s = ω₂.left s)
    (hr : ∀ s : S, ω₁.right s = ω₂.right s) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; simp only [mk.injEq]; exact ⟨funext hl, funext hr⟩

/-- Left-translation law $\omega(s t) = (\omega s) t$ for a bitranslation $\omega$. -/
@[simp, grind =] theorem left_mul_right (ω : TranslationalHull S) (s t : S) :
    ω.left (s * t) = ω.left s * t := ω.left_mul_right' s t

/-- Right-translation law $(s t)\omega = s(t\omega)$ for a bitranslation $\omega$. -/
@[simp, grind =] theorem right_mul_left (ω : TranslationalHull S) (s t : S) :
    ω.right (s * t) = s * ω.right t := ω.right_mul_left' s t

/-- The linking identity $s (\omega t) = (s \omega) t$ for a bitranslation $\omega$. -/
@[simp, grind =] theorem linked (ω : TranslationalHull S) (s t : S) :
    s * ω.left t = ω.right s * t := ω.linked' s t

/-- Monoid structure on the translational hull $\Omega(S)$ under componentwise composition
$(\lambda_1, \rho_1)(\lambda_2, \rho_2) = (\lambda_1 \circ \lambda_2, \rho_2 \circ \rho_1)$. -/
instance instMonoid : Monoid (TranslationalHull S) where
  one := ⟨id, id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul ω₁ ω₂ :=
    { left := fun s ↦ ω₁.left (ω₂.left s)
      right := fun s ↦ ω₂.right (ω₁.right s)
      left_mul_right' := fun s t ↦ by rw [ω₂.left_mul_right, ω₁.left_mul_right]
      right_mul_left' := fun s t ↦ by rw [ω₁.right_mul_left, ω₂.right_mul_left]
      linked' := fun s t ↦ by rw [ω₁.linked, ω₂.linked] }
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp, grind =] lemma one_left_apply (s : S) : (1 : TranslationalHull S).left s = s := rfl

@[simp, grind =] lemma one_right_apply (s : S) : (1 : TranslationalHull S).right s = s := rfl

@[simp, grind =] lemma mul_left_apply (ω₁ ω₂ : TranslationalHull S) (s : S) :
    (ω₁ * ω₂).left s = ω₁.left (ω₂.left s) := rfl

@[simp, grind =] lemma mul_right_apply (ω₁ ω₂ : TranslationalHull S) (s : S) :
    (ω₁ * ω₂).right s = ω₂.right (ω₁.right s) := rfl

end TranslationalHull

/-! ### 2. Inner Bitranslations -/

variable {S : Type*} [Semigroup S]

/-- The *inner bitranslation* $\pi_s \in \Omega(S)$ induced by $s \in S$, acting by
$\pi_s t = s t$ and $t \pi_s = t s$. -/
@[expose] def innerBitranslation (s : S) : TranslationalHull S where
  left t := s * t
  right t := t * s
  left_mul_right' t u := (mul_assoc s t u).symm
  right_mul_left' t u := mul_assoc t u s
  linked' t u := (mul_assoc t s u).symm

/-- Definitional unfolding of `PaperLib.Semigroup.innerBitranslation`. -/
lemma innerBitranslation_def (s : S) :
    innerBitranslation s =
      ⟨fun t ↦ s * t, fun t ↦ t * s,
       fun t u ↦ (mul_assoc s t u).symm,
       fun t u ↦ mul_assoc t u s,
       fun t u ↦ (mul_assoc t s u).symm⟩ := rfl

@[simp, grind =] lemma innerBitranslation_left_apply (s t : S) :
    (innerBitranslation s).left t = s * t := rfl

@[simp, grind =] lemma innerBitranslation_right_apply (s t : S) :
    (innerBitranslation s).right t = t * s := rfl

/-- Ideal absorption on the left: $\omega \pi_s = \pi_{\omega s}$. -/
@[simp, grind =] theorem TranslationalHull.mul_innerBitranslation
    (ω : TranslationalHull S) (s : S) :
    ω * innerBitranslation s = innerBitranslation (ω.left s) := by
  apply TranslationalHull.ext
  · intro t; exact ω.left_mul_right s t
  · intro t; exact (ω.linked t s).symm

/-- Ideal absorption on the right: $\pi_s \omega = \pi_{s \omega}$. -/
@[simp, grind =] theorem TranslationalHull.innerBitranslation_mul
    (s : S) (ω : TranslationalHull S) :
    innerBitranslation s * ω = innerBitranslation (ω.right s) := by
  apply TranslationalHull.ext
  · intro t; exact ω.linked s t
  · intro t; exact ω.right_mul_left t s

end Translations

section InnerBitranslationExplicit

/-- The canonical semigroup homomorphism $\pi : S \to_{\mathrm{n}*} \Omega(S)$ sending
$s \mapsto \pi_s$. -/
@[expose] def innerBitranslationHom (S : Type*) [Semigroup S] : S →ₙ* TranslationalHull S where
  toFun := innerBitranslation
  map_mul' s t := by
    rw [TranslationalHull.mul_innerBitranslation, innerBitranslation_left_apply]

/-- Definitional unfolding of `PaperLib.Semigroup.innerBitranslationHom`. -/
lemma innerBitranslationHom_def (S : Type*) [Semigroup S] :
    innerBitranslationHom S = ⟨innerBitranslation, fun s t ↦ by
      rw [TranslationalHull.mul_innerBitranslation, innerBitranslation_left_apply]⟩ := rfl

@[simp, grind =] lemma innerBitranslationHom_apply {S : Type*} [Semigroup S] (s : S) :
    innerBitranslationHom S s = innerBitranslation s := rfl

/-- The set $\Pi(S) = \{\pi_s \mid s \in S\}$ of inner bitranslations of $S$. -/
@[expose] def innerBitranslations (S : Type*) [Semigroup S] : Set (TranslationalHull S) :=
  Set.range (innerBitranslation (S := S))

/-- Definitional unfolding of `PaperLib.Semigroup.innerBitranslations`. -/
lemma innerBitranslations_def (S : Type*) [Semigroup S] :
    innerBitranslations S = Set.range (innerBitranslation (S := S)) := rfl

/-- Membership characterization for `PaperLib.Semigroup.innerBitranslations`. -/
theorem mem_innerBitranslations_iff {S : Type*} [Semigroup S]
    {ω : TranslationalHull S} :
    ω ∈ innerBitranslations S ↔ ∃ s : S, innerBitranslation s = ω := Iff.rfl

/-- Every inner bitranslation $\pi_s$ belongs to $\Pi(S)$. -/
@[simp] theorem innerBitranslation_mem_innerBitranslations {S : Type*} [Semigroup S] (s : S) :
    innerBitranslation s ∈ innerBitranslations S := ⟨s, rfl⟩

/-- $\Pi(S)$ is a left ideal in $\Omega(S)$. -/
theorem TranslationalHull.mul_mem_innerBitranslations {S : Type*} [Semigroup S]
    (ω : TranslationalHull S) {χ : TranslationalHull S} (hχ : χ ∈ innerBitranslations S) :
    ω * χ ∈ innerBitranslations S := by
  rcases hχ with ⟨s, rfl⟩
  exact ⟨ω.left s, (ω.mul_innerBitranslation s).symm⟩

/-- $\Pi(S)$ is a right ideal in $\Omega(S)$. -/
theorem TranslationalHull.mem_innerBitranslations_mul {S : Type*} [Semigroup S]
    {χ : TranslationalHull S} (hχ : χ ∈ innerBitranslations S) (ω : TranslationalHull S) :
    χ * ω ∈ innerBitranslations S := by
  rcases hχ with ⟨s, rfl⟩
  exact ⟨ω.right s, (TranslationalHull.innerBitranslation_mul s ω).symm⟩

end InnerBitranslationExplicit

/-! ### 3. Inverse Monoid Structure on the Translational Hull of an Inverse Semigroup -/

section InverseTranslationalHullExplicit

open InverseSemigroup

/-- In an inverse semigroup $S$, the canonical homomorphism $\pi : S \to \Omega(S)$ is injective. -/
theorem innerBitranslationHom_injective (S : Type*) [InverseSemigroup S] :
    Function.Injective (innerBitranslationHom S) := by
  intro s t h
  have hL : ∀ u : S, s * u = t * u := fun u ↦ by
    have := congrArg (fun ω : TranslationalHull S ↦ ω.left u) h
    simpa only [innerBitranslationHom_apply, innerBitranslation_left_apply] using this
  have h1 : NaturalLE s t := by
    rw [naturalLE_iff, ← hL (star s), InverseSemigroup.mul_star_mul_self]
  have h2 : NaturalLE t s := by
    rw [naturalLE_iff, hL (star t), InverseSemigroup.mul_star_mul_self]
  exact NaturalLE.antisymm h1 h2

/-- In an inverse semigroup $S$, the inner bitranslation map $s \mapsto \pi_s$ is injective. -/
theorem innerBitranslation_injective (S : Type*) [InverseSemigroup S] :
    Function.Injective (innerBitranslation (S := S)) :=
  innerBitranslationHom_injective S

@[simp, grind =] theorem innerBitranslation_inj {S : Type*} [InverseSemigroup S] {s t : S} :
    innerBitranslation s = innerBitranslation t ↔ s = t :=
  (innerBitranslation_injective S).eq_iff

private lemma eq_of_mul_left_eq {S : Type*} [InverseSemigroup S] {a b : S}
    (h : ∀ u : S, a * u = b * u) : a = b := by
  have h1 : NaturalLE a b := by
    rw [naturalLE_iff, ← h (star a), InverseSemigroup.mul_star_mul_self]
  have h2 : NaturalLE b a := by
    rw [naturalLE_iff, h (star b), InverseSemigroup.mul_star_mul_self]
  exact NaturalLE.antisymm h1 h2

private lemma eq_of_mul_right_eq {S : Type*} [InverseSemigroup S] {a b : S}
    (h : ∀ u : S, u * a = u * b) : a = b := by
  apply star_injective
  apply eq_of_mul_left_eq
  intro u
  have := congrArg star (h (star u))
  simpa only [star_mul, star_star] using this

/-- For an inverse semigroup $S$, the left-translation component
$\omega \mapsto \omega.\mathrm{left}$ on $\Omega(S)$ is injective. -/
theorem TranslationalHull.left_injective (S : Type*) [InverseSemigroup S] :
    Function.Injective (TranslationalHull.left (S := S)) := by
  intro ω₁ ω₂ h
  apply TranslationalHull.ext (fun s ↦ congrFun h s)
  intro s
  apply eq_of_mul_left_eq
  intro u
  rw [← ω₁.linked, ← ω₂.linked, congrFun h u]

/-- For an inverse semigroup $S$, the right-translation component
$\omega \mapsto \omega.\mathrm{right}$ on $\Omega(S)$ is injective. -/
theorem TranslationalHull.right_injective (S : Type*) [InverseSemigroup S] :
    Function.Injective (TranslationalHull.right (S := S)) := by
  intro ω₁ ω₂ h
  apply TranslationalHull.ext _ (fun s ↦ congrFun h s)
  intro t
  apply eq_of_mul_right_eq
  intro s
  rw [ω₁.linked, ω₂.linked, congrFun h s]

end InverseTranslationalHullExplicit

section InverseTranslationalHull

variable {S : Type*} [InverseSemigroup S]

open InverseSemigroup
open _root_.Semigroup (GreenR)

namespace TranslationalHull

/-- Involution $\omega \mapsto \omega^*$ on $\Omega(S)$ for an inverse semigroup $S$, defined by
$\omega^* s = (s^* \omega)^*$ and $s \omega^* = (\omega s^*)^*$. -/
instance instStar : Star (TranslationalHull S) where
  star ω :=
    { left := fun s ↦ star (ω.right (star s))
      right := fun s ↦ star (ω.left (star s))
      left_mul_right' := fun s t ↦ by
        rw [star_mul, ω.right_mul_left, star_mul, star_star]
      right_mul_left' := fun s t ↦ by
        rw [star_mul, ω.left_mul_right, star_mul, star_star]
      linked' := fun s t ↦ by
        apply star_injective
        simp only [star_mul, star_star]
        exact (ω.linked (star t) (star s)).symm }

@[simp, grind =] lemma star_left_apply (ω : TranslationalHull S) (s : S) :
    (star ω).left s = star (ω.right (star s)) := rfl

@[simp, grind =] lemma star_right_apply (ω : TranslationalHull S) (s : S) :
    (star ω).right s = star (ω.left (star s)) := rfl

/-- Equivalent bioperator form $(\omega a)^* = a^* \omega^*$. -/
theorem star_left_eq (ω : TranslationalHull S) (a : S) :
    star (ω.left a) = (star ω).right (star a) := by
  rw [star_right_apply, star_star]

/-- Equivalent bioperator form $(a \omega)^* = \omega^* a^*$. -/
theorem star_right_eq (ω : TranslationalHull S) (a : S) :
    star (ω.right a) = (star ω).left (star a) := by
  rw [star_left_apply, star_star]

/-- Involutive anti-automorphism `StarMul` on $\Omega(S)$ for an inverse semigroup $S$. -/
instance instStarMul : StarMul (TranslationalHull S) where
  star_involutive ω := by
    apply TranslationalHull.ext
    · intro s
      change star (star (ω.left (star (star s)))) = ω.left s
      simp only [star_star]
    · intro s
      change star (star (ω.right (star (star s)))) = ω.right s
      simp only [star_star]
  star_mul ω₁ ω₂ := by
    apply TranslationalHull.ext
    · intro s
      change star (ω₂.right (ω₁.right (star s))) =
        star (ω₂.right (star (star (ω₁.right (star s)))))
      simp only [star_star]
    · intro s
      change star (ω₁.left (ω₂.left (star s))) =
        star (ω₁.left (star (star (ω₂.left (star s)))))
      simp only [star_star]

/-- Key identity in $\Omega(S)$ for an inverse semigroup $S$: for any $\omega \in \Omega(S)$ and
idempotent $e \in E(S)$, $(\omega e)^* \omega = (\omega e)^* (\omega e)$. -/
private lemma right_star_left_idempotent (ω : TranslationalHull S) {e : S}
    (he : e ∈ idempotents S) :
    ω.right (star (ω.left e)) = star (ω.left e) * ω.left e := by
  let a : S := ω.left e
  let g : S := star a * a
  let x : S := ω.right (star a)
  have hg : g ∈ idempotents S := star_mul_self_mem_idempotents a
  have hgx : g * x = x := by
    change g * ω.right (star a) = ω.right (star a)
    rw [← ω.right_mul_left, show g * star a = star a from star_mul_self_mul_star a]
  have hxe : x * e = g := by
    change ω.right (star a) * e = star a * a
    rw [← ω.linked]
  have hle : NaturalLE g x := (exists_mul_idempotent_iff g x).mp ⟨e, he, hxe.symm⟩
  have hxx_le : NaturalLE (x * star x) g :=
    (exists_idempotent_mul_iff (x * star x) g).mp
      ⟨x * star x, mul_star_self_mem_idempotents x, by
        calc x * star x = (g * x) * star x := by rw [hgx]
          _ = g * (x * star x) := mul_assoc g x (star x)
          _ = (x * star x) * g :=
            InverseSemigroup.comm_of_idempotent hg (mul_star_self_mem_idempotents x)⟩
  have hg_le : NaturalLE g (x * star x) := by
    have h := hle.mul_mono hle.star_mono
    rwa [star_eq_self_of_mem_idempotents hg, mem_idempotents_iff.mp hg] at h
  have hgr : GreenR g x := by
    rw [greenR_iff_mul_star_eq, star_eq_self_of_mem_idempotents hg, mem_idempotents_iff.mp hg]
    exact (NaturalLE.antisymm hxx_le hg_le).symm
  exact (eq_of_greenR_of_naturalLE hgr hle).symm

private lemma star_mul_self_left_apply (ω : TranslationalHull S) (s : S) :
    (ω * star ω * ω).left s = ω.left s := by
  let e : S := s * star s
  have he : e ∈ idempotents S := mul_star_self_mem_idempotents s
  have hse : e * s = s := InverseSemigroup.mul_star_mul_self s
  have h1 : (ω * star ω * ω).left e = ω.left e := by
    let a : S := ω.left e
    have hx : ω.right (star a) = star a * a := right_star_left_idempotent ω he
    have hae : a * e = a := by
      change ω.left e * e = ω.left e
      rw [← ω.left_mul_right, mem_idempotents_iff.mp he]
    have heg : e * (star a * a) = star a * a := by
      have hsa : e * star a = star a := by
        simpa only [star_mul, star_eq_self_of_mem_idempotents he] using congrArg star hae
      rw [← mul_assoc, hsa]
    change ω.left (star (ω.right (star a))) = a
    rw [hx, star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a),
      ← heg, ω.left_mul_right, ← mul_assoc]
    exact InverseSemigroup.mul_star_mul_self a
  calc (ω * star ω * ω).left s
      = (ω * star ω * ω).left (e * s) := by rw [hse]
    _ = (ω * star ω * ω).left e * s := (ω * star ω * ω).left_mul_right e s
    _ = ω.left e * s := by rw [h1]
    _ = ω.left (e * s) := (ω.left_mul_right e s).symm
    _ = ω.left s := by rw [hse]

private lemma idempotent_left_apply_mem_idempotents {ω : TranslationalHull S} (hω : ω * ω = ω)
    {e : S} (he : e ∈ idempotents S) : ω.left e ∈ idempotents S := by
  have h1 : ω.left (ω.left e) = ω.left e := by
    have := congrArg (fun χ : TranslationalHull S ↦ χ.left e) hω
    simpa only [mul_left_apply] using this
  let a : S := ω.left e
  let g : S := star a * a
  have hx : ω.right (star a) = g := right_star_left_idempotent ω he
  have hga : g * a = g := by
    calc g * a = ω.right (star a) * a := by rw [hx]
      _ = star a * ω.left a := (ω.linked (star a) a).symm
      _ = star a * a := by rw [h1]
  rw [mem_idempotents_iff]
  calc a * a = (a * g) * a := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self a]
    _ = a * (g * a) := mul_assoc a g a
    _ = a * g := by rw [hga]
    _ = a := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self a]

private lemma idempotent_left_eq_right {ω : TranslationalHull S} (hω : ω * ω = ω)
    {e : S} (he : e ∈ idempotents S) : ω.left e = ω.right e := by
  have hle_idem : ω.left e ∈ idempotents S := idempotent_left_apply_mem_idempotents hω he
  have hstarω : star ω * star ω = star ω := by rw [← star_mul, hω]
  have hre_idem : ω.right e ∈ idempotents S := by
    have h := idempotent_left_apply_mem_idempotents hstarω he
    rw [star_left_apply, star_eq_self_of_mem_idempotents he] at h
    have hs : star (star (ω.right e)) ∈ idempotents S := by
      rw [mem_idempotents_iff, ← star_mul, mem_idempotents_iff.mp h]
    rwa [star_star] at hs
  calc ω.left e = ω.left (e * e) := by rw [mem_idempotents_iff.mp he]
    _ = ω.left e * e := ω.left_mul_right e e
    _ = e * ω.left e := InverseSemigroup.comm_of_idempotent hle_idem he
    _ = ω.right e * e := ω.linked e e
    _ = e * ω.right e := InverseSemigroup.comm_of_idempotent hre_idem he
    _ = ω.right (e * e) := (ω.right_mul_left e e).symm
    _ = ω.right e := by rw [mem_idempotents_iff.mp he]

private lemma comm_of_idempotent_hull {ω₁ ω₂ : TranslationalHull S}
    (h₁ : ω₁ * ω₁ = ω₁) (h₂ : ω₂ * ω₂ = ω₂) : ω₁ * ω₂ = ω₂ * ω₁ := by
  apply left_injective S
  funext s
  let e : S := s * star s
  have he : e ∈ idempotents S := mul_star_self_mem_idempotents s
  have hse : e * s = s := InverseSemigroup.mul_star_mul_self s
  have h_eq : (ω₁ * ω₂).left e = (ω₂ * ω₁).left e := by
    have he1 : ω₁.left e ∈ idempotents S := idempotent_left_apply_mem_idempotents h₁ he
    have he2 : ω₂.left e ∈ idempotents S := idempotent_left_apply_mem_idempotents h₂ he
    have h12 : ω₁.left (ω₂.left e) = ω₁.left e * ω₂.left e := by
      calc ω₁.left (ω₂.left e)
          = ω₁.left (ω₂.left (e * e)) := by rw [mem_idempotents_iff.mp he]
        _ = ω₁.left (ω₂.left e * e) := by rw [ω₂.left_mul_right]
        _ = ω₁.left (e * ω₂.left e) := by rw [InverseSemigroup.comm_of_idempotent he2 he]
        _ = ω₁.left e * ω₂.left e := ω₁.left_mul_right e (ω₂.left e)
    have h21 : ω₂.left (ω₁.left e) = ω₂.left e * ω₁.left e := by
      calc ω₂.left (ω₁.left e)
          = ω₂.left (ω₁.left (e * e)) := by rw [mem_idempotents_iff.mp he]
        _ = ω₂.left (ω₁.left e * e) := by rw [ω₁.left_mul_right]
        _ = ω₂.left (e * ω₁.left e) := by rw [InverseSemigroup.comm_of_idempotent he1 he]
        _ = ω₂.left e * ω₁.left e := ω₂.left_mul_right e (ω₁.left e)
    change ω₁.left (ω₂.left e) = ω₂.left (ω₁.left e)
    rw [h12, h21, InverseSemigroup.comm_of_idempotent he1 he2]
  change (ω₁ * ω₂).left s = (ω₂ * ω₁).left s
  rw [← hse, (ω₁ * ω₂).left_mul_right, (ω₂ * ω₁).left_mul_right, h_eq]

/-- Inverse semigroup structure on the translational hull $\Omega(S)$ of an inverse
semigroup $S$. -/
instance instInverseSemigroup : InverseSemigroup (TranslationalHull S) where
  mul_star_mul_self ω := by
    exact left_injective S (funext (star_mul_self_left_apply ω))
  comm_of_idempotent h₁ h₂ := by
    exact comm_of_idempotent_hull h₁ h₂

/-- Inverse monoid structure on the translational hull $\Omega(S)$ of an inverse semigroup $S$. -/
instance instInverseMonoid : InverseMonoid (TranslationalHull S) := {}

/-- For every idempotent $e \in E(S)$ and idempotent bitranslation $\omega \in E(\Omega(S))$,
$\omega e = e \omega$. -/
theorem idempotent_apply_comm {ω : TranslationalHull S} (hω : ω ∈ idempotents (TranslationalHull S))
    {e : S} (he : e ∈ idempotents S) : ω.left e = ω.right e :=
  idempotent_left_eq_right (mem_idempotents_iff.mp hω) he

/-- For every idempotent $e \in E(S)$ and idempotent bitranslation $\omega \in E(\Omega(S))$,
$\omega e \in E(S)$. -/
theorem idempotent_apply_mem_idempotents {ω : TranslationalHull S}
    (hω : ω ∈ idempotents (TranslationalHull S)) {e : S} (he : e ∈ idempotents S) :
    ω.left e ∈ idempotents S :=
  idempotent_left_apply_mem_idempotents (mem_idempotents_iff.mp hω) he

/-- The natural partial order on $\Omega(S)$ holds iff it holds pointwise on left translations. -/
theorem naturalLE_iff_forall_left_naturalLE {ω₁ ω₂ : TranslationalHull S} :
    NaturalLE ω₁ ω₂ ↔ ∀ s : S, NaturalLE (ω₁.left s) (ω₂.left s) := by
  constructor
  · intro h s
    obtain ⟨ε, hε, rfl⟩ := (exists_idempotent_mul_iff ω₁ ω₂).mpr h
    let e : S := ω₂.left s * star (ω₂.left s)
    have he : e ∈ idempotents S := mul_star_self_mem_idempotents (ω₂.left s)
    refine (exists_idempotent_mul_iff _ (ω₂.left s)).mp
      ⟨ε.left e, idempotent_apply_mem_idempotents hε he, ?_⟩
    rw [mul_left_apply, ← ε.left_mul_right, InverseSemigroup.mul_star_mul_self]
  · intro h
    rw [naturalLE_iff]
    apply left_injective S
    funext s
    change ω₁.left s = (ω₂ * star ω₁ * ω₁).left s
    let e : S := s * star s
    have he : e ∈ idempotents S := mul_star_self_mem_idempotents s
    have hse : e * s = s := InverseSemigroup.mul_star_mul_self s
    -- Step 1: express `(ω₁^* ω₁) e` as `(ω₁ e)^* (ω₁ e)` via `right_star_left_idempotent`.
    have h1 : (star ω₁ * ω₁).left e = star (ω₁.left e) * ω₁.left e := by
      change star (ω₁.right (star (ω₁.left e))) = star (ω₁.left e) * ω₁.left e
      rw [right_star_left_idempotent ω₁ he,
        star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents (ω₁.left e))]
    -- Step 2: deduce `ω₁ e = ω₂ ((ω₁^* ω₁) e)` from `NaturalLE (ω₁ e) (ω₂ e)`.
    have h2 : ω₁.left e = ω₂.left ((star ω₁ * ω₁).left e) := by
      rw [h1]
      have hae : ω₁.left e * e = ω₁.left e := by
        rw [← ω₁.left_mul_right, mem_idempotents_iff.mp he]
      have heg : e * (star (ω₁.left e) * ω₁.left e) = star (ω₁.left e) * ω₁.left e := by
        have hsa : e * star (ω₁.left e) = star (ω₁.left e) := by
          simpa only [star_mul, star_eq_self_of_mem_idempotents he] using congrArg star hae
        rw [← mul_assoc, hsa]
      rw [← heg, ω₂.left_mul_right, ← mul_assoc]
      exact naturalLE_iff.mp (h e)
    -- Step 3: extend from `e = s s^*` to `s = e s`.
    calc ω₁.left s = ω₁.left (e * s) := by rw [hse]
      _ = ω₁.left e * s := ω₁.left_mul_right e s
      _ = ω₂.left ((star ω₁ * ω₁).left e) * s := by rw [h2]
      _ = ω₂.left ((star ω₁ * ω₁).left e * s) := (ω₂.left_mul_right _ s).symm
      _ = ω₂.left ((star ω₁ * ω₁).left (e * s)) := by rw [← (star ω₁ * ω₁).left_mul_right]
      _ = ω₂.left ((star ω₁ * ω₁).left s) := by rw [hse]
      _ = (ω₂ * (star ω₁ * ω₁)).left s := rfl
      _ = (ω₂ * star ω₁ * ω₁).left s := by rw [mul_assoc]

/-- The natural partial order on $\Omega(S)$ holds iff it holds pointwise on right translations. -/
theorem naturalLE_iff_forall_right_naturalLE {ω₁ ω₂ : TranslationalHull S} :
    NaturalLE ω₁ ω₂ ↔ ∀ s : S, NaturalLE (ω₁.right s) (ω₂.right s) := by
  constructor
  · intro h s
    have hs := (naturalLE_iff_forall_left_naturalLE.mp h.star_mono) (star s)
    have hs' := hs.star_mono
    rw [star_left_apply, star_left_apply, star_star, star_star, star_star] at hs'
    exact hs'
  · intro h
    have hstar : NaturalLE (star ω₁) (star ω₂) :=
      naturalLE_iff_forall_left_naturalLE.mpr fun s ↦ by
        rw [star_left_apply, star_left_apply]
        exact (h (star s)).star_mono
    have hss := hstar.star_mono
    rwa [star_star, star_star] at hss

end TranslationalHull

end InverseTranslationalHull

section InnerInverseExplicit

open InverseSemigroup

namespace TranslationalHull

/-- The inner bitranslations $\Pi(S)$ form an inverse subsemigroup of $\Omega(S)$. -/
@[expose] def innerInverseSubsemigroup (S : Type*) [InverseSemigroup S] :
    InverseSubsemigroup (TranslationalHull S) where
  carrier := innerBitranslations S
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s * t, (innerBitranslationHom S).map_mul s t⟩
  star_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨star s, InverseSemigroup.map_star (innerBitranslationHom S) s⟩

@[simp, grind =] lemma mem_innerInverseSubsemigroup_iff {S : Type*} [InverseSemigroup S]
    {ω : TranslationalHull S} :
    ω ∈ innerInverseSubsemigroup S ↔ ω ∈ innerBitranslations S := Iff.rfl

/-- Canonical isomorphism $S \simeq^* \Pi(S)$ between an inverse semigroup and its inner
bitranslations. -/
@[expose] noncomputable def innerMulEquiv (S : Type*) [InverseSemigroup S] :
    S ≃* innerInverseSubsemigroup S :=
  MulEquiv.ofBijective
    ({ toFun := fun s ↦ ⟨innerBitranslation s, s, rfl⟩
       map_mul' := fun s t ↦ Subtype.ext ((innerBitranslationHom S).map_mul s t) } :
      S →ₙ* innerInverseSubsemigroup S)
    ⟨fun _ _ h ↦ innerBitranslation_injective S (congrArg Subtype.val h),
     fun ⟨_, s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩⟩

@[simp, grind =] lemma innerMulEquiv_apply_val {S : Type*} [InverseSemigroup S] (s : S) :
    ((innerMulEquiv S s : innerInverseSubsemigroup S) : TranslationalHull S) =
      innerBitranslation s := rfl

end TranslationalHull

end InnerInverseExplicit

/-! ### 4. Bitranslations Respecting a Congruence -/

namespace TranslationalHull

section RespectsCon

variable {S : Type*} [Semigroup S]

/-- A bitranslation $\omega \in \Omega(S)$ *respects a congruence* $\theta$ on $S$ if
$s \mathrel{\theta} s'$ implies $\omega s \mathrel{\theta} \omega s'$ and
$s \omega \mathrel{\theta} s' \omega$. -/
@[expose] def RespectsCon (θ : Con S) (ω : TranslationalHull S) : Prop :=
  ∀ ⦃s s' : S⦄, θ s s' → θ (ω.left s) (ω.left s') ∧ θ (ω.right s) (ω.right s')

/-- Definitional unfolding of `PaperLib.Semigroup.TranslationalHull.RespectsCon`. -/
lemma respectsCon_def (θ : Con S) (ω : TranslationalHull S) :
    RespectsCon θ ω =
      ∀ ⦃s s' : S⦄, θ s s' → θ (ω.left s) (ω.left s') ∧ θ (ω.right s) (ω.right s') := rfl

/-- Characterization of `PaperLib.Semigroup.TranslationalHull.RespectsCon`. -/
theorem respectsCon_iff {θ : Con S} {ω : TranslationalHull S} :
    RespectsCon θ ω ↔
      ∀ ⦃s s' : S⦄, θ s s' → θ (ω.left s) (ω.left s') ∧ θ (ω.right s) (ω.right s') := Iff.rfl

/-- Left-translation compatibility extracted from `RespectsCon θ ω`. -/
lemma RespectsCon.left {θ : Con S} {ω : TranslationalHull S} (hω : RespectsCon θ ω)
    {s s' : S} (h : θ s s') : θ (ω.left s) (ω.left s') := (hω h).1

/-- Right-translation compatibility extracted from `RespectsCon θ ω`. -/
lemma RespectsCon.right {θ : Con S} {ω : TranslationalHull S} (hω : RespectsCon θ ω)
    {s s' : S} (h : θ s s') : θ (ω.right s) (ω.right s') := (hω h).2

/-- The identity bitranslation respects every congruence. -/
theorem respectsCon_one (θ : Con S) : RespectsCon θ 1 := fun _ _ h ↦ ⟨h, h⟩

/-- Product of two bitranslations respecting $\theta$ respects $\theta$. -/
theorem RespectsCon.mul {θ : Con S} {ω₁ ω₂ : TranslationalHull S}
    (h₁ : RespectsCon θ ω₁) (h₂ : RespectsCon θ ω₂) : RespectsCon θ (ω₁ * ω₂) :=
  fun _ _ h ↦ ⟨h₁.left (h₂.left h), h₂.right (h₁.right h)⟩

/-- Every inner bitranslation respects every congruence. -/
theorem respectsCon_innerBitranslation (θ : Con S) (s : S) :
    RespectsCon θ (innerBitranslation s) :=
  fun _ _ h ↦ ⟨θ.mul (θ.refl s) h, θ.mul h (θ.refl s)⟩

/-- The submonoid $\Omega_\theta(S) \le \Omega(S)$ of bitranslations respecting a congruence
$\theta$. -/
@[expose] def respectsConSubmonoid (θ : Con S) : Submonoid (TranslationalHull S) where
  carrier := {ω : TranslationalHull S | RespectsCon θ ω}
  one_mem' := respectsCon_one θ
  mul_mem' h₁ h₂ := h₁.mul h₂

@[simp, grind =] lemma mem_respectsConSubmonoid_iff {θ : Con S} {ω : TranslationalHull S} :
    ω ∈ respectsConSubmonoid θ ↔ RespectsCon θ ω := Iff.rfl

/-- The induced bitranslation $\omega^\downharpoonright \in \Omega(S/\theta)$ of a bitranslation
$\omega \in \Omega_\theta(S)$ respecting $\theta$. -/
@[expose] def descend {θ : Con S} (ω : TranslationalHull S) (hω : RespectsCon θ ω) :
    TranslationalHull θ.Quotient where
  left := Quotient.map' ω.left fun _ _ h ↦ hω.left h
  right := Quotient.map' ω.right fun _ _ h ↦ hω.right h
  left_mul_right' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun s t ↦ by
    change ((ω.left (s * t) : S) : θ.Quotient) = ((ω.left s * t : S) : θ.Quotient)
    rw [ω.left_mul_right]
  right_mul_left' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun s t ↦ by
    change ((ω.right (s * t) : S) : θ.Quotient) = ((s * ω.right t : S) : θ.Quotient)
    rw [ω.right_mul_left]
  linked' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun s t ↦ by
    change ((s * ω.left t : S) : θ.Quotient) = ((ω.right s * t : S) : θ.Quotient)
    rw [ω.linked]

@[simp, grind =] lemma descend_left_coe {θ : Con S} {ω : TranslationalHull S}
    (hω : RespectsCon θ ω) (s : S) :
    (descend ω hω).left (s : θ.Quotient) = ((ω.left s : S) : θ.Quotient) := rfl

@[simp, grind =] lemma descend_right_coe {θ : Con S} {ω : TranslationalHull S}
    (hω : RespectsCon θ ω) (s : S) :
    (descend ω hω).right (s : θ.Quotient) = ((ω.right s : S) : θ.Quotient) := rfl

/-- The induced bitranslation of an inner bitranslation $\pi_s$ is the inner bitranslation
$\pi_{\theta(s)}$ on $S/\theta$. -/
@[simp, grind =] theorem descend_innerBitranslation (θ : Con S) (s : S) :
    descend (innerBitranslation s) (respectsCon_innerBitranslation θ s) =
      innerBitranslation (s : θ.Quotient) := by
  ext q <;> refine Con.induction_on q fun _ ↦ rfl

/-- The monoid homomorphism $()^\downharpoonright : \Omega_\theta(S) \to \Omega(S/\theta)$. -/
@[expose] def descendHom (θ : Con S) :
    respectsConSubmonoid θ →* TranslationalHull θ.Quotient where
  toFun ω := descend ω.1 (mem_respectsConSubmonoid_iff.mp ω.2)
  map_one' := by ext q <;> refine Con.induction_on q fun _ ↦ rfl
  map_mul' ω₁ ω₂ := by ext q <;> refine Con.induction_on q fun _ ↦ rfl

@[simp, grind =] lemma descendHom_apply (θ : Con S) (ω : respectsConSubmonoid θ) :
    descendHom θ ω = descend ω.1 (mem_respectsConSubmonoid_iff.mp ω.2) := rfl

end RespectsCon

section RespectsConInverse

variable {S : Type*} [InverseSemigroup S]

open InverseSemigroup

/-- If $\omega \in \Omega(S)$ respects a congruence $\theta$ on an inverse semigroup $S$, then
so does $\omega^*$. -/
theorem RespectsCon.star {θ : Con S} {ω : TranslationalHull S} (hω : RespectsCon θ ω) :
    RespectsCon θ (star ω) := fun _ _ h ↦
  ⟨star_rel_of_rel θ (hω.right (star_rel_of_rel θ h)),
   star_rel_of_rel θ (hω.left (star_rel_of_rel θ h))⟩

/-- The inverse subsemigroup $\Omega_\theta(S) \le \Omega(S)$ of bitranslations respecting
a congruence $\theta$ on an inverse semigroup $S$. -/
@[expose] def respectsConInverseSubsemigroup (θ : Con S) :
    InverseSubsemigroup (TranslationalHull S) where
  carrier := {ω : TranslationalHull S | RespectsCon θ ω}
  mul_mem' {_ _} h₁ h₂ := RespectsCon.mul h₁ h₂
  star_mem' {_} h := RespectsCon.star h

@[simp, grind =] lemma mem_respectsConInverseSubsemigroup_iff {θ : Con S}
    {ω : TranslationalHull S} :
    ω ∈ respectsConInverseSubsemigroup θ ↔ RespectsCon θ ω := Iff.rfl

/-- Inverse monoid structure on $\Omega_\theta(S)$. -/
instance instInverseMonoidRespectsCon (θ : Con S) :
    InverseMonoid (respectsConInverseSubsemigroup θ) where
  one := ⟨1, respectsCon_one θ⟩
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)

/-- The monoid homomorphism $()^\downharpoonright : \Omega_\theta(S) \to \Omega(S/\theta)$
on the inverse monoid `respectsConInverseSubsemigroup θ`. -/
@[expose] def descendInverseHom (θ : Con S) :
    respectsConInverseSubsemigroup θ →* TranslationalHull θ.Quotient where
  toFun ω := descend ω.1 (mem_respectsConInverseSubsemigroup_iff.mp ω.2)
  map_one' := by ext q <;> refine Con.induction_on q fun _ ↦ rfl
  map_mul' ω₁ ω₂ := by ext q <;> refine Con.induction_on q fun _ ↦ rfl

@[simp, grind =] lemma descendInverseHom_apply (θ : Con S)
    (ω : respectsConInverseSubsemigroup θ) :
    descendInverseHom θ ω = descend ω.1 (mem_respectsConInverseSubsemigroup_iff.mp ω.2) := rfl

end RespectsConInverse

end TranslationalHull

/-! ### 5. Concrete Examples -/

section Examples

open _root_.Semigroup (BicyclicMonoid)

/-- On the nontrivial bicyclic monoid $\mathcal{B}$, $\Omega(\mathcal{B})$ is a nontrivial
inverse monoid whose inner bitranslations separate distinct elements. -/
theorem translationalHull_bicyclic_nontrivial :
    Nontrivial (TranslationalHull BicyclicMonoid) :=
  ⟨⟨innerBitranslation ⟨1, 0⟩, innerBitranslation ⟨0, 1⟩, fun h ↦ by
    have h' := innerBitranslation_injective BicyclicMonoid h
    exact absurd (congrArg BicyclicMonoid.left h') (by decide)⟩⟩

end Examples

end PaperLib.Semigroup
