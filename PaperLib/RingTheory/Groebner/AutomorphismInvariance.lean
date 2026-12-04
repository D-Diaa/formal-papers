/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import TauCeti.RingTheory.MvPolynomial.Groebner.Map

/-!
# Automorphism Invariance of Reduced Monic Gröbner Bases

Let `m : MonomialOrder σ` be a monomial order on `σ →₀ ℕ` and let `φ : R ≃+* S` be a ring
isomorphism of commutative rings. Because `MvPolynomial.map φ.toRingHom` preserves supports,
monomial degrees, and monic leading coefficients while mapping Gröbner bases to Gröbner bases, it
carries every reduced monic Gröbner basis `G` of an ideal `I` to a reduced monic Gröbner basis
`MvPolynomial.map φ.toRingHom '' G` of the extended ideal `I.map (MvPolynomial.map φ.toRingHom)`.

When `φ : R ≃+* R` is an automorphism of `R` preserving the ideal `I`
(`I.map (MvPolynomial.map φ.toRingHom) = I`), uniqueness of the reduced monic Gröbner basis
(`MonomialOrder.IsReducedGroebnerBasis.eq` and `eq_of_degree_eq`) implies that `MvPolynomial.map φ`
fixes the set `G`, fixes every individual basis polynomial `g ∈ G`, and fixes every coefficient
`g.coeff e`. Consequently, when a group `H` acts on a field `k` by ring automorphisms preserving an
ideal `I ⊆ MvPolynomial σ k`, all coefficients of the unique reduced monic Gröbner basis of `I`
belong to `MulAction.fixedPoints H k` and the invariant subfield `FixedPoints.subfield H k`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `MonomialOrder.IsReducedGroebnerBasis.map`: a coefficient-ring isomorphism `φ : R ≃+* S` carries
  a reduced monic Gröbner basis `G` of `I` to a reduced monic Gröbner basis of
  `I.map (MvPolynomial.map φ.toRingHom)`.
* `MonomialOrder.IsReducedGroebnerBasis.map_eq_self_of_map_ideal_eq`: if `φ : R ≃+* R` preserves
  `I`, then `MvPolynomial.map φ.toRingHom '' G = G`.
* `MonomialOrder.IsReducedGroebnerBasis.map_elem_eq_self`: if `φ : R ≃+* R` preserves `I`, then
  `MvPolynomial.map φ.toRingHom g = g` for every `g ∈ G`.
* `MonomialOrder.IsReducedGroebnerBasis.coeff_eq_self_of_map_ideal_eq`: if `φ : R ≃+* R` preserves
  `I`, then `φ (g.coeff e) = g.coeff e` for every `g ∈ G` and `e : σ →₀ ℕ`.
* `MonomialOrder.IsReducedGroebnerBasis.coeff_mem_fixedPoints`,
  `MonomialOrder.IsReducedGroebnerBasis.coeff_mem_fixedPointsSubfield`: for a group `H` acting by
  ring automorphisms on a field `k` and preserving `I`, every coefficient `g.coeff e` of `g ∈ G`
  lies in `MulAction.fixedPoints H k` and `FixedPoints.subfield H k`.

## References

* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms: An Introduction to
  Computational Algebraic Geometry and Commutative Algebra*, 2nd ed., Springer, 1997,
  `doi:10.1007/978-1-4757-2693-0`, ISBN `978-0-387-94680-1`.
* T. Becker and V. Weispfenning, *Gröbner Bases*, Graduate Texts in Mathematics **141**, Springer,
  New York, 1993, `doi:10.1007/978-1-4612-0913-3`, ISBN `978-1-4612-6944-1`.
* W. W. Adams and P. Loustaunau, *An Introduction to Gröbner Bases*, Graduate Studies in
  Mathematics **3**, American Mathematical Society, Providence, RI, 1994,
  `doi:10.1090/gsm/003`.

## Tags

Gröbner basis, reduced Gröbner basis, ring automorphism, Galois descent, fixed points
-/

public section

namespace MonomialOrder

open MvPolynomial

section Map

variable {σ R S : Type*} [CommRing R] [CommRing S] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- A coefficient-ring isomorphism `φ : R ≃+* S` carries a reduced monic Gröbner basis `G` of `I`
to a reduced monic Gröbner basis `MvPolynomial.map φ.toRingHom '' G` of the extended ideal
`I.map (MvPolynomial.map φ.toRingHom)`. -/
theorem IsReducedGroebnerBasis.map (hG : m.IsReducedGroebnerBasis G I) (φ : R ≃+* S) :
    m.IsReducedGroebnerBasis (MvPolynomial.map φ.toRingHom '' G)
      (I.map (MvPolynomial.map φ.toRingHom)) := by
  have hinj : Function.Injective (MvPolynomial.map φ.toRingHom : MvPolynomial σ R →+* _) :=
    MvPolynomial.map_injective φ.toRingHom φ.injective
  refine ⟨hG.isGroebnerBasis.map φ.injective fun g hg _ ↦ hG.monic g hg ▸ isUnit_one,
    ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ h0
    exact hG.ne_zero g hg (hinj (h0.trans (map_zero _).symm))
  · rintro _ ⟨g, hg, rfl⟩
    rw [Monic, m.leadingCoeff_map_of_injective φ.injective, hG.monic g hg, map_one]
  · rintro _ ⟨g, hg, rfl⟩ c hc _ ⟨h, hh, rfl⟩ hne hle
    rw [MvPolynomial.support_map_of_injective _ φ.injective] at hc
    rw [m.degree_map_of_injective φ.injective] at hle
    exact hG.not_degree_le g hg c hc h hh (fun hhg ↦ hne (congrArg _ hhg)) hle

end Map

section Automorphism

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- If a coefficient-ring automorphism `φ : R ≃+* R` preserves the ideal `I`, then
`MvPolynomial.map φ.toRingHom` stabilizes the reduced monic Gröbner basis `G` of `I` setwise. -/
theorem IsReducedGroebnerBasis.map_eq_self_of_map_ideal_eq (hG : m.IsReducedGroebnerBasis G I)
    {φ : R ≃+* R} (hI : I.map (MvPolynomial.map φ.toRingHom) = I) :
    MvPolynomial.map φ.toRingHom '' G = G :=
  (hI ▸ hG.map φ).eq hG

/-- If a coefficient-ring automorphism `φ : R ≃+* R` preserves the ideal `I`, then
`MvPolynomial.map φ.toRingHom` fixes every individual element `g ∈ G` of the reduced monic
Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.map_elem_eq_self (hG : m.IsReducedGroebnerBasis G I)
    {φ : R ≃+* R} (hI : I.map (MvPolynomial.map φ.toRingHom) = I)
    {g : MvPolynomial σ R} (hg : g ∈ G) :
    MvPolynomial.map φ.toRingHom g = g := by
  have hmem : MvPolynomial.map φ.toRingHom g ∈ G :=
    hG.map_eq_self_of_map_ideal_eq hI ▸ ⟨g, hg, rfl⟩
  exact hG.eq_of_degree_le hg hmem (m.degree_map_of_injective φ.injective g).le

/-- If a coefficient-ring automorphism `φ : R ≃+* R` preserves the ideal `I`, then `φ` fixes every
coefficient `g.coeff e` of every element `g ∈ G` of the reduced monic Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.coeff_eq_self_of_map_ideal_eq (hG : m.IsReducedGroebnerBasis G I)
    {φ : R ≃+* R} (hI : I.map (MvPolynomial.map φ.toRingHom) = I)
    {g : MvPolynomial σ R} (hg : g ∈ G) (e : σ →₀ ℕ) :
    φ (g.coeff e) = g.coeff e := by
  calc
    φ (g.coeff e) = (MvPolynomial.map φ.toRingHom g).coeff e :=
      (MvPolynomial.coeff_map φ.toRingHom g e).symm
    _ = g.coeff e := by rw [hG.map_elem_eq_self hI hg]

end Automorphism

section FieldAction

variable {σ H k : Type*} [Group H] [Field k] [MulSemiringAction H k]
  {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}

/-- If a group `H` acts by ring automorphisms on a field `k` and preserves an ideal
`I ⊆ MvPolynomial σ k`, then every coefficient `g.coeff e` of every element `g ∈ G` of the
reduced monic Gröbner basis of `I` lies in `MulAction.fixedPoints H k`. -/
theorem IsReducedGroebnerBasis.coeff_mem_fixedPoints (hG : m.IsReducedGroebnerBasis G I)
    (hI : ∀ γ : H, I.map (MvPolynomial.map (MulSemiringAction.toRingHom H k γ)) = I)
    {g : MvPolynomial σ k} (hg : g ∈ G) (e : σ →₀ ℕ) :
    g.coeff e ∈ MulAction.fixedPoints H k :=
  fun γ ↦ hG.coeff_eq_self_of_map_ideal_eq (φ := MulSemiringAction.toRingEquiv H k γ) (hI γ) hg e

/-- Subfield version of `IsReducedGroebnerBasis.coeff_mem_fixedPoints`: every coefficient of every
element of the reduced monic Gröbner basis of an `H`-invariant ideal lies in
`FixedPoints.subfield H k`. -/
theorem IsReducedGroebnerBasis.coeff_mem_fixedPointsSubfield (hG : m.IsReducedGroebnerBasis G I)
    (hI : ∀ γ : H, I.map (MvPolynomial.map (MulSemiringAction.toRingHom H k γ)) = I)
    {g : MvPolynomial σ k} (hg : g ∈ G) (e : σ →₀ ℕ) :
    g.coeff e ∈ FixedPoints.subfield H k :=
  hG.coeff_mem_fixedPoints hI hg e

end FieldAction

end MonomialOrder
