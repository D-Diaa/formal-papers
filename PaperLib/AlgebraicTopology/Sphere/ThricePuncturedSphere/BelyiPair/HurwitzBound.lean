/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.Basic
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.PowerMap
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.Superelliptic

import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.RiemannHurwitz

/-!
# Uniform Ramification, Hurwitz's `84(g - 1)` Bound, and Concrete Belyi Pair Witnesses

This module establishes the positivity of the monodromy order triple, the regularity
characterizations via `|Aut(P)| = deg(P.β)` and `|Deck(P.β)| = deg(P.β)`, the orbifold Euler
identity for uniformly ramified analytic Belyi pairs, the genus–geometry trichotomy (spherical
iff `g = 0`, Euclidean iff `g = 1`, hyperbolic iff `g ≥ 2`), Hurwitz's sharp `84(g - 1)` degree,
automorphism, and deck-group bounds with `{2, 3, 7}` equality characterization, and concrete
non-vacuity witnesses on the power map `pow`, quadratic Chebyshev map `chebyshev`, superelliptic
torus cover `superelliptic`, and the non-uniformly-ramified degree-`3` cover of `s3Triple`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.AnalyticBelyiPair.orderTriple_pos`, `isRegular_iff_natCard_iso`,
  `isRegular_iff_natCard_deck`, `IsRegular.isUniformlyRamified`,
  `IsUniformlyRamified.eulerChar_eq_degree_mul_orbifoldEulerChar`,
  `IsUniformlyRamified.eulerChar_eq_degree_mul_inv_sum`: regularity, uniform ramification, and
  the orbifold Euler identity.
* `PaperLib.AnalyticBelyiPair.IsUniformlyRamified.geometryType_eq_spherical_iff_genus_eq_zero`,
  `IsUniformlyRamified.geometryType_eq_euclidean_iff_genus_eq_one`,
  `IsUniformlyRamified.geometryType_eq_hyperbolic_iff_two_le_genus`,
  `IsRegular.geometryType_eq_spherical_iff_genus_eq_zero`,
  `IsRegular.geometryType_eq_euclidean_iff_genus_eq_one`,
  `IsRegular.geometryType_eq_hyperbolic_iff_two_le_genus`: genus–geometry trichotomy.
* `PaperLib.AnalyticBelyiPair.IsUniformlyRamified.degree_le_84_mul_genus_sub_one`,
  `IsUniformlyRamified.degree_eq_84_mul_genus_sub_one_iff`,
  `IsRegular.degree_le_84_mul_genus_sub_one`,
  `IsRegular.natCard_iso_le_84_mul_genus_sub_one`,
  `IsRegular.natCard_deck_le_84_mul_genus_sub_one`: Hurwitz's sharp `84(g - 1)` bound.
* `PaperLib.AnalyticBelyiPair.isRegular_pow`, `isUniformlyRamified_pow`, `isPlaneTree_pow`,
  `isShabatPolynomial_pow`, `genus_pow`, `eulerChar_pow`, `cycleCounts_pow`,
  `totalRamification_pow`, `isPreclean_pow`, `not_isClean_pow`, `isClean_chebyshev`,
  `isRegular_chebyshev`, `isUniformlyRamified_chebyshev`, `genus_chebyshev`,
  `eulerChar_chebyshev`, `cycleCounts_chebyshev`, `isPlaneTree_chebyshev`,
  `orderTriple_chebyshev`, `cycleCounts_superelliptic`, `eulerChar_superelliptic`,
  `genus_superelliptic`, `totalRamification_superelliptic`, `orderTriple_superelliptic`,
  `geometryType_superelliptic`, `isRegular_superelliptic`,
  `isUniformlyRamified_superelliptic`, `not_isShabatPolynomial_superelliptic`,
  `not_isPlaneTree_superelliptic`, `not_isPreclean_superelliptic`, `not_isClean_superelliptic`,
  `exists_not_isUniformlyRamified_analyticBelyiPair`: concrete analytic Belyi pair witnesses.

## References

* O. Forster, *Lectures on Riemann Surfaces* (1981), Graduate Texts in Mathematics 81,
  Springer-Verlag, DOI 10.1007/978-1-4612-5961-9.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2011), Cambridge University Press, DOI 10.1017/cbo9781139048910.
* A. Hurwitz, *Ueber algebraische Gebilde mit eindeutigen Transformationen in sich*, Mathematische
  Annalen 41 (1892), 403–442, DOI 10.1007/bf01443420.

## Tags

Hurwitz bound, Belyi pair, uniform ramification, regular dessin, Chebyshev, superelliptic
-/

public section

open Equiv Equiv.Perm TauCeti

namespace PaperLib

namespace AnalyticBelyiPair

open RiemannSurface ThricePuncturedSphere TauCeti.AnalyticBelyiPair

universe u

/-! ### Uniform ramification, genus–geometry trichotomy, and Hurwitz's `84(g - 1)` bound -/

section HurwitzBound

variable {P : TauCeti.AnalyticBelyiPair.{u}}

variable (P) in
/-- All three component orders in `orderTriple P` are positive (`≥ 1`). -/
theorem orderTriple_pos :
    1 ≤ (orderTriple P).1 ∧ 1 ≤ (orderTriple P).2.1 ∧ 1 ≤ (orderTriple P).2.2 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [orderTriple_eq P ν, TauCeti.PermutationTriple.orderTriple_σ0,
    TauCeti.PermutationTriple.orderTriple_σ1, TauCeti.PermutationTriple.orderTriple_σinf]
  exact ⟨orderOf_pos _, orderOf_pos _, orderOf_pos _⟩

variable (P) in
/-- An analytic Belyi pair `P` is regular if and only if `|Aut(P)| = deg(P.β)`. -/
theorem isRegular_iff_natCard_iso : IsRegular P ↔ Nat.card (P.Iso P) = degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [isRegular_iff_monodromyTriple P ν, P.isRegular_monodromyTriple_iff_natCard_iso ν]

variable (P) in
/-- An analytic Belyi pair `P` is regular if and only if `|Deck(P.β)| = deg(P.β)`. -/
theorem isRegular_iff_natCard_deck : IsRegular P ↔ Nat.card (deck P.β) = degree P.β := by
  rw [isRegular_iff_natCard_iso P, Nat.card_congr P.isoMulEquivDeck.toEquiv]

/-- Every regular analytic Belyi pair is uniformly ramified. -/
theorem IsRegular.isUniformlyRamified (hP : IsRegular P) : IsUniformlyRamified P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  exact (isUniformlyRamified_iff_monodromyTriple P ν).mpr
    ((isRegular_iff_monodromyTriple P ν).mp hP).isUniformlyRamified

/-- **Orbifold Euler identity for uniformly ramified Belyi pairs**:
`(eulerChar P : ℚ) = deg(P.β) * orbifoldEulerChar P`. -/
theorem IsUniformlyRamified.eulerChar_eq_degree_mul_orbifoldEulerChar
    (hP : IsUniformlyRamified P) :
    (eulerChar P : ℚ) = (degree P.β : ℚ) * orbifoldEulerChar P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [eulerChar_eq P ν, orbifoldEulerChar_eq P ν, PermutationTriple.orbifoldEulerChar_def]
  exact ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP).eulerChar_eq_mul_orbifoldEulerChar

/-- Explicit reciprocal-order rational Euler identity for uniformly ramified Belyi pairs. -/
theorem IsUniformlyRamified.eulerChar_eq_degree_mul_inv_sum (hP : IsUniformlyRamified P) :
    (eulerChar P : ℚ) = (degree P.β : ℚ) *
      (((orderTriple P).1 : ℚ)⁻¹ + ((orderTriple P).2.1 : ℚ)⁻¹ +
        ((orderTriple P).2.2 : ℚ)⁻¹ - 1) := by
  rw [hP.eulerChar_eq_degree_mul_orbifoldEulerChar, orbifoldEulerChar_eq_orderTriple P,
    TauCeti.orbifoldEulerChar_def]

/-- A uniformly ramified analytic Belyi pair is spherical if and only if `genus P = 0`. -/
theorem IsUniformlyRamified.geometryType_eq_spherical_iff_genus_eq_zero
    (hP : IsUniformlyRamified P) : geometryType P = .spherical ↔ genus P = 0 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [geometryType_eq P ν, genus_eq P ν]
  exact TauCeti.PermutationTriple.geometryType_eq_spherical_iff_genus_eq_zero
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)
    ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP)

/-- A uniformly ramified analytic Belyi pair is Euclidean if and only if `genus P = 1`. -/
theorem IsUniformlyRamified.geometryType_eq_euclidean_iff_genus_eq_one
    (hP : IsUniformlyRamified P) : geometryType P = .euclidean ↔ genus P = 1 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [geometryType_eq P ν, genus_eq P ν]
  exact TauCeti.PermutationTriple.geometryType_eq_euclidean_iff_genus_eq_one
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)
    ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP)

/-- A uniformly ramified analytic Belyi pair is hyperbolic if and only if `2 ≤ genus P`. -/
theorem IsUniformlyRamified.geometryType_eq_hyperbolic_iff_two_le_genus
    (hP : IsUniformlyRamified P) : geometryType P = .hyperbolic ↔ 2 ≤ genus P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [geometryType_eq P ν, genus_eq P ν]
  exact TauCeti.PermutationTriple.geometryType_eq_hyperbolic_iff_two_le_genus
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)
    ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP)

/-- A regular analytic Belyi pair is spherical if and only if `genus P = 0`. -/
theorem IsRegular.geometryType_eq_spherical_iff_genus_eq_zero (hP : IsRegular P) :
    geometryType P = .spherical ↔ genus P = 0 :=
  hP.isUniformlyRamified.geometryType_eq_spherical_iff_genus_eq_zero

/-- A regular analytic Belyi pair is Euclidean if and only if `genus P = 1`. -/
theorem IsRegular.geometryType_eq_euclidean_iff_genus_eq_one (hP : IsRegular P) :
    geometryType P = .euclidean ↔ genus P = 1 :=
  hP.isUniformlyRamified.geometryType_eq_euclidean_iff_genus_eq_one

/-- A regular analytic Belyi pair is hyperbolic if and only if `2 ≤ genus P`. -/
theorem IsRegular.geometryType_eq_hyperbolic_iff_two_le_genus (hP : IsRegular P) :
    geometryType P = .hyperbolic ↔ 2 ≤ genus P :=
  hP.isUniformlyRamified.geometryType_eq_hyperbolic_iff_two_le_genus

/-- **Hurwitz's `84(g - 1)` degree bound for uniformly ramified Belyi pairs**. -/
theorem IsUniformlyRamified.degree_le_84_mul_genus_sub_one (hP : IsUniformlyRamified P)
    (hg : 2 ≤ genus P) : degree P.β ≤ 84 * (genus P - 1) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [genus_eq P ν] at hg ⊢
  exact TauCeti.PermutationTriple.degree_le_84_mul_genus_sub_one
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)
    ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP) hg

/-- **Equality in Hurwitz's `84(g - 1)` bound**: attained iff branch orders are `{2, 3, 7}`. -/
theorem IsUniformlyRamified.degree_eq_84_mul_genus_sub_one_iff (hP : IsUniformlyRamified P)
    (hg : 2 ≤ genus P) :
    degree P.β = 84 * (genus P - 1) ↔
      ({(orderTriple P).1, (orderTriple P).2.1, (orderTriple P).2.2} : Multiset ℕ) = {2, 3, 7} := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [genus_eq P ν] at hg ⊢; rw [orderTriple_eq P ν]
  exact TauCeti.PermutationTriple.degree_eq_84_mul_genus_sub_one_iff
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)
    ((isUniformlyRamified_iff_monodromyTriple P ν).mp hP) hg

/-- Every regular Belyi pair `P` of genus `≥ 2` satisfies `degree P.β ≤ 84 * (genus P - 1)`. -/
theorem IsRegular.degree_le_84_mul_genus_sub_one (hP : IsRegular P) (hg : 2 ≤ genus P) :
    degree P.β ≤ 84 * (genus P - 1) := hP.isUniformlyRamified.degree_le_84_mul_genus_sub_one hg

/-- **Hurwitz's `84(g - 1)` automorphism bound** for regular Belyi pairs of genus `≥ 2`. -/
theorem IsRegular.natCard_iso_le_84_mul_genus_sub_one (hP : IsRegular P) (hg : 2 ≤ genus P) :
    Nat.card (P.Iso P) ≤ 84 * (genus P - 1) :=
  ((isRegular_iff_natCard_iso P).mp hP).symm ▸ hP.degree_le_84_mul_genus_sub_one hg

/-- **Hurwitz's `84(g - 1)` deck-group bound** for regular Belyi pairs of genus `≥ 2`. -/
theorem IsRegular.natCard_deck_le_84_mul_genus_sub_one (hP : IsRegular P) (hg : 2 ≤ genus P) :
    Nat.card (deck P.β) ≤ 84 * (genus P - 1) :=
  ((isRegular_iff_natCard_deck P).mp hP).symm ▸ hP.degree_le_84_mul_genus_sub_one hg

end HurwitzBound

/-! ### Concrete analytic Belyi pair witnesses -/

section Witnesses

private theorem isoClass_pow {n : ℕ} (hn : n ≠ 0) :
    (pow hn).isoClass = .mk (TauCeti.PermutationTriple.transport (finCongr (degree_β_pow hn).symm)
      (TauCeti.PermutationTriple.cyclicTriple n)) := by
  obtain ⟨ν⟩ := (pow hn).nonempty_restrict_preimage_singleton_equiv basePt
  let ν' := ν.trans (finCongr (degree_β_pow hn))
  obtain ⟨hdeg, hiso⟩ := monodromyTriple_transport_eq (pow hn) ν'
  refine hiso.trans (PermutationTriple.isoClass_transport_eq_of_isoClass_eq (finCongr hdeg.symm) ?_)
  exact ((pow hn).isoClass_monodromyTriple_eq_cyclicTriple_iff ν').mpr
    (one_notMem_branchValues_β_pow hn)

/-- The power Belyi pair `pow hn` (`z ↦ zⁿ`) is regular for every `n ≠ 0`. -/
theorem isRegular_pow {n : ℕ} (hn : n ≠ 0) : IsRegular (pow hn) := by
  rw [isRegular_iff_isoClass, isoClass_pow hn, PermutationTriple.IsoClass.isRegular_mk,
    PermutationTriple.isRegular_transport_iff]
  exact TauCeti.PermutationTriple.isRegular_cyclicTriple hn

/-- The power Belyi pair `pow hn` (`z ↦ zⁿ`) is uniformly ramified for every `n ≠ 0`. -/
theorem isUniformlyRamified_pow {n : ℕ} (hn : n ≠ 0) : IsUniformlyRamified (pow hn) :=
  (isRegular_pow hn).isUniformlyRamified

/-- The power Belyi pair `pow hn` (`z ↦ zⁿ`) is a plane tree pair for every `n ≠ 0`. -/
theorem isPlaneTree_pow {n : ℕ} (hn : n ≠ 0) : IsPlaneTree (pow hn) := by
  rw [isPlaneTree_iff_isoClass, isoClass_pow hn, PermutationTriple.IsoClass.isPlaneTree_mk,
    TauCeti.PermutationTriple.isPlaneTree_transport_iff]
  exact TauCeti.PermutationTriple.isPlaneTree_cyclicTriple hn

/-- The power Belyi pair `pow hn` (`z ↦ zⁿ`) is a Shabat polynomial pair for every `n ≠ 0`. -/
theorem isShabatPolynomial_pow {n : ℕ} (hn : n ≠ 0) : IsShabatPolynomial (pow hn) :=
  (isPlaneTree_pow hn).isShabatPolynomial

/-- The power Belyi pair `pow hn` has genus `0`. -/
@[simp] theorem genus_pow {n : ℕ} (hn : n ≠ 0) : genus (pow hn) = 0 :=
  (isPlaneTree_pow hn).genus_eq_zero

/-- The power Belyi pair `pow hn` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_pow {n : ℕ} (hn : n ≠ 0) : eulerChar (pow hn) = 2 :=
  (genus_eq_zero_iff_eulerChar_eq_two (pow hn)).mp (genus_pow hn)

/-- The power Belyi pair `pow hn` has branch-point cycle counts `(1, n, 1)`. -/
@[simp] theorem cycleCounts_pow {n : ℕ} (hn : n ≠ 0) : cycleCounts (pow hn) = (1, n, 1) := by
  rw [cycleCounts_eq_isoClass, isoClass_pow hn, PermutationTriple.IsoClass.cycleCounts_mk,
    TauCeti.PermutationTriple.cycleCounts_transport,
    TauCeti.PermutationTriple.cycleCounts_cyclicTriple hn]

/-- The power Belyi pair `pow hn` has total ramification `2 * (n - 1)`. -/
@[simp] theorem totalRamification_pow {n : ℕ} (hn : n ≠ 0) :
    totalRamification (pow hn) = 2 * (n - 1) := by
  rw [(genus_eq_zero_iff_totalRamification (pow hn)).mp (genus_pow hn), degree_β_pow hn]

/-- The power Belyi pair `pow hn` is pre-clean (`σ₁ = 1`). -/
theorem isPreclean_pow {n : ℕ} (hn : n ≠ 0) : IsPreclean (pow hn) := by
  rw [isPreclean_iff_isoClass, isoClass_pow hn, PermutationTriple.IsoClass.isPreclean_mk,
    TauCeti.PermutationTriple.isPreclean_transport_iff, TauCeti.PermutationTriple.isPreclean_iff,
    TauCeti.PermutationTriple.cyclicTriple_σ1, mul_one]

/-- The power Belyi pair `pow hn` is never clean (`σ₁ = 1` fixes every sheet). -/
theorem not_isClean_pow {n : ℕ} (hn : n ≠ 0) : ¬ IsClean (pow hn) := by
  rw [isClean_iff_isoClass, isoClass_pow hn, PermutationTriple.IsoClass.isClean_mk,
    TauCeti.PermutationTriple.isClean_transport_iff, TauCeti.PermutationTriple.isClean_iff]
  exact fun ⟨_, hne⟩ ↦ hne ⟨0, Nat.pos_of_ne_zero hn⟩ rfl

private theorem monodromyTriple_chebyshev_eq (ν : chebyshev.restrict ⁻¹' {basePt} ≃ Fin 2) :
    chebyshev.isCoveringMap_restrict.monodromyTriple ν =
      TauCeti.PermutationTriple.chebyshevTriple := by
  have h0 : (chebyshev.isCoveringMap_restrict.monodromyTriple ν).σ0 = 1 := by
    rw [monodromyTriple_σ0_eq_one_iff, branchValues_β_chebyshev]; simp
  have h1_ne : (chebyshev.isCoveringMap_restrict.monodromyTriple ν).σ1 ≠ 1 := by
    rw [Ne, monodromyTriple_σ1_eq_one_iff, branchValues_β_chebyshev]; simp
  have hkey : ∀ σ : Perm (Fin 2), σ ≠ 1 → σ = Equiv.swap 0 1 := by decide
  exact TauCeti.PermutationTriple.ext_of_two h0 (hkey _ h1_ne)

private theorem isoClass_chebyshev :
    chebyshev.isoClass = .mk (TauCeti.PermutationTriple.transport (finCongr degree_β_chebyshev.symm)
      TauCeti.PermutationTriple.chebyshevTriple) := by
  obtain ⟨ν⟩ := chebyshev.nonempty_restrict_preimage_singleton_equiv basePt
  let ν' := ν.trans (finCongr degree_β_chebyshev)
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq chebyshev ν'
  rw [hiso, monodromyTriple_chebyshev_eq ν']

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` is clean (`σ₁ = (0 1)`). -/
theorem isClean_chebyshev : IsClean chebyshev := by
  rw [isClean_iff_isoClass, isoClass_chebyshev, PermutationTriple.IsoClass.isClean_mk,
    TauCeti.PermutationTriple.isClean_transport_iff, TauCeti.PermutationTriple.isClean_iff,
    TauCeti.PermutationTriple.chebyshevTriple_σ1]
  decide

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` is regular of degree `2`. -/
theorem isRegular_chebyshev : IsRegular chebyshev := by
  rw [isRegular_iff_isoClass, isoClass_chebyshev, PermutationTriple.IsoClass.isRegular_mk,
    PermutationTriple.isRegular_transport_iff,
    TauCeti.PermutationTriple.isRegular_iff_card_monodromyGroup]
  refine ⟨TauCeti.PermutationTriple.isConnected_chebyshevTriple, ?_⟩
  have hrot : finRotate 2 = TauCeti.PermutationTriple.chebyshevTriple.σ1 := by decide
  have hgrp : TauCeti.PermutationTriple.chebyshevTriple.monodromyGroup =
      Subgroup.zpowers (finRotate 2) := by
    rw [← TauCeti.PermutationTriple.closure_pair_eq_monodromyGroup,
      TauCeti.PermutationTriple.chebyshevTriple_σ0, hrot, Subgroup.closure_insert_one,
      Subgroup.zpowers_eq_closure]
  rw [hgrp, Nat.card_zpowers, orderOf_finRotate two_ne_zero]

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` is uniformly ramified. -/
theorem isUniformlyRamified_chebyshev : IsUniformlyRamified chebyshev :=
  isRegular_chebyshev.isUniformlyRamified

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` has genus `0`. -/
@[simp] theorem genus_chebyshev : genus chebyshev = 0 := by
  rw [genus_eq_isoClass, isoClass_chebyshev, PermutationTriple.IsoClass.genus_mk,
    TauCeti.PermutationTriple.genus_transport, TauCeti.PermutationTriple.genus_chebyshevTriple]

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_chebyshev : eulerChar chebyshev = 2 :=
  (genus_eq_zero_iff_eulerChar_eq_two chebyshev).mp genus_chebyshev

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` has cycle counts `(2, 1, 1)`. -/
@[simp] theorem cycleCounts_chebyshev : cycleCounts chebyshev = (2, 1, 1) := by
  rw [cycleCounts_eq_isoClass, isoClass_chebyshev, PermutationTriple.IsoClass.cycleCounts_mk,
    TauCeti.PermutationTriple.cycleCounts_transport,
    TauCeti.PermutationTriple.cycleCounts_eq_card_cycleData,
    TauCeti.PermutationTriple.cycleData_chebyshevTriple]
  decide

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` is a plane tree pair. -/
theorem isPlaneTree_chebyshev : IsPlaneTree chebyshev := by
  rw [isPlaneTree_iff_isShabatPolynomial_and_genus, isShabatPolynomial_iff_orbitCountInf,
    orbitCountInf_def, cycleCounts_chebyshev]
  exact ⟨rfl, genus_chebyshev⟩

/-- The quadratic Chebyshev Belyi pair `z ↦ 4z(1 - z)` has order triple `(1, 2, 2)`. -/
@[simp] theorem orderTriple_chebyshev : orderTriple chebyshev = (1, 2, 2) := by
  rw [orderTriple_eq_isoClass, isoClass_chebyshev, PermutationTriple.IsoClass.orderTriple_mk,
    TauCeti.PermutationTriple.orderTriple_transport,
    TauCeti.PermutationTriple.orderTriple_chebyshevTriple]

private theorem isoClass_superelliptic :
    superelliptic.isoClass = .mk (TauCeti.PermutationTriple.transport
      (finCongr degree_β_superelliptic.symm) TauCeti.PermutationTriple.torusTriple) := by
  obtain ⟨ν⟩ := superelliptic.nonempty_restrict_preimage_singleton_equiv basePt
  let ν' := ν.trans (finCongr degree_β_superelliptic)
  obtain ⟨hdeg, hiso⟩ := monodromyTriple_transport_eq superelliptic ν'
  refine hiso.trans (PermutationTriple.isoClass_transport_eq_of_isoClass_eq (finCongr hdeg.symm) ?_)
  exact isoClass_monodromyTriple_superelliptic_eq_torusTriple ν'

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has branch-point cycle counts `(1, 1, 2)`. -/
@[simp] theorem cycleCounts_superelliptic : cycleCounts superelliptic = (1, 1, 2) := by
  rw [cycleCounts_eq_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.cycleCounts_mk,
    TauCeti.PermutationTriple.cycleCounts_transport,
    TauCeti.PermutationTriple.cycleCounts_torusTriple]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has Euler characteristic `0`. -/
@[simp] theorem eulerChar_superelliptic : eulerChar superelliptic = 0 := by
  rw [eulerChar_eq_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.eulerChar_mk,
    TauCeti.PermutationTriple.eulerChar_transport, TauCeti.PermutationTriple.eulerChar_torusTriple]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has genus `1`. -/
@[simp] theorem genus_superelliptic : genus superelliptic = 1 := by
  rw [genus_eq_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.genus_mk,
    TauCeti.PermutationTriple.genus_transport, TauCeti.PermutationTriple.genus_torusTriple]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has total ramification `8`. -/
@[simp] theorem totalRamification_superelliptic : totalRamification superelliptic = 8 := by
  rw [totalRamification_eq superelliptic, degree_β_superelliptic, genus_superelliptic]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has order triple `(4, 4, 2)`. -/
@[simp] theorem orderTriple_superelliptic : orderTriple superelliptic = (4, 4, 2) := by
  rw [orderTriple_eq_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.orderTriple_mk,
    TauCeti.PermutationTriple.orderTriple_transport,
    TauCeti.PermutationTriple.orderTriple_torusTriple]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` has Euclidean geometry type. -/
@[simp] theorem geometryType_superelliptic : geometryType superelliptic = .euclidean := by
  rw [geometryType_eq_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.geometryType_mk,
    TauCeti.PermutationTriple.geometryType_transport,
    TauCeti.PermutationTriple.geometryType_torusTriple]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` is regular (`|Aut| = 4`). -/
theorem isRegular_superelliptic : IsRegular superelliptic := by
  rw [isRegular_iff_natCard_iso, natCard_iso_superelliptic, degree_β_superelliptic]

/-- The superelliptic torus Belyi pair `y⁴ = t(t - 1)` is uniformly ramified. -/
theorem isUniformlyRamified_superelliptic : IsUniformlyRamified superelliptic :=
  isRegular_superelliptic.isUniformlyRamified

/-- The superelliptic torus Belyi pair is not a Shabat polynomial pair (`c_∞ = 2 ≠ 1`). -/
theorem not_isShabatPolynomial_superelliptic : ¬ IsShabatPolynomial superelliptic := by
  rw [isShabatPolynomial_iff_orbitCountInf, orbitCountInf_def, cycleCounts_superelliptic]; decide

/-- The superelliptic torus Belyi pair is not a plane tree pair. -/
theorem not_isPlaneTree_superelliptic : ¬ IsPlaneTree superelliptic :=
  fun h ↦ not_isShabatPolynomial_superelliptic h.isShabatPolynomial

/-- The superelliptic torus Belyi pair is not pre-clean (`ord(σ₁) = 4`). -/
theorem not_isPreclean_superelliptic : ¬ IsPreclean superelliptic := by
  rw [isPreclean_iff_isoClass, isoClass_superelliptic, PermutationTriple.IsoClass.isPreclean_mk,
    TauCeti.PermutationTriple.isPreclean_transport_iff, TauCeti.PermutationTriple.isPreclean_iff,
    TauCeti.PermutationTriple.torusTriple_σ1]; decide

/-- The superelliptic torus Belyi pair is not clean. -/
theorem not_isClean_superelliptic : ¬ IsClean superelliptic :=
  fun h ↦ not_isPreclean_superelliptic h.isPreclean

/-- Filling the degree-`3` cover of `s3Triple` produces a non-regular, non-uniformly-ramified
analytic Belyi pair of degree `3`, witnessing non-tautology of `IsRegular` and
`IsUniformlyRamified` on `TauCeti.AnalyticBelyiPair.{0}`. -/
theorem exists_not_isUniformlyRamified_analyticBelyiPair :
    ∃ P : TauCeti.AnalyticBelyiPair.{0},
      degree P.β = 3 ∧ ¬ IsUniformlyRamified P ∧ ¬ IsRegular P := by
  obtain ⟨P, hP⟩ := Quotient.mk_surjective
    ((isoClassEquivConnectedIsoClass 3).symm
      (TauCeti.ConnectedIsoClass.mk
        ⟨TauCeti.PermutationTriple.s3Triple, TauCeti.PermutationTriple.isConnected_s3Triple⟩))
  have hnot : ¬ IsUniformlyRamified P.1 := by
    obtain ⟨ν⟩ := P.1.nonempty_restrict_preimage_singleton_equiv basePt
    let ν' := ν.trans (finCongr P.2)
    have hmk := congrArg (isoClassEquivConnectedIsoClass 3) hP
    rw [(isoClassEquivConnectedIsoClass 3).apply_symm_apply,
      isoClassEquivConnectedIsoClass_mk P ν'] at hmk
    have hiso : TauCeti.PermutationTriple.IsoClass.mk
        (P.1.isCoveringMap_restrict.monodromyTriple ν') =
        TauCeti.PermutationTriple.IsoClass.mk TauCeti.PermutationTriple.s3Triple := by
      simpa only [TauCeti.ConnectedIsoClass.forget_mk] using
        congrArg TauCeti.ConnectedIsoClass.forget hmk
    rw [isUniformlyRamified_iff_monodromyTriple P.1 ν',
      ← PermutationTriple.IsoClass.isUniformlyRamified_mk, hiso,
      PermutationTriple.IsoClass.isUniformlyRamified_mk,
      TauCeti.PermutationTriple.isUniformlyRamified_iff_cycleCounts_orderTriple,
      TauCeti.PermutationTriple.cycleCounts_eq_card_cycleData,
      TauCeti.PermutationTriple.cycleData_s3Triple,
      TauCeti.PermutationTriple.orderTriple_s3Triple]
    decide
  exact ⟨P.1, P.2, hnot, fun hreg ↦ hnot hreg.isUniformlyRamified⟩

end Witnesses

end AnalyticBelyiPair

end PaperLib
