/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsRealClosed.RealClosure.OrderConvexValuation.BaerKrull
public import PaperLib.FieldTheory.OrderedField.ArtinSchreierReal.FormallyRealCone
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.TFAE

/-!
# Chevalley's Place Extension, Krull's Integral Closure Intersection, and Baer–Krull Theory

This module develops valuation subrings, local dominance, Chevalley's place and valuation
extension theorems, Krull's intersection characterization of integral closure, and the Baer–Krull
correspondence for order-convex valuation rings in `namespace PaperLib.FieldTheory.Valuation`,
bridging `Mathlib.RingTheory.Valuation`,
`PaperLib.FieldTheory.OrderedField.ArtinSchreierReal.FormallyRealCone`, and
`PaperLib.FieldTheory.IsRealClosed.RealClosure.OrderConvexValuation.BaerKrull`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FieldTheory.Valuation.IsValuationSubring`: intrinsic predicate
  `∀ x : K, x ∈ R ∨ x⁻¹ ∈ R` on `Subring K`, with bridge `toValuationSubring` to
  `ValuationSubring K`.
* `PaperLib.FieldTheory.Valuation.LocallyDominates`: local dominance partial order on subrings of
  a field `K` (`LocallyDominates R S` means `S` locally dominates `R`, matching `R ≤ S` in
  `LocalSubring K`).
* `PaperLib.FieldTheory.Valuation.IsConvexValuationRing`: order-convexity (compatibility) of a
  valuation subring `V : ValuationSubring K` relative to an ordering cone `O : OrderingCone K`.
* `PaperLib.FieldTheory.Valuation.compatibleOrderingConesEquiv`,
  `PaperLib.FieldTheory.Valuation.residueOrderingCone`: equivalence with
  `PaperLib.OrderConvexValuation.compatibleOrderings V` and induced ordering cone on
  `IsLocalRing.ResidueField V`.

## Main results

* `PaperLib.FieldTheory.Valuation.isMax_localSubring_iff_isValuationSubring`: maximal local
  subrings under local dominance are precisely the valuation subrings of `K`.
* `PaperLib.FieldTheory.Valuation.chevalley_localSubring_dominates_exists`,
  `PaperLib.FieldTheory.Valuation.chevalley_primeCenter_exists`,
  `PaperLib.FieldTheory.Valuation.chevalley_placeExtension_exists`,
  `PaperLib.FieldTheory.Valuation.chevalley_placeExtension_image_subset_nonunits`,
  `PaperLib.FieldTheory.Valuation.chevalley_ringHom_extension_exists`,
  `PaperLib.FieldTheory.Valuation.chevalley_valuationSubring_extension_exists`: Chevalley's place
  and valuation extension theorems.
* `PaperLib.FieldTheory.Valuation.integrallyClosed_eq_inter_valuationSubrings`,
  `PaperLib.FieldTheory.Valuation.mem_integralClosure_iff_forall_valuationSubring`,
  `PaperLib.FieldTheory.Valuation.isIntegrallyClosedIn_iff_eq_iInf_valuationSubrings`,
  `PaperLib.FieldTheory.Valuation.isIntegrallyClosedIn_iff_coe_eq_iInter_valuationSubrings`:
  Krull's characterization of integral closure as the intersection of valuation overrings.
* `PaperLib.FieldTheory.Valuation.isConvexValuationRing_tfae`,
  `PaperLib.FieldTheory.Valuation.isConvexValuationRing_mono_overring`,
  `PaperLib.FieldTheory.Valuation.isConvexValuationRing_total`: five-way equivalence, overring
  stability, and chain property for order-convex valuation rings.
* `PaperLib.FieldTheory.Valuation.baerKrull_fiber_nonempty_equiv`,
  `PaperLib.FieldTheory.Valuation.baerKrull_correspondence_nonempty_equiv`,
  `PaperLib.FieldTheory.Valuation.baerKrull_fiber_card`,
  `PaperLib.FieldTheory.Valuation.baerKrull_compatibleOrderings_card`,
  `PaperLib.FieldTheory.Valuation.baerKrull_compatibleOrderings_card_eq_mul_valueGroup`:
  Baer–Krull fiber and global product bijections together with `Nat.card` cardinality identities.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley, Chapter 5, Theorem 5.21 & Corollary 5.22, MR242802.
* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), 2nd printing,
  Springer-Verlag, Berlin, Ch. VI, §1, nos. 1--4, ISBN 3-540-19371-5.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 10, Theorems 10.2 and 10.4, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [T. Y. Lam, *An introduction to real algebra*][lam_1984] (1984), Rocky Mountain Journal of
  Mathematics 14(4), 767--814, Section 7, doi:10.1216/RMJ-1984-14-4-767.
* A. J. Engler and A. Prestel, *Valued Fields* (2005), Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, Sections 2.2 and 3.1, Theorems 2.2.5 and 3.1.3,
  doi:10.1007/3-540-30035-X, ISBN 3-540-24221-X.

## Tags

valuation subring, local dominance, Chevalley extension theorem, Krull integral closure,
order-convex valuation ring, Baer--Krull theorem
-/

public section

namespace PaperLib.FieldTheory.Valuation

open PaperLib.FieldTheory.OrderedValuation
open scoped LaurentSeries

universe u v

/-! ### Section 1: Valuation Subrings -/

/-- A subring `R` of a field `K` is a valuation subring if for every `x : K`, either `x ∈ R` or
`x⁻¹ ∈ R`. -/
@[expose]
def IsValuationSubring {K : Type u} [Field K] (R : Subring K) : Prop :=
  ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R

/-- Definitional characterization of `IsValuationSubring`. -/
theorem isValuationSubring_def {K : Type u} [Field K] (R : Subring K) :
    IsValuationSubring R = ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R :=
  rfl

/-- Characterization of `IsValuationSubring`. -/
theorem isValuationSubring_iff {K : Type u} [Field K] {R : Subring K} :
    IsValuationSubring R ↔ ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R :=
  Iff.rfl

/-- Package a subring satisfying `IsValuationSubring` as a Mathlib `ValuationSubring K`. -/
@[expose]
def IsValuationSubring.toValuationSubring {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) : ValuationSubring K where
  toSubring := R
  mem_or_inv_mem' := hR

/-- The underlying subring of `hR.toValuationSubring` is `R`. -/
@[simp]
theorem IsValuationSubring.toValuationSubring_toSubring {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) : hR.toValuationSubring.toSubring = R :=
  rfl

/-- Membership in `hR.toValuationSubring` agrees with membership in `R`. -/
@[simp, grind =]
theorem IsValuationSubring.mem_toValuationSubring {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) {x : K} : x ∈ hR.toValuationSubring ↔ x ∈ R :=
  Iff.rfl

/-- The underlying subring of every `ValuationSubring K` satisfies `IsValuationSubring`. -/
theorem isValuationSubring_of_valuationSubring {K : Type u} [Field K] (V : ValuationSubring K) :
    IsValuationSubring V.toSubring :=
  V.mem_or_inv_mem

/-- A subring satisfies `IsValuationSubring` if and only if it is the underlying subring of a
`ValuationSubring K`. -/
theorem isValuationSubring_iff_exists_valuationSubring {K : Type u} [Field K] {R : Subring K} :
    IsValuationSubring R ↔ ∃ V : ValuationSubring K, V.toSubring = R :=
  ⟨fun hR ↦ ⟨hR.toValuationSubring, rfl⟩, fun ⟨V, hV⟩ ↦ hV ▸ V.mem_or_inv_mem⟩

/-- The full field `⊤ : Subring K` is a valuation subring. -/
theorem isValuationSubring_top (K : Type u) [Field K] :
    IsValuationSubring (⊤ : Subring K) :=
  fun _ ↦ Or.inl trivial

/-- Every subring of `K` containing a valuation subring is itself a valuation subring. -/
theorem IsValuationSubring.mono_overring {K : Type u} [Field K] {R S : Subring K}
    (hR : IsValuationSubring R) (hRS : R ≤ S) : IsValuationSubring S :=
  fun x ↦ (hR x).imp (fun hx ↦ hRS hx) (fun hxi ↦ hRS hxi)

/-- The pullback of a valuation subring along a field homomorphism is a valuation subring. -/
theorem IsValuationSubring.comap {K : Type u} [Field K] {L : Type v} [Field L]
    (f : K →+* L) {R : Subring L} (hR : IsValuationSubring R) :
    IsValuationSubring (R.comap f) := fun x ↦ by
  simpa [Subring.mem_comap, map_inv₀] using hR (f x)

/-- Every valuation subring is a local ring. -/
theorem IsValuationSubring.isLocalRing {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) : IsLocalRing R := by
  change IsLocalRing hR.toValuationSubring
  infer_instance

/-- Every valuation subring is a `ValuationRing`. -/
theorem IsValuationSubring.valuationRing {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) : ValuationRing R := by
  change ValuationRing hR.toValuationSubring
  infer_instance

/-- Every valuation subring is integrally closed in its ambient field. -/
theorem IsValuationSubring.isIntegrallyClosed {K : Type u} [Field K] {R : Subring K}
    (hR : IsValuationSubring R) : IsIntegrallyClosed R := by
  change IsIntegrallyClosed hR.toValuationSubring
  infer_instance

/-! ### Section 2: Local Dominance and Chevalley's Extension Theorem -/

/-- `LocallyDominates R S` holds when `R ≤ S` and the inclusion `R →+* S` is a local ring
homomorphism (for local subrings, equivalently `𝔪_R = 𝔪_S ∩ R`). Note the argument order:
`LocallyDominates R S` means `S` locally dominates `R`, matching `R ≤ S` in `LocalSubring K`. -/
@[expose]
def LocallyDominates {K : Type u} [Field K] (R S : Subring K) : Prop :=
  ∃ h : R ≤ S, IsLocalHom (Subring.inclusion h)

/-- Definitional characterization of `LocallyDominates`. -/
theorem locallyDominates_def {K : Type u} [Field K] (R S : Subring K) :
    LocallyDominates R S = ∃ h : R ≤ S, IsLocalHom (Subring.inclusion h) :=
  rfl

/-- Local dominance is equivalent to `R ≤ S` together with `𝔪_R = 𝔪_S.comap (Subring.inclusion h)`
for local subrings. -/
theorem locallyDominates_iff_maximalIdeal_comap {K : Type u} [Field K]
    (R S : Subring K) [IsLocalRing R] [IsLocalRing S] :
    LocallyDominates R S ↔
      ∃ h : R ≤ S,
        IsLocalRing.maximalIdeal R =
          (IsLocalRing.maximalIdeal S).comap (Subring.inclusion h) := by
  refine exists_congr fun h ↦ ?_
  have ht : IsLocalHom (Subring.inclusion h) ↔
      (IsLocalRing.maximalIdeal S).comap (Subring.inclusion h) = IsLocalRing.maximalIdeal R :=
    (IsLocalRing.local_hom_tfae (Subring.inclusion h)).out 1 5
  exact ht.trans eq_comm

/-- Local dominance agrees with the partial order on Mathlib's `LocalSubring K`. -/
theorem locallyDominates_iff_localSubring_le {K : Type u} [Field K]
    (R S : LocalSubring K) :
    LocallyDominates R.toSubring S.toSubring ↔ R ≤ S :=
  LocalSubring.le_def.symm

/-- Local dominance is reflexive. -/
theorem locallyDominates_refl {K : Type u} [Field K] (R : Subring K) :
    LocallyDominates R R :=
  ⟨le_rfl, by
    change IsLocalHom (RingHom.id R)
    infer_instance⟩

/-- Local dominance is transitive. -/
theorem locallyDominates_trans {K : Type u} [Field K] {R S T : Subring K}
    (hRS : LocallyDominates R S) (hST : LocallyDominates S T) :
    LocallyDominates R T := by
  rcases hRS with ⟨h₁, hloc₁⟩
  rcases hST with ⟨h₂, hloc₂⟩
  refine ⟨le_trans h₁ h₂, ?_⟩
  have hcomp : Subring.inclusion (le_trans h₁ h₂) =
      (Subring.inclusion h₂).comp (Subring.inclusion h₁) := by
    ext x; rfl
  rw [hcomp]
  infer_instance

/-- Local dominance is antisymmetric. -/
theorem locallyDominates_antisymm {K : Type u} [Field K] {R S : Subring K}
    (hRS : LocallyDominates R S) (hSR : LocallyDominates S R) : R = S :=
  le_antisymm hRS.1 hSR.1

/-- A local subring of `K` is maximal with respect to local dominance if and only if its
underlying subring is a valuation subring of `K`. -/
theorem isMax_localSubring_iff_isValuationSubring {K : Type u} [Field K] (R : LocalSubring K) :
    IsMax R ↔ IsValuationSubring R.toSubring := by
  rw [LocalSubring.isMax_iff, isValuationSubring_iff_exists_valuationSubring]
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨V, rfl⟩
  · rintro ⟨V, hV⟩
    refine ⟨V, LocalSubring.toSubring_injective hV⟩

/-- Every local subring of a field `K` is locally dominated by a valuation subring of `K`. -/
theorem chevalley_localSubring_dominates_exists {K : Type u} [Field K]
    (R : Subring K) [IsLocalRing R] :
    ∃ V : ValuationSubring K, LocallyDominates R V.toSubring := by
  obtain ⟨V, hV⟩ := (⟨R⟩ : LocalSubring K).exists_le_valuationSubring
  exact ⟨V, (locallyDominates_iff_localSubring_le ⟨R⟩ V.toLocalSubring).mpr hV⟩

/-- **Chevalley's Prime-Center Extension Theorem**: for every subring `A` of a field `K` and every
prime ideal `P` of `A`, there exists a valuation subring `V` of `K` containing `A` whose maximal
ideal contracts to `P`. -/
theorem chevalley_primeCenter_exists {K : Type u} [Field K]
    (A : Subring K) (P : Ideal A) [P.IsPrime] :
    ∃ (V : ValuationSubring K) (h : A ≤ V.toSubring),
      (IsLocalRing.maximalIdeal V).comap (A.subtype.codRestrict V fun x ↦ h x.2) = P := by
  let L : LocalSubring K := LocalSubring.ofPrime A P
  obtain ⟨V, hLV⟩ := L.exists_le_valuationSubring
  rcases LocalSubring.le_def.mp hLV with ⟨hLV_sub, hloc⟩
  have hAL : A ≤ L.toSubring := LocalSubring.le_ofPrime A P
  have hAV : A ≤ V.toSubring := le_trans hAL hLV_sub
  refine ⟨V, hAV, ?_⟩
  have ht : IsLocalHom (Subring.inclusion hLV_sub) ↔
      (IsLocalRing.maximalIdeal V.toLocalSubring.toSubring).comap (Subring.inclusion hLV_sub) =
        IsLocalRing.maximalIdeal L.toSubring :=
    (IsLocalRing.local_hom_tfae (Subring.inclusion hLV_sub)).out 1 5
  have hmaxL :
      (IsLocalRing.maximalIdeal V.toLocalSubring.toSubring).comap (Subring.inclusion hLV_sub) =
        IsLocalRing.maximalIdeal L.toSubring :=
    ht.mp hloc
  ext a
  have ha : a ∈ P ↔
      Subring.inclusion hAL a ∈ IsLocalRing.maximalIdeal L.toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L.toSubring P a).symm
  rw [ha, ← hmaxL]
  rfl

/-- **Chevalley's Place / Valuation Extension Theorem**: for every subring `A` of a field `K` and
every proper ideal `I ≠ ⊤` of `A`, there exists a valuation subring `V` of `K` containing `A`
such that `I` is contained in the contraction of the maximal ideal of `V`. -/
theorem chevalley_placeExtension_exists {K : Type u} [Field K]
    (A : Subring K) (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ (V : ValuationSubring K) (h : A ≤ V.toSubring),
      I ≤ (IsLocalRing.maximalIdeal V).comap (A.subtype.codRestrict V fun x ↦ h x.2) := by
  obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hI
  have : M.IsPrime := hMmax.isPrime
  obtain ⟨V, hAV, hcomap⟩ := chevalley_primeCenter_exists A M
  exact ⟨V, hAV, hcomap.symm ▸ hIM⟩

/-- Image-in-nonunits formulation of Chevalley's extension theorem: for every proper ideal `I ≠ ⊤`
of a subring `A ≤ K`, there exists `V : ValuationSubring K` containing `A` with
`A.subtype '' I ⊆ V.nonunits`. -/
theorem chevalley_placeExtension_image_subset_nonunits {K : Type u} [Field K]
    (A : Subring K) (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ V : ValuationSubring K, A ≤ V.toSubring ∧ (A.subtype '' (I : Set A)) ⊆ V.nonunits := by
  obtain ⟨V, hAV, hImax⟩ := chevalley_placeExtension_exists A I hI
  refine ⟨V, hAV, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hmem : (⟨(a : K), hAV a.2⟩ : V) ∈ IsLocalRing.maximalIdeal V := hImax ha
  refine ⟨(ValuationSubring.valuation_le_one_iff V _).mpr (hAV a.2), ?_⟩
  rintro ⟨u, hu⟩
  refine (IsLocalRing.mem_maximalIdeal _).mp hmem ?_
  refine isUnit_iff_exists_inv.mpr ⟨u, Subtype.ext ?_⟩
  change (a : K) * (u : K) = 1
  have hu' : (u : K) * (a : K) = 1 := hu
  rw [mul_comm]
  exact hu'

/-- Homomorphism form of Chevalley's extension theorem: for any ring homomorphism `φ : A →+* L`
from a subring `A ≤ K` into an integral domain `L`, there exists a valuation subring `V` of `K`
containing `A` whose maximal ideal contracts to `RingHom.ker φ`. -/
theorem chevalley_ringHom_extension_exists {K : Type u} [Field K] {L : Type v}
    [CommRing L] [IsDomain L] (A : Subring K) (φ : A →+* L) :
    ∃ (V : ValuationSubring K) (h : A ≤ V.toSubring),
      (IsLocalRing.maximalIdeal V).comap (A.subtype.codRestrict V fun x ↦ h x.2) =
        RingHom.ker φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  exact chevalley_primeCenter_exists A (RingHom.ker φ)

/-- **Extension of valuation subrings along field embeddings**: for any field homomorphism
`f : K →+* L` and any valuation subring `V` of `K`, there exists a valuation subring `W` of `L`
lying over `V` (i.e., `W.comap f = V`). -/
theorem chevalley_valuationSubring_extension_exists {K : Type u} [Field K] {L : Type v} [Field L]
    (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  let fV : V →+* L := f.comp V.toSubring.subtype
  obtain ⟨W, hW_range, hloc⟩ := IsLocalRing.exists_factor_valuationRing fV
  refine ⟨W, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hfx
    by_contra hxV
    have hxiV : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
    have hx0 : x ≠ 0 := fun h0 ↦ hxV (h0 ▸ zero_mem V)
    have hxi_max : (⟨x⁻¹, hxiV⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hunit
      rcases hunit with ⟨u, hu⟩
      have hu_inv : ((u⁻¹ : Vˣ) : V).1 = x := by
        have hmul : ((u⁻¹ : Vˣ) : V).1 * ((u : V) : K) = 1 := by
          exact_mod_cast congrArg Subtype.val u.inv_mul
        have hu1 : ((u : V) : K) = x⁻¹ := congrArg Subtype.val hu
        rw [hu1] at hmul
        calc
          ((u⁻¹ : Vˣ) : V).1 = ((u⁻¹ : Vˣ) : V).1 * x⁻¹ * x := by field_simp [hx0]
          _ = 1 * x := by rw [hmul]
          _ = x := one_mul x
      exact hxV (hu_inv ▸ ((u⁻¹ : Vˣ) : V).2)
    have hfx_inv_nonunit : ¬ IsUnit ((fV.codRestrict W.toSubring hW_range) ⟨x⁻¹, hxiV⟩) := by
      intro hu
      have hVunit : IsUnit (⟨x⁻¹, hxiV⟩ : V) := isUnit_of_map_unit _ _ hu
      exact (IsLocalRing.mem_maximalIdeal _).mp hxi_max hVunit
    have hfx_inv_unit : IsUnit ((fV.codRestrict W.toSubring hW_range) ⟨x⁻¹, hxiV⟩) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext ?_⟩
      change f x⁻¹ * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    exact hfx_inv_nonunit hfx_inv_unit
  · intro hxV
    exact hW_range ⟨x, hxV⟩

/-! ### Section 3: Krull's Theorem on Integral Closure as Intersection of Valuation Overrings -/

/-- **Krull's Theorem on Integral Closure**: for any subring `A` of a field `K`, the integral
closure of `A` in `K` equals the intersection of all valuation subrings of `K` containing `A`. -/
theorem integrallyClosed_eq_inter_valuationSubrings {K : Type u} [Field K] (A : Subring K) :
    (integralClosure A K).toSubring =
      ⨅ V : {V : ValuationSubring K // A ≤ V.toSubring}, V.1.toSubring := by
  have h := iInf_valuationSubring_superset (s := (A : Set K))
  rw [Subring.closure_eq] at h
  rw [← h]
  ext x
  simp only [Subring.mem_iInf]
  exact ⟨fun hall ⟨V, hAV⟩ ↦ hall ⟨V, hAV⟩, fun hall ⟨V, hAV⟩ ↦ hall ⟨V, hAV⟩⟩

/-- Elementwise Krull characterization: `x ∈ K` is integral over `A ≤ K` if and only if `x`
belongs to every valuation subring of `K` containing `A`. -/
theorem mem_integralClosure_iff_forall_valuationSubring {K : Type u} [Field K]
    (A : Subring K) {x : K} :
    IsIntegral A x ↔ ∀ V : ValuationSubring K, A ≤ V.toSubring → x ∈ V := by
  have h := SetLike.ext_iff.mp (integrallyClosed_eq_inter_valuationSubrings A) x
  rw [Subring.mem_iInf] at h
  change x ∈ (integralClosure A K).toSubring ↔ _
  rw [h]
  exact ⟨fun hall V hAV ↦ hall ⟨V, hAV⟩, fun hall ⟨V, hAV⟩ ↦ hall V hAV⟩

/-- Separating valuation overring for non-integral elements: if `x ∈ K` is not integral over
`A ≤ K`, then there exists a valuation subring `V` of `K` containing `A` with `x ∉ V`. -/
theorem exists_valuationSubring_notMem_of_not_isIntegral {K : Type u} [Field K]
    (A : Subring K) {x : K} (hx : ¬ IsIntegral A x) :
    ∃ V : ValuationSubring K, A ≤ V.toSubring ∧ x ∉ V := by
  by_contra hall
  push Not at hall
  exact hx ((mem_integralClosure_iff_forall_valuationSubring A).mpr hall)

/-- A subring `A` of `K` is integrally closed in `K` if and only if `A` equals the infimum of all
valuation subrings of `K` containing `A`. -/
theorem isIntegrallyClosedIn_iff_eq_iInf_valuationSubrings {K : Type u} [Field K]
    (A : Subring K) :
    IsIntegrallyClosedIn A K ↔
      A = ⨅ V : {V : ValuationSubring K // A ≤ V.toSubring}, V.1.toSubring := by
  rw [← integrallyClosed_eq_inter_valuationSubrings A]
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      exact isIntegral_algebraMap (x := (⟨x, hx⟩ : A))
    · intro hx
      obtain ⟨y, hy⟩ := h.isIntegral_iff.mp hx
      exact hy ▸ y.2
  · intro h
    refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
    · have hxA : x ∈ A := by
        rw [h]
        exact hx
      exact ⟨⟨x, hxA⟩, rfl⟩
    · exact hy ▸ isIntegral_algebraMap (x := y)

/-- Set-intersection form of Krull's theorem for integrally closed subrings of `K`. -/
theorem isIntegrallyClosedIn_iff_coe_eq_iInter_valuationSubrings {K : Type u} [Field K]
    (A : Subring K) :
    IsIntegrallyClosedIn A K ↔
      (A : Set K) = ⋂ (V : ValuationSubring K) (_ : A ≤ V.toSubring), (V : Set K) := by
  rw [isIntegrallyClosedIn_iff_eq_iInf_valuationSubrings]
  constructor
  · intro h
    ext x
    have hx := SetLike.ext_iff.mp h x
    rw [Subring.mem_iInf] at hx
    simp only [SetLike.mem_coe, Set.mem_iInter]
    exact ⟨fun hxA V hAV ↦ (hx.mp hxA) ⟨V, hAV⟩, fun hall ↦ hx.mpr fun ⟨V, hAV⟩ ↦ hall V hAV⟩
  · intro h
    ext x
    have hx := Set.ext_iff.mp h x
    simp only [SetLike.mem_coe, Set.mem_iInter] at hx
    rw [Subring.mem_iInf]
    exact ⟨fun hxA ⟨V, hAV⟩ ↦ (hx.mp hxA) V hAV, fun hall ↦ hx.mpr fun V hAV ↦ hall ⟨V, hAV⟩⟩

/-! ### Section 4: Order-Convex Valuation Rings and the Baer–Krull Correspondence -/

/-- A valuation subring `V` of a field `K` is convex (compatible) with respect to an ordering
cone `O : OrderingCone K` if whenever `a, b ∈ V` and `a ≤_O x ≤_O b` (i.e. `x - a ∈ O` and
`b - x ∈ O`), we have `x ∈ V`. -/
@[expose]
def IsConvexValuationRing {K : Type u} [Field K] (O : OrderingCone K)
    (V : ValuationSubring K) : Prop :=
  ∀ ⦃a b x : K⦄, a ∈ V → b ∈ V → x - a ∈ O → b - x ∈ O → x ∈ V

/-- Definitional characterization of `IsConvexValuationRing`. -/
theorem isConvexValuationRing_def {K : Type u} [Field K] (O : OrderingCone K)
    (V : ValuationSubring K) :
    IsConvexValuationRing O V =
      ∀ ⦃a b x : K⦄, a ∈ V → b ∈ V → x - a ∈ O → b - x ∈ O → x ∈ V :=
  rfl

/-- Unfolding lemma for `IsConvexValuationRing`. -/
theorem isConvexValuationRing_iff {K : Type u} [Field K] {O : OrderingCone K}
    {V : ValuationSubring K} :
    IsConvexValuationRing O V ↔
      ∀ ⦃a b x : K⦄, a ∈ V → b ∈ V → x - a ∈ O → b - x ∈ O → x ∈ V :=
  Iff.rfl

/-- Bridge to `ValuationSubring.IsOrderConvex` under the linear order induced by `O`. -/
theorem isConvexValuationRing_iff_isOrderConvex {K : Type u} [Field K]
    (O : OrderingCone K) (V : ValuationSubring K) :
    IsConvexValuationRing O V ↔ @ValuationSubring.IsOrderConvex K _ O.toLinearOrder V := by
  let : LinearOrder K := O.toLinearOrder
  have : IsStrictOrderedRing K := O.isStrictOrderedRing
  rw [isConvexValuationRing_iff, ValuationSubring.isOrderConvex_iff]
  constructor
  · intro h a b x ha hb hax hxb
    exact h ha hb (O.toLinearOrder_le_iff.mp hax) (O.toLinearOrder_le_iff.mp hxb)
  · intro h a b x ha hb hax hxb
    exact h ha hb (O.toLinearOrder_le_iff.mpr hax) (O.toLinearOrder_le_iff.mpr hxb)

/-- Under an ambient ordered-field structure on `K`, `IsConvexValuationRing` for its ordering cone
agrees with `ValuationSubring.IsOrderConvex`. -/
theorem isConvexValuationRing_ofLinearOrder_iff {K : Type u} [Field K]
    [o : LinearOrder K] [ho : IsStrictOrderedRing K] (V : ValuationSubring K) :
    IsConvexValuationRing (OrderingCone.ofLinearOrder o ho) V ↔ V.IsOrderConvex := by
  rw [isConvexValuationRing_iff_isOrderConvex, OrderingCone.toLinearOrder_ofLinearOrder]

/-- Bridge to `PaperLib.OrderConvexValuation.compatibleOrderings`: `V` is convex for `O` if and
only if `O.toRealSpectrum ∈ OrderConvexValuation.compatibleOrderings V`. -/
theorem isConvexValuationRing_iff_mem_compatibleOrderings {K : Type u} [Field K]
    (O : OrderingCone K) (V : ValuationSubring K) :
    IsConvexValuationRing O V ↔
      O.toRealSpectrum ∈ OrderConvexValuation.compatibleOrderings V := by
  rw [isConvexValuationRing_iff_isOrderConvex,
    OrderConvexValuation.mem_compatibleOrderings_iff_isOrderConvex]

/-- Maximal-ideal criterion for compatibility: `V` is convex for `O` if and only if
`1 + m ∈ O` for every `m ∈ 𝔪_V`. -/
theorem isConvexValuationRing_iff_one_add_maximalIdeal {K : Type u} [Field K]
    (O : OrderingCone K) (V : ValuationSubring K) :
    IsConvexValuationRing O V ↔ ∀ m ∈ IsLocalRing.maximalIdeal V, (1 : K) + (m : K) ∈ O := by
  rw [isConvexValuationRing_iff_mem_compatibleOrderings,
    OrderConvexValuation.mem_compatibleOrderings_iff]
  rfl

/-- Five-way characterization of order-convex valuation rings relative to an ordering cone `O`. -/
theorem isConvexValuationRing_tfae {K : Type u} [Field K]
    (O : OrderingCone K) (V : ValuationSubring K) :
    List.TFAE
      [ IsConvexValuationRing O V
      , O.toRealSpectrum ∈ OrderConvexValuation.compatibleOrderings V
      , ∀ m ∈ IsLocalRing.maximalIdeal V, (1 : K) + (m : K) ∈ O
      , ∀ ⦃x y : K⦄, x ∈ O → y - x ∈ O → y ∈ V → x ∈ V
      , ∀ x : K, x ∈ O → 1 - x ∈ O → x ∈ V ] := by
  let : LinearOrder K := O.toLinearOrder
  have : IsStrictOrderedRing K := O.isStrictOrderedRing
  tfae_have 1 ↔ 2 := isConvexValuationRing_iff_mem_compatibleOrderings O V
  tfae_have 1 ↔ 3 := isConvexValuationRing_iff_one_add_maximalIdeal O V
  tfae_have 1 ↔ 4 := by
    rw [isConvexValuationRing_iff_isOrderConvex,
      ValuationSubring.isOrderConvex_iff_mem_of_nonneg_le]
    constructor
    · intro h x y hx hyx hy
      exact h (O.toLinearOrder_nonneg_iff.mpr hx) (O.toLinearOrder_le_iff.mpr hyx) hy
    · intro h x y hx hxy hy
      exact h (O.toLinearOrder_nonneg_iff.mp hx) (O.toLinearOrder_le_iff.mp hxy) hy
  tfae_have 1 ↔ 5 := by
    rw [isConvexValuationRing_iff_isOrderConvex,
      ValuationSubring.isOrderConvex_iff_Icc_zero_one_subset]
    constructor
    · intro h x hx h1x
      exact h ⟨O.toLinearOrder_nonneg_iff.mpr hx, O.toLinearOrder_le_iff.mpr h1x⟩
    · intro h x hx
      exact h x (O.toLinearOrder_nonneg_iff.mp hx.1) (O.toLinearOrder_le_iff.mp hx.2)
  tfae_finish

/-- The trivial valuation subring `⊤` is convex for every ordering cone. -/
theorem isConvexValuationRing_top {K : Type u} [Field K] (O : OrderingCone K) :
    IsConvexValuationRing O (⊤ : ValuationSubring K) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- Every valuation overring of an `O`-convex valuation ring is `O`-convex. -/
theorem isConvexValuationRing_mono_overring {K : Type u} [Field K] {O : OrderingCone K}
    {V W : ValuationSubring K} (hV : IsConvexValuationRing O V) (hVW : V ≤ W) :
    IsConvexValuationRing O W := by
  have hW : IsConvexValuationRing O W ↔ ∀ x : K, x ∈ O → 1 - x ∈ O → x ∈ W :=
    (isConvexValuationRing_tfae O W).out 1 5
  have hV' : IsConvexValuationRing O V ↔ ∀ x : K, x ∈ O → 1 - x ∈ O → x ∈ V :=
    (isConvexValuationRing_tfae O V).out 1 5
  exact hW.mpr fun x hx h1x ↦ hVW (hV'.mp hV x hx h1x)

/-- All valuation rings convex for a fixed ordering cone `O` form a chain under inclusion. -/
theorem isConvexValuationRing_total {K : Type u} [Field K] {O : OrderingCone K}
    {V₁ V₂ : ValuationSubring K} (h₁ : IsConvexValuationRing O V₁)
    (h₂ : IsConvexValuationRing O V₂) : V₁ ≤ V₂ ∨ V₂ ≤ V₁ := by
  let : LinearOrder K := O.toLinearOrder
  have : IsStrictOrderedRing K := O.isStrictOrderedRing
  exact ValuationSubring.isOrderConvex_total
    ((isConvexValuationRing_iff_isOrderConvex O V₁).mp h₁)
    ((isConvexValuationRing_iff_isOrderConvex O V₂).mp h₂)

/-- Canonical bijection between `{O : OrderingCone K // IsConvexValuationRing O V}` and
`PaperLib.OrderConvexValuation.compatibleOrderings V`. -/
@[expose]
def compatibleOrderingConesEquiv {K : Type u} [Field K] (V : ValuationSubring K) :
    {O : OrderingCone K // IsConvexValuationRing O V} ≃
      OrderConvexValuation.compatibleOrderings V where
  toFun O := ⟨O.1.toRealSpectrum,
    (isConvexValuationRing_iff_mem_compatibleOrderings O.1 V).mp O.2⟩
  invFun O := ⟨OrderingCone.ofRealSpectrum O.1,
    (isConvexValuationRing_iff_mem_compatibleOrderings _ V).mpr O.2⟩
  left_inv O := Subtype.ext (by ext x; rfl)
  right_inv O := Subtype.ext (by ext x; rfl)

/-- Definitional formula for `compatibleOrderingConesEquiv`. -/
@[simp]
theorem compatibleOrderingConesEquiv_apply_val {K : Type u} [Field K] (V : ValuationSubring K)
    (O : {O : OrderingCone K // IsConvexValuationRing O V}) :
    (compatibleOrderingConesEquiv V O).1 = O.1.toRealSpectrum :=
  rfl

/-- The residue ordering cone on the residue field `κ_V` induced by a `V`-compatible ordering
cone `O` of `K`. -/
@[expose]
noncomputable def residueOrderingCone {K : Type u} [Field K] (V : ValuationSubring K)
    (O : {O : OrderingCone K // IsConvexValuationRing O V}) :
    OrderingCone (IsLocalRing.ResidueField V) :=
  OrderingCone.ofRealSpectrum
    (OrderConvexValuation.residueOrdering V (compatibleOrderingConesEquiv V O))

/-- Membership criterion for `residueOrderingCone V O`: `z` lies in the residue ordering cone if
and only if `z` lifts to an element of `O ∩ V`. -/
theorem mem_residueOrderingCone_iff {K : Type u} [Field K] (V : ValuationSubring K)
    (O : {O : OrderingCone K // IsConvexValuationRing O V})
    {z : IsLocalRing.ResidueField V} :
    z ∈ residueOrderingCone V O ↔ ∃ u : V, (u : K) ∈ O.1 ∧ IsLocalRing.residue V u = z :=
  OrderConvexValuation.mem_residueOrdering_iff V (compatibleOrderingConesEquiv V O)

/-- A valuation unit `u : Vˣ` lies in `O` if and only if its residue class lies in
`residueOrderingCone V O`. -/
theorem unit_mem_iff_residueOrderingCone_mem {K : Type u} [Field K] (V : ValuationSubring K)
    (O : {O : OrderingCone K // IsConvexValuationRing O V}) (u : Vˣ) :
    ((u : V) : K) ∈ O.1 ↔ IsLocalRing.residue V (u : V) ∈ residueOrderingCone V O :=
  OrderConvexValuation.unit_mem_iff_residue_mem V (compatibleOrderingConesEquiv V O) u

/-- Surjectivity of residue reduction: every ordering cone of the residue field `κ_V` lifts to a
`V`-compatible ordering cone of `K`. -/
theorem residueOrderingCone_surjective {K : Type u} [Field K] (V : ValuationSubring K) :
    Function.Surjective (residueOrderingCone V) := by
  intro O_bar
  obtain ⟨O, hO⟩ := OrderConvexValuation.residueOrdering_surjective V O_bar.toRealSpectrum
  refine ⟨(compatibleOrderingConesEquiv V).symm O, ?_⟩
  change OrderingCone.ofRealSpectrum
    (OrderConvexValuation.residueOrdering V
      (compatibleOrderingConesEquiv V ((compatibleOrderingConesEquiv V).symm O))) =
    O_bar
  rw [Equiv.apply_symm_apply, hO]
  ext z; rfl

/-- A valuation subring `V` admits a compatible ordering cone if and only if its residue field
`κ_V` is formally real. -/
theorem nonempty_convexOrderingCone_iff_formallyReal_residueField {K : Type u} [Field K]
    (V : ValuationSubring K) :
    Nonempty {O : OrderingCone K // IsConvexValuationRing O V} ↔
      IsFormallyRealField (IsLocalRing.ResidueField V) := by
  rw [isFormallyRealField_iff_isSemireal,
    ← OrderConvexValuation.compatibleOrderings_nonempty_iff_isSemireal V,
    Set.nonempty_coe_sort.symm]
  exact (compatibleOrderingConesEquiv V).nonempty_congr

private noncomputable def compatibleOrderingConesFiberEquiv {K : Type u} [Field K]
    (V : ValuationSubring K) (O_bar : OrderingCone (IsLocalRing.ResidueField V)) :
    {O : {O : OrderingCone K // IsConvexValuationRing O V} //
        residueOrderingCone V O = O_bar} ≃
      {O : OrderConvexValuation.compatibleOrderings V //
        OrderConvexValuation.residueOrdering V O = O_bar.toRealSpectrum} where
  toFun O := ⟨compatibleOrderingConesEquiv V O.1, congrArg OrderingCone.toRealSpectrum O.2⟩
  invFun O := ⟨(compatibleOrderingConesEquiv V).symm O.1, by
    change OrderingCone.ofRealSpectrum
      (OrderConvexValuation.residueOrdering V
        (compatibleOrderingConesEquiv V ((compatibleOrderingConesEquiv V).symm O.1))) = O_bar
    rw [Equiv.apply_symm_apply, O.2]
    ext z; rfl⟩
  left_inv O := Subtype.ext ((compatibleOrderingConesEquiv V).symm_apply_apply O.1)
  right_inv O := Subtype.ext ((compatibleOrderingConesEquiv V).apply_symm_apply O.1)

/-- **Baer–Krull Fiber Bijection**: for any fixed ordering cone `O_bar` of the residue field `κ_V`,
the fiber of `V`-compatible ordering cones of `K` reducing to `O_bar` is in bijection with sign
characters `(Γ_V / 2Γ_V) →* ℤˣ` (written multiplicatively on `V.ValueGroupˣ ⧸ Subgroup.square`). -/
theorem baerKrull_fiber_nonempty_equiv {K : Type u} [Field K] (V : ValuationSubring K)
    (O_bar : OrderingCone (IsLocalRing.ResidueField V)) :
    Nonempty
      ({O : {O : OrderingCone K // IsConvexValuationRing O V} //
          residueOrderingCone V O = O_bar} ≃
        ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ)) := by
  obtain ⟨e⟩ :=
    OrderConvexValuation.nonempty_fiber_equiv_valueGroupSquareDual V O_bar.toRealSpectrum
  exact ⟨(compatibleOrderingConesFiberEquiv V O_bar).trans e⟩

/-- **Baer–Krull Correspondence (Global Product Bijection)**: the type of `V`-compatible ordering
cones of `K` is in bijection with the product of ordering cones of the residue field `κ_V` and
sign characters on `Γ_V / 2Γ_V`. -/
theorem baerKrull_correspondence_nonempty_equiv {K : Type u} [Field K]
    (V : ValuationSubring K) :
    Nonempty
      ({O : OrderingCone K // IsConvexValuationRing O V} ≃
        OrderingCone (IsLocalRing.ResidueField V) ×
          ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ)) := by
  let e_fib : ∀ O_bar : OrderingCone (IsLocalRing.ResidueField V),
      {O : {O : OrderingCone K // IsConvexValuationRing O V} //
        residueOrderingCone V O = O_bar} ≃
        ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ) :=
    fun O_bar ↦ Classical.choice (baerKrull_fiber_nonempty_equiv V O_bar)
  exact ⟨(Equiv.sigmaFiberEquiv (residueOrderingCone V)).symm.trans
    ((Equiv.sigmaCongrRight e_fib).trans
      (Equiv.sigmaEquivProd (OrderingCone (IsLocalRing.ResidueField V))
        ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ)))⟩

/-- **Baer–Krull Fiber Cardinality**: for every residue ordering cone `O_bar`, the fiber of
`V`-compatible ordering cones reducing to `O_bar` has the same `Nat.card` as `Γ_V / 2Γ_V`
(note that `Nat.card` returns `0` on infinite types, so this holds unconditionally). -/
theorem baerKrull_fiber_card {K : Type u} [Field K] (V : ValuationSubring K)
    (O_bar : OrderingCone (IsLocalRing.ResidueField V)) :
    Nat.card {O : {O : OrderingCone K // IsConvexValuationRing O V} //
      residueOrderingCone V O = O_bar} =
      Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) := by
  rw [Nat.card_congr (compatibleOrderingConesFiberEquiv V O_bar)]
  exact OrderConvexValuation.natCard_fiber_residueOrdering V O_bar.toRealSpectrum

/-- **Baer–Krull Cardinality Theorem (Sign-Character Form)**: the `Nat.card` of `V`-compatible
ordering cones of `K` equals the product of the `Nat.card` of residue ordering cones of `κ_V` and
the `Nat.card` of sign characters `(Γ_V / 2Γ_V) →* ℤˣ`. -/
theorem baerKrull_compatibleOrderings_card {K : Type u} [Field K] (V : ValuationSubring K) :
    Nat.card {O : OrderingCone K // IsConvexValuationRing O V} =
      Nat.card (OrderingCone (IsLocalRing.ResidueField V)) *
        Nat.card ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ) := by
  obtain ⟨e⟩ := baerKrull_correspondence_nonempty_equiv V
  rw [Nat.card_congr e, Nat.card_prod]

/-- **Baer–Krull Cardinality Theorem (Value-Group Form)**: the `Nat.card` of `V`-compatible
ordering cones of `K` equals the product of the `Nat.card` of residue ordering cones of `κ_V` and
`Nat.card (Γ_V / 2Γ_V)` (with `Nat.card = 0` on infinite types). -/
theorem baerKrull_compatibleOrderings_card_eq_mul_valueGroup {K : Type u} [Field K]
    (V : ValuationSubring K) :
    Nat.card {O : OrderingCone K // IsConvexValuationRing O V} =
      Nat.card (OrderingCone (IsLocalRing.ResidueField V)) *
        Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) := by
  rw [baerKrull_compatibleOrderings_card]
  by_cases hne : Nonempty (OrderingCone (IsLocalRing.ResidueField V))
  · obtain ⟨O_bar⟩ := hne
    obtain ⟨efib⟩ := baerKrull_fiber_nonempty_equiv V O_bar
    have hcard :
        Nat.card ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ) =
          Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) := by
      rw [← Nat.card_congr efib]
      exact baerKrull_fiber_card V O_bar
    rw [hcard]
  · have : IsEmpty (OrderingCone (IsLocalRing.ResidueField V)) := not_nonempty_iff.mp hne
    simp

/-! ### Section 5: Examples -/

/-- The trivial valuation subring `⊤ : Subring ℚ` satisfies `IsValuationSubring`. -/
theorem rat_top_isValuationSubring : IsValuationSubring (⊤ : Subring ℚ) :=
  isValuationSubring_top ℚ

/-- The prime subring `⊥ : Subring ℚ` (image of `ℤ`) is not a valuation subring of `ℚ` (neither
`2 / 3` nor `3 / 2` is an integer). -/
theorem int_not_isValuationSubring_rat : ¬ IsValuationSubring (⊥ : Subring ℚ) := by
  intro h
  have hmem := h ((2 : ℚ) / 3)
  have hbot_iff : ∀ q : ℚ, q ∈ (⊥ : Subring ℚ) ↔ ∃ n : ℤ, (n : ℚ) = q := by
    intro q
    rw [Subring.mem_bot]
  rcases hmem with h23 | h32
  · obtain ⟨n, hn⟩ := (hbot_iff _).mp h23
    have hEq : (n : ℚ) * 3 = 2 := by
      rw [hn]; norm_num
    have hInt : n * 3 = 2 := by exact_mod_cast hEq
    omega
  · have hinv : ((2 : ℚ) / 3)⁻¹ = (3 : ℚ) / 2 := by norm_num
    rw [hinv] at h32
    obtain ⟨n, hn⟩ := (hbot_iff _).mp h32
    have hEq : (n : ℚ) * 2 = 3 := by
      rw [hn]; norm_num
    have hInt : n * 2 = 3 := by exact_mod_cast hEq
    omega

/-- There exists a valuation subring `V` of `ℚ` with `2 ∈ 𝔪_V`, and any such valuation subring
fails to be convex for the unique ordering cone of `ℚ` (since `0 ≤ 1/2 ≤ 1` with `0, 1 ∈ V` yet
`1/2 ∉ V`). -/
theorem rat_twoAdic_not_isConvexValuationRing :
    ∃ (V : ValuationSubring ℚ) (O : OrderingCone ℚ) (h2 : (2 : ℚ) ∈ V),
      (⟨(2 : ℚ), h2⟩ : V) ∈ IsLocalRing.maximalIdeal V ∧ ¬ IsConvexValuationRing O V := by
  -- Step 1: Show that `2ℤ` is a proper ideal of the prime subring `A = ⊥ ≤ ℚ`.
  let A : Subring ℚ := ⊥
  let I : Ideal A := Ideal.span {(2 : A)}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    have hc_bot : (c : ℚ) ∈ (⊥ : Subring ℚ) := c.2
    rw [Subring.mem_bot] at hc_bot
    rcases hc_bot with ⟨n, hn⟩
    have hval := congrArg Subtype.val hc
    have h2val : ((2 : A) : ℚ) = 2 := map_ofNat A.subtype 2
    have hEq : (1 : ℚ) = 2 * (n : ℚ) := by
      have hmul : (1 : ℚ) = 2 * (c : ℚ) := by
        simpa [Subring.coe_mul, h2val] using hval
      rwa [← hn] at hmul
    have hInt : (1 : ℤ) = 2 * n := by exact_mod_cast hEq
    omega
  -- Step 2: Apply Chevalley's place extension theorem to obtain `V` with `2 ∈ 𝔪_V`.
  obtain ⟨V, hAV, hIcomap⟩ := chevalley_placeExtension_exists A I hI
  have h2A : (2 : ℚ) ∈ A := by
    change (2 : ℚ) ∈ (⊥ : Subring ℚ)
    exact Subring.mem_bot.mpr ⟨2, by norm_num⟩
  have h2V : (2 : ℚ) ∈ V := hAV h2A
  have h2max : (⟨(2 : ℚ), h2V⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
    have hmem : (⟨(2 : ℚ), h2A⟩ : A) ∈ I := Ideal.subset_span rfl
    exact hIcomap hmem
  -- Step 3: Convexity for the ordering cone of `ℚ` forces `1/2 ∈ V`, contradicting `2 ∈ 𝔪_V`.
  let O : OrderingCone ℚ := OrderingCone.ofLinearOrder inferInstance inferInstance
  refine ⟨V, O, h2V, h2max, ?_⟩
  intro hconv
  have hhalf_mem : ((1 : ℚ) / 2) ∈ V := by
    refine hconv (zero_mem V) (one_mem V) ?_ ?_
    · rw [OrderingCone.mem_ofLinearOrder_iff]; norm_num
    · rw [OrderingCone.mem_ofLinearOrder_iff]; norm_num
  have h2unit : IsUnit (⟨(2 : ℚ), h2V⟩ : V) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(1 : ℚ) / 2, hhalf_mem⟩, Subtype.ext ?_⟩
    norm_num
  exact (IsLocalRing.mem_maximalIdeal _).mp h2max h2unit

open OrderConvexValuation.LaurentSeries in
/-- Over `ℝ⸨X⸩`, the power-series valuation subring `ℝ⟦X⟧` admits exactly `2` compatible
ordering cones (corresponding to `0 < X ≪ 1` and `0 < -X ≪ 1`). -/
theorem laurentSeries_real_baerKrull_card_eq_two :
    Nat.card {O : OrderingCone ℝ⸨X⸩ //
      IsConvexValuationRing O (powerSeriesValuationSubring ℝ)} = 2 := by
  rw [Nat.card_congr (compatibleOrderingConesEquiv (powerSeriesValuationSubring ℝ))]
  exact natCard_compatibleOrderings_real

open OrderConvexValuation.LaurentSeries in
/-- Over `ℂ⸨X⸩`, the power-series valuation subring `ℂ⟦X⟧` admits no compatible ordering cone
(since its residue field `ℂ` is not formally real). -/
theorem laurentSeries_complex_baerKrull_isEmpty :
    IsEmpty {O : OrderingCone ℂ⸨X⸩ //
      IsConvexValuationRing O (powerSeriesValuationSubring ℂ)} := by
  rw [(compatibleOrderingConesEquiv (powerSeriesValuationSubring ℂ)).isEmpty_congr]
  have hEmpty := compatibleOrderings_powerSeriesValuationSubring_complex_eq_empty
  exact ⟨fun O ↦ by
    have hmem : O.1 ∈ (∅ : Set (RealSpectrum ℂ⸨X⸩)) := hEmpty ▸ O.2
    exact hmem⟩

end PaperLib.FieldTheory.Valuation
