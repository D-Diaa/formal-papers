/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import TauCeti.RingTheory.Valuation.Coarsen
public import TauCeti.RingTheory.Valuation.Trivial

import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# Manis Valuations and Manis Valuation Pairs on Commutative Rings

On an arbitrary commutative ring `R` (not necessarily an integral domain or a field), a general
valuation `v : Valuation R Γ₀` into a linearly ordered commutative group with zero `Γ₀` need not
attain inverses of its nonzero values in `Γ₀`. Manis isolated the exact class of valuations on `R`
that are completely recovered from their integer subring `v.integer = {x : R | v x ≤ 1}` and center
prime ideal `PaperLib.Valuation.ltOneIdeal v = {a : v.integer | v a < 1}`: a valuation `v` is
*Manis* (`PaperLib.Valuation.IsManis v`) if every `x : R` with `v x ≠ 0` admits `y : R` with
`v y = (v x)⁻¹`.

This module develops the value-group criteria, field and prime-trivial specializations, equivalence
and permanence properties (coarsening by convex subgroups of units, quotients by ideals inside the
support, pullbacks along surjective ring homomorphisms, and unconditional localization at the
complement of the support), concrete `p`-adic separation witnesses on `ℤ` and `ℚ × ℚ`, the theory
of Manis valuation pairs `(A, P)` (`PaperLib.Subring.IsManisPair`), the intrinsic valuative relation
`PaperLib.Subring.IsManisPair.toValuativeRel` associated to a Manis pair, and Manis's fundamental
bijection `PaperLib.ValuativeRel.manisEquivPair` between Manis valuative relations on `R` and Manis
valuation pairs in `R`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Valuation.IsManis`: predicate that a valuation `v : Valuation R Γ₀` attains inverses
  of all its nonzero values.
* `PaperLib.Valuation.ltOneIdeal`: the center prime ideal `{a : v.integer | v a < 1}` of `v`.
* `PaperLib.Subring.IsManisPair`: predicate that `(A, P)` is a Manis valuation pair in `R`.
* `PaperLib.Subring.manisCenterSet`: the ambient center subset
  `{r : R | ∃ hr : r ∈ A, ⟨r, hr⟩ ∈ P}`.
* `PaperLib.Subring.IsManisPair.toValuativeRel`: intrinsic valuative relation of a Manis pair.
* `PaperLib.ValuativeRel.IsManis`, `PaperLib.ValuativeRel.manisEquivPair`: Manis valuative
  relations on `R` and their fundamental bijection with Manis valuation pairs in `R`.

## Main results

* `PaperLib.Valuation.isManis_iff_exists_mul_eq_one`,
  `PaperLib.Valuation.isManis_iff_range_eq_valueGroup`: unit-product and generated value-group
  characterizations of Manis valuations.
* `PaperLib.Valuation.isManis_of_field`, `PaperLib.Ideal.isManis_trivialValuation`: every
  valuation on a field and every prime-ideal trivial valuation is Manis.
* `PaperLib.Valuation.IsEquiv.isManis_iff`, `PaperLib.Valuation.IsManis.coarsenByUnits`,
  `PaperLib.Valuation.isManis_onQuot_iff`, `PaperLib.Valuation.IsManis.comap_of_surjective`,
  `PaperLib.Valuation.isManis_extendToLocalization`: invariance under valuation equivalence,
  permanence under coarsening, quotients, and surjective pullbacks, and unconditional Manisness of
  the extension to `S⁻¹R` for `S = R \ supp(v)`.
* `PaperLib.Valuation.not_isManis_int_padicValuation`, `PaperLib.Valuation.exists_not_isManis_int`,
  `PaperLib.Valuation.exists_isManis_isNontrivial_rat_prod`: separation witnesses on `ℤ` and
  `ℚ × ℚ`.
* `PaperLib.Valuation.instIsPrimeLtOneIdeal`, `PaperLib.Valuation.IsManis.isManisPair_integer`:
  primality of `ltOneIdeal` and the Manis valuation pair `(v.integer, ltOneIdeal v)`.
* `PaperLib.Subring.IsManisPair.mem_iff_forall_mul_mem`,
  `PaperLib.Subring.IsManisPair.mem_of_notMem_of_mul_mem`,
  `PaperLib.Subring.IsManisPair.mem_manisCenterSet_of_notMem_of_mul_mem`,
  `PaperLib.Subring.IsManisPair.mem_or_inv_mem_manisCenterSet`,
  `PaperLib.Subring.isManisPair_iff_exists_valuationSubring`,
  `PaperLib.Subring.IsManisPair.isIntegrallyClosedIn`,
  `PaperLib.Subring.exists_isManisPair_and_not_isManisPair_rat`: conductor characterization,
  multiplicative saturation outside `P`, unit dichotomy, field classification via valuation
  subrings, integral closedness in `R`, and separation witnesses on `ℚ`.
* `PaperLib.Subring.IsManisPair.isManis_valuation_toValuativeRel`,
  `PaperLib.Subring.IsManisPair.integer_valuation_toValuativeRel`,
  `PaperLib.Subring.IsManisPair.ltOneIdeal_valuation_toValuativeRel`,
  `PaperLib.ValuativeRel.IsManis.toValuativeRel_integer_ltOneIdeal`,
  `PaperLib.ValuativeRel.manisEquivPair`,
  `PaperLib.ValuativeRel.exists_isManis_and_not_isManis_int`: reconstruction of Manis pairs and
  Manis's fundamental bijection.

## References

* M. E. Manis, *Valuations on a commutative ring* (1969), Proceedings of the American Mathematical
  Society 20(1), 193--198.
* M. Knebusch and D. Zhang, *Manis Valuations and Prüfer Extensions I: A New Chapter in Commutative
  Algebra* (2002), Lecture Notes in Mathematics 1791, Springer.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 5, MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §10,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VI, §§1--3, ISBN 3-540-19371-5.

## Tags

valuation, Manis valuation, valuation pair, valuative relation, commutative ring
-/

public section

open scoped WithZero

namespace PaperLib

/-! ### Manis valuations, value-group criteria, permanence, localization, and separation -/

namespace Valuation

section CommRing

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]

/-- A valuation `v : Valuation R Γ₀` on a commutative ring `R` with values in a linearly ordered
commutative group with zero `Γ₀` is *Manis* if every `x : R` with `v x ≠ 0` admits `y : R` such
that `v y = (v x)⁻¹`. -/
@[expose] def IsManis (v : _root_.Valuation R Γ₀) : Prop :=
  ∀ x : R, v x ≠ 0 → ∃ y : R, v y = (v x)⁻¹

/-- Elementwise characterization of `PaperLib.Valuation.IsManis`. -/
theorem isManis_iff {v : _root_.Valuation R Γ₀} :
    IsManis v ↔ ∀ x : R, v x ≠ 0 → ∃ y : R, v y = (v x)⁻¹ :=
  Iff.rfl

/-- A valuation `v : Valuation R Γ₀` is Manis if and only if every `x : R` with `v x ≠ 0` admits
`y : R` with `v (x * y) = 1`. -/
theorem isManis_iff_exists_mul_eq_one {v : _root_.Valuation R Γ₀} :
    IsManis v ↔ ∀ x : R, v x ≠ 0 → ∃ y : R, v (x * y) = 1 := by
  refine ⟨fun hv x hx ↦ ?_, fun hv x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hv x hx
    exact ⟨y, by rw [v.map_mul, hy, mul_inv_cancel₀ hx]⟩
  · obtain ⟨y, hy⟩ := hv x hx
    exact ⟨y, eq_inv_of_mul_eq_one_right (by rwa [← v.map_mul])⟩

/-- A valuation `v : Valuation R Γ₀` is Manis if and only if its image `Set.range v` in `Γ₀`
coincides with the subgroup with zero generated by `Set.range v`, realized as the range of
`MonoidWithZeroHom.ValueGroup₀.embedding`. -/
theorem isManis_iff_range_eq_valueGroup {v : _root_.Valuation R Γ₀} :
    IsManis v ↔
      Set.range v = Set.range (MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ Γ₀))) := by
  refine ⟨fun hv ↦ ?_, fun hr x hx ↦ ?_⟩
  · -- Step 1: Show every element of the generated value group with zero lies in `Set.range v`.
    ext g
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨v.restrict x, hx ▸ v.embedding_restrict x⟩, ?_⟩
    rintro ⟨z, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    · obtain ⟨r, s, _, hs0, hdiv⟩ := v.exists_div_eq_of_unit (Units.mk0 z hz)
      obtain ⟨y, hy⟩ := hv s hs0.ne'
      refine ⟨r * y, ?_⟩
      have hemb :
          MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ Γ₀)) z = v r * (v s)⁻¹ := by
        calc
          MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ Γ₀)) z
            = MonoidWithZeroHom.ValueGroup₀.embedding (v.restrict r / v.restrict s) := by
              rw [hdiv, Units.val_mk0]
          _ = v r / v s := by rw [map_div₀, v.embedding_restrict, v.embedding_restrict]
          _ = v r * (v s)⁻¹ := div_eq_mul_inv _ _
      rw [hemb, v.map_mul, hy]
  · -- Step 2: Conversely, pull `(v x)⁻¹` back from the generated value group with zero.
    have hmem :
        (v x)⁻¹ ∈ Set.range (MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : R →*₀ Γ₀))) :=
      ⟨(v.restrict x)⁻¹, by rw [map_inv₀, v.embedding_restrict]⟩
    rwa [← hr] at hmem

end CommRing

section Field

/-- Every valuation on a field is Manis. -/
theorem isManis_of_field {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : _root_.Valuation K Γ₀) : IsManis v := fun x _ ↦
  ⟨x⁻¹, v.map_inv x⟩

end Field

end Valuation

namespace Ideal

/-- For every prime ideal `𝔭` of a commutative ring `R`, the trivial valuation
`𝔭.trivialValuation : Valuation R Γ₀` is Manis. -/
theorem isManis_trivialValuation {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
    (𝔭 : _root_.Ideal R) [𝔭.IsPrime] :
    Valuation.IsManis (𝔭.trivialValuation : _root_.Valuation R Γ₀) := by
  intro x hx
  have hx1 : (𝔭.trivialValuation : _root_.Valuation R Γ₀) x = 1 :=
    _root_.Ideal.trivialValuation_eq_one_iff.mpr
      (_root_.Ideal.trivialValuation_eq_zero_iff.not.mp hx)
  exact ⟨1, by rw [hx1, inv_one, _root_.Valuation.map_one]⟩

end Ideal

namespace Valuation

section Permanence

variable {R R' Γ₀ Γ₁ Γ₂ : Type*} [CommRing R] [CommRing R']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂]

/-- Equivalent valuations on a commutative ring are simultaneously Manis. -/
theorem IsEquiv.isManis_iff {v₁ : _root_.Valuation R Γ₁} {v₂ : _root_.Valuation R Γ₂}
    (h : v₁.IsEquiv v₂) : IsManis v₁ ↔ IsManis v₂ := by
  simp only [isManis_iff_exists_mul_eq_one, ne_eq, h.eq_zero, h.eq_one_iff_eq_one]

/-- Coarsening a Manis valuation by any convex subgroup `H` of `Γ₀ˣ` yields a Manis valuation. -/
theorem IsManis.coarsenByUnits {v : _root_.Valuation R Γ₀} (hv : IsManis v)
    (H : TauCeti.ConvexSubgroup Γ₀ˣ) : IsManis (v.coarsenByUnits H) := by
  rw [isManis_iff_exists_mul_eq_one] at hv ⊢
  intro x hx
  have hx' : v x ≠ 0 := by
    intro h0
    apply hx
    rw [_root_.Valuation.coarsenByUnits_apply, h0, map_zero]
  obtain ⟨y, hy⟩ := hv x hx'
  exact ⟨y, by rw [_root_.Valuation.coarsenByUnits_apply, hy, map_one]⟩

/-- Pulling back a Manis valuation along a surjective ring homomorphism yields a Manis
valuation. -/
theorem IsManis.comap_of_surjective {v : _root_.Valuation R Γ₀} {f : R' →+* R}
    (hf : Function.Surjective f) (hv : IsManis v) : IsManis (v.comap f) := by
  intro x hx
  obtain ⟨y, hy⟩ := hv (f x) hx
  obtain ⟨y', rfl⟩ := hf y
  exact ⟨y', hy⟩

/-- For any ideal `J ≤ v.supp`, the induced quotient valuation `v.onQuot hJ` on `R ⧸ J` is Manis if
and only if `v` is Manis. -/
theorem isManis_onQuot_iff {v : _root_.Valuation R Γ₀} {J : _root_.Ideal R} (hJ : J ≤ v.supp) :
    IsManis (v.onQuot hJ) ↔ IsManis v := by
  refine ⟨fun hq ↦ ?_, fun hv ↦ ?_⟩
  · have hcomap :=
      IsManis.comap_of_surjective (f := _root_.Ideal.Quotient.mk J)
        _root_.Ideal.Quotient.mk_surjective hq
    rwa [_root_.Valuation.onQuot_comap_eq] at hcomap
  · rw [isManis_iff_exists_mul_eq_one] at hv ⊢
    intro q hq
    obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
    have hx : v x ≠ 0 := by
      have hval : (v.onQuot hJ) (_root_.Ideal.Quotient.mk J x) = v x :=
        DFunLike.congr_fun (_root_.Valuation.onQuot_comap_eq v hJ) x
      rwa [← hval]
    obtain ⟨y, hy⟩ := hv x hx
    refine ⟨_root_.Ideal.Quotient.mk J y, ?_⟩
    rw [← map_mul, ← _root_.Valuation.comap_apply, _root_.Valuation.onQuot_comap_eq, hy]

/-- Extending any valuation `v : Valuation R Γ₀` to a localization `S` of `R` at the prime
complement `v.supp.primeCompl` produces a Manis valuation, whether or not `v` itself is Manis. -/
theorem isManis_extendToLocalization (v : _root_.Valuation R Γ₀) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization v.supp.primeCompl S] :
    IsManis (v.extendToLocalization (le_refl v.supp.primeCompl) S) := by
  rw [isManis_iff_exists_mul_eq_one]
  intro z hz
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.supp.primeCompl z
  have hr : v r ≠ 0 := by
    intro hr0
    apply hz
    rw [_root_.Valuation.extendToLocalization_mk', hr0, zero_mul]
  have hrs : r ∈ v.supp.primeCompl := hr
  refine ⟨IsLocalization.mk' S (s : R) ⟨r, hrs⟩, ?_⟩
  rw [map_mul, _root_.Valuation.extendToLocalization_mk', _root_.Valuation.extendToLocalization_mk']
  have hs : v (s : R) ≠ 0 := s.2
  calc
    v r * (v (s : R))⁻¹ * (v (s : R) * (v r)⁻¹)
      = (v r * (v r)⁻¹) * (v (s : R) * (v (s : R))⁻¹) := by ac_rfl
    _ = 1 := by rw [mul_inv_cancel₀ hr, mul_inv_cancel₀ hs, mul_one]

end Permanence

section Separation

/-- For every prime number `p`, the `p`-adic valuation `Int.padicValuation p` on `ℤ` is not
Manis. -/
theorem not_isManis_int_padicValuation (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsManis (Int.padicValuation p) := by
  intro hv
  have hp0 : Int.padicValuation p (p : ℤ) ≠ 0 :=
    (Int.padicValuation_eq_zero_iff (p := p) (x := (p : ℤ))).not.mpr
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨y, hy⟩ := hv (p : ℤ) hp0
  have hle : Int.padicValuation p y ≤ 1 := Int.padicValuation_le_one p y
  have hlt : Int.padicValuation p (p : ℤ) < 1 :=
    Int.padicValuation_lt_one_iff.mpr (dvd_refl (p : ℤ))
  have hgt : 1 < (Int.padicValuation p (p : ℤ))⁻¹ :=
    (one_lt_inv₀ (zero_lt_iff.mpr hp0)).mpr hlt
  exact (hle.trans_lt (hy ▸ hgt)).false

/-- Restricting the `2`-adic valuation from `ℚ` to `ℤ` yields a valuation on the integral domain
`ℤ` that is not Manis. -/
theorem exists_not_isManis_int : ∃ v : _root_.Valuation ℤ ℤᵐ⁰, v.IsNontrivial ∧ ¬ IsManis v := by
  let h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Int.padicValuation 2, ?_, not_isManis_int_padicValuation 2⟩
  refine ⟨⟨(2 : ℤ), ?_, ?_⟩⟩
  · exact (Int.padicValuation_eq_zero_iff (p := 2) (x := (2 : ℤ))).not.mpr (by decide)
  · rw [ne_eq, Int.padicValuation_eq_one_iff]
    simp

/-- Pulling back the `2`-adic valuation on `ℚ` along `RingHom.fst ℚ ℚ : ℚ × ℚ →+* ℚ` yields a
nontrivial Manis valuation on the non-domain `ℚ × ℚ`. -/
theorem exists_isManis_isNontrivial_rat_prod :
    ∃ v : _root_.Valuation (ℚ × ℚ) ℤᵐ⁰, IsManis v ∧ v.IsNontrivial ∧ ¬ IsDomain (ℚ × ℚ) := by
  let h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(Rat.padicValuation 2).comap (RingHom.fst ℚ ℚ), ?_, ?_, ?_⟩
  · exact IsManis.comap_of_surjective Prod.fst_surjective (isManis_of_field (Rat.padicValuation 2))
  · refine ⟨⟨(2, 0), ?_, ?_⟩⟩
    · simp only [_root_.Valuation.comap_apply, RingHom.coe_fst, ne_eq,
        Rat.padicValuation_eq_zero_iff]
      norm_num
    · simp only [_root_.Valuation.comap_apply, RingHom.coe_fst]
      rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) from rfl, Rat.padicValuation_cast, ne_eq,
        Int.padicValuation_eq_one_iff]
      simp
  · intro hdom
    have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by ext <;> simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)

end Separation

/-! ### Center prime ideal of a valuation -/

section CenterIdeal

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]

/-- The center ideal `{a : v.integer | v a < 1}` of `v` inside its integer subring `v.integer`. -/
@[expose] def ltOneIdeal (v : _root_.Valuation R Γ₀) : _root_.Ideal v.integer :=
  v.ltIdeal 1

/-- An element `a : v.integer` belongs to `PaperLib.Valuation.ltOneIdeal v` iff `v (a : R) < 1`. -/
@[simp, grind =]
theorem mem_ltOneIdeal_iff {v : _root_.Valuation R Γ₀} {a : v.integer} :
    a ∈ ltOneIdeal v ↔ v (a : R) < 1 :=
  Iff.rfl

/-- An element of `v.integer` lies outside `PaperLib.Valuation.ltOneIdeal v` if and only if its
valuation equals `1`. -/
theorem notMem_ltOneIdeal_iff {v : _root_.Valuation R Γ₀} {a : v.integer} :
    a ∉ ltOneIdeal v ↔ v (a : R) = 1 := by
  have ha : v (a : R) ≤ 1 := a.2
  rw [mem_ltOneIdeal_iff, not_lt, eq_comm, le_antisymm_iff, and_iff_left ha]

/-- The center ideal `PaperLib.Valuation.ltOneIdeal v` is a prime ideal of `v.integer`. -/
instance instIsPrimeLtOneIdeal (v : _root_.Valuation R Γ₀) : (ltOneIdeal v).IsPrime := by
  refine _root_.Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : v.integer) ∈ ltOneIdeal v := htop ▸ Submodule.mem_top
    rw [mem_ltOneIdeal_iff, _root_.Subring.coe_one, v.map_one] at h1
    exact lt_irrefl 1 h1
  · by_contra! hnot
    have ha : v (a : R) = 1 := notMem_ltOneIdeal_iff.mp hnot.1
    have hb : v (b : R) = 1 := notMem_ltOneIdeal_iff.mp hnot.2
    rw [mem_ltOneIdeal_iff, _root_.Subring.coe_mul, v.map_mul, ha, hb, mul_one] at hab
    exact lt_irrefl 1 hab

end CenterIdeal

end Valuation

/-! ### Manis valuation pairs, intrinsic valuative relations, and fundamental bijection -/

namespace Subring

section ManisPair

variable {R : Type*} [CommRing R]

/-- A subring `A` of a commutative ring `R` together with an ideal `P : Ideal A` forms a *Manis
valuation pair* in `R` if `P` is a prime ideal of `A` and every `x ∈ R \ A` admits `p ∈ P` such
that `x * p ∈ A` and `x * p ∉ P`. -/
@[expose] def IsManisPair (A : _root_.Subring R) (P : _root_.Ideal A) : Prop :=
  P.IsPrime ∧ ∀ ⦃x : R⦄, x ∉ A → ∃ p ∈ P, ∃ hxp : x * (p : R) ∈ A, (⟨x * (p : R), hxp⟩ : A) ∉ P

/-- Elementwise characterization of `PaperLib.Subring.IsManisPair`. -/
theorem isManisPair_iff {A : _root_.Subring R} {P : _root_.Ideal A} :
    IsManisPair A P ↔
      P.IsPrime ∧
        ∀ ⦃x : R⦄, x ∉ A → ∃ p ∈ P, ∃ hxp : x * (p : R) ∈ A, (⟨x * (p : R), hxp⟩ : A) ∉ P :=
  Iff.rfl

/-- The ambient center subset `P_R := {r : R | ∃ hr : r ∈ A, (⟨r, hr⟩ : A) ∈ P} ⊆ R` associated to
a subring `A` of `R` and an ideal `P : Ideal A`. -/
@[expose] def manisCenterSet (A : _root_.Subring R) (P : _root_.Ideal A) : Set R :=
  (Subtype.val : A → R) '' (P : Set A)

/-- Membership characterization for `PaperLib.Subring.manisCenterSet`. -/
theorem mem_manisCenterSet_iff {A : _root_.Subring R} {P : _root_.Ideal A} {r : R} :
    r ∈ manisCenterSet A P ↔ ∃ hr : r ∈ A, (⟨r, hr⟩ : A) ∈ P := by
  refine ⟨?_, fun ⟨hr, hp⟩ ↦ ⟨⟨r, hr⟩, hp, rfl⟩⟩
  rintro ⟨a, ha, rfl⟩
  exact ⟨a.2, ha⟩

/-- An element `a : A` coerced to `R` belongs to `PaperLib.Subring.manisCenterSet A P` iff
`a ∈ P`. -/
@[simp, grind =]
theorem coe_mem_manisCenterSet_iff {A : _root_.Subring R} {P : _root_.Ideal A} {a : A} :
    (a : R) ∈ manisCenterSet A P ↔ a ∈ P :=
  ⟨fun h ↦ let ⟨_, ha⟩ := mem_manisCenterSet_iff.mp h; ha, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma zero_mem_manisCenterSet (A : _root_.Subring R) (P : _root_.Ideal A) :
    (0 : R) ∈ manisCenterSet A P :=
  ⟨0, P.zero_mem, rfl⟩

private lemma add_mem_manisCenterSet {A : _root_.Subring R} {P : _root_.Ideal A} {x y : R}
    (hx : x ∈ manisCenterSet A P) (hy : y ∈ manisCenterSet A P) :
    x + y ∈ manisCenterSet A P := by
  obtain ⟨hxA, hxP⟩ := mem_manisCenterSet_iff.mp hx
  obtain ⟨hyA, hyP⟩ := mem_manisCenterSet_iff.mp hy
  exact mem_manisCenterSet_iff.mpr ⟨A.add_mem hxA hyA, P.add_mem hxP hyP⟩

private lemma mul_mem_manisCenterSet_of_mem_left {A : _root_.Subring R} {P : _root_.Ideal A}
    {a p : R} (ha : a ∈ A) (hp : p ∈ manisCenterSet A P) :
    a * p ∈ manisCenterSet A P := by
  obtain ⟨hpA, hpP⟩ := mem_manisCenterSet_iff.mp hp
  exact mem_manisCenterSet_iff.mpr ⟨A.mul_mem ha hpA, P.mul_mem_left ⟨a, ha⟩ hpP⟩

private lemma mul_mem_manisCenterSet_of_mem_right {A : _root_.Subring R} {P : _root_.Ideal A}
    {p a : R} (hp : p ∈ manisCenterSet A P) (ha : a ∈ A) :
    p * a ∈ manisCenterSet A P := by
  rw [mul_comm]
  exact mul_mem_manisCenterSet_of_mem_left ha hp

namespace IsManisPair

/-- The ideal `P` in a Manis valuation pair `(A, P)` is prime. -/
theorem isPrime {A : _root_.Subring R} {P : _root_.Ideal A} (hAP : IsManisPair A P) : P.IsPrime :=
  hAP.1

private lemma one_notMem_manisCenterSet {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) : (1 : R) ∉ manisCenterSet A P := by
  intro h1
  obtain ⟨_, h1P⟩ := mem_manisCenterSet_iff.mp h1
  exact hAP.isPrime.ne_top (_root_.Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)

private lemma mul_notMem_manisCenterSet {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {x y : R} (hxA : x ∈ A) (hxP : x ∉ manisCenterSet A P)
    (hyA : y ∈ A) (hyP : y ∉ manisCenterSet A P) :
    x * y ∉ manisCenterSet A P := by
  intro hxy
  obtain ⟨hxyA, hxyP⟩ := mem_manisCenterSet_iff.mp hxy
  have hmul : (⟨x * y, hxyA⟩ : A) = ⟨x, hxA⟩ * ⟨y, hyA⟩ := rfl
  rw [hmul] at hxyP
  rcases hAP.isPrime.mem_or_mem hxyP with h1 | h2
  · exact hxP (mem_manisCenterSet_iff.mpr ⟨hxA, h1⟩)
  · exact hyP (mem_manisCenterSet_iff.mpr ⟨hyA, h2⟩)

/-- Conductor characterization of `A`: for a Manis valuation pair `(A, P)` in `R`, an element
`x : R` belongs to `A` if and only if `x * p ∈ manisCenterSet A P` for all
`p ∈ manisCenterSet A P`. -/
theorem mem_iff_forall_mul_mem {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {x : R} :
    x ∈ A ↔ ∀ p ∈ manisCenterSet A P, x * p ∈ manisCenterSet A P := by
  refine ⟨fun hx p hp ↦ mul_mem_manisCenterSet_of_mem_left hx hp, fun hcond ↦ ?_⟩
  by_contra hx
  obtain ⟨p, hp, hxpA, hxpP⟩ := hAP.2 hx
  have hpR : (p : R) ∈ manisCenterSet A P := coe_mem_manisCenterSet_iff.mpr hp
  obtain ⟨_, hmem⟩ := mem_manisCenterSet_iff.mp (hcond (p : R) hpR)
  exact hxpP hmem

/-- Multiplicative saturation of `A` outside `P`: if `(A, P)` is a Manis valuation pair in `R`,
`s ∈ A` with `s ∉ P`, and `(s : R) * t ∈ A`, then `t ∈ A`. -/
theorem mem_of_notMem_of_mul_mem {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {s : A} (hs : s ∉ P) {t : R} (hst : (s : R) * t ∈ A) : t ∈ A := by
  by_contra ht
  obtain ⟨p, hp, htpA, htpP⟩ := hAP.2 ht
  have hprodP : (⟨(s : R) * t, hst⟩ : A) * p ∈ P := P.mul_mem_left _ hp
  have heq : (⟨(s : R) * t, hst⟩ : A) * p = s * ⟨t * (p : R), htpA⟩ := by
    ext
    exact mul_assoc (s : R) t (p : R)
  rw [heq] at hprodP
  rcases hAP.isPrime.mem_or_mem hprodP with hsP | htpP'
  · exact hs hsP
  · exact htpP htpP'

/-- Multiplicative saturation of `P_R` outside `P`: if `(A, P)` is a Manis valuation pair in `R`,
`s ∈ A` with `s ∉ P`, and `(s : R) * t ∈ manisCenterSet A P`, then `t ∈ manisCenterSet A P`. -/
theorem mem_manisCenterSet_of_notMem_of_mul_mem {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {s : A} (hs : s ∉ P) {t : R}
    (hst : (s : R) * t ∈ manisCenterSet A P) : t ∈ manisCenterSet A P := by
  obtain ⟨hstA, hstP⟩ := mem_manisCenterSet_iff.mp hst
  have htA : t ∈ A := hAP.mem_of_notMem_of_mul_mem hs hstA
  have hmul : (⟨(s : R) * t, hstA⟩ : A) = s * ⟨t, htA⟩ := rfl
  rw [hmul] at hstP
  exact mem_manisCenterSet_iff.mpr ⟨htA, (hAP.isPrime.mem_or_mem hstP).resolve_left hs⟩

private lemma exists_witness_of_not_forall_mul_mem {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {x y : R}
    (hnot : ¬ ∀ z : R, y * z ∈ manisCenterSet A P → x * z ∈ manisCenterSet A P) :
    ∃ z' : R, y * z' ∈ manisCenterSet A P ∧ x * z' ∈ A ∧ x * z' ∉ manisCenterSet A P := by
  push Not at hnot
  obtain ⟨z, hyz, hxz⟩ := hnot
  by_cases hxzA : x * z ∈ A
  · exact ⟨z, hyz, hxzA, hxz⟩
  · obtain ⟨p, _, hxzpA, hxzpP⟩ := hAP.2 hxzA
    refine ⟨z * (p : R), ?_, ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_mem_manisCenterSet_of_mem_right hyz p.2
    · rwa [← mul_assoc]
    · rw [← mul_assoc]
      intro hmem
      obtain ⟨_, hp'⟩ := mem_manisCenterSet_iff.mp hmem
      exact hxzpP hp'

/-- The intrinsic valuative relation on `R` associated to a Manis valuation pair `(A, P)`, with
`x ≤ᵥ y ↔ ∀ z : R, y * z ∈ manisCenterSet A P → x * z ∈ manisCenterSet A P`. -/
@[instance_reducible]
def toValuativeRel {A : _root_.Subring R} {P : _root_.Ideal A} (hAP : IsManisPair A P) :
    _root_.ValuativeRel R where
  vle x y := ∀ z : R, y * z ∈ manisCenterSet A P → x * z ∈ manisCenterSet A P
  vle_total x y := by
    -- Step 1: Produce unit-witnessing multipliers from failures of both inequalities.
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    obtain ⟨z₁, hyz₁, hxz₁A, hxz₁P⟩ := hAP.exists_witness_of_not_forall_mul_mem h1
    obtain ⟨z₂, hxz₂, hyz₂A, hyz₂P⟩ := hAP.exists_witness_of_not_forall_mul_mem h2
    have hnot : (x * z₁) * (y * z₂) ∉ manisCenterSet A P :=
      hAP.mul_notMem_manisCenterSet hxz₁A hxz₁P hyz₂A hyz₂P
    have hmem : (y * z₁) * (x * z₂) ∈ manisCenterSet A P := by
      obtain ⟨h1A, _⟩ := mem_manisCenterSet_iff.mp hyz₁
      exact mul_mem_manisCenterSet_of_mem_left h1A hxz₂
    have heq : (x * z₁) * (y * z₂) = (y * z₁) * (x * z₂) := by ring
    exact hnot (heq ▸ hmem)
  vle_trans hxy hyz w hzw := hxy w (hyz w hzw)
  vle_add hxz hyz w hzw := by
    rw [add_mul]
    exact add_mem_manisCenterSet (hxz w hzw) (hyz w hzw)
  mul_vle_mul_left hxy z w h := by
    rw [mul_assoc] at h ⊢
    exact hxy (z * w) h
  vle_mul_cancel {x y z} hz0 hxyz := by
    -- Step 2: Combine `z ∉ supp` and `¬ x ≤ᵥ y` witnesses to contradict primality of `P`.
    by_contra hxy
    have hz : ¬ ∀ u : R, 0 * u ∈ manisCenterSet A P → z * u ∈ manisCenterSet A P := hz0
    obtain ⟨u₀, _, hzu₀A, hzu₀P⟩ := hAP.exists_witness_of_not_forall_mul_mem hz
    obtain ⟨w₁, hyw₁, hxw₁A, hxw₁P⟩ := hAP.exists_witness_of_not_forall_mul_mem hxy
    have hyz : (y * z) * (w₁ * u₀) ∈ manisCenterSet A P := by
      have heq : (y * z) * (w₁ * u₀) = (y * w₁) * (z * u₀) := by ring
      rw [heq]
      exact mul_mem_manisCenterSet_of_mem_right hyw₁ hzu₀A
    have hxz : (x * w₁) * (z * u₀) ∈ manisCenterSet A P := by
      have heq : (x * w₁) * (z * u₀) = (x * z) * (w₁ * u₀) := by ring
      rw [heq]
      exact hxyz (w₁ * u₀) hyz
    exact hAP.mul_notMem_manisCenterSet hxw₁A hxw₁P hzu₀A hzu₀P hxz
  not_vle_one_zero h10 := by
    have h0 : (0 : R) * 1 ∈ manisCenterSet A P := by
      rw [zero_mul]
      exact zero_mem_manisCenterSet A P
    have h1 : (1 : R) ∈ manisCenterSet A P := by
      simpa only [one_mul] using h10 1 h0
    exact hAP.one_notMem_manisCenterSet h1
  vle_mul_comm {x y} z h := by
    rwa [mul_comm x y]

/-- Evaluation criterion for the intrinsic valuative relation `hAP.toValuativeRel`. -/
theorem toValuativeRel_vle_iff {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {x y : R} :
    hAP.toValuativeRel.vle x y ↔
      ∀ z : R, y * z ∈ manisCenterSet A P → x * z ∈ manisCenterSet A P :=
  Iff.rfl

/-- The canonical valuation associated to `hAP.toValuativeRel` has integer subring equal to `A`. -/
@[simp]
theorem integer_valuation_toValuativeRel {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) :
    (@_root_.ValuativeRel.valuation R _ hAP.toValuativeRel).integer = A := by
  let w : _root_.ValuativeRel R := hAP.toValuativeRel
  ext x
  change @_root_.ValuativeRel.valuation R _ w x ≤ 1 ↔ x ∈ A
  rw [← (@_root_.ValuativeRel.valuation R _ w).vle_one_iff]
  change (∀ z : R, 1 * z ∈ manisCenterSet A P → x * z ∈ manisCenterSet A P) ↔ x ∈ A
  simp only [one_mul]
  exact hAP.mem_iff_forall_mul_mem.symm

/-- An element `x : R` has canonical valuation `< 1` under `hAP.toValuativeRel` if and only if
`x ∈ manisCenterSet A P`. -/
@[simp]
theorem valuation_toValuativeRel_lt_one_iff {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) {x : R} :
    @_root_.ValuativeRel.valuation R _ hAP.toValuativeRel x < 1 ↔ x ∈ manisCenterSet A P := by
  let w : _root_.ValuativeRel R := hAP.toValuativeRel
  refine ⟨fun hlt ↦ ?_, fun hx ↦ ?_⟩
  · have hxA : x ∈ A := by
      rw [← hAP.integer_valuation_toValuativeRel]
      exact hlt.le
    by_contra hxP
    have hge : 1 ≤ @_root_.ValuativeRel.valuation R _ w x := by
      rw [← (@_root_.ValuativeRel.valuation R _ w).one_vle_iff]
      intro z hxz
      rw [one_mul]
      exact hAP.mem_manisCenterSet_of_notMem_of_mul_mem (s := ⟨x, hxA⟩)
        (by rwa [← coe_mem_manisCenterSet_iff]) hxz
    exact hlt.not_ge hge
  · rw [← (@_root_.ValuativeRel.valuation R _ w).vlt_one_iff]
    intro hall
    exact hAP.one_notMem_manisCenterSet (by simpa only [one_mul] using hall 1 (by simpa using hx))

/-- The ambient center set of `ltOneIdeal (@ValuativeRel.valuation R _ hAP.toValuativeRel)` equals
`manisCenterSet A P`. -/
theorem manisCenterSet_valuation_toValuativeRel {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) :
    manisCenterSet (@_root_.ValuativeRel.valuation R _ hAP.toValuativeRel).integer
        (Valuation.ltOneIdeal (@_root_.ValuativeRel.valuation R _ hAP.toValuativeRel)) =
      manisCenterSet A P := by
  ext x
  rw [mem_manisCenterSet_iff]
  simp only [Valuation.mem_ltOneIdeal_iff, _root_.Valuation.mem_integer_iff]
  refine ⟨fun ⟨_, hlt⟩ ↦ (hAP.valuation_toValuativeRel_lt_one_iff).mp hlt, fun hx ↦ ?_⟩
  have hlt := (hAP.valuation_toValuativeRel_lt_one_iff).mpr hx
  exact ⟨hlt.le, hlt⟩

/-- Transporting `P` along `integer_valuation_toValuativeRel` recovers the center ideal `ltOneIdeal`
of the canonical valuation associated to `hAP.toValuativeRel`. -/
theorem ltOneIdeal_valuation_toValuativeRel {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) :
    Valuation.ltOneIdeal (@_root_.ValuativeRel.valuation R _ hAP.toValuativeRel) =
      P.comap (RingEquiv.subringCongr hAP.integer_valuation_toValuativeRel).toRingHom := by
  ext a
  rw [Valuation.mem_ltOneIdeal_iff, hAP.valuation_toValuativeRel_lt_one_iff, _root_.Ideal.mem_comap]
  change (a : R) ∈ manisCenterSet A P ↔
    ((RingEquiv.subringCongr hAP.integer_valuation_toValuativeRel) a) ∈ P
  rw [← coe_mem_manisCenterSet_iff]
  rfl

/-- The canonical valuation `@ValuativeRel.valuation R _ hAP.toValuativeRel` associated to a Manis
valuation pair `(A, P)` is Manis. -/
theorem isManis_valuation_toValuativeRel {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) :
    Valuation.IsManis (@_root_.ValuativeRel.valuation R _ hAP.toValuativeRel) := by
  let w : _root_.ValuativeRel R := hAP.toValuativeRel
  rw [Valuation.isManis_iff_exists_mul_eq_one]
  intro x hx0
  have hxnot : ¬ ∀ u : R, 0 * u ∈ manisCenterSet A P → x * u ∈ manisCenterSet A P := by
    intro h0
    apply hx0
    exact (@_root_.ValuativeRel.valuation_eq_zero_iff R _ w x).mpr h0
  obtain ⟨u₀, _, hxu₀A, hxu₀P⟩ := hAP.exists_witness_of_not_forall_mul_mem hxnot
  refine ⟨u₀, ?_⟩
  have hmem : x * u₀ ∈ (@_root_.ValuativeRel.valuation R _ w).integer := by
    rwa [hAP.integer_valuation_toValuativeRel]
  have hnotlt : ¬ @_root_.ValuativeRel.valuation R _ w (x * u₀) < 1 := by
    rwa [hAP.valuation_toValuativeRel_lt_one_iff]
  exact (Valuation.notMem_ltOneIdeal_iff (a := ⟨x * u₀, hmem⟩)).mp hnotlt

/-- Unit dichotomy for a Manis valuation pair `(A, P)`: for every unit `u : Rˣ`, either
`(u : R) ∈ A` or `((u⁻¹ : Rˣ) : R) ∈ manisCenterSet A P`. -/
theorem mem_or_inv_mem_manisCenterSet {A : _root_.Subring R} {P : _root_.Ideal A}
    (hAP : IsManisPair A P) (u : Rˣ) : (u : R) ∈ A ∨ ((u⁻¹ : Rˣ) : R) ∈ manisCenterSet A P := by
  let w : _root_.ValuativeRel R := hAP.toValuativeRel
  let v := @_root_.ValuativeRel.valuation R _ w
  by_cases hu : (u : R) ∈ A
  · exact Or.inl hu
  · right
    have hgt : 1 < v (u : R) := by
      rw [← not_le]
      change (u : R) ∉ v.integer
      rwa [hAP.integer_valuation_toValuativeRel]
    have hmul : v (u : R) * v ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← v.map_mul, Units.mul_inv, v.map_one]
    have hu0 : 0 < v (u : R) := zero_lt_one.trans hgt
    have hinv : v ((u⁻¹ : Rˣ) : R) = (v (u : R))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    have hlt : v ((u⁻¹ : Rˣ) : R) < 1 := by
      rw [hinv]
      exact (inv_lt_one₀ hu0).mpr hgt
    exact (hAP.valuation_toValuativeRel_lt_one_iff).mp hlt

/-- For any Manis valuation pair `(A, P)` in a commutative ring `R`, the subring `A` is integrally
closed in `R`. -/
theorem isIntegrallyClosedIn {A : _root_.Subring R} {P : _root_.Ideal A} (hAP : IsManisPair A P) :
    IsIntegrallyClosedIn A R := by
  rw [← hAP.integer_valuation_toValuativeRel]
  exact _root_.Valuation.integer.isIntegrallyClosedIn _

end IsManisPair

end ManisPair

end Subring

namespace Valuation

/-- For any Manis valuation `v : Valuation R Γ₀` on a commutative ring `R`, its integer subring
`v.integer` and center ideal `ltOneIdeal v` form a Manis valuation pair in `R`. -/
theorem IsManis.isManisPair_integer {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommGroupWithZero Γ₀] {v : _root_.Valuation R Γ₀} (hv : IsManis v) :
    Subring.IsManisPair v.integer (ltOneIdeal v) := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hgt : 1 < v x := not_le.mp hx
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hgt).ne'
  obtain ⟨p, hp⟩ := hv x hx0
  have hplt : v p < 1 := by
    rw [hp]
    exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
  have hxp1 : v (x * p) = 1 := by
    rw [v.map_mul, hp, mul_inv_cancel₀ hx0]
  refine ⟨⟨p, hplt.le⟩, hplt, hxp1.le, ?_⟩
  rw [notMem_ltOneIdeal_iff]
  exact hxp1

/-- The ambient center set of `(v.integer, ltOneIdeal v)` is `{r : R | v r < 1}`. -/
@[simp]
theorem manisCenterSet_ltOneIdeal {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : _root_.Valuation R Γ₀) :
    Subring.manisCenterSet v.integer (ltOneIdeal v) = {r : R | v r < 1} := by
  ext r
  simp only [Subring.mem_manisCenterSet_iff, mem_ltOneIdeal_iff, _root_.Valuation.mem_integer_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨hr.le, hr⟩⟩

end Valuation

namespace Subring

section FieldClassification

/-- Over a field `K`, a pair `(A, P)` is a Manis valuation pair in `K` if and only if `A` is the
underlying subring of a valuation subring `B : ValuationSubring K` and either `(B = ⊤ ∧ P = ⊥)` or
`P` is the pullback of the maximal ideal `IsLocalRing.maximalIdeal B`. -/
theorem isManisPair_iff_exists_valuationSubring {K : Type*} [Field K] {A : _root_.Subring K}
    {P : _root_.Ideal A} :
    IsManisPair A P ↔
      ∃ B : ValuationSubring K, ∃ hAB : A = B.toSubring,
        (B = ⊤ ∧ P = ⊥) ∨
          P = (IsLocalRing.maximalIdeal B).comap
            ((RingEquiv.subringCongr hAB).toRingHom : A →+* B) := by
  refine ⟨fun hAP ↦ ?_, ?_⟩
  · -- Step 1: Any Manis pair in a field has valuation subring `B` via the unit dichotomy.
    have hval : ∀ x : K, x ∈ A ∨ x⁻¹ ∈ A := fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl A.zero_mem
      · exact (hAP.mem_or_inv_mem_manisCenterSet (Units.mk0 x hx0)).imp id
          fun h ↦ (mem_manisCenterSet_iff.mp h).1
    let B : ValuationSubring K := ValuationSubring.ofSubring A hval
    have hAB : A = B.toSubring := rfl
    refine ⟨B, hAB, ?_⟩
    by_cases htop : B = ⊤
    · refine Or.inl ⟨htop, _root_.Ideal.ext fun ⟨a, ha⟩ ↦ ?_⟩
      simp only [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      refine ⟨fun haP ↦ ?_, fun ha0 ↦ by subst ha0; exact P.zero_mem⟩
      by_contra ha0
      have hainvA : a⁻¹ ∈ A := by change a⁻¹ ∈ B.toSubring; rw [htop]; trivial
      have hunit : IsUnit (⟨a, ha⟩ : A) :=
        ⟨⟨⟨a, ha⟩, ⟨a⁻¹, hainvA⟩, Subtype.ext (mul_inv_cancel₀ ha0),
          Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩
      exact hAP.isPrime.ne_top (_root_.Ideal.eq_top_of_isUnit_mem P haP hunit)
    · right
      let e : A ≃+* B := RingEquiv.subringCongr hAB
      refine le_antisymm (fun a haP ↦ ?_) (fun a haM ↦ ?_)
      · rw [_root_.Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        have hunitA : IsUnit a := (e.symm_apply_apply a) ▸ hunit.map e.symm
        exact hAP.isPrime.ne_top (_root_.Ideal.eq_top_of_isUnit_mem P haP hunitA)
      · rw [_root_.Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff,
          ValuationSubring.mem_nonunits_iff_or] at haM
        rcases (show (a : K) = 0 ∨ (a : K)⁻¹ ∉ A from haM) with ha0 | hainv
        · have haeq : a = 0 := Subtype.ext ha0
          exact haeq ▸ P.zero_mem
        · have ha0 : (a : K) ≠ 0 := fun h0 ↦ hainv (by rw [h0, inv_zero]; exact B.zero_mem)
          rcases hAP.mem_or_inv_mem_manisCenterSet (Units.mk0 (a : K)⁻¹ (inv_ne_zero ha0)) with
            hmem | hinvP
          · exact absurd hmem hainv
          · have heq : (((Units.mk0 (a : K)⁻¹ (inv_ne_zero ha0))⁻¹ : Kˣ) : K) = (a : K) := by
              simp
            rwa [heq, coe_mem_manisCenterSet_iff] at hinvP
  · -- Step 2: Conversely, both `(B, ⊥)` for `B = ⊤` and `(B, m_B)` form Manis pairs in `K`.
    rintro ⟨B, rfl, ⟨rfl, rfl⟩ | rfl⟩
    · exact ⟨_root_.Ideal.isPrime_bot, fun _ hx ↦ (hx trivial).elim⟩
    · let f : B.toSubring →+* B := (RingEquiv.subringCongr rfl).toRingHom
      have hprime : ((IsLocalRing.maximalIdeal B).comap f).IsPrime :=
        _root_.Ideal.comap_isPrime f (IsLocalRing.maximalIdeal B)
      refine ⟨hprime, fun x hx ↦ ?_⟩
      have hxB : x ∉ B := hx
      have hx0 : x ≠ 0 := fun h0 ↦ hxB (h0 ▸ B.zero_mem)
      have hxinvB : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hxB
      have hxinvM : (⟨x⁻¹, hxinvB⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
        rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
        exact Or.inr (by simpa only [inv_inv] using hxB)
      refine ⟨⟨x⁻¹, hxinvB⟩, hxinvM, mul_inv_cancel₀ hx0 ▸ B.one_mem, fun h1M ↦ ?_⟩
      have hf1 : f ⟨x * x⁻¹, mul_inv_cancel₀ hx0 ▸ B.one_mem⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hx0)
      exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top
        (_root_.Ideal.eq_top_of_isUnit_mem _ (hf1 ▸ h1M) isUnit_one)

end FieldClassification

section Separation

/-- Nontrivial positive and negative witnesses for `PaperLib.Subring.IsManisPair` on `ℚ`:
`(ℤ_(2), (2))` is a proper Manis valuation pair in `ℚ`, whereas `(ℤ, ⊥)` is a prime pair in `ℚ`
that is not Manis. -/
theorem exists_isManisPair_and_not_isManisPair_rat :
    (∃ A : _root_.Subring ℚ, ∃ P : _root_.Ideal A, A ≠ ⊤ ∧ IsManisPair A P) ∧
      (∃ A : _root_.Subring ℚ, ∃ P : _root_.Ideal A, P.IsPrime ∧ ¬ IsManisPair A P) := by
  let h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : _root_.Valuation ℚ ℤᵐ⁰ := Rat.padicValuation 2
  refine ⟨⟨v.integer, Valuation.ltOneIdeal v, ?_,
      Valuation.IsManis.isManisPair_integer (Valuation.isManis_of_field v)⟩,
    ⟨(Int.castRingHom ℚ).range, ⊥, _root_.Ideal.isPrime_bot, ?_⟩⟩
  · intro htop
    have hmem : ((2 : ℚ)⁻¹ : ℚ) ∈ v.integer := htop ▸ _root_.Subring.mem_top _
    rw [_root_.Valuation.mem_integer_iff, v.map_inv] at hmem
    have hlt : v ((2 : ℤ) : ℚ) < 1 := by
      rw [Rat.padicValuation_cast]
      exact Int.padicValuation_lt_one_iff.mpr (dvd_refl (2 : ℤ))
    have hp0 : v ((2 : ℤ) : ℚ) ≠ 0 := by
      rw [ne_eq, Rat.padicValuation_eq_zero_iff]; norm_num
    exact (hmem.trans_lt ((one_lt_inv₀ (zero_lt_iff.mpr hp0)).mpr hlt)).false
  · intro hAP
    have hnot : ((2 : ℚ)⁻¹ : ℚ) ∉ (Int.castRingHom ℚ).range := by
      rintro ⟨n, hn⟩
      have hmulZ : n * 2 = 1 := by
        exact_mod_cast (show (n : ℚ) * 2 = 1 by change (n : ℚ) = 2⁻¹ at hn; rw [hn]; norm_num)
      omega
    obtain ⟨p, hp0, _, hmulNotP⟩ := hAP.2 hnot
    subst hp0
    exact hmulNotP (Submodule.mem_bot _ |>.mpr (Subtype.ext (by simp)))

end Separation

end Subring

namespace ValuativeRel

section FundamentalBijection

variable {R : Type*} [CommRing R]

/-- A valuative relation `w : ValuativeRel R` on a commutative ring `R` is *Manis* if its canonical
valuation `@ValuativeRel.valuation R _ w` is Manis. -/
@[expose] def IsManis (w : _root_.ValuativeRel R) : Prop :=
  Valuation.IsManis (@_root_.ValuativeRel.valuation R _ w)

/-- A valuative relation `w` is Manis iff its canonical valuation is Manis. -/
@[simp, grind =]
theorem isManis_iff {w : _root_.ValuativeRel R} :
    IsManis w ↔ Valuation.IsManis (@_root_.ValuativeRel.valuation R _ w) :=
  Iff.rfl

/-- Any valuative relation `w` on `R` whose canonical valuation is Manis is uniquely recovered as
the intrinsic valuative relation of its integer subring and center ideal. -/
theorem IsManis.toValuativeRel_integer_ltOneIdeal {w : _root_.ValuativeRel R} (hw : IsManis w) :
    (Valuation.IsManis.isManisPair_integer hw).toValuativeRel = w := by
  let v := @_root_.ValuativeRel.valuation R _ w
  ext x y
  rw [Subring.IsManisPair.toValuativeRel_vle_iff, Valuation.manisCenterSet_ltOneIdeal]
  change (∀ z : R, v (y * z) < 1 → v (x * z) < 1) ↔ @_root_.ValuativeRel.vle R _ w x y
  have hvle : @_root_.ValuativeRel.vle R _ w x y ↔ v x ≤ v y := by
    let _ : _root_.ValuativeRel R := w
    exact v.vle_iff_le
  rw [hvle]
  refine ⟨fun h ↦ ?_, fun hxy z hyz ↦ ?_⟩
  · by_contra! hlt
    have hx0 : v x ≠ 0 := ((zero_le (a := v y)).trans_lt hlt).ne'
    obtain ⟨z, hz⟩ := hw x hx0
    have hyz : v (y * z) < 1 := by
      rw [v.map_mul, hz, ← div_eq_mul_inv]
      exact (div_lt_one₀ (zero_lt_iff.mpr hx0)).mpr hlt
    have hxz : v (x * z) < 1 := h z hyz
    rw [v.map_mul, hz, mul_inv_cancel₀ hx0] at hxz
    exact lt_irrefl 1 hxz
  · rw [v.map_mul] at hyz ⊢
    exact (mul_le_mul_of_nonneg_right hxy zero_le).trans_lt hyz

private lemma sigma_pair_eq_of_subring_eq {A₁ A₂ : _root_.Subring R} {P₁ : _root_.Ideal A₁}
    {P₂ : _root_.Ideal A₂} (hA : A₁ = A₂)
    (hP : P₁ = P₂.comap (RingEquiv.subringCongr hA).toRingHom) :
    (⟨A₁, P₁⟩ : Σ A : _root_.Subring R, _root_.Ideal A) = ⟨A₂, P₂⟩ := by
  subst hA
  have hid : (RingEquiv.subringCongr (rfl : A₁ = A₁)).toRingHom = RingHom.id A₁ := by ext; rfl
  rw [hid, _root_.Ideal.comap_id] at hP
  exact hP ▸ rfl

variable (R) in
/-- Manis's fundamental bijection between Manis valuative relations on a commutative ring `R` and
Manis valuation pairs `(A, P)` in `R`. -/
noncomputable def manisEquivPair :
    {w : _root_.ValuativeRel R // IsManis w} ≃
      {AP : Σ A : _root_.Subring R, _root_.Ideal A // Subring.IsManisPair AP.1 AP.2} where
  toFun w :=
    ⟨⟨(@_root_.ValuativeRel.valuation R _ w.1).integer,
        Valuation.ltOneIdeal (@_root_.ValuativeRel.valuation R _ w.1)⟩,
      Valuation.IsManis.isManisPair_integer w.2⟩
  invFun AP :=
    ⟨AP.2.toValuativeRel, AP.2.isManis_valuation_toValuativeRel⟩
  left_inv w := by
    ext1
    exact w.2.toValuativeRel_integer_ltOneIdeal
  right_inv AP := by
    rcases AP with ⟨⟨A, P⟩, hAP⟩
    ext1
    exact sigma_pair_eq_of_subring_eq hAP.integer_valuation_toValuativeRel
      hAP.ltOneIdeal_valuation_toValuativeRel

/-- Evaluation of `PaperLib.ValuativeRel.manisEquivPair` on a Manis valuative relation `w`. -/
theorem manisEquivPair_apply (w : {w : _root_.ValuativeRel R // IsManis w}) :
    manisEquivPair R w =
      ⟨⟨(@_root_.ValuativeRel.valuation R _ w.1).integer,
          Valuation.ltOneIdeal (@_root_.ValuativeRel.valuation R _ w.1)⟩,
        Valuation.IsManis.isManisPair_integer w.2⟩ := by
  rfl

/-- Recovering `w.1` from the Manis valuation pair of a subtype element `w` with
`PaperLib.ValuativeRel.IsManis w.1`. -/
@[simp]
theorem coe_toValuativeRel_integer_ltOneIdeal (w : {w : _root_.ValuativeRel R // IsManis w}) :
    (Valuation.IsManis.isManisPair_integer w.2).toValuativeRel = w.1 :=
  w.2.toValuativeRel_integer_ltOneIdeal

/-- Evaluation of the inverse of `PaperLib.ValuativeRel.manisEquivPair` on a Manis valuation pair
`AP`. -/
theorem manisEquivPair_symm_apply
    (AP : {AP : Σ A : _root_.Subring R, _root_.Ideal A // Subring.IsManisPair AP.1 AP.2}) :
    (manisEquivPair R).symm AP =
      ⟨AP.2.toValuativeRel, AP.2.isManis_valuation_toValuativeRel⟩ := by
  rfl

/-- Nontrivial positive and negative witnesses for `PaperLib.ValuativeRel.IsManis` on `ℤ`: the
trivial valuative relation at `(2)` is Manis, whereas the `2`-adic valuative relation on `ℤ` is
not Manis. -/
theorem exists_isManis_and_not_isManis_int :
    (∃ w : _root_.ValuativeRel ℤ, IsManis w) ∧ (∃ w : _root_.ValuativeRel ℤ, ¬ IsManis w) := by
  let h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : (_root_.Ideal.span {(2 : ℤ)}).IsPrime :=
    (_root_.Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  refine ⟨⟨_root_.ValuativeRel.ofValuation
      ((_root_.Ideal.span {(2 : ℤ)}).trivialValuation (Γ₀ := ℤᵐ⁰)), ?_⟩,
    ⟨_root_.ValuativeRel.ofValuation (Int.padicValuation 2), ?_⟩⟩
  · exact (Valuation.IsEquiv.isManis_iff (_root_.ValuativeRel.isEquiv_ofValuation _)).mp
      (Ideal.isManis_trivialValuation (_root_.Ideal.span {(2 : ℤ)}))
  · exact (Valuation.IsEquiv.isManis_iff (_root_.ValuativeRel.isEquiv_ofValuation _)).not.mp
      (Valuation.not_isManis_int_padicValuation 2)

end FundamentalBijection

end ValuativeRel

end PaperLib
