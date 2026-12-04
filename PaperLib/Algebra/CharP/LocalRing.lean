module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.MixedCharZero
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.Algebra.CharP.LocalRing

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.RingTheory.Ideal.Int

/-!
# Residue Characteristic, Equal Versus Mixed Characteristic Local Rings, and Frobenius Locality

This module bridges `TauCeti.Algebra.CharP.LocalRing`, `Mathlib.Algebra.CharP.Frobenius`,
`Mathlib.Algebra.CharP.LocalRing`, and `Mathlib.Algebra.CharP.MixedCharZero` to formalize the
arithmetic of ring and residue characteristics on commutative local rings `(R, 𝔪, κ)`:

1. **Maximal-ideal casts, prime-power ring characteristic, and nilpotence**: The residue
   characteristic `p = ringChar κ` is `0` or prime, `(n : R) ∈ 𝔪 ↔ p ∣ n`, and `ringChar R` is
   either `0` or `p ^ e` for `e ≥ 1` with `p` prime. Moreover, `(p : R) ∈ 𝔪`, and when `p ≠ 0`
   the element `(p : R)` is nilpotent in `R` if and only if `ringChar R ≠ 0` (equivalently
   `ringChar R = p ^ e` for some `e ≥ 1`).
2. **Equal-characteristic-zero equivalence and mixed-characteristic uniqueness**: On a commutative
   local ring `R`, `ringChar κ = 0`, invertibility of all nonzero natural-number casts, existence
   of an `Algebra ℚ R` structure, and characteristic zero of every proper quotient `R ⧸ I` are
   equivalent (`IsLocalRing.ringChar_residueField_eq_zero_tfae`). For any prime `p`,
   `MixedCharZero R p ↔ CharZero R ∧ ringChar κ = p`, forcing uniqueness `p = q` of the
   mixed-characteristic prime on local rings (`IsLocalRing.mixedCharZero_unique`), whereas `ℤ`
   simultaneously satisfies `MixedCharZero ℤ p` for every prime `p` (`MixedCharZero.int_of_prime`).
3. **Locality and residue compatibility of iterated Frobenius**: On any commutative semiring `R` of
   exponential characteristic `p`, `iterateFrobenius R p n` is a local ring homomorphism
   (`ExpChar.isLocalHom_iterateFrobenius`); on a commutative local ring `R`,
   `(iterateFrobenius R p n)⁻¹(𝔪) = 𝔪`, and when `CharP R p` with `p` prime, `ResidueField R`
   inherits `CharP` at `p` and `IsLocalRing.residue R` intertwines `iterateFrobenius`.

## Main declarations

* `IsLocalRing.ringChar_residueField_zero_or_prime`: `ringChar (ResidueField R) = 0` or prime.
* `IsLocalRing.natCast_mem_maximalIdeal_iff_dvd`: `(n : R) ∈ maximalIdeal R ↔
  ringChar (ResidueField R) ∣ n`.
* `IsLocalRing.ringChar_eq_zero_or_exists_pow_residueField`: `ringChar R = 0` or
  `∃ e ≥ 1, (ringChar (ResidueField R)).Prime ∧ ringChar R = ringChar (ResidueField R) ^ e`.
* `IsLocalRing.natCast_ringChar_residueField_mem_maximalIdeal`,
  `IsLocalRing.isNilpotent_natCast_ringChar_residueField_iff`,
  `IsLocalRing.isNilpotent_natCast_ringChar_residueField_iff_exists_pow`: maximal-ideal membership
  and nilpotence characterizations for `(ringChar (ResidueField R) : R)`.
* `IsLocalRing.ringChar_residueField_eq_zero_tfae`: four-way `List.TFAE` characterization of
  equal-characteristic-zero local rings, with pairwise `iff` corollaries.
* `IsLocalRing.mixedCharZero_iff_charZero_and_ringChar_residueField`,
  `IsLocalRing.eq_ringChar_residueField_of_mixedCharZero`, `IsLocalRing.mixedCharZero_unique`:
  characterization and uniqueness of `MixedCharZero R p` on local rings.
* `MixedCharZero.int_of_prime`, `MixedCharZero.int_two_and_three`: non-local non-uniqueness of
  mixed characteristic on `ℤ`, alongside nontrivial local witnesses on `ℚ`, `ZMod 9`, and
  `Localization.AtPrime (Ideal.span {(3 : ℤ)})`.
* `ExpChar.isLocalHom_iterateFrobenius`, `IsLocalRing.comap_maximalIdeal_iterateFrobenius`,
  `IsLocalRing.iterateFrobenius_mem_maximalIdeal_iff`, `IsLocalRing.charP_residueField`,
  `IsLocalRing.residue_iterateFrobenius`: locality, maximal-ideal preimage invariance, and residue
  intertwining of `iterateFrobenius`.
-/

@[expose] public section

namespace IsLocalRing

section PrimePowAndNilpotence

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The characteristic of the residue field of a commutative local ring is either `0` or prime. -/
theorem ringChar_residueField_zero_or_prime :
    ringChar (IsLocalRing.ResidueField R) = 0 ∨
      (ringChar (IsLocalRing.ResidueField R)).Prime := by
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R)
      (ringChar (IsLocalRing.ResidueField R)) with hp | h0
  · exact Or.inr hp
  · exact Or.inl h0

/-- A natural number cast `(n : R)` belongs to the maximal ideal of a commutative local ring `R`
if and only if `ringChar (IsLocalRing.ResidueField R)` divides `n`. -/
@[simp high, grind =]
theorem natCast_mem_maximalIdeal_iff_dvd {n : ℕ} :
    (n : R) ∈ IsLocalRing.maximalIdeal R ↔ ringChar (IsLocalRing.ResidueField R) ∣ n := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsLocalRing.isUnit_natCast_iff_not_dvd,
    Classical.not_not]

/-- For a commutative local ring `R`, either `ringChar R = 0`, or `ringChar (ResidueField R)` is
prime and `ringChar R = ringChar (ResidueField R) ^ e` for some `e ≥ 1`. -/
theorem ringChar_eq_zero_or_exists_pow_residueField :
    ringChar R = 0 ∨ ∃ e ≥ 1, (ringChar (IsLocalRing.ResidueField R)).Prime ∧
      ringChar R = ringChar (IsLocalRing.ResidueField R) ^ e := by
  rcases charP_zero_or_prime_power R (ringChar R) with h0 | hpp
  · exact Or.inl h0
  · right
    rcases hpp with ⟨ℓ, e, hℓ_prime, he_pos, hpow⟩
    have hℓ_nat : ℓ.Prime := Nat.prime_iff.mpr hℓ_prime
    have hdvd : ringChar (IsLocalRing.ResidueField R) ∣ ringChar R :=
      CharP.dvd_of_ringHom (IsLocalRing.residue R) (ringChar R)
        (ringChar (IsLocalRing.ResidueField R))
    rw [← hpow] at hdvd
    rcases (Nat.dvd_prime_pow hℓ_nat).mp hdvd with ⟨k, _, hk_eq⟩
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      rw [hk0, pow_zero] at hk_eq
      exact CharP.ringChar_ne_one hk_eq
    rcases ringChar_residueField_zero_or_prime (R := R) with hp0 | hp_prime
    · exfalso
      rw [hp0] at hk_eq
      exact pow_ne_zero k hℓ_nat.ne_zero hk_eq.symm
    · have hℓ_dvd : ℓ ∣ ringChar (IsLocalRing.ResidueField R) := by
        rw [hk_eq]
        exact dvd_pow_self ℓ hk_ne_zero
      have hℓ_eq : ℓ = ringChar (IsLocalRing.ResidueField R) :=
        ((Nat.dvd_prime hp_prime).mp hℓ_dvd).resolve_left hℓ_nat.ne_one
      exact ⟨e, he_pos, hp_prime, hpow.symm.trans (by rw [hℓ_eq])⟩

/-- The natural cast of the residue characteristic `ringChar (ResidueField R)` in a commutative
local ring `R` always belongs to `maximalIdeal R`. -/
theorem natCast_ringChar_residueField_mem_maximalIdeal :
    ((ringChar (IsLocalRing.ResidueField R) : ℕ) : R) ∈ IsLocalRing.maximalIdeal R :=
  natCast_mem_maximalIdeal_iff_dvd.mpr (dvd_refl _)

/-- When `ringChar (ResidueField R) ≠ 0`, the natural cast of `ringChar (ResidueField R)` in `R`
is nilpotent if and only if `ringChar R ≠ 0`. -/
theorem isNilpotent_natCast_ringChar_residueField_iff
    (hp : ringChar (IsLocalRing.ResidueField R) ≠ 0) :
    IsNilpotent ((ringChar (IsLocalRing.ResidueField R) : ℕ) : R) ↔ ringChar R ≠ 0 := by
  have hp_prime : (ringChar (IsLocalRing.ResidueField R)).Prime :=
    (ringChar_residueField_zero_or_prime (R := R)).resolve_left hp
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩ h0
    rw [← Nat.cast_pow, ringChar.spec, h0, zero_dvd_iff] at hk
    exact pow_ne_zero k hp_prime.ne_zero hk
  · intro hne
    rcases (ringChar_eq_zero_or_exists_pow_residueField (R := R)).resolve_left hne with
      ⟨e, _, _, hpow⟩
    refine ⟨e, ?_⟩
    rw [← Nat.cast_pow, ← hpow]
    exact ringChar.Nat.cast_ringChar

/-- When `ringChar (ResidueField R) ≠ 0`, the natural cast of `ringChar (ResidueField R)` in `R`
is nilpotent if and only if `ringChar R = ringChar (ResidueField R) ^ e` for some `e ≥ 1`. -/
theorem isNilpotent_natCast_ringChar_residueField_iff_exists_pow
    (hp : ringChar (IsLocalRing.ResidueField R) ≠ 0) :
    IsNilpotent ((ringChar (IsLocalRing.ResidueField R) : ℕ) : R) ↔
      ∃ e ≥ 1, ringChar R = ringChar (IsLocalRing.ResidueField R) ^ e := by
  rw [isNilpotent_natCast_ringChar_residueField_iff hp]
  have hp_prime : (ringChar (IsLocalRing.ResidueField R)).Prime :=
    (ringChar_residueField_zero_or_prime (R := R)).resolve_left hp
  refine ⟨fun hne ↦ ?_, ?_⟩
  · rcases (ringChar_eq_zero_or_exists_pow_residueField (R := R)).resolve_left hne with
      ⟨e, he, _, hpow⟩
    exact ⟨e, he, hpow⟩
  · rintro ⟨e, _, hpow⟩
    rw [hpow]
    exact pow_ne_zero e hp_prime.ne_zero

end PrimePowAndNilpotence

section EqualAndMixedChar

/-- Four-way characterization of equal-characteristic-zero commutative local rings `(R, 𝔪, κ)`:
1. `ringChar (ResidueField R) = 0`;
2. every nonzero natural number maps to a unit in `R`;
3. `R` admits a `ℚ`-algebra structure (`Nonempty (Algebra ℚ R)`);
4. every proper quotient `R ⧸ I` (`I ≠ ⊤`) has characteristic zero. -/
theorem ringChar_residueField_eq_zero_tfae (R : Type*) [CommRing R] [IsLocalRing R] :
    List.TFAE [ringChar (IsLocalRing.ResidueField R) = 0,
      ∀ n : ℕ, n ≠ 0 → IsUnit (n : R),
      Nonempty (Algebra ℚ R),
      ∀ I : Ideal R, I ≠ ⊤ → CharZero (R ⧸ I)] := by
  tfae_have 1 → 2 := by
    intro h0 n hn
    rw [IsLocalRing.isUnit_natCast_iff_not_dvd, h0, zero_dvd_iff]
    exact hn
  tfae_have 2 → 4 := by
    intro hunit I hI
    refine ⟨fun a b hab ↦ ?_⟩
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
    have hsub_ne : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have hu : IsUnit ((b - a : ℕ) : R) := hunit (b - a) hsub_ne
    have hmem : ((b - a : ℕ) : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Nat.cast_sub hlt.le, hab, sub_self]
    exact hI (I.eq_top_of_isUnit_mem hmem hu)
  tfae_have 4 → 3 := fun hquot ↦ (EqualCharZero.nonempty_algebraRat_iff R).mpr hquot
  tfae_have 3 → 4 := fun halg ↦ (EqualCharZero.nonempty_algebraRat_iff R).mp halg
  tfae_have 4 → 1 := by
    intro hquot
    let _ : CharZero (IsLocalRing.ResidueField R) :=
      hquot (IsLocalRing.maximalIdeal R) (Ideal.IsMaximal.ne_top inferInstance)
    exact ringChar.eq_zero
  tfae_finish

/-- On a commutative local ring `R`, `ringChar (ResidueField R) = 0` holds if and only if every
nonzero natural number maps to a unit in `R`. -/
theorem ringChar_residueField_eq_zero_iff_forall_isUnit_natCast
    {R : Type*} [CommRing R] [IsLocalRing R] :
    ringChar (IsLocalRing.ResidueField R) = 0 ↔ ∀ n : ℕ, n ≠ 0 → IsUnit (n : R) :=
  (ringChar_residueField_eq_zero_tfae R).out 1 2

/-- On a commutative local ring `R`, `ringChar (ResidueField R) = 0` holds if and only if `R`
admits a `ℚ`-algebra structure. -/
theorem ringChar_residueField_eq_zero_iff_nonempty_algebra_rat
    {R : Type*} [CommRing R] [IsLocalRing R] :
    ringChar (IsLocalRing.ResidueField R) = 0 ↔ Nonempty (Algebra ℚ R) :=
  (ringChar_residueField_eq_zero_tfae R).out 1 3

/-- On a commutative local ring `R`, `ringChar (ResidueField R) = 0` holds if and only if every
proper quotient `R ⧸ I` has characteristic zero. -/
theorem ringChar_residueField_eq_zero_iff_forall_charZero_quotient
    {R : Type*} [CommRing R] [IsLocalRing R] :
    ringChar (IsLocalRing.ResidueField R) = 0 ↔ ∀ I : Ideal R, I ≠ ⊤ → CharZero (R ⧸ I) :=
  (ringChar_residueField_eq_zero_tfae R).out 1 4

/-- On a commutative local ring `R`, every nonzero natural number maps to a unit in `R` if and
only if `R` admits a `ℚ`-algebra structure. -/
theorem forall_isUnit_natCast_iff_nonempty_algebra_rat
    {R : Type*} [CommRing R] [IsLocalRing R] :
    (∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) ↔ Nonempty (Algebra ℚ R) :=
  (ringChar_residueField_eq_zero_tfae R).out 2 3

/-- On a commutative local ring `R`, every nonzero natural number maps to a unit in `R` if and
only if every proper quotient `R ⧸ I` has characteristic zero. -/
theorem forall_isUnit_natCast_iff_forall_charZero_quotient
    {R : Type*} [CommRing R] [IsLocalRing R] :
    (∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) ↔ ∀ I : Ideal R, I ≠ ⊤ → CharZero (R ⧸ I) :=
  (ringChar_residueField_eq_zero_tfae R).out 2 4

/-- For a commutative local ring `R` and a prime `p`, `R` has mixed characteristic `(0, p)` if and
only if `CharZero R` and `ringChar (ResidueField R) = p`. -/
theorem mixedCharZero_iff_charZero_and_ringChar_residueField
    {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} (hp : p.Prime) :
    MixedCharZero R p ↔ CharZero R ∧ ringChar (IsLocalRing.ResidueField R) = p := by
  refine ⟨?_, ?_⟩
  · intro hmix
    have hcz : CharZero R := hmix.toCharZero
    rcases (MixedCharZero.reduce_to_maximal_ideal R hp).mp hmix.charP_quotient with
      ⟨M, hM_max, hM_char⟩
    have hM_eq : M = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hM_max
    subst hM_eq
    exact ⟨hcz, CharP.eq (IsLocalRing.ResidueField R) (ringChar.charP _) hM_char⟩
  · rintro ⟨hcz, hres⟩
    let _ : CharZero R := hcz
    exact ⟨⟨IsLocalRing.maximalIdeal R, Ideal.IsMaximal.ne_top inferInstance,
      ringChar.of_eq hres⟩⟩

/-- If a commutative local ring `R` has mixed characteristic `(0, p)` at a prime `p`, then `p`
equals the residue characteristic `ringChar (ResidueField R)`. -/
theorem eq_ringChar_residueField_of_mixedCharZero
    {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} (hp : p.Prime) [hmix : MixedCharZero R p] :
    p = ringChar (IsLocalRing.ResidueField R) :=
  ((mixedCharZero_iff_charZero_and_ringChar_residueField hp).mp hmix).2.symm

/-- Uniqueness of the mixed-characteristic prime for local rings: if a commutative local ring `R`
has both `MixedCharZero R p` and `MixedCharZero R q` for primes `p` and `q`, then `p = q`. -/
theorem mixedCharZero_unique {R : Type*} [CommRing R] [IsLocalRing R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) [MixedCharZero R p] [MixedCharZero R q] :
    p = q :=
  (eq_ringChar_residueField_of_mixedCharZero (R := R) hp).trans
    (eq_ringChar_residueField_of_mixedCharZero (R := R) hq).symm

/-- Nontrivial equal-characteristic-zero local ring witness on `ℚ`. -/
theorem equalCharZero_rat_witness :
    IsLocalRing ℚ ∧ ringChar (IsLocalRing.ResidueField ℚ) = 0 ∧ Nonempty (Algebra ℚ ℚ) :=
  ⟨inferInstance,
    (ringChar_residueField_eq_zero_iff_nonempty_algebra_rat (R := ℚ)).mpr ⟨Algebra.id ℚ⟩,
    ⟨Algebra.id ℚ⟩⟩

/-- Nontrivial prime-power local ring witness on `ZMod 9` (`char = 3 ^ 2`, residue `char = 3`
nilpotent in `ZMod 9`). -/
theorem isLocalRing_zmod_nine_witness :
    ∃ (_ : IsLocalRing (ZMod (3 ^ 2))),
      ringChar (ZMod (3 ^ 2)) = 9 ∧
      ringChar (IsLocalRing.ResidueField (ZMod (3 ^ 2))) = 3 ∧
      IsNilpotent ((3 : ℕ) : ZMod (3 ^ 2)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hchar : ringChar (ZMod (3 ^ 2)) = 9 := ZMod.ringChar_zmod_n (3 ^ 2)
  refine ⟨inferInstance, hchar, ?_, ⟨2, by decide⟩⟩
  have h3_mem : ((3 : ℕ) : ZMod (3 ^ 2)) ∈ IsLocalRing.maximalIdeal (ZMod (3 ^ 2)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    decide
  have hdvd : ringChar (IsLocalRing.ResidueField (ZMod (3 ^ 2))) ∣ 3 :=
    (natCast_mem_maximalIdeal_iff_dvd (R := ZMod (3 ^ 2))).mp h3_mem
  exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left CharP.ringChar_ne_one

/-- Nontrivial mixed-characteristic `(0, 3)` local ring witness on `ℤ_{(3)}`
(`Localization.AtPrime (Ideal.span {(3 : ℤ)})`). -/
theorem mixedCharZero_localization_int_three_witness :
    ∃ (I : Ideal ℤ) (_ : I.IsPrime),
      IsLocalRing (Localization.AtPrime I) ∧
      MixedCharZero (Localization.AtPrime I) 3 ∧
      ringChar (IsLocalRing.ResidueField (Localization.AtPrime I)) = 3 := by
  let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hI : I.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_three)
  refine ⟨I, hI, inferInstance, ?_⟩
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime I)) :=
    IsLocalization.injective (Localization.AtPrime I) I.primeCompl_le_nonZeroDivisors
  have hcz : CharZero (Localization.AtPrime I) :=
    ⟨fun a b hab ↦ Int.ofNat.inj <| hinj <| by simpa using hab⟩
  have h3_mem : ((3 : ℕ) : Localization.AtPrime I) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime I) := by
    have hmap : ((3 : ℕ) : Localization.AtPrime I) =
        algebraMap ℤ (Localization.AtPrime I) (3 : ℤ) := by simp
    rw [hmap, IsLocalization.AtPrime.to_map_mem_maximal_iff _ I]
    exact Ideal.subset_span (Set.mem_singleton (3 : ℤ))
  have hdvd : ringChar (IsLocalRing.ResidueField (Localization.AtPrime I)) ∣ 3 :=
    (natCast_mem_maximalIdeal_iff_dvd (R := Localization.AtPrime I)).mp h3_mem
  have hres : ringChar (IsLocalRing.ResidueField (Localization.AtPrime I)) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left CharP.ringChar_ne_one
  exact ⟨(mixedCharZero_iff_charZero_and_ringChar_residueField Nat.prime_three).mpr ⟨hcz, hres⟩,
    hres⟩

end EqualAndMixedChar

end IsLocalRing

namespace MixedCharZero

/-- In contrast to local rings, the non-local ring `ℤ` satisfies `MixedCharZero ℤ p` for every
prime `p`. -/
theorem int_of_prime {p : ℕ} (hp : p.Prime) :
    MixedCharZero ℤ p := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr hp_int
  refine ⟨⟨Ideal.span {(p : ℤ)}, hprime.ne_top, ?_⟩⟩
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact Int.natCast_dvd_natCast

/-- The non-local ring `ℤ` simultaneously has mixed characteristic `(0, 2)` and mixed
characteristic `(0, 3)`. -/
theorem int_two_and_three :
    MixedCharZero ℤ 2 ∧ MixedCharZero ℤ 3 :=
  ⟨int_of_prime Nat.prime_two, int_of_prime Nat.prime_three⟩

end MixedCharZero

namespace ExpChar

/-- For any commutative semiring `R` of exponential characteristic `p` and any `n : ℕ`, the
iterated Frobenius endomorphism `iterateFrobenius R p n` is a local ring homomorphism. -/
instance isLocalHom_iterateFrobenius (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p] :
    IsLocalHom (iterateFrobenius R p n) :=
  ⟨fun _ hx ↦ (isUnit_pow_iff (pow_ne_zero n (expChar_pos R p).ne')).mp hx⟩

end ExpChar

namespace IsLocalRing

section Frobenius

/-- On a commutative local ring `R` of exponential characteristic `p`, the preimage of the maximal
ideal under `iterateFrobenius R p n` equals the maximal ideal itself. -/
@[simp]
theorem comap_maximalIdeal_iterateFrobenius (R : Type*) [CommRing R] [IsLocalRing R] (p n : ℕ)
    [ExpChar R p] :
    (IsLocalRing.maximalIdeal R).comap (iterateFrobenius R p n) = IsLocalRing.maximalIdeal R := by
  ext x
  simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨isUnit_of_map_unit (iterateFrobenius R p n) x, RingHom.isUnit_map _⟩

/-- An element `x` of a commutative local ring `R` of exponential characteristic `p` has its
`n`-th Frobenius iterate in `maximalIdeal R` if and only if `x ∈ maximalIdeal R`. -/
@[grind =]
theorem iterateFrobenius_mem_maximalIdeal_iff {R : Type*} [CommRing R] [IsLocalRing R] (p n : ℕ)
    [ExpChar R p] {x : R} :
    iterateFrobenius R p n x ∈ IsLocalRing.maximalIdeal R ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [← Ideal.mem_comap, comap_maximalIdeal_iterateFrobenius]

/-- If a commutative local ring `R` has prime characteristic `p`, then its residue field
`IsLocalRing.ResidueField R` also has characteristic `p`. -/
instance charP_residueField (R : Type*) [CommRing R] [IsLocalRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] :
    CharP (IsLocalRing.ResidueField R) p := by
  have hr : ringChar R = p := ringChar.eq R p
  have hp_r : (ringChar R).Prime := hr ▸ hp.out
  have hres : ringChar (IsLocalRing.ResidueField R) = p :=
    (IsLocalRing.ringChar_residueField_of_prime_ringChar hp_r).trans hr
  exact ringChar.of_eq hres

/-- Over a commutative local ring `R` of prime characteristic `p`, the residue map
`IsLocalRing.residue R` commutes with `iterateFrobenius` for every `n : ℕ`. -/
theorem residue_iterateFrobenius {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (n : ℕ) (x : R) :
    IsLocalRing.residue R (iterateFrobenius R p n x) =
      iterateFrobenius (IsLocalRing.ResidueField R) p n (IsLocalRing.residue R x) :=
  (IsLocalRing.residue R).map_iterateFrobenius p x n

end Frobenius

end IsLocalRing

end
