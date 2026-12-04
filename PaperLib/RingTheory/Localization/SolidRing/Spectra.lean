module

public import PaperLib.RingTheory.Localization.PrimeInt
public import PaperLib.RingTheory.Localization.SolidRing.Classification
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Ideal.NatInt

/-!
# Prime Spectra, Zariski Topologies, and Stalks of Canonical Solid Rings

This module determines the prime spectrum `PrimeSpectrum R`, the Zariski open sets, and the local
ring stalks `Localization.AtPrime x.asIdeal` for the canonical normal-form families of solid
commutative rings:

- **Type (1)**: discrete finite spectra of `ZMod n` (`1 ≤ n`) with primary stalks
  `ZMod (p ^ n.factorization p)`.
- **Type (2)**: cofinite Zariski spectra of `PaperLib.Ring.IntInvPrimes J` with generic stalk `ℚ`
  and closed stalks `ℤ_{(p)}` (`p ∉ J`).
- **Type (3)**: coproduct spectra of `PaperLib.Ring.IntInvPrimes J × ZMod n`.
- **Type (4)**: finite-subset colimit spectra of `PaperLib.Ring.SolidColimit J K e` combining
  generic and non-inverted primes with clopen torsion singletons `primeOfMemK`.

Sequential towers `PaperLib.Ring.SolidTowerColimit` and the unified spectral theorems for arbitrary
`[PaperLib.Ring.IsSolid R]` reside in `PaperLib.RingTheory.Localization.SolidRing.UnifiedSpectra`.

## Main definitions

- `PaperLib.Ring.IsSolid.stalkEquiv`, `PaperLib.ZMod.ringHomOfNatCastEqZero`: solid
  stalk-isomorphism and torsion-reduction constructors.
- `PaperLib.ZMod.primeOfDvd`, `PaperLib.ZMod.primeSpectrumEquiv`,
  `PaperLib.ZMod.localizationAtPrimeOfDvdEquiv`: Type (1) spectrum and stalks.
- `PaperLib.Ring.IntInvPrimes.primeOfNotMem`, `PaperLib.Ring.IntInvPrimes.primeSpectrumEquiv`,
  `PaperLib.Ring.IntInvPrimes.localizationAtBotEquiv`,
  `PaperLib.Ring.IntInvPrimes.localizationAtPrimeOfNotMemEquiv`: Type (2) spectrum and stalks.
- `PaperLib.Ring.intInvPrimesProdZModHomeo`, `PaperLib.Ring.intInvPrimesProdZModEquiv`,
  `PaperLib.Ring.localizationAtPrimeFstEquiv`, `PaperLib.Ring.localizationAtPrimeSndEquiv`:
  Type (3) product homeomorphism and stalks.
- `PaperLib.Ring.SolidColimit.genericPrime`, `PaperLib.Ring.SolidColimit.primeOfNotMem`,
  `PaperLib.Ring.SolidColimit.primeOfMemK`, `PaperLib.Ring.SolidColimit.primeSpectrumEquiv`,
  `PaperLib.Ring.SolidColimit.localizationAtGenericPrimeEquiv`,
  `PaperLib.Ring.SolidColimit.localizationAtPrimeOfNotMemEquiv`,
  `PaperLib.Ring.SolidColimit.localizationAtPrimeOfMemKEquiv`: Type (4) colimit spectrum and
  stalks.

## Main results

- `PaperLib.ZMod.finite_primeSpectrum`, `PaperLib.ZMod.discreteTopology_primeSpectrum`: Type (1)
  finiteness and discreteness.
- `PaperLib.Ring.IntInvPrimes.isOpen_iff`,
  `PaperLib.Ring.isOpen_primeSpectrum_intInvPrimes_prod_zmod_iff`,
  `PaperLib.Ring.SolidColimit.isClopen_singleton_primeOfMemK`,
  `PaperLib.Ring.SolidColimit.isOpen_iff`: Zariski open set characterizations for Types (2)–(4).

## References

- A. K. Bousfield and D. M. Kan, *The core of a ring*, J. Pure Appl. Algebra **2** (1972), 73–81,
  DOI `10.1016/0022-4049(72)90023-0`.
- J. Benabent Guerrero, *All solid rings*, arXiv:2502.02484 (2025).
- M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*, New Mathematical Monographs,
  Cambridge University Press (2019), DOI `10.1017/9781316543870`.
-/

public section

open scoped nonZeroDivisors

universe u v

namespace PaperLib

/-! ### General stalk and finiteness helpers for solid commutative rings -/

/-- Canonical stalk equivalence for a prime ideal `P` of a solid commutative ring `R` into a solid
target `S` via maps in both directions. -/
noncomputable def Ring.IsSolid.stalkEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Ring.IsSolid R] [Ring.IsSolid S] (P : Ideal R) [P.IsPrime]
    (f : R →+* S) (hf : ∀ r : P.primeCompl, IsUnit (f r.1))
    (g : S →+* Localization.AtPrime P) :
    Localization.AtPrime P ≃+* S :=
  Ring.IsSolid.ringEquivOfRingHom (IsLocalization.lift (M := P.primeCompl) hf) g

/-- Definitional unfolding of `PaperLib.Ring.IsSolid.stalkEquiv`. -/
theorem Ring.IsSolid.stalkEquiv_def {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Ring.IsSolid R] [Ring.IsSolid S] (P : Ideal R) [P.IsPrime]
    (f : R →+* S) (hf : ∀ r : P.primeCompl, IsUnit (f r.1))
    (g : S →+* Localization.AtPrime P) :
    Ring.IsSolid.stalkEquiv P f hf g =
      Ring.IsSolid.ringEquivOfRingHom (IsLocalization.lift (M := P.primeCompl) hf) g := by rfl

/-- Canonical homomorphism `ZMod m →+* A` whenever `(m : A) = 0`. -/
noncomputable def ZMod.ringHomOfNatCastEqZero {A : Type u} [CommRing A] {m : ℕ}
    (hm : (m : A) = 0) : ZMod m →+* A :=
  (Ideal.Quotient.lift (Ideal.span {(m : ℤ)}) (Int.castRingHom A) fun z hz ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
    change (((m : ℤ) * b : ℤ) : A) = 0
    rw [Int.cast_mul, Int.cast_natCast, hm, zero_mul]).comp
    (Int.quotientSpanNatEquivZMod m).symm.toRingHom

/-- Definitional unfolding of `PaperLib.ZMod.ringHomOfNatCastEqZero`. -/
theorem ZMod.ringHomOfNatCastEqZero_def {A : Type u} [CommRing A] {m : ℕ} (hm : (m : A) = 0) :
    ZMod.ringHomOfNatCastEqZero hm =
      (Ideal.Quotient.lift (Ideal.span {(m : ℤ)}) (Int.castRingHom A) fun z hz ↦ by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
        change (((m : ℤ) * b : ℤ) : A) = 0
        rw [Int.cast_mul, Int.cast_natCast, hm, zero_mul]).comp
        (Int.quotientSpanNatEquivZMod m).symm.toRingHom := by rfl

private theorem eq_of_span_prime_int_eq {p q : Nat.Primes}
    (h : Ideal.span {((p : ℕ) : ℤ)} = Ideal.span {((q : ℕ) : ℤ)}) : p = q := by
  have hdvd : ((p : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) := by
    rw [← Ideal.mem_span_singleton, h]; exact Ideal.subset_span rfl
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (Int.ofNat_dvd.mp hdvd))

private theorem finite_primes_le (M : ℕ) : ({p : Nat.Primes | (p : ℕ) ≤ M}).Finite :=
  (Set.finite_Iic M).preimage Subtype.val_injective.injOn

private theorem mem_of_le_of_isOpen {R : Type u} [CommRing R] {U : Set (PrimeSpectrum R)}
    (hU : IsOpen U) {x y : PrimeSpectrum R} (hxy : x.asIdeal ≤ y.asIdeal) (hy : y ∈ U) :
    x ∈ U := by
  obtain ⟨_, ⟨z, rfl⟩, hyz, hzU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU y hy
  exact hzU fun hxz ↦ hyz (hxy hxz)

/-! ### Type (1): Prime spectrum and stalks of `ZMod n` (`1 ≤ n`) -/

namespace ZMod

/-- Prime ideal of `ZMod n` associated to a prime divisor `p ∣ n`, pulled back from `⊥` along
`ZMod.castHom hp (ZMod p)`. -/
def primeOfDvd {n : ℕ} {p : Nat.Primes} (hp : (p : ℕ) ∣ n) : PrimeSpectrum (ZMod n) :=
  PrimeSpectrum.comap (ZMod.castHom hp (ZMod (p : ℕ))) ⊥

@[simp]
theorem mem_primeOfDvd_iff {n : ℕ} {p : Nat.Primes} (hp : (p : ℕ) ∣ n) {x : ZMod n} :
    x ∈ (primeOfDvd hp).asIdeal ↔ ZMod.castHom hp (ZMod (p : ℕ)) x = 0 := by
  change ZMod.castHom hp (ZMod (p : ℕ)) x ∈ (⊥ : PrimeSpectrum (ZMod (p : ℕ))).asIdeal ↔ _
  rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]

/-- Every `ZMod.primeOfDvd hp` is a maximal ideal of `ZMod n`. -/
theorem isMaximal_primeOfDvd {n : ℕ} {p : Nat.Primes} (hp : (p : ℕ) ∣ n) :
    (primeOfDvd hp).asIdeal.IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ fun y ↦
    let ⟨a, ha⟩ := ZMod.intCast_surjective y
    ⟨a, ha ▸ map_intCast _ a⟩

/-- Underlying ideal of `ZMod.primeOfDvd hp` is `Ideal.span {((p : ℕ) : ZMod n)}`. -/
theorem asIdeal_primeOfDvd {n : ℕ} {p : Nat.Primes} (hp : (p : ℕ) ∣ n) :
    (primeOfDvd hp).asIdeal = Ideal.span {((p : ℕ) : ZMod n)} := by
  ext x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [mem_primeOfDvd_iff, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Ideal.mem_span_singleton]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · conv_lhs => rw [hb, Int.cast_mul, Int.cast_natCast]
  · obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    have h0 : ZMod.castHom hp (ZMod (p : ℕ)) (a : ZMod n) = 0 := by
      rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p : ℕ)).mp h0

/-- `ZMod.primeOfDvd` induces a bijection from `{p : Nat.Primes // (p : ℕ) ∣ n}` (`1 ≤ n`) onto
`PrimeSpectrum (ZMod n)`. -/
theorem bijective_primeOfDvd {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (fun p : {p : Nat.Primes // (p : ℕ) ∣ n} ↦ primeOfDvd p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    have hcomap : Ideal.comap (Int.castRingHom (ZMod n)) (primeOfDvd hp₁).asIdeal =
        Ideal.comap (Int.castRingHom (ZMod n)) (primeOfDvd hp₂).asIdeal :=
      congrArg (Ideal.comap (Int.castRingHom (ZMod n)) ∘ PrimeSpectrum.asIdeal) heq
    have hspan : ∀ {p : Nat.Primes} (hp : (p : ℕ) ∣ n),
        Ideal.comap (Int.castRingHom (ZMod n)) (primeOfDvd hp).asIdeal =
          Ideal.span {((p : ℕ) : ℤ)} := fun {p} hp ↦ by
      ext z
      rw [Ideal.mem_comap, mem_primeOfDvd_iff]
      change ZMod.castHom hp (ZMod (p : ℕ)) (z : ZMod n) = 0 ↔ _
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]
    rw [hspan hp₁, hspan hp₂] at hcomap
    exact Subtype.ext (eq_of_span_prime_int_eq hcomap)
  · intro P
    let Q : Ideal ℤ := Ideal.comap (Int.castRingHom (ZMod n)) P.asIdeal
    have hQ_prime : Q.IsPrime := P.isPrime.comap _
    have hn_mem : (n : ℤ) ∈ Q := by
      rw [Ideal.mem_comap]
      change ((n : ℤ) : ZMod n) ∈ P.asIdeal
      rw [Int.cast_natCast, ZMod.natCast_self]
      exact P.asIdeal.zero_mem
    have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at hn_mem; omega
    rcases (Ideal.isPrime_int_iff.mp hQ_prime).resolve_left hQ_ne_bot with ⟨p, hp, hQ_eq⟩
    have hpn : p ∣ n := Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hQ_eq ▸ hn_mem))
    refine ⟨⟨⟨p, hp⟩, hpn⟩, PrimeSpectrum.ext ?_⟩
    apply Ideal.comap_injective_of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
    change Ideal.comap _ _ = Q
    rw [hQ_eq]
    ext z
    rw [Ideal.mem_comap, mem_primeOfDvd_iff (p := ⟨p, hp⟩)]
    change ZMod.castHom hpn (ZMod p) (z : ZMod n) = 0 ↔ _
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]

/-- Canonical bijection between `PrimeSpectrum (ZMod n)` (`1 ≤ n`) and prime divisors of `n`. -/
noncomputable def primeSpectrumEquiv {n : ℕ} (hn : 1 ≤ n) :
    PrimeSpectrum (ZMod n) ≃ {p : Nat.Primes // (p : ℕ) ∣ n} :=
  (Equiv.ofBijective (fun p : {p : Nat.Primes // (p : ℕ) ∣ n} ↦ primeOfDvd p.2)
    (bijective_primeOfDvd hn)).symm

@[simp]
theorem primeSpectrumEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : {p : Nat.Primes // (p : ℕ) ∣ n}) :
    (primeSpectrumEquiv hn).symm p = primeOfDvd p.2 := by rfl

/-- For `1 ≤ n`, `PrimeSpectrum (ZMod n)` is finite. -/
theorem finite_primeSpectrum {n : ℕ} (hn : 1 ≤ n) : Finite (PrimeSpectrum (ZMod n)) := by
  have hfin : Finite {p : Nat.Primes // (p : ℕ) ∣ n} := by
    refine Finite.of_injective
      (fun p : {p : Nat.Primes // (p : ℕ) ∣ n} ↦
        (⟨(p.1 : ℕ), Nat.lt_succ_of_le (Nat.le_of_dvd hn p.2)⟩ : Fin (n + 1))) ?_
    intro p₁ p₂ h
    exact Subtype.ext (Subtype.ext (Fin.mk.inj h))
  exact Finite.of_equiv _ (primeSpectrumEquiv hn).symm

/-- For `1 ≤ n`, `PrimeSpectrum (ZMod n)` has the discrete topology. -/
theorem discreteTopology_primeSpectrum {n : ℕ} (hn : 1 ≤ n) :
    DiscreteTopology (PrimeSpectrum (ZMod n)) := by
  have _ : Finite (PrimeSpectrum (ZMod n)) := finite_primeSpectrum hn
  refine DiscreteTopology.of_finite_of_isClosed_singleton fun x ↦ ?_
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal, ← (primeSpectrumEquiv hn).symm_apply_apply x]
  exact isMaximal_primeOfDvd _

/-- Stalk of `ZMod n` (`1 ≤ n`) at the prime corresponding to `p ∣ n` is ring-isomorphic to
`ZMod (p ^ n.factorization p)`. -/
noncomputable def localizationAtPrimeOfDvdEquiv {n : ℕ} (hn : 1 ≤ n)
    (p : {p : Nat.Primes // (p : ℕ) ∣ n}) :
    Localization.AtPrime (primeOfDvd p.2).asIdeal ≃+* ZMod ((p.1 : ℕ) ^ n.factorization p.1) := by
  have hn0 : n ≠ 0 := by omega
  let k : ℕ := n.factorization (p.1 : ℕ)
  let P := (primeOfDvd p.2).asIdeal
  let f : ZMod n →+* ZMod ((p.1 : ℕ) ^ k) :=
    ZMod.castHom (Nat.ordProj_dvd n (p.1 : ℕ)) (ZMod ((p.1 : ℕ) ^ k))
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective r
    have hndvd_int : ¬ (((p.1 : ℕ) : ℤ) ∣ a) := fun hd ↦ hr <| by
      change (a : ZMod n) ∈ (primeOfDvd p.2).asIdeal
      rw [mem_primeOfDvd_iff, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd
    have hndvd : ¬ ((p.1 : ℕ) ∣ a.natAbs) := fun hd ↦
      hndvd_int (Int.ofNat_dvd_left.mpr hd)
    have hunit_abs : IsUnit ((a.natAbs : ZMod ((p.1 : ℕ) ^ k))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr
        ((p.1.prop.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
    change IsUnit (f (a : ZMod n))
    rw [map_intCast]
    rcases Int.natAbs_eq a with h | h
    · have ha_eq : (a : ZMod ((p.1 : ℕ) ^ k)) = (a.natAbs : ZMod ((p.1 : ℕ) ^ k)) := by
        conv_lhs => rw [h, Int.cast_natCast]
      rwa [ha_eq]
    · have ha_eq : (a : ZMod ((p.1 : ℕ) ^ k)) = -(a.natAbs : ZMod ((p.1 : ℕ) ^ k)) := by
        conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [ha_eq]; exact hunit_abs.neg
  have hpk_zero : (((p.1 : ℕ) ^ k : ℕ) : Localization.AtPrime P) = 0 := by
    let u : ℕ := ordCompl[(p.1 : ℕ)] n
    have hu_mem : (u : ZMod n) ∈ P.primeCompl := by
      change (u : ZMod n) ∉ (primeOfDvd p.2).asIdeal
      rw [mem_primeOfDvd_iff, map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_ordCompl p.1.prop hn0
    obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization.AtPrime P) ⟨(u : ZMod n), hu_mem⟩
    apply (Units.mul_left_inj v).mp
    rw [zero_mul, hv, ← map_natCast (algebraMap (ZMod n) (Localization.AtPrime P)), ← map_mul,
      ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self n (p.1 : ℕ), ZMod.natCast_self, map_zero]
  exact Ring.IsSolid.stalkEquiv P f hf (ZMod.ringHomOfNatCastEqZero hpk_zero)

end ZMod

/-! ### Type (2): Prime spectrum, Zariski topology, and stalks of `Ring.IntInvPrimes J` -/

namespace Ring.IntInvPrimes

/-- Surjective reduction `IntInvPrimes J →+* ZMod p` at a prime `p ∉ J`. -/
noncomputable def toZModPrime {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    IntInvPrimes J →+* ZMod (p : ℕ) :=
  (ZMod.ringEquivCongr (pow_one (p : ℕ))).toRingHom.comp (intInvPrimesToZMod hp 1)

/-- `IntInvPrimes.toZModPrime hp` is surjective. -/
theorem toZModPrime_surjective {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    Function.Surjective (toZModPrime hp) :=
  (ZMod.ringEquivCongr (pow_one (p : ℕ))).surjective.comp (intInvPrimesToZMod_surjective hp 1)

/-- Kernel of `IntInvPrimes.toZModPrime hp` is generated by `((p : ℕ) : IntInvPrimes J)`. -/
theorem ker_toZModPrime {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    RingHom.ker (toZModPrime hp) = Ideal.span {((p : ℕ) : IntInvPrimes J)} := by
  ext x
  rw [RingHom.mem_ker]
  change ZMod.ringEquivCongr (pow_one (p : ℕ)) (intInvPrimesToZMod hp 1 x) = 0 ↔ _
  rw [← map_zero (ZMod.ringEquivCongr (pow_one (p : ℕ))),
    (ZMod.ringEquivCongr (pow_one (p : ℕ))).injective.eq_iff, ← RingHom.mem_ker,
    ker_intInvPrimesToZMod hp 1, pow_one]

/-- Nonzero prime ideal `((p : ℕ))` of `Ring.IntInvPrimes J` for a prime `p ∉ J`. -/
noncomputable def primeOfNotMem {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    PrimeSpectrum (IntInvPrimes J) :=
  PrimeSpectrum.comap (toZModPrime hp) ⊥

/-- Underlying ideal of `IntInvPrimes.primeOfNotMem hp` is
`Ideal.span {((p : ℕ) : IntInvPrimes J)}`. -/
theorem asIdeal_primeOfNotMem {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    (primeOfNotMem hp).asIdeal = Ideal.span {((p : ℕ) : IntInvPrimes J)} := by
  change Ideal.comap (toZModPrime hp) (⊥ : PrimeSpectrum (ZMod (p : ℕ))).asIdeal = _
  rw [PrimeSpectrum.asIdeal_bot]
  exact ker_toZModPrime hp

/-- Every `IntInvPrimes.primeOfNotMem hp` is a maximal ideal of `IntInvPrimes J`. -/
theorem isMaximal_primeOfNotMem {J : Set Nat.Primes} {p : Nat.Primes} (hp : p ∉ J) :
    (primeOfNotMem hp).asIdeal.IsMaximal := by
  change (Ideal.comap (toZModPrime hp) (⊥ : PrimeSpectrum (ZMod (p : ℕ))).asIdeal).IsMaximal
  rw [PrimeSpectrum.asIdeal_bot]
  exact Ideal.comap_isMaximal_of_surjective _ (toZModPrime_surjective hp)

/-- Indexing map enumerating the prime ideals of `IntInvPrimes J`. -/
noncomputable def primeSpectrumFun (J : Set Nat.Primes) :
    Option {p : Nat.Primes // p ∉ J} → PrimeSpectrum (IntInvPrimes J)
  | none => ⊥
  | some p => primeOfNotMem p.2

/-- `IntInvPrimes.primeSpectrumFun J` is bijective. -/
theorem bijective_primeSpectrumFun (J : Set Nat.Primes) :
    Function.Bijective (primeSpectrumFun J) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨p₁, hp₁⟩) (_ | ⟨p₂, hp₂⟩) h <;> dsimp only [primeSpectrumFun] at h
    · rfl
    · exfalso
      have hmem : ((p₂ : ℕ) : IntInvPrimes J) ∈ (primeOfNotMem hp₂).asIdeal := by
        rw [asIdeal_primeOfNotMem]; exact Ideal.subset_span rfl
      rw [← h, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
      exact p₂.prop.ne_zero hmem
    · exfalso
      have hmem : ((p₁ : ℕ) : IntInvPrimes J) ∈ (primeOfNotMem hp₁).asIdeal := by
        rw [asIdeal_primeOfNotMem]; exact Ideal.subset_span rfl
      rw [h, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
      exact p₁.prop.ne_zero hmem
    · have hp12 : ((p₁ : ℕ) : IntInvPrimes J) ∈ (primeOfNotMem hp₂).asIdeal := by
        rw [← h, asIdeal_primeOfNotMem]; exact Ideal.subset_span rfl
      rw [asIdeal_primeOfNotMem, ← ker_toZModPrime hp₂, RingHom.mem_ker, map_natCast,
        ZMod.natCast_eq_zero_iff] at hp12
      exact congrArg some (Subtype.ext (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq p₂.prop p₁.prop).mp hp12).symm))
  · intro P
    let Q : Ideal ℤ := Ideal.comap (algebraMap ℤ (IntInvPrimes J)) P.asIdeal
    have hQ_prime : Q.IsPrime := P.isPrime.comap _
    have hmap : Ideal.map (algebraMap ℤ (IntInvPrimes J)) Q = P.asIdeal := by
      refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J) x
      dsimp only at hs
      have haQ : a ∈ Q := Ideal.mem_comap.mpr (hs ▸ P.asIdeal.mul_mem_right _ hx)
      obtain ⟨u, hu⟩ := IsLocalization.map_units (IntInvPrimes J) s
      have hx_eq : x = (u⁻¹ : (IntInvPrimes J)ˣ) * algebraMap ℤ (IntInvPrimes J) a :=
        (Units.mul_left_inj u).mp (by rw [mul_right_comm, Units.inv_mul, one_mul, hu, hs])
      rw [hx_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ haQ)
    rcases Ideal.isPrime_int_iff.mp hQ_prime with hQ_bot | ⟨p, hp, hQ_eq⟩
    · refine ⟨none, PrimeSpectrum.ext ?_⟩
      dsimp only [primeSpectrumFun]
      rw [PrimeSpectrum.asIdeal_bot, ← hmap, hQ_bot, Ideal.map_bot]
    · let q : Nat.Primes := ⟨p, hp⟩
      have hq_not : q ∉ J := fun hqJ ↦ P.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem P.asIdeal
        (by
          have hmemP : algebraMap ℤ (IntInvPrimes J) ((q : ℕ) : ℤ) ∈ P.asIdeal := by
            change ((q : ℕ) : ℤ) ∈ Q; rw [hQ_eq]; exact Ideal.subset_span rfl
          simpa only [eq_intCast, Int.cast_natCast] using hmemP)
        (isUnit_prime_iff.mpr hqJ)
      refine ⟨some ⟨q, hq_not⟩, PrimeSpectrum.ext ?_⟩
      dsimp only [primeSpectrumFun]
      rw [asIdeal_primeOfNotMem hq_not, ← hmap, hQ_eq, Ideal.map_span, Set.image_singleton,
        eq_intCast, Int.cast_natCast]

/-- Canonical bijection between `PrimeSpectrum (IntInvPrimes J)` and
`Option {p : Nat.Primes // p ∉ J}` (`none` = generic point `⊥`, `some p` = `primeOfNotMem`). -/
noncomputable def primeSpectrumEquiv (J : Set Nat.Primes) :
    PrimeSpectrum (IntInvPrimes J) ≃ Option {p : Nat.Primes // p ∉ J} :=
  (Equiv.ofBijective (primeSpectrumFun J) (bijective_primeSpectrumFun J)).symm

@[simp]
theorem primeSpectrumEquiv_symm_none (J : Set Nat.Primes) :
    (primeSpectrumEquiv J).symm none = ⊥ := by rfl

@[simp]
theorem primeSpectrumEquiv_symm_some {J : Set Nat.Primes} (p : {p : Nat.Primes // p ∉ J}) :
    (primeSpectrumEquiv J).symm (some p) = primeOfNotMem p.2 := by rfl

/-- Exact Zariski open-set characterization for `PrimeSpectrum (IntInvPrimes J)`: a subset `U` is
open if and only if `U = ∅` or `⊥ ∈ U` and `Uᶜ` is finite. -/
theorem isOpen_iff (J : Set Nat.Primes) (U : Set (PrimeSpectrum (IntInvPrimes J))) :
    IsOpen U ↔ U = ∅ ∨ ((⊥ : PrimeSpectrum (IntInvPrimes J)) ∈ U ∧ Uᶜ.Finite) := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases hU_emp : U = ∅
    · exact Or.inl hU_emp
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hU_emp
      have hbot : (⊥ : PrimeSpectrum (IntInvPrimes J)) ∈ U :=
        mem_of_le_of_isOpen hU bot_le hy
      refine Or.inr ⟨hbot, ?_⟩
      obtain ⟨_, ⟨z, rfl⟩, hbot_z, hzU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU ⊥ hbot
      have hz0 : z ≠ 0 := by
        change z ∉ (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal at hbot_z
        rwa [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hbot_z
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J) z
      dsimp only at hs
      have ha0 : a ≠ 0 := fun ha ↦ hz0 (IsLocalization.eq_zero_of_fst_eq_zero hs ha)
      have hsub : Uᶜ ⊆ PrimeSpectrum.zeroLocus ({z} : Set (IntInvPrimes J)) := by
        intro P hP y hy
        rw [Set.mem_singleton_iff.mp hy]
        by_contra hnot
        exact hP (hzU hnot)
      refine Set.Finite.subset ?_ hsub
      let Sfin : Set {p : Nat.Primes // p ∉ J} :=
        {p : {p : Nat.Primes // p ∉ J} | (p.1 : ℕ) ≤ a.natAbs}
      have hSfin : Sfin.Finite :=
        (finite_primes_le a.natAbs).preimage (Subtype.val_injective.injOn)
      refine (hSfin.image (fun p ↦ primeOfNotMem p.2)).subset fun x hx ↦ ?_
      have hzx : z ∈ x.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp hx (Set.mem_singleton z)
      rcases hxeq : primeSpectrumEquiv J x with _ | p
      · exfalso
        have hxbot : x = ⊥ := by
          rw [← (primeSpectrumEquiv J).symm_apply_apply x, hxeq]; rfl
        rw [hxbot, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hzx
        exact hz0 hzx
      · have hx_p : x = primeOfNotMem p.2 := by
          rw [← (primeSpectrumEquiv J).symm_apply_apply x, hxeq]; rfl
        refine ⟨p, ?_, hx_p.symm⟩
        have ha_mem : (a : IntInvPrimes J) ∈ (primeOfNotMem p.2).asIdeal := by
          have hsa : z * algebraMap ℤ _ s.1 = (a : IntInvPrimes J) := by
            simpa only [eq_intCast] using hs
          rw [← hsa, ← hx_p]
          exact x.asIdeal.mul_mem_right _ hzx
        rw [asIdeal_primeOfNotMem p.2, ← ker_toZModPrime p.2, RingHom.mem_ker, map_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at ha_mem
        have hdvd : (p.1 : ℕ) ∣ a.natAbs := Int.ofNat_dvd_left.mp ha_mem
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd
  · rintro (rfl | ⟨hbot, hfin⟩)
    · exact isOpen_empty
    · rw [← isClosed_compl_iff]
      have hmax : ∀ x ∈ Uᶜ, IsClosed ({x} : Set (PrimeSpectrum (IntInvPrimes J))) := by
        intro x hx
        rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
        rcases hxeq : primeSpectrumEquiv J x with _ | p
        · exfalso
          have hxbot : x = ⊥ := by
            rw [← (primeSpectrumEquiv J).symm_apply_apply x, hxeq]; rfl
          exact hx (hxbot ▸ hbot)
        · have hx_p : x = primeOfNotMem p.2 := by
            rw [← (primeSpectrumEquiv J).symm_apply_apply x, hxeq]; rfl
          rw [hx_p]
          exact isMaximal_primeOfNotMem p.2
      have hbU : Uᶜ = ⋃ x ∈ Uᶜ, ({x} : Set (PrimeSpectrum (IntInvPrimes J))) := by
        ext y; simp
      rw [hbU]
      exact hfin.isClosed_biUnion hmax

/-- Stalk of `Ring.IntInvPrimes J` at the generic point `⊥` is ring-isomorphic to `ℚ`. -/
noncomputable def localizationAtBotEquiv (J : Set Nat.Primes) :
    Localization.AtPrime (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal ≃+* ℚ := by
  let P := (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal
  let f : IntInvPrimes J →+* ℚ :=
    (Subring.subtype (ratInvPrimesSubring J)).comp (intInvPrimesEquivSubringRat J).toRingHom
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := by
    rintro ⟨r, hr⟩
    change r ∉ (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal at hr
    have hr0 : r ≠ 0 := by rwa [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hr
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hr0 ((intInvPrimesEquivSubringRat J).injective (Subtype.ext h0 |>.trans (map_zero _).symm))
  have hg_unit : ∀ z : ℤ⁰, IsUnit (Int.castRingHom (Localization.AtPrime P) z.1) := by
    rintro ⟨z, hz⟩
    have hz_compl : (z : IntInvPrimes J) ∈ P.primeCompl := by
      change (z : IntInvPrimes J) ∉ (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal
      rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot, Int.cast_eq_zero]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hz
    have hcomp : (algebraMap (IntInvPrimes J) (Localization.AtPrime P)).comp
        (Int.castRingHom (IntInvPrimes J)) = Int.castRingHom (Localization.AtPrime P) :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units (Localization.AtPrime P) ⟨(z : IntInvPrimes J), hz_compl⟩
  exact Ring.IsSolid.stalkEquiv P f hf (IsLocalization.lift (M := ℤ⁰) hg_unit)

/-- Stalk of `Ring.IntInvPrimes J` at `primeOfNotMem hp` (`p ∉ J`) is ring-isomorphic to
`Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})`. -/
noncomputable def localizationAtPrimeOfNotMemEquiv {J : Set Nat.Primes} {p : Nat.Primes}
    (hp : p ∉ J) :
    Localization.AtPrime (primeOfNotMem hp).asIdeal ≃+*
      Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) := by
  let P := (primeOfNotMem hp).asIdeal
  let Zp := Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})
  have hf_sub : ∀ m : primeSubmonoid J, IsUnit (Int.castRingHom Zp m.1) := by
    rintro ⟨m, hm⟩
    obtain ⟨_, hmdiv⟩ := mem_primeSubmonoid_iff.mp hm
    have hndvd : ¬ (((p : ℕ) : ℤ) ∣ m) := fun hd ↦ hp (hmdiv p (Int.ofNat_dvd_left.mp hd))
    have hm_compl : m ∈ (Ideal.span {((p : ℕ) : ℤ)}).primeCompl := by
      change m ∉ Ideal.span {((p : ℕ) : ℤ)}; rwa [Ideal.mem_span_singleton]
    have hcomp : Int.castRingHom Zp = algebraMap ℤ Zp := RingHom.ext_int _ _
    rw [hcomp]; exact IsLocalization.map_units Zp ⟨m, hm_compl⟩
  let f : IntInvPrimes J →+* Zp := IsLocalization.lift (M := primeSubmonoid J) hf_sub
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J) r
    dsimp only at hs
    have ha_not : ¬ (((p : ℕ) : ℤ) ∣ a) := fun hd ↦ hr <| by
      change r ∈ (primeOfNotMem hp).asIdeal
      rw [asIdeal_primeOfNotMem hp, ← ker_toZModPrime hp, RingHom.mem_ker]
      obtain ⟨u, hu⟩ := IsLocalization.map_units (IntInvPrimes J) s
      have hmap_ru := congrArg (toZModPrime hp)
        (show r * u = (a : IntInvPrimes J) by simpa [hu] using hs)
      rw [map_mul, mul_comm, map_intCast,
        (ZMod.intCast_zmod_eq_zero_iff_dvd a (p : ℕ)).mpr hd] at hmap_ru
      exact (Units.mul_right_eq_zero (u.map (toZModPrime hp).toMonoidHom)).mp hmap_ru
    have ha_compl : a ∈ (Ideal.span {((p : ℕ) : ℤ)}).primeCompl := by
      change a ∉ Ideal.span {((p : ℕ) : ℤ)}
      rwa [Ideal.mem_span_singleton]
    have hua : IsUnit (algebraMap ℤ Zp a) := IsLocalization.map_units Zp ⟨a, ha_compl⟩
    have hmul : f r * f (algebraMap ℤ (IntInvPrimes J) s.1) = algebraMap ℤ Zp a := by
      rw [← map_mul, hs, eq_intCast (algebraMap ℤ (IntInvPrimes J)) a,
        eq_intCast (algebraMap ℤ Zp) a, map_intCast]
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hua)
  have hg_unit : ∀ z : (Ideal.span {((p : ℕ) : ℤ)}).primeCompl,
      IsUnit (Int.castRingHom (Localization.AtPrime P) z.1) := by
    rintro ⟨z, hz⟩
    have hndvd : ¬ (((p : ℕ) : ℤ) ∣ z) := by
      change z ∉ Ideal.span {((p : ℕ) : ℤ)} at hz
      rwa [Ideal.mem_span_singleton] at hz
    have hz_compl : (z : IntInvPrimes J) ∈ P.primeCompl := by
      change (z : IntInvPrimes J) ∉ (primeOfNotMem hp).asIdeal
      rw [asIdeal_primeOfNotMem hp, ← ker_toZModPrime hp, RingHom.mem_ker, map_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hndvd
    have hcomp : (algebraMap (IntInvPrimes J) (Localization.AtPrime P)).comp
        (Int.castRingHom (IntInvPrimes J)) = Int.castRingHom (Localization.AtPrime P) :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units (Localization.AtPrime P) ⟨(z : IntInvPrimes J), hz_compl⟩
  exact Ring.IsSolid.stalkEquiv P f hf
    (IsLocalization.lift (M := (Ideal.span {((p : ℕ) : ℤ)}).primeCompl) hg_unit)

end Ring.IntInvPrimes

/-! ### Type (3): Prime spectrum, Zariski topology, and stalks of `IntInvPrimes J × ZMod n` -/

namespace Ring

/-- Homeomorphism identifying `PrimeSpectrum (IntInvPrimes J × ZMod n)` with the topological
coproduct `PrimeSpectrum (IntInvPrimes J) ⊕ PrimeSpectrum (ZMod n)`. -/
noncomputable def intInvPrimesProdZModHomeo (J : Set Nat.Primes) (n : ℕ) :
    PrimeSpectrum (IntInvPrimes J × ZMod n) ≃ₜ
      PrimeSpectrum (IntInvPrimes J) ⊕ PrimeSpectrum (ZMod n) :=
  PrimeSpectrum.primeSpectrumProdHomeo

/-- Bijection describing the points of `PrimeSpectrum (IntInvPrimes J × ZMod n)` (`1 ≤ n`). -/
noncomputable def intInvPrimesProdZModEquiv (J : Set Nat.Primes) {n : ℕ} (hn : 1 ≤ n) :
    PrimeSpectrum (IntInvPrimes J × ZMod n) ≃
      Option {p : Nat.Primes // p ∉ J} ⊕ {q : Nat.Primes // (q : ℕ) ∣ n} :=
  (intInvPrimesProdZModHomeo J n).toEquiv.trans
    (Equiv.sumCongr (IntInvPrimes.primeSpectrumEquiv J) (ZMod.primeSpectrumEquiv hn))

/-- Disjointness of the two prime-index families in Type (3) solid rings when all prime divisors of
`n` belong to `J`. -/
theorem intInvPrimesProdZMod_primes_disjoint {J : Set Nat.Primes} {n : ℕ}
    (hJ : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ J)
    {p q : Nat.Primes} (hp : p ∉ J) (hq : (q : ℕ) ∣ n) : p ≠ q :=
  fun heq ↦ hp (heq ▸ hJ q hq)

/-- Open-set characterization for `PrimeSpectrum (IntInvPrimes J × ZMod n)` (`1 ≤ n`): letting `g₀`
be the generic point pulled back from `IntInvPrimes J`, `U` is open iff either `g₀ ∈ U` and `Uᶜ` is
finite, or `g₀ ∉ U` and `U` lies entirely in the `ZMod n` component. -/
theorem isOpen_primeSpectrum_intInvPrimes_prod_zmod_iff (J : Set Nat.Primes) {n : ℕ} (hn : 1 ≤ n)
    (U : Set (PrimeSpectrum (IntInvPrimes J × ZMod n))) :
    IsOpen U ↔
      (PrimeSpectrum.comap (RingHom.fst (IntInvPrimes J) (ZMod n)) ⊥ ∈ U ∧ Uᶜ.Finite) ∨
        (PrimeSpectrum.comap (RingHom.fst (IntInvPrimes J) (ZMod n)) ⊥ ∉ U ∧
          U ⊆ Set.range (PrimeSpectrum.comap (RingHom.snd (IntInvPrimes J) (ZMod n)))) := by
  let h := intInvPrimesProdZModHomeo J n
  have _ : Finite (PrimeSpectrum (ZMod n)) := ZMod.finite_primeSpectrum hn
  have _ : DiscreteTopology (PrimeSpectrum (ZMod n)) := ZMod.discreteTopology_primeSpectrum hn
  have hg₀ : h.symm (Sum.inl ⊥) =
      PrimeSpectrum.comap (RingHom.fst (IntInvPrimes J) (ZMod n)) ⊥ := by
    simp [h, intInvPrimesProdZModHomeo, PrimeSpectrum.primeSpectrumProdHomeo,
      PrimeSpectrum.primeSpectrumProd_symm_inl]
  have hinr : ∀ y, h.symm (Sum.inr y) = PrimeSpectrum.comap (RingHom.snd _ _) y := fun y ↦ by
    simp [h, intInvPrimesProdZModHomeo, PrimeSpectrum.primeSpectrumProdHomeo,
      PrimeSpectrum.primeSpectrumProd_symm_inr]
  have hopen_sum : IsOpen U ↔ IsOpen ((h.symm ∘ Sum.inl) ⁻¹' U) := by
    have h1 : IsOpen U ↔ IsOpen (h.symm ⁻¹' U) :=
      ⟨fun hU ↦ hU.preimage h.symm.continuous,
        fun hU ↦ by convert hU.preimage h.continuous; ext z; simp⟩
    rw [h1, isOpen_sum_iff]; exact and_iff_left (isOpen_discrete _)
  rw [hopen_sum, IntInvPrimes.isOpen_iff]
  by_cases hg : PrimeSpectrum.comap (RingHom.fst (IntInvPrimes J) (ZMod n)) ⊥ ∈ U
  · have hbot_in : (⊥ : PrimeSpectrum (IntInvPrimes J)) ∈ (h.symm ∘ Sum.inl) ⁻¹' U := by
      simp [Function.comp_apply, hg₀, hg]
    have hne : (h.symm ∘ Sum.inl) ⁻¹' U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨⊥, hbot_in⟩
    simp only [hne, hbot_in, hg, not_true_eq_false, false_and, or_false, false_or, true_and]
    refine ⟨fun hfin ↦ ((hfin.image (h.symm ∘ Sum.inl)).union
      (Set.finite_range (h.symm ∘ Sum.inr))).subset fun z hz ↦ ?_,
      fun hfin ↦ hfin.preimage ((h.symm.injective).comp Sum.inl_injective).injOn⟩
    rcases h_eq : h z with x | y
    · refine Or.inl ⟨x, fun hxU ↦ hz ?_, by rw [Function.comp_apply, ← h_eq, h.symm_apply_apply]⟩
      have : h.symm (Sum.inl x) = z := by rw [← h_eq, h.symm_apply_apply]
      exact this ▸ hxU
    · exact Or.inr ⟨y, by rw [Function.comp_apply, ← h_eq, h.symm_apply_apply]⟩
  · have hbot_out : (⊥ : PrimeSpectrum (IntInvPrimes J)) ∉ (h.symm ∘ Sum.inl) ⁻¹' U := by
      simp [Function.comp_apply, hg₀, hg]
    simp only [hbot_out, hg, false_and, or_false, false_or, not_false_eq_true, true_and]
    rw [Set.eq_empty_iff_forall_notMem]
    refine ⟨fun hemp z hz ↦ ?_, fun hsub x hx ↦ ?_⟩
    · rcases h_eq : h z with x | y
      · exact False.elim (hemp x (by
          change h.symm (Sum.inl x) ∈ U; rw [← h_eq, h.symm_apply_apply]; exact hz))
      · exact ⟨y, by rw [← hinr y, ← h_eq, h.symm_apply_apply]⟩
    · obtain ⟨y, hy⟩ := hsub hx
      rw [← hinr y] at hy
      exact Sum.inl_ne_inr (h.symm.injective hy.symm)

/-- Stalk of a solid product `R₁ × R₂` (assuming `IsSolid (R₁ × R₂)`) at a left prime
`comap fst P` is ring-isomorphic to `Localization.AtPrime P.asIdeal`. -/
noncomputable def localizationAtPrimeFstEquiv {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [CommRing R₂] [IsSolid R₁] [IsSolid (R₁ × R₂)] (P : PrimeSpectrum R₁) :
    Localization.AtPrime (PrimeSpectrum.comap (RingHom.fst R₁ R₂) P).asIdeal ≃+*
      Localization.AtPrime P.asIdeal := by
  let Q := (PrimeSpectrum.comap (RingHom.fst R₁ R₂) P).asIdeal
  let f : R₁ × R₂ →+* Localization.AtPrime P.asIdeal :=
    (algebraMap R₁ (Localization.AtPrime P.asIdeal)).comp (RingHom.fst R₁ R₂)
  have hf : ∀ r : Q.primeCompl, IsUnit (f r.1) := fun r ↦
    IsLocalization.map_units (Localization.AtPrime P.asIdeal)
      (⟨r.1.1, r.2⟩ : P.asIdeal.primeCompl)
  have he1_one : algebraMap (R₁ × R₂) (Localization.AtPrime Q) (1, 0) = 1 := by
    have he1_mem : ((1 : R₁), (0 : R₂)) ∈ Q.primeCompl := P.isPrime.one_notMem
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime Q) ⟨(1, 0), he1_mem⟩
    apply (Units.mul_left_inj u).mp
    rw [one_mul, hu, ← map_mul]
    congr 1; ext <;> simp
  let inlHom : R₁ →+* Localization.AtPrime Q :=
    { toFun r₁ := algebraMap (R₁ × R₂) (Localization.AtPrime Q) (r₁, 0)
      map_one' := he1_one
      map_mul' a b := by rw [← map_mul]; congr 1; exact Prod.ext rfl (mul_zero 0).symm
      map_zero' := by change algebraMap _ _ 0 = 0; exact map_zero _
      map_add' a b := by rw [← map_add]; congr 1; exact Prod.ext rfl (add_zero 0).symm }
  have hg_unit : ∀ s : P.asIdeal.primeCompl, IsUnit (inlHom s.1) := by
    rintro ⟨s, hs⟩
    have hsQ : (s, (1 : R₂)) ∈ Q.primeCompl := hs
    obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization.AtPrime Q) ⟨(s, 1), hsQ⟩
    have heq : inlHom s = v := by
      calc algebraMap (R₁ × R₂) (Localization.AtPrime Q) (s, 0)
          = algebraMap (R₁ × R₂) (Localization.AtPrime Q) ((s, 1) * (1, 0)) := by
            congr 1; ext <;> simp
        _ = v := by rw [map_mul, he1_one, mul_one, ← hv]
    rw [heq]; exact v.isUnit
  have _ : IsSolid (Localization.AtPrime P.asIdeal) := IsSolid.instLocalization P.asIdeal.primeCompl
  exact IsSolid.stalkEquiv Q f hf (IsLocalization.lift (M := P.asIdeal.primeCompl) hg_unit)

/-- Stalk of a solid product `R₁ × R₂` (assuming `IsSolid (R₁ × R₂)`) at a right prime
`comap snd P` is ring-isomorphic to `Localization.AtPrime P.asIdeal`. -/
noncomputable def localizationAtPrimeSndEquiv {R₁ : Type u} {R₂ : Type v}
    [CommRing R₁] [CommRing R₂] [IsSolid R₂] [IsSolid (R₁ × R₂)] (P : PrimeSpectrum R₂) :
    Localization.AtPrime (PrimeSpectrum.comap (RingHom.snd R₁ R₂) P).asIdeal ≃+*
      Localization.AtPrime P.asIdeal := by
  have _ : IsSolid (R₂ × R₁) := IsSolid.of_ringEquiv (RingEquiv.prodComm (R := R₁) (S := R₂))
  let eSwap : R₁ × R₂ ≃+* R₂ × R₁ := RingEquiv.prodComm
  let Q₁ := (PrimeSpectrum.comap (RingHom.snd R₁ R₂) P).asIdeal
  let Q₂ := (PrimeSpectrum.comap (RingHom.fst R₂ R₁) P).asIdeal
  let f : R₁ × R₂ →+* Localization.AtPrime Q₂ :=
    (algebraMap (R₂ × R₁) (Localization.AtPrime Q₂)).comp eSwap.toRingHom
  have hf : ∀ r : Q₁.primeCompl, IsUnit (f r.1) := fun r ↦
    IsLocalization.map_units (Localization.AtPrime Q₂) (⟨eSwap r.1, r.2⟩ : Q₂.primeCompl)
  let g0 : R₂ × R₁ →+* Localization.AtPrime Q₁ :=
    (algebraMap (R₁ × R₂) (Localization.AtPrime Q₁)).comp eSwap.symm.toRingHom
  have hg0 : ∀ r : Q₂.primeCompl, IsUnit (g0 r.1) := fun r ↦
    IsLocalization.map_units (Localization.AtPrime Q₁) (⟨eSwap.symm r.1, r.2⟩ : Q₁.primeCompl)
  have _ : IsSolid (Localization.AtPrime Q₂) := IsSolid.instLocalization Q₂.primeCompl
  exact (IsSolid.stalkEquiv Q₁ f hf (IsLocalization.lift (M := Q₂.primeCompl) hg0)).trans
    (localizationAtPrimeFstEquiv P)

/-! ### Type (4): Prime spectrum, Zariski topology, and stalks of `SolidColimit` and `SolidTower` -/

namespace SolidColimit

/-- Generic prime ideal of `Ring.SolidColimit J K e` (`K ⊆ J`), pulled back from `⊥` along
`toIntInvPrimes hKJ e`. -/
noncomputable def genericPrime {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ) :
    PrimeSpectrum (SolidColimit J K e) :=
  PrimeSpectrum.comap (toIntInvPrimes hKJ e) ⊥

/-- Prime ideal of `Ring.SolidColimit J K e` (`K ⊆ J`) associated to a prime `p ∉ J`, pulled back
from `IntInvPrimes.primeOfNotMem hp` along `toIntInvPrimes hKJ e`. -/
noncomputable def primeOfNotMem {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∉ J) : PrimeSpectrum (SolidColimit J K e) :=
  PrimeSpectrum.comap (toIntInvPrimes hKJ e) (IntInvPrimes.primeOfNotMem hp)

/-- Torsion prime ideal of `Ring.SolidColimit J K e` associated to a prime `q ∈ K` (`0 < e q`),
pulled back from the unique prime of `ZMod (q ^ e q)` along `toZModAtMemK J K e q hq`. -/
noncomputable def primeOfMemK (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q : Nat.Primes} (hq : q ∈ K) (heq : 0 < e q) : PrimeSpectrum (SolidColimit J K e) :=
  PrimeSpectrum.comap (toZModAtMemK J K e q hq) (ZMod.primeOfDvd (dvd_pow_self (q : ℕ) heq.ne'))

/-- Every `primeOfNotMem hKJ e hp` is a maximal ideal of `SolidColimit J K e`. -/
theorem isMaximal_primeOfNotMem {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∉ J) : (primeOfNotMem hKJ e hp).asIdeal.IsMaximal := by
  have _ : (IntInvPrimes.primeOfNotMem hp).asIdeal.IsMaximal :=
    IntInvPrimes.isMaximal_primeOfNotMem hp
  exact Ideal.comap_isMaximal_of_surjective _ (toIntInvPrimes_surjective hKJ e)

/-- Every `primeOfMemK J K e hq heq` is a maximal ideal of `SolidColimit J K e`. -/
theorem isMaximal_primeOfMemK (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q : Nat.Primes} (hq : q ∈ K) (heq : 0 < e q) :
    (primeOfMemK J K e hq heq).asIdeal.IsMaximal := by
  have _ : (ZMod.primeOfDvd (dvd_pow_self (q : ℕ) heq.ne')).asIdeal.IsMaximal :=
    ZMod.isMaximal_primeOfDvd _
  exact Ideal.comap_isMaximal_of_surjective _ (toZModAtMemK_surjective J K e q hq)

/-- The basic open `D(idem J K e q hq)` is the singleton `{primeOfMemK J K e hq heq}`. -/
theorem basicOpen_idem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q : Nat.Primes} (hq : q ∈ K) (heq : 0 < e q) :
    (PrimeSpectrum.basicOpen (idem J K e q hq) : Set (PrimeSpectrum (SolidColimit J K e))) =
      {primeOfMemK J K e hq heq} := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Set.mem_singleton_iff]
  refine ⟨fun hnot ↦ ?_, fun hP ↦ ?_⟩
  · have hprod : idem J K e q hq * (1 - idem J K e q hq) ∈ P.asIdeal := by
      have hf : idem J K e q hq * idem J K e q hq = idem J K e q hq :=
        isIdempotentElem_idem J K e q hq
      have h0 : idem J K e q hq * (1 - idem J K e q hq) = 0 := by
        calc idem J K e q hq * (1 - idem J K e q hq)
            = idem J K e q hq - idem J K e q hq * idem J K e q hq := by ring
          _ = 0 := by rw [hf, sub_self]
      rw [h0]; exact P.asIdeal.zero_mem
    have h1f : 1 - idem J K e q hq ∈ P.asIdeal :=
      (P.isPrime.mem_or_mem hprod).resolve_left hnot
    have hker_le : RingHom.ker (toZModAtMemK J K e q hq) ≤ P.asIdeal := by
      rw [ker_toZModAtMemK]
      intro z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
      exact P.asIdeal.mul_mem_right r h1f
    let Q : Ideal (ZMod ((q : ℕ) ^ e q)) := Ideal.map (toZModAtMemK J K e q hq) P.asIdeal
    have hQ_comap : Ideal.comap (toZModAtMemK J K e q hq) Q = P.asIdeal :=
      Ideal.comap_map_of_surjective (toZModAtMemK J K e q hq)
        (toZModAtMemK_surjective J K e q hq) P.asIdeal |>.trans (sup_eq_left.mpr hker_le)
    have hQ_prime : Q.IsPrime := by
      refine Ideal.map_isPrime_of_surjective (toZModAtMemK_surjective J K e q hq) hker_le
    have h1le : 1 ≤ (q : ℕ) ^ e q := Nat.one_le_pow (e q) (q : ℕ) q.prop.pos
    let Qpt : PrimeSpectrum (ZMod ((q : ℕ) ^ e q)) := ⟨Q, hQ_prime⟩
    obtain ⟨⟨r, hr⟩, hr_eq⟩ := (ZMod.primeSpectrumEquiv h1le).symm.surjective Qpt
    have hrq : r = q := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq r.prop q.prop).mp (r.prop.dvd_of_dvd_pow hr))
    subst r
    have hQ_eq : Qpt = ZMod.primeOfDvd (dvd_pow_self (q : ℕ) heq.ne') := hr_eq.symm
    exact PrimeSpectrum.ext (hQ_comap.symm.trans
      (congrArg (Ideal.comap (toZModAtMemK J K e q hq) ∘ PrimeSpectrum.asIdeal) hQ_eq))
  · subst hP
    change toZModAtMemK J K e q hq (idem J K e q hq) ∉
      (ZMod.primeOfDvd (dvd_pow_self (q : ℕ) heq.ne')).asIdeal
    rw [toZModAtMemK_idem_self]
    exact (ZMod.primeOfDvd _).isPrime.one_notMem

/-- Every torsion point `{primeOfMemK J K e hq heq}` is clopen in
`PrimeSpectrum (SolidColimit J K e)`. -/
theorem isClopen_singleton_primeOfMemK (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q : Nat.Primes} (hq : q ∈ K) (heq : 0 < e q) :
    IsClopen ({primeOfMemK J K e hq heq} : Set (PrimeSpectrum (SolidColimit J K e))) := by
  refine ⟨?_, ?_⟩
  · rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    exact isMaximal_primeOfMemK J K e hq heq
  · rw [← basicOpen_idem J K e hq heq]
    exact PrimeSpectrum.isOpen_basicOpen

/-- Indexing map enumerating the prime ideals of `SolidColimit J K e`. -/
noncomputable def primeSpectrumFun {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) :
    Option ({p : Nat.Primes // p ∉ J} ⊕ {q : Nat.Primes // q ∈ K}) →
      PrimeSpectrum (SolidColimit J K e)
  | none => genericPrime hKJ e
  | some (.inl p) => primeOfNotMem hKJ e p.2
  | some (.inr q) => primeOfMemK J K e q.2 (he q.1 q.2)

/-- `SolidColimit.primeSpectrumFun` is bijective when `K ⊆ J` and `∀ p ∈ K, 0 < e p`. -/
theorem bijective_primeSpectrumFun {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) :
    Function.Bijective (primeSpectrumFun hKJ he) := by
  refine ⟨?_, ?_⟩
  · have hidem_gen : ∀ q : {q : Nat.Primes // q ∈ K},
        idem J K e q.1 q.2 ∈ (genericPrime hKJ e).asIdeal := fun q ↦ by
      change toIntInvPrimes hKJ e (idem J K e q.1 q.2) ∈ (⊥ : Ideal (IntInvPrimes J))
      rw [Ideal.mem_bot, ← RingHom.mem_ker, ker_toIntInvPrimes]
      exact Ideal.subset_span ⟨q.1, q.2, rfl⟩
    have hidem_notMem : ∀ (p : {p : Nat.Primes // p ∉ J}) (q : {q : Nat.Primes // q ∈ K}),
        idem J K e q.1 q.2 ∈ (primeOfNotMem hKJ e p.2).asIdeal :=
      fun _ q ↦ Ideal.comap_mono bot_le (hidem_gen q)
    have hidem_not_self : ∀ q : {q : Nat.Primes // q ∈ K},
        idem J K e q.1 q.2 ∉ (primeOfMemK J K e q.2 (he q.1 q.2)).asIdeal := fun q ↦ by
      have hmem : primeOfMemK J K e q.2 (he q.1 q.2) ∈
          (PrimeSpectrum.basicOpen (idem J K e q.1 q.2) : Set _) := by
        rw [basicOpen_idem J K e q.2 (he q.1 q.2)]; rfl
      exact hmem
    have hcomap_inj : Function.Injective (PrimeSpectrum.comap (toIntInvPrimes hKJ e)) :=
      PrimeSpectrum.comap_injective_of_surjective _ (toIntInvPrimes_surjective hKJ e)
    have hinv_equiv : ∀ o, IntInvPrimes.primeSpectrumEquiv J
        ((IntInvPrimes.primeSpectrumEquiv J).symm o) = o :=
      (IntInvPrimes.primeSpectrumEquiv J).apply_symm_apply
    rintro (_ | (p₁ | q₁)) (_ | (p₂ | q₂)) h <;> dsimp only [primeSpectrumFun] at h
    · rfl
    · have h1 := congrArg (IntInvPrimes.primeSpectrumEquiv J) (hcomap_inj h)
      change IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm none)
        = IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm (some p₂))
        at h1
      rw [hinv_equiv, hinv_equiv] at h1
      cases h1
    · exact False.elim (hidem_not_self q₂ (h ▸ hidem_gen q₂))
    · have h1 := congrArg (IntInvPrimes.primeSpectrumEquiv J) (hcomap_inj h)
      change IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm (some p₁))
        = IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm none)
        at h1
      rw [hinv_equiv, hinv_equiv] at h1
      cases h1
    · have h1 := congrArg (IntInvPrimes.primeSpectrumEquiv J) (hcomap_inj h)
      change IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm (some p₁))
        = IntInvPrimes.primeSpectrumEquiv J ((IntInvPrimes.primeSpectrumEquiv J).symm (some p₂))
        at h1
      rw [hinv_equiv, hinv_equiv] at h1
      exact congrArg (some ∘ Sum.inl) (Option.some.inj h1)
    · exact False.elim (hidem_not_self q₂ (h ▸ hidem_notMem p₁ q₂))
    · exact False.elim (hidem_not_self q₁ (h.symm ▸ hidem_gen q₁))
    · exact False.elim (hidem_not_self q₁ (h.symm ▸ hidem_notMem p₂ q₁))
    · by_contra hne
      have hq_ne : q₁.1 ≠ q₂.1 := fun hq ↦ hne (congrArg (some ∘ Sum.inr) (Subtype.ext hq))
      have hmem0 : idem J K e q₁.1 q₁.2 * idem J K e q₂.1 q₂.2 ∈
          (primeOfMemK J K e q₁.2 (he q₁.1 q₁.2)).asIdeal := by
        rw [idem_mul_idem_of_ne J K e q₁.2 q₂.2 hq_ne]; exact Ideal.zero_mem _
      exact ((primeOfMemK J K e q₁.2 (he q₁.1 q₁.2)).isPrime.mem_or_mem hmem0).elim
        (hidem_not_self q₁) fun hm2 ↦ hidem_not_self q₂ (h ▸ hm2)
  · classical
    intro P
    by_cases hex : ∃ q : {q : Nat.Primes // q ∈ K}, idem J K e q.1 q.2 ∉ P.asIdeal
    · rcases hex with ⟨q, hq_not⟩
      have hmem_basic : P ∈ (PrimeSpectrum.basicOpen (idem J K e q.1 q.2) : Set _) := hq_not
      rw [basicOpen_idem J K e q.2 (he q.1 q.2), Set.mem_singleton_iff] at hmem_basic
      exact ⟨some (.inr q), hmem_basic.symm⟩
    · push Not at hex
      have hker_le : RingHom.ker (toIntInvPrimes hKJ e) ≤ P.asIdeal := by
        rw [ker_toIntInvPrimes hKJ e, Ideal.span_le]
        rintro _ ⟨q, hqK, rfl⟩
        exact hex ⟨q, hqK⟩
      let Q : Ideal (IntInvPrimes J) := Ideal.map (toIntInvPrimes hKJ e) P.asIdeal
      have hQ_comap : Ideal.comap (toIntInvPrimes hKJ e) Q = P.asIdeal :=
        Ideal.comap_map_of_surjective (toIntInvPrimes hKJ e) (toIntInvPrimes_surjective hKJ e)
          P.asIdeal |>.trans (sup_eq_left.mpr hker_le)
      have hQ_prime : Q.IsPrime :=
        Ideal.map_isPrime_of_surjective (toIntInvPrimes_surjective hKJ e) hker_le
      let Qpt : PrimeSpectrum (IntInvPrimes J) := ⟨Q, hQ_prime⟩
      rcases hQ_eq : IntInvPrimes.primeSpectrumEquiv J Qpt with _ | p
      · have hQ_bot : Qpt = ⊥ := by
          rw [← (IntInvPrimes.primeSpectrumEquiv J).symm_apply_apply Qpt, hQ_eq]; rfl
        refine ⟨none, PrimeSpectrum.ext ?_⟩
        exact (congrArg (Ideal.comap (toIntInvPrimes hKJ e) ∘ PrimeSpectrum.asIdeal)
          hQ_bot.symm).trans hQ_comap
      · have hQ_p : Qpt = IntInvPrimes.primeOfNotMem p.2 := by
          rw [← (IntInvPrimes.primeSpectrumEquiv J).symm_apply_apply Qpt, hQ_eq]; rfl
        refine ⟨some (.inl p), PrimeSpectrum.ext ?_⟩
        exact (congrArg (Ideal.comap (toIntInvPrimes hKJ e) ∘ PrimeSpectrum.asIdeal)
          hQ_p.symm).trans hQ_comap

/-- Canonical bijection describing all points of `PrimeSpectrum (SolidColimit J K e)` (`K ⊆ J`,
`∀ p ∈ K, 0 < e p`): `none` = `genericPrime`, `some (.inl p)` = `primeOfNotMem`, and
`some (.inr q)` = `primeOfMemK`. -/
noncomputable def primeSpectrumEquiv {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) :
    PrimeSpectrum (SolidColimit J K e) ≃
      Option ({p : Nat.Primes // p ∉ J} ⊕ {q : Nat.Primes // q ∈ K}) :=
  (Equiv.ofBijective (primeSpectrumFun hKJ he) (bijective_primeSpectrumFun hKJ he)).symm

@[simp]
theorem primeSpectrumEquiv_symm_none {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) :
    (primeSpectrumEquiv hKJ he).symm none = genericPrime hKJ e := by rfl

@[simp]
theorem primeSpectrumEquiv_symm_inl {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) (p : {p : Nat.Primes // p ∉ J}) :
    (primeSpectrumEquiv hKJ he).symm (some (.inl p)) = primeOfNotMem hKJ e p.2 := by rfl

@[simp]
theorem primeSpectrumEquiv_symm_inr {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p) (q : {q : Nat.Primes // q ∈ K}) :
    (primeSpectrumEquiv hKJ he).symm (some (.inr q)) = primeOfMemK J K e q.2 (he q.1 q.2) := by rfl

/-- Stalk of `SolidColimit J K e` at `genericPrime hKJ e` is ring-isomorphic to `ℚ`. -/
noncomputable def localizationAtGenericPrimeEquiv {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    (e : Nat.Primes → ℕ) :
    Localization.AtPrime (genericPrime hKJ e).asIdeal ≃+* ℚ := by
  let P := (genericPrime hKJ e).asIdeal
  let f : SolidColimit J K e →+* ℚ :=
    (Subring.subtype (ratInvPrimesSubring J)).comp
      ((intInvPrimesEquivSubringRat J).toRingHom.comp (toIntInvPrimes hKJ e))
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := by
    rintro ⟨r, hr⟩
    have hr0 : toIntInvPrimes hKJ e r ≠ 0 := by
      change toIntInvPrimes hKJ e r ∉ (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal at hr
      rwa [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hr
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hr0 ((intInvPrimesEquivSubringRat J).injective (Subtype.ext h0 |>.trans (map_zero _).symm))
  have hg_unit : ∀ z : ℤ⁰, IsUnit (Int.castRingHom (Localization.AtPrime P) z.1) := by
    rintro ⟨z, hz⟩
    have hz_compl : (z : SolidColimit J K e) ∈ P.primeCompl := by
      change toIntInvPrimes hKJ e (z : SolidColimit J K e) ∉
        (⊥ : PrimeSpectrum (IntInvPrimes J)).asIdeal
      rw [PrimeSpectrum.asIdeal_bot, map_intCast, Ideal.mem_bot, Int.cast_eq_zero]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hz
    have hcomp : (algebraMap (SolidColimit J K e) (Localization.AtPrime P)).comp
        (Int.castRingHom (SolidColimit J K e)) = Int.castRingHom (Localization.AtPrime P) :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units (Localization.AtPrime P) ⟨(z : SolidColimit J K e), hz_compl⟩
  exact IsSolid.stalkEquiv P f hf (IsLocalization.lift (M := ℤ⁰) hg_unit)

/-- Stalk of `SolidColimit J K e` at `primeOfNotMem hKJ e hp` (`p ∉ J`) is ring-isomorphic to
`Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})`. -/
noncomputable def localizationAtPrimeOfNotMemEquiv {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    (e : Nat.Primes → ℕ) {p : Nat.Primes} (hp : p ∉ J) :
    Localization.AtPrime (primeOfNotMem hKJ e hp).asIdeal ≃+*
      Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)}) := by
  let P := (primeOfNotMem hKJ e hp).asIdeal
  let Q := (IntInvPrimes.primeOfNotMem hp).asIdeal
  let f : SolidColimit J K e →+* Localization.AtPrime Q :=
    (algebraMap (IntInvPrimes J) (Localization.AtPrime Q)).comp (toIntInvPrimes hKJ e)
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := fun r ↦
    IsLocalization.map_units (Localization.AtPrime Q)
      (⟨toIntInvPrimes hKJ e r.1, r.2⟩ : Q.primeCompl)
  let Zp := Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})
  have hg_unit : ∀ z : (Ideal.span {((p : ℕ) : ℤ)}).primeCompl,
      IsUnit (Int.castRingHom (Localization.AtPrime P) z.1) := by
    rintro ⟨z, hz⟩
    have hndvd : ¬ (((p : ℕ) : ℤ) ∣ z) := by
      change z ∉ Ideal.span {((p : ℕ) : ℤ)} at hz
      rwa [Ideal.mem_span_singleton] at hz
    have hz_compl : (z : SolidColimit J K e) ∈ P.primeCompl := by
      change toIntInvPrimes hKJ e (z : SolidColimit J K e) ∉ (IntInvPrimes.primeOfNotMem hp).asIdeal
      rw [map_intCast, IntInvPrimes.asIdeal_primeOfNotMem hp, ← IntInvPrimes.ker_toZModPrime hp,
        RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hndvd
    have hcomp : (algebraMap (SolidColimit J K e) (Localization.AtPrime P)).comp
        (Int.castRingHom (SolidColimit J K e)) = Int.castRingHom (Localization.AtPrime P) :=
      RingHom.ext_int _ _
    rw [← hcomp, RingHom.comp_apply]
    exact IsLocalization.map_units (Localization.AtPrime P) ⟨(z : SolidColimit J K e), hz_compl⟩
  have _ : IsSolid (Localization.AtPrime Q) := IsSolid.instLocalization Q.primeCompl
  let gZp : Zp →+* Localization.AtPrime P :=
    IsLocalization.lift (M := (Ideal.span {((p : ℕ) : ℤ)}).primeCompl) hg_unit
  exact IsSolid.stalkEquiv P ((IntInvPrimes.localizationAtPrimeOfNotMemEquiv hp).toRingHom.comp f)
    (fun r ↦ (hf r).map (IntInvPrimes.localizationAtPrimeOfNotMemEquiv hp).toRingHom) gZp

/-- Stalk of `SolidColimit J K e` at `primeOfMemK J K e hq heq` (`q ∈ K`, `0 < e q`) is
ring-isomorphic to `ZMod ((q : ℕ) ^ e q)`. -/
noncomputable def localizationAtPrimeOfMemKEquiv (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q : Nat.Primes} (hq : q ∈ K) (heq : 0 < e q) :
    Localization.AtPrime (primeOfMemK J K e hq heq).asIdeal ≃+* ZMod ((q : ℕ) ^ e q) := by
  let P := (primeOfMemK J K e hq heq).asIdeal
  let f : SolidColimit J K e →+* ZMod ((q : ℕ) ^ e q) := toZModAtMemK J K e q hq
  have hf : ∀ r : P.primeCompl, IsUnit (f r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f r)
    have hndvd_int : ¬ (((q : ℕ) : ℤ) ∣ a) := fun hd ↦ hr <| by
      change f r ∈ (ZMod.primeOfDvd (dvd_pow_self (q : ℕ) heq.ne')).asIdeal
      rw [ZMod.mem_primeOfDvd_iff, ← ha, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hd
    have hndvd : ¬ ((q : ℕ) ∣ a.natAbs) := fun hd ↦
      hndvd_int (Int.ofNat_dvd_left.mpr hd)
    have hunit_abs : IsUnit ((a.natAbs : ZMod ((q : ℕ) ^ e q))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr
        ((q.prop.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (e q))
    rw [← ha]
    rcases Int.natAbs_eq a with h | h
    · have ha_eq : (a : ZMod ((q : ℕ) ^ e q)) = (a.natAbs : ZMod ((q : ℕ) ^ e q)) := by
        conv_lhs => rw [h, Int.cast_natCast]
      rwa [ha_eq]
    · have ha_eq : (a : ZMod ((q : ℕ) ^ e q)) = -(a.natAbs : ZMod ((q : ℕ) ^ e q)) := by
        conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [ha_eq]; exact hunit_abs.neg
  have hqk_zero : (((q : ℕ) ^ e q : ℕ) : Localization.AtPrime P) = 0 := by
    have hidem_compl : idem J K e q hq ∈ P.primeCompl := by
      have hmem : primeOfMemK J K e hq heq ∈
          (PrimeSpectrum.basicOpen (idem J K e q hq) : Set _) := by
        rw [basicOpen_idem J K e hq heq]; rfl
      exact hmem
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units (Localization.AtPrime P) ⟨idem J K e q hq, hidem_compl⟩
    have hqk_idem : (((q : ℕ) ^ e q : ℕ) : SolidColimit J K e) * idem J K e q hq = 0 := by
      rw [← toZModAtMemK_eq_zero_iff_mul_idem_eq_zero, map_natCast, ZMod.natCast_self]
    apply (Units.mul_left_inj u).mp
    rw [zero_mul, hu, ← map_natCast (algebraMap (SolidColimit J K e) (Localization.AtPrime P)),
      ← map_mul, hqk_idem, map_zero]
  exact IsSolid.stalkEquiv P f hf (ZMod.ringHomOfNatCastEqZero hqk_zero)

/-- Open-set characterization for `U ⊆ PrimeSpectrum (SolidColimit J K e)` containing
`genericPrime hKJ e`: `U` is open if and only if `Uᶜ` is finite. -/
theorem isOpen_iff_of_genericPrime_mem {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p)
    {U : Set (PrimeSpectrum (SolidColimit J K e))} (hgen : genericPrime hKJ e ∈ U) :
    IsOpen U ↔ Uᶜ.Finite := by
  refine ⟨fun hU ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨_, ⟨z, rfl⟩, hgen_z, hzU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU _ hgen
    have hz_not : toIntInvPrimes hKJ e z ≠ 0 := by
      change toIntInvPrimes hKJ e z ∉ (⊥ : Ideal (IntInvPrimes J)) at hgen_z
      rwa [Ideal.mem_bot] at hgen_z
    obtain ⟨F, w, rfl⟩ := exists_of z
    rw [toIntInvPrimes_of] at hz_not
    have hx0 : SolidStage.fst J K e F w ≠ 0 := fun h0 ↦ hz_not (by rw [h0, map_zero])
    obtain ⟨⟨a, s⟩, hs⟩ :=
      IsLocalization.surj (primeSubmonoid ((J \ K) ∪ (F.1 : Set Nat.Primes)))
        (SolidStage.fst J K e F w)
    dsimp only at hs
    have ha0 : a ≠ 0 := fun ha ↦ hx0 (IsLocalization.eq_zero_of_fst_eq_zero hs ha)
    have hsub : Uᶜ ⊆ PrimeSpectrum.zeroLocus ({of J K e F w} : Set (SolidColimit J K e)) := by
      intro P hP y hy
      rw [Set.mem_singleton_iff.mp hy]
      by_contra hnot
      exact hP (hzU hnot)
    refine Set.Finite.subset ?_ hsub
    let S₁ : Set {p : Nat.Primes // p ∉ J} :=
      {p : {p : Nat.Primes // p ∉ J} | (p.1 : ℕ) ≤ a.natAbs}
    let S₂ : Set {q : Nat.Primes // q ∈ K} :=
      {q : {q : Nat.Primes // q ∈ K} | q.1 ∈ F.1 ∨ (q.1 : ℕ) ≤ a.natAbs}
    have hS₁ : S₁.Finite := (finite_primes_le a.natAbs).preimage Subtype.val_injective.injOn
    have hS₂ : S₂.Finite := by
      have hFfin : ({q : {q : Nat.Primes // q ∈ K} | q.1 ∈ F.1}).Finite :=
        (F.1.finite_toSet).preimage Subtype.val_injective.injOn
      have hAfin : ({q : {q : Nat.Primes // q ∈ K} | (q.1 : ℕ) ≤ a.natAbs}).Finite :=
        (finite_primes_le a.natAbs).preimage Subtype.val_injective.injOn
      exact hFfin.union hAfin
    refine ((hS₁.image fun p ↦ primeOfNotMem hKJ e p.2).union
      (hS₂.image fun q ↦ primeOfMemK J K e q.2 (he q.1 q.2))).subset fun P hP ↦ ?_
    have hzP : of J K e F w ∈ P.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp hP (Set.mem_singleton _)
    rcases hP_eq : primeSpectrumEquiv hKJ he P with _ | (p | q)
    · exfalso
      have hP_gen : P = genericPrime hKJ e := by
        rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply P, hP_eq]; rfl
      exact hgen_z (hP_gen ▸ hzP)
    · left
      have hP_p : P = primeOfNotMem hKJ e p.2 := by
        rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply P, hP_eq]; rfl
      refine ⟨p, ?_, hP_p.symm⟩
      have hmap_mem : toIntInvPrimes hKJ e (of J K e F w) ∈
          (IntInvPrimes.primeOfNotMem p.2).asIdeal := by
        rw [hP_p] at hzP; exact hzP
      rw [toIntInvPrimes_of] at hmap_mem
      have ha_mem : (a : IntInvPrimes J) ∈ (IntInvPrimes.primeOfNotMem p.2).asIdeal := by
        have hmul := congrArg
          (intInvPrimesMapOfSubset (Set.union_subset Set.sdiff_subset (F.2.trans hKJ))) hs
        rw [map_mul, intInvPrimesMapOfSubset_algebraMap, intInvPrimesMapOfSubset_algebraMap,
          eq_intCast (algebraMap ℤ (IntInvPrimes J)) a] at hmul
        rw [← hmul]
        exact Ideal.mul_mem_right _ _ hmap_mem
      rw [IntInvPrimes.asIdeal_primeOfNotMem p.2, ← IntInvPrimes.ker_toZModPrime p.2,
        RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha_mem
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) (Int.ofNat_dvd_left.mp ha_mem)
    · right
      have hP_q : P = primeOfMemK J K e q.2 (he q.1 q.2) := by
        rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply P, hP_eq]; rfl
      refine ⟨q, ?_, hP_q.symm⟩
      by_cases hqF : q.1 ∈ F.1
      · exact Or.inl hqF
      · right
        have hmem_zmod : toZModAtMemK J K e q.1 q.2 (of J K e F w) ∈
            (ZMod.primeOfDvd (dvd_pow_self (q.1 : ℕ) (he q.1 q.2).ne')).asIdeal := by
          rw [hP_q] at hzP; exact hzP
        rw [toZModAtMemK_of_notMem J K e q.1 q.2 F hqF w] at hmem_zmod
        have hq_not : q.1 ∉ (J \ K) ∪ (F.1 : Set Nat.Primes) :=
          fun hm ↦ hm.elim (fun hJK ↦ hJK.2 q.2) hqF
        have ha_zmod : (a : ZMod ((q.1 : ℕ) ^ e q.1)) ∈
            (ZMod.primeOfDvd (dvd_pow_self (q.1 : ℕ) (he q.1 q.2).ne')).asIdeal := by
          have hmul := congrArg (intInvPrimesToZMod hq_not (e q.1)) hs
          rw [map_mul,
            eq_intCast (algebraMap ℤ (IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))) a,
            map_intCast (intInvPrimesToZMod hq_not (e q.1))] at hmul
          rw [← hmul]
          exact Ideal.mul_mem_right _ _ hmem_zmod
        rw [ZMod.mem_primeOfDvd_iff, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha_zmod
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) (Int.ofNat_dvd_left.mp ha_zmod)
  · rw [← isClosed_compl_iff]
    have hmax : ∀ x ∈ Uᶜ, IsClosed ({x} : Set (PrimeSpectrum (SolidColimit J K e))) := by
      intro x hx
      rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      rcases hxeq : primeSpectrumEquiv hKJ he x with _ | (p | q)
      · exfalso
        have hxgen : x = genericPrime hKJ e := by
          rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
        exact hx (hxgen ▸ hgen)
      · have hxp : x = primeOfNotMem hKJ e p.2 := by
          rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
        rw [hxp]; exact isMaximal_primeOfNotMem hKJ e p.2
      · have hxq : x = primeOfMemK J K e q.2 (he q.1 q.2) := by
          rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
        rw [hxq]; exact isMaximal_primeOfMemK J K e q.2 (he q.1 q.2)
    have hbU : Uᶜ = ⋃ x ∈ Uᶜ, ({x} : Set (PrimeSpectrum (SolidColimit J K e))) := by
      ext y; simp
    rw [hbU]
    exact hfin.isClosed_biUnion hmax

/-- Open-set characterization for `U ⊆ PrimeSpectrum (SolidColimit J K e)` not containing
`genericPrime hKJ e`: `U` is open iff every point of `U` has the form `primeOfMemK`. -/
theorem isOpen_iff_of_genericPrime_notMem {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p)
    {U : Set (PrimeSpectrum (SolidColimit J K e))} (hgen : genericPrime hKJ e ∉ U) :
    IsOpen U ↔ ∀ x ∈ U, ∃ (q : Nat.Primes) (hq : q ∈ K),
      x = primeOfMemK J K e hq (he q hq) := by
  refine ⟨fun hU x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hxeq : primeSpectrumEquiv hKJ he x with _ | (p | q)
    · exfalso
      have hxgen : x = genericPrime hKJ e := by
        rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
      exact hgen (hxgen ▸ hx)
    · exfalso
      have hxp : x = primeOfNotMem hKJ e p.2 := by
        rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
      have hle : (genericPrime hKJ e).asIdeal ≤ x.asIdeal := by
        rw [hxp]; exact Ideal.comap_mono bot_le
      exact hgen (mem_of_le_of_isOpen hU hle hx)
    · refine ⟨q.1, q.2, ?_⟩
      rw [← (primeSpectrumEquiv hKJ he).symm_apply_apply x, hxeq]; rfl
  · have hU_eq : U = ⋃ x ∈ U, ({x} : Set (PrimeSpectrum (SolidColimit J K e))) := by
      ext y; simp
    rw [hU_eq]
    refine isOpen_biUnion fun x hx ↦ ?_
    obtain ⟨q, hqK, rfl⟩ := hsub x hx
    exact (isClopen_singleton_primeOfMemK J K e hqK (he q hqK)).2

/-- Complete Zariski open-set characterization for `PrimeSpectrum (SolidColimit J K e)`
(`K ⊆ J`, `∀ p ∈ K, 0 < e p`). -/
theorem isOpen_iff {J K : Set Nat.Primes} (hKJ : K ⊆ J)
    {e : Nat.Primes → ℕ} (he : ∀ p ∈ K, 0 < e p)
    (U : Set (PrimeSpectrum (SolidColimit J K e))) :
    IsOpen U ↔
      (genericPrime hKJ e ∈ U ∧ Uᶜ.Finite) ∨
        (genericPrime hKJ e ∉ U ∧ ∀ x ∈ U, ∃ (q : Nat.Primes) (hq : q ∈ K),
          x = primeOfMemK J K e hq (he q hq)) := by
  by_cases hgen : genericPrime hKJ e ∈ U
  · simp [hgen, isOpen_iff_of_genericPrime_mem hKJ he hgen]
  · simp [hgen, isOpen_iff_of_genericPrime_notMem hKJ he hgen]

end SolidColimit

end Ring

end PaperLib
