module

public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.NormOneTorus
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Positivity

/-!
# Quaternionic Discriminants and Jacquet-Langlands Hecke Algebra Correspondence

This module formalizes rational quaternion ramification discriminants under Hilbert's reciprocity
parity law, Ribet's four canonical quaternion loci and `p, q`-switch symmetry, reduced norms on
concrete quaternion algebras `ℍ[R, c₁, 0, c₃]` contrasting Hamilton's definite division ring
`ℍ[ℚ]` against split zero divisors in `ℍ[ℚ, 1, 0, 1]`, local `GL₂(ℚ_p)` ramification conductors
and Diamond-Taylor inertial switching (linked to `NormOneTorusFp` of order `p + 1`), and the
Jacquet-Langlands Hecke algebra correspondence preserving maximal ideals and non-Eisenstein
mod-`ℓ` eigensystems, following K. A. Ribet (1990, *Invent. Math.* 100, 431-476, §5-§7) and
F. Diamond and R. Taylor (1994, *Invent. Math.* 115, 435-462, §1 and §3).

## Main declarations

* `NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch.QuaternionDiscriminant`: rational
  quaternion ramification loci satisfying Hilbert reciprocity parity, with `discNat`,
  `IsIndefinite`, `IsDefinite`, Ribet's canonical loci (`splitGL2Disc`, `definiteSingleDisc`,
  `indefinitePairDisc`, `definiteTripleDisc`), and `cherednikPartnerAt`.
* `NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch.indefinitePairDisc_comm`,
  `cherednikPartnerAt_indefinitePairDisc_right`, and
  `cherednikPartnerAt_indefinitePairDisc_left`:
  Ribet's `p, q`-switch symmetry on `X₀^{pq}(M)` and swap of its Cherednik-Drinfeld definite
  special-fiber partners `B_{p, ∞}` and `B_{q, ∞}`.
* `NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch.quatReducedNorm`: multiplicative
  reduced norm `ℍ[R,c₁,0,c₃] →*₀ R`, contrasting anisotropy and idempotent rigidity on `ℍ[ℚ]`
  and `ℍ[ℝ]` against isotropic zero divisors and nontrivial idempotents in `ℍ[ℚ,1,0,1]`.
* `NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch.LocalRamificationKind`,
  `NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch.JacquetLanglandsTransfer`: local
  ramification conductors, Hecke algebra transfers, composition `JacquetLanglandsTransfer.comp`,
  maximal-ideal pullbacks, `D`-new eigensystem bijection `eigensystem_iff_jacquetLanglands`,
  non-Eisenstein preservation, classical level-`11` and level-`77` witnesses, and sharpness
  counterexamples for both injectivity and surjectivity.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch

open Finset Quaternion NumberTheory.GaloisRepresentations.NormOneTorus
open scoped Quaternion Polynomial NumberTheory.GaloisRepresentations.NormOneTorus

/-! ### Part I: Rational Quaternion Discriminants and Hilbert Reciprocity Parity -/

/-- Ramification locus of a quaternion algebra `B / ℚ`: a finite set of finite primes together
with a Boolean archimedean ramification flag obeying Hilbert's reciprocity parity law. -/
@[ext]
structure QuaternionDiscriminant where
  /-- Finite rational primes at which the quaternion algebra ramifies. -/
  finitePrimes : Finset ℕ
  /-- Every member of `finitePrimes` is a prime natural number. -/
  all_prime : ∀ p ∈ finitePrimes, Nat.Prime p
  /-- Boolean indicator for ramification at the real place `∞`. -/
  ramifiedAtInfty : Bool
  /-- Hilbert's reciprocity law over `ℚ`: the total number of ramified places is even. -/
  even_total_places : Even (finitePrimes.card + if ramifiedAtInfty then 1 else 0)

namespace QuaternionDiscriminant

/-- Total count of finite and infinite places where `D` ramifies. -/
def totalRamifiedPlaces (D : QuaternionDiscriminant) : ℕ :=
  D.finitePrimes.card + if D.ramifiedAtInfty then 1 else 0

/-- The reduced finite discriminant `∏ p ∈ D.finitePrimes, p` of `D`. -/
def discNat (D : QuaternionDiscriminant) : ℕ :=
  ∏ p ∈ D.finitePrimes, p

/-- `D` is indefinite (split at `∞`, governing Shimura curves `X₀^D(M)`). -/
def IsIndefinite (D : QuaternionDiscriminant) : Prop :=
  D.ramifiedAtInfty = false

/-- `D` is definite (ramified at `∞`, governing zero-dimensional Brandt modules). -/
def IsDefinite (D : QuaternionDiscriminant) : Prop :=
  D.ramifiedAtInfty = true

/-- Simp unfolding of `QuaternionDiscriminant.IsIndefinite`. -/
@[simp]
lemma isIndefinite_iff (D : QuaternionDiscriminant) :
    D.IsIndefinite ↔ D.ramifiedAtInfty = false :=
  Iff.rfl

/-- Simp unfolding of `QuaternionDiscriminant.IsDefinite`. -/
@[simp]
lemma isDefinite_iff (D : QuaternionDiscriminant) :
    D.IsDefinite ↔ D.ramifiedAtInfty = true :=
  Iff.rfl

/-- Simp unfolding of `QuaternionDiscriminant.totalRamifiedPlaces`. -/
@[simp]
lemma totalRamifiedPlaces_eq (D : QuaternionDiscriminant) :
    D.totalRamifiedPlaces = D.finitePrimes.card + if D.ramifiedAtInfty then 1 else 0 :=
  rfl

/-- Every rational quaternion discriminant has strictly positive reduced discriminant. -/
theorem discNat_pos (D : QuaternionDiscriminant) : 0 < D.discNat := by
  unfold discNat
  exact Finset.prod_pos fun p hp => (D.all_prime p hp).pos

/-- A prime `p` divides `D.discNat` if and only if `p ∈ D.finitePrimes`. -/
theorem prime_dvd_discNat_iff (D : QuaternionDiscriminant) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ D.discNat ↔ p ∈ D.finitePrimes := by
  unfold discNat
  rw [hp.prime.dvd_finsetProd_iff (fun q => q)]
  constructor
  · rintro ⟨q, hq_mem, hpq⟩
    have hq_prime : Nat.Prime q := D.all_prime q hq_mem
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    rwa [heq]
  · intro hp_mem
    exact ⟨p, hp_mem, dvd_rfl⟩

/-- The reduced discriminant `D.discNat` is always squarefree. -/
theorem squarefree_discNat (D : QuaternionDiscriminant) : Squarefree D.discNat := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hdvd : p ∣ D.discNat := dvd_of_mul_left_dvd hsq
  have hp_mem : p ∈ D.finitePrimes := (D.prime_dvd_discNat_iff hp).mp hdvd
  have hprod : D.discNat = p * ∏ q ∈ D.finitePrimes.erase p, q := by
    unfold discNat
    exact (Finset.mul_prod_erase D.finitePrimes (fun q => q) hp_mem).symm
  rw [hprod] at hsq
  have hdvd_erase : p ∣ ∏ q ∈ D.finitePrimes.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  rw [hp.prime.dvd_finsetProd_iff (fun q => q)] at hdvd_erase
  rcases hdvd_erase with ⟨q, hq_erase, hpq⟩
  have hq_mem : q ∈ D.finitePrimes := Finset.mem_of_mem_erase hq_erase
  have hq_prime : Nat.Prime q := D.all_prime q hq_mem
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
  subst heq
  exact (Finset.notMem_erase p D.finitePrimes) hq_erase

/-- Every rational quaternion discriminant is either indefinite or definite. -/
theorem isIndefinite_or_isDefinite (D : QuaternionDiscriminant) :
    D.IsIndefinite ∨ D.IsDefinite := by
  cases h : D.ramifiedAtInfty
  · exact Or.inl h
  · exact Or.inr h

/-- No rational quaternion discriminant is simultaneously indefinite and definite. -/
theorem not_isIndefinite_and_isDefinite (D : QuaternionDiscriminant) :
    ¬ (D.IsIndefinite ∧ D.IsDefinite) := by
  rintro ⟨hind, hdef⟩
  rw [isIndefinite_iff] at hind
  rw [isDefinite_iff] at hdef
  rw [hind] at hdef
  exact Bool.false_ne_true hdef

/-- `D` is indefinite if and only if `#D.finitePrimes` is even. -/
theorem isIndefinite_iff_even_card (D : QuaternionDiscriminant) :
    D.IsIndefinite ↔ Even D.finitePrimes.card := by
  have hev : Even (D.finitePrimes.card + if D.ramifiedAtInfty then 1 else 0) :=
    D.even_total_places
  rw [isIndefinite_iff]
  cases h : D.ramifiedAtInfty
  · rw [h] at hev
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev
    exact ⟨fun _ => hev, fun _ => rfl⟩
  · rw [h] at hev
    simp only [↓reduceIte] at hev
    refine ⟨fun htf => False.elim (Bool.false_ne_true htf.symm), fun hcard => ?_⟩
    rcases hev with ⟨k, hk⟩
    rcases hcard with ⟨m, hm⟩
    omega

/-- `D` is definite if and only if `#D.finitePrimes` is odd. -/
theorem isDefinite_iff_odd_card (D : QuaternionDiscriminant) :
    D.IsDefinite ↔ Odd D.finitePrimes.card := by
  have hev : Even (D.finitePrimes.card + if D.ramifiedAtInfty then 1 else 0) :=
    D.even_total_places
  rw [isDefinite_iff]
  cases h : D.ramifiedAtInfty
  · rw [h] at hev
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev
    refine ⟨fun hft => False.elim (Bool.false_ne_true hft), fun hodd => ?_⟩
    exact False.elim ((Nat.not_odd_iff_even.mpr hev) hodd)
  · rw [h] at hev
    simp only [↓reduceIte] at hev
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases hev with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega

/-- Two rational quaternion discriminants coincide (including at `∞`) iff their finite reduced
discriminants `discNat` are equal. -/
theorem eq_iff_discNat_eq (D₁ D₂ : QuaternionDiscriminant) :
    D₁ = D₂ ↔ D₁.discNat = D₂.discNat := by
  constructor
  · intro h
    rw [h]
  · intro hdisc
    have hset : D₁.finitePrimes = D₂.finitePrimes := by
      ext p
      by_cases hp : Nat.Prime p
      · rw [← D₁.prime_dvd_discNat_iff hp, ← D₂.prime_dvd_discNat_iff hp, hdisc]
      · constructor
        · intro hm
          exact False.elim (hp (D₁.all_prime p hm))
        · intro hm
          exact False.elim (hp (D₂.all_prime p hm))
    have hinf : D₁.ramifiedAtInfty = D₂.ramifiedAtInfty := by
      cases h1 : D₁.ramifiedAtInfty
      · cases h2 : D₂.ramifiedAtInfty
        · rfl
        · have hev : Even D₁.finitePrimes.card := (D₁.isIndefinite_iff_even_card).mp h1
          have hodd : Odd D₂.finitePrimes.card := (D₂.isDefinite_iff_odd_card).mp h2
          rw [hset] at hev
          exact False.elim ((Nat.not_odd_iff_even.mpr hev) hodd)
      · cases h2 : D₂.ramifiedAtInfty
        · have hodd : Odd D₁.finitePrimes.card := (D₁.isDefinite_iff_odd_card).mp h1
          have hev : Even D₂.finitePrimes.card := (D₂.isIndefinite_iff_even_card).mp h2
          rw [hset] at hodd
          exact False.elim ((Nat.not_odd_iff_even.mpr hev) hodd)
        · rfl
    exact QuaternionDiscriminant.ext hset hinf

end QuaternionDiscriminant

/-- The split `GL₂` discriminant (`finitePrimes = ∅`, `ramifiedAtInfty = false`), governing
classical modular curves `X₀(N)`. -/
def splitGL2Disc : QuaternionDiscriminant where
  finitePrimes := ∅
  all_prime := by
    intro p hp
    exact False.elim (Finset.notMem_empty p hp)
  ramifiedAtInfty := false
  even_total_places := by simp

/-- The single-prime definite quaternion discriminant `B_{p, ∞}` (`finitePrimes = {p}`,
`ramifiedAtInfty = true`), governing weight-2 Brandt modules. -/
def definiteSingleDisc (p : ℕ) (hp : Nat.Prime p) : QuaternionDiscriminant where
  finitePrimes := {p}
  all_prime := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    rwa [hq]
  ramifiedAtInfty := true
  even_total_places := by simp

/-- Ribet's indefinite two-prime quaternion discriminant `B_{p, q}` (`finitePrimes = {p, q}`,
`ramifiedAtInfty = false`) for distinct primes `p ≠ q`, governing the Shimura curve `X₀^{pq}(M)`. -/
def indefinitePairDisc (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) : QuaternionDiscriminant where
  finitePrimes := {p, q}
  all_prime := by
    intro r hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  ramifiedAtInfty := false
  even_total_places := by
    rw [Finset.card_pair hpq]
    exact ⟨1, rfl⟩

/-- Definite three-prime quaternion discriminant `B_{p, q, r, ∞}` for pairwise distinct primes. -/
def definiteTripleDisc (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : QuaternionDiscriminant where
  finitePrimes := {p, q, r}
  all_prime := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  ramifiedAtInfty := true
  even_total_places := by
    have hp_not : p ∉ ({q, r} : Finset ℕ) := by
      simp [hpq, hpr]
    rw [Finset.card_insert_of_notMem hp_not, Finset.card_pair hqr]
    exact ⟨2, rfl⟩

/-- Cherednik-Drinfeld special-fiber definite partner of an indefinite quaternion discriminant `D`
at a ramified finite prime `q ∈ D.finitePrimes`, obtained by unramifying `q` and ramifying `∞`. -/
def cherednikPartnerAt (D : QuaternionDiscriminant) (q : ℕ)
    (hq : q ∈ D.finitePrimes) (hind : D.IsIndefinite) : QuaternionDiscriminant where
  finitePrimes := D.finitePrimes.erase q
  all_prime := by
    intro r hr
    exact D.all_prime r (Finset.mem_of_mem_erase hr)
  ramifiedAtInfty := true
  even_total_places := by
    have hcard_pos : 0 < D.finitePrimes.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hsum : (D.finitePrimes.erase q).card + 1 = D.finitePrimes.card := by
      rw [Finset.card_erase_of_mem hq]
      omega
    simp only [↓reduceIte, hsum]
    exact (D.isIndefinite_iff_even_card).mp hind

/-- Reduced discriminant of `splitGL2Disc` equals `1`. -/
@[simp]
theorem discNat_splitGL2Disc : splitGL2Disc.discNat = 1 := rfl

/-- Reduced discriminant of `definiteSingleDisc p hp` equals `p`. -/
@[simp]
theorem discNat_definiteSingleDisc (p : ℕ) (hp : Nat.Prime p) :
    (definiteSingleDisc p hp).discNat = p := by
  simp [definiteSingleDisc, QuaternionDiscriminant.discNat]

/-- Reduced discriminant of `indefinitePairDisc p q hp hq hpq` equals `p * q`. -/
@[simp]
theorem discNat_indefinitePairDisc (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    (indefinitePairDisc p q hp hq hpq).discNat = p * q := by
  simp [indefinitePairDisc, QuaternionDiscriminant.discNat, Finset.prod_pair hpq]

/-- `indefinitePairDisc p q` has exact finite-prime cardinality `2`. -/
@[scoped simp]
theorem card_indefinitePairDisc (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    (indefinitePairDisc p q hp hq hpq).finitePrimes.card = 2 :=
  Finset.card_pair hpq

/-- `splitGL2Disc` is indefinite. -/
theorem isIndefinite_splitGL2Disc : QuaternionDiscriminant.IsIndefinite splitGL2Disc := by
  simp [splitGL2Disc]

/-- `definiteSingleDisc p hp` is definite. -/
theorem isDefinite_definiteSingleDisc (p : ℕ) (hp : Nat.Prime p) :
    QuaternionDiscriminant.IsDefinite (definiteSingleDisc p hp) := by
  simp [definiteSingleDisc]

/-- `indefinitePairDisc p q hp hq hpq` is indefinite. -/
theorem isIndefinite_indefinitePairDisc (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    QuaternionDiscriminant.IsIndefinite (indefinitePairDisc p q hp hq hpq) := by
  simp [indefinitePairDisc]

/-- `definiteTripleDisc` is definite. -/
theorem isDefinite_definiteTripleDisc (p q r : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    QuaternionDiscriminant.IsDefinite (definiteTripleDisc p q r hp hq hr hpq hpr hqr) := by
  simp [definiteTripleDisc]

/-- Ribet's `p, q`-switch symmetry: the indefinite two-prime quaternion discriminant `B_{p, q}`
is invariant under exchanging `p` and `q`. -/
theorem indefinitePairDisc_comm (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    indefinitePairDisc p q hp hq hpq = indefinitePairDisc q p hq hp hpq.symm := by
  rw [QuaternionDiscriminant.eq_iff_discNat_eq]
  rw [discNat_indefinitePairDisc, discNat_indefinitePairDisc, mul_comm]

/-- Every Cherednik-Drinfeld partner `cherednikPartnerAt D q hq hind` is definite. -/
theorem cherednikPartnerAt_isDefinite (D : QuaternionDiscriminant) (q : ℕ)
    (hq : q ∈ D.finitePrimes) (hind : D.IsIndefinite) :
    (cherednikPartnerAt D q hq hind).IsDefinite := rfl

/-- Specializing `indefinitePairDisc p q` at `q` produces the definite partner `B_{p, ∞}`. -/
theorem cherednikPartnerAt_indefinitePairDisc_right (p q : ℕ) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) :
    cherednikPartnerAt (indefinitePairDisc p q hp hq hpq) q
        (by simp [indefinitePairDisc])
        (isIndefinite_indefinitePairDisc p q hp hq hpq) =
      definiteSingleDisc p hp := by
  ext r
  · simp only [cherednikPartnerAt, indefinitePairDisc, definiteSingleDisc, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hrq, rfl | rfl⟩
      · rfl
      · exact False.elim (hrq rfl)
    · rintro rfl
      exact ⟨hpq, Or.inl rfl⟩
  · rfl

/-- Specializing `indefinitePairDisc p q` at `p` produces the swapped definite partner
`B_{q, ∞}`. -/
theorem cherednikPartnerAt_indefinitePairDisc_left (p q : ℕ) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) :
    cherednikPartnerAt (indefinitePairDisc p q hp hq hpq) p
        (by simp [indefinitePairDisc])
        (isIndefinite_indefinitePairDisc p q hp hq hpq) =
      definiteSingleDisc q hq := by
  ext r
  · simp only [cherednikPartnerAt, indefinitePairDisc, definiteSingleDisc, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hrp, rfl | rfl⟩
      · exact False.elim (hrp rfl)
      · rfl
    · rintro rfl
      exact ⟨hpq.symm, Or.inr rfl⟩
  · rfl

/-- Distinct primes `p ≠ q` yield distinct single-prime definite discriminants
`B_{p, ∞} ≠ B_{q, ∞}`. -/
theorem definiteSingleDisc_ne_of_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    definiteSingleDisc p hp ≠ definiteSingleDisc q hq := by
  intro heq
  have hd : (definiteSingleDisc p hp).discNat = (definiteSingleDisc q hq).discNat :=
    congr_arg QuaternionDiscriminant.discNat heq
  rw [discNat_definiteSingleDisc, discNat_definiteSingleDisc] at hd
  exact hpq hd

/-! ### Part II: Concrete Quaternion Algebras: Hamilton Division Ring vs Split Quaternions -/

/-- Multiplicative reduced norm `Nrd : ℍ[R,c₁,0,c₃] →*₀ R` on a general quaternion algebra
over a commutative ring `R`, defined by `q ↦ (q * star q).re`. -/
def quatReducedNorm {R : Type*} [CommRing R] (c₁ c₃ : R) :
    QuaternionAlgebra R c₁ 0 c₃ →*₀ R where
  toFun q := (q * star q).re
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
    ring

/-- Explicit polynomial formula `w² - c₁ x² - c₃ y² + c₁ c₃ z²` for `quatReducedNorm`. -/
@[simp]
theorem quatReducedNorm_apply {R : Type*} [CommRing R] (c₁ c₃ : R)
    (q : QuaternionAlgebra R c₁ 0 c₃) :
    quatReducedNorm c₁ c₃ q =
      q.re ^ 2 - c₁ * q.imI ^ 2 - c₃ * q.imJ ^ 2 + c₁ * c₃ * q.imK ^ 2 := by
  change (q * star q).re = _
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
  ring

/-- In `ℍ[R,c₁,0,c₃]`, `q * star q` equals the scalar coercion of `quatReducedNorm c₁ c₃ q`. -/
theorem quatReducedNorm_mul_star {R : Type*} [CommRing R] (c₁ c₃ : R)
    (q : QuaternionAlgebra R c₁ 0 c₃) :
    q * star q = (quatReducedNorm c₁ c₃ q : QuaternionAlgebra R c₁ 0 c₃) :=
  QuaternionAlgebra.mul_star_eq_coe q

/-- On Hamilton's quaternion algebra `ℍ[R] = ℍ[R, -1, 0, -1]`, `quatReducedNorm (-1) (-1)` agrees
with `Quaternion.normSq`. -/
theorem quatReducedNorm_eq_normSq {R : Type*} [CommRing R] (q : ℍ[R]) :
    quatReducedNorm (-1 : R) (-1 : R) q = Quaternion.normSq q := rfl

/-- Anisotropy of Hamilton's rational quaternion algebra `ℍ[ℚ]`: `normSq q = 0 ↔ q = 0`. -/
theorem hamilton_rat_normSq_eq_zero_iff (q : ℍ[ℚ]) :
    Quaternion.normSq q = 0 ↔ q = 0 :=
  Quaternion.normSq_eq_zero

/-- Anisotropy of Hamilton's real quaternion algebra `ℍ[ℝ]`: `normSq q = 0 ↔ q = 0`. -/
theorem hamilton_real_normSq_eq_zero_iff (q : ℍ[ℝ]) :
    Quaternion.normSq q = 0 ↔ q = 0 :=
  Quaternion.normSq_eq_zero

/-- Hamilton's definite quaternion division algebra `ℍ[ℚ]` has no nontrivial idempotents:
`q * q = q` holds if and only if `q = 0` or `q = 1`. -/
theorem hamilton_rat_isIdempotentElem_iff (q : ℍ[ℚ]) :
    IsIdempotentElem q ↔ q = 0 ∨ q = 1 := by
  rw [IsIdempotentElem]
  constructor
  · intro h
    have hmul : q * (q - 1) = 0 := by
      rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp hmul with hq0 | hq1
    · exact Or.inl hq0
    · exact Or.inr (sub_eq_zero.mp hq1)
  · rintro (rfl | rfl)
    · exact mul_zero 0
    · exact mul_one 1

/-- Positive isotropic element `1 + i = ⟨1, 1, 0, 0⟩` in the split quaternion algebra
`ℍ[R,1,0,1]`. -/
def splitPlusI (R : Type*) [CommRing R] : QuaternionAlgebra R 1 0 1 :=
  ⟨1, 1, 0, 0⟩

/-- Complementary isotropic element `1 - i = ⟨1, -1, 0, 0⟩` in `ℍ[R,1,0,1]`. -/
def splitMinusI (R : Type*) [CommRing R] : QuaternionAlgebra R 1 0 1 :=
  ⟨1, -1, 0, 0⟩

/-- Explicit nontrivial idempotent `(1 + i) / 2` in the split rational quaternion algebra
`ℍ[ℚ,1,0,1]`. -/
def splitIdempotentPos : QuaternionAlgebra ℚ 1 0 1 :=
  ⟨1 / 2, 1 / 2, 0, 0⟩

/-- Zero-divisor relation `(1 + i) * (1 - i) = 0` in the split quaternion algebra
`ℍ[R,1,0,1]`. -/
@[scoped simp]
theorem splitPlusI_mul_splitMinusI (R : Type*) [CommRing R] :
    splitPlusI R * splitMinusI R = 0 := by
  ext
  · simp [splitPlusI, splitMinusI]
  · simp [splitPlusI, splitMinusI]
  · simp [splitPlusI, splitMinusI]
  · simp [splitPlusI, splitMinusI]

/-- The element `1 + i` in `ℍ[R,1,0,1]` has reduced norm `0`. -/
theorem quatReducedNorm_splitPlusI (R : Type*) [CommRing R] :
    quatReducedNorm (1 : R) (1 : R) (splitPlusI R) = 0 := by
  rw [quatReducedNorm_apply]
  simp [splitPlusI]

/-- Over any nontrivial commutative ring `R`, `splitPlusI R ≠ 0`. -/
theorem splitPlusI_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    splitPlusI R ≠ 0 := by
  intro h
  have hre : (splitPlusI R).re = (0 : QuaternionAlgebra R 1 0 1).re :=
    congr_arg QuaternionAlgebra.re h
  exact one_ne_zero hre

/-- Over any nontrivial commutative ring `R`, `splitMinusI R ≠ 0`. -/
theorem splitMinusI_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    splitMinusI R ≠ 0 := by
  intro h
  have hre : (splitMinusI R).re = (0 : QuaternionAlgebra R 1 0 1).re :=
    congr_arg QuaternionAlgebra.re h
  exact one_ne_zero hre

/-- `splitIdempotentPos = (1 + i)/2` is idempotent in `ℍ[ℚ, 1, 0, 1]`. -/
theorem isIdempotentElem_splitIdempotentPos :
    IsIdempotentElem splitIdempotentPos := by
  rw [IsIdempotentElem]
  ext
  · norm_num [splitIdempotentPos, QuaternionAlgebra.re_mul]
  · norm_num [splitIdempotentPos, QuaternionAlgebra.imI_mul]
  · norm_num [splitIdempotentPos, QuaternionAlgebra.imJ_mul]
  · norm_num [splitIdempotentPos, QuaternionAlgebra.imK_mul]

/-- `splitIdempotentPos` is nonzero in `ℍ[ℚ, 1, 0, 1]`. -/
theorem splitIdempotentPos_ne_zero : splitIdempotentPos ≠ 0 := by
  intro h
  have hre : splitIdempotentPos.re = 0 := congr_arg QuaternionAlgebra.re h
  norm_num [splitIdempotentPos] at hre

/-- `splitIdempotentPos` is distinct from `1` in `ℍ[ℚ, 1, 0, 1]`. -/
theorem splitIdempotentPos_ne_one : splitIdempotentPos ≠ 1 := by
  intro h
  have hre : splitIdempotentPos.re = 1 := congr_arg QuaternionAlgebra.re h
  norm_num [splitIdempotentPos] at hre

/-! ### Part III: Local Ramification Conductors and Jacquet-Langlands Hecke Transfers -/

/-- Classification of tame local `GL₂(ℚ_p)` automorphic ramification types. -/
inductive LocalRamificationKind : Type
  /-- Unramified spherical principal series (conductor exponent `0`). -/
  | unramified
  /-- Special / Steinberg representation (conductor exponent `1`, discrete series). -/
  | steinberg
  /-- Tame ramified principal series `π(χ₁, χ₂)` (conductor exponent `1` in twist-minimal form). -/
  | ramifiedPrincipal
  /-- Depth-zero minimal supercuspidal discrete series induced from `NormOneTorusFp` (`f = 2`). -/
  | supercuspidalDiscrete

namespace LocalRamificationKind

/-- Scoped decidable equality on `LocalRamificationKind`. -/
scoped instance instDecidableEq : DecidableEq LocalRamificationKind
  | .unramified, .unramified => isTrue rfl
  | .steinberg, .steinberg => isTrue rfl
  | .ramifiedPrincipal, .ramifiedPrincipal => isTrue rfl
  | .supercuspidalDiscrete, .supercuspidalDiscrete => isTrue rfl
  | .unramified, .steinberg => isFalse LocalRamificationKind.noConfusion
  | .unramified, .ramifiedPrincipal => isFalse LocalRamificationKind.noConfusion
  | .unramified, .supercuspidalDiscrete => isFalse LocalRamificationKind.noConfusion
  | .steinberg, .unramified => isFalse LocalRamificationKind.noConfusion
  | .steinberg, .ramifiedPrincipal => isFalse LocalRamificationKind.noConfusion
  | .steinberg, .supercuspidalDiscrete => isFalse LocalRamificationKind.noConfusion
  | .ramifiedPrincipal, .unramified => isFalse LocalRamificationKind.noConfusion
  | .ramifiedPrincipal, .steinberg => isFalse LocalRamificationKind.noConfusion
  | .ramifiedPrincipal, .supercuspidalDiscrete => isFalse LocalRamificationKind.noConfusion
  | .supercuspidalDiscrete, .unramified => isFalse LocalRamificationKind.noConfusion
  | .supercuspidalDiscrete, .steinberg => isFalse LocalRamificationKind.noConfusion
  | .supercuspidalDiscrete, .ramifiedPrincipal => isFalse LocalRamificationKind.noConfusion

/-- Minimal local Artin conductor exponent `f(π_p) ∈ {0, 1, 2}` on `GL₂(ℚ_p)`. -/
def conductorExp : LocalRamificationKind → ℕ
  | .unramified => 0
  | .steinberg => 1
  | .ramifiedPrincipal => 1
  | .supercuspidalDiscrete => 2

/-- Square-integrable modulo center (`DiscreteSeries`) predicate governing local
Jacquet-Langlands transferability to the ramified quaternion division algebra `D_pˣ`. -/
def IsDiscreteSeries : LocalRamificationKind → Prop
  | .unramified => False
  | .steinberg => True
  | .ramifiedPrincipal => False
  | .supercuspidalDiscrete => True

/-- Diamond-Taylor inertial character/type switch exchanging Steinberg and supercuspidal discrete
series at a ramified quaternion prime `p` when `ℓ ∣ (p + 1)`. -/
def inertialSwitch : LocalRamificationKind → LocalRamificationKind
  | .unramified => .unramified
  | .steinberg => .supercuspidalDiscrete
  | .ramifiedPrincipal => .ramifiedPrincipal
  | .supercuspidalDiscrete => .steinberg

/-- `conductorExp r = 0` holds if and only if `r = .unramified`. -/
@[scoped simp]
theorem conductorExp_eq_zero_iff (r : LocalRamificationKind) :
    r.conductorExp = 0 ↔ r = .unramified := by
  cases r
  · simp [conductorExp]
  · simp [conductorExp]
  · simp [conductorExp]
  · simp [conductorExp]

/-- `inertialSwitch` is an involution. -/
@[simp]
theorem inertialSwitch_involutive (r : LocalRamificationKind) :
    r.inertialSwitch.inertialSwitch = r := by
  cases r
  · rfl
  · rfl
  · rfl
  · rfl

/-- `inertialSwitch` preserves the discrete-series Jacquet-Langlands locus. -/
@[simp]
theorem isDiscreteSeries_inertialSwitch_iff (r : LocalRamificationKind) :
    r.inertialSwitch.IsDiscreteSeries ↔ r.IsDiscreteSeries := by
  cases r
  · rfl
  · rfl
  · rfl
  · rfl

/-- Switching from Steinberg to supercuspidal discrete series strictly raises the `GL₂` Artin
conductor exponent from `1` (`p`) to `2` (`p²`). -/
theorem conductorExp_steinberg_lt_supercuspidal :
    conductorExp .steinberg < conductorExp .supercuspidalDiscrete := by
  decide

end LocalRamificationKind

/-- Steinberg representations lie in the discrete series. -/
theorem isDiscreteSeries_steinberg :
    LocalRamificationKind.IsDiscreteSeries LocalRamificationKind.steinberg :=
  trivial

/-- Supercuspidal discrete-series representations lie in the discrete series. -/
theorem isDiscreteSeries_supercuspidal :
    LocalRamificationKind.IsDiscreteSeries LocalRamificationKind.supercuspidalDiscrete :=
  trivial

/-- Concrete local `GL₂(ℚ₁₁)` supercuspidal ramification kind in Diamond-Taylor's level-`77`
character switch. -/
def level77LocalTypeAt11 : LocalRamificationKind := .supercuspidalDiscrete

/-- Concrete local `GL₂(ℚ₇)` tame ramified principal-series kind in Ribet's level-`77` switch. -/
def level77LocalTypeAt7 : LocalRamificationKind := .ramifiedPrincipal

/-- Bridge to `NormOneTorusFp`: at any ramified quaternion prime `p ∈ D.finitePrimes` with
non-square `d : ZMod p`, `NormOneTorusFp p d` admits a prime-order-`ℓ` character/element iff
`p + 1 ≡ 0 [MOD ℓ]`. -/
theorem ramifiedPrime_supercuspidal_switch_iff_torus_order (D : QuaternionDiscriminant)
    {p ℓ : ℕ} (hp_mem : p ∈ D.finitePrimes) (d : ZMod p) [Fact (¬ IsSquare d)]
    (hℓ : Nat.Prime ℓ) :
    let _ : Fact p.Prime := ⟨D.all_prime p hp_mem⟩
    (∃ u : NormOneTorusFp p d, orderOf u = ℓ) ↔ p + 1 ≡ 0 [MOD ℓ] := by
  have hp_fact : Fact p.Prime := ⟨D.all_prime p hp_mem⟩
  exact exists_orderOf_eq_in_normOneTorusFp_iff p d hℓ

/-- Jacquet-Langlands Hecke algebra correspondence between a quaternionic Hecke algebra `𝕋_B`
of discriminant `D` and tame level `M` (coprime to `D.discNat`) and a `GL₂` Hecke algebra
`𝕋_GL` of level `D.discNat * M`, intertwining Hecke operator families indexed by `ι`. -/
structure JacquetLanglandsTransfer (𝕋_GL 𝕋_B : Type*) [CommRing 𝕋_GL] [CommRing 𝕋_B]
    (ι : Type*) where
  /-- Rational quaternion discriminant `D` specifying the ramified places of `B / ℚ`. -/
  D : QuaternionDiscriminant
  /-- Auxiliary tame level `M` away from `D`. -/
  tameLevel : ℕ
  /-- Tame level `M` is coprime to the reduced discriminant `D.discNat`. -/
  coprime_disc_tame : Nat.Coprime D.discNat tameLevel
  /-- Family of good Hecke operators in `𝕋_GL`. -/
  glHecke : ι → 𝕋_GL
  /-- Corresponding family of good Hecke operators in `𝕋_B`. -/
  quatHecke : ι → 𝕋_B
  /-- Jacquet-Langlands Hecke algebra transfer homomorphism `𝕋_B →+* 𝕋_GL`. -/
  transferHom : 𝕋_B →+* 𝕋_GL
  /-- Compatibility of `transferHom` with every indexed Hecke operator. -/
  map_hecke : ∀ i : ι, transferHom (quatHecke i) = glHecke i

/-- A Hecke eigensystem `ψ : ι → k` occurs in `(T, h)` if some ring homomorphism `φ : T →+* k`
sends each `h i` to `ψ i`. -/
def OccursInHecke {T k ι : Type*} [CommRing T] [CommRing k]
    (h : ι → T) (ψ : ι → k) : Prop :=
  ∃ φ : T →+* k, ∀ i : ι, φ (h i) = ψ i

/-- An ideal `𝔪 ⊆ T` is Eisenstein relative to `(h, eis)` if `h i - eis i ∈ 𝔪` for all `i : ι`. -/
def IsEisensteinIdeal {T ι : Type*} [CommRing T]
    (h : ι → T) (eis : ι → ℤ) (𝔪 : Ideal T) : Prop :=
  ∀ i : ι, h i - (eis i : T) ∈ 𝔪

/-- A maximal ideal `𝔪 ⊆ T` is non-Eisenstein relative to `(h, eis)` if `h i - eis i ∉ 𝔪` at
some good index `i : ι`. -/
def IsNonEisensteinIdeal {T ι : Type*} [CommRing T]
    (h : ι → T) (eis : ι → ℤ) (𝔪 : Ideal T) : Prop :=
  𝔪.IsMaximal ∧ ∃ i : ι, h i - (eis i : T) ∉ 𝔪

/-- A Hecke eigensystem `ψ : ι → k` is non-Eisenstein relative to `eis` if `ψ i ≠ eis i` in `k`
for at least one `i : ι`. -/
def IsNonEisensteinSystem {k ι : Type*} [CommRing k]
    (eis : ι → ℤ) (ψ : ι → k) : Prop :=
  ∃ i : ι, ψ i ≠ (eis i : k)

namespace JacquetLanglandsTransfer

variable {𝕋_GL 𝕋_B ι : Type*} [CommRing 𝕋_GL] [CommRing 𝕋_B]

/-- Full `GL₂` level `D.discNat * tameLevel` of `J`. -/
def fullLevel (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι) : ℕ :=
  J.D.discNat * J.tameLevel

/-- The `D`-new image subring `im(transferHom) ⊆ 𝕋_GL`. -/
abbrev dNewSubring (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι) : Subring 𝕋_GL :=
  J.transferHom.range

/-- Induced family of Hecke operators inside `J.dNewSubring`. -/
def dNewHecke (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι) (i : ι) : J.dNewSubring :=
  ⟨J.glHecke i, ⟨J.quatHecke i, J.map_hecke i⟩⟩

/-- Pullback ideal `transferHom⁻¹(𝔪) ⊆ 𝕋_B` of an ideal `𝔪 ⊆ 𝕋_GL`. -/
def pullbackMaximalIdeal (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (𝔪 : Ideal 𝕋_GL) : Ideal 𝕋_B :=
  Ideal.comap J.transferHom 𝔪

/-- Pullback ideal `(transferHom.rangeRestrict)⁻¹(𝔪) ⊆ 𝕋_B` from `J.dNewSubring`. -/
def pullbackDNewIdeal (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (𝔪 : Ideal J.dNewSubring) : Ideal 𝕋_B :=
  Ideal.comap J.transferHom.rangeRestrict 𝔪

/-- Composition of two compatible Hecke transfers sharing `(D, tameLevel)`. -/
def comp {𝕋_C : Type*} [CommRing 𝕋_C]
    (J₂ : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (f : 𝕋_C →+* 𝕋_B) (cHecke : ι → 𝕋_C)
    (hf : ∀ i : ι, f (cHecke i) = J₂.quatHecke i) :
    JacquetLanglandsTransfer 𝕋_GL 𝕋_C ι where
  D := J₂.D
  tameLevel := J₂.tameLevel
  coprime_disc_tame := J₂.coprime_disc_tame
  glHecke := J₂.glHecke
  quatHecke := cHecke
  transferHom := J₂.transferHom.comp f
  map_hecke i := by
    rw [RingHom.comp_apply, hf i, J₂.map_hecke i]

/-- No finite prime `p ∈ J.D.finitePrimes` divides `J.tameLevel`. -/
theorem prime_mem_not_dvd_tameLevel (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    {p : ℕ} (hp_mem : p ∈ J.D.finitePrimes) :
    ¬ p ∣ J.tameLevel := by
  have hp : Nat.Prime p := J.D.all_prime p hp_mem
  have hdvd_disc : p ∣ J.D.discNat := (J.D.prime_dvd_discNat_iff hp).mpr hp_mem
  intro hdvd_tame
  have hdvd_gcd : p ∣ Nat.gcd J.D.discNat J.tameLevel := Nat.dvd_gcd hdvd_disc hdvd_tame
  rw [J.coprime_disc_tame.gcd_eq_one] at hdvd_gcd
  exact hp.not_dvd_one hdvd_gcd

/-- Every Jacquet-Langlands transfer has squarefree reduced discriminant `J.D.discNat`. -/
theorem squarefree_discNat_of_transfer (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι) :
    Squarefree J.D.discNat :=
  J.D.squarefree_discNat

/-- When `J.transferHom` is injective, `𝕋_B` is isomorphic as a ring to `J.dNewSubring`. -/
noncomputable def equivDNewSubring (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hinj : Function.Injective J.transferHom) :
    𝕋_B ≃+* J.dNewSubring :=
  RingEquiv.ofBijective J.transferHom.rangeRestrict
    ⟨fun _ _ h => hinj (congr_arg Subtype.val h), J.transferHom.rangeRestrict_surjective⟩

/-- Every maximal ideal of `J.dNewSubring` pulls back to a maximal ideal of `𝕋_B`. -/
theorem isMaximal_pullbackDNewIdeal (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (𝔪 : Ideal J.dNewSubring) [hmax : 𝔪.IsMaximal] :
    (J.pullbackDNewIdeal 𝔪).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective J.transferHom.rangeRestrict
    J.transferHom.rangeRestrict_surjective

/-- When `J.transferHom` is surjective, every maximal ideal of `𝕋_GL` pulls back to a maximal
ideal of `𝕋_B`. -/
theorem isMaximal_pullbackMaximalIdeal (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hsurj : Function.Surjective J.transferHom) (𝔪 : Ideal 𝕋_GL) [hmax : 𝔪.IsMaximal] :
    (J.pullbackMaximalIdeal 𝔪).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective J.transferHom hsurj

/-- When `J.transferHom` is surjective, `pullbackMaximalIdeal` is injective on all ideals of
`𝕋_GL`. -/
theorem pullbackMaximalIdeal_injective_of_surjective
    (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hsurj : Function.Surjective J.transferHom) :
    Function.Injective J.pullbackMaximalIdeal := by
  intro I₁ I₂ h
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ J.pullbackMaximalIdeal I₁ ↔ x ∈ J.pullbackMaximalIdeal I₂ := by
    rw [h]
  exact hx

/-- Exact criterion for an eigensystem `ψ : ι → k` to occur in `J.dNewSubring`: `ψ` occurs in
`J.dNewSubring` iff `ψ` is realized by a homomorphism `φ : 𝕋_B →+* k` vanishing on
`ker(transferHom)`. -/
theorem occursInDNew_iff_exists_ker_le (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    {k : Type*} [CommRing k] (ψ : ι → k) :
    OccursInHecke J.dNewHecke ψ ↔
      ∃ φ : 𝕋_B →+* k, RingHom.ker J.transferHom ≤ RingHom.ker φ ∧
        ∀ i : ι, φ (J.quatHecke i) = ψ i := by
  constructor
  · rintro ⟨φ_new, hφ_new⟩
    refine ⟨φ_new.comp J.transferHom.rangeRestrict, ?_, ?_⟩
    · intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have hr : J.transferHom.rangeRestrict x = 0 := Subtype.ext hx
      rw [RingHom.comp_apply, hr, map_zero]
    · intro i
      rw [RingHom.comp_apply]
      have heq : J.transferHom.rangeRestrict (J.quatHecke i) = J.dNewHecke i :=
        Subtype.ext (J.map_hecke i)
      rw [heq]
      exact hφ_new i
  · rintro ⟨φ, hker, hφ⟩
    have hkill : ∀ a ∈ RingHom.ker J.transferHom, φ a = 0 :=
      fun a ha => RingHom.mem_ker.mp (hker ha)
    let liftQuot : 𝕋_B ⧸ RingHom.ker J.transferHom →+* k :=
      Ideal.Quotient.lift (RingHom.ker J.transferHom) φ hkill
    let isoRange : (𝕋_B ⧸ RingHom.ker J.transferHom) ≃+* J.dNewSubring :=
      RingHom.quotientKerEquivRange J.transferHom
    refine ⟨liftQuot.comp isoRange.symm.toRingHom, ?_⟩
    intro i
    have hiso : isoRange (Ideal.Quotient.mk (RingHom.ker J.transferHom) (J.quatHecke i)) =
        J.dNewHecke i :=
      Subtype.ext (J.map_hecke i)
    have hsymm : isoRange.symm (J.dNewHecke i) =
        Ideal.Quotient.mk (RingHom.ker J.transferHom) (J.quatHecke i) := by
      rw [← hiso, RingEquiv.symm_apply_apply]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymm]
    change Ideal.Quotient.lift (RingHom.ker J.transferHom) φ hkill
      (Ideal.Quotient.mk (RingHom.ker J.transferHom) (J.quatHecke i)) = ψ i
    rw [Ideal.Quotient.lift_mk]
    exact hφ i

/-- Faithful Jacquet-Langlands eigensystem bijection: when `J.transferHom` is injective, an
eigensystem `ψ : ι → k` occurs in `𝕋_B` if and only if it occurs in `J.dNewSubring`. -/
theorem eigensystem_iff_jacquetLanglands (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hinj : Function.Injective J.transferHom) {k : Type*} [CommRing k] (ψ : ι → k) :
    OccursInHecke J.quatHecke ψ ↔ OccursInHecke J.dNewHecke ψ := by
  rw [J.occursInDNew_iff_exists_ker_le ψ]
  have hker_bot : RingHom.ker J.transferHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot J.transferHom).mp hinj
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_, hφ⟩
    rw [hker_bot]
    exact bot_le
  · rintro ⟨φ, _, hφ⟩
    exact ⟨φ, hφ⟩

/-- Bijective Jacquet-Langlands eigensystem equivalence onto all of `𝕋_GL`. -/
theorem eigensystem_iff_of_bijective (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hbij : Function.Bijective J.transferHom) {k : Type*} [CommRing k] (ψ : ι → k) :
    OccursInHecke J.quatHecke ψ ↔ OccursInHecke J.glHecke ψ := by
  let e : 𝕋_B ≃+* 𝕋_GL := RingEquiv.ofBijective J.transferHom hbij
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.comp e.symm.toRingHom, ?_⟩
    intro i
    have he : e (J.quatHecke i) = J.glHecke i := J.map_hecke i
    have hsymm : e.symm (J.glHecke i) = J.quatHecke i := by
      rw [← he, RingEquiv.symm_apply_apply]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymm]
    exact hφ i
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.comp J.transferHom, ?_⟩
    intro i
    rw [RingHom.comp_apply, J.map_hecke i]
    exact hφ i

/-- Pullback along `J.transferHom` preserves and reflects Eisenstein ideals unconditionally. -/
@[simp]
theorem isEisensteinIdeal_pullback_iff (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (eis : ι → ℤ) (𝔪 : Ideal 𝕋_GL) :
    IsEisensteinIdeal J.quatHecke eis (J.pullbackMaximalIdeal 𝔪) ↔
      IsEisensteinIdeal J.glHecke eis 𝔪 := by
  unfold IsEisensteinIdeal pullbackMaximalIdeal
  refine forall_congr' fun i => ?_
  rw [Ideal.mem_comap, map_sub, J.map_hecke i, map_intCast]

/-- Under surjective `J.transferHom`, non-Eisenstein maximal ideals pull back to non-Eisenstein
maximal ideals in `𝕋_B`. -/
theorem isNonEisensteinIdeal_pullback_of_surjective (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hsurj : Function.Surjective J.transferHom) (eis : ι → ℤ) {𝔪 : Ideal 𝕋_GL}
    (hnon : IsNonEisensteinIdeal J.glHecke eis 𝔪) :
    IsNonEisensteinIdeal J.quatHecke eis (J.pullbackMaximalIdeal 𝔪) := by
  rcases hnon with ⟨hmax, i, hi⟩
  refine ⟨J.isMaximal_pullbackMaximalIdeal hsurj 𝔪, i, ?_⟩
  rw [pullbackMaximalIdeal, Ideal.mem_comap, map_sub, J.map_hecke i, map_intCast]
  exact hi

/-- Under bijective `J.transferHom`, `pullbackMaximalIdeal` preserves and reflects
non-Eisenstein maximal ideals. -/
theorem isNonEisensteinIdeal_pullback_iff_of_bijective (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hbij : Function.Bijective J.transferHom) (eis : ι → ℤ) (𝔪 : Ideal 𝕋_GL) :
    IsNonEisensteinIdeal J.quatHecke eis (J.pullbackMaximalIdeal 𝔪) ↔
      IsNonEisensteinIdeal J.glHecke eis 𝔪 := by
  unfold IsNonEisensteinIdeal pullbackMaximalIdeal
  rw [Ideal.isMaximal_comap_iff_of_bijective J.transferHom hbij]
  refine and_congr_right' (exists_congr fun i => ?_)
  rw [Ideal.mem_comap, map_sub, J.map_hecke i, map_intCast]

/-- Under injective `J.transferHom`, non-Eisenstein eigensystems correspond bijectively between
`𝕋_B` and `J.dNewSubring`. -/
theorem nonEisensteinSystem_iff_jacquetLanglands (J : JacquetLanglandsTransfer 𝕋_GL 𝕋_B ι)
    (hinj : Function.Injective J.transferHom) {k : Type*} [CommRing k]
    (eis : ι → ℤ) (ψ : ι → k) :
    (OccursInHecke J.quatHecke ψ ∧ IsNonEisensteinSystem eis ψ) ↔
      (OccursInHecke J.dNewHecke ψ ∧ IsNonEisensteinSystem eis ψ) :=
  and_congr_left' (J.eigensystem_iff_jacquetLanglands hinj ψ)

end JacquetLanglandsTransfer

/-! ### Part IV: Classical Level-11 & Level-77 Witnesses and Sharpness Counterexamples -/

/-- Eigenvalues `(a₂, a₃, a₅, a₇) = (-2, -1, 1, -2)` of the weight-`2` level-`11` newform
`f_{11a}` on the first four good primes `(2, 3, 5, 7)`. -/
def level11NewformEigen : Fin 4 → ℤ := ![-2, -1, 1, -2]

/-- Weight-`2` Eisenstein traces `(1 + 2, 1 + 3, 1 + 5, 1 + 7) = (3, 4, 6, 8)` at `(2, 3, 5, 7)`. -/
def level11EisensteinTrace : Fin 4 → ℤ := ![3, 4, 6, 8]

/-- Classical Jacquet-Langlands transfer for the Brandt module `B_{11, ∞}` of prime discriminant
`11` and tame level `1` onto the cuspidal Hecke ring `ℤ` of `S₂(Γ₀(11))`. -/
def level11BrandtTransfer : JacquetLanglandsTransfer ℤ ℤ (Fin 4) where
  D := definiteSingleDisc 11 (by decide)
  tameLevel := 1
  coprime_disc_tame := by
    rw [discNat_definiteSingleDisc]
    exact Nat.coprime_one_right 11
  glHecke := level11NewformEigen
  quatHecke := level11NewformEigen
  transferHom := RingHom.id ℤ
  map_hecke _ := rfl

/-- Modulo `ℓ = 3`, the eigensystem of `f_{11a}` is strictly non-Eisenstein (`a₂ ≡ 1 ≠ 0`). -/
theorem level11_isNonEisensteinSystem_mod3 :
    IsNonEisensteinSystem level11EisensteinTrace
      (fun i => (level11NewformEigen i : ZMod 3)) := by
  refine ⟨0, ?_⟩
  decide

/-- Modulo `ℓ = 7`, the eigensystem of `f_{11a}` is strictly non-Eisenstein (`a₂ ≡ 5 ≠ 3`). -/
theorem level11_isNonEisensteinSystem_mod7 :
    IsNonEisensteinSystem level11EisensteinTrace
      (fun i => (level11NewformEigen i : ZMod 7)) := by
  refine ⟨0, ?_⟩
  decide

private lemma isMaximal_span_prime_int {p : ℕ} (hp : Nat.Prime p) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-- Modulo `ℓ = 3`, the maximal ideal `(3) ⊂ ℤ` is non-Eisenstein for `f_{11a}`. -/
theorem level11_isNonEisensteinIdeal_mod3 :
    IsNonEisensteinIdeal level11BrandtTransfer.quatHecke level11EisensteinTrace
      (Ideal.span ({(3 : ℤ)} : Set ℤ)) := by
  refine ⟨isMaximal_span_prime_int (by decide), 0, ?_⟩
  rw [Ideal.mem_span_singleton]
  change ¬ ((3 : ℤ) ∣ (-2 - 3))
  omega

/-- Modulo `ℓ = 7`, the maximal ideal `(7) ⊂ ℤ` is non-Eisenstein for `f_{11a}`. -/
theorem level11_isNonEisensteinIdeal_mod7 :
    IsNonEisensteinIdeal level11BrandtTransfer.quatHecke level11EisensteinTrace
      (Ideal.span ({(7 : ℤ)} : Set ℤ)) := by
  refine ⟨isMaximal_span_prime_int (by decide), 0, ?_⟩
  rw [Ideal.mem_span_singleton]
  change ¬ ((7 : ℤ) ∣ (-2 - 3))
  omega

/-- Mazur's `ℓ = 5` Eisenstein congruence for `f_{11a}`: the maximal ideal `(5) ⊂ ℤ` is
Eisenstein (`a_r ≡ 1 + r (mod 5)` for `r ∈ {2, 3, 5, 7}`). -/
theorem level11_isEisensteinIdeal_mod5 :
    IsEisensteinIdeal level11BrandtTransfer.quatHecke level11EisensteinTrace
      (Ideal.span ({(5 : ℤ)} : Set ℤ)) := by
  intro i
  rw [Ideal.mem_span_singleton]
  fin_cases i
  · exact ⟨-1, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨-2, by decide⟩

/-- Ribet level-raising congruence at `q = 7, ℓ = 3` for `f_{11a}`: `a₇ = -2 ≡ -(7 + 1) (mod 3)`. -/
theorem level11_levelRaisingCongruence_seven_mod3 :
    (level11NewformEigen 3 : ZMod 3) = -((7 + 1 : ℤ) : ZMod 3) := by
  decide

/-- Dual local `3`-divisibility at `(p, q) = (11, 7)`: `3` divides the supercuspidal torus order
`|NormOneTorusFp 11 2| = 12` at `p = 11` and the split Nebentypus order `|(ZMod 7)ˣ| = 6` at
`q = 7`. -/
theorem level11_torus_and_split_three_dvd :
    3 ∣ Fintype.card (NormOneTorusFp 11 2) ∧ 3 ∣ Fintype.card (ZMod 7)ˣ := by
  constructor
  · rw [card_normOneTorusFp_eleven]
    decide
  · decide

/-- Level-`77` Ribet Shimura-curve witness (`D = indefinitePairDisc 11 7`, tame level `M = 2`)
embedding the `77`-new Hecke ring `ℤ` into `ℤ[X]` via `Polynomial.C`. -/
noncomputable def level77ShimuraTransfer : JacquetLanglandsTransfer ℤ[X] ℤ (Fin 4) where
  D := indefinitePairDisc 11 7 (by decide) (by decide) (by decide)
  tameLevel := 2
  coprime_disc_tame := by
    rw [discNat_indefinitePairDisc]
    decide
  glHecke i := Polynomial.C (level11NewformEigen i)
  quatHecke := level11NewformEigen
  transferHom := Polynomial.C
  map_hecke _ := rfl

/-- On `level11BrandtTransfer`, the mod-`3` reduction of `f_{11a}` occurs in `quatHecke`. -/
theorem level11_occursInHecke_mod3 :
    OccursInHecke level11BrandtTransfer.quatHecke (fun i => (level11NewformEigen i : ZMod 3)) :=
  ⟨Int.castRingHom (ZMod 3), fun _ => rfl⟩

/-- On `level77ShimuraTransfer`, the mod-`3` reduction of `f_{11a}` occurs as a non-Eisenstein
eigensystem in both `𝕋_B` and `level77ShimuraTransfer.dNewSubring`. -/
theorem level77_occursNonEisenstein_mod3 :
    OccursInHecke level77ShimuraTransfer.dNewHecke
        (fun i => (level11NewformEigen i : ZMod 3)) ∧
      IsNonEisensteinSystem level11EisensteinTrace
        (fun i => (level11NewformEigen i : ZMod 3)) := by
  rw [← level77ShimuraTransfer.nonEisensteinSystem_iff_jacquetLanglands Polynomial.C_injective]
  refine ⟨⟨Int.castRingHom (ZMod 3), fun _ => rfl⟩, level11_isNonEisensteinSystem_mod3⟩

/-- Surjective non-injective transfer `ℤ × ℤ →+* ℤ` illustrating necessity of `Injective` (or
`ker(transferHom) ≤ ker(φ)`) in `eigensystem_iff_jacquetLanglands`. -/
def brandtKernelSharpnessTransfer : JacquetLanglandsTransfer ℤ (ℤ × ℤ) Unit where
  D := definiteSingleDisc 11 (by decide)
  tameLevel := 1
  coprime_disc_tame := by
    rw [discNat_definiteSingleDisc]
    exact Nat.coprime_one_right 11
  glHecke _ := 2
  quatHecke _ := (2, 0)
  transferHom := RingHom.fst ℤ ℤ
  map_hecke _ := rfl

/-- Second concrete Eisenstein ideal witness: `(2) ⊆ ℤ` is Eisenstein for
`brandtKernelSharpnessTransfer.glHecke` relative to constant Eisenstein trace `2`. -/
theorem brandtKernelSharpness_isEisensteinIdeal_mod2 :
    IsEisensteinIdeal brandtKernelSharpnessTransfer.glHecke (fun _ => 2)
      (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
  intro _
  simp [brandtKernelSharpnessTransfer]

/-- Kernel sharpness counterexample: when `transferHom` is not injective, the second-factor
eigensystem `() ↦ 0 : ZMod 3` occurs in `𝕋_B = ℤ × ℤ` yet fails to occur in `dNewSubring`. -/
theorem brandtKernelSharpness_counterexample :
    OccursInHecke brandtKernelSharpnessTransfer.quatHecke (fun _ : Unit => (0 : ZMod 3)) ∧
      ¬ OccursInHecke brandtKernelSharpnessTransfer.dNewHecke (fun _ : Unit => (0 : ZMod 3)) := by
  constructor
  · refine ⟨(Int.castRingHom (ZMod 3)).comp (RingHom.snd ℤ ℤ), ?_⟩
    intro u
    cases u
    rfl
  · rintro ⟨φ, hφ⟩
    have h2 : φ (brandtKernelSharpnessTransfer.dNewHecke ()) = 0 := hφ ()
    have hd : brandtKernelSharpnessTransfer.dNewHecke () = 2 := by
      ext
      rfl
    rw [hd, map_ofNat] at h2
    revert h2
    decide

/-- Injective non-surjective transfer `ℤ →+* ℚ` illustrating necessity of `Surjective` in
`isMaximal_pullbackMaximalIdeal`. -/
def nonsurjectivePullbackTransfer : JacquetLanglandsTransfer ℚ ℤ Unit where
  D := splitGL2Disc
  tameLevel := 1
  coprime_disc_tame := by simp
  glHecke _ := 1
  quatHecke _ := 1
  transferHom := Int.castRingHom ℚ
  map_hecke _ := rfl

/-- Surjectivity sharpness counterexample: `(⊥ : Ideal ℚ)` is maximal in `ℚ`, yet its pullback
`pullbackMaximalIdeal ⊥ = (⊥ : Ideal ℤ)` along `ℤ ↪ ℚ` fails to be maximal in `ℤ`. -/
theorem nonsurjectivePullback_not_isMaximal :
    (⊥ : Ideal ℚ).IsMaximal ∧
      ¬ (nonsurjectivePullbackTransfer.pullbackMaximalIdeal (⊥ : Ideal ℚ)).IsMaximal := by
  refine ⟨Ideal.bot_isMaximal, ?_⟩
  intro hmax
  have hbot : nonsurjectivePullbackTransfer.pullbackMaximalIdeal (⊥ : Ideal ℚ) = (⊥ : Ideal ℤ) := by
    ext n
    simp [JacquetLanglandsTransfer.pullbackMaximalIdeal, nonsurjectivePullbackTransfer]
  rw [hbot] at hmax
  let I2 : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
  have hne_top : I2 ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    omega
  have hbot_eq : (⊥ : Ideal ℤ) = I2 := hmax.eq_of_le hne_top bot_le
  have hmem2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [hbot_eq]
    exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [Ideal.mem_bot] at hmem2
  omega

end NumberTheory.GaloisRepresentations.JacquetLanglandsSwitch
