module

public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity

/-!
# Atkin–Lehner Partial Dualization, Scaled Inverse Gram Matrices, and Lattice Characters

This module develops Atkin–Lehner partial dualization of integral symmetric lattices over `ℚ`,
scaled adjugate inverse Gram matrices and their bridge to `TauCeti.IntegralLattice.level`,
lower/upper-triangular determinant and adjugate certificates over domains, and quadratic Kronecker
characters of integral lattices and Gram matrices:

1. **Prime-divisor-supported localization and partial dualization**:
   `Nat.IsPrimeDivisorSupported d k`
   characterizes positive multipliers `k` whose prime factors all divide `d`, inducing the localized
   `ℤ`-submodule `Submodule.localizeAtPrimes d M`, the partial dualization operator
   `TauCeti.IntegralLattice.partialDualAt L d M = L.dualCarrier ⊓ Submodule.localizeAtPrimes d M`,
   and the Atkin–Lehner partial dual carrier `TauCeti.IntegralLattice.partialDualCarrier L d`,
   satisfying the multiplicative composition law
   `L.partialDualAt d₂ (L.partialDualCarrier d₁) = L.partialDualCarrier (d₁ * d₂)`.
2. **Level multiples and scaled inverse Gram matrices**: `Matrix.IsLevelMultiple S N` and
   `Matrix.scaledInverseGram S N` give an integral-matrix criterion for `(N : ℚ) • S⁻¹` to be
   integral with even diagonal entries, bridged for every nondegenerate
   `L : TauCeti.IntegralLattice V` and carrier basis `b` via
   `(L.gramMatrix b).IsLevelMultiple N ↔ L.level ∣ N`.
3. **Triangular determinant and adjugate certificates**:
   `Matrix.det_eq_of_isLowerTriangular_mul_isUpperTriangular` and
   `Matrix.adjugate_eq_of_mul_eq_smul_one` certify determinants and adjugates over commutative
   domains without brute-force cofactor expansion.
4. **Quadratic Kronecker characters**: `TauCeti.IntegralLattice.quadraticChar` and
   `Matrix.latticeQuadraticChar`, together with square-factor invariance
   `TauCeti.kroneckerSym_sq_mul_left_of_coprime` and triviality on even half-rank square
   determinants.

## Main declarations

* `Nat.IsPrimeDivisorSupported`, `Nat.exists_mul_isPrimeDivisorSupported`,
  `Nat.isPrimeDivisorSupported_mul_left_iff`, `Nat.isPrimeDivisorSupported_prime_iff`: positive
  integers supported on the prime divisors of `d` and their multiplicative factorization.
* `Submodule.localizeAtPrimes`, `TauCeti.IntegralLattice.partialDualAt`,
  `TauCeti.IntegralLattice.partialDualCarrier`,
  `TauCeti.IntegralLattice.partialDualAt_partialDualCarrier`: prime-divisor localization of
  `ℤ`-submodules, partial dualization of integral lattices, and multiplicative composition.
* `Matrix.IsLevelMultiple`, `Matrix.scaledInverseGram`, `Matrix.mul_scaledInverseGram`,
  `Matrix.scaledInverseGram_mul`, `TauCeti.IntegralLattice.isLevelMultiple_gramMatrix_iff`,
  `TauCeti.IntegralLattice.isLeast_isLevelMultiple_gramMatrix`: level multiples, scaled adjugate
  inverse Gram matrices, and equivalence with `L.level ∣ N`.
* `Matrix.det_eq_of_isLowerTriangular_mul_isUpperTriangular`,
  `Matrix.adjugate_eq_of_mul_eq_smul_one`: triangular determinant and adjugate certificates over
  commutative rings without zero divisors.
* `TauCeti.kroneckerSym_sq_mul_left_of_coprime`, `TauCeti.IntegralLattice.quadraticChar`,
  `Matrix.latticeQuadraticChar`, `TauCeti.IntegralLattice.quadraticChar_eq_one_of_sq`,
  `Matrix.latticeQuadraticChar_eq_one_of_sq`: quadratic Kronecker characters and triviality for
  square determinants at even half-rank.
-/

@[expose] public section

open scoped Matrix

/-! ### Prime-divisor-supported multipliers -/

namespace Nat

/-- A natural number `k` is supported on the prime divisors of `d` if `0 < k` and every prime
divisor of `k` divides `d`. -/
def IsPrimeDivisorSupported (d k : ℕ) : Prop :=
  0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∣ d

/-- Defining formula for `Nat.IsPrimeDivisorSupported`. -/
theorem isPrimeDivisorSupported_def (d k : ℕ) :
    IsPrimeDivisorSupported d k = (0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∣ d) := rfl

/-- Unfolding characterization of `Nat.IsPrimeDivisorSupported`. -/
@[simp, grind =]
theorem isPrimeDivisorSupported_iff {d k : ℕ} :
    IsPrimeDivisorSupported d k ↔ 0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∣ d :=
  Iff.rfl

/-- Every prime-divisor-supported multiplier is strictly positive. -/
theorem IsPrimeDivisorSupported.pos {d k : ℕ} (hk : IsPrimeDivisorSupported d k) : 0 < k := hk.1

/-- Every prime dividing a `d`-supported multiplier `k` divides `d`. -/
theorem IsPrimeDivisorSupported.dvd_of_prime_dvd {d k p : ℕ}
    (hk : IsPrimeDivisorSupported d k) (hp : p.Prime) (hpk : p ∣ k) : p ∣ d :=
  hk.2 p hp hpk

/-- `1` is supported on the prime divisors of every `d : ℕ`. -/
theorem isPrimeDivisorSupported_one_right (d : ℕ) : IsPrimeDivisorSupported d 1 :=
  ⟨Nat.one_pos, fun _ hp hdvd ↦ False.elim (hp.not_dvd_one hdvd)⟩

/-- `0` is never supported on the prime divisors of any `d : ℕ`. -/
theorem not_isPrimeDivisorSupported_zero_right (d : ℕ) : ¬ IsPrimeDivisorSupported d 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- A natural number `k` is supported on the prime divisors of `1` if and only if `k = 1`. -/
@[grind =]
theorem isPrimeDivisorSupported_one_left_iff {k : ℕ} :
    IsPrimeDivisorSupported 1 k ↔ k = 1 := by
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_contra hk1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hk1
    exact hp.not_dvd_one (hk.dvd_of_prime_dvd hp hdvd)
  · rintro rfl
    exact isPrimeDivisorSupported_one_right 1

/-- Multiplicativity of `Nat.IsPrimeDivisorSupported` across both arguments. -/
theorem IsPrimeDivisorSupported.mul {d₁ d₂ k₁ k₂ : ℕ}
    (h₁ : IsPrimeDivisorSupported d₁ k₁) (h₂ : IsPrimeDivisorSupported d₂ k₂) :
    IsPrimeDivisorSupported (d₁ * d₂) (k₁ * k₂) := by
  refine ⟨mul_pos h₁.pos h₂.pos, fun p hp hdvd ↦ ?_⟩
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact dvd_mul_of_dvd_left (h₁.dvd_of_prime_dvd hp h) d₂
  · exact dvd_mul_of_dvd_right (h₂.dvd_of_prime_dvd hp h) d₁

/-- The product of two multipliers supported on the prime divisors of `d` is again supported on the
prime divisors of `d`. -/
theorem IsPrimeDivisorSupported.mul_same {d k₁ k₂ : ℕ}
    (h₁ : IsPrimeDivisorSupported d k₁) (h₂ : IsPrimeDivisorSupported d k₂) :
    IsPrimeDivisorSupported d (k₁ * k₂) := by
  refine ⟨mul_pos h₁.pos h₂.pos, fun p hp hdvd ↦ ?_⟩
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact h₁.dvd_of_prime_dvd hp h
  · exact h₂.dvd_of_prime_dvd hp h

/-- Every multiplier `k` supported on primes dividing `d₁ * d₂` factors as `k = k₁ * k₂` with `k₁`
supported on primes dividing `d₁` and `k₂` supported on primes dividing `d₂`. -/
theorem exists_mul_isPrimeDivisorSupported {d₁ d₂ k : ℕ}
    (hk : IsPrimeDivisorSupported (d₁ * d₂) k) :
    ∃ k₁ k₂ : ℕ, k = k₁ * k₂ ∧
      IsPrimeDivisorSupported d₁ k₁ ∧ IsPrimeDivisorSupported d₂ k₂ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, 1, rfl, isPrimeDivisorSupported_one_right d₁,
        isPrimeDivisorSupported_one_right d₂⟩
    · obtain ⟨p, hp, k', rfl⟩ := Nat.exists_prime_and_dvd hk1
      have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left hk.pos
      have hk'_lt : k' < p * k' := by
        have hp2 := hp.two_le
        nlinarith
      have hk'_supp : IsPrimeDivisorSupported (d₁ * d₂) k' :=
        ⟨hk'_pos, fun q hq hqk' ↦ hk.dvd_of_prime_dvd hq (dvd_mul_of_dvd_right hqk' p)⟩
      obtain ⟨k₁', k₂', hk'_eq, h₁', h₂'⟩ := ih k' hk'_lt hk'_supp
      rcases hp.dvd_mul.mp (hk.dvd_of_prime_dvd hp (dvd_mul_right p k')) with hp₁ | hp₂
      · refine ⟨p * k₁', k₂', by rw [hk'_eq]; ring, ?_, h₂'⟩
        exact IsPrimeDivisorSupported.mul_same ⟨hp.pos, fun _ hq hqp ↦
          ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one ▸ hp₁⟩ h₁'
      · refine ⟨k₁', p * k₂', by rw [hk'_eq]; ring, h₁', ?_⟩
        exact IsPrimeDivisorSupported.mul_same ⟨hp.pos, fun _ hq hqp ↦
          ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one ▸ hp₂⟩ h₂'

/-- `k` is supported on primes dividing `d₁ * d₂` if and only if it factors into multipliers
supported on primes dividing `d₁` and `d₂`. -/
theorem isPrimeDivisorSupported_mul_left_iff {d₁ d₂ k : ℕ} :
    IsPrimeDivisorSupported (d₁ * d₂) k ↔
      ∃ k₁ k₂ : ℕ, k = k₁ * k₂ ∧
        IsPrimeDivisorSupported d₁ k₁ ∧ IsPrimeDivisorSupported d₂ k₂ :=
  ⟨exists_mul_isPrimeDivisorSupported, fun ⟨_, _, hk, h₁, h₂⟩ ↦ hk ▸ h₁.mul h₂⟩

/-- For a prime `p`, `k` is supported on prime divisors of `p` if and only if `k = p ^ e` for some
`e : ℕ`. -/
theorem isPrimeDivisorSupported_prime_iff {p k : ℕ} (hp : p.Prime) :
    IsPrimeDivisorSupported p k ↔ ∃ e : ℕ, k = p ^ e := by
  constructor
  · intro hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk1 : k = 1
      · exact ⟨0, by rw [hk1, pow_zero]⟩
      · obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hk1
        have hqp : q = p :=
          ((Nat.dvd_prime hp).mp (hk.dvd_of_prime_dvd hq hdvd)).resolve_left hq.ne_one
        subst hqp
        obtain ⟨k', rfl⟩ := hdvd
        have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left hk.pos
        have hk'_lt : k' < q * k' := by
          have hq2 := hq.two_le
          nlinarith
        have hk'_supp : IsPrimeDivisorSupported q k' :=
          ⟨hk'_pos, fun r hr hrk' ↦ hk.dvd_of_prime_dvd hr (dvd_mul_of_dvd_right hrk' q)⟩
        obtain ⟨e, rfl⟩ := ih k' hk'_lt hk'_supp
        exact ⟨e + 1, by ring⟩
  · rintro ⟨e, rfl⟩
    exact ⟨pow_pos hp.pos e, fun _ hq hqdvd ↦ hq.dvd_of_dvd_pow hqdvd⟩

/-- Positive non-vacuity witness: a multiplier `k > 1` supported on the prime divisors of `d`. -/
theorem exists_nontrivial_isPrimeDivisorSupported :
    ∃ d k : ℕ, 1 < k ∧ IsPrimeDivisorSupported d k :=
  ⟨2, 4, by decide, (isPrimeDivisorSupported_prime_iff Nat.prime_two).mpr ⟨2, rfl⟩⟩

/-- Negative non-tautology witness: positive integers `(d, k)` failing
`Nat.IsPrimeDivisorSupported`. -/
theorem exists_not_isPrimeDivisorSupported :
    ∃ d k : ℕ, 0 < k ∧ ¬ IsPrimeDivisorSupported d k := by
  refine ⟨2, 3, by decide, fun h ↦ ?_⟩
  have h3 := h.dvd_of_prime_dvd Nat.prime_three dvd_rfl
  revert h3
  decide

end Nat

/-! ### Localization of `ℤ`-submodules and Atkin–Lehner partial dualization -/

namespace Submodule

section AddCommGroup

variable {V : Type*} [AddCommGroup V]

/-- The `ℤ`-submodule `M[1/p : p ∣ d]` of `V` consisting of vectors `y : V` sent into `M` by some
multiplier `k : ℕ` supported on the prime divisors of `d`. -/
def localizeAtPrimes (d : ℕ) (M : Submodule ℤ V) : Submodule ℤ V where
  carrier := {y : V | ∃ k : ℕ, Nat.IsPrimeDivisorSupported d k ∧ k • y ∈ M}
  zero_mem' := ⟨1, Nat.isPrimeDivisorSupported_one_right d, by simp⟩
  add_mem' := by
    rintro x y ⟨k₁, hk₁, hx⟩ ⟨k₂, hk₂, hy⟩
    refine ⟨k₁ * k₂, hk₁.mul_same hk₂, ?_⟩
    have hxy : (k₁ * k₂) • (x + y) = k₂ • (k₁ • x) + k₁ • (k₂ • y) := by
      rw [smul_add, mul_smul k₁ k₂ y, mul_comm k₁ k₂, mul_smul k₂ k₁ x]
    rw [hxy]
    exact add_mem (nsmul_mem hx k₂) (nsmul_mem hy k₁)
  smul_mem' := by
    rintro c x ⟨k, hk, hx⟩
    refine ⟨k, hk, ?_⟩
    have hkc : k • (c • x) = c • (k • x) := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, mul_comm, ← smul_smul]
    rw [hkc]
    exact M.smul_mem c hx

/-- Underlying set formula for `Submodule.localizeAtPrimes`. -/
theorem localizeAtPrimes_def (d : ℕ) (M : Submodule ℤ V) :
    (localizeAtPrimes d M : Set V) =
      {y : V | ∃ k : ℕ, Nat.IsPrimeDivisorSupported d k ∧ k • y ∈ M} := rfl

/-- Membership characterization of `Submodule.localizeAtPrimes`. -/
@[simp, grind =]
theorem mem_localizeAtPrimes_iff {d : ℕ} {M : Submodule ℤ V} {y : V} :
    y ∈ localizeAtPrimes d M ↔ ∃ k : ℕ, Nat.IsPrimeDivisorSupported d k ∧ k • y ∈ M :=
  Iff.rfl

/-- Every `ℤ`-submodule is contained in its localization `localizeAtPrimes d M`. -/
theorem le_localizeAtPrimes (d : ℕ) (M : Submodule ℤ V) : M ≤ localizeAtPrimes d M :=
  fun y hy ↦ ⟨1, Nat.isPrimeDivisorSupported_one_right d, by simpa using hy⟩

/-- Monotonicity of `Submodule.localizeAtPrimes` in the submodule argument. -/
theorem localizeAtPrimes_mono {d : ℕ} {M₁ M₂ : Submodule ℤ V} (h : M₁ ≤ M₂) :
    localizeAtPrimes d M₁ ≤ localizeAtPrimes d M₂ :=
  fun _ ⟨k, hk, hy⟩ ↦ ⟨k, hk, h hy⟩

/-- Localizing at `d = 1` leaves every `ℤ`-submodule unchanged. -/
@[simp, grind =]
theorem localizeAtPrimes_one (M : Submodule ℤ V) : localizeAtPrimes 1 M = M := by
  refine le_antisymm (fun y hy ↦ ?_) (le_localizeAtPrimes 1 M)
  obtain ⟨k, hk, hky⟩ := mem_localizeAtPrimes_iff.mp hy
  rw [Nat.isPrimeDivisorSupported_one_left_iff.mp hk, one_smul] at hky
  exact hky

/-- At a prime `p`, membership in `localizeAtPrimes p M` is witnessed by powers `p ^ e`. -/
theorem mem_localizeAtPrimes_prime_iff {p : ℕ} (hp : p.Prime) {M : Submodule ℤ V} {y : V} :
    y ∈ localizeAtPrimes p M ↔ ∃ e : ℕ, (p ^ e) • y ∈ M := by
  simp only [mem_localizeAtPrimes_iff, Nat.isPrimeDivisorSupported_prime_iff hp]
  exact ⟨fun ⟨_, ⟨e, rfl⟩, h⟩ ↦ ⟨e, h⟩, fun ⟨e, h⟩ ↦ ⟨p ^ e, ⟨e, rfl⟩, h⟩⟩

/-- Iterated prime-divisor localization composes multiplicatively. -/
@[simp, grind =]
theorem localizeAtPrimes_localizeAtPrimes (d₁ d₂ : ℕ) (M : Submodule ℤ V) :
    localizeAtPrimes d₂ (localizeAtPrimes d₁ M) = localizeAtPrimes (d₁ * d₂) M := by
  ext y
  simp only [mem_localizeAtPrimes_iff]
  constructor
  · rintro ⟨k₂, hk₂, k₁, hk₁, hk₁₂⟩
    exact ⟨k₁ * k₂, hk₁.mul hk₂, by simpa [mul_smul] using hk₁₂⟩
  · rintro ⟨k, hk, hky⟩
    obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := Nat.exists_mul_isPrimeDivisorSupported hk
    exact ⟨k₂, hk₂, k₁, hk₁, by simpa [mul_smul] using hky⟩

end AddCommGroup

end Submodule

namespace TauCeti.IntegralLattice

section PartialDual

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The partial dualization operator `L.dualCarrier ⊓ Submodule.localizeAtPrimes d M` intersecting
the dual lattice `Lᵛ` with the localization of `M` at primes dividing `d`. -/
def partialDualAt (L : IntegralLattice V) (d : ℕ) (M : Submodule ℤ V) : Submodule ℤ V :=
  L.dualCarrier ⊓ Submodule.localizeAtPrimes d M

/-- Defining formula for `TauCeti.IntegralLattice.partialDualAt`. -/
theorem partialDualAt_def (L : IntegralLattice V) (d : ℕ) (M : Submodule ℤ V) :
    L.partialDualAt d M = L.dualCarrier ⊓ Submodule.localizeAtPrimes d M := rfl

/-- Membership characterization of `TauCeti.IntegralLattice.partialDualAt`. -/
@[simp, grind =]
theorem mem_partialDualAt_iff {L : IntegralLattice V} {d : ℕ} {M : Submodule ℤ V} {y : V} :
    y ∈ L.partialDualAt d M ↔
      y ∈ L.dualCarrier ∧ ∃ k : ℕ, Nat.IsPrimeDivisorSupported d k ∧ k • y ∈ M := by
  rw [partialDualAt_def, Submodule.mem_inf, Submodule.mem_localizeAtPrimes_iff]

/-- The Atkin–Lehner partial dual carrier `L^{\#, d} = Lᵛ ⊓ L[1/p : p ∣ d]`. -/
def partialDualCarrier (L : IntegralLattice V) (d : ℕ) : Submodule ℤ V :=
  L.partialDualAt d L.carrier

/-- Defining formula for `TauCeti.IntegralLattice.partialDualCarrier`. -/
theorem partialDualCarrier_def (L : IntegralLattice V) (d : ℕ) :
    L.partialDualCarrier d = L.partialDualAt d L.carrier := rfl

/-- Membership characterization of `TauCeti.IntegralLattice.partialDualCarrier`. -/
@[simp, grind =]
theorem mem_partialDualCarrier_iff {L : IntegralLattice V} {d : ℕ} {y : V} :
    y ∈ L.partialDualCarrier d ↔
      y ∈ L.dualCarrier ∧ ∃ k : ℕ, Nat.IsPrimeDivisorSupported d k ∧ k • y ∈ L.carrier := by
  rw [partialDualCarrier_def, mem_partialDualAt_iff]

/-- Every integral lattice is contained in its Atkin–Lehner partial dual
`L.partialDualCarrier d`. -/
theorem carrier_le_partialDualCarrier (L : IntegralLattice V) (d : ℕ) :
    L.carrier ≤ L.partialDualCarrier d := by
  rw [partialDualCarrier_def, partialDualAt_def]
  exact le_inf L.le_dualCarrier (Submodule.le_localizeAtPrimes d L.carrier)

/-- Every Atkin–Lehner partial dual `L.partialDualCarrier d` is contained in `L.dualCarrier`. -/
theorem partialDualCarrier_le_dualCarrier (L : IntegralLattice V) (d : ℕ) :
    L.partialDualCarrier d ≤ L.dualCarrier := by
  rw [partialDualCarrier_def, partialDualAt_def]
  exact inf_le_left

/-- Partial dualization at `d = 1` recovers `L.carrier`. -/
@[simp, grind =]
theorem partialDualCarrier_one (L : IntegralLattice V) :
    L.partialDualCarrier 1 = L.carrier := by
  rw [partialDualCarrier_def, partialDualAt_def, Submodule.localizeAtPrimes_one,
    inf_eq_right.mpr L.le_dualCarrier]

/-- Prime specialization: for prime `p`, `y ∈ L.partialDualCarrier p` iff `y ∈ L.dualCarrier` and
`(p ^ e) • y ∈ L.carrier` for some `e : ℕ`. -/
theorem mem_partialDualCarrier_prime_iff (L : IntegralLattice V) {p : ℕ} (hp : p.Prime) {y : V} :
    y ∈ L.partialDualCarrier p ↔ y ∈ L.dualCarrier ∧ ∃ e : ℕ, (p ^ e) • y ∈ L.carrier := by
  rw [partialDualCarrier_def, partialDualAt_def, Submodule.mem_inf,
    Submodule.mem_localizeAtPrimes_prime_iff hp]

/-- Multiplicative composition law for Atkin–Lehner partial dualization:
`L.partialDualAt d₂ (L.partialDualCarrier d₁) = L.partialDualCarrier (d₁ * d₂)`. -/
@[simp, grind =]
theorem partialDualAt_partialDualCarrier (L : IntegralLattice V) (d₁ d₂ : ℕ) :
    L.partialDualAt d₂ (L.partialDualCarrier d₁) = L.partialDualCarrier (d₁ * d₂) := by
  ext y
  simp only [mem_partialDualAt_iff, mem_partialDualCarrier_iff]
  constructor
  · rintro ⟨hy, k₂, hk₂, _, k₁, hk₁, hk₁₂⟩
    exact ⟨hy, k₁ * k₂, hk₁.mul hk₂, by simpa [mul_smul] using hk₁₂⟩
  · rintro ⟨hy, k, hk, hky⟩
    obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := Nat.exists_mul_isPrimeDivisorSupported hk
    exact ⟨hy, k₂, hk₂, nsmul_mem hy k₂, k₁, hk₁, by simpa [mul_smul] using hky⟩

/-- Unfolded form of the multiplicative composition law on `L.carrier`. -/
theorem partialDualAt_partialDualAt_carrier (L : IntegralLattice V) (d₁ d₂ : ℕ) :
    L.partialDualAt d₂ (L.partialDualAt d₁ L.carrier) = L.partialDualCarrier (d₁ * d₂) := by
  rw [← partialDualCarrier_def, partialDualAt_partialDualCarrier]

end PartialDual

end TauCeti.IntegralLattice

/-! ### Level multiples, scaled inverse Gram matrices, and triangular certificates -/

namespace Matrix

section LevelMultiple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A natural number `N` is a level multiple of `S : Matrix ι ι ℤ` if `S.det` divides every entry
of `(N : ℤ) • S.adjugate` and `2 * S.det` divides every diagonal entry of `(N : ℤ) • S.adjugate`. -/
def IsLevelMultiple (S : Matrix ι ι ℤ) (N : ℕ) : Prop :=
  (∀ i j : ι, S.det ∣ (N : ℤ) * S.adjugate i j) ∧
    ∀ i : ι, (2 * S.det) ∣ (N : ℤ) * S.adjugate i i

/-- Defining formula for `Matrix.IsLevelMultiple`. -/
theorem isLevelMultiple_def (S : Matrix ι ι ℤ) (N : ℕ) :
    S.IsLevelMultiple N =
      ((∀ i j : ι, S.det ∣ (N : ℤ) * S.adjugate i j) ∧
        ∀ i : ι, (2 * S.det) ∣ (N : ℤ) * S.adjugate i i) := rfl

/-- Unfolding characterization of `Matrix.IsLevelMultiple`. -/
@[simp, grind =]
theorem isLevelMultiple_iff {S : Matrix ι ι ℤ} {N : ℕ} :
    S.IsLevelMultiple N ↔
      (∀ i j : ι, S.det ∣ (N : ℤ) * S.adjugate i j) ∧
        ∀ i : ι, (2 * S.det) ∣ (N : ℤ) * S.adjugate i i :=
  Iff.rfl

/-- If `N` is a level multiple of `S`, then `S.det` divides `(N : ℤ) * S.adjugate i j`. -/
theorem IsLevelMultiple.dvd_entry {S : Matrix ι ι ℤ} {N : ℕ}
    (hN : S.IsLevelMultiple N) (i j : ι) : S.det ∣ (N : ℤ) * S.adjugate i j :=
  hN.1 i j

/-- If `N` is a level multiple of `S`, then `2 * S.det` divides `(N : ℤ) * S.adjugate i i`. -/
theorem IsLevelMultiple.two_det_dvd_diag {S : Matrix ι ι ℤ} {N : ℕ}
    (hN : S.IsLevelMultiple N) (i : ι) : (2 * S.det) ∣ (N : ℤ) * S.adjugate i i :=
  hN.2 i

/-- `0` is trivially a level multiple of every integer matrix `S`. -/
theorem isLevelMultiple_zero (S : Matrix ι ι ℤ) : S.IsLevelMultiple 0 := by
  simp [isLevelMultiple_iff]

/-- The set of level multiples of `S` is closed under addition. -/
theorem IsLevelMultiple.add {S : Matrix ι ι ℤ} {A B : ℕ}
    (hA : S.IsLevelMultiple A) (hB : S.IsLevelMultiple B) :
    S.IsLevelMultiple (A + B) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Nat.cast_add, add_mul]
    exact dvd_add (hA.dvd_entry i j) (hB.dvd_entry i j)
  · rw [Nat.cast_add, add_mul]
    exact dvd_add (hA.two_det_dvd_diag i) (hB.two_det_dvd_diag i)

/-- Every natural multiple of a level multiple of `S` is again a level multiple of `S`. -/
theorem IsLevelMultiple.mul_right {S : Matrix ι ι ℤ} {N : ℕ}
    (hN : S.IsLevelMultiple N) (k : ℕ) :
    S.IsLevelMultiple (N * k) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [show ((N * k : ℕ) : ℤ) * S.adjugate i j = (k : ℤ) * ((N : ℤ) * S.adjugate i j) by
      push_cast; ring]
    exact dvd_mul_of_dvd_right (hN.dvd_entry i j) _
  · rw [show ((N * k : ℕ) : ℤ) * S.adjugate i i = (k : ℤ) * ((N : ℤ) * S.adjugate i i) by
      push_cast; ring]
    exact dvd_mul_of_dvd_right (hN.two_det_dvd_diag i) _

/-- The remainder `A % B` of two level multiples of `S` is again a level multiple of `S`. -/
theorem IsLevelMultiple.mod {S : Matrix ι ι ℤ} {A B : ℕ}
    (hA : S.IsLevelMultiple A) (hB : S.IsLevelMultiple B) :
    S.IsLevelMultiple (A % B) := by
  have hdiv (c : ℤ) :
      ((A % B : ℕ) : ℤ) * c = (A : ℤ) * c - ((A / B : ℕ) : ℤ) * ((B : ℤ) * c) := by
    have hABZ : (B : ℤ) * (A / B : ℕ) + (A % B : ℕ) = A := by exact_mod_cast Nat.div_add_mod A B
    linear_combination hABZ * c
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [hdiv]
    exact dvd_sub (hA.dvd_entry i j) (dvd_mul_of_dvd_right (hB.dvd_entry i j) _)
  · rw [hdiv]
    exact dvd_sub (hA.two_det_dvd_diag i) (dvd_mul_of_dvd_right (hB.two_det_dvd_diag i) _)

/-- Twice the absolute determinant `2 * S.det.natAbs` is always a level multiple of `S`. -/
theorem isLevelMultiple_two_mul_natAbs_det (S : Matrix ι ι ℤ) :
    S.IsLevelMultiple (2 * S.det.natAbs) := by
  obtain ⟨u, hu⟩ : S.det ∣ (S.det.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
  refine ⟨fun i j ↦ ⟨2 * u * S.adjugate i j, ?_⟩, fun i ↦ ⟨u * S.adjugate i i, ?_⟩⟩ <;>
    (rw [Nat.cast_mul, Nat.cast_ofNat, hu]; ring)

/-- Characterization of `Matrix.IsLevelMultiple` using explicit determinant and adjugate values. -/
theorem IsLevelMultiple.iff_of_det_eq_and_adjugate_eq
    {S A : Matrix ι ι ℤ} {d : ℤ} (hdet : S.det = d) (hadj : S.adjugate = A) (N : ℕ) :
    S.IsLevelMultiple N ↔
      (∀ i j : ι, d ∣ (N : ℤ) * A i j) ∧ ∀ i : ι, (2 * d) ∣ (N : ℤ) * A i i := by
  rw [isLevelMultiple_iff, hdet, hadj]

/-- The scaled adjugate inverse Gram matrix `Matrix.of fun i j ↦ ((N : ℤ) * S.adjugate i j) / S.det`
representing `N • S⁻¹` over `ℤ` when `S.IsLevelMultiple N`. -/
def scaledInverseGram (S : Matrix ι ι ℤ) (N : ℕ) : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ ((N : ℤ) * S.adjugate i j) / S.det

/-- Defining formula for `Matrix.scaledInverseGram`. -/
theorem scaledInverseGram_def (S : Matrix ι ι ℤ) (N : ℕ) :
    S.scaledInverseGram N = Matrix.of fun i j ↦ ((N : ℤ) * S.adjugate i j) / S.det := rfl

/-- Entrywise evaluation of `Matrix.scaledInverseGram`. -/
@[simp, grind =]
theorem scaledInverseGram_apply (S : Matrix ι ι ℤ) (N : ℕ) (i j : ι) :
    S.scaledInverseGram N i j = ((N : ℤ) * S.adjugate i j) / S.det := rfl

/-- When `N` is a level multiple of `S`, `S.det • S.scaledInverseGram N = (N : ℤ) • S.adjugate`. -/
theorem det_smul_scaledInverseGram {S : Matrix ι ι ℤ} {N : ℕ} (hN : S.IsLevelMultiple N) :
    S.det • S.scaledInverseGram N = (N : ℤ) • S.adjugate := by
  ext i j
  simp only [Matrix.smul_apply, scaledInverseGram_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' (hN.dvd_entry i j)

/-- Right inverse identity `S * S.scaledInverseGram N = (N : ℤ) • 1` when `S.det ≠ 0`. -/
theorem mul_scaledInverseGram {S : Matrix ι ι ℤ} (hdet : S.det ≠ 0)
    {N : ℕ} (hN : S.IsLevelMultiple N) :
    S * S.scaledInverseGram N = (N : ℤ) • 1 := by
  ext i j
  have h1 : S.det • (S * S.scaledInverseGram N) = S.det • ((N : ℤ) • (1 : Matrix ι ι ℤ)) := by
    rw [← Matrix.mul_smul, det_smul_scaledInverseGram hN, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, mul_comm, ← smul_smul]
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet hij

/-- Left inverse identity `S.scaledInverseGram N * S = (N : ℤ) • 1` when `S.det ≠ 0`. -/
theorem scaledInverseGram_mul {S : Matrix ι ι ℤ} (hdet : S.det ≠ 0)
    {N : ℕ} (hN : S.IsLevelMultiple N) :
    S.scaledInverseGram N * S = (N : ℤ) • 1 := by
  ext i j
  have h1 : S.det • (S.scaledInverseGram N * S) = S.det • ((N : ℤ) • (1 : Matrix ι ι ℤ)) := by
    rw [← Matrix.smul_mul, det_smul_scaledInverseGram hN, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, mul_comm, ← smul_smul]
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet hij

/-- If `S` is symmetric, then `S.scaledInverseGram N` is symmetric. -/
theorem IsSymm.scaledInverseGram {S : Matrix ι ι ℤ} (hS : S.IsSymm) (N : ℕ) :
    (S.scaledInverseGram N).IsSymm := by
  have hadj : S.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hS.eq]
  ext i j
  simp only [Matrix.transpose_apply, scaledInverseGram_apply, hadj.apply i j]

/-- If `S.det ≠ 0` and `S.IsLevelMultiple N`, every diagonal entry of `S.scaledInverseGram N` is
even. -/
theorem IsLevelMultiple.even_scaledInverseGram_diag {S : Matrix ι ι ℤ} (hdet : S.det ≠ 0)
    {N : ℕ} (hN : S.IsLevelMultiple N) (i : ι) :
    Even (S.scaledInverseGram N i i) := by
  obtain ⟨k, hk⟩ := hN.two_det_dvd_diag i
  refine ⟨k, ?_⟩
  have hdiv : S.det * S.scaledInverseGram N i i = (N : ℤ) * S.adjugate i i :=
    congrFun (congrFun (det_smul_scaledInverseGram hN) i) i
  refine mul_left_cancel₀ hdet ?_
  linear_combination hdiv + hk

end LevelMultiple

section TriangularCertificates

/-- Determinant certificate via lower- and upper-triangular elimination over a commutative domain:
if `L₀` is lower triangular with `∏ i, L₀ i i ≠ 0`, `U` is upper triangular, `L₀ * T = U`, and
`(∏ i, L₀ i i) * d = ∏ i, U i i`, then `T.det = d`. -/
theorem det_eq_of_isLowerTriangular_mul_isUpperTriangular {ι R : Type*}
    [Fintype ι] [LinearOrder ι] [CommRing R] [NoZeroDivisors R]
    {T L₀ U : Matrix ι ι R} {d : R}
    (hL : L₀.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLT : L₀ * T = U) (hLdet : ∏ i, L₀ i i ≠ 0)
    (hd : (∏ i, L₀ i i) * d = ∏ i, U i i) :
    T.det = d := by
  have h1 : L₀.det * T.det = U.det := by rw [← Matrix.det_mul, hLT]
  rw [Matrix.det_of_isLowerTriangular L₀ hL, Matrix.det_of_isUpperTriangular hU, ← hd] at h1
  exact mul_left_cancel₀ hLdet h1

/-- Adjugate certificate over a commutative domain: if `T.det = d ≠ 0` and `T * A = d • 1`, then
`T.adjugate = A`. -/
theorem adjugate_eq_of_mul_eq_smul_one {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [NoZeroDivisors R]
    {T A : Matrix ι ι R} {d : R}
    (hdet : T.det = d) (hd : d ≠ 0) (hTA : T * A = d • 1) :
    T.adjugate = A := by
  have h1 : T.adjugate * (T * A) = T.adjugate * (d • 1) := congrArg (T.adjugate * ·) hTA
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h1
  ext i j
  exact mul_left_cancel₀ hd (congrFun (congrFun h1.symm i) j)

private lemma det_two_smul_one_fin_two :
    ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = 4 := by
  refine det_eq_of_isLowerTriangular_mul_isUpperTriangular
    (L₀ := (1 : Matrix (Fin 2) (Fin 2) ℤ)) (U := (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
    Matrix.blockTriangular_one
    (fun i j hij ↦ by rw [Matrix.smul_apply, Matrix.blockTriangular_one hij, smul_zero])
    (Matrix.one_mul _) (by simp) ?_
  simp

private lemma adjugate_two_smul_one_fin_two :
    ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).adjugate = (2 : ℤ) • 1 := by
  refine adjugate_eq_of_mul_eq_smul_one det_two_smul_one_fin_two (by omega) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rfl

/-- Positive non-vacuity witness on `Fin 2`: a nonsingular `2 × 2` integer matrix with level
multiple `4`. -/
theorem exists_nontrivial_isLevelMultiple :
    ∃ S : Matrix (Fin 2) (Fin 2) ℤ, S.det ≠ 0 ∧ S.IsLevelMultiple 4 := by
  refine ⟨(2 : ℤ) • 1, by rw [det_two_smul_one_fin_two]; omega, ?_⟩
  rw [IsLevelMultiple.iff_of_det_eq_and_adjugate_eq det_two_smul_one_fin_two
    adjugate_two_smul_one_fin_two]
  refine ⟨fun i j ↦ ?_, fun _ ↦ ⟨1, by simp⟩⟩
  by_cases hij : i = j <;> simp [hij]

/-- Negative non-tautology witness on `Fin 2`: a nonsingular `2 × 2` integer matrix for which `1`
is not a level multiple. -/
theorem exists_not_isLevelMultiple :
    ∃ S : Matrix (Fin 2) (Fin 2) ℤ, S.det ≠ 0 ∧ ¬ S.IsLevelMultiple 1 := by
  refine ⟨(2 : ℤ) • 1, by rw [det_two_smul_one_fin_two]; omega, fun h ↦ ?_⟩
  rw [IsLevelMultiple.iff_of_det_eq_and_adjugate_eq det_two_smul_one_fin_two
    adjugate_two_smul_one_fin_two] at h
  have h0 := h.2 0
  simp at h0

end TriangularCertificates

end Matrix

/-! ### Bridge between `Matrix.IsLevelMultiple` and `TauCeti.IntegralLattice.level` -/

namespace TauCeti.IntegralLattice

section LevelBridge

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (L : IntegralLattice V) [L.IsNondegenerate]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a nondegenerate integral lattice `L` with carrier basis `b`, a natural number `N` is a
level multiple of `L.gramMatrix b` if and only if `L.level ∣ N`. -/
private lemma isLevelMultiple_iff_exists_matrix {S : Matrix ι ι ℤ} (hdet : S.det ≠ 0) (N : ℕ) :
    S.IsLevelMultiple N ↔
      ∃ M : Matrix ι ι ℤ, (∀ i, Even (M i i)) ∧
        M.map (Int.cast : ℤ → ℚ) = ((N : ℤ) : ℚ) • (S.map (Int.cast : ℤ → ℚ))⁻¹ := by
  let Sℚ : Matrix ι ι ℚ := S.map (Int.cast : ℤ → ℚ)
  have hcast_eq (A : Matrix ι ι ℤ) :
      A.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix A := by
    ext i j; rfl
  have hdetℚ : Sℚ.det ≠ 0 := by
    have hcast : Sℚ.det = (S.det : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix S).det = (Int.castRingHom ℚ) S.det
      exact (RingHom.map_det (Int.castRingHom ℚ) S).symm
    rw [hcast]
    exact Int.cast_ne_zero.mpr hdet
  have hunit : IsUnit Sℚ.det := hdetℚ.isUnit
  constructor
  · intro hN
    refine ⟨S.scaledInverseGram N, fun i ↦ hN.even_scaledInverseGram_diag hdet i, ?_⟩
    have hmulℤ : S * S.scaledInverseGram N = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
      Matrix.mul_scaledInverseGram hdet hN
    have hmulℚ : Sℚ * (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ) = ((N : ℤ) : ℚ) • 1 := by
      calc
        Sℚ * (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ)
            = (S * S.scaledInverseGram N).map (Int.cast : ℤ → ℚ) := by
              change S.map (Int.cast : ℤ → ℚ) * (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ) = _
              rw [hcast_eq S, hcast_eq (S.scaledInverseGram N), hcast_eq (S * _), map_mul]
        _ = ((N : ℤ) • (1 : Matrix ι ι ℤ)).map (Int.cast : ℤ → ℚ) := by rw [hmulℤ]
        _ = ((N : ℤ) : ℚ) • (1 : Matrix ι ι ℚ) := by
              ext i j
              simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              by_cases hij : i = j <;> simp [hij]
    calc
      (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ)
          = (Sℚ⁻¹ * Sℚ) * (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ) := by
            rw [Matrix.nonsing_inv_mul Sℚ hunit, Matrix.one_mul]
      _ = Sℚ⁻¹ * (Sℚ * (S.scaledInverseGram N).map (Int.cast : ℤ → ℚ)) :=
            Matrix.mul_assoc _ _ _
      _ = ((N : ℤ) : ℚ) • Sℚ⁻¹ := by
            rw [hmulℚ, Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨M, heven, hM⟩
    have hSMℚ : (S * M).map (Int.cast : ℤ → ℚ) = ((N : ℤ) : ℚ) • 1 := by
      have hmap : (S * M).map (Int.cast : ℤ → ℚ) = Sℚ * M.map (Int.cast : ℤ → ℚ) := by
        rw [hcast_eq (S * M), map_mul, ← hcast_eq S, ← hcast_eq M]
      rw [hmap, hM, Matrix.mul_smul, Matrix.mul_nonsing_inv Sℚ hunit]
    have hSM : S * M = (N : ℤ) • (1 : Matrix ι ι ℤ) := by
      ext i j
      exact Int.cast_injective (α := ℚ) (by
        have hij := congrFun (congrFun hSMℚ i) j
        by_cases h : i = j <;> simp_all)
    have hadjM : S.det • M = (N : ℤ) • S.adjugate := by
      calc
        S.det • M = (S.adjugate * S) * M := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = S.adjugate * (S * M) := Matrix.mul_assoc _ _ _
        _ = (N : ℤ) • S.adjugate := by rw [hSM, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨fun i j ↦ ⟨M i j, ?_⟩, fun i ↦ ?_⟩
    · have hij : S.det * M i j = (N : ℤ) * S.adjugate i j := by
        simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hadjM i) j
      exact hij.symm
    · obtain ⟨z, hz⟩ := heven i
      refine ⟨z, ?_⟩
      have hii : S.det * M i i = (N : ℤ) * S.adjugate i i := by
        simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hadjM i) i
      rw [← hii, hz]
      ring

/-- For a nondegenerate integral lattice `L` with carrier basis `b`, a natural number `N` is a
level multiple of `L.gramMatrix b` if and only if `L.level ∣ N`. -/
theorem isLevelMultiple_gramMatrix_iff (b : Module.Basis ι ℤ L) (N : ℕ) :
    (L.gramMatrix b).IsLevelMultiple N ↔ L.level ∣ N := by
  have hdet : (L.gramMatrix b).det ≠ 0 := by
    rw [← L.gramDet_def b]
    exact (L.gramDet_ne_zero_iff b).mpr L.form_nondegenerate
  rw [isLevelMultiple_iff_exists_matrix hdet N, ← Int.ofNat_dvd,
    L.level_dvd_iff_gramMatrix b (N : ℤ)]

/-- The level `L.level` of a nondegenerate integral lattice is the least positive level multiple of
its Gram matrix in any carrier basis. -/
theorem isLeast_isLevelMultiple_gramMatrix (b : Module.Basis ι ℤ L) :
    IsLeast {N : ℕ | 0 < N ∧ (L.gramMatrix b).IsLevelMultiple N} L.level := by
  refine ⟨⟨L.level_pos, (L.isLevelMultiple_gramMatrix_iff b L.level).mpr dvd_rfl⟩, ?_⟩
  rintro N ⟨hNpos, hN⟩
  exact Nat.le_of_dvd hNpos ((L.isLevelMultiple_gramMatrix_iff b N).mp hN)

end LevelBridge

end TauCeti.IntegralLattice

/-! ### Quadratic Kronecker characters of lattices and Gram matrices -/

namespace TauCeti

/-- Multiplying the numerator of `TauCeti.kroneckerSym` by a square `(s : ℤ) ^ 2` coprime to a
positive denominator `d > 0` leaves the Kronecker symbol unchanged. -/
theorem kroneckerSym_sq_mul_left_of_coprime {s d : ℕ} (D : ℤ) (hd : 0 < d) (hcop : d.Coprime s) :
    kroneckerSym ((s : ℤ) ^ 2 * D) d = kroneckerSym D d := by
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hgcd : (s : ℤ).gcd (d : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop.symm.gcd_eq_one
  rw [kroneckerSym_mul_left_of_pos hd_pos, kroneckerSym_sq_one hgcd, one_mul]

end TauCeti

namespace Matrix

section QuadraticChar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic Kronecker character `d ↦ ((-1) ^ k * S.det / d)` of an integer Gram matrix `S`
at half-rank parameter `k`. -/
def latticeQuadraticChar (k : ℕ) (S : Matrix ι ι ℤ) (d : ℤ) : ℤ :=
  TauCeti.kroneckerSym ((-1 : ℤ) ^ k * S.det) d

/-- Evaluation formula for `Matrix.latticeQuadraticChar`. -/
@[simp, grind =]
theorem latticeQuadraticChar_apply (k : ℕ) (S : Matrix ι ι ℤ) (d : ℤ) :
    S.latticeQuadraticChar k d = TauCeti.kroneckerSym ((-1 : ℤ) ^ k * S.det) d := rfl

/-- When `k` is even and `S.det = (s : ℤ) ^ 2`, `S.latticeQuadraticChar k d = 1` for every `d > 0`
coprime to `s`. -/
theorem latticeQuadraticChar_eq_one_of_sq {k : ℕ} (hk : Even k) {S : Matrix ι ι ℤ} {s : ℕ}
    (hdet : S.det = (s : ℤ) ^ 2) {d : ℕ} (hd : 0 < d) (hcop : d.Coprime s) :
    S.latticeQuadraticChar k d = 1 := by
  rw [latticeQuadraticChar_apply, hk.neg_one_pow, one_mul, hdet, ← mul_one ((s : ℤ) ^ 2),
    TauCeti.kroneckerSym_sq_mul_left_of_coprime 1 hd hcop, TauCeti.kroneckerSym_one_left]

end QuadraticChar

end Matrix

namespace TauCeti.IntegralLattice

section QuadraticChar

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The basis-independent quadratic Kronecker character `d ↦ ((-1) ^ k * L.determinant / d)` of an
integral lattice `L` at half-rank parameter `k`. -/
noncomputable def quadraticChar (k : ℕ) (L : IntegralLattice V) (d : ℤ) : ℤ :=
  TauCeti.kroneckerSym ((-1 : ℤ) ^ k * L.determinant) d

/-- Evaluation formula for `TauCeti.IntegralLattice.quadraticChar`. -/
@[simp, grind =]
theorem quadraticChar_apply (k : ℕ) (L : IntegralLattice V) (d : ℤ) :
    L.quadraticChar k d = TauCeti.kroneckerSym ((-1 : ℤ) ^ k * L.determinant) d := rfl

/-- Compatibility of `Matrix.latticeQuadraticChar` on any carrier Gram matrix `L.gramMatrix b` with
`TauCeti.IntegralLattice.quadraticChar`. -/
@[grind =]
theorem latticeQuadraticChar_gramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : IntegralLattice V) (b : Module.Basis ι ℤ L) (k : ℕ) (d : ℤ) :
    (L.gramMatrix b).latticeQuadraticChar k d = L.quadraticChar k d := by
  rw [Matrix.latticeQuadraticChar_apply, quadraticChar_apply, L.determinant_eq_gramDet b,
    L.gramDet_def b]

/-- When `k` is even and `L.determinant = (s : ℤ) ^ 2`, `L.quadraticChar k d = 1` for every
`d > 0` coprime to `s`. -/
theorem quadraticChar_eq_one_of_sq {k : ℕ} (hk : Even k) {L : IntegralLattice V} {s : ℕ}
    (hdet : L.determinant = (s : ℤ) ^ 2) {d : ℕ} (hd : 0 < d) (hcop : d.Coprime s) :
    L.quadraticChar k d = 1 := by
  rw [quadraticChar_apply, hk.neg_one_pow, one_mul, hdet, ← mul_one ((s : ℤ) ^ 2),
    TauCeti.kroneckerSym_sq_mul_left_of_coprime 1 hd hcop, TauCeti.kroneckerSym_one_left]

end QuadraticChar

end TauCeti.IntegralLattice
